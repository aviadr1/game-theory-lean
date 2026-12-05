#!/usr/bin/env python3
"""Problem catalog tool for game-theory-lean (stdlib only, Python ≥ 3.11).

    python3 scripts/catalog.py check       # validate catalog + generated files are fresh (CI)
    python3 scripts/catalog.py generate    # rewrite PROBLEMS.md, Verify.lean (committed) and site/catalog.json (built)
    python3 scripts/catalog.py list [--status S] [--tier N] [--category C] [--game G]

A problem's id is its path under catalog/ without `.toml`, e.g. `Nim/Bouton`. The
same id names its Lean files:

    catalog/Nim/Bouton.toml      metadata (this tool)
    Problems/Nim/Bouton.lean     def Problems.Nim.Bouton.statement : Prop
    Solutions/Nim/Bouton.lean    theorem Solutions.Nim.Bouton.proof : statement
                                 (or `disproof : ¬ statement`)

Scoring (the rules of the game, RULES.md) is computed here from the credit fields
`proposed_by`, `formalized_by`, `solved_by` and `[[videos]]`.
"""

from __future__ import annotations

from html import escape
import argparse
import json
import re
import subprocess
import sys
import tomllib
import xml.etree.ElementTree as ET
from functools import cache
from pathlib import Path
from urllib.parse import parse_qs, urlsplit

ROOT = Path(__file__).resolve().parent.parent
CATALOG = ROOT / "catalog"

CATEGORIES = {
    "forced-lines": "Strategic dominance & forced lines",
    "imperfect-information": "Imperfect information, bluffing & epistemic logic",
    "combinatorics": "Combinatorial & geometric bounds",
    "certified-solver": "Certified solvers & witness checking",
}
TIERS = {
    0: "🟢 Warm-up",
    1: "🔵 Classic",
    2: "🟣 Challenge",
    3: "🟠 Frontier",
    4: "🔴 Moonshot",
}
STATUSES = {
    "proposed": "💡 proposed",
    "formalized": "📜 open",
    "solved": "✅ solved",
    "disproved": "❌ disproved",
}
LITERATURE = {"known", "open"}
REQUIRED = {
    "title": str, "category": str, "tier": int, "status": str, "literature": str,
    "references": list, "needs": list, "solved_by": list, "ai_assisted": str, "description": str,
}
OPTIONAL = {"purpose": str, "proposed_by": list, "formalized_by": list, "videos": list,
            "play": str, "plain": str, "math": str, "setup": dict, "math_only": bool,
            "statement_track": str, "proof_track": str}
# Guide fields: `play` names the game that plays the challenge (a game-room id, opened at
# games.html?game=<id>, or a homepage anchor such as index.html#lab); `plain` explains it
# for a newcomer; `math` states it precisely. (`purpose`, what a player learns, is checked
# separately in validate().)
GUIDE = ("play", "plain", "math")
# `[setup]` (optional) opens the challenge's own position in the Game room `play` names:
# `prompt` is the decision the player faces; the other keys are read by that game's setup
# code in site/game-room.mjs (heaps, moves, hands, …).
GUIDE_REQUIRED = True
PLAY_RE = re.compile(r"[a-z0-9]+(-[a-z0-9]+)*|index\.html#[\w-]+")
SITE = "https://aviadr1.github.io/game-theory-lean/"


def setup_of(entry: dict) -> dict | None:
    """The challenge's starting position as the Game room reads it: {"game": <room id>,
    "prompt": …, …}, from `[setup]` in its catalog entry."""
    if isinstance(entry.get("setup"), dict):
        return {"game": entry.get("play"), **entry["setup"]}
    return None


def challenge_setups(entries: list[dict]) -> dict:
    return {e["id"]: setup for e in entries if (setup := setup_of(e))}


def gen_setups_json(entries: list[dict]) -> str:
    return json.dumps(challenge_setups(entries), ensure_ascii=False, indent=2) + "\n"


def play_url(entry: dict) -> str | None:
    setup = setup_of(entry)
    if setup:
        return f"games.html?game={setup['game']}&challenge={entry['id']}"
    play = entry.get("play")
    if play:
        return play if play.startswith("index.html") else f"games.html?game={play}"
    return None


VIDEO_FIELDS = {"url": str, "title": str, "by": list, "tool": str}

# ------------------------------------------------------------------ scoring
# The rulebook in code. RULES.md explains these numbers; change both together.
POINTS_PROPOSE = 1
POINTS_FORMALIZE = 3
POINTS_SOLVE = {0: 2, 1: 5, 2: 15, 3: 40, 4: 100}
POINTS_VIDEO = 5
ACHIEVEMENTS = {
    "first-blood": ("🩸 First Blood", "Solve your first problem"),
    "ladder-climber": ("🪜 Ladder Climber", "Solve problems in three different tiers"),
    "myth-buster": ("💥 Myth Buster", "Disprove a statement"),
    "frontier": ("🏔️ Frontier", "Solve a Tier 3 problem"),
    "moonshot": ("🌕 Moonshot", "Solve a Tier 4 problem"),
    "rule-maker": ("📐 Rule Maker", "Formalize three problems"),
    "director": ("🎬 Director", "Make a video for a solved problem"),
    "full-stack": ("🧩 Full Stack", "Propose, formalize, solve and film the same problem"),
    "polymath": ("🎓 Polymath", "Solve problems in all four categories"),
    "bluff-master": ("🃏 Bluff Master", "Solve three imperfect-information problems"),
    "hat-trick": ("🎩 Hat Trick", "Solve three problems about the same game"),
    "pioneer": ("🧭 Pioneer", "Solve a problem whose answer was not known (literature = open)"),
    "board-cleared": ("🏁 Board Cleared", "Help solve every formalized problem of a game (at least two)"),
    "game-hopper": ("🎲 Game Hopper", "Contribute to problems about five different games"),
    "scout": ("🔭 Scout", "Propose five problems"),
}
# Ranks by total points, lowest first: (minimum points, name).
RANKS = [(0, "♟️ Pawn"), (10, "♞ Knight"), (30, "♝ Bishop"), (75, "♜ Rook"),
         (150, "♛ Queen"), (400, "♚ King")]


def rank(points: int) -> str:
    return [name for floor, name in RANKS if points >= floor][-1]
# Card art: catalog/<Game>/<Name>.svg, drawn as described in CONTRIBUTING.md.
ART_REQUIRED = True
ART_MAX_BYTES = 32_000
ART_VIEWBOX = "0 0 200 200"
SVG_NS = "{http://www.w3.org/2000/svg}"
ID_RE = re.compile(r"^[A-Z][A-Za-z0-9]*/[A-Z][A-Za-z0-9]*$")
HANDLE_RE = re.compile(r"^[A-Za-z0-9-]+$")


def research_directory() -> dict:
    path = ROOT / "docs/research/programs.toml"
    if not path.exists():
        return {"theory_topics": [], "programs": {}}
    with path.open("rb") as source:
        return tomllib.load(source)


def research_errors(directory: dict, ids: set[str]) -> list[str]:
    errors = [f"unknown directory field: {k}" for k in directory.keys() - {"theory_topics", "programs"}]
    topics = directory.get("theory_topics", [])
    known_topics = {pid.split("/")[0] for pid in ids}
    if not isinstance(topics, list) or not all(isinstance(t, str) and t in known_topics for t in topics):
        errors.append("theory_topics must list existing catalog prefixes")
    elif len(topics) != len(set(topics)):
        errors.append("duplicate theory topic")
    programs = directory.get("programs", {})
    if not isinstance(programs, dict):
        return errors + ["programs must be a table"]
    for slug, program in programs.items():
        if not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", slug) or not isinstance(program, dict):
            errors.append(f"invalid program {slug!r}")
            continue
        errors.extend(f"{slug} has unknown field: {k}" for k in program.keys() - {"title", "description", "guide", "results"})
        if not all(isinstance(program.get(k), str) and program[k].strip() for k in ("title", "description")):
            errors.append(f"{slug} needs a title and description")
        results = program.get("results")
        if not isinstance(results, list) or not results or not all(isinstance(r, str) and r in ids for r in results):
            errors.append(f"{slug} needs an ordered list of existing result IDs")
        elif len(results) != len(set(results)):
            errors.append(f"{slug} repeats a result")
        if "guide" in program:
            guide = program["guide"]
            if (not isinstance(guide, str) or not guide.startswith("docs/") or ".." in Path(guide).parts
                    or not guide.endswith(".md") or not (ROOT / guide).is_file()):
                errors.append(f"{slug} needs a guide under docs/")
    return errors


def load() -> list[dict]:
    entries = []
    for path in sorted(CATALOG.rglob("*.toml"), key=lambda p: p.relative_to(CATALOG).as_posix()):
        pid = path.relative_to(CATALOG).with_suffix("").as_posix()
        with path.open("rb") as f:
            data = tomllib.load(f)
        data["id"] = pid
        entries.append(data)
    return entries


MATHLIB_PROJECT = "tools/mathlib"


def track(kind: str, entry: dict) -> str:
    statement = entry.get("statement_track", "core")
    return statement if kind == "Problems" else entry.get("proof_track", statement)


def source_path(kind: str, entry: dict) -> str:
    prefix = f"{MATHLIB_PROJECT}/Mathlib" if track(kind, entry) == "mathlib" else ""
    return f"{prefix}{kind}/{entry['id']}.lean"


def lean_module(kind: str, entry: dict) -> str:
    return source_path(kind, entry).removeprefix(MATHLIB_PROJECT + "/").removesuffix(".lean").replace("/", ".")


def art_file(pid: str) -> Path:
    return CATALOG / f"{pid}.svg"


def validate_art(path: Path) -> list[str]:
    """Card art must be a small, self-contained SVG: no scripts, event handlers or
    external references, because the homepage and PROBLEMS.md display it."""
    where = path.relative_to(ROOT).as_posix()
    data = path.read_bytes()
    if len(data) > ART_MAX_BYTES:
        return [f"{where}: {len(data):,} bytes; card art must be at most {ART_MAX_BYTES:,}"]
    try:
        root = ET.fromstring(data)
    except ET.ParseError as err:
        return [f"{where}: not well-formed XML ({err})"]
    errors = []
    if root.tag != f"{SVG_NS}svg":
        errors.append(f"{where}: the root element must be <svg xmlns=\"http://www.w3.org/2000/svg\">")
    if root.get("viewBox") != ART_VIEWBOX:
        errors.append(f'{where}: use viewBox="{ART_VIEWBOX}"')
    if root.find(f"{SVG_NS}title") is None or not (root.find(f"{SVG_NS}title").text or "").strip():
        errors.append(f"{where}: add a <title> describing the challenge (for screen readers)")
    for el in root.iter():
        tag = el.tag.rsplit("}", 1)[-1]
        if tag in ("script", "foreignObject", "iframe", "image", "use", "style"):
            errors.append(f"{where}: <{tag}> is not allowed in card art")
        for key, value in el.attrib.items():
            name = key.rsplit("}", 1)[-1]
            if name.lower().startswith("on"):
                errors.append(f"{where}: event handler `{name}` is not allowed")
            if name == "href" and not value.startswith("#"):
                errors.append(f"{where}: external link `{value}` is not allowed")
            if "url(" in value and not re.fullmatch(r"url\(#[\w-]+\)", value.strip()):
                errors.append(f"{where}: `{value}` must point inside the file (url(#id))")
    return sorted(set(errors))


def validate(entries: list[dict]) -> list[str]:
    errors: list[str] = []
    for e in entries:
        pid = e["id"]
        where = f"catalog/{pid}.toml"
        if not ID_RE.match(pid):
            errors.append(f"{where}: path must be catalog/<Game>/<Name>.toml in UpperCamelCase")
        for key, typ in REQUIRED.items():
            if key not in e:
                errors.append(f"{where}: missing field `{key}`")
            elif not isinstance(e[key], typ):
                errors.append(f"{where}: field `{key}` must be {typ.__name__}")
        for key, typ in OPTIONAL.items():
            if key in e and not isinstance(e[key], typ):
                errors.append(f"{where}: field `{key}` must be {typ.__name__}")
        for kind in ("Problems", "Solutions"):
            if track(kind, e) not in ("core", "mathlib"):
                errors.append(f"{where}: unknown {kind} dependency track")
        if track("Problems", e) == "mathlib" and track("Solutions", e) == "core":
            errors.append(f"{where}: a Mathlib statement requires a Mathlib proof")
        math_only = e.get("math_only") is True
        if math_only and ("play" in e or "setup" in e):
            errors.append(f"{where}: math_only entries omit play and setup")
        for key in GUIDE:
            if math_only and key == "play":
                continue
            if GUIDE_REQUIRED and not str(e.get(key, "")).strip():
                errors.append(f"{where}: add `{key}` (see CONTRIBUTING.md, \"Explain and link the challenge\")")
        if isinstance(e.get("play"), str) and not PLAY_RE.fullmatch(e["play"]):
            errors.append(f"{where}: play must be a game-room id like \"hex-7\" or a homepage anchor like \"index.html#lab\"")
        if isinstance(e.get("setup"), dict):
            if not isinstance(e["setup"].get("prompt"), str) or not e["setup"]["prompt"].strip():
                errors.append(f"{where}: [setup] needs a `prompt`: the decision the player faces")
            if "game" in e["setup"]:
                errors.append(f"{where}: [setup] takes its game from `play`; remove `game`")
            if str(e.get("play", "")).startswith("index.html"):
                errors.append(f"{where}: [setup] needs `play` to be a Game room id")
        unknown = set(e) - set(REQUIRED) - set(OPTIONAL) - {"id"}
        if unknown:
            errors.append(f"{where}: unknown fields {sorted(unknown)}")
        if errors and errors[-1].startswith(where):
            continue
        if not e.get("purpose", "").strip():
            errors.append(f"{where}: explain what a player or solver learns in the purpose field")
        if e["category"] not in CATEGORIES:
            errors.append(f"{where}: category must be one of {sorted(CATEGORIES)}")
        if e["tier"] not in TIERS:
            errors.append(f"{where}: tier must be one of {sorted(TIERS)}")
        if e["status"] not in STATUSES:
            errors.append(f"{where}: status must be one of {sorted(STATUSES)}")
        if e["literature"] not in LITERATURE:
            errors.append(f"{where}: literature must be one of {sorted(LITERATURE)}")
        for field in ("solved_by", "proposed_by", "formalized_by"):
            for h in e.get(field, []):
                if not isinstance(h, str) or not HANDLE_RE.match(h):
                    errors.append(f"{where}: {field} entries are GitHub handles without '@' (got {h!r})")
        for i, v in enumerate(e.get("videos", [])):
            if not isinstance(v, dict):
                errors.append(f"{where}: videos[{i}] must be a [[videos]] table")
                continue
            for key, typ in VIDEO_FIELDS.items():
                if not isinstance(v.get(key), typ):
                    errors.append(f"{where}: videos[{i}].{key} must be {typ.__name__}")
            if set(v) - set(VIDEO_FIELDS):
                errors.append(f"{where}: videos[{i}] has unknown fields {sorted(set(v) - set(VIDEO_FIELDS))}")
            if isinstance(v.get("url"), str) and not v["url"].startswith("https://"):
                errors.append(f"{where}: videos[{i}].url must start with https://")
            for h in v.get("by", []) if isinstance(v.get("by"), list) else []:
                if not isinstance(h, str) or not HANDLE_RE.match(h):
                    errors.append(f"{where}: videos[{i}].by entries are GitHub handles (got {h!r})")

        has_problem = (ROOT / source_path("Problems", e)).exists()
        has_solution = (ROOT / source_path("Solutions", e)).exists()
        status = e["status"]
        if status == "proposed" and has_problem:
            errors.append(f"{where}: status is 'proposed' but Problems/{pid}.lean exists; use 'formalized'")
        if status != "proposed" and not has_problem:
            errors.append(f"{where}: status '{status}' needs Problems/{pid}.lean")
        if status in ("solved", "disproved"):
            if not has_solution:
                errors.append(f"{where}: status '{status}' needs Solutions/{pid}.lean")
            if not e["solved_by"]:
                errors.append(f"{where}: status '{status}' needs at least one GitHub handle in solved_by")
        elif has_solution:
            errors.append(f"{where}: Solutions/{pid}.lean exists; set status to 'solved' or 'disproved'")
        if has_problem:
            text = (ROOT / source_path("Problems", e)).read_text(encoding="utf-8")
            if f"namespace {lean_module('Problems', e)}" not in text or "def statement : Prop" not in text:
                errors.append(f"Problems/{pid}.lean: must define `def statement : Prop` "
                              f"in `namespace {lean_module('Problems', e)}`")
        if has_solution:
            text = (ROOT / source_path("Solutions", e)).read_text(encoding="utf-8")
            decl = "disproof" if status == "disproved" else "proof"
            if f"namespace {lean_module('Solutions', e)}" not in text or f"theorem {decl} " not in text:
                errors.append(f"Solutions/{pid}.lean: must prove `theorem {decl}` "
                              f"in `namespace {lean_module('Solutions', e)}`")

        if art_file(pid).exists():
            errors += validate_art(art_file(pid))
        elif ART_REQUIRED and not math_only:
            errors.append(f"catalog/{pid}.svg: every challenge needs card art (see CONTRIBUTING.md); "
                          f"`python3 scripts/challenge_art.py {pid}` draws a starting point")

    known = {e["id"] for e in entries}
    for svg in sorted(CATALOG.rglob("*.svg")):
        pid = svg.relative_to(CATALOG).with_suffix("").as_posix()
        if pid not in known:
            errors.append(f"catalog/{pid}.svg: art without a catalog entry (catalog/{pid}.toml)")
    for kind in ("Problems", "Solutions"):
        expected = {source_path(kind, e) for e in entries}
        for directory in (ROOT / kind, ROOT / MATHLIB_PROJECT / ("Mathlib" + kind)):
            for path in sorted(directory.rglob("*.lean")):
                if path.relative_to(ROOT).as_posix() not in expected:
                    errors.append(f"{path.relative_to(ROOT)} has no catalog entry on this track")
    errors.extend(research_errors(research_directory(), known))
    return errors


# ---------------------------------------------------------------- generators

def gen_verify(entries: list[dict], project: str = "core") -> str:
    lines = [
        "/-",
        "AUTO-GENERATED by `python3 scripts/catalog.py generate` — do not edit by hand.",
        "",
        "Audits every formalized statement and every solution in the catalog",
        "(see `GameTheory/Audit.lean`). `lake build` fails if any audit fails.",
        "-/",
        "",
        "import GameTheory.Audit",
    ]
    formal = [e for e in entries if e["status"] != "proposed"]
    solved = [e for e in formal if e["status"] in ("solved", "disproved")]
    formal = [e for e in formal if track("Problems", e) == project]
    solved = [e for e in solved if track("Solutions", e) == project]
    lines += [f"import {lean_module('Problems', e)}" for e in formal]
    lines += [f"import {lean_module('Solutions', e)}" for e in solved]
    lines.append("")
    lines.append("-- Open statements: well-formed `Prop`s, no `sorry`, no extra axioms.")
    for e in formal:
        lines.append(f"#audit_statement {lean_module('Problems', e)}.statement")
    lines.append("")
    lines.append("-- Solutions: exactly the frozen statement, standard axioms only.")
    for e in solved:
        p = lean_module("Problems", e) + ".statement"
        s = lean_module("Solutions", e)
        if e["status"] == "solved":
            lines.append(f"#audit_solution {s}.proof proves {p}")
        else:
            lines.append(f"#audit_solution {s}.disproof disproves {p}")
    return "\n".join(lines) + "\n"


def md_escape(s: str) -> str:
    return s.replace("|", "\\|")


def game_shelf(entries: list[dict], *, theories: bool = False) -> list[dict]:
    """Per-game progress: how many of its problems are settled, open and proposed."""
    theory_topics = set(research_directory().get("theory_topics", []))
    shelves: dict[str, dict] = {}
    key = "topic" if theories else "game"
    for e in entries:
        topic = e["id"].split("/")[0]
        if (topic in theory_topics) != theories:
            continue
        g = shelves.setdefault(topic, {key: topic, "total": 0, "settled": 0, "open": 0, "proposed": 0})
        g["total"] += 1
        g["settled"] += e["status"] in ("solved", "disproved")
        g["open"] += e["status"] == "formalized"
        g["proposed"] += e["status"] == "proposed"
    return sorted(shelves.values(), key=lambda g: (-g["settled"] / g["total"], -g["total"], g[key]))


def progress_bar(done: int, total: int, width: int = 10) -> str:
    full = round(width * done / total) if total else 0
    return "█" * full + "░" * (width - full)


def gen_problems_md(entries: list[dict]) -> str:
    total = len(entries)
    by_status = {s: sum(e["status"] == s for e in entries) for s in STATUSES}
    out = [
        "<!-- AUTO-GENERATED by `python3 scripts/catalog.py generate` from catalog/**/*.toml — do not edit by hand. -->",
        "",
        "# Problem catalog",
        "",
        f"**{total} problems** — " + " · ".join(f"{STATUSES[s]}: {n}" for s, n in by_status.items()),
        "",
        "Statuses: 💡 *proposed* (informal; formalizing it is a contribution), "
        "📜 *open* (frozen Lean statement, waiting for a proof), ✅ *solved*, ❌ *disproved*. "
        "Literature: 📖 the answer is known (but may never have been machine-checked), "
        "❓ the answer is not known.",
        "",
        "Categories: " + " · ".join(f"`{k}` {v}" for k, v in CATEGORIES.items()) + ".",
        "",
        "## Game shelf",
        "",
        "Settle every formalized problem of a game to earn 🏁 *Board Cleared*.",
        "",
        "| Game | Progress | ✅ settled | 📜 open | 💡 proposed |",
        "|---|---|---:|---:|---:|",
    ]
    for g in game_shelf(entries):
        out.append(f"| {g['game']} | `{progress_bar(g['settled'], g['total'])}` | "
                   f"{g['settled']} | {g['open']} | {g['proposed']} |")
    if theory_shelf := game_shelf(entries, theories=True):
        out.extend(["", "## Theory topics", "", "| Topic | Settled | Open | Proposed |",
                    "| --- | ---: | ---: | ---: |"])
        for t in theory_shelf:
            out.append(f"| {t['topic']} | {t['settled']} | {t['open']} | {t['proposed']} |")
        out.extend(["", f"[Research programs]({SITE}programs/)"])
    out.append("")
    for tier, tname in TIERS.items():
        rows = [e for e in entries if e["tier"] == tier]
        if not rows:
            continue
        out += [f"## Tier {tier} — {tname} · {POINTS_SOLVE[tier]} points per solve", "",
                "| Problem | Status | Category | Lit. | Solved by |",
                "|---|---|---|---|---|"]
        for e in sorted(rows, key=lambda e: (list(STATUSES).index(e["status"]), e["id"])):
            link = f"[`{e['id']}`](catalog/{e['id']}.toml)"
            if art_file(e["id"]).exists():
                link = f'<img src="catalog/{e["id"]}.svg" width="56" height="56" alt="" align="left"> ' + link
            if e["status"] != "proposed":
                link += f" · [statement]({source_path('Problems', e)})"
            if e["status"] in ("solved", "disproved"):
                link += f" · [proof]({source_path('Solutions', e)})"
            who = ", ".join(f"@{h}" for h in e["solved_by"])
            if e["ai_assisted"]:
                who += f" (with {md_escape(e['ai_assisted'])})"
            for v in e.get("videos", []):
                title = md_escape(escape(v["title"]))
                who += f' · <a href="{escape(v["url"], quote=True)}">🎬 {title}</a>'
            lit = "📖" if e["literature"] == "known" else "❓"
            if url := play_url(e):
                label = "Play this position" if setup_of(e) else "Explore related game"
                link += f" · [{label}]({SITE}{url})"
            guide = ""
            if e.get("plain"):
                guide += f"<br>{md_escape(e['plain'].strip())}"
            if e.get("math"):
                guide += f"<details><summary>The math</summary>{md_escape(e['math'].strip())}</details>"
            out.append(f"| **{md_escape(e['title'])}**{guide}<br>{link} | {STATUSES[e['status']]} | "
                       f"`{e['category']}` | {lit} | {who} |")
        out.append("")
    needs: dict[str, list[str]] = {}
    for e in entries:
        if e["status"] in ("proposed", "formalized"):
            for n in e["needs"]:
                needs.setdefault(n, []).append(e["id"])
    if needs:
        out += ["## Infrastructure wanted", "",
                "Building these unlocks the problems listed next to them.", "",
                "| Needed | Unlocks |", "|---|---|"]
        for n, ids in sorted(needs.items(), key=lambda kv: (-len(kv[1]), kv[0])):
            out.append(f"| {md_escape(n)} | " + ", ".join(f"`{i}`" for i in ids) + " |")
        out.append("")
    out += gen_leaderboard_md(entries)
    return "\n".join(out)


def score(entries: list[dict]) -> list[dict]:
    """Leaderboard: points and achievements per GitHub handle (see RULES.md)."""
    theory_topics = set(research_directory().get("theory_topics", []))
    players: dict[str, dict] = {}

    def p(h: str) -> dict:
        return players.setdefault(h, {"handle": h, "points": 0, "solved": 0, "videos": 0,
                                      "formalized": 0, "proposed": 0, "_tiers": set(),
                                      "_cats": set(), "_roles": {}, "_open_cats": 0,
                                      "_games": {}, "achievements": set()})

    for e in entries:
        pid = e["id"]
        for h in e.get("proposed_by", []):
            p(h)["points"] += POINTS_PROPOSE; p(h)["proposed"] += 1
            p(h)["_roles"].setdefault(pid, set()).add("propose")
        if e["status"] != "proposed":
            for h in e.get("formalized_by", []):
                p(h)["points"] += POINTS_FORMALIZE; p(h)["formalized"] += 1
                p(h)["_roles"].setdefault(pid, set()).add("formalize")
        if e["status"] in ("solved", "disproved"):
            for h in e["solved_by"]:
                q = p(h)
                q["points"] += POINTS_SOLVE[e["tier"]]; q["solved"] += 1
                q["_tiers"].add(e["tier"]); q["_cats"].add(e["category"])
                q["_roles"].setdefault(pid, set()).add("solve")
                topic = pid.split("/")[0]
                if topic not in theory_topics:
                    q["_games"][topic] = q["_games"].get(topic, 0) + 1
                if e["category"] == "imperfect-information":
                    q["_open_cats"] += 1
                if e["literature"] == "open":
                    q["achievements"].add("pioneer")
                q["achievements"].add("first-blood")
                if e["status"] == "disproved":
                    q["achievements"].add("myth-buster")
                if e["tier"] == 3:
                    q["achievements"].add("frontier")
                if e["tier"] == 4:
                    q["achievements"].add("moonshot")
        for v in e.get("videos", []):
            for h in v["by"]:
                q = p(h)
                q["points"] += POINTS_VIDEO; q["videos"] += 1
                q["_roles"].setdefault(pid, set()).add("film")
                q["achievements"].add("director")
    # a game's board is cleared when all its formalized problems (≥ 2) are settled
    games: dict[str, list[dict]] = {}
    for e in entries:
        if e["status"] != "proposed" and e["id"].split("/")[0] not in theory_topics:
            games.setdefault(e["id"].split("/")[0], []).append(e)
    for g, es in games.items():
        if len(es) >= 2 and all(e["status"] in ("solved", "disproved") for e in es):
            for e in es:
                for h in e["solved_by"]:
                    p(h)["achievements"].add("board-cleared")
    out = []
    for q in players.values():
        if q["_open_cats"] >= 3:
            q["achievements"].add("bluff-master")
        if any(n >= 3 for n in q["_games"].values()):
            q["achievements"].add("hat-trick")
        if len({pid.split("/")[0] for pid in q["_roles"]} - theory_topics) >= 5:
            q["achievements"].add("game-hopper")
        if q["proposed"] >= 5:
            q["achievements"].add("scout")
        q["rank"] = rank(q["points"])
        if len(q["_tiers"]) >= 3:
            q["achievements"].add("ladder-climber")
        if len(q["_cats"]) == len(CATEGORIES):
            q["achievements"].add("polymath")
        if q["formalized"] >= 3:
            q["achievements"].add("rule-maker")
        if any(r >= {"propose", "formalize", "solve", "film"} for r in q["_roles"].values()):
            q["achievements"].add("full-stack")
        out.append({k: v for k, v in q.items() if not k.startswith("_")}
                   | {"achievements": [a for a in ACHIEVEMENTS if a in q["achievements"]]})
    return sorted(out, key=lambda q: (-q["points"], q["handle"].lower()))


def gen_leaderboard_md(entries: list[dict]) -> list[str]:
    board = score(entries)
    if not board:
        return []
    out = ["## Leaderboard", "",
           "Points and achievements are explained in [RULES.md](RULES.md).", "",
           "| # | Player | Rank | Points | Solved | Videos | Formalized | Proposed | Achievements |",
           "|---:|---|---|---:|---:|---:|---:|---:|---|"]
    for i, q in enumerate(board, 1):
        ach = " ".join(ACHIEVEMENTS[a][0].split(" ")[0] for a in q["achievements"])
        out.append(f"| {i} | @{q['handle']} | {q['rank']} | {q['points']} | {q['solved']} | {q['videos']} | "
                   f"{q['formalized']} | {q['proposed']} | {ach} |")
    out.append("")
    return out


REPOSITORY = "https://github.com/aviadr1/game-theory-lean"
STAGES = {"catalog": ("proposed", ".toml"), "Problems": ("formalized", ".lean"), "Solutions": ("solved", ".lean")}


def git_lines(*args: str) -> list[str] | None:
    try:
        out = subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True, check=True).stdout
    except (OSError, subprocess.CalledProcessError):
        return None
    return out.splitlines()


@cache
def history() -> dict:
    """When each challenge was proposed, formalized and solved, read from git: the merge into
    main (first parent) that added catalog/<id>.toml, Problems/<id>.lean and Solutions/<id>.lean,
    plus the last change to any of them. Empty when git history is unavailable or shallow, so
    builds never depend on it (the Pages build fetches full history)."""
    if git_lines("rev-parse", "--is-shallow-repository") != ["false"]:
        return {}
    events: dict = {}

    def walk(*extra: str):
        lines = git_lines("log", "--first-parent", "-m", "--name-only", "--format=@@%H|%cI|%s",
                          *extra, "HEAD", "--", *STAGES, f"{MATHLIB_PROJECT}/MathlibProblems", f"{MATHLIB_PROJECT}/MathlibSolutions") or []
        commit = None
        for line in lines:
            if line.startswith("@@"):
                sha, date, subject = line[2:].split("|", 2)
                pr = re.search(r"#(\d+)", subject)
                commit = {"date": date[:10], "time": date, "commit": sha[:12], "pr": int(pr[1]) if pr else None}
            elif line and commit:
                top, _, rest = line.removeprefix(f"{MATHLIB_PROJECT}/Mathlib").partition("/")
                if top in STAGES and rest.endswith(STAGES[top][1]):
                    yield rest[: -len(STAGES[top][1])], STAGES[top][0], commit

    for pid, stage, commit in walk("--diff-filter=A"):  # newest first: the last write is the oldest
        events.setdefault(pid, {})[stage] = commit
    for pid, _, commit in walk():  # newest first: the first write is the latest change
        events.setdefault(pid, {}).setdefault("updated", commit)
    return events


def activity(entries: list[dict], limit: int = 40) -> list[dict]:
    titles = {e["id"]: e["title"] for e in entries}
    feed = [{"id": pid, "title": titles[pid], "stage": stage, **c}
            for pid, stages in history().items() if pid in titles
            for stage, c in stages.items() if stage != "updated"]
    order = {"proposed": 0, "formalized": 1, "solved": 2}
    feed.sort(key=lambda a: (a["time"], order[a["stage"]]), reverse=True)
    return feed[:limit]


def youtube_id(href: str) -> str | None:
    url = urlsplit(href)
    video_id = ""
    if url.hostname == "youtu.be":
        video_id = url.path.lstrip("/")
    elif url.hostname in {"youtube.com", "www.youtube.com", "m.youtube.com"}:
        if url.path == "/watch":
            video_id = parse_qs(url.query).get("v", [""])[0]
        elif url.path.startswith("/shorts/"):
            video_id = url.path.removeprefix("/shorts/")
    return video_id if re.fullmatch(r"[a-zA-Z0-9_-]{11}", video_id) else None


def gen_site_json(entries: list[dict]) -> str:
    research = research_directory()
    programs = research.get("programs", {})
    theories = set(research.get("theory_topics", []))
    problems = [{
        "topic_kind": "theory" if e["id"].split("/")[0] in theories else "game",
        "programs": [slug for slug, program in programs.items() if e["id"] in program["results"]],
        "id": e["id"], "game": e["id"].split("/")[0], "title": e["title"],
        "category": e["category"], "tier": e["tier"], "status": e["status"],
        "literature": e["literature"], "description": e["description"].strip(),
        **({"purpose": e["purpose"].strip()} if e.get("purpose") else {}),
        "references": e["references"], "needs": e["needs"], "solved_by": e["solved_by"],
        "proposed_by": e.get("proposed_by", []), "formalized_by": e.get("formalized_by", []),
        "ai_assisted": e["ai_assisted"], "videos": [{**v, "youtube_id": youtube_id(v["url"])} for v in e.get("videos", [])],
        "points": POINTS_SOLVE[e["tier"]],
        "art": f"catalog/{e['id']}.svg" if art_file(e["id"]).exists() else None,
        **{k: e[k] for k in ("statement_track", "proof_track") if k in e},
        **({"math_only": True} if e.get("math_only") else {}),
        "play": play_url(e),
        "plain": e.get("plain", "").strip(),
        "math": e.get("math", "").strip(),
        "history": history().get(e["id"], {}),
    } for e in entries]
    data = {
        "repository": REPOSITORY,
        "problems": problems,
        "activity": activity(entries),
        "leaderboard": score(entries),
        "rules": {
            "propose": POINTS_PROPOSE, "formalize": POINTS_FORMALIZE,
            "solve": {str(k): v for k, v in POINTS_SOLVE.items()}, "video": POINTS_VIDEO,
            "achievements": {k: {"name": n, "how": h} for k, (n, h) in ACHIEVEMENTS.items()},
            "ranks": [{"points": f, "name": n} for f, n in RANKS],
        },
        "games": game_shelf(entries),
        "theories": game_shelf(entries, theories=True),
        "programs": programs,
        "tiers": {str(k): v for k, v in TIERS.items()},
        "categories": CATEGORIES,
    }
    return json.dumps(data, ensure_ascii=False, indent=1) + "\n"


# Committed outputs: read on GitHub or by Lean, so `check` insists they are up to date.
GENERATED = {
    "Verify.lean": gen_verify,
    f"{MATHLIB_PROJECT}/MathlibVerify.lean": lambda entries: gen_verify(entries, "mathlib"),
    "PROBLEMS.md": gen_problems_md,
}
# Built outputs: written by `generate` for local previews and by the Pages build, never
# committed (.gitignore). The site therefore always reflects main, and PRs never conflict here.
BUILT = {
    "site/catalog.json": gen_site_json,
    "site/challenge-setups.json": gen_setups_json,  # read by site/game-room.mjs
}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("check")
    sub.add_parser("generate")
    lp = sub.add_parser("list")
    lp.add_argument("--status", choices=sorted(STATUSES))
    lp.add_argument("--tier", type=int, choices=sorted(TIERS))
    lp.add_argument("--category", choices=sorted(CATEGORIES))
    lp.add_argument("--game")
    args = ap.parse_args()

    entries = load()
    errors = validate(entries)
    if errors:
        print("catalog errors:", file=sys.stderr)
        for err in errors:
            print(f"  - {err}", file=sys.stderr)
        return 1

    if args.cmd == "generate":
        for name, gen in {**GENERATED, **BUILT}.items():
            (ROOT / name).parent.mkdir(parents=True, exist_ok=True)
            (ROOT / name).write_text(gen(entries), encoding="utf-8", newline="\n")
            print(f"wrote {name}")
    elif args.cmd == "check":
        stale = [name for name, gen in GENERATED.items()
                 if not (ROOT / name).exists() or (ROOT / name).read_text(encoding="utf-8") != gen(entries)]
        if stale:
            print(f"out of date: {', '.join(stale)} — run `python3 scripts/catalog.py generate`",
                  file=sys.stderr)
            return 1
        print(f"catalog OK: {len(entries)} problems")
    else:
        for e in entries:
            if args.status and e["status"] != args.status:
                continue
            if args.tier is not None and e["tier"] != args.tier:
                continue
            if args.category and e["category"] != args.category:
                continue
            if args.game and not e["id"].lower().startswith(args.game.lower() + "/"):
                continue
            print(f"{e['id']:40} tier {e['tier']}  {e['status']:10} {e['category']:22} {e['title']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
