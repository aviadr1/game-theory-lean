"""Build the per-challenge pages, agent briefs, JSON API and sitemap from the catalog.

    python3 scripts/build_site.py site     # writes into site/ (ignored by git), then preview it
    python3 scripts/build_site.py <dir>    # the Pages build writes into its staging copy

Everything here is derived from catalog/*.toml, Problems/, Solutions/ and git history (via
scripts/catalog.py), so the published site is always a function of main. Nothing it writes
is committed.

Outputs (paths relative to the site root):
    c/index.html                    every challenge, by game, plus recent activity
    c/<Game>/<Name>/index.html      one page per challenge
    c/<Game>/<Name>/agent.txt       a brief for an AI agent working on the challenge
    api/index.json                  what the API offers
    api/challenges.json             every challenge with its explanations, links and history
    api/solved.json                 proved and disproved challenges, with credits
    api/activity.json               newest-first proposals, formalizations and solutions
    api/games.json                  the game shelf
    sitemap.xml                     with lastmod from git (submit it in Search Console; a project
                                    site has no root robots.txt)
    llms.txt, llms-full.txt         https://llmstxt.org: an index and the full text for language models
"""
from __future__ import annotations

import html
import json
import sys
from datetime import date
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import catalog  # noqa: E402
import proof_dependencies  # noqa: E402

SITE_URL = catalog.SITE.rstrip("/") + "/"
REPO = catalog.REPOSITORY
STATUS_LABEL = {"proposed": "Proposed", "formalized": "Open", "solved": "Proved", "disproved": "Disproved"}
NEXT_STEP = {
    "proposed": ("Formalize it", "Write the Lean statement: a `def statement : Prop` that says exactly what the "
                 "challenge claims. Formalizing earns {formalize} points."),
    "formalized": ("Prove it", "The statement is frozen. Prove it (or its negation) in `{solution}`; the "
                   "Lean kernel is the referee. A proof earns {solve} points."),
    "solved": ("Golf it or make a video", "It's proved. Make the proof shorter or faster, or make a short video that "
               "explains the idea. A video earns {video} points."),
    "disproved": ("Golf it or make a video", "It's settled. Make the disproof shorter or faster, or make a short video "
                  "that explains it. A video earns {video} points."),
}


def esc(s: object) -> str:
    return html.escape(str(s), quote=True)


def film_links(videos: list[dict]) -> str:
    return "".join(f'<li><a href="{esc(v["url"])}">{esc(v["title"])}</a> by {people(v["by"])}</li>'
                   for v in videos)


def read(path: Path) -> str | None:
    return path.read_text(encoding="utf-8") if path.exists() else None


SITE_NAME = "Game Theory Lean"
# Social previews need a raster image; the card art is SVG, which most platforms do not render.
SHARE_IMAGE = SITE_URL + "art/social-preview.png"  # 1280x640; source: assets/social-preview.html
WEBSITE_ID = SITE_URL + "#website"
LICENSE_URL = "https://www.apache.org/licenses/LICENSE-2.0"  # see LICENSE and NOTICE in the repository


def tier_name(data: dict, tier: int) -> str:
    """"Warm-up" from "🟢 Warm-up": the tier without its badge, for machine-readable text."""
    return data["tiers"][str(tier)].split(" ", 1)[-1]


def summary(text: str, limit: int = 158) -> str:
    """One line for meta descriptions: whole words, at most `limit` characters."""
    text = " ".join(str(text).split())
    if len(text) <= limit:
        return text
    cut = text[: limit - 1].rsplit(" ", 1)[0].rstrip(",;:—-")
    return cut + "…"


def json_ld(data: dict) -> str:
    """A JSON-LD block, safe to inline in HTML (no closing script tag can appear)."""
    text = json.dumps({"@context": "https://schema.org", **data}, ensure_ascii=False, separators=(",", ":"))
    return '\n    <script type="application/ld+json">' + text.replace("</", "<\\/") + "</script>"


def page(title: str, description: str, depth: int, canonical: str, body: str, image: str | None = None,
         *, site_root: str | None = None, asset_root: str | None = None, structured: dict | None = None,
         og_type: str = "article") -> str:
    up = site_root or "../" * depth
    assets = asset_root or up
    description = summary(description)
    share = SITE_URL + image if image and not image.endswith(".svg") else SHARE_IMAGE
    og_image = (f'\n    <meta property="og:image" content="{esc(share)}" />'
                f'\n    <meta name="twitter:card" content="summary_large_image" />'
                f'\n    <meta name="twitter:title" content="{esc(title)}" />'
                f'\n    <meta name="twitter:description" content="{esc(description)}" />'
                f'\n    <meta name="twitter:image" content="{esc(share)}" />')
    ld = json_ld(structured) if structured else ""
    return f"""<!doctype html>
<html lang="en">
  <head>
    <meta charset="utf-8" />
    <meta name="viewport" content="width=device-width, initial-scale=1" />
    <meta name="theme-color" content="#fff1e4" />
    <title>{esc(title)} · Game Theory Lean</title>
    <meta name="description" content="{esc(description)}" />
    <link rel="icon" href="{SITE_URL}favicon.svg" type="image/svg+xml" />
    <link rel="canonical" href="{esc(SITE_URL + canonical)}" />
    <meta property="og:type" content="{og_type}" />
    <meta property="og:site_name" content="{SITE_NAME}" />
    <meta property="og:title" content="{esc(title)}" />
    <meta property="og:description" content="{esc(description)}" />
    <meta property="og:url" content="{esc(SITE_URL + canonical)}" />{og_image}
    <link rel="alternate" type="text/plain" title="llms.txt" href="{SITE_URL}llms.txt" />{ld}
    <link rel="stylesheet" href="{assets}drip-base.css" />
    <link rel="stylesheet" href="{assets}style.css" />
    <link rel="stylesheet" href="{assets}challenge-page.css" />
  </head>
  <body class="challenge-page">
    <a class="skip" href="#main">Skip to content</a>
    <header class="mast">
      <nav class="wrap mast-inner" aria-label="Main navigation">
        <a class="brand" href="{up}index.html"><span class="brand-mark" aria-hidden="true"></span><span>Game Theory Lean</span></a>
        <div class="navlinks">
          <a href="{up}c/index.html">Challenges</a>
          <a href="{up}games.html">Game room</a>
          <a href="{up}golf.html">Proof golf</a>
          <a href="{up}contribute.html">Contribute</a>
        </div>
        <div class="mast-actions"><a class="nav-repo" href="{REPO}">GitHub</a></div>
      </nav>
    </header>
    <main id="main" class="wrap cp-main">
{body}
    </main>
    <footer class="wrap cp-footer">
      <p>Apache-2.0. Challenges belong to whoever issued them, proofs to their provers
      (<a href="{REPO}/blob/main/NOTICE">NOTICE</a>).
      Built from the repository on every merge to <code>main</code>. The catalog entry, statement and
      proof on GitHub are the source of truth.</p>
    </footer>
    <script>
      for (const b of document.querySelectorAll("[data-copy]"))
        b.addEventListener("click", async () => {{
          await navigator.clipboard.writeText(b.dataset.copy);
          b.textContent = "Copied";
        }});
    </script>
  </body>
</html>
"""


def when(event: dict) -> str:
    d = date.fromisoformat(event["date"])
    return f"{d:%b} {d.day}, {d.year}"


def pr_link(event: dict) -> str:
    return f' <a href="{REPO}/pull/{event["pr"]}">#{event["pr"]}</a>' if event.get("pr") else ""


def people(handles: list[str]) -> str:
    return ", ".join(f'<a href="https://github.com/{esc(h)}">@{esc(h)}</a>' for h in handles)


def challenge_page(p: dict, entry: dict, siblings: list[dict], data: dict) -> str:
    pid, status = p["id"], p["status"]
    up = "../../../"
    statement_path = catalog.source_path("Problems", p)
    statement = read(catalog.ROOT / statement_path)
    solution_source = catalog.source_path("Solutions", p)
    solution_path = catalog.ROOT / solution_source
    rules = data["rules"]
    parts: list[str] = []

    art = f'<img class="cp-art" src="{up}{esc(p["art"])}" alt="" width="200" height="200" />' if p["art"] else ""
    parts.append(f"""      <section class="cp-hero">
        {art}
        <div class="cp-hero-text">
          <p class="cp-kicker"><a href="{up}c/index.html#{esc(p["game"])}">{esc(game_name(p["game"]))}</a>
            · {esc(data["tiers"][str(p["tier"])])} · <span class="status {esc(status)}">{STATUS_LABEL[status]}</span></p>
          <h1>{esc(p["title"])}</h1>
          <p class="cp-lead">{esc(p["plain"] or p["description"])}</p>
          <div class="cp-actions">
            {f'<a class="btn btn-primary" href="{up}{esc(p["play"])}">▶ Play this game</a>' if p["play"] else ""}
            <a class="btn" href="{REPO}/blob/main/catalog/{esc(pid)}.toml">Catalog entry</a>
            {f'<a class="btn" href="{REPO}/blob/main/{statement_path}">Lean statement</a>' if statement else ""}
            {f'<a class="btn" href="{REPO}/blob/main/{solution_source}">Read the proof</a>' if solution_path.exists() else ""}
          </div>
        </div>
      </section>""")

    if p["math"]:
        parts.append(f"""      <section class="cp-card cp-math" aria-labelledby="math">
        <h2 id="math">The math</h2>
        <p>{esc(p["math"])}</p>
      </section>""")

    if statement:
        parts.append(f"""      <section class="cp-card" aria-labelledby="lean">
        <h2 id="lean">The Lean statement</h2>
        <p class="cp-note">Frozen: a proof must prove exactly this <code>statement</code>, checked by the Lean kernel.</p>
        <pre class="cp-code"><code>{esc(statement.strip())}</code></pre>
      </section>""")
    else:
        parts.append("""      <section class="cp-card" aria-labelledby="lean">
        <h2 id="lean">The Lean statement</h2>
        <p>Not written yet. This challenge is a proposal: turning it into a precise Lean statement is the next step.</p>
      </section>""")

    # Story: who did what, when (dates and PRs come from git history).
    h = p.get("history") or {}
    steps = []
    for key, label, who in (("proposed", "Proposed", entry.get("proposed_by", [])),
                            ("formalized", "Formalized", entry.get("formalized_by", [])),
                            ("solved", "Disproved" if status == "disproved" else "Proved", entry["solved_by"])):
        if key in h or who:
            by = f" by {people(who)}" if who else ""
            at = f" on {when(h[key])}{pr_link(h[key])}" if key in h else ""
            steps.append(f"<li><strong>{label}</strong>{by}{at}</li>")
    if entry["ai_assisted"]:
        steps.append(f"<li>AI assistance: {esc(entry['ai_assisted'])}</li>")
    if "updated" in h:
        steps.append(f'<li class="cp-muted">Last changed {when(h["updated"])}{pr_link(h["updated"])}</li>')
    if steps:
        parts.append(f"""      <section class="cp-card" aria-labelledby="story">
        <h2 id="story">History</h2>
        <ul class="cp-timeline">{"".join(steps)}</ul>
      </section>""")

    if p["videos"]:
        parts.append(f"""      <section class="cp-card" aria-labelledby="films">
        <h2 id="films">Videos</h2>
        <ul>{film_links(p["videos"])}</ul>
      </section>""")

    label, how = NEXT_STEP[status]
    how = how.format(solution=solution_source, formalize=rules["formalize"], solve=p["points"], video=rules["video"])
    prompt = (f"Read {REPO}/blob/main/AGENTS.md and {SITE_URL}c/{pid}/agent.txt, then help me "
              f"{label.split()[0].lower()} the challenge {pid}.")
    video_prompt = (f"Read {REPO}/blob/main/VIDEOS.md, {REPO}/blob/main/AGENTS.md, and {SITE_URL}c/{pid}/agent.txt. "
                    f"Help me plan or create a video about {pid} ({p['title']}) in my own style. Once I upload it "
                    f"to YouTube, add the YouTube link, title, and [[videos]] metadata to catalog/{pid}.toml and "
                    f"open a [video] pull request with the link and description.")
    parts.append(f"""      <section class="cp-card cp-next" aria-labelledby="next">
        <h2 id="next">{label}</h2>
        <p>{how.replace("`", "")}</p>
        <div class="cp-actions">
          <button class="btn btn-primary" type="button" data-copy="{esc(prompt)}">Copy an AI agent prompt</button>
          <button class="btn" type="button" data-copy="{esc(video_prompt)}">Copy a video prompt</button>
          <a class="btn" href="agent.txt">Agent brief</a>
          <a class="btn" href="{REPO}/blob/main/CONTRIBUTING.md">Contributor guide</a>
        </div>
      </section>""")

    notes = [f"<p>{esc(entry['description'].strip())}</p>"]
    if entry.get("purpose"):
        notes.insert(0, f"<p><strong>What you learn:</strong> {esc(entry['purpose'].strip())}</p>")
    if entry["needs"]:
        notes.append(f"<p><strong>Needs:</strong> {esc(', '.join(entry['needs']))}</p>")
    if entry["references"]:
        notes.append("<p><strong>References</strong></p><ul>" +
                     "".join(f"<li>{esc(r)}</li>" for r in entry["references"]) + "</ul>")
    parts.append(f"""      <section class="cp-card" aria-labelledby="notes">
        <h2 id="notes">Notes for provers</h2>
        {"".join(notes)}
      </section>""")

    if p.get("programs"):
        links = "".join(f'<li><a href="{up}programs/#{esc(slug)}">{esc(data["programs"][slug]["title"])}</a></li>'
                        for slug in p["programs"])
        parts.append(f'<section class="cp-card"><h2>Research programs</h2><ul class="cp-list">{links}</ul></section>')

    for key, label in (("uses", "Uses"), ("used_by", "Used by")):
        if related := p.get(key):
            links = "".join(f'<li><a href="{up}c/{esc(pid)}/">{esc(pid)}</a></li>' for pid in related)
            parts.append(f'<section class="cp-card"><h2>{label}</h2><ul class="cp-list">{links}</ul></section>')

    if siblings:
        items = "".join(f'<li><a href="{up}c/{esc(s["id"])}/index.html">{esc(s["title"])}</a> '
                        f'<span class="status {esc(s["status"])}">{STATUS_LABEL[s["status"]]}</span></li>'
                        for s in siblings)
        parts.append(f"""      <section class="cp-card" aria-labelledby="more">
        <h2 id="more">More {esc(game_name(p["game"]))} challenges</h2>
        <ul class="cp-list">{items}</ul>
      </section>""")

    return page(p["title"], p["plain"] or p["description"], 3, f"c/{pid}/", "\n".join(parts), p["art"],
                structured=challenge_structured(p, entry, data))


def person(handle: str) -> dict:
    return {"@type": "Person", "name": handle, "url": f"https://github.com/{handle}"}


def challenge_structured(p: dict, entry: dict, data: dict) -> dict:
    """schema.org for a challenge: a learning resource whose main entity is the question it
    asks. Only a proof merged into Solutions/ is presented as an answer."""
    pid, url = p["id"], f"{SITE_URL}c/{p['id']}/"
    h = p.get("history") or {}
    game = game_name(p["game"])
    question = {"@type": "Question", "name": p["title"], "text": p["math"] or p["plain"] or p["title"]}
    if p["status"] in ("solved", "disproved"):
        verdict = "Disproved" if p["status"] == "disproved" else "Proved"
        question["acceptedAnswer"] = {
            "@type": "Answer",
            "text": f"{verdict} in Lean 4 and checked by the Lean kernel. " + (p["plain"] or ""),
            "url": f"{REPO}/blob/main/{catalog.source_path('Solutions', p)}",
            **({"author": [person(x) for x in entry["solved_by"]]} if entry["solved_by"] else {}),
            **({"dateCreated": h["solved"]["date"]} if "solved" in h else {}),
        }
    resource = {
        "@type": "LearningResource",
        "@id": url,
        "url": url,
        "name": p["title"],
        "headline": p["title"],
        "description": summary(p["plain"] or p["description"], 300),
        "inLanguage": "en",
        "isPartOf": {"@id": WEBSITE_ID},
        "learningResourceType": "Problem",
        "educationalLevel": tier_name(data, p["tier"]),
        "about": [{"@type": "Thing", "name": game}, {"@type": "Thing", "name": "Game theory"},
                  {"@type": "Thing", "name": "Lean 4 theorem proving"}],
        "keywords": ", ".join([game, "game theory", "Lean 4", "formal proof", p["category"].replace("-", " ")]),
        "creativeWorkStatus": STATUS_LABEL[p["status"]],
        "isBasedOn": f"{REPO}/blob/main/catalog/{pid}.toml",
        "license": LICENSE_URL,
        "mainEntity": question,
    }
    if entry.get("purpose"):
        resource["teaches"] = entry["purpose"].strip()
    if p["art"]:
        resource["image"] = SITE_URL + p["art"]
    if "proposed" in h:
        resource["dateCreated"] = h["proposed"]["date"]
    if "updated" in h:
        resource["dateModified"] = h["updated"]["date"]
    authors = entry.get("proposed_by", []) + [x for x in entry.get("formalized_by", []) if x not in entry.get("proposed_by", [])]
    if authors:
        resource["author"] = [person(x) for x in authors]
    if p["status"] != "proposed":
        resource["hasPart"] = {"@type": "SoftwareSourceCode", "name": f"Lean statement of {pid}",
                               "programmingLanguage": "Lean 4", "codeRepository": REPO,
                               "url": f"{REPO}/blob/main/{catalog.source_path('Problems', p)}"}
    crumbs = [("Game Theory Lean", SITE_URL), ("Every challenge", SITE_URL + "c/"),
              (game, f"{SITE_URL}c/#{p['game']}"), (p["title"], url)]
    breadcrumbs = {"@type": "BreadcrumbList", "itemListElement": [
        {"@type": "ListItem", "position": i, "name": name, "item": item} for i, (name, item) in enumerate(crumbs, 1)]}
    return {"@graph": [resource, breadcrumbs]}


def agent_brief(p: dict, entry: dict) -> str:
    pid = p["id"]
    statement_path = catalog.source_path("Problems", p)
    statement = read(catalog.ROOT / statement_path)
    lines = [
        f"# {p['title']}",
        f"challenge: {pid}",
        f"status: {p['status']} · tier {p['tier']} · {p['points']} points for a proof",
        f"page: {SITE_URL}c/{pid}/",
        f"catalog entry: {REPO}/blob/main/catalog/{pid}.toml",
        "",
        "## In plain words", p["plain"] or entry["description"].strip(), "",
        "## The math", p["math"] or "(not written yet)", "",
    ]
    if "mathlib" in (catalog.track("Problems", p), catalog.track("Solutions", p)):
        lines += ["## Dependencies", "Optional Mathlib track. In tools/mathlib run `lake exe cache get` and `lake build`.", ""]
    if statement:
        lines += [f"## Frozen Lean statement ({catalog.source_path('Problems', p)})", "", statement.strip(), ""]
    lines += ["## Notes", entry["description"].strip(), ""]
    if entry["references"]:
        lines += ["## References", *("- " + r for r in entry["references"]), ""]
    if p.get("programs"):
        lines += ["## Research programs", *(f"- {SITE_URL}programs/#{slug}" for slug in p["programs"]), ""]
    for key, label in (("uses", "Uses"), ("used_by", "Used by")):
        if related := p.get(key):
            lines += [f"## {label}", *(f"- {pid}: {SITE_URL}c/{pid}/" for pid in related), ""]
    task = {
        "proposed": f"Formalize it: add {catalog.source_path('Problems', p)} with `def statement : Prop` in namespace "
                    f"{catalog.lean_module('Problems', p)}, set status = \"formalized\", run "
                    "`python3 scripts/catalog.py generate`, and open a `[formalization] " + pid + "` PR.",
        "formalized": f"Prove it: add {catalog.source_path('Solutions', p)} with `theorem proof : statement` (or `theorem disproof : "
                      f"¬ statement`) in namespace {catalog.lean_module('Solutions', p)}, set status and solved_by, "
                      "and open a `[solution] " + pid + "` PR.",
        "solved": f"Golf the proof in {catalog.source_path('Solutions', p)} (`[golf] {pid}`), or make a film (`[video] {pid}`).",
        "disproved": f"Golf the disproof in {catalog.source_path('Solutions', p)} (`[golf] {pid}`), or make a film (`[video] {pid}`).",
    }[p["status"]]
    lines += [
        "## Your task", task, "",
        "## Rules (enforced by CI)",
        "- Never edit Problems/ in a solution PR, and never weaken a statement.",
        "- No sorry, axiom, native_decide or set_option debug.skipKernelTC.",
        "- One contribution per PR. A human opens it from their own GitHub account and is credited;",
        "  name the AI system in ai_assisted.",
        "- Run `python3 scripts/verify-proofs.py` locally before opening the PR.",
        f"- Full protocol: {REPO}/blob/main/AGENTS.md",
        "",
    ]
    return "\n".join(lines)


def homepage_game_names() -> dict[str, str]:
    """Display names the homepage uses (gameName() in site/homepage.js), so both agree."""
    import re
    text = (catalog.ROOT / "site/homepage.js").read_text(encoding="utf-8")
    block = re.search(r"const names = \{(.*?)\};", text, re.S)
    return dict(re.findall(r'^\s*"?(\w+)"?: "([^"]+)",?$', block[1], re.M)) if block else {}


GAME_NAMES: dict[str, str] = homepage_game_names()


def game_name(game: str) -> str:
    return GAME_NAMES.get(game) or "".join(" " + c if c.isupper() and i else c for i, c in enumerate(game)).strip()


def challenge_links_html(data: dict, prefix: str = "c/") -> str:
    """Every challenge as plain links grouped by game, for readers and crawlers without JavaScript."""
    by_game: dict[str, list[dict]] = {}
    for p in data["problems"]:
        by_game.setdefault(p["game"], []).append(p)
    groups = "".join(
        f"<h4>{esc(game_name(game))}</h4><ul>" + "".join(
            f'<li><a href="{prefix}{esc(p["id"])}/">{esc(p["title"])}</a> ({STATUS_LABEL[p["status"]]})</li>'
            for p in sorted(by_game[game], key=lambda p: (p["tier"], p["title"]))) + "</ul>"
        for game in sorted(by_game, key=lambda g: game_name(g).lower()))
    return f'<nav class="challenge-index-static" aria-label="Every challenge"><h3>Every challenge</h3>{groups}</nav>'


def program_index(data: dict) -> str:
    challenges = {p["id"]: p for p in data["problems"]}
    sections = []
    for slug, program in data["programs"].items():
        items = "".join(f'<li><a href="../c/{esc(pid)}/">{esc(challenges[pid]["title"])}</a> '
                        f'<span class="status {esc(challenges[pid]["status"])}">{STATUS_LABEL[challenges[pid]["status"]]}</span></li>'
                        for pid in program["results"])
        guide = program.get("guide")
        link = f'<p><a href="{REPO}/blob/main/{esc(guide)}">Read the research guide</a></p>' if guide else ""
        sections.append(f'<section id="{esc(slug)}" class="cp-card"><h2>{esc(program["title"])}</h2>'
                        f'<p>{esc(program["description"])}</p>{link}<ol>{items}</ol></section>')
    title = "Research programs"
    body = f'<h1>{title}</h1>' + "".join(sections)
    return page(title, "Research questions and their cataloged results in reading order.", 1, "programs/", body)


def index_page(data: dict) -> str:
    by_game: dict[str, list[dict]] = {}
    for p in data["problems"]:
        by_game.setdefault(p["game"], []).append(p)
    counts = {s: sum(1 for p in data["problems"] if p["status"] == s) for s in STATUS_LABEL}
    sections = []
    for game in sorted(by_game, key=lambda g: (by_game[g][0]["topic_kind"] == "theory", game_name(g).lower())):
        rows = "".join(
            f'<li><a href="{esc(p["id"])}/index.html">{esc(p["title"])}</a> '
            f'<span class="status {esc(p["status"])}">{STATUS_LABEL[p["status"]]}</span></li>'
            for p in sorted(by_game[game], key=lambda p: (p["tier"], p["title"])))
        kind = "Theory topic · " if by_game[game][0]["topic_kind"] == "theory" else ""
        sections.append(f'<section class="cp-card" id="{esc(game)}"><h2>{kind}{esc(game_name(game))}</h2>'
                        f'<ul class="cp-list">{rows}</ul></section>')
    feed = "".join(
        f'<li><strong>{a["stage"].capitalize()}</strong> <a href="{esc(a["id"])}/index.html">{esc(a["title"])}</a>'
        f' · {when(a)}{pr_link(a)}</li>' for a in data.get("activity", [])[:15])
    activity = (f'<section class="cp-card" aria-labelledby="activity"><h2 id="activity">Recent activity</h2>'
                f'<ul class="cp-timeline">{feed}</ul></section>') if feed else ""
    body = f"""      <section class="cp-hero cp-hero-index">
        <div class="cp-hero-text">
          <h1>Every challenge</h1>
          <p class="cp-lead">{len(data["problems"])} questions about {len(data["games"])} games and {len(data["theories"])} theory topics: {counts["solved"] + counts["disproved"]} settled,
          {counts["formalized"]} open with a frozen Lean statement, {counts["proposed"]} waiting to be formalized.
          Each page includes the mathematical challenge and a brief for AI agents. Playable challenges also link to a game.</p>
          <div class="cp-actions"><a class="btn btn-primary" href="../games.html">▶ Game room</a>
          <a class="btn" href="../programs/">Research programs</a><a class="btn" href="../api/index.json">JSON API</a></div>
        </div>
      </section>
      {activity}
      <div class="cp-grid">{"".join(sections)}</div>"""
    description = (f"{len(data['problems'])} game-theory challenges across games and theory topics, from Nim and Hex "
                   "to chess and poker, each linked to its statement when formalized.")
    modified = max((p.get("history") or {}).get("updated", {}).get("date", "") for p in data["problems"]) or None
    collection = {
        "@type": "CollectionPage", "@id": SITE_URL + "c/", "url": SITE_URL + "c/", "name": "Every challenge",
        "description": description, "isPartOf": {"@id": WEBSITE_ID},
        "mainEntity": {"@type": "ItemList", "numberOfItems": len(data["problems"]), "itemListElement": [
            {"@type": "ListItem", "position": i, "url": f"{SITE_URL}c/{p['id']}/", "name": p["title"]}
            for i, p in enumerate(data["problems"], 1)]},
    }
    dataset = {
        "@type": "Dataset", "@id": SITE_URL + "api/challenges.json#dataset", "name": "Game Theory Lean challenges",
        "description": description + " Includes status, explanations, Lean statement links and contributor credits.",
        "url": SITE_URL + "c/", "isAccessibleForFree": True, "license": LICENSE_URL, "creator": {"@type": "Organization", "name": SITE_NAME, "url": REPO},
        "keywords": ["game theory", "combinatorial games", "Lean 4", "formal verification", "open problems"],
        **({"dateModified": modified} if modified else {}),
        "distribution": [{"@type": "DataDownload", "encodingFormat": "application/json",
                          "contentUrl": SITE_URL + "api/" + name} for name in ("challenges.json", "solved.json")],
    }
    return page("Every challenge", description, 1, "c/", body, structured={"@graph": [collection, dataset]},
                og_type="website")


LLMS_SUMMARY = (
    "Game Theory Lean is a public GitHub project where people and AI agents beat real games with "
    "machine-checked proofs. Each challenge (Nim, Hex, Chomp, chess endgames, poker, cap sets, …) has a "
    "plain-English explanation, a precise mathematical statement, a frozen Lean 4 theorem statement and, "
    "where possible, a playable version in the browser. Proofs are accepted only when the Lean kernel "
    "checks them in CI, with no `sorry`, extra axioms or `native_decide`."
)


def llms_txt(data: dict) -> str:
    """https://llmstxt.org: what the site is, where to start, and every challenge."""
    problems = data["problems"]
    counts = {s: sum(1 for p in problems if p["status"] == s) for s in STATUS_LABEL}
    by_game: dict[str, list[dict]] = {}
    for p in problems:
        by_game.setdefault(p["game"], []).append(p)
    lines = [
        "# Game Theory Lean", "",
        "> " + LLMS_SUMMARY, "",
        f"There are {len(problems)} challenges about {len(data['games'])} games and {len(data['theories'])} theory topics: {counts['solved']} proved, "
        f"{counts['disproved']} disproved, {counts['formalized']} open with a frozen Lean statement, and "
        f"{counts['proposed']} proposed but not yet formalized. Contributions arrive as GitHub pull requests "
        "opened by a person, who is credited; AI assistance is welcome and declared. Points: propose 1, "
        "formalize 3, prove 2–100 by tier, film 5. The project is licensed Apache-2.0: challenges belong to "
        "whoever issued them and proofs to their provers, who publish them under that licence. Everything below is generated from the repository on "
        "every merge to main, which is the source of truth.", "",
        "## Start here", "",
        f"- [Homepage]({SITE_URL}): what the project is, the challenge ladder, films and the leaderboard",
        f"- [Every challenge]({SITE_URL}c/): all challenges by game, with status and recent activity",
        f"- [Game room]({SITE_URL}games.html): play the games in the browser, with hints tied to the math",
        f"- [Proof golf]({SITE_URL}golf.html): proved challenges and baselines ready to shorten in Lean 4",
        f"- [How to contribute]({SITE_URL}contribute.html): ways to participate, AI agent setup, tooling, stamps and FAQ",
        f"- [Guides and questions]({SITE_URL}guides/): strategy guides and worked questions by game",
        f"- [Agent protocol]({REPO}/blob/main/AGENTS.md): how an AI agent picks a challenge, writes a proof and verifies it",
        f"- [Contributing guide]({REPO}/blob/main/CONTRIBUTING.md): rules for statements, proofs, films and PRs",
        f"- [Rules and scoring]({REPO}/blob/main/RULES.md): points, achievements and ranks",
        f"- [Problem list]({REPO}/blob/main/PROBLEMS.md): the whole catalog as Markdown on GitHub",
        "",
        "## Data", "",
        f"- [API index]({SITE_URL}api/index.json): read-only JSON endpoints",
        f"- [Challenges JSON]({SITE_URL}api/challenges.json): every challenge with explanations, links and history",
        f"- [Solved JSON]({SITE_URL}api/solved.json): proved and disproved challenges with credits",
        f"- [Activity JSON]({SITE_URL}api/activity.json): newest proposals, formalizations and proofs",
        "",
        "## Challenges", "",
        "Each challenge page has a plain-text brief for agents at the same address plus `agent.txt`.", "",
    ]
    for game in sorted(by_game, key=lambda g: (by_game[g][0]["topic_kind"] == "theory", game_name(g).lower())):
        lines.append(f"### {game_name(game)}")
        lines.append("")
        for p in sorted(by_game[game], key=lambda p: (p["tier"], p["title"])):
            text = summary(p["plain"] or p["description"], 220)
            lines.append(f"- [{p['title']}]({SITE_URL}c/{p['id']}/): {STATUS_LABEL[p['status']]}, "
                         f"{tier_name(data, p['tier'])} tier. {text}")
        lines.append("")
    lines += [
        "## Optional", "",
        f"- [Full text for language models]({SITE_URL}llms-full.txt): every challenge brief in one file",
        f"- [Research programs]({SITE_URL}programs/)",
        f"- [Sitemap]({SITE_URL}sitemap.xml)",
        f"- [Source repository]({REPO})",
        f"- [License and ownership]({REPO}/blob/main/NOTICE): Apache-2.0; each author keeps the copyright in their work",
        "",
    ]
    return "\n".join(lines)


def llms_full_txt(data: dict, by_id: dict) -> str:
    parts = ["# Game Theory Lean: every challenge in full", "", "> " + LLMS_SUMMARY, "",
             f"Index: {SITE_URL}llms.txt · Source: {REPO}", ""]
    for p in sorted(data["problems"], key=lambda p: p["id"]):
        parts += ["---", "", agent_brief(p, by_id[p["id"]]).strip(), ""]
    return "\n".join(parts) + "\n"


def build(out: Path, *, with_dependencies: bool = False) -> int:
    entries = catalog.load()
    errors = catalog.validate(entries)
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    data = json.loads(catalog.gen_site_json(entries))
    if with_dependencies:
        proof_dependencies.attach(data["problems"], proof_dependencies.extract(entries))
    for name, gen in catalog.BUILT.items():  # catalog.json, challenge-setups.json
        content = json.dumps(data, ensure_ascii=False, indent=1) + "\n" if name == "site/catalog.json" else gen(entries)
        (out / Path(name).relative_to("site")).write_text(content, encoding="utf-8")
    for svg in catalog.CATALOG.rglob("*.svg"):  # card art, at the paths catalog.json names
        target = out / "catalog" / svg.relative_to(catalog.CATALOG)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(svg.read_bytes())
    by_id = {e["id"]: e for e in entries}
    problems = data["problems"]

    for p in problems:
        folder = out / "c" / p["id"]
        folder.mkdir(parents=True, exist_ok=True)
        siblings = [s for s in problems if s["game"] == p["game"] and s["id"] != p["id"]]
        (folder / "index.html").write_text(challenge_page(p, by_id[p["id"]], siblings, data), encoding="utf-8")
        (folder / "agent.txt").write_text(agent_brief(p, by_id[p["id"]]), encoding="utf-8")
    (out / "c" / "index.html").write_text(index_page(data), encoding="utf-8")

    programs = out / "programs"
    programs.mkdir(exist_ok=True)
    (programs / "index.html").write_text(program_index(data), encoding="utf-8")
    api = out / "api"
    api.mkdir(exist_ok=True)
    def dump(name: str, value: object):
        (api / name).write_text(json.dumps(value, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    challenges = [{**p, "page": f"{SITE_URL}c/{p['id']}/", "agent_brief": f"{SITE_URL}c/{p['id']}/agent.txt",
                   "statement": f"{REPO}/blob/main/{catalog.source_path('Problems', p)}" if p["status"] != "proposed" else None}
                  for p in problems]
    dump("challenges.json", {"repository": REPO, "challenges": challenges})
    dump("solved.json", {"repository": REPO, "solved": [
        {k: c[k] for k in ("id", "title", "status", "solved_by", "ai_assisted", "page", "topic_kind", "programs")} |
        {k: c[k] for k in ("uses", "used_by") if k in c} |
        {"solution": f"{REPO}/blob/main/{catalog.source_path('Solutions', c)}", "when": (c.get("history") or {}).get("solved")}
        for c in challenges if c["status"] in ("solved", "disproved")]})
    dump("activity.json", {"repository": REPO, "activity": data.get("activity", [])})
    dump("games.json", {"games": data["games"]})
    dump("theories.json", {"theories": data["theories"]})
    dump("programs.json", {"programs": data["programs"]})
    dump("index.json", {
        "about": "Read-only JSON built from the catalog on every merge to main. The repository is the source of truth.",
        "license": {"name": "Apache-2.0", "url": LICENSE_URL, "ownership": f"{REPO}/blob/main/NOTICE"},
        "repository": REPO,
        "endpoints": {name: SITE_URL + "api/" + name for name in
                      ("challenges.json", "solved.json", "activity.json", "games.json", "theories.json", "programs.json")},
        "per_challenge": {"page": SITE_URL + "c/<Game>/<Name>/", "agent_brief": SITE_URL + "c/<Game>/<Name>/agent.txt"},
    })

    changed = {p["id"]: (p.get("history") or {}).get("updated", {}).get("date") for p in problems}
    latest = max((d for d in changed.values() if d), default=None)
    urls = [("", latest), ("games.html", None), ("golf.html", None), ("contribute.html", None), ("c/", latest), ("programs/", None), ("guides/", None)]
    urls += [(f"c/{p['id']}/", changed[p["id"]]) for p in problems]
    (out / "sitemap.xml").write_text(
        '<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n' +
        "".join(f"  <url><loc>{esc(SITE_URL + u)}</loc>" + (f"<lastmod>{d}</lastmod>" if d else "") + "</url>\n"
                for u, d in urls) + "</urlset>\n", encoding="utf-8")
    (out / "llms.txt").write_text(llms_txt(data), encoding="utf-8")
    (out / "llms-full.txt").write_text(llms_full_txt(data, by_id), encoding="utf-8")
    print(f"built {len(problems)} challenge pages, agent briefs, api/, sitemap.xml and llms.txt into {out}")
    return 0


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", nargs="?", type=Path, default=Path("site"))
    parser.add_argument("--with-dependencies", action="store_true", help="Build and index the cataloged Lean proofs")
    args = parser.parse_args()
    sys.exit(build(args.out, with_dependencies=args.with_dependencies))
