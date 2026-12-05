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
    sitemap.xml, robots.txt
"""
from __future__ import annotations

import html
import json
import sys
from datetime import date
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import catalog  # noqa: E402

SITE_URL = catalog.SITE.rstrip("/") + "/"
REPO = catalog.REPOSITORY
STATUS_LABEL = {"proposed": "Proposed", "formalized": "Open", "solved": "Proved", "disproved": "Disproved"}
NEXT_STEP = {
    "proposed": ("Formalize it", "Write the Lean statement: a `def statement : Prop` that says exactly what the "
                 "challenge claims. Formalizing earns {formalize} points."),
    "formalized": ("Prove it", "The statement is frozen. Prove it (or its negation) in `Solutions/{id}.lean`; the "
                   "Lean kernel is the referee. A proof earns {solve} points."),
    "solved": ("Golf it or film it", "It's proved. Make the proof shorter or faster, or make a short film that "
               "explains the idea. A film earns {video} points."),
    "disproved": ("Golf it or film it", "It's settled. Make the disproof shorter or faster, or make a short film "
                  "that explains it. A film earns {video} points."),
}


def esc(s: object) -> str:
    return html.escape(str(s), quote=True)


def film_links(videos: list[dict]) -> str:
    return "".join(f'<li><a href="{esc(v["url"])}">{esc(v["title"])}</a> by {people(v["by"])}</li>'
                   for v in videos)


def read(path: Path) -> str | None:
    return path.read_text(encoding="utf-8") if path.exists() else None


def page(title: str, description: str, depth: int, canonical: str, body: str, image: str | None = None,
         *, site_root: str | None = None, asset_root: str | None = None) -> str:
    up = site_root or "../" * depth
    assets = asset_root or up
    og_image = f'\n    <meta property="og:image" content="{esc(SITE_URL + image)}" />' if image else ""
    return f"""<!doctype html>
<html lang="en">
  <head>
    <meta charset="utf-8" />
    <meta name="viewport" content="width=device-width, initial-scale=1" />
    <meta name="theme-color" content="#fff1e4" />
    <title>{esc(title)} · Game Theory Lean</title>
    <meta name="description" content="{esc(description)}" />
    <link rel="canonical" href="{esc(SITE_URL + canonical)}" />
    <meta property="og:type" content="article" />
    <meta property="og:title" content="{esc(title)}" />
    <meta property="og:description" content="{esc(description)}" />
    <meta property="og:url" content="{esc(SITE_URL + canonical)}" />{og_image}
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
          <a href="{up}c/index.html">All challenges</a>
          <a href="{up}games.html">Game room</a>
          <a href="{up}index.html#board">Leaderboard</a>
        </div>
        <div class="mast-actions"><a class="btn btn-sm" href="{REPO}">GitHub</a></div>
      </nav>
    </header>
    <main id="main" class="wrap cp-main">
{body}
    </main>
    <footer class="wrap cp-footer">
      <p>Built from the repository on every merge to <code>main</code>. The catalog entry, statement and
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
    statement = read(catalog.lean_file("Problems", pid))
    solution_path = catalog.lean_file("Solutions", pid)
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
            {f'<a class="btn" href="{REPO}/blob/main/Problems/{esc(pid)}.lean">Lean statement</a>' if statement else ""}
            {f'<a class="btn" href="{REPO}/blob/main/Solutions/{esc(pid)}.lean">Read the proof</a>' if solution_path.exists() else ""}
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
        <h2 id="films">Films</h2>
        <ul>{film_links(p["videos"])}</ul>
      </section>""")

    label, how = NEXT_STEP[status]
    how = how.format(id=esc(pid), formalize=rules["formalize"], solve=p["points"], video=rules["video"])
    prompt = (f"Read {REPO}/blob/main/AGENTS.md and {SITE_URL}c/{pid}/agent.txt, then help me "
              f"{label.split()[0].lower()} the challenge {pid}.")
    parts.append(f"""      <section class="cp-card cp-next" aria-labelledby="next">
        <h2 id="next">{label}</h2>
        <p>{how.replace("`", "")}</p>
        <div class="cp-actions">
          <button class="btn btn-primary" type="button" data-copy="{esc(prompt)}">Copy an AI agent prompt</button>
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

    if siblings:
        items = "".join(f'<li><a href="{up}c/{esc(s["id"])}/index.html">{esc(s["title"])}</a> '
                        f'<span class="status {esc(s["status"])}">{STATUS_LABEL[s["status"]]}</span></li>'
                        for s in siblings)
        parts.append(f"""      <section class="cp-card" aria-labelledby="more">
        <h2 id="more">More {esc(game_name(p["game"]))} challenges</h2>
        <ul class="cp-list">{items}</ul>
      </section>""")

    return page(p["title"], p["plain"] or p["description"], 3, f"c/{pid}/", "\n".join(parts), p["art"])


def agent_brief(p: dict, entry: dict) -> str:
    pid = p["id"]
    statement = read(catalog.lean_file("Problems", pid))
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
    if statement:
        lines += ["## Frozen Lean statement (Problems/" + pid + ".lean)", "", statement.strip(), ""]
    lines += ["## Notes", entry["description"].strip(), ""]
    if entry["references"]:
        lines += ["## References", *("- " + r for r in entry["references"]), ""]
    task = {
        "proposed": f"Formalize it: add Problems/{pid}.lean with `def statement : Prop` in namespace "
                    f"Problems.{pid.replace('/', '.')}, set status = \"formalized\", run "
                    "`python3 scripts/catalog.py generate`, and open a `[formalization] " + pid + "` PR.",
        "formalized": f"Prove it: add Solutions/{pid}.lean with `theorem proof : statement` (or `theorem disproof : "
                      f"¬ statement`) in namespace Solutions.{pid.replace('/', '.')}, set status and solved_by, "
                      "and open a `[solution] " + pid + "` PR.",
        "solved": f"Golf the proof in Solutions/{pid}.lean (`[golf] {pid}`), or make a film (`[video] {pid}`).",
        "disproved": f"Golf the disproof in Solutions/{pid}.lean (`[golf] {pid}`), or make a film (`[video] {pid}`).",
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


def index_page(data: dict) -> str:
    by_game: dict[str, list[dict]] = {}
    for p in data["problems"]:
        by_game.setdefault(p["game"], []).append(p)
    counts = {s: sum(1 for p in data["problems"] if p["status"] == s) for s in STATUS_LABEL}
    sections = []
    for game in sorted(by_game, key=lambda g: game_name(g).lower()):
        rows = "".join(
            f'<li><a href="{esc(p["id"])}/index.html">{esc(p["title"])}</a> '
            f'<span class="status {esc(p["status"])}">{STATUS_LABEL[p["status"]]}</span></li>'
            for p in sorted(by_game[game], key=lambda p: (p["tier"], p["title"])))
        sections.append(f'<section class="cp-card" id="{esc(game)}"><h2>{esc(game_name(game))}</h2>'
                        f'<ul class="cp-list">{rows}</ul></section>')
    feed = "".join(
        f'<li><strong>{a["stage"].capitalize()}</strong> <a href="{esc(a["id"])}/index.html">{esc(a["title"])}</a>'
        f' · {when(a)}{pr_link(a)}</li>' for a in data.get("activity", [])[:15])
    activity = (f'<section class="cp-card" aria-labelledby="activity"><h2 id="activity">Recent activity</h2>'
                f'<ul class="cp-timeline">{feed}</ul></section>') if feed else ""
    body = f"""      <section class="cp-hero cp-hero-index">
        <div class="cp-hero-text">
          <h1>Every challenge</h1>
          <p class="cp-lead">{len(data["problems"])} questions about {len(by_game)} games: {counts["solved"] + counts["disproved"]} settled,
          {counts["formalized"]} open with a frozen Lean statement, {counts["proposed"]} waiting to be formalized.
          Each page includes the mathematical challenge and a brief for AI agents. Playable challenges also link to a game.</p>
          <div class="cp-actions"><a class="btn btn-primary" href="../games.html">▶ Game room</a>
          <a class="btn" href="../api/index.json">JSON API</a></div>
        </div>
      </section>
      {activity}
      <div class="cp-grid">{"".join(sections)}</div>"""
    return page("Every challenge", "All Game Theory Lean challenges, by game.", 1, "c/", body)


def build(out: Path) -> int:
    entries = catalog.load()
    errors = catalog.validate(entries)
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    data = json.loads(catalog.gen_site_json(entries))
    for name, gen in catalog.BUILT.items():  # catalog.json, challenge-setups.json
        (out / Path(name).relative_to("site")).write_text(gen(entries), encoding="utf-8")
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

    api = out / "api"
    api.mkdir(exist_ok=True)
    def dump(name: str, value: object):
        (api / name).write_text(json.dumps(value, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    challenges = [{**p, "page": f"{SITE_URL}c/{p['id']}/", "agent_brief": f"{SITE_URL}c/{p['id']}/agent.txt",
                   "statement": f"{REPO}/blob/main/Problems/{p['id']}.lean" if p["status"] != "proposed" else None}
                  for p in problems]
    dump("challenges.json", {"repository": REPO, "challenges": challenges})
    dump("solved.json", {"repository": REPO, "solved": [
        {k: c[k] for k in ("id", "title", "status", "solved_by", "ai_assisted", "page")} |
        {"solution": f"{REPO}/blob/main/Solutions/{c['id']}.lean", "when": (c.get("history") or {}).get("solved")}
        for c in challenges if c["status"] in ("solved", "disproved")]})
    dump("activity.json", {"repository": REPO, "activity": data.get("activity", [])})
    dump("games.json", {"games": data["games"]})
    dump("index.json", {
        "about": "Read-only JSON built from the catalog on every merge to main. The repository is the source of truth.",
        "repository": REPO,
        "endpoints": {name: SITE_URL + "api/" + name for name in
                      ("challenges.json", "solved.json", "activity.json", "games.json")},
        "per_challenge": {"page": SITE_URL + "c/<Game>/<Name>/", "agent_brief": SITE_URL + "c/<Game>/<Name>/agent.txt"},
    })

    urls = ["", "games.html", "c/"] + [f"c/{p['id']}/" for p in problems]
    (out / "sitemap.xml").write_text(
        '<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n' +
        "".join(f"  <url><loc>{esc(SITE_URL + u)}</loc></url>\n" for u in urls) + "</urlset>\n", encoding="utf-8")
    (out / "robots.txt").write_text(f"User-agent: *\nAllow: /\nSitemap: {SITE_URL}sitemap.xml\n", encoding="utf-8")
    print(f"built {len(problems)} challenge pages, agent briefs, api/ and sitemap.xml into {out}")
    return 0


if __name__ == "__main__":
    sys.exit(build(Path(sys.argv[1] if len(sys.argv) > 1 else "site")))
