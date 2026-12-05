"""Prepare a Pages artifact whose HTML, scripts and styles use the same release."""
import argparse
from html import escape, unescape
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
from urllib.parse import quote


# The site uses relative URLs in HTML attributes and static ES module imports.
LOCAL_ASSET = r"""(?:[\w.-]+/)*[\w.-]+\.(?:css|m?js)"""
HTML_ASSET = re.compile(rf"""\b(?:src|href)=(["'])({LOCAL_ASSET})\1""")
MODULE_IMPORT = re.compile(rf"""\b(?:from|import)\s*(["'])({LOCAL_ASSET})\1""")


def stage(source: Path, output: Path, revision: str) -> None:
    shutil.copytree(source, output)
    version = "?v=" + quote(revision, safe="")

    def versioned(match: re.Match) -> str:
        return match[0][:-1] + version + match[1]

    for path in output.rglob("*"):
        if path.suffix in {".html", ".js", ".mjs"}:
            pattern = HTML_ASSET if path.suffix == ".html" else MODULE_IMPORT
            path.write_text(pattern.sub(versioned, path.read_text()))


def build_guides(source: Path, output: Path) -> None:
    config = source.resolve().parent / "scripts/guides/mkdocs.yml"
    subprocess.run([sys.executable, "-m", "mkdocs", "build", "--strict", "-f", str(config),
                    "-d", str((output / "guides").resolve())], check=True)

    # Reuse the generator's titles and actual fragment URLs, including its duplicate-heading suffixes.
    search = json.loads((output / "guides/search/search_index.json").read_text())
    pages = {doc["location"]: unescape(doc["title"]) for doc in search["docs"] if "#" not in doc["location"]}
    questions = {}
    for doc in search["docs"]:
        page, anchor, _ = doc["location"].partition("#")
        title = unescape(doc["title"])
        if anchor and title.rstrip().endswith("?"):
            href = escape("guides/" + doc["location"], quote=True)
            questions.setdefault(page, []).append(f'<li><a href="{href}">{escape(title)}</a></li>')

    groups = []
    for page, items in questions.items():
        parts = page.split("/")
        game = parts[1] if len(parts) > 2 and parts[0] == "by-game" else ""
        groups.append(f'<details data-guide-game="{escape(game, quote=True)}">'
                      f'<summary>{escape(pages[page])} ({len(items)})</summary>'
                      f'<ul>{"".join(items)}</ul></details>')
    homepage = output / "index.html"
    template = homepage.read_text()
    marker = "<!-- published guide questions -->"
    if template.count(marker) != 1:
        raise ValueError(f"Expected one guide question list in {homepage}")
    homepage.write_text(template.replace(marker, "\n".join(groups)))


def publish_challenge_index(output: Path) -> None:
    """Fill the homepage's no-JavaScript list of challenges from the built catalog, so crawlers
    and readers without JavaScript reach every challenge page from the homepage."""
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from build_site import challenge_links_html

    homepage = output / "index.html"
    marker = "<!-- published challenge index -->"
    template = homepage.read_text()
    if template.count(marker) != 1:
        raise ValueError(f"Expected one challenge index marker in {homepage}")
    data = json.loads((output / "catalog.json").read_text())
    homepage.write_text(template.replace(marker, challenge_links_html(data)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("revision")
    args = parser.parse_args()
    stage(args.source, args.output, args.revision)
    publish_challenge_index(args.output)
    build_guides(args.source, args.output)
