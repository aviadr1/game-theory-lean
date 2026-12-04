"""Publish game Markdown where it is authored, preserving links to repository sources."""
from html import escape
import posixpath
import re
import sys
from pathlib import Path
from urllib.parse import quote, unquote, urlsplit, urlunsplit

from markdown.extensions import Extension
from markdown.treeprocessors import Treeprocessor
from mkdocs.structure.files import File

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from catalog import load as load_catalog


def github_heading(text, separator):
    # Keep existing fragment links usable on both GitHub and Pages.
    return re.sub(r"[^\w -]", "", text.lower()).replace(" ", separator)


def on_config(config):
    config.mdx_configs.setdefault("toc", {})["slugify"] = github_heading
    links.root = Path(config.docs_dir).parent
    links.repo = config.repo_url.rstrip("/")
    config.markdown_extensions.append(links)
    return config


def film_directory(entries):
    lines = ["# Game films", "",
             "Watch a strategy unfold, then try the position or read the proof in its screening room.", ""]
    screenings = [entry for entry in entries if entry.get("videos")]
    for entry in screenings:
        challenge = entry["id"]
        lines.extend([f"## {challenge}", "", "<ul>"])
        for film in entry["videos"]:
            credits = ", ".join(f"@{escape(h)}" for h in film["by"])
            lines.append(f'<li><a href="{escape(film["url"], quote=True)}">{escape(film["title"])}</a>'
                         f' · {credits}</li>')
        lines.extend(["</ul>", "",
                      f'<p><a href="../../#film/{challenge}">Open the screening for {escape(entry["title"])}</a></p>', ""])
    if not screenings:
        lines.append("The first film will appear here when its catalog entry is merged.")
    return "\n".join(lines)


def on_files(files, config):
    root = Path(config.docs_dir).parent
    games = root / "Games"
    for path in sorted(games.rglob("*.md")):
        uri = "by-game/" + path.relative_to(games).as_posix()
        if files.get_file_from_path(uri):
            raise ValueError(f"Two guides share the public path {uri}")
        files.append(File.generated(config, uri, abs_src_path=str(path)))

    for file in files.documentation_pages():
        file.edit_uri = Path(file.abs_src_path).relative_to(root).as_posix()

    if files.get_file_from_path("films.md"):
        raise ValueError("The films.md guide path is reserved for catalog screenings")
    files.append(File.generated(config, "films.md", content=film_directory(load_catalog())))
    if not files.get_file_from_path("index.md"):
        files.append(File.generated(config, "index.md", content="# Guides and research questions\n"))
    links.published = {Path(f.abs_src_path): f.src_uri for f in files if f.abs_src_path}
    return files


class RepositoryLinks(Extension, Treeprocessor):
    """MkDocs handles published files. Link other local sources to their GitHub location."""

    def extendMarkdown(self, md):
        md.treeprocessors.register(self, "repo-links", 5)

    def run(self, tree):
        if self.page.file.abs_src_path is None:
            return  # The virtual index links directly to MkDocs source URIs.
        source = Path(self.page.file.abs_src_path)
        for element in tree.iter():
            attr = {"a": "href", "img": "src"}.get(element.tag)
            if not attr or attr not in element.attrib:
                continue
            url = urlsplit(element.get(attr))
            if url.scheme or url.netloc or not url.path or url.path.startswith("/"):
                continue
            target = (source.parent / unquote(url.path)).resolve()
            if target in self.published:
                path = posixpath.relpath(self.published[target], posixpath.dirname(self.page.file.src_uri))
            elif target.is_relative_to(self.root) and target.exists():
                kind = "raw" if attr == "src" else "tree" if target.is_dir() else "blob"
                path = f"{self.repo}/{kind}/main/{target.relative_to(self.root).as_posix()}"
            else:
                continue  # Let MkDocs report a broken link during the strict build.
            element.set(attr, urlunsplit(("", "", quote(path, safe="/:"), url.query, url.fragment)))


links = RepositoryLinks()


def on_page_markdown(markdown, page, config, files):
    links.page = page
