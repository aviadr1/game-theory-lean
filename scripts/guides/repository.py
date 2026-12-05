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
from build_site import SITE_URL, game_name, page as site_page, people
from catalog import load as load_catalog, youtube_id


def github_heading(text, separator):
    # Keep existing fragment links usable on both GitHub and Pages.
    return re.sub(r"[^\w -]", "", text.lower()).replace(" ", separator)


def on_startup(command, dirty):
    global standalone_preview
    standalone_preview = command == "serve"


def on_config(config):
    config.mdx_configs.setdefault("toc", {})["slugify"] = github_heading
    links.root = Path(config.docs_dir).parent
    links.repo = config.repo_url.rstrip("/")
    config.markdown_extensions.append(links)
    return config


FILM_INTRO = "Watch a winning strategy unfold, then explore the proof behind it."


def film_card(video, art):
    video_id = youtube_id(video["url"])
    poster = f"https://i.ytimg.com/vi/{video_id}/maxresdefault.jpg" if video_id else art
    return f'''<article class="film-card">
<a class="film-watch" data-youtube-id="{video_id or ''}" href="{escape(video["url"])}">
<span class="film-poster"><img src="{poster}" data-fallback="{art}" alt="" width="1280" height="720">
<span class="film-play" aria-hidden="true">▶ Watch</span></span>
<span class="film-title">{escape(video["title"])}</span></a>
<small>Video by {people(video["by"])}</small></article>'''


def film_directory(entries, site_root, asset_root):
    lines = ['title: Videos', '',
             '<header class="film-marquee"><h1 id="game-videos">Videos</h1>',
             f'<p>{FILM_INTRO}</p>',
             '<div class="video-toolbar"><label class="video-search-wrap"><span class="sr">Search videos</span>',
             '<input id="dir-video-search" type="search" placeholder="Search videos by game, title, or creator…" autocomplete="off"></label>',
             f'<div class="section-head-links"><a class="textlink" href="{site_root}contribute.html#contribute-video">Contribute a video →</a>',
             '<a class="textlink" href="../">Search all guides →</a></div></div></header>']
    screenings = [entry for entry in entries if entry.get("videos")]
    for entry in screenings:
        challenge = escape(entry["id"])
        art = f"{asset_root}catalog/{challenge}.svg"
        cards = "".join(film_card(video, art) for video in entry["videos"])
        name = escape(game_name(entry["id"].split("/")[0]))
        lines.extend([f'<section class="film-collection" id="{github_heading(challenge, "-")}">',
                      f'<h2>{name}</h2><p>{escape(entry["title"])}</p>',
                      f'<div class="film-cards">{cards}</div>',
                      f'<div class="cp-actions"><a class="btn btn-sm" href="{site_root}c/{challenge}/">Explore the challenge</a>',
                      f'<a class="btn btn-sm" href="{site_root}#film/{challenge}">Watch on homepage</a></div></section>'])
    if not screenings:
        lines.append("<p>The first video will appear here when its catalog entry is merged.</p>")
    return "\n".join(lines)


def on_post_page(output, page, config):
    if page.file.src_uri == "films.md":
        asset_root = "../tabletop/" if standalone_preview else "../../"
        body = page.content + f'<script type="module" src="{asset_root}film-directory.mjs"></script>'
        return site_page("Videos", FILM_INTRO, 2, "guides/films/", body,
                         site_root=SITE_URL if standalone_preview else None, asset_root=asset_root)
    return output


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
    entries = load_catalog()
    site_root = asset_root = "../../"
    if standalone_preview:
        # The MkDocs dev server only serves files below /guides/. Mount the native theme here too.
        site_root, asset_root = SITE_URL, "../tabletop/"
        site = root / "site"
        assets = [site / name for name in ("style.css", "drip-base.css", "challenge-page.css",
                                            "films.mjs", "film-directory.mjs")]
        assets.extend((site / "fonts").glob("*.woff2"))
        for path in assets:
            files.append(File.generated(config, "tabletop/" + path.relative_to(site).as_posix(), abs_src_path=str(path)))
        for entry in entries:
            if entry.get("videos"):
                art = "catalog/" + entry["id"] + ".svg"
                files.append(File.generated(config, "tabletop/" + art, abs_src_path=str(root / art)))
    films = film_directory(entries, site_root, asset_root)
    files.append(File.generated(config, "films.md", content=films))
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
