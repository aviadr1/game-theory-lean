"""The generated site: one page and agent brief per challenge, a JSON API and a sitemap."""
from html import unescape
from html.parser import HTMLParser
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import build_site  # noqa: E402
import catalog  # noqa: E402


class Links(HTMLParser):
    def __init__(self):
        super().__init__()
        self.links = []

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        for key in ("href", "src"):
            if a.get(key):
                self.links.append(a[key])


class BuildSiteTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = Path(tempfile.mkdtemp())
        cls.out = cls.tmp / "site"
        shutil.copytree(ROOT / "site", cls.out, ignore=shutil.ignore_patterns("c", "api", "catalog"))
        assert build_site.build(cls.out) == 0
        cls.entries = catalog.load()

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.tmp)

    def test_every_challenge_has_a_page_and_a_brief(self):
        for e in self.entries:
            folder = self.out / "c" / e["id"]
            page = (folder / "index.html").read_text(encoding="utf-8")
            self.assertIn(f'rel="canonical" href="{catalog.SITE}c/{e["id"]}/"', page)
            brief = (folder / "agent.txt").read_text(encoding="utf-8")
            self.assertIn(f"challenge: {e['id']}", brief)
            if e["status"] != "proposed":
                self.assertIn("def statement", brief, e["id"])

    def test_local_links_resolve(self):
        pages = [self.out / "c" / "index.html"] + [self.out / "c" / e["id"] / "index.html" for e in self.entries]
        for page in pages:
            parser = Links()
            parser.feed(page.read_text(encoding="utf-8"))
            for href in parser.links:
                if href.startswith(("http://", "https://", "#", "mailto:")):
                    continue
                target = (page.parent / href.split("?")[0].split("#")[0]).resolve()
                self.assertTrue(target.exists(), f"{page.relative_to(self.out)} links to missing {href}")

    def test_api_matches_the_catalog(self):
        api = json.loads((self.out / "api" / "challenges.json").read_text(encoding="utf-8"))
        self.assertEqual({c["id"] for c in api["challenges"]}, {e["id"] for e in self.entries})
        solved = json.loads((self.out / "api" / "solved.json").read_text(encoding="utf-8"))["solved"]
        self.assertEqual({s["id"] for s in solved},
                         {e["id"] for e in self.entries if e["status"] in ("solved", "disproved")})
        for s in solved:
            self.assertTrue((ROOT / s["solution"].removeprefix(catalog.REPOSITORY + "/blob/main/")).exists())
        index = json.loads((self.out / "api" / "index.json").read_text(encoding="utf-8"))
        for url in index["endpoints"].values():
            self.assertTrue((self.out / url.removeprefix(catalog.SITE)).exists(), url)

    def test_dependency_links_in_pages_briefs_and_api(self):
        upstream, downstream = [e["id"] for e in self.entries if e["status"] == "solved"][:2]
        with tempfile.TemporaryDirectory() as tmp, patch.object(
            build_site.proof_dependencies, "extract", return_value={downstream: [upstream], upstream: []}
        ):
            out = Path(tmp)
            self.assertEqual(build_site.build(out, with_dependencies=True), 0)
            for name in ("challenges", "solved"):
                rows = {r["id"]: r for r in json.loads((out / "api" / f"{name}.json").read_text())[name]}
                self.assertEqual(rows[upstream]["used_by"], [downstream])
                self.assertEqual(rows[downstream]["uses"], [upstream])
            for pid, related, label in ((upstream, downstream, "Used by"), (downstream, upstream, "Uses")):
                folder = out / "c" / pid
                self.assertIn(f'<h2>{label}</h2>', (folder / "index.html").read_text())
                self.assertIn(f'href="../../../c/{related}/"', (folder / "index.html").read_text())
                self.assertIn(f"## {label}\n- {related}", (folder / "agent.txt").read_text())

    def test_program_routes_and_backlinks(self):
        programs = json.loads((self.out / "api/programs.json").read_text())["programs"]
        index = (self.out / "programs/index.html").read_text()
        for slug, program in programs.items():
            self.assertIn(f'id="{slug}"', index)
            links = [f'href="../c/{pid}/"' for pid in program["results"]]
            section = index.split(f'id="{slug}"', 1)[1].split("</section>", 1)[0]
            self.assertEqual([section.index(link) for link in links], sorted(section.index(link) for link in links))
            for pid in program["results"]:
                self.assertIn(f'programs/#{slug}', (self.out / "c" / pid / "agent.txt").read_text())
                self.assertIn(f'programs/#{slug}', (self.out / "c" / pid / "index.html").read_text())

    def test_llms_txt_indexes_every_challenge(self):
        llms = (self.out / "llms.txt").read_text(encoding="utf-8")
        self.assertTrue(llms.startswith("# Game Theory Lean\n\n> "), "llms.txt: H1, then a blockquote summary")
        for e in self.entries:
            self.assertIn(f"]({catalog.SITE}c/{e['id']}/)", llms)
        full = (self.out / "llms-full.txt").read_text(encoding="utf-8")
        for e in self.entries:
            self.assertIn(f"challenge: {e['id']}\n", full)

    def test_pages_carry_valid_structured_data_and_raster_previews(self):
        import re
        pages = [self.out / "c" / "index.html"] + [self.out / "c" / e["id"] / "index.html" for e in self.entries]
        for page in pages:
            html = page.read_text(encoding="utf-8")
            blocks = re.findall(r'<script type="application/ld\+json">(.*?)</script>', html, re.S)
            self.assertEqual(len(blocks), 1, page)
            data = json.loads(blocks[0])
            self.assertEqual(data["@context"], "https://schema.org")
            image = re.search(r'<meta property="og:image" content="([^"]+)"', html)[1]
            self.assertFalse(image.endswith(".svg"), f"{page}: social previews need a raster image")
            description = unescape(re.search(r'<meta name="description" content="([^"]*)"', html)[1])
            self.assertLessEqual(len(description), 160, page)
        for e in self.entries:
            html = (self.out / "c" / e["id"] / "index.html").read_text(encoding="utf-8")
            graph = json.loads(re.search(r'application/ld\+json">(.*?)</script>', html, re.S)[1])["@graph"]
            answered = "acceptedAnswer" in graph[0]["mainEntity"]
            self.assertEqual(answered, e["status"] in ("solved", "disproved"), e["id"])

    def test_homepage_lists_every_challenge_without_javascript(self):
        import stage_pages
        staged = self.tmp / "staged"
        stage_pages.stage(self.out, staged, "test")
        stage_pages.publish_challenge_index(staged)
        home = (staged / "index.html").read_text(encoding="utf-8")
        for e in self.entries:
            self.assertIn(f'href="c/{e["id"]}/"', home)

    def test_sitemap_lists_every_page(self):
        sitemap = (self.out / "sitemap.xml").read_text(encoding="utf-8")
        for e in self.entries:
            self.assertIn(f"<loc>{catalog.SITE}c/{e['id']}/</loc>", sitemap)


if __name__ == "__main__":
    unittest.main()
