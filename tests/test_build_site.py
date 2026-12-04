"""The generated site: one page and agent brief per challenge, a JSON API and a sitemap."""
from html.parser import HTMLParser
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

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
            self.assertTrue((ROOT / "Solutions" / f"{s['id']}.lean").exists())
        index = json.loads((self.out / "api" / "index.json").read_text(encoding="utf-8"))
        for url in index["endpoints"].values():
            self.assertTrue((self.out / url.removeprefix(catalog.SITE)).exists(), url)

    def test_sitemap_lists_every_page(self):
        sitemap = (self.out / "sitemap.xml").read_text(encoding="utf-8")
        for e in self.entries:
            self.assertIn(f"<loc>{catalog.SITE}c/{e['id']}/</loc>", sitemap)


if __name__ == "__main__":
    unittest.main()
