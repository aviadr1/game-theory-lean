"""Exercise the same Markdown-to-Pages build that runs after merge."""
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from stage_pages import build_guides, stage


class GuidePublishingTest(unittest.TestCase):
    def test_editing_one_markdown_file_updates_navigation_search_and_the_ladder(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            site = root / "site"
            game = root / "Games" / "Example"
            notes = root / "docs" / "games"
            for directory in (site, game, notes):
                directory.mkdir(parents=True)
            shutil.copytree(Path(__file__).parent, root / "scripts" / "guides")
            scripts = Path(__file__).resolve().parents[1]
            for module in ("catalog.py", "build_site.py"):
                shutil.copy(scripts / module, root / "scripts")
            shutil.copy(scripts.parent / "site/homepage.js", site)
            (root / "scripts/challenge_purposes.json").write_text("{}")
            catalog = root / "catalog" / "Example"
            catalog.mkdir(parents=True)
            (site / "index.html").write_text("<!-- published guide questions -->")
            (notes / "example.md").write_text("# A second guide\n")
            (game / "Rules.lean").write_text("-- a source link\n")
            source = game / "README.md"
            for revision, question in enumerate(["Should I pass?", "Should I call?"]):
                film = ["First screening", "Renamed screening"][revision]
                (catalog / "Opening.toml").write_text(
                    f'title = "Opening"\n[[videos]]\ntitle = "{film}"\n'
                    'url = "https://example.org/watch"\nby = ["director"]\n')
                source.write_text(f"# A new game\n\n## {question}\n\n"
                                  "[Proof](Rules.lean) · [More](../../docs/games/example.md)\n"
                                  "\n```lean\n-- ## Is this a heading?\n```\n")
                output = root / f"release-{revision}"
                stage(site, output, str(revision))
                build_guides(site, output)
                home = (output / "index.html").read_text()
                self.assertIn('data-guide-game="Example"', home)
                guide = (output / "guides/by-game/Example/index.html").read_text()
                self.assertIn("blob/main/Games/Example/Rules.lean", guide)
                self.assertIn("edit/main/Games/Example/README.md", guide)
                self.assertIn('href="../../games/example/"', guide)
                docs = json.loads((output / "guides/search/search_index.json").read_text())["docs"]
                screenings = (output / "guides/films/index.html").read_text()
                self.assertIn(f'href="https://example.org/watch">{film}</a>', screenings)
                self.assertIn("@director", screenings)
                self.assertIn('href="../../#film/Example/Opening"', screenings)
                self.assertTrue(any(film in d["text"] for d in docs))
                if revision:
                    self.assertNotIn("First screening", screenings)
                hit, = [d for d in docs if d["title"] == question]
                self.assertIn(f'href="guides/{hit["location"]}"', home)
                self.assertIn(f'id="{hit["location"].split("#")[1]}"', guide)
                self.assertNotIn("Is this a heading?", home)
                if revision:
                    self.assertNotIn("Should I pass?", home)
                    self.assertNotIn("Should I pass?", [d["title"] for d in docs])
