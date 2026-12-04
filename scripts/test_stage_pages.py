import tempfile
import unittest
from pathlib import Path

from stage_pages import stage


class PagesReleaseTest(unittest.TestCase):
    def test_returning_players_get_fresh_styles_and_the_whole_game_module_chain(self):
        source = Path(__file__).resolve().parents[1] / "site"
        with tempfile.TemporaryDirectory() as temp:
            for revision in ["first", "next"]:
                output = Path(temp) / revision
                stage(source, output, revision)
                for page, resource in [
                    ("index.html", "style.css"),
                    ("games.html", "game-room.mjs"),
                    ("game-room.mjs", "./gobblet-lab.mjs"),
                    ("gobblet-lab.mjs", "./gobblet-game.mjs"),
                    ("gobblet-game.mjs", "./gobblet-policy.mjs"),
                ]:
                    with self.subTest(revision=revision, page=page, resource=resource):
                        self.assertIn(f'"{resource}?v={revision}"', (output / page).read_text())
                        self.assertTrue((output / resource).is_file())
