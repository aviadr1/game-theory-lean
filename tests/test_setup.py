"""`[setup]` in a catalog entry: the challenge's own starting position in the Game room."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import catalog


def entry(**extra):
    base = next(e for e in catalog.load() if e["id"] == "Nim/Bouton")
    return {k: v for k, v in base.items() if k != "setup"} | extra


class SetupTests(unittest.TestCase):
    def test_setup_opens_the_challenge_in_the_play_room(self):
        e = entry(play="nim", setup={"prompt": "Move to a zero nim-sum.", "heaps": [3, 5, 6]})
        self.assertEqual(catalog.setup_of(e), {"game": "nim", "prompt": "Move to a zero nim-sum.", "heaps": [3, 5, 6]})
        self.assertEqual(catalog.play_url(e), "games.html?game=nim&challenge=Nim/Bouton")
        self.assertFalse([err for err in catalog.validate([e]) if "setup" in err])

    def test_research_challenge_can_omit_room_but_keeps_its_math(self):
        e = entry(math_only=True)
        del e["play"]
        def problems(row):
            return [err for err in catalog.validate([row]) if err.startswith("catalog/Nim/Bouton.toml:")]
        self.assertEqual(problems(e), [])
        self.assertIsNone(catalog.play_url(e))
        self.assertTrue(problems(e | {"setup": {"prompt": "Choose"}}))
        self.assertTrue(problems(e | {"math": ""}))
        self.assertTrue(problems(e | {"math_only": False}))

    def test_setup_needs_a_prompt_and_a_room(self):
        for bad, message in (({"heaps": [1]}, "prompt"),
                             ({"prompt": "x", "game": "nim"}, "remove `game`")):
            errors = catalog.validate([entry(play="nim", setup=bad)])
            self.assertTrue(any(message in err for err in errors), errors)
        errors = catalog.validate([entry(play="index.html#arena", setup={"prompt": "x"})])
        self.assertTrue(any("Game room id" in err for err in errors), errors)

    def test_setups_cover_every_play_this_position_link(self):
        entries = catalog.load()
        setups = catalog.challenge_setups(entries)
        for e in entries:
            if e["id"] in setups:
                self.assertEqual(catalog.play_url(e), f"games.html?game={setups[e['id']]['game']}&challenge={e['id']}")


if __name__ == "__main__":
    unittest.main()
