"""Provenance read from git: when challenges were proposed, formalized and solved."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import catalog


@unittest.skipUnless(catalog.git_lines("rev-parse", "--is-shallow-repository") == ["false"],
                     "needs full git history (CI checkouts are shallow)")
class HistoryTests(unittest.TestCase):
    def test_worked_example_has_its_merge(self):
        mod4 = catalog.history()["SubtractionGame/Mod4"]
        for stage in ("proposed", "formalized", "solved", "updated"):
            self.assertIn(stage, mod4)
        self.assertEqual(mod4["solved"]["pr"], 2)
        self.assertLessEqual(mod4["proposed"]["time"], mod4["updated"]["time"])

    def test_open_problem_is_not_solved(self):
        self.assertNotIn("solved", catalog.history()["Chess/Value"])

    def test_activity_is_newest_first(self):
        times = [a["time"] for a in catalog.activity(catalog.load())]
        self.assertEqual(times, sorted(times, reverse=True))


if __name__ == "__main__":
    unittest.main()
