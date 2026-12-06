"""Research programs group existing results without changing their proof status or game credit."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import catalog


class ResearchDirectoryTests(unittest.TestCase):
    def test_validate_references_and_unique_results(self):
        ids = {"Nim/One", "Counts/Two"}
        directory = {"theory_topics": ["Counts"], "programs": {"counting": {
            "title": "Counting", "description": "Count positions", "results": ["Counts/Two", "Nim/One"]
        }}}
        self.assertEqual(catalog.research_errors(directory, ids), [])
        directory["programs"]["counting"]["results"] = ["Nim/One", "Nim/One"]
        self.assertTrue(any("repeats" in e for e in catalog.research_errors(directory, ids)))
        directory["programs"]["counting"]["results"] = ["Other/Missing"]
        self.assertTrue(any("existing result" in e for e in catalog.research_errors(directory, ids)))

    def test_theory_points_do_not_award_game_badges(self):
        topics = ["One", "Two", "Three", "Four", "Five"]
        entries = [
            {"id": f"{topic}/{name}", "status": "solved", "tier": 0, "category": "combinatorics",
             "literature": "known", "solved_by": ["solver"]}
            for topic in topics for name in ["A", "B", "C"]
        ]
        with patch.object(catalog, "research_directory", return_value={"theory_topics": topics}):
            player, = catalog.score(entries)
            self.assertEqual(player["points"], 15 * catalog.POINTS_SOLVE[0])
            self.assertFalse({"game-hopper", "hat-trick", "board-cleared"} & set(player["achievements"]))
            self.assertEqual(catalog.game_shelf(entries), [])
            self.assertEqual(len(catalog.game_shelf(entries, theories=True)), 5)
