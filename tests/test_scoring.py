"""Scoring rules from RULES.md: points, badges, ranks and the game shelf."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from catalog import game_shelf, rank, score


def entry(pid, status="solved", tier=0, category="forced-lines", literature="known", **credit):
    return {"id": pid, "status": status, "tier": tier, "category": category,
            "literature": literature, "solved_by": credit.pop("solved_by", []), **credit}


def player(entries, handle):
    return next(q for q in score(entries) if q["handle"] == handle)


class ScoringTests(unittest.TestCase):
    def test_ranks_follow_points(self):
        self.assertEqual([rank(p) for p in (0, 9, 10, 29, 30, 75, 150, 399, 400)],
                         ["♟️ Pawn", "♟️ Pawn", "♞ Knight", "♞ Knight", "♝ Bishop",
                          "♜ Rook", "♛ Queen", "♛ Queen", "♚ King"])

    def test_leaderboard_carries_rank(self):
        q = player([entry("Nim/A", tier=2, solved_by=["ann"])], "ann")
        self.assertEqual((q["points"], q["rank"]), (15, "♞ Knight"))

    def test_bluff_master_needs_three_imperfect_information_solves(self):
        two = [entry(f"Poker/P{i}", category="imperfect-information", solved_by=["ann"]) for i in range(2)]
        self.assertNotIn("bluff-master", player(two, "ann")["achievements"])
        three = two + [entry("Skull/P", category="imperfect-information", solved_by=["ann"])]
        self.assertIn("bluff-master", player(three, "ann")["achievements"])

    def test_hat_trick_needs_three_solves_in_one_game(self):
        spread = [entry(f"G{i}/P", solved_by=["ann"]) for i in range(3)]
        self.assertNotIn("hat-trick", player(spread, "ann")["achievements"])
        same = [entry(f"Nim/P{i}", solved_by=["ann"]) for i in range(3)]
        self.assertIn("hat-trick", player(same, "ann")["achievements"])

    def test_pioneer_needs_an_open_answer(self):
        self.assertNotIn("pioneer", player([entry("Nim/A", solved_by=["ann"])], "ann")["achievements"])
        self.assertIn("pioneer", player([entry("Nim/A", literature="open", solved_by=["ann"])],
                                        "ann")["achievements"])

    def test_board_cleared_when_every_formalized_problem_is_settled(self):
        board = [entry("Nim/A", solved_by=["ann"]), entry("Nim/B", status="disproved", solved_by=["bob"]),
                 entry("Nim/Idea", status="proposed")]
        self.assertIn("board-cleared", player(board, "ann")["achievements"])
        self.assertIn("board-cleared", player(board, "bob")["achievements"])
        board.append(entry("Nim/C", status="formalized"))
        self.assertNotIn("board-cleared", player(board, "ann")["achievements"])
        self.assertNotIn("board-cleared", player([entry("Hex/A", solved_by=["ann"])], "ann")["achievements"])

    def test_game_hopper_and_scout(self):
        ideas = [entry(f"G{i}/P", status="proposed", proposed_by=["ann"]) for i in range(5)]
        q = player(ideas, "ann")
        self.assertIn("game-hopper", q["achievements"])
        self.assertIn("scout", q["achievements"])
        self.assertNotIn("scout", player(ideas[:4], "ann")["achievements"])

    def test_game_shelf_counts_by_status(self):
        shelf = game_shelf([entry("Nim/A"), entry("Nim/B", status="formalized"),
                            entry("Hex/A", status="proposed")])
        self.assertEqual([(g["game"], g["settled"], g["open"], g["proposed"]) for g in shelf],
                         [("Nim", 1, 1, 0), ("Hex", 0, 0, 1)])


if __name__ == "__main__":
    unittest.main()
