#!/usr/bin/env python3
"""Unit tests for Lean CI planning, dependency-graph selection, shard packing, and replay batching."""

from __future__ import annotations

import importlib.util
from pathlib import Path
import sys
import unittest

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import ci_plan  # noqa: E402


def _load_verify_proofs():
    spec = importlib.util.spec_from_file_location("verify_proofs", SCRIPT_DIR / "verify-proofs.py")
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


verify_proofs = _load_verify_proofs()


class TestModuleGraphAndBatching(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.graph = ci_plan.ModuleGraph(ci_plan.ROOT)

    def test_discovers_core_and_game_modules(self) -> None:
        self.assertIn("GameTheory.Forcing", self.graph.paths)
        self.assertIn("Games.GobbletGobblers.LowerBound.Layer3A", self.graph.paths)
        self.assertIn("Solutions.MNK.TicTacToeDraw", self.graph.paths)
        self.assertIn("Problems.Nim.Bouton", self.graph.paths)

    def test_comment_stripping_preserves_imports(self) -> None:
        src = "/- nested /- comment -/ import Fake.A -/\n-- import Fake.B\nimport Real.Mod\n"
        cleaned = ci_plan.strip_lean_comments(src)
        self.assertEqual(ci_plan.IMPORT_RE.findall(cleaned), ["Real.Mod"])

    def test_convex_replay_batches_partition_and_convexity(self) -> None:
        for workers in (1, 2, 4, 8):
            batches = self.graph.convex_replay_batches(self.graph.modules, workers=workers)
            flat = [m for b in batches for m in b]
            self.assertEqual(len(flat), len(self.graph.modules))
            self.assertEqual(set(flat), set(self.graph.modules))
            for b in batches:
                self.assertTrue(self.graph.is_convex(set(b)), f"Batch not convex: {b}")
        # Heavy modules must be isolated as singletons for parallel scheduling.
        batches4 = self.graph.convex_replay_batches(self.graph.modules, workers=4)
        self.assertIn(["Games.GobbletGobblers.LowerBound.Layer1"], batches4)
        self.assertIn(["Games.GobbletGobblers.LowerBound.Layer3A"], batches4)
        self.assertIn(["Solutions.MNK.TicTacToeDraw"], batches4)

    def test_verify_checks_extraction_covers_all_verify_lines(self) -> None:
        # Full selection must extract every #audit_statement and #audit_solution in Verify.lean.
        imports, lines = verify_proofs.extract_verify_checks(ci_plan.ROOT, set(self.graph.modules))
        raw_verify = (ci_plan.ROOT / "Verify.lean").read_text(encoding="utf-8").splitlines()
        expected = [
            ln.strip()
            for ln in raw_verify
            if ln.strip().startswith(("#audit_statement ", "#audit_solution "))
        ]
        self.assertEqual(lines, expected)
        self.assertIn("Solutions.GobbletGobblers.OptimalWinPly", imports)
        self.assertIn("Problems.Nim.Bouton", imports)

    def test_verify_checks_extraction_is_scoped_to_selected_modules(self) -> None:
        imports, lines = verify_proofs.extract_verify_checks(
            ci_plan.ROOT, {"Solutions.MNK.TicTacToeDraw"}
        )
        self.assertEqual(
            lines,
            ["#audit_solution Solutions.MNK.TicTacToeDraw.proof proves Problems.MNK.TicTacToeDraw.statement"],
        )
        self.assertEqual(set(imports), {"Problems.MNK.TicTacToeDraw", "Solutions.MNK.TicTacToeDraw"})


class TestCiPlanSelection(unittest.TestCase):
    def test_docs_and_site_only_pr_skips_lean_and_catalog(self) -> None:
        plan = ci_plan.plan_ci(
            event_name="pull_request",
            changed_files=["README.md", "site/style.css", "site/homepage.js"],
            collection_complete=True,
        )
        self.assertFalse(plan["planned_lanes"]["lean"])
        self.assertFalse(plan["planned_lanes"]["catalog"])
        self.assertFalse(plan["planned_lanes"]["statement_freeze"])
        self.assertFalse(plan["planned_lanes"]["ci_tests"])
        self.assertEqual(plan["lean_mode"], "none")
        self.assertEqual(plan["lean_shards"], [])

    def test_proposed_catalog_only_runs_catalog_and_skips_lean(self) -> None:
        plan = ci_plan.plan_ci(
            event_name="pull_request",
            changed_files=["catalog/Chess/Value.toml", "PROBLEMS.md"],
            collection_complete=True,
        )
        self.assertTrue(plan["planned_lanes"]["catalog"])
        self.assertFalse(plan["planned_lanes"]["lean"])
        self.assertFalse(plan["planned_lanes"]["statement_freeze"])

    def test_site_builder_change_runs_the_catalog_lane(self) -> None:
        plan = ci_plan.plan_ci(
            event_name="pull_request",
            changed_files=["scripts/build_site.py"],
            collection_complete=True,
        )
        self.assertTrue(plan["planned_lanes"]["catalog"])
        self.assertFalse(plan["planned_lanes"]["lean"])

    def test_single_solution_pr_selects_only_affected_game(self) -> None:
        plan = ci_plan.plan_ci(
            event_name="pull_request",
            changed_files=[
                "Solutions/SubtractionGame/Mod4.lean",
                "catalog/SubtractionGame/Mod4.toml",
                "Verify.lean",
                "PROBLEMS.md",
            ],
            collection_complete=True,
        )
        self.assertTrue(plan["planned_lanes"]["catalog"])
        self.assertTrue(plan["planned_lanes"]["lean"])
        self.assertFalse(plan["planned_lanes"]["statement_freeze"])
        self.assertEqual(plan["lean_mode"], "selective")
        self.assertEqual(
            plan["selected_lean_modules"],
            ["Problems.SubtractionGame.Mod4", "Solutions.SubtractionGame.Mod4"],
        )
        self.assertEqual(len(plan["lean_shards"]), 1)
        self.assertEqual(plan["lean_shards"][0]["id"], "subtraction-game")

    def test_game_rules_change_propagates_to_problems_only(self) -> None:
        plan = ci_plan.plan_ci(
            event_name="pull_request",
            changed_files=["Games/Othello/Rules.lean"],
            collection_complete=True,
        )
        self.assertEqual(plan["lean_mode"], "selective")
        self.assertEqual(
            plan["selected_lean_modules"],
            [
                "Games.Othello.Rules",
                "Problems.Othello.Othello4",
                "Problems.Othello.Othello6",
                "Problems.Othello.Othello8",
            ],
        )
        self.assertEqual(len(plan["lean_shards"]), 1)

    def test_gobblet_layer7_edit_skips_earlier_layers(self) -> None:
        plan = ci_plan.plan_ci(
            event_name="pull_request",
            changed_files=["Games/GobbletGobblers/LowerBound/Layer7.lean"],
            collection_complete=True,
        )
        self.assertEqual(plan["lean_mode"], "selective")
        self.assertEqual(
            plan["selected_lean_modules"],
            [
                "Games.GobbletGobblers.LowerBound",
                "Games.GobbletGobblers.LowerBound.Layer7",
                "Solutions.GobbletGobblers.OptimalWinPly",
            ],
        )
        self.assertNotIn("Games.GobbletGobblers.LowerBound.Layer1", plan["selected_lean_modules"])

    def test_forcing_edit_skips_gobblet_gobblers_and_coup(self) -> None:
        plan = ci_plan.plan_ci(
            event_name="pull_request",
            changed_files=["GameTheory/Forcing.lean"],
            collection_complete=True,
        )
        self.assertEqual(plan["lean_mode"], "selective")
        self.assertIn("GameTheory.Forcing", plan["selected_lean_modules"])
        self.assertIn("GameTheory.Solver", plan["selected_lean_modules"])
        self.assertIn("Solutions.MNK.TicTacToeDraw", plan["selected_lean_modules"])
        self.assertNotIn("Games.GobbletGobblers.Rules", plan["selected_lean_modules"])
        self.assertNotIn("Games.Coup.Endgame", plan["selected_lean_modules"])

    def test_problems_edit_enables_statement_freeze(self) -> None:
        plan = ci_plan.plan_ci(
            event_name="pull_request",
            changed_files=["Problems/Nim/Bouton.lean"],
            collection_complete=True,
        )
        self.assertTrue(plan["planned_lanes"]["statement_freeze"])
        self.assertTrue(plan["planned_lanes"]["catalog"])
        self.assertTrue(plan["planned_lanes"]["lean"])
        self.assertEqual(plan["selected_lean_modules"], ["Problems.Nim.Bouton"])

    def test_global_input_triggers_full_sharded_run(self) -> None:
        graph = ci_plan.ModuleGraph(ci_plan.ROOT)
        plan = ci_plan.plan_ci(
            event_name="pull_request",
            changed_files=["lean-toolchain"],
            collection_complete=True,
        )
        self.assertEqual(plan["lean_mode"], "full")
        self.assertEqual(len(plan["selected_lean_modules"]), plan["total_lean_modules"])
        # Full run splits GobbletGobblers from core & other games into parallel shards.
        shard_ids = [s["id"] for s in plan["lean_shards"]]
        self.assertGreaterEqual(len(shard_ids), 2)
        self.assertIn("gobblet-gobblers", shard_ids)
        self.assertIn("core-and-games", shard_ids)
        flat = [m for s in plan["lean_shards"] for m in s["modules"]]
        expected_non_agg = [m for m in plan["selected_lean_modules"] if m != "Games"]
        self.assertEqual(len(flat), len(expected_non_agg))
        self.assertEqual(set(flat), set(expected_non_agg))
        # Every import listed in Games.lean must be verified across the shards.
        self.assertTrue(graph.imports["Games"].issubset(set(flat)))
        # Non-gobblet shards must NEVER transitively import any GobbletGobblers module.
        for other_shard in plan["lean_shards"]:
            if other_shard["id"] == "gobblet-gobblers":
                continue
            for mod in other_shard["modules"]:
                deps = {mod} | graph.trans_imports[mod]
                leaked = [d for d in deps if "GobbletGobblers" in d]
                self.assertEqual(leaked, [], f"{mod} leaked GobbletGobblers deps into {other_shard['id']}: {leaked}")

    def test_deleted_lean_file_and_manual_verify_edit_fall_back_to_full(self) -> None:
        p_del = ci_plan.plan_ci(
            event_name="pull_request",
            changed_files=["Games/NonExistent/Old.lean"],
            collection_complete=True,
        )
        self.assertEqual(p_del["lean_mode"], "full")

        p_ver = ci_plan.plan_ci(
            event_name="pull_request",
            changed_files=["Verify.lean"],
            collection_complete=True,
        )
        self.assertEqual(p_ver["lean_mode"], "full")

    def test_incomplete_pr_collection_falls_back_conservatively(self) -> None:
        plan = ci_plan.plan_ci(
            event_name="pull_request",
            changed_files=["README.md"],
            collection_complete=False,
        )
        self.assertTrue(plan["fallback"])
        self.assertFalse(plan["allow_reuse"])
        self.assertEqual(plan["lean_mode"], "full")
        self.assertTrue(all(plan["planned_lanes"].values()))

    def test_push_to_main_runs_full_and_disables_statement_freeze(self) -> None:
        plan = ci_plan.plan_ci(
            event_name="push",
            changed_files=["README.md"],
            collection_complete=True,
        )
        self.assertFalse(plan["planned_lanes"]["statement_freeze"])
        self.assertTrue(plan["planned_lanes"]["catalog"])
        self.assertTrue(plan["planned_lanes"]["ci_tests"])
        self.assertTrue(plan["planned_lanes"]["lean"])
        self.assertTrue(plan["allow_reuse"])
        self.assertEqual(plan["lean_mode"], "full")
        self.assertTrue(plan["lean_context"].startswith("full:"))

    def test_work_selection_schema_and_reuse_filtering(self) -> None:
        plan = ci_plan.plan_ci(
            event_name="pull_request",
            changed_files=["lean-toolchain"],
            collection_complete=True,
        )
        first_id = plan["lean_shards"][0]["id"]
        ws, pending = ci_plan.build_work_selection(
            plan=plan,
            admitted_lanes={"catalog": False, "statement_freeze": False, "ci_tests": False, "lean": True},
            catalog_reused={},
            catalog_receipt="",
            ci_tests_reused={},
            ci_tests_receipt="",
            lean_reused={first_id: True},
            lean_receipt="Validated inputs abcdef123456",
            run_id=42,
            run_attempt=1,
            head_sha="a" * 40,
            input_identity="test-merge",
        )
        self.assertEqual(ws["schema_version"], "ci-esta/work-selection/v1")
        self.assertFalse(ws["fallback"])
        names = [d["name"] for d in ws["decisions"]]
        self.assertEqual(len(names), len(set(names)))
        reused_items = [d for d in ws["decisions"] if d["decision"] == "reused"]
        self.assertEqual(len(reused_items), 1)
        self.assertEqual(reused_items[0]["receipt"], "Validated inputs abcdef123456")
        self.assertEqual([s["id"] for s in pending], [s["id"] for s in plan["lean_shards"][1:]])

    def test_scoring_tests_trigger_catalog_and_skip_lean(self) -> None:
        plan = ci_plan.plan_ci(
            event_name="pull_request",
            changed_files=["tests/test_scoring.py"],
            collection_complete=True,
        )
        self.assertEqual(
            plan["planned_lanes"],
            {"catalog": True, "statement_freeze": False, "ci_tests": False, "lean": False},
        )
        self.assertEqual(plan["lean_mode"], "none")

    def test_new_game_with_games_and_verify_aggregators_stays_isolated(self) -> None:
        plan = ci_plan.plan_ci(
            event_name="pull_request",
            changed_files=[
                "Games/Hex/Rules.lean",
                "Problems/Hex/Board3x3Win.lean",
                "Games.lean",
                "Verify.lean",
                "catalog/Hex/Board3x3Win.toml",
                "PROBLEMS.md",
            ],
            collection_complete=True,
        )
        self.assertEqual(plan["lean_mode"], "selective")
        selected = plan["selected_lean_modules"]
        # Every Hex module that depends on the rules is rebuilt, and nothing outside Hex is.
        # (The exact list grows as Hex problems are added to the catalog.)
        self.assertTrue({"Games.Hex.Rules", "Problems.Hex.Board3x3Win"} <= set(selected))
        self.assertTrue(all(m.split(".")[1] == "Hex" for m in selected), selected)
        self.assertEqual([s["id"] for s in plan["lean_shards"]], ["hex"])
        self.assertTrue(plan["planned_lanes"]["catalog"])
        self.assertTrue(plan["planned_lanes"]["statement_freeze"])
        self.assertFalse(plan["planned_lanes"]["ci_tests"])

    def test_standalone_foundation_module_with_aggregator_skips_unrelated_games(self) -> None:
        plan = ci_plan.plan_ci(
            event_name="pull_request",
            changed_files=["GameTheory/Rational.lean", "GameTheory.lean"],
            collection_complete=True,
        )
        self.assertEqual(plan["lean_mode"], "selective")
        self.assertIn("GameTheory.Rational", plan["selected_lean_modules"])
        self.assertFalse(any("GobbletGobblers" in m for m in plan["selected_lean_modules"]))
        self.assertFalse(any("Coup" in m for m in plan["selected_lean_modules"]))

    def test_lone_aggregator_edit_falls_back_to_full(self) -> None:
        for agg in ("Games.lean", "GameTheory.lean"):
            plan = ci_plan.plan_ci(
                event_name="pull_request",
                changed_files=[agg],
                collection_complete=True,
            )
            self.assertEqual(plan["lean_mode"], "full", f"expected full fallback for lone {agg}")

    def test_site_playground_and_docs_skip_all_proofs_and_tests(self) -> None:
        plan = ci_plan.plan_ci(
            event_name="pull_request",
            changed_files=[
                "site/index.html",
                "site/game-room.mjs",
                "site/style.css",
                "README.md",
                "JOIN.md",
                "AGENTS.md",
                "RULES.md",
            ],
            collection_complete=True,
        )
        self.assertEqual(
            plan["planned_lanes"],
            {"catalog": False, "statement_freeze": False, "ci_tests": False, "lean": False},
        )
        self.assertEqual(plan["lean_mode"], "none")
        self.assertEqual(plan["selected_lean_modules"], [])


if __name__ == "__main__":
    unittest.main()
