"""An optional solution may reuse a frozen core statement."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import catalog


class MathlibTrackTests(unittest.TestCase):
    def test_core_statement_with_optional_solution(self):
        entry = dict(id="Urns/Counts", status="solved", proof_track="mathlib")
        self.assertIn("import Problems.Urns.Counts", catalog.gen_verify([entry]))
        self.assertNotIn("MathlibSolutions", catalog.gen_verify([entry]))
        self.assertIn("#audit_solution MathlibSolutions.Urns.Counts.proof proves "
                      "Problems.Urns.Counts.statement", catalog.gen_verify([entry], "mathlib"))

    def test_optional_statement_and_disproof(self):
        entry = dict(id="Urns/Counts", status="disproved", statement_track="mathlib")
        self.assertNotIn("Urns.Counts", catalog.gen_verify([entry]))
        self.assertIn("#audit_solution MathlibSolutions.Urns.Counts.disproof disproves "
                      "MathlibProblems.Urns.Counts.statement", catalog.gen_verify([entry], "mathlib"))
