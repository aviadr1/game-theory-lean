"""Integration test against compiled Lean terms, including proof golf and private helpers."""
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1] / "scripts"
sys.path.insert(0, str(SCRIPTS))
import catalog
import proof_dependencies


@unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "Lean toolchain required")
class DependencyTest(unittest.TestCase):
    def test_composition_and_golf(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean-toolchain").write_text((catalog.ROOT / "lean-toolchain").read_text())
            (root / "lakefile.toml").write_text('name = "fixture"\n[[lean_lib]]\nname = "Solutions"\n')
            (root / "scripts").mkdir()
            shutil.copyfile(SCRIPTS / "proof-dependencies.lean", root / "scripts/proof-dependencies.lean")
            source = root / "Solutions/Test"
            source.mkdir(parents=True)
            fixtures = {
                "First": ("", "public theorem proof : True := True.intro"),
                "Unused": ("", "public theorem proof : True := True.intro"),
                "Middle": ("import Solutions.Test.First\nimport Solutions.Test.Unused",
                           "private theorem helper : True ∧ True := ⟨Solutions.Test.First.proof, Solutions.Test.First.proof⟩\n"
                           "public theorem disproof : ¬ (¬ True) := fun h => h helper.1"),
                "Last": ("import Solutions.Test.Middle", "public theorem proof : ¬ (¬ True) := Solutions.Test.Middle.disproof"),
            }
            def write(name, imports, declarations):
                (source / f"{name}.lean").write_text(
                    f"module\n{imports}\nnamespace Solutions.Test.{name}\n{declarations}\n")
            for name, (imports, declarations) in fixtures.items():
                write(name, imports, declarations)
            entries = [{"id": f"Test/{name}", "status": "disproved" if name == "Middle" else "solved"}
                       for name in fixtures]
            def index():
                with patch.object(catalog, "ROOT", root):
                    proof_dependencies.attach(entries, proof_dependencies.extract(entries))
                return {e["id"]: (e["uses"], e["used_by"]) for e in entries}
            graph = index()
            self.assertEqual(graph, {
                "Test/First": ([], ["Test/Middle"]), "Test/Unused": ([], []),
                "Test/Middle": (["Test/First"], ["Test/Last"]), "Test/Last": (["Test/Middle"], []),
            })
            write("Middle", fixtures["Middle"][0], "public theorem disproof : ¬ (¬ True) := fun h => h True.intro")
            golf = index()
            self.assertEqual(golf["Test/First"], ([], []))
            self.assertEqual(golf["Test/Middle"], ([], ["Test/Last"]))
