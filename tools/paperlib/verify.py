"""Build the optional PaperLib project and kernel-replay its own declarations.

Enforces the exact same axiom allowlist (`propext`, `Classical.choice`, `Quot.sound`)
as core and `tools/mathlib`, so any transitive dependency on a PaperLib `@[megatheorem]`
axiom is rejected automatically.
"""
from pathlib import Path
import subprocess

project = Path(__file__).resolve().parent
repo = project.parents[1]
if (project / "lean-toolchain").read_bytes() != (repo / "lean-toolchain").read_bytes():
    raise SystemExit("Keep the optional PaperLib and core Lean toolchains in sync.")

modules = ["PaperLibVerify"]
for directory in ("PaperLibResearch",):
    base = project / directory
    if base.exists():
        for path in sorted(base.rglob("*.lean")):
            modules.append(".".join(path.relative_to(project).with_suffix("").parts))

subprocess.run(["lake", "build", *("+" + name for name in modules)], cwd=project, check=True)
imports = "".join(f"import {name}\n" for name in modules)
audit = (repo / "scripts/audit-proofs.lean").read_text(encoding="utf-8")
subprocess.run(["lake", "env", "lean", "--stdin"], input=imports + audit,
               cwd=project, text=True, check=True)
