"""Build the optional project and kernel-replay its own declarations."""
from pathlib import Path
import subprocess

project = Path(__file__).resolve().parent
repo = project.parents[1]
if (project / "lean-toolchain").read_bytes() != (repo / "lean-toolchain").read_bytes():
    raise SystemExit("Keep the optional and core Lean toolchains in sync.")

modules = ["MathlibVerify"]
for directory in ("MathlibProblems", "MathlibSolutions"):
    for path in sorted((project / directory).rglob("*.lean")):
        modules.append(".".join(path.relative_to(project).with_suffix("").parts))
# Unscored manuscript companions use their docs-relative Lean module names.
for path in sorted((repo / "docs/research").rglob("*.lean")):
    modules.append(".".join(path.relative_to(repo / "docs").with_suffix("").parts))
subprocess.run(["lake", "build", *("+" + name for name in modules)], cwd=project, check=True)
imports = "".join(f"import {name}\n" for name in modules)
audit = (repo / "scripts/audit-proofs.lean").read_text(encoding="utf-8")
subprocess.run(["lake", "env", "lean", "--stdin"], input=imports + audit,
               cwd=project, text=True, check=True)
