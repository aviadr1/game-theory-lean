#!/usr/bin/env python3
"""Build the package, then ask Lean to audit the declarations in every proof module."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LIBRARIES = ("GameTheory", "Games", "Problems", "Solutions")


def modules():
    for library in LIBRARIES:
        root = ROOT / library
        for path in [root.with_suffix(".lean"), *sorted(root.rglob("*.lean"))]:
            if path.is_file():
                yield ".".join(path.relative_to(ROOT).with_suffix("").parts)


def verify():
    sources = list(modules())
    # Include the package defaults (e.g. generated solution checks) and every
    # source file, including modules nobody has added to an import list yet.
    targets = ["@game-theory-lean", *("+" + name for name in sources)]
    subprocess.run(["lake", "--wfail", "build", *targets], cwd=ROOT, check=True)
    imports = "".join(f"import {name}\n" for name in sources)
    audit = (ROOT / "scripts" / "audit-proofs.lean").read_text()
    subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=ROOT, input=imports + audit, text=True, check=True,
    )


if __name__ == "__main__":
    try:
        verify()
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
