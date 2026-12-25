"""Check that the Lean theorem states Left to Solve proposal 194765 word for word.

Compares the definitions and the theorem type with the statement file in docs/lefttosolve.
"""
from pathlib import Path

HERE = Path(__file__).resolve().parent
SITE = HERE.parents[1] / "lefttosolve/statements/strongly-rayleigh-sequential-truncation-monotonicity.lean"


def between(path, start, end):
    text = path.read_text(encoding="utf-8")
    first = text.index(start)
    return text[first:text.index(end, first) + len(end)]


for name, source, start, end in [
    ("definitions", "ProblemStatement.lean", "abbrev Config", "condMass μ r τ i c\n"),
    ("theorem", "MainTheorem.lean", "    ∀ (m h : ℕ), 2 ≤ m", "≤ condExp μ r τ i c₁ f"),
]:
    if between(SITE, start, end) != between(HERE / source, start, end):
        raise SystemExit(f"{name}: differs from {SITE.name}")
    print(f"{name}: identical to the statement file")
