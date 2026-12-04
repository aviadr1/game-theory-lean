/-
# Problem `MatrixClassics/MatchingPenniesEquilibrium`

Metadata, references and status: `catalog/MatrixClassics/MatchingPenniesEquilibrium.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.MatrixClassics.MatchingPenniesEquilibrium.statement` (see `CONTRIBUTING.md`).
-/

import Games.MatrixClassics.Rules

namespace Problems.MatrixClassics.MatchingPenniesEquilibrium

open GameTheory Games.MatrixClassics

/-- Uniform mixing `(1/2, 1/2)` by both players is a Nash equilibrium of Matching Pennies. -/
def statement : Prop :=
  matchingPennies.IsEquilibrium (Mixed.uniform 2) (Mixed.uniform 2)

end Problems.MatrixClassics.MatchingPenniesEquilibrium
