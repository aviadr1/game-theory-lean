/-
# Problem `RubiksCube/TwoEdgeSwap`

Metadata, references and status: `catalog/RubiksCube/TwoEdgeSwap.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.RubiksCube.TwoEdgeSwap.statement` (see `CONTRIBUTING.md`).
-/

import Games.RubiksCube.Rules

namespace Problems.RubiksCube.TwoEdgeSwap

open GameTheory Games.RubiksCube

/-- No sequence of face turns swaps exactly two edges (corner and edge permutation
parities are equal). -/
def statement : Prop :=
  ¬ Reachable htmMoves twoEdgeSwap

end Problems.RubiksCube.TwoEdgeSwap
