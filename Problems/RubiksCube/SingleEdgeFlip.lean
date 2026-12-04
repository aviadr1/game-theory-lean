/-
# Problem `RubiksCube/SingleEdgeFlip`

Metadata, references and status: `catalog/RubiksCube/SingleEdgeFlip.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.RubiksCube.SingleEdgeFlip.statement` (see `CONTRIBUTING.md`).
-/

import Games.RubiksCube.Rules

namespace Problems.RubiksCube.SingleEdgeFlip

open GameTheory Games.RubiksCube

/-- No sequence of face turns flips a single edge in place (edge-orientation parity). -/
def statement : Prop :=
  ¬ Reachable htmMoves singleEdgeFlip

end Problems.RubiksCube.SingleEdgeFlip
