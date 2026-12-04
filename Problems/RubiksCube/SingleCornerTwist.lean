/-
# Problem `RubiksCube/SingleCornerTwist`

Metadata, references and status: `catalog/RubiksCube/SingleCornerTwist.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.RubiksCube.SingleCornerTwist.statement` (see `CONTRIBUTING.md`).
-/

import Games.RubiksCube.Rules

namespace Problems.RubiksCube.SingleCornerTwist

open GameTheory Games.RubiksCube

/-- No sequence of face turns twists a single corner in place (corner twist ≡ 0 mod 3). -/
def statement : Prop :=
  ¬ Reachable htmMoves singleCornerTwist

end Problems.RubiksCube.SingleCornerTwist
