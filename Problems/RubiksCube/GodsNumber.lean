/-
# Problem `RubiksCube/GodsNumber`

Metadata, references and status: `catalog/RubiksCube/GodsNumber.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.RubiksCube.GodsNumber.statement` (see `CONTRIBUTING.md`).
-/

import Games.RubiksCube.Rules

namespace Problems.RubiksCube.GodsNumber

open GameTheory Games.RubiksCube

/-- God's number is 20: every reachable position is solvable in ≤ 20 face turns
(Rokicki, Kociemba, Davidson, Dethridge 2010; ~35 CPU-years). -/
def statement : Prop :=
  DiameterAtMost htmMoves 20

end Problems.RubiksCube.GodsNumber
