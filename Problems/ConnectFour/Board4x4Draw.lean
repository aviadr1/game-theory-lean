/-
# Problem `ConnectFour/Board4x4Draw`

Metadata, references and status: `catalog/ConnectFour/Board4x4Draw.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.ConnectFour.Board4x4Draw.statement` (see `CONTRIBUTING.md`).
-/

import Games.ConnectFour.Rules

namespace Problems.ConnectFour.Board4x4Draw

open GameTheory Games.ConnectFour

/-- Connect Four on a 4×4 board (`w = 4`, `h = 4`, `k = 4`) is a draw under perfect play. -/
def statement : Prop :=
  (game 4 4 4).IsDraw

end Problems.ConnectFour.Board4x4Draw
