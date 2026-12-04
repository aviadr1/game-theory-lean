/-
# Problem `ConnectFour/Board6x4SecondWins`

Metadata, references and status: `catalog/ConnectFour/Board6x4SecondWins.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.ConnectFour.Board6x4SecondWins.statement` (see `CONTRIBUTING.md`).
-/

import Games.ConnectFour.Rules

namespace Problems.ConnectFour.Board6x4SecondWins

open GameTheory Games.ConnectFour

/-- Connect Four on a 6-column × 4-row board (`w = 6`, `h = 4`, `k = 4`) is a forced
second-player win (Tromp 2008). -/
def statement : Prop :=
  (game 6 4 4).SecondPlayerWins

end Problems.ConnectFour.Board6x4SecondWins
