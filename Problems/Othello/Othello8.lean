/-
# Problem `Othello/Othello8`

Metadata, references and status: `catalog/Othello/Othello8.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.Othello.Othello8.statement` (see `CONTRIBUTING.md`).
-/

import Games.Othello.Rules

namespace Problems.Othello.Othello8

open GameTheory Games.Othello

/-- 8×8 Othello is a draw under perfect play (Takizawa 2023, weakly solved by computer). -/
def statement : Prop :=
  (game 8).IsDraw

end Problems.Othello.Othello8
