/-
# Problem `Othello/Othello4`

Metadata, references and status: `catalog/Othello/Othello4.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.Othello.Othello4.statement` (see `CONTRIBUTING.md`).
-/

import Games.Othello.Rules

namespace Problems.Othello.Othello4

open GameTheory Games.Othello

/-- 4×4 Othello is a win for the second player (white). -/
def statement : Prop :=
  (game 4).SecondPlayerWins

end Problems.Othello.Othello4
