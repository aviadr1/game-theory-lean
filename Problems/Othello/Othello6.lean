/-
# Problem `Othello/Othello6`

Metadata, references and status: `catalog/Othello/Othello6.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.Othello.Othello6.statement` (see `CONTRIBUTING.md`).
-/

import Games.Othello.Rules

namespace Problems.Othello.Othello6

open GameTheory Games.Othello

/-- 6×6 Othello is a win for the second player (white) (Feinstein 1993). -/
def statement : Prop :=
  (game 6).SecondPlayerWins

end Problems.Othello.Othello6
