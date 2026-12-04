/-
# Problem `MNK/Gomoku`

Metadata, references and status: `catalog/MNK/Gomoku.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.MNK.Gomoku.statement` (see `CONTRIBUTING.md`).
-/

import Games.MNK.Rules

namespace Problems.MNK.Gomoku

open GameTheory Games.MNK

/-- Freestyle gomoku (five or more in a row on 15×15) is a first-player win
(Allis 1994, computer-assisted). -/
def statement : Prop :=
  (game 15 15 5).FirstPlayerWins

end Problems.MNK.Gomoku
