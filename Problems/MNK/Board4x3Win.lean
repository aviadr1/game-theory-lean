/-
# Problem `MNK/Board4x3Win`

Metadata, references and status: `catalog/MNK/Board4x3Win.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.MNK.Board4x3Win.statement` (see `CONTRIBUTING.md`).
-/

import Games.MNK.Rules

namespace Problems.MNK.Board4x3Win

open GameTheory Games.MNK

/-- The `(4, 3, 3)`-game (3-in-a-row on a 4×3 board) is a first-player win: adding
a single column breaks the 3×3 tic-tac-toe draw. -/
def statement : Prop :=
  (game 4 3 3).FirstPlayerWins

end Problems.MNK.Board4x3Win
