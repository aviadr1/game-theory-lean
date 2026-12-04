/-
# Problem `MNK/Board2x2Win`

Metadata, references and status: `catalog/MNK/Board2x2Win.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.MNK.Board2x2Win.statement` (see `CONTRIBUTING.md`).
-/

import Games.MNK.Rules

namespace Problems.MNK.Board2x2Win

open GameTheory Games.MNK

/-- The `(2, 2, 2)`-game (2-in-a-row on a 2×2 board) is a forced first-player win. -/
def statement : Prop :=
  (game 2 2 2).FirstPlayerWins

end Problems.MNK.Board2x2Win
