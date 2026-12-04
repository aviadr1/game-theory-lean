/-
# Problem `MNK/TicTacToeDraw`

Metadata, references and status: `catalog/MNK/TicTacToeDraw.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.MNK.TicTacToeDraw.statement` (see `CONTRIBUTING.md`).
-/

import Games.MNK.Rules

namespace Problems.MNK.TicTacToeDraw

open GameTheory Games.MNK

/-- Tic-tac-toe is a draw under perfect play. -/
def statement : Prop :=
  ticTacToe.IsDraw

end Problems.MNK.TicTacToeDraw
