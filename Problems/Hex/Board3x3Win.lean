/-
# Problem `Hex/Board3x3Win`

Metadata, references and status: `catalog/Hex/Board3x3Win.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.Hex.Board3x3Win.statement` (see `CONTRIBUTING.md`).
-/

import Games.Hex.Rules

namespace Problems.Hex.Board3x3Win

open GameTheory Games.Hex

/-- 3×3 Hex is a forced first-player win. -/
def statement : Prop :=
  (game 3).FirstPlayerWins

end Problems.Hex.Board3x3Win
