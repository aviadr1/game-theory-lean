/-
# Problem `SubtractionGame/Mod4`

Metadata, references and status: `catalog/SubtractionGame/Mod4.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.SubtractionGame.Mod4.statement` (see `CONTRIBUTING.md`).
-/

import Games.SubtractionGame.Rules

namespace Problems.SubtractionGame.Mod4

open GameTheory Games.SubtractionGame

/-- The `{1, 2, 3}` subtraction game: the second player wins exactly when the pile
size is a multiple of 4. (Worked example: see `Solutions/SubtractionGame/Mod4.lean`.) -/
def statement : Prop :=
  ∀ n : Nat, (game [1, 2, 3] n).SecondPlayerWins ↔ n % 4 = 0

end Problems.SubtractionGame.Mod4
