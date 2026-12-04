/-
# Problem `SubtractionGame/Bachet`

Metadata, references and status: `catalog/SubtractionGame/Bachet.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.SubtractionGame.Bachet.statement` (see `CONTRIBUTING.md`).
-/

import Games.SubtractionGame.Rules

namespace Problems.SubtractionGame.Bachet

open GameTheory Games.SubtractionGame

/-- Bachet's game: removing `1..m` stones, the second player wins exactly when the
pile size is a multiple of `m + 1`. Generalises `Mod4`. -/
def statement : Prop :=
  ∀ m n : Nat, 1 ≤ m → ((game (List.range' 1 m) n).SecondPlayerWins ↔ n % (m + 1) = 0)

end Problems.SubtractionGame.Bachet
