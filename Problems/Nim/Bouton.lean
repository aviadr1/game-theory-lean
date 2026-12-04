/-
# Problem `Nim/Bouton`

Metadata, references and status: `catalog/Nim/Bouton.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.Nim.Bouton.statement` (see `CONTRIBUTING.md`).
-/

import Games.Nim.Rules

namespace Problems.Nim.Bouton

open GameTheory Games.Nim

/-- Bouton's theorem (1901): the player to move loses Nim exactly when the
bitwise XOR of the heap sizes is zero. -/
def statement : Prop :=
  ∀ hs : List Nat, (game hs).SecondPlayerWins ↔ nimSum hs = 0

end Problems.Nim.Bouton
