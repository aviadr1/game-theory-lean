/-
# Problem `Hex/NoDraws`

Metadata, references and status: `catalog/Hex/NoDraws.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.Hex.NoDraws.statement` (see `CONTRIBUTING.md`).
-/

import Games.Hex.Rules

namespace Problems.Hex.NoDraws

open Games.Hex

/-- A full `n × n` Hex board (`n > 0`) has **exactly one** connected winning chain
(either top-to-bottom for `Player.first`, or left-to-right for `Player.second`, never
both and never neither). Equivalent to the 2D Brouwer fixed-point theorem (Gale 1979). -/
def statement : Prop :=
  ∀ n : Nat, 0 < n → ∀ b : Board, isFull n b →
    (firstConnected n b = true ∧ secondConnected n b = false) ∨
    (firstConnected n b = false ∧ secondConnected n b = true)

end Problems.Hex.NoDraws
