/-
# Problem `Hex/FirstPlayerWins`

Metadata, references and status: `catalog/Hex/FirstPlayerWins.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.Hex.FirstPlayerWins.statement` (see `CONTRIBUTING.md`).
-/

import Games.Hex.Rules

namespace Problems.Hex.FirstPlayerWins

open GameTheory Games.Hex

/-- On every `n × n` board (`n > 0`), Hex is a first-player win (Nash's strategy-stealing
theorem combined with `Hex/NoDraws`). -/
def statement : Prop :=
  ∀ n : Nat, 0 < n → (game n).FirstPlayerWins

end Problems.Hex.FirstPlayerWins
