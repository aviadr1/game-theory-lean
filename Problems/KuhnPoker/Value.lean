/-
# Problem `KuhnPoker/Value`

Metadata, references and status: `catalog/KuhnPoker/Value.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.KuhnPoker.Value.statement` (see `CONTRIBUTING.md`).
-/

import Games.KuhnPoker.Rules

namespace Problems.KuhnPoker.Value

open Games.KuhnPoker

/-- Kuhn's 1950 Theorem: 2-player 3-card Kuhn Poker has exact game value `-1 / 18`
for the first player. -/
def statement : Prop :=
  ValueIs (-1) 18

end Problems.KuhnPoker.Value
