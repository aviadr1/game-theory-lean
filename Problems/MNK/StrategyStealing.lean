/-
# Problem `MNK/StrategyStealing`

Metadata, references and status: `catalog/MNK/StrategyStealing.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.MNK.StrategyStealing.statement` (see `CONTRIBUTING.md`).
-/

import Games.MNK.Rules

namespace Problems.MNK.StrategyStealing

open GameTheory Games.MNK

/-- Strategy stealing: in every `m,n,k`-game the second player has no winning
strategy. (An extra stone never hurts, so the first player could "steal" any
second-player strategy.) A pure-reasoning proof: no computation can cover all `m,n,k`. -/
def statement : Prop :=
  ∀ m n k : Nat, ¬ (game m n k).SecondPlayerWins

end Problems.MNK.StrategyStealing
