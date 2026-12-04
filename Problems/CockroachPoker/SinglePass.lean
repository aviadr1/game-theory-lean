/-
# Problem `CockroachPoker/SinglePass`

Metadata, references and status: `catalog/CockroachPoker/SinglePass.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.CockroachPoker.SinglePass.statement` (see `CONTRIBUTING.md`).
-/

import Games.CockroachPoker.Rules

namespace Problems.CockroachPoker.SinglePass

open GameTheory Games.CockroachPoker

/-- One pass of Cockroach Poker has no pure-strategy equilibrium (any predictable
passer or receiver can be exploited), and lying half the time against a receiver
who calls at random is an equilibrium worth exactly `0`. -/
def statement : Prop :=
  (∀ (i : Fin 2) (j : Fin 2),
      ¬ singlePass.IsNashEquilibrium (MixedStrat.pure i) (MixedStrat.pure j)) ∧
    singlePass.IsNashEquilibrium coinFlip coinFlip ∧
    singlePass.PayoffEqRat coinFlip coinFlip 0 1

end Problems.CockroachPoker.SinglePass
