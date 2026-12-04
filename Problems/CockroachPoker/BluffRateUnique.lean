/-
# Problem `CockroachPoker/BluffRateUnique`

Metadata, references and status: `catalog/CockroachPoker/BluffRateUnique.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.CockroachPoker.BluffRateUnique.statement` (see `CONTRIBUTING.md`).
-/

import Games.CockroachPoker.Rules

namespace Problems.CockroachPoker.BluffRateUnique

open GameTheory Games.CockroachPoker

/-- In **every** equilibrium of one Cockroach Poker pass, the passer lies exactly half
the time and the receiver calls "true" exactly half the time. -/
def statement : Prop :=
  ∀ (p q : MixedStrat 2), singlePass.IsNashEquilibrium p q →
    2 * p.weights 0 = p.denom ∧ 2 * q.weights 0 = q.denom

end Problems.CockroachPoker.BluffRateUnique
