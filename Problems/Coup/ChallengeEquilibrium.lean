/-
# Problem `Coup/ChallengeEquilibrium`

Metadata, references and status: `catalog/Coup/ChallengeEquilibrium.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.Coup.ChallengeEquilibrium.statement` (see `CONTRIBUTING.md`).
-/

import Games.Coup.Challenge

namespace Problems.Coup.ChallengeEquilibrium

open GameTheory Games.Coup

/-- In the prior-parametrised single-claim Coup! challenge subgame (prior `p / q` with
`0 < p < q`, action value `gain > 0`, challenge stake `penalty > 0`), whenever bluffing
is punishable (`p * (gain + 2 * penalty) < q * (gain + penalty)`), the exact mixed
equilibrium value (scaled by `q`) is `p * gain * (gain + 2 * penalty) / (gain + penalty)`. -/
def statement : Prop :=
  ∀ p q gain penalty : Nat,
    0 < p → p < q → 0 < gain → 0 < penalty →
    p * (gain + 2 * penalty) < q * (gain + penalty) →
    (singleClaimGame p q gain penalty).ValueIs
      ((p : Int) * (gain : Int) * ((gain : Int) + 2 * (penalty : Int)))
      (gain + penalty)

end Problems.Coup.ChallengeEquilibrium
