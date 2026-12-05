import Games.EliminationContest.Rules

namespace Problems.EliminationContest.EquilibriumReversal

open GameTheory Games.EliminationContest

/-- Future attacks change the equilibrium bluff rate. -/
def statement : Prop :=
  ∀ {k : Nat}, 0 < k → ∀ x y : Rat,
    let n : Rat := k + 2
    let c : Rat := 1 / (2 * (k + 1 : Rat))
    (ClaimEquilibrium (1/n) (1/(n-1)) x y ↔ x = 1 ∧ y = 0) ∧
    (ClaimEquilibrium (bestPayoff (k+2) k c) (bestPayoff (k+1) k c) x y ↔
      x = 2*(n-1)/(n*n-2*(n-1)) ∧ y = 1/2)

end Problems.EliminationContest.EquilibriumReversal
