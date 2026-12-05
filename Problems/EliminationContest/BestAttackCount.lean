import Games.EliminationContest.Rules

namespace Problems.EliminationContest.BestAttackCount

open GameTheory Games.EliminationContest

/-- Either zero or all attacks attain a best response. -/
def statement : Prop :=
  ∀ {n j k : Nat}, j ≤ k → k < n → ∀ cost : Rat,
    payoff n j cost ≤ bestPayoff n k cost

end Problems.EliminationContest.BestAttackCount
