import Games.EliminationContest.Rules

namespace Problems.EliminationContest.AllPassThreshold

open GameTheory Games.EliminationContest

/-- The exact cost that sustains perpetual passing. -/
def statement : Prop :=
  ∀ {n k : Nat}, 0 < k → k < n → ∀ cost : Rat,
    (∀ j ≤ k, payoff n j cost ≤ 1 / (n : Rat)) ↔ averageGain n k ≤ cost

end Problems.EliminationContest.AllPassThreshold
