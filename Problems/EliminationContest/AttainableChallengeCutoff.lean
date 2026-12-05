import Games.EliminationContest.Rules

namespace Problems.EliminationContest.AttainableChallengeCutoff

open GameTheory Games.EliminationContest

/-- The sharp posterior cutoff over all attack costs. -/
def statement : Prop :=
  ∀ {m k : Nat}, k < m → ∀ p : Rat, 0 ≤ p → p ≤ 1 →
    let n : Rat := m + 1
    let r := n - k
    (∃ c : Rat, 0 ≤ c ∧ bestPayoff (m+1) k c < p * bestPayoff m k c) ↔
      r*(r-1)/(n+r*(r-1)) < p

end Problems.EliminationContest.AttainableChallengeCutoff
