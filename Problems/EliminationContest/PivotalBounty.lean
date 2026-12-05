import Games.EliminationContest.Rules

namespace Problems.EliminationContest.PivotalBounty

open GameTheory Games.EliminationContest

/-- The bounty threshold for a pivotal checker. -/
def statement : Prop :=
  ∀ {m : Nat}, 0 < m → ∀ (p : Prob) (b : Rat),
    let bluff : Rat := (p.num : Rat) / p.den
    1 / ((m : Rat) + 1) ≤ bluff * (1 / (m : Rat) + b) ↔
      (m : Rat) ≤ bluff * (m + 1) * (1 + m * b)

end Problems.EliminationContest.PivotalBounty
