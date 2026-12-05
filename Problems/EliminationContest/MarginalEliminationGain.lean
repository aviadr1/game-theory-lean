import Games.EliminationContest.Rules

namespace Problems.EliminationContest.MarginalEliminationGain

open GameTheory Games.EliminationContest

/-- How much continuation value can a free elimination add?. -/
def statement : Prop :=
  ∀ {m k : Nat}, k < m → ∀ cost : Rat,
    let n : Rat := m + 1
    let r : Rat := n - k
    let bonus := 1 / (r * (r-1))
    let critical := 1 / (n*r)
    bestPayoff m k cost ≤ bestPayoff (m+1) k cost + bonus ∧
    bestPayoff (m+1) k critical = 1/n ∧ bestPayoff m k critical = 1/n + bonus

end Problems.EliminationContest.MarginalEliminationGain
