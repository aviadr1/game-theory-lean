import Games.EliminationContest.Rules

namespace Problems.EliminationContest.FivePlayerReversal

open GameTheory Games.EliminationContest

/-- A five-seat decision at seventy percent confidence. -/
def statement : Prop :=
      (7/10 : Rat) * (1/4) < 1/5 ∧
    bestPayoff 5 2 (1/12) = 1/5 ∧ bestPayoff 4 2 (1/12) = 1/3 ∧
    bestPayoff 5 2 (1/12) < (7/10) * bestPayoff 4 2 (1/12)

end Problems.EliminationContest.FivePlayerReversal
