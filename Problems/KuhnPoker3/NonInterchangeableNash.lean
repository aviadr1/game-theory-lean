import Games.KuhnPoker3.Rules

namespace Problems.KuhnPoker3.NonInterchangeableNash

open Games.KuhnPoker3

/-- **Breakdown of Minimax Interchangeability in 3-Player Zero-Sum Games**:
Unlike 2-player zero-sum games (where Nash equilibria are always interchangeable and share
a unique value), 3-player Kuhn Poker admits two behavioral Nash equilibria `(s1, s2, s3)`
and `(t1, t2, t3)` whose mixed combination `(s1, t2, t3)` is *not* a Nash equilibrium! -/
def statement : Prop :=
  ∃ (s1 t1 : Strat1) (s2 t2 : Strat2) (s3 t3 : Strat3),
    IsBehavioralNash s1 s2 s3 ∧
    IsBehavioralNash t1 t2 t3 ∧
    ¬ IsBehavioralNash s1 t2 t3

end Problems.KuhnPoker3.NonInterchangeableNash
