import Games.Coup.ThreePlayer

namespace Problems.Coup.ThreePlayerCorrelatedEq

open GameTheory Games.Coup

/-- **Aumann Correlated Equilibrium in 3-Player Coup! Standoff**:
Construct and kernel-verify an exact rational **non-product** correlated equilibrium `σ`
of the 3-player Coup! standoff (`coupStandoff3`) that gives every player symmetric
expected payoff `0` (equal `1/3` survival equity) while eliminating unilateral kingmaker
deviations (`rawExpected3 = 0` for all 3 players, strictly non-degenerate support). -/
def statement : Prop :=
  ∃ σ : JointStrat3 3 3 3,
    coupStandoff3.IsCorrelatedEquilibrium σ ∧
    rawExpected3 coupStandoff3.payoff1 σ = 0 ∧
    rawExpected3 coupStandoff3.payoff2 σ = 0 ∧
    rawExpected3 coupStandoff3.payoff3 σ = 0 ∧
    ∀ (p1 p2 p3 : MixedStrat 3),
      ∃ a b c : Fin 3,
        σ.weight a b c * (p1.denom * (p2.denom * p3.denom)) ≠
        p1.weights a * (p2.weights b * p3.weights c) * σ.denom

end Problems.Coup.ThreePlayerCorrelatedEq
