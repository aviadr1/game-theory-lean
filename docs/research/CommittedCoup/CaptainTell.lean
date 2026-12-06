import Std

/-! Win-payoff calculation for the last-influence Captain/Contessa Steal in the
companion note. The two claimant types have equal weight. Each conditional signal
law has denominator d. Payoffs below are numerators with denominator 2*d. -/
namespace CommittedCoup

/-- The responder chooses one of four rules: always pass, always challenge,
challenge only on a nervous tell, or challenge only on a steady tell.
The two constant rules give the same total at equal prior weights. -/
def secured (d a b : Int) : Int :=
  min d (min (a + (d - b)) ((d - a) + b))

/-- The truthful Captain can choose any nervous count between lo and hi. -/
def mimic (lo hi b : Int) : Int := min hi (max lo b)

/-- Best reply to a fixed truthful performance. -/
theorem fixed_performance (d a b : Int) :
    secured d a b = d - max (a - b) (b - a) := by
  unfold secured
  omega

/-- Exact optimum and a feasible truthful performance attaining it. -/
theorem best_performance (d lo hi b : Int) (h : lo ≤ hi) :
    lo ≤ mimic lo hi b ∧ mimic lo hi b ≤ hi ∧
    secured d (mimic lo hi b) b = d - max 0 (max (lo - b) (b - hi)) ∧
    ∀ a, lo ≤ a → a ≤ hi → secured d a b ≤ secured d (mimic lo hi b) b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold mimic; omega
  · unfold mimic; omega
  · simp only [fixed_performance, mimic]; omega
  · intro a ha hA
    simp only [fixed_performance, mimic]; omega

end CommittedCoup
