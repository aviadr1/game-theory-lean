module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public import MathlibProblems.FiniteOrder.WeightedTest

public section
namespace MathlibSolutions.FiniteOrder.WeightedTest
theorem proof : MathlibProblems.FiniteOrder.WeightedTest.statement := by
  intro n p q g hg h
  let D := fun i j => g i * p i * q j - g i * q i * p j
  have pair (i j : Fin n) : 0 ≤ D i j + D j i := by
    have eqn : D i j + D j i = (g j - g i) * (p j * q i - p i * q j) := by
      dsimp [D]
      ring
    rw [eqn]
    rcases le_total i j with hij | hji
    · exact mul_nonneg (sub_nonneg.mpr (hg hij)) (sub_nonneg.mpr (h i j hij))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hg hji)) (sub_nonpos.mpr (h j i hji))
  have hs : 0 ≤ ∑ i, ∑ j, (D i j + D j i) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => pair i j
  simp_rw [Finset.sum_add_distrib] at hs
  rw [Finset.sum_comm (f := fun i j => D j i)] at hs
  have nonneg : 0 ≤ ∑ i, ∑ j, D i j := by linarith
  dsimp [D] at nonneg
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at nonneg
  linarith
end MathlibSolutions.FiniteOrder.WeightedTest
