module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace MathlibProblems.FiniteOrder.WeightedTest
def statement : Prop :=
  ∀ {n : ℕ} (p q g : Fin n → ℝ), Monotone g →
    (∀ i j, i ≤ j → p i * q j ≤ p j * q i) →
    (∑ i, g i * q i) * (∑ j, p j) ≤ (∑ i, g i * p i) * (∑ j, q j)
end MathlibProblems.FiniteOrder.WeightedTest
