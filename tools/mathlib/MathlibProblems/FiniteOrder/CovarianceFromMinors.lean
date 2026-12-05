module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace MathlibProblems.FiniteOrder.CovarianceFromMinors
def statement : Prop :=
  ∀ {m n : ℕ} (w : Fin m → Fin n → ℝ),
    (∀ i j, i ≤ j → ∀ a b, a ≤ b → w i a * w j b ≤ w i b * w j a) →
    ∀ (f : Fin m → ℝ) (g : Fin n → ℝ), Monotone f → Monotone g →
    (∑ i, f i * ∑ a, g a * w i a) * (∑ i, ∑ a, w i a) ≤
    (∑ i, f i * ∑ a, w i a) * (∑ i, ∑ a, g a * w i a)
end MathlibProblems.FiniteOrder.CovarianceFromMinors
