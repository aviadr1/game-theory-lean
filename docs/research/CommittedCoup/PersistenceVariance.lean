module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Pillar 1 of `BoundedRationalityProgram.md`: persistence versus variance

A seller holds a hidden defect rate `b i` with prior weight `w i`, and the rate is
drawn once and then persists across two transactions.  Each transaction shows a
binary signal that is `1` with probability `b i`.  We prove the exact two-signal
law, the effect of persistence relative to fresh draws, and the sign of the effect
on a tolerance receiver (rejects after two `1`s) and a strict receiver
(accepts only after two `0`s). -/

namespace CommittedCoup.PersistenceVariance

variable {ι : Type*} (s : Finset ι) (w b : ι → ℚ)

/-- Mean rate. -/
def mean : ℚ := ∑ i ∈ s, w i * b i

/-- Variance of the rate under the weights. -/
def var : ℚ := ∑ i ∈ s, w i * (b i - mean s w b) ^ 2

/-- Probability of the signal pair `(x, y)` when the rate is persistent. -/
def pair (x y : Bool) : ℚ :=
  ∑ i ∈ s, w i * (if x then b i else 1 - b i) * (if y then b i else 1 - b i)

variable {s w b}

/-- Variance is the second moment minus the squared mean. -/
theorem var_eq (hw : ∑ i ∈ s, w i = 1) :
    var s w b = ∑ i ∈ s, w i * b i ^ 2 - mean s w b ^ 2 := by
  have h : ∀ i, w i * (b i - mean s w b) ^ 2 =
      w i * b i ^ 2 - 2 * mean s w b * (w i * b i) + mean s w b ^ 2 * w i := by
    intro i; ring
  unfold var
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hw]
  unfold mean
  ring

theorem var_nonneg (hw : ∀ i ∈ s, 0 ≤ w i) : 0 ≤ var s w b :=
  Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)

/-- Two signals of `1`: mean squared plus variance. -/
theorem pair_true_true (hw : ∑ i ∈ s, w i = 1) :
    pair s w b true true = mean s w b ^ 2 + var s w b := by
  rw [var_eq hw]
  unfold pair
  simp only [ite_true]
  rw [Finset.sum_congr rfl fun i _ => (by ring : w i * b i * b i = w i * b i ^ 2)]
  ring

/-- Two signals of `0`: squared complement of the mean plus variance. -/
theorem pair_false_false (hw : ∑ i ∈ s, w i = 1) :
    pair s w b false false = (1 - mean s w b) ^ 2 + var s w b := by
  rw [var_eq hw]
  have h : ∀ i, w i * (1 - b i) * (1 - b i) =
      w i - 2 * (w i * b i) + w i * b i ^ 2 := fun i => by ring
  unfold pair
  simp only [Bool.false_eq_true, ite_false]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hw]
  unfold mean
  ring

/-- A `1` then a `0` and a `0` then a `1` together lose twice the variance. -/
theorem pair_mixed (hw : ∑ i ∈ s, w i = 1) :
    pair s w b true false + pair s w b false true =
      2 * (mean s w b * (1 - mean s w b) - var s w b) := by
  rw [var_eq hw]
  have h : ∀ i, w i * b i * (1 - b i) + w i * (1 - b i) * b i =
      2 * (w i * b i) - 2 * (w i * b i ^ 2) := fun i => by ring
  unfold pair
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  unfold mean
  ring

/-- The four pair probabilities form a distribution. -/
theorem pair_total (hw : ∑ i ∈ s, w i = 1) :
    pair s w b true true + pair s w b false false +
      (pair s w b true false + pair s w b false true) = 1 := by
  rw [pair_true_true hw, pair_false_false hw, pair_mixed hw]
  ring

/-- Persistence against the fresh-draw benchmark (two independent draws at the
mean rate): both streak probabilities rise by exactly the variance, and the
mixed pairs fall by twice the variance. -/
theorem persistence_shifts (hw : ∑ i ∈ s, w i = 1) :
    pair s w b true true - mean s w b ^ 2 = var s w b ∧
    pair s w b false false - (1 - mean s w b) ^ 2 = var s w b ∧
    (pair s w b true false + pair s w b false true) -
      2 * (mean s w b * (1 - mean s w b)) = -(2 * var s w b) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pair_true_true hw]; ring
  · rw [pair_false_false hw]; ring
  · rw [pair_mixed hw]; ring

/-- Tolerance receiver rejects only after two `1`s: the seller's passing
probability is `1 - m² - σ²`, strictly decreasing in dispersion. -/
theorem tolerance_pass (hw : ∑ i ∈ s, w i = 1) :
    1 - pair s w b true true = 1 - mean s w b ^ 2 - var s w b := by
  rw [pair_true_true hw]; ring

/-- Strict receiver accepts only after two `0`s: the seller's passing
probability is `(1-m)² + σ²`, strictly increasing in dispersion. -/
theorem strict_pass (hw : ∑ i ∈ s, w i = 1) :
    pair s w b false false = (1 - mean s w b) ^ 2 + var s w b :=
  pair_false_false hw

/-- Dichotomy: at a fixed mean, two persistent loads with variances
`v₁ < v₂` order the tolerance and strict pass probabilities oppositely. -/
theorem dichotomy {ι' : Type*} {s' : Finset ι'} {w' b' : ι' → ℚ}
    (hw : ∑ i ∈ s, w i = 1) (hw' : ∑ i ∈ s', w' i = 1)
    (hm : mean s w b = mean s' w' b') (hv : var s w b < var s' w' b') :
    (1 - pair s' w' b' true true < 1 - pair s w b true true) ∧
    pair s w b false false < pair s' w' b' false false := by
  rw [pair_true_true hw, pair_true_true hw', pair_false_false hw, pair_false_false hw', hm]
  constructor <;> linarith

/-- Concrete check: two equally likely rates `3/10` and `9/10` (the load of the
Coup example) have mean `3/5` and variance `9/100`. -/
theorem coup_load :
    let r : Fin 2 → ℚ := fun i => if i = 0 then 3/10 else 9/10
    mean Finset.univ (fun _ => (1/2 : ℚ)) r = 3/5 ∧
    var Finset.univ (fun _ => (1/2 : ℚ)) r = 9/100 := by
  intro r
  simp [mean, var, r, Fin.sum_univ_two]
  norm_num

end CommittedCoup.PersistenceVariance
