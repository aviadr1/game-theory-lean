module

public import MathlibProblems.CompetingUrns.TiltedCountNA
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Means, variances and probabilities under a finite weight

The interval-urn paper writes `|μ|` for the total mass of a weight `μ` on a finite
set, and `𝔼`, `Var`, `ℙ` for the mean, variance and probability under the
normalized weight. These are the definitions used by the `Capacity*` files.
For the tilted urn weight, `μ = mass p w`.
-/

namespace IntervalUrns.Capacity

open IntervalUrns

variable {Ω : Type*} [Fintype Ω]

/-- Mean of `g` under the normalized weight `μ / |μ|`. -/
noncomputable def mean (μ g : Ω → ℝ) : ℝ := (∑ a, μ a * g a) / ∑ a, μ a

/-- Variance of `g` under the normalized weight. -/
noncomputable def variance (μ g : Ω → ℝ) : ℝ := mean μ fun a => (g a - mean μ g) ^ 2

/-- Probability of the event `E` under the normalized weight. -/
noncomputable def prob (μ : Ω → ℝ) (E : Set Ω) : ℝ := mean μ (E.indicator fun _ => 1)

theorem mass_nonneg {m n : ℕ} {p : Fin m → Fin n → ℝ} (hp : ∀ e j, 0 ≤ p e j)
    {w : Fin n → ℕ → ℝ} (hw : ∀ j k, 0 ≤ w j k) (a : Fin m → Fin n) : 0 ≤ mass p w a :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => hp ..) (Finset.prod_nonneg fun _ _ => hw ..)

theorem enat_cast_le {a b : ℕ} : (a : ℕ∞) ≤ (b : ℕ∞) ↔ a ≤ b := WithTop.coe_le_coe

/-- The weight of a bin with lower bound `l : ℕ` and capacity `u : ℕ ∪ {∞}`: the
indicator of `[l, u]`. -/
noncomputable def intervalWeight (l : ℕ) (u : ℕ∞) (k : ℕ) : ℝ :=
  open Classical in if l ≤ k ∧ (k : ℕ∞) ≤ u then 1 else 0

theorem intervalWeight_nonneg (l : ℕ) (u : ℕ∞) (k : ℕ) : 0 ≤ intervalWeight l u k := by
  unfold intervalWeight; split_ifs <;> norm_num

theorem intervalWeight_of_mem {l : ℕ} {u : ℕ∞} {k : ℕ} (h : l ≤ k ∧ (k : ℕ∞) ≤ u) :
    intervalWeight l u k = 1 := ite_eq_left h

theorem intervalWeight_of_notMem {l : ℕ} {u : ℕ∞} {k : ℕ} (h : ¬(l ≤ k ∧ (k : ℕ∞) ≤ u)) :
    intervalWeight l u k = 0 := ite_eq_right h

theorem intervalWeight_ordered (l : ℕ) (u : ℕ∞) : Ordered (intervalWeight l u) := by
  intro i j hij
  by_cases h : (l ≤ i ∧ (i : ℕ∞) ≤ u) ∧ (l ≤ j + 1 ∧ ((j + 1 : ℕ) : ℕ∞) ≤ u)
  · have up {k : ℕ} (hk : k ≤ j + 1) : (k : ℕ∞) ≤ u := (enat_cast_le.mpr hk).trans h.2.2
    rw [intervalWeight_of_mem h.1, intervalWeight_of_mem h.2,
      intervalWeight_of_mem ⟨by omega, up (by omega)⟩,
      intervalWeight_of_mem ⟨by omega, up (by omega)⟩]
  · rcases not_and_or.mp h with h | h <;> rw [intervalWeight_of_notMem h] <;>
      simp only [zero_mul, mul_zero] <;>
      exact mul_nonneg (intervalWeight_nonneg ..) (intervalWeight_nonneg ..)

/-- Products of admissible sequences are admissible. -/
theorem ordered_mul {q r : ℕ → ℝ} (hq0 : ∀ k, 0 ≤ q k) (hr0 : ∀ k, 0 ≤ r k)
    (hq : Ordered q) (hr : Ordered r) : Ordered (fun k => q k * r k) := by
  intro i j hij
  calc q i * r i * (q (j + 1) * r (j + 1)) = q i * q (j + 1) * (r i * r (j + 1)) := by ring
    _ ≤ q (i + 1) * q j * (r (i + 1) * r j) :=
      mul_le_mul (hq i j hij) (hr i j hij) (mul_nonneg (hr0 _) (hr0 _))
        (mul_nonneg (hq0 _) (hq0 _))
    _ = _ := by ring

/-- Means do not change when the weight is multiplied by a positive constant. -/
theorem mean_scale (μ g : Ω → ℝ) {c : ℝ} (hc : c ≠ 0) : mean (fun a => c * μ a) g = mean μ g := by
  unfold mean
  simp only [mul_assoc, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc

theorem mean_mono {μ : Ω → ℝ} (hμ : ∀ a, 0 ≤ μ a) {f g : Ω → ℝ} (h : ∀ a, f a ≤ g a) :
    mean μ f ≤ mean μ g :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (hμ a))
    (Finset.sum_nonneg fun a _ => hμ a)

theorem mean_nonneg {μ : Ω → ℝ} (hμ : ∀ a, 0 ≤ μ a) {f : Ω → ℝ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ mean μ f :=
  div_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hμ a) (h a))
    (Finset.sum_nonneg fun a _ => hμ a)

theorem mean_const {μ : Ω → ℝ} (h : 0 < ∑ a, μ a) (c : ℝ) : mean μ (fun _ => c) = c := by
  unfold mean
  rw [← Finset.sum_mul, mul_div_cancel_left₀ _ h.ne']

theorem mean_add (μ f g : Ω → ℝ) : mean μ (fun a => f a + g a) = mean μ f + mean μ g := by
  unfold mean
  rw [← add_div, ← Finset.sum_add_distrib]
  simp only [mul_add]

theorem mean_const_mul (μ f : Ω → ℝ) (c : ℝ) : mean μ (fun a => c * f a) = c * mean μ f := by
  unfold mean
  rw [← mul_div_assoc, Finset.mul_sum]
  exact congrArg (· / _) (Finset.sum_congr rfl fun a _ => by ring)

theorem mean_sum {ι : Type*} (μ : Ω → ℝ) (s : Finset ι) (f : ι → Ω → ℝ) :
    mean μ (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, mean μ (f i) := by
  unfold mean
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem mean_neg (μ f : Ω → ℝ) : mean μ (fun a => -f a) = -mean μ f := by
  simpa using mean_const_mul μ f (-1)

/-- Markov's inequality in the form used by every exponential tail bound: if `1 ≤ G`
on the event `E` and `0 ≤ G`, then `ℙ(E) ≤ 𝔼 G`. -/
theorem prob_le_mean {μ : Ω → ℝ} (hμ : ∀ a, 0 ≤ μ a) (E : Set Ω) (G : Ω → ℝ)
    (h0 : ∀ a, 0 ≤ G a) (h1 : ∀ a ∈ E, 1 ≤ G a) : prob μ E ≤ mean μ G := by
  apply mean_mono hμ
  intro a
  by_cases h : a ∈ E
  · simpa [h] using h1 a h
  · simpa [h] using h0 a

end IntervalUrns.Capacity
