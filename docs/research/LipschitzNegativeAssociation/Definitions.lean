import Mathlib

/-!
# Lipschitz functions of negatively associated bits: definitions

`expect`, `NegativelyAssociated`, `LipschitzOne` and `upperTail` are copied from the Lean statement of
proposal 247280 on Left to Solve, https://github.com/lefttosolve2/open-math-agents/pull/247280,
which was formalized by @cenyejinxi. The other definitions and lemmas are shared by the files here.
-/

namespace LipschitzNA

/-- The expectation `E[h(X)] = ∑ x, μ x * h x` when `X` has law `μ` on `{0,1}^n = Fin n → Bool`. -/
noncomputable def expect {n : ℕ} (μ : (Fin n → Bool) → ℝ) (h : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x, μ x * h x

/-- Negative association of the law `μ`: `E[f g] ≤ E[f] E[g]` for all increasing `f` and `g`
such that `f` depends only on the coordinates in `S` and `g` only on those in `Sᶜ`. -/
def NegativelyAssociated {n : ℕ} (μ : (Fin n → Bool) → ℝ) : Prop :=
  ∀ (S : Set (Fin n)) (f g : (Fin n → Bool) → ℝ), Monotone f → Monotone g →
    DependsOn f S → DependsOn g Sᶜ →
      expect μ (fun x => f x * g x) ≤ expect μ f * expect μ g

/-- Lipschitz-1 for the Hamming distance: `|f x - f y| ≤ 1` whenever `x` and `y` differ in
exactly one coordinate. -/
def LipschitzOne {n : ℕ} (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x y : Fin n → Bool, hammingDist x y = 1 → |f x - f y| ≤ 1

/-- The upper tail `P(f(X) - E f(X) ≥ a)` when `X` has law `μ`. -/
noncomputable def upperTail {n : ℕ} (μ : (Fin n → Bool) → ℝ) (f : (Fin n → Bool) → ℝ)
    (a : ℝ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => a ≤ f x - expect μ f), μ x

variable {n : ℕ}

/-- The coordinate `X_i` as a real number. -/
def bit (i : Fin n) (x : Fin n → Bool) : ℝ := if x i then 1 else 0

/-- The discrete derivative of `g` in direction `i`. -/
def disc (i : Fin n) (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  g (Function.update x i true) - g (Function.update x i false)

lemma expect_sub (μ f g : (Fin n → Bool) → ℝ) :
    expect μ (fun x => f x - g x) = expect μ f - expect μ g := by
  simp only [expect, mul_sub, Finset.sum_sub_distrib]

lemma bit_mem (i : Fin n) (x) : 0 ≤ bit i x ∧ bit i x ≤ 1 := by
  unfold bit; split_ifs <;> norm_num

lemma mono_section (g : (Fin n → Bool) → ℝ) (hg : Monotone g) (i : Fin n) (b : Bool) :
    Monotone fun x => g (Function.update x i b) := fun x y h =>
  hg (by
    intro j
    by_cases e : j = i
    · subst e; simp
    · simpa only [Function.update_of_ne e] using h j)

lemma dep_section (g : (Fin n → Bool) → ℝ) (i : Fin n) (b : Bool) :
    DependsOn (fun x => g (Function.update x i b)) ({i}ᶜ : Set (Fin n)) := by
  intro x y h
  have : Function.update x i b = Function.update y i b := by
    funext j
    by_cases e : j = i
    · subst e; simp
    · simp only [Function.update_of_ne e]; exact h j (by simpa using e)
  simp only [this]

lemma expect_add (μ f g : (Fin n → Bool) → ℝ) :
    expect μ (fun x => f x + g x) = expect μ f + expect μ g := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

lemma expect_smul (μ f : (Fin n → Bool) → ℝ) (c : ℝ) :
    expect μ (fun x => c * f x) = c * expect μ f := by
  simp only [expect, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring

lemma expect_mono {μ f g : (Fin n → Bool) → ℝ} (h0 : ∀ x, 0 ≤ μ x) (h : ∀ x, f x ≤ g x) :
    expect μ f ≤ expect μ g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (h0 x)

lemma bit_mono (i : Fin n) : Monotone (bit i) := by
  intro x y h
  have := h i
  unfold bit
  revert this
  cases x i <;> cases y i <;> simp

/-- Variance of `h` under the weights `μ`. -/
noncomputable def variance (μ h : (Fin n → Bool) → ℝ) : ℝ :=
  expect μ (fun x => h x * h x) - expect μ h * expect μ h

/-- Covariance under the weights `μ`. -/
noncomputable def cov (μ f g : (Fin n → Bool) → ℝ) : ℝ :=
  expect μ (fun x => f x * g x) - expect μ f * expect μ g

open Finset

/-- Increasing if every one-coordinate step is. -/
lemma monotone_of_step (g : (Fin n → Bool) → ℝ)
    (h : ∀ x i, g (Function.update x i false) ≤ g (Function.update x i true)) : Monotone g := by
  classical
  intro x y hxy
  have key : ∀ s : Finset (Fin n), g x ≤ g (fun i => if i ∈ s then y i else x i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      refine ih.trans ?_
      set z : Fin n → Bool := fun j => if j ∈ s then y j else x j with hz
      have zi : z i = x i := by simp [hz, hi]
      have e : (fun j => if j ∈ insert i s then y j else x j) = Function.update z i (y i) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hz, hj]
      rw [e]
      have e0 : z = Function.update z i (x i) := by rw [← zi, Function.update_eq_self]
      have hi' := hxy i
      cases hx : x i <;> cases hy : y i
      · rw [hx] at e0; rw [← e0]
      · rw [hx] at e0; conv_lhs => rw [e0]
        exact h z i
      · rw [hx, hy] at hi'; exact absurd (hi' rfl) Bool.false_ne_true
      · rw [hx] at e0; rw [← e0]
  simpa using key univ

/-- A one-coordinate step changes a 1-Lipschitz function by at most 1. -/
lemma step_abs (b : (Fin n → Bool) → ℝ) (hL : LipschitzOne b) (x : Fin n → Bool) (i : Fin n) :
    |b (Function.update x i true) - b (Function.update x i false)| ≤ 1 := by
  apply hL
  unfold hammingDist
  rw [card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

end LipschitzNA
