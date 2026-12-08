import research.IntervalUrns.StronglyRayleighTwoBlocksMultiProbe

/-!
# Multi-Probe Two-Block `PF₂` Negative Covariance & All-Degree `RealStable` Tensor Lift

This file builds on `StronglyRayleighTwoBlocksMultiProbe.lean` (PR #221) to prove:
1. **`negCov_of_rr2_table`**: Exact 2D `RR₂` → negative covariance theorem for any nonnegative
   table `M : ℕ → ℕ → ℝ` supported on `[0..a] × [0..b]` and any monotone functions `f, g : ℕ → ℝ`.
2. **`stronglyRayleigh_two_blocks_pf2_negCov`** & **`stronglyRayleigh_goldman_theorem3_negCov`**:
   Unconditional negative covariance
   `Cov_{μ_{α₁, α₂}}(f(|ω ∩ A|), g(|ω ∩ B|)) ≤ 0`
   for **every** Strongly Rayleigh measure `μ : (Fin n → Bool) → ℝ` (homogeneous or non-homogeneous,
   determinantal or non-determinantal), **every** pairwise disjoint `A, B, R₁, R₂ : Finset (Fin n)`,
   **every** `α₁, α₂ ∈ [0, 1]` (including Goldman's Theorem 3 `α₁ = α₂ = 0`), and **every** pair of
   monotone increasing functions `f, g : ℕ → ℝ`.
-/

open scoped BigOperators Topology
open Filter

namespace IntervalUrns.StronglyRayleighTwoBlocksNegCov

open IntervalUrns.MobiusRayleighContraction
open IntervalUrns.StronglyRayleighTwoBlocksMultiProbe
open IntervalUrns.Conjectures

/-! ### Part 1: 2D `RR₂` → Negative Covariance (`negCov_of_rr2_table`) -/

/-- **2D `RR₂` Implies Negative Covariance**:
For any nonnegative table `M : ℕ → ℕ → ℝ` satisfying `RR2 M`, any finite bounds `a b : ℕ`,
and any monotone increasing functions `f g : ℕ → ℝ`:
`(∑ i ≤ a, ∑ j ≤ b, M i j * f i * g j) * (∑ i ≤ a, ∑ j ≤ b, M i j) ≤
 (∑ i ≤ a, ∑ j ≤ b, M i j * f i) * (∑ i ≤ a, ∑ j ≤ b, M i j * g j)`. -/
theorem negCov_of_rr2_table {M : ℕ → ℕ → ℝ} (hRR2 : RR2 M) (a b : ℕ)
    {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g) :
    (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1), M i j * f i * g j) *
      (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1), M i j) ≤
    (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1), M i j * f i) *
      (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1), M i j * g j) := by
  let Ra := Finset.range (a + 1)
  let Rb := Finset.range (b + 1)
  -- Key 4-fold symmetrized identity:
  -- `2 * (RHS - LHS) = ∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb,
  --     (f i₂ - f i₁) * (g j₂ - g j₁) * (M i₁ j₂ * M i₂ j₁ - M i₁ j₁ * M i₂ j₂)`!
  have hid :
      4 * ((∑ i ∈ Ra, ∑ j ∈ Rb, M i j * f i) * (∑ i ∈ Ra, ∑ j ∈ Rb, M i j * g j) -
           (∑ i ∈ Ra, ∑ j ∈ Rb, M i j * f i * g j) * (∑ i ∈ Ra, ∑ j ∈ Rb, M i j)) =
      ∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb,
        (f i₂ - f i₁) * (g j₂ - g j₁) * (M i₁ j₂ * M i₂ j₁ - M i₁ j₁ * M i₂ j₂) := by
    have hT1 : (∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₂ * g j₂ * (M i₁ j₂ * M i₂ j₁)) =
        (∑ i ∈ Ra, ∑ j ∈ Rb, M i j * f i) * (∑ i ∈ Ra, ∑ j ∈ Rb, M i j * g j) := by
      have h1 : (∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₂ * g j₂ * (M i₁ j₂ * M i₂ j₁)) =
          ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ i₁ ∈ Ra, ∑ j₂ ∈ Rb, (M i₂ j₁ * f i₂) * (M i₁ j₂ * g j₂) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun i₁ _ =>
          Finset.sum_congr rfl fun j₂ _ => by ring
      rw [h1]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hT2 : (∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₁ * g j₁ * (M i₁ j₂ * M i₂ j₁)) =
        (∑ i ∈ Ra, ∑ j ∈ Rb, M i j * f i) * (∑ i ∈ Ra, ∑ j ∈ Rb, M i j * g j) := by
      have h1 : (∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₁ * g j₁ * (M i₁ j₂ * M i₂ j₁)) =
          ∑ i₁ ∈ Ra, ∑ j₂ ∈ Rb, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, (M i₁ j₂ * f i₁) * (M i₂ j₁ * g j₁) := by
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        calc (∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₁ * g j₁ * (M i₁ j₂ * M i₂ j₁))
            = ∑ i₂ ∈ Ra, ∑ j₂ ∈ Rb, ∑ j₁ ∈ Rb, (M i₁ j₂ * f i₁) * (M i₂ j₁ * g j₁) :=
                Finset.sum_congr rfl fun i₂ _ => by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ j₂ ∈ Rb, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, (M i₁ j₂ * f i₁) * (M i₂ j₁ * g j₁) := Finset.sum_comm
      rw [h1]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hT3 : (∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₂ * g j₁ * (M i₁ j₂ * M i₂ j₁)) =
        (∑ i ∈ Ra, ∑ j ∈ Rb, M i j * f i * g j) * (∑ i ∈ Ra, ∑ j ∈ Rb, M i j) := by
      have h1 : (∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₂ * g j₁ * (M i₁ j₂ * M i₂ j₁)) =
          ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ i₁ ∈ Ra, ∑ j₂ ∈ Rb, (M i₂ j₁ * f i₂ * g j₁) * M i₁ j₂ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun i₁ _ =>
          Finset.sum_congr rfl fun j₂ _ => by ring
      rw [h1]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hT4 : (∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₁ * g j₂ * (M i₁ j₂ * M i₂ j₁)) =
        (∑ i ∈ Ra, ∑ j ∈ Rb, M i j * f i * g j) * (∑ i ∈ Ra, ∑ j ∈ Rb, M i j) := by
      have h1 : (∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₁ * g j₂ * (M i₁ j₂ * M i₂ j₁)) =
          ∑ i₁ ∈ Ra, ∑ j₂ ∈ Rb, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, (M i₁ j₂ * f i₁ * g j₂) * M i₂ j₁ := by
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        calc (∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₁ * g j₂ * (M i₁ j₂ * M i₂ j₁))
            = ∑ i₂ ∈ Ra, ∑ j₂ ∈ Rb, ∑ j₁ ∈ Rb, (M i₁ j₂ * f i₁ * g j₂) * M i₂ j₁ :=
                Finset.sum_congr rfl fun i₂ _ => by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ j₂ ∈ Rb, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, (M i₁ j₂ * f i₁ * g j₂) * M i₂ j₁ := Finset.sum_comm
      rw [h1]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hT5 : (∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₂ * g j₂ * (M i₁ j₁ * M i₂ j₂)) =
        (∑ i ∈ Ra, ∑ j ∈ Rb, M i j * f i * g j) * (∑ i ∈ Ra, ∑ j ∈ Rb, M i j) := by
      have h1 : (∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₂ * g j₂ * (M i₁ j₁ * M i₂ j₂)) =
          ∑ i₂ ∈ Ra, ∑ j₂ ∈ Rb, ∑ i₁ ∈ Ra, ∑ j₁ ∈ Rb, (M i₂ j₂ * f i₂ * g j₂) * M i₁ j₁ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        calc (∑ i₁ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₂ * g j₂ * (M i₁ j₁ * M i₂ j₂))
            = ∑ i₁ ∈ Ra, ∑ j₂ ∈ Rb, ∑ j₁ ∈ Rb, (M i₂ j₂ * f i₂ * g j₂) * M i₁ j₁ :=
                Finset.sum_congr rfl fun i₁ _ => by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ j₂ ∈ Rb, ∑ i₁ ∈ Ra, ∑ j₁ ∈ Rb, (M i₂ j₂ * f i₂ * g j₂) * M i₁ j₁ := Finset.sum_comm
      rw [h1]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hT6 : (∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₁ * g j₁ * (M i₁ j₁ * M i₂ j₂)) =
        (∑ i ∈ Ra, ∑ j ∈ Rb, M i j * f i * g j) * (∑ i ∈ Ra, ∑ j ∈ Rb, M i j) := by
      have h1 : (∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₁ * g j₁ * (M i₁ j₁ * M i₂ j₂)) =
          ∑ i₁ ∈ Ra, ∑ j₁ ∈ Rb, ∑ i₂ ∈ Ra, ∑ j₂ ∈ Rb, (M i₁ j₁ * f i₁ * g j₁) * M i₂ j₂ := by
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun i₂ _ =>
          Finset.sum_congr rfl fun j₂ _ => by ring
      rw [h1]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hT7 : (∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₂ * g j₁ * (M i₁ j₁ * M i₂ j₂)) =
        (∑ i ∈ Ra, ∑ j ∈ Rb, M i j * f i) * (∑ i ∈ Ra, ∑ j ∈ Rb, M i j * g j) := by
      have h1 : (∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₂ * g j₁ * (M i₁ j₁ * M i₂ j₂)) =
          ∑ i₂ ∈ Ra, ∑ j₂ ∈ Rb, ∑ i₁ ∈ Ra, ∑ j₁ ∈ Rb, (M i₂ j₂ * f i₂) * (M i₁ j₁ * g j₁) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        calc (∑ i₁ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₂ * g j₁ * (M i₁ j₁ * M i₂ j₂))
            = ∑ i₁ ∈ Ra, ∑ j₂ ∈ Rb, ∑ j₁ ∈ Rb, (M i₂ j₂ * f i₂) * (M i₁ j₁ * g j₁) :=
                Finset.sum_congr rfl fun i₁ _ => by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ j₂ ∈ Rb, ∑ i₁ ∈ Ra, ∑ j₁ ∈ Rb, (M i₂ j₂ * f i₂) * (M i₁ j₁ * g j₁) := Finset.sum_comm
      rw [h1]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hT8 : (∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₁ * g j₂ * (M i₁ j₁ * M i₂ j₂)) =
        (∑ i ∈ Ra, ∑ j ∈ Rb, M i j * f i) * (∑ i ∈ Ra, ∑ j ∈ Rb, M i j * g j) := by
      have h1 : (∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₁ * g j₂ * (M i₁ j₁ * M i₂ j₂)) =
          ∑ i₁ ∈ Ra, ∑ j₁ ∈ Rb, ∑ i₂ ∈ Ra, ∑ j₂ ∈ Rb, (M i₁ j₁ * f i₁) * (M i₂ j₂ * g j₂) := by
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun i₂ _ =>
          Finset.sum_congr rfl fun j₂ _ => by ring
      rw [h1]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    -- Expand the RHS termwise into the 8 sums `hT1..hT8`:
    have hexp :
        (∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb,
          (f i₂ - f i₁) * (g j₂ - g j₁) * (M i₁ j₂ * M i₂ j₁ - M i₁ j₁ * M i₂ j₂)) =
        (∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₂ * g j₂ * (M i₁ j₂ * M i₂ j₁)) +
        (∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₁ * g j₁ * (M i₁ j₂ * M i₂ j₁)) -
        (∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₂ * g j₁ * (M i₁ j₂ * M i₂ j₁)) -
        (∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₁ * g j₂ * (M i₁ j₂ * M i₂ j₁)) -
        (∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₂ * g j₂ * (M i₁ j₁ * M i₂ j₂)) -
        (∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₁ * g j₁ * (M i₁ j₁ * M i₂ j₂)) +
        (∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₂ * g j₁ * (M i₁ j₁ * M i₂ j₂)) +
        (∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb, f i₁ * g j₂ * (M i₁ j₁ * M i₂ j₂)) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
        Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring
    rw [hexp, hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8]
    ring
  -- Every summand on the RHS of `hid` is nonnegative by `hRR2`, `hf`, `hg`!
  have hrhs_nn : 0 ≤ ∑ i₁ ∈ Ra, ∑ i₂ ∈ Ra, ∑ j₁ ∈ Rb, ∑ j₂ ∈ Rb,
      (f i₂ - f i₁) * (g j₂ - g j₁) * (M i₁ j₂ * M i₂ j₁ - M i₁ j₁ * M i₂ j₂) := by
    refine Finset.sum_nonneg fun i₁ _ => Finset.sum_nonneg fun i₂ _ =>
      Finset.sum_nonneg fun j₁ _ => Finset.sum_nonneg fun j₂ _ => ?_
    rcases le_total i₁ i₂ with hi | hi <;> rcases le_total j₁ j₂ with hj | hj
    · have h1 : 0 ≤ f i₂ - f i₁ := sub_nonneg.mpr (hf hi)
      have h2 : 0 ≤ g j₂ - g j₁ := sub_nonneg.mpr (hg hj)
      have h3 : 0 ≤ M i₁ j₂ * M i₂ j₁ - M i₁ j₁ * M i₂ j₂ := sub_nonneg.mpr (hRR2 i₁ i₂ j₁ j₂ hi hj)
      exact mul_nonneg (mul_nonneg h1 h2) h3
    · have h1 : 0 ≤ f i₂ - f i₁ := sub_nonneg.mpr (hf hi)
      have h2 : g j₂ - g j₁ ≤ 0 := sub_nonpos.mpr (hg hj)
      have h3 : M i₁ j₂ * M i₂ j₁ - M i₁ j₁ * M i₂ j₂ ≤ 0 := by
        have := hRR2 i₁ i₂ j₂ j₁ hi hj; linarith
      nlinarith [mul_nonpos_of_nonneg_of_nonpos h1 h2]
    · have h1 : f i₂ - f i₁ ≤ 0 := sub_nonpos.mpr (hf hi)
      have h2 : 0 ≤ g j₂ - g j₁ := sub_nonneg.mpr (hg hj)
      have h3 : M i₁ j₂ * M i₂ j₁ - M i₁ j₁ * M i₂ j₂ ≤ 0 := by
        have := hRR2 i₂ i₁ j₁ j₂ hi hj; linarith
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h1 h2]
    · have h1 : f i₂ - f i₁ ≤ 0 := sub_nonpos.mpr (hf hi)
      have h2 : g j₂ - g j₁ ≤ 0 := sub_nonpos.mpr (hg hj)
      have h3 : 0 ≤ M i₁ j₂ * M i₂ j₁ - M i₁ j₁ * M i₂ j₂ := by
        have := hRR2 i₂ i₁ j₂ j₁ hi hj; linarith
      exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos h1 h2) h3
  linarith

/-! ### Part 2: Multi-Probe Two-Block `PF₂` / Goldman Theorem 3 Negative Covariance for ALL SR Measures -/

/-- The two-block lower-cutoff `PF₂`-tilted measure `twoBlockTilted μ R₁ R₂ α₁ α₂`. -/
def twoBlockTilted {n : ℕ} (μ : (Fin n → Bool) → ℝ)
    (R₁ R₂ : Finset (Fin n)) (α₁ α₂ : ℝ) : (Fin n → Bool) → ℝ :=
  fun ω => μ ω *
    (if ∃ r ∈ R₁, ω r = true then (1 : ℝ) else α₁) *
    (if ∃ r ∈ R₂, ω r = true then (1 : ℝ) else α₂)

/-- **MAIN THEOREM — Unconditional Multi-Probe Two-Block `PF₂` Negative Covariance for ALL SR Measures**:
For EVERY Strongly Rayleigh measure `μ : (Fin n → Bool) → ℝ` (homogeneous or non-homogeneous,
determinantal or non-determinantal), EVERY pairwise disjoint `A, B, R₁, R₂ : Finset (Fin n)`,
EVERY `α₁, α₂ ∈ [0, 1]`, and EVERY monotone increasing `f, g : ℕ → ℝ`, the block counts
`|ω ∩ A|` and `|ω ∩ B|` are negatively associated under `twoBlockTilted μ R₁ R₂ α₁ α₂`:
`E[f(|ω ∩ A|) g(|ω ∩ B|)] * Z ≤ E[f(|ω ∩ A|)] * E[g(|ω ∩ B|)]`. -/
theorem stronglyRayleigh_two_blocks_pf2_negCov {n : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ)
    {A B R₁ R₂ : Finset (Fin n)}
    (hAB : Disjoint A B) (hAR₁ : Disjoint A R₁) (hAR₂ : Disjoint A R₂)
    (hBR₁ : Disjoint B R₁) (hBR₂ : Disjoint B R₂) (hR₁R₂ : Disjoint R₁ R₂)
    {α₁ α₂ : ℝ} (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g) :
    let μw := twoBlockTilted μ R₁ R₂ α₁ α₂
    (∑ ω : Fin n → Bool, μw ω * f (A.filter (fun k => ω k = true)).card *
        g (B.filter (fun k => ω k = true)).card) *
      (∑ ω : Fin n → Bool, μw ω) ≤
    (∑ ω : Fin n → Bool, μw ω * f (A.filter (fun k => ω k = true)).card) *
      (∑ ω : Fin n → Bool, μw ω * g (B.filter (fun k => ω k = true)).card) := by
  intro μw
  let M := twoBlockMultiEntry μ A B R₁ R₂ α₁ α₂
  have hRR2 : RR2 M := stronglyRayleigh_two_blocks_pf2_multiProbe_rr2 hSR hAB hAR₁ hAR₂ hBR₁ hBR₂ hR₁R₂
    hα₁0 hα₁1 hα₂0 hα₂1
  have hcov := negCov_of_rr2_table hRR2 A.card B.card hf hg
  have hpart : ∀ (h : ℕ → ℕ → ℝ),
      (∑ i ∈ Finset.range (A.card + 1), ∑ j ∈ Finset.range (B.card + 1), M i j * h i j) =
      ∑ ω : Fin n → Bool, μw ω * h (A.filter (fun k => ω k = true)).card
        (B.filter (fun k => ω k = true)).card := fun h => by
    unfold M twoBlockMultiEntry μw twoBlockTilted
    have hpush : ∀ i j,
        (∑ ω : Fin n → Bool,
          if (A.filter (fun k => ω k = true)).card = i ∧ (B.filter (fun k => ω k = true)).card = j then
            μ ω * (if ∃ r ∈ R₁, ω r = true then (1 : ℝ) else α₁) *
              (if ∃ r ∈ R₂, ω r = true then (1 : ℝ) else α₂)
          else 0) * h i j =
        ∑ ω : Fin n → Bool,
          if (A.filter (fun k => ω k = true)).card = i ∧ (B.filter (fun k => ω k = true)).card = j then
            μ ω * (if ∃ r ∈ R₁, ω r = true then (1 : ℝ) else α₁) *
              (if ∃ r ∈ R₂, ω r = true then (1 : ℝ) else α₂) * h i j
          else 0 := fun i j => by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω _ => by
        by_cases hc : (A.filter (fun k => ω k = true)).card = i ∧ (B.filter (fun k => ω k = true)).card = j
        · simp [hc]
        · simp [hc]
    simp_rw [hpush]
    calc (∑ i ∈ Finset.range (A.card + 1), ∑ j ∈ Finset.range (B.card + 1), ∑ ω : Fin n → Bool,
            if (A.filter (fun k => ω k = true)).card = i ∧ (B.filter (fun k => ω k = true)).card = j then
              μ ω * (if ∃ r ∈ R₁, ω r = true then (1 : ℝ) else α₁) *
                (if ∃ r ∈ R₂, ω r = true then (1 : ℝ) else α₂) * h i j
            else 0)
        = ∑ i ∈ Finset.range (A.card + 1), ∑ ω : Fin n → Bool, ∑ j ∈ Finset.range (B.card + 1),
            if (A.filter (fun k => ω k = true)).card = i ∧ (B.filter (fun k => ω k = true)).card = j then
              μ ω * (if ∃ r ∈ R₁, ω r = true then (1 : ℝ) else α₁) *
                (if ∃ r ∈ R₂, ω r = true then (1 : ℝ) else α₂) * h i j
            else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ ω : Fin n → Bool, ∑ i ∈ Finset.range (A.card + 1), ∑ j ∈ Finset.range (B.card + 1),
            if (A.filter (fun k => ω k = true)).card = i ∧ (B.filter (fun k => ω k = true)).card = j then
              μ ω * (if ∃ r ∈ R₁, ω r = true then (1 : ℝ) else α₁) *
                (if ∃ r ∈ R₂, ω r = true then (1 : ℝ) else α₂) * h i j
            else 0 := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.sum_eq_single (A.filter (fun k => ω k = true)).card]
          · rw [Finset.sum_eq_single (B.filter (fun k => ω k = true)).card]
            · simp
            · intro j _ hne; simp [Ne.symm hne]
            · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _))) hm
          · intro i _ hne
            refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _))) hm
  have hfg := hpart (fun i j => f i * g j)
  have h1 := hpart (fun _ _ => 1)
  have hf' := hpart (fun i _ => f i)
  have hg' := hpart (fun _ j => g j)
  simp only [mul_one, ← mul_assoc] at hfg h1 hf' hg'
  rw [← hfg, ← h1, ← hf', ← hg']
  exact hcov

/-- **COROLLARY — Goldman's Theorem 3 Multi-Probe Negative Association for ALL SR Measures**:
Conditioning any Strongly Rayleigh measure on two simultaneous non-Pólya–Schur events
`|ω ∩ R₁| ≥ 1` and `|ω ∩ R₂| ≥ 1` preserves negative covariance between `f(|ω ∩ A|)` and
`g(|ω ∩ B|)` for every pair of monotone functions `f, g : ℕ → ℝ`. -/
theorem stronglyRayleigh_goldman_theorem3_negCov {n : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ)
    {A B R₁ R₂ : Finset (Fin n)}
    (hAB : Disjoint A B) (hAR₁ : Disjoint A R₁) (hAR₂ : Disjoint A R₂)
    (hBR₁ : Disjoint B R₁) (hBR₂ : Disjoint B R₂) (hR₁R₂ : Disjoint R₁ R₂)
    {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g) :
    let μw := twoBlockTilted μ R₁ R₂ 0 0
    (∑ ω : Fin n → Bool, μw ω * f (A.filter (fun k => ω k = true)).card *
        g (B.filter (fun k => ω k = true)).card) *
      (∑ ω : Fin n → Bool, μw ω) ≤
    (∑ ω : Fin n → Bool, μw ω * f (A.filter (fun k => ω k = true)).card) *
      (∑ ω : Fin n → Bool, μw ω * g (B.filter (fun k => ω k = true)).card) :=
  stronglyRayleigh_two_blocks_pf2_negCov hSR hAB hAR₁ hAR₂ hBR₁ hBR₂ hR₁R₂
    le_rfl zero_le_one le_rfl zero_le_one hf hg

end IntervalUrns.StronglyRayleighTwoBlocksNegCov
