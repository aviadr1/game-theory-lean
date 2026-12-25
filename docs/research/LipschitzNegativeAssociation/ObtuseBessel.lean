import Mathlib

/-! Bessel inequality for pairwise obtuse vectors. With the inner product `Cov` it says: under negative
association, increasing functions `g j` of disjoint blocks satisfy `∑ j, corr⁺(F, g j)² ≤ 1` for every `F`. -/

open Finset RealInnerProductSpace

namespace ObtuseBessel

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pairwise obtuse vectors satisfy Pythagoras with `≤` for nonnegative coefficients. -/
theorem norm_sum_sq_le (s : Finset ι) (g : ι → E) (a : ι → ℝ) (ha : ∀ j ∈ s, 0 ≤ a j)
    (hg : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪g i, g j⟫ ≤ 0) :
    ‖∑ j ∈ s, a j • g j‖ ^ 2 ≤ ∑ j ∈ s, a j ^ 2 * ‖g j‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine sum_le_sum fun i hi => ?_
  rw [inner_sum, ← add_sum_erase s _ hi]
  have h1 : ∑ j ∈ s.erase i, ⟪a i • g i, a j • g j⟫ ≤ 0 := by
    refine sum_nonpos fun j hj => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    have hj' := mem_of_mem_erase hj
    exact mul_nonpos_of_nonneg_of_nonpos (ha i hi)
      (mul_nonpos_of_nonneg_of_nonpos (ha j hj') (hg i hi j hj' (ne_of_mem_erase hj).symm))
  have h2 : ⟪a i • g i, a i • g i⟫ = a i ^ 2 * ‖g i‖ ^ 2 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  linarith

/-- `∑ (⟪F, g j⟫⁺)² / ‖g j‖² ≤ ‖F‖²` for pairwise obtuse `g j`. -/
theorem bessel (s : Finset ι) (g : ι → E) (F : E)
    (hg : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪g i, g j⟫ ≤ 0) :
    ∑ j ∈ s, (max ⟪F, g j⟫ 0) ^ 2 / ‖g j‖ ^ 2 ≤ ‖F‖ ^ 2 := by
  classical
  set a : ι → ℝ := fun j => max ⟪F, g j⟫ 0 / ‖g j‖ ^ 2 with haDef
  have ha : ∀ j ∈ s, 0 ≤ a j := fun j _ => div_nonneg (le_max_right _ _) (sq_nonneg _)
  have h1 := norm_sum_sq_le s g a ha hg
  have h2 : 0 ≤ ‖F - ∑ j ∈ s, a j • g j‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, inner_sum] at h2
  have h3 : ∀ j ∈ s, (max ⟪F, g j⟫ 0) ^ 2 / ‖g j‖ ^ 2
      ≤ 2 * ⟪F, a j • g j⟫ - a j ^ 2 * ‖g j‖ ^ 2 := by
    intro j _
    rw [real_inner_smul_right]
    by_cases h0 : ‖g j‖ = 0
    · simp [haDef, h0]
    have hm : max ⟪F, g j⟫ 0 * ⟪F, g j⟫ = (max ⟪F, g j⟫ 0) ^ 2 := by
      rcases le_total ⟪F, g j⟫ 0 with h | h
      · simp [max_eq_right h]
      · rw [max_eq_left h]; ring
    have e : 2 * (a j * ⟪F, g j⟫) - a j ^ 2 * ‖g j‖ ^ 2 = (max ⟪F, g j⟫ 0) ^ 2 / ‖g j‖ ^ 2 := by
      simp only [haDef]
      rw [div_mul_eq_mul_div, hm]
      field_simp
      ring
    exact e.ge
  have h4 := sum_le_sum h3
  rw [sum_sub_distrib, ← mul_sum] at h4
  linarith

/-- Two obtuse vectors cannot both be close to `F`: `‖F‖² ≤ ‖F - g‖² + ‖F - k‖²`. -/
theorem norm_sq_le_residuals (F g k : E) (h : ⟪g, k⟫ ≤ 0) :
    ‖F‖ ^ 2 ≤ ‖F - g‖ ^ 2 + ‖F - k‖ ^ 2 := by
  have h1 : 0 ≤ ‖F - (g + k)‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, inner_add_right, norm_add_sq_real] at h1
  rw [norm_sub_sq_real, norm_sub_sq_real]
  linarith

end ObtuseBessel
