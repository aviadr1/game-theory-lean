import research.IntervalUrns.DetAllDegJacobiDefect
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Basic.Complex.Basic

/-!
# All-Degree Complex Hermitian PSD Determinantal Non-Pólya–Schur Lower Cutoff

This file extends our 100% basis-free Jacobi-defect sum-of-squares proof from real
symmetric PSD matrices (`DetAllDegJacobiDefect.lean`) to **complex Hermitian PSD matrices**
`A_j = X_jᴴ * X_j ∈ M_{d × d}(ℂ)` in **every dimension `d ≥ 1`**.

## Why Complex Hermitian Matters (Frontier Connections)

1. **Full generic locus of 4-variable real-stable / hyperbolic cubics (Buckley–Košir / Vinnikov)**:
   Real symmetric `3 × 3` determinantal cubics form a 17-dimensional subvariety of the
   20-dimensional space of 4-variable homogeneous cubics, whereas **complex Hermitian** `3 × 3`
   determinantal cubics have `4 × 9 − 16 = 20 = C(6, 3)` parameters and represent *every*
   smooth 4-variable hyperbolic cubic. Extending the all-degree non-Pólya–Schur lower-cutoff
   theorem to complex Hermitian PSD matrices therefore covers the full generic locus of
   4-variable real-stable cubics (and arbitrary degrees `d ≥ 1`, arbitrary `n ≥ 3` blocks).

2. **Complex Hermitian Determinantal Point Processes (DPPs)**:
   Covers GUE eigenvalue ensembles, magnetic / non-reversible spanning trees, Bergman/Ginibre
   kernels, and general complex Hermitian `L`-ensembles: conditioning on the non-Pólya–Schur
   lower-cutoff event `|T ∩ R| ≥ 1` preserves exact pairwise negative correlation for every
   pair `e, f ∉ R` in every dimension `d ≥ 1`.

3. **100% Basis-Free (Zero `Matrix.Spectrum`, Zero Eigenvalues)**:
   Even the positivity of `M.det` for complex Hermitian positive definite `M` is proved from
   scratch by Schur-complement induction (`Matrix.det_fromBlocks₁₁`), using only elementary
   matrix algebra and complex Cauchy–Schwarz.

## Main Results

- `isHermPD_det_pos`: Every `d × d` complex Hermitian PD matrix has real, strictly positive
  determinant (`(M.det).im = 0 ∧ 0 < (M.det).re`), proved basis-free by Schur complement.
- `herm_inv_sub_add_inv_psd`: Basis-free complex Hermitian Loewner inversion monotonicity:
  `B⁻¹ - (B + E)⁻¹ = (B + E)⁻¹ (E + E B⁻¹ E) (B + E)⁻¹ ⪰ 0`.
- `det_herm_all_deg_basis_free_sos_id` / `det_herm_all_deg_basis_free_sos`: Exact all-degree
  complex Hermitian basis-free SOS identity for the non-Pólya–Schur lower cutoff `α ≤ 1`.
- `det_herm_all_deg_lower_cutoff_rr2`: Full all-`d`, all-`n` complex Hermitian PSD determinantal
  lower-cutoff `RR₂` theorem (for arbitrary ranks `rB, rE, ru, rv` and every `α ≤ 1`).
- `herm_dpp_lower_cutoff_neg_corr`: Exact pairwise negative correlation under `|T ∩ R| ≥ 1`
  for every complex Hermitian rank-1 frame / `L`-ensemble DPP.
-/

open scoped Matrix BigOperators

namespace Research.IntervalUrns.DetAllDegHermitian

open IntervalUrns.DetAllDegJacobiDefect

/-! ### 1. Complex Hermitian PSD & PD Matrices (Basis-Free) -/

/-- A complex `d × d` matrix is Hermitian positive semidefinite if `Mᴴ = M` and
`Re(xᴴ M x) ≥ 0` for all `x : Fin d → ℂ`. -/
def IsHermPSD {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  Mᴴ = M ∧ ∀ x : Fin d → ℂ, 0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re

/-- A complex `d × d` matrix is Hermitian positive definite if `Mᴴ = M` and
`Re(xᴴ M x) > 0` for all nonzero `x : Fin d → ℂ`. -/
def IsHermPD {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  Mᴴ = M ∧ ∀ x : Fin d → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ (M *ᵥ x)).re

lemma IsHermPD.toPSD {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : IsHermPD M) : IsHermPSD M := by
  refine ⟨hM.1, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  · exact le_of_lt (hM.2 x hx)

lemma herm_sesqui_conj {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : Mᴴ = M)
    (x y : Fin d → ℂ) :
    star (star x ⬝ᵥ (M *ᵥ y)) = star y ⬝ᵥ (M *ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hij : star (M i j) = M j i := by
    have := congr_fun (congr_fun hM j) i
    simpa [Matrix.conjTranspose_apply] using this
  rw [hij]
  ring

lemma herm_quad_im_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : Mᴴ = M)
    (x : Fin d → ℂ) :
    (star x ⬝ᵥ (M *ᵥ x)).im = 0 := by
  have h := herm_sesqui_conj hM x x
  have him := congr_arg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

lemma herm_quad_eq_ofReal {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : Mᴴ = M)
    (x : Fin d → ℂ) :
    star x ⬝ᵥ (M *ᵥ x) = ((star x ⬝ᵥ (M *ᵥ x)).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [herm_quad_im_zero hM x]

lemma star_dotProduct_self_re {r : ℕ} (v : Fin r → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i : Fin r, Complex.normSq (v i) := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : star (v i) * v i = (Complex.normSq (v i) : ℂ) := by
    rw [mul_comm]; exact Complex.mul_conj (v i)
  rw [h, Complex.ofReal_re]

lemma star_dotProduct_self_nonneg {r : ℕ} (v : Fin r → ℂ) :
    0 ≤ (star v ⬝ᵥ v).re := by
  rw [star_dotProduct_self_re]
  exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (v i)

lemma star_dotProduct_self_pos {r : ℕ} {v : Fin r → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ v).re := by
  rw [star_dotProduct_self_re]
  have ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push_neg at h; exact hv (funext h)
  have hpos : 0 < Complex.normSq (v i) := Complex.normSq_pos.mpr hi
  have hle : Complex.normSq (v i) ≤ ∑ j : Fin r, Complex.normSq (v j) :=
    Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ i)
  linarith

lemma isHermPSD_conjTranspose_mul_self {d r : ℕ} (X : Matrix (Fin r) (Fin d) ℂ) :
    IsHermPSD (Xᴴ * X) := by
  refine ⟨by simp [Matrix.conjTranspose_mul], fun x => ?_⟩
  have h : star x ⬝ᵥ ((Xᴴ * X) *ᵥ x) = star (X *ᵥ x) ⬝ᵥ (X *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  rw [h]
  exact star_dotProduct_self_nonneg (X *ᵥ x)

/-- Complex rank-1 Hermitian PSD matrix `v vᴴ`. -/
def rank1H {d : ℕ} (v : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => v i * star (v j)

lemma isHermPSD_rank1H {d : ℕ} (v : Fin d → ℂ) : IsHermPSD (rank1H v) := by
  refine ⟨?_, fun x => ?_⟩
  · ext i j; simp [rank1H, Matrix.conjTranspose_apply, mul_comm]
  · have h : star x ⬝ᵥ (rank1H v *ᵥ x) =
        star (star v ⬝ᵥ x) * (star v ⬝ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, rank1H, Matrix.of_apply, Pi.star_apply,
        star_sum, star_mul', star_star]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _

lemma isHermPD_smul_one {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    IsHermPD ((ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      star_mul', Complex.star_def, Complex.conj_ofReal]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  · have h : star x ⬝ᵥ (((ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ x) =
        (ε : ℂ) * (star x ⬝ᵥ x) := by
      simp [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hε (star_dotProduct_self_pos hx)

lemma isHermPSD_add {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsHermPSD A) (hB : IsHermPSD B) : IsHermPSD (A + B) := by
  refine ⟨by rw [Matrix.conjTranspose_add, hA.1, hB.1], fun x => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  exact add_nonneg (hA.2 x) (hB.2 x)

lemma isHermPD_add_isHermPSD {d : ℕ} {B E : Matrix (Fin d) (Fin d) ℂ}
    (hB : IsHermPD B) (hE : IsHermPSD E) : IsHermPD (B + E) := by
  refine ⟨by rw [Matrix.conjTranspose_add, hB.1, hE.1], fun x hx => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  exact add_pos_of_pos_of_nonneg (hB.2 x hx) (hE.2 x)

lemma isHermPSD_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin d) (Fin d) ℂ)
    (hf : ∀ i ∈ s, IsHermPSD (f i)) : IsHermPSD (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨by simp, fun x => by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isHermPSD_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isHermPSD_conj {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : IsHermPSD M)
    (P : Matrix (Fin d) (Fin d) ℂ) : IsHermPSD (Pᴴ * M * P) := by
  refine ⟨by simp [Matrix.conjTranspose_mul, hM.1, Matrix.mul_assoc], fun x => ?_⟩
  have h : star x ⬝ᵥ ((Pᴴ * M * P) *ᵥ x) = star (P *ᵥ x) ⬝ᵥ (M *ᵥ (P *ᵥ x)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    simp [Matrix.vecMul_conjTranspose]
  rw [h]
  exact hM.2 (P *ᵥ x)

/-! ### 2. Basis-Free Positivity of Determinant for Complex Hermitian PD Matrices -/

/-- **Basis-free Schur-complement positivity of complex Hermitian PD determinants**:
every `d × d` complex Hermitian positive definite matrix has real, strictly positive
determinant. Uses `Matrix.det_fromBlocks₁₁` and induction on `d` (zero `Matrix.Spectrum`). -/
theorem isHermPD_det_pos : ∀ {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ},
    IsHermPD M → (M.det).im = 0 ∧ 0 < (M.det).re
  | 0, M, _ => by simp [Matrix.det_isEmpty]
  | d + 1, M, hM => by
    -- Reindex `Fin (d + 1)` as `Fin 1 ⊕ Fin d` via `finSumFinEquiv`
    let e : Fin 1 ⊕ Fin d ≃ Fin (d + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 d))
    let M' : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℂ := Matrix.reindex e.symm e.symm M
    have hdet_eq : M.det = M'.det := by
      simpa [M'] using (Matrix.det_reindex_self e.symm M).symm
    let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.toBlocks₁₁ M'
    let B : Matrix (Fin 1) (Fin d) ℂ := Matrix.toBlocks₁₂ M'
    let C : Matrix (Fin d) (Fin 1) ℂ := Matrix.toBlocks₂₁ M'
    let D : Matrix (Fin d) (Fin d) ℂ := Matrix.toBlocks₂₂ M'
    have hM'_blocks : M' = Matrix.fromBlocks A B C D := (Matrix.fromBlocks_toBlocks M').symm
    -- Top-left entry `m0 = M 0 0` is real and strictly positive
    let e0 : Fin (d + 1) → ℂ := Pi.single 0 1
    have he0_ne : e0 ≠ 0 := by
      intro h; have := congr_fun h 0; simp [e0] at this
    have hm0_quad : star e0 ⬝ᵥ (M *ᵥ e0) = M 0 0 := by
      simp [e0, dotProduct, Matrix.mulVec, Pi.single_apply]
    have hm0_im : (M 0 0).im = 0 := by
      rw [← hm0_quad]; exact herm_quad_im_zero hM.1 e0
    have hm0_pos : 0 < (M 0 0).re := by
      rw [← hm0_quad]; exact hM.2 e0 he0_ne
    have hm0_ne : M 0 0 ≠ 0 := by
      intro h; rw [h, Complex.zero_re] at hm0_pos; exact lt_irrefl 0 hm0_pos
    have hA00 : A 0 0 = M 0 0 := by
      simp only [A, M', e, Matrix.toBlocks₁₁, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply]
      congr 1 <;> (ext; simp)
    -- `A` is invertible with inverse `![![(M 0 0)⁻¹]]`
    let Ainv : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => (M 0 0)⁻¹
    letI : Invertible A :=
      ⟨Ainv, by
        ext i j; fin_cases i; fin_cases j
        simp [Ainv, Matrix.mul_apply, hA00, inv_mul_cancel₀ hm0_ne],
       by
        ext i j; fin_cases i; fin_cases j
        simp [Ainv, Matrix.mul_apply, hA00, mul_inv_cancel₀ hm0_ne]⟩
    have hAinv_val : ⅟A = Ainv := rfl
    -- Schur complement `S = D - C * ⅟A * B`
    let S : Matrix (Fin d) (Fin d) ℂ := D - C * ⅟A * B
    have hdet_schur : M.det = M 0 0 * S.det := by
      rw [hdet_eq, hM'_blocks, Matrix.det_fromBlocks₁₁]
      have hAdet : A.det = M 0 0 := by rw [Matrix.det_fin_one, hA00]
      rw [hAdet]
    -- Prove `S` is `IsHermPD`
    have hC_eq : C = Bᴴ := by
      ext i j; fin_cases j
      have hH := congr_fun (congr_fun hM.1 (e (Sum.inr i))) (e (Sum.inl 0))
      simpa [C, B, M', Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.conjTranspose_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply] using hH.symm
    have hD_herm : Dᴴ = D := by
      ext i j
      have hH := congr_fun (congr_fun hM.1 (e (Sum.inr i))) (e (Sum.inr j))
      simpa [D, M', Matrix.toBlocks₂₂, Matrix.conjTranspose_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply] using hH
    have hm0_star : star (M 0 0) = M 0 0 := by
      apply Complex.ext
      · simp
      · simp [hm0_im]
    have hAinv_herm : (⅟A)ᴴ = ⅟A := by
      rw [hAinv_val]; ext i j; fin_cases i; fin_cases j
      simp [Ainv, Matrix.conjTranspose_apply, hm0_star]
    have hS_herm : Sᴴ = S := by
      dsimp only [S]
      rw [Matrix.conjTranspose_sub, hD_herm, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hC_eq, Matrix.conjTranspose_conjTranspose, hAinv_herm, Matrix.mul_assoc]
    have hS_pd : IsHermPD S := by
      refine ⟨hS_herm, fun w hw => ?_⟩
      -- Construct `z' : Fin 1 ⊕ Fin d → ℂ` with `z' (inl 0) = -(M 0 0)⁻¹ * (B *ᵥ w) 0` and `z' (inr j) = w j`
      let u : Fin 1 → ℂ := -(⅟A *ᵥ (B *ᵥ w))
      let z' : Fin 1 ⊕ Fin d → ℂ := Sum.elim u w
      let z : Fin (d + 1) → ℂ := z' ∘ e.symm
      have hz_ne : z ≠ 0 := by
        intro hz
        apply hw; ext j
        have := congr_fun hz (e (Sum.inr j))
        simpa [z, z'] using this
      have hquad_eq : star z ⬝ᵥ (M *ᵥ z) = star w ⬝ᵥ (S *ᵥ w) := by
        have h1 : star z ⬝ᵥ (M *ᵥ z) = star z' ⬝ᵥ (M' *ᵥ z') := by
          simp only [z, M', dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
            Function.comp_apply, Pi.star_apply]
          rw [← e.symm.sum_comp]
          refine Finset.sum_congr rfl fun p _ => ?_
          congr 1
          rw [← e.symm.sum_comp]
          simp
        rw [h1, hM'_blocks]
        have hblock : Matrix.fromBlocks A B C D *ᵥ Sum.elim u w =
            Sum.elim (A *ᵥ u + B *ᵥ w) (C *ᵥ u + D *ᵥ w) := by
          simpa using Matrix.fromBlocks_mulVec A B C D (Sum.elim u w)
        have htop : A *ᵥ u + B *ᵥ w = 0 := by
          dsimp only [u]
          rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, mul_invOf_self, Matrix.one_mulVec,
            neg_add_cancel]
        have hbot : C *ᵥ u + D *ᵥ w = S *ᵥ w := by
          dsimp only [u, S]
          rw [Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          abel
        dsimp only [z']
        rw [hblock, htop, hbot]
        simp [dotProduct, Fintype.sum_sum_type]
      rw [← hquad_eq]
      exact hM.2 z hz_ne
    have ⟨hSim, hSpos⟩ := isHermPD_det_pos hS_pd
    rw [hdet_schur]
    refine ⟨?_, ?_⟩
    · rw [Complex.mul_im, hm0_im, hSim]; ring
    · rw [Complex.mul_re, hm0_im, hSim, mul_zero, sub_zero]
      exact mul_pos hm0_pos hSpos

lemma isHermPD_det_ne_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : IsHermPD M) :
    M.det ≠ 0 := by
  intro h
  have hpos := (isHermPD_det_pos hM).2
  rw [h, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

lemma isHermPD_inv {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : IsHermPD M) :
    IsHermPD M⁻¹ := by
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (isHermPD_det_ne_zero hM)
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hunit
  have hmul' : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hunit
  have hH : (M⁻¹)ᴴ = M⁻¹ := by
    have h1 : M * (M⁻¹)ᴴ = 1 := by
      calc M * (M⁻¹)ᴴ = Mᴴ * (M⁻¹)ᴴ := by rw [hM.1]
        _ = (M⁻¹ * M)ᴴ := (Matrix.conjTranspose_mul M⁻¹ M).symm
        _ = (1 : Matrix (Fin d) (Fin d) ℂ)ᴴ := by rw [hmul']
        _ = 1 := Matrix.conjTranspose_one
    calc (M⁻¹)ᴴ = (M⁻¹ * M) * (M⁻¹)ᴴ := by rw [hmul', Matrix.one_mul]
      _ = M⁻¹ * (M * (M⁻¹)ᴴ) := Matrix.mul_assoc _ _ _
      _ = M⁻¹ := by rw [h1, Matrix.mul_one]
  refine ⟨hH, fun x hx => ?_⟩
  have hne : M⁻¹ *ᵥ x ≠ 0 := by
    intro h0
    have : x = 0 := by
      calc x = (M * M⁻¹) *ᵥ x := by rw [hmul, Matrix.one_mulVec]
        _ = M *ᵥ (M⁻¹ *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    exact hx this
  have hquad : star x ⬝ᵥ (M⁻¹ *ᵥ x) = star (M⁻¹ *ᵥ x) ⬝ᵥ (M *ᵥ (M⁻¹ *ᵥ x)) := by
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : star (M⁻¹ i j) = M⁻¹ j i := by
      have := congr_fun (congr_fun hH j) i
      simpa [Matrix.conjTranspose_apply] using this
    rw [hij]
    ring
  rw [hquad]
  exact hM.2 (M⁻¹ *ᵥ x) hne

/-- Basis-free complex Hermitian Loewner inversion monotonicity:
if `B ≻ 0` and `E ⪰ 0`, then `B⁻¹ - (B + E)⁻¹ ⪰ 0`. -/
theorem herm_inv_sub_add_inv_psd {d : ℕ} {B E : Matrix (Fin d) (Fin d) ℂ}
    (hB : IsHermPD B) (hE : IsHermPSD E) :
    IsHermPSD (B⁻¹ - (B + E)⁻¹) := by
  have hA : IsHermPD (B + E) := isHermPD_add_isHermPSD hB hE
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr (isHermPD_det_ne_zero hB)
  have hAu : IsUnit (B + E).det := isUnit_iff_ne_zero.mpr (isHermPD_det_ne_zero hA)
  have hid : B⁻¹ - (B + E)⁻¹ = (B + E)⁻¹ * (E + E * B⁻¹ * E) * (B + E)⁻¹ := by
    have hB1 : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hBu
    have hB2 : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hBu
    have hA1 : (B + E) * (B + E)⁻¹ = 1 := Matrix.mul_nonsing_inv (B + E) hAu
    have hA2 : (B + E)⁻¹ * (B + E) = 1 := Matrix.nonsing_inv_mul (B + E) hAu
    have hmid : (B + E) * (B⁻¹ - (B + E)⁻¹) * (B + E) = E + E * B⁻¹ * E := by
      calc (B + E) * (B⁻¹ - (B + E)⁻¹) * (B + E)
          = ((B + E) * B⁻¹ - (B + E) * (B + E)⁻¹) * (B + E) := by rw [Matrix.mul_sub]
        _ = (B * B⁻¹ + E * B⁻¹ - 1) * (B + E) := by rw [Matrix.add_mul, hA1]
        _ = (E * B⁻¹) * (B + E) := by rw [hB1, add_sub_cancel_left]
        _ = E * B⁻¹ * B + E * B⁻¹ * E := Matrix.mul_add _ _ _
        _ = E * (B⁻¹ * B) + E * B⁻¹ * E := by rw [Matrix.mul_assoc]
        _ = E + E * B⁻¹ * E := by rw [hB2, Matrix.mul_one]
    calc B⁻¹ - (B + E)⁻¹
        = ((B + E)⁻¹ * (B + E)) * (B⁻¹ - (B + E)⁻¹) * ((B + E) * (B + E)⁻¹) := by
          rw [hA2, hA1, Matrix.one_mul, Matrix.mul_one]
      _ = (B + E)⁻¹ * ((B + E) * (B⁻¹ - (B + E)⁻¹) * (B + E)) * (B + E)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = (B + E)⁻¹ * (E + E * B⁻¹ * E) * (B + E)⁻¹ := by rw [hmid]
  rw [hid]
  have hEBE : IsHermPSD (E * B⁻¹ * E) := by
    have h := isHermPSD_conj (isHermPD_inv hB).toPSD E
    rwa [hE.1] at h
  have hinner : IsHermPSD (E + E * B⁻¹ * E) := isHermPSD_add hE hEBE
  have hconj := isHermPSD_conj hinner (B + E)⁻¹
  rwa [(isHermPD_inv hA).1] at hconj

/-! ### 3. Complex Hermitian `2 × 2` Gram Matrix & Cauchy–Schwarz -/

/-- `2 × 2` complex Hermitian Gram matrix of `M` on `(x, y)`. -/
def gram2H {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (x y : Fin d → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![star x ⬝ᵥ (M *ᵥ x), star x ⬝ᵥ (M *ᵥ y)],
              ![star y ⬝ᵥ (M *ᵥ x), star y ⬝ᵥ (M *ᵥ y)]]

lemma gram2H_det {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (x y : Fin d → ℂ) :
    (gram2H M x y).det =
      (star x ⬝ᵥ (M *ᵥ x)) * (star y ⬝ᵥ (M *ᵥ y)) -
        (star x ⬝ᵥ (M *ᵥ y)) * (star y ⬝ᵥ (M *ᵥ x)) := by
  rw [Matrix.det_fin_two]
  simp [gram2H]

lemma gram2H_det_of_herm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : Mᴴ = M)
    (x y : Fin d → ℂ) :
    (gram2H M x y).det =
      (((star x ⬝ᵥ (M *ᵥ x)).re * (star y ⬝ᵥ (M *ᵥ y)).re -
          Complex.normSq (star x ⬝ᵥ (M *ᵥ y)) : ℝ) : ℂ) := by
  rw [gram2H_det, ← herm_sesqui_conj hM x y, Complex.star_def, Complex.mul_conj]
  nth_rw 1 [herm_quad_eq_ofReal hM x]
  nth_rw 1 [herm_quad_eq_ofReal hM y]
  push_cast
  ring

lemma det_gram2H_nonneg_of_psd {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : IsHermPSD M)
    (x y : Fin d → ℂ) :
    (gram2H M x y).det.im = 0 ∧ 0 ≤ (gram2H M x y).det.re := by
  rw [gram2H_det_of_herm hM.1 x y, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  set a : ℝ := (star x ⬝ᵥ (M *ᵥ x)).re
  set b : ℝ := (star y ⬝ᵥ (M *ᵥ y)).re
  set c : ℂ := star x ⬝ᵥ (M *ᵥ y)
  have ha : 0 ≤ a := hM.2 x
  have hb : 0 ≤ b := hM.2 y
  -- For any `t : ℂ`, `0 ≤ Re((t • x + y)ᴴ M (t • x + y))`
  have hquad : ∀ t : ℂ, 0 ≤ Complex.normSq t * a + 2 * (star t * c).re + b := by
    intro t
    have h0 := hM.2 (t • x + y)
    have hexp : star (t • x + y) ⬝ᵥ (M *ᵥ (t • x + y)) =
        (star t * t) * (star x ⬝ᵥ (M *ᵥ x)) +
        star t * (star x ⬝ᵥ (M *ᵥ y)) +
        t * (star y ⬝ᵥ (M *ᵥ x)) +
        (star y ⬝ᵥ (M *ᵥ y)) := by
      simp only [Pi.star_def, Pi.add_apply, Pi.smul_apply, star_add, star_smul,
        Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    have hst : star t * t = (Complex.normSq t : ℂ) := by
      rw [mul_comm, Complex.star_def]; exact Complex.mul_conj t
    have htc : (t * star c).re = (star t * c).re := by
      have : t * star c = star (star t * c) := by simp [mul_comm]
      rw [this, Complex.star_def, Complex.conj_re]
    have h1 : ((star t * t) * (star x ⬝ᵥ (M *ᵥ x))).re = Complex.normSq t * a := by
      rw [hst, herm_quad_eq_ofReal hM.1 x]
      simp [a]
    rw [hexp, ← herm_sesqui_conj hM.1 x y, Complex.add_re, Complex.add_re, Complex.add_re,
      h1, htc] at h0
    linarith
  by_cases ha0 : a = 0
  · -- If `a = 0`, then `c = 0` (take `t = -r • c` for large real `r`)
    by_contra hlt
    push_neg at hlt
    rw [ha0, zero_mul, zero_sub] at hlt
    have hcn : 0 < Complex.normSq c := by linarith
    let r : ℝ := (b + 1) / (2 * Complex.normSq c)
    have h := hquad (-(r : ℂ) * c)
    rw [ha0, mul_zero, zero_add] at h
    have hstar : star (-(r : ℂ) * c) * c = -((r * Complex.normSq c : ℝ) : ℂ) := by
      simp only [star_mul', star_neg, Complex.star_def, Complex.conj_ofReal]
      have : star c * c = (Complex.normSq c : ℂ) := by rw [mul_comm]; exact Complex.mul_conj c
      calc -(r : ℂ) * (starRingEnd ℂ) c * c = -(r : ℂ) * (star c * c) := by
            simp [Complex.star_def, mul_assoc]
        _ = -(r : ℂ) * (Complex.normSq c : ℂ) := by rw [this]
        _ = -((r * Complex.normSq c : ℝ) : ℂ) := by push_cast; ring
    rw [hstar, Complex.neg_re, Complex.ofReal_re] at h
    have hr : 2 * (r * Complex.normSq c) = b + 1 := by
      dsimp only [r]; field_simp [ne_of_gt hcn]
    linarith
  · -- If `a > 0`, choose `t = -(c / a)`
    have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h := hquad (-(c / (a : ℂ)))
    have hns : Complex.normSq (-(c / (a : ℂ))) = Complex.normSq c / a ^ 2 := by
      rw [Complex.normSq_neg, Complex.normSq_div, Complex.normSq_ofReal]; ring
    have hsc : (star (-(c / (a : ℂ))) * c).re = -(Complex.normSq c / a) := by
      have h1 : star (-(c / (a : ℂ))) * c = -((Complex.normSq c / a : ℝ) : ℂ) := by
        simp only [star_neg, star_div₀, Complex.star_def, Complex.conj_ofReal]
        have hmul : (starRingEnd ℂ) c * c = (Complex.normSq c : ℂ) := by
          rw [mul_comm]; exact Complex.mul_conj c
        rw [neg_mul, div_mul_eq_mul_div, hmul]
        push_cast; ring
      rw [h1, Complex.neg_re, Complex.ofReal_re]
    rw [hns, hsc] at h
    have hcalc : Complex.normSq c / a ^ 2 * a + 2 * -(Complex.normSq c / a) + b =
        (a * b - Complex.normSq c) / a := by
      field_simp [ne_of_gt hapos]; ring
    rw [hcalc] at h
    exact (div_nonneg_iff.mp h).elim (fun h1 => h1.1) (fun h2 => by linarith)

/-! ### 4. Universal All-Degree Complex Hermitian Basis-Free SOS Identity -/

/-- **Universal all-degree complex Hermitian basis-free SOS identity**:
for `B ≻ 0`, `E ⪰ 0`, `A = B + E`, `c = 1 - α`, and `W = (det A) A⁻¹ - c (det B) B⁻¹`,
the `RR₂` defect on any `x, y : Fin d → ℂ` equals the exact sum of two manifestly
nonnegative real terms:
`‖xᴴ W y‖² + c · (det A) · (det B) · det(gram2H (B⁻¹ - A⁻¹) x y)`. -/
theorem det_herm_all_deg_basis_free_sos_id {d : ℕ}
    (B E : Matrix (Fin d) (Fin d) ℂ) (hB : IsHermPD B) (hE : IsHermPSD E)
    (α : ℝ) (x y : Fin d → ℂ) :
    let A := B + E
    let c : ℂ := ((1 - α : ℝ) : ℂ)
    let W := A.det • A⁻¹ - (c * B.det) • B⁻¹
    ((star x ⬝ᵥ (W *ᵥ x)) * (star y ⬝ᵥ (W *ᵥ y)) -
      (A.det - c * B.det) *
        (A.det * (gram2H A⁻¹ x y).det - c * B.det * (gram2H B⁻¹ x y).det)).re =
      Complex.normSq (star x ⬝ᵥ (W *ᵥ y)) +
        (1 - α) * (A.det).re * (B.det).re * (gram2H (B⁻¹ - A⁻¹) x y).det.re := by
  intro A c W
  have hA : IsHermPD A := isHermPD_add_isHermPSD hB hE
  have hAinv := isHermPD_inv hA
  have hBinv := isHermPD_inv hB
  have hW_herm : Wᴴ = W := by
    have hAdet_star : star A.det = A.det := by
      apply Complex.ext
      · simp
      · simp [(isHermPD_det_pos hA).1]
    have hBdet_star : star B.det = B.det := by
      apply Complex.ext
      · simp
      · simp [(isHermPD_det_pos hB).1]
    have hc_star : star c = c := by simp [c, Complex.star_def]
    dsimp only [W]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      hAinv.1, hBinv.1, hAdet_star, star_mul', hBdet_star, hc_star, mul_comm]
  have hW_gram : gram2H W x y = A.det • gram2H A⁻¹ x y - (c * B.det) • gram2H B⁻¹ x y := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [gram2H, W, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
  have hdiff_gram : gram2H B⁻¹ x y - gram2H A⁻¹ x y = gram2H (B⁻¹ - A⁻¹) x y := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [gram2H, Matrix.sub_mulVec, dotProduct_sub]
  -- Apply the universal `2 × 2` Jacobi-defect ring identity over `ℂ`!
  have hjac := det2_jacobi_defect A.det B.det c (gram2H A⁻¹ x y) (gram2H B⁻¹ x y)
  have hWdet : (gram2H W x y).det =
      (star x ⬝ᵥ (W *ᵥ x)) * (star y ⬝ᵥ (W *ᵥ y)) -
        (Complex.normSq (star x ⬝ᵥ (W *ᵥ y)) : ℂ) := by
    rw [gram2H_det, ← herm_sesqui_conj hW_herm x y, Complex.star_def, Complex.mul_conj]
  have hC_eq :
      (star x ⬝ᵥ (W *ᵥ x)) * (star y ⬝ᵥ (W *ᵥ y)) -
        (A.det - c * B.det) *
          (A.det * (gram2H A⁻¹ x y).det - c * B.det * (gram2H B⁻¹ x y).det) =
      (Complex.normSq (star x ⬝ᵥ (W *ᵥ y)) : ℂ) +
        c * A.det * B.det * (gram2H (B⁻¹ - A⁻¹) x y).det := by
    rw [← hW_gram, hWdet, hdiff_gram] at hjac
    linear_combination hjac
  rw [hC_eq, Complex.add_re, Complex.ofReal_re]
  have hAim := (isHermPD_det_pos hA).1
  have hBim := (isHermPD_det_pos hB).1
  have hDim := (det_gram2H_nonneg_of_psd (herm_inv_sub_add_inv_psd hB hE) x y).1
  have hc_re : c.re = 1 - α := Complex.ofReal_re (1 - α)
  have hc_im : c.im = 0 := Complex.ofReal_im (1 - α)
  simp only [Complex.mul_re, Complex.mul_im, hc_re, hc_im, hAim, hBim, hDim]
  ring

/-- Nonnegativity of the all-degree complex Hermitian basis-free SOS defect for `α ≤ 1`. -/
theorem det_herm_all_deg_basis_free_sos {d : ℕ}
    (B E : Matrix (Fin d) (Fin d) ℂ) (hB : IsHermPD B) (hE : IsHermPSD E)
    {α : ℝ} (hα : α ≤ 1) (x y : Fin d → ℂ) :
    let A := B + E
    let c : ℂ := ((1 - α : ℝ) : ℂ)
    let W := A.det • A⁻¹ - (c * B.det) • B⁻¹
    0 ≤ ((star x ⬝ᵥ (W *ᵥ x)) * (star y ⬝ᵥ (W *ᵥ y)) -
      (A.det - c * B.det) *
        (A.det * (gram2H A⁻¹ x y).det - c * B.det * (gram2H B⁻¹ x y).det)).re := by
  intro A c W
  rw [det_herm_all_deg_basis_free_sos_id B E hB hE α x y]
  have hA : IsHermPD A := isHermPD_add_isHermPSD hB hE
  have h1 : 0 ≤ Complex.normSq (star x ⬝ᵥ (W *ᵥ y)) := Complex.normSq_nonneg _
  have h2 : 0 ≤ 1 - α := sub_nonneg.mpr hα
  have h3 : 0 ≤ (A.det).re := le_of_lt (isHermPD_det_pos hA).2
  have h4 : 0 ≤ (B.det).re := le_of_lt (isHermPD_det_pos hB).2
  have h5 : 0 ≤ (gram2H (B⁻¹ - A⁻¹) x y).det.re :=
    (det_gram2H_nonneg_of_psd (herm_inv_sub_add_inv_psd hB hE) x y).2
  exact add_nonneg h1 (mul_nonneg (mul_nonneg (mul_nonneg h2 h3) h4) h5)

/-! ### 5. All-Degree Complex Bivariate Determinant Expansion & Lower-Cutoff `RR₂` -/

/-- Bivariate complex polynomial `det(M + x · Au + y · Av)` as `Polynomial (Polynomial ℂ)`. -/
noncomputable def detBivarC {d : ℕ} (M Au Av : Matrix (Fin d) (Fin d) ℂ) :
    Polynomial (Polynomial ℂ) :=
  (Matrix.of fun i j =>
    Polynomial.C (Polynomial.C (M i j)) +
    Polynomial.X * Polynomial.C (Polynomial.C (Au i j)) +
    Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (Av i j))).det

/-- Coefficient of `x^k y^l` in a complex bivariate polynomial. -/
noncomputable def bivarCoeffC (P : Polynomial (Polynomial ℂ)) (k l : ℕ) : ℂ :=
  (P.coeff k).coeff l

private lemma coeff_finset_sumC {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma bivarCoeffC_mul_11 (p q : Polynomial (Polynomial ℂ)) :
    bivarCoeffC (p * q) 1 1 =
      bivarCoeffC p 0 0 * bivarCoeffC q 1 1 +
      bivarCoeffC p 1 0 * bivarCoeffC q 0 1 +
      bivarCoeffC p 0 1 * bivarCoeffC q 1 0 +
      bivarCoeffC p 1 1 * bivarCoeffC q 0 0 := by
  have h1 : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  simp only [bivarCoeffC, Polynomial.coeff_mul, h1, Finset.sum_insert, Finset.mem_singleton,
    Finset.sum_singleton, Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self, not_false_eq_true,
    Polynomial.coeff_add]
  ring

private lemma detBivarC_one_coeffs {d : ℕ} (Au Av : Matrix (Fin d) (Fin d) ℂ) :
    bivarCoeffC (detBivarC 1 Au Av) 0 0 = 1 ∧
    bivarCoeffC (detBivarC 1 Au Av) 1 0 = Au.trace ∧
    bivarCoeffC (detBivarC 1 Au Av) 0 1 = Av.trace ∧
    bivarCoeffC (detBivarC 1 Au Av) 1 1 =
      Au.trace * Av.trace - (Au * Av).trace := by
  classical
  let E (i j : Fin d) : Polynomial (Polynomial ℂ) :=
    Polynomial.C (Polynomial.C ((1 : Matrix (Fin d) (Fin d) ℂ) i j)) +
    Polynomial.X * Polynomial.C (Polynomial.C (Au i j)) +
    Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (Av i j))
  have hE00 : ∀ i j, bivarCoeffC (E i j) 0 0 = if i = j then 1 else 0 := by
    intro i j; by_cases h : i = j <;> simp [E, bivarCoeffC, Matrix.one_apply, h]
  have hE10 : ∀ i j, bivarCoeffC (E i j) 1 0 = Au i j := by
    intro i j; simp [E, bivarCoeffC]
  have hE01 : ∀ i j, bivarCoeffC (E i j) 0 1 = Av i j := by
    intro i j; simp [E, bivarCoeffC]
  have hE11 : ∀ i j, bivarCoeffC (E i j) 1 1 = 0 := by
    intro i j; simp [E, bivarCoeffC]
  have hprod00 : ∀ (s : Finset (Fin d)) (f : Fin d → Polynomial (Polynomial ℂ)),
      bivarCoeffC (∏ i ∈ s, f i) 0 0 = ∏ i ∈ s, bivarCoeffC (f i) 0 0 := by
    intro s f; induction s using Finset.induction with
    | empty => simp [bivarCoeffC]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih]
      simp [bivarCoeffC, Polynomial.mul_coeff_zero]
  have hprod10 : ∀ (s : Finset (Fin d)) (f : Fin d → Polynomial (Polynomial ℂ)),
      bivarCoeffC (∏ i ∈ s, f i) 1 0 =
        ∑ i ∈ s, bivarCoeffC (f i) 1 0 * ∏ j ∈ s.erase i, bivarCoeffC (f j) 0 0 := by
    intro s f; induction s using Finset.induction with
    | empty => simp [bivarCoeffC, Polynomial.coeff_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
      have hmul : bivarCoeffC (f a * ∏ i ∈ s, f i) 1 0 =
          bivarCoeffC (f a) 0 0 * bivarCoeffC (∏ i ∈ s, f i) 1 0 +
          bivarCoeffC (f a) 1 0 * bivarCoeffC (∏ i ∈ s, f i) 0 0 := by
        simp [bivarCoeffC, Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]
      rw [hmul, ih, hprod00, Finset.mul_sum, add_comm]
      congr 1; refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
      ring
  have hprod01 : ∀ (s : Finset (Fin d)) (f : Fin d → Polynomial (Polynomial ℂ)),
      bivarCoeffC (∏ i ∈ s, f i) 0 1 =
        ∑ i ∈ s, bivarCoeffC (f i) 0 1 * ∏ j ∈ s.erase i, bivarCoeffC (f j) 0 0 := by
    intro s f; induction s using Finset.induction with
    | empty => simp [bivarCoeffC, Polynomial.coeff_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
      have hmul : bivarCoeffC (f a * ∏ i ∈ s, f i) 0 1 =
          bivarCoeffC (f a) 0 0 * bivarCoeffC (∏ i ∈ s, f i) 0 1 +
          bivarCoeffC (f a) 0 1 * bivarCoeffC (∏ i ∈ s, f i) 0 0 := by
        simp [bivarCoeffC, Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]
      rw [hmul, ih, hprod00, Finset.mul_sum, add_comm]
      congr 1; refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
      ring
  have hprod11 : ∀ (s : Finset (Fin d)) (f : Fin d → Polynomial (Polynomial ℂ)),
      (∀ i ∈ s, bivarCoeffC (f i) 1 1 = 0) →
      bivarCoeffC (∏ i ∈ s, f i) 1 1 =
        ∑ i ∈ s, ∑ j ∈ s.erase i,
          bivarCoeffC (f i) 1 0 * bivarCoeffC (f j) 0 1 *
            ∏ k ∈ (s.erase i).erase j, bivarCoeffC (f k) 0 0 := by
    intro s f hf11; induction s using Finset.induction with
    | empty => simp [bivarCoeffC, Polynomial.coeff_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, bivarCoeffC_mul_11,
        hf11 a (Finset.mem_insert_self a s), zero_mul, add_zero,
        ih (fun i hi => hf11 i (Finset.mem_insert_of_mem hi)),
        hprod10, hprod01, Finset.sum_insert ha, Finset.erase_insert ha]
      have hT1 : bivarCoeffC (f a) 0 0 *
            ∑ i ∈ s, ∑ j ∈ s.erase i,
              bivarCoeffC (f i) 1 0 * bivarCoeffC (f j) 0 1 *
                ∏ k ∈ (s.erase i).erase j, bivarCoeffC (f k) 0 0 +
          bivarCoeffC (f a) 0 1 *
            ∑ i ∈ s, bivarCoeffC (f i) 1 0 * ∏ j ∈ s.erase i, bivarCoeffC (f j) 0 0 =
          ∑ i ∈ s, ∑ j ∈ (insert a s).erase i,
            bivarCoeffC (f i) 1 0 * bivarCoeffC (f j) 0 1 *
              ∏ k ∈ ((insert a s).erase i).erase j, bivarCoeffC (f k) 0 0 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : a ≠ i := fun h => ha (h ▸ hi)
        rw [Finset.erase_insert_of_ne hne, Finset.sum_insert (by simp [ha]),
          Finset.erase_insert (by simp [ha]), Finset.mul_sum, add_comm]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hne' : a ≠ j := fun h => ha (h ▸ Finset.mem_of_mem_erase hj)
          rw [Finset.erase_insert_of_ne hne', Finset.prod_insert (by simp [ha])]
          ring
      have hT2 : bivarCoeffC (f a) 1 0 *
            ∑ j ∈ s, bivarCoeffC (f j) 0 1 * ∏ k ∈ s.erase j, bivarCoeffC (f k) 0 0 =
          ∑ j ∈ s, bivarCoeffC (f a) 1 0 * bivarCoeffC (f j) 0 1 *
            ∏ k ∈ s.erase j, bivarCoeffC (f k) 0 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [← hT2, ← hT1]; ring
  have hdet_coeff : ∀ k l, bivarCoeffC (detBivarC 1 Au Av) k l =
      ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        bivarCoeffC (∏ i : Fin d, E (σ i) i) k l := by
    intro k l
    have hdet : detBivarC 1 Au Av =
        ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : Polynomial (Polynomial ℂ)) *
          ∏ i : Fin d, E (σ i) i := by
      simp only [detBivarC, Matrix.det_apply, Units.smul_def, zsmul_eq_mul, E, Matrix.of_apply]
    rw [hdet]
    dsimp only [bivarCoeffC]
    rw [coeff_finset_sumC, coeff_finset_sumC]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hcast : ((Equiv.Perm.sign σ : ℤ) : Polynomial (Polynomial ℂ)) =
        Polynomial.C (Polynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ)) := by
      cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
      | inl h => simp [h]
      | inr h => simp [h]
    rw [hcast, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  have hfix_prod : ∀ (σ : Equiv.Perm (Fin d)) (s : Finset (Fin d)),
      (∏ j ∈ s, bivarCoeffC (E (σ j) j) 0 0) = if ∀ j ∈ s, σ j = j then 1 else 0 := by
    intro σ s
    by_cases h : ∀ j ∈ s, σ j = j
    · rw [if_pos h]; exact Finset.prod_eq_one fun j hj => by rw [hE00, if_pos (h j hj)]
    · rw [if_neg h]; push_neg at h; obtain ⟨j, hj, hne⟩ := h
      exact Finset.prod_eq_zero hj (by rw [hE00, if_neg hne])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdet_coeff 0 0, Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
    · rw [hprod00, hfix_prod]; simp
    · intro σ _ hσ
      rw [hprod00, hfix_prod, if_neg (fun h => hσ (Equiv.ext fun i => h i (Finset.mem_univ i))),
        mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hdet_coeff 1 0, Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
    · simp only [map_one, Units.val_one, Int.cast_one, one_mul, hprod10, hE10, Equiv.Perm.one_apply,
        Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun i _ => by simp [hE00]
    · intro σ _ hσ
      have h0 : bivarCoeffC (∏ i : Fin d, E (σ i) i) 1 0 = 0 := by
        rw [hprod10]; refine Finset.sum_eq_zero fun i _ => ?_
        rw [hfix_prod]
        have hnot : ¬ ∀ j ∈ Finset.univ.erase i, σ j = j := by
          intro hfix; apply hσ; apply Equiv.ext; intro j
          by_cases hj : j = i
          · subst hj
            by_contra hne
            have := hfix (σ j) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
            exact hne (σ.injective this)
          · exact hfix j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
        simp only [hnot, ↓reduceIte, mul_zero]
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hdet_coeff 0 1, Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
    · simp only [map_one, Units.val_one, Int.cast_one, one_mul, hprod01, hE01, Equiv.Perm.one_apply,
        Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun i _ => by simp [hE00]
    · intro σ _ hσ
      have h0 : bivarCoeffC (∏ i : Fin d, E (σ i) i) 0 1 = 0 := by
        rw [hprod01]; refine Finset.sum_eq_zero fun i _ => ?_
        rw [hfix_prod]
        have hnot : ¬ ∀ j ∈ Finset.univ.erase i, σ j = j := by
          intro hfix; apply hσ; apply Equiv.ext; intro j
          by_cases hj : j = i
          · subst hj
            by_contra hne
            have := hfix (σ j) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
            exact hne (σ.injective this)
          · exact hfix j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
        simp only [hnot, ↓reduceIte, mul_zero]
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hdet_coeff 1 1]
    have hstep1 :
        ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          bivarCoeffC (∏ i : Fin d, E (σ i) i) 1 1 =
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
          ∑ σ : Equiv.Perm (Fin d),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              (Au (σ i) i * Av (σ j) j *
                if ∀ k ∈ (Finset.univ.erase i).erase j, σ k = k then 1 else 0) := by
      simp_rw [hprod11 Finset.univ _ (fun i _ => hE11 _ _), hE10, hE01, hfix_prod,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    rw [hstep1]
    have hinner : ∀ i : Fin d, ∀ j ∈ Finset.univ.erase i,
        ∑ σ : Equiv.Perm (Fin d),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            (Au (σ i) i * Av (σ j) j *
              if ∀ k ∈ (Finset.univ.erase i).erase j, σ k = k then 1 else 0) =
        Au i i * Av j j - Au j i * Av i j := by
      intro i j hj
      have hij : j ≠ i := (Finset.mem_erase.mp hj).1
      let τ : Equiv.Perm (Fin d) := Equiv.swap i j
      have hτ_ne : τ ≠ 1 := by
        intro h; have := Equiv.congr_fun h i; simp [τ, Equiv.swap_apply_left] at this
        exact hij this
      rw [Finset.sum_eq_add (1 : Equiv.Perm (Fin d)) τ hτ_ne.symm]
      · have hτ_fix : ∀ k ∈ (Finset.univ.erase i).erase j, τ k = k := by
          intro k hk
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          exact Equiv.swap_apply_of_ne_of_ne hki hkj
        have h1_if : (if ∀ k ∈ (Finset.univ.erase i).erase j, (1 : Equiv.Perm (Fin d)) k = k then (1 : ℂ) else 0) = 1 :=
          if_pos fun k _ => rfl
        have hτ_if : (if ∀ k ∈ (Finset.univ.erase i).erase j, τ k = k then (1 : ℂ) else 0) = 1 :=
          if_pos hτ_fix
        rw [h1_if, hτ_if]
        simp [τ, Equiv.Perm.sign_swap hij.symm, Equiv.swap_apply_left,
          Equiv.swap_apply_right, sub_eq_add_neg]
      · intro σ _ ⟨h1, h2⟩
        have hnot : ¬ ∀ k ∈ (Finset.univ.erase i).erase j, σ k = k := by
          intro hfix
          have hσi : σ i = i ∨ σ i = j := by
            by_contra h; push Not at h
            have hk : σ i ∈ (Finset.univ.erase i).erase j :=
              Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ _⟩⟩
            exact h.1 (σ.injective (hfix (σ i) hk))
          rcases hσi with hσi | hσi
          · apply h1; apply Equiv.ext; intro k
            by_cases hki : k = i
            · rw [hki, hσi]; rfl
            · by_cases hkj : k = j
              · subst hkj
                by_contra hne
                have hk : σ k ∈ (Finset.univ.erase i).erase k := by
                  refine Finset.mem_erase.mpr ⟨hne, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
                  intro hEq; exact hij (σ.injective (hEq.trans hσi.symm))
                exact hne (σ.injective (hfix (σ k) hk))
              · exact hfix k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩⟩)
          · apply h2; apply Equiv.ext; intro k
            by_cases hki : k = i
            · rw [hki, hσi]; simp [τ, Equiv.swap_apply_left]
            · by_cases hkj : k = j
              · subst hkj
                have hσk : σ k = i := by
                  by_contra hne
                  have hne' : σ k ≠ k := fun h => hij (σ.injective (h.trans hσi.symm))
                  have hk : σ k ∈ (Finset.univ.erase i).erase k :=
                    Finset.mem_erase.mpr ⟨hne', Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩
                  exact hne' (σ.injective (hfix (σ k) hk))
                rw [hσk]; simp [τ, Equiv.swap_apply_right]
              · rw [hfix k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩⟩)]
                simp [τ, Equiv.swap_apply_of_ne_of_ne hki hkj]
        simp only [hnot, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_eq :
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (Au i i * Av j j - Au j i * Av i j) =
        Au.trace * Av.trace - (Au * Av).trace := by
      have hdiag : ∀ i : Fin d,
          ∑ j ∈ Finset.univ.erase i, (Au i i * Av j j - Au j i * Av i j) =
          ∑ j : Fin d, (Au i i * Av j j - Au j i * Av i j) := by
        intro i
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp
      simp_rw [hdiag, Finset.sum_sub_distrib, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Finset.sum_mul, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
    rw [← hsum_eq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => hinner i j hj

/-- Exact `(0,0), (1,0), (0,1), (1,1)` coefficients of `det(M + x · Au + y · Av)` over `ℂ`
for any invertible `M`. -/
theorem detBivarC_coeffs_of_isUnit {d : ℕ} (M Au Av : Matrix (Fin d) (Fin d) ℂ)
    (hM : IsUnit M.det) :
    bivarCoeffC (detBivarC M Au Av) 0 0 = M.det ∧
    bivarCoeffC (detBivarC M Au Av) 1 0 = M.det * (M⁻¹ * Au).trace ∧
    bivarCoeffC (detBivarC M Au Av) 0 1 = M.det * (M⁻¹ * Av).trace ∧
    bivarCoeffC (detBivarC M Au Av) 1 1 =
      M.det * ((M⁻¹ * Au).trace * (M⁻¹ * Av).trace - (M⁻¹ * Au * (M⁻¹ * Av)).trace) := by
  have hfac : detBivarC M Au Av =
      Polynomial.C (Polynomial.C M.det) * detBivarC 1 (M⁻¹ * Au) (M⁻¹ * Av) := by
    let MC : Matrix (Fin d) (Fin d) (Polynomial (Polynomial ℂ)) :=
      Matrix.of fun i j => Polynomial.C (Polynomial.C (M i j))
    let N : Matrix (Fin d) (Fin d) (Polynomial (Polynomial ℂ)) :=
      Matrix.of fun i j =>
        Polynomial.C (Polynomial.C ((1 : Matrix (Fin d) (Fin d) ℂ) i j)) +
        Polynomial.X * Polynomial.C (Polynomial.C ((M⁻¹ * Au) i j)) +
        Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C ((M⁻¹ * Av) i j))
    have hdetMC : MC.det = Polynomial.C (Polynomial.C M.det) := by
      let f : ℂ →+* Polynomial (Polynomial ℂ) := Polynomial.C.comp Polynomial.C
      have : MC = f.mapMatrix M := by apply Matrix.ext; intro i j; simp [MC, f]
      rw [this, ← RingHom.map_det]; rfl
    have hmul : MC * N = Matrix.of fun i j =>
        Polynomial.C (Polynomial.C (M i j)) +
        Polynomial.X * Polynomial.C (Polynomial.C (Au i j)) +
        Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (Av i j)) := by
      have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
      have hAu : M * (M⁻¹ * Au) = Au := by rw [← Matrix.mul_assoc, hMM, Matrix.one_mul]
      have hAv : M * (M⁻¹ * Av) = Av := by rw [← Matrix.mul_assoc, hMM, Matrix.one_mul]
      apply Matrix.ext; intro i j
      rw [Matrix.mul_apply]
      simp only [MC, N, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
      have h1 : ∑ k : Fin d, Polynomial.C (Polynomial.C (M i k)) *
          Polynomial.C (Polynomial.C ((1 : Matrix (Fin d) (Fin d) ℂ) k j)) =
          Polynomial.C (Polynomial.C (M i j)) := by
        simp only [← map_mul, ← map_sum]
        congr 2
        have := congr_fun (congr_fun (Matrix.mul_one M) i) j
        simpa [Matrix.mul_apply] using this
      have h2 : ∑ k : Fin d, Polynomial.C (Polynomial.C (M i k)) *
          (Polynomial.X * Polynomial.C (Polynomial.C ((M⁻¹ * Au) k j))) =
          Polynomial.X * Polynomial.C (Polynomial.C (Au i j)) := by
        have hstep : ∀ k : Fin d,
            Polynomial.C (Polynomial.C (M i k)) *
              (Polynomial.X * Polynomial.C (Polynomial.C ((M⁻¹ * Au) k j))) =
            Polynomial.X * Polynomial.C (Polynomial.C (M i k * (M⁻¹ * Au) k j)) := by
          intro k
          rw [map_mul, map_mul]; ring
        simp_rw [hstep, ← Finset.mul_sum, ← map_sum]
        congr 3
        have := congr_fun (congr_fun hAu i) j
        simpa [Matrix.mul_apply] using this
      have h3 : ∑ k : Fin d, Polynomial.C (Polynomial.C (M i k)) *
          (Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C ((M⁻¹ * Av) k j))) =
          Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (Av i j)) := by
        have hstep : ∀ k : Fin d,
            Polynomial.C (Polynomial.C (M i k)) *
              (Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C ((M⁻¹ * Av) k j))) =
            Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (M i k * (M⁻¹ * Av) k j)) := by
          intro k
          rw [map_mul, map_mul]; ring
        simp_rw [hstep, ← Finset.mul_sum, ← map_sum]
        congr 3
        have := congr_fun (congr_fun hAv i) j
        simpa [Matrix.mul_apply] using this
      rw [h1, h2, h3]
    change (Matrix.of _).det = _
    rw [← hmul, Matrix.det_mul, hdetMC]; rfl
  have h1 := detBivarC_one_coeffs (M⁻¹ * Au) (M⁻¹ * Av)
  have hcmul : ∀ (Q : Polynomial (Polynomial ℂ)) k l,
      bivarCoeffC (Polynomial.C (Polynomial.C M.det) * Q) k l =
        M.det * bivarCoeffC Q k l := by
    intro Q k l; simp [bivarCoeffC, Polynomial.coeff_C_mul]
  rw [hfac, hcmul, hcmul, hcmul, hcmul, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, mul_one]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Trace identity for complex Gram matrices:
`tr(W * (Xᴴ X)) = ∑ k, x_kᴴ W x_k`. -/
lemma trace_mul_conjTranspose_mul_self {d r : ℕ}
    (W : Matrix (Fin d) (Fin d) ℂ) (X : Matrix (Fin r) (Fin d) ℂ) :
    (W * (Xᴴ * X)).trace = ∑ k : Fin r, star (fun j => star (X k j)) ⬝ᵥ (W *ᵥ (fun j => star (X k j))) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, star_star]
  calc ∑ i : Fin d, ∑ j : Fin d, W i j * ∑ k : Fin r, star (X k j) * X k i
      = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin r, W i j * (star (X k j) * X k i) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    _ = ∑ k : Fin r, ∑ i : Fin d, ∑ j : Fin d, X k i * (W i j * star (X k j)) := by
        calc ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin r, W i j * (star (X k j) * X k i)
            = ∑ i : Fin d, ∑ k : Fin r, ∑ j : Fin d, W i j * (star (X k j) * X k i) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ k : Fin r, ∑ i : Fin d, ∑ j : Fin d, X k i * (W i j * star (X k j)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ k : Fin r, ∑ i : Fin d, X k i * ∑ j : Fin d, W i j * star (X k j) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
          (Finset.mul_sum _ _ _).symm

/-- Trace of product of two complex Gram matrices against Hermitian `A` and `B`:
`tr(A * (Xuᴴ Xu) * B * (Xvᴴ Xv)) = ∑ k, ∑ l, (u_kᴴ A v_l)(v_lᴴ B u_k)`
where `u_k j = star (Xu k j)` and `v_l j = star (Xv l j)`. -/
lemma trace_mul_gram_mul_gram_C {d ru rv : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ)
    (Xu : Matrix (Fin ru) (Fin d) ℂ) (Xv : Matrix (Fin rv) (Fin d) ℂ) :
    (A * (Xuᴴ * Xu) * (B * (Xvᴴ * Xv))).trace =
      ∑ k : Fin ru, ∑ l : Fin rv,
        (star (fun j => star (Xu k j)) ⬝ᵥ (B *ᵥ (fun j => star (Xv l j)))) *
        (star (fun j => star (Xv l j)) ⬝ᵥ (A *ᵥ (fun j => star (Xu k j)))) := by
  have h1 : (A * (Xuᴴ * Xu) * (B * (Xvᴴ * Xv))).trace =
      ((Xu * B * Xvᴴ) * (Xv * A * Xuᴴ)).trace := by
    calc (A * (Xuᴴ * Xu) * (B * (Xvᴴ * Xv))).trace
        = ((A * Xuᴴ) * (Xu * B * Xvᴴ * Xv)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Xu * B * Xvᴴ * Xv) * (A * Xuᴴ)).trace := Matrix.trace_mul_comm _ _
      _ = ((Xu * B * Xvᴴ) * (Xv * A * Xuᴴ)).trace := by simp only [Matrix.mul_assoc]
  rw [h1]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, star_star]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have hL : (∑ x : Fin d, (∑ y : Fin d, Xu k y * B y x) * star (Xv l x)) =
      ∑ y : Fin d, Xu k y * ∑ x : Fin d, B y x * star (Xv l x) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  have hR : (∑ x : Fin d, (∑ y : Fin d, Xv l y * A y x) * star (Xu k x)) =
      ∑ y : Fin d, Xv l y * ∑ x : Fin d, A y x * star (Xu k x) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  rw [hL, hR]

/-- **Matrix-level all-degree complex Hermitian `RR₂`** for `IsHermPD B`, `IsHermPSD E`,
and arbitrary complex Gram matrices `Au = Xuᴴ Xu`, `Av = Xvᴴ Xv`. -/
theorem det_herm_all_deg_matrix_rr2 {d ru rv : ℕ}
    (B E : Matrix (Fin d) (Fin d) ℂ) (hB : IsHermPD B) (hE : IsHermPSD E)
    (Xu : Matrix (Fin ru) (Fin d) ℂ) (Xv : Matrix (Fin rv) (Fin d) ℂ)
    {α : ℝ} (hα : α ≤ 1) :
    let Au := Xuᴴ * Xu
    let Av := Xvᴴ * Xv
    let c : ℂ := ((1 - α : ℝ) : ℂ)
    let P := detBivarC (B + E) Au Av - Polynomial.C (Polynomial.C c) * detBivarC B Au Av
    0 ≤ (bivarCoeffC P 1 0 * bivarCoeffC P 0 1 -
          bivarCoeffC P 0 0 * bivarCoeffC P 1 1).re := by
  intro Au Av c P
  have hA : IsHermPD (B + E) := isHermPD_add_isHermPSD hB hE
  have hAeq := detBivarC_coeffs_of_isUnit (B + E) Au Av
    (isUnit_iff_ne_zero.mpr (isHermPD_det_ne_zero hA))
  have hBeq := detBivarC_coeffs_of_isUnit B Au Av
    (isUnit_iff_ne_zero.mpr (isHermPD_det_ne_zero hB))
  have hPc : ∀ k l, bivarCoeffC P k l =
      bivarCoeffC (detBivarC (B + E) Au Av) k l - c * bivarCoeffC (detBivarC B Au Av) k l := by
    intro k l
    simp only [P, bivarCoeffC, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  let A := B + E
  let W := A.det • A⁻¹ - (c * B.det) • B⁻¹
  let u : Fin ru → Fin d → ℂ := fun k j => star (Xu k j)
  let v : Fin rv → Fin d → ℂ := fun l j => star (Xv l j)
  have hP00 : bivarCoeffC P 0 0 = A.det - c * B.det := by
    rw [hPc, hAeq.1, hBeq.1]
  have hP10 : bivarCoeffC P 1 0 = ∑ k : Fin ru, star (u k) ⬝ᵥ (W *ᵥ u k) := by
    rw [hPc, hAeq.2.1, hBeq.2.1]
    have hW : (W * Au).trace = A.det * (A⁻¹ * Au).trace - c * (B.det * (B⁻¹ * Au).trace) := by
      dsimp only [W]
      rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
    change A.det * (A⁻¹ * Au).trace - c * (B.det * (B⁻¹ * Au).trace) = _
    rw [← hW]
    exact trace_mul_conjTranspose_mul_self W Xu
  have hP01 : bivarCoeffC P 0 1 = ∑ l : Fin rv, star (v l) ⬝ᵥ (W *ᵥ v l) := by
    rw [hPc, hAeq.2.2.1, hBeq.2.2.1]
    have hW : (W * Av).trace = A.det * (A⁻¹ * Av).trace - c * (B.det * (B⁻¹ * Av).trace) := by
      dsimp only [W]
      rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
    change A.det * (A⁻¹ * Av).trace - c * (B.det * (B⁻¹ * Av).trace) = _
    rw [← hW]
    exact trace_mul_conjTranspose_mul_self W Xv
  have hP11 : bivarCoeffC P 1 1 =
      ∑ k : Fin ru, ∑ l : Fin rv,
        (A.det * (gram2H A⁻¹ (u k) (v l)).det - c * B.det * (gram2H B⁻¹ (u k) (v l)).det) := by
    rw [hPc, hAeq.2.2.2, hBeq.2.2.2]
    have hA11 : (A⁻¹ * Au).trace * (A⁻¹ * Av).trace - (A⁻¹ * Au * (A⁻¹ * Av)).trace =
        ∑ k : Fin ru, ∑ l : Fin rv, (gram2H A⁻¹ (u k) (v l)).det := by
      rw [trace_mul_conjTranspose_mul_self A⁻¹ Xu, trace_mul_conjTranspose_mul_self A⁻¹ Xv,
        trace_mul_gram_mul_gram_C A⁻¹ A⁻¹ Xu Xv, Finset.sum_mul]
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, gram2H_det]; rfl
    have hB11 : (B⁻¹ * Au).trace * (B⁻¹ * Av).trace - (B⁻¹ * Au * (B⁻¹ * Av)).trace =
        ∑ k : Fin ru, ∑ l : Fin rv, (gram2H B⁻¹ (u k) (v l)).det := by
      rw [trace_mul_conjTranspose_mul_self B⁻¹ Xu, trace_mul_conjTranspose_mul_self B⁻¹ Xv,
        trace_mul_gram_mul_gram_C B⁻¹ B⁻¹ Xu Xv, Finset.sum_mul]
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, gram2H_det]; rfl
    change A.det * ((A⁻¹ * Au).trace * (A⁻¹ * Av).trace - (A⁻¹ * Au * (A⁻¹ * Av)).trace) -
        c * (B.det * ((B⁻¹ * Au).trace * (B⁻¹ * Av).trace - (B⁻¹ * Au * (B⁻¹ * Av)).trace)) = _
    rw [hA11, hB11]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hP00, hP10, hP01, hP11, Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Complex.re_sum]
  exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
    det_herm_all_deg_basis_free_sos B E hB hE hα (u k) (v l)

private lemma continuous_finset_sumC {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun ε => ∑ i ∈ s, f i ε) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prodC {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun ε => ∏ i ∈ s, f i ε) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_bivarCoeffC_detBivarC_add_smul {d : ℕ}
    (M Au Av : Matrix (Fin d) (Fin d) ℂ) (k l : ℕ) :
    Continuous (fun ε : ℝ =>
      bivarCoeffC (detBivarC (M + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) Au Av) k l) := by
  classical
  let E (ε : ℝ) (i j : Fin d) : Polynomial (Polynomial ℂ) :=
    Polynomial.C (Polynomial.C ((M + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) i j)) +
    Polynomial.X * Polynomial.C (Polynomial.C (Au i j)) +
    Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (Av i j))
  have hEcont : ∀ i j k' l', Continuous (fun ε : ℝ => bivarCoeffC (E ε i j) k' l') := by
    intro i j k' l'
    cases k' with
    | zero =>
      cases l' with
      | zero =>
        have : (fun ε : ℝ => bivarCoeffC (E ε i j) 0 0) =
            fun ε : ℝ => M i j + (ε : ℂ) * (1 : Matrix (Fin d) (Fin d) ℂ) i j := by
          ext ε; simp [E, bivarCoeffC]
        rw [this]
        exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      | succ l'' =>
        cases l'' with
        | zero =>
          have : (fun ε : ℝ => bivarCoeffC (E ε i j) 0 1) = fun _ => Av i j := by
            ext ε; simp [E, bivarCoeffC]
          rw [this]; exact continuous_const
        | succ n =>
          have : (fun ε : ℝ => bivarCoeffC (E ε i j) 0 (n + 2)) = fun _ => 0 := by
            ext ε; simp [E, bivarCoeffC]
          rw [this]; exact continuous_const
    | succ k'' =>
      cases k'' with
      | zero =>
        cases l' with
        | zero =>
          have : (fun ε : ℝ => bivarCoeffC (E ε i j) 1 0) = fun _ => Au i j := by
            ext ε; simp [E, bivarCoeffC]
          rw [this]; exact continuous_const
        | succ n =>
          have : (fun ε : ℝ => bivarCoeffC (E ε i j) 1 (n + 1)) = fun _ => 0 := by
            ext ε; simp [E, bivarCoeffC]
          rw [this]; exact continuous_const
      | succ n =>
        have : (fun ε : ℝ => bivarCoeffC (E ε i j) (n + 2) l') = fun _ => 0 := by
          ext ε; simp [E, bivarCoeffC]
        rw [this]; exact continuous_const
  have hprod_cont : ∀ (s : Finset (Fin d)) (f : ℝ → Fin d → Polynomial (Polynomial ℂ)),
      (∀ i ∈ s, ∀ k' l', Continuous (fun ε => bivarCoeffC (f ε i) k' l')) →
      ∀ k' l', Continuous (fun ε => bivarCoeffC (∏ i ∈ s, f ε i) k' l') := by
    intro s f hf
    induction s using Finset.induction with
    | empty =>
      intro k' l'
      simp only [Finset.prod_empty]
      exact continuous_const
    | insert a s ha ih =>
      intro k' l'
      have hmul : ∀ ε, bivarCoeffC (∏ i ∈ insert a s, f ε i) k' l' =
          ∑ p ∈ Finset.antidiagonal k', ∑ q ∈ Finset.antidiagonal l',
            bivarCoeffC (f ε a) p.1 q.1 * bivarCoeffC (∏ i ∈ s, f ε i) p.2 q.2 := by
        intro ε
        rw [Finset.prod_insert ha]
        simp only [bivarCoeffC, Polynomial.coeff_mul, coeff_finset_sumC]
      simp_rw [hmul]
      exact continuous_finset_sumC _ _ fun p _ =>
        continuous_finset_sumC _ _ fun q _ =>
          (hf a (Finset.mem_insert_self a s) p.1 q.1).mul
            (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) p.2 q.2)
  have hdet_eq : ∀ ε : ℝ,
      bivarCoeffC (detBivarC (M + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) Au Av) k l =
      ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        bivarCoeffC (∏ i : Fin d, E ε (σ i) i) k l := by
    intro ε
    have hdet : detBivarC (M + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) Au Av =
        ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : Polynomial (Polynomial ℂ)) *
          ∏ i : Fin d, E ε (σ i) i := by
      simp only [detBivarC, Matrix.det_apply, Units.smul_def, zsmul_eq_mul, E, Matrix.of_apply]
    rw [hdet]
    dsimp only [bivarCoeffC]
    rw [coeff_finset_sumC, coeff_finset_sumC]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hcast : ((Equiv.Perm.sign σ : ℤ) : Polynomial (Polynomial ℂ)) =
        Polynomial.C (Polynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ)) := by
      cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
      | inl h => simp [h]
      | inr h => simp [h]
    rw [hcast, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  simp_rw [hdet_eq]
  exact continuous_finset_sumC _ _ fun σ _ =>
    continuous_const.mul (hprod_cont Finset.univ (fun ε i => E ε (σ i) i)
      (fun i _ k' l' => hEcont (σ i) i k' l') k l)

/-- **MAIN THEOREM — All-Degree Complex Hermitian PSD Determinantal Lower-Cutoff `RR₂`**:
For EVERY dimension `d ≥ 1`, EVERY complex Hermitian PSD matrices
`B = XBᴴ XB`, `E = XEᴴ XE`, `Au = Xuᴴ Xu`, `Av = Xvᴴ Xv` of arbitrary ranks,
and EVERY lower-cutoff parameter `α ≤ 1` (`c = 1 - α ≥ 0`), the non-Pólya–Schur
lower-cutoff polynomial
`P(x, y) = det(B + E + x Au + y Av) - (1 - α) det(B + x Au + y Av)`
satisfies the exact `RR₂` inequality:
`Re(P_{1,0} P_{0,1} - P_{0,0} P_{1,1}) ≥ 0`. -/
theorem det_herm_all_deg_lower_cutoff_rr2 {d rB rE ru rv : ℕ}
    (XB : Matrix (Fin rB) (Fin d) ℂ) (XE : Matrix (Fin rE) (Fin d) ℂ)
    (Xu : Matrix (Fin ru) (Fin d) ℂ) (Xv : Matrix (Fin rv) (Fin d) ℂ)
    {α : ℝ} (hα : α ≤ 1) :
    let B := XBᴴ * XB
    let E := XEᴴ * XE
    let Au := Xuᴴ * Xu
    let Av := Xvᴴ * Xv
    let c : ℂ := ((1 - α : ℝ) : ℂ)
    let P := detBivarC (B + E) Au Av - Polynomial.C (Polynomial.C c) * detBivarC B Au Av
    0 ≤ (bivarCoeffC P 1 0 * bivarCoeffC P 0 1 -
          bivarCoeffC P 0 0 * bivarCoeffC P 1 1).re := by
  intro B E Au Av c P
  let f : ℝ → ℝ := fun ε =>
    let Bε := B + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
    let Pε := detBivarC (Bε + E) Au Av - Polynomial.C (Polynomial.C c) * detBivarC Bε Au Av
    (bivarCoeffC Pε 1 0 * bivarCoeffC Pε 0 1 -
      bivarCoeffC Pε 0 0 * bivarCoeffC Pε 1 1).re
  have hf_cont : Continuous f := by
    have hcoeff_cont : ∀ k l, Continuous (fun ε : ℝ =>
        bivarCoeffC (detBivarC (B + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + E) Au Av -
          Polynomial.C (Polynomial.C c) *
            detBivarC (B + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) Au Av) k l) := by
      intro k l
      have heq : (fun ε : ℝ =>
          bivarCoeffC (detBivarC (B + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + E) Au Av -
            Polynomial.C (Polynomial.C c) *
              detBivarC (B + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) Au Av) k l) =
          fun ε : ℝ => bivarCoeffC (detBivarC ((B + E) + (ε : ℂ) • 1) Au Av) k l -
            c * bivarCoeffC (detBivarC (B + (ε : ℂ) • 1) Au Av) k l := by
        ext ε
        have hadd : B + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + E = (B + E) + (ε : ℂ) • 1 := by
          abel
        rw [hadd]
        simp [bivarCoeffC, Polynomial.coeff_C_mul]
      rw [heq]
      exact (continuous_bivarCoeffC_detBivarC_add_smul (B + E) Au Av k l).sub
        (continuous_const.mul (continuous_bivarCoeffC_detBivarC_add_smul B Au Av k l))
    exact Complex.continuous_re.comp
      (((hcoeff_cont 1 0).mul (hcoeff_cont 0 1)).sub ((hcoeff_cont 0 0).mul (hcoeff_cont 1 1)))
  have hf_pos : ∀ ε : ℝ, 0 < ε → 0 ≤ f ε := by
    intro ε hε
    have hBε : IsHermPD (B + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
      have h1 := isHermPD_add_isHermPSD (isHermPD_smul_one hε) (isHermPSD_conjTranspose_mul_self XB)
      rwa [add_comm] at h1
    exact det_herm_all_deg_matrix_rr2 (B + (ε : ℂ) • 1) E hBε
      (isHermPSD_conjTranspose_mul_self XE) Xu Xv hα
  have hlim : Filter.Tendsto (fun n : ℕ => f (1 / ((n : ℝ) + 1))) Filter.atTop (nhds (f 0)) := by
    have ht : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact (hf_cont.tendsto 0).comp ht
  have hf0 : 0 ≤ f 0 :=
    ge_of_tendsto hlim (Filter.Eventually.of_forall fun n => hf_pos _ (by positivity))
  simpa [f, P] using hf0

/-! ### 6. Complex Hermitian DPP Corollary (GUE / Magnetic Spanning Trees / `L`-Ensembles) -/

/-- **Complex Hermitian DPP Negative Correlation under `|T ∩ R| ≥ 1`**:
For ANY finite complex frame `{v_i ∈ ℂ^d}` (defining a complex Hermitian `L`-ensemble /
projection DPP / magnetic spanning tree measure), ANY nonempty subset `R` of ground
elements, and ANY two elements `e, f ∉ R`, conditioning on the non-Pólya–Schur event
`|T ∩ R| ≥ 1` preserves exact pairwise negative correlation:
`Re(Z_{1,0} Z_{0,1} - Z_{0,0} Z_{1,1}) ≥ 0`. -/
theorem herm_dpp_lower_cutoff_neg_corr {d m : ℕ}
    (v : Fin m → Fin d → ℂ) (R : Finset (Fin m)) (e f : Fin m)
    (_he : e ∉ R) (_hf : f ∉ R) (_hef : e ≠ f) :
    let rest := (Finset.univ \ R).erase e |>.erase f
    let B : Matrix (Fin d) (Fin d) ℂ := ∑ i ∈ rest, rank1H (v i)
    let E : Matrix (Fin d) (Fin d) ℂ := ∑ i ∈ R, rank1H (v i)
    let Au : Matrix (Fin d) (Fin d) ℂ := rank1H (v e)
    let Av : Matrix (Fin d) (Fin d) ℂ := rank1H (v f)
    let P := detBivarC (B + E) Au Av - detBivarC B Au Av
    0 ≤ (bivarCoeffC P 1 0 * bivarCoeffC P 0 1 -
          bivarCoeffC P 0 0 * bivarCoeffC P 1 1).re := by
  intro rest B E Au Av P
  -- Express each sum of complex rank-1 matrices as `Xᴴ * X`
  have hsum_gram : ∀ (s : Finset (Fin m)),
      ∃ (r : ℕ) (X : Matrix (Fin r) (Fin d) ℂ), ∑ i ∈ s, rank1H (v i) = Xᴴ * X := by
    intro s
    classical
    let eS : Fin s.card ≃ {i // i ∈ s} := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    refine ⟨s.card, Matrix.of fun k j => star (v (eS k).1 j), ?_⟩
    ext a b
    simp only [Matrix.sum_apply, rank1H, Matrix.of_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, star_star]
    rw [← Finset.sum_attach s (fun i => v i a * star (v i b))]
    exact (Equiv.sum_comp eS (fun x : {i // i ∈ s} => v x.1 a * star (v x.1 b))).symm
  obtain ⟨rB, XB, hB⟩ := hsum_gram rest
  obtain ⟨rE, XE, hE⟩ := hsum_gram R
  let Xu : Matrix (Fin 1) (Fin d) ℂ := Matrix.of fun _ j => star (v e j)
  let Xv : Matrix (Fin 1) (Fin d) ℂ := Matrix.of fun _ j => star (v f j)
  have hAu : Au = Xuᴴ * Xu := by
    ext a b; simp [Au, Xu, rank1H, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hAv : Av = Xvᴴ * Xv := by
    ext a b; simp [Av, Xv, rank1H, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hmain := det_herm_all_deg_lower_cutoff_rr2 XB XE Xu Xv (α := 0) (by norm_num)
  have hPeq : P = detBivarC (XBᴴ * XB + XEᴴ * XE) (Xuᴴ * Xu) (Xvᴴ * Xv) -
      Polynomial.C (Polynomial.C (((1 - (0 : ℝ) : ℝ) : ℂ))) *
        detBivarC (XBᴴ * XB) (Xuᴴ * Xu) (Xvᴴ * Xv) := by
    simp [P, B, E, Au, Av, hB, hE, hAu, hAv]
  rw [hPeq]
  exact hmain

end Research.IntervalUrns.DetAllDegHermitian
