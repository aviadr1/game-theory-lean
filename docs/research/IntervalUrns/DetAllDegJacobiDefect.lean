import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import research.IntervalUrns.RealStablePolyaSchur

/-!
# Generalized All-Degree, All-`n` Basis-Free Lower-Cutoff Theorem via the `2 × 2` Jacobi-Defect Identity

This module proves the **universal basis-free all-degree (`d ≥ 1`), all-`n` (`n ≥ 3`)
non-Pólya–Schur lower-cutoff `RR₂` theorem** for PSD determinantal polynomials
`P(z₁, …, zₙ) = det(∑ j, z_j A_j)` (`A_j = X_jᵀ X_j ⪰ 0`), **without any spectral theorem or
eigenbasis diagonalization**, generalizing both the `3 × 3` adjugate SOS
(`det3_rank1_lower_cutoff_sos`) and the diagonal all-degree identity
(`all_deg_lower_cutoff_exact_id`) of `DetDeg3IntervalCNA.lean`.

## Main algebraic engine

1. **`det2_jacobi_defect`** (3-line ring identity over any commutative ring):
   For any scalars `a, b, c` and any `2 × 2` matrices `U, V`,
   `det (a • U - (c * b) • V) - (a - c * b) * (a * det U - c * b * det V) = c * a * b * det (V - U)`.
2. **`inv_sub_add_inv_eq`** & **`posDef_inv_sub_inv_psd`** (basis-free Loewner order reversal):
   For any symmetric positive definite `B ≻ 0` and symmetric PSD `E ⪰ 0` with `A = B + E`,
   `B⁻¹ - A⁻¹ = A⁻¹ * (E + E * B⁻¹ * E) * A⁻¹ ⪰ 0`.
3. **`det_all_deg_basis_free_sos_id`** & **`det_all_deg_basis_free_sos`**:
   For any `d`, symmetric `B ≻ 0`, symmetric `E ⪰ 0` (`A = B + E`), `α ≤ 1` (`c = 1 - α`),
   and any `x, y ∈ ℝ^d`, letting `W := (det A) • A⁻¹ - (c * det B) • B⁻¹`:
   `(xᵀ W x)(yᵀ W y) - (det A - c det B) * (det A * det G(A⁻¹; x, y) - c det B * det G(B⁻¹; x, y))`
   `= (xᵀ W y)² + c * det A * det B * det G(B⁻¹ - A⁻¹; x, y) ≥ 0`.
4. **`detBivar_coeffs_of_isUnit`**:
   Exact bivariate determinant expansion of `det(M + x A + y B)` up to degree `(1, 1)` for all `d`.
5. **`det_all_deg_lower_cutoff_rr2`** (**Main Theorem**):
   For every `d`, every `n`, every `X : Fin n → Matrix (Fin d) (Fin d) ℝ` (`A_j = X_jᵀ X_j`),
   every `u, v, r₀`, every surviving background subset `S`, and every `α ≤ 1`,
   the non-Pólya–Schur lower-cutoff bivariate polynomial
   `P_α(x, y) := det(x A_u + y A_v + A_{r₀} + ∑ k ∈ S, A_k) - (1 - α) det(x A_u + y A_v + ∑ k ∈ S, A_k)`
   satisfies `[x⁰ y⁰] P_α * [x¹ y¹] P_α ≤ [x¹ y⁰] P_α * [x⁰ y¹] P_α`.
-/

namespace IntervalUrns.DetAllDegJacobiDefect

open scoped Matrix BigOperators

/-! ## Part 1: Universal `2 × 2` Jacobi-Defect Identity & Basis-Free Loewner Inversion -/

/-- **Universal `2 × 2` Jacobi-Defect Identity**:
For any scalars `a, b, c` in any commutative ring and any `2 × 2` matrices `U, V`,
`det (a • U - (c * b) • V) - (a - c * b) * (a * det U - c * b * det V) = c * a * b * det (V - U)`. -/
theorem det2_jacobi_defect {R : Type*} [CommRing R] (a b c : R)
    (U V : Matrix (Fin 2) (Fin 2) R) :
    (a • U - (c * b) • V).det - (a - c * b) * (a * U.det - c * b * V.det) =
      c * a * b * (V - U).det := by
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The `2 × 2` Gram matrix `G(M; x, y) = [[xᵀ M x, xᵀ M y], [yᵀ M x, yᵀ M y]]`. -/
def gram2 {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![x ⬝ᵥ (M *ᵥ x), x ⬝ᵥ (M *ᵥ y)],
    ![y ⬝ᵥ (M *ᵥ x), y ⬝ᵥ (M *ᵥ y)]]

lemma gram2_det {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℝ) :
    (gram2 M x y).det = (x ⬝ᵥ (M *ᵥ x)) * (y ⬝ᵥ (M *ᵥ y)) - (x ⬝ᵥ (M *ᵥ y)) * (y ⬝ᵥ (M *ᵥ x)) := by
  rw [Matrix.det_fin_two]; rfl

lemma gram2_sub {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℝ) :
    gram2 (M - N) x y = gram2 M x y - gram2 N x y := by
  ext i j
  rw [Matrix.sub_apply]
  fin_cases i <;> fin_cases j <;>
    simp [gram2, Matrix.sub_mulVec, dotProduct_sub]

lemma gram2_smul {d : ℕ} (r : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℝ) :
    gram2 (r • M) x y = r • gram2 M x y := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [gram2, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- **Basis-free noncommutative inversion identity**:
If `B` and `A = B + E` are invertible, then
`B⁻¹ - A⁻¹ = A⁻¹ * (E + E * B⁻¹ * E) * A⁻¹`. -/
theorem inv_sub_add_inv_eq {d : ℕ} (B E : Matrix (Fin d) (Fin d) ℝ)
    (hB : IsUnit B.det) (hA : IsUnit (B + E).det) :
    B⁻¹ - (B + E)⁻¹ = (B + E)⁻¹ * (E + E * B⁻¹ * E) * (B + E)⁻¹ := by
  have hBB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB
  have hB'B : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hB
  have hAA : (B + E) * (B + E)⁻¹ = 1 := Matrix.mul_nonsing_inv (B + E) hA
  have hA'A : (B + E)⁻¹ * (B + E) = 1 := Matrix.nonsing_inv_mul (B + E) hA
  have hmid : (B + E) * (B⁻¹ - (B + E)⁻¹) * (B + E) = E + E * B⁻¹ * E := by
    calc (B + E) * (B⁻¹ - (B + E)⁻¹) * (B + E)
        = ((B + E) * B⁻¹ - (B + E) * (B + E)⁻¹) * (B + E) := by rw [mul_sub]
      _ = (B * B⁻¹ + E * B⁻¹ - 1) * (B + E) := by rw [add_mul, hAA]
      _ = (E * B⁻¹) * (B + E) := by rw [hBB]; simp
      _ = E * (B⁻¹ * B) + E * B⁻¹ * E := by rw [mul_add, Matrix.mul_assoc]
      _ = E + E * B⁻¹ * E := by rw [hB'B, Matrix.mul_one]
  calc B⁻¹ - (B + E)⁻¹
      = 1 * (B⁻¹ - (B + E)⁻¹) * 1 := by simp
    _ = ((B + E)⁻¹ * (B + E)) * (B⁻¹ - (B + E)⁻¹) * ((B + E) * (B + E)⁻¹) := by rw [hA'A, hAA]
    _ = (B + E)⁻¹ * ((B + E) * (B⁻¹ - (B + E)⁻¹) * (B + E)) * (B + E)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = (B + E)⁻¹ * (E + E * B⁻¹ * E) * (B + E)⁻¹ := by rw [hmid]

/-- Symmetric PSD predicate on `d × d` real matrices: `Mᵀ = M` and `∀ v, 0 ≤ vᵀ M v`. -/
def IsSymPSD {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  M.transpose = M ∧ ∀ v : Fin d → ℝ, 0 ≤ v ⬝ᵥ (M *ᵥ v)

/-- Symmetric PD predicate on `d × d` real matrices: `Mᵀ = M` and `∀ v ≠ 0, 0 < vᵀ M v`. -/
def IsSymPD {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  M.transpose = M ∧ ∀ v : Fin d → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v)

lemma isSymPD_det_ne_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsSymPD M) : M.det ≠ 0 := by
  intro h0
  obtain ⟨v, hvne, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hpos := hM.2 v hvne
  rw [hMv, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

lemma isSymPD_add_isSymPSD {d : ℕ} {B E : Matrix (Fin d) (Fin d) ℝ}
    (hB : IsSymPD B) (hE : IsSymPSD E) : IsSymPD (B + E) := by
  refine ⟨by rw [Matrix.transpose_add, hB.1, hE.1], fun v hv => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_pos_of_nonneg (hB.2 v hv) (hE.2 v)

lemma isSymPSD_transpose_mul_self {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) :
    IsSymPSD (X.transpose * X) := by
  refine ⟨by rw [Matrix.transpose_mul, Matrix.transpose_transpose], fun v => ?_⟩
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg ((X *ᵥ v) i)

lemma isSymPSD_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin d) (Fin d) ℝ)
    (hf : ∀ i ∈ s, IsSymPSD (f i)) : IsSymPSD (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨Matrix.transpose_zero, fun v => by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha' := hf a (Finset.mem_insert_self _ _)
    have hs' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine ⟨by rw [Matrix.transpose_add, ha'.1, hs'.1], fun v => ?_⟩
    rw [Matrix.add_mulVec, dotProduct_add]
    exact add_nonneg (ha'.2 v) (hs'.2 v)

lemma isSymPD_add_smul_one {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsSymPSD M)
    {ε : ℝ} (hε : 0 < ε) : IsSymPD (M + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  refine ⟨by rw [Matrix.transpose_add, hM.1, Matrix.transpose_smul, Matrix.transpose_one], fun v hv => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hvpos : 0 < v ⬝ᵥ v := by
    have hex : ∃ i : Fin d, v i ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg (v i)) ⟨i₀, Finset.mem_univ _, mul_self_pos.mpr hi₀⟩
  exact add_pos_of_nonneg_of_pos (hM.2 v) (mul_pos hε hvpos)

lemma isSymPD_inv_psd {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsSymPD B) :
    IsSymPSD B⁻¹ := by
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hB)
  have hsym : B⁻¹.transpose = B⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hB.1]
  refine ⟨hsym, fun v => ?_⟩
  let w := B⁻¹ *ᵥ v
  have hBw : B *ᵥ w = v := by
    dsimp only [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hunit, Matrix.one_mulVec]
  have heq : v ⬝ᵥ (B⁻¹ *ᵥ v) = w ⬝ᵥ (B *ᵥ w) := by
    change v ⬝ᵥ w = w ⬝ᵥ (B *ᵥ w)
    rw [← hBw, dotProduct_comm]
  rw [heq]
  by_cases hw : w = 0
  · rw [hw, Matrix.mulVec_zero, dotProduct_zero]
  · exact le_of_lt (hB.2 w hw)

/-- **Basis-free Loewner order reversal (`B ≻ 0, E ⪰ 0 ⟹ B⁻¹ - (B + E)⁻¹ ⪰ 0`)**! -/
theorem posDef_inv_sub_inv_psd {d : ℕ} {B E : Matrix (Fin d) (Fin d) ℝ}
    (hB : IsSymPD B) (hE : IsSymPSD E) :
    IsSymPSD (B⁻¹ - (B + E)⁻¹) := by
  have hA : IsSymPD (B + E) := isSymPD_add_isSymPSD hB hE
  have hBunit : IsUnit B.det := isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hB)
  have hAunit : IsUnit (B + E).det := isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hA)
  have hBinv : IsSymPSD B⁻¹ := isSymPD_inv_psd hB
  have hAinv : IsSymPSD (B + E)⁻¹ := isSymPD_inv_psd hA
  refine ⟨by rw [Matrix.transpose_sub, hBinv.1, hAinv.1], fun v => ?_⟩
  rw [inv_sub_add_inv_eq B E hBunit hAunit]
  let w := (B + E)⁻¹ *ᵥ v
  have h1 : v ⬝ᵥ (((B + E)⁻¹ * (E + E * B⁻¹ * E) * (B + E)⁻¹) *ᵥ v) =
      w ⬝ᵥ (E *ᵥ w) + (E *ᵥ w) ⬝ᵥ (B⁻¹ *ᵥ (E *ᵥ w)) := by
    have hmul : (((B + E)⁻¹ * (E + E * B⁻¹ * E) * (B + E)⁻¹) *ᵥ v) =
        (B + E)⁻¹ *ᵥ ((E + E * B⁻¹ * E) *ᵥ w) := by
      dsimp only [w]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hmul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAinv.1]
    change w ⬝ᵥ ((E + E * B⁻¹ * E) *ᵥ w) = _
    rw [Matrix.add_mulVec, dotProduct_add]
    congr 1
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hE.1]
  rw [h1]
  exact add_nonneg (hE.2 w) (hBinv.2 (E *ᵥ w))

/-- **Cauchy–Schwarz for `2 × 2` Gram determinants of symmetric PSD matrices**:
If `Q` is symmetric PSD, then `0 ≤ (gram2 Q x y).det`. -/
theorem det_gram2_nonneg_of_psd {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : IsSymPSD Q) (x y : Fin d → ℝ) :
    0 ≤ (gram2 Q x y).det := by
  have hsym : x ⬝ᵥ (Q *ᵥ y) = y ⬝ᵥ (Q *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ.1, dotProduct_comm]
  rw [gram2_det, ← hsym]
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (x ⬝ᵥ (Q *ᵥ x)) + 2 * t * (x ⬝ᵥ (Q *ᵥ y)) + (y ⬝ᵥ (Q *ᵥ y)) := by
    intro t
    have h := hQ.2 (t • x + y)
    have hexp : (t • x + y) ⬝ᵥ (Q *ᵥ (t • x + y)) =
        t ^ 2 * (x ⬝ᵥ (Q *ᵥ x)) + 2 * t * (x ⬝ᵥ (Q *ᵥ y)) + (y ⬝ᵥ (Q *ᵥ y)) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
          smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, hsym]
      ring
    linarith
  by_cases hxx : x ⬝ᵥ (Q *ᵥ x) = 0
  · have hxy : x ⬝ᵥ (Q *ᵥ y) = 0 := by
      by_contra hne
      have hbad := hquad (-(y ⬝ᵥ (Q *ᵥ y) + 1) / (2 * (x ⬝ᵥ (Q *ᵥ y))))
      rw [hxx] at hbad
      have h2ne : 2 * (x ⬝ᵥ (Q *ᵥ y)) ≠ 0 := mul_ne_zero two_ne_zero hne
      have hsimp : 2 * (-(y ⬝ᵥ (Q *ᵥ y) + 1) / (2 * (x ⬝ᵥ (Q *ᵥ y)))) * (x ⬝ᵥ (Q *ᵥ y)) =
          -(y ⬝ᵥ (Q *ᵥ y) + 1) := by field_simp
      linarith
    rw [hxx, hxy]; norm_num
  · have hxx_pos : 0 < x ⬝ᵥ (Q *ᵥ x) := lt_of_le_of_ne (hQ.2 x) (Ne.symm hxx)
    have hmin := hquad (-(x ⬝ᵥ (Q *ᵥ y)) / (x ⬝ᵥ (Q *ᵥ x)))
    have hmul := mul_nonneg (le_of_lt hxx_pos) hmin
    have hsimp : (x ⬝ᵥ (Q *ᵥ x)) *
        ((-(x ⬝ᵥ (Q *ᵥ y)) / (x ⬝ᵥ (Q *ᵥ x))) ^ 2 * (x ⬝ᵥ (Q *ᵥ x)) +
          2 * (-(x ⬝ᵥ (Q *ᵥ y)) / (x ⬝ᵥ (Q *ᵥ x))) * (x ⬝ᵥ (Q *ᵥ y)) + (y ⬝ᵥ (Q *ᵥ y))) =
        (x ⬝ᵥ (Q *ᵥ x)) * (y ⬝ᵥ (Q *ᵥ y)) - (x ⬝ᵥ (Q *ᵥ y)) * (x ⬝ᵥ (Q *ᵥ y)) := by
      field_simp; ring
    linarith

private lemma continuous_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert x s hx ih =>
    have : (fun t => ∑ i ∈ insert x s, f i t) = fun t => f x t + ∑ i ∈ s, f i t :=
      funext fun t => Finset.sum_insert hx
    rw [this]
    exact (hf x (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t => ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact continuous_const
  | insert x s hx ih =>
    have : (fun t => ∏ i ∈ insert x s, f i t) = fun t => f x t * ∏ i ∈ s, f i t :=
      funext fun t => Finset.prod_insert hx
    rw [this]
    exact (hf x (Finset.mem_insert_self _ _)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- Determinant of a symmetric PD matrix is strictly positive!
(Proved by continuity of `det ((1 - t) • I + t • M)` along the segment `t ∈ [0, 1]`,
without requiring `Matrix.Spectrum`!) -/
theorem isSymPD_det_pos {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsSymPD M) : 0 < M.det := by
  let f : ℝ → ℝ := fun t => ((1 - t) • (1 : Matrix (Fin d) (Fin d) ℝ) + t • M).det
  have hcont : Continuous f := by
    have hentry (i j : Fin d) :
        Continuous (fun t : ℝ => ((1 - t) • (1 : Matrix (Fin d) (Fin d) ℝ) + t • M) i j) := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    have hdet : f = fun t => ∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d,
          ((1 - t) • (1 : Matrix (Fin d) (Fin d) ℝ) + t • M) (σ i) i := by
      funext t; simp only [f, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hdet]
    exact continuous_finset_sum' Finset.univ
      (fun σ t => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d,
        ((1 - t) • (1 : Matrix (Fin d) (Fin d) ℝ) + t • M) (σ i) i)
      fun σ _ => continuous_const.mul (continuous_finset_prod' Finset.univ
        (fun i t => ((1 - t) • (1 : Matrix (Fin d) (Fin d) ℝ) + t • M) (σ i) i)
        fun i _ => hentry (σ i) i)
  have hf0 : f 0 = 1 := by simp [f]
  have hf1 : f 1 = M.det := by simp [f]
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := by
    intro t ⟨ht0, ht1⟩
    apply isSymPD_det_ne_zero
    refine ⟨by rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
                   Matrix.transpose_smul, hM.1], fun v hv => ?_⟩
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hvpos : 0 < v ⬝ᵥ v := by
      have hex : ∃ i : Fin d, v i ≠ 0 := by
        by_contra h; push Not at h; exact hv (funext h)
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg (v i)) ⟨i₀, Finset.mem_univ _, mul_self_pos.mpr hi₀⟩
    have hMvpos : 0 < v ⬝ᵥ (M *ᵥ v) := hM.2 v hv
    by_cases ht : t = 0
    · rw [ht]; linarith
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      nlinarith
  by_contra hle
  push Not at hle
  have h0in : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := ⟨by linarith [hf1], by linarith [hf0]⟩
  have hivt := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hcont.continuousOn h0in
  obtain ⟨t, ht, hft⟩ := hivt
  exact hne t ht hft

/-! ## Part 2: The Generalized Basis-Free All-Degree SOS Identity -/

/-- **GENERALIZED BASIS-FREE ALL-DEGREE EXACT SOS IDENTITY**:
For ANY dimension `d`, ANY symmetric positive definite `B ≻ 0`, ANY symmetric PSD `E ⪰ 0`
(with `A = B + E`), ANY scalar `α` (`c = 1 - α`), and ANY vectors `x, y ∈ ℝ^d`:
letting `W := (det A) • A⁻¹ - (c * det B) • B⁻¹`,
`(xᵀ W x) * (yᵀ W y) - (det A - c * det B) * (det A * det G(A⁻¹; x, y) - c * det B * det G(B⁻¹; x, y))`
`= (xᵀ W y)² + (1 - α) * (det A) * (det B) * det G(B⁻¹ - A⁻¹; x, y)`. -/
theorem det_all_deg_basis_free_sos_id {d : ℕ} {B E : Matrix (Fin d) (Fin d) ℝ}
    (hB : IsSymPD B) (hE : IsSymPSD E) (α : ℝ) (x y : Fin d → ℝ) :
    let A := B + E
    let c := 1 - α
    let W := A.det • A⁻¹ - (c * B.det) • B⁻¹
    (x ⬝ᵥ (W *ᵥ x)) * (y ⬝ᵥ (W *ᵥ y)) -
      (A.det - c * B.det) * (A.det * (gram2 A⁻¹ x y).det - c * B.det * (gram2 B⁻¹ x y).det) =
    (x ⬝ᵥ (W *ᵥ y)) ^ 2 + c * A.det * B.det * (gram2 (B⁻¹ - A⁻¹) x y).det := by
  intro A c W
  have hA : IsSymPD A := isSymPD_add_isSymPSD hB hE
  have hWsym : W.transpose = W := by
    dsimp only [W]
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
        (isSymPD_inv_psd hA).1, (isSymPD_inv_psd hB).1]
  have hxy : x ⬝ᵥ (W *ᵥ y) = y ⬝ᵥ (W *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hWsym, dotProduct_comm]
  have hgramW : gram2 W x y = A.det • gram2 A⁻¹ x y - (c * B.det) • gram2 B⁻¹ x y := by
    dsimp only [W]; rw [gram2_sub, gram2_smul, gram2_smul]
  have hgramDiff : gram2 (B⁻¹ - A⁻¹) x y = gram2 B⁻¹ x y - gram2 A⁻¹ x y := gram2_sub B⁻¹ A⁻¹ x y
  have hjac := det2_jacobi_defect A.det B.det c (gram2 A⁻¹ x y) (gram2 B⁻¹ x y)
  rw [← hgramW, ← hgramDiff] at hjac
  have hdetW : (gram2 W x y).det = (x ⬝ᵥ (W *ᵥ x)) * (y ⬝ᵥ (W *ᵥ y)) - (x ⬝ᵥ (W *ᵥ y)) ^ 2 := by
    rw [gram2_det, ← hxy]; ring
  linarith

/-- **GENERALIZED BASIS-FREE ALL-DEGREE SOS INEQUALITY (`α ≤ 1`)**:
Under the hypotheses of `det_all_deg_basis_free_sos_id`, for every `α ≤ 1`,
`(det A - (1 - α) * det B) * (det A * det G(A⁻¹; x, y) - (1 - α) * det B * det G(B⁻¹; x, y)) ≤ (xᵀ W x) * (yᵀ W y)`. -/
theorem det_all_deg_basis_free_sos {d : ℕ} {B E : Matrix (Fin d) (Fin d) ℝ}
    (hB : IsSymPD B) (hE : IsSymPSD E) {α : ℝ} (hα : α ≤ 1) (x y : Fin d → ℝ) :
    let A := B + E
    let c := 1 - α
    let W := A.det • A⁻¹ - (c * B.det) • B⁻¹
    (A.det - c * B.det) * (A.det * (gram2 A⁻¹ x y).det - c * B.det * (gram2 B⁻¹ x y).det) ≤
      (x ⬝ᵥ (W *ᵥ x)) * (y ⬝ᵥ (W *ᵥ y)) := by
  intro A c W
  have hid := det_all_deg_basis_free_sos_id hB hE α x y
  dsimp only at hid
  have hA : IsSymPD A := isSymPD_add_isSymPSD hB hE
  have hc : 0 ≤ c := by dsimp only [c]; linarith
  have hApos : 0 < A.det := isSymPD_det_pos hA
  have hBpos : 0 < B.det := isSymPD_det_pos hB
  have hdiff_psd : IsSymPSD (B⁻¹ - A⁻¹) := posDef_inv_sub_inv_psd hB hE
  have hgram_nn : 0 ≤ (gram2 (B⁻¹ - A⁻¹) x y).det := det_gram2_nonneg_of_psd hdiff_psd x y
  have hterm2 : 0 ≤ c * A.det * B.det * (gram2 (B⁻¹ - A⁻¹) x y).det :=
    mul_nonneg (mul_nonneg (mul_nonneg hc (le_of_lt hApos)) (le_of_lt hBpos)) hgram_nn
  have hsq : 0 ≤ (x ⬝ᵥ (W *ᵥ y)) ^ 2 := sq_nonneg _
  linarith

/-- Helper: trace expansion for `M` and `Xᵀ X`:
`Matrix.trace (M * (Xᵀ * X)) = ∑ p, (X p) ⬝ᵥ (M *ᵥ (X p))`. -/
lemma trace_mul_transpose_mul_self {d : ℕ} (M X : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace (M * (X.transpose * X)) = ∑ p : Fin d, X p ⬝ᵥ (M *ᵥ X p) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct]
  calc ∑ i : Fin d, ∑ k : Fin d, M i k * ∑ p : Fin d, X p k * X p i
      = ∑ i : Fin d, ∑ k : Fin d, ∑ p : Fin d, M i k * (X p k * X p i) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
    _ = ∑ i : Fin d, ∑ p : Fin d, ∑ k : Fin d, M i k * (X p k * X p i) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ p : Fin d, ∑ i : Fin d, ∑ k : Fin d, M i k * (X p k * X p i) := Finset.sum_comm
    _ = ∑ p : Fin d, ∑ i : Fin d, X p i * ∑ k : Fin d, M i k * X p k := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring

/-- Helper: bilinear `2 × 2` trace identity for symmetric `M`:
`tr(M Xᵀ X) * tr(M Yᵀ Y) - tr(M Xᵀ X M Yᵀ Y) = ∑ p, ∑ q, (gram2 M (X p) (Y q)).det`. -/
lemma trace2_gram2_eq {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hMsym : M.transpose = M)
    (X Y : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace (M * (X.transpose * X)) * Matrix.trace (M * (Y.transpose * Y)) -
      Matrix.trace (M * (X.transpose * X) * (M * (Y.transpose * Y))) =
    ∑ p : Fin d, ∑ q : Fin d, (gram2 M (X p) (Y q)).det := by
  have h1 : Matrix.trace (M * (X.transpose * X)) * Matrix.trace (M * (Y.transpose * Y)) =
      ∑ p : Fin d, ∑ q : Fin d, (X p ⬝ᵥ (M *ᵥ X p)) * (Y q ⬝ᵥ (M *ᵥ Y q)) := by
    rw [trace_mul_transpose_mul_self, trace_mul_transpose_mul_self, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
  have h2 : Matrix.trace (M * (X.transpose * X) * (M * (Y.transpose * Y))) =
      ∑ p : Fin d, ∑ q : Fin d, (X p ⬝ᵥ (M *ᵥ Y q)) * (Y q ⬝ᵥ (M *ᵥ X p)) := by
    have htr_cyc : Matrix.trace (M * (X.transpose * X) * (M * (Y.transpose * Y))) =
        Matrix.trace ((X * M * Y.transpose) * (Y * M * X.transpose)) := by
      have hassoc : M * (X.transpose * X) * (M * (Y.transpose * Y)) =
          (M * X.transpose) * (X * M * Y.transpose * Y) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.trace_mul_comm]
      congr 1; simp only [Matrix.mul_assoc]
    rw [htr_cyc]
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hXY : (X * M * Y.transpose) p q = X p ⬝ᵥ (M *ᵥ Y q) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
      calc ∑ k : Fin d, (∑ i : Fin d, X p i * M i k) * Y q k
          = ∑ k : Fin d, ∑ i : Fin d, X p i * M i k * Y q k :=
              Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
        _ = ∑ i : Fin d, ∑ k : Fin d, X p i * M i k * Y q k := Finset.sum_comm
        _ = ∑ i : Fin d, X p i * ∑ k : Fin d, M i k * Y q k := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring
    have hYX : (Y * M * X.transpose) q p = Y q ⬝ᵥ (M *ᵥ X p) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
      calc ∑ k : Fin d, (∑ i : Fin d, Y q i * M i k) * X p k
          = ∑ k : Fin d, ∑ i : Fin d, Y q i * M i k * X p k :=
              Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
        _ = ∑ i : Fin d, ∑ k : Fin d, Y q i * M i k * X p k := Finset.sum_comm
        _ = ∑ i : Fin d, Y q i * ∑ k : Fin d, M i k * X p k := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring
    rw [hXY, hYX]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [gram2_det]

/-- **Full Rank-`d` Basis-Free All-Degree Matrix `RR₂` Inequality**:
For any symmetric PD `B ≻ 0`, symmetric PSD `E ⪰ 0` (`A = B + E`), any `α ≤ 1` (`c = 1 - α`),
and any `d × d` factor matrices `Xu, Xv` (`Au = Xuᵀ Xu`, `Av = Xvᵀ Xv`):
`(det A - c det B) * (det A * tr₂(A⁻¹ Au, A⁻¹ Av) - c det B * tr₂(B⁻¹ Au, B⁻¹ Av))`
`≤ (det A * tr(A⁻¹ Au) - c det B * tr(B⁻¹ Au)) * (det A * tr(A⁻¹ Av) - c det B * tr(B⁻¹ Av))`. -/
theorem det_all_deg_matrix_rr2 {d : ℕ} {B E : Matrix (Fin d) (Fin d) ℝ}
    (hB : IsSymPD B) (hE : IsSymPSD E) {α : ℝ} (hα : α ≤ 1)
    (Xu Xv : Matrix (Fin d) (Fin d) ℝ) :
    let A := B + E
    let c := 1 - α
    let Au := Xu.transpose * Xu
    let Av := Xv.transpose * Xv
    (A.det - c * B.det) *
      (A.det * (Matrix.trace (A⁻¹ * Au) * Matrix.trace (A⁻¹ * Av) - Matrix.trace (A⁻¹ * Au * (A⁻¹ * Av))) -
       c * B.det * (Matrix.trace (B⁻¹ * Au) * Matrix.trace (B⁻¹ * Av) - Matrix.trace (B⁻¹ * Au * (B⁻¹ * Av)))) ≤
    (A.det * Matrix.trace (A⁻¹ * Au) - c * B.det * Matrix.trace (B⁻¹ * Au)) *
      (A.det * Matrix.trace (A⁻¹ * Av) - c * B.det * Matrix.trace (B⁻¹ * Av)) := by
  intro A c Au Av
  have hA : IsSymPD A := isSymPD_add_isSymPSD hB hE
  let W := A.det • A⁻¹ - (c * B.det) • B⁻¹
  have htr_u : A.det * Matrix.trace (A⁻¹ * Au) - c * B.det * Matrix.trace (B⁻¹ * Au) =
      ∑ p : Fin d, Xu p ⬝ᵥ (W *ᵥ Xu p) := by
    rw [← trace_mul_transpose_mul_self W Xu]
    dsimp only [W, Au]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  have htr_v : A.det * Matrix.trace (A⁻¹ * Av) - c * B.det * Matrix.trace (B⁻¹ * Av) =
      ∑ q : Fin d, Xv q ⬝ᵥ (W *ᵥ Xv q) := by
    rw [← trace_mul_transpose_mul_self W Xv]
    dsimp only [W, Av]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  rw [htr_u, htr_v, trace2_gram2_eq (isSymPD_inv_psd hA).1 Xu Xv,
      trace2_gram2_eq (isSymPD_inv_psd hB).1 Xu Xv]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  exact det_all_deg_basis_free_sos hB hE hα (Xu p) (Xv q)

/-! ## Part 3: Exact Bivariate Determinant Expansion & All-`d`, All-`n` Non-Pólya–Schur Lower-Cutoff `RR₂` -/

/-- Bivariate polynomial `det(M + x A + y B)` in `ℝ[Y][X]` (outer `X` = `x`, inner `X` = `y`). -/
noncomputable def detBivar {d : ℕ} (M A B : Matrix (Fin d) (Fin d) ℝ) : Polynomial (Polynomial ℝ) :=
  (M.map (fun r => Polynomial.C (Polynomial.C r)) +
   (Polynomial.X : Polynomial (Polynomial ℝ)) • A.map (fun r => Polynomial.C (Polynomial.C r)) +
   Polynomial.C (Polynomial.X : Polynomial ℝ) • B.map (fun r => Polynomial.C (Polynomial.C r))).det

/-- Convenience extractor `[x^i y^j] P` for `P : Polynomial (Polynomial ℝ)`. -/
noncomputable def bivarCoeff (P : Polynomial (Polynomial ℝ)) (i j : ℕ) : ℝ :=
  (P.coeff i).coeff j

lemma detBivar_mul_left {d : ℕ} (M A B : Matrix (Fin d) (Fin d) ℝ) (hM : IsUnit M.det) :
    detBivar M A B =
      Polynomial.C (Polynomial.C M.det) * detBivar 1 (M⁻¹ * A) (M⁻¹ * B) := by
  let φ : ℝ →+* Polynomial (Polynomial ℝ) := Polynomial.C.comp Polynomial.C
  have hMmap : M.map φ * (1 + (Polynomial.X : Polynomial (Polynomial ℝ)) • (M⁻¹ * A).map φ +
        Polynomial.C (Polynomial.X : Polynomial ℝ) • (M⁻¹ * B).map φ) =
      M.map φ + (Polynomial.X : Polynomial (Polynomial ℝ)) • A.map φ +
        Polynomial.C (Polynomial.X : Polynomial ℝ) • B.map φ := by
    have hmul_map (X Y : Matrix (Fin d) (Fin d) ℝ) : (X * Y).map φ = X.map φ * Y.map φ := by
      ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
    rw [mul_add, mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul,
        ← hmul_map, ← hmul_map, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv M hM, Matrix.one_mul, Matrix.one_mul]
  have hdet_mul := congrArg Matrix.det hMmap
  have hmap : (M.map φ).det = φ M.det := (RingHom.map_det φ M).symm
  have h1map : (1 : Matrix (Fin d) (Fin d) ℝ).map φ = 1 := by
    ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  rw [Matrix.det_mul, hmap] at hdet_mul
  simpa [detBivar, φ, h1map, Function.comp_def] using hdet_mul.symm

private lemma bivarCoeff_mul_11 (f Q : Polynomial (Polynomial ℝ)) :
    bivarCoeff (f * Q) 1 1 =
    bivarCoeff f 0 0 * bivarCoeff Q 1 1 + bivarCoeff f 0 1 * bivarCoeff Q 1 0 +
    bivarCoeff f 1 0 * bivarCoeff Q 0 1 + bivarCoeff f 1 1 * bivarCoeff Q 0 0 := by
  have h1 : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  simp only [bivarCoeff, Polynomial.coeff_mul, h1, Finset.sum_insert, Finset.mem_singleton,
    Finset.sum_singleton, Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self, not_false_eq_true,
    Polynomial.coeff_add]
  ring

/-- Helper: `bivarCoeff` of `∏ i ∈ s, (1 + x p_i + y q_i)` at `(0,0)`, `(1,0)`, `(0,1)`, `(1,1)`. -/
private lemma prod_one_add_linear_coeffs {ι : Type*} (s : Finset ι) (p q : ι → ℝ) :
    let P : Polynomial (Polynomial ℝ) :=
      ∏ i ∈ s, (1 + Polynomial.X * Polynomial.C (Polynomial.C (p i)) +
        Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (q i)))
    bivarCoeff P 0 0 = 1 ∧
    bivarCoeff P 1 0 = ∑ i ∈ s, p i ∧
    bivarCoeff P 0 1 = ∑ i ∈ s, q i ∧
    bivarCoeff P 1 1 = (∑ i ∈ s, p i) * (∑ i ∈ s, q i) - ∑ i ∈ s, p i * q i := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [bivarCoeff, Polynomial.coeff_one]
  | insert a s ha ih =>
    dsimp only at ih ⊢
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    set Q : Polynomial (Polynomial ℝ) :=
      ∏ i ∈ s, (1 + Polynomial.X * Polynomial.C (Polynomial.C (p i)) +
        Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (q i)))
    set f : Polynomial (Polynomial ℝ) :=
      1 + Polynomial.X * Polynomial.C (Polynomial.C (p a)) +
        Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (q a))
    have hf00 : bivarCoeff f 0 0 = 1 := by simp [f, bivarCoeff, Polynomial.coeff_one]
    have hf10 : bivarCoeff f 1 0 = p a := by simp [f, bivarCoeff, Polynomial.coeff_one]
    have hf01 : bivarCoeff f 0 1 = q a := by simp [f, bivarCoeff, Polynomial.coeff_one]
    have hf11 : bivarCoeff f 1 1 = 0 := by simp [f, bivarCoeff, Polynomial.coeff_one]
    have hmul00 : bivarCoeff (f * Q) 0 0 = bivarCoeff f 0 0 * bivarCoeff Q 0 0 := by
      simp [bivarCoeff, Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero]
    have hmul10 : bivarCoeff (f * Q) 1 0 =
        bivarCoeff f 0 0 * bivarCoeff Q 1 0 + bivarCoeff f 1 0 * bivarCoeff Q 0 0 := by
      simp [bivarCoeff, Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ,
        Finset.Nat.antidiagonal_zero]
    have hmul01 : bivarCoeff (f * Q) 0 1 =
        bivarCoeff f 0 0 * bivarCoeff Q 0 1 + bivarCoeff f 0 1 * bivarCoeff Q 0 0 := by
      simp [bivarCoeff, Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ,
        Finset.Nat.antidiagonal_zero]
    have hmul11 : bivarCoeff (f * Q) 1 1 =
        bivarCoeff f 0 0 * bivarCoeff Q 1 1 + bivarCoeff f 0 1 * bivarCoeff Q 1 0 +
        bivarCoeff f 1 0 * bivarCoeff Q 0 1 + bivarCoeff f 1 1 * bivarCoeff Q 0 0 :=
      bivarCoeff_mul_11 f Q
    rcases ih with ⟨h00, h10, h01, h11⟩
    refine ⟨by rw [hmul00, hf00, h00, one_mul],
            by rw [hmul10, hf00, hf10, h10, h00]; ring,
            by rw [hmul01, hf00, hf01, h01, h00]; ring,
            by rw [hmul11, hf00, hf01, hf10, hf11, h00, h10, h01, h11]; ring⟩

/-- Helper: `bivarCoeff` of `∏ i ∈ s, (x p_i + y q_i)` vanishes when `s.card > i + j`. -/
private lemma prod_linear_bivarCoeff_eq_zero {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    {k l : ℕ} (hlt : k + l < s.card) :
    bivarCoeff (∏ i ∈ s, (Polynomial.X * Polynomial.C (Polynomial.C (p i)) +
      Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (q i)))) k l = 0 := by
  classical
  induction s using Finset.induction generalizing k l with
  | empty => simp at hlt
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rw [Finset.card_insert_of_notMem ha] at hlt
    set Q : Polynomial (Polynomial ℝ) :=
      ∏ i ∈ s, (Polynomial.X * Polynomial.C (Polynomial.C (p i)) +
        Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (q i)))
    rw [add_mul, mul_assoc, mul_assoc]
    simp only [bivarCoeff, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have h1 : ((Polynomial.X * (Polynomial.C (Polynomial.C (p a)) * Q)).coeff k).coeff l = 0 := by
      cases k with
      | zero => simp
      | succ k' =>
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
        have := ih (k := k') (l := l) (by omega)
        dsimp only [bivarCoeff] at this
        rw [this, mul_zero]
    have h2 : (Polynomial.X * (Polynomial.C (q a) * Q.coeff k)).coeff l = 0 := by
      cases l with
      | zero => simp
      | succ l' =>
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
        have := ih (k := k) (l := l') (by omega)
        dsimp only [bivarCoeff] at this
        rw [this, mul_zero]
    rw [h1, h2, add_zero]

/-- Helper: `bivarCoeff` of a product `A * B` where `bivarCoeff A k' l' = 0` for all `k' + l' < m`
vanishes for all `k + l < m`! -/
private lemma bivarCoeff_mul_eq_zero_of_lt {A B : Polynomial (Polynomial ℝ)} {m : ℕ}
    (hA : ∀ k' l', k' + l' < m → bivarCoeff A k' l' = 0)
    {k l : ℕ} (hkl : k + l < m) :
    bivarCoeff (A * B) k l = 0 := by
  simp only [bivarCoeff, Polynomial.coeff_mul, coeff_finset_sum]
  refine Finset.sum_eq_zero fun x hx => ?_
  refine Finset.sum_eq_zero fun y hy => ?_
  have hx' : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
  have hy' : y.1 + y.2 = l := Finset.mem_antidiagonal.mp hy
  dsimp only [bivarCoeff] at hA
  rw [hA x.1 y.1 (by omega), zero_mul]

/-- Exact `(0,0)`, `(1,0)`, `(0,1)`, `(1,1)` coefficients of `det(I_d + x P + y Q)` for ANY `d`! -/
theorem detBivar_one_coeffs {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℝ) :
    bivarCoeff (detBivar 1 P Q) 0 0 = 1 ∧
    bivarCoeff (detBivar 1 P Q) 1 0 = Matrix.trace P ∧
    bivarCoeff (detBivar 1 P Q) 0 1 = Matrix.trace Q ∧
    bivarCoeff (detBivar 1 P Q) 1 1 = Matrix.trace P * Matrix.trace Q - Matrix.trace (P * Q) := by
  classical
  let M : Matrix (Fin d) (Fin d) (Polynomial (Polynomial ℝ)) :=
    (1 : Matrix (Fin d) (Fin d) ℝ).map (fun r => Polynomial.C (Polynomial.C r)) +
    (Polynomial.X : Polynomial (Polynomial ℝ)) • P.map (fun r => Polynomial.C (Polynomial.C r)) +
    Polynomial.C (Polynomial.X : Polynomial ℝ) • Q.map (fun r => Polynomial.C (Polynomial.C r))
  have hdet : detBivar 1 P Q = ∑ σ : Equiv.Perm (Fin d),
      ((Equiv.Perm.sign σ : ℤ) : Polynomial (Polynomial ℝ)) * ∏ i : Fin d, M (σ i) i := by
    simp only [detBivar, M, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  have hM_eq (i : Fin d) : M i i =
      1 + Polynomial.X * Polynomial.C (Polynomial.C (P i i)) +
        Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (Q i i)) := by
    simp [M]
  have hM_ne {i j : Fin d} (hne : i ≠ j) : M i j =
      Polynomial.X * Polynomial.C (Polynomial.C (P i j)) +
        Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (Q i j)) := by
    simp [M, Matrix.one_apply_ne hne]
  let S (σ : Equiv.Perm (Fin d)) : Finset (Fin d) := Finset.univ.filter (fun i => σ i ≠ i)
  have hterm_split (σ : Equiv.Perm (Fin d)) :
      (∏ i : Fin d, M (σ i) i) =
      (∏ i ∈ S σ, (Polynomial.X * Polynomial.C (Polynomial.C (P (σ i) i)) +
        Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (Q (σ i) i)))) *
      (∏ i ∈ (S σ)ᶜ, (1 + Polynomial.X * Polynomial.C (Polynomial.C (P i i)) +
        Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (Q i i)))) := by
    rw [← Finset.prod_mul_prod_compl (S σ) (fun i => M (σ i) i)]
    refine congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun i hi => hM_ne (Finset.mem_filter.mp hi).2)
      (Finset.prod_congr rfl fun i hi => ?_)
    have hfix : σ i = i := by
      have := Finset.mem_compl.mp hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
      exact this
    rw [hfix, hM_eq i]
  have hvanish (σ : Equiv.Perm (Fin d)) {k l : ℕ} (hlt : k + l < (S σ).card) :
      bivarCoeff (∏ i : Fin d, M (σ i) i) k l = 0 := by
    rw [hterm_split σ]
    exact bivarCoeff_mul_eq_zero_of_lt (fun k' l' h' =>
      prod_linear_bivarCoeff_eq_zero (S σ) (fun i => P (σ i) i) (fun i => Q (σ i) i) h') hlt
  have hS_ne_one (σ : Equiv.Perm (Fin d)) : (S σ).card ≠ 1 := by
    intro h1
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    have hiS : i ∈ S σ := by rw [hi]; exact Finset.mem_singleton_self _
    have hne : σ i ≠ i := (Finset.mem_filter.mp hiS).2
    have hσiS : σ i ∈ S σ := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun h => hne (σ.injective h)⟩
    rw [hi, Finset.mem_singleton] at hσiS
    exact hne hσiS
  have hS_eq_zero (σ : Equiv.Perm (Fin d)) : (S σ).card = 0 ↔ σ = 1 := by
    constructor
    · intro h0
      apply Equiv.ext
      intro i
      by_contra hne
      have : i ∈ S σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have := Finset.card_pos.mpr ⟨i, this⟩
      omega
    · rintro rfl; simp [S]
  have hbivar_sum (k l : ℕ) :
      bivarCoeff (detBivar 1 P Q) k l =
      ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) * bivarCoeff (∏ i : Fin d, M (σ i) i) k l := by
    rw [hdet]
    simp only [bivarCoeff, coeff_finset_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hcast : ((Equiv.Perm.sign σ : ℤ) : Polynomial (Polynomial ℝ)) =
        Polynomial.C (Polynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ)) := by
      cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
      | inl h => simp [h]
      | inr h => simp [h]
    rw [hcast, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  have hid_prod : (∏ i : Fin d, M ((1 : Equiv.Perm (Fin d)) i) i) =
      ∏ i : Fin d, (1 + Polynomial.X * Polynomial.C (Polynomial.C (P i i)) +
        Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (Q i i))) :=
    Finset.prod_congr rfl fun i _ => hM_eq i
  have hid_coeffs := prod_one_add_linear_coeffs (Finset.univ : Finset (Fin d)) (fun i => P i i) (fun i => Q i i)
  rw [← hid_prod] at hid_coeffs
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hbivar_sum, Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
    · rw [hid_coeffs.1]; simp
    · intro σ _ hne
      have hpos : 0 < (S σ).card := Nat.pos_of_ne_zero (mt (hS_eq_zero σ).mp hne)
      rw [hvanish σ hpos, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hbivar_sum, Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
    · simpa [Matrix.trace, Matrix.diag] using hid_coeffs.2.1
    · intro σ _ hne
      have hne0 : (S σ).card ≠ 0 := mt (hS_eq_zero σ).mp hne
      have hne1 : (S σ).card ≠ 1 := hS_ne_one σ
      rw [hvanish σ (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hbivar_sum, Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
    · simpa [Matrix.trace, Matrix.diag] using hid_coeffs.2.2.1
    · intro σ _ hne
      have hne0 : (S σ).card ≠ 0 := mt (hS_eq_zero σ).mp hne
      have hne1 : (S σ).card ≠ 1 := hS_ne_one σ
      rw [hvanish σ (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hbivar_sum]
    let T2 : Finset (Equiv.Perm (Fin d)) := Finset.univ.filter (fun σ => (S σ).card = 2)
    have hsplit : (∑ σ : Equiv.Perm (Fin d),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * bivarCoeff (∏ i : Fin d, M (σ i) i) 1 1) =
        bivarCoeff (∏ i : Fin d, M ((1 : Equiv.Perm (Fin d)) i) i) 1 1 +
        ∑ σ ∈ T2, ((Equiv.Perm.sign σ : ℤ) : ℝ) * bivarCoeff (∏ i : Fin d, M (σ i) i) 1 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Equiv.Perm (Fin d)))]
      simp only [map_one, Units.val_one, Int.cast_one, one_mul]
      congr 1
      have hsub : T2 ⊆ Finset.univ.erase (1 : Equiv.Perm (Fin d)) := by
        intro σ hσ
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        rintro rfl
        have h2 : (S (1 : Equiv.Perm (Fin d))).card = 2 := (Finset.mem_filter.mp hσ).2
        simp [S] at h2
      rw [← Finset.sum_subset hsub]
      intro σ hσ hnotT2
      have hne1 : σ ≠ 1 := Finset.ne_of_mem_erase hσ
      have hne0 : (S σ).card ≠ 0 := mt (hS_eq_zero σ).mp hne1
      have hne1c : (S σ).card ≠ 1 := hS_ne_one σ
      have hne2 : (S σ).card ≠ 2 := fun h => hnotT2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [hvanish σ (by omega), mul_zero]
    rw [hsplit, hid_coeffs.2.2.2]
    have hT2_swap (a b : Fin d) (hab : a ≠ b) :
        let σ := Equiv.swap a b
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * bivarCoeff (∏ i : Fin d, M (σ i) i) 1 1 =
          -(P b a * Q a b + P a b * Q b a) := by
      intro σ
      have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ) = -1 := by
        simp [σ, Equiv.Perm.sign_swap hab]
      rw [hsign, neg_one_mul]
      congr 1
      have hSswap : S σ = {a, b} := by
        ext i; simp only [S, σ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        by_cases ha : i = a
        · subst ha; simp [hab.symm]
        · by_cases hb : i = b
          · subst hb; simp [hab]
          · simp [Equiv.swap_apply_of_ne_of_ne ha hb, ha, hb]
      rw [hterm_split σ, hSswap]
      set L := ∏ i ∈ ({a, b} : Finset (Fin d)),
        (Polynomial.X * Polynomial.C (Polynomial.C (P (σ i) i)) +
          Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (Q (σ i) i)))
      set R := ∏ i ∈ ({a, b} : Finset (Fin d))ᶜ,
        (1 + Polynomial.X * Polynomial.C (Polynomial.C (P i i)) +
          Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (Q i i)))
      have hL00 : bivarCoeff L 0 0 = 0 :=
        prod_linear_bivarCoeff_eq_zero {a, b} _ _ (by rw [Finset.card_pair hab]; omega)
      have hL10 : bivarCoeff L 1 0 = 0 :=
        prod_linear_bivarCoeff_eq_zero {a, b} _ _ (by rw [Finset.card_pair hab]; omega)
      have hL01 : bivarCoeff L 0 1 = 0 :=
        prod_linear_bivarCoeff_eq_zero {a, b} _ _ (by rw [Finset.card_pair hab]; omega)
      have hL11 : bivarCoeff L 1 1 = P b a * Q a b + P a b * Q b a := by
        dsimp only [L]
        rw [Finset.prod_pair hab]
        have hσa : σ a = b := Equiv.swap_apply_left a b
        have hσb : σ b = a := Equiv.swap_apply_right a b
        rw [hσa, hσb, bivarCoeff_mul_11]
        have hlin (x y : ℝ) :
            let f : Polynomial (Polynomial ℝ) :=
              Polynomial.X * Polynomial.C (Polynomial.C x) +
                Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C y)
            bivarCoeff f 0 0 = 0 ∧ bivarCoeff f 1 0 = x ∧
            bivarCoeff f 0 1 = y ∧ bivarCoeff f 1 1 = 0 := by
          refine ⟨by simp [bivarCoeff], by simp [bivarCoeff],
                  by simp [bivarCoeff], by simp [bivarCoeff]⟩
        have h1 := hlin (P b a) (Q b a)
        have h2 := hlin (P a b) (Q a b)
        dsimp only at h1 h2
        rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2]
        ring
      have hR00 : bivarCoeff R 0 0 = 1 :=
        (prod_one_add_linear_coeffs ({a, b} : Finset (Fin d))ᶜ (fun i => P i i) (fun i => Q i i)).1
      rw [bivarCoeff_mul_11, hL00, hL10, hL01, hL11, hR00]
      ring
    have hT2_sum :
        (2 : ℝ) * (∑ σ ∈ T2, ((Equiv.Perm.sign σ : ℤ) : ℝ) * bivarCoeff (∏ i : Fin d, M (σ i) i) 1 1) =
        ∑ a : Fin d, ∑ b ∈ Finset.univ.erase a, -(P b a * Q a b + P a b * Q b a) := by
      let pairs : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.1 ≠ p.2)
      have hpairs_sum : (∑ a : Fin d, ∑ b ∈ Finset.univ.erase a, -(P b a * Q a b + P a b * Q b a)) =
          ∑ p ∈ pairs, -(P p.2 p.1 * Q p.1 p.2 + P p.1 p.2 * Q p.2 p.1) := by
        dsimp only [pairs]
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext b; simp [Finset.mem_erase, ne_comm]) fun _ _ => rfl
      rw [hpairs_sum]
      have hfiber : ∀ σ ∈ T2, (pairs.filter (fun p => Equiv.swap p.1 p.2 = σ)).card = 2 := by
        intro σ hσ
        have hcard2 : (S σ).card = 2 := (Finset.mem_filter.mp hσ).2
        obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hcard2
        have hσ_eq : σ = Equiv.swap a b := by
          have haS : a ∈ S σ := by rw [hSab]; simp
          have hbS : b ∈ S σ := by rw [hSab]; simp
          have ha_ne : σ a ≠ a := (Finset.mem_filter.mp haS).2
          have hb_ne : σ b ≠ b := (Finset.mem_filter.mp hbS).2
          have hσa_in : σ a ∈ S σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => ha_ne (σ.injective h)⟩
          have hσb_in : σ b ∈ S σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hb_ne (σ.injective h)⟩
          rw [hSab, Finset.mem_insert, Finset.mem_singleton] at hσa_in hσb_in
          have hσa : σ a = b := hσa_in.resolve_left ha_ne
          have hσb : σ b = a := hσb_in.resolve_right hb_ne
          ext i
          by_cases hia : i = a
          · subst hia; simp [hσa]
          · by_cases hib : i = b
            · subst hib; simp [hσb]
            · have hi_not : i ∉ S σ := by rw [hSab]; simp [hia, hib]
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi_not
              rw [hi_not, Equiv.swap_apply_of_ne_of_ne hia hib]
        have hfilt_eq : pairs.filter (fun p => Equiv.swap p.1 p.2 = σ) = {(a, b), (b, a)} := by
          ext ⟨x, y⟩
          simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨hxy, hsw⟩
            have hxS : x ∈ S σ := by
              rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
              rw [← hsw, Equiv.swap_apply_left]; exact hxy.symm
            have hyS : y ∈ S σ := by
              rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
              rw [← hsw, Equiv.swap_apply_right]; exact hxy
            rw [hSab, Finset.mem_insert, Finset.mem_singleton] at hxS hyS
            rcases hxS with rfl | rfl <;> rcases hyS with rfl | rfl
            · exact absurd rfl hxy
            · left; exact ⟨rfl, rfl⟩
            · right; exact ⟨rfl, rfl⟩
            · exact absurd rfl hxy
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨hab, hσ_eq.symm⟩
            · exact ⟨hab.symm, by rw [Equiv.swap_comm, hσ_eq]⟩
        rw [hfilt_eq, Finset.card_pair (by intro h; simp at h; exact hab h.1)]
      have hmaps : ∀ p ∈ pairs, Equiv.swap p.1 p.2 ∈ T2 := by
        intro p hp
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hSsw : S (Equiv.swap p.1 p.2) = {p.1, p.2} := by
          ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          by_cases h1 : i = p.1
          · subst h1; simp [hne.symm]
          · by_cases h2 : i = p.2
            · subst h2; simp [hne]
            · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
        rw [hSsw, Finset.card_pair hne]
      calc (2 : ℝ) * ∑ σ ∈ T2, ((Equiv.Perm.sign σ : ℤ) : ℝ) * bivarCoeff (∏ i : Fin d, M (σ i) i) 1 1
          = ∑ σ ∈ T2, (pairs.filter (fun p => Equiv.swap p.1 p.2 = σ)).card •
              (((Equiv.Perm.sign σ : ℤ) : ℝ) * bivarCoeff (∏ i : Fin d, M (σ i) i) 1 1) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun σ hσ => ?_
              rw [hfiber σ hσ, nsmul_eq_mul]; norm_num
        _ = ∑ σ ∈ T2, ∑ p ∈ pairs.filter (fun p => Equiv.swap p.1 p.2 = σ),
              (((Equiv.Perm.sign (Equiv.swap p.1 p.2) : ℤ) : ℝ) *
                bivarCoeff (∏ i : Fin d, M (Equiv.swap p.1 p.2 i) i) 1 1) := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [← Finset.sum_const]
              exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
        _ = ∑ p ∈ pairs, (((Equiv.Perm.sign (Equiv.swap p.1 p.2) : ℤ) : ℝ) *
              bivarCoeff (∏ i : Fin d, M (Equiv.swap p.1 p.2 i) i) 1 1) :=
              Finset.sum_fiberwise_of_maps_to hmaps _
        _ = ∑ p ∈ pairs, -(P p.2 p.1 * Q p.1 p.2 + P p.1 p.2 * Q p.2 p.1) :=
              Finset.sum_congr rfl fun p hp => hT2_swap p.1 p.2 (Finset.mem_filter.mp hp).2
    have hdiag_cancel :
        (∑ a : Fin d, ∑ b ∈ Finset.univ.erase a, -(P b a * Q a b + P a b * Q b a)) =
        (2 : ℝ) * (∑ i : Fin d, P i i * Q i i - Matrix.trace (P * Q)) := by
      have h1 : (∑ a : Fin d, ∑ b ∈ Finset.univ.erase a, P a b * Q b a) =
          Matrix.trace (P * Q) - ∑ i : Fin d, P i i * Q i i := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        have hstep : ∀ a : Fin d, (∑ b : Fin d, P a b * Q b a) =
            P a a * Q a a + ∑ b ∈ Finset.univ.erase a, P a b * Q b a := fun a =>
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)).symm
        simp_rw [hstep, Finset.sum_add_distrib]
        ring
      have h2 : (∑ a : Fin d, ∑ b ∈ Finset.univ.erase a, P b a * Q a b) =
          ∑ a : Fin d, ∑ b ∈ Finset.univ.erase a, P a b * Q b a := by
        have hswap : (∑ a : Fin d, ∑ b ∈ Finset.univ.erase a, P b a * Q a b) =
            ∑ a : Fin d, ∑ b : Fin d, if b ≠ a then P b a * Q a b else 0 :=
          Finset.sum_congr rfl fun a _ => by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext b; simp [Finset.mem_erase]) fun _ _ => rfl
        have hswap2 : (∑ a : Fin d, ∑ b ∈ Finset.univ.erase a, P a b * Q b a) =
            ∑ a : Fin d, ∑ b : Fin d, if b ≠ a then P a b * Q b a else 0 :=
          Finset.sum_congr rfl fun a _ => by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext b; simp [Finset.mem_erase]) fun _ _ => rfl
        rw [hswap, hswap2, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases h : a ≠ b
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (fun h' => h h'.symm)]
      simp only [neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      rw [h2, h1]
      ring
    have hT2_final :
        (∑ σ ∈ T2, ((Equiv.Perm.sign σ : ℤ) : ℝ) * bivarCoeff (∏ i : Fin d, M (σ i) i) 1 1) =
        ∑ i : Fin d, P i i * Q i i - Matrix.trace (P * Q) := by linarith
    rw [hT2_final]
    simp only [Matrix.trace, Matrix.diag]
    ring

/-- Exact `(0,0)`, `(1,0)`, `(0,1)`, `(1,1)` coefficients of `det(M + x A + y B)` for invertible `M`! -/
theorem detBivar_coeffs_of_isUnit {d : ℕ} (M A B : Matrix (Fin d) (Fin d) ℝ) (hM : IsUnit M.det) :
    bivarCoeff (detBivar M A B) 0 0 = M.det ∧
    bivarCoeff (detBivar M A B) 1 0 = M.det * Matrix.trace (M⁻¹ * A) ∧
    bivarCoeff (detBivar M A B) 0 1 = M.det * Matrix.trace (M⁻¹ * B) ∧
    bivarCoeff (detBivar M A B) 1 1 =
      M.det * (Matrix.trace (M⁻¹ * A) * Matrix.trace (M⁻¹ * B) - Matrix.trace (M⁻¹ * A * (M⁻¹ * B))) := by
  rw [detBivar_mul_left M A B hM]
  have hscale (P : Polynomial (Polynomial ℝ)) (r : ℝ) (i j : ℕ) :
      bivarCoeff (Polynomial.C (Polynomial.C r) * P) i j = r * bivarCoeff P i j := by
    simp [bivarCoeff, Polynomial.coeff_C_mul]
  rcases detBivar_one_coeffs (M⁻¹ * A) (M⁻¹ * B) with ⟨h00, h10, h01, h11⟩
  refine ⟨by rw [hscale, h00, mul_one],
          by rw [hscale, h10],
          by rw [hscale, h01],
          by rw [hscale, h11]⟩

/-- Continuity of `bivarCoeff (detBivar (M + ε • 1) A B) i j` in `ε` (for singular-matrix perturbation). -/
lemma continuous_bivarCoeff_detBivar {d : ℕ} (M A B : Matrix (Fin d) (Fin d) ℝ) (i j : ℕ) :
    Continuous (fun ε : ℝ => bivarCoeff (detBivar (M + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) A B) i j) := by
  classical
  have hcont_prod : ∀ (s : Finset (Fin d)) (F : Fin d → ℝ → Polynomial (Polynomial ℝ)),
      (∀ a ∈ s, ∀ k l, Continuous (fun ε => bivarCoeff (F a ε) k l)) →
      ∀ k l, Continuous (fun ε => bivarCoeff (∏ a ∈ s, F a ε) k l) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro F _ k l; simp only [Finset.prod_empty]; exact continuous_const
    | insert a s ha ih =>
      intro F hF k l
      have hmul : (fun ε => bivarCoeff (∏ b ∈ insert a s, F b ε) k l) =
          fun ε => ∑ x ∈ Finset.antidiagonal k, ∑ y ∈ Finset.antidiagonal l,
            bivarCoeff (F a ε) x.1 y.1 * bivarCoeff (∏ b ∈ s, F b ε) x.2 y.2 := by
        funext ε
        rw [Finset.prod_insert ha]
        simp only [bivarCoeff, Polynomial.coeff_mul, coeff_finset_sum]
      rw [hmul]
      exact continuous_finset_sum' (Finset.antidiagonal k)
        (fun x ε => ∑ y ∈ Finset.antidiagonal l, bivarCoeff (F a ε) x.1 y.1 * bivarCoeff (∏ b ∈ s, F b ε) x.2 y.2)
        fun x _ => continuous_finset_sum' (Finset.antidiagonal l)
          (fun y ε => bivarCoeff (F a ε) x.1 y.1 * bivarCoeff (∏ b ∈ s, F b ε) x.2 y.2)
          fun y _ => (hF a (Finset.mem_insert_self _ _) x.1 y.1).mul
            (ih F (fun b hb => hF b (Finset.mem_insert_of_mem hb)) x.2 y.2)
  have hdet_eq : (fun ε : ℝ => bivarCoeff (detBivar (M + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) A B) i j) =
      fun ε => ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        bivarCoeff (∏ r : Fin d,
          (Polynomial.C (Polynomial.C ((M + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) (σ r) r)) +
           Polynomial.X * Polynomial.C (Polynomial.C (A (σ r) r)) +
           Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (B (σ r) r)))) i j := by
    funext ε
    simp only [detBivar, Matrix.det_apply, Units.smul_def, zsmul_eq_mul, bivarCoeff,
      coeff_finset_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hcast : ((Equiv.Perm.sign σ : ℤ) : Polynomial (Polynomial ℝ)) =
        Polynomial.C (Polynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ)) := by
      cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
      | inl h => simp [h]
      | inr h => simp [h]
    rw [hcast, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    congr 2
  rw [hdet_eq]
  refine continuous_finset_sum' Finset.univ
    (fun σ ε => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      bivarCoeff (∏ r : Fin d,
        (Polynomial.C (Polynomial.C ((M + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) (σ r) r)) +
         Polynomial.X * Polynomial.C (Polynomial.C (A (σ r) r)) +
         Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (B (σ r) r)))) i j)
    fun σ _ => continuous_const.mul ?_
  refine hcont_prod Finset.univ _ (fun r _ k l => ?_) i j
  have hterm : (fun ε : ℝ => bivarCoeff
      (Polynomial.C (Polynomial.C ((M + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) (σ r) r)) +
       Polynomial.X * Polynomial.C (Polynomial.C (A (σ r) r)) +
       Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (B (σ r) r))) k l) =
      fun ε => (if k = 0 ∧ l = 0 then (M (σ r) r + ε * (1 : Matrix (Fin d) (Fin d) ℝ) (σ r) r) else 0) +
        bivarCoeff (Polynomial.X * Polynomial.C (Polynomial.C (A (σ r) r)) +
          Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (B (σ r) r))) k l := by
    funext ε
    simp only [bivarCoeff, Polynomial.coeff_add, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [add_assoc]
    congr 1
    by_cases hk : k = 0
    · subst hk; by_cases hl : l = 0
      · subst hl; simp
      · simp [hl, Polynomial.coeff_C]
    · simp [hk, Polynomial.coeff_C]
  rw [hterm]
  have hite : Continuous (fun ε : ℝ =>
      if k = 0 ∧ l = 0 then M (σ r) r + ε * (1 : Matrix (Fin d) (Fin d) ℝ) (σ r) r else 0) := by
    split_ifs
    · exact continuous_const.add (continuous_id.mul continuous_const)
    · exact continuous_const
  exact hite.add continuous_const

/-- **MAIN THEOREM — All-Degree (`d ≥ 1`), All-`n` (`n ≥ 3`) Non-Pólya–Schur Lower-Cutoff `RR₂`
for Arbitrary `d × d` PSD Determinantal Polynomials**:
For ANY degree `d`, ANY number of blocks `n`, ANY `X : Fin n → Matrix (Fin d) (Fin d) ℝ`
(encoding arbitrary `d × d` PSD matrices `A_j = X_jᵀ X_j`), ANY three blocks `u, v, r₀`,
ANY surviving background subset `S : Finset (Fin n)`, and ANY lower-cutoff weight `α ≤ 1`
on `B_{r₀} = 0` (`w_{r₀} = (α, 1, 1, …, 1)`, including the non-Pólya–Schur lower cutoff `B_{r₀} ≥ 1`
at `α = 0`), the bivariate generating polynomial
`P_α(x, y) := det(x A_u + y A_v + A_{r₀} + ∑ k ∈ S, A_k) - (1 - α) det(x A_u + y A_v + ∑ k ∈ S, A_k)`
satisfies the `RR₂` inequality
`[x⁰ y⁰] P_α * [x¹ y¹] P_α ≤ [x¹ y⁰] P_α * [x⁰ y¹] P_α`! -/
theorem det_all_deg_lower_cutoff_rr2 {d n : ℕ}
    (X : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (u v r₀ : Fin n) (S : Finset (Fin n))
    {α : ℝ} (hα : α ≤ 1) :
    let Au := (X u).transpose * X u
    let Av := (X v).transpose * X v
    let E := (X r₀).transpose * X r₀
    let B := ∑ k ∈ S, (X k).transpose * X k
    let P_α := detBivar (B + E) Au Av - Polynomial.C (Polynomial.C (1 - α)) * detBivar B Au Av
    bivarCoeff P_α 0 0 * bivarCoeff P_α 1 1 ≤ bivarCoeff P_α 1 0 * bivarCoeff P_α 0 1 := by
  intro Au Av E B P_α
  have hE : IsSymPSD E := isSymPSD_transpose_mul_self (X r₀)
  have hB : IsSymPSD B := isSymPSD_sum S _ fun k _ => isSymPSD_transpose_mul_self (X k)
  let P_eps (ε : ℝ) : Polynomial (Polynomial ℝ) :=
    detBivar (B + ε • (1 : Matrix (Fin d) (Fin d) ℝ) + E) Au Av -
      Polynomial.C (Polynomial.C (1 - α)) *
        detBivar (B + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) Au Av
  have hcoeff_eps (ε : ℝ) (i j : ℕ) :
      bivarCoeff (P_eps ε) i j =
      bivarCoeff (detBivar ((B + E) + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) Au Av) i j -
        (1 - α) * bivarCoeff (detBivar (B + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) Au Av) i j := by
    have hcomm : B + ε • (1 : Matrix (Fin d) (Fin d) ℝ) + E = (B + E) + ε • 1 := by abel
    simp only [P_eps, hcomm, bivarCoeff, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  have hcont (i j : ℕ) : Continuous (fun ε : ℝ => bivarCoeff (P_eps ε) i j) := by
    simp_rw [hcoeff_eps]
    exact (continuous_bivarCoeff_detBivar (B + E) Au Av i j).sub
      (continuous_const.mul (continuous_bivarCoeff_detBivar B Au Av i j))
  have hL : Filter.Tendsto (fun ε => bivarCoeff (P_eps ε) 0 0 * bivarCoeff (P_eps ε) 1 1)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (bivarCoeff (P_eps 0) 0 0 * bivarCoeff (P_eps 0) 1 1)) :=
    ((hcont 0 0).mul (hcont 1 1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hR : Filter.Tendsto (fun ε => bivarCoeff (P_eps ε) 1 0 * bivarCoeff (P_eps ε) 0 1)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (bivarCoeff (P_eps 0) 1 0 * bivarCoeff (P_eps 0) 0 1)) :=
    ((hcont 1 0).mul (hcont 0 1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      bivarCoeff (P_eps ε) 0 0 * bivarCoeff (P_eps ε) 1 1 ≤
        bivarCoeff (P_eps ε) 1 0 * bivarCoeff (P_eps ε) 0 1 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hBε : IsSymPD (B + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) := isSymPD_add_smul_one hB hε
    have hAε : IsSymPD (B + ε • (1 : Matrix (Fin d) (Fin d) ℝ) + E) := isSymPD_add_isSymPSD hBε hE
    have hBunit : IsUnit (B + ε • (1 : Matrix (Fin d) (Fin d) ℝ)).det :=
      isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hBε)
    have hAunit : IsUnit (B + ε • (1 : Matrix (Fin d) (Fin d) ℝ) + E).det :=
      isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hAε)
    have hBeq := detBivar_coeffs_of_isUnit (B + ε • 1) Au Av hBunit
    have hAeq := detBivar_coeffs_of_isUnit (B + ε • 1 + E) Au Av hAunit
    have hsub (i j : ℕ) : bivarCoeff (P_eps ε) i j =
        bivarCoeff (detBivar (B + ε • 1 + E) Au Av) i j -
        (1 - α) * bivarCoeff (detBivar (B + ε • 1) Au Av) i j := by
      simp only [P_eps, bivarCoeff, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rw [hsub 0 0, hsub 1 1, hsub 1 0, hsub 0 1,
        hAeq.1, hAeq.2.1, hAeq.2.2.1, hAeq.2.2.2,
        hBeq.1, hBeq.2.1, hBeq.2.2.1, hBeq.2.2.2]
    have hrr2 := det_all_deg_matrix_rr2 hBε hE hα (X u) (X v)
    dsimp only at hrr2
    have hmul : ∀ x y z : ℝ, x * (y * z) = x * y * z := fun x y z => (mul_assoc x y z).symm
    rw [hmul (1 - α), hmul (1 - α), hmul (1 - α)]
    exact hrr2
  have hlim := le_of_tendsto_of_tendsto hL hR hev
  have hP0 : P_eps 0 = P_α := by
    dsimp only [P_eps, P_α]
    simp only [zero_smul, add_zero]
  rw [hP0] at hlim
  exact hlim

end IntervalUrns.DetAllDegJacobiDefect
