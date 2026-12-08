import Mathlib.LinearAlgebra.Matrix.SchurComplement
import research.IntervalUrns.DetAllDegApplications

/-!
# Simultaneous Two Non-Pólya–Schur Lower Cutoffs in All Degrees (`d ≥ 3`)

This module breaks through the **simultaneous two-cutoff non-Pólya–Schur barrier** for
4-block PSD determinantal polynomials `P(x, y, z₁, z₂) = det(x A_u + y A_v + z₁ E₁ + z₂ E₂)`
in **every degree `d ≥ 3`**, proving that conditioning on **both** `B₁ ≥ 1` and `B₂ ≥ 1`
simultaneously (or general lower-cutoff weights `w₁ = (α₁, 1, …, 1)` and `w₂ = (α₂, 1, …, 1)`
with `α₁, α₂ ∈ [0, 1]`) preserves `RR₂` (and exact pairwise negative correlation for linear
matroids, uniform spanning trees, and determinantal point processes)!

## Main algebraic engine (100% basis-free, zero `Matrix.Spectrum`)

1. **`det2_jacobi_defect_three`** (3-line ring identity over any commutative ring):
   For any scalars `a₁₁, a₁₀, a₀₁, c₁, c₂` and any `2 × 2` matrices `U₁₁, U₁₀, U₀₁`,
   `det(a₁₁ U₁₁ - c₂ a₁₀ U₁₀ - c₁ a₀₁ U₀₁) - (a₁₁ - c₂ a₁₀ - c₁ a₀₁)(a₁₁ det U₁₁ - c₂ a₁₀ det U₁₀ - c₁ a₀₁ det U₀₁)`
   `= c₂ a₁₀ (a₁₁ - c₁ a₀₁) det(U₁₀ - U₁₁) + c₁ a₀₁ (a₁₁ - c₂ a₁₀) det(U₀₁ - U₁₁)`
   `  + c₁ c₂ a₁₀ a₀₁ (det(U₁₀ - U₁₁) + det(U₀₁ - U₁₁) - det(U₁₀ - U₀₁))`.
2. **`det_sub_mixed_nonneg_of_psd`** (1-line SOS identity):
   For any two `2 × 2` symmetric PSD matrices `X, Y`,
   `X 0 0 * Y 0 0 * (det X + det Y - det (X - Y)) = (X 0 0)² det Y + (Y 0 0)² det X + (X 0 0 * Y 0 1 - X 0 1 * Y 0 0)² ≥ 0`,
   hence `0 ≤ det X + det Y - det (X - Y)`.
3. **`det_le_det_add_rank1`** & **`det_le_det_add_psd`** (Weinstein–Aronszajn `det_one_add_mul_comm`):
   For any symmetric PD `B ≻ 0` and any PSD sum `E = ∑ k ∈ s, rank1Mat (v k)`, `B.det ≤ (B + E).det`.
4. **`det_all_deg_two_cutoffs_sos_id`** & **`det_all_deg_two_cutoffs_sos`**:
   Exact 4-term Sum-of-Squares certificate for two simultaneous lower cutoffs `α₁, α₂ ∈ [0, 1]`
   in every degree `d`.
5. **`det_all_deg_two_cutoffs_rr2`** (**Main Theorem**):
   For every degree `d ≥ 3`, every four `d × d` PSD matrices `Au = Xuᵀ Xu`, `Av = Xvᵀ Xv`,
   `E₁ = X₁ᵀ X₁`, `E₂ = X₂ᵀ X₂`, and every `α₁, α₂ ∈ [0, 1]`, the 4-term inclusion-exclusion
   bivariate polynomial
   `P_{α₁, α₂}(x, y) := det(x Au + y Av + E₁ + E₂) - (1 - α₂) det(x Au + y Av + E₁)`
   `                   - (1 - α₁) det(x Au + y Av + E₂) + (1 - α₁)(1 - α₂) det(x Au + y Av)`
   satisfies `[x⁰ y⁰] P * [x¹ y¹] P ≤ [x¹ y⁰] P * [x⁰ y¹] P`!
6. **`dpp_two_cutoffs_neg_corr`**:
   Exact pairwise negative correlation `ℙ(e, f | |T ∩ R₁| ≥ 1 ∧ |T ∩ R₂| ≥ 1) ≤ ℙ(e | ·) ℙ(f | ·)`
   for every linear matroid / spanning tree / DPP of rank `d ≥ 3` partitioned as `{e, f} ⊔ R₁ ⊔ R₂`.
-/

namespace IntervalUrns.DetAllDegTwoCutoffs

open scoped Matrix BigOperators
open IntervalUrns.DetAllDegJacobiDefect
open IntervalUrns.DetAllDegApplications

/-! ## Part 1: Three-Term Jacobi-Defect Identity & `2 × 2` Mixed-Determinant Positivity -/

/-- **Universal 3-Term `2 × 2` Jacobi-Defect Identity**:
Over any commutative ring, the 3-term Jacobi defect decomposes into three explicit terms
whose coefficients and determinants are all nonnegative in the PSD Loewner setting! -/
theorem det2_jacobi_defect_three {R : Type*} [CommRing R]
    (a11 a10 a01 c1 c2 : R) (U11 U10 U01 : Matrix (Fin 2) (Fin 2) R) :
    (a11 • U11 - (c2 * a10) • U10 - (c1 * a01) • U01).det -
      (a11 - c2 * a10 - c1 * a01) *
        (a11 * U11.det - c2 * a10 * U10.det - c1 * a01 * U01.det) =
    c2 * a10 * (a11 - c1 * a01) * (U10 - U11).det +
    c1 * a01 * (a11 - c2 * a10) * (U01 - U11).det +
    c1 * c2 * a10 * a01 * ((U10 - U11).det + (U01 - U11).det - (U10 - U01).det) := by
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Positivity of `det X + det Y - det (X - Y) = tr(adj(X) Y)` for `2 × 2` symmetric PSD matrices**:
Proved via the exact SOS identity
`X₀₀ Y₀₀ (det X + det Y - det (X - Y)) = X₀₀² det Y + Y₀₀² det X + (X₀₀ Y₀₁ - X₀₁ Y₀₀)² ≥ 0`! -/
theorem det_sub_mixed_nonneg_of_psd {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℝ}
    (hP : IsSymPSD P) (hQ : IsSymPSD Q) (x y : Fin d → ℝ) :
    0 ≤ (gram2 P x y).det + (gram2 Q x y).det - (gram2 (P - Q) x y).det := by
  let X := gram2 P x y
  let Y := gram2 Q x y
  have hXY : gram2 (P - Q) x y = X - Y := gram2_sub P Q x y
  rw [hXY]
  have hPsym : x ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ (P *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.1, dotProduct_comm]
  have hQsym : x ⬝ᵥ (Q *ᵥ y) = y ⬝ᵥ (Q *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ.1, dotProduct_comm]
  have hXdet : 0 ≤ X.det := det_gram2_nonneg_of_psd hP x y
  have hYdet : 0 ≤ Y.det := det_gram2_nonneg_of_psd hQ x y
  have hX00 : 0 ≤ x ⬝ᵥ (P *ᵥ x) := hP.2 x
  have hX11 : 0 ≤ y ⬝ᵥ (P *ᵥ y) := hP.2 y
  have hY00 : 0 ≤ x ⬝ᵥ (Q *ᵥ x) := hQ.2 x
  have hY11 : 0 ≤ y ⬝ᵥ (Q *ᵥ y) := hQ.2 y
  have hexp : X.det + Y.det - (X - Y).det =
      (x ⬝ᵥ (P *ᵥ x)) * (y ⬝ᵥ (Q *ᵥ y)) + (y ⬝ᵥ (P *ᵥ y)) * (x ⬝ᵥ (Q *ᵥ x)) -
        2 * (x ⬝ᵥ (P *ᵥ y)) * (x ⬝ᵥ (Q *ᵥ y)) := by
    rw [← hXY]; dsimp only [X, Y]
    rw [gram2_det, gram2_det, gram2_det]
    simp only [Matrix.sub_mulVec, dotProduct_sub, ← hPsym, ← hQsym]
    ring
  rw [hexp]
  have hXdet' : 0 ≤ (x ⬝ᵥ (P *ᵥ x)) * (y ⬝ᵥ (P *ᵥ y)) - (x ⬝ᵥ (P *ᵥ y)) ^ 2 := by
    dsimp only [X] at hXdet; rw [gram2_det, ← hPsym] at hXdet; linarith
  have hYdet' : 0 ≤ (x ⬝ᵥ (Q *ᵥ x)) * (y ⬝ᵥ (Q *ᵥ y)) - (x ⬝ᵥ (Q *ᵥ y)) ^ 2 := by
    dsimp only [Y] at hYdet; rw [gram2_det, ← hQsym] at hYdet; linarith
  by_cases h0 : x ⬝ᵥ (P *ᵥ x) = 0
  · have hPxy : x ⬝ᵥ (P *ᵥ y) = 0 := by nlinarith
    rw [h0, hPxy]; nlinarith
  · by_cases h1 : x ⬝ᵥ (Q *ᵥ x) = 0
    · have hQxy : x ⬝ᵥ (Q *ᵥ y) = 0 := by nlinarith
      rw [h1, hQxy]; nlinarith
    · have h0pos : 0 < x ⬝ᵥ (P *ᵥ x) := lt_of_le_of_ne hX00 (Ne.symm h0)
      have h1pos : 0 < x ⬝ᵥ (Q *ᵥ x) := lt_of_le_of_ne hY00 (Ne.symm h1)
      have hprod_pos : 0 < (x ⬝ᵥ (P *ᵥ x)) * (x ⬝ᵥ (Q *ᵥ x)) := mul_pos h0pos h1pos
      have hsos :
          (x ⬝ᵥ (P *ᵥ x)) * (x ⬝ᵥ (Q *ᵥ x)) *
            ((x ⬝ᵥ (P *ᵥ x)) * (y ⬝ᵥ (Q *ᵥ y)) + (y ⬝ᵥ (P *ᵥ y)) * (x ⬝ᵥ (Q *ᵥ x)) -
              2 * (x ⬝ᵥ (P *ᵥ y)) * (x ⬝ᵥ (Q *ᵥ y))) =
          (x ⬝ᵥ (P *ᵥ x)) ^ 2 * ((x ⬝ᵥ (Q *ᵥ x)) * (y ⬝ᵥ (Q *ᵥ y)) - (x ⬝ᵥ (Q *ᵥ y)) ^ 2) +
          (x ⬝ᵥ (Q *ᵥ x)) ^ 2 * ((x ⬝ᵥ (P *ᵥ x)) * (y ⬝ᵥ (P *ᵥ y)) - (x ⬝ᵥ (P *ᵥ y)) ^ 2) +
          ((x ⬝ᵥ (P *ᵥ x)) * (x ⬝ᵥ (Q *ᵥ y)) - (x ⬝ᵥ (P *ᵥ y)) * (x ⬝ᵥ (Q *ᵥ x))) ^ 2 := by
        ring
      have hrhs_nn : 0 ≤
          (x ⬝ᵥ (P *ᵥ x)) ^ 2 * ((x ⬝ᵥ (Q *ᵥ x)) * (y ⬝ᵥ (Q *ᵥ y)) - (x ⬝ᵥ (Q *ᵥ y)) ^ 2) +
          (x ⬝ᵥ (Q *ᵥ x)) ^ 2 * ((x ⬝ᵥ (P *ᵥ x)) * (y ⬝ᵥ (P *ᵥ y)) - (x ⬝ᵥ (P *ᵥ y)) ^ 2) +
          ((x ⬝ᵥ (P *ᵥ x)) * (x ⬝ᵥ (Q *ᵥ y)) - (x ⬝ᵥ (P *ᵥ y)) * (x ⬝ᵥ (Q *ᵥ x))) ^ 2 := by
        positivity
      nlinarith

/-! ## Part 2: Basis-Free Loewner Monotonicity of `det` via Weinstein–Aronszajn -/

/-- **Matrix Determinant Lemma (`det(M + u uᵀ) = det(M) * (1 + uᵀ M⁻¹ u)`)** via
`Matrix.det_one_add_mul_comm` (zero eigenvalues/spectral theorem needed!). -/
theorem det_add_rank1 {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M.det) (u : Fin d → ℝ) :
    (M + rank1Mat u).det = M.det * (1 + u ⬝ᵥ (M⁻¹ *ᵥ u)) := by
  let col : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun i _ => (M⁻¹ *ᵥ u) i
  let row : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ j => u j
  have hfac : M + rank1Mat u = M * (1 + col * row) := by
    rw [mul_add, Matrix.mul_one]
    congr 1
    ext i j
    simp only [rank1Mat, col, row, Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    have hMcol : ∑ k : Fin d, M i k * (M⁻¹ *ᵥ u) k = u i := by
      have := congrFun (show M *ᵥ (M⁻¹ *ᵥ u) = u by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]) i
      simpa [Matrix.mulVec, dotProduct] using this
    calc u i * u j = (∑ k : Fin d, M i k * (M⁻¹ *ᵥ u) k) * u j := by rw [hMcol]
      _ = ∑ k : Fin d, M i k * ((M⁻¹ *ᵥ u) k * u j) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [hfac, Matrix.det_mul, Matrix.det_one_add_mul_comm]
  congr 1
  rw [Matrix.det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, col, row, Matrix.of_apply,
    dotProduct]

/-- **Loewner monotonicity of `det` for a rank-1 PSD update (`B ≻ 0 ⟹ det B ≤ det (B + u uᵀ)`)**. -/
lemma det_le_det_add_rank1 {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsSymPD B) (u : Fin d → ℝ) :
    B.det ≤ (B + rank1Mat u).det := by
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hB)
  rw [det_add_rank1 hunit u]
  have hBpos : 0 < B.det := isSymPD_det_pos hB
  have hquad : 0 ≤ u ⬝ᵥ (B⁻¹ *ᵥ u) := (isSymPD_inv_psd hB).2 u
  nlinarith

/-- **Loewner monotonicity of `det` for any finite sum of rank-1 PSD updates**. -/
theorem det_le_det_add_sum_rank1 {d : ℕ} {ι : Type*} (s : Finset ι) (v : ι → (Fin d → ℝ))
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsSymPD B) :
    B.det ≤ (B + ∑ i ∈ s, rank1Mat (v i)).det := by
  classical
  induction s using Finset.induction generalizing B with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← add_assoc]
    have hBa : IsSymPD (B + rank1Mat (v a)) := isSymPD_add_isSymPSD hB (isSymPSD_rank1Mat (v a))
    exact le_trans (det_le_det_add_rank1 hB (v a)) (ih hBa)

/-- **Loewner monotonicity of `det` for `E = Xᵀ * X` (`B ≻ 0 ⟹ det B ≤ det (B + Xᵀ * X)`)**. -/
theorem det_le_det_add_transpose_mul_self {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : IsSymPD B) (X : Matrix (Fin d) (Fin d) ℝ) :
    B.det ≤ (B + X.transpose * X).det := by
  have hsum : X.transpose * X = ∑ p : Fin d, rank1Mat (X p) := by
    ext i j; simp [Matrix.mul_apply, Matrix.transpose_apply, rank1Mat, Matrix.sum_apply]
  rw [hsum]
  exact det_le_det_add_sum_rank1 Finset.univ (fun p => X p) hB

/-! ## Part 3: Exact 4-Term SOS Certificate for Simultaneous Two Lower Cutoffs -/

/-- **EXACT 4-TERM SOS IDENTITY FOR TWO SIMULTANEOUS NON-PÓLYA–SCHUR LOWER CUTOFFS**:
For ANY `d`, ANY symmetric PD `E₁, E₂ ≻ 0` (`A = E₁ + E₂`), ANY `α₁, α₂ ∈ ℝ`
(`c₁ = 1 - α₁`, `c₂ = 1 - α₂`), and ANY `x, y ∈ ℝ^d`,
letting `W := A.det • A⁻¹ - (c₂ * E₁.det) • E₁⁻¹ - (c₁ * E₂.det) • E₂⁻¹`:
`(xᵀ W x)(yᵀ W y) - (det A - c₂ det E₁ - c₁ det E₂) * (det A * det G(A⁻¹) - c₂ det E₁ * det G(E₁⁻¹) - c₁ det E₂ * det G(E₂⁻¹))`
`= (xᵀ W y)² + c₂ det E₁ (det A - c₁ det E₂) det G(E₁⁻¹ - A⁻¹)`
`  + c₁ det E₂ (det A - c₂ det E₁) det G(E₂⁻¹ - A⁻¹)`
`  + c₁ c₂ det E₁ det E₂ (det G(E₁⁻¹ - A⁻¹) + det G(E₂⁻¹ - A⁻¹) - det G(E₁⁻¹ - E₂⁻¹))`. -/
theorem det_all_deg_two_cutoffs_sos_id {d : ℕ} {E1 E2 : Matrix (Fin d) (Fin d) ℝ}
    (hE1 : IsSymPD E1) (hE2 : IsSymPD E2) (α1 α2 : ℝ) (x y : Fin d → ℝ) :
    let A := E1 + E2
    let c1 := 1 - α1
    let c2 := 1 - α2
    let W := A.det • A⁻¹ - (c2 * E1.det) • E1⁻¹ - (c1 * E2.det) • E2⁻¹
    (x ⬝ᵥ (W *ᵥ x)) * (y ⬝ᵥ (W *ᵥ y)) -
      (A.det - c2 * E1.det - c1 * E2.det) *
        (A.det * (gram2 A⁻¹ x y).det - c2 * E1.det * (gram2 E1⁻¹ x y).det -
          c1 * E2.det * (gram2 E2⁻¹ x y).det) =
    (x ⬝ᵥ (W *ᵥ y)) ^ 2 +
    c2 * E1.det * (A.det - c1 * E2.det) * (gram2 (E1⁻¹ - A⁻¹) x y).det +
    c1 * E2.det * (A.det - c2 * E1.det) * (gram2 (E2⁻¹ - A⁻¹) x y).det +
    c1 * c2 * E1.det * E2.det *
      ((gram2 (E1⁻¹ - A⁻¹) x y).det + (gram2 (E2⁻¹ - A⁻¹) x y).det -
        (gram2 (E1⁻¹ - E2⁻¹) x y).det) := by
  intro A c1 c2 W
  have hE2_psd : IsSymPSD E2 := ⟨hE2.1, fun v => by
    by_cases hv : v = 0; · rw [hv, Matrix.mulVec_zero, dotProduct_zero]
    · exact le_of_lt (hE2.2 v hv)⟩
  have hA : IsSymPD A := isSymPD_add_isSymPSD hE1 hE2_psd
  have hWsym : W.transpose = W := by
    dsimp only [W]
    rw [Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
        Matrix.transpose_smul, (isSymPD_inv_psd hA).1, (isSymPD_inv_psd hE1).1,
        (isSymPD_inv_psd hE2).1]
  have hxy : x ⬝ᵥ (W *ᵥ y) = y ⬝ᵥ (W *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hWsym, dotProduct_comm]
  have hgramW : gram2 W x y =
      A.det • gram2 A⁻¹ x y - (c2 * E1.det) • gram2 E1⁻¹ x y - (c1 * E2.det) • gram2 E2⁻¹ x y := by
    dsimp only [W]; rw [gram2_sub, gram2_sub, gram2_smul, gram2_smul, gram2_smul]
  have hjac := det2_jacobi_defect_three A.det E1.det E2.det c1 c2
    (gram2 A⁻¹ x y) (gram2 E1⁻¹ x y) (gram2 E2⁻¹ x y)
  rw [← hgramW, ← gram2_sub E1⁻¹ A⁻¹ x y, ← gram2_sub E2⁻¹ A⁻¹ x y,
      ← gram2_sub E1⁻¹ E2⁻¹ x y] at hjac
  have hdetW : (gram2 W x y).det = (x ⬝ᵥ (W *ᵥ x)) * (y ⬝ᵥ (W *ᵥ y)) - (x ⬝ᵥ (W *ᵥ y)) ^ 2 := by
    rw [gram2_det, ← hxy]; ring
  linarith

/-- **EXACT 4-TERM SOS INEQUALITY FOR TWO SIMULTANEOUS LOWER CUTOFFS (`α₁, α₂ ∈ [0, 1]`)**! -/
theorem det_all_deg_two_cutoffs_sos {d : ℕ} {E1 E2 : Matrix (Fin d) (Fin d) ℝ}
    (hE1 : IsSymPD E1) (hE2 : IsSymPD E2)
    (hdet1 : E1.det ≤ (E1 + E2).det) (hdet2 : E2.det ≤ (E1 + E2).det)
    {α1 α2 : ℝ} (hα1_0 : 0 ≤ α1) (hα1_1 : α1 ≤ 1) (hα2_0 : 0 ≤ α2) (hα2_1 : α2 ≤ 1)
    (x y : Fin d → ℝ) :
    let A := E1 + E2
    let c1 := 1 - α1
    let c2 := 1 - α2
    let W := A.det • A⁻¹ - (c2 * E1.det) • E1⁻¹ - (c1 * E2.det) • E2⁻¹
    (A.det - c2 * E1.det - c1 * E2.det) *
        (A.det * (gram2 A⁻¹ x y).det - c2 * E1.det * (gram2 E1⁻¹ x y).det -
          c1 * E2.det * (gram2 E2⁻¹ x y).det) ≤
      (x ⬝ᵥ (W *ᵥ x)) * (y ⬝ᵥ (W *ᵥ y)) := by
  intro A c1 c2 W
  have hid := det_all_deg_two_cutoffs_sos_id hE1 hE2 α1 α2 x y
  dsimp only at hid
  have hE1_psd : IsSymPSD E1 := ⟨hE1.1, fun v => by
    by_cases hv : v = 0; · rw [hv, Matrix.mulVec_zero, dotProduct_zero]
    · exact le_of_lt (hE1.2 v hv)⟩
  have hE2_psd : IsSymPSD E2 := ⟨hE2.1, fun v => by
    by_cases hv : v = 0; · rw [hv, Matrix.mulVec_zero, dotProduct_zero]
    · exact le_of_lt (hE2.2 v hv)⟩
  have hE1pos : 0 < E1.det := isSymPD_det_pos hE1
  have hE2pos : 0 < E2.det := isSymPD_det_pos hE2
  have hc1_0 : 0 ≤ c1 := by dsimp only [c1]; linarith
  have hc1_1 : c1 ≤ 1 := by dsimp only [c1]; linarith
  have hc2_0 : 0 ≤ c2 := by dsimp only [c2]; linarith
  have hc2_1 : c2 ≤ 1 := by dsimp only [c2]; linarith
  have hA_sub_c1E2 : 0 ≤ A.det - c1 * E2.det := by nlinarith
  have hA_sub_c2E1 : 0 ≤ A.det - c2 * E1.det := by nlinarith
  have hP1 : IsSymPSD (E1⁻¹ - A⁻¹) := posDef_inv_sub_inv_psd hE1 hE2_psd
  have hP2 : IsSymPSD (E2⁻¹ - A⁻¹) := by
    have hcomm : E2 + E1 = A := add_comm E2 E1
    rw [← hcomm]; exact posDef_inv_sub_inv_psd hE2 hE1_psd
  have hg1 : 0 ≤ (gram2 (E1⁻¹ - A⁻¹) x y).det := det_gram2_nonneg_of_psd hP1 x y
  have hg2 : 0 ≤ (gram2 (E2⁻¹ - A⁻¹) x y).det := det_gram2_nonneg_of_psd hP2 x y
  have hsub_eq : (E1⁻¹ - A⁻¹) - (E2⁻¹ - A⁻¹) = E1⁻¹ - E2⁻¹ := by abel
  have hmix : 0 ≤ (gram2 (E1⁻¹ - A⁻¹) x y).det + (gram2 (E2⁻¹ - A⁻¹) x y).det -
      (gram2 (E1⁻¹ - E2⁻¹) x y).det := by
    rw [← hsub_eq]; exact det_sub_mixed_nonneg_of_psd hP1 hP2 x y
  have ht1 : 0 ≤ (x ⬝ᵥ (W *ᵥ y)) ^ 2 := sq_nonneg _
  have ht2 : 0 ≤ c2 * E1.det * (A.det - c1 * E2.det) * (gram2 (E1⁻¹ - A⁻¹) x y).det := by positivity
  have ht3 : 0 ≤ c1 * E2.det * (A.det - c2 * E1.det) * (gram2 (E2⁻¹ - A⁻¹) x y).det := by positivity
  have ht4 : 0 ≤ c1 * c2 * E1.det * E2.det *
      ((gram2 (E1⁻¹ - A⁻¹) x y).det + (gram2 (E2⁻¹ - A⁻¹) x y).det -
        (gram2 (E1⁻¹ - E2⁻¹) x y).det) := by positivity
  linarith

/-! ## Part 4: Full All-Degree (`d ≥ 3`) Simultaneous Two-Cutoff `RR₂` & DPP/Spanning-Tree Corollary -/

/-- Helper: `detBivar 0 Au Av` has zero `(k, l)` coefficient whenever `k + l < d`! -/
lemma bivarCoeff_detBivar_zero_eq_zero {d : ℕ} (Au Av : Matrix (Fin d) (Fin d) ℝ)
    {k l : ℕ} (hkl : k + l < d) :
    bivarCoeff (detBivar 0 Au Av) k l = 0 := by
  classical
  have hdet : detBivar 0 Au Av = ∑ σ : Equiv.Perm (Fin d),
      ((Equiv.Perm.sign σ : ℤ) : Polynomial (Polynomial ℝ)) *
      ∏ i : Fin d, (Polynomial.X * Polynomial.C (Polynomial.C (Au (σ i) i)) +
        Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (Av (σ i) i))) := by
    simp only [detBivar, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => by simp
  rw [hdet]
  have hsum : bivarCoeff (∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : Polynomial (Polynomial ℝ)) *
        ∏ i : Fin d, (Polynomial.X * Polynomial.C (Polynomial.C (Au (σ i) i)) +
          Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (Av (σ i) i)))) k l =
      ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        bivarCoeff (∏ i : Fin d, (Polynomial.X * Polynomial.C (Polynomial.C (Au (σ i) i)) +
          Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (Av (σ i) i)))) k l := by
    have hbivar_sum : ∀ (s : Finset (Equiv.Perm (Fin d)))
        (f : Equiv.Perm (Fin d) → Polynomial (Polynomial ℝ)),
        bivarCoeff (∑ σ ∈ s, f σ) k l = ∑ σ ∈ s, bivarCoeff (f σ) k l := by
      intro s f
      induction s using Finset.induction with
      | empty => simp [bivarCoeff]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        simp [bivarCoeff]
    rw [hbivar_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only [bivarCoeff]
    have hcast : ((Equiv.Perm.sign σ : ℤ) : Polynomial (Polynomial ℝ)) =
        Polynomial.C (Polynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ)) := by
      cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
      | inl h => simp [h]
      | inr h => simp [h]
    rw [hcast, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  rw [hsum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  -- Every factor in `∏ i : Fin d, (X * a_i + Y * b_i)` has total degree ≥ 1, so `bivarCoeff _ k l = 0` for `k + l < d`!
  have hprod0 : ∀ (s : Finset (Fin d)) (p q : Fin d → ℝ) {k' l' : ℕ}, k' + l' < s.card →
      bivarCoeff (∏ i ∈ s, (Polynomial.X * Polynomial.C (Polynomial.C (p i)) +
        Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (q i)))) k' l' = 0 := by
    intro s p q
    induction s using Finset.induction with
    | empty => intro k' l' h; simp at h
    | insert a s ha ih =>
      intro k' l' hlt
      rw [Finset.prod_insert ha]
      rw [Finset.card_insert_of_notMem ha] at hlt
      set Q := ∏ i ∈ s, (Polynomial.X * Polynomial.C (Polynomial.C (p i)) +
        Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (q i)))
      rw [add_mul, mul_assoc, mul_assoc]
      simp only [bivarCoeff, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      have h1 : ((Polynomial.X * (Polynomial.C (Polynomial.C (p a)) * Q)).coeff k').coeff l' = 0 := by
        cases k' with
        | zero => simp
        | succ k'' =>
          rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
          have := ih (k' := k'') (l' := l') (by omega)
          dsimp only [bivarCoeff] at this; rw [this, mul_zero]
      have h2 : (Polynomial.X * (Polynomial.C (q a) * Q.coeff k')).coeff l' = 0 := by
        cases l' with
        | zero => simp
        | succ l'' =>
          rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
          have := ih (k' := k') (l' := l'') (by omega)
          dsimp only [bivarCoeff] at this; rw [this, mul_zero]
      rw [h1, h2, add_zero]
  rw [hprod0 Finset.univ _ _ (by simpa using hkl), mul_zero]

/-- **MAIN THEOREM — All-Degree (`d ≥ 3`) Simultaneous Two Non-Pólya–Schur Lower-Cutoff `RR₂`**:
For EVERY degree `d ≥ 3`, EVERY four `d × d` PSD matrices `Au = Xuᵀ Xu`, `Av = Xvᵀ Xv`,
`E₁ = X₁ᵀ X₁`, `E₂ = X₂ᵀ X₂`, and EVERY `α₁, α₂ ∈ [0, 1]`, the 4-term inclusion-exclusion
bivariate polynomial
`P_{α₁, α₂}(x, y) := det(x Au + y Av + E₁ + E₂) - (1 - α₂) det(x Au + y Av + E₁)`
`                   - (1 - α₁) det(x Au + y Av + E₂) + (1 - α₁)(1 - α₂) det(x Au + y Av)`
satisfies `[x⁰ y⁰] P_{α₁, α₂} * [x¹ y¹] P_{α₁, α₂} ≤ [x¹ y⁰] P_{α₁, α₂} * [x⁰ y¹] P_{α₁, α₂}`! -/
theorem det_all_deg_two_cutoffs_rr2 {d : ℕ} (hd : 3 ≤ d)
    (Xu Xv X1 X2 : Matrix (Fin d) (Fin d) ℝ)
    {α1 α2 : ℝ} (hα1_0 : 0 ≤ α1) (hα1_1 : α1 ≤ 1) (hα2_0 : 0 ≤ α2) (hα2_1 : α2 ≤ 1) :
    let Au := Xu.transpose * Xu
    let Av := Xv.transpose * Xv
    let E1 := X1.transpose * X1
    let E2 := X2.transpose * X2
    let c1 := 1 - α1
    let c2 := 1 - α2
    let P := detBivar (E1 + E2) Au Av -
      Polynomial.C (Polynomial.C c2) * detBivar E1 Au Av -
      Polynomial.C (Polynomial.C c1) * detBivar E2 Au Av +
      Polynomial.C (Polynomial.C (c1 * c2)) * detBivar 0 Au Av
    bivarCoeff P 0 0 * bivarCoeff P 1 1 ≤ bivarCoeff P 1 0 * bivarCoeff P 0 1 := by
  intro Au Av E1 E2 c1 c2 P
  have hE1 : IsSymPSD E1 := isSymPSD_transpose_mul_self X1
  have hE2 : IsSymPSD E2 := isSymPSD_transpose_mul_self X2
  -- First note that for `(i, j) ∈ {(0,0), (1,0), (0,1), (1,1)}`, `bivarCoeff (detBivar 0 Au Av) i j = 0` since `d ≥ 3`!
  have hPcoeff (i j : ℕ) (hij : i + j < d) :
      bivarCoeff P i j =
      bivarCoeff (detBivar (E1 + E2) Au Av) i j -
        c2 * bivarCoeff (detBivar E1 Au Av) i j -
        c1 * bivarCoeff (detBivar E2 Au Av) i j := by
    simp only [P, bivarCoeff, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have h0 := bivarCoeff_detBivar_zero_eq_zero Au Av hij
    dsimp only [bivarCoeff] at h0
    rw [h0, mul_zero, add_zero]
  -- Perturb `E1_ε := E1 + ε • 1 ≻ 0` and `E2_ε := E2 + ε • 1 ≻ 0` (`ε > 0`), apply `det_all_deg_two_cutoffs_sos`, and take `ε → 0⁺`!
  let P_eps (ε : ℝ) (i j : ℕ) : ℝ :=
    bivarCoeff (detBivar ((E1 + E2) + (2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ)) Au Av) i j -
      c2 * bivarCoeff (detBivar (E1 + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) Au Av) i j -
      c1 * bivarCoeff (detBivar (E2 + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) Au Av) i j
  have hcont (i j : ℕ) : Continuous (fun ε : ℝ => P_eps ε i j) := by
    have h1 : Continuous (fun ε : ℝ => bivarCoeff (detBivar ((E1 + E2) + (2 * ε) • 1) Au Av) i j) :=
      (continuous_bivarCoeff_detBivar (E1 + E2) Au Av i j).comp (continuous_const.mul continuous_id)
    exact (h1.sub (continuous_const.mul (continuous_bivarCoeff_detBivar E1 Au Av i j))).sub
      (continuous_const.mul (continuous_bivarCoeff_detBivar E2 Au Av i j))
  have hL : Filter.Tendsto (fun ε => P_eps ε 0 0 * P_eps ε 1 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (P_eps 0 0 0 * P_eps 0 1 1)) :=
    ((hcont 0 0).mul (hcont 1 1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hR : Filter.Tendsto (fun ε => P_eps ε 1 0 * P_eps ε 0 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (P_eps 0 1 0 * P_eps 0 0 1)) :=
    ((hcont 1 0).mul (hcont 0 1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), P_eps ε 0 0 * P_eps ε 1 1 ≤ P_eps ε 1 0 * P_eps ε 0 1 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    let E1ε := E1 + ε • (1 : Matrix (Fin d) (Fin d) ℝ)
    let E2ε := E2 + ε • (1 : Matrix (Fin d) (Fin d) ℝ)
    have hA_eq : (E1 + E2) + (2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ) = E1ε + E2ε := by
      dsimp only [E1ε, E2ε]
      ext i j; simp [Matrix.add_apply, Matrix.smul_apply]; ring
    have hE1ε : IsSymPD E1ε := isSymPD_add_smul_one hE1 hε
    have hE2ε : IsSymPD E2ε := isSymPD_add_smul_one hE2 hε
    have hE2ε_psd : IsSymPSD E2ε := ⟨hE2ε.1, fun v => by
      by_cases hv : v = 0; · rw [hv, Matrix.mulVec_zero, dotProduct_zero]
      · exact le_of_lt (hE2ε.2 v hv)⟩
    have hAε : IsSymPD (E1ε + E2ε) := isSymPD_add_isSymPSD hE1ε hE2ε_psd
    have hdet1 : E1ε.det ≤ (E1ε + E2ε).det := by
      have h1 : E1ε.det ≤ (E1ε + E2).det := det_le_det_add_transpose_mul_self hE1ε X2
      have hE1E2 : IsSymPD (E1ε + E2) := isSymPD_add_isSymPSD hE1ε hE2
      have h2 : (E1ε + E2).det ≤ (E1ε + E2 + ε • (1 : Matrix (Fin d) (Fin d) ℝ)).det := by
        have hsum1 : ε • (1 : Matrix (Fin d) (Fin d) ℝ) = ∑ p : Fin d, rank1Mat (Pi.single p (Real.sqrt ε)) := by
          ext i j
          simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.sum_apply,
            rank1Mat, Matrix.of_apply, Pi.single_apply]
          by_cases hij : i = j
          · subst hij
            rw [Finset.sum_eq_single i]
            · simp [Real.mul_self_sqrt (le_of_lt hε)]
            · intro p _ hp; simp [hp.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hij, ↓reduceIte, mul_zero]
            symm; refine Finset.sum_eq_zero fun p _ => ?_
            by_cases hp : p = i
            · subst hp; simp [Ne.symm hij]
            · simp [Ne.symm hp]
        rw [hsum1]; exact det_le_det_add_sum_rank1 Finset.univ _ hE1E2
      have hassoc : E1ε + E2 + ε • (1 : Matrix (Fin d) (Fin d) ℝ) = E1ε + E2ε := by
        dsimp only [E2ε]; abel
      rw [hassoc] at h2
      exact le_trans h1 h2
    have hdet2 : E2ε.det ≤ (E1ε + E2ε).det := by
      have h1 : E2ε.det ≤ (E2ε + E1).det := det_le_det_add_transpose_mul_self hE2ε X1
      have hE2E1 : IsSymPD (E2ε + E1) := isSymPD_add_isSymPSD hE2ε hE1
      have h2 : (E2ε + E1).det ≤ (E2ε + E1 + ε • (1 : Matrix (Fin d) (Fin d) ℝ)).det := by
        have hsum1 : ε • (1 : Matrix (Fin d) (Fin d) ℝ) = ∑ p : Fin d, rank1Mat (Pi.single p (Real.sqrt ε)) := by
          ext i j
          simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.sum_apply,
            rank1Mat, Matrix.of_apply, Pi.single_apply]
          by_cases hij : i = j
          · subst hij
            rw [Finset.sum_eq_single i]
            · simp [Real.mul_self_sqrt (le_of_lt hε)]
            · intro p _ hp; simp [hp.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hij, ↓reduceIte, mul_zero]
            symm; refine Finset.sum_eq_zero fun p _ => ?_
            by_cases hp : p = i
            · subst hp; simp [Ne.symm hij]
            · simp [Ne.symm hp]
        rw [hsum1]; exact det_le_det_add_sum_rank1 Finset.univ _ hE2E1
      have hassoc : E2ε + E1 + ε • (1 : Matrix (Fin d) (Fin d) ℝ) = E1ε + E2ε := by
        dsimp only [E1ε]; abel
      rw [hassoc] at h2
      exact le_trans h1 h2
    have hAeq := detBivar_coeffs_of_isUnit (E1ε + E2ε) Au Av (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hAε))
    have h1eq := detBivar_coeffs_of_isUnit E1ε Au Av (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hE1ε))
    have h2eq := detBivar_coeffs_of_isUnit E2ε Au Av (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hE2ε))
    dsimp only [P_eps]
    rw [hA_eq, hAeq.1, hAeq.2.1, hAeq.2.2.1, hAeq.2.2.2,
        h1eq.1, h1eq.2.1, h1eq.2.2.1, h1eq.2.2.2,
        h2eq.1, h2eq.2.1, h2eq.2.2.1, h2eq.2.2.2]
    let W := (E1ε + E2ε).det • (E1ε + E2ε)⁻¹ - (c2 * E1ε.det) • E1ε⁻¹ - (c1 * E2ε.det) • E2ε⁻¹
    have htr_u : (E1ε + E2ε).det * Matrix.trace ((E1ε + E2ε)⁻¹ * Au) -
        c2 * (E1ε.det * Matrix.trace (E1ε⁻¹ * Au)) - c1 * (E2ε.det * Matrix.trace (E2ε⁻¹ * Au)) =
        ∑ p : Fin d, Xu p ⬝ᵥ (W *ᵥ Xu p) := by
      rw [← trace_mul_transpose_mul_self W Xu]
      dsimp only [W, Au]
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
          Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    have htr_v : (E1ε + E2ε).det * Matrix.trace ((E1ε + E2ε)⁻¹ * Av) -
        c2 * (E1ε.det * Matrix.trace (E1ε⁻¹ * Av)) - c1 * (E2ε.det * Matrix.trace (E2ε⁻¹ * Av)) =
        ∑ q : Fin d, Xv q ⬝ᵥ (W *ᵥ Xv q) := by
      rw [← trace_mul_transpose_mul_self W Xv]
      dsimp only [W, Av]
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
          Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [htr_u, htr_v, trace2_gram2_eq (isSymPD_inv_psd hAε).1 Xu Xv,
        trace2_gram2_eq (isSymPD_inv_psd hE1ε).1 Xu Xv,
        trace2_gram2_eq (isSymPD_inv_psd hE2ε).1 Xu Xv]
    have hmul : ∀ x y z : ℝ, x * (y * z) = x * y * z := fun x y z => (mul_assoc x y z).symm
    rw [hmul c2, hmul c1]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    exact det_all_deg_two_cutoffs_sos hE1ε hE2ε hdet1 hdet2 hα1_0 hα1_1 hα2_0 hα2_1 (Xu p) (Xv q)
  have hlim := le_of_tendsto_of_tendsto hL hR hev
  rw [hPcoeff 0 0 (by omega), hPcoeff 1 1 (by omega), hPcoeff 1 0 (by omega), hPcoeff 0 1 (by omega)]
  simpa only [P_eps, mul_zero, zero_smul, add_zero] using hlim

/-- **Simultaneous Two-Cutset Negative Correlation for Linear Matroids, Spanning Trees & DPPs (`d ≥ 3`)**:
For any rank `d ≥ 3` linear matroid / spanning tree / DPP with `m` elements `v : Fin m → (Fin d → ℝ)`,
any two elements `e, f`, any two conditioning subsets `R₁, R₂` (with `E₁ = ∑ r ∈ R₁, v_r v_rᵀ`,
`E₂ = ∑ r ∈ R₂, v_r v_rᵀ`), and any `α₁, α₂ ∈ [0, 1]` (in particular `α₁ = α₂ = 0`, conditioning
simultaneously on `|T ∩ R₁| ≥ 1 ∧ |T ∩ R₂| ≥ 1`), the 4-term inclusion-exclusion bivariate law
satisfies both `RR₂` and exact pairwise negative correlation
`p₁₁ * (p₀₀ + p₁₀ + p₀₁ + p₁₁) ≤ (p₁₀ + p₁₁) * (p₀₁ + p₁₁)`! -/
theorem dpp_two_cutoffs_neg_corr {d m : ℕ} [NeZero d] (hd : 3 ≤ d)
    (v : Fin m → (Fin d → ℝ)) (e f : Fin m) (R1 R2 : Finset (Fin m))
    {α1 α2 : ℝ} (hα1_0 : 0 ≤ α1) (hα1_1 : α1 ≤ 1) (hα2_0 : 0 ≤ α2) (hα2_1 : α2 ≤ 1) :
    let Ae := rank1Mat (v e)
    let Af := rank1Mat (v f)
    let E1 := ∑ r ∈ R1, rank1Mat (v r)
    let E2 := ∑ r ∈ R2, rank1Mat (v r)
    let c1 := 1 - α1
    let c2 := 1 - α2
    let P := detBivar (E1 + E2) Ae Af -
      Polynomial.C (Polynomial.C c2) * detBivar E1 Ae Af -
      Polynomial.C (Polynomial.C c1) * detBivar E2 Ae Af +
      Polynomial.C (Polynomial.C (c1 * c2)) * detBivar 0 Ae Af
    let p00 := bivarCoeff P 0 0
    let p10 := bivarCoeff P 1 0
    let p01 := bivarCoeff P 0 1
    let p11 := bivarCoeff P 1 1
    p00 * p11 ≤ p10 * p01 ∧ p11 * (p00 + p10 + p01 + p11) ≤ (p10 + p11) * (p01 + p11) := by
  intro Ae Af E1 E2 c1 c2 P p00 p10 p01 p11
  have hE1 : IsSymPSD E1 := isSymPSD_sum R1 _ fun r _ => isSymPSD_rank1Mat (v r)
  have hE2 : IsSymPSD E2 := isSymPSD_sum R2 _ fun r _ => isSymPSD_rank1Mat (v r)
  have hPcoeff (i j : ℕ) (hij : i + j < d) :
      bivarCoeff P i j =
      bivarCoeff (detBivar (E1 + E2) Ae Af) i j -
        c2 * bivarCoeff (detBivar E1 Ae Af) i j -
        c1 * bivarCoeff (detBivar E2 Ae Af) i j := by
    simp only [P, bivarCoeff, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have h0 := bivarCoeff_detBivar_zero_eq_zero Ae Af hij
    dsimp only [bivarCoeff] at h0
    rw [h0, mul_zero, add_zero]
  let P_eps (ε : ℝ) (i j : ℕ) : ℝ :=
    bivarCoeff (detBivar ((E1 + E2) + (2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ)) Ae Af) i j -
      c2 * bivarCoeff (detBivar (E1 + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) Ae Af) i j -
      c1 * bivarCoeff (detBivar (E2 + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) Ae Af) i j
  have hcont (i j : ℕ) : Continuous (fun ε : ℝ => P_eps ε i j) := by
    have h1 : Continuous (fun ε : ℝ => bivarCoeff (detBivar ((E1 + E2) + (2 * ε) • 1) Ae Af) i j) :=
      (continuous_bivarCoeff_detBivar (E1 + E2) Ae Af i j).comp (continuous_const.mul continuous_id)
    exact (h1.sub (continuous_const.mul (continuous_bivarCoeff_detBivar E1 Ae Af i j))).sub
      (continuous_const.mul (continuous_bivarCoeff_detBivar E2 Ae Af i j))
  have hL : Filter.Tendsto (fun ε => P_eps ε 0 0 * P_eps ε 1 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (P_eps 0 0 0 * P_eps 0 1 1)) :=
    ((hcont 0 0).mul (hcont 1 1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hR : Filter.Tendsto (fun ε => P_eps ε 1 0 * P_eps ε 0 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (P_eps 0 1 0 * P_eps 0 0 1)) :=
    ((hcont 1 0).mul (hcont 0 1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), P_eps ε 0 0 * P_eps ε 1 1 ≤ P_eps ε 1 0 * P_eps ε 0 1 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    let E1ε := E1 + ε • (1 : Matrix (Fin d) (Fin d) ℝ)
    let E2ε := E2 + ε • (1 : Matrix (Fin d) (Fin d) ℝ)
    have hA_eq : (E1 + E2) + (2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ) = E1ε + E2ε := by
      dsimp only [E1ε, E2ε]; ext i j; simp [Matrix.add_apply, Matrix.smul_apply]; ring
    have hE1ε : IsSymPD E1ε := isSymPD_add_smul_one hE1 hε
    have hE2ε : IsSymPD E2ε := isSymPD_add_smul_one hE2 hε
    have hE2ε_psd : IsSymPSD E2ε := ⟨hE2ε.1, fun w => by
      by_cases hw : w = 0; · rw [hw, Matrix.mulVec_zero, dotProduct_zero]
      · exact le_of_lt (hE2ε.2 w hw)⟩
    have hAε : IsSymPD (E1ε + E2ε) := isSymPD_add_isSymPSD hE1ε hE2ε_psd
    have hsum1 : ε • (1 : Matrix (Fin d) (Fin d) ℝ) = ∑ p : Fin d, rank1Mat (Pi.single p (Real.sqrt ε)) := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.sum_apply,
        rank1Mat, Matrix.of_apply, Pi.single_apply]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i]
        · simp [Real.mul_self_sqrt (le_of_lt hε)]
        · intro p _ hp; simp [hp.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hij, ↓reduceIte, mul_zero]
        symm; refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hp : p = i
        · subst hp; simp [Ne.symm hij]
        · simp [Ne.symm hp]
    have hdet1 : E1ε.det ≤ (E1ε + E2ε).det := by
      have h1 : E1ε.det ≤ (E1ε + E2).det := det_le_det_add_sum_rank1 R2 v hE1ε
      have h2 : (E1ε + E2).det ≤ (E1ε + E2 + ε • (1 : Matrix (Fin d) (Fin d) ℝ)).det := by
        rw [hsum1]; exact det_le_det_add_sum_rank1 Finset.univ _ (isSymPD_add_isSymPSD hE1ε hE2)
      have hassoc : E1ε + E2 + ε • (1 : Matrix (Fin d) (Fin d) ℝ) = E1ε + E2ε := by dsimp only [E2ε]; abel
      rw [hassoc] at h2; exact le_trans h1 h2
    have hdet2 : E2ε.det ≤ (E1ε + E2ε).det := by
      have h1 : E2ε.det ≤ (E2ε + E1).det := det_le_det_add_sum_rank1 R1 v hE2ε
      have h2 : (E2ε + E1).det ≤ (E2ε + E1 + ε • (1 : Matrix (Fin d) (Fin d) ℝ)).det := by
        rw [hsum1]; exact det_le_det_add_sum_rank1 Finset.univ _ (isSymPD_add_isSymPSD hE2ε hE1)
      have hassoc : E2ε + E1 + ε • (1 : Matrix (Fin d) (Fin d) ℝ) = E1ε + E2ε := by dsimp only [E1ε]; abel
      rw [hassoc] at h2; exact le_trans h1 h2
    have hAeq := detBivar_coeffs_of_isUnit (E1ε + E2ε) Ae Af (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hAε))
    have h1eq := detBivar_coeffs_of_isUnit E1ε Ae Af (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hE1ε))
    have h2eq := detBivar_coeffs_of_isUnit E2ε Ae Af (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hE2ε))
    dsimp only [P_eps]
    rw [hA_eq, hAeq.1, hAeq.2.1, hAeq.2.2.1, hAeq.2.2.2,
        h1eq.1, h1eq.2.1, h1eq.2.2.1, h1eq.2.2.2,
        h2eq.1, h2eq.2.1, h2eq.2.2.1, h2eq.2.2.2]
    let Xu := rank1Factor (v e)
    let Xv := rank1Factor (v f)
    have hAu : Xu.transpose * Xu = Ae := rank1Factor_transpose_mul_self (v e)
    have hAv : Xv.transpose * Xv = Af := rank1Factor_transpose_mul_self (v f)
    let W := (E1ε + E2ε).det • (E1ε + E2ε)⁻¹ - (c2 * E1ε.det) • E1ε⁻¹ - (c1 * E2ε.det) • E2ε⁻¹
    have htr_u : (E1ε + E2ε).det * Matrix.trace ((E1ε + E2ε)⁻¹ * Ae) -
        c2 * (E1ε.det * Matrix.trace (E1ε⁻¹ * Ae)) - c1 * (E2ε.det * Matrix.trace (E2ε⁻¹ * Ae)) =
        ∑ p : Fin d, Xu p ⬝ᵥ (W *ᵥ Xu p) := by
      rw [← hAu, ← trace_mul_transpose_mul_self W Xu]
      dsimp only [W]
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
          Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    have htr_v : (E1ε + E2ε).det * Matrix.trace ((E1ε + E2ε)⁻¹ * Af) -
        c2 * (E1ε.det * Matrix.trace (E1ε⁻¹ * Af)) - c1 * (E2ε.det * Matrix.trace (E2ε⁻¹ * Af)) =
        ∑ q : Fin d, Xv q ⬝ᵥ (W *ᵥ Xv q) := by
      rw [← hAv, ← trace_mul_transpose_mul_self W Xv]
      dsimp only [W]
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
          Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [htr_u, htr_v, ← hAu, ← hAv, trace2_gram2_eq (isSymPD_inv_psd hAε).1 Xu Xv,
        trace2_gram2_eq (isSymPD_inv_psd hE1ε).1 Xu Xv,
        trace2_gram2_eq (isSymPD_inv_psd hE2ε).1 Xu Xv]
    have hmul : ∀ x y z : ℝ, x * (y * z) = x * y * z := fun x y z => (mul_assoc x y z).symm
    rw [hmul c2, hmul c1]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    exact det_all_deg_two_cutoffs_sos hE1ε hE2ε hdet1 hdet2 hα1_0 hα1_1 hα2_0 hα2_1 (Xu p) (Xv q)
  have hrr2 : p00 * p11 ≤ p10 * p01 := by
    have hlim := le_of_tendsto_of_tendsto hL hR hev
    dsimp only [p00, p10, p01, p11]
    rw [hPcoeff 0 0 (by omega), hPcoeff 1 1 (by omega), hPcoeff 1 0 (by omega), hPcoeff 0 1 (by omega)]
    simpa only [P_eps, mul_zero, zero_smul, add_zero] using hlim
  exact ⟨hrr2, by linarith⟩

end IntervalUrns.DetAllDegTwoCutoffs
