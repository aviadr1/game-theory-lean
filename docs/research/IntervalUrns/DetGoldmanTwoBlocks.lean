import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import research.IntervalUrns.DetAllDegJacobiDefect

/-!
# Basis-Free All-Degree Proof of Goldman's Theorem 3 & Two-Block Non-Pólya–Schur `RR₂`

This module proves **Goldman's Theorem 3** (pairwise negative correlation for determinantal point
processes conditioned on **two** simultaneous non-Pólya–Schur lower cutoffs
`|T ∩ R₁| ≥ 1 ∧ |T ∩ R₂| ≥ 1` with arbitrary full-rank background `B` and arbitrary non-commuting
blocks `E₁, E₂, B`), together with:
1. the **stronger `2 × 2` determinant inequality** `p₀₀ * p₁₁ ≤ det(W₂)` (equivalently
   `(x ∧ y)ᵀ J₂ (x ∧ y) ≥ 0` on all decomposable 2-vectors `x ∧ y`, even though the compound
   matrix `J₂` on `Λ² ℝᵈ` is not globally PSD for `d ≥ 4`),
2. **arbitrary-rank block-count `RR₂`** at `(0, 0) < (1, 1)` for all `d ≥ 1`, all `n`, and
3. the **entire 2-parameter `PF₂` square** `(α₁, α₂) ∈ [0, 1]²` (including `α₁ = α₂ = 0`).

## The New Non-Commuting Mechanism (No CS Decomposition, No Spectral Theorem, No Integrals)

For symmetric `B ≻ 0`, `E₁, E₂ ⪰ 0`, weights `c₁ = 1 - α₁, c₂ = 1 - α₂ ∈ (0, 1)`, and linearly
independent `x, y ∈ ℝᵈ`, define `Π := x xᵀ + y yᵀ` and the quadratics
- `F₁(t; B, E₁) := det(B + E₁ + t Π) - c₁ det(B + t Π)`,
- `F₂(t) := F₁(t; B + E₂, E₁) - c₂ F₁(t; B, E₁) = p₀₀ + (p₁₀ + p₀₁) t + p₁₁ t²`.

1. **Rank-2 Sylvester identity**: `det(M + t Π) = det(M) · det(I₂ + t · gram2 M⁻¹ x y)`.
2. **Root localization**: Let `r₁ < 0` be the smaller root of `det(I₂ + t · gram2 (B + E₁)⁻¹ x y) = 0`.
   By Loewner inversion (`posDef_inv_sub_inv_psd`), `gram2 M⁻¹ x y ⪰ gram2 (B + E₁)⁻¹ x y` for all
   `B ⪯ M ⪯ B + E₁`, so `I₂ + t · gram2 M⁻¹ x y ≺ 0` for all `t < r₁`, giving
   `det(M + t Π) > 0` for all `B ⪯ M ⪯ B + E₁` and `t < r₁`, and `F₁(r₁; B, E₁) < 0`.
   Hence the smaller root `a₁(B)` of `F₁(·; B, E₁)` satisfies `a₁(B) < r₁`.
3. **Sherman–Morrison telescoping**: Writing `E₁ = ∑ uⱼ uⱼᵀ`, every intermediate matrix
   `M_k + a₁(B) Π` has strictly positive determinant, so Sherman–Morrison gives
   `(B + E₁ + a₁(B) Π)⁻¹ ⪯ (B + a₁(B) Π)⁻¹`. Multiplying by
   `Δ = det(B + E₁ + a₁(B) Π) = c₁ det(B + a₁(B) Π) > 0` yields
   `adj(B + E₁ + a₁(B) Π) - c₁ adj(B + a₁(B) Π) ⪯ 0`.
4. **Monotonicity of the smaller root**: For every `v ∈ ℝᵈ`, the matrix determinant lemma gives
   `F₁(a₁(B); B + v vᵀ, E₁) = vᵀ (adj(B + E₁ + a₁ Π) - c₁ adj(B + a₁ Π)) v ≤ 0`,
   hence `a₁(B + v vᵀ) ≤ a₁(B)`, and by finite induction `a₁(B + E₂) ≤ a₁(B)`.
5. **Real-rootedness of `F₂`**: At `t₀ := a₁(B + E₂) ≤ a₁(B) ≤ b₁(B)`,
   `F₂(t₀) = 0 - c₂ F₁(t₀; B, E₁) ≤ 0`, whence `4 p₀₀ p₁₁ ≤ (p₁₀ + p₀₁)²`.
6. **`2 × 2` Cholesky lift**: Applying Step 5 to `(x', y') := (√D · x, -b · x + a · y)` where
   `W₂ = [[a, b], [b, c]]` and `D = a c - b² > 0` yields `p₀₀ p₁₁ ≤ det(W₂) ≤ p₁₀ p₀₁`.
-/

namespace IntervalUrns.DetGoldmanTwoBlocks

open scoped Matrix BigOperators
open IntervalUrns.DetAllDegJacobiDefect

/-! ## Part 1: Helpers, Matrix Determinant Lemma & Sherman–Morrison -/

/-- Partial-sum step over `Fin m`: splitting `∑ j, if j < k + 1 then f j else 0`. -/
lemma sum_lt_succ {m : ℕ} {α : Type*} [AddCommMonoid α] (f : Fin m → α) {k : ℕ} (hk : k < m) :
    (∑ j : Fin m, if (j : ℕ) < k + 1 then f j else 0) =
      (∑ j : Fin m, if (j : ℕ) < k then f j else 0) + f ⟨k, hk⟩ := by
  have hdiff : ∀ j : Fin m,
      (if (j : ℕ) < k + 1 then f j else 0) =
      (if (j : ℕ) < k then f j else 0) + (if j = ⟨k, hk⟩ then f j else 0) := by
    intro j
    by_cases hj : j = ⟨k, hk⟩
    · subst hj; simp
    · have hjne : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
      by_cases hlt : (j : ℕ) < k
      · simp [hlt, Nat.lt_succ_of_lt hlt, hj]
      · have hlt1 : ¬((j : ℕ) < k + 1) := by omega
        simp [hlt, hlt1, hj]
  simp_rw [hdiff]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma sum_lt_full {m : ℕ} {α : Type*} [AddCommMonoid α] (f : Fin m → α) :
    (∑ j : Fin m, if (j : ℕ) < m then f j else 0) = ∑ j : Fin m, f j :=
  Finset.sum_congr rfl fun j _ => by simp [j.isLt]

/-- `u ⬝ᵥ (vecMulVec a b *ᵥ v) = (u ⬝ᵥ a) * (b ⬝ᵥ v)`. -/
lemma dotProduct_vecMulVec_mulVec {d : ℕ} (u a b v : Fin d → ℝ) :
    u ⬝ᵥ (Matrix.vecMulVec a b *ᵥ v) = (u ⬝ᵥ a) * (b ⬝ᵥ v) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Every symmetric positive definite matrix has symmetric positive definite inverse. -/
lemma isSymPD_inv_pd {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsSymPD B) :
    IsSymPD B⁻¹ := by
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hB)
  have hsym : B⁻¹.transpose = B⁻¹ := by rw [Matrix.transpose_nonsing_inv, hB.1]
  refine ⟨hsym, fun v hv => ?_⟩
  let w := B⁻¹ *ᵥ v
  have hBw : B *ᵥ w = v := by
    dsimp only [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hunit, Matrix.one_mulVec]
  have hwne : w ≠ 0 := by
    intro hw; rw [hw, Matrix.mulVec_zero] at hBw; exact hv hBw.symm
  have heq : v ⬝ᵥ (B⁻¹ *ᵥ v) = w ⬝ᵥ (B *ᵥ w) := by
    change v ⬝ᵥ w = w ⬝ᵥ (B *ᵥ w)
    rw [← hBw, dotProduct_comm]
  rw [heq]
  exact hB.2 w hwne

/-- Strict Loewner inversion: if `B ≻ 0` and `E ≻ 0`, then `B⁻¹ - (B + E)⁻¹ ≻ 0`. -/
lemma posDef_inv_sub_inv_pd {d : ℕ} {B E : Matrix (Fin d) (Fin d) ℝ}
    (hB : IsSymPD B) (hE : IsSymPD E) :
    IsSymPD (B⁻¹ - (B + E)⁻¹) := by
  have hEpsd : IsSymPSD E := ⟨hE.1, fun v => by
    by_cases hv : v = 0
    · rw [hv, Matrix.mulVec_zero, dotProduct_zero]
    · exact le_of_lt (hE.2 v hv)⟩
  have hA : IsSymPD (B + E) := isSymPD_add_isSymPSD hB hEpsd
  have hBunit : IsUnit B.det := isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hB)
  have hAunit : IsUnit (B + E).det := isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hA)
  have hBinv : IsSymPSD B⁻¹ := isSymPD_inv_psd hB
  have hAinv : IsSymPSD (B + E)⁻¹ := isSymPD_inv_psd hA
  refine ⟨by rw [Matrix.transpose_sub, hBinv.1, hAinv.1], fun v hv => ?_⟩
  rw [inv_sub_add_inv_eq B E hBunit hAunit]
  let w := (B + E)⁻¹ *ᵥ v
  have hwne : w ≠ 0 := by
    intro hw
    have : v = 0 := by
      have h1 := congrArg ((B + E) *ᵥ ·) hw
      rw [Matrix.mulVec_zero] at h1
      dsimp only [w] at h1
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (B + E) hAunit, Matrix.one_mulVec] at h1
      exact h1
    exact hv this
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
  exact add_pos_of_pos_of_nonneg (hE.2 w hwne) (hBinv.2 (E *ᵥ w))

lemma isSymPSD_vecMulVec_self {d : ℕ} (u : Fin d → ℝ) :
    IsSymPSD (Matrix.vecMulVec u u) := by
  refine ⟨by ext i j; simp [Matrix.vecMulVec_apply, mul_comm], fun v => ?_⟩
  rw [dotProduct_vecMulVec_mulVec, dotProduct_comm u v]
  exact mul_self_nonneg _

lemma mul_vecMulVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    M * Matrix.vecMulVec u v = Matrix.vecMulVec (M *ᵥ u) v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma vecMulVec_mul {d : ℕ} (u v : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.vecMulVec u v * M = Matrix.vecMulVec u (M.transpose *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma vecMulVec_mul_vecMulVec {d : ℕ} (u₁ v₁ u₂ v₂ : Fin d → ℝ) :
    Matrix.vecMulVec u₁ v₁ * Matrix.vecMulVec u₂ v₂ = (v₁ ⬝ᵥ u₂) • Matrix.vecMulVec u₁ v₂ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- **Sherman–Morrison formula**: for invertible `A` and `u, v` with `1 + v ⬝ᵥ (A⁻¹ *ᵥ u) ≠ 0`,
`A + u vᵀ` has explicit right inverse `A⁻¹ - (1 + v ⬝ᵥ (A⁻¹ *ᵥ u))⁻¹ • (A⁻¹ u)(A⁻¹ᵀ v)ᵀ`. -/
theorem sherman_morrison_mul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ)
    (hA : IsUnit A.det) (hs : 1 + v ⬝ᵥ (A⁻¹ *ᵥ u) ≠ 0) :
    (A + Matrix.vecMulVec u v) *
      (A⁻¹ - (1 + v ⬝ᵥ (A⁻¹ *ᵥ u))⁻¹ • Matrix.vecMulVec (A⁻¹ *ᵥ u) (A⁻¹.transpose *ᵥ v)) = 1 := by
  set s := 1 + v ⬝ᵥ (A⁻¹ *ᵥ u)
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hAu : A *ᵥ (A⁻¹ *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]
  rw [add_mul, mul_sub, mul_sub, hAA, Matrix.mul_smul, Matrix.mul_smul,
      mul_vecMulVec, hAu, vecMulVec_mul, vecMulVec_mul_vecMulVec]
  have hsimp : Matrix.vecMulVec u (A⁻¹.transpose *ᵥ v) -
      s⁻¹ • ((v ⬝ᵥ (A⁻¹ *ᵥ u)) • Matrix.vecMulVec u (A⁻¹.transpose *ᵥ v)) =
      s⁻¹ • Matrix.vecMulVec u (A⁻¹.transpose *ᵥ v) := by
    rw [smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have : 1 - s⁻¹ * (v ⬝ᵥ (A⁻¹ *ᵥ u)) = s⁻¹ := by
      field_simp [hs]; dsimp only [s]; ring
    linear_combination Matrix.vecMulVec u (A⁻¹.transpose *ᵥ v) i j * this
  calc (1 : Matrix (Fin d) (Fin d) ℝ) - s⁻¹ • Matrix.vecMulVec u (A⁻¹.transpose *ᵥ v) +
        (Matrix.vecMulVec u (A⁻¹.transpose *ᵥ v) -
          s⁻¹ • ((v ⬝ᵥ (A⁻¹ *ᵥ u)) • Matrix.vecMulVec u (A⁻¹.transpose *ᵥ v)))
      = 1 - s⁻¹ • Matrix.vecMulVec u (A⁻¹.transpose *ᵥ v) +
        s⁻¹ • Matrix.vecMulVec u (A⁻¹.transpose *ᵥ v) := by rw [hsimp]
    _ = 1 := sub_add_cancel _ _

/-- **Matrix Determinant Lemma on `1`**: `det(1 + w vᵀ) = 1 + v ⬝ᵥ w`. -/
lemma det_one_add_vecMulVec {d : ℕ} (w v : Fin d → ℝ) :
    (1 + Matrix.vecMulVec w v).det = 1 + v ⬝ᵥ w := by
  suffices h : ∀ (S : Finset (Fin d)),
      (Matrix.of fun i j => (1 : Matrix (Fin d) (Fin d) ℝ) i j +
        if i ∈ S then w i * v j else 0).det = 1 + ∑ i ∈ S, v i * w i by
    have hfull := h Finset.univ
    have hmat : (Matrix.of fun i j => (1 : Matrix (Fin d) (Fin d) ℝ) i j +
        if i ∈ (Finset.univ : Finset (Fin d)) then w i * v j else 0) =
        1 + Matrix.vecMulVec w v := by
      ext i j; simp [Matrix.vecMulVec_apply]
    rw [hmat] at hfull
    simpa [dotProduct] using hfull
  intro S
  classical
  induction S using Finset.induction with
  | empty =>
    have : (Matrix.of fun i j => (1 : Matrix (Fin d) (Fin d) ℝ) i j +
        if i ∈ (∅ : Finset (Fin d)) then w i * v j else 0) = 1 := by ext i j; simp
    rw [this, Matrix.det_one, Finset.sum_empty, add_zero]
  | insert a s ha ih =>
    let M : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of fun i j => (1 : Matrix (Fin d) (Fin d) ℝ) i j + if i ∈ s then w i * v j else 0
    have hsplit : (Matrix.of fun i j => (1 : Matrix (Fin d) (Fin d) ℝ) i j +
        if i ∈ insert a s then w i * v j else 0) =
        M.updateRow a (M a + fun j => w a * v j) := by
      ext i j
      by_cases hi : i = a
      · subst hi; simp [M, ha]
      · simp [M, hi]
    rw [hsplit, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, ih, Finset.sum_insert ha]
    have hfac : (M.updateRow a (fun j => w a * v j)).det = w a * (M.updateRow a v).det := by
      have : (fun j => w a * v j) = w a • v := rfl
      rw [this, Matrix.det_updateRow_smul]
    rw [hfac]
    have hN : (M.updateRow a v).det = ((1 : Matrix (Fin d) (Fin d) ℝ).updateRow a v).det := by
      clear ih hsplit hfac
      induction s using Finset.induction with
      | empty =>
        have : M = 1 := by ext i j; simp [M]
        rw [this]
      | insert b s' hb ih' =>
        have hba : b ≠ a := fun h => ha (h ▸ Finset.mem_insert_self b s')
        have ha' : a ∉ s' := fun h => ha (Finset.mem_insert_of_mem h)
        let M' : Matrix (Fin d) (Fin d) ℝ :=
          Matrix.of fun i j => (1 : Matrix (Fin d) (Fin d) ℝ) i j + if i ∈ s' then w i * v j else 0
        have hstep : (M.updateRow a v) =
            (M'.updateRow a v).updateRow b ((M'.updateRow a v) b + w b • (M'.updateRow a v) a) := by
          ext i j
          by_cases hib : i = b
          · subst hib; simp [M, M', hba, hb]
          · by_cases hia : i = a
            · subst hia; simp [M, M', hba.symm]
            · simp [M, M', hib, hia]
        rw [hstep, Matrix.det_updateRow_add_smul_self _ hba]
        exact ih' ha'
    rw [hN]
    have h1a : ((1 : Matrix (Fin d) (Fin d) ℝ).updateRow a v).det = v a := by
      rw [Matrix.det_apply]
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
      · simp [Matrix.updateRow_apply]
      · intro σ _ hσ
        have hex : ∃ j : Fin d, σ j ≠ j := by
          by_contra h; push Not at h; exact hσ (Equiv.ext h)
        obtain ⟨j, hj⟩ := hex
        have hzero : ∏ k : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ).updateRow a v) (σ k) k = 0 := by
          by_cases hσja : σ j = a
          · have hja : j ≠ a := fun h => hj (h ▸ hσja)
            have hσaa : σ a ≠ a := fun h => hja (σ.injective (hσja.trans h.symm))
            refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
            simp [Matrix.updateRow_apply, hσaa]
          · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
            simp [Matrix.updateRow_apply, hσja, hj]
        rw [hzero, smul_zero]
      · simp
    rw [h1a]; ring

/-- **Matrix Determinant Lemma**: for invertible `A`,
`(A + u vᵀ).det = A.det * (1 + v ⬝ᵥ (A⁻¹ *ᵥ u))`. -/
theorem det_add_vecMulVec_of_isUnit {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ)
    (hA : IsUnit A.det) :
    (A + Matrix.vecMulVec u v).det = A.det * (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) := by
  have hfac : A + Matrix.vecMulVec u v = A * (1 + Matrix.vecMulVec (A⁻¹ *ᵥ u) v) := by
    rw [mul_add, Matrix.mul_one, mul_vecMulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA,
      Matrix.one_mulVec]
  rw [hfac, Matrix.det_mul, det_one_add_vecMulVec]

/-- **Rank-1 inverse monotonicity for indefinite matrices with positive determinants**:
if `A` is symmetric invertible with `0 < A.det` and `0 < (A + u uᵀ).det`, then
`(A + u uᵀ)⁻¹ ⪯ A⁻¹`. -/
theorem inv_sub_rank1_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {u : Fin d → ℝ}
    (hAsym : A.transpose = A) (hAdet : 0 < A.det) (hA1det : 0 < (A + Matrix.vecMulVec u u).det) :
    ∀ w : Fin d → ℝ,
      w ⬝ᵥ ((A + Matrix.vecMulVec u u)⁻¹ *ᵥ w) ≤ w ⬝ᵥ (A⁻¹ *ᵥ w) := by
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr (ne_of_gt hAdet)
  have hA1u : IsUnit (A + Matrix.vecMulVec u u).det := isUnit_iff_ne_zero.mpr (ne_of_gt hA1det)
  have hdet := det_add_vecMulVec_of_isUnit A u u hAu
  set s := 1 + u ⬝ᵥ (A⁻¹ *ᵥ u)
  have hspos : 0 < s := by
    have : 0 < A.det * s := hdet ▸ hA1det
    exact pos_of_mul_pos_right this (le_of_lt hAdet)
  have hsm := sherman_morrison_mul A u u hAu (ne_of_gt hspos)
  have hinv_eq : (A + Matrix.vecMulVec u u)⁻¹ =
      A⁻¹ - s⁻¹ • Matrix.vecMulVec (A⁻¹ *ᵥ u) (A⁻¹.transpose *ᵥ u) := by
    have hleft := Matrix.nonsing_inv_mul (A + Matrix.vecMulVec u u) hA1u
    calc (A + Matrix.vecMulVec u u)⁻¹
        = (A + Matrix.vecMulVec u u)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (A + Matrix.vecMulVec u u)⁻¹ *
            ((A + Matrix.vecMulVec u u) *
              (A⁻¹ - s⁻¹ • Matrix.vecMulVec (A⁻¹ *ᵥ u) (A⁻¹.transpose *ᵥ u))) := by rw [hsm]
      _ = ((A + Matrix.vecMulVec u u)⁻¹ * (A + Matrix.vecMulVec u u)) *
            (A⁻¹ - s⁻¹ • Matrix.vecMulVec (A⁻¹ *ᵥ u) (A⁻¹.transpose *ᵥ u)) := by
            rw [Matrix.mul_assoc]
      _ = A⁻¹ - s⁻¹ • Matrix.vecMulVec (A⁻¹ *ᵥ u) (A⁻¹.transpose *ᵥ u) := by
            rw [hleft, Matrix.one_mul]
  have hAinv_sym : A⁻¹.transpose = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hAsym]
  intro w
  rw [hinv_eq, hAinv_sym, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, dotProduct_vecMulVec_mulVec, dotProduct_comm (A⁻¹ *ᵥ u) w]
  have hnonneg : 0 ≤ s⁻¹ * ((w ⬝ᵥ (A⁻¹ *ᵥ u)) * (w ⬝ᵥ (A⁻¹ *ᵥ u))) :=
    mul_nonneg (inv_nonneg.mpr (le_of_lt hspos)) (mul_self_nonneg _)
  linarith

/-- **Telescoped Sherman–Morrison**: if `A` is symmetric and every partial sum
`A + ∑_{j < k} u_j u_jᵀ` (`k = 0, …, m`) has strictly positive determinant, then
`(A + ∑ j, u_j u_jᵀ)⁻¹ ⪯ A⁻¹`. -/
theorem inv_sub_sum_rank1_le {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin m → Fin d → ℝ)
    (hAsym : A.transpose = A)
    (hpos : ∀ k : ℕ, k ≤ m →
      0 < (A + ∑ j : Fin m, if (j : ℕ) < k then Matrix.vecMulVec (u j) (u j) else 0).det) :
    ∀ w : Fin d → ℝ,
      w ⬝ᵥ ((A + ∑ j : Fin m, Matrix.vecMulVec (u j) (u j))⁻¹ *ᵥ w) ≤ w ⬝ᵥ (A⁻¹ *ᵥ w) := by
  intro w
  suffices h : ∀ k : ℕ, k ≤ m →
      w ⬝ᵥ ((A + ∑ j : Fin m, if (j : ℕ) < k then Matrix.vecMulVec (u j) (u j) else 0)⁻¹ *ᵥ w) ≤
        w ⬝ᵥ (A⁻¹ *ᵥ w) by
    simpa only [sum_lt_full] using h m le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    let Ak := A + ∑ j : Fin m, if (j : ℕ) < k then Matrix.vecMulVec (u j) (u j) else 0
    have hstep_eq : A + (∑ j : Fin m, if (j : ℕ) < k + 1 then Matrix.vecMulVec (u j) (u j) else 0) =
        Ak + Matrix.vecMulVec (u ⟨k, hk_lt⟩) (u ⟨k, hk_lt⟩) := by
      dsimp only [Ak]
      rw [sum_lt_succ (fun j => Matrix.vecMulVec (u j) (u j)) hk_lt, add_assoc]
    have hAksym : Ak.transpose = Ak := by
      dsimp only [Ak]
      rw [Matrix.transpose_add, hAsym, Matrix.transpose_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · exact (isSymPSD_vecMulVec_self (u j)).1
      · exact Matrix.transpose_zero
    have hstep := inv_sub_rank1_le hAksym (hpos k (Nat.le_of_lt hk_lt))
      (hstep_eq ▸ hpos (k + 1) hk) w
    rw [hstep_eq]
    exact le_trans hstep (ih (Nat.le_of_lt hk_lt))

/-! ## Part 2: Rank-2 Sylvester Identity, Monotonicity & Supermodularity -/

/-- The rank-`≤ 2` PSD probe matrix `x xᵀ + y yᵀ`. -/
def rank2 {d : ℕ} (x y : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec x x + Matrix.vecMulVec y y

lemma isSymPSD_rank2 {d : ℕ} (x y : Fin d → ℝ) : IsSymPSD (rank2 x y) := by
  refine ⟨?_, fun v => ?_⟩
  · rw [rank2, Matrix.transpose_add, (isSymPSD_vecMulVec_self x).1, (isSymPSD_vecMulVec_self y).1]
  · rw [rank2, Matrix.add_mulVec, dotProduct_add]
    exact add_nonneg ((isSymPSD_vecMulVec_self x).2 v) ((isSymPSD_vecMulVec_self y).2 v)

/-- **Rank-2 Sylvester identity**: for invertible `M`, any `x, y ∈ ℝᵈ`, and any `t ∈ ℝ`,
`det(M + t • (x xᵀ + y yᵀ)) = det(M) * (1 + t * (G₀₀ + G₁₁) + t² * det(G))`,
where `G = gram2 M⁻¹ x y`. -/
theorem det_add_smul_rank2 {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℝ)
    (hM : IsUnit M.det) (t : ℝ) :
    (M + t • rank2 x y).det =
      M.det * (1 + t * (gram2 M⁻¹ x y 0 0 + gram2 M⁻¹ x y 1 1) + t ^ 2 * (gram2 M⁻¹ x y).det) := by
  let lhs : ℝ → ℝ := fun s => (M + s • rank2 x y).det
  let rhs : ℝ → ℝ := fun s =>
    M.det * (1 + s * (gram2 M⁻¹ x y 0 0 + gram2 M⁻¹ x y 1 1) + s ^ 2 * (gram2 M⁻¹ x y).det)
  have hEq : ∀ s : ℝ, 1 + s * (x ⬝ᵥ (M⁻¹ *ᵥ x)) ≠ 0 → lhs s = rhs s := by
    intro s hs
    dsimp only [lhs, rhs, rank2]
    have hadd : M + s • (Matrix.vecMulVec x x + Matrix.vecMulVec y y) =
        (M + Matrix.vecMulVec (s • x) x) + Matrix.vecMulVec (s • y) y := by
      ext i j; simp [Matrix.vecMulVec_apply]; ring
    rw [hadd]
    set M1 := M + Matrix.vecMulVec (s • x) x
    have hM1_det : M1.det = M.det * (1 + s * (x ⬝ᵥ (M⁻¹ *ᵥ x))) := by
      dsimp only [M1]
      rw [det_add_vecMulVec_of_isUnit M (s • x) x hM, Matrix.mulVec_smul, dotProduct_smul,
        smul_eq_mul]
    have hM1_unit : IsUnit M1.det := by
      rw [hM1_det]
      exact hM.mul (isUnit_iff_ne_zero.mpr hs)
    have hsm := sherman_morrison_mul M (s • x) x hM (by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; exact hs)
    have hM1_inv : M1⁻¹ = M⁻¹ - (1 + s * (x ⬝ᵥ (M⁻¹ *ᵥ x)))⁻¹ •
        Matrix.vecMulVec (M⁻¹ *ᵥ (s • x)) (M⁻¹.transpose *ᵥ x) := by
      have hleft := Matrix.nonsing_inv_mul M1 hM1_unit
      have hsm' : M1 * (M⁻¹ - (1 + s * (x ⬝ᵥ (M⁻¹ *ᵥ x)))⁻¹ •
          Matrix.vecMulVec (M⁻¹ *ᵥ (s • x)) (M⁻¹.transpose *ᵥ x)) = 1 := by
        convert hsm using 2
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      calc M1⁻¹ = M1⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = M1⁻¹ * (M1 * _) := by rw [hsm']
        _ = (M1⁻¹ * M1) * _ := by rw [Matrix.mul_assoc]
        _ = _ := by rw [hleft, Matrix.one_mul]
    rw [det_add_vecMulVec_of_isUnit M1 (s • y) y hM1_unit, hM1_det, hM1_inv,
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    have htr : (M⁻¹.transpose *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (M⁻¹ *ᵥ y) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    have hquad : y ⬝ᵥ ((M⁻¹ - (1 + s * (x ⬝ᵥ (M⁻¹ *ᵥ x)))⁻¹ •
        Matrix.vecMulVec (M⁻¹ *ᵥ (s • x)) (M⁻¹.transpose *ᵥ x)) *ᵥ y) =
        y ⬝ᵥ (M⁻¹ *ᵥ y) - (1 + s * (x ⬝ᵥ (M⁻¹ *ᵥ x)))⁻¹ * s *
          (y ⬝ᵥ (M⁻¹ *ᵥ x)) * (x ⬝ᵥ (M⁻¹ *ᵥ y)) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        Matrix.mulVec_smul, dotProduct_vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, htr]
      ring
    rw [hquad, gram2_det]
    simp only [gram2, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hs]
    ring
  by_cases ht : 1 + t * (x ⬝ᵥ (M⁻¹ *ᵥ x)) ≠ 0
  · exact hEq t ht
  · push Not at ht
    have ha : x ⬝ᵥ (M⁻¹ *ᵥ x) ≠ 0 := by
      intro h0; rw [h0, mul_zero, add_zero] at ht; norm_num at ht
    have hlhs : Continuous lhs := by
      dsimp only [lhs]
      refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact continuous_const.add (continuous_id.mul continuous_const)
    have hrhs : Continuous rhs := by
      dsimp only [rhs]; fun_prop
    have hev : ∀ᶠ s in nhdsWithin t (Set.Ioi t), lhs s = rhs s := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
      apply hEq s
      intro h0
      have : (s - t) * (x ⬝ᵥ (M⁻¹ *ᵥ x)) = 0 := by linarith
      rcases mul_eq_zero.mp this with hst | ha0
      · linarith
      · exact ha ha0
    exact tendsto_nhds_unique
      (hlhs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hrhs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (hev.mono fun _ h => h.symm))

/-- Every `Xᵀ X` is a finite sum of `d` rank-1 matrices `(X i) (X i)ᵀ`. -/
lemma transpose_mul_self_eq_sum_vecMulVec {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) :
    X.transpose * X = ∑ i : Fin d, Matrix.vecMulVec (X i) (X i) := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- `ε • 1 = ∑ i : Fin d, vecMulVec (√ε • e_i) (√ε • e_i)` for `0 ≤ ε`. -/
lemma smul_one_eq_sum_vecMulVec {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    ε • (1 : Matrix (Fin d) (Fin d) ℝ) =
      ∑ i : Fin d, Matrix.vecMulVec (Pi.single i (Real.sqrt ε)) (Pi.single i (Real.sqrt ε)) := by
  ext r c
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.sum_apply,
    Matrix.vecMulVec_apply, Pi.single_apply]
  by_cases hrc : r = c
  · subst hrc
    rw [Finset.sum_eq_single r]
    · simp [Real.mul_self_sqrt hε]
    · intro i _ hir; simp [hir.symm]
    · simp
  · simp only [hrc, ↓reduceIte, mul_zero]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hir : r = i
    · subst hir; simp [Ne.symm hrc]
    · simp [hir]

/-- **Rank-1 monotonicity of `det`**: for `M ≻ 0` and any `u`, `M.det ≤ (M + u uᵀ).det`. -/
lemma det_le_det_add_vecMulVec {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsSymPD M)
    (u : Fin d → ℝ) : M.det ≤ (M + Matrix.vecMulVec u u).det := by
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hM)
  rw [det_add_vecMulVec_of_isUnit M u u hMu]
  have hMpos : 0 < M.det := isSymPD_det_pos hM
  have hu : 0 ≤ u ⬝ᵥ (M⁻¹ *ᵥ u) := (isSymPD_inv_psd hM).2 u
  nlinarith

/-- **Sum-of-rank-1 monotonicity of `det`**: `M.det ≤ (M + ∑ u_j u_jᵀ).det`. -/
lemma det_le_det_add_sum_vecMulVec {d m : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsSymPD M)
    (u : Fin m → Fin d → ℝ) :
    M.det ≤ (M + ∑ j : Fin m, Matrix.vecMulVec (u j) (u j)).det := by
  suffices h : ∀ k : ℕ, k ≤ m →
      M.det ≤ (M + ∑ j : Fin m, if (j : ℕ) < k then Matrix.vecMulVec (u j) (u j) else 0).det by
    simpa only [sum_lt_full] using h m le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    let Mk := M + ∑ j : Fin m, if (j : ℕ) < k then Matrix.vecMulVec (u j) (u j) else 0
    have hMk : IsSymPD Mk := isSymPD_add_isSymPSD hM (isSymPSD_sum Finset.univ _ fun j _ => by
      split_ifs
      · exact isSymPSD_vecMulVec_self (u j)
      · exact ⟨Matrix.transpose_zero, fun _ => by simp⟩)
    rw [sum_lt_succ (fun j => Matrix.vecMulVec (u j) (u j)) hk_lt, ← add_assoc]
    exact le_trans (ih (Nat.le_of_lt hk_lt)) (det_le_det_add_vecMulVec hMk (u ⟨k, hk_lt⟩))

/-- **Rank-1 monotonicity of `M.det * det G(M⁻¹; x, y)`**. -/
lemma det_mul_gram2_det_le_add_vecMulVec {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsSymPD M)
    (u x y : Fin d → ℝ) :
    M.det * (gram2 M⁻¹ x y).det ≤
      (M + Matrix.vecMulVec u u).det * (gram2 (M + Matrix.vecMulVec u u)⁻¹ x y).det := by
  have hM1 : IsSymPD (M + Matrix.vecMulVec u u) :=
    isSymPD_add_isSymPSD hM (isSymPSD_vecMulVec_self u)
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hM)
  have hM1u : IsUnit (M + Matrix.vecMulVec u u).det :=
    isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hM1)
  set a := M.det * (gram2 M⁻¹ x y).det
  set b := (M + Matrix.vecMulVec u u).det * (gram2 (M + Matrix.vecMulVec u u)⁻¹ x y).det
  set c₁ := M.det * (gram2 M⁻¹ x y 0 0 + gram2 M⁻¹ x y 1 1)
  set c₂ := (M + Matrix.vecMulVec u u).det *
    (gram2 (M + Matrix.vecMulVec u u)⁻¹ x y 0 0 + gram2 (M + Matrix.vecMulVec u u)⁻¹ x y 1 1)
  set d₁ := M.det
  set d₂ := (M + Matrix.vecMulVec u u).det
  have hineq : ∀ t : ℝ, 0 < t → d₁ + c₁ * t + a * t ^ 2 ≤ d₂ + c₂ * t + b * t ^ 2 := by
    intro t ht
    have hMt : IsSymPD (M + t • rank2 x y) :=
      isSymPD_add_isSymPSD hM ⟨by rw [Matrix.transpose_smul, (isSymPSD_rank2 x y).1], fun v => by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_nonneg (le_of_lt ht) ((isSymPSD_rank2 x y).2 v)⟩
    have hle := det_le_det_add_vecMulVec hMt u
    have hcomm : M + t • rank2 x y + Matrix.vecMulVec u u =
        (M + Matrix.vecMulVec u u) + t • rank2 x y := by abel
    rw [hcomm, det_add_smul_rank2 M x y hMu t,
        det_add_smul_rank2 (M + Matrix.vecMulVec u u) x y hM1u t] at hle
    linarith
  by_contra hlt
  push Not at hlt
  have hpos : 0 < a - b := sub_pos.mpr hlt
  let t : ℝ := max 1 ((|c₁ - c₂| + |d₁ - d₂| + 1) / (a - b))
  have ht1 : 1 ≤ t := le_max_left _ _
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have ht2 : (|c₁ - c₂| + |d₁ - d₂| + 1) / (a - b) ≤ t := le_max_right _ _
  have hmul : |c₁ - c₂| + |d₁ - d₂| + 1 ≤ (a - b) * t := by
    have := (div_le_iff₀ hpos).mp ht2; linarith
  have hsq : t ≤ t ^ 2 := by nlinarith
  have hc : -(c₁ - c₂) * t ≤ |c₁ - c₂| * t := by
    have := neg_le_abs (c₁ - c₂); nlinarith
  have hd : -(d₁ - d₂) ≤ |d₁ - d₂| * t := by
    have h1 := neg_le_abs (d₁ - d₂)
    have h2 : |d₁ - d₂| ≤ |d₁ - d₂| * t := by nlinarith [abs_nonneg (d₁ - d₂)]
    linarith
  have hstep := hineq t htpos
  have hmul2 : (|c₁ - c₂| + |d₁ - d₂| + 1) * t ≤ (a - b) * t ^ 2 := by nlinarith
  nlinarith

/-- **Sum-of-rank-1 monotonicity of `M.det * det G(M⁻¹; x, y)`**. -/
lemma det_mul_gram2_det_le_add_sum_vecMulVec {d m : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsSymPD M) (u : Fin m → Fin d → ℝ) (x y : Fin d → ℝ) :
    M.det * (gram2 M⁻¹ x y).det ≤
      (M + ∑ j : Fin m, Matrix.vecMulVec (u j) (u j)).det *
        (gram2 (M + ∑ j : Fin m, Matrix.vecMulVec (u j) (u j))⁻¹ x y).det := by
  suffices h : ∀ k : ℕ, k ≤ m →
      M.det * (gram2 M⁻¹ x y).det ≤
        (M + ∑ j : Fin m, if (j : ℕ) < k then Matrix.vecMulVec (u j) (u j) else 0).det *
          (gram2 (M + ∑ j : Fin m, if (j : ℕ) < k then Matrix.vecMulVec (u j) (u j) else 0)⁻¹ x y).det by
    simpa only [sum_lt_full] using h m le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    let Mk := M + ∑ j : Fin m, if (j : ℕ) < k then Matrix.vecMulVec (u j) (u j) else 0
    have hMk : IsSymPD Mk := isSymPD_add_isSymPSD hM (isSymPSD_sum Finset.univ _ fun j _ => by
      split_ifs
      · exact isSymPSD_vecMulVec_self (u j)
      · exact ⟨Matrix.transpose_zero, fun _ => by simp⟩)
    rw [sum_lt_succ (fun j => Matrix.vecMulVec (u j) (u j)) hk_lt, ← add_assoc]
    exact le_trans (ih (Nat.le_of_lt hk_lt))
      (det_mul_gram2_det_le_add_vecMulVec hMk (u ⟨k, hk_lt⟩) x y)

/-- **Rank-1 difference of `M.det * (x ⬝ᵥ (M⁻¹ *ᵥ x))`**:
`f(M + u uᵀ) - f(M) = M.det * det G(M⁻¹; x, u)`. -/
lemma det_mul_quad_add_vecMulVec_sub {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsSymPD M)
    (u x : Fin d → ℝ) :
    (M + Matrix.vecMulVec u u).det * (x ⬝ᵥ ((M + Matrix.vecMulVec u u)⁻¹ *ᵥ x)) -
      M.det * (x ⬝ᵥ (M⁻¹ *ᵥ x)) =
      M.det * (gram2 M⁻¹ x u).det := by
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hM)
  have hM1 : IsSymPD (M + Matrix.vecMulVec u u) :=
    isSymPD_add_isSymPSD hM (isSymPSD_vecMulVec_self u)
  have hM1u : IsUnit (M + Matrix.vecMulVec u u).det :=
    isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hM1)
  have hsym : M⁻¹.transpose = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hM.1]
  have hspos : 0 < 1 + u ⬝ᵥ (M⁻¹ *ᵥ u) := by
    have := (isSymPD_inv_psd hM).2 u; linarith
  have hsm := sherman_morrison_mul M u u hMu (ne_of_gt hspos)
  have hinv : (M + Matrix.vecMulVec u u)⁻¹ =
      M⁻¹ - (1 + u ⬝ᵥ (M⁻¹ *ᵥ u))⁻¹ • Matrix.vecMulVec (M⁻¹ *ᵥ u) (M⁻¹ *ᵥ u) := by
    have hleft := Matrix.nonsing_inv_mul (M + Matrix.vecMulVec u u) hM1u
    calc (M + Matrix.vecMulVec u u)⁻¹
        = (M + Matrix.vecMulVec u u)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (M + Matrix.vecMulVec u u)⁻¹ * ((M + Matrix.vecMulVec u u) *
            (M⁻¹ - (1 + u ⬝ᵥ (M⁻¹ *ᵥ u))⁻¹ • Matrix.vecMulVec (M⁻¹ *ᵥ u) (M⁻¹.transpose *ᵥ u))) := by
            rw [hsm]
      _ = ((M + Matrix.vecMulVec u u)⁻¹ * (M + Matrix.vecMulVec u u)) *
            (M⁻¹ - (1 + u ⬝ᵥ (M⁻¹ *ᵥ u))⁻¹ • Matrix.vecMulVec (M⁻¹ *ᵥ u) (M⁻¹.transpose *ᵥ u)) := by
            rw [Matrix.mul_assoc]
      _ = M⁻¹ - (1 + u ⬝ᵥ (M⁻¹ *ᵥ u))⁻¹ • Matrix.vecMulVec (M⁻¹ *ᵥ u) (M⁻¹ *ᵥ u) := by
            rw [hleft, Matrix.one_mul, hsym]
  rw [det_add_vecMulVec_of_isUnit M u u hMu, hinv, Matrix.sub_mulVec, dotProduct_sub,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_mulVec,
      dotProduct_comm (M⁻¹ *ᵥ u) x]
  have hux : u ⬝ᵥ (M⁻¹ *ᵥ x) = x ⬝ᵥ (M⁻¹ *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]
  rw [gram2_det, hux]
  field_simp [ne_of_gt hspos]
  ring

/-- **Sum-of-rank-1 monotonicity of `M.det * (x ⬝ᵥ (M⁻¹ *ᵥ x))`**. -/
lemma det_mul_quad_le_add_sum_vecMulVec {d m : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsSymPD M)
    (u : Fin m → Fin d → ℝ) (x : Fin d → ℝ) :
    M.det * (x ⬝ᵥ (M⁻¹ *ᵥ x)) ≤
      (M + ∑ j : Fin m, Matrix.vecMulVec (u j) (u j)).det *
        (x ⬝ᵥ ((M + ∑ j : Fin m, Matrix.vecMulVec (u j) (u j))⁻¹ *ᵥ x)) := by
  suffices h : ∀ k : ℕ, k ≤ m →
      M.det * (x ⬝ᵥ (M⁻¹ *ᵥ x)) ≤
        (M + ∑ j : Fin m, if (j : ℕ) < k then Matrix.vecMulVec (u j) (u j) else 0).det *
          (x ⬝ᵥ ((M + ∑ j : Fin m, if (j : ℕ) < k then Matrix.vecMulVec (u j) (u j) else 0)⁻¹ *ᵥ x)) by
    simpa only [sum_lt_full] using h m le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    let Mk := M + ∑ j : Fin m, if (j : ℕ) < k then Matrix.vecMulVec (u j) (u j) else 0
    have hMk : IsSymPD Mk := isSymPD_add_isSymPSD hM (isSymPSD_sum Finset.univ _ fun j _ => by
      split_ifs
      · exact isSymPSD_vecMulVec_self (u j)
      · exact ⟨Matrix.transpose_zero, fun _ => by simp⟩)
    rw [sum_lt_succ (fun j => Matrix.vecMulVec (u j) (u j)) hk_lt, ← add_assoc]
    have hd := det_mul_quad_add_vecMulVec_sub hMk (u ⟨k, hk_lt⟩) x
    have hnn := mul_nonneg (le_of_lt (isSymPD_det_pos hMk))
      (det_gram2_nonneg_of_psd (isSymPD_inv_psd hMk) x (u ⟨k, hk_lt⟩))
    linarith [ih (Nat.le_of_lt hk_lt)]

/-- **Supermodularity of `M ↦ M.det * (x ⬝ᵥ (M⁻¹ *ᵥ x))`** on sums of rank-1 matrices. -/
lemma det_mul_quad_supermod {d m₁ m₂ : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsSymPD B)
    (u : Fin m₁ → Fin d → ℝ) (v : Fin m₂ → Fin d → ℝ) (x : Fin d → ℝ) :
    let E₁ := ∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)
    let E₂ := ∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j)
    let f (M : Matrix (Fin d) (Fin d) ℝ) := M.det * (x ⬝ᵥ (M⁻¹ *ᵥ x))
    0 ≤ f (B + E₁ + E₂) - f (B + E₁) - f (B + E₂) + f B := by
  intro E₁ E₂ f
  have htele : ∀ (M : Matrix (Fin d) (Fin d) ℝ), IsSymPD M →
      f (M + E₁) - f M =
        ∑ k : Fin m₁,
          let Mk := M + ∑ i : Fin m₁, if (i : ℕ) < (k : ℕ) then Matrix.vecMulVec (u i) (u i) else 0
          Mk.det * (gram2 Mk⁻¹ x (u k)).det := by
    intro M hM
    suffices h : ∀ n : ℕ, n ≤ m₁ →
        f (M + ∑ i : Fin m₁, if (i : ℕ) < n then Matrix.vecMulVec (u i) (u i) else 0) - f M =
        ∑ k : Fin m₁, if (k : ℕ) < n then
          let Mk := M + ∑ i : Fin m₁, if (i : ℕ) < (k : ℕ) then Matrix.vecMulVec (u i) (u i) else 0
          Mk.det * (gram2 Mk⁻¹ x (u k)).det else 0 by
      simpa only [sum_lt_full] using h m₁ le_rfl
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hn_lt : n < m₁ := Nat.lt_of_succ_le hn
      let Mn := M + ∑ i : Fin m₁, if (i : ℕ) < n then Matrix.vecMulVec (u i) (u i) else 0
      have hMn : IsSymPD Mn := isSymPD_add_isSymPSD hM (isSymPSD_sum Finset.univ _ fun i _ => by
        split_ifs
        · exact isSymPSD_vecMulVec_self (u i)
        · exact ⟨Matrix.transpose_zero, fun _ => by simp⟩)
      rw [sum_lt_succ (fun i => Matrix.vecMulVec (u i) (u i)) hn_lt, ← add_assoc,
          sum_lt_succ (fun k =>
            let Mk := M + ∑ i : Fin m₁, if (i : ℕ) < (k : ℕ) then Matrix.vecMulVec (u i) (u i) else 0
            Mk.det * (gram2 Mk⁻¹ x (u k)).det) hn_lt]
      have hd := det_mul_quad_add_vecMulVec_sub hMn (u ⟨n, hn_lt⟩) x
      dsimp only [f, Mn] at *
      linarith [ih (Nat.le_of_lt hn_lt)]
  have hBE2 : IsSymPD (B + E₂) :=
    isSymPD_add_isSymPSD hB (isSymPSD_sum Finset.univ _ fun j _ => isSymPSD_vecMulVec_self (v j))
  have hcomm : B + E₁ + E₂ = (B + E₂) + E₁ := by abel
  rw [show f (B + E₁ + E₂) - f (B + E₁) - f (B + E₂) + f B =
      (f ((B + E₂) + E₁) - f (B + E₂)) - (f (B + E₁) - f B) by rw [hcomm]; ring]
  rw [htele (B + E₂) hBE2, htele B hB, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun k _ => ?_
  let Bk := B + ∑ i : Fin m₁, if (i : ℕ) < (k : ℕ) then Matrix.vecMulVec (u i) (u i) else 0
  have hBk : IsSymPD Bk := isSymPD_add_isSymPSD hB (isSymPSD_sum Finset.univ _ fun i _ => by
    split_ifs
    · exact isSymPSD_vecMulVec_self (u i)
    · exact ⟨Matrix.transpose_zero, fun _ => by simp⟩)
  have hcommk : B + E₂ + (∑ i : Fin m₁, if (i : ℕ) < (k : ℕ) then Matrix.vecMulVec (u i) (u i) else 0) =
      Bk + E₂ := by dsimp only [Bk]; abel
  rw [hcommk]
  linarith [det_mul_gram2_det_le_add_sum_vecMulVec hBk v x (u k)]

/-- **Supermodularity of `M ↦ M.det`** on sums of rank-1 matrices. -/
lemma det_supermod {d m₁ m₂ : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsSymPD B)
    (u : Fin m₁ → Fin d → ℝ) (v : Fin m₂ → Fin d → ℝ) :
    let E₁ := ∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)
    let E₂ := ∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j)
    0 ≤ (B + E₁ + E₂).det - (B + E₁).det - (B + E₂).det + B.det := by
  intro E₁ E₂
  have htele : ∀ (M : Matrix (Fin d) (Fin d) ℝ), IsSymPD M →
      (M + E₁).det - M.det =
        ∑ k : Fin m₁,
          let Mk := M + ∑ i : Fin m₁, if (i : ℕ) < (k : ℕ) then Matrix.vecMulVec (u i) (u i) else 0
          Mk.det * (u k ⬝ᵥ (Mk⁻¹ *ᵥ u k)) := by
    intro M hM
    suffices h : ∀ n : ℕ, n ≤ m₁ →
        (M + ∑ i : Fin m₁, if (i : ℕ) < n then Matrix.vecMulVec (u i) (u i) else 0).det - M.det =
        ∑ k : Fin m₁, if (k : ℕ) < n then
          let Mk := M + ∑ i : Fin m₁, if (i : ℕ) < (k : ℕ) then Matrix.vecMulVec (u i) (u i) else 0
          Mk.det * (u k ⬝ᵥ (Mk⁻¹ *ᵥ u k)) else 0 by
      simpa only [sum_lt_full] using h m₁ le_rfl
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hn_lt : n < m₁ := Nat.lt_of_succ_le hn
      let Mn := M + ∑ i : Fin m₁, if (i : ℕ) < n then Matrix.vecMulVec (u i) (u i) else 0
      have hMn : IsSymPD Mn := isSymPD_add_isSymPSD hM (isSymPSD_sum Finset.univ _ fun i _ => by
        split_ifs
        · exact isSymPSD_vecMulVec_self (u i)
        · exact ⟨Matrix.transpose_zero, fun _ => by simp⟩)
      have hMnu : IsUnit Mn.det := isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hMn)
      rw [sum_lt_succ (fun i => Matrix.vecMulVec (u i) (u i)) hn_lt, ← add_assoc,
          sum_lt_succ (fun k =>
            let Mk := M + ∑ i : Fin m₁, if (i : ℕ) < (k : ℕ) then Matrix.vecMulVec (u i) (u i) else 0
            Mk.det * (u k ⬝ᵥ (Mk⁻¹ *ᵥ u k))) hn_lt]
      have hd := det_add_vecMulVec_of_isUnit Mn (u ⟨n, hn_lt⟩) (u ⟨n, hn_lt⟩) hMnu
      dsimp only [Mn] at *
      linarith [ih (Nat.le_of_lt hn_lt)]
  have hBE2 : IsSymPD (B + E₂) :=
    isSymPD_add_isSymPSD hB (isSymPSD_sum Finset.univ _ fun j _ => isSymPSD_vecMulVec_self (v j))
  have hcomm : B + E₁ + E₂ = (B + E₂) + E₁ := by abel
  rw [show (B + E₁ + E₂).det - (B + E₁).det - (B + E₂).det + B.det =
      ((B + E₂ + E₁).det - (B + E₂).det) - ((B + E₁).det - B.det) by rw [hcomm]; ring]
  rw [htele (B + E₂) hBE2, htele B hB, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun k _ => ?_
  let Bk := B + ∑ i : Fin m₁, if (i : ℕ) < (k : ℕ) then Matrix.vecMulVec (u i) (u i) else 0
  have hBk : IsSymPD Bk := isSymPD_add_isSymPSD hB (isSymPSD_sum Finset.univ _ fun i _ => by
    split_ifs
    · exact isSymPSD_vecMulVec_self (u i)
    · exact ⟨Matrix.transpose_zero, fun _ => by simp⟩)
  have hcommk : B + E₂ + (∑ i : Fin m₁, if (i : ℕ) < (k : ℕ) then Matrix.vecMulVec (u i) (u i) else 0) =
      Bk + E₂ := by dsimp only [Bk]; abel
  rw [hcommk]
  linarith [det_mul_quad_le_add_sum_vecMulVec hBk v (u k)]

/-! ## Part 3: The 10-Line Root-Monotonicity Engine (`F₁` & `F₂`) -/

/-- Pure `2 × 2` negative-definiteness lemma for `I₂ + t U` when `U ⪰ U₁ ≻ 0`. -/
lemma quad2_pos_of_loewner {U₁ U : Matrix (Fin 2) (Fin 2) ℝ}
    (hU₁_sym : U₁ 0 1 = U₁ 1 0) (hU_sym : U 0 1 = U 1 0)
    (hU₁_00 : 0 < U₁ 0 0) (hU₁_det : 0 < U₁.det)
    (hdiff_psd : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ ^ 2 * (U 0 0 - U₁ 0 0) +
      2 * s₁ * s₂ * (U 0 1 - U₁ 0 1) + s₂ ^ 2 * (U 1 1 - U₁ 1 1)) :
    let a := U₁ 0 0; let b := U₁ 0 1; let c := U₁ 1 1; let D := U₁.det
    let r₁ := (-(a + c) - Real.sqrt ((a - c) ^ 2 + 4 * b ^ 2)) / (2 * D)
    r₁ < 0 ∧
    (1 + r₁ * (a + c) + r₁ ^ 2 * D = 0) ∧
    (∀ t : ℝ, t < r₁ → 0 < 1 + t * (U 0 0 + U 1 1) + t ^ 2 * U.det) ∧
    ((∀ s₁ s₂ : ℝ, (s₁ ≠ 0 ∨ s₂ ≠ 0) → 0 < s₁ ^ 2 * (U 0 0 - U₁ 0 0) +
        2 * s₁ * s₂ * (U 0 1 - U₁ 0 1) + s₂ ^ 2 * (U 1 1 - U₁ 1 1)) →
      0 < 1 + r₁ * (U 0 0 + U 1 1) + r₁ ^ 2 * U.det) := by
  intro a b c D r₁
  have hD_eq : D = a * c - b ^ 2 := by
    dsimp only [D, a, b, c]; rw [Matrix.det_fin_two, hU₁_sym]; ring
  have hc_pos : 0 < c := by nlinarith [sq_nonneg b]
  have hdisc_nn : 0 ≤ (a - c) ^ 2 + 4 * b ^ 2 := by positivity
  set s := Real.sqrt ((a - c) ^ 2 + 4 * b ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = (a - c) ^ 2 + 4 * b ^ 2 := Real.sq_sqrt hdisc_nn
  have hr₁_def : r₁ = (-(a + c) - s) / (2 * D) := rfl
  have hr₁_neg : r₁ < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hD_ne : D ≠ 0 := ne_of_gt hU₁_det
  have h2D_ne : 2 * D ≠ 0 := by linarith
  have hr₁_root : 1 + r₁ * (a + c) + r₁ ^ 2 * D = 0 := by
    have hmul : (2 * D) ^ 2 * (1 + r₁ * (a + c) + r₁ ^ 2 * D) =
        D * (s ^ 2 - ((a - c) ^ 2 + 4 * b ^ 2)) := by
      rw [hr₁_def]; field_simp [hD_ne]; nlinarith only [hD_eq]
    rw [hs_sq, sub_self, mul_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 h2D_ne)
  have hnd_det : ∀ p q r : ℝ,
      (∀ s₁ s₂ : ℝ, (s₁ ≠ 0 ∨ s₂ ≠ 0) → s₁ ^ 2 * p + 2 * s₁ * s₂ * q + s₂ ^ 2 * r < 0) →
      0 < p * r - q ^ 2 := by
    intro p q r hnd
    have hp : p < 0 := by simpa using hnd 1 0 (Or.inl one_ne_zero)
    have hval := hnd (-q) p (Or.inr (ne_of_lt hp))
    have heq : (-q) ^ 2 * p + 2 * (-q) * p * q + p ^ 2 * r = p * (p * r - q ^ 2) := by ring
    rw [heq] at hval
    nlinarith
  have habs : |a - c| ≤ s := by
    dsimp only [s]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b])
  have hle1 : a - c ≤ s := le_trans (le_abs_self _) habs
  have hle2 : c - a ≤ s := by have := neg_le_abs (a - c); linarith
  have h1a : 1 + r₁ * a ≤ 0 := by
    have hEq : 2 * D * (1 + r₁ * a) = a * (c - a - s) - 2 * b ^ 2 := by
      rw [hr₁_def]; field_simp [hD_ne]; linarith [hD_eq]
    have hnum : 2 * D * (1 + r₁ * a) ≤ 0 := by
      rw [hEq]; nlinarith only [sq_nonneg b, hle2, hU₁_00]
    nlinarith only [hnum, hU₁_det]
  have h1c : 1 + r₁ * c ≤ 0 := by
    have hEq : 2 * D * (1 + r₁ * c) = c * (a - c - s) - 2 * b ^ 2 := by
      rw [hr₁_def]; field_simp [hD_ne]; linarith [hD_eq]
    have hnum : 2 * D * (1 + r₁ * c) ≤ 0 := by
      rw [hEq]; nlinarith only [sq_nonneg b, hle1, hc_pos]
    nlinarith only [hnum, hU₁_det]
  have hdet_r₁ : (1 + r₁ * a) * (1 + r₁ * c) - (r₁ * b) ^ 2 = 0 := by
    have : (1 + r₁ * a) * (1 + r₁ * c) - (r₁ * b) ^ 2 = 1 + r₁ * (a + c) + r₁ ^ 2 * D := by
      rw [hD_eq]; ring
    linarith [hr₁_root]
  have hat_r₁ : ∀ s₁ s₂ : ℝ,
      s₁ ^ 2 * (1 + r₁ * a) + 2 * s₁ * s₂ * (r₁ * b) + s₂ ^ 2 * (1 + r₁ * c) ≤ 0 := by
    intro s₁ s₂
    by_cases h1a0 : 1 + r₁ * a = 0
    · have hrb0 : r₁ * b = 0 := by nlinarith [hdet_r₁]
      rw [h1a0, hrb0]; nlinarith [sq_nonneg s₂]
    · have h1a_neg : 1 + r₁ * a < 0 := lt_of_le_of_ne h1a h1a0
      set Q := s₁ ^ 2 * (1 + r₁ * a) + 2 * s₁ * s₂ * (r₁ * b) + s₂ ^ 2 * (1 + r₁ * c)
      have hsq : (1 + r₁ * a) * Q = (s₁ * (1 + r₁ * a) + s₂ * (r₁ * b)) ^ 2 +
          s₂ ^ 2 * ((1 + r₁ * a) * (1 + r₁ * c) - (r₁ * b) ^ 2) := by dsimp only [Q]; ring
      rw [hdet_r₁, mul_zero, add_zero] at hsq
      nlinarith [sq_nonneg (s₁ * (1 + r₁ * a) + s₂ * (r₁ * b))]
  refine ⟨hr₁_neg, hr₁_root, ?_, ?_⟩
  · intro t ht
    have ht_neg : t < 0 := lt_trans ht hr₁_neg
    have hdet_eq : 1 + t * (U 0 0 + U 1 1) + t ^ 2 * U.det =
        (1 + t * U 0 0) * (1 + t * U 1 1) - (t * U 0 1) ^ 2 := by
      rw [Matrix.det_fin_two, hU_sym]; ring
    rw [hdet_eq]
    apply hnd_det
    intro s₁ s₂ hne
    set Q₁ := s₁ ^ 2 * (1 + r₁ * a) + 2 * s₁ * s₂ * (r₁ * b) + s₂ ^ 2 * (1 + r₁ * c)
    set Q₂ := s₁ ^ 2 * a + 2 * s₁ * s₂ * b + s₂ ^ 2 * c
    set Q₃ := s₁ ^ 2 * (U 0 0 - U₁ 0 0) + 2 * s₁ * s₂ * (U 0 1 - U₁ 0 1) + s₂ ^ 2 * (U 1 1 - U₁ 1 1)
    have hQ₁ : Q₁ ≤ 0 := hat_r₁ s₁ s₂
    have hQ₂ : 0 < Q₂ := by
      have hsq : a * Q₂ = (s₁ * a + s₂ * b) ^ 2 + s₂ ^ 2 * D := by dsimp only [Q₂]; nlinarith [hD_eq]
      rcases hne with hs₁ | hs₂
      · by_cases hs₂' : s₂ = 0
        · subst hs₂'; nlinarith only [hsq, hU₁_00, mul_self_pos.mpr hs₁]
        · nlinarith only [hsq, hU₁_00, hU₁_det, sq_nonneg (s₁ * a + s₂ * b), mul_self_pos.mpr hs₂']
      · nlinarith only [hsq, hU₁_00, hU₁_det, sq_nonneg (s₁ * a + s₂ * b), mul_self_pos.mpr hs₂]
    have hQ₃ : 0 ≤ Q₃ := hdiff_psd s₁ s₂
    have hdecomp : s₁ ^ 2 * (1 + t * U 0 0) + 2 * s₁ * s₂ * (t * U 0 1) + s₂ ^ 2 * (1 + t * U 1 1) =
        Q₁ + (t - r₁) * Q₂ + t * Q₃ := by dsimp only [Q₁, Q₂, Q₃, a, b, c]; ring
    rw [hdecomp]
    have hterm2 : (t - r₁) * Q₂ < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr ht) hQ₂
    have hterm3 : t * Q₃ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt ht_neg) hQ₃
    linarith
  · intro hdiff_pd
    have hdet_eq : 1 + r₁ * (U 0 0 + U 1 1) + r₁ ^ 2 * U.det =
        (1 + r₁ * U 0 0) * (1 + r₁ * U 1 1) - (r₁ * U 0 1) ^ 2 := by
      rw [Matrix.det_fin_two, hU_sym]; ring
    rw [hdet_eq]
    apply hnd_det
    intro s₁ s₂ hne
    set Q₁ := s₁ ^ 2 * (1 + r₁ * a) + 2 * s₁ * s₂ * (r₁ * b) + s₂ ^ 2 * (1 + r₁ * c)
    set Q₃ := s₁ ^ 2 * (U 0 0 - U₁ 0 0) + 2 * s₁ * s₂ * (U 0 1 - U₁ 0 1) + s₂ ^ 2 * (U 1 1 - U₁ 1 1)
    have hQ₁ : Q₁ ≤ 0 := hat_r₁ s₁ s₂
    have hQ₃ : 0 < Q₃ := hdiff_pd s₁ s₂ hne
    have hdecomp : s₁ ^ 2 * (1 + r₁ * U 0 0) + 2 * s₁ * s₂ * (r₁ * U 0 1) + s₂ ^ 2 * (1 + r₁ * U 1 1) =
        Q₁ + r₁ * Q₃ := by dsimp only [Q₁, Q₃, a, b, c]; ring
    rw [hdecomp]
    have hterm3 : r₁ * Q₃ < 0 := mul_neg_of_neg_of_pos hr₁_neg hQ₃
    linarith

/-- If `x, y ∈ ℝᵈ` are linearly independent and `M ≻ 0`, then `gram2 M x y` is symmetric PD. -/
lemma gram2_pd_of_linIndep {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsSymPD M)
    {x y : Fin d → ℝ} (hli : ∀ s₁ s₂ : ℝ, s₁ • x + s₂ • y = 0 → s₁ = 0 ∧ s₂ = 0) :
    (gram2 M x y) 0 1 = (gram2 M x y) 1 0 ∧
    0 < (gram2 M x y) 0 0 ∧
    0 < (gram2 M x y).det := by
  have hsym : (gram2 M x y) 0 1 = (gram2 M x y) 1 0 := by
    simp only [gram2, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.1, dotProduct_comm]
  have hxne : x ≠ 0 := by
    intro hx; exact one_ne_zero (hli 1 0 (by simp [hx])).1
  have h00 : 0 < (gram2 M x y) 0 0 := hM.2 x hxne
  have hdet : 0 < (gram2 M x y).det := by
    rw [gram2_det]
    have hxy : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := hsym
    rw [← hxy]
    set a := x ⬝ᵥ (M *ᵥ x)
    set b := x ⬝ᵥ (M *ᵥ y)
    have hne : (-b) • x + a • y ≠ 0 := by
      intro h0; exact (ne_of_gt h00) (hli (-b) a h0).2
    have hpos := hM.2 ((-b) • x + a • y) hne
    have hexp : ((-b) • x + a • y) ⬝ᵥ (M *ᵥ ((-b) • x + a • y)) =
        a * (a * (y ⬝ᵥ (M *ᵥ y)) - b * b) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
        add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul]
      simp only [smul_eq_mul]
      rw [← hxy]; dsimp only [a, b]; ring
    rw [hexp] at hpos
    exact pos_of_mul_pos_right hpos (le_of_lt h00)
  exact ⟨hsym, h00, hdet⟩

/-- The `k = 1` quadratic `F₁(t; B, E₁, c₁, x, y) := det(B + E₁ + t Π) - c₁ det(B + t Π)`. -/
def F1 {d : ℕ} (B E₁ : Matrix (Fin d) (Fin d) ℝ) (c₁ : ℝ) (x y : Fin d → ℝ) (t : ℝ) : ℝ :=
  (B + E₁ + t • rank2 x y).det - c₁ * (B + t • rank2 x y).det

/-- The smaller root of `F₁(·; B, E₁, c₁, x, y)`. -/
noncomputable def a1Root {d : ℕ} (B E₁ : Matrix (Fin d) (Fin d) ℝ) (c₁ : ℝ) (x y : Fin d → ℝ) : ℝ :=
  let p₀ := (B + E₁).det - c₁ * B.det
  let p₁ := (B + E₁).det * (gram2 (B + E₁)⁻¹ x y 0 0 + gram2 (B + E₁)⁻¹ x y 1 1) -
            c₁ * B.det * (gram2 B⁻¹ x y 0 0 + gram2 B⁻¹ x y 1 1)
  let p₂ := (B + E₁).det * (gram2 (B + E₁)⁻¹ x y).det - c₁ * B.det * (gram2 B⁻¹ x y).det
  (-p₁ - Real.sqrt (p₁ ^ 2 - 4 * p₀ * p₂)) / (2 * p₂)

/-- **Core Lemma (Steps 1–4 of the 10-line proof)**:
For `B ≻ 0`, `E₁ = ∑ u_j u_jᵀ ≻ 0`, `c₁ ∈ (0, 1)`, linearly independent `x, y`, and any `v`:
1. `F₁(a₁(B); B, E₁) = 0`, and `F₁(t; B, E₁) ≥ 0` for all `t ≤ a₁(B)`.
2. `a₁(B + v vᵀ) ≤ a₁(B)`. -/
theorem a1Root_mono_rank1 {d m : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsSymPD B)
    (u : Fin m → Fin d → ℝ)
    (hE₁ : IsSymPD (∑ j : Fin m, Matrix.vecMulVec (u j) (u j)))
    {c₁ : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1)
    {x y : Fin d → ℝ} (hli : ∀ s₁ s₂ : ℝ, s₁ • x + s₂ • y = 0 → s₁ = 0 ∧ s₂ = 0)
    (v : Fin d → ℝ) :
    let E₁ := ∑ j : Fin m, Matrix.vecMulVec (u j) (u j)
    F1 B E₁ c₁ x y (a1Root B E₁ c₁ x y) = 0 ∧
    (∀ t : ℝ, t ≤ a1Root B E₁ c₁ x y → 0 ≤ F1 B E₁ c₁ x y t) ∧
    a1Root (B + Matrix.vecMulVec v v) E₁ c₁ x y ≤ a1Root B E₁ c₁ x y := by
  intro E₁
  have hE₁psd : IsSymPSD E₁ :=
    isSymPSD_sum Finset.univ _ fun j _ => isSymPSD_vecMulVec_self (u j)
  have hBE₁ : IsSymPD (B + E₁) := isSymPD_add_isSymPSD hB hE₁psd
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hB)
  have hBE₁u : IsUnit (B + E₁).det := isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hBE₁)
  set p₀ := (B + E₁).det - c₁ * B.det
  set p₁ := (B + E₁).det * (gram2 (B + E₁)⁻¹ x y 0 0 + gram2 (B + E₁)⁻¹ x y 1 1) -
            c₁ * B.det * (gram2 B⁻¹ x y 0 0 + gram2 B⁻¹ x y 1 1)
  set p₂ := (B + E₁).det * (gram2 (B + E₁)⁻¹ x y).det - c₁ * B.det * (gram2 B⁻¹ x y).det
  have hF1_eq : ∀ t : ℝ, F1 B E₁ c₁ x y t = p₀ + p₁ * t + p₂ * t ^ 2 := by
    intro t
    dsimp only [F1, p₀, p₁, p₂]
    rw [det_add_smul_rank2 (B + E₁) x y hBE₁u t, det_add_smul_rank2 B x y hBu t]
    ring
  have hU₁_pd := gram2_pd_of_linIndep (isSymPD_inv_pd hBE₁) hli
  have hU₀_pd := gram2_pd_of_linIndep (isSymPD_inv_pd hB) hli
  have hp₂_pos : 0 < p₂ := by
    have hmono := det_mul_gram2_det_le_add_sum_vecMulVec hB u x y
    have hterm_pos : 0 < B.det * (gram2 B⁻¹ x y).det :=
      mul_pos (isSymPD_det_pos hB) hU₀_pd.2.2
    dsimp only [p₂, E₁] at *
    nlinarith
  set U₁ := gram2 (B + E₁)⁻¹ x y
  set U₀ := gram2 B⁻¹ x y
  have hdiff_pd : IsSymPD (B⁻¹ - (B + E₁)⁻¹) := posDef_inv_sub_inv_pd hB hE₁
  have hdiff_form : ∀ s₁ s₂ : ℝ, (s₁ ≠ 0 ∨ s₂ ≠ 0) →
      0 < s₁ ^ 2 * (U₀ 0 0 - U₁ 0 0) + 2 * s₁ * s₂ * (U₀ 0 1 - U₁ 0 1) + s₂ ^ 2 * (U₀ 1 1 - U₁ 1 1) := by
    intro s₁ s₂ hne
    have hvne : s₁ • x + s₂ • y ≠ 0 := by
      intro h0; have := hli s₁ s₂ h0; rcases hne with h | h <;> [exact h this.1; exact h this.2]
    have hpos := hdiff_pd.2 (s₁ • x + s₂ • y) hvne
    have hexp : (s₁ • x + s₂ • y) ⬝ᵥ ((B⁻¹ - (B + E₁)⁻¹) *ᵥ (s₁ • x + s₂ • y)) =
        s₁ ^ 2 * (U₀ 0 0 - U₁ 0 0) + 2 * s₁ * s₂ * (U₀ 0 1 - U₁ 0 1) + s₂ ^ 2 * (U₀ 1 1 - U₁ 1 1) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
        add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul]
      simp only [smul_eq_mul, Matrix.sub_mulVec, dotProduct_sub]
      have h0 : y ⬝ᵥ (B⁻¹ *ᵥ x) = x ⬝ᵥ (B⁻¹ *ᵥ y) := hU₀_pd.1.symm
      have h1 : y ⬝ᵥ ((B + E₁)⁻¹ *ᵥ x) = x ⬝ᵥ ((B + E₁)⁻¹ *ᵥ y) := hU₁_pd.1.symm
      rw [h0, h1]
      simp only [U₀, U₁, gram2, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    linarith
  have hq2 := quad2_pos_of_loewner hU₁_pd.1 hU₀_pd.1 hU₁_pd.2.1 hU₁_pd.2.2 (fun s₁ s₂ => by
    by_cases h : s₁ = 0 ∧ s₂ = 0
    · rw [h.1, h.2]; simp
    · push Not at h
      exact le_of_lt (hdiff_form s₁ s₂ (by by_cases hs₁ : s₁ = 0; exact Or.inr (h hs₁); exact Or.inl hs₁)))
  set r₁ := (-(U₁ 0 0 + U₁ 1 1) - Real.sqrt ((U₁ 0 0 - U₁ 1 1) ^ 2 + 4 * (U₁ 0 1) ^ 2)) / (2 * U₁.det)
  have hr₁_F1_neg : F1 B E₁ c₁ x y r₁ < 0 := by
    dsimp only [F1]
    rw [det_add_smul_rank2 (B + E₁) x y hBE₁u r₁, det_add_smul_rank2 B x y hBu r₁]
    have h0 : 1 + r₁ * (U₁ 0 0 + U₁ 1 1) + r₁ ^ 2 * U₁.det = 0 := hq2.2.1
    have hpos_U₀ : 0 < 1 + r₁ * (U₀ 0 0 + U₀ 1 1) + r₁ ^ 2 * U₀.det := hq2.2.2.2 hdiff_form
    rw [show gram2 (B + E₁)⁻¹ x y = U₁ from rfl, show gram2 B⁻¹ x y = U₀ from rfl, h0, mul_zero,
      zero_sub]
    nlinarith [mul_pos (isSymPD_det_pos hB) hpos_U₀]
  have hdisc_pos : 0 < p₁ ^ 2 - 4 * p₀ * p₂ := by
    have hfr : p₀ + p₁ * r₁ + p₂ * r₁ ^ 2 < 0 := (hF1_eq r₁) ▸ hr₁_F1_neg
    have hsq : (2 * p₂ * r₁ + p₁) ^ 2 - (p₁ ^ 2 - 4 * p₀ * p₂) =
        4 * p₂ * (p₀ + p₁ * r₁ + p₂ * r₁ ^ 2) := by ring
    nlinarith [sq_nonneg (2 * p₂ * r₁ + p₁)]
  set a₁ := a1Root B E₁ c₁ x y
  set sp := Real.sqrt (p₁ ^ 2 - 4 * p₀ * p₂)
  have ha₁_def : a₁ = (-p₁ - sp) / (2 * p₂) := rfl
  have hsq_p : sp ^ 2 = p₁ ^ 2 - 4 * p₀ * p₂ := Real.sq_sqrt (le_of_lt hdisc_pos)
  have h2p₂_ne : 2 * p₂ ≠ 0 := by linarith
  have ha₁_root : F1 B E₁ c₁ x y a₁ = 0 := by
    rw [hF1_eq]
    have hmul : (2 * p₂) ^ 2 * (p₀ + p₁ * a₁ + p₂ * a₁ ^ 2) =
        p₂ * (sp ^ 2 - (p₁ ^ 2 - 4 * p₀ * p₂)) := by
      rw [ha₁_def]; field_simp [h2p₂_ne]; ring
    rw [hsq_p, sub_self, mul_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 h2p₂_ne)
  have hF1_nonneg_left : ∀ t : ℝ, t ≤ a₁ → 0 ≤ F1 B E₁ c₁ x y t := by
    intro t ht
    rw [hF1_eq]
    have hfac : 4 * p₂ * (p₀ + p₁ * t + p₂ * t ^ 2) =
        (2 * p₂ * t + p₁) ^ 2 - (p₁ ^ 2 - 4 * p₀ * p₂) := by ring
    have h1 : 2 * p₂ * a₁ = -p₁ - sp := by
      rw [ha₁_def]; field_simp [h2p₂_ne]
    have hle : 2 * p₂ * t + p₁ ≤ -sp := by nlinarith only [h1, ht, hp₂_pos]
    have hsp_nn : 0 ≤ sp := Real.sqrt_nonneg _
    have hsq_ge : sp ^ 2 ≤ (2 * p₂ * t + p₁) ^ 2 := by nlinarith only [hle, hsp_nn]
    nlinarith only [hfac, hsq_ge, hsq_p, hp₂_pos]
  have ha₁_lt_r₁ : a₁ < r₁ := by
    by_contra hge
    push Not at hge
    linarith [hF1_nonneg_left r₁ hge]
  -- Every partial sum `Mk + a₁ Π` (`k = 0, …, m`) has strictly positive determinant
  have hpartial_pos : ∀ k : ℕ, k ≤ m →
      0 < (B + a₁ • rank2 x y +
        ∑ j : Fin m, if (j : ℕ) < k then Matrix.vecMulVec (u j) (u j) else 0).det := by
    intro k hk
    let Mk := B + ∑ j : Fin m, if (j : ℕ) < k then Matrix.vecMulVec (u j) (u j) else 0
    have hMk : IsSymPD Mk := isSymPD_add_isSymPSD hB (isSymPSD_sum Finset.univ _ fun j _ => by
      split_ifs
      · exact isSymPSD_vecMulVec_self (u j)
      · exact ⟨Matrix.transpose_zero, fun _ => by simp⟩)
    have hrem : IsSymPSD (∑ j : Fin m, if (j : ℕ) < k then 0 else Matrix.vecMulVec (u j) (u j)) :=
      isSymPSD_sum Finset.univ _ fun j _ => by
        split_ifs
        · exact ⟨Matrix.transpose_zero, fun _ => by simp⟩
        · exact isSymPSD_vecMulVec_self (u j)
    have hsum_eq : Mk + (∑ j : Fin m, if (j : ℕ) < k then 0 else Matrix.vecMulVec (u j) (u j)) =
        B + E₁ := by
      dsimp only [Mk, E₁]; rw [add_assoc]; congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    have hinv_psd : IsSymPSD (Mk⁻¹ - (B + E₁)⁻¹) := by
      rw [← hsum_eq]; exact posDef_inv_sub_inv_psd hMk hrem
    have hUk_sym : (gram2 Mk⁻¹ x y) 0 1 = (gram2 Mk⁻¹ x y) 1 0 :=
      (gram2_pd_of_linIndep (isSymPD_inv_pd hMk) hli).1
    have hq2k := quad2_pos_of_loewner hU₁_pd.1 hUk_sym hU₁_pd.2.1 hU₁_pd.2.2 (fun s₁ s₂ => by
      have hnn := hinv_psd.2 (s₁ • x + s₂ • y)
      have hexp : (s₁ • x + s₂ • y) ⬝ᵥ ((Mk⁻¹ - (B + E₁)⁻¹) *ᵥ (s₁ • x + s₂ • y)) =
          s₁ ^ 2 * (gram2 Mk⁻¹ x y 0 0 - U₁ 0 0) + 2 * s₁ * s₂ * (gram2 Mk⁻¹ x y 0 1 - U₁ 0 1) +
            s₂ ^ 2 * (gram2 Mk⁻¹ x y 1 1 - U₁ 1 1) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
          add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
          smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul]
        simp only [smul_eq_mul, Matrix.sub_mulVec, dotProduct_sub]
        have hk0 : y ⬝ᵥ (Mk⁻¹ *ᵥ x) = x ⬝ᵥ (Mk⁻¹ *ᵥ y) := hUk_sym.symm
        have h1 : y ⬝ᵥ ((B + E₁)⁻¹ *ᵥ x) = x ⬝ᵥ ((B + E₁)⁻¹ *ᵥ y) := hU₁_pd.1.symm
        rw [hk0, h1]
        simp only [U₁, gram2, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      linarith)
    have hcomm : B + a₁ • rank2 x y +
        (∑ j : Fin m, if (j : ℕ) < k then Matrix.vecMulVec (u j) (u j) else 0) =
        Mk + a₁ • rank2 x y := by dsimp only [Mk]; abel
    rw [hcomm, det_add_smul_rank2 Mk x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hMk)) a₁]
    exact mul_pos (isSymPD_det_pos hMk) (hq2k.2.2.1 a₁ ha₁_lt_r₁)
  -- Telescoped Sherman–Morrison gives `(B + E₁ + a₁ Π)⁻¹ ⪯ (B + a₁ Π)⁻¹`
  have hBa₁_sym : (B + a₁ • rank2 x y).transpose = B + a₁ • rank2 x y := by
    rw [Matrix.transpose_add, hB.1, Matrix.transpose_smul, (isSymPSD_rank2 x y).1]
  have hsm_le := inv_sub_sum_rank1_le (B + a₁ • rank2 x y) u hBa₁_sym hpartial_pos v
  have hBa₁_pos : 0 < (B + a₁ • rank2 x y).det := by
    simpa using hpartial_pos 0 (Nat.zero_le m)
  have hBE₁a₁_pos : 0 < (B + E₁ + a₁ • rank2 x y).det := by
    have hm := hpartial_pos m le_rfl
    have hcomm : B + a₁ • rank2 x y + E₁ = B + E₁ + a₁ • rank2 x y := by abel
    rw [sum_lt_full, hcomm] at hm; exact hm
  have hBa₁_u : IsUnit (B + a₁ • rank2 x y).det := isUnit_iff_ne_zero.mpr (ne_of_gt hBa₁_pos)
  have hBE₁a₁_u : IsUnit (B + E₁ + a₁ • rank2 x y).det := isUnit_iff_ne_zero.mpr (ne_of_gt hBE₁a₁_pos)
  have hF1v_le : F1 (B + Matrix.vecMulVec v v) E₁ c₁ x y a₁ ≤ 0 := by
    dsimp only [F1]
    have hcomm1 : B + Matrix.vecMulVec v v + E₁ + a₁ • rank2 x y =
        (B + E₁ + a₁ • rank2 x y) + Matrix.vecMulVec v v := by abel
    have hcomm2 : B + Matrix.vecMulVec v v + a₁ • rank2 x y =
        (B + a₁ • rank2 x y) + Matrix.vecMulVec v v := by abel
    rw [hcomm1, hcomm2,
        det_add_vecMulVec_of_isUnit (B + E₁ + a₁ • rank2 x y) v v hBE₁a₁_u,
        det_add_vecMulVec_of_isUnit (B + a₁ • rank2 x y) v v hBa₁_u]
    have hdet_eq : (B + E₁ + a₁ • rank2 x y).det = c₁ * (B + a₁ • rank2 x y).det := by
      dsimp only [F1] at ha₁_root; linarith
    have hcomm3 : B + a₁ • rank2 x y + E₁ = B + E₁ + a₁ • rank2 x y := by abel
    rw [hcomm3] at hsm_le
    rw [hdet_eq]
    have hcoeff_pos : 0 < c₁ * (B + a₁ • rank2 x y).det := mul_pos hc₁0 hBa₁_pos
    nlinarith
  refine ⟨ha₁_root, hF1_nonneg_left, ?_⟩
  let B' := B + Matrix.vecMulVec v v
  have hB' : IsSymPD B' := isSymPD_add_isSymPSD hB (isSymPSD_vecMulVec_self v)
  have hB'E₁ : IsSymPD (B' + E₁) := isSymPD_add_isSymPSD hB' hE₁psd
  have hB'u : IsUnit B'.det := isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hB')
  have hB'E₁u : IsUnit (B' + E₁).det := isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hB'E₁)
  set q₀ := (B' + E₁).det - c₁ * B'.det
  set q₁ := (B' + E₁).det * (gram2 (B' + E₁)⁻¹ x y 0 0 + gram2 (B' + E₁)⁻¹ x y 1 1) -
            c₁ * B'.det * (gram2 B'⁻¹ x y 0 0 + gram2 B'⁻¹ x y 1 1)
  set q₂ := (B' + E₁).det * (gram2 (B' + E₁)⁻¹ x y).det - c₁ * B'.det * (gram2 B'⁻¹ x y).det
  have hq₂_pos : 0 < q₂ := by
    have hmono := det_mul_gram2_det_le_add_sum_vecMulVec hB' u x y
    have hU₀' := gram2_pd_of_linIndep (isSymPD_inv_pd hB') hli
    have hterm_pos : 0 < B'.det * (gram2 B'⁻¹ x y).det :=
      mul_pos (isSymPD_det_pos hB') hU₀'.2.2
    dsimp only [q₂, E₁] at *
    nlinarith only [hmono, hterm_pos, hc₁1]
  have hF1'_eq : q₀ + q₁ * a₁ + q₂ * a₁ ^ 2 ≤ 0 := by
    have heq : F1 B' E₁ c₁ x y a₁ = q₀ + q₁ * a₁ + q₂ * a₁ ^ 2 := by
      dsimp only [F1, q₀, q₁, q₂]
      rw [det_add_smul_rank2 (B' + E₁) x y hB'E₁u a₁, det_add_smul_rank2 B' x y hB'u a₁]
      ring
    linarith [hF1v_le]
  have hdisc'_nn : 0 ≤ q₁ ^ 2 - 4 * q₀ * q₂ := by
    have hsq : (2 * q₂ * a₁ + q₁) ^ 2 - (q₁ ^ 2 - 4 * q₀ * q₂) =
        4 * q₂ * (q₀ + q₁ * a₁ + q₂ * a₁ ^ 2) := by ring
    nlinarith only [sq_nonneg (2 * q₂ * a₁ + q₁), hsq, hq₂_pos, hF1'_eq]
  set sq := Real.sqrt (q₁ ^ 2 - 4 * q₀ * q₂)
  have hsq_q : sq ^ 2 = q₁ ^ 2 - 4 * q₀ * q₂ := Real.sq_sqrt hdisc'_nn
  have hsq_nn : 0 ≤ sq := Real.sqrt_nonneg _
  have hbound : -sq ≤ 2 * q₂ * a₁ + q₁ := by
    have hsq2 : (2 * q₂ * a₁ + q₁) ^ 2 ≤ sq ^ 2 := by
      have h1 : (2 * q₂ * a₁ + q₁) ^ 2 - (q₁ ^ 2 - 4 * q₀ * q₂) =
          4 * q₂ * (q₀ + q₁ * a₁ + q₂ * a₁ ^ 2) := by ring
      nlinarith only [h1, hsq_q, hq₂_pos, hF1'_eq]
    nlinarith only [hsq2, hsq_nn]
  change (-q₁ - sq) / (2 * q₂) ≤ a₁
  rw [div_le_iff₀ (by linarith only [hq₂_pos])]
  linarith only [hbound]

/-- **Multi-rank monotonicity of `a₁`**: `a₁(B + ∑ v_j v_jᵀ) ≤ a₁(B)`. -/
theorem a1Root_mono_sum_rank1 {d m₁ m₂ : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsSymPD B)
    (u : Fin m₁ → Fin d → ℝ)
    (hE₁ : IsSymPD (∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)))
    (v : Fin m₂ → Fin d → ℝ)
    {c₁ : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1)
    {x y : Fin d → ℝ} (hli : ∀ s₁ s₂ : ℝ, s₁ • x + s₂ • y = 0 → s₁ = 0 ∧ s₂ = 0) :
    let E₁ := ∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)
    let E₂ := ∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j)
    a1Root (B + E₂) E₁ c₁ x y ≤ a1Root B E₁ c₁ x y := by
  intro E₁ E₂
  suffices h : ∀ k : ℕ, k ≤ m₂ →
      a1Root (B + ∑ j : Fin m₂, if (j : ℕ) < k then Matrix.vecMulVec (v j) (v j) else 0) E₁ c₁ x y ≤
        a1Root B E₁ c₁ x y by
    simpa only [sum_lt_full] using h m₂ le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < m₂ := Nat.lt_of_succ_le hk
    let Bk := B + ∑ j : Fin m₂, if (j : ℕ) < k then Matrix.vecMulVec (v j) (v j) else 0
    have hBk : IsSymPD Bk := isSymPD_add_isSymPSD hB (isSymPSD_sum Finset.univ _ fun j _ => by
      split_ifs
      · exact isSymPSD_vecMulVec_self (v j)
      · exact ⟨Matrix.transpose_zero, fun _ => by simp⟩)
    rw [sum_lt_succ (fun j => Matrix.vecMulVec (v j) (v j)) hk_lt, ← add_assoc]
    exact le_trans (a1Root_mono_rank1 hBk u hE₁ hc₁0 hc₁1 hli (v ⟨k, hk_lt⟩)).2.2
      (ih (Nat.le_of_lt hk_lt))

/-- **Step 5 (Univariate ULC / Real-Rootedness of `F₂`)**:
`4 * p₀₀ * p₁₁ ≤ (p₁₀ + p₀₁)²`. -/
theorem F2_disc_nonneg {d m₁ m₂ : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsSymPD B)
    (u : Fin m₁ → Fin d → ℝ)
    (hE₁ : IsSymPD (∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)))
    (v : Fin m₂ → Fin d → ℝ)
    {c₁ c₂ : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1) (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ ≤ 1)
    {x y : Fin d → ℝ} (hli : ∀ s₁ s₂ : ℝ, s₁ • x + s₂ • y = 0 → s₁ = 0 ∧ s₂ = 0) :
    let E₁ := ∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)
    let E₂ := ∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j)
    let A11 := B + E₁ + E₂; let A10 := B + E₁; let A01 := B + E₂; let A00 := B
    let p₀₀ := A11.det - c₁ * A01.det - c₂ * A10.det + c₁ * c₂ * A00.det
    let trW := A11.det * (gram2 A11⁻¹ x y 0 0 + gram2 A11⁻¹ x y 1 1)
             - c₁ * A01.det * (gram2 A01⁻¹ x y 0 0 + gram2 A01⁻¹ x y 1 1)
             - c₂ * A10.det * (gram2 A10⁻¹ x y 0 0 + gram2 A10⁻¹ x y 1 1)
             + c₁ * c₂ * A00.det * (gram2 A00⁻¹ x y 0 0 + gram2 A00⁻¹ x y 1 1)
    let p₁₁ := A11.det * (gram2 A11⁻¹ x y).det
             - c₁ * A01.det * (gram2 A01⁻¹ x y).det
             - c₂ * A10.det * (gram2 A10⁻¹ x y).det
             + c₁ * c₂ * A00.det * (gram2 A00⁻¹ x y).det
    4 * p₀₀ * p₁₁ ≤ trW ^ 2 := by
  intro E₁ E₂ A11 A10 A01 A00 p₀₀ trW p₁₁
  have hE₁psd : IsSymPSD E₁ := isSymPSD_sum Finset.univ _ fun i _ => isSymPSD_vecMulVec_self (u i)
  have hE₂psd : IsSymPSD E₂ := isSymPSD_sum Finset.univ _ fun j _ => isSymPSD_vecMulVec_self (v j)
  have hA10 : IsSymPD A10 := isSymPD_add_isSymPSD hB hE₁psd
  have hA01 : IsSymPD A01 := isSymPD_add_isSymPSD hB hE₂psd
  have hA11 : IsSymPD A11 := isSymPD_add_isSymPSD hA10 hE₂psd
  have hp₀₀_nn : 0 ≤ p₀₀ := by
    have hsm := det_supermod hB u v
    have hdet1 := det_le_det_add_sum_vecMulVec hB u
    have hdet2 := det_le_det_add_sum_vecMulVec hB v
    have hBpos : 0 < B.det := isSymPD_det_pos hB
    have hdecomp : p₀₀ = (A11.det - A10.det - A01.det + A00.det) +
        (1 - c₁) * (A01.det - A00.det) + (1 - c₂) * (A10.det - A00.det) +
        (1 - c₁) * (1 - c₂) * A00.det := by dsimp only [p₀₀]; ring
    rw [hdecomp]
    nlinarith [mul_nonneg (show 0 ≤ 1 - c₁ by linarith) (sub_nonneg.mpr hdet2),
      mul_nonneg (show 0 ≤ 1 - c₂ by linarith) (sub_nonneg.mpr hdet1),
      mul_nonneg (mul_nonneg (show 0 ≤ 1 - c₁ by linarith) (show 0 ≤ 1 - c₂ by linarith)) (le_of_lt hBpos)]
  by_cases hp₁₁ : p₁₁ ≤ 0
  · nlinarith [sq_nonneg trW]
  · push Not at hp₁₁
    set t₀ := a1Root (B + E₂) E₁ c₁ x y
    have hmono := a1Root_mono_sum_rank1 hB u hE₁ v hc₁0 hc₁1 hli
    have hbot := a1Root_mono_rank1 hB u hE₁ hc₁0 hc₁1 hli 0
    have htop := a1Root_mono_rank1 hA01 u hE₁ hc₁0 hc₁1 hli 0
    have hF2_le : F1 (B + E₂) E₁ c₁ x y t₀ - c₂ * F1 B E₁ c₁ x y t₀ ≤ 0 := by
      have h0 : F1 (B + E₂) E₁ c₁ x y t₀ = 0 := htop.1
      have hnn : 0 ≤ F1 B E₁ c₁ x y t₀ := hbot.2.1 t₀ hmono
      nlinarith
    have hF2_eq : F1 (B + E₂) E₁ c₁ x y t₀ - c₂ * F1 B E₁ c₁ x y t₀ =
        p₀₀ + trW * t₀ + p₁₁ * t₀ ^ 2 := by
      dsimp only [F1, p₀₀, trW, p₁₁, A11, A10, A01, A00]
      have hcomm : B + E₂ + E₁ = B + E₁ + E₂ := by abel
      rw [hcomm,
        det_add_smul_rank2 (B + E₁ + E₂) x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hA11)) t₀,
        det_add_smul_rank2 (B + E₂) x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hA01)) t₀,
        det_add_smul_rank2 (B + E₁) x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hA10)) t₀,
        det_add_smul_rank2 B x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hB)) t₀]
      ring
    rw [hF2_eq] at hF2_le
    have hsq : (2 * p₁₁ * t₀ + trW) ^ 2 - (trW ^ 2 - 4 * p₀₀ * p₁₁) =
        4 * p₁₁ * (p₀₀ + trW * t₀ + p₁₁ * t₀ ^ 2) := by ring
    nlinarith [sq_nonneg (2 * p₁₁ * t₀ + trW)]

/-! ## Part 4: `2 × 2` Cholesky Lift, Arbitrary-Rank `RR₂` & Goldman's Theorem 3 -/

/-- **Step 6 (`2 × 2` Cholesky lift — Stronger Determinant Inequality `p₀₀ * p₁₁ ≤ det(W₂)`)**:
For `B ≻ 0`, `E₁ = ∑ u_i u_iᵀ ≻ 0`, `E₂ = ∑ v_j v_jᵀ`, `c₁, c₂ ∈ (0, 1)`, and ANY `x, y ∈ ℝᵈ`,
`p₀₀ * p₁₁ ≤ det(W₂)`. -/
theorem det_two_blocks_detW2_strict {d m₁ m₂ : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsSymPD B)
    (u : Fin m₁ → Fin d → ℝ)
    (hE₁ : IsSymPD (∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)))
    (v : Fin m₂ → Fin d → ℝ)
    {c₁ c₂ : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1) (hc₂0 : 0 < c₂) (hc₂1 : c₂ < 1)
    (x y : Fin d → ℝ) :
    let E₁ := ∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)
    let E₂ := ∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j)
    let A11 := B + E₁ + E₂; let A10 := B + E₁; let A01 := B + E₂; let A00 := B
    let W := A11.det • A11⁻¹ - (c₁ * A01.det) • A01⁻¹ - (c₂ * A10.det) • A10⁻¹ +
             (c₁ * c₂ * A00.det) • A00⁻¹
    let p₀₀ := A11.det - c₁ * A01.det - c₂ * A10.det + c₁ * c₂ * A00.det
    let p₁₁ := A11.det * (gram2 A11⁻¹ x y).det
             - c₁ * A01.det * (gram2 A01⁻¹ x y).det
             - c₂ * A10.det * (gram2 A10⁻¹ x y).det
             + c₁ * c₂ * A00.det * (gram2 A00⁻¹ x y).det
    p₀₀ * p₁₁ ≤ (gram2 W x y).det := by
  intro E₁ E₂ A11 A10 A01 A00 W p₀₀ p₁₁
  have hE₁psd : IsSymPSD E₁ := isSymPSD_sum Finset.univ _ fun i _ => isSymPSD_vecMulVec_self (u i)
  have hE₂psd : IsSymPSD E₂ := isSymPSD_sum Finset.univ _ fun j _ => isSymPSD_vecMulVec_self (v j)
  have hA10 : IsSymPD A10 := isSymPD_add_isSymPSD hB hE₁psd
  have hA01 : IsSymPD A01 := isSymPD_add_isSymPSD hB hE₂psd
  have hA11 : IsSymPD A11 := isSymPD_add_isSymPSD hA10 hE₂psd
  have hW_pd : IsSymPD W := by
    have hsym : W.transpose = W := by
      dsimp only [W, A00]
      simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
        (isSymPD_inv_psd hA11).1, (isSymPD_inv_psd hA01).1,
        (isSymPD_inv_psd hA10).1, (isSymPD_inv_psd hB).1]
    refine ⟨hsym, fun z hz => ?_⟩
    have hsm := det_mul_quad_supermod hB u v z
    have hf1 := det_mul_quad_le_add_sum_vecMulVec hB u z
    have hf2 := det_mul_quad_le_add_sum_vecMulVec hB v z
    have hexp : z ⬝ᵥ (W *ᵥ z) =
        A11.det * (z ⬝ᵥ (A11⁻¹ *ᵥ z)) - c₁ * (A01.det * (z ⬝ᵥ (A01⁻¹ *ᵥ z))) -
        c₂ * (A10.det * (z ⬝ᵥ (A10⁻¹ *ᵥ z))) + c₁ * c₂ * (A00.det * (z ⬝ᵥ (A00⁻¹ *ᵥ z))) := by
      dsimp only [W]
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring
    rw [hexp]
    have hB_z_pos : 0 < B.det * (z ⬝ᵥ (B⁻¹ *ᵥ z)) :=
      mul_pos (isSymPD_det_pos hB) ((isSymPD_inv_pd hB).2 z hz)
    have hdecomp : A11.det * (z ⬝ᵥ (A11⁻¹ *ᵥ z)) - c₁ * (A01.det * (z ⬝ᵥ (A01⁻¹ *ᵥ z))) -
        c₂ * (A10.det * (z ⬝ᵥ (A10⁻¹ *ᵥ z))) + c₁ * c₂ * (A00.det * (z ⬝ᵥ (A00⁻¹ *ᵥ z))) =
        (A11.det * (z ⬝ᵥ (A11⁻¹ *ᵥ z)) - A10.det * (z ⬝ᵥ (A10⁻¹ *ᵥ z)) -
          A01.det * (z ⬝ᵥ (A01⁻¹ *ᵥ z)) + A00.det * (z ⬝ᵥ (A00⁻¹ *ᵥ z))) +
        (1 - c₁) * (A01.det * (z ⬝ᵥ (A01⁻¹ *ᵥ z)) - A00.det * (z ⬝ᵥ (A00⁻¹ *ᵥ z))) +
        (1 - c₂) * (A10.det * (z ⬝ᵥ (A10⁻¹ *ᵥ z)) - A00.det * (z ⬝ᵥ (A00⁻¹ *ᵥ z))) +
        (1 - c₁) * (1 - c₂) * (A00.det * (z ⬝ᵥ (A00⁻¹ *ᵥ z))) := by ring
    rw [hdecomp]
    have h1 : 0 ≤ (1 - c₁) * (A01.det * (z ⬝ᵥ (A01⁻¹ *ᵥ z)) - A00.det * (z ⬝ᵥ (A00⁻¹ *ᵥ z))) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hf2)
    have h2 : 0 ≤ (1 - c₂) * (A10.det * (z ⬝ᵥ (A10⁻¹ *ᵥ z)) - A00.det * (z ⬝ᵥ (A00⁻¹ *ᵥ z))) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hf1)
    have h3 : 0 < (1 - c₁) * (1 - c₂) * (A00.det * (z ⬝ᵥ (A00⁻¹ *ᵥ z))) :=
      mul_pos (mul_pos (by linarith) (by linarith)) hB_z_pos
    linarith
  by_cases hli : ∀ s₁ s₂ : ℝ, s₁ • x + s₂ • y = 0 → s₁ = 0 ∧ s₂ = 0
  · have hGW := gram2_pd_of_linIndep hW_pd hli
    set a := (gram2 W x y) 0 0
    set b := (gram2 W x y) 0 1
    set c := (gram2 W x y) 1 1
    set D := (gram2 W x y).det
    have ha_pos : 0 < a := hGW.2.1
    have hD_pos : 0 < D := hGW.2.2
    have hD_eq : D = a * c - b ^ 2 := by
      dsimp only [D, a, b, c]; rw [Matrix.det_fin_two, ← hGW.1]; ring
    let x' := Real.sqrt D • x
    let y' := (-b) • x + a • y
    have hli' : ∀ s₁ s₂ : ℝ, s₁ • x' + s₂ • y' = 0 → s₁ = 0 ∧ s₂ = 0 := by
      intro s₁ s₂ h0
      have hcomb : (s₁ * Real.sqrt D - s₂ * b) • x + (s₂ * a) • y = 0 := by
        ext i; have hi := congrFun h0 i
        simp only [x', y', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        linarith
      have hxy0 := hli _ _ hcomb
      have hs₂ : s₂ = 0 := (mul_eq_zero.mp hxy0.2).resolve_right (ne_of_gt ha_pos)
      have hs₁ : s₁ = 0 := by
        rw [hs₂, zero_mul, sub_zero] at hxy0
        exact (mul_eq_zero.mp hxy0.1).resolve_right (ne_of_gt (Real.sqrt_pos.mpr hD_pos))
      exact ⟨hs₁, hs₂⟩
    have hdisc := F2_disc_nonneg hB u hE₁ v hc₁0 hc₁1 (le_of_lt hc₂0) (le_of_lt hc₂1) hli'
    have hdet_scale : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.transpose = M →
        (gram2 M x' y').det = (a * Real.sqrt D) ^ 2 * (gram2 M x y).det := by
      intro M hMsym
      simp only [gram2_det, x', y', Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have hsymM : y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMsym, dotProduct_comm]
      rw [hsymM]; ring
    have htr_eq : A11.det * (gram2 A11⁻¹ x' y' 0 0 + gram2 A11⁻¹ x' y' 1 1)
        - c₁ * A01.det * (gram2 A01⁻¹ x' y' 0 0 + gram2 A01⁻¹ x' y' 1 1)
        - c₂ * A10.det * (gram2 A10⁻¹ x' y' 0 0 + gram2 A10⁻¹ x' y' 1 1)
        + c₁ * c₂ * A00.det * (gram2 A00⁻¹ x' y' 0 0 + gram2 A00⁻¹ x' y' 1 1) =
        2 * a * D := by
      have htrW : x' ⬝ᵥ (W *ᵥ x') + y' ⬝ᵥ (W *ᵥ y') =
          A11.det * (gram2 A11⁻¹ x' y' 0 0 + gram2 A11⁻¹ x' y' 1 1)
          - c₁ * A01.det * (gram2 A01⁻¹ x' y' 0 0 + gram2 A01⁻¹ x' y' 1 1)
          - c₂ * A10.det * (gram2 A10⁻¹ x' y' 0 0 + gram2 A10⁻¹ x' y' 1 1)
          + c₁ * c₂ * A00.det * (gram2 A00⁻¹ x' y' 0 0 + gram2 A00⁻¹ x' y' 1 1) := by
        dsimp only [W, gram2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
          dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        ring
      rw [← htrW]
      simp only [x', y', Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have hsymW : y ⬝ᵥ (W *ᵥ x) = b := hGW.1.symm
      have ha_eq : x ⬝ᵥ (W *ᵥ x) = a := rfl
      have hb_eq : x ⬝ᵥ (W *ᵥ y) = b := rfl
      have hc_eq : y ⬝ᵥ (W *ᵥ y) = c := rfl
      have hsqD : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt (le_of_lt hD_pos)
      rw [hsymW, ha_eq, hb_eq, hc_eq]
      linear_combination a * hsqD - a * hD_eq
    have hp11_eq : A11.det * (gram2 A11⁻¹ x' y').det
        - c₁ * A01.det * (gram2 A01⁻¹ x' y').det
        - c₂ * A10.det * (gram2 A10⁻¹ x' y').det
        + c₁ * c₂ * A00.det * (gram2 A00⁻¹ x' y').det = (a ^ 2 * D) * p₁₁ := by
      rw [hdet_scale A11⁻¹ (isSymPD_inv_psd hA11).1,
          hdet_scale A01⁻¹ (isSymPD_inv_psd hA01).1,
          hdet_scale A10⁻¹ (isSymPD_inv_psd hA10).1,
          hdet_scale A00⁻¹ (isSymPD_inv_psd hB).1]
      have hsq : (a * Real.sqrt D) ^ 2 = a ^ 2 * D := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hD_pos)]
      rw [hsq]; dsimp only [p₁₁]; ring
    dsimp only at hdisc
    rw [htr_eq, hp11_eq] at hdisc
    have hfac_pos : 0 < 4 * a ^ 2 * D := by positivity
    nlinarith
  · push Not at hli
    obtain ⟨s₁, s₂, hcomb, hne⟩ := hli
    have hdet0 : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.transpose = M → (gram2 M x y).det = 0 := by
      intro M hMsym
      rw [gram2_det]
      have hsymM : y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMsym, dotProduct_comm]
      rw [hsymM]
      by_cases hs₁ : s₁ = 0
      · have hs₂ : s₂ ≠ 0 := hne hs₁
        have hy : y = 0 := by
          ext i; have hi := congrFun hcomb i
          simp only [hs₁, zero_smul, zero_add, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
          exact (mul_eq_zero.mp hi).resolve_left hs₂
        simp [hy]
      · have hx : x = (-(s₂ / s₁)) • y := by
          ext i; have hi := congrFun hcomb i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
          have hdiv : -(s₂ / s₁) * y i = -(s₂ * y i) / s₁ := by ring
          rw [hdiv, eq_div_iff hs₁]
          linarith
        rw [hx]
        simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
    rw [hdet0 W hW_pd.1,
        show p₁₁ = 0 by
          dsimp only [p₁₁]
          rw [hdet0 A11⁻¹ (isSymPD_inv_psd hA11).1,
              hdet0 A01⁻¹ (isSymPD_inv_psd hA01).1,
              hdet0 A10⁻¹ (isSymPD_inv_psd hA10).1,
              hdet0 A00⁻¹ (isSymPD_inv_psd hB).1]; ring,
        mul_zero]

/-- **Pairwise rank-1 `RR₂` for two non-commuting blocks (`α₁, α₂ ∈ (0, 1)`)**:
immediate corollary of `det_two_blocks_detW2_strict` since `det(W₂) = p₁₀ p₀₁ - W₁₂² ≤ p₁₀ p₀₁`. -/
theorem det_two_blocks_rank1_rr2_strict {d m₁ m₂ : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsSymPD B)
    (u : Fin m₁ → Fin d → ℝ)
    (hE₁ : IsSymPD (∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)))
    (v : Fin m₂ → Fin d → ℝ)
    {c₁ c₂ : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1) (hc₂0 : 0 < c₂) (hc₂1 : c₂ < 1)
    (x y : Fin d → ℝ) :
    let E₁ := ∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)
    let E₂ := ∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j)
    let A11 := B + E₁ + E₂; let A10 := B + E₁; let A01 := B + E₂; let A00 := B
    let W := A11.det • A11⁻¹ - (c₁ * A01.det) • A01⁻¹ - (c₂ * A10.det) • A10⁻¹ +
             (c₁ * c₂ * A00.det) • A00⁻¹
    let p₀₀ := A11.det - c₁ * A01.det - c₂ * A10.det + c₁ * c₂ * A00.det
    let p₁₁ := A11.det * (gram2 A11⁻¹ x y).det
             - c₁ * A01.det * (gram2 A01⁻¹ x y).det
             - c₂ * A10.det * (gram2 A10⁻¹ x y).det
             + c₁ * c₂ * A00.det * (gram2 A00⁻¹ x y).det
    p₀₀ * p₁₁ ≤ (x ⬝ᵥ (W *ᵥ x)) * (y ⬝ᵥ (W *ᵥ y)) := by
  intro E₁ E₂ A11 A10 A01 A00 W p₀₀ p₁₁
  have h : p₀₀ * p₁₁ ≤ (gram2 W x y).det :=
    det_two_blocks_detW2_strict hB u hE₁ v hc₁0 hc₁1 hc₂0 hc₂1 x y
  have hE₁psd : IsSymPSD E₁ := isSymPSD_sum Finset.univ _ fun i _ => isSymPSD_vecMulVec_self (u i)
  have hE₂psd : IsSymPSD E₂ := isSymPSD_sum Finset.univ _ fun j _ => isSymPSD_vecMulVec_self (v j)
  have hWsym : W.transpose = W := by
    dsimp only [W, A11, A10, A01, A00]
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
      (isSymPD_inv_psd (isSymPD_add_isSymPSD (isSymPD_add_isSymPSD hB hE₁psd) hE₂psd)).1,
      (isSymPD_inv_psd (isSymPD_add_isSymPSD hB hE₂psd)).1,
      (isSymPD_inv_psd (isSymPD_add_isSymPSD hB hE₁psd)).1,
      (isSymPD_inv_psd hB).1]
  have hxy : y ⬝ᵥ (W *ᵥ x) = x ⬝ᵥ (W *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hWsym, dotProduct_comm]
  rw [gram2_det, hxy] at h
  nlinarith [sq_nonneg (x ⬝ᵥ (W *ᵥ y))]

/-- **Arbitrary-rank two-block `RR₂` (strict PD & interior `c₁, c₂ ∈ (0, 1)`)**:
summing `det_two_blocks_rank1_rr2_strict` over all row pairs `(i, j)` of `X_u, X_v`. -/
theorem det_two_blocks_matrix_rr2_strict {d m₁ m₂ : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsSymPD B)
    (u : Fin m₁ → Fin d → ℝ)
    (hE₁ : IsSymPD (∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)))
    (v : Fin m₂ → Fin d → ℝ)
    {c₁ c₂ : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1) (hc₂0 : 0 < c₂) (hc₂1 : c₂ < 1)
    (Xu Xv : Matrix (Fin d) (Fin d) ℝ) :
    let E₁ := ∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)
    let E₂ := ∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j)
    let A11 := B + E₁ + E₂; let A10 := B + E₁; let A01 := B + E₂; let A00 := B
    let Au := Xu.transpose * Xu; let Av := Xv.transpose * Xv
    let p₀₀ := A11.det - c₁ * A01.det - c₂ * A10.det + c₁ * c₂ * A00.det
    let p₁₀ := A11.det * (A11⁻¹ * Au).trace - c₁ * A01.det * (A01⁻¹ * Au).trace
             - c₂ * A10.det * (A10⁻¹ * Au).trace + c₁ * c₂ * A00.det * (A00⁻¹ * Au).trace
    let p₀₁ := A11.det * (A11⁻¹ * Av).trace - c₁ * A01.det * (A01⁻¹ * Av).trace
             - c₂ * A10.det * (A10⁻¹ * Av).trace + c₁ * c₂ * A00.det * (A00⁻¹ * Av).trace
    let p₁₁ := A11.det * ((A11⁻¹ * Au).trace * (A11⁻¹ * Av).trace - (A11⁻¹ * Au * (A11⁻¹ * Av)).trace)
             - c₁ * A01.det * ((A01⁻¹ * Au).trace * (A01⁻¹ * Av).trace - (A01⁻¹ * Au * (A01⁻¹ * Av)).trace)
             - c₂ * A10.det * ((A10⁻¹ * Au).trace * (A10⁻¹ * Av).trace - (A10⁻¹ * Au * (A10⁻¹ * Av)).trace)
             + c₁ * c₂ * A00.det * ((A00⁻¹ * Au).trace * (A00⁻¹ * Av).trace - (A00⁻¹ * Au * (A00⁻¹ * Av)).trace)
    p₀₀ * p₁₁ ≤ p₁₀ * p₀₁ := by
  intro E₁ E₂ A11 A10 A01 A00 Au Av p₀₀ p₁₀ p₀₁ p₁₁
  have hE₁psd : IsSymPSD E₁ := isSymPSD_sum Finset.univ _ fun i _ => isSymPSD_vecMulVec_self (u i)
  have hE₂psd : IsSymPSD E₂ := isSymPSD_sum Finset.univ _ fun j _ => isSymPSD_vecMulVec_self (v j)
  have hA10 : IsSymPD A10 := isSymPD_add_isSymPSD hB hE₁psd
  have hA01 : IsSymPD A01 := isSymPD_add_isSymPSD hB hE₂psd
  have hA11 : IsSymPD A11 := isSymPD_add_isSymPSD hA10 hE₂psd
  let W := A11.det • A11⁻¹ - (c₁ * A01.det) • A01⁻¹ - (c₂ * A10.det) • A10⁻¹ +
           (c₁ * c₂ * A00.det) • A00⁻¹
  have hp10 : p₁₀ = ∑ i : Fin d, Xu i ⬝ᵥ (W *ᵥ Xu i) := by
    dsimp only [p₁₀, Au, W]
    rw [trace_mul_transpose_mul_self A11⁻¹ Xu, trace_mul_transpose_mul_self A01⁻¹ Xu,
        trace_mul_transpose_mul_self A10⁻¹ Xu, trace_mul_transpose_mul_self A00⁻¹ Xu]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, mul_assoc]
  have hp01 : p₀₁ = ∑ j : Fin d, Xv j ⬝ᵥ (W *ᵥ Xv j) := by
    dsimp only [p₀₁, Av, W]
    rw [trace_mul_transpose_mul_self A11⁻¹ Xv, trace_mul_transpose_mul_self A01⁻¹ Xv,
        trace_mul_transpose_mul_self A10⁻¹ Xv, trace_mul_transpose_mul_self A00⁻¹ Xv]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, mul_assoc]
  have hp11 : p₁₁ = ∑ i : Fin d, ∑ j : Fin d,
      (A11.det * (gram2 A11⁻¹ (Xu i) (Xv j)).det
       - c₁ * A01.det * (gram2 A01⁻¹ (Xu i) (Xv j)).det
       - c₂ * A10.det * (gram2 A10⁻¹ (Xu i) (Xv j)).det
       + c₁ * c₂ * A00.det * (gram2 A00⁻¹ (Xu i) (Xv j)).det) := by
    dsimp only [p₁₁, Au, Av, A00]
    rw [trace2_gram2_eq (isSymPD_inv_psd hA11).1 Xu Xv,
        trace2_gram2_eq (isSymPD_inv_psd hA01).1 Xu Xv,
        trace2_gram2_eq (isSymPD_inv_psd hA10).1 Xu Xv,
        trace2_gram2_eq (isSymPD_inv_psd hB).1 Xu Xv]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, mul_assoc]
  rw [hp10, hp01, hp11, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  exact det_two_blocks_rank1_rr2_strict hB u hE₁ v hc₁0 hc₁1 hc₂0 hc₂1 (Xu i) (Xv j)

/-- **MAIN THEOREM — All-Degree (`d ≥ 1`), All-`n`, Arbitrary-Rank Two-Block Non-Pólya–Schur `RR₂`
(Goldman's Theorem 3 + Arbitrary Background + Arbitrary-Rank Blocks + Full `PF₂` Square `[0, 1]²`)**:
For ANY degree `d`, ANY number of blocks `n`, ANY `X : Fin n → Matrix (Fin d) (Fin d) ℝ`
(encoding arbitrary `d × d` PSD matrices `A_j = X_jᵀ X_j`), ANY blocks `u, v, r₁, r₂`,
ANY surviving background subset `S : Finset (Fin n)`, and ANY weights `α₁, α₂ ∈ [0, 1]`
(including the non-Pólya–Schur simultaneous lower cutoff `|T ∩ R₁| ≥ 1 ∧ |T ∩ R₂| ≥ 1` at
`α₁ = α₂ = 0`), the bivariate generating polynomial
`P_{α₁, α₂}(x, y) := det(x A_u + y A_v + A_{r₁} + A_{r₂} + B)`
`  - (1 - α₁) det(x A_u + y A_v + A_{r₂} + B)`
`  - (1 - α₂) det(x A_u + y A_v + A_{r₁} + B)`
`  + (1 - α₁)(1 - α₂) det(x A_u + y A_v + B)`
satisfies the `RR₂` inequality
`[x⁰ y⁰] P * [x¹ y¹] P ≤ [x¹ y⁰] P * [x⁰ y¹] P`. -/
theorem det_all_deg_two_blocks_lower_cutoff_rr2 {d n : ℕ}
    (X : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (u v r₁ r₂ : Fin n) (S : Finset (Fin n))
    {α₁ α₂ : ℝ} (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) :
    let Au := (X u).transpose * X u
    let Av := (X v).transpose * X v
    let E₁ := (X r₁).transpose * X r₁
    let E₂ := (X r₂).transpose * X r₂
    let B := ∑ k ∈ S, (X k).transpose * X k
    let c₁ := 1 - α₁
    let c₂ := 1 - α₂
    let P := detBivar (B + E₁ + E₂) Au Av
           - Polynomial.C (Polynomial.C c₁) * detBivar (B + E₂) Au Av
           - Polynomial.C (Polynomial.C c₂) * detBivar (B + E₁) Au Av
           + Polynomial.C (Polynomial.C (c₁ * c₂)) * detBivar B Au Av
    bivarCoeff P 0 0 * bivarCoeff P 1 1 ≤ bivarCoeff P 1 0 * bivarCoeff P 0 1 := by
  intro Au Av E₁ E₂ B c₁ c₂ P
  have hBpsd : IsSymPSD B := isSymPSD_sum S _ fun k _ => isSymPSD_transpose_mul_self (X k)
  have hE₁psd : IsSymPSD E₁ := isSymPSD_transpose_mul_self (X r₁)
  have hE₂psd : IsSymPSD E₂ := isSymPSD_transpose_mul_self (X r₂)
  let c1e (ε : ℝ) : ℝ := (1 - ε) * c₁ + ε / 2
  let c2e (ε : ℝ) : ℝ := (1 - ε) * c₂ + ε / 2
  let P_eps (ε : ℝ) : Polynomial (Polynomial ℝ) :=
    detBivar ((B + E₁ + E₂) + (2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ)) Au Av
    - Polynomial.C (Polynomial.C (c1e ε)) *
        detBivar ((B + E₂) + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) Au Av
    - Polynomial.C (Polynomial.C (c2e ε)) *
        detBivar ((B + E₁) + (2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ)) Au Av
    + Polynomial.C (Polynomial.C (c1e ε * c2e ε)) *
        detBivar (B + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) Au Av
  have hcoeff_eps (ε : ℝ) (i j : ℕ) :
      bivarCoeff (P_eps ε) i j =
      bivarCoeff (detBivar ((B + E₁ + E₂) + (2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ)) Au Av) i j
      - c1e ε * bivarCoeff (detBivar ((B + E₂) + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) Au Av) i j
      - c2e ε * bivarCoeff (detBivar ((B + E₁) + (2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ)) Au Av) i j
      + c1e ε * c2e ε * bivarCoeff (detBivar (B + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) Au Av) i j := by
    simp only [P_eps, bivarCoeff, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  have hcont_c1 : Continuous c1e := by dsimp only [c1e]; fun_prop
  have hcont_c2 : Continuous c2e := by dsimp only [c2e]; fun_prop
  have hcont_2x : Continuous (fun ε : ℝ => (2 : ℝ) * ε) := by fun_prop
  have hcont (i j : ℕ) : Continuous (fun ε : ℝ => bivarCoeff (P_eps ε) i j) := by
    simp_rw [hcoeff_eps]
    have h1 := (continuous_bivarCoeff_detBivar (B + E₁ + E₂) Au Av i j).comp hcont_2x
    have h2 := continuous_bivarCoeff_detBivar (B + E₂) Au Av i j
    have h3 := (continuous_bivarCoeff_detBivar (B + E₁) Au Av i j).comp hcont_2x
    have h4 := continuous_bivarCoeff_detBivar B Au Av i j
    exact ((h1.sub (hcont_c1.mul h2)).sub (hcont_c2.mul h3)).add ((hcont_c1.mul hcont_c2).mul h4)
  have hL : Filter.Tendsto (fun ε => bivarCoeff (P_eps ε) 0 0 * bivarCoeff (P_eps ε) 1 1)
      (nhdsWithin 0 (Set.Ioo 0 1))
      (nhds (bivarCoeff (P_eps 0) 0 0 * bivarCoeff (P_eps 0) 1 1)) :=
    ((hcont 0 0).mul (hcont 1 1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hR : Filter.Tendsto (fun ε => bivarCoeff (P_eps ε) 1 0 * bivarCoeff (P_eps ε) 0 1)
      (nhdsWithin 0 (Set.Ioo 0 1))
      (nhds (bivarCoeff (P_eps 0) 1 0 * bivarCoeff (P_eps 0) 0 1)) :=
    ((hcont 1 0).mul (hcont 0 1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioo 0 1),
      bivarCoeff (P_eps ε) 0 0 * bivarCoeff (P_eps ε) 1 1 ≤
        bivarCoeff (P_eps ε) 1 0 * bivarCoeff (P_eps ε) 0 1 := by
    filter_upwards [self_mem_nhdsWithin] with ε ⟨hε0, hε1⟩
    have hc1e0 : 0 < c1e ε := by dsimp only [c1e, c₁]; nlinarith
    have hc1e1 : c1e ε < 1 := by dsimp only [c1e, c₁]; nlinarith
    have hc2e0 : 0 < c2e ε := by dsimp only [c2e, c₂]; nlinarith
    have hc2e1 : c2e ε < 1 := by dsimp only [c2e, c₂]; nlinarith
    let Bε := B + ε • (1 : Matrix (Fin d) (Fin d) ℝ)
    let E₁ε := E₁ + ε • (1 : Matrix (Fin d) (Fin d) ℝ)
    have hBε : IsSymPD Bε := isSymPD_add_smul_one hBpsd hε0
    have hE₁ε : IsSymPD E₁ε := isSymPD_add_smul_one hE₁psd hε0
    let uVec : Fin (d + d) → Fin d → ℝ :=
      Fin.append (fun i => X r₁ i) (fun i => Pi.single i (Real.sqrt ε))
    have hE₁ε_sum : ∑ i : Fin (d + d), Matrix.vecMulVec (uVec i) (uVec i) = E₁ε := by
      rw [Fin.sum_univ_add]
      have h1 : (∑ i : Fin d, Matrix.vecMulVec (uVec (Fin.castAdd d i)) (uVec (Fin.castAdd d i))) = E₁ := by
        simp only [uVec, Fin.append_left, E₁, transpose_mul_self_eq_sum_vecMulVec]
      have h2 : (∑ i : Fin d, Matrix.vecMulVec (uVec (Fin.natAdd d i)) (uVec (Fin.natAdd d i))) =
          ε • (1 : Matrix (Fin d) (Fin d) ℝ) := by
        simp only [uVec, Fin.append_right, smul_one_eq_sum_vecMulVec (le_of_lt hε0)]
      rw [h1, h2]
    have hE₂_sum : ∑ j : Fin d, Matrix.vecMulVec (X r₂ j) (X r₂ j) = E₂ :=
      (transpose_mul_self_eq_sum_vecMulVec (X r₂)).symm
    have hrr2 := det_two_blocks_matrix_rr2_strict hBε uVec (hE₁ε_sum.symm ▸ hE₁ε) (fun j => X r₂ j)
      hc1e0 hc1e1 hc2e0 hc2e1 (X u) (X v)
    dsimp only at hrr2
    rw [hE₁ε_sum, hE₂_sum] at hrr2
    have hA11_eq : (B + E₁ + E₂) + (2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ) = Bε + E₁ε + E₂ := by
      dsimp only [Bε, E₁ε]; rw [two_mul, add_smul]; abel
    have hA01_eq : (B + E₂) + ε • (1 : Matrix (Fin d) (Fin d) ℝ) = Bε + E₂ := by
      dsimp only [Bε]; abel
    have hA10_eq : (B + E₁) + (2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ) = Bε + E₁ε := by
      dsimp only [Bε, E₁ε]; rw [two_mul, add_smul]; abel
    have hA00_eq : B + ε • (1 : Matrix (Fin d) (Fin d) ℝ) = Bε := rfl
    have hE₁ε_psd : IsSymPSD E₁ε := ⟨hE₁ε.1, fun w => by
      by_cases hw : w = 0
      · simp [hw]
      · exact le_of_lt (hE₁ε.2 w hw)⟩
    have hA11_pd : IsSymPD (Bε + E₁ε + E₂) :=
      isSymPD_add_isSymPSD (isSymPD_add_isSymPSD hBε hE₁ε_psd) hE₂psd
    have hA01_pd : IsSymPD (Bε + E₂) := isSymPD_add_isSymPSD hBε hE₂psd
    have hA10_pd : IsSymPD (Bε + E₁ε) := isSymPD_add_isSymPSD hBε hE₁ε_psd
    have h11 := detBivar_coeffs_of_isUnit (Bε + E₁ε + E₂) Au Av
      (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hA11_pd))
    have h01 := detBivar_coeffs_of_isUnit (Bε + E₂) Au Av
      (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hA01_pd))
    have h10 := detBivar_coeffs_of_isUnit (Bε + E₁ε) Au Av
      (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hA10_pd))
    have h00 := detBivar_coeffs_of_isUnit Bε Au Av
      (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hBε))
    rw [hcoeff_eps ε 0 0, hcoeff_eps ε 1 1, hcoeff_eps ε 1 0, hcoeff_eps ε 0 1,
        hA11_eq, hA01_eq, hA10_eq, hA00_eq,
        h11.1, h11.2.1, h11.2.2.1, h11.2.2.2,
        h01.1, h01.2.1, h01.2.2.1, h01.2.2.2,
        h10.1, h10.2.1, h10.2.2.1, h10.2.2.2,
        h00.1, h00.2.1, h00.2.2.1, h00.2.2.2]
    have hmul : ∀ a b c : ℝ, a * (b * c) = a * b * c := fun a b c => (mul_assoc a b c).symm
    rw [hmul (c1e ε), hmul (c2e ε), hmul (c1e ε * c2e ε),
        hmul (c1e ε), hmul (c2e ε), hmul (c1e ε * c2e ε),
        hmul (c1e ε), hmul (c2e ε), hmul (c1e ε * c2e ε)]
    exact hrr2
  have : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, zero_le_one⟩
  have hlim := le_of_tendsto_of_tendsto hL hR hev
  have hP0 : P_eps 0 = P := by
    dsimp only [P_eps, P, c1e, c2e]
    simp only [mul_zero, zero_smul, add_zero, sub_zero, one_mul, zero_div]
  rw [hP0] at hlim
  exact hlim

/-- **Corollary (Goldman's Theorem 3 — Exact Two-Set Lower-Cutoff Negative Correlation)**:
Setting `α₁ = α₂ = 0` in `det_all_deg_two_blocks_lower_cutoff_rr2` proves that for ANY `d ≥ 1`,
ANY PSD matrices `A_u, A_v, A_{r₁}, A_{r₂}, B` (in particular rank-1 probes `A_e = v_e v_eᵀ`,
`A_f = v_f v_fᵀ` and arbitrary disjoint blocks `R₁, R₂` with arbitrary full-rank background `B`),
the non-Pólya–Schur two-set lower-cutoff bivariate polynomial
`P(x, y) := det(x A_u + y A_v + A_{r₁} + A_{r₂} + B) - det(x A_u + y A_v + A_{r₂} + B)`
`           - det(x A_u + y A_v + A_{r₁} + B) + det(x A_u + y A_v + B)`
satisfies `[x⁰ y⁰] P * [x¹ y¹] P ≤ [x¹ y⁰] P * [x⁰ y¹] P`. -/
theorem dpp_goldman_theorem3 {d n : ℕ}
    (X : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (u v r₁ r₂ : Fin n) (S : Finset (Fin n)) :
    let Au := (X u).transpose * X u
    let Av := (X v).transpose * X v
    let E₁ := (X r₁).transpose * X r₁
    let E₂ := (X r₂).transpose * X r₂
    let B := ∑ k ∈ S, (X k).transpose * X k
    let P := detBivar (B + E₁ + E₂) Au Av
           - detBivar (B + E₂) Au Av
           - detBivar (B + E₁) Au Av
           + detBivar B Au Av
    bivarCoeff P 0 0 * bivarCoeff P 1 1 ≤ bivarCoeff P 1 0 * bivarCoeff P 0 1 := by
  have h := det_all_deg_two_blocks_lower_cutoff_rr2 X u v r₁ r₂ S
    (α₁ := 0) (α₂ := 0) le_rfl zero_le_one le_rfl zero_le_one
  simpa using h

end IntervalUrns.DetGoldmanTwoBlocks
