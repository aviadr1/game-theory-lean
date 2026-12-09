import Mathlib
import research.IntervalUrns.DetAllDegJacobiDefect
import research.IntervalUrns.DetGoldmanTwoBlocks

/-!
# All-Degree Proof of Goldman's Conjecture for `k = 3` Blocks (Determinantal Measures)

This file proves **Goldman's Conjecture for `k = 3` blocks** — equivalently, the full `[0, 1]³`
`PF₂` cube `RR₂` inequality and strict `a₂`-root monotonicity — for **all determinantal measures
of every degree `d ≥ 2`**, completely basis-free (zero Spectral Theorem, zero calculus).

## Key mathematical discovery: exact finite-step rank-1 Riccati identity

For any dimension `m ≥ 1`, any symmetric invertible `K₀, K₂ : Matrix (Fin m) (Fin m) ℝ` with
`d₀ = K₀.det > 0`, `d₂ = K₂.det > 0`, `K₀⁻¹ - K₂⁻¹ ⪰ 0`, any rank-1 step `v : Fin m → ℝ` such
that `K₁ = K₀ + v vᵀ` and `K₁₂ = K₂ + v vᵀ` have `d₁, d₁₂ > 0`, and any `c₂ > 0` with
`f₀ = d₂ - c₂ d₀ > 0` and `f₁ = d₁₂ - c₂ d₁ > 0`, define the log-gradients
`G₀ = f₀⁻¹ • (d₂ • K₂⁻¹ - c₂ d₀ • K₀⁻¹)` and `G₁ = f₁⁻¹ • (d₁₂ • K₁₂⁻¹ - c₂ d₁ • K₁⁻¹)`.
Then:
1. `1 - vᵀ G₁ v = f₀ / f₁ > 0`, and
2. For all `u : Fin m → ℝ` and `α : ℝ`:
   `(1 - vᵀ G₁ v) * (uᵀ G₀ u - (u + α v)ᵀ G₁ (u + α v) + α²) =`
   `(α * (1 - vᵀ G₁ v) - uᵀ G₁ v)² + (c₂ * d₀ * d₂ / f₁²) * det Gram(K₀⁻¹ - K₂⁻¹)(u, v) ≥ 0`.

Telescoping over any rank-1 sum `E₁ = ∑ vⱼ vⱼᵀ` with `αⱼ = vⱼᵀ E₁⁻¹ (w - u)` yields the
`2m × 2m` block inequality `uᵀ G₀ u - wᵀ G₁ w + (w - u)ᵀ E₁⁻¹ (w - u) ≥ 0`, which lifts
algebraically (via the exact `m`-dimensional kernel `{(K₀ z, E₁ z, E₂ z)}`) to the `3m × 3m`
Schur-complement inequality `F₂(a_G; B₀) ≥ 0` in every dimension `d = m + 1 ≥ 3`, hence
`a₂(B + v vᵀ) ≤ a₂(B)`, `F₃` discriminant nonnegativity, and the full 3-block `[0, 1]³` `PF₂`
determinantal `RR₂` inequality for all degrees `d ≥ 2`.
-/

namespace IntervalUrns.DetGoldmanThreeBlocksAllDeg

open scoped Matrix BigOperators
open IntervalUrns.DetAllDegJacobiDefect
open IntervalUrns.DetGoldmanTwoBlocks

/-! ## Part 1: Sherman–Morrison, Telescoping Inverse Difference, and Finite-Step Rank-1 Riccati -/

/-- Matrix transpose helper for dot products: `u ⬝ᵥ M *ᵥ v = v ⬝ᵥ Mᵀ *ᵥ u`. -/
lemma dot_mulVec_comm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) :
    u ⬝ᵥ M.mulVec v = v ⬝ᵥ Mᵀ.mulVec u := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-- Symmetric quadratic form symmetry: `u ⬝ᵥ M *ᵥ v = v ⬝ᵥ M *ᵥ u` when `Mᵀ = M`. -/
lemma dot_mulVec_symm {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : Mᵀ = M) (u v : Fin m → ℝ) :
    u ⬝ᵥ M.mulVec v = v ⬝ᵥ M.mulVec u := by
  rw [dot_mulVec_comm, hM]

/-- Outer product `v vᵀ` is symmetric. -/
lemma vecMulVec_symm {m : ℕ} (v : Fin m → ℝ) :
    (Matrix.vecMulVec v v)ᵀ = Matrix.vecMulVec v v := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

/-- For any symmetric invertible `K`, its inverse `K⁻¹` is symmetric. -/
lemma inv_transpose_of_symm {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ}
    (hKsym : Kᵀ = K) (hKdet : K.det ≠ 0) : K⁻¹ᵀ = K⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, hKsym]

/-- Matrix determinant lemma for a rank-1 update `K + v vᵀ`. -/
lemma det_add_vecMulVec {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ}
    (hKdet : K.det ≠ 0) (v : Fin m → ℝ) :
    (K + Matrix.vecMulVec v v).det = K.det * (1 + v ⬝ᵥ K⁻¹.mulVec v) :=
  det_add_vecMulVec_of_isUnit K v v (isUnit_iff_ne_zero.mpr hKdet)

/-- Sherman–Morrison inverse formula for a rank-1 update `K + v vᵀ`. -/
lemma inv_add_vecMulVec {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ}
    (hKsym : Kᵀ = K) (hKdet : K.det ≠ 0) (v : Fin m → ℝ)
    (h1 : 1 + v ⬝ᵥ K⁻¹.mulVec v ≠ 0) :
    (K + Matrix.vecMulVec v v)⁻¹ =
      K⁻¹ - (1 + v ⬝ᵥ K⁻¹.mulVec v)⁻¹ • Matrix.vecMulVec (K⁻¹.mulVec v) (K⁻¹.mulVec v) := by
  set α := 1 + v ⬝ᵥ K⁻¹.mulVec v
  set w := K⁻¹.mulVec v
  have hKu : IsUnit K.det := isUnit_iff_ne_zero.mpr hKdet
  have hKw : K.mulVec w = v := by
    dsimp only [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hKu, Matrix.one_mulVec]
  have hKinv_sym : K⁻¹ᵀ = K⁻¹ := inv_transpose_of_symm hKsym hKdet
  have hmul : (K + Matrix.vecMulVec v v) * (K⁻¹ - α⁻¹ • Matrix.vecMulVec w w) = 1 := by
    ext i j
    have hK_Kinv : (K * K⁻¹) i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
      rw [Matrix.mul_nonsing_inv _ hKu]
    have hK_ww : (K * Matrix.vecMulVec w w) i j = v i * w j := by
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
      have : ∑ k : Fin m, K i k * (w k * w j) = (∑ k : Fin m, K i k * w k) * w j := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [this]; have hki := congr_fun hKw i; simpa [Matrix.mulVec, dotProduct] using congr_arg (· * w j) hki
    have hvv_Kinv : (Matrix.vecMulVec v v * K⁻¹) i j = v i * w j := by
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
      have : ∑ k : Fin m, v i * v k * K⁻¹ k j = v i * ∑ k : Fin m, K⁻¹ j k * v k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        have hkj := congr_fun (congr_fun hKinv_sym k) j
        simp only [Matrix.transpose_apply] at hkj; rw [hkj]; ring
      rw [this]; rfl
    have hvv_ww : (Matrix.vecMulVec v v * Matrix.vecMulVec w w) i j = (v ⬝ᵥ w) * (v i * w j) := by
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct]
      have : ∑ k : Fin m, v i * v k * (w k * w j) = (∑ k : Fin m, v k * w k) * (v i * w j) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      exact this
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, hK_Kinv, hK_ww, hvv_Kinv, hvv_ww]
    have hα : α = 1 + v ⬝ᵥ w := rfl
    field_simp [h1]
    rw [hα]; ring
  exact Matrix.inv_eq_right_inv hmul

/-- Telescoping Sherman–Morrison: if `K₀` is symmetric and every partial sum
`K_k = K₀ + ∑_{i < k} w_i w_iᵀ` (`0 ≤ k ≤ r`) has strictly positive determinant, then
`K₀⁻¹ - (K₀ + ∑ w_i w_iᵀ)⁻¹` is symmetric PSD. -/
lemma inv_sub_inv_psd_sum_rank1 {m r : ℕ} {K₀ : Matrix (Fin m) (Fin m) ℝ}
    (hK₀sym : K₀ᵀ = K₀) (w : Fin r → Fin m → ℝ)
    (hdet : ∀ k : ℕ, k ≤ r →
      0 < (K₀ + ∑ i : Fin r, if (i : ℕ) < k then Matrix.vecMulVec (w i) (w i) else 0).det) :
    IsSymPSD (K₀⁻¹ - (K₀ + ∑ i : Fin r, Matrix.vecMulVec (w i) (w i))⁻¹) := by
  have hsym_k : ∀ k : ℕ,
      (K₀ + ∑ i : Fin r, if (i : ℕ) < k then Matrix.vecMulVec (w i) (w i) else 0)ᵀ =
        K₀ + ∑ i : Fin r, if (i : ℕ) < k then Matrix.vecMulVec (w i) (w i) else 0 := fun k => by
    rw [Matrix.transpose_add, hK₀sym, Matrix.transpose_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp [vecMulVec_symm]
  have hstep : ∀ k : ℕ, k ≤ r →
      IsSymPSD (K₀⁻¹ - (K₀ + ∑ i : Fin r, if (i : ℕ) < k then Matrix.vecMulVec (w i) (w i) else 0)⁻¹) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, add_zero, sub_self]
      exact ⟨by simp, fun u => by simp⟩
    | succ k ih =>
      have hk_le : k ≤ r := Nat.le_of_succ_le hk
      set S_k := ∑ i : Fin r, if (i : ℕ) < k then Matrix.vecMulVec (w i) (w i) else 0
      set S_k1 := ∑ i : Fin r, if (i : ℕ) < k + 1 then Matrix.vecMulVec (w i) (w i) else 0
      have hS_eq : S_k1 = S_k + Matrix.vecMulVec (w ⟨k, hk⟩) (w ⟨k, hk⟩) := by
        dsimp only [S_k1, S_k]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨k, hk⟩ : Fin r))]
        rw [if_pos (Nat.lt_succ_self k)]; congr 1
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨k, hk⟩ : Fin r))]
        rw [if_neg (Nat.lt_irrefl k), add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjne : (j : ℕ) ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        by_cases hjk : (j : ℕ) < k
        · rw [if_pos (Nat.lt_succ_of_lt hjk), if_pos hjk]
        · rw [if_neg (by omega), if_neg hjk]
      have hdk : 0 < (K₀ + S_k).det := hdet k hk_le
      have hdk1 : 0 < (K₀ + S_k1).det := hdet (k + 1) hk
      have hdet_eq : (K₀ + S_k1).det = (K₀ + S_k).det * (1 + w ⟨k, hk⟩ ⬝ᵥ (K₀ + S_k)⁻¹.mulVec (w ⟨k, hk⟩)) := by
        rw [hS_eq, ← add_assoc]; exact det_add_vecMulVec (ne_of_gt hdk) (w ⟨k, hk⟩)
      have hα_pos : 0 < 1 + w ⟨k, hk⟩ ⬝ᵥ (K₀ + S_k)⁻¹.mulVec (w ⟨k, hk⟩) := by
        nlinarith
      have hinv_diff : (K₀ + S_k)⁻¹ - (K₀ + S_k1)⁻¹ =
          (1 + w ⟨k, hk⟩ ⬝ᵥ (K₀ + S_k)⁻¹.mulVec (w ⟨k, hk⟩))⁻¹ •
            Matrix.vecMulVec ((K₀ + S_k)⁻¹.mulVec (w ⟨k, hk⟩)) ((K₀ + S_k)⁻¹.mulVec (w ⟨k, hk⟩)) := by
        rw [hS_eq, ← add_assoc, inv_add_vecMulVec (hsym_k k) (ne_of_gt hdk) (w ⟨k, hk⟩) (ne_of_gt hα_pos)]
        abel
      have hprev := ih hk_le
      have hsplit : K₀⁻¹ - (K₀ + S_k1)⁻¹ = (K₀⁻¹ - (K₀ + S_k)⁻¹) + ((K₀ + S_k)⁻¹ - (K₀ + S_k1)⁻¹) := by abel
      rw [hsplit, hinv_diff]
      refine ⟨?_, fun u => ?_⟩
      · rw [Matrix.transpose_add, hprev.1, Matrix.transpose_smul, vecMulVec_symm]
      · rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        set z := (K₀ + S_k)⁻¹.mulVec (w ⟨k, hk⟩)
        have hsq : u ⬝ᵥ (Matrix.vecMulVec z z).mulVec u = (u ⬝ᵥ z) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
          calc ∑ i, u i * ∑ j, z i * z j * u j
              = ∑ i, u i * z i * ∑ j, u j * z j := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
            _ = (∑ i, u i * z i) * (∑ j, u j * z j) := (Finset.sum_mul ..).symm
            _ = (∑ i, u i * z i) ^ 2 := (sq _).symm
        rw [hsq]
        exact add_nonneg (hprev.2 u) (mul_nonneg (inv_nonneg.mpr (le_of_lt hα_pos)) (sq_nonneg _))
  have hm := hstep r le_rfl
  have heq : (∑ i : Fin r, if (i : ℕ) < r then Matrix.vecMulVec (w i) (w i) else 0) =
      ∑ i : Fin r, Matrix.vecMulVec (w i) (w i) :=
    Finset.sum_congr rfl fun i _ => if_pos i.isLt
  rwa [heq] at hm

/-- Cauchy–Schwarz for any symmetric PSD matrix `D`: `(uᵀ D u)(vᵀ D v) - (uᵀ D v)² ≥ 0`. -/
lemma psd_gram2_det_nonneg {m : ℕ} {D : Matrix (Fin m) (Fin m) ℝ} (hD : IsSymPSD D)
    (u v : Fin m → ℝ) :
    0 ≤ (u ⬝ᵥ D.mulVec u) * (v ⬝ᵥ D.mulVec v) - (u ⬝ᵥ D.mulVec v) ^ 2 := by
  have hsym : v ⬝ᵥ D.mulVec u = u ⬝ᵥ D.mulVec v := dot_mulVec_symm hD.1 v u
  have hquad : ∀ t : ℝ, 0 ≤ (u ⬝ᵥ D.mulVec u) + 2 * (u ⬝ᵥ D.mulVec v) * t + (v ⬝ᵥ D.mulVec v) * t ^ 2 := by
    intro t
    have h := hD.2 (u + t • v)
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym] at h
    linarith
  by_cases hv : v ⬝ᵥ D.mulVec v = 0
  · have h0 : u ⬝ᵥ D.mulVec v = 0 := by
      by_contra hne
      have := hquad (-(u ⬝ᵥ D.mulVec u + 1) / (2 * (u ⬝ᵥ D.mulVec v)))
      rw [hv, zero_mul, add_zero] at this
      have hmul : 2 * (u ⬝ᵥ D.mulVec v) * (-(u ⬝ᵥ D.mulVec u + 1) / (2 * (u ⬝ᵥ D.mulVec v))) =
          -(u ⬝ᵥ D.mulVec u + 1) := by field_simp [hne]
      linarith
    rw [hv, h0]; norm_num
  · have hv_pos : 0 < v ⬝ᵥ D.mulVec v := lt_of_le_of_ne (hD.2 v) (Ne.symm hv)
    have hmin := hquad (-(u ⬝ᵥ D.mulVec v) / (v ⬝ᵥ D.mulVec v))
    have hmul : (v ⬝ᵥ D.mulVec v) * ((u ⬝ᵥ D.mulVec u) +
        2 * (u ⬝ᵥ D.mulVec v) * (-(u ⬝ᵥ D.mulVec v) / (v ⬝ᵥ D.mulVec v)) +
        (v ⬝ᵥ D.mulVec v) * (-(u ⬝ᵥ D.mulVec v) / (v ⬝ᵥ D.mulVec v)) ^ 2) =
        (u ⬝ᵥ D.mulVec u) * (v ⬝ᵥ D.mulVec v) - (u ⬝ᵥ D.mulVec v) ^ 2 := by
      field_simp [ne_of_gt hv_pos]; ring
    nlinarith

set_option maxHeartbeats 400000 in
/-- **The Exact Finite-Step Rank-1 Riccati Identity (ALL dimensions `m ≥ 1`)**:
For any symmetric `K₀, K₂` with `d₀, d₂ > 0` and `K₀⁻¹ - K₂⁻¹ ⪰ 0`, any rank-1 step `v` with
`d₁ = det(K₀ + v vᵀ) > 0`, `d₁₂ = det(K₂ + v vᵀ) > 0`, and any `c₂ > 0` with `f₀ = d₂ - c₂ d₀ > 0`
and `f₁ = d₁₂ - c₂ d₁ > 0`, the log-gradients
`G₀ = f₀⁻¹ • (d₂ • K₂⁻¹ - c₂ d₀ • K₀⁻¹)` and `G₁ = f₁⁻¹ • (d₁₂ • K₁₂⁻¹ - c₂ d₁ • K₁⁻¹)`
satisfy:
`∀ u α, 0 ≤ uᵀ G₀ u - (u + α • v)ᵀ G₁ (u + α • v) + α²`. -/
theorem riccati_rank1_step {m : ℕ} {K₀ K₂ : Matrix (Fin m) (Fin m) ℝ}
    (hK₀sym : K₀ᵀ = K₀) (hK₂sym : K₂ᵀ = K₂)
    (v : Fin m → ℝ) {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hd₀ : 0 < K₀.det) (hd₂ : 0 < K₂.det)
    (hd₁ : 0 < (K₀ + Matrix.vecMulVec v v).det)
    (hd₁₂ : 0 < (K₂ + Matrix.vecMulVec v v).det)
    (hf₀ : 0 < K₂.det - c₂ * K₀.det)
    (hf₁ : 0 < (K₂ + Matrix.vecMulVec v v).det - c₂ * (K₀ + Matrix.vecMulVec v v).det)
    (hD : IsSymPSD (K₀⁻¹ - K₂⁻¹))
    (u : Fin m → ℝ) (α : ℝ) :
    let K₁ := K₀ + Matrix.vecMulVec v v
    let K₁₂ := K₂ + Matrix.vecMulVec v v
    let G₀ := (K₂.det - c₂ * K₀.det)⁻¹ • (K₂.det • K₂⁻¹ - (c₂ * K₀.det) • K₀⁻¹)
    let G₁ := (K₁₂.det - c₂ * K₁.det)⁻¹ • (K₁₂.det • K₁₂⁻¹ - (c₂ * K₁.det) • K₁⁻¹)
    0 ≤ u ⬝ᵥ G₀.mulVec u - (u + α • v) ⬝ᵥ G₁.mulVec (u + α • v) + α ^ 2 := by
  intro K₁ K₁₂ G₀ G₁
  set d₀ := K₀.det; set d₂ := K₂.det; set d₁ := K₁.det; set d₁₂ := K₁₂.det
  set f₀ := d₂ - c₂ * d₀; set f₁ := d₁₂ - c₂ * d₁
  set a0 := u ⬝ᵥ K₀⁻¹.mulVec u; set b0 := u ⬝ᵥ K₀⁻¹.mulVec v; set e0 := v ⬝ᵥ K₀⁻¹.mulVec v
  set a2 := u ⬝ᵥ K₂⁻¹.mulVec u; set b2 := u ⬝ᵥ K₂⁻¹.mulVec v; set e2 := v ⬝ᵥ K₂⁻¹.mulVec v
  have hK₀inv_sym : K₀⁻¹ᵀ = K₀⁻¹ := inv_transpose_of_symm hK₀sym (ne_of_gt hd₀)
  have hK₂inv_sym : K₂⁻¹ᵀ = K₂⁻¹ := inv_transpose_of_symm hK₂sym (ne_of_gt hd₂)
  have hb0' : v ⬝ᵥ K₀⁻¹.mulVec u = b0 := dot_mulVec_symm hK₀inv_sym v u
  have hb2' : v ⬝ᵥ K₂⁻¹.mulVec u = b2 := dot_mulVec_symm hK₂inv_sym v u
  have hd1_eq : d₁ = d₀ * (1 + e0) := det_add_vecMulVec (ne_of_gt hd₀) v
  have hd12_eq : d₁₂ = d₂ * (1 + e2) := det_add_vecMulVec (ne_of_gt hd₂) v
  have h1e0 : 0 < 1 + e0 := by nlinarith
  have h1e2 : 0 < 1 + e2 := by nlinarith
  have hK1_inv : K₁⁻¹ = K₀⁻¹ - (1 + e0)⁻¹ • Matrix.vecMulVec (K₀⁻¹.mulVec v) (K₀⁻¹.mulVec v) :=
    inv_add_vecMulVec hK₀sym (ne_of_gt hd₀) v (ne_of_gt h1e0)
  have hK12_inv : K₁₂⁻¹ = K₂⁻¹ - (1 + e2)⁻¹ • Matrix.vecMulVec (K₂⁻¹.mulVec v) (K₂⁻¹.mulVec v) :=
    inv_add_vecMulVec hK₂sym (ne_of_gt hd₂) v (ne_of_gt h1e2)
  have hvec_dot : ∀ (M : Matrix (Fin m) (Fin m) ℝ) (x y z : Fin m → ℝ),
      x ⬝ᵥ (Matrix.vecMulVec (M.mulVec z) (M.mulVec z)).mulVec y =
        (x ⬝ᵥ M.mulVec z) * (y ⬝ᵥ M.mulVec z) := fun M x y z => by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
    calc ∑ i, x i * ∑ j, (∑ k, M i k * z k) * (∑ l, M j l * z l) * y j
        = ∑ i, x i * (∑ k, M i k * z k) * ∑ j, y j * (∑ l, M j l * z l) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ i, x i * ∑ k, M i k * z k) * (∑ j, y j * ∑ l, M j l * z l) := (Finset.sum_mul ..).symm
  have hK1_uu : u ⬝ᵥ K₁⁻¹.mulVec u = a0 - b0 ^ 2 / (1 + e0) := by
    rw [hK1_inv, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, hvec_dot]; change a0 - (1 + e0)⁻¹ * (b0 * b0) = _; rw [div_eq_mul_inv]; ring
  have hK1_uv : u ⬝ᵥ K₁⁻¹.mulVec v = b0 / (1 + e0) := by
    rw [hK1_inv, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, hvec_dot]; change b0 - (1 + e0)⁻¹ * (b0 * e0) = _; field_simp [ne_of_gt h1e0]; ring
  have hK1_vv : v ⬝ᵥ K₁⁻¹.mulVec v = e0 / (1 + e0) := by
    rw [hK1_inv, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, hvec_dot]; change e0 - (1 + e0)⁻¹ * (e0 * e0) = _; field_simp [ne_of_gt h1e0]; ring
  have hK12_uu : u ⬝ᵥ K₁₂⁻¹.mulVec u = a2 - b2 ^ 2 / (1 + e2) := by
    rw [hK12_inv, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, hvec_dot]; change a2 - (1 + e2)⁻¹ * (b2 * b2) = _; rw [div_eq_mul_inv]; ring
  have hK12_uv : u ⬝ᵥ K₁₂⁻¹.mulVec v = b2 / (1 + e2) := by
    rw [hK12_inv, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, hvec_dot]; change b2 - (1 + e2)⁻¹ * (b2 * e2) = _; field_simp [ne_of_gt h1e2]; ring
  have hK12_vv : v ⬝ᵥ K₁₂⁻¹.mulVec v = e2 / (1 + e2) := by
    rw [hK12_inv, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, hvec_dot]; change e2 - (1 + e2)⁻¹ * (e2 * e2) = _; field_simp [ne_of_gt h1e2]; ring
  have hG1_sym : G₁ᵀ = G₁ := by
    have hK1sym : K₁ᵀ = K₁ := by rw [Matrix.transpose_add, hK₀sym, vecMulVec_symm]
    have hK12sym : K₁₂ᵀ = K₁₂ := by rw [Matrix.transpose_add, hK₂sym, vecMulVec_symm]
    dsimp only [G₁]
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
        inv_transpose_of_symm hK12sym (ne_of_gt hd₁₂), inv_transpose_of_symm hK1sym (ne_of_gt hd₁)]
  have hG0_uu : u ⬝ᵥ G₀.mulVec u = (d₂ * a2 - c₂ * d₀ * a0) / f₀ := by
    dsimp only [G₀, d₂, d₀, f₀, a2, a0]
    simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, smul_eq_mul]
    rw [div_eq_mul_inv]; ring
  have hG1_uu : u ⬝ᵥ G₁.mulVec u = (d₂ * ((1 + e2) * a2 - b2 ^ 2) - c₂ * d₀ * ((1 + e0) * a0 - b0 ^ 2)) / f₁ := by
    have h : u ⬝ᵥ G₁.mulVec u = f₁⁻¹ * (d₁₂ * (u ⬝ᵥ K₁₂⁻¹.mulVec u) - c₂ * d₁ * (u ⬝ᵥ K₁⁻¹.mulVec u)) := by
      dsimp only [G₁, f₁, d₁₂, d₁]
      simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, smul_eq_mul]
    rw [h, hK12_uu, hK1_uu, hd12_eq, hd1_eq]
    field_simp [ne_of_gt h1e2, ne_of_gt h1e0, ne_of_gt hf₁]
  have hG1_uv : u ⬝ᵥ G₁.mulVec v = (d₂ * b2 - c₂ * d₀ * b0) / f₁ := by
    have h : u ⬝ᵥ G₁.mulVec v = f₁⁻¹ * (d₁₂ * (u ⬝ᵥ K₁₂⁻¹.mulVec v) - c₂ * d₁ * (u ⬝ᵥ K₁⁻¹.mulVec v)) := by
      dsimp only [G₁, f₁, d₁₂, d₁]
      simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, smul_eq_mul]
    rw [h, hK12_uv, hK1_uv, hd12_eq, hd1_eq]
    field_simp [ne_of_gt h1e2, ne_of_gt h1e0, ne_of_gt hf₁]
  have hG1_vv : v ⬝ᵥ G₁.mulVec v = (d₂ * e2 - c₂ * d₀ * e0) / f₁ := by
    have h : v ⬝ᵥ G₁.mulVec v = f₁⁻¹ * (d₁₂ * (v ⬝ᵥ K₁₂⁻¹.mulVec v) - c₂ * d₁ * (v ⬝ᵥ K₁⁻¹.mulVec v)) := by
      dsimp only [G₁, f₁, d₁₂, d₁]
      simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, smul_eq_mul]
    rw [h, hK12_vv, hK1_vv, hd12_eq, hd1_eq]
    field_simp [ne_of_gt h1e2, ne_of_gt h1e0, ne_of_gt hf₁]
  have h1mG1vv : 1 - v ⬝ᵥ G₁.mulVec v = f₀ / f₁ := by
    rw [hG1_vv]
    have hf1_eq : f₁ = f₀ + (d₂ * e2 - c₂ * d₀ * e0) := by
      dsimp only [f₀, f₁]; rw [hd12_eq, hd1_eq]; ring
    field_simp [ne_of_gt hf₁]; linarith
  have hgram_D : 0 ≤ (a0 - a2) * (e0 - e2) - (b0 - b2) ^ 2 := by
    have h := psd_gram2_det_nonneg hD u v
    simp only [Matrix.sub_mulVec, dotProduct_sub] at h
    exact h
  have hexp : (u + α • v) ⬝ᵥ G₁.mulVec (u + α • v) =
      u ⬝ᵥ G₁.mulVec u + 2 * α * (u ⬝ᵥ G₁.mulVec v) + α ^ 2 * (v ⬝ᵥ G₁.mulVec v) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, dot_mulVec_symm hG1_sym v u]
    ring
  -- Multiply by `f₀ * f₁ > 0` and verify the exact SOS + Gram identity!
  have hident : (f₀ * f₁) * (u ⬝ᵥ G₀.mulVec u - (u + α • v) ⬝ᵥ G₁.mulVec (u + α • v) + α ^ 2) =
      (α * f₀ - (d₂ * b2 - c₂ * d₀ * b0)) ^ 2 +
        c₂ * d₀ * d₂ * ((a0 - a2) * (e0 - e2) - (b0 - b2) ^ 2) := by
    rw [hexp, hG0_uu, hG1_uu, hG1_uv, hG1_vv]
    have hf1_eq : f₁ = f₀ + (d₂ * e2 - c₂ * d₀ * e0) := by
      dsimp only [f₀, f₁]; rw [hd12_eq, hd1_eq]; ring
    field_simp [ne_of_gt hf₀, ne_of_gt hf₁]
    rw [hf1_eq]; dsimp only [f₀]; ring
  have hrhs_nn : 0 ≤ (α * f₀ - (d₂ * b2 - c₂ * d₀ * b0)) ^ 2 +
      c₂ * d₀ * d₂ * ((a0 - a2) * (e0 - e2) - (b0 - b2) ^ 2) :=
    add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc₂) (le_of_lt hd₀)) (le_of_lt hd₂)) hgram_D)
  have hff_pos : 0 < f₀ * f₁ := mul_pos hf₀ hf₁
  nlinarith

/-- Telescoping `riccati_rank1_step` over any finite sum of rank-1 matrices `E₁ = ∑ vⱼ vⱼᵀ`. -/
theorem riccati_sum_rank1 {m r : ℕ} {K₀ K₂ : Matrix (Fin m) (Fin m) ℝ}
    (hK₀sym : K₀ᵀ = K₀) (hK₂sym : K₂ᵀ = K₂)
    (v : Fin r → Fin m → ℝ) {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hdet₀ : ∀ k : ℕ, k ≤ r →
      0 < (K₀ + ∑ j : Fin r, if (j : ℕ) < k then Matrix.vecMulVec (v j) (v j) else 0).det)
    (hdet₂ : ∀ k : ℕ, k ≤ r →
      0 < (K₂ + ∑ j : Fin r, if (j : ℕ) < k then Matrix.vecMulVec (v j) (v j) else 0).det)
    (hf : ∀ k : ℕ, k ≤ r →
      0 < (K₂ + ∑ j : Fin r, if (j : ℕ) < k then Matrix.vecMulVec (v j) (v j) else 0).det -
          c₂ * (K₀ + ∑ j : Fin r, if (j : ℕ) < k then Matrix.vecMulVec (v j) (v j) else 0).det)
    (hD : ∀ k : ℕ, k ≤ r →
      IsSymPSD ((K₀ + ∑ j : Fin r, if (j : ℕ) < k then Matrix.vecMulVec (v j) (v j) else 0)⁻¹ -
                (K₂ + ∑ j : Fin r, if (j : ℕ) < k then Matrix.vecMulVec (v j) (v j) else 0)⁻¹))
    (u : Fin m → ℝ) (α : Fin r → ℝ) :
    let E₁ := ∑ j : Fin r, Matrix.vecMulVec (v j) (v j)
    let K₁ := K₀ + E₁
    let K₁₂ := K₂ + E₁
    let G₀ := (K₂.det - c₂ * K₀.det)⁻¹ • (K₂.det • K₂⁻¹ - (c₂ * K₀.det) • K₀⁻¹)
    let G₁ := (K₁₂.det - c₂ * K₁.det)⁻¹ • (K₁₂.det • K₁₂⁻¹ - (c₂ * K₁.det) • K₁⁻¹)
    let w := u + ∑ j : Fin r, α j • v j
    0 ≤ u ⬝ᵥ G₀.mulVec u - w ⬝ᵥ G₁.mulVec w + ∑ j : Fin r, (α j) ^ 2 := by
  intro E₁ K₁ K₁₂ G₀ G₁ w
  let S (k : ℕ) := ∑ j : Fin r, if (j : ℕ) < k then Matrix.vecMulVec (v j) (v j) else 0
  let u_k (k : ℕ) := u + ∑ j : Fin r, if (j : ℕ) < k then α j • v j else 0
  let G (k : ℕ) := ((K₂ + S k).det - c₂ * (K₀ + S k).det)⁻¹ •
    ((K₂ + S k).det • (K₂ + S k)⁻¹ - (c₂ * (K₀ + S k).det) • (K₀ + S k)⁻¹)
  have hS_sym : ∀ k : ℕ, (S k)ᵀ = S k := fun k => by
    dsimp only [S]; rw [Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [vecMulVec_symm]
  have hind : ∀ k : ℕ, k ≤ r →
      0 ≤ u ⬝ᵥ (G 0).mulVec u - u_k k ⬝ᵥ (G k).mulVec (u_k k) +
        ∑ j : Fin r, if (j : ℕ) < k then (α j) ^ 2 else 0 := by
    intro k hk
    induction k with
    | zero =>
      have hu0 : u_k 0 = u := by simp [u_k]
      simp [hu0]
    | succ k ih =>
      have hk_le : k ≤ r := Nat.le_of_succ_le hk
      have hS_step : S (k + 1) = S k + Matrix.vecMulVec (v ⟨k, hk⟩) (v ⟨k, hk⟩) := by
        dsimp only [S]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨k, hk⟩ : Fin r))]
        rw [if_pos (Nat.lt_succ_self k)]; congr 1
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨k, hk⟩ : Fin r))]
        rw [if_neg (Nat.lt_irrefl k), add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjne : (j : ℕ) ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        by_cases hjk : (j : ℕ) < k
        · rw [if_pos (Nat.lt_succ_of_lt hjk), if_pos hjk]
        · rw [if_neg (by omega), if_neg hjk]
      have hu_step : u_k (k + 1) = u_k k + α ⟨k, hk⟩ • v ⟨k, hk⟩ := by
        dsimp only [u_k]; rw [add_assoc]; congr 1
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨k, hk⟩ : Fin r))]
        rw [if_pos (Nat.lt_succ_self k)]; congr 1
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨k, hk⟩ : Fin r))]
        rw [if_neg (Nat.lt_irrefl k), add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjne : (j : ℕ) ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        by_cases hjk : (j : ℕ) < k
        · rw [if_pos (Nat.lt_succ_of_lt hjk), if_pos hjk]
        · rw [if_neg (by omega), if_neg hjk]
      have hα_step : (∑ j : Fin r, if (j : ℕ) < k + 1 then (α j) ^ 2 else 0) =
          (∑ j : Fin r, if (j : ℕ) < k then (α j) ^ 2 else 0) + (α ⟨k, hk⟩) ^ 2 := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨k, hk⟩ : Fin r))]
        rw [if_pos (Nat.lt_succ_self k)]; congr 1
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨k, hk⟩ : Fin r))]
        rw [if_neg (Nat.lt_irrefl k), add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjne : (j : ℕ) ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        by_cases hjk : (j : ℕ) < k
        · rw [if_pos (Nat.lt_succ_of_lt hjk), if_pos hjk]
        · rw [if_neg (by omega), if_neg hjk]
      have hstep := riccati_rank1_step
        (K₀ := K₀ + S k) (K₂ := K₂ + S k)
        (by rw [Matrix.transpose_add, hK₀sym, hS_sym k])
        (by rw [Matrix.transpose_add, hK₂sym, hS_sym k])
        (v ⟨k, hk⟩) hc₂ (hdet₀ k hk_le) (hdet₂ k hk_le)
        (by rw [add_assoc, ← hS_step]; exact hdet₀ (k + 1) hk)
        (by rw [add_assoc, ← hS_step]; exact hdet₂ (k + 1) hk)
        (hf k hk_le)
        (by rw [add_assoc, add_assoc, ← hS_step]; exact hf (k + 1) hk)
        (hD k hk_le) (u_k k) (α ⟨k, hk⟩)
      have hG1_eq : G (k + 1) =
          (((K₂ + S k + Matrix.vecMulVec (v ⟨k, hk⟩) (v ⟨k, hk⟩)).det -
            c₂ * (K₀ + S k + Matrix.vecMulVec (v ⟨k, hk⟩) (v ⟨k, hk⟩)).det)⁻¹ •
           ((K₂ + S k + Matrix.vecMulVec (v ⟨k, hk⟩) (v ⟨k, hk⟩)).det •
              (K₂ + S k + Matrix.vecMulVec (v ⟨k, hk⟩) (v ⟨k, hk⟩))⁻¹ -
            (c₂ * (K₀ + S k + Matrix.vecMulVec (v ⟨k, hk⟩) (v ⟨k, hk⟩)).det) •
              (K₀ + S k + Matrix.vecMulVec (v ⟨k, hk⟩) (v ⟨k, hk⟩))⁻¹)) := by
        dsimp only [G]; rw [hS_step, ← add_assoc, ← add_assoc]
      rw [hu_step, hα_step, hG1_eq]
      dsimp only at hstep
      linarith [ih hk_le]
  have hr := hind r le_rfl
  have hS0 : S 0 = 0 := by simp [S]
  have hSr : S r = E₁ := Finset.sum_congr rfl fun j _ => if_pos j.isLt
  have hur : u_k r = w := by
    dsimp only [u_k, w]; congr 1; exact Finset.sum_congr rfl fun j _ => if_pos j.isLt
  have hαr : (∑ j : Fin r, if (j : ℕ) < r then (α j) ^ 2 else 0) = ∑ j : Fin r, (α j) ^ 2 :=
    Finset.sum_congr rfl fun j _ => if_pos j.isLt
  have hG0 : G 0 = G₀ := by dsimp only [G, G₀]; rw [hS0, add_zero, add_zero]
  have hGr : G r = G₁ := by dsimp only [G, G₁]; rw [hSr]
  rw [hG0, hGr, hur, hαr] at hr
  exact hr

/-! ## Part 2: Full `3m × 3m` Schur-Complement Matrix Inequality in Every Dimension `m ≥ 1` -/

/-- Exact `3m`-vector Schur-complement inequality for ANY dimension `m ≥ 1`!
Given `E₁ = ∑ vⱼ vⱼᵀ ≻ 0` and `E₂ = ∑ wᵢ wᵢᵀ ≻ 0`, `K₀` symmetric, `c₁, c₂ ∈ (0, 1)` such that
`d₁₂ - c₁ d₂ - c₂ d₁ + c₁ c₂ d₀ = 0`, `d₁₂ - c₂ d₁ > 0`, `d₁₂ - c₁ d₂ > 0`, and all partial sums
`K₀ + S_k` and `K₀ + S_k + T_l` have `det > 0` and `d(K₀ + S_k + E₂) - c₂ d(K₀ + S_k) > 0`:
for ALL `v₀, w₁, w₂ : Fin m → ℝ`:
`(w₁ᵀ E₁⁻¹ w₁) (d₁₂ - c₂ d₁) + (w₂ᵀ E₂⁻¹ w₂) (d₁₂ - c₁ d₂) -`
`((v₀ + w₁ + w₂)ᵀ A₁₂ (v₀ + w₁ + w₂) - c₁ (v₀ + w₂)ᵀ A₂ (v₀ + w₂) - c₂ (v₀ + w₁)ᵀ A₁ (v₀ + w₁) + c₁ c₂ v₀ᵀ A₀ v₀) ≥ 0`. -/
theorem pure_all_dim_H_psd {m r₁ r₂ : ℕ} {K₀ : Matrix (Fin m) (Fin m) ℝ}
    (hK₀sym : K₀ᵀ = K₀)
    (v : Fin r₁ → Fin m → ℝ) (w_dec : Fin r₂ → Fin m → ℝ)
    (hE₁_pd : IsSymPD (∑ j : Fin r₁, Matrix.vecMulVec (v j) (v j)))
    (hE₂_pd : IsSymPD (∑ i : Fin r₂, Matrix.vecMulVec (w_dec i) (w_dec i)))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hdet_grid : ∀ k l : ℕ, k ≤ r₁ → l ≤ r₂ →
      0 < (K₀ + (∑ j : Fin r₁, if (j : ℕ) < k then Matrix.vecMulVec (v j) (v j) else 0) +
                (∑ i : Fin r₂, if (i : ℕ) < l then Matrix.vecMulVec (w_dec i) (w_dec i) else 0)).det)
    (hf_path : ∀ k : ℕ, k ≤ r₁ →
      0 < (K₀ + (∑ i : Fin r₂, Matrix.vecMulVec (w_dec i) (w_dec i)) +
                (∑ j : Fin r₁, if (j : ℕ) < k then Matrix.vecMulVec (v j) (v j) else 0)).det -
          c₂ * (K₀ + (∑ j : Fin r₁, if (j : ℕ) < k then Matrix.vecMulVec (v j) (v j) else 0)).det)
    (heq0 :
      let E₁ := ∑ j : Fin r₁, Matrix.vecMulVec (v j) (v j)
      let E₂ := ∑ i : Fin r₂, Matrix.vecMulVec (w_dec i) (w_dec i)
      (K₀ + E₁ + E₂).det - c₁ * (K₀ + E₂).det - c₂ * (K₀ + E₁).det + c₁ * c₂ * K₀.det = 0)
    (v₀ w₁ w₂ : Fin m → ℝ) :
    let E₁ := ∑ j : Fin r₁, Matrix.vecMulVec (v j) (v j)
    let E₂ := ∑ i : Fin r₂, Matrix.vecMulVec (w_dec i) (w_dec i)
    let K₁ := K₀ + E₁; let K₂ := K₀ + E₂; let K₁₂ := K₀ + E₁ + E₂
    let A₀ := K₀.det • K₀⁻¹; let A₁ := K₁.det • K₁⁻¹
    let A₂ := K₂.det • K₂⁻¹; let A₁₂ := K₁₂.det • K₁₂⁻¹
    0 ≤ (w₁ ⬝ᵥ E₁⁻¹.mulVec w₁) * (K₁₂.det - c₂ * K₁.det) +
        (w₂ ⬝ᵥ E₂⁻¹.mulVec w₂) * (K₁₂.det - c₁ * K₂.det) -
        ((v₀ + w₁ + w₂) ⬝ᵥ A₁₂.mulVec (v₀ + w₁ + w₂) -
         c₁ * ((v₀ + w₂) ⬝ᵥ A₂.mulVec (v₀ + w₂)) -
         c₂ * ((v₀ + w₁) ⬝ᵥ A₁.mulVec (v₀ + w₁)) +
         c₁ * c₂ * (v₀ ⬝ᵥ A₀.mulVec v₀)) := by
  intro E₁ E₂ K₁ K₂ K₁₂ A₀ A₁ A₂ A₁₂
  set d₀ := K₀.det; set d₁ := K₁.det; set d₂ := K₂.det; set d₁₂ := K₁₂.det
  have hSr₁ : (∑ j : Fin r₁, if (j : ℕ) < r₁ then Matrix.vecMulVec (v j) (v j) else 0) = E₁ :=
    Finset.sum_congr rfl fun j _ => if_pos j.isLt
  have hSr₂ : (∑ i : Fin r₂, if (i : ℕ) < r₂ then Matrix.vecMulVec (w_dec i) (w_dec i) else 0) = E₂ :=
    Finset.sum_congr rfl fun i _ => if_pos i.isLt
  have hd₀ : 0 < d₀ := by simpa using hdet_grid 0 0 (Nat.zero_le _) (Nat.zero_le _)
  have hd₁ : 0 < d₁ := by have h := hdet_grid r₁ 0 le_rfl (Nat.zero_le _); simpa [hSr₁] using h
  have hd₂ : 0 < d₂ := by have h := hdet_grid 0 r₂ (Nat.zero_le _) le_rfl; simpa [hSr₂] using h
  have hd₁₂ : 0 < d₁₂ := by have h := hdet_grid r₁ r₂ le_rfl le_rfl; simpa [hSr₁, hSr₂] using h
  have hf₀ : 0 < d₂ - c₂ * d₀ := by have h := hf_path 0 (Nat.zero_le _); simpa using h
  have hf₁ : 0 < d₁₂ - c₂ * d₁ := by
    have h := hf_path r₁ le_rfl
    have hcomm : K₀ + E₂ + E₁ = K₀ + E₁ + E₂ := by abel
    change 0 < (K₀ + E₂ + ∑ j : Fin r₁, if (j : ℕ) < r₁ then Matrix.vecMulVec (v j) (v j) else 0).det -
      c₂ * (K₀ + ∑ j : Fin r₁, if (j : ℕ) < r₁ then Matrix.vecMulVec (v j) (v j) else 0).det at h
    rw [hSr₁, hcomm] at h; exact h
  have hf₁_eq : d₁₂ - c₂ * d₁ = c₁ * (d₂ - c₂ * d₀) := by dsimp only at heq0; linarith
  -- Apply `riccati_sum_rank1` with `z := E₂⁻¹ *ᵥ w₂`, `u := v₀ - K₀ *ᵥ z`, `w := v₀ + w₁ - K₁ *ᵥ z`,
  -- and `α j := v j ⬝ᵥ E₁⁻¹ *ᵥ (w - u)`!
  set z := E₂⁻¹.mulVec w₂
  set u := v₀ - K₀.mulVec z
  set w := v₀ + w₁ - K₁.mulVec z
  set α : Fin r₁ → ℝ := fun j => v j ⬝ᵥ E₁⁻¹.mulVec (w - u)
  have hE₁u : IsUnit E₁.det := isUnit_iff_ne_zero.mpr (ne_of_gt (isSymPD_det_pos hE₁_pd))
  have hE₂u : IsUnit E₂.det := isUnit_iff_ne_zero.mpr (ne_of_gt (isSymPD_det_pos hE₂_pd))
  have hE₁inv_sym : E₁⁻¹ᵀ = E₁⁻¹ := inv_transpose_of_symm hE₁_pd.1 (ne_of_gt (isSymPD_det_pos hE₁_pd))
  have hE₂inv_sym : E₂⁻¹ᵀ = E₂⁻¹ := inv_transpose_of_symm hE₂_pd.1 (ne_of_gt (isSymPD_det_pos hE₂_pd))
  have hsum_αv : ∑ j : Fin r₁, α j • v j = w - u := by
    have hE1_mul : E₁.mulVec (E₁⁻¹.mulVec (w - u)) = w - u := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hE₁u, Matrix.one_mulVec]
    rw [← hE1_mul]
    set p := E₁⁻¹.mulVec (w - u)
    ext i
    simp only [E₁, α, p, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.sum_apply, Matrix.vecMulVec_apply]
    calc ∑ j : Fin r₁, (∑ k : Fin m, v j k * p k) * v j i
        = ∑ j : Fin r₁, ∑ k : Fin m, v j i * v j k * p k := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : Fin m, ∑ j : Fin r₁, v j i * v j k * p k := Finset.sum_comm
      _ = ∑ k : Fin m, (∑ j : Fin r₁, v j i * v j k) * p k := by
            refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul ..).symm
  have hsum_α2 : ∑ j : Fin r₁, (α j) ^ 2 = (w - u) ⬝ᵥ E₁⁻¹.mulVec (w - u) := by
    have hE1_mul : E₁.mulVec (E₁⁻¹.mulVec (w - u)) = w - u := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hE₁u, Matrix.one_mulVec]
    set p := E₁⁻¹.mulVec (w - u)
    have hp : (w - u) ⬝ᵥ p = p ⬝ᵥ E₁.mulVec p := by
      rw [← hE1_mul, dotProduct_comm]
    rw [hp]
    simp only [α, p, E₁, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
    calc (∑ k, v j k * p k) ^ 2
        = (∑ k, p k * v j k) * (∑ l, p l * v j l) := by
            rw [sq]; congr 1 <;> refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      _ = ∑ k, p k * ∑ l, v j k * v j l * p l := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
  have hric := riccati_sum_rank1 hK₀sym (by rw [Matrix.transpose_add, hK₀sym, hE₂_pd.1]) v hc₂
    (fun k hk => by simpa using hdet_grid k 0 hk (Nat.zero_le _))
    (fun k hk => by
      have h := hdet_grid k r₂ hk le_rfl
      have hcomm : K₀ + E₂ + (∑ j : Fin r₁, if (j : ℕ) < k then Matrix.vecMulVec (v j) (v j) else 0) =
          K₀ + (∑ j : Fin r₁, if (j : ℕ) < k then Matrix.vecMulVec (v j) (v j) else 0) + E₂ := by abel
      rw [hSr₂] at h; rw [← hcomm] at h; exact h)
    hf_path
    (fun k hk => by
      have hsym_k : (K₀ + ∑ j : Fin r₁, if (j : ℕ) < k then Matrix.vecMulVec (v j) (v j) else 0)ᵀ =
          K₀ + ∑ j : Fin r₁, if (j : ℕ) < k then Matrix.vecMulVec (v j) (v j) else 0 := by
        rw [Matrix.transpose_add, hK₀sym, Matrix.transpose_sum]; congr 1
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [vecMulVec_symm]
      have hcomm : K₀ + E₂ + (∑ j : Fin r₁, if (j : ℕ) < k then Matrix.vecMulVec (v j) (v j) else 0) =
          (K₀ + ∑ j : Fin r₁, if (j : ℕ) < k then Matrix.vecMulVec (v j) (v j) else 0) + E₂ := by abel
      rw [hcomm]
      exact inv_sub_inv_psd_sum_rank1 hsym_k w_dec (fun l hl => hdet_grid k l hk hl))
    u α
  dsimp only at hric
  have hcomm12 : K₂ + E₁ = K₁₂ := by dsimp only [K₂, K₁₂]; abel
  have hw_eq : u + ∑ j : Fin r₁, α j • v j = w := by rw [hsum_αv]; abel
  rw [hcomm12, hw_eq, hsum_α2] at hric
  -- Multiply `hric` by `f₁ = d₁₂ - c₂ * d₁ = c₁ * (d₂ - c₂ * d₀) > 0`:
  have hH01 : 0 ≤ (w - u) ⬝ᵥ E₁⁻¹.mulVec (w - u) * (d₁₂ - c₂ * d₁) -
      w ⬝ᵥ (A₁₂ - c₂ • A₁).mulVec w + c₁ * (u ⬝ᵥ (A₂ - c₂ • A₀).mulVec u) := by
    have hmul := mul_nonneg (le_of_lt hf₁) hric
    have hG0_mul : (d₁₂ - c₂ * d₁) *
        (u ⬝ᵥ ((d₂ - c₂ * d₀)⁻¹ • (d₂ • K₂⁻¹ - (c₂ * d₀) • K₀⁻¹)).mulVec u) =
        c₁ * (u ⬝ᵥ (A₂ - c₂ • A₀).mulVec u) := by
      rw [hf₁_eq]; dsimp only [A₂, A₀]
      simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, smul_eq_mul]
      field_simp [ne_of_gt hf₀]; dsimp only [d₂, d₀]; ring
    have hG1_mul : (d₁₂ - c₂ * d₁) *
        (w ⬝ᵥ ((d₁₂ - c₂ * d₁)⁻¹ • (d₁₂ • K₁₂⁻¹ - (c₂ * d₁) • K₁⁻¹)).mulVec w) =
        w ⬝ᵥ (A₁₂ - c₂ • A₁).mulVec w := by
      dsimp only [A₁₂, A₁]
      simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, smul_eq_mul]
      field_simp [ne_of_gt hf₁]; dsimp only [d₁₂, d₁]; ring
    linarith
  -- Now expand the 3-vector quadratic form using the exact kernel shift `z = E₂⁻¹ *ᵥ w₂`!
  have hE₂z : E₂.mulVec z = w₂ := by
    dsimp only [z]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hE₂u, Matrix.one_mulVec]
  have hw2_q : w₂ ⬝ᵥ E₂⁻¹.mulVec w₂ = z ⬝ᵥ E₂.mulVec z := by
    change w₂ ⬝ᵥ z = z ⬝ᵥ E₂.mulVec z; rw [← hE₂z, dotProduct_comm]
  have hw1_eq : w₁ = (w - u) + E₁.mulVec z := by
    dsimp only [w, u, K₁]; rw [Matrix.add_mulVec]; abel
  have hw1_q : w₁ ⬝ᵥ E₁⁻¹.mulVec w₁ =
      (w - u) ⬝ᵥ E₁⁻¹.mulVec (w - u) + 2 * ((w - u) ⬝ᵥ z) + z ⬝ᵥ E₁.mulVec z := by
    rw [hw1_eq]
    have hE1_inv_E1 : E₁⁻¹.mulVec (E₁.mulVec z) = z := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hE₁u, Matrix.one_mulVec]
    have hcross : (E₁.mulVec z) ⬝ᵥ E₁⁻¹.mulVec (w - u) = (w - u) ⬝ᵥ z := by
      rw [dot_mulVec_comm, hE₁inv_sym, hE1_inv_E1, dotProduct_comm]
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hE1_inv_E1, hcross]
    have hsym_e1 : (E₁.mulVec z) ⬝ᵥ z = z ⬝ᵥ E₁.mulVec z := dotProduct_comm _ _
    linarith
  -- Kernel shift expansion for any symmetric invertible `K`:
  -- `(y + K z)ᵀ (det(K) K⁻¹) (y + K z) = yᵀ (det(K) K⁻¹) y + 2 det(K) (y ⬝ᵥ z) + det(K) (zᵀ K z)`!
  have hshift : ∀ (K : Matrix (Fin m) (Fin m) ℝ) (hKs : Kᵀ = K) (hKd : K.det ≠ 0) (y : Fin m → ℝ),
      (y + K.mulVec z) ⬝ᵥ (K.det • K⁻¹).mulVec (y + K.mulVec z) =
        y ⬝ᵥ (K.det • K⁻¹).mulVec y + 2 * K.det * (y ⬝ᵥ z) + K.det * (z ⬝ᵥ K.mulVec z) := by
    intro K hKs hKd y
    have hKu : IsUnit K.det := isUnit_iff_ne_zero.mpr hKd
    have hKinvK : K⁻¹.mulVec (K.mulVec z) = z := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hKu, Matrix.one_mulVec]
    have hcross : (K.mulVec z) ⬝ᵥ K⁻¹.mulVec y = y ⬝ᵥ z := by
      rw [dot_mulVec_comm, inv_transpose_of_symm hKs hKd, hKinvK, dotProduct_comm]
    simp only [Matrix.smul_mulVec, Matrix.mulVec_add, dotProduct_smul, dotProduct_add,
      add_dotProduct, smul_eq_mul, hKinvK, hcross]
    have hsym_k : (K.mulVec z) ⬝ᵥ z = z ⬝ᵥ K.mulVec z := dotProduct_comm _ _
    rw [hsym_k]; ring
  have hv0_eq : v₀ = u + K₀.mulVec z := by dsimp only [u]; abel
  have hv1_eq : v₀ + w₁ = w + K₁.mulVec z := by dsimp only [w]; abel
  have hv2_eq : v₀ + w₂ = u + K₂.mulVec z := by
    dsimp only [u, K₂]; rw [Matrix.add_mulVec, hE₂z]; abel
  have hv12_eq : v₀ + w₁ + w₂ = w + K₁₂.mulVec z := by
    dsimp only [w, K₁₂, K₁]; rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, hE₂z]; abel
  have hK1sym : K₁ᵀ = K₁ := by rw [Matrix.transpose_add, hK₀sym, hE₁_pd.1]
  have hK2sym : K₂ᵀ = K₂ := by rw [Matrix.transpose_add, hK₀sym, hE₂_pd.1]
  have hK12sym : K₁₂ᵀ = K₁₂ := by rw [Matrix.transpose_add, hK1sym, hE₂_pd.1]
  rw [hv12_eq, hv2_eq, hv1_eq, hv0_eq,
      hshift K₁₂ hK12sym (ne_of_gt hd₁₂) w, hshift K₂ hK2sym (ne_of_gt hd₂) u,
      hshift K₁ hK1sym (ne_of_gt hd₁) w, hshift K₀ hK₀sym (ne_of_gt hd₀) u,
      hw1_q, hw2_q]
  have hK1_z : z ⬝ᵥ K₁.mulVec z = z ⬝ᵥ K₀.mulVec z + z ⬝ᵥ E₁.mulVec z := by
    dsimp only [K₁]; rw [Matrix.add_mulVec, dotProduct_add]
  have hK2_z : z ⬝ᵥ K₂.mulVec z = z ⬝ᵥ K₀.mulVec z + z ⬝ᵥ E₂.mulVec z := by
    dsimp only [K₂]; rw [Matrix.add_mulVec, dotProduct_add]
  have hK12_z : z ⬝ᵥ K₁₂.mulVec z = z ⬝ᵥ K₀.mulVec z + z ⬝ᵥ E₁.mulVec z + z ⬝ᵥ E₂.mulVec z := by
    dsimp only [K₁₂]; rw [Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add]
  rw [hK12_z, hK2_z, hK1_z]
  have hwu_z : (w - u) ⬝ᵥ z = w ⬝ᵥ z - u ⬝ᵥ z := sub_dotProduct w u z
  rw [hwu_z]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hH01
  dsimp only [A₁₂, A₂, A₁, A₀, d₁₂, d₂, d₁, d₀] at hH01 heq0 ⊢
  linear_combination hH01 + (2 * (u ⬝ᵥ z) + z ⬝ᵥ K₀.mulVec z) * heq0

/-! ## Part 3: General-`d` Schur Complement, `2`-Block Root Localization, and `F₂(a_G; B₀) ≥ 0` -/

/-- Top-left `m × m` principal submatrix of an `(m + 1) × (m + 1)` matrix. -/
def topLeft {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => M i.castSucc j.castSucc

/-- Last column (first `m` entries) of an `(m + 1) × (m + 1)` matrix. -/
def lastCol {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Fin m → ℝ :=
  fun i => M i.castSucc (Fin.last m)

/-- First `m` coordinates of a vector in `ℝ^(m + 1)`. -/
def topVec {m : ℕ} (x : Fin (m + 1) → ℝ) : Fin m → ℝ :=
  fun i => x i.castSucc

/-- Zero-bordered embedding of an `m × m` matrix into `(m + 1) × (m + 1)`. -/
def embedLast {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j =>
    Fin.lastCases 0 (fun i' => Fin.lastCases 0 (fun j' => A i' j') j) i

/-- Last standard basis vector `e_m : Fin (m + 1) → ℝ`. -/
def eLast (m : ℕ) : Fin (m + 1) → ℝ :=
  Pi.single (Fin.last m) 1

lemma topLeft_isSymPD {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hM : IsSymPD M) :
    IsSymPD (topLeft M) := by
  refine ⟨?_, fun v hv => ?_⟩
  · ext i j; have := congr_fun (congr_fun hM.1 i.castSucc) j.castSucc
    simpa [topLeft, Matrix.transpose_apply] using this
  · let v' : Fin (m + 1) → ℝ := Fin.snoc v 0
    have hv' : v' ≠ 0 := fun h0 => hv (by
      ext i; have := congr_fun h0 i.castSucc; simpa [v', Fin.snoc_castSucc] using this)
    have hq : v' ⬝ᵥ M.mulVec v' = v ⬝ᵥ (topLeft M).mulVec v := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc, v', Fin.snoc_castSucc,
        Fin.snoc_last, zero_mul, mul_zero, add_zero, topLeft, Matrix.of_apply]
    rw [← hq]; exact hM.2 v' hv'

/-- General-`d` Schur complement determinant formula for an `(m + 1) × (m + 1)` symmetric matrix
with invertible top-left `m × m` block `K = topLeft M`. -/
lemma det_schur_last {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hMsym : Mᵀ = M) (hKdet : (topLeft M).det ≠ 0) :
    M.det = M (Fin.last m) (Fin.last m) * (topLeft M).det -
      lastCol M ⬝ᵥ ((topLeft M).det • (topLeft M)⁻¹).mulVec (lastCol M) := by
  set K := topLeft M
  set b := lastCol M
  set w := K⁻¹.mulVec b
  have hKu : IsUnit K.det := isUnit_iff_ne_zero.mpr hKdet
  have hKsym : Kᵀ = K := by
    ext i j; have := congr_fun (congr_fun hMsym i.castSucc) j.castSucc
    simpa [K, topLeft, Matrix.transpose_apply] using this
  have hKinv_sym : K⁻¹ᵀ = K⁻¹ := inv_transpose_of_symm hKsym hKdet
  have hKw : K.mulVec w = b := by
    dsimp only [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hKu, Matrix.one_mulVec]
  -- Unit lower-triangular elimination matrix `L`:
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j =>
    Fin.lastCases (Fin.lastCases 1 (fun j' => -w j') j)
      (fun i' => Fin.lastCases 0 (fun j' => if i' = j' then 1 else 0) j) i
  have hL_tri : Lᵀ.BlockTriangular id := by
    intro i j hij
    simp only [Matrix.transpose_apply]
    revert hij
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · intro hij
      exfalso; change Fin.last m < i at hij; exact not_lt_of_ge (Fin.le_last i) hij
    · refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro _; simp [L]
      · intro hij
        simp only [L, Matrix.of_apply, Fin.lastCases_castSucc]
        change j'.castSucc < i'.castSucc at hij
        have hne : j' ≠ i' := fun h => ne_of_lt hij (by simp [h])
        simp [hne]
  have hL_det : L.det = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hL_tri, Fin.prod_univ_castSucc]
    simp [L]
  -- Compute `(L * M)` on the last row: `(L * M) (Fin.last m) j' = 0` for `j' < m`,
  -- and `(L * M) (Fin.last m) (Fin.last m) = M_{mm} - b ⬝ᵥ w`!
  have hLM_top : ∀ (i' j' : Fin m), (L * M) i'.castSucc j'.castSucc = K i' j' := by
    intro i' j'
    simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, L, Matrix.of_apply, Fin.lastCases_castSucc,
      Fin.lastCases_last, zero_mul, add_zero, ite_mul, one_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, K, topLeft]
  have hLM_last_cast : ∀ j' : Fin m, (L * M) (Fin.last m) j'.castSucc = 0 := by
    intro j'
    simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, L, Matrix.of_apply, Fin.lastCases_last,
      Fin.lastCases_castSucc, one_mul, neg_mul, Finset.sum_neg_distrib]
    have hMb : M (Fin.last m) j'.castSucc = b j' := by
      have := congr_fun (congr_fun hMsym (Fin.last m)) j'.castSucc
      simpa [b, lastCol, Matrix.transpose_apply] using this.symm
    have hKw_j : ∑ x : Fin m, w x * M x.castSucc j'.castSucc = b j' := by
      have h := congr_fun hKw j'
      simp only [Matrix.mulVec, dotProduct, K, topLeft, Matrix.of_apply] at h
      rw [← h]; refine Finset.sum_congr rfl fun x _ => ?_
      have hx := congr_fun (congr_fun hKsym j') x
      simp only [K, topLeft, Matrix.of_apply, Matrix.transpose_apply] at hx
      rw [← hx, mul_comm]
    linarith
  have hLM_last_last : (L * M) (Fin.last m) (Fin.last m) = M (Fin.last m) (Fin.last m) - b ⬝ᵥ w := by
    simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, L, Matrix.of_apply, Fin.lastCases_last,
      Fin.lastCases_castSucc, one_mul, neg_mul, Finset.sum_neg_distrib, dotProduct, b, lastCol]
    have hsum : ∑ x : Fin m, w x * M x.castSucc (Fin.last m) =
        ∑ x : Fin m, M x.castSucc (Fin.last m) * w x :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    linarith
  -- Laplace expansion of `(L * M).det` along the last row `Fin.last m`:
  have hdet_LM : (L * M).det = (M (Fin.last m) (Fin.last m) - b ⬝ᵥ w) * K.det := by
    rw [Matrix.det_succ_row (L * M) (Fin.last m), Fin.sum_univ_castSucc]
    have hzeros : ∑ j : Fin m, (-1 : ℝ) ^ ((Fin.last m : ℕ) + (j.castSucc : ℕ)) *
        (L * M) (Fin.last m) j.castSucc * ((L * M).submatrix (Fin.last m).succAbove j.castSucc.succAbove).det = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hLM_last_cast j, mul_zero, zero_mul]
    rw [hzeros, zero_add, hLM_last_last]
    have hpow : (-1 : ℝ) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    have hsub : (L * M).submatrix (Fin.last m).succAbove (Fin.last m).succAbove = K := by
      ext i j; simp only [Matrix.submatrix_apply, Fin.succAbove_last, hLM_top]
    rw [hpow, one_mul, hsub]
  have hdet_eq : M.det = (L * M).det := by rw [Matrix.det_mul, hL_det, one_mul]
  rw [hdet_eq, hdet_LM, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  dsimp only [w]; ring

/-- General-`d` Schur-complement inequality for any symmetric PD `(m + 1) × (m + 1)` matrix `E`. -/
lemma schur_le_last {m : ℕ} {E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hE : IsSymPD E) :
    lastCol E ⬝ᵥ (topLeft E)⁻¹.mulVec (lastCol E) ≤ E (Fin.last m) (Fin.last m) := by
  have hEm : IsSymPD (topLeft E) := topLeft_isSymPD hE
  have hdetE : 0 < E.det := isSymPD_det_pos hE
  have hdetEm : 0 < (topLeft E).det := isSymPD_det_pos hEm
  have hsch := det_schur_last hE.1 (ne_of_gt hdetEm)
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hsch
  nlinarith

/-- Adding `s • eLast m (eLast m)ᵀ` to an `(m + 1) × (m + 1)` matrix adds `s * (topLeft M).det`
to `M.det`. -/
lemma det_add_eLast {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (s : ℝ) :
    (M + s • Matrix.vecMulVec (eLast m) (eLast m)).det = M.det + s * (topLeft M).det := by
  have hrow : M + s • Matrix.vecMulVec (eLast m) (eLast m) =
      M.updateRow (Fin.last m) (M (Fin.last m) + s • eLast m) := by
    ext i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, eLast,
        Pi.single_eq_same, one_mul, smul_eq_mul, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply]
    · have hne : i'.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i'
      simp [Matrix.updateRow_ne hne, Matrix.vecMulVec_apply, eLast, Pi.single_eq_of_ne hne]
  rw [hrow, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul]
  congr 2
  rw [Matrix.det_succ_row _ (Fin.last m), Fin.sum_univ_castSucc]
  have hzeros : ∑ j : Fin m, (-1 : ℝ) ^ ((Fin.last m : ℕ) + (j.castSucc : ℕ)) *
      (M.updateRow (Fin.last m) (eLast m)) (Fin.last m) j.castSucc *
      ((M.updateRow (Fin.last m) (eLast m)).submatrix (Fin.last m).succAbove j.castSucc.succAbove).det = 0 :=
    Finset.sum_eq_zero fun j _ => by
      simp [Matrix.updateRow_self, eLast, Pi.single_eq_of_ne (Fin.castSucc_ne_last j)]
  rw [hzeros, zero_add]
  have hpow : (-1 : ℝ) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
    rw [← two_mul, pow_mul]; norm_num
  have hsub : (M.updateRow (Fin.last m) (eLast m)).submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
      topLeft M := by
    ext i j; simp [Matrix.submatrix_apply, Fin.succAbove_last,
      Matrix.updateRow_ne (Fin.castSucc_ne_last i), topLeft]
  rw [hpow, one_mul, hsub]
  simp [Matrix.updateRow_self, eLast]

/-- `2`-block alternating determinant quadratic `F2` in any dimension `d`. -/
def F2 {d : ℕ} (B E₁ E₂ : Matrix (Fin d) (Fin d) ℝ) (c₁ c₂ : ℝ) (x y : Fin d → ℝ) (t : ℝ) : ℝ :=
  F1 (B + E₂) E₁ c₁ x y t - c₂ * F1 B E₁ c₁ x y t

/-- Quadratic coefficients `(p₀, p₁, p₂)` of `F2 B E₁ E₂ c₁ c₂ x y t` extracted at `t = 0, 1, -1`. -/
noncomputable def F2_coeffs {d : ℕ} (B E₁ E₂ : Matrix (Fin d) (Fin d) ℝ) (c₁ c₂ : ℝ) (x y : Fin d → ℝ) :
    ℝ × ℝ × ℝ :=
  let f0 := F2 B E₁ E₂ c₁ c₂ x y 0
  let fp := F2 B E₁ E₂ c₁ c₂ x y 1
  let fm := F2 B E₁ E₂ c₁ c₂ x y (-1)
  (f0, (fp - fm) / 2, (fp + fm) / 2 - f0)

/-- Smaller root `a₂` of `F2 B E₁ E₂ c₁ c₂ x y t = 0`. -/
noncomputable def a2Root {d : ℕ} (B E₁ E₂ : Matrix (Fin d) (Fin d) ℝ) (c₁ c₂ : ℝ)
    (x y : Fin d → ℝ) : ℝ :=
  let q := F2_coeffs B E₁ E₂ c₁ c₂ x y
  (-q.2.1 - Real.sqrt (q.2.1 ^ 2 - 4 * q.1 * q.2.2)) / (2 * q.2.2)

/-- For any PD `B` and PSD `E₁, E₂`, `F2 B E₁ E₂ c₁ c₂ x y t` is quadratic in `t`. -/
lemma F2_eq_quad {d : ℕ} {B E₁ E₂ : Matrix (Fin d) (Fin d) ℝ}
    (hB : IsSymPD B) (hE₁ : IsSymPSD E₁) (hE₂ : IsSymPSD E₂)
    (c₁ c₂ : ℝ) (x y : Fin d → ℝ) (t : ℝ) :
    F2 B E₁ E₂ c₁ c₂ x y t =
      (F2_coeffs B E₁ E₂ c₁ c₂ x y).1 +
      (F2_coeffs B E₁ E₂ c₁ c₂ x y).2.1 * t +
      (F2_coeffs B E₁ E₂ c₁ c₂ x y).2.2 * t ^ 2 := by
  have hB1 : IsSymPD (B + E₁) := isSymPD_add_isSymPSD hB hE₁
  have hB2 : IsSymPD (B + E₂) := isSymPD_add_isSymPSD hB hE₂
  have hB12 : IsSymPD (B + E₂ + E₁) := isSymPD_add_isSymPSD hB2 hE₁
  have hquad : ∀ (M : Matrix (Fin d) (Fin d) ℝ), IsSymPD M →
      ∃ d0 d1 d2 : ℝ, ∀ s : ℝ, (M + s • rank2 x y).det = d0 + d1 * s + d2 * s ^ 2 := fun M hM => by
    refine ⟨M.det, M.det * (gram2 M⁻¹ x y 0 0 + gram2 M⁻¹ x y 1 1), M.det * (gram2 M⁻¹ x y).det, fun s => ?_⟩
    rw [det_add_smul_rank2 M x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hM)) s]; ring
  obtain ⟨a0, a1, a2, ha⟩ := hquad (B + E₂ + E₁) hB12
  obtain ⟨b0, b1, b2, hb⟩ := hquad (B + E₂) hB2
  obtain ⟨d0, d1, d2, hd⟩ := hquad (B + E₁) hB1
  obtain ⟨e0, e1, e2, he⟩ := hquad B hB
  dsimp only [F2_coeffs, F2, F1]
  rw [ha t, hb t, hd t, he t, ha 0, hb 0, hd 0, he 0,
      ha 1, hb 1, hd 1, he 1, ha (-1), hb (-1), hd (-1), he (-1)]
  ring

/-- **Key 3-line `2 × 2` negative-definiteness lemma (discharges ALL grid determinants in every dimension!)**:
If `M ⪯ M_max` are symmetric PD, `t < 0`, and `-(1 + t • gram2 M_max⁻¹ x y)` is symmetric PD,
then `0 < (M + t • rank2 x y).det`. -/
lemma det_add_smul_rank2_pos_of_neg_gram {m : ℕ} {M M_max : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsSymPD M) (hMmax : IsSymPD M_max)
    (hinv_diff : IsSymPSD (M⁻¹ - M_max⁻¹)) {x y : Fin m → ℝ} {t : ℝ} (ht : t < 0)
    (hneg : IsSymPD (-(1 + t • gram2 M_max⁻¹ x y))) :
    0 < (M + t • rank2 x y).det := by
  have hG_diff : IsSymPSD (gram2 M⁻¹ x y - gram2 M_max⁻¹ x y) := by
    have hsym_M : (gram2 M⁻¹ x y)ᵀ = gram2 M⁻¹ x y := by
      ext i j; simp only [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> simp [gram2]
      · exact dot_mulVec_symm (inv_transpose_of_symm hM.1 (isSymPD_det_ne_zero hM)) y x
      · exact dot_mulVec_symm (inv_transpose_of_symm hM.1 (isSymPD_det_ne_zero hM)) x y
    have hsym_max : (gram2 M_max⁻¹ x y)ᵀ = gram2 M_max⁻¹ x y := by
      ext i j; simp only [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> simp [gram2]
      · exact dot_mulVec_symm (inv_transpose_of_symm hMmax.1 (isSymPD_det_ne_zero hMmax)) y x
      · exact dot_mulVec_symm (inv_transpose_of_symm hMmax.1 (isSymPD_det_ne_zero hMmax)) x y
    refine ⟨by rw [Matrix.transpose_sub, hsym_M, hsym_max], fun v => ?_⟩
    have hvec : v ⬝ᵥ (gram2 M⁻¹ x y - gram2 M_max⁻¹ x y).mulVec v =
        (v 0 • x + v 1 • y) ⬝ᵥ (M⁻¹ - M_max⁻¹).mulVec (v 0 • x + v 1 • y) := by
      have hL : v ⬝ᵥ (gram2 M⁻¹ x y - gram2 M_max⁻¹ x y).mulVec v =
          v 0 ^ 2 * (x ⬝ᵥ M⁻¹.mulVec x - x ⬝ᵥ M_max⁻¹.mulVec x) +
          v 0 * v 1 * ((x ⬝ᵥ M⁻¹.mulVec y - x ⬝ᵥ M_max⁻¹.mulVec y) +
            (y ⬝ᵥ M⁻¹.mulVec x - y ⬝ᵥ M_max⁻¹.mulVec x)) +
          v 1 ^ 2 * (y ⬝ᵥ M⁻¹.mulVec y - y ⬝ᵥ M_max⁻¹.mulVec y) := by
        rw [Matrix.sub_mulVec, dotProduct_sub]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, gram2,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      have hR : (v 0 • x + v 1 • y) ⬝ᵥ (M⁻¹ - M_max⁻¹).mulVec (v 0 • x + v 1 • y) =
          v 0 ^ 2 * (x ⬝ᵥ M⁻¹.mulVec x - x ⬝ᵥ M_max⁻¹.mulVec x) +
          v 0 * v 1 * ((x ⬝ᵥ M⁻¹.mulVec y - x ⬝ᵥ M_max⁻¹.mulVec y) +
            (y ⬝ᵥ M⁻¹.mulVec x - y ⬝ᵥ M_max⁻¹.mulVec x)) +
          v 1 ^ 2 * (y ⬝ᵥ M⁻¹.mulVec y - y ⬝ᵥ M_max⁻¹.mulVec y) := by
        simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
          dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      rw [hL, hR]
    rw [hvec]; exact hinv_diff.2 (v 0 • x + v 1 • y)
  have hnegM : IsSymPD (-(1 + t • gram2 M⁻¹ x y)) := by
    have hsplit : -(1 + t • gram2 M⁻¹ x y) =
        -(1 + t • gram2 M_max⁻¹ x y) + (-t) • (gram2 M⁻¹ x y - gram2 M_max⁻¹ x y) := by
      ext i j; simp; ring
    rw [hsplit]
    exact isSymPD_add_isSymPSD hneg ⟨by rw [Matrix.transpose_smul, hG_diff.1], fun v => by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (by linarith) (hG_diff.2 v)⟩
  have hdet_neg_pos : 0 < (1 + t • gram2 M⁻¹ x y).det := by
    have h := isSymPD_det_pos hnegM
    rwa [Matrix.det_neg, Fintype.card_fin, neg_one_pow_two, one_mul] at h
  have hdet_eq : (M + t • rank2 x y).det = M.det * (1 + t • gram2 M⁻¹ x y).det := by
    rw [det_add_smul_rank2 M x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hM)) t]
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      ↓reduceIte, zero_ne_one, one_ne_zero, zero_add]
    ring
  rw [hdet_eq]; exact mul_pos (isSymPD_det_pos hM) hdet_neg_pos

/-! ## Part 3b: Basis-Free Rank-1 Congruence, All-Order `det` Differences, and `F₂(a_G; B₀) ≥ 0` -/

/-- Basis-free congruence isolating a single rank-1 vector `v`: given any `v, w : Fin (m + 1) → ℝ`
with `v ⬝ᵥ w ≠ 0`, there is an invertible matrix `C` whose first `m` columns span `ker(v ⬝ᵥ ·)`
and whose last column is `w`, so `Cᵀ *ᵥ v = (v ⬝ᵥ w) • eLast m` and
`Cᵀ * (v vᵀ) * C = (v ⬝ᵥ w)² • eLast m (eLast m)ᵀ`. -/
lemma congr_rank1_ker {m : ℕ} (v w : Fin (m + 1) → ℝ) (hvw : v ⬝ᵥ w ≠ 0) :
    ∃ C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      C.det ≠ 0 ∧
      Cᵀ.mulVec v = (v ⬝ᵥ w) • eLast m ∧
      (∀ i : Fin m, v ⬝ᵥ (fun r => C r i.castSucc) = 0) ∧
      (fun r => C r (Fin.last m)) = w := by
  let φ : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => v ⬝ᵥ x
      map_add' := fun x y => dotProduct_add v x y
      map_smul' := fun c x => by simp [dotProduct_smul] }
  have hrange : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨(r / (v ⬝ᵥ w)) • w, ?_⟩
    change v ⬝ᵥ ((r / (v ⬝ᵥ w)) • w) = r
    rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hvw]
  have hfin_range : Module.finrank ℝ (LinearMap.range φ) = 1 := by
    rw [hrange, finrank_top, Module.finrank_self]
  have hfin_ker : Module.finrank ℝ (LinearMap.ker φ) = m := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hfin_range, Module.finrank_fin_fun] at hrn
    omega
  let b : Module.Basis (Fin m) ℝ (LinearMap.ker φ) :=
    Module.finBasisOfFinrankEq ℝ (LinearMap.ker φ) hfin_ker
  let C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun r j => Fin.lastCases (w r) (fun j' => (b j' : Fin (m + 1) → ℝ) r) j
  have hC_inj : Function.Injective C.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    have hCz : C.mulVec z = 0 := hz
    have hexp : C.mulVec z = (∑ j' : Fin m, z j'.castSucc • (b j' : Fin (m + 1) → ℝ)) +
        z (Fin.last m) • w := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, C, Matrix.of_apply,
        Fin.lastCases_castSucc, Fin.lastCases_last, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      congr 1
      · refine Finset.sum_congr rfl fun j' _ => mul_comm _ _
      · ring
    have hphi0 : φ (C.mulVec z) = 0 := by rw [hCz, map_zero]
    rw [hexp, map_add, map_sum, map_smul] at hphi0
    have hsum0 : ∑ j' : Fin m, φ (z j'.castSucc • (b j' : Fin (m + 1) → ℝ)) = 0 :=
      Finset.sum_eq_zero fun j' _ => by
        rw [map_smul, LinearMap.mem_ker.mp (b j').2, smul_zero]
    rw [hsum0, zero_add] at hphi0
    have hz_last : z (Fin.last m) = 0 := by
      change z (Fin.last m) * (v ⬝ᵥ w) = 0 at hphi0
      exact (mul_eq_zero.mp hphi0).resolve_right hvw
    rw [hz_last, zero_smul, add_zero] at hexp
    rw [hCz] at hexp
    have hker_sum : ∑ j' : Fin m, z j'.castSucc • b j' = 0 := by
      apply Subtype.ext
      simpa using hexp.symm
    have hz_cast : ∀ j' : Fin m, z j'.castSucc = 0 :=
      Fintype.linearIndependent_iff.mp b.linearIndependent (fun j' => z j'.castSucc) hker_sum
    ext j
    exact Fin.lastCases hz_last hz_cast j
  have hC_det : C.det ≠ 0 := by
    have hu : IsUnit C.det := by
      rw [← Matrix.isUnit_iff_isUnit_det]
      have hsurj : Function.Surjective C.mulVecLin :=
        LinearMap.injective_iff_surjective.mp hC_inj
      let e : (Fin (m + 1) → ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ) :=
        LinearEquiv.ofBijective C.mulVecLin ⟨hC_inj, hsurj⟩
      let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
      have hCD : C * D = 1 := by
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_one]
        apply LinearMap.ext; intro x
        simp only [LinearMap.comp_apply, LinearMap.id_apply, D, Matrix.toLin'_toMatrix']
        exact e.apply_symm_apply x
      have hDC : D * C = 1 := by
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_one]
        apply LinearMap.ext; intro x
        simp only [LinearMap.comp_apply, LinearMap.id_apply, D, Matrix.toLin'_toMatrix']
        exact e.symm_apply_apply x
      exact isUnit_iff_exists.mpr ⟨D, hCD, hDC⟩
    exact isUnit_iff_ne_zero.mp hu
  refine ⟨C, hC_det, ?_, ?_, ?_⟩
  · ext j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, C, Matrix.of_apply,
        Fin.lastCases_last, Pi.smul_apply, eLast, Pi.single_eq_same, smul_eq_mul, mul_one]
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, C, Matrix.of_apply,
        Fin.lastCases_castSucc, Pi.smul_apply, eLast,
        Pi.single_eq_of_ne (Fin.castSucc_ne_last j'), smul_eq_mul, mul_zero]
      have hmem : v ⬝ᵥ (b j' : Fin (m + 1) → ℝ) = 0 := LinearMap.mem_ker.mp (b j').2
      rw [← hmem]; exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  · intro j'
    have hmem : v ⬝ᵥ (b j' : Fin (m + 1) → ℝ) = 0 := LinearMap.mem_ker.mp (b j').2
    simpa [C] using hmem
  · ext r; simp [C]

/-- Iterated forward rank-1 difference of `M.det`:
`iterDiff [v₁, ..., v_r] M = Δ_{v₁ v₁ᵀ} ⋯ Δ_{v_r v_rᵀ} det(M)`. -/
def iterDiff {d : ℕ} : List (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ → ℝ
  | [], M => M.det
  | v :: vs, M => iterDiff vs (M + Matrix.vecMulVec v v) - iterDiff vs M

lemma congr_vecMulVec {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    Cᵀ * Matrix.vecMulVec v v * C = Matrix.vecMulVec (Cᵀ.mulVec v) (Cᵀ.mulVec v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => by ring

lemma topLeft_congr_vecMulVec {m : ℕ} (C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (w : Fin (m + 1) → ℝ) :
    topLeft (Cᵀ * Matrix.vecMulVec w w * C) =
      Matrix.vecMulVec (topVec (Cᵀ.mulVec w)) (topVec (Cᵀ.mulVec w)) := by
  rw [congr_vecMulVec]
  ext i j; simp [topLeft, topVec, Matrix.vecMulVec_apply]

lemma iterDiff_congr_step {m : ℕ} {C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {v : Fin (m + 1) → ℝ} {α : ℝ} (hCv : Cᵀ.mulVec v = α • eLast m) :
    ∀ (vs : List (Fin (m + 1) → ℝ)) (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ),
      C.det ^ 2 * (iterDiff vs (X + Matrix.vecMulVec v v) - iterDiff vs X) =
        α ^ 2 * iterDiff (vs.map fun w => topVec (Cᵀ.mulVec w)) (topLeft (Cᵀ * X * C))
  | [], X => by
    simp only [iterDiff, List.map_nil]
    have h1 : (Cᵀ * (X + Matrix.vecMulVec v v) * C).det = C.det ^ 2 * (X + Matrix.vecMulVec v v).det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
    have h2 : (Cᵀ * X * C).det = C.det ^ 2 * X.det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
    have hsplit : Cᵀ * (X + Matrix.vecMulVec v v) * C =
        Cᵀ * X * C + α ^ 2 • Matrix.vecMulVec (eLast m) (eLast m) := by
      rw [Matrix.mul_add, Matrix.add_mul, congr_vecMulVec, hCv]
      ext i j; simp [Matrix.vecMulVec_apply]; ring
    rw [mul_sub, ← h1, ← h2, hsplit, det_add_eLast]; ring
  | w :: ws, X => by
    simp only [iterDiff, List.map_cons]
    have hcomm1 : X + Matrix.vecMulVec v v + Matrix.vecMulVec w w =
        X + Matrix.vecMulVec w w + Matrix.vecMulVec v v := by abel
    rw [hcomm1]
    have hA := iterDiff_congr_step hCv ws (X + Matrix.vecMulVec w w)
    have hB := iterDiff_congr_step hCv ws X
    have htop : topLeft (Cᵀ * (X + Matrix.vecMulVec w w) * C) =
        topLeft (Cᵀ * X * C) + Matrix.vecMulVec (topVec (Cᵀ.mulVec w)) (topVec (Cᵀ.mulVec w)) := by
      rw [Matrix.mul_add, Matrix.add_mul, ← topLeft_congr_vecMulVec]
      ext i j; simp [topLeft]
    rw [htop] at hA
    linear_combination hA - hB

/-- **All-order rank-1 difference nonnegativity of `det`**:
for EVERY dimension `d`, EVERY list of vectors `vs`, and EVERY symmetric PD `M`,
`Δ_{v₁ v₁ᵀ} ⋯ Δ_{v_r v_rᵀ} det(M) ≥ 0`. -/
theorem iterDiff_nonneg : ∀ {d : ℕ} (vs : List (Fin d → ℝ)) {M : Matrix (Fin d) (Fin d) ℝ},
    IsSymPD M → 0 ≤ iterDiff vs M
  | _, [], _, hM => le_of_lt (isSymPD_det_pos hM)
  | 0, v :: vs, M, _ => by
    have h0 : Matrix.vecMulVec v v = 0 := by ext i; exact Fin.elim0 i
    simp [iterDiff, h0]
  | m + 1, v :: vs, M, hM => by
    by_cases hv : v = 0
    · simp [iterDiff, hv]
    · have hvv : v ⬝ᵥ v ≠ 0 := by
        intro h0
        apply hv; ext i
        have hsum : ∑ j : Fin (m + 1), v j ^ 2 = 0 := by
          simpa [dotProduct, sq] using h0
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).mp hsum i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp hi
      obtain ⟨C, hCdet, hCv, _, _⟩ := congr_rank1_ker v v hvv
      have hCMC : IsSymPD (Cᵀ * M * C) := by
        refine ⟨by rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hM.1, Matrix.mul_assoc],
          fun z hz => ?_⟩
        have hCz : C.mulVec z ≠ 0 := by
          intro h0
          have h1 : C⁻¹.mulVec (C.mulVec z) = 0 := by rw [h0, Matrix.mulVec_zero]
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hCdet),
            Matrix.one_mulVec] at h1
          exact hz h1
        have hq : z ⬝ᵥ (Cᵀ * M * C).mulVec z = (C.mulVec z) ⬝ᵥ M.mulVec (C.mulVec z) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        rw [hq]; exact hM.2 _ hCz
      have hstep := iterDiff_congr_step hCv vs M
      have hih : 0 ≤ iterDiff (vs.map fun w => topVec (Cᵀ.mulVec w)) (topLeft (Cᵀ * M * C)) :=
        iterDiff_nonneg _ (topLeft_isSymPD hCMC)
      have hC2 : 0 < C.det ^ 2 := sq_pos_of_ne_zero hCdet
      have hprod : 0 ≤ C.det ^ 2 * iterDiff (v :: vs) M := by
        change 0 ≤ C.det ^ 2 * (iterDiff vs (M + Matrix.vecMulVec v v) - iterDiff vs M)
        rw [hstep]; exact mul_nonneg (sq_nonneg _) hih
      nlinarith

/-- Telescoping helper: adding a sum of rank-1 matrices decomposes into a sum of single rank-1 steps. -/
lemma diff_sum_vecMulVec {d m : ℕ} (f : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (B : Matrix (Fin d) (Fin d) ℝ) (u : Fin m → Fin d → ℝ) :
    f (B + ∑ i : Fin m, Matrix.vecMulVec (u i) (u i)) - f B =
      ∑ k : Fin m,
        (f (B + (∑ i : Fin m, if (i : ℕ) < k then Matrix.vecMulVec (u i) (u i) else 0) +
            Matrix.vecMulVec (u k) (u k)) -
         f (B + ∑ i : Fin m, if (i : ℕ) < k then Matrix.vecMulVec (u i) (u i) else 0)) := by
  suffices h : ∀ n : ℕ, n ≤ m →
      f (B + ∑ i : Fin m, if (i : ℕ) < n then Matrix.vecMulVec (u i) (u i) else 0) - f B =
        ∑ k : Fin m, if (k : ℕ) < n then
          (f (B + (∑ i : Fin m, if (i : ℕ) < k then Matrix.vecMulVec (u i) (u i) else 0) +
              Matrix.vecMulVec (u k) (u k)) -
           f (B + ∑ i : Fin m, if (i : ℕ) < k then Matrix.vecMulVec (u i) (u i) else 0))
        else 0 by
    simpa only [sum_lt_full] using h m le_rfl
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have hn_lt : n < m := Nat.lt_of_succ_le hn
    rw [sum_lt_succ (fun i => Matrix.vecMulVec (u i) (u i)) hn_lt, ← add_assoc,
        sum_lt_succ (fun k : Fin m =>
          f (B + (∑ i : Fin m, if (i : ℕ) < k then Matrix.vecMulVec (u i) (u i) else 0) +
              Matrix.vecMulVec (u k) (u k)) -
          f (B + ∑ i : Fin m, if (i : ℕ) < k then Matrix.vecMulVec (u i) (u i) else 0)) hn_lt]
    linarith [ih (Nat.le_of_lt hn_lt)]

lemma iterDiff_singleton {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsSymPD M) (z : Fin d → ℝ) :
    iterDiff [z] M = M.det * (z ⬝ᵥ M⁻¹.mulVec z) := by
  simp only [iterDiff]
  rw [det_add_vecMulVec (isSymPD_det_ne_zero hM) z]; ring

lemma iterDiff_pair {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsSymPD M) (x y : Fin d → ℝ) :
    iterDiff [x, y] M = M.det * (gram2 M⁻¹ x y).det := by
  simp only [iterDiff]
  have h1 : M + Matrix.vecMulVec x x + Matrix.vecMulVec y y = M + (1 : ℝ) • rank2 x y := by
    simp [rank2, add_assoc]
  rw [h1, det_add_smul_rank2 M x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hM)) 1,
      det_add_vecMulVec (isSymPD_det_ne_zero hM) x,
      det_add_vecMulVec (isSymPD_det_ne_zero hM) y]
  simp only [gram2, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, one_pow]
  ring

/-- Supermodularity of `M ↦ M.det * (gram2 M⁻¹ x y).det` (order-4 difference of `det`). -/
lemma det_mul_gram2_det_supermod {d m₁ m₂ : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsSymPD B)
    (u : Fin m₁ → Fin d → ℝ) (v : Fin m₂ → Fin d → ℝ) (x y : Fin d → ℝ) :
    let E₁ := ∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)
    let E₂ := ∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j)
    let f (M : Matrix (Fin d) (Fin d) ℝ) := M.det * (gram2 M⁻¹ x y).det
    0 ≤ f (B + E₁ + E₂) - f (B + E₁) - f (B + E₂) + f B := by
  intro E₁ E₂ f
  have hpd : ∀ (M : Matrix (Fin d) (Fin d) ℝ), IsSymPD M → iterDiff [x, y] M = f M :=
    fun M hM => iterDiff_pair hM x y
  have hE₁psd : IsSymPSD E₁ := isSymPSD_sum Finset.univ _ fun i _ => isSymPSD_vecMulVec_self (u i)
  have hE₂psd : IsSymPSD E₂ := isSymPSD_sum Finset.univ _ fun j _ => isSymPSD_vecMulVec_self (v j)
  rw [← hpd _ (isSymPD_add_isSymPSD (isSymPD_add_isSymPSD hB hE₁psd) hE₂psd),
      ← hpd _ (isSymPD_add_isSymPSD hB hE₁psd),
      ← hpd _ (isSymPD_add_isSymPSD hB hE₂psd),
      ← hpd _ hB]
  let g (M : Matrix (Fin d) (Fin d) ℝ) := iterDiff [x, y] (M + E₁) - iterDiff [x, y] M
  have h1 : iterDiff [x, y] (B + E₁ + E₂) - iterDiff [x, y] (B + E₁) - iterDiff [x, y] (B + E₂) +
      iterDiff [x, y] B = g (B + E₂) - g B := by
    dsimp only [g]; rw [show B + E₂ + E₁ = B + E₁ + E₂ by abel]; ring
  rw [h1, diff_sum_vecMulVec g B v]
  refine Finset.sum_nonneg fun k _ => ?_
  set Bk := B + ∑ j : Fin m₂, if (j : ℕ) < k then Matrix.vecMulVec (v j) (v j) else 0
  have hBk : IsSymPD Bk := isSymPD_add_isSymPSD hB (isSymPSD_sum Finset.univ _ fun j _ => by
    split_ifs
    · exact isSymPSD_vecMulVec_self (v j)
    · exact ⟨Matrix.transpose_zero, fun _ => by simp⟩)
  let hfun (M : Matrix (Fin d) (Fin d) ℝ) :=
    iterDiff [x, y] (M + Matrix.vecMulVec (v k) (v k)) - iterDiff [x, y] M
  have h2 : g (Bk + Matrix.vecMulVec (v k) (v k)) - g Bk = hfun (Bk + E₁) - hfun Bk := by
    dsimp only [g, hfun]; rw [show Bk + Matrix.vecMulVec (v k) (v k) + E₁ =
      Bk + E₁ + Matrix.vecMulVec (v k) (v k) by abel]; ring
  rw [h2, diff_sum_vecMulVec hfun Bk u]
  refine Finset.sum_nonneg fun l _ => ?_
  set Bkl := Bk + ∑ i : Fin m₁, if (i : ℕ) < l then Matrix.vecMulVec (u i) (u i) else 0
  have hBkl : IsSymPD Bkl := isSymPD_add_isSymPSD hBk (isSymPSD_sum Finset.univ _ fun i _ => by
    split_ifs
    · exact isSymPSD_vecMulVec_self (u i)
    · exact ⟨Matrix.transpose_zero, fun _ => by simp⟩)
  have h3 : hfun (Bkl + Matrix.vecMulVec (u l) (u l)) - hfun Bkl =
      iterDiff [u l, v k, x, y] Bkl := by
    dsimp only [hfun, iterDiff]
  rw [h3]; exact iterDiff_nonneg [u l, v k, x, y] hBkl

/-- Order-3 supermodularity of `det` for 3 sums of rank-1 matrices (`Δ_{E₁} Δ_{E₂} Δ_{E₃} det(B) ≥ 0`). -/
lemma det_supermod_3 {d m₁ m₂ m₃ : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsSymPD B)
    (u : Fin m₁ → Fin d → ℝ) (v : Fin m₂ → Fin d → ℝ) (w : Fin m₃ → Fin d → ℝ) :
    let E₁ := ∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)
    let E₂ := ∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j)
    let E₃ := ∑ k : Fin m₃, Matrix.vecMulVec (w k) (w k)
    0 ≤ (B + E₁ + E₂ + E₃).det - (B + E₁ + E₂).det - (B + E₁ + E₃).det - (B + E₂ + E₃).det +
        (B + E₁).det + (B + E₂).det + (B + E₃).det - B.det := by
  intro E₁ E₂ E₃
  let g2 (M : Matrix (Fin d) (Fin d) ℝ) :=
    (M + E₁ + E₂).det - (M + E₁).det - (M + E₂).det + M.det
  have h1 : (B + E₁ + E₂ + E₃).det - (B + E₁ + E₂).det - (B + E₁ + E₃).det - (B + E₂ + E₃).det +
      (B + E₁).det + (B + E₂).det + (B + E₃).det - B.det = g2 (B + E₃) - g2 B := by
    dsimp only [g2]
    rw [show B + E₃ + E₁ + E₂ = B + E₁ + E₂ + E₃ by abel,
        show B + E₃ + E₁ = B + E₁ + E₃ by abel,
        show B + E₃ + E₂ = B + E₂ + E₃ by abel]; ring
  rw [h1, diff_sum_vecMulVec g2 B w]
  refine Finset.sum_nonneg fun k _ => ?_
  set Bk := B + ∑ r : Fin m₃, if (r : ℕ) < k then Matrix.vecMulVec (w r) (w r) else 0
  have hBk : IsSymPD Bk := isSymPD_add_isSymPSD hB (isSymPSD_sum Finset.univ _ fun r _ => by
    split_ifs
    · exact isSymPSD_vecMulVec_self (w r)
    · exact ⟨Matrix.transpose_zero, fun _ => by simp⟩)
  let g1 (M : Matrix (Fin d) (Fin d) ℝ) :=
    (M + E₁ + Matrix.vecMulVec (w k) (w k)).det - (M + E₁).det -
    (M + Matrix.vecMulVec (w k) (w k)).det + M.det
  have h2 : g2 (Bk + Matrix.vecMulVec (w k) (w k)) - g2 Bk = g1 (Bk + E₂) - g1 Bk := by
    dsimp only [g2, g1]
    rw [show Bk + Matrix.vecMulVec (w k) (w k) + E₁ + E₂ = Bk + E₂ + E₁ + Matrix.vecMulVec (w k) (w k) by abel,
        show Bk + Matrix.vecMulVec (w k) (w k) + E₁ = Bk + E₁ + Matrix.vecMulVec (w k) (w k) by abel,
        show Bk + Matrix.vecMulVec (w k) (w k) + E₂ = Bk + E₂ + Matrix.vecMulVec (w k) (w k) by abel,
        show Bk + E₂ + E₁ = Bk + E₁ + E₂ by abel]; ring
  rw [h2, diff_sum_vecMulVec g1 Bk v]
  refine Finset.sum_nonneg fun j _ => ?_
  set Bkj := Bk + ∑ r : Fin m₂, if (r : ℕ) < j then Matrix.vecMulVec (v r) (v r) else 0
  have hBkj : IsSymPD Bkj := isSymPD_add_isSymPSD hBk (isSymPSD_sum Finset.univ _ fun r _ => by
    split_ifs
    · exact isSymPSD_vecMulVec_self (v r)
    · exact ⟨Matrix.transpose_zero, fun _ => by simp⟩)
  let g0 (M : Matrix (Fin d) (Fin d) ℝ) :=
    iterDiff [v j, w k] M
  have h3 : g1 (Bkj + Matrix.vecMulVec (v j) (v j)) - g1 Bkj = g0 (Bkj + E₁) - g0 Bkj := by
    dsimp only [g1, g0, iterDiff]
    rw [show Bkj + Matrix.vecMulVec (v j) (v j) + E₁ + Matrix.vecMulVec (w k) (w k) =
          Bkj + E₁ + Matrix.vecMulVec (v j) (v j) + Matrix.vecMulVec (w k) (w k) by abel,
        show Bkj + Matrix.vecMulVec (v j) (v j) + E₁ =
          Bkj + E₁ + Matrix.vecMulVec (v j) (v j) by abel]; ring
  rw [h3, diff_sum_vecMulVec g0 Bkj u]
  refine Finset.sum_nonneg fun i _ => ?_
  set Bkji := Bkj + ∑ r : Fin m₁, if (r : ℕ) < i then Matrix.vecMulVec (u r) (u r) else 0
  have hBkji : IsSymPD Bkji := isSymPD_add_isSymPSD hBkj (isSymPSD_sum Finset.univ _ fun r _ => by
    split_ifs
    · exact isSymPSD_vecMulVec_self (u r)
    · exact ⟨Matrix.transpose_zero, fun _ => by simp⟩)
  exact iterDiff_nonneg [u i, v j, w k] hBkji

/-- Order-3 supermodularity of `M ↦ M.det * (z ⬝ᵥ M⁻¹ *ᵥ z)` (`Δ_{E₁} Δ_{E₂} Δ_{E₃} Δ_{z zᵀ} det(B) ≥ 0`),
which immediately implies `W₃ ≻ 0` in all degrees `d`! -/
lemma det_mul_quad_supermod_3 {d m₁ m₂ m₃ : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsSymPD B)
    (u : Fin m₁ → Fin d → ℝ) (v : Fin m₂ → Fin d → ℝ) (w : Fin m₃ → Fin d → ℝ) (z : Fin d → ℝ) :
    let E₁ := ∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)
    let E₂ := ∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j)
    let E₃ := ∑ k : Fin m₃, Matrix.vecMulVec (w k) (w k)
    let f (M : Matrix (Fin d) (Fin d) ℝ) := M.det * (z ⬝ᵥ M⁻¹.mulVec z)
    0 ≤ f (B + E₁ + E₂ + E₃) - f (B + E₁ + E₂) - f (B + E₁ + E₃) - f (B + E₂ + E₃) +
        f (B + E₁) + f (B + E₂) + f (B + E₃) - f B := by
  intro E₁ E₂ E₃ f
  have hE₁psd : IsSymPSD E₁ := isSymPSD_sum Finset.univ _ fun i _ => isSymPSD_vecMulVec_self (u i)
  have hE₂psd : IsSymPSD E₂ := isSymPSD_sum Finset.univ _ fun j _ => isSymPSD_vecMulVec_self (v j)
  have hE₃psd : IsSymPSD E₃ := isSymPSD_sum Finset.univ _ fun k _ => isSymPSD_vecMulVec_self (w k)
  have hpd : ∀ (M : Matrix (Fin d) (Fin d) ℝ), IsSymPD M → iterDiff [z] M = f M :=
    fun M hM => iterDiff_singleton hM z
  rw [← hpd _ (isSymPD_add_isSymPSD (isSymPD_add_isSymPSD (isSymPD_add_isSymPSD hB hE₁psd) hE₂psd) hE₃psd),
      ← hpd _ (isSymPD_add_isSymPSD (isSymPD_add_isSymPSD hB hE₁psd) hE₂psd),
      ← hpd _ (isSymPD_add_isSymPSD (isSymPD_add_isSymPSD hB hE₁psd) hE₃psd),
      ← hpd _ (isSymPD_add_isSymPSD (isSymPD_add_isSymPSD hB hE₂psd) hE₃psd),
      ← hpd _ (isSymPD_add_isSymPSD hB hE₁psd),
      ← hpd _ (isSymPD_add_isSymPSD hB hE₂psd),
      ← hpd _ (isSymPD_add_isSymPSD hB hE₃psd),
      ← hpd _ hB]
  let g2 (M : Matrix (Fin d) (Fin d) ℝ) :=
    iterDiff [z] (M + E₁ + E₂) - iterDiff [z] (M + E₁) - iterDiff [z] (M + E₂) + iterDiff [z] M
  have h1 : iterDiff [z] (B + E₁ + E₂ + E₃) - iterDiff [z] (B + E₁ + E₂) -
      iterDiff [z] (B + E₁ + E₃) - iterDiff [z] (B + E₂ + E₃) +
      iterDiff [z] (B + E₁) + iterDiff [z] (B + E₂) + iterDiff [z] (B + E₃) - iterDiff [z] B =
      g2 (B + E₃) - g2 B := by
    dsimp only [g2]
    rw [show B + E₃ + E₁ + E₂ = B + E₁ + E₂ + E₃ by abel,
        show B + E₃ + E₁ = B + E₁ + E₃ by abel,
        show B + E₃ + E₂ = B + E₂ + E₃ by abel]; ring
  rw [h1, diff_sum_vecMulVec g2 B w]
  refine Finset.sum_nonneg fun k _ => ?_
  set Bk := B + ∑ r : Fin m₃, if (r : ℕ) < k then Matrix.vecMulVec (w r) (w r) else 0
  have hBk : IsSymPD Bk := isSymPD_add_isSymPSD hB (isSymPSD_sum Finset.univ _ fun r _ => by
    split_ifs
    · exact isSymPSD_vecMulVec_self (w r)
    · exact ⟨Matrix.transpose_zero, fun _ => by simp⟩)
  let g1 (M : Matrix (Fin d) (Fin d) ℝ) :=
    iterDiff [z] (M + E₁ + Matrix.vecMulVec (w k) (w k)) - iterDiff [z] (M + E₁) -
    iterDiff [z] (M + Matrix.vecMulVec (w k) (w k)) + iterDiff [z] M
  have h2 : g2 (Bk + Matrix.vecMulVec (w k) (w k)) - g2 Bk = g1 (Bk + E₂) - g1 Bk := by
    dsimp only [g2, g1]
    rw [show Bk + Matrix.vecMulVec (w k) (w k) + E₁ + E₂ = Bk + E₂ + E₁ + Matrix.vecMulVec (w k) (w k) by abel,
        show Bk + Matrix.vecMulVec (w k) (w k) + E₁ = Bk + E₁ + Matrix.vecMulVec (w k) (w k) by abel,
        show Bk + Matrix.vecMulVec (w k) (w k) + E₂ = Bk + E₂ + Matrix.vecMulVec (w k) (w k) by abel,
        show Bk + E₂ + E₁ = Bk + E₁ + E₂ by abel]; ring
  rw [h2, diff_sum_vecMulVec g1 Bk v]
  refine Finset.sum_nonneg fun j _ => ?_
  set Bkj := Bk + ∑ r : Fin m₂, if (r : ℕ) < j then Matrix.vecMulVec (v r) (v r) else 0
  have hBkj : IsSymPD Bkj := isSymPD_add_isSymPSD hBk (isSymPSD_sum Finset.univ _ fun r _ => by
    split_ifs
    · exact isSymPSD_vecMulVec_self (v r)
    · exact ⟨Matrix.transpose_zero, fun _ => by simp⟩)
  let g0 (M : Matrix (Fin d) (Fin d) ℝ) := iterDiff [v j, w k, z] M
  have h3 : g1 (Bkj + Matrix.vecMulVec (v j) (v j)) - g1 Bkj = g0 (Bkj + E₁) - g0 Bkj := by
    dsimp only [g1, g0, iterDiff]
    rw [show Bkj + Matrix.vecMulVec (v j) (v j) + E₁ + Matrix.vecMulVec (w k) (w k) =
          Bkj + E₁ + Matrix.vecMulVec (v j) (v j) + Matrix.vecMulVec (w k) (w k) by abel,
        show Bkj + Matrix.vecMulVec (v j) (v j) + E₁ =
          Bkj + E₁ + Matrix.vecMulVec (v j) (v j) by abel]; ring
  rw [h3, diff_sum_vecMulVec g0 Bkj u]
  refine Finset.sum_nonneg fun i _ => ?_
  set Bkji := Bkj + ∑ r : Fin m₁, if (r : ℕ) < i then Matrix.vecMulVec (u r) (u r) else 0
  have hBkji : IsSymPD Bkji := isSymPD_add_isSymPSD hBkj (isSymPSD_sum Finset.univ _ fun r _ => by
    split_ifs
    · exact isSymPSD_vecMulVec_self (u r)
    · exact ⟨Matrix.transpose_zero, fun _ => by simp⟩)
  exact iterDiff_nonneg [u i, v j, w k, z] hBkji

/-- Strict PD upgrade of `inv_sub_inv_psd_sum_rank1`: if `E = ∑ w_i w_iᵀ ≻ 0` and all partial sums
`K₀ + ∑_{i < k} w_i w_iᵀ` have `det > 0`, then `K₀⁻¹ - (K₀ + E)⁻¹` is strictly symmetric PD
(even when `K₀` is indefinite!). -/
lemma inv_sub_inv_pd_sum_rank1 {d r : ℕ} {K₀ : Matrix (Fin d) (Fin d) ℝ} (hK₀sym : K₀ᵀ = K₀)
    (w : Fin r → Fin d → ℝ)
    (hE_pd : IsSymPD (∑ i : Fin r, Matrix.vecMulVec (w i) (w i)))
    (hdet : ∀ k : ℕ, k ≤ r →
      0 < (K₀ + ∑ i : Fin r, if (i : ℕ) < k then Matrix.vecMulVec (w i) (w i) else 0).det) :
    IsSymPD (K₀⁻¹ - (K₀ + ∑ i : Fin r, Matrix.vecMulVec (w i) (w i))⁻¹) := by
  have hpsd := inv_sub_inv_psd_sum_rank1 hK₀sym w hdet
  refine ⟨hpsd.1, fun u hu => ?_⟩
  have hnn := hpsd.2 u
  rcases lt_or_eq_of_le hnn with hpos | hzero
  · exact hpos
  · exfalso
    let S (k : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
      K₀ + ∑ i : Fin r, if (i : ℕ) < k then Matrix.vecMulVec (w i) (w i) else 0
    have hS0 : S 0 = K₀ := by simp [S]
    have hSr : S r = K₀ + ∑ i : Fin r, Matrix.vecMulVec (w i) (w i) := by
      simp [S, sum_lt_full]
    have hSsym : ∀ k : ℕ, (S k)ᵀ = S k := fun k => by
      dsimp only [S]; rw [Matrix.transpose_add, hK₀sym, Matrix.transpose_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · exact vecMulVec_symm (w i)
      · exact Matrix.transpose_zero
    -- Each step `S k⁻¹ - S (k+1)⁻¹` is PSD, and their sum is `K₀⁻¹ - (S r)⁻¹`:
    have hstep_psd : ∀ k : ℕ, (hk : k < r) →
        0 ≤ u ⬝ᵥ ((S k)⁻¹ - (S (k + 1))⁻¹).mulVec u := by
      intro k hk
      have hSk1 : S (k + 1) = S k + Matrix.vecMulVec (w ⟨k, hk⟩) (w ⟨k, hk⟩) := by
        dsimp only [S]; rw [sum_lt_succ (fun i => Matrix.vecMulVec (w i) (w i)) hk, ← add_assoc]
      have hdetk : 0 < (S k).det := hdet k (Nat.le_of_lt hk)
      have hdetk1 : 0 < (S k + Matrix.vecMulVec (w ⟨k, hk⟩) (w ⟨k, hk⟩)).det := by
        rw [← hSk1]; exact hdet (k + 1) hk
      have hratio : 0 < 1 + w ⟨k, hk⟩ ⬝ᵥ (S k)⁻¹.mulVec (w ⟨k, hk⟩) := by
        have h1 := det_add_vecMulVec (ne_of_gt hdetk) (w ⟨k, hk⟩)
        nlinarith
      rw [hSk1, inv_add_vecMulVec (hSsym k) (ne_of_gt hdetk) (w ⟨k, hk⟩) (ne_of_gt hratio)]
      simp only [sub_sub_cancel, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hq : u ⬝ᵥ (Matrix.vecMulVec ((S k)⁻¹.mulVec (w ⟨k, hk⟩)) ((S k)⁻¹.mulVec (w ⟨k, hk⟩))).mulVec u =
          (u ⬝ᵥ (S k)⁻¹.mulVec (w ⟨k, hk⟩)) ^ 2 := by
        rw [dotProduct_vecMulVec_mulVec, dotProduct_comm ((S k)⁻¹.mulVec (w ⟨k, hk⟩)) u, sq]
      rw [hq]
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt hratio)) (sq_nonneg _)
    -- By telescoping, every step must vanish on `u`:
    have hsum_eq : ∑ k : Fin r, u ⬝ᵥ ((S k)⁻¹ - (S (k + 1))⁻¹).mulVec u =
        u ⬝ᵥ (K₀⁻¹ - (S r)⁻¹).mulVec u := by
      suffices h : ∀ n : ℕ, n ≤ r →
          (∑ k : Fin r, if (k : ℕ) < n then u ⬝ᵥ ((S k)⁻¹ - (S (k + 1))⁻¹).mulVec u else 0) =
            u ⬝ᵥ (K₀⁻¹ - (S n)⁻¹).mulVec u by
        simpa only [sum_lt_full] using h r le_rfl
      intro n hn
      induction n with
      | zero => simp [hS0]
      | succ n ih =>
        have hn_lt : n < r := Nat.lt_of_succ_le hn
        rw [sum_lt_succ (fun k : Fin r => u ⬝ᵥ ((S k)⁻¹ - (S (k + 1))⁻¹).mulVec u) hn_lt,
            ih (Nat.le_of_lt hn_lt)]
        simp only [Matrix.sub_mulVec, dotProduct_sub]; ring
    rw [hSr, ← hzero] at hsum_eq
    have hstep_zero : ∀ k : Fin r, u ⬝ᵥ ((S k)⁻¹ - (S (k + 1))⁻¹).mulVec u = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun (j : Fin r) _ => hstep_psd j j.isLt)).mp hsum_eq k (Finset.mem_univ k)
    -- Inductively, `(S k)⁻¹ *ᵥ u = K₀⁻¹ *ᵥ u` and `w_i ⬝ᵥ K₀⁻¹ *ᵥ u = 0` for all `i < k`:
    have hinv_const : ∀ k : ℕ, k ≤ r → (S k)⁻¹.mulVec u = K₀⁻¹.mulVec u := by
      intro k hk
      induction k with
      | zero => rw [hS0]
      | succ k ih =>
        have hk_lt : k < r := Nat.lt_of_succ_le hk
        have hSk1 : S (k + 1) = S k + Matrix.vecMulVec (w ⟨k, hk_lt⟩) (w ⟨k, hk_lt⟩) := by
          dsimp only [S]; rw [sum_lt_succ (fun i => Matrix.vecMulVec (w i) (w i)) hk_lt, ← add_assoc]
        have hdetk : 0 < (S k).det := hdet k (Nat.le_of_lt hk_lt)
        have hdetk1 : 0 < (S k + Matrix.vecMulVec (w ⟨k, hk_lt⟩) (w ⟨k, hk_lt⟩)).det := by
          rw [← hSk1]; exact hdet (k + 1) hk_lt
        have hratio : 0 < 1 + w ⟨k, hk_lt⟩ ⬝ᵥ (S k)⁻¹.mulVec (w ⟨k, hk_lt⟩) := by
          have h1 := det_add_vecMulVec (ne_of_gt hdetk) (w ⟨k, hk_lt⟩)
          nlinarith
        have hz := hstep_zero ⟨k, hk_lt⟩
        rw [hSk1, inv_add_vecMulVec (hSsym k) (ne_of_gt hdetk) (w ⟨k, hk_lt⟩) (ne_of_gt hratio)] at hz ⊢
        have hdot0 : u ⬝ᵥ (S k)⁻¹.mulVec (w ⟨k, hk_lt⟩) = 0 := by
          simp only [sub_sub_cancel, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hz
          have hq : u ⬝ᵥ (Matrix.vecMulVec ((S k)⁻¹.mulVec (w ⟨k, hk_lt⟩)) ((S k)⁻¹.mulVec (w ⟨k, hk_lt⟩))).mulVec u =
              (u ⬝ᵥ (S k)⁻¹.mulVec (w ⟨k, hk_lt⟩)) ^ 2 := by
            rw [dotProduct_vecMulVec_mulVec, dotProduct_comm ((S k)⁻¹.mulVec (w ⟨k, hk_lt⟩)) u, sq]
          rw [hq] at hz
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (inv_ne_zero (ne_of_gt hratio)))
        have hdot0' : (S k)⁻¹.mulVec (w ⟨k, hk_lt⟩) ⬝ᵥ u = 0 := by
          rw [dotProduct_comm]; exact hdot0
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
        have hvm : (Matrix.vecMulVec ((S k)⁻¹.mulVec (w ⟨k, hk_lt⟩)) ((S k)⁻¹.mulVec (w ⟨k, hk_lt⟩))).mulVec u = 0 := by
          set q := (S k)⁻¹.mulVec (w ⟨k, hk_lt⟩)
          ext i
          simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.zero_apply]
          have hfactor : ∑ j : Fin d, q i * q j * u j = q i * (q ⬝ᵥ u) := by
            rw [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hfactor, hdot0', mul_zero]
        rw [hvm, smul_zero, sub_zero]
        exact ih (Nat.le_of_lt hk_lt)
    -- Therefore `w i ⬝ᵥ K₀⁻¹ *ᵥ u = 0` for all `i : Fin r`:
    have hw_orth : ∀ i : Fin r, w i ⬝ᵥ K₀⁻¹.mulVec u = 0 := by
      intro i
      have hSk1 : S (i + 1) = S i + Matrix.vecMulVec (w i) (w i) := by
        dsimp only [S]; rw [sum_lt_succ (fun j => Matrix.vecMulVec (w j) (w j)) i.isLt, ← add_assoc]
      have hdetk : 0 < (S i).det := hdet i (Nat.le_of_lt i.isLt)
      have hdetk1 : 0 < (S i + Matrix.vecMulVec (w i) (w i)).det := by
        rw [← hSk1]; exact hdet (i + 1) i.isLt
      have hratio : 0 < 1 + w i ⬝ᵥ (S i)⁻¹.mulVec (w i) := by
        have h1 := det_add_vecMulVec (ne_of_gt hdetk) (w i)
        nlinarith
      have hz := hstep_zero i
      rw [hSk1, inv_add_vecMulVec (hSsym i) (ne_of_gt hdetk) (w i) (ne_of_gt hratio)] at hz
      simp only [sub_sub_cancel, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hz
      have hq : u ⬝ᵥ (Matrix.vecMulVec ((S i)⁻¹.mulVec (w i)) ((S i)⁻¹.mulVec (w i))).mulVec u =
          (u ⬝ᵥ (S i)⁻¹.mulVec (w i)) ^ 2 := by
        rw [dotProduct_vecMulVec_mulVec, dotProduct_comm ((S i)⁻¹.mulVec (w i)) u, sq]
      rw [hq] at hz
      have h0 : u ⬝ᵥ (S i)⁻¹.mulVec (w i) = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (inv_ne_zero (ne_of_gt hratio)))
      rw [dot_mulVec_symm (inv_transpose_of_symm (hSsym i) (ne_of_gt hdetk)),
          hinv_const i (Nat.le_of_lt i.isLt)] at h0
      exact h0
    -- Thus `(K₀⁻¹ *ᵥ u) ⬝ᵥ E *ᵥ (K₀⁻¹ *ᵥ u) = 0`, contradicting `E ≻ 0`!
    have hKu_ne : K₀⁻¹.mulVec u ≠ 0 := by
      intro h0
      have hK0u : IsUnit K₀.det := isUnit_iff_ne_zero.mpr (ne_of_gt (by simpa [S] using hdet 0 (Nat.zero_le r)))
      have h1 : K₀.mulVec (K₀⁻¹.mulVec u) = 0 := by rw [h0, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hK0u, Matrix.one_mulVec] at h1
      exact hu h1
    have hE_zero : (K₀⁻¹.mulVec u) ⬝ᵥ (∑ i : Fin r, Matrix.vecMulVec (w i) (w i)).mulVec (K₀⁻¹.mulVec u) = 0 := by
      rw [Matrix.sum_mulVec, dotProduct_sum]
      exact Finset.sum_eq_zero fun i _ => by
        rw [dotProduct_vecMulVec_mulVec, hw_orth i, mul_zero]
    linarith [hE_pd.2 _ hKu_ne]

/-- Leading coefficient of `F2 B E₁ E₂ c₁ c₂ x y t` is strictly positive for `B ≻ 0`, `c₁, c₂ ∈ (0, 1)`,
and linearly independent `x, y`. -/
lemma F2_lead_pos_all_dim {d m₁ m₂ : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsSymPD B)
    (u : Fin m₁ → Fin d → ℝ) (v : Fin m₂ → Fin d → ℝ)
    {c₁ c₂ : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1) (hc₂0 : 0 < c₂) (hc₂1 : c₂ < 1)
    {x y : Fin d → ℝ} (hli : ∀ s₁ s₂ : ℝ, s₁ • x + s₂ • y = 0 → s₁ = 0 ∧ s₂ = 0) :
    let E₁ := ∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)
    let E₂ := ∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j)
    0 < (F2_coeffs B E₁ E₂ c₁ c₂ x y).2.2 := by
  intro E₁ E₂
  have hE₁psd : IsSymPSD E₁ := isSymPSD_sum Finset.univ _ fun i _ => isSymPSD_vecMulVec_self (u i)
  have hE₂psd : IsSymPSD E₂ := isSymPSD_sum Finset.univ _ fun j _ => isSymPSD_vecMulVec_self (v j)
  have hB1 : IsSymPD (B + E₁) := isSymPD_add_isSymPSD hB hE₁psd
  have hB2 : IsSymPD (B + E₂) := isSymPD_add_isSymPSD hB hE₂psd
  have hB12 : IsSymPD (B + E₁ + E₂) := isSymPD_add_isSymPSD hB1 hE₂psd
  have hp2_eq : (F2_coeffs B E₁ E₂ c₁ c₂ x y).2.2 =
      (B + E₁ + E₂).det * (gram2 (B + E₁ + E₂)⁻¹ x y).det -
      c₁ * ((B + E₂).det * (gram2 (B + E₂)⁻¹ x y).det) -
      c₂ * ((B + E₁).det * (gram2 (B + E₁)⁻¹ x y).det) +
      c₁ * c₂ * (B.det * (gram2 B⁻¹ x y).det) := by
    dsimp only [F2_coeffs, F2, F1]
    have hcomm : B + E₂ + E₁ = B + E₁ + E₂ := by abel
    rw [hcomm,
      det_add_smul_rank2 (B + E₁ + E₂) x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hB12)) 0,
      det_add_smul_rank2 (B + E₂) x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hB2)) 0,
      det_add_smul_rank2 (B + E₁) x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hB1)) 0,
      det_add_smul_rank2 B x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hB)) 0,
      det_add_smul_rank2 (B + E₁ + E₂) x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hB12)) 1,
      det_add_smul_rank2 (B + E₂) x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hB2)) 1,
      det_add_smul_rank2 (B + E₁) x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hB1)) 1,
      det_add_smul_rank2 B x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hB)) 1,
      det_add_smul_rank2 (B + E₁ + E₂) x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hB12)) (-1),
      det_add_smul_rank2 (B + E₂) x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hB2)) (-1),
      det_add_smul_rank2 (B + E₁) x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hB1)) (-1),
      det_add_smul_rank2 B x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hB)) (-1)]
    ring
  rw [hp2_eq]
  have hsm := det_mul_gram2_det_supermod hB u v x y
  have hm1 := det_mul_gram2_det_le_add_sum_vecMulVec hB u x y
  have hm2 := det_mul_gram2_det_le_add_sum_vecMulVec hB v x y
  have hBpos : 0 < B.det * (gram2 B⁻¹ x y).det :=
    mul_pos (isSymPD_det_pos hB) (gram2_pd_of_linIndep (isSymPD_inv_pd hB) hli).2.2
  have hdecomp :
      (B + E₁ + E₂).det * (gram2 (B + E₁ + E₂)⁻¹ x y).det -
      c₁ * ((B + E₂).det * (gram2 (B + E₂)⁻¹ x y).det) -
      c₂ * ((B + E₁).det * (gram2 (B + E₁)⁻¹ x y).det) +
      c₁ * c₂ * (B.det * (gram2 B⁻¹ x y).det) =
      ((B + E₁ + E₂).det * (gram2 (B + E₁ + E₂)⁻¹ x y).det -
       (B + E₁).det * (gram2 (B + E₁)⁻¹ x y).det -
       (B + E₂).det * (gram2 (B + E₂)⁻¹ x y).det +
       B.det * (gram2 B⁻¹ x y).det) +
      (1 - c₁) * ((B + E₂).det * (gram2 (B + E₂)⁻¹ x y).det - B.det * (gram2 B⁻¹ x y).det) +
      (1 - c₂) * ((B + E₁).det * (gram2 (B + E₁)⁻¹ x y).det - B.det * (gram2 B⁻¹ x y).det) +
      (1 - c₁) * (1 - c₂) * (B.det * (gram2 B⁻¹ x y).det) := by ring
  rw [hdecomp]
  nlinarith [mul_nonneg (show 0 ≤ 1 - c₁ by linarith) (sub_nonneg.mpr hm2),
    mul_nonneg (show 0 ≤ 1 - c₂ by linarith) (sub_nonneg.mpr hm1),
    mul_pos (mul_pos (show 0 < 1 - c₁ by linarith) (show 0 < 1 - c₂ by linarith)) hBpos]

/-- `2 × 2` negative-definiteness criterion: for any symmetric PD `2 × 2` matrix `G` and any `t`
strictly below the smaller root `r₁ = (-tr G - √((tr G)² - 4 det G)) / (2 det G)` of
`det(1 + t • G) = 0`, we have `t < 0` and `-(1 + t • G)` is symmetric PD. -/
lemma neg_one_add_smul_gram2_pd {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : IsSymPD G)
    {t : ℝ} (ht : t < (-(G 0 0 + G 1 1) - Real.sqrt ((G 0 0 + G 1 1) ^ 2 - 4 * G.det)) / (2 * G.det)) :
    t < 0 ∧ IsSymPD (-(1 + t • G)) := by
  have ha : 0 < G 0 0 := by
    have := hG.2 ![1, 0] (by intro h; have := congr_fun h 0; simp at this)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using this
  have hc : 0 < G 1 1 := by
    have := hG.2 ![0, 1] (by intro h; have := congr_fun h 1; simp at this)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using this
  have hD : 0 < G.det := isSymPD_det_pos hG
  have hsym01 : G 1 0 = G 0 1 := by
    have := congr_fun (congr_fun hG.1 0) 1; simpa [Matrix.transpose_apply] using this
  have hdisc : 0 ≤ (G 0 0 + G 1 1) ^ 2 - 4 * G.det := by
    rw [Matrix.det_fin_two, hsym01]
    nlinarith [sq_nonneg (G 0 0 - G 1 1), sq_nonneg (G 0 1)]
  set s := Real.sqrt ((G 0 0 + G 1 1) ^ 2 - 4 * G.det)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = (G 0 0 + G 1 1) ^ 2 - 4 * G.det := Real.sq_sqrt hdisc
  have ht_neg : t < 0 := by
    have hnum : -(G 0 0 + G 1 1) - s < 0 := by linarith
    have hdiv : (-(G 0 0 + G 1 1) - s) / (2 * G.det) < 0 := div_neg_of_neg_of_pos hnum (by linarith)
    linarith
  have h2t : 2 * G.det * t < -(G 0 0 + G 1 1) - s := by
    rwa [lt_div_iff₀ (by linarith : 0 < 2 * G.det), mul_comm] at ht
  -- `det(-(1 + t • G)) = 1 + t * tr G + t² * det G > 0`:
  have hdet_pos : 0 < 1 + t * (G 0 0 + G 1 1) + t ^ 2 * G.det := by
    have h1 : (2 * G.det * t + (G 0 0 + G 1 1)) ^ 2 - s ^ 2 =
        4 * G.det * (1 + t * (G 0 0 + G 1 1) + t ^ 2 * G.det) := by
      rw [hs_sq]; ring
    have h2 : s < -(2 * G.det * t + (G 0 0 + G 1 1)) := by linarith
    have h3 : s ^ 2 < (2 * G.det * t + (G 0 0 + G 1 1)) ^ 2 := by nlinarith
    nlinarith
  -- `-(1 + t * G 0 0) > 0`: since `-(1 + t * G 0 0) + -(1 + t * G 1 1) = -2 - t * (G 0 0 + G 1 1) > 0`
  -- Wait: `2 * G.det * t < -(G 0 0 + G 1 1)` and `G.det ≤ G 0 0 * G 1 1`, so
  -- `-t * G 0 0 * (2 * G 1 1) ≥ -2 * G.det * t > G 0 0 + G 1 1`, and wait:
  -- even simpler, `1 + t * G 0 0 < 0` directly from `t * (G 0 0 + G 1 1) < -2`? Wait:
  -- `1 + t * G 0 0` and `1 + t * G 1 1` have product `> (t * G 0 1)² ≥ 0` (from `hdet_pos`),
  -- AND their sum is `2 + t * (G 0 0 + G 1 1) < 0`!
  have hsum_neg : 2 + t * (G 0 0 + G 1 1) < 0 := by
    have h1 : 4 * G.det ≤ (G 0 0 + G 1 1) ^ 2 := by linarith
    -- `2 * G.det * t < -(G 0 0 + G 1 1) - s`, multiply by `G 0 0 + G 1 1 > 0`:
    -- Wait: `-(G 0 0 + G 1 1) * t > (G 0 0 + G 1 1)^2 / (2 * G.det) ≥ 2`!
    have h2 : (G 0 0 + G 1 1) ^ 2 < -(2 * G.det * t) * (G 0 0 + G 1 1) := by nlinarith
    nlinarith
  have h00_pos : 0 < -(1 + t * G 0 0) := by
    have hprod : 0 < (1 + t * G 0 0) * (1 + t * G 1 1) := by
      have heq : 1 + t * (G 0 0 + G 1 1) + t ^ 2 * G.det =
          (1 + t * G 0 0) * (1 + t * G 1 1) - (t * G 0 1) ^ 2 := by
        rw [Matrix.det_fin_two, hsym01]; ring
      nlinarith [sq_nonneg (t * G 0 1)]
    nlinarith
  refine ⟨ht_neg, ?_, fun v hv => ?_⟩
  · rw [Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, hG.1]
  · set a' := -(1 + t * G 0 0)
    set b' := -(t * G 0 1)
    set c' := -(1 + t * G 1 1)
    have hq : v ⬝ᵥ (-(1 + t • G)).mulVec v = a' * v 0 ^ 2 + 2 * b' * v 0 * v 1 + c' * v 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.neg_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero,
        zero_add, hsym01, a', b', c']
      ring
    have hdet' : a' * c' - b' ^ 2 = 1 + t * (G 0 0 + G 1 1) + t ^ 2 * G.det := by
      dsimp only [a', b', c']; rw [Matrix.det_fin_two, hsym01]; ring
    rw [hq]
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun h0 => hv (by ext i; fin_cases i <;> assumption)
      rw [hv1]; nlinarith [sq_pos_of_ne_zero hv0]
    · have hmul : a' * (a' * v 0 ^ 2 + 2 * b' * v 0 * v 1 + c' * v 1 ^ 2) =
          (a' * v 0 + b' * v 1) ^ 2 + (a' * c' - b' ^ 2) * v 1 ^ 2 := by ring
      nlinarith [sq_nonneg (a' * v 0 + b' * v 1), sq_pos_of_ne_zero hv1]

/-- For `B ≻ 0`, `E₁ = ∑ u_i u_iᵀ ≻ 0`, `c₁ ∈ (0, 1)`, and linearly independent `x, y`,
the smaller root `a₁ = a1Root B E₁ c₁ x y` lies strictly below the smaller root `r₁` of
`det(B + E₁ + t • rank2 x y) = 0`. -/
lemma a1Root_lt_gram2_smallRoot {d m₁ : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsSymPD B)
    (u : Fin m₁ → Fin d → ℝ)
    (hE₁ : IsSymPD (∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)))
    {c₁ : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1)
    {x y : Fin d → ℝ} (hli : ∀ s₁ s₂ : ℝ, s₁ • x + s₂ • y = 0 → s₁ = 0 ∧ s₂ = 0) :
    let E₁ := ∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)
    let G := gram2 (B + E₁)⁻¹ x y
    a1Root B E₁ c₁ x y < (-(G 0 0 + G 1 1) - Real.sqrt ((G 0 0 + G 1 1) ^ 2 - 4 * G.det)) / (2 * G.det) := by
  intro E₁ G
  have hE₁psd : IsSymPSD E₁ := isSymPSD_sum Finset.univ _ fun i _ => isSymPSD_vecMulVec_self (u i)
  have hBE₁ : IsSymPD (B + E₁) := isSymPD_add_isSymPSD hB hE₁psd
  have hG_pd : IsSymPD G := by
    have hpd := gram2_pd_of_linIndep (isSymPD_inv_pd hBE₁) hli
    have hsym : Gᵀ = G := by
      ext i j; simp only [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> simp [G, gram2]
      · exact hpd.1.symm
      · exact hpd.1
    have hsym01' : G 1 0 = G 0 1 := by
      have := congr_fun (congr_fun hsym 0) 1; simpa [Matrix.transpose_apply] using this
    refine ⟨hsym, fun v hv => ?_⟩
    have hq : v ⬝ᵥ G.mulVec v = G 0 0 * v 0 ^ 2 + 2 * G 0 1 * v 0 * v 1 + G 1 1 * v 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hsym01']; ring
    rw [hq]
    have hdet : G 0 0 * G 1 1 - G 0 1 ^ 2 = G.det := by
      rw [Matrix.det_fin_two, hsym01']; ring
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun h0 => hv (by ext i; fin_cases i <;> assumption)
      rw [hv1]; nlinarith [hpd.2.1, sq_pos_of_ne_zero hv0]
    · have hmul : G 0 0 * (G 0 0 * v 0 ^ 2 + 2 * G 0 1 * v 0 * v 1 + G 1 1 * v 1 ^ 2) =
          (G 0 0 * v 0 + G 0 1 * v 1) ^ 2 + G.det * v 1 ^ 2 := by rw [← hdet]; ring
      nlinarith [hpd.2.1, hpd.2.2, sq_nonneg (G 0 0 * v 0 + G 0 1 * v 1), sq_pos_of_ne_zero hv1]
  have hD_pos : 0 < G.det := isSymPD_det_pos hG_pd
  have hsym01 : G 1 0 = G 0 1 := by
    have := congr_fun (congr_fun hG_pd.1 0) 1; simpa [Matrix.transpose_apply] using this
  have hdisc : 0 ≤ (G 0 0 + G 1 1) ^ 2 - 4 * G.det := by
    rw [Matrix.det_fin_two, hsym01]; nlinarith [sq_nonneg (G 0 0 - G 1 1), sq_nonneg (G 0 1)]
  set r₁ := (-(G 0 0 + G 1 1) - Real.sqrt ((G 0 0 + G 1 1) ^ 2 - 4 * G.det)) / (2 * G.det)
  have hr₁_neg : r₁ < 0 := by
    have ha : 0 < G 0 0 := (gram2_pd_of_linIndep (isSymPD_inv_pd hBE₁) hli).2.1
    have hc : 0 < G 1 1 := by
      have := hG_pd.2 ![0, 1] (by intro h; have := congr_fun h 1; simp at this)
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using this
    exact div_neg_of_neg_of_pos (by linarith [Real.sqrt_nonneg ((G 0 0 + G 1 1) ^ 2 - 4 * G.det)])
      (by linarith)
  have hdet_BE₁_r1 : (B + E₁ + r₁ • rank2 x y).det = 0 := by
    rw [det_add_smul_rank2 (B + E₁) x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hBE₁)) r₁]
    have hquad0 : 1 + r₁ * (G 0 0 + G 1 1) + r₁ ^ 2 * G.det = 0 := by
      have hsq : Real.sqrt ((G 0 0 + G 1 1) ^ 2 - 4 * G.det) ^ 2 = (G 0 0 + G 1 1) ^ 2 - 4 * G.det :=
        Real.sq_sqrt hdisc
      dsimp only [r₁]
      field_simp [ne_of_gt hD_pos]
      linear_combination hsq
    have hmul : (B + E₁).det * (1 + r₁ * (G 0 0 + G 1 1) + r₁ ^ 2 * G.det) = 0 := by
      rw [hquad0, mul_zero]
    linear_combination hmul
  -- At `r₁`, `-(1 + r₁ • G)` is PSD, and `B⁻¹ - (B + E₁)⁻¹` is strictly PD, so `-(1 + r₁ • gram2 B⁻¹ x y)` is PD!
  have hnegG_psd : IsSymPSD (-(1 + r₁ • G)) := by
    refine ⟨by rw [Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_one,
      Matrix.transpose_smul, hG_pd.1], fun v => ?_⟩
    set a' := -(1 + r₁ * G 0 0)
    set b' := -(r₁ * G 0 1)
    set c' := -(1 + r₁ * G 1 1)
    have hq : v ⬝ᵥ (-(1 + r₁ • G)).mulVec v = a' * v 0 ^ 2 + 2 * b' * v 0 * v 1 + c' * v 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.neg_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero,
        zero_add, hsym01, a', b', c']; ring
    have hdet' : a' * c' - b' ^ 2 = 0 := by
      have hsq : Real.sqrt ((G 0 0 + G 1 1) ^ 2 - 4 * G.det) ^ 2 = (G 0 0 + G 1 1) ^ 2 - 4 * G.det :=
        Real.sq_sqrt hdisc
      have hdetG : G.det = G 0 0 * G 1 1 - G 0 1 ^ 2 := by
        rw [Matrix.det_fin_two, hsym01]; ring
      have h1 : 1 + r₁ * (G 0 0 + G 1 1) + r₁ ^ 2 * G.det = 0 := by
        dsimp only [r₁]; field_simp [ne_of_gt hD_pos]; linear_combination hsq
      dsimp only [a', b', c']
      linear_combination h1 - r₁ ^ 2 * hdetG
    have hsum_nn : 0 ≤ a' + c' := by
      have hha : 0 < G 0 0 := (gram2_pd_of_linIndep (isSymPD_inv_pd hBE₁) hli).2.1
      have hhc : 0 < G 1 1 := by
        have := hG_pd.2 ![0, 1] (by intro h; have := congr_fun h 1; simp at this)
        simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using this
      dsimp only [a', c', r₁]
      have h1 : 4 * G.det ≤ (G 0 0 + G 1 1) ^ 2 := by linarith
      have h2 : 0 ≤ Real.sqrt ((G 0 0 + G 1 1) ^ 2 - 4 * G.det) := Real.sqrt_nonneg _
      have h3 : 4 * G.det ≤ (G 0 0 + G 1 1) * (G 0 0 + G 1 1 + Real.sqrt ((G 0 0 + G 1 1) ^ 2 - 4 * G.det)) := by
        nlinarith
      have h4 : 2 ≤ (G 0 0 + G 1 1 + Real.sqrt ((G 0 0 + G 1 1) ^ 2 - 4 * G.det)) / (2 * G.det) * (G 0 0 + G 1 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 2 * G.det)]; linarith
      have heq : -(1 + (-(G 0 0 + G 1 1) - Real.sqrt ((G 0 0 + G 1 1) ^ 2 - 4 * G.det)) / (2 * G.det) * G 0 0) +
          -(1 + (-(G 0 0 + G 1 1) - Real.sqrt ((G 0 0 + G 1 1) ^ 2 - 4 * G.det)) / (2 * G.det) * G 1 1) =
          (G 0 0 + G 1 1 + Real.sqrt ((G 0 0 + G 1 1) ^ 2 - 4 * G.det)) / (2 * G.det) * (G 0 0 + G 1 1) - 2 := by ring
      linarith
    have ha'_nn : 0 ≤ a' := by nlinarith [sq_nonneg b']
    have hc'_nn : 0 ≤ c' := by nlinarith [sq_nonneg b']
    rw [hq]
    by_cases ha0 : a' = 0
    · have hb0 : b' = 0 := by nlinarith [sq_nonneg b']
      rw [ha0, hb0]; nlinarith [sq_nonneg (v 1)]
    · have ha'_pos : 0 < a' := lt_of_le_of_ne ha'_nn (Ne.symm ha0)
      have hmul : a' * (a' * v 0 ^ 2 + 2 * b' * v 0 * v 1 + c' * v 1 ^ 2) =
          (a' * v 0 + b' * v 1) ^ 2 + (a' * c' - b' ^ 2) * v 1 ^ 2 := by ring
      nlinarith [sq_nonneg (a' * v 0 + b' * v 1)]
  have hinv_diff_pd : IsSymPD (B⁻¹ - (B + E₁)⁻¹) := posDef_inv_sub_inv_pd hB hE₁
  have hG_diff_pd : IsSymPD (gram2 B⁻¹ x y - G) := by
    have hsym_B : (gram2 B⁻¹ x y)ᵀ = gram2 B⁻¹ x y := by
      ext i j; simp only [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> simp [gram2]
      · exact dot_mulVec_symm (inv_transpose_of_symm hB.1 (isSymPD_det_ne_zero hB)) y x
      · exact dot_mulVec_symm (inv_transpose_of_symm hB.1 (isSymPD_det_ne_zero hB)) x y
    refine ⟨by rw [Matrix.transpose_sub, hsym_B, hG_pd.1], fun v hv => ?_⟩
    have hvec : v ⬝ᵥ (gram2 B⁻¹ x y - G).mulVec v =
        (v 0 • x + v 1 • y) ⬝ᵥ (B⁻¹ - (B + E₁)⁻¹).mulVec (v 0 • x + v 1 • y) := by
      have hL : v ⬝ᵥ (gram2 B⁻¹ x y - G).mulVec v =
          v 0 ^ 2 * (x ⬝ᵥ B⁻¹.mulVec x - x ⬝ᵥ (B + E₁)⁻¹.mulVec x) +
          v 0 * v 1 * ((x ⬝ᵥ B⁻¹.mulVec y - x ⬝ᵥ (B + E₁)⁻¹.mulVec y) +
            (y ⬝ᵥ B⁻¹.mulVec x - y ⬝ᵥ (B + E₁)⁻¹.mulVec x)) +
          v 1 ^ 2 * (y ⬝ᵥ B⁻¹.mulVec y - y ⬝ᵥ (B + E₁)⁻¹.mulVec y) := by
        rw [Matrix.sub_mulVec, dotProduct_sub]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, G, gram2,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      have hR : (v 0 • x + v 1 • y) ⬝ᵥ (B⁻¹ - (B + E₁)⁻¹).mulVec (v 0 • x + v 1 • y) =
          v 0 ^ 2 * (x ⬝ᵥ B⁻¹.mulVec x - x ⬝ᵥ (B + E₁)⁻¹.mulVec x) +
          v 0 * v 1 * ((x ⬝ᵥ B⁻¹.mulVec y - x ⬝ᵥ (B + E₁)⁻¹.mulVec y) +
            (y ⬝ᵥ B⁻¹.mulVec x - y ⬝ᵥ (B + E₁)⁻¹.mulVec x)) +
          v 1 ^ 2 * (y ⬝ᵥ B⁻¹.mulVec y - y ⬝ᵥ (B + E₁)⁻¹.mulVec y) := by
        simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
          dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      rw [hL, hR]
    rw [hvec]
    refine hinv_diff_pd.2 _ (fun h0 => hv ?_)
    have h0' := hli (v 0) (v 1) h0
    ext i; fin_cases i; exact h0'.1; exact h0'.2
  have hnegB_pd : IsSymPD (-(1 + r₁ • gram2 B⁻¹ x y)) := by
    have hsplit : -(1 + r₁ • gram2 B⁻¹ x y) =
        (-r₁) • (gram2 B⁻¹ x y - G) + (-(1 + r₁ • G)) := by
      ext i j; simp; ring
    rw [hsplit]
    exact isSymPD_add_isSymPSD
      ⟨by rw [Matrix.transpose_smul, hG_diff_pd.1], fun v hv => by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_pos (by linarith) (hG_diff_pd.2 v hv)⟩
      hnegG_psd
  have hdetB_r1_pos : 0 < (B + r₁ • rank2 x y).det := by
    have hdet_neg_pos : 0 < (1 + r₁ • gram2 B⁻¹ x y).det := by
      have h := isSymPD_det_pos hnegB_pd
      rwa [Matrix.det_neg, Fintype.card_fin, neg_one_pow_two, one_mul] at h
    have hdet_eq : (B + r₁ • rank2 x y).det = B.det * (1 + r₁ • gram2 B⁻¹ x y).det := by
      rw [det_add_smul_rank2 B x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hB)) r₁]
      rw [Matrix.det_fin_two, Matrix.det_fin_two]
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        ↓reduceIte, zero_ne_one, one_ne_zero, zero_add]; ring
    rw [hdet_eq]; exact mul_pos (isSymPD_det_pos hB) hdet_neg_pos
  have hF1_r1_neg : F1 B E₁ c₁ x y r₁ < 0 := by
    dsimp only [F1]; rw [hdet_BE₁_r1]; nlinarith
  -- Since `F1 B E₁ c₁ x y t ≥ 0` for all `t ≤ a1Root B E₁ c₁ x y`, we MUST have `a1Root < r₁`!
  have hmono0 := a1Root_mono_rank1 hB u hE₁ hc₁0 hc₁1 hli 0
  by_contra hle
  push Not at hle
  have hnn := hmono0.2.1 r₁ hle
  linarith

/-- Strict localization of `a₂`: for `B ≻ 0`, `E₁ = ∑ u_i u_iᵀ ≻ 0`, `E₂ = ∑ v_j v_jᵀ ≻ 0`,
`c₁, c₂ ∈ (0, 1)`, and linearly independent `x, y`:
1. `F2 B E₁ E₂ c₁ c₂ x y (a2Root B E₁ E₂ c₁ c₂ x y) = 0`,
2. `∀ t ≤ a2Root B E₁ E₂ c₁ c₂ x y, 0 ≤ F2 B E₁ E₂ c₁ c₂ x y t`,
3. `a2Root B E₁ E₂ c₁ c₂ x y < a1Root (B + E₂) E₁ c₁ x y`,
4. `a2Root B E₁ E₂ c₁ c₂ x y < a1Root (B + E₁) E₂ c₂ x y`. -/
lemma a2Root_props_all_dim {d m₁ m₂ : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsSymPD B)
    (u : Fin m₁ → Fin d → ℝ)
    (hE₁ : IsSymPD (∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)))
    (v : Fin m₂ → Fin d → ℝ)
    (hE₂ : IsSymPD (∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j)))
    {c₁ c₂ : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1) (hc₂0 : 0 < c₂) (hc₂1 : c₂ < 1)
    {x y : Fin d → ℝ} (hli : ∀ s₁ s₂ : ℝ, s₁ • x + s₂ • y = 0 → s₁ = 0 ∧ s₂ = 0) :
    let E₁ := ∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)
    let E₂ := ∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j)
    let a₂ := a2Root B E₁ E₂ c₁ c₂ x y
    F2 B E₁ E₂ c₁ c₂ x y a₂ = 0 ∧
    (∀ t : ℝ, t ≤ a₂ → 0 ≤ F2 B E₁ E₂ c₁ c₂ x y t) ∧
    a₂ < a1Root (B + E₂) E₁ c₁ x y ∧
    a₂ < a1Root (B + E₁) E₂ c₂ x y ∧
    0 < (F2_coeffs B E₁ E₂ c₁ c₂ x y).2.1 ^ 2 -
        4 * (F2_coeffs B E₁ E₂ c₁ c₂ x y).1 * (F2_coeffs B E₁ E₂ c₁ c₂ x y).2.2 := by
  intro E₁ E₂ a₂
  have hE₁psd : IsSymPSD E₁ := isSymPSD_sum Finset.univ _ fun i _ => isSymPSD_vecMulVec_self (u i)
  have hE₂psd : IsSymPSD E₂ := isSymPSD_sum Finset.univ _ fun j _ => isSymPSD_vecMulVec_self (v j)
  have hB1 : IsSymPD (B + E₁) := isSymPD_add_isSymPSD hB hE₁psd
  have hB2 : IsSymPD (B + E₂) := isSymPD_add_isSymPSD hB hE₂psd
  have hB12 : IsSymPD (B + E₁ + E₂) := isSymPD_add_isSymPSD hB1 hE₂psd
  have hlead : 0 < (F2_coeffs B E₁ E₂ c₁ c₂ x y).2.2 :=
    F2_lead_pos_all_dim hB u v hc₁0 hc₁1 hc₂0 hc₂1 hli
  -- Helper: prove `F2 B E₁ E₂ c₁ c₂ x y (a1Root (B + E₂) E₁ c₁ x y) < 0` strictly!
  have hF2_neg_at_t1 :
      ∀ {k₁ k₂ : ℕ} (u' : Fin k₁ → Fin d → ℝ)
        (hE1' : IsSymPD (∑ i : Fin k₁, Matrix.vecMulVec (u' i) (u' i)))
        (v' : Fin k₂ → Fin d → ℝ)
        (hE2' : IsSymPD (∑ j : Fin k₂, Matrix.vecMulVec (v' j) (v' j)))
        {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (_hb1 : b < 1),
        let E1' := ∑ i : Fin k₁, Matrix.vecMulVec (u' i) (u' i)
        let E2' := ∑ j : Fin k₂, Matrix.vecMulVec (v' j) (v' j)
        F2 B E1' E2' a b x y (a1Root (B + E2') E1' a x y) < 0 := by
    intro k₁ k₂ u' hE1' v' hE2' a b ha0 ha1 hb0 _hb1 E1' E2'
    have hE1'psd : IsSymPSD E1' := isSymPSD_sum Finset.univ _ fun i _ => isSymPSD_vecMulVec_self (u' i)
    have hE2'psd : IsSymPSD E2' := isSymPSD_sum Finset.univ _ fun j _ => isSymPSD_vecMulVec_self (v' j)
    have hB2' : IsSymPD (B + E2') := isSymPD_add_isSymPSD hB hE2'psd
    have hB12' : IsSymPD (B + E2' + E1') := isSymPD_add_isSymPSD hB2' hE1'psd
    set t₁ := a1Root (B + E2') E1' a x y
    have ht1_lt : t₁ < (-(gram2 (B + E2' + E1')⁻¹ x y 0 0 + gram2 (B + E2' + E1')⁻¹ x y 1 1) -
        Real.sqrt ((gram2 (B + E2' + E1')⁻¹ x y 0 0 + gram2 (B + E2' + E1')⁻¹ x y 1 1) ^ 2 -
          4 * (gram2 (B + E2' + E1')⁻¹ x y).det)) /
        (2 * (gram2 (B + E2' + E1')⁻¹ x y).det) :=
      a1Root_lt_gram2_smallRoot hB2' u' hE1' ha0 ha1 hli
    have hGmax_pd : IsSymPD (gram2 (B + E2' + E1')⁻¹ x y) := by
      have hpd := gram2_pd_of_linIndep (isSymPD_inv_pd hB12') hli
      refine ⟨by ext i j; simp only [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> simp [gram2]
                 · exact hpd.1.symm
                 · exact hpd.1, fun z hz => ?_⟩
      have hq : z ⬝ᵥ (gram2 (B + E2' + E1')⁻¹ x y).mulVec z =
          gram2 (B + E2' + E1')⁻¹ x y 0 0 * z 0 ^ 2 +
          2 * gram2 (B + E2' + E1')⁻¹ x y 0 1 * z 0 * z 1 +
          gram2 (B + E2' + E1')⁻¹ x y 1 1 * z 1 ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hpd.1.symm]; ring
      rw [hq]
      have hdet : gram2 (B + E2' + E1')⁻¹ x y 0 0 * gram2 (B + E2' + E1')⁻¹ x y 1 1 -
          gram2 (B + E2' + E1')⁻¹ x y 0 1 ^ 2 = (gram2 (B + E2' + E1')⁻¹ x y).det := by
        rw [Matrix.det_fin_two, hpd.1.symm]; ring
      by_cases hz1 : z 1 = 0
      · have hz0 : z 0 ≠ 0 := fun h0 => hz (by ext i; fin_cases i <;> assumption)
        rw [hz1]; nlinarith [hpd.2.1, sq_pos_of_ne_zero hz0]
      · have hmul : gram2 (B + E2' + E1')⁻¹ x y 0 0 *
            (gram2 (B + E2' + E1')⁻¹ x y 0 0 * z 0 ^ 2 +
             2 * gram2 (B + E2' + E1')⁻¹ x y 0 1 * z 0 * z 1 +
             gram2 (B + E2' + E1')⁻¹ x y 1 1 * z 1 ^ 2) =
            (gram2 (B + E2' + E1')⁻¹ x y 0 0 * z 0 + gram2 (B + E2' + E1')⁻¹ x y 0 1 * z 1) ^ 2 +
            (gram2 (B + E2' + E1')⁻¹ x y).det * z 1 ^ 2 := by rw [← hdet]; ring
        nlinarith [hpd.2.1, hpd.2.2, sq_nonneg (gram2 (B + E2' + E1')⁻¹ x y 0 0 * z 0 +
          gram2 (B + E2' + E1')⁻¹ x y 0 1 * z 1), sq_pos_of_ne_zero hz1]
    obtain ⟨ht1_neg, hneg_max⟩ := neg_one_add_smul_gram2_pd hGmax_pd ht1_lt
    -- All grid points `B + S_p + T_q + t₁ • rank2 x y` have `det > 0`!
    have hgrid_pos : ∀ (p q : ℕ), p ≤ k₁ → q ≤ k₂ →
        0 < (B + (∑ i : Fin k₁, if (i : ℕ) < p then Matrix.vecMulVec (u' i) (u' i) else 0) +
                 (∑ j : Fin k₂, if (j : ℕ) < q then Matrix.vecMulVec (v' j) (v' j) else 0) +
                 t₁ • rank2 x y).det := by
      intro p q hp hq
      set Mp := B + (∑ i : Fin k₁, if (i : ℕ) < p then Matrix.vecMulVec (u' i) (u' i) else 0) +
                    (∑ j : Fin k₂, if (j : ℕ) < q then Matrix.vecMulVec (v' j) (v' j) else 0)
      have hMp_pd : IsSymPD Mp := isSymPD_add_isSymPSD
        (isSymPD_add_isSymPSD hB (isSymPSD_sum Finset.univ _ fun i _ => by
          split_ifs
          · exact isSymPSD_vecMulVec_self (u' i)
          · exact ⟨Matrix.transpose_zero, fun _ => by simp⟩))
        (isSymPSD_sum Finset.univ _ fun j _ => by
          split_ifs
          · exact isSymPSD_vecMulVec_self (v' j)
          · exact ⟨Matrix.transpose_zero, fun _ => by simp⟩)
      -- Express `B + E2' + E1' = Mp + ∑ rem_vec` via `Fin.append`:
      let rem : Fin (k₁ + k₂) → Fin d → ℝ :=
        Fin.append (fun i => if (i : ℕ) < p then 0 else u' i)
                   (fun j => if (j : ℕ) < q then 0 else v' j)
      have hMmax_eq : B + E2' + E1' = Mp + ∑ s : Fin (k₁ + k₂), Matrix.vecMulVec (rem s) (rem s) := by
        rw [Fin.sum_univ_add]
        have h1 : (∑ i : Fin k₁, Matrix.vecMulVec (rem (Fin.castAdd k₂ i)) (rem (Fin.castAdd k₂ i))) =
            ∑ i : Fin k₁, if (i : ℕ) < p then 0 else Matrix.vecMulVec (u' i) (u' i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [rem, Fin.append_left]; split_ifs <;> simp
        have h2 : (∑ j : Fin k₂, Matrix.vecMulVec (rem (Fin.natAdd k₁ j)) (rem (Fin.natAdd k₁ j))) =
            ∑ j : Fin k₂, if (j : ℕ) < q then 0 else Matrix.vecMulVec (v' j) (v' j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [rem, Fin.append_right]; split_ifs <;> simp
        rw [h1, h2]
        have hu_sum : (∑ i : Fin k₁, if (i : ℕ) < p then Matrix.vecMulVec (u' i) (u' i) else 0) +
            (∑ i : Fin k₁, if (i : ℕ) < p then 0 else Matrix.vecMulVec (u' i) (u' i)) = E1' := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> simp
        have hv_sum : (∑ j : Fin k₂, if (j : ℕ) < q then Matrix.vecMulVec (v' j) (v' j) else 0) +
            (∑ j : Fin k₂, if (j : ℕ) < q then 0 else Matrix.vecMulVec (v' j) (v' j)) = E2' := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> simp
        dsimp only [Mp]; rw [← hu_sum, ← hv_sum]; abel
      have hinv_diff : IsSymPSD (Mp⁻¹ - (B + E2' + E1')⁻¹) := by
        rw [hMmax_eq]
        exact inv_sub_inv_psd_sum_rank1 hMp_pd.1 rem (fun l _ =>
          isSymPD_det_pos (isSymPD_add_isSymPSD hMp_pd (isSymPSD_sum Finset.univ _ fun s _ => by
            split_ifs
            · exact isSymPSD_vecMulVec_self (rem s)
            · exact ⟨Matrix.transpose_zero, fun _ => by simp⟩)))
      exact det_add_smul_rank2_pos_of_neg_gram hMp_pd hB12' hinv_diff ht1_neg hneg_max
    -- Compare `(K₀ + E1').det / K₀.det` vs `(K₂ + E1').det / K₂.det = a` step by step!
    set K₀ := B + t₁ • rank2 x y
    set K₂ := B + E2' + t₁ • rank2 x y
    have hK₀sym : K₀ᵀ = K₀ := by
      dsimp only [K₀]; rw [Matrix.transpose_add, hB.1, Matrix.transpose_smul, (isSymPSD_rank2 x y).1]
    have hK₂sym : K₂ᵀ = K₂ := by
      dsimp only [K₂]; rw [Matrix.transpose_add, hB2'.1, Matrix.transpose_smul, (isSymPSD_rank2 x y).1]
    have hK₀det : 0 < K₀.det := by simpa [K₀] using hgrid_pos 0 0 (Nat.zero_le _) (Nat.zero_le _)
    have hK₂det : 0 < K₂.det := by simpa [K₂, sum_lt_full] using hgrid_pos 0 k₂ (Nat.zero_le _) le_rfl
    -- Telescoping product comparison: for each `p ≤ k₁`,
    -- `(K₀ + S_p).det / K₀.det ≥ (K₂ + S_p).det / K₂.det`, and STRICT once `∃ i < p, u' i ≠ 0`!
    have hprod_le : ∀ p : ℕ, p ≤ k₁ →
        let Sp := ∑ i : Fin k₁, if (i : ℕ) < p then Matrix.vecMulVec (u' i) (u' i) else 0
        ((K₂ + Sp).det / K₂.det ≤ (K₀ + Sp).det / K₀.det) ∧
        ((∃ i : Fin k₁, (i : ℕ) < p ∧ u' i ≠ 0) → (K₂ + Sp).det / K₂.det < (K₀ + Sp).det / K₀.det) := by
      intro p hp
      induction p with
      | zero =>
        simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, add_zero,
          div_self (ne_of_gt hK₂det), div_self (ne_of_gt hK₀det), le_refl, true_and]
        rintro ⟨_, h, _⟩; exact False.elim h
      | succ p ih =>
        have hp_lt : p < k₁ := Nat.lt_of_succ_le hp
        obtain ⟨hle_p, hlt_p⟩ := ih (Nat.le_of_lt hp_lt)
        set Sp := ∑ i : Fin k₁, if (i : ℕ) < p then Matrix.vecMulVec (u' i) (u' i) else 0
        set Sp1 := ∑ i : Fin k₁, if (i : ℕ) < p + 1 then Matrix.vecMulVec (u' i) (u' i) else 0
        have hSp1 : Sp1 = Sp + Matrix.vecMulVec (u' ⟨p, hp_lt⟩) (u' ⟨p, hp_lt⟩) :=
          sum_lt_succ (fun i => Matrix.vecMulVec (u' i) (u' i)) hp_lt
        have hK0p_det : 0 < (K₀ + Sp).det := by
          have := hgrid_pos p 0 (Nat.le_of_lt hp_lt) (Nat.zero_le _)
          simpa only [K₀, Sp, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, add_zero,
            show B + Sp + t₁ • rank2 x y = B + t₁ • rank2 x y + Sp by abel] using this
        have hK2p_det : 0 < (K₂ + Sp).det := by
          have := hgrid_pos p k₂ (Nat.le_of_lt hp_lt) le_rfl
          simpa only [K₂, E2', Sp, sum_lt_full,
            show B + Sp + (∑ j : Fin k₂, Matrix.vecMulVec (v' j) (v' j)) + t₁ • rank2 x y =
              B + (∑ j : Fin k₂, Matrix.vecMulVec (v' j) (v' j)) + t₁ • rank2 x y + Sp by abel] using this
        have hK0p_sym : (K₀ + Sp)ᵀ = K₀ + Sp := by
          rw [Matrix.transpose_add, hK₀sym, Matrix.transpose_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs; exact vecMulVec_symm _; exact Matrix.transpose_zero
        have hK2p_sym : (K₂ + Sp)ᵀ = K₂ + Sp := by
          rw [Matrix.transpose_add, hK₂sym, Matrix.transpose_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs; exact vecMulVec_symm _; exact Matrix.transpose_zero
        have hK0p1_det : 0 < (K₀ + Sp1).det := by
          have := hgrid_pos (p + 1) 0 hp (Nat.zero_le _)
          simpa only [K₀, Sp1, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, add_zero,
            show B + Sp1 + t₁ • rank2 x y = B + t₁ • rank2 x y + Sp1 by abel] using this
        have hK2p1_det : 0 < (K₂ + Sp1).det := by
          have := hgrid_pos (p + 1) k₂ hp le_rfl
          simpa only [K₂, E2', Sp1, sum_lt_full,
            show B + Sp1 + (∑ j : Fin k₂, Matrix.vecMulVec (v' j) (v' j)) + t₁ • rank2 x y =
              B + (∑ j : Fin k₂, Matrix.vecMulVec (v' j) (v' j)) + t₁ • rank2 x y + Sp1 by abel] using this
        have hstep0 : (K₀ + Sp1).det = (K₀ + Sp).det * (1 + u' ⟨p, hp_lt⟩ ⬝ᵥ (K₀ + Sp)⁻¹.mulVec (u' ⟨p, hp_lt⟩)) := by
          rw [hSp1, ← add_assoc, det_add_vecMulVec (ne_of_gt hK0p_det)]
        have hstep2 : (K₂ + Sp1).det = (K₂ + Sp).det * (1 + u' ⟨p, hp_lt⟩ ⬝ᵥ (K₂ + Sp)⁻¹.mulVec (u' ⟨p, hp_lt⟩)) := by
          rw [hSp1, ← add_assoc, det_add_vecMulVec (ne_of_gt hK2p_det)]
        have hfac2_pos : 0 < 1 + u' ⟨p, hp_lt⟩ ⬝ᵥ (K₂ + Sp)⁻¹.mulVec (u' ⟨p, hp_lt⟩) := by nlinarith
        have hinv_diff_pd : IsSymPD ((K₀ + Sp)⁻¹ - (K₂ + Sp)⁻¹) := by
          have hK2p_eq : K₂ + Sp = (K₀ + Sp) + E2' := by dsimp only [K₂, K₀]; abel
          rw [hK2p_eq]
          exact inv_sub_inv_pd_sum_rank1 hK0p_sym v' hE2' (fun q hq => by
            have := hgrid_pos p q (Nat.le_of_lt hp_lt) hq
            simpa only [K₀, Sp,
              show B + Sp + (∑ j : Fin k₂, if (j : ℕ) < q then Matrix.vecMulVec (v' j) (v' j) else 0) +
                t₁ • rank2 x y =
                B + t₁ • rank2 x y + Sp +
                (∑ j : Fin k₂, if (j : ℕ) < q then Matrix.vecMulVec (v' j) (v' j) else 0) by abel] using this)
        have hq_le : u' ⟨p, hp_lt⟩ ⬝ᵥ (K₂ + Sp)⁻¹.mulVec (u' ⟨p, hp_lt⟩) ≤
            u' ⟨p, hp_lt⟩ ⬝ᵥ (K₀ + Sp)⁻¹.mulVec (u' ⟨p, hp_lt⟩) := by
          by_cases hu0 : u' ⟨p, hp_lt⟩ = 0
          · simp [hu0]
          · have hpos := hinv_diff_pd.2 _ hu0
            rw [Matrix.sub_mulVec, dotProduct_sub] at hpos; linarith
        have hrat0 : (K₀ + Sp1).det / K₀.det =
            ((K₀ + Sp).det / K₀.det) * (1 + u' ⟨p, hp_lt⟩ ⬝ᵥ (K₀ + Sp)⁻¹.mulVec (u' ⟨p, hp_lt⟩)) := by
          rw [hstep0, mul_div_right_comm]
        have hrat2 : (K₂ + Sp1).det / K₂.det =
            ((K₂ + Sp).det / K₂.det) * (1 + u' ⟨p, hp_lt⟩ ⬝ᵥ (K₂ + Sp)⁻¹.mulVec (u' ⟨p, hp_lt⟩)) := by
          rw [hstep2, mul_div_right_comm]
        refine ⟨?_, ?_⟩
        · rw [hrat0, hrat2]
          exact mul_le_mul hle_p (by linarith) (le_of_lt hfac2_pos) (div_nonneg (le_of_lt hK0p_det) (le_of_lt hK₀det))
        · rintro ⟨i, hi_lt, hi_ne⟩
          rw [hrat0, hrat2]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi_lt with hlt | heq
          · exact lt_of_lt_of_le
              (mul_lt_mul_of_pos_right (hlt_p ⟨i, hlt, hi_ne⟩) hfac2_pos)
              (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (le_of_lt hK0p_det) (le_of_lt hK₀det)))
          · have hi_eq : i = ⟨p, hp_lt⟩ := Fin.ext heq
            have hpos := hinv_diff_pd.2 (u' ⟨p, hp_lt⟩) (hi_eq ▸ hi_ne)
            rw [Matrix.sub_mulVec, dotProduct_sub] at hpos
            have hlt_fac : 1 + u' ⟨p, hp_lt⟩ ⬝ᵥ (K₂ + Sp)⁻¹.mulVec (u' ⟨p, hp_lt⟩) <
                1 + u' ⟨p, hp_lt⟩ ⬝ᵥ (K₀ + Sp)⁻¹.mulVec (u' ⟨p, hp_lt⟩) := by linarith
            exact lt_of_le_of_lt
              (mul_le_mul_of_nonneg_right hle_p (le_of_lt hfac2_pos))
              (mul_lt_mul_of_pos_left hlt_fac (div_pos hK0p_det hK₀det))
    -- Since `E1' ≻ 0` and `x, y` are linearly independent (so `d ≥ 1`), some `u' i ≠ 0`!
    have hex_u : ∃ i : Fin k₁, (i : ℕ) < k₁ ∧ u' i ≠ 0 := by
      have hx_ne : x ≠ 0 := fun h0 => by
        have := (hli 1 0 (by simp [h0])).1; norm_num at this
      have hpos := hE1'.2 x hx_ne
      by_contra hall
      push Not at hall
      have hE10 : (∑ i : Fin k₁, Matrix.vecMulVec (u' i) (u' i)) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [hall i i.isLt]
      rw [hE10, Matrix.zero_mulVec, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    have hstrict := (hprod_le k₁ le_rfl).2 hex_u
    simp only [sum_lt_full] at hstrict
    have hF1_top0 : F1 (B + E2') E1' a x y t₁ = 0 :=
      (a1Root_mono_rank1 hB2' u' hE1' ha0 ha1 hli 0).1
    have hK2_ratio : (K₂ + E1').det / K₂.det = a := by
      dsimp only [F1] at hF1_top0
      have h1 : B + E2' + E1' + t₁ • rank2 x y = K₂ + E1' := by dsimp only [K₂]; abel
      rw [h1] at hF1_top0
      rw [div_eq_iff (ne_of_gt hK₂det)]; linarith
    rw [hK2_ratio, lt_div_iff₀ hK₀det] at hstrict
    have hF1_bot_pos : 0 < F1 B E1' a x y t₁ := by
      dsimp only [F1]
      have h1 : B + E1' + t₁ • rank2 x y = K₀ + E1' := by dsimp only [K₀]; abel
      rw [h1]; linarith
    dsimp only [F2]
    rw [hF1_top0]; nlinarith
  have hF2_t1 : F2 B E₁ E₂ c₁ c₂ x y (a1Root (B + E₂) E₁ c₁ x y) < 0 :=
    hF2_neg_at_t1 u hE₁ v hE₂ hc₁0 hc₁1 hc₂0 hc₂1
  have hF2_t2 : F2 B E₁ E₂ c₁ c₂ x y (a1Root (B + E₁) E₂ c₂ x y) < 0 := by
    have h := hF2_neg_at_t1 v hE₂ u hE₁ hc₂0 hc₂1 hc₁0 hc₁1
    have hsym : F2 B E₁ E₂ c₁ c₂ x y (a1Root (B + E₁) E₂ c₂ x y) =
        F2 B E₂ E₁ c₂ c₁ x y (a1Root (B + E₁) E₂ c₂ x y) := by
      dsimp only [F2, F1]
      rw [show B + E₂ + E₁ = B + E₁ + E₂ by abel]; ring
    rw [hsym]; exact h
  -- Extract quadratic properties of `F2` from `hlead > 0` and `hF2_t1 < 0`:
  set q := F2_coeffs B E₁ E₂ c₁ c₂ x y
  have hquad : ∀ t : ℝ, F2 B E₁ E₂ c₁ c₂ x y t = q.1 + q.2.1 * t + q.2.2 * t ^ 2 :=
    fun t => F2_eq_quad hB hE₁psd hE₂psd c₁ c₂ x y t
  have hdisc_pos : 0 < q.2.1 ^ 2 - 4 * q.1 * q.2.2 := by
    set t₁ := a1Root (B + E₂) E₁ c₁ x y
    have h1 := hquad t₁
    have hsq : (2 * q.2.2 * t₁ + q.2.1) ^ 2 - (q.2.1 ^ 2 - 4 * q.1 * q.2.2) =
        4 * q.2.2 * (q.1 + q.2.1 * t₁ + q.2.2 * t₁ ^ 2) := by ring
    nlinarith [sq_nonneg (2 * q.2.2 * t₁ + q.2.1)]
  set sq := Real.sqrt (q.2.1 ^ 2 - 4 * q.1 * q.2.2)
  have hsq_sq : sq ^ 2 = q.2.1 ^ 2 - 4 * q.1 * q.2.2 := Real.sq_sqrt (le_of_lt hdisc_pos)
  have hsq_pos : 0 < sq := Real.sqrt_pos.mpr hdisc_pos
  have ha2_def : a₂ = (-q.2.1 - sq) / (2 * q.2.2) := rfl
  refine ⟨?_, ?_, ?_, ?_, hdisc_pos⟩
  · rw [hquad a₂, ha2_def]; field_simp [ne_of_gt hlead]; linear_combination hsq_sq
  · intro t ht
    rw [hquad t]
    have h1 : 2 * q.2.2 * t + q.2.1 ≤ -sq := by
      rw [ha2_def, le_div_iff₀ (by linarith : 0 < 2 * q.2.2)] at ht; linarith
    have h2 : sq ^ 2 ≤ (2 * q.2.2 * t + q.2.1) ^ 2 := by nlinarith
    have h3 : (2 * q.2.2 * t + q.2.1) ^ 2 - sq ^ 2 =
        4 * q.2.2 * (q.1 + q.2.1 * t + q.2.2 * t ^ 2) := by rw [hsq_sq]; ring
    nlinarith
  · by_contra hle; push Not at hle
    have hnn : 0 ≤ F2 B E₁ E₂ c₁ c₂ x y (a1Root (B + E₂) E₁ c₁ x y) := by
      rw [hquad]
      have h1 : 2 * q.2.2 * a1Root (B + E₂) E₁ c₁ x y + q.2.1 ≤ -sq := by
        rw [ha2_def, le_div_iff₀ (by linarith : 0 < 2 * q.2.2)] at hle; linarith
      have h2 : sq ^ 2 ≤ (2 * q.2.2 * a1Root (B + E₂) E₁ c₁ x y + q.2.1) ^ 2 := by nlinarith
      have h3 : (2 * q.2.2 * a1Root (B + E₂) E₁ c₁ x y + q.2.1) ^ 2 - sq ^ 2 =
          4 * q.2.2 * (q.1 + q.2.1 * a1Root (B + E₂) E₁ c₁ x y +
            q.2.2 * a1Root (B + E₂) E₁ c₁ x y ^ 2) := by rw [hsq_sq]; ring
      nlinarith
    linarith
  · by_contra hle; push Not at hle
    have hnn : 0 ≤ F2 B E₁ E₂ c₁ c₂ x y (a1Root (B + E₁) E₂ c₂ x y) := by
      rw [hquad]
      have h1 : 2 * q.2.2 * a1Root (B + E₁) E₂ c₂ x y + q.2.1 ≤ -sq := by
        rw [ha2_def, le_div_iff₀ (by linarith : 0 < 2 * q.2.2)] at hle; linarith
      have h2 : sq ^ 2 ≤ (2 * q.2.2 * a1Root (B + E₁) E₂ c₂ x y + q.2.1) ^ 2 := by nlinarith
      have h3 : (2 * q.2.2 * a1Root (B + E₁) E₂ c₂ x y + q.2.1) ^ 2 - sq ^ 2 =
          4 * q.2.2 * (q.1 + q.2.1 * a1Root (B + E₁) E₂ c₂ x y +
            q.2.2 * a1Root (B + E₁) E₂ c₂ x y ^ 2) := by rw [hsq_sq]; ring
      nlinarith
    linarith

set_option maxHeartbeats 800000 in
/-- **Key `F₂(a_G; B₀) ≥ 0` theorem in EVERY dimension `m + 1`!**
Given `(m + 1) × (m + 1)` symmetric PD matrices `B_big, E₁_big, E₂_big` where:
- `B_big` is block-diagonal (`lastCol B_big = 0`),
- `topLeft E₁_big = ∑ u_i u_iᵀ`, `topLeft E₂_big = ∑ v_j v_jᵀ`,
- `y_big (Fin.last m) = 0`, and `topVec x_big, topVec y_big` are linearly independent in `ℝᵐ`:
at `aG := a2Root (topLeft B_big) (topLeft E₁_big) (topLeft E₂_big) c₁ c₂ (topVec x_big) (topVec y_big)`,
we have `0 ≤ F2 B_big E₁_big E₂_big c₁ c₂ x_big y_big aG`! -/
theorem F2_at_aG_nonneg_all_dim {m m₁ m₂ : ℕ}
    {B_big E₁_big E₂_big : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hB_big : IsSymPD B_big) (hE₁_big : IsSymPD E₁_big) (hE₂_big : IsSymPD E₂_big)
    (hB_col : lastCol B_big = 0)
    (u : Fin m₁ → Fin m → ℝ) (hE₁_sum : topLeft E₁_big = ∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i))
    (v : Fin m₂ → Fin m → ℝ) (hE₂_sum : topLeft E₂_big = ∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j))
    {c₁ c₂ : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1) (hc₂0 : 0 < c₂) (hc₂1 : c₂ < 1)
    {x_big y_big : Fin (m + 1) → ℝ}
    (hy_last : y_big (Fin.last m) = 0)
    (hli : ∀ s₁ s₂ : ℝ, s₁ • topVec x_big + s₂ • topVec y_big = 0 → s₁ = 0 ∧ s₂ = 0) :
    0 ≤ F2 B_big E₁_big E₂_big c₁ c₂ x_big y_big
      (a2Root (topLeft B_big) (topLeft E₁_big) (topLeft E₂_big) c₁ c₂ (topVec x_big) (topVec y_big)) := by
  set B := topLeft B_big
  set E₁ := topLeft E₁_big
  set E₂ := topLeft E₂_big
  set x := topVec x_big
  set y := topVec y_big
  set ξ := x_big (Fin.last m)
  set aG := a2Root B E₁ E₂ c₁ c₂ x y
  have hB : IsSymPD B := topLeft_isSymPD hB_big
  have hE₁ : IsSymPD E₁ := topLeft_isSymPD hE₁_big
  have hE₂ : IsSymPD E₂ := topLeft_isSymPD hE₂_big
  have hE₁_pd_sum : IsSymPD (∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)) := hE₁_sum ▸ hE₁
  have hE₂_pd_sum : IsSymPD (∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j)) := hE₂_sum ▸ hE₂
  have hprops := a2Root_props_all_dim hB u hE₁_pd_sum v hE₂_pd_sum hc₁0 hc₁1 hc₂0 hc₂1 hli
  dsimp only at hprops
  rw [← hE₁_sum, ← hE₂_sum] at hprops
  obtain ⟨hF2_aG_zero, _, haG_lt_t1, haG_lt_t2, _⟩ := hprops
  -- Grid positivity at `aG` via `a1Root_lt_gram2_smallRoot` + `neg_one_add_smul_gram2_pd`!
  have hE₁psd : IsSymPSD E₁ := ⟨hE₁.1, fun z => by by_cases hz : z = 0; simp [hz]; exact le_of_lt (hE₁.2 z hz)⟩
  have hE₂psd : IsSymPSD E₂ := ⟨hE₂.1, fun z => by by_cases hz : z = 0; simp [hz]; exact le_of_lt (hE₂.2 z hz)⟩
  have hB2 : IsSymPD (B + E₂) := isSymPD_add_isSymPSD hB hE₂psd
  have hB12 : IsSymPD (B + E₂ + E₁) := isSymPD_add_isSymPSD hB2 hE₁psd
  have ht1_lt := a1Root_lt_gram2_smallRoot hB2 u hE₁_pd_sum hc₁0 hc₁1 hli
  dsimp only at ht1_lt; rw [← hE₁_sum] at ht1_lt
  have haG_lt_r1 : aG < (-(gram2 (B + E₂ + E₁)⁻¹ x y 0 0 + gram2 (B + E₂ + E₁)⁻¹ x y 1 1) -
      Real.sqrt ((gram2 (B + E₂ + E₁)⁻¹ x y 0 0 + gram2 (B + E₂ + E₁)⁻¹ x y 1 1) ^ 2 -
        4 * (gram2 (B + E₂ + E₁)⁻¹ x y).det)) /
      (2 * (gram2 (B + E₂ + E₁)⁻¹ x y).det) := lt_trans haG_lt_t1 ht1_lt
  have hGmax_pd : IsSymPD (gram2 (B + E₂ + E₁)⁻¹ x y) := by
    have hpd := gram2_pd_of_linIndep (isSymPD_inv_pd hB12) hli
    refine ⟨by ext i j; simp only [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> simp [gram2]
               · exact hpd.1.symm
               · exact hpd.1, fun z hz => ?_⟩
    have hq : z ⬝ᵥ (gram2 (B + E₂ + E₁)⁻¹ x y).mulVec z =
        gram2 (B + E₂ + E₁)⁻¹ x y 0 0 * z 0 ^ 2 +
        2 * gram2 (B + E₂ + E₁)⁻¹ x y 0 1 * z 0 * z 1 +
        gram2 (B + E₂ + E₁)⁻¹ x y 1 1 * z 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hpd.1.symm]; ring
    rw [hq]
    have hdet : gram2 (B + E₂ + E₁)⁻¹ x y 0 0 * gram2 (B + E₂ + E₁)⁻¹ x y 1 1 -
        gram2 (B + E₂ + E₁)⁻¹ x y 0 1 ^ 2 = (gram2 (B + E₂ + E₁)⁻¹ x y).det := by
      rw [Matrix.det_fin_two, hpd.1.symm]; ring
    by_cases hz1 : z 1 = 0
    · have hz0 : z 0 ≠ 0 := fun h0 => hz (by ext i; fin_cases i <;> assumption)
      rw [hz1]; nlinarith [hpd.2.1, sq_pos_of_ne_zero hz0]
    · have hmul : gram2 (B + E₂ + E₁)⁻¹ x y 0 0 *
          (gram2 (B + E₂ + E₁)⁻¹ x y 0 0 * z 0 ^ 2 +
           2 * gram2 (B + E₂ + E₁)⁻¹ x y 0 1 * z 0 * z 1 +
           gram2 (B + E₂ + E₁)⁻¹ x y 1 1 * z 1 ^ 2) =
          (gram2 (B + E₂ + E₁)⁻¹ x y 0 0 * z 0 + gram2 (B + E₂ + E₁)⁻¹ x y 0 1 * z 1) ^ 2 +
          (gram2 (B + E₂ + E₁)⁻¹ x y).det * z 1 ^ 2 := by rw [← hdet]; ring
      nlinarith [hpd.2.1, hpd.2.2, sq_nonneg (gram2 (B + E₂ + E₁)⁻¹ x y 0 0 * z 0 +
        gram2 (B + E₂ + E₁)⁻¹ x y 0 1 * z 1), sq_pos_of_ne_zero hz1]
  obtain ⟨haG_neg, hneg_max⟩ := neg_one_add_smul_gram2_pd hGmax_pd haG_lt_r1
  set K₀ := B + aG • rank2 x y
  have hK₀sym : K₀ᵀ = K₀ := by
    dsimp only [K₀]; rw [Matrix.transpose_add, hB.1, Matrix.transpose_smul, (isSymPSD_rank2 x y).1]
  have hdet_grid : ∀ k l : ℕ, k ≤ m₁ → l ≤ m₂ →
      0 < (K₀ + (∑ i : Fin m₁, if (i : ℕ) < k then Matrix.vecMulVec (u i) (u i) else 0) +
                (∑ j : Fin m₂, if (j : ℕ) < l then Matrix.vecMulVec (v j) (v j) else 0)).det := by
    intro k l hk hl
    set Mkl := B + (∑ i : Fin m₁, if (i : ℕ) < k then Matrix.vecMulVec (u i) (u i) else 0) +
                   (∑ j : Fin m₂, if (j : ℕ) < l then Matrix.vecMulVec (v j) (v j) else 0)
    have hMkl_pd : IsSymPD Mkl := isSymPD_add_isSymPSD
      (isSymPD_add_isSymPSD hB (isSymPSD_sum Finset.univ _ fun i _ => by
        split_ifs
        · exact isSymPSD_vecMulVec_self (u i)
        · exact ⟨Matrix.transpose_zero, fun _ => by simp⟩))
      (isSymPSD_sum Finset.univ _ fun j _ => by
        split_ifs
        · exact isSymPSD_vecMulVec_self (v j)
        · exact ⟨Matrix.transpose_zero, fun _ => by simp⟩)
    let rem : Fin (m₁ + m₂) → Fin m → ℝ :=
      Fin.append (fun i => if (i : ℕ) < k then 0 else u i)
                 (fun j => if (j : ℕ) < l then 0 else v j)
    have hMmax_eq : B + E₂ + E₁ = Mkl + ∑ s : Fin (m₁ + m₂), Matrix.vecMulVec (rem s) (rem s) := by
      rw [Fin.sum_univ_add]
      have h1 : (∑ i : Fin m₁, Matrix.vecMulVec (rem (Fin.castAdd m₂ i)) (rem (Fin.castAdd m₂ i))) =
          ∑ i : Fin m₁, if (i : ℕ) < k then 0 else Matrix.vecMulVec (u i) (u i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [rem, Fin.append_left]; split_ifs <;> simp
      have h2 : (∑ j : Fin m₂, Matrix.vecMulVec (rem (Fin.natAdd m₁ j)) (rem (Fin.natAdd m₁ j))) =
          ∑ j : Fin m₂, if (j : ℕ) < l then 0 else Matrix.vecMulVec (v j) (v j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [rem, Fin.append_right]; split_ifs <;> simp
      rw [h1, h2]
      have hu_sum : (∑ i : Fin m₁, if (i : ℕ) < k then Matrix.vecMulVec (u i) (u i) else 0) +
          (∑ i : Fin m₁, if (i : ℕ) < k then 0 else Matrix.vecMulVec (u i) (u i)) = E₁ := by
        rw [← Finset.sum_add_distrib, hE₁_sum]
        refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> simp
      have hv_sum : (∑ j : Fin m₂, if (j : ℕ) < l then Matrix.vecMulVec (v j) (v j) else 0) +
          (∑ j : Fin m₂, if (j : ℕ) < l then 0 else Matrix.vecMulVec (v j) (v j)) = E₂ := by
        rw [← Finset.sum_add_distrib, hE₂_sum]
        refine Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> simp
      dsimp only [Mkl]; rw [← hu_sum, ← hv_sum]; abel
    have hinv_diff : IsSymPSD (Mkl⁻¹ - (B + E₂ + E₁)⁻¹) := by
      rw [hMmax_eq]
      exact inv_sub_inv_psd_sum_rank1 hMkl_pd.1 rem (fun s _ =>
        isSymPD_det_pos (isSymPD_add_isSymPSD hMkl_pd (isSymPSD_sum Finset.univ _ fun r _ => by
          split_ifs
          · exact isSymPSD_vecMulVec_self (rem r)
          · exact ⟨Matrix.transpose_zero, fun _ => by simp⟩)))
    have hpos := det_add_smul_rank2_pos_of_neg_gram hMkl_pd hB12 hinv_diff haG_neg hneg_max
    simpa only [Mkl, K₀,
      show B + (∑ i : Fin m₁, if (i : ℕ) < k then Matrix.vecMulVec (u i) (u i) else 0) +
        (∑ j : Fin m₂, if (j : ℕ) < l then Matrix.vecMulVec (v j) (v j) else 0) + aG • rank2 x y =
        B + aG • rank2 x y +
        (∑ i : Fin m₁, if (i : ℕ) < k then Matrix.vecMulVec (u i) (u i) else 0) +
        (∑ j : Fin m₂, if (j : ℕ) < l then Matrix.vecMulVec (v j) (v j) else 0) by abel] using hpos
  -- Path positivity `hf_path` from `aG < a1Root (B + E₁) E₂ c₂ x y ≤ a1Root (B + S_k) E₂ c₂ x y`!
  have hf_path : ∀ k : ℕ, k ≤ m₁ →
      0 < (K₀ + (∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j)) +
                (∑ i : Fin m₁, if (i : ℕ) < k then Matrix.vecMulVec (u i) (u i) else 0)).det -
          c₂ * (K₀ + (∑ i : Fin m₁, if (i : ℕ) < k then Matrix.vecMulVec (u i) (u i) else 0)).det := by
    intro k hk
    set Sk := ∑ i : Fin m₁, if (i : ℕ) < k then Matrix.vecMulVec (u i) (u i) else 0
    have hBSk : IsSymPD (B + Sk) := isSymPD_add_isSymPSD hB (isSymPSD_sum Finset.univ _ fun i _ => by
      split_ifs
      · exact isSymPSD_vecMulVec_self (u i)
      · exact ⟨Matrix.transpose_zero, fun _ => by simp⟩)
    let rem_u : Fin m₁ → Fin m → ℝ := fun i => if (i : ℕ) < k then 0 else u i
    have hrem_eq : B + Sk + ∑ i : Fin m₁, Matrix.vecMulVec (rem_u i) (rem_u i) = B + E₁ := by
      have h1 : (∑ i : Fin m₁, Matrix.vecMulVec (rem_u i) (rem_u i)) =
          ∑ i : Fin m₁, if (i : ℕ) < k then 0 else Matrix.vecMulVec (u i) (u i) := by
        refine Finset.sum_congr rfl fun i _ => ?_; dsimp only [rem_u]; split_ifs <;> simp
      rw [h1, add_assoc, ← Finset.sum_add_distrib, hE₁_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> simp
    have hmono := a1Root_mono_sum_rank1 hBSk v hE₂_pd_sum rem_u hc₂0 hc₂1 hli
    dsimp only at hmono; rw [← hE₂_sum, hrem_eq] at hmono
    have haG_lt_k : aG < a1Root (B + Sk) E₂ c₂ x y := lt_of_lt_of_le haG_lt_t2 hmono
    -- `F1 (B + Sk) E₂ c₂ x y t > 0` for `t < a1Root (B + Sk) E₂ c₂ x y`!
    have hF1_k : 0 < F1 (B + Sk) E₂ c₂ x y aG := by
      have hBskE2 : IsSymPD (B + Sk + E₂) := isSymPD_add_isSymPSD hBSk hE₂psd
      have hq2_pos : 0 < (B + Sk + E₂).det * (gram2 (B + Sk + E₂)⁻¹ x y).det -
          c₂ * ((B + Sk).det * (gram2 (B + Sk)⁻¹ x y).det) := by
        have hm := det_mul_gram2_det_le_add_sum_vecMulVec hBSk v x y
        rw [← hE₂_sum] at hm
        have hp := mul_pos (isSymPD_det_pos hBSk) (gram2_pd_of_linIndep (isSymPD_inv_pd hBSk) hli).2.2
        nlinarith
      have hF1_quad : ∀ t : ℝ, F1 (B + Sk) E₂ c₂ x y t =
          ((B + Sk + E₂).det - c₂ * (B + Sk).det) +
          ((B + Sk + E₂).det * (gram2 (B + Sk + E₂)⁻¹ x y 0 0 + gram2 (B + Sk + E₂)⁻¹ x y 1 1) -
            c₂ * (B + Sk).det * (gram2 (B + Sk)⁻¹ x y 0 0 + gram2 (B + Sk)⁻¹ x y 1 1)) * t +
          ((B + Sk + E₂).det * (gram2 (B + Sk + E₂)⁻¹ x y).det -
            c₂ * ((B + Sk).det * (gram2 (B + Sk)⁻¹ x y).det)) * t ^ 2 := fun t => by
        dsimp only [F1]
        rw [det_add_smul_rank2 (B + Sk + E₂) x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hBskE2)) t,
            det_add_smul_rank2 (B + Sk) x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hBSk)) t]; ring
      set q₀ := (B + Sk + E₂).det - c₂ * (B + Sk).det
      set q₁ := (B + Sk + E₂).det * (gram2 (B + Sk + E₂)⁻¹ x y 0 0 + gram2 (B + Sk + E₂)⁻¹ x y 1 1) -
          c₂ * (B + Sk).det * (gram2 (B + Sk)⁻¹ x y 0 0 + gram2 (B + Sk)⁻¹ x y 1 1)
      set q₂ := (B + Sk + E₂).det * (gram2 (B + Sk + E₂)⁻¹ x y).det -
          c₂ * ((B + Sk).det * (gram2 (B + Sk)⁻¹ x y).det)
      have ha_root := (a1Root_mono_rank1 hBSk v hE₂_pd_sum hc₂0 hc₂1 hli 0).1
      rw [← hE₂_sum] at ha_root
      have hdisc_nn : 0 ≤ q₁ ^ 2 - 4 * q₀ * q₂ := by
        have h1 := hF1_quad (a1Root (B + Sk) E₂ c₂ x y)
        rw [ha_root] at h1
        have hsq : (2 * q₂ * a1Root (B + Sk) E₂ c₂ x y + q₁) ^ 2 - (q₁ ^ 2 - 4 * q₀ * q₂) =
            4 * q₂ * (q₀ + q₁ * a1Root (B + Sk) E₂ c₂ x y + q₂ * a1Root (B + Sk) E₂ c₂ x y ^ 2) := by ring
        nlinarith [sq_nonneg (2 * q₂ * a1Root (B + Sk) E₂ c₂ x y + q₁)]
      set s := Real.sqrt (q₁ ^ 2 - 4 * q₀ * q₂)
      have hs_sq : s ^ 2 = q₁ ^ 2 - 4 * q₀ * q₂ := Real.sq_sqrt hdisc_nn
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have ha_def : a1Root (B + Sk) E₂ c₂ x y = (-q₁ - s) / (2 * q₂) := by
        dsimp only [a1Root, q₀, q₁, q₂, s]; ring_nf
      rw [ha_def, lt_div_iff₀ (by linarith : 0 < 2 * q₂)] at haG_lt_k
      have hsq_lt : s ^ 2 < (2 * q₂ * aG + q₁) ^ 2 := by nlinarith
      have h3 : (2 * q₂ * aG + q₁) ^ 2 - s ^ 2 = 4 * q₂ * (q₀ + q₁ * aG + q₂ * aG ^ 2) := by
        rw [hs_sq]; ring
      rw [hF1_quad aG]; nlinarith
    dsimp only [F1] at hF1_k
    rw [← hE₂_sum]
    simpa only [K₀, Sk,
      show B + aG • rank2 x y + E₂ + Sk = B + Sk + E₂ + aG • rank2 x y by abel,
      show B + aG • rank2 x y + Sk = B + Sk + aG • rank2 x y by abel] using hF1_k
  -- Apply `pure_all_dim_H_psd`!
  have heq0 : (K₀ + (∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)) +
               (∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j))).det -
              c₁ * (K₀ + (∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j))).det -
              c₂ * (K₀ + (∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i))).det +
              c₁ * c₂ * K₀.det = 0 := by
    rw [← hE₁_sum, ← hE₂_sum]
    dsimp only [F2, F1] at hF2_aG_zero
    have h1 : B + E₂ + E₁ + aG • rank2 x y = K₀ + E₁ + E₂ := by dsimp only [K₀]; abel
    have h2 : B + E₂ + aG • rank2 x y = K₀ + E₂ := by dsimp only [K₀]; abel
    have h3 : B + E₁ + aG • rank2 x y = K₀ + E₁ := by dsimp only [K₀]; abel
    rw [h1, h2, h3] at hF2_aG_zero; linarith
  have hH := pure_all_dim_H_psd hK₀sym u v hE₁_pd_sum hE₂_pd_sum hc₁0 hc₂0 hdet_grid hf_path heq0
    ((aG * ξ) • x) (lastCol E₁_big) (lastCol E₂_big)
  dsimp only at hH
  rw [← hE₁_sum, ← hE₂_sum] at hH
  -- Also `K₁₂.det - c₂ * K₁.det > 0` and `K₁₂.det - c₁ * K₂.det > 0`:
  have hf1_pos : 0 < (K₀ + E₁ + E₂).det - c₂ * (K₀ + E₁).det := by
    have h := hf_path m₁ le_rfl
    simp only [sum_lt_full, ← hE₁_sum, ← hE₂_sum] at h
    simpa only [show K₀ + E₂ + E₁ = K₀ + E₁ + E₂ by abel] using h
  have hf2_pos : 0 < (K₀ + E₁ + E₂).det - c₁ * (K₀ + E₂).det := by
    have hF1_bot_pos : 0 < (K₀ + E₁).det - c₁ * K₀.det := by
      have hmono := a1Root_mono_sum_rank1 hB u hE₁_pd_sum v hc₁0 hc₁1 hli
      dsimp only at hmono; rw [← hE₁_sum, ← hE₂_sum] at hmono
      have haG_lt_b : aG < a1Root B E₁ c₁ x y := lt_of_lt_of_le haG_lt_t1 hmono
      have hB1 : IsSymPD (B + E₁) := isSymPD_add_isSymPSD hB hE₁psd
      have hq2_pos : 0 < (B + E₁).det * (gram2 (B + E₁)⁻¹ x y).det -
          c₁ * (B.det * (gram2 B⁻¹ x y).det) := by
        have hm := det_mul_gram2_det_le_add_sum_vecMulVec hB u x y
        rw [← hE₁_sum] at hm
        have hp := mul_pos (isSymPD_det_pos hB) (gram2_pd_of_linIndep (isSymPD_inv_pd hB) hli).2.2
        nlinarith
      have hF1_quad : ∀ t : ℝ, F1 B E₁ c₁ x y t =
          ((B + E₁).det - c₁ * B.det) +
          ((B + E₁).det * (gram2 (B + E₁)⁻¹ x y 0 0 + gram2 (B + E₁)⁻¹ x y 1 1) -
            c₁ * B.det * (gram2 B⁻¹ x y 0 0 + gram2 B⁻¹ x y 1 1)) * t +
          ((B + E₁).det * (gram2 (B + E₁)⁻¹ x y).det -
            c₁ * (B.det * (gram2 B⁻¹ x y).det)) * t ^ 2 := fun t => by
        dsimp only [F1]
        rw [det_add_smul_rank2 (B + E₁) x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hB1)) t,
            det_add_smul_rank2 B x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hB)) t]; ring
      set q₀ := (B + E₁).det - c₁ * B.det
      set q₁ := (B + E₁).det * (gram2 (B + E₁)⁻¹ x y 0 0 + gram2 (B + E₁)⁻¹ x y 1 1) -
          c₁ * B.det * (gram2 B⁻¹ x y 0 0 + gram2 B⁻¹ x y 1 1)
      set q₂ := (B + E₁).det * (gram2 (B + E₁)⁻¹ x y).det -
          c₁ * (B.det * (gram2 B⁻¹ x y).det)
      have ha_root := (a1Root_mono_rank1 hB u hE₁_pd_sum hc₁0 hc₁1 hli 0).1
      rw [← hE₁_sum] at ha_root
      have hdisc_nn : 0 ≤ q₁ ^ 2 - 4 * q₀ * q₂ := by
        have h1 := hF1_quad (a1Root B E₁ c₁ x y); rw [ha_root] at h1
        have hsq : (2 * q₂ * a1Root B E₁ c₁ x y + q₁) ^ 2 - (q₁ ^ 2 - 4 * q₀ * q₂) =
            4 * q₂ * (q₀ + q₁ * a1Root B E₁ c₁ x y + q₂ * a1Root B E₁ c₁ x y ^ 2) := by ring
        nlinarith [sq_nonneg (2 * q₂ * a1Root B E₁ c₁ x y + q₁)]
      set s := Real.sqrt (q₁ ^ 2 - 4 * q₀ * q₂)
      have hs_sq : s ^ 2 = q₁ ^ 2 - 4 * q₀ * q₂ := Real.sq_sqrt hdisc_nn
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have ha_def : a1Root B E₁ c₁ x y = (-q₁ - s) / (2 * q₂) := by
        dsimp only [a1Root, q₀, q₁, q₂, s]; ring_nf
      rw [ha_def, lt_div_iff₀ (by linarith : 0 < 2 * q₂)] at haG_lt_b
      have hsq_lt : s ^ 2 < (2 * q₂ * aG + q₁) ^ 2 := by nlinarith
      have h3 : (2 * q₂ * aG + q₁) ^ 2 - s ^ 2 = 4 * q₂ * (q₀ + q₁ * aG + q₂ * aG ^ 2) := by
        rw [hs_sq]; ring
      have hpos : 0 < F1 B E₁ c₁ x y aG := by
        rw [hF1_quad aG]; nlinarith only [hsq_lt, h3, hq2_pos]
      dsimp only [F1] at hpos
      simpa only [K₀, show B + E₁ + aG • rank2 x y = B + aG • rank2 x y + E₁ by abel] using hpos
    rw [← hE₁_sum, ← hE₂_sum] at heq0
    nlinarith
  -- Now expand `F2 B_big E₁_big E₂_big c₁ c₂ x_big y_big aG` via `det_schur_last`!
  have htop_r : topLeft (rank2 x_big y_big) = rank2 x y := by
    ext i j; simp [topLeft, rank2, x, y, topVec, Matrix.vecMulVec_apply]
  have hcol_r : lastCol (rank2 x_big y_big) = ξ • x := by
    ext i; simp [lastCol, rank2, x, ξ, topVec, hy_last, Matrix.vecMulVec_apply]; ring
  have hll_r : (rank2 x_big y_big) (Fin.last m) (Fin.last m) = ξ ^ 2 := by
    simp [rank2, ξ, hy_last, Matrix.vecMulVec_apply, sq]
  have hdet0 : (B_big + aG • rank2 x_big y_big).det =
      (B_big (Fin.last m) (Fin.last m) + aG * ξ ^ 2) * K₀.det -
      ((aG * ξ) • x) ⬝ᵥ (K₀.det • K₀⁻¹).mulVec ((aG * ξ) • x) := by
    have htop : topLeft (B_big + aG • rank2 x_big y_big) = K₀ := by
      ext i j; simp [K₀, B, topLeft, rank2, x, y, topVec, Matrix.vecMulVec_apply]
    have hcol : lastCol (B_big + aG • rank2 x_big y_big) = (aG * ξ) • x := by
      ext i
      have hb0 := congr_fun hB_col i
      simp only [lastCol, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
        Pi.zero_apply] at hb0 ⊢
      rw [hb0, zero_add]
      have hr := congr_fun hcol_r i
      simp only [lastCol, Pi.smul_apply, smul_eq_mul] at hr
      rw [hr]; ring
    have hsym : (B_big + aG • rank2 x_big y_big)ᵀ = B_big + aG • rank2 x_big y_big := by
      rw [Matrix.transpose_add, hB_big.1, Matrix.transpose_smul, (isSymPSD_rank2 x_big y_big).1]
    have hK0_ne : K₀.det ≠ 0 := ne_of_gt (by simpa using hdet_grid 0 0 (Nat.zero_le _) (Nat.zero_le _))
    rw [det_schur_last hsym (htop.symm ▸ hK0_ne), htop, hcol]
    simp [hll_r]
  have hdet1 : (B_big + E₁_big + aG • rank2 x_big y_big).det =
      (B_big (Fin.last m) (Fin.last m) + E₁_big (Fin.last m) (Fin.last m) + aG * ξ ^ 2) * (K₀ + E₁).det -
      ((aG * ξ) • x + lastCol E₁_big) ⬝ᵥ ((K₀ + E₁).det • (K₀ + E₁)⁻¹).mulVec ((aG * ξ) • x + lastCol E₁_big) := by
    have htop : topLeft (B_big + E₁_big + aG • rank2 x_big y_big) = K₀ + E₁ := by
      ext i j; simp [K₀, B, E₁, topLeft, rank2, x, y, topVec, Matrix.vecMulVec_apply]; ring
    have hcol : lastCol (B_big + E₁_big + aG • rank2 x_big y_big) = (aG * ξ) • x + lastCol E₁_big := by
      ext i
      have hb0 := congr_fun hB_col i
      have hr := congr_fun hcol_r i
      simp only [lastCol, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply] at hb0 hr ⊢
      rw [hb0, zero_add, hr]; ring
    have hsym : (B_big + E₁_big + aG • rank2 x_big y_big)ᵀ = B_big + E₁_big + aG • rank2 x_big y_big := by
      rw [Matrix.transpose_add, Matrix.transpose_add, hB_big.1, hE₁_big.1,
          Matrix.transpose_smul, (isSymPSD_rank2 x_big y_big).1]
    have hK1_ne : (K₀ + E₁).det ≠ 0 := ne_of_gt (by
      simpa [sum_lt_full, ← hE₁_sum] using hdet_grid m₁ 0 le_rfl (Nat.zero_le _))
    rw [det_schur_last hsym (htop.symm ▸ hK1_ne), htop, hcol]
    simp [hll_r]
  have hdet2 : (B_big + E₂_big + aG • rank2 x_big y_big).det =
      (B_big (Fin.last m) (Fin.last m) + E₂_big (Fin.last m) (Fin.last m) + aG * ξ ^ 2) * (K₀ + E₂).det -
      ((aG * ξ) • x + lastCol E₂_big) ⬝ᵥ ((K₀ + E₂).det • (K₀ + E₂)⁻¹).mulVec ((aG * ξ) • x + lastCol E₂_big) := by
    have htop : topLeft (B_big + E₂_big + aG • rank2 x_big y_big) = K₀ + E₂ := by
      ext i j; simp [K₀, B, E₂, topLeft, rank2, x, y, topVec, Matrix.vecMulVec_apply]; ring
    have hcol : lastCol (B_big + E₂_big + aG • rank2 x_big y_big) = (aG * ξ) • x + lastCol E₂_big := by
      ext i
      have hb0 := congr_fun hB_col i
      have hr := congr_fun hcol_r i
      simp only [lastCol, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply] at hb0 hr ⊢
      rw [hb0, zero_add, hr]; ring
    have hsym : (B_big + E₂_big + aG • rank2 x_big y_big)ᵀ = B_big + E₂_big + aG • rank2 x_big y_big := by
      rw [Matrix.transpose_add, Matrix.transpose_add, hB_big.1, hE₂_big.1,
          Matrix.transpose_smul, (isSymPSD_rank2 x_big y_big).1]
    have hK2_ne : (K₀ + E₂).det ≠ 0 := ne_of_gt (by
      simpa [sum_lt_full, ← hE₂_sum] using hdet_grid 0 m₂ (Nat.zero_le _) le_rfl)
    rw [det_schur_last hsym (htop.symm ▸ hK2_ne), htop, hcol]
    simp [hll_r]
  have hdet12 : (B_big + E₂_big + E₁_big + aG • rank2 x_big y_big).det =
      (B_big (Fin.last m) (Fin.last m) + E₂_big (Fin.last m) (Fin.last m) +
        E₁_big (Fin.last m) (Fin.last m) + aG * ξ ^ 2) * (K₀ + E₁ + E₂).det -
      ((aG * ξ) • x + lastCol E₁_big + lastCol E₂_big) ⬝ᵥ
        ((K₀ + E₁ + E₂).det • (K₀ + E₁ + E₂)⁻¹).mulVec ((aG * ξ) • x + lastCol E₁_big + lastCol E₂_big) := by
    have htop : topLeft (B_big + E₂_big + E₁_big + aG • rank2 x_big y_big) = K₀ + E₁ + E₂ := by
      ext i j; simp [K₀, B, E₁, E₂, topLeft, rank2, x, y, topVec, Matrix.vecMulVec_apply]; ring
    have hcol : lastCol (B_big + E₂_big + E₁_big + aG • rank2 x_big y_big) =
        (aG * ξ) • x + lastCol E₁_big + lastCol E₂_big := by
      ext i
      have hb0 := congr_fun hB_col i
      have hr := congr_fun hcol_r i
      simp only [lastCol, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply] at hb0 hr ⊢
      rw [hb0, zero_add, hr]; ring
    have hsym : (B_big + E₂_big + E₁_big + aG • rank2 x_big y_big)ᵀ =
        B_big + E₂_big + E₁_big + aG • rank2 x_big y_big := by
      rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_add, hB_big.1, hE₂_big.1,
          hE₁_big.1, Matrix.transpose_smul, (isSymPSD_rank2 x_big y_big).1]
    have hK12_ne : (K₀ + E₁ + E₂).det ≠ 0 := ne_of_gt (by
      simpa [sum_lt_full, ← hE₁_sum, ← hE₂_sum] using hdet_grid m₁ m₂ le_rfl le_rfl)
    rw [det_schur_last hsym (htop.symm ▸ hK12_ne), htop, hcol]
    simp [hll_r]
  have hsch1 : lastCol E₁_big ⬝ᵥ E₁⁻¹.mulVec (lastCol E₁_big) ≤ E₁_big (Fin.last m) (Fin.last m) :=
    schur_le_last hE₁_big
  have hsch2 : lastCol E₂_big ⬝ᵥ E₂⁻¹.mulVec (lastCol E₂_big) ≤ E₂_big (Fin.last m) (Fin.last m) :=
    schur_le_last hE₂_big
  dsimp only [F2, F1]
  rw [hdet12, hdet2, hdet1, hdet0]
  rw [← hE₁_sum, ← hE₂_sum] at heq0
  have hbound1 : lastCol E₁_big ⬝ᵥ E₁⁻¹.mulVec (lastCol E₁_big) * ((K₀ + E₁ + E₂).det - c₂ * (K₀ + E₁).det) ≤
      E₁_big (Fin.last m) (Fin.last m) * ((K₀ + E₁ + E₂).det - c₂ * (K₀ + E₁).det) :=
    mul_le_mul_of_nonneg_right hsch1 (le_of_lt hf1_pos)
  have hbound2 : lastCol E₂_big ⬝ᵥ E₂⁻¹.mulVec (lastCol E₂_big) * ((K₀ + E₁ + E₂).det - c₁ * (K₀ + E₂).det) ≤
      E₂_big (Fin.last m) (Fin.last m) * ((K₀ + E₁ + E₂).det - c₁ * (K₀ + E₂).det) :=
    mul_le_mul_of_nonneg_right hsch2 (le_of_lt hf2_pos)
  linear_combination hH + hbound1 + hbound2 -
    (B_big (Fin.last m) (Fin.last m) + aG * ξ ^ 2) * heq0

/-! ## Part 4a: Quadratic Pencil Root Monotonicity, `a₂`-Monotonicity, and `F₃` Discriminant -/

set_option maxHeartbeats 400000 in
/-- **Pure-algebra quadratic pencil root-monotonicity lemma**:
Given two quadratics `p(t) = p₀ + p₁ t + p₂ t²` and `g(t) = g₀ + g₁ t + g₂ t²` with `p₂ > 0`,
`g₂ > 0`, `g` having positive discriminant, `p(a_g) ≥ 0` at the smaller root `a_g` of `g`, and
`disc(p + s g) > 0` for all `s ≥ 0`:
then for every `s ≥ 0`, the smaller root `a(p + s g)` satisfies `a(p + s g) ≤ a(p)`. -/
lemma quad_pencil_smallRoot_mono {p₀ p₁ p₂ g₀ g₁ g₂ : ℝ}
    (hp₂ : 0 < p₂) (hg₂ : 0 < g₂)
    (hdisc_g : 0 < g₁ ^ 2 - 4 * g₀ * g₂)
    (hdisc_s : ∀ s : ℝ, 0 ≤ s → 0 < (p₁ + s * g₁) ^ 2 - 4 * (p₀ + s * g₀) * (p₂ + s * g₂))
    (hpa : 0 ≤ p₀ + p₁ * ((-g₁ - Real.sqrt (g₁ ^ 2 - 4 * g₀ * g₂)) / (2 * g₂)) +
        p₂ * ((-g₁ - Real.sqrt (g₁ ^ 2 - 4 * g₀ * g₂)) / (2 * g₂)) ^ 2)
    {s : ℝ} (hs : 0 ≤ s) :
    (-(p₁ + s * g₁) - Real.sqrt ((p₁ + s * g₁) ^ 2 - 4 * (p₀ + s * g₀) * (p₂ + s * g₂))) /
        (2 * (p₂ + s * g₂)) ≤
      (-p₁ - Real.sqrt (p₁ ^ 2 - 4 * p₀ * p₂)) / (2 * p₂) := by
  set sq_g := Real.sqrt (g₁ ^ 2 - 4 * g₀ * g₂)
  have hsq_g_pos : 0 < sq_g := Real.sqrt_pos.mpr hdisc_g
  have hsq_g_sq : sq_g ^ 2 = g₁ ^ 2 - 4 * g₀ * g₂ := Real.sq_sqrt (le_of_lt hdisc_g)
  set a_g := (-g₁ - sq_g) / (2 * g₂)
  set b_g := (-g₁ + sq_g) / (2 * g₂)
  have hab_g : a_g < b_g := by
    dsimp only [a_g, b_g]
    exact div_lt_div_of_pos_right (by linarith) (by linarith)
  have hdisc_p : 0 < p₁ ^ 2 - 4 * p₀ * p₂ := by simpa using hdisc_s 0 le_rfl
  set sq_p := Real.sqrt (p₁ ^ 2 - 4 * p₀ * p₂)
  have hsq_p_pos : 0 < sq_p := Real.sqrt_pos.mpr hdisc_p
  have hsq_p_sq : sq_p ^ 2 = p₁ ^ 2 - 4 * p₀ * p₂ := Real.sq_sqrt (le_of_lt hdisc_p)
  set a_p := (-p₁ - sq_p) / (2 * p₂)
  set b_p := (-p₁ + sq_p) / (2 * p₂)
  have hab_p : a_p < b_p := by
    dsimp only [a_p, b_p]
    exact div_lt_div_of_pos_right (by linarith) (by linarith)
  have hp_fac : ∀ t : ℝ, p₀ + p₁ * t + p₂ * t ^ 2 = p₂ * (t - a_p) * (t - b_p) := fun t => by
    dsimp only [a_p, b_p]; field_simp [ne_of_gt hp₂]; linear_combination hsq_p_sq
  have hg_fac : ∀ t : ℝ, g₀ + g₁ * t + g₂ * t ^ 2 = g₂ * (t - a_g) * (t - b_g) := fun t => by
    dsimp only [a_g, b_g]; field_simp [ne_of_gt hg₂]; linear_combination hsq_g_sq
  -- Continuous root functions `a(u)` and `b(u)` for `u ≥ 0`:
  let aF (u : ℝ) : ℝ :=
    (-(p₁ + u * g₁) - Real.sqrt ((p₁ + u * g₁) ^ 2 - 4 * (p₀ + u * g₀) * (p₂ + u * g₂))) /
      (2 * (p₂ + u * g₂))
  let bF (u : ℝ) : ℝ :=
    (-(p₁ + u * g₁) + Real.sqrt ((p₁ + u * g₁) ^ 2 - 4 * (p₀ + u * g₀) * (p₂ + u * g₂))) /
      (2 * (p₂ + u * g₂))
  have hroot_aF : ∀ u : ℝ, 0 ≤ u →
      (p₀ + u * g₀) + (p₁ + u * g₁) * aF u + (p₂ + u * g₂) * (aF u) ^ 2 = 0 := by
    intro u hu
    have hd := hdisc_s u hu
    set su := Real.sqrt ((p₁ + u * g₁) ^ 2 - 4 * (p₀ + u * g₀) * (p₂ + u * g₂))
    have hsq : su ^ 2 = (p₁ + u * g₁) ^ 2 - 4 * (p₀ + u * g₀) * (p₂ + u * g₂) := Real.sq_sqrt (le_of_lt hd)
    have hden : 0 < p₂ + u * g₂ := by nlinarith
    have haFu : aF u = (-(p₁ + u * g₁) - su) / (2 * (p₂ + u * g₂)) := rfl
    rw [haFu]; field_simp [ne_of_gt hden]; linear_combination hsq
  have hroot_bF : ∀ u : ℝ, 0 ≤ u →
      (p₀ + u * g₀) + (p₁ + u * g₁) * bF u + (p₂ + u * g₂) * (bF u) ^ 2 = 0 := by
    intro u hu
    have hd := hdisc_s u hu
    set su := Real.sqrt ((p₁ + u * g₁) ^ 2 - 4 * (p₀ + u * g₀) * (p₂ + u * g₂))
    have hsq : su ^ 2 = (p₁ + u * g₁) ^ 2 - 4 * (p₀ + u * g₀) * (p₂ + u * g₂) := Real.sq_sqrt (le_of_lt hd)
    have hden : 0 < p₂ + u * g₂ := by nlinarith
    have hbFu : bF u = (-(p₁ + u * g₁) + su) / (2 * (p₂ + u * g₂)) := rfl
    rw [hbFu]; field_simp [ne_of_gt hden]; linear_combination hsq
  have hcont_lin : Continuous (fun u : ℝ => p₁ + u * g₁) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hcont_rad : Continuous (fun u : ℝ =>
      Real.sqrt ((p₁ + u * g₁) ^ 2 - 4 * (p₀ + u * g₀) * (p₂ + u * g₂))) :=
    Real.continuous_sqrt.comp ((hcont_lin.pow 2).sub
      ((continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const))).mul
        (continuous_const.add (continuous_id.mul continuous_const))))
  have hcont_den : Continuous (fun u : ℝ => 2 * (p₂ + u * g₂)) :=
    continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const))
  have hden_ne : ∀ u ∈ Set.Ici (0 : ℝ), 2 * (p₂ + u * g₂) ≠ 0 := fun u hu => by
    have h0 : 0 ≤ u * g₂ := mul_nonneg hu (le_of_lt hg₂)
    exact ne_of_gt (by linarith)
  have hcont_aF : ContinuousOn aF (Set.Ici 0) :=
    (hcont_lin.neg.sub hcont_rad).continuousOn.div hcont_den.continuousOn hden_ne
  have hcont_bF : ContinuousOn bF (Set.Ici 0) :=
    (hcont_lin.neg.add hcont_rad).continuousOn.div hcont_den.continuousOn hden_ne
  -- Midpoint `m_g = (a_g + b_g) / 2` has `g(m_g) < 0`:
  set m_g := (a_g + b_g) / 2
  have hmg_gt : a_g < m_g := by dsimp only [m_g]; linarith
  have hmg_lt : m_g < b_g := by dsimp only [m_g]; linarith
  have hgm_neg : g₀ + g₁ * m_g + g₂ * m_g ^ 2 < 0 := by
    rw [hg_fac]
    exact mul_neg_of_pos_of_neg (mul_pos hg₂ (by linarith)) (by linarith)
  -- Pick `U > 0` large enough that `(p + U g)(m_g) < 0`, so `aF U < m_g < bF U`:
  set U := max 1 ((p₀ + p₁ * m_g + p₂ * m_g ^ 2) / (-(g₀ + g₁ * m_g + g₂ * m_g ^ 2)) + 1)
  have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hU_neg : (p₀ + U * g₀) + (p₁ + U * g₁) * m_g + (p₂ + U * g₂) * m_g ^ 2 < 0 := by
    have h1 : (p₀ + p₁ * m_g + p₂ * m_g ^ 2) / (-(g₀ + g₁ * m_g + g₂ * m_g ^ 2)) + 1 ≤ U := le_max_right _ _
    have hneg_pos : 0 < -(g₀ + g₁ * m_g + g₂ * m_g ^ 2) := by linarith
    have h2 : (p₀ + p₁ * m_g + p₂ * m_g ^ 2) + (-(g₀ + g₁ * m_g + g₂ * m_g ^ 2)) ≤
        U * (-(g₀ + g₁ * m_g + g₂ * m_g ^ 2)) := by
      rw [← div_le_iff₀ hneg_pos]
      have : (p₀ + p₁ * m_g + p₂ * m_g ^ 2 + -(g₀ + g₁ * m_g + g₂ * m_g ^ 2)) /
          (-(g₀ + g₁ * m_g + g₂ * m_g ^ 2)) =
          (p₀ + p₁ * m_g + p₂ * m_g ^ 2) / (-(g₀ + g₁ * m_g + g₂ * m_g ^ 2)) + 1 := by
        rw [add_div, div_self (ne_of_gt hneg_pos)]
      linarith
    linarith
  have haU_lt_m : aF U < m_g := by
    have hd := hdisc_s U (le_of_lt hU_pos)
    have hsq := Real.sq_sqrt (le_of_lt hd)
    have hden : 0 < p₂ + U * g₂ := by nlinarith only [hp₂, hg₂, hU_pos]
    dsimp only [aF]
    rw [div_lt_iff₀ (by linarith : 0 < 2 * (p₂ + U * g₂))]
    have hsq2 : (2 * (p₂ + U * g₂) * m_g + (p₁ + U * g₁)) ^ 2 <
        Real.sqrt ((p₁ + U * g₁) ^ 2 - 4 * (p₀ + U * g₀) * (p₂ + U * g₂)) ^ 2 := by
      rw [hsq]
      have hid : (2 * (p₂ + U * g₂) * m_g + (p₁ + U * g₁)) ^ 2 -
          ((p₁ + U * g₁) ^ 2 - 4 * (p₀ + U * g₀) * (p₂ + U * g₂)) =
          4 * (p₂ + U * g₂) * ((p₀ + U * g₀) + (p₁ + U * g₁) * m_g + (p₂ + U * g₂) * m_g ^ 2) := by ring
      nlinarith only [hid, hden, hU_neg]
    nlinarith only [hsq2, Real.sqrt_nonneg ((p₁ + U * g₁) ^ 2 - 4 * (p₀ + U * g₀) * (p₂ + U * g₂))]
  have hm_lt_bU : m_g < bF U := by
    have hd := hdisc_s U (le_of_lt hU_pos)
    have hsq := Real.sq_sqrt (le_of_lt hd)
    have hden : 0 < p₂ + U * g₂ := by nlinarith only [hp₂, hg₂, hU_pos]
    dsimp only [bF]
    rw [lt_div_iff₀ (by linarith : 0 < 2 * (p₂ + U * g₂))]
    have hsq2 : (2 * (p₂ + U * g₂) * m_g + (p₁ + U * g₁)) ^ 2 <
        Real.sqrt ((p₁ + U * g₁) ^ 2 - 4 * (p₀ + U * g₀) * (p₂ + U * g₂)) ^ 2 := by
      rw [hsq]
      have hid : (2 * (p₂ + U * g₂) * m_g + (p₁ + U * g₁)) ^ 2 -
          ((p₁ + U * g₁) ^ 2 - 4 * (p₀ + U * g₀) * (p₂ + U * g₂)) =
          4 * (p₂ + U * g₂) * ((p₀ + U * g₀) + (p₁ + U * g₁) * m_g + (p₂ + U * g₂) * m_g ^ 2) := by ring
      nlinarith only [hid, hden, hU_neg]
    nlinarith only [hsq2, Real.sqrt_nonneg ((p₁ + U * g₁) ^ 2 - 4 * (p₀ + U * g₀) * (p₂ + U * g₂))]
  -- Step 1: `a_p ≤ b_g` (otherwise `aF 0 = a_p > b_g > m_g > aF U`, so IVT gives `u` with `aF u = b_g`!).
  have hap_le_bg : a_p ≤ b_g := by
    by_contra hlt; push Not at hlt
    have haF0 : aF 0 = a_p := by simp [aF, a_p, sq_p]
    have hmem : b_g ∈ Set.Icc (aF U) (aF 0) := ⟨by linarith only [haU_lt_m, hmg_lt], by linarith only [haF0, hlt]⟩
    have hivt := intermediate_value_Icc' (le_of_lt hU_pos)
      (hcont_aF.mono (fun x hx => hx.1)) hmem
    obtain ⟨u, hu, hau⟩ := hivt
    have h0 := hroot_aF u hu.1
    rw [hau] at h0
    have hgb : g₀ + g₁ * b_g + g₂ * b_g ^ 2 = 0 := by rw [hg_fac]; ring
    have hpb : 0 < p₀ + p₁ * b_g + p₂ * b_g ^ 2 := by
      rw [hp_fac]
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hp₂ (by linarith only [hlt]))
        (by linarith only [hlt, hab_p])
    have hsplit : (p₀ + u * g₀) + (p₁ + u * g₁) * b_g + (p₂ + u * g₂) * b_g ^ 2 =
        (p₀ + p₁ * b_g + p₂ * b_g ^ 2) + u * (g₀ + g₁ * b_g + g₂ * b_g ^ 2) := by ring
    rw [hsplit, hgb, mul_zero, add_zero] at h0
    linarith only [h0, hpb]
  -- Step 2: `a_g ≤ b_p` (otherwise `bF 0 = b_p < a_g < m_g < bF U`, so IVT gives `u` with `bF u = a_g`!).
  have hag_le_bp : a_g ≤ b_p := by
    by_contra hlt; push Not at hlt
    have hbF0 : bF 0 = b_p := by simp [bF, b_p, sq_p]
    have hmem : a_g ∈ Set.Icc (bF 0) (bF U) := ⟨by linarith only [hbF0, hlt], by linarith only [hmg_gt, hm_lt_bU]⟩
    have hivt := intermediate_value_Icc (le_of_lt hU_pos)
      (hcont_bF.mono (fun x hx => hx.1)) hmem
    obtain ⟨u, hu, hbu⟩ := hivt
    have h0 := hroot_bF u hu.1
    rw [hbu] at h0
    have hga : g₀ + g₁ * a_g + g₂ * a_g ^ 2 = 0 := by rw [hg_fac]; ring
    have hpa_pos : 0 < p₀ + p₁ * a_g + p₂ * a_g ^ 2 := by
      rw [hp_fac]
      exact mul_pos (mul_pos hp₂ (by linarith only [hlt, hab_p])) (by linarith only [hlt])
    have hsplit : (p₀ + u * g₀) + (p₁ + u * g₁) * a_g + (p₂ + u * g₂) * a_g ^ 2 =
        (p₀ + p₁ * a_g + p₂ * a_g ^ 2) + u * (g₀ + g₁ * a_g + g₂ * a_g ^ 2) := by ring
    rw [hsplit, hga, mul_zero, add_zero] at h0
    linarith only [h0, hpa_pos]
  -- Step 3: `a_g ≤ a_p` (since `p(a_g) ≥ 0` rules out `a_p < a_g < b_p`, and `a_g = b_p` gives `disc = 0`!).
  have hag_le_ap : a_g ≤ a_p := by
    by_contra hlt; push Not at hlt
    rw [hp_fac] at hpa
    have hbp_le : b_p ≤ a_g := by
      have hpos : 0 < p₂ * (a_g - a_p) := mul_pos hp₂ (by linarith only [hlt])
      nlinarith only [hpa, hpos]
    have heq : a_g = b_p := le_antisymm hag_le_bp hbp_le
    -- At `u := p₂ * (a_g - a_p) / (g₂ * (b_g - a_g)) > 0`, `p + u g = (p₂ + u g₂) (t - a_g)²` has `disc = 0`!
    set u := p₂ * (a_g - a_p) / (g₂ * (b_g - a_g))
    have hu_pos : 0 < u := div_pos (mul_pos hp₂ (by linarith only [hlt])) (mul_pos hg₂ (by linarith only [hab_g]))
    have hdu := hdisc_s u (le_of_lt hu_pos)
    have hp0_eq : p₀ = p₂ * a_p * a_g := by
      have := hp_fac 0; rw [← heq] at this; linarith
    have hp1_eq : p₁ = -p₂ * (a_p + a_g) := by
      have h1 := hp_fac 1; rw [← heq] at h1; linarith
    have hg0_eq : g₀ = g₂ * a_g * b_g := by
      have := hg_fac 0; linarith
    have hg1_eq : g₁ = -g₂ * (a_g + b_g) := by
      have h1 := hg_fac 1; linarith
    have hbal : u * (g₂ * (b_g - a_g)) = p₂ * (a_g - a_p) :=
      div_mul_cancel₀ _ (ne_of_gt (mul_pos hg₂ (by linarith only [hab_g])))
    have hdisc0 : (p₁ + u * g₁) ^ 2 - 4 * (p₀ + u * g₀) * (p₂ + u * g₂) = 0 := by
      rw [hp0_eq, hp1_eq, hg0_eq, hg1_eq]
      linear_combination (p₂ * (a_p - a_g) + u * g₂ * (b_g - a_g)) * (by linarith only [hbal] :
        p₂ * (a_p - a_g) + u * g₂ * (b_g - a_g) = 0)
    linarith only [hdu, hdisc0]
  -- Step 4: Since `a_g ≤ a_p ≤ b_g`, we have `g(a_p) ≤ 0`, hence `(p + s g)(a_p) ≤ 0`, hence `aF s ≤ a_p`!
  have hgap_le : g₀ + g₁ * a_p + g₂ * a_p ^ 2 ≤ 0 := by
    rw [hg_fac]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (le_of_lt hg₂) (by linarith only [hag_le_ap])) (by linarith only [hap_le_bg])
  have hps_le : (p₀ + s * g₀) + (p₁ + s * g₁) * a_p + (p₂ + s * g₂) * a_p ^ 2 ≤ 0 := by
    have hp_ap : p₀ + p₁ * a_p + p₂ * a_p ^ 2 = 0 := by rw [hp_fac]; ring
    have hsplit : (p₀ + s * g₀) + (p₁ + s * g₁) * a_p + (p₂ + s * g₂) * a_p ^ 2 =
        (p₀ + p₁ * a_p + p₂ * a_p ^ 2) + s * (g₀ + g₁ * a_p + g₂ * a_p ^ 2) := by ring
    rw [hsplit, hp_ap, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos hs hgap_le
  have hds := hdisc_s s hs
  have hsq_s := Real.sq_sqrt (le_of_lt hds)
  have hden : 0 < p₂ + s * g₂ := by nlinarith only [hp₂, hg₂, hs]
  change aF s ≤ a_p
  dsimp only [aF]
  rw [div_le_iff₀ (by linarith only [hden] : 0 < 2 * (p₂ + s * g₂))]
  have hsq2 : (2 * (p₂ + s * g₂) * a_p + (p₁ + s * g₁)) ^ 2 ≤
      Real.sqrt ((p₁ + s * g₁) ^ 2 - 4 * (p₀ + s * g₀) * (p₂ + s * g₂)) ^ 2 := by
    rw [hsq_s]
    have hid : (2 * (p₂ + s * g₂) * a_p + (p₁ + s * g₁)) ^ 2 -
        ((p₁ + s * g₁) ^ 2 - 4 * (p₀ + s * g₀) * (p₂ + s * g₂)) =
        4 * (p₂ + s * g₂) * ((p₀ + s * g₀) + (p₁ + s * g₁) * a_p + (p₂ + s * g₂) * a_p ^ 2) := by ring
    nlinarith only [hid, hden, hps_le]
  nlinarith only [hsq2, Real.sqrt_nonneg ((p₁ + s * g₁) ^ 2 - 4 * (p₀ + s * g₀) * (p₂ + s * g₂))]

/-- Orthogonal rotation of `(x, y)` in `ℝ^(m+1)` preserving `rank2 x y` and linear independence,
such that `y' (Fin.last m) = 0`. -/
lemma rotate_rank2_last {m : ℕ} (x y : Fin (m + 1) → ℝ)
    (hli : ∀ s₁ s₂ : ℝ, s₁ • x + s₂ • y = 0 → s₁ = 0 ∧ s₂ = 0) :
    ∃ x' y' : Fin (m + 1) → ℝ,
      rank2 x' y' = rank2 x y ∧
      y' (Fin.last m) = 0 ∧
      (∀ s₁ s₂ : ℝ, s₁ • x' + s₂ • y' = 0 → s₁ = 0 ∧ s₂ = 0) := by
  by_cases hy : y (Fin.last m) = 0
  · exact ⟨x, y, rfl, hy, hli⟩
  · set r := Real.sqrt (x (Fin.last m) ^ 2 + y (Fin.last m) ^ 2)
    have hr2_pos : 0 < x (Fin.last m) ^ 2 + y (Fin.last m) ^ 2 := by
      nlinarith [sq_nonneg (x (Fin.last m)), sq_pos_of_ne_zero hy]
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
    have hr_sq : r ^ 2 = x (Fin.last m) ^ 2 + y (Fin.last m) ^ 2 := Real.sq_sqrt (le_of_lt hr2_pos)
    set c := x (Fin.last m) / r
    set s := y (Fin.last m) / r
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      dsimp only [c, s]; field_simp [ne_of_gt hr_pos]; linarith
    refine ⟨c • x + s • y, (-s) • x + c • y, ?_, ?_, ?_⟩
    · ext i j
      simp only [rank2, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (x i * x j + y i * y j) * hcs
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c, s]; ring
    · intro s₁ s₂ h0
      have hcomb : (s₁ * c - s₂ * s) • x + (s₁ * s + s₂ * c) • y = 0 := by
        ext i; have hi := congr_fun h0 i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        linarith
      obtain ⟨h1, h2⟩ := hli _ _ hcomb
      exact ⟨by linear_combination c * h1 + s * h2 - s₁ * hcs,
             by linear_combination -s * h1 + c * h2 - s₂ * hcs⟩

/-- Congruence invariance of `F2` and `a2Root` under any invertible `C`. -/
lemma F2_congr {d : ℕ} (C B E₁ E₂ : Matrix (Fin d) (Fin d) ℝ) (c₁ c₂ : ℝ)
    (x y : Fin d → ℝ) (t : ℝ) :
    F2 (Cᵀ * B * C) (Cᵀ * E₁ * C) (Cᵀ * E₂ * C) c₁ c₂ (Cᵀ.mulVec x) (Cᵀ.mulVec y) t =
      C.det ^ 2 * F2 B E₁ E₂ c₁ c₂ x y t := by
  have hdet_c : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      (Cᵀ * M * C + t • rank2 (Cᵀ.mulVec x) (Cᵀ.mulVec y)).det =
        C.det ^ 2 * (M + t • rank2 x y).det := fun M => by
    have hsplit : Cᵀ * M * C + t • rank2 (Cᵀ.mulVec x) (Cᵀ.mulVec y) =
        Cᵀ * (M + t • rank2 x y) * C := by
      simp only [rank2, smul_add, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, congr_vecMulVec]
    rw [hsplit, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hadd : ∀ M₁ M₂ : Matrix (Fin d) (Fin d) ℝ, Cᵀ * M₁ * C + Cᵀ * M₂ * C = Cᵀ * (M₁ + M₂) * C :=
    fun M₁ M₂ => by rw [Matrix.mul_add, Matrix.add_mul]
  dsimp only [F2, F1]
  rw [hadd, hadd, hadd, hdet_c, hdet_c, hdet_c, hdet_c]
  ring

lemma a2Root_congr {d : ℕ} {C B E₁ E₂ : Matrix (Fin d) (Fin d) ℝ} (hC : C.det ≠ 0)
    (c₁ c₂ : ℝ) (x y : Fin d → ℝ) :
    a2Root (Cᵀ * B * C) (Cᵀ * E₁ * C) (Cᵀ * E₂ * C) c₁ c₂ (Cᵀ.mulVec x) (Cᵀ.mulVec y) =
      a2Root B E₁ E₂ c₁ c₂ x y := by
  have hC2 : 0 < C.det ^ 2 := sq_pos_of_ne_zero hC
  dsimp only [a2Root, F2_coeffs]
  simp only [F2_congr]
  have h1 : (C.det ^ 2 * F2 B E₁ E₂ c₁ c₂ x y 1 - C.det ^ 2 * F2 B E₁ E₂ c₁ c₂ x y (-1)) / 2 =
      C.det ^ 2 * ((F2 B E₁ E₂ c₁ c₂ x y 1 - F2 B E₁ E₂ c₁ c₂ x y (-1)) / 2) := by ring
  have h2 : (C.det ^ 2 * F2 B E₁ E₂ c₁ c₂ x y 1 + C.det ^ 2 * F2 B E₁ E₂ c₁ c₂ x y (-1)) / 2 -
      C.det ^ 2 * F2 B E₁ E₂ c₁ c₂ x y 0 =
      C.det ^ 2 * ((F2 B E₁ E₂ c₁ c₂ x y 1 + F2 B E₁ E₂ c₁ c₂ x y (-1)) / 2 -
        F2 B E₁ E₂ c₁ c₂ x y 0) := by ring
  rw [h1, h2]
  set p0 := F2 B E₁ E₂ c₁ c₂ x y 0
  set p1 := (F2 B E₁ E₂ c₁ c₂ x y 1 - F2 B E₁ E₂ c₁ c₂ x y (-1)) / 2
  set p2 := (F2 B E₁ E₂ c₁ c₂ x y 1 + F2 B E₁ E₂ c₁ c₂ x y (-1)) / 2 - p0
  have hrad : (C.det ^ 2 * p1) ^ 2 - 4 * (C.det ^ 2 * p0) * (C.det ^ 2 * p2) =
      (C.det ^ 2) ^ 2 * (p1 ^ 2 - 4 * p0 * p2) := by ring
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hC2)]
  field_simp [ne_of_gt hC2]

set_option maxHeartbeats 800000 in
/-- **All-dimension (`d = m + 1 ≥ 3`) rank-1 monotonicity of `a₂`**:
`a2Root (B + w wᵀ) E₁ E₂ c₁ c₂ x y ≤ a2Root B E₁ E₂ c₁ c₂ x y`! -/
theorem a2Root_mono_rank1_all_dim {m m₁ m₂ : ℕ} (hm : 2 ≤ m)
    {B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hB : IsSymPD B)
    (u : Fin m₁ → Fin (m + 1) → ℝ)
    (hE₁ : IsSymPD (∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)))
    (v : Fin m₂ → Fin (m + 1) → ℝ)
    (hE₂ : IsSymPD (∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j)))
    {c₁ c₂ : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1) (hc₂0 : 0 < c₂) (hc₂1 : c₂ < 1)
    {x y : Fin (m + 1) → ℝ} (hli : ∀ s₁ s₂ : ℝ, s₁ • x + s₂ • y = 0 → s₁ = 0 ∧ s₂ = 0)
    (w : Fin (m + 1) → ℝ) :
    let E₁ := ∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)
    let E₂ := ∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j)
    a2Root (B + Matrix.vecMulVec w w) E₁ E₂ c₁ c₂ x y ≤ a2Root B E₁ E₂ c₁ c₂ x y := by
  intro E₁ E₂
  by_cases hw : w = 0
  · simp [hw]
  · -- Basis-free congruence isolating `w` into `eLast m` and block-diagonalizing `B`!
    have hvw_pos : 0 < w ⬝ᵥ B⁻¹.mulVec w := (isSymPD_inv_pd hB).2 w hw
    obtain ⟨C, hCdet, hCw, hCker, hClast⟩ := congr_rank1_ker w (B⁻¹.mulVec w) (ne_of_gt hvw_pos)
    set B' := Cᵀ * B * C
    set E₁' := Cᵀ * E₁ * C
    set E₂' := Cᵀ * E₂ * C
    set x' := Cᵀ.mulVec x
    set y' := Cᵀ.mulVec y
    set α := w ⬝ᵥ B⁻¹.mulVec w
    have hCMC_pd : ∀ M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, IsSymPD M → IsSymPD (Cᵀ * M * C) :=
      fun M hM => by
        refine ⟨by rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hM.1, Matrix.mul_assoc],
          fun z hz => ?_⟩
        have hCz : C.mulVec z ≠ 0 := fun h0 => hz (by
          have h1 : C⁻¹.mulVec (C.mulVec z) = 0 := by rw [h0, Matrix.mulVec_zero]
          rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hCdet),
            Matrix.one_mulVec] at h1)
        have hq : z ⬝ᵥ (Cᵀ * M * C).mulVec z = (C.mulVec z) ⬝ᵥ M.mulVec (C.mulVec z) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        rw [hq]; exact hM.2 _ hCz
    have hB' : IsSymPD B' := hCMC_pd B hB
    have hE₁' : IsSymPD E₁' := hCMC_pd E₁ hE₁
    have hE₂' : IsSymPD E₂' := hCMC_pd E₂ hE₂
    have hB'_col : lastCol B' = 0 := by
      ext i
      simp only [lastCol, B', Matrix.mul_apply, Matrix.transpose_apply, Pi.zero_apply]
      set q := B⁻¹.mulVec w
      have hcol_last : (fun r => C r (Fin.last m)) = q := hClast
      have hBv : B.mulVec q = w := by
        dsimp only [q]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hB)),
          Matrix.one_mulVec]
      calc ∑ x_1, (∑ x_2, C x_2 i.castSucc * B x_2 x_1) * C x_1 (Fin.last m)
          = ∑ x_2, C x_2 i.castSucc * (∑ x_1, B x_2 x_1 * q x_1) := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x_2 _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x_1 _ => ?_
              have hcl : C x_1 (Fin.last m) = q x_1 := congr_fun hcol_last x_1
              rw [hcl]; ring
        _ = ∑ x_2, C x_2 i.castSucc * w x_2 := by
              refine Finset.sum_congr rfl fun x_2 _ => ?_
              have h2 := congr_fun hBv x_2
              simp only [Matrix.mulVec, dotProduct] at h2; rw [h2]
        _ = w ⬝ᵥ (fun r => C r i.castSucc) := by
              simp only [dotProduct]; exact Finset.sum_congr rfl fun r _ => mul_comm _ _
        _ = 0 := hCker i
    have hE₁'_sum : E₁' = ∑ i : Fin m₁, Matrix.vecMulVec (Cᵀ.mulVec (u i)) (Cᵀ.mulVec (u i)) := by
      dsimp only [E₁', E₁]; rw [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun i _ => congr_vecMulVec C (u i)
    have hE₂'_sum : E₂' = ∑ j : Fin m₂, Matrix.vecMulVec (Cᵀ.mulVec (v j)) (Cᵀ.mulVec (v j)) := by
      dsimp only [E₂', E₂]; rw [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun j _ => congr_vecMulVec C (v j)
    have htop_E₁' : topLeft E₁' = ∑ i : Fin m₁, Matrix.vecMulVec (topVec (Cᵀ.mulVec (u i))) (topVec (Cᵀ.mulVec (u i))) := by
      rw [hE₁'_sum]; ext i j; simp [topLeft, topVec, Matrix.vecMulVec_apply]
    have htop_E₂' : topLeft E₂' = ∑ j : Fin m₂, Matrix.vecMulVec (topVec (Cᵀ.mulVec (v j))) (topVec (Cᵀ.mulVec (v j))) := by
      rw [hE₂'_sum]; ext i j; simp [topLeft, topVec, Matrix.vecMulVec_apply]
    have hBw_congr : Cᵀ * (B + Matrix.vecMulVec w w) * C =
        B' + α ^ 2 • Matrix.vecMulVec (eLast m) (eLast m) := by
      rw [Matrix.mul_add, Matrix.add_mul, congr_vecMulVec, hCw]
      ext i j; simp [B', α, Matrix.vecMulVec_apply]; ring
    rw [← a2Root_congr hCdet c₁ c₂ x y (B := B + Matrix.vecMulVec w w),
        ← a2Root_congr hCdet c₁ c₂ x y (B := B), hBw_congr]
    have hli' : ∀ s₁ s₂ : ℝ, s₁ • x' + s₂ • y' = 0 → s₁ = 0 ∧ s₂ = 0 := by
      intro s₁ s₂ h0
      have hCT_det : Cᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hCdet
      have hcomb : Cᵀ.mulVec (s₁ • x + s₂ • y) = 0 := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; exact h0
      have hxy0 : s₁ • x + s₂ • y = 0 := by
        have h1 : Cᵀ⁻¹.mulVec (Cᵀ.mulVec (s₁ • x + s₂ • y)) = 0 := by rw [hcomb, Matrix.mulVec_zero]
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hCT_det),
          Matrix.one_mulVec] at h1
      exact hli s₁ s₂ hxy0
    -- Rotate `(x', y')` so `yr (Fin.last m) = 0`:
    obtain ⟨xr, yr, hrank_eq, hyr_last, hli_r⟩ := rotate_rank2_last x' y' hli'
    have hF2_rot : ∀ (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (t : ℝ),
        F2 M E₁' E₂' c₁ c₂ xr yr t = F2 M E₁' E₂' c₁ c₂ x' y' t := fun M t => by
      dsimp only [F2, F1]; rw [hrank_eq]
    have ha2_rot : ∀ M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
        a2Root M E₁' E₂' c₁ c₂ xr yr = a2Root M E₁' E₂' c₁ c₂ x' y' := fun M => by
      dsimp only [a2Root, F2_coeffs]; simp only [hF2_rot]
    rw [← ha2_rot (B' + α ^ 2 • Matrix.vecMulVec (eLast m) (eLast m)), ← ha2_rot B']
    -- Generic case helper: works whenever `topVec x0, topVec yr` are linearly independent!
    have hgeneric : ∀ x0 : Fin (m + 1) → ℝ,
        (∀ s₁ s₂ : ℝ, s₁ • x0 + s₂ • yr = 0 → s₁ = 0 ∧ s₂ = 0) →
        (∀ s₁ s₂ : ℝ, s₁ • topVec x0 + s₂ • topVec yr = 0 → s₁ = 0 ∧ s₂ = 0) →
        a2Root (B' + α ^ 2 • Matrix.vecMulVec (eLast m) (eLast m)) E₁' E₂' c₁ c₂ x0 yr ≤
          a2Root B' E₁' E₂' c₁ c₂ x0 yr := by
      intro x0 hli0 hli_top
      have hF2_split : ∀ (s t : ℝ),
          F2 (B' + s • Matrix.vecMulVec (eLast m) (eLast m)) E₁' E₂' c₁ c₂ x0 yr t =
            F2 B' E₁' E₂' c₁ c₂ x0 yr t +
            s * F2 (topLeft B') (topLeft E₁') (topLeft E₂') c₁ c₂ (topVec x0) (topVec yr) t := by
        intro s t
        have htop_r : topLeft (rank2 x0 yr) = rank2 (topVec x0) (topVec yr) := by
          ext i j; simp [topLeft, rank2, topVec, Matrix.vecMulVec_apply]
        have hstep : ∀ M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
            (M + s • Matrix.vecMulVec (eLast m) (eLast m) + t • rank2 x0 yr).det =
              (M + t • rank2 x0 yr).det + s * (topLeft M + t • rank2 (topVec x0) (topVec yr)).det := fun M => by
          rw [show M + s • Matrix.vecMulVec (eLast m) (eLast m) + t • rank2 x0 yr =
                (M + t • rank2 x0 yr) + s • Matrix.vecMulVec (eLast m) (eLast m) by abel,
              det_add_eLast]
          have htm : topLeft (M + t • rank2 x0 yr) = topLeft M + t • rank2 (topVec x0) (topVec yr) := by
            ext i j; simp [topLeft, rank2, topVec, Matrix.vecMulVec_apply]
          rw [htm]
        dsimp only [F2, F1]
        have h1 : B' + s • Matrix.vecMulVec (eLast m) (eLast m) + E₂' + E₁' + t • rank2 x0 yr =
            (B' + E₂' + E₁') + s • Matrix.vecMulVec (eLast m) (eLast m) + t • rank2 x0 yr := by abel
        have h2 : B' + s • Matrix.vecMulVec (eLast m) (eLast m) + E₂' + t • rank2 x0 yr =
            (B' + E₂') + s • Matrix.vecMulVec (eLast m) (eLast m) + t • rank2 x0 yr := by abel
        have h3 : B' + s • Matrix.vecMulVec (eLast m) (eLast m) + E₁' + t • rank2 x0 yr =
            (B' + E₁') + s • Matrix.vecMulVec (eLast m) (eLast m) + t • rank2 x0 yr := by abel
        rw [h1, h2, h3, hstep, hstep, hstep, hstep]
        have ht12 : topLeft (B' + E₂' + E₁') = topLeft B' + topLeft E₂' + topLeft E₁' := by
          ext i j; simp [topLeft]
        have ht2 : topLeft (B' + E₂') = topLeft B' + topLeft E₂' := by ext i j; simp [topLeft]
        have ht1 : topLeft (B' + E₁') = topLeft B' + topLeft E₁' := by ext i j; simp [topLeft]
        rw [ht12, ht2, ht1]; ring
      -- Coefficients of `p = F2 B'` and `g = F2 (topLeft B')`:
      set p := F2_coeffs B' E₁' E₂' c₁ c₂ x0 yr
      set g := F2_coeffs (topLeft B') (topLeft E₁') (topLeft E₂') c₁ c₂ (topVec x0) (topVec yr)
      have hcoeffs_s : ∀ s : ℝ,
          F2_coeffs (B' + s • Matrix.vecMulVec (eLast m) (eLast m)) E₁' E₂' c₁ c₂ x0 yr =
            (p.1 + s * g.1, p.2.1 + s * g.2.1, p.2.2 + s * g.2.2) := fun s => by
        dsimp only [F2_coeffs, p, g]; simp only [hF2_split]; ext <;> ring
      have hp2 : 0 < p.2.2 := by
        have h := F2_lead_pos_all_dim hB' (fun i => Cᵀ.mulVec (u i)) (fun j => Cᵀ.mulVec (v j))
          hc₁0 hc₁1 hc₂0 hc₂1 hli0
        dsimp only at h; rwa [← hE₁'_sum, ← hE₂'_sum] at h
      have hg2 : 0 < g.2.2 := by
        have h := F2_lead_pos_all_dim (topLeft_isSymPD hB')
          (fun i => topVec (Cᵀ.mulVec (u i))) (fun j => topVec (Cᵀ.mulVec (v j)))
          hc₁0 hc₁1 hc₂0 hc₂1 hli_top
        dsimp only at h; rwa [← htop_E₁', ← htop_E₂'] at h
      have hdisc_g : 0 < g.2.1 ^ 2 - 4 * g.1 * g.2.2 := by
        have hpr := (a2Root_props_all_dim (topLeft_isSymPD hB')
          (fun i => topVec (Cᵀ.mulVec (u i))) (htop_E₁' ▸ topLeft_isSymPD hE₁')
          (fun j => topVec (Cᵀ.mulVec (v j))) (htop_E₂' ▸ topLeft_isSymPD hE₂')
          hc₁0 hc₁1 hc₂0 hc₂1 hli_top).2.2.2.2
        rwa [← htop_E₁', ← htop_E₂'] at hpr
      have hdisc_s : ∀ s : ℝ, 0 ≤ s →
          0 < (p.2.1 + s * g.2.1) ^ 2 - 4 * (p.1 + s * g.1) * (p.2.2 + s * g.2.2) := by
        intro s hs
        set Bs := B' + s • Matrix.vecMulVec (eLast m) (eLast m)
        have hBs : IsSymPD Bs := isSymPD_add_isSymPSD hB'
          ⟨by rw [Matrix.transpose_smul, vecMulVec_symm], fun z => by
            rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_mulVec,
                dotProduct_comm (eLast m) z]
            exact mul_nonneg hs (mul_self_nonneg _)⟩
        have hpr := (a2Root_props_all_dim hBs
          (fun i => Cᵀ.mulVec (u i)) (hE₁'_sum ▸ hE₁')
          (fun j => Cᵀ.mulVec (v j)) (hE₂'_sum ▸ hE₂')
          hc₁0 hc₁1 hc₂0 hc₂1 hli0).2.2.2.2
        rw [← hE₁'_sum, ← hE₂'_sum, hcoeffs_s s] at hpr
        exact hpr
      have hpa : 0 ≤ p.1 + p.2.1 * ((-g.2.1 - Real.sqrt (g.2.1 ^ 2 - 4 * g.1 * g.2.2)) / (2 * g.2.2)) +
          p.2.2 * ((-g.2.1 - Real.sqrt (g.2.1 ^ 2 - 4 * g.1 * g.2.2)) / (2 * g.2.2)) ^ 2 := by
        have hE1p : IsSymPSD E₁' := ⟨hE₁'.1, fun z => by by_cases hz : z = 0; simp [hz]; exact le_of_lt (hE₁'.2 z hz)⟩
        have hE2p : IsSymPSD E₂' := ⟨hE₂'.1, fun z => by by_cases hz : z = 0; simp [hz]; exact le_of_lt (hE₂'.2 z hz)⟩
        have hq := F2_eq_quad hB' hE1p hE2p c₁ c₂ x0 yr
          (a2Root (topLeft B') (topLeft E₁') (topLeft E₂') c₁ c₂ (topVec x0) (topVec yr))
        change 0 ≤ (F2_coeffs B' E₁' E₂' c₁ c₂ x0 yr).1 +
          (F2_coeffs B' E₁' E₂' c₁ c₂ x0 yr).2.1 *
            a2Root (topLeft B') (topLeft E₁') (topLeft E₂') c₁ c₂ (topVec x0) (topVec yr) +
          (F2_coeffs B' E₁' E₂' c₁ c₂ x0 yr).2.2 *
            a2Root (topLeft B') (topLeft E₁') (topLeft E₂') c₁ c₂ (topVec x0) (topVec yr) ^ 2
        rw [← hq]
        exact F2_at_aG_nonneg_all_dim hB' hE₁' hE₂' hB'_col
          (fun i => topVec (Cᵀ.mulVec (u i))) htop_E₁'
          (fun j => topVec (Cᵀ.mulVec (v j))) htop_E₂'
          hc₁0 hc₁1 hc₂0 hc₂1 hyr_last hli_top
      have hmono := quad_pencil_smallRoot_mono hp2 hg2 hdisc_g hdisc_s hpa (sq_nonneg α)
      dsimp only [a2Root]
      rw [hcoeffs_s (α ^ 2)]
      exact hmono
    -- Now split on whether `topVec xr, topVec yr` are linearly independent!
    by_cases hli_top : ∀ s₁ s₂ : ℝ, s₁ • topVec xr + s₂ • topVec yr = 0 → s₁ = 0 ∧ s₂ = 0
    · exact hgeneric xr hli_r hli_top
    · -- Degenerate case: perturb `xr` by `ε • z` where `z (Fin.last m) = 0` and `topVec z` is
      -- linearly independent from `topVec yr` (exists since `m ≥ 2`!), then take `ε → 0⁺`!
      have hyr_top_ne : topVec yr ≠ 0 := by
        intro h0
        have hy0 : yr = 0 := by
          ext i; refine Fin.lastCases hyr_last (fun i' => ?_) i
          exact congr_fun h0 i'
        have := (hli_r 0 1 (by simp [hy0])).2; norm_num at this
      -- Since `topVec yr ≠ 0`, pick an index `i₀ : Fin m` with `topVec yr i₀ ≠ 0`, and another index `i₁ ≠ i₀` (since `m ≥ 2`),
      -- and set `z_top := Pi.single i₁ 1`! Then `z_top` and `topVec yr` are linearly independent!
      have hex_i0 : ∃ i₀ : Fin m, topVec yr i₀ ≠ 0 := by
        by_contra hall; push Not at hall
        exact hyr_top_ne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex_i0
      have hex_i1 : ∃ i₁ : Fin m, i₁ ≠ i₀ := by
        by_cases h0 : (⟨0, by omega⟩ : Fin m) = i₀
        · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
          have h0' : (0 : ℕ) = i₀.val := congr_arg Fin.val h0
          have h1' : (1 : ℕ) = i₀.val := congr_arg Fin.val h
          omega
        · exact ⟨⟨0, by omega⟩, h0⟩
      obtain ⟨i₁, hi₁⟩ := hex_i1
      let z_top : Fin m → ℝ := Pi.single i₁ 1
      let z : Fin (m + 1) → ℝ := Fin.snoc z_top 0
      have hli_zy : ∀ s₁ s₂ : ℝ, s₁ • z_top + s₂ • topVec yr = 0 → s₁ = 0 ∧ s₂ = 0 := by
        intro s₁ s₂ h0
        have hi0 := congr_fun h0 i₀
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, z_top,
          Pi.single_eq_of_ne hi₁.symm, mul_zero, zero_add] at hi0
        have hs₂ : s₂ = 0 := (mul_eq_zero.mp hi0).resolve_right hi₀
        have hi1 := congr_fun h0 i₁
        simp only [hs₂, zero_smul, add_zero, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, z_top,
          Pi.single_eq_same, mul_one] at hi1
        exact ⟨hi1, hs₂⟩
      -- Since `topVec xr, topVec yr` are linearly dependent and `topVec yr ≠ 0`, `topVec xr = c₀ • topVec yr`:
      have hxr_dep : ∃ c₀ : ℝ, topVec xr = c₀ • topVec yr := by
        push Not at hli_top
        obtain ⟨s₁, s₂, hcomb, hne⟩ := hli_top
        by_cases hs₁ : s₁ = 0
        · exfalso
          have hs₂ : s₂ ≠ 0 := hne hs₁
          rw [hs₁, zero_smul, zero_add] at hcomb
          exact hyr_top_ne (by
            ext i; have hi := congr_fun hcomb i
            simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
            exact (mul_eq_zero.mp hi).resolve_left hs₂)
        · refine ⟨-(s₂ / s₁), ?_⟩
          ext i; have hi := congr_fun hcomb i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
          have hdiv : -(s₂ / s₁) * topVec yr i = -(s₂ * topVec yr i) / s₁ := by ring
          rw [hdiv, eq_div_iff hs₁]; linarith
      obtain ⟨c₀, hc₀⟩ := hxr_dep
      have hxr_last_ne : xr (Fin.last m) ≠ 0 := by
        intro h0
        have hcomb : (1 : ℝ) • xr + (-c₀) • yr = 0 := by
          ext i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simp [h0, hyr_last]
          · have hi := congr_fun hc₀ i'
            simp only [topVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
            linarith
        have := (hli_r 1 (-c₀) hcomb).1; norm_num at this
      -- For every `ε > 0`, `x_ε := xr + ε • z` satisfies both `hli0` and `hli_top`!
      let xe (ε : ℝ) : Fin (m + 1) → ℝ := xr + ε • z
      have hle_eps : ∀ ε : ℝ, 0 < ε →
          a2Root (B' + α ^ 2 • Matrix.vecMulVec (eLast m) (eLast m)) E₁' E₂' c₁ c₂ (xe ε) yr ≤
            a2Root B' E₁' E₂' c₁ c₂ (xe ε) yr := by
        intro ε hε
        have hli_eps : ∀ s₁ s₂ : ℝ, s₁ • xe ε + s₂ • yr = 0 → s₁ = 0 ∧ s₂ = 0 := by
          intro s₁ s₂ h0
          have hlast := congr_fun h0 (Fin.last m)
          simp only [xe, z, Fin.snoc_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            hyr_last, mul_zero, add_zero] at hlast
          have hs₁ : s₁ = 0 := (mul_eq_zero.mp hlast).resolve_right hxr_last_ne
          rw [hs₁, zero_smul, zero_add] at h0
          have hs₂ : s₂ = 0 := (hli_r 0 s₂ (by simpa using h0)).2
          exact ⟨hs₁, hs₂⟩
        have hli_top_eps : ∀ s₁ s₂ : ℝ, s₁ • topVec (xe ε) + s₂ • topVec yr = 0 → s₁ = 0 ∧ s₂ = 0 := by
          intro s₁ s₂ h0
          have hcomb : (s₁ * ε) • z_top + (s₁ * c₀ + s₂) • topVec yr = 0 := by
            ext i; have hi := congr_fun h0 i
            have hci := congr_fun hc₀ i
            simp only [xe, z, topVec, Fin.snoc_castSucc, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Pi.zero_apply] at hi hci ⊢
            linear_combination hi - s₁ * hci
          obtain ⟨h1, h2⟩ := hli_zy _ _ hcomb
          have hs₁ : s₁ = 0 := (mul_eq_zero.mp h1).resolve_right (ne_of_gt hε)
          rw [hs₁, zero_mul, zero_add] at h2
          exact ⟨hs₁, h2⟩
        exact hgeneric (xe ε) hli_eps hli_top_eps
      -- Continuity of `ε ↦ a2Root M E₁' E₂' c₁ c₂ (xe ε) yr` at `ε = 0` for any PD `M`!
      have hcont_a2 : ∀ (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ), IsSymPD M →
          ContinuousAt (fun ε => a2Root M E₁' E₂' c₁ c₂ (xe ε) yr) 0 := by
        intro M hM
        have hcont_det : ∀ (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (t : ℝ),
            Continuous (fun ε => (A + t • rank2 (xe ε) yr).det) := fun A t => by
          have hentry : ∀ i j : Fin (m + 1), Continuous (fun ε => (A + t • rank2 (xe ε) yr) i j) := by
            intro i j
            simp only [Matrix.add_apply, Matrix.smul_apply, rank2, Matrix.vecMulVec_apply, xe,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            fun_prop
          exact Continuous.matrix_det (continuous_matrix fun i j => hentry i j)
        have hcont_F2 : ∀ t : ℝ, Continuous (fun ε => F2 M E₁' E₂' c₁ c₂ (xe ε) yr t) := fun t => by
          dsimp only [F2, F1]
          exact ((hcont_det (M + E₂' + E₁') t).sub (continuous_const.mul (hcont_det (M + E₂') t))).sub
            (continuous_const.mul ((hcont_det (M + E₁') t).sub (continuous_const.mul (hcont_det M t))))
        have hden0 : 0 < (F2_coeffs M E₁' E₂' c₁ c₂ (xe 0) yr).2.2 := by
          have hxe0 : xe 0 = xr := by ext i; simp [xe]
          rw [hxe0]
          have h := F2_lead_pos_all_dim hM (fun i => Cᵀ.mulVec (u i)) (fun j => Cᵀ.mulVec (v j))
            hc₁0 hc₁1 hc₂0 hc₂1 hli_r
          dsimp only at h; rwa [← hE₁'_sum, ← hE₂'_sum] at h
        dsimp only [a2Root, F2_coeffs]
        refine ContinuousAt.div ?_ ?_ (ne_of_gt (mul_pos two_pos hden0))
        · exact ((Continuous.neg (((hcont_F2 1).sub (hcont_F2 (-1))).div_const 2)).sub
            (Real.continuous_sqrt.comp ((((hcont_F2 1).sub (hcont_F2 (-1))).div_const 2).pow 2 |>.sub
              ((continuous_const.mul (hcont_F2 0)).mul
                ((((hcont_F2 1).add (hcont_F2 (-1))).div_const 2).sub (hcont_F2 0)))))).continuousAt
        · exact (continuous_const.mul
            ((((hcont_F2 1).add (hcont_F2 (-1))).div_const 2).sub (hcont_F2 0))).continuousAt
      have hB'w_pd : IsSymPD (B' + α ^ 2 • Matrix.vecMulVec (eLast m) (eLast m)) :=
        isSymPD_add_isSymPSD hB' ⟨by rw [Matrix.transpose_smul, vecMulVec_symm], fun v => by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_mulVec,
              dotProduct_comm (eLast m) v]
          exact mul_nonneg (sq_nonneg _) (mul_self_nonneg _)⟩
      have hL := (hcont_a2 _ hB'w_pd).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      have hR := (hcont_a2 _ hB').tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
          a2Root (B' + α ^ 2 • Matrix.vecMulVec (eLast m) (eLast m)) E₁' E₂' c₁ c₂ (xe ε) yr ≤
            a2Root B' E₁' E₂' c₁ c₂ (xe ε) yr := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact hle_eps ε hε
      have : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioi]; exact show (0 : ℝ) ≤ 0 from le_rfl
      have hlim := le_of_tendsto_of_tendsto hL hR hev
      have hxe0 : xe 0 = xr := by ext i; simp [xe]
      rwa [hxe0] at hlim

/-- **Multi-rank monotonicity of `a₂` in all dimensions `d = m + 1 ≥ 3`**:
`a2Root (B + ∑ w_k w_kᵀ) E₁ E₂ c₁ c₂ x y ≤ a2Root B E₁ E₂ c₁ c₂ x y`. -/
theorem a2Root_mono_sum_rank1_all_dim {m m₁ m₂ m₃ : ℕ} (hm : 2 ≤ m)
    {B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hB : IsSymPD B)
    (u : Fin m₁ → Fin (m + 1) → ℝ)
    (hE₁ : IsSymPD (∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)))
    (v : Fin m₂ → Fin (m + 1) → ℝ)
    (hE₂ : IsSymPD (∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j)))
    (w : Fin m₃ → Fin (m + 1) → ℝ)
    {c₁ c₂ : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1) (hc₂0 : 0 < c₂) (hc₂1 : c₂ < 1)
    {x y : Fin (m + 1) → ℝ} (hli : ∀ s₁ s₂ : ℝ, s₁ • x + s₂ • y = 0 → s₁ = 0 ∧ s₂ = 0) :
    let E₁ := ∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)
    let E₂ := ∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j)
    let E₃ := ∑ k : Fin m₃, Matrix.vecMulVec (w k) (w k)
    a2Root (B + E₃) E₁ E₂ c₁ c₂ x y ≤ a2Root B E₁ E₂ c₁ c₂ x y := by
  intro E₁ E₂ E₃
  suffices h : ∀ k : ℕ, k ≤ m₃ →
      a2Root (B + ∑ j : Fin m₃, if (j : ℕ) < k then Matrix.vecMulVec (w j) (w j) else 0) E₁ E₂ c₁ c₂ x y ≤
        a2Root B E₁ E₂ c₁ c₂ x y by
    simpa only [sum_lt_full] using h m₃ le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < m₃ := Nat.lt_of_succ_le hk
    let Bk := B + ∑ j : Fin m₃, if (j : ℕ) < k then Matrix.vecMulVec (w j) (w j) else 0
    have hBk : IsSymPD Bk := isSymPD_add_isSymPSD hB (isSymPSD_sum Finset.univ _ fun j _ => by
      split_ifs
      · exact isSymPSD_vecMulVec_self (w j)
      · exact ⟨Matrix.transpose_zero, fun _ => by simp⟩)
    rw [sum_lt_succ (fun j => Matrix.vecMulVec (w j) (w j)) hk_lt, ← add_assoc]
    exact le_trans (a2Root_mono_rank1_all_dim hm hBk u hE₁ v hE₂ hc₁0 hc₁1 hc₂0 hc₂1 hli (w ⟨k, hk_lt⟩))
      (ih (Nat.le_of_lt hk_lt))

set_option maxHeartbeats 400000 in
/-- **Univariate ULC / Real-Rootedness of `F₃` in all dimensions `d = m + 1 ≥ 3`**:
`4 * p₀₀ * p₁₁ ≤ trW³²` for three blocks `E₁, E₂, E₃`! -/
theorem F3_disc_nonneg_all_dim {m m₁ m₂ m₃ : ℕ} (hm : 2 ≤ m)
    {B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hB : IsSymPD B)
    (u : Fin m₁ → Fin (m + 1) → ℝ)
    (hE₁ : IsSymPD (∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)))
    (v : Fin m₂ → Fin (m + 1) → ℝ)
    (hE₂ : IsSymPD (∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j)))
    (w : Fin m₃ → Fin (m + 1) → ℝ)
    {c₁ c₂ c₃ : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1) (hc₂0 : 0 < c₂) (hc₂1 : c₂ < 1)
    (hc₃0 : 0 ≤ c₃) (hc₃1 : c₃ ≤ 1)
    {x y : Fin (m + 1) → ℝ} (hli : ∀ s₁ s₂ : ℝ, s₁ • x + s₂ • y = 0 → s₁ = 0 ∧ s₂ = 0) :
    let E₁ := ∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)
    let E₂ := ∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j)
    let E₃ := ∑ k : Fin m₃, Matrix.vecMulVec (w k) (w k)
    let A111 := B + E₁ + E₂ + E₃; let A011 := B + E₂ + E₃
    let A101 := B + E₁ + E₃; let A001 := B + E₃
    let A110 := B + E₁ + E₂; let A010 := B + E₂
    let A100 := B + E₁; let A000 := B
    let p₀₀ := (A111.det - c₁ * A011.det - c₂ * A101.det + c₁ * c₂ * A001.det)
             - c₃ * (A110.det - c₁ * A010.det - c₂ * A100.det + c₁ * c₂ * A000.det)
    let tr (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := M.det * (gram2 M⁻¹ x y 0 0 + gram2 M⁻¹ x y 1 1)
    let trW := (tr A111 - c₁ * tr A011 - c₂ * tr A101 + c₁ * c₂ * tr A001)
             - c₃ * (tr A110 - c₁ * tr A010 - c₂ * tr A100 + c₁ * c₂ * tr A000)
    let g2 (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := M.det * (gram2 M⁻¹ x y).det
    let p₁₁ := (g2 A111 - c₁ * g2 A011 - c₂ * g2 A101 + c₁ * c₂ * g2 A001)
             - c₃ * (g2 A110 - c₁ * g2 A010 - c₂ * g2 A100 + c₁ * c₂ * g2 A000)
    4 * p₀₀ * p₁₁ ≤ trW ^ 2 := by
  intro E₁ E₂ E₃ A111 A011 A101 A001 A110 A010 A100 A000 p₀₀ tr trW g2 p₁₁
  have hE₁psd : IsSymPSD E₁ := isSymPSD_sum Finset.univ _ fun i _ => isSymPSD_vecMulVec_self (u i)
  have hE₂psd : IsSymPSD E₂ := isSymPSD_sum Finset.univ _ fun j _ => isSymPSD_vecMulVec_self (v j)
  have hE₃psd : IsSymPSD E₃ := isSymPSD_sum Finset.univ _ fun k _ => isSymPSD_vecMulVec_self (w k)
  have hA100 : IsSymPD A100 := isSymPD_add_isSymPSD hB hE₁psd
  have hA010 : IsSymPD A010 := isSymPD_add_isSymPSD hB hE₂psd
  have hA001 : IsSymPD A001 := isSymPD_add_isSymPSD hB hE₃psd
  have hA110 : IsSymPD A110 := isSymPD_add_isSymPSD hA100 hE₂psd
  have hA101 : IsSymPD A101 := isSymPD_add_isSymPSD hA100 hE₃psd
  have hA011 : IsSymPD A011 := isSymPD_add_isSymPSD hA010 hE₃psd
  have hA111 : IsSymPD A111 := isSymPD_add_isSymPSD hA110 hE₃psd
  have hp₀₀_nn : 0 ≤ p₀₀ := by
    have h3 := det_supermod_3 hB u v w
    have h12 := det_supermod hB u v
    have h13 := det_supermod hB u w
    have h23 := det_supermod hB v w
    have h1 := det_le_det_add_sum_vecMulVec hB u
    have h2 := det_le_det_add_sum_vecMulVec hB v
    have h3' := det_le_det_add_sum_vecMulVec hB w
    have hBpos : 0 < B.det := isSymPD_det_pos hB
    have hdecomp : p₀₀ =
        (A111.det - A110.det - A101.det - A011.det + A100.det + A010.det + A001.det - A000.det) +
        (1 - c₁) * (A011.det - A010.det - A001.det + A000.det) +
        (1 - c₂) * (A101.det - A100.det - A001.det + A000.det) +
        (1 - c₃) * (A110.det - A100.det - A010.det + A000.det) +
        (1 - c₁) * (1 - c₂) * (A001.det - A000.det) +
        (1 - c₁) * (1 - c₃) * (A010.det - A000.det) +
        (1 - c₂) * (1 - c₃) * (A100.det - A000.det) +
        (1 - c₁) * (1 - c₂) * (1 - c₃) * A000.det := by dsimp only [p₀₀]; ring
    rw [hdecomp]
    have ha : 0 ≤ 1 - c₁ := by linarith
    have hb : 0 ≤ 1 - c₂ := by linarith
    have hc : 0 ≤ 1 - c₃ := by linarith
    have hd1 : 0 ≤ A100.det - A000.det := sub_nonneg.mpr h1
    have hd2 : 0 ≤ A010.det - A000.det := sub_nonneg.mpr h2
    have hd3 : 0 ≤ A001.det - A000.det := sub_nonneg.mpr h3'
    have t1 : 0 ≤ (1 - c₁) * (A011.det - A010.det - A001.det + A000.det) := mul_nonneg ha h23
    have t2 : 0 ≤ (1 - c₂) * (A101.det - A100.det - A001.det + A000.det) := mul_nonneg hb h13
    have t3 : 0 ≤ (1 - c₃) * (A110.det - A100.det - A010.det + A000.det) := mul_nonneg hc h12
    have t4 : 0 ≤ (1 - c₁) * (1 - c₂) * (A001.det - A000.det) := mul_nonneg (mul_nonneg ha hb) hd3
    have t5 : 0 ≤ (1 - c₁) * (1 - c₃) * (A010.det - A000.det) := mul_nonneg (mul_nonneg ha hc) hd2
    have t6 : 0 ≤ (1 - c₂) * (1 - c₃) * (A100.det - A000.det) := mul_nonneg (mul_nonneg hb hc) hd1
    have t7 : 0 ≤ (1 - c₁) * (1 - c₂) * (1 - c₃) * A000.det :=
      mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc) (le_of_lt hBpos)
    linarith
  by_cases hp₁₁ : p₁₁ ≤ 0
  · nlinarith [sq_nonneg trW]
  · push Not at hp₁₁
    set t₀ := a2Root (B + E₃) E₁ E₂ c₁ c₂ x y
    have hmono := a2Root_mono_sum_rank1_all_dim hm hB u hE₁ v hE₂ w hc₁0 hc₁1 hc₂0 hc₂1 hli
    have hbot := a2Root_props_all_dim hB u hE₁ v hE₂ hc₁0 hc₁1 hc₂0 hc₂1 hli
    have htop := a2Root_props_all_dim hA001 u hE₁ v hE₂ hc₁0 hc₁1 hc₂0 hc₂1 hli
    have hF3_le : F2 (B + E₃) E₁ E₂ c₁ c₂ x y t₀ - c₃ * F2 B E₁ E₂ c₁ c₂ x y t₀ ≤ 0 := by
      have h0 : F2 (B + E₃) E₁ E₂ c₁ c₂ x y t₀ = 0 := htop.1
      have hnn : 0 ≤ F2 B E₁ E₂ c₁ c₂ x y t₀ := hbot.2.1 t₀ hmono
      nlinarith
    have hF3_eq : F2 (B + E₃) E₁ E₂ c₁ c₂ x y t₀ - c₃ * F2 B E₁ E₂ c₁ c₂ x y t₀ =
        p₀₀ + trW * t₀ + p₁₁ * t₀ ^ 2 := by
      dsimp only [F2, F1, p₀₀, trW, p₁₁, tr, g2, A111, A011, A101, A001, A110, A010, A100, A000]
      rw [show B + E₃ + E₂ + E₁ = B + E₁ + E₂ + E₃ by abel,
          show B + E₃ + E₂ = B + E₂ + E₃ by abel,
          show B + E₃ + E₁ = B + E₁ + E₃ by abel,
          show B + E₂ + E₁ = B + E₁ + E₂ by abel,
          det_add_smul_rank2 (B + E₁ + E₂ + E₃) x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hA111)) t₀,
          det_add_smul_rank2 (B + E₂ + E₃) x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hA011)) t₀,
          det_add_smul_rank2 (B + E₁ + E₃) x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hA101)) t₀,
          det_add_smul_rank2 (B + E₃) x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hA001)) t₀,
          det_add_smul_rank2 (B + E₁ + E₂) x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hA110)) t₀,
          det_add_smul_rank2 (B + E₂) x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hA010)) t₀,
          det_add_smul_rank2 (B + E₁) x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hA100)) t₀,
          det_add_smul_rank2 B x y (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hB)) t₀]
      ring
    rw [hF3_eq] at hF3_le
    have hdisc_helper : ∀ {a b c t : ℝ}, 0 < c → a + b * t + c * t ^ 2 ≤ 0 → 4 * a * c ≤ b ^ 2 := by
      intro a b c t hc hev
      have hsq : (2 * c * t + b) ^ 2 - (b ^ 2 - 4 * a * c) = 4 * c * (a + b * t + c * t ^ 2) := by ring
      nlinarith only [sq_nonneg (2 * c * t + b), hsq, hc, hev]
    exact hdisc_helper hp₁₁ hF3_le

/-! ## Part 4b: `2 × 2` Cholesky Lift, Jacobi Defect `p₀₀ p₁₁ ≤ det(W₃)`, and Main 3-Set Theorems -/

set_option maxHeartbeats 400000 in
/-- **Three-Block Jacobi Defect / Stronger Determinant Inequality (`p₀₀ * p₁₁ ≤ det(W₃)`)**:
For any dimension `d = m + 1 ≥ 3`, `B ≻ 0`, `E₁ = ∑ u_i u_iᵀ ≻ 0`, `E₂ = ∑ v_j v_jᵀ ≻ 0`,
`E₃ = ∑ w_k w_kᵀ`, `c₁, c₂, c₃ ∈ (0, 1)`, and ANY `x, y ∈ ℝᵈ`:
`p₀₀ * p₁₁ ≤ det(gram2 W₃ x y)` (the 3-set generalization of `det_two_blocks_detW2_strict` from #216). -/
theorem det_three_blocks_detW3_strict {m m₁ m₂ m₃ : ℕ} (hm : 2 ≤ m)
    {B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hB : IsSymPD B)
    (u : Fin m₁ → Fin (m + 1) → ℝ)
    (hE₁ : IsSymPD (∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)))
    (v : Fin m₂ → Fin (m + 1) → ℝ)
    (hE₂ : IsSymPD (∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j)))
    (w : Fin m₃ → Fin (m + 1) → ℝ)
    {c₁ c₂ c₃ : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1) (hc₂0 : 0 < c₂) (hc₂1 : c₂ < 1)
    (hc₃0 : 0 < c₃) (hc₃1 : c₃ < 1)
    (x y : Fin (m + 1) → ℝ) :
    let E₁ := ∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)
    let E₂ := ∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j)
    let E₃ := ∑ k : Fin m₃, Matrix.vecMulVec (w k) (w k)
    let A111 := B + E₁ + E₂ + E₃; let A011 := B + E₂ + E₃
    let A101 := B + E₁ + E₃; let A001 := B + E₃
    let A110 := B + E₁ + E₂; let A010 := B + E₂
    let A100 := B + E₁; let A000 := B
    let adj (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := M.det • M⁻¹
    let W := (adj A111 - c₁ • adj A011 - c₂ • adj A101 + (c₁ * c₂) • adj A001)
           - c₃ • (adj A110 - c₁ • adj A010 - c₂ • adj A100 + (c₁ * c₂) • adj A000)
    let p₀₀ := (A111.det - c₁ * A011.det - c₂ * A101.det + c₁ * c₂ * A001.det)
             - c₃ * (A110.det - c₁ * A010.det - c₂ * A100.det + c₁ * c₂ * A000.det)
    let g2 (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := M.det * (gram2 M⁻¹ x y).det
    let p₁₁ := (g2 A111 - c₁ * g2 A011 - c₂ * g2 A101 + c₁ * c₂ * g2 A001)
             - c₃ * (g2 A110 - c₁ * g2 A010 - c₂ * g2 A100 + c₁ * c₂ * g2 A000)
    p₀₀ * p₁₁ ≤ (gram2 W x y).det := by
  intro E₁ E₂ E₃ A111 A011 A101 A001 A110 A010 A100 A000 adj W p₀₀ g2 p₁₁
  have hE₁psd : IsSymPSD E₁ := isSymPSD_sum Finset.univ _ fun i _ => isSymPSD_vecMulVec_self (u i)
  have hE₂psd : IsSymPSD E₂ := isSymPSD_sum Finset.univ _ fun j _ => isSymPSD_vecMulVec_self (v j)
  have hE₃psd : IsSymPSD E₃ := isSymPSD_sum Finset.univ _ fun k _ => isSymPSD_vecMulVec_self (w k)
  have hA100 : IsSymPD A100 := isSymPD_add_isSymPSD hB hE₁psd
  have hA010 : IsSymPD A010 := isSymPD_add_isSymPSD hB hE₂psd
  have hA001 : IsSymPD A001 := isSymPD_add_isSymPSD hB hE₃psd
  have hA110 : IsSymPD A110 := isSymPD_add_isSymPSD hA100 hE₂psd
  have hA101 : IsSymPD A101 := isSymPD_add_isSymPSD hA100 hE₃psd
  have hA011 : IsSymPD A011 := isSymPD_add_isSymPSD hA010 hE₃psd
  have hA111 : IsSymPD A111 := isSymPD_add_isSymPSD hA110 hE₃psd
  -- `W ≻ 0` from `det_mul_quad_supermod_3` + `det_mul_quad_supermod` + `det_mul_quad_le_add_sum_vecMulVec`!
  have hW_pd : IsSymPD W := by
    have hsym : Wᵀ = W := by
      dsimp only [W, adj, A000]
      simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
        (isSymPD_inv_psd hA111).1, (isSymPD_inv_psd hA011).1, (isSymPD_inv_psd hA101).1,
        (isSymPD_inv_psd hA001).1, (isSymPD_inv_psd hA110).1, (isSymPD_inv_psd hA010).1,
        (isSymPD_inv_psd hA100).1, (isSymPD_inv_psd hB).1]
    refine ⟨hsym, fun z hz => ?_⟩
    set q := fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ => M.det * (z ⬝ᵥ M⁻¹.mulVec z)
    have h3 := det_mul_quad_supermod_3 hB u v w z
    have h12 := det_mul_quad_supermod hB u v z
    have h13 := det_mul_quad_supermod hB u w z
    have h23 := det_mul_quad_supermod hB v w z
    have h1 := det_mul_quad_le_add_sum_vecMulVec hB u z
    have h2 := det_mul_quad_le_add_sum_vecMulVec hB v z
    have h3' := det_mul_quad_le_add_sum_vecMulVec hB w z
    have hB_z_pos : 0 < q B := mul_pos (isSymPD_det_pos hB) ((isSymPD_inv_pd hB).2 z hz)
    have hexp : z ⬝ᵥ W.mulVec z =
        (q A111 - c₁ * q A011 - c₂ * q A101 + c₁ * c₂ * q A001) -
        c₃ * (q A110 - c₁ * q A010 - c₂ * q A100 + c₁ * c₂ * q A000) := by
      dsimp only [W, adj, q]
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hexp]
    have hdecomp :
        (q A111 - c₁ * q A011 - c₂ * q A101 + c₁ * c₂ * q A001) -
        c₃ * (q A110 - c₁ * q A010 - c₂ * q A100 + c₁ * c₂ * q A000) =
        (q A111 - q A110 - q A101 - q A011 + q A100 + q A010 + q A001 - q A000) +
        (1 - c₁) * (q A011 - q A010 - q A001 + q A000) +
        (1 - c₂) * (q A101 - q A100 - q A001 + q A000) +
        (1 - c₃) * (q A110 - q A100 - q A010 + q A000) +
        (1 - c₁) * (1 - c₂) * (q A001 - q A000) +
        (1 - c₁) * (1 - c₃) * (q A010 - q A000) +
        (1 - c₂) * (1 - c₃) * (q A100 - q A000) +
        (1 - c₁) * (1 - c₂) * (1 - c₃) * q A000 := by ring
    rw [hdecomp]
    have ha : 0 < 1 - c₁ := by linarith
    have hb : 0 < 1 - c₂ := by linarith
    have hc : 0 < 1 - c₃ := by linarith
    have t1 : 0 ≤ (1 - c₁) * (q A011 - q A010 - q A001 + q A000) := mul_nonneg (le_of_lt ha) h23
    have t2 : 0 ≤ (1 - c₂) * (q A101 - q A100 - q A001 + q A000) := mul_nonneg (le_of_lt hb) h13
    have t3 : 0 ≤ (1 - c₃) * (q A110 - q A100 - q A010 + q A000) := mul_nonneg (le_of_lt hc) h12
    have t4 : 0 ≤ (1 - c₁) * (1 - c₂) * (q A001 - q A000) := mul_nonneg (le_of_lt (mul_pos ha hb)) (sub_nonneg.mpr h3')
    have t5 : 0 ≤ (1 - c₁) * (1 - c₃) * (q A010 - q A000) := mul_nonneg (le_of_lt (mul_pos ha hc)) (sub_nonneg.mpr h2)
    have t6 : 0 ≤ (1 - c₂) * (1 - c₃) * (q A100 - q A000) := mul_nonneg (le_of_lt (mul_pos hb hc)) (sub_nonneg.mpr h1)
    have t7 : 0 < (1 - c₁) * (1 - c₂) * (1 - c₃) * q A000 := mul_pos (mul_pos (mul_pos ha hb) hc) hB_z_pos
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
        simp only [x', y', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linarith
      have hxy0 := hli _ _ hcomb
      have hs₂ : s₂ = 0 := (mul_eq_zero.mp hxy0.2).resolve_right (ne_of_gt ha_pos)
      have hs₁ : s₁ = 0 := by
        rw [hs₂, zero_mul, sub_zero] at hxy0
        exact (mul_eq_zero.mp hxy0.1).resolve_right (ne_of_gt (Real.sqrt_pos.mpr hD_pos))
      exact ⟨hs₁, hs₂⟩
    have hdisc := F3_disc_nonneg_all_dim hm hB u hE₁ v hE₂ w hc₁0 hc₁1 hc₂0 hc₂1
      (le_of_lt hc₃0) (le_of_lt hc₃1) hli'
    have hdet_scale : ∀ M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, Mᵀ = M →
        (gram2 M x' y').det = (a * Real.sqrt D) ^ 2 * (gram2 M x y).det := fun M hMsym => by
      simp only [gram2_det, x', y', Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have hsymM : y ⬝ᵥ M.mulVec x = x ⬝ᵥ M.mulVec y := dot_mulVec_symm hMsym y x
      rw [hsymM]; ring
    have htr_eq :
        ((A111.det * (gram2 A111⁻¹ x' y' 0 0 + gram2 A111⁻¹ x' y' 1 1)
          - c₁ * (A011.det * (gram2 A011⁻¹ x' y' 0 0 + gram2 A011⁻¹ x' y' 1 1))
          - c₂ * (A101.det * (gram2 A101⁻¹ x' y' 0 0 + gram2 A101⁻¹ x' y' 1 1))
          + c₁ * c₂ * (A001.det * (gram2 A001⁻¹ x' y' 0 0 + gram2 A001⁻¹ x' y' 1 1)))
        - c₃ * (A110.det * (gram2 A110⁻¹ x' y' 0 0 + gram2 A110⁻¹ x' y' 1 1)
          - c₁ * (A010.det * (gram2 A010⁻¹ x' y' 0 0 + gram2 A010⁻¹ x' y' 1 1))
          - c₂ * (A100.det * (gram2 A100⁻¹ x' y' 0 0 + gram2 A100⁻¹ x' y' 1 1))
          + c₁ * c₂ * (A000.det * (gram2 A000⁻¹ x' y' 0 0 + gram2 A000⁻¹ x' y' 1 1)))) =
        2 * a * D := by
      have htrW : x' ⬝ᵥ W.mulVec x' + y' ⬝ᵥ W.mulVec y' =
          ((A111.det * (gram2 A111⁻¹ x' y' 0 0 + gram2 A111⁻¹ x' y' 1 1)
            - c₁ * (A011.det * (gram2 A011⁻¹ x' y' 0 0 + gram2 A011⁻¹ x' y' 1 1))
            - c₂ * (A101.det * (gram2 A101⁻¹ x' y' 0 0 + gram2 A101⁻¹ x' y' 1 1))
            + c₁ * c₂ * (A001.det * (gram2 A001⁻¹ x' y' 0 0 + gram2 A001⁻¹ x' y' 1 1)))
          - c₃ * (A110.det * (gram2 A110⁻¹ x' y' 0 0 + gram2 A110⁻¹ x' y' 1 1)
            - c₁ * (A010.det * (gram2 A010⁻¹ x' y' 0 0 + gram2 A010⁻¹ x' y' 1 1))
            - c₂ * (A100.det * (gram2 A100⁻¹ x' y' 0 0 + gram2 A100⁻¹ x' y' 1 1))
            + c₁ * c₂ * (A000.det * (gram2 A000⁻¹ x' y' 0 0 + gram2 A000⁻¹ x' y' 1 1)))) := by
        dsimp only [W, adj, gram2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
          dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
      rw [← htrW]
      simp only [x', y', Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have hsymW : y ⬝ᵥ W.mulVec x = b := hGW.1.symm
      have ha_eq : x ⬝ᵥ W.mulVec x = a := rfl
      have hb_eq : x ⬝ᵥ W.mulVec y = b := rfl
      have hc_eq : y ⬝ᵥ W.mulVec y = c := rfl
      have hsqD : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt (le_of_lt hD_pos)
      rw [hsymW, ha_eq, hb_eq, hc_eq]
      linear_combination a * hsqD - a * hD_eq
    have hp11_eq :
        ((A111.det * (gram2 A111⁻¹ x' y').det
          - c₁ * (A011.det * (gram2 A011⁻¹ x' y').det)
          - c₂ * (A101.det * (gram2 A101⁻¹ x' y').det)
          + c₁ * c₂ * (A001.det * (gram2 A001⁻¹ x' y').det))
        - c₃ * (A110.det * (gram2 A110⁻¹ x' y').det
          - c₁ * (A010.det * (gram2 A010⁻¹ x' y').det)
          - c₂ * (A100.det * (gram2 A100⁻¹ x' y').det)
          + c₁ * c₂ * (A000.det * (gram2 A000⁻¹ x' y').det))) = (a ^ 2 * D) * p₁₁ := by
      rw [hdet_scale A111⁻¹ (isSymPD_inv_psd hA111).1,
          hdet_scale A011⁻¹ (isSymPD_inv_psd hA011).1,
          hdet_scale A101⁻¹ (isSymPD_inv_psd hA101).1,
          hdet_scale A001⁻¹ (isSymPD_inv_psd hA001).1,
          hdet_scale A110⁻¹ (isSymPD_inv_psd hA110).1,
          hdet_scale A010⁻¹ (isSymPD_inv_psd hA010).1,
          hdet_scale A100⁻¹ (isSymPD_inv_psd hA100).1,
          hdet_scale A000⁻¹ (isSymPD_inv_psd hB).1]
      have hsq : (a * Real.sqrt D) ^ 2 = a ^ 2 * D := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hD_pos)]
      rw [hsq]; dsimp only [p₁₁, g2]; ring
    dsimp only at hdisc
    rw [htr_eq, hp11_eq] at hdisc
    have hfac_pos : 0 < 4 * a ^ 2 * D := by positivity
    nlinarith
  · push Not at hli
    obtain ⟨s₁, s₂, hcomb, hne⟩ := hli
    have hdet0 : ∀ M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, Mᵀ = M → (gram2 M x y).det = 0 := by
      intro M hMsym
      rw [gram2_det, dot_mulVec_symm hMsym y x]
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
          rw [hdiv, eq_div_iff hs₁]; linarith
        rw [hx]
        simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    rw [hdet0 W hW_pd.1,
        show p₁₁ = 0 by
          dsimp only [p₁₁, g2]
          rw [hdet0 A111⁻¹ (isSymPD_inv_psd hA111).1,
              hdet0 A011⁻¹ (isSymPD_inv_psd hA011).1,
              hdet0 A101⁻¹ (isSymPD_inv_psd hA101).1,
              hdet0 A001⁻¹ (isSymPD_inv_psd hA001).1,
              hdet0 A110⁻¹ (isSymPD_inv_psd hA110).1,
              hdet0 A010⁻¹ (isSymPD_inv_psd hA010).1,
              hdet0 A100⁻¹ (isSymPD_inv_psd hA100).1,
              hdet0 A000⁻¹ (isSymPD_inv_psd hB).1]; ring,
        mul_zero]

/-- **Pairwise rank-1 `RR₂` for three non-commuting blocks (`d = m + 1 ≥ 3`, `c₁, c₂, c₃ ∈ (0, 1)`)**. -/
theorem det_three_blocks_rank1_rr2_strict {m m₁ m₂ m₃ : ℕ} (hm : 2 ≤ m)
    {B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hB : IsSymPD B)
    (u : Fin m₁ → Fin (m + 1) → ℝ)
    (hE₁ : IsSymPD (∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)))
    (v : Fin m₂ → Fin (m + 1) → ℝ)
    (hE₂ : IsSymPD (∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j)))
    (w : Fin m₃ → Fin (m + 1) → ℝ)
    {c₁ c₂ c₃ : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1) (hc₂0 : 0 < c₂) (hc₂1 : c₂ < 1)
    (hc₃0 : 0 < c₃) (hc₃1 : c₃ < 1)
    (x y : Fin (m + 1) → ℝ) :
    let E₁ := ∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)
    let E₂ := ∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j)
    let E₃ := ∑ k : Fin m₃, Matrix.vecMulVec (w k) (w k)
    let A111 := B + E₁ + E₂ + E₃; let A011 := B + E₂ + E₃
    let A101 := B + E₁ + E₃; let A001 := B + E₃
    let A110 := B + E₁ + E₂; let A010 := B + E₂
    let A100 := B + E₁; let A000 := B
    let adj (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := M.det • M⁻¹
    let W := (adj A111 - c₁ • adj A011 - c₂ • adj A101 + (c₁ * c₂) • adj A001)
           - c₃ • (adj A110 - c₁ • adj A010 - c₂ • adj A100 + (c₁ * c₂) • adj A000)
    let p₀₀ := (A111.det - c₁ * A011.det - c₂ * A101.det + c₁ * c₂ * A001.det)
             - c₃ * (A110.det - c₁ * A010.det - c₂ * A100.det + c₁ * c₂ * A000.det)
    let g2 (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := M.det * (gram2 M⁻¹ x y).det
    let p₁₁ := (g2 A111 - c₁ * g2 A011 - c₂ * g2 A101 + c₁ * c₂ * g2 A001)
             - c₃ * (g2 A110 - c₁ * g2 A010 - c₂ * g2 A100 + c₁ * c₂ * g2 A000)
    p₀₀ * p₁₁ ≤ (x ⬝ᵥ W.mulVec x) * (y ⬝ᵥ W.mulVec y) := by
  intro E₁ E₂ E₃ A111 A011 A101 A001 A110 A010 A100 A000 adj W p₀₀ g2 p₁₁
  have h : p₀₀ * p₁₁ ≤ (gram2 W x y).det :=
    det_three_blocks_detW3_strict hm hB u hE₁ v hE₂ w hc₁0 hc₁1 hc₂0 hc₂1 hc₃0 hc₃1 x y
  have hE₁psd : IsSymPSD E₁ := isSymPSD_sum Finset.univ _ fun i _ => isSymPSD_vecMulVec_self (u i)
  have hE₂psd : IsSymPSD E₂ := isSymPSD_sum Finset.univ _ fun j _ => isSymPSD_vecMulVec_self (v j)
  have hE₃psd : IsSymPSD E₃ := isSymPSD_sum Finset.univ _ fun k _ => isSymPSD_vecMulVec_self (w k)
  have hWsym : Wᵀ = W := by
    dsimp only [W, adj, A111, A011, A101, A001, A110, A010, A100, A000]
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
      (isSymPD_inv_psd (isSymPD_add_isSymPSD (isSymPD_add_isSymPSD (isSymPD_add_isSymPSD hB hE₁psd) hE₂psd) hE₃psd)).1,
      (isSymPD_inv_psd (isSymPD_add_isSymPSD (isSymPD_add_isSymPSD hB hE₂psd) hE₃psd)).1,
      (isSymPD_inv_psd (isSymPD_add_isSymPSD (isSymPD_add_isSymPSD hB hE₁psd) hE₃psd)).1,
      (isSymPD_inv_psd (isSymPD_add_isSymPSD hB hE₃psd)).1,
      (isSymPD_inv_psd (isSymPD_add_isSymPSD (isSymPD_add_isSymPSD hB hE₁psd) hE₂psd)).1,
      (isSymPD_inv_psd (isSymPD_add_isSymPSD hB hE₂psd)).1,
      (isSymPD_inv_psd (isSymPD_add_isSymPSD hB hE₁psd)).1,
      (isSymPD_inv_psd hB).1]
  have hxy : y ⬝ᵥ W.mulVec x = x ⬝ᵥ W.mulVec y := dot_mulVec_symm hWsym y x
  rw [gram2_det, hxy] at h
  nlinarith [sq_nonneg (x ⬝ᵥ W.mulVec y)]

/-- **Arbitrary-rank three-block `RR₂` (strict PD & interior `c₁, c₂, c₃ ∈ (0, 1)`, `d = m + 1 ≥ 3`)**. -/
theorem det_three_blocks_matrix_rr2_strict {m m₁ m₂ m₃ : ℕ} (hm : 2 ≤ m)
    {B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hB : IsSymPD B)
    (u : Fin m₁ → Fin (m + 1) → ℝ)
    (hE₁ : IsSymPD (∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)))
    (v : Fin m₂ → Fin (m + 1) → ℝ)
    (hE₂ : IsSymPD (∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j)))
    (w : Fin m₃ → Fin (m + 1) → ℝ)
    {c₁ c₂ c₃ : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1) (hc₂0 : 0 < c₂) (hc₂1 : c₂ < 1)
    (hc₃0 : 0 < c₃) (hc₃1 : c₃ < 1)
    (Xu Xv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    let E₁ := ∑ i : Fin m₁, Matrix.vecMulVec (u i) (u i)
    let E₂ := ∑ j : Fin m₂, Matrix.vecMulVec (v j) (v j)
    let E₃ := ∑ k : Fin m₃, Matrix.vecMulVec (w k) (w k)
    let A111 := B + E₁ + E₂ + E₃; let A011 := B + E₂ + E₃
    let A101 := B + E₁ + E₃; let A001 := B + E₃
    let A110 := B + E₁ + E₂; let A010 := B + E₂
    let A100 := B + E₁; let A000 := B
    let Au := Xuᵀ * Xu; let Av := Xvᵀ * Xv
    let p₀₀ := (A111.det - c₁ * A011.det - c₂ * A101.det + c₁ * c₂ * A001.det)
             - c₃ * (A110.det - c₁ * A010.det - c₂ * A100.det + c₁ * c₂ * A000.det)
    let t1 (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :=
      M.det * (M⁻¹ * A).trace
    let p₁₀ := (t1 A111 Au - c₁ * t1 A011 Au - c₂ * t1 A101 Au + c₁ * c₂ * t1 A001 Au)
             - c₃ * (t1 A110 Au - c₁ * t1 A010 Au - c₂ * t1 A100 Au + c₁ * c₂ * t1 A000 Au)
    let p₀₁ := (t1 A111 Av - c₁ * t1 A011 Av - c₂ * t1 A101 Av + c₁ * c₂ * t1 A001 Av)
             - c₃ * (t1 A110 Av - c₁ * t1 A010 Av - c₂ * t1 A100 Av + c₁ * c₂ * t1 A000 Av)
    let t2 (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :=
      M.det * ((M⁻¹ * Au).trace * (M⁻¹ * Av).trace - (M⁻¹ * Au * (M⁻¹ * Av)).trace)
    let p₁₁ := (t2 A111 - c₁ * t2 A011 - c₂ * t2 A101 + c₁ * c₂ * t2 A001)
             - c₃ * (t2 A110 - c₁ * t2 A010 - c₂ * t2 A100 + c₁ * c₂ * t2 A000)
    p₀₀ * p₁₁ ≤ p₁₀ * p₀₁ := by
  intro E₁ E₂ E₃ A111 A011 A101 A001 A110 A010 A100 A000 Au Av p₀₀ t1 p₁₀ p₀₁ t2 p₁₁
  have hE₁psd : IsSymPSD E₁ := isSymPSD_sum Finset.univ _ fun i _ => isSymPSD_vecMulVec_self (u i)
  have hE₂psd : IsSymPSD E₂ := isSymPSD_sum Finset.univ _ fun j _ => isSymPSD_vecMulVec_self (v j)
  have hE₃psd : IsSymPSD E₃ := isSymPSD_sum Finset.univ _ fun k _ => isSymPSD_vecMulVec_self (w k)
  have hA100 : IsSymPD A100 := isSymPD_add_isSymPSD hB hE₁psd
  have hA010 : IsSymPD A010 := isSymPD_add_isSymPSD hB hE₂psd
  have hA001 : IsSymPD A001 := isSymPD_add_isSymPSD hB hE₃psd
  have hA110 : IsSymPD A110 := isSymPD_add_isSymPSD hA100 hE₂psd
  have hA101 : IsSymPD A101 := isSymPD_add_isSymPSD hA100 hE₃psd
  have hA011 : IsSymPD A011 := isSymPD_add_isSymPSD hA010 hE₃psd
  have hA111 : IsSymPD A111 := isSymPD_add_isSymPSD hA110 hE₃psd
  let adj (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := M.det • M⁻¹
  let W := (adj A111 - c₁ • adj A011 - c₂ • adj A101 + (c₁ * c₂) • adj A001)
         - c₃ • (adj A110 - c₁ • adj A010 - c₂ • adj A100 + (c₁ * c₂) • adj A000)
  have hp10 : p₁₀ = ∑ i : Fin (m + 1), Xu i ⬝ᵥ W.mulVec (Xu i) := by
    dsimp only [p₁₀, t1, Au, W, adj]
    rw [trace_mul_transpose_mul_self A111⁻¹ Xu, trace_mul_transpose_mul_self A011⁻¹ Xu,
        trace_mul_transpose_mul_self A101⁻¹ Xu, trace_mul_transpose_mul_self A001⁻¹ Xu,
        trace_mul_transpose_mul_self A110⁻¹ Xu, trace_mul_transpose_mul_self A010⁻¹ Xu,
        trace_mul_transpose_mul_self A100⁻¹ Xu, trace_mul_transpose_mul_self A000⁻¹ Xu]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hp01 : p₀₁ = ∑ j : Fin (m + 1), Xv j ⬝ᵥ W.mulVec (Xv j) := by
    dsimp only [p₀₁, t1, Av, W, adj]
    rw [trace_mul_transpose_mul_self A111⁻¹ Xv, trace_mul_transpose_mul_self A011⁻¹ Xv,
        trace_mul_transpose_mul_self A101⁻¹ Xv, trace_mul_transpose_mul_self A001⁻¹ Xv,
        trace_mul_transpose_mul_self A110⁻¹ Xv, trace_mul_transpose_mul_self A010⁻¹ Xv,
        trace_mul_transpose_mul_self A100⁻¹ Xv, trace_mul_transpose_mul_self A000⁻¹ Xv]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hp11 : p₁₁ = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      ((A111.det * (gram2 A111⁻¹ (Xu i) (Xv j)).det
        - c₁ * (A011.det * (gram2 A011⁻¹ (Xu i) (Xv j)).det)
        - c₂ * (A101.det * (gram2 A101⁻¹ (Xu i) (Xv j)).det)
        + c₁ * c₂ * (A001.det * (gram2 A001⁻¹ (Xu i) (Xv j)).det))
      - c₃ * (A110.det * (gram2 A110⁻¹ (Xu i) (Xv j)).det
        - c₁ * (A010.det * (gram2 A010⁻¹ (Xu i) (Xv j)).det)
        - c₂ * (A100.det * (gram2 A100⁻¹ (Xu i) (Xv j)).det)
        + c₁ * c₂ * (A000.det * (gram2 A000⁻¹ (Xu i) (Xv j)).det))) := by
    dsimp only [p₁₁, t2, Au, Av, A000]
    rw [trace2_gram2_eq (isSymPD_inv_psd hA111).1 Xu Xv,
        trace2_gram2_eq (isSymPD_inv_psd hA011).1 Xu Xv,
        trace2_gram2_eq (isSymPD_inv_psd hA101).1 Xu Xv,
        trace2_gram2_eq (isSymPD_inv_psd hA001).1 Xu Xv,
        trace2_gram2_eq (isSymPD_inv_psd hA110).1 Xu Xv,
        trace2_gram2_eq (isSymPD_inv_psd hA010).1 Xu Xv,
        trace2_gram2_eq (isSymPD_inv_psd hA100).1 Xu Xv,
        trace2_gram2_eq (isSymPD_inv_psd hB).1 Xu Xv]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [hp10, hp01, hp11, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  exact det_three_blocks_rank1_rr2_strict hm hB u hE₁ v hE₂ w hc₁0 hc₁1 hc₂0 hc₂1 hc₃0 hc₃1 (Xu i) (Xv j)

/-- Helper: `det_all_deg_three_blocks_lower_cutoff_rr2` for `d = m + 1 ≥ 3` via `ε`-regularization. -/
private theorem det_three_blocks_lower_cutoff_rr2_ge3 {m n : ℕ} (hm : 2 ≤ m)
    (X : Fin n → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (u v r₁ r₂ r₃ : Fin n) (S : Finset (Fin n))
    {α₁ α₂ α₃ : ℝ}
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1)
    (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hα₃0 : 0 ≤ α₃) (hα₃1 : α₃ ≤ 1) :
    let Au := (X u)ᵀ * X u
    let Av := (X v)ᵀ * X v
    let E₁ := (X r₁)ᵀ * X r₁
    let E₂ := (X r₂)ᵀ * X r₂
    let E₃ := (X r₃)ᵀ * X r₃
    let B := ∑ k ∈ S, (X k)ᵀ * X k
    let c₁ := 1 - α₁
    let c₂ := 1 - α₂
    let c₃ := 1 - α₃
    let P := (detBivar (B + E₁ + E₂ + E₃) Au Av
            - Polynomial.C (Polynomial.C c₁) * detBivar (B + E₂ + E₃) Au Av
            - Polynomial.C (Polynomial.C c₂) * detBivar (B + E₁ + E₃) Au Av
            + Polynomial.C (Polynomial.C (c₁ * c₂)) * detBivar (B + E₃) Au Av)
           - Polynomial.C (Polynomial.C c₃) *
             (detBivar (B + E₁ + E₂) Au Av
            - Polynomial.C (Polynomial.C c₁) * detBivar (B + E₂) Au Av
            - Polynomial.C (Polynomial.C c₂) * detBivar (B + E₁) Au Av
            + Polynomial.C (Polynomial.C (c₁ * c₂)) * detBivar B Au Av)
    bivarCoeff P 0 0 * bivarCoeff P 1 1 ≤ bivarCoeff P 1 0 * bivarCoeff P 0 1 := by
  intro Au Av E₁ E₂ E₃ B c₁ c₂ c₃ P
  have hBpsd : IsSymPSD B := isSymPSD_sum S _ fun k _ => isSymPSD_transpose_mul_self (X k)
  have hE₁psd : IsSymPSD E₁ := isSymPSD_transpose_mul_self (X r₁)
  have hE₂psd : IsSymPSD E₂ := isSymPSD_transpose_mul_self (X r₂)
  have hE₃psd : IsSymPSD E₃ := isSymPSD_transpose_mul_self (X r₃)
  let c1e (ε : ℝ) : ℝ := (1 - ε) * c₁ + ε / 2
  let c2e (ε : ℝ) : ℝ := (1 - ε) * c₂ + ε / 2
  let c3e (ε : ℝ) : ℝ := (1 - ε) * c₃ + ε / 2
  let I : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := 1
  let P_eps (ε : ℝ) : Polynomial (Polynomial ℝ) :=
    (detBivar ((B + E₁ + E₂ + E₃) + (3 * ε) • I) Au Av
     - Polynomial.C (Polynomial.C (c1e ε)) * detBivar ((B + E₂ + E₃) + (2 * ε) • I) Au Av
     - Polynomial.C (Polynomial.C (c2e ε)) * detBivar ((B + E₁ + E₃) + (2 * ε) • I) Au Av
     + Polynomial.C (Polynomial.C (c1e ε * c2e ε)) * detBivar ((B + E₃) + ε • I) Au Av)
    - Polynomial.C (Polynomial.C (c3e ε)) *
      (detBivar ((B + E₁ + E₂) + (3 * ε) • I) Au Av
       - Polynomial.C (Polynomial.C (c1e ε)) * detBivar ((B + E₂) + (2 * ε) • I) Au Av
       - Polynomial.C (Polynomial.C (c2e ε)) * detBivar ((B + E₁) + (2 * ε) • I) Au Av
       + Polynomial.C (Polynomial.C (c1e ε * c2e ε)) * detBivar (B + ε • I) Au Av)
  have hcoeff_eps (ε : ℝ) (i j : ℕ) :
      bivarCoeff (P_eps ε) i j =
      (bivarCoeff (detBivar ((B + E₁ + E₂ + E₃) + (3 * ε) • I) Au Av) i j
       - c1e ε * bivarCoeff (detBivar ((B + E₂ + E₃) + (2 * ε) • I) Au Av) i j
       - c2e ε * bivarCoeff (detBivar ((B + E₁ + E₃) + (2 * ε) • I) Au Av) i j
       + c1e ε * c2e ε * bivarCoeff (detBivar ((B + E₃) + ε • I) Au Av) i j)
      - c3e ε *
        (bivarCoeff (detBivar ((B + E₁ + E₂) + (3 * ε) • I) Au Av) i j
         - c1e ε * bivarCoeff (detBivar ((B + E₂) + (2 * ε) • I) Au Av) i j
         - c2e ε * bivarCoeff (detBivar ((B + E₁) + (2 * ε) • I) Au Av) i j
         + c1e ε * c2e ε * bivarCoeff (detBivar (B + ε • I) Au Av) i j) := by
    simp only [P_eps, bivarCoeff, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  have hcont_c1 : Continuous c1e := by dsimp only [c1e]; fun_prop
  have hcont_c2 : Continuous c2e := by dsimp only [c2e]; fun_prop
  have hcont_c3 : Continuous c3e := by dsimp only [c3e]; fun_prop
  have hcont_2x : Continuous (fun ε : ℝ => (2 : ℝ) * ε) := by fun_prop
  have hcont_3x : Continuous (fun ε : ℝ => (3 : ℝ) * ε) := by fun_prop
  have hcont (i j : ℕ) : Continuous (fun ε : ℝ => bivarCoeff (P_eps ε) i j) := by
    simp_rw [hcoeff_eps]
    have h111 := (continuous_bivarCoeff_detBivar (B + E₁ + E₂ + E₃) Au Av i j).comp hcont_3x
    have h011 := (continuous_bivarCoeff_detBivar (B + E₂ + E₃) Au Av i j).comp hcont_2x
    have h101 := (continuous_bivarCoeff_detBivar (B + E₁ + E₃) Au Av i j).comp hcont_2x
    have h001 := continuous_bivarCoeff_detBivar (B + E₃) Au Av i j
    have h110 := (continuous_bivarCoeff_detBivar (B + E₁ + E₂) Au Av i j).comp hcont_3x
    have h010 := (continuous_bivarCoeff_detBivar (B + E₂) Au Av i j).comp hcont_2x
    have h100 := (continuous_bivarCoeff_detBivar (B + E₁) Au Av i j).comp hcont_2x
    have h000 := continuous_bivarCoeff_detBivar B Au Av i j
    exact (((h111.sub (hcont_c1.mul h011)).sub (hcont_c2.mul h101)).add ((hcont_c1.mul hcont_c2).mul h001)).sub
      (hcont_c3.mul (((h110.sub (hcont_c1.mul h010)).sub (hcont_c2.mul h100)).add
        ((hcont_c1.mul hcont_c2).mul h000)))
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
    have hc3e0 : 0 < c3e ε := by dsimp only [c3e, c₃]; nlinarith
    have hc3e1 : c3e ε < 1 := by dsimp only [c3e, c₃]; nlinarith
    let Bε := B + ε • I
    let E₁ε := E₁ + ε • I
    let E₂ε := E₂ + ε • I
    have hBε : IsSymPD Bε := isSymPD_add_smul_one hBpsd hε0
    have hE₁ε : IsSymPD E₁ε := isSymPD_add_smul_one hE₁psd hε0
    have hE₂ε : IsSymPD E₂ε := isSymPD_add_smul_one hE₂psd hε0
    let uVec : Fin ((m + 1) + (m + 1)) → Fin (m + 1) → ℝ :=
      Fin.append (fun i => X r₁ i) (fun i => Pi.single i (Real.sqrt ε))
    let vVec : Fin ((m + 1) + (m + 1)) → Fin (m + 1) → ℝ :=
      Fin.append (fun i => X r₂ i) (fun i => Pi.single i (Real.sqrt ε))
    have hE₁ε_sum : ∑ i : Fin ((m + 1) + (m + 1)), Matrix.vecMulVec (uVec i) (uVec i) = E₁ε := by
      rw [Fin.sum_univ_add]
      have h1 : (∑ i : Fin (m + 1), Matrix.vecMulVec (uVec (Fin.castAdd (m + 1) i)) (uVec (Fin.castAdd (m + 1) i))) = E₁ := by
        simp only [uVec, Fin.append_left, E₁, transpose_mul_self_eq_sum_vecMulVec]
      have h2 : (∑ i : Fin (m + 1), Matrix.vecMulVec (uVec (Fin.natAdd (m + 1) i)) (uVec (Fin.natAdd (m + 1) i))) = ε • I := by
        simp only [uVec, Fin.append_right, I, smul_one_eq_sum_vecMulVec (le_of_lt hε0)]
      rw [h1, h2]
    have hE₂ε_sum : ∑ j : Fin ((m + 1) + (m + 1)), Matrix.vecMulVec (vVec j) (vVec j) = E₂ε := by
      rw [Fin.sum_univ_add]
      have h1 : (∑ j : Fin (m + 1), Matrix.vecMulVec (vVec (Fin.castAdd (m + 1) j)) (vVec (Fin.castAdd (m + 1) j))) = E₂ := by
        simp only [vVec, Fin.append_left, E₂, transpose_mul_self_eq_sum_vecMulVec]
      have h2 : (∑ j : Fin (m + 1), Matrix.vecMulVec (vVec (Fin.natAdd (m + 1) j)) (vVec (Fin.natAdd (m + 1) j))) = ε • I := by
        simp only [vVec, Fin.append_right, I, smul_one_eq_sum_vecMulVec (le_of_lt hε0)]
      rw [h1, h2]
    have hE₃_sum : ∑ k : Fin (m + 1), Matrix.vecMulVec (X r₃ k) (X r₃ k) = E₃ :=
      (transpose_mul_self_eq_sum_vecMulVec (X r₃)).symm
    have hrr2 := det_three_blocks_matrix_rr2_strict hm hBε uVec (hE₁ε_sum.symm ▸ hE₁ε)
      vVec (hE₂ε_sum.symm ▸ hE₂ε) (fun k => X r₃ k)
      hc1e0 hc1e1 hc2e0 hc2e1 hc3e0 hc3e1 (X u) (X v)
    dsimp only at hrr2
    rw [hE₁ε_sum, hE₂ε_sum, hE₃_sum] at hrr2
    have hE₁ε_psd : IsSymPSD E₁ε := ⟨hE₁ε.1, fun z => by by_cases hz : z = 0; simp [hz]; exact le_of_lt (hE₁ε.2 z hz)⟩
    have hE₂ε_psd : IsSymPSD E₂ε := ⟨hE₂ε.1, fun z => by by_cases hz : z = 0; simp [hz]; exact le_of_lt (hE₂ε.2 z hz)⟩
    have hA111_eq : (B + E₁ + E₂ + E₃) + (3 * ε) • I = Bε + E₁ε + E₂ε + E₃ := by
      dsimp only [Bε, E₁ε, E₂ε]; rw [show (3 : ℝ) * ε = ε + ε + ε by ring, add_smul, add_smul]; abel
    have hA011_eq : (B + E₂ + E₃) + (2 * ε) • I = Bε + E₂ε + E₃ := by
      dsimp only [Bε, E₂ε]; rw [two_mul, add_smul]; abel
    have hA101_eq : (B + E₁ + E₃) + (2 * ε) • I = Bε + E₁ε + E₃ := by
      dsimp only [Bε, E₁ε]; rw [two_mul, add_smul]; abel
    have hA001_eq : (B + E₃) + ε • I = Bε + E₃ := by dsimp only [Bε]; abel
    have hA110_eq : (B + E₁ + E₂) + (3 * ε) • I = Bε + E₁ε + E₂ε := by
      dsimp only [Bε, E₁ε, E₂ε]; rw [show (3 : ℝ) * ε = ε + ε + ε by ring, add_smul, add_smul]; abel
    have hA010_eq : (B + E₂) + (2 * ε) • I = Bε + E₂ε := by
      dsimp only [Bε, E₂ε]; rw [two_mul, add_smul]; abel
    have hA100_eq : (B + E₁) + (2 * ε) • I = Bε + E₁ε := by
      dsimp only [Bε, E₁ε]; rw [two_mul, add_smul]; abel
    have hA000_eq : B + ε • I = Bε := rfl
    have h111 := detBivar_coeffs_of_isUnit (Bε + E₁ε + E₂ε + E₃) Au Av
      (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero
        (isSymPD_add_isSymPSD (isSymPD_add_isSymPSD (isSymPD_add_isSymPSD hBε hE₁ε_psd) hE₂ε_psd) hE₃psd)))
    have h011 := detBivar_coeffs_of_isUnit (Bε + E₂ε + E₃) Au Av
      (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero
        (isSymPD_add_isSymPSD (isSymPD_add_isSymPSD hBε hE₂ε_psd) hE₃psd)))
    have h101 := detBivar_coeffs_of_isUnit (Bε + E₁ε + E₃) Au Av
      (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero
        (isSymPD_add_isSymPSD (isSymPD_add_isSymPSD hBε hE₁ε_psd) hE₃psd)))
    have h001 := detBivar_coeffs_of_isUnit (Bε + E₃) Au Av
      (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero (isSymPD_add_isSymPSD hBε hE₃psd)))
    have h110 := detBivar_coeffs_of_isUnit (Bε + E₁ε + E₂ε) Au Av
      (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero
        (isSymPD_add_isSymPSD (isSymPD_add_isSymPSD hBε hE₁ε_psd) hE₂ε_psd)))
    have h010 := detBivar_coeffs_of_isUnit (Bε + E₂ε) Au Av
      (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero (isSymPD_add_isSymPSD hBε hE₂ε_psd)))
    have h100 := detBivar_coeffs_of_isUnit (Bε + E₁ε) Au Av
      (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero (isSymPD_add_isSymPSD hBε hE₁ε_psd)))
    have h000 := detBivar_coeffs_of_isUnit Bε Au Av
      (isUnit_iff_ne_zero.mpr (isSymPD_det_ne_zero hBε))
    rw [hcoeff_eps ε 0 0, hcoeff_eps ε 1 1, hcoeff_eps ε 1 0, hcoeff_eps ε 0 1,
        hA111_eq, hA011_eq, hA101_eq, hA001_eq, hA110_eq, hA010_eq, hA100_eq, hA000_eq,
        h111.1, h111.2.1, h111.2.2.1, h111.2.2.2,
        h011.1, h011.2.1, h011.2.2.1, h011.2.2.2,
        h101.1, h101.2.1, h101.2.2.1, h101.2.2.2,
        h001.1, h001.2.1, h001.2.2.1, h001.2.2.2,
        h110.1, h110.2.1, h110.2.2.1, h110.2.2.2,
        h010.1, h010.2.1, h010.2.2.1, h010.2.2.2,
        h100.1, h100.2.1, h100.2.2.1, h100.2.2.2,
        h000.1, h000.2.1, h000.2.2.1, h000.2.2.2]
    exact hrr2
  have : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, zero_le_one⟩
  have hlim := le_of_tendsto_of_tendsto hL hR hev
  have hP0 : P_eps 0 = P := by
    dsimp only [P_eps, P, c1e, c2e, c3e]
    simp only [mul_zero, zero_smul, add_zero, sub_zero, one_mul, zero_div]
  rw [hP0] at hlim
  exact hlim

/-- Zero-padded embedding of a `d × d` matrix into `(d + 3) × (d + 3)` via `Matrix.fromBlocks`. -/
private def padZero3 {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (d + 3)) (Fin (d + 3)) ℝ :=
  (Matrix.fromBlocks M 0 0 (0 : Matrix (Fin 3) (Fin 3) ℝ)).reindex finSumFinEquiv finSumFinEquiv

/-- Bottom-right `3 × 3` identity block in `(d + 3) × (d + 3)`. -/
private def padId3 (d : ℕ) : Matrix (Fin (d + 3)) (Fin (d + 3)) ℝ :=
  (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) 0 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)).reindex
    finSumFinEquiv finSumFinEquiv

private lemma padZero3_transpose_mul_self {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) :
    (padZero3 X)ᵀ * padZero3 X = padZero3 (Xᵀ * X) := by
  dsimp only [padZero3, Matrix.reindex_apply]
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply]
  simp

private lemma padId3_transpose_mul_self (d : ℕ) : (padId3 d)ᵀ * padId3 d = padId3 d := by
  dsimp only [padId3, Matrix.reindex_apply]
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply]
  simp

private lemma padZero3_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    padZero3 (A + B) = padZero3 A + padZero3 B := by
  ext i j
  obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
  cases i' <;> cases j' <;> simp [padZero3]

private lemma detBivar_pad3 {d : ℕ} (M Au Av : Matrix (Fin d) (Fin d) ℝ) :
    detBivar (padZero3 M + padId3 d) (padZero3 Au) (padZero3 Av) = detBivar M Au Av := by
  dsimp only [detBivar]
  have hmat :
      (padZero3 M + padId3 d).map (fun r => Polynomial.C (Polynomial.C r)) +
      (Polynomial.X : Polynomial (Polynomial ℝ)) • (padZero3 Au).map (fun r => Polynomial.C (Polynomial.C r)) +
      Polynomial.C (Polynomial.X : Polynomial ℝ) • (padZero3 Av).map (fun r => Polynomial.C (Polynomial.C r)) =
      (Matrix.fromBlocks
        (M.map (fun r => Polynomial.C (Polynomial.C r)) +
         (Polynomial.X : Polynomial (Polynomial ℝ)) • Au.map (fun r => Polynomial.C (Polynomial.C r)) +
         Polynomial.C (Polynomial.X : Polynomial ℝ) • Av.map (fun r => Polynomial.C (Polynomial.C r)))
        (0 : Matrix (Fin d) (Fin 3) (Polynomial (Polynomial ℝ)))
        (0 : Matrix (Fin 3) (Fin d) (Polynomial (Polynomial ℝ)))
        (1 : Matrix (Fin 3) (Fin 3) (Polynomial (Polynomial ℝ)))).reindex
        finSumFinEquiv finSumFinEquiv := by
    ext i j
    obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
    cases i' <;> cases j' <;> simp [padZero3, padId3, Matrix.one_apply]
  rw [hmat, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- **MAIN THEOREM — All-Degree (`d ≥ 1`), All-`n`, Arbitrary-Rank Three-Block Non-Pólya–Schur `RR₂`
(Determinantal Three-Set Lower-Cutoff Negative Correlation + Full `PF₂` Cube `[0, 1]³`)**:
For ANY degree `d`, ANY number of blocks `n`, ANY `X : Fin n → Matrix (Fin d) (Fin d) ℝ`
(encoding arbitrary `d × d` PSD matrices `A_j = X_jᵀ X_j`), ANY blocks `u, v, r₁, r₂, r₃`,
ANY surviving background subset `S : Finset (Fin n)`, and ANY weights `α₁, α₂, α₃ ∈ [0, 1]`
(including the simultaneous three-set lower cutoff `|T ∩ R₁| ≥ 1 ∧ |T ∩ R₂| ≥ 1 ∧ |T ∩ R₃| ≥ 1`
at `α₁ = α₂ = α₃ = 0`), the bivariate generating polynomial `P_{α₁, α₂, α₃}(x, y)` satisfies the
`RR₂` inequality `[x⁰ y⁰] P * [x¹ y¹] P ≤ [x¹ y⁰] P * [x⁰ y¹] P`. -/
theorem det_all_deg_three_blocks_lower_cutoff_rr2 {d n : ℕ}
    (X : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (u v r₁ r₂ r₃ : Fin n) (S : Finset (Fin n))
    {α₁ α₂ α₃ : ℝ}
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1)
    (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hα₃0 : 0 ≤ α₃) (hα₃1 : α₃ ≤ 1) :
    let Au := (X u)ᵀ * X u
    let Av := (X v)ᵀ * X v
    let E₁ := (X r₁)ᵀ * X r₁
    let E₂ := (X r₂)ᵀ * X r₂
    let E₃ := (X r₃)ᵀ * X r₃
    let B := ∑ k ∈ S, (X k)ᵀ * X k
    let c₁ := 1 - α₁
    let c₂ := 1 - α₂
    let c₃ := 1 - α₃
    let P := (detBivar (B + E₁ + E₂ + E₃) Au Av
            - Polynomial.C (Polynomial.C c₁) * detBivar (B + E₂ + E₃) Au Av
            - Polynomial.C (Polynomial.C c₂) * detBivar (B + E₁ + E₃) Au Av
            + Polynomial.C (Polynomial.C (c₁ * c₂)) * detBivar (B + E₃) Au Av)
           - Polynomial.C (Polynomial.C c₃) *
             (detBivar (B + E₁ + E₂) Au Av
            - Polynomial.C (Polynomial.C c₁) * detBivar (B + E₂) Au Av
            - Polynomial.C (Polynomial.C c₂) * detBivar (B + E₁) Au Av
            + Polynomial.C (Polynomial.C (c₁ * c₂)) * detBivar B Au Av)
    bivarCoeff P 0 0 * bivarCoeff P 1 1 ≤ bivarCoeff P 1 0 * bivarCoeff P 0 1 := by
  intro Au Av E₁ E₂ E₃ B c₁ c₂ c₃ P
  let X' : Fin (n + 1) → Matrix (Fin ((d + 2) + 1)) (Fin ((d + 2) + 1)) ℝ :=
    Fin.lastCases (padId3 d) (fun k => padZero3 (X k))
  let S' : Finset (Fin (n + 1)) := insert (Fin.last n) (S.map Fin.castSuccEmb)
  have hge3 := det_three_blocks_lower_cutoff_rr2_ge3 (m := d + 2) (by omega)
    X' u.castSucc v.castSucc r₁.castSucc r₂.castSucc r₃.castSucc S'
    hα₁0 hα₁1 hα₂0 hα₂1 hα₃0 hα₃1
  dsimp only at hge3
  have hXu : (X' u.castSucc)ᵀ * X' u.castSucc = padZero3 Au := by
    simp [X', Au, padZero3_transpose_mul_self]
  have hXv : (X' v.castSucc)ᵀ * X' v.castSucc = padZero3 Av := by
    simp [X', Av, padZero3_transpose_mul_self]
  have hXr1 : (X' r₁.castSucc)ᵀ * X' r₁.castSucc = padZero3 E₁ := by
    simp [X', E₁, padZero3_transpose_mul_self]
  have hXr2 : (X' r₂.castSucc)ᵀ * X' r₂.castSucc = padZero3 E₂ := by
    simp [X', E₂, padZero3_transpose_mul_self]
  have hXr3 : (X' r₃.castSucc)ᵀ * X' r₃.castSucc = padZero3 E₃ := by
    simp [X', E₃, padZero3_transpose_mul_self]
  have hB' : ∑ k ∈ S', (X' k)ᵀ * X' k = padZero3 B + padId3 d := by
    have hnotmem : Fin.last n ∉ S.map Fin.castSuccEmb := by
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      exact fun k _ => Fin.castSucc_ne_last k
    rw [Finset.sum_insert hnotmem, Finset.sum_map]
    have hlast : (X' (Fin.last n))ᵀ * X' (Fin.last n) = padId3 d := by
      simp [X', padId3_transpose_mul_self]
    have hsum : ∑ k ∈ S, (X' k.castSucc)ᵀ * X' k.castSucc = padZero3 B := by
      dsimp only [B]
      have hpad_sum : ∀ T : Finset (Fin n), ∑ k ∈ T, padZero3 ((X k)ᵀ * X k) = padZero3 (∑ k ∈ T, (X k)ᵀ * X k) := by
        intro T
        induction T using Finset.cons_induction with
        | empty => simp [padZero3]
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ih, padZero3_add]
      rw [← hpad_sum]
      exact Finset.sum_congr rfl fun k _ => by simp [X', padZero3_transpose_mul_self]
    simp only [Fin.castSuccEmb_apply]
    rw [hlast, hsum]; exact add_comm _ _
  rw [hXu, hXv, hXr1, hXr2, hXr3, hB'] at hge3
  have hdb : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      detBivar (padZero3 M + padId3 d) (padZero3 Au) (padZero3 Av) = detBivar M Au Av :=
    fun M => detBivar_pad3 M Au Av
  have ha1 : padZero3 B + padId3 d + padZero3 E₁ + padZero3 E₂ + padZero3 E₃ =
      padZero3 (B + E₁ + E₂ + E₃) + padId3 d := by simp only [padZero3_add]; abel
  have ha2 : padZero3 B + padId3 d + padZero3 E₂ + padZero3 E₃ =
      padZero3 (B + E₂ + E₃) + padId3 d := by simp only [padZero3_add]; abel
  have ha3 : padZero3 B + padId3 d + padZero3 E₁ + padZero3 E₃ =
      padZero3 (B + E₁ + E₃) + padId3 d := by simp only [padZero3_add]; abel
  have ha4 : padZero3 B + padId3 d + padZero3 E₃ =
      padZero3 (B + E₃) + padId3 d := by simp only [padZero3_add]; abel
  have ha5 : padZero3 B + padId3 d + padZero3 E₁ + padZero3 E₂ =
      padZero3 (B + E₁ + E₂) + padId3 d := by simp only [padZero3_add]; abel
  have ha6 : padZero3 B + padId3 d + padZero3 E₂ =
      padZero3 (B + E₂) + padId3 d := by simp only [padZero3_add]; abel
  have ha7 : padZero3 B + padId3 d + padZero3 E₁ =
      padZero3 (B + E₁) + padId3 d := by simp only [padZero3_add]; abel
  rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7, hdb, hdb, hdb, hdb, hdb, hdb, hdb, hdb] at hge3
  exact hge3

/-- **Corollary (Determinantal Three-Set Lower-Cutoff Negative Correlation — `α₁ = α₂ = α₃ = 0`)**:
Exact three-set counterpart of `dpp_goldman_theorem3` (#216): for ANY degree `d`, ANY number of
blocks `n`, ANY `X : Fin n → Matrix (Fin d) (Fin d) ℝ`, ANY blocks `u, v, r₁, r₂, r₃`, and ANY
surviving background `S : Finset (Fin n)`, the three-set lower-cutoff bivariate polynomial
`P(x, y) := ∑_{I ⊆ {1, 2, 3}} (-1)^{3 - |I|} det(x A_u + y A_v + B + ∑_{i ∈ I} A_{r_i})`
satisfies `[x⁰ y⁰] P * [x¹ y¹] P ≤ [x¹ y⁰] P * [x⁰ y¹] P`. -/
theorem dpp_goldman_three_sets {d n : ℕ}
    (X : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (u v r₁ r₂ r₃ : Fin n) (S : Finset (Fin n)) :
    let Au := (X u)ᵀ * X u
    let Av := (X v)ᵀ * X v
    let E₁ := (X r₁)ᵀ * X r₁
    let E₂ := (X r₂)ᵀ * X r₂
    let E₃ := (X r₃)ᵀ * X r₃
    let B := ∑ k ∈ S, (X k)ᵀ * X k
    let P := (detBivar (B + E₁ + E₂ + E₃) Au Av
            - detBivar (B + E₂ + E₃) Au Av
            - detBivar (B + E₁ + E₃) Au Av
            + detBivar (B + E₃) Au Av)
           - (detBivar (B + E₁ + E₂) Au Av
            - detBivar (B + E₂) Au Av
            - detBivar (B + E₁) Au Av
            + detBivar B Au Av)
    bivarCoeff P 0 0 * bivarCoeff P 1 1 ≤ bivarCoeff P 1 0 * bivarCoeff P 0 1 := by
  have h := det_all_deg_three_blocks_lower_cutoff_rr2 X u v r₁ r₂ r₃ S
    (α₁ := 0) (α₂ := 0) (α₃ := 0) le_rfl zero_le_one le_rfl zero_le_one le_rfl zero_le_one
  simpa using h

end IntervalUrns.DetGoldmanThreeBlocksAllDeg
