import research.IntervalUrns.DetAllDegJacobiDefect

/-!
# Corollaries, Examples, and Frontier Applications of the All-Degree Jacobi-Defect Identity

This module derives concrete mathematical corollaries, sharp counterexamples, and applications
to classical determinantal/combinatorial models from `DetAllDegJacobiDefect.lean`:

1. **`gram2_inv_det_eq_sq`** (aliased as `burton_pemantle_transfer_current` for backward compatibility):
   The `2 × 2` Gram determinant expansion `(xᵀ B⁻¹ x)(yᵀ B⁻¹ y) - det G(B⁻¹; x, y) = (xᵀ B⁻¹ y)²`
   for symmetric PD `B ≻ 0` (the algebraic step that, combined with the Burton–Pemantle (1993)
   transfer-current theorem, yields unconditioned negative correlation).
2. **`dpp_lower_cutoff_neg_corr`**: New basis-free proof (with explicit closed-form gap) of
   **Goldman's Theorem 1** (André Goldman, arXiv:2005.12824, 2020/2023) on non-Pólya–Schur
   subset-conditioned pairwise negative correlation for linear matroids, spanning trees, and DPPs:
   conditioning a random basis / spanning tree `B` on `|B ∩ R| ≥ 1` (by complementation,
   `R ⊄ Bᶜ`; note `0 < α < 1` reduces to `α = 0` one dimension up for measures) preserves
   pairwise negative correlation `P(e, f) ≤ P(e) P(f)` for every pair of elements `e, f ∉ R`.
3. **`det_all_deg_phase_transition_exact`** & **`det_all_deg_phase_transition_counterexample`**:
   Sharp phase transition at `α = 1` in **every** dimension `d ≥ 2`: for `B = E = I_d` and
   orthogonal rank-1 probes `e₀, e₁`, the SOS defect is identically `(1 - α) * 2^(d - 2)`,
   which is `≥ 0` for all `α ≤ 1` and strictly `< 0` for every `α > 1`.
4. **`non_polya_schur_lower_cutoff_witness`**: Explicit complex upper-half-plane root
   `(x, y, z) ∈ ℍ³` of `Q(x, y, z) = (x + y + z)³ - (x + y)³`, proving that the lower-cutoff
   conditioning `B₂ ≥ 1` genuinely destroys real stability even for `det(x I₃ + y I₃ + z I₃)`.
5. **`det_all_deg_compound2_id`**: Basis-free `2`-nd compound-matrix / exterior-power identity
   for arbitrary invertible `d × d` matrices `A, B`.
-/

namespace IntervalUrns.DetAllDegApplications

open scoped Matrix BigOperators
open IntervalUrns.DetAllDegJacobiDefect

/-! ## 1. `2 × 2` Inverse-Gram Determinant Identity (`α = 1` Specialization) -/

/-- **`2 × 2` Inverse-Gram Determinant Identity (`α = 1` specialization)**:
For any symmetric positive definite `B ≻ 0` and any vectors `x, y ∈ ℝ^d`,
`(xᵀ B⁻¹ x)(yᵀ B⁻¹ y) - det G(B⁻¹; x, y) = (xᵀ B⁻¹ y)² ≥ 0`.
(Combined with the Burton–Pemantle (1993) transfer-current theorem identifying the spanning-tree
measure as determinantal with kernel `B⁻¹`, this gives unconditioned negative correlation.) -/
theorem gram2_inv_det_eq_sq {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : IsSymPD B) (x y : Fin d → ℝ) :
    (x ⬝ᵥ (B⁻¹ *ᵥ x)) * (y ⬝ᵥ (B⁻¹ *ᵥ y)) - (gram2 B⁻¹ x y).det =
      (x ⬝ᵥ (B⁻¹ *ᵥ y)) ^ 2 := by
  have hsym : B⁻¹.transpose = B⁻¹ := (isSymPD_inv_psd hB).1
  have hxy : x ⬝ᵥ (B⁻¹ *ᵥ y) = y ⬝ᵥ (B⁻¹ *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]
  rw [gram2_det, ← hxy]
  ring

/-- Backward-compatible alias for `gram2_inv_det_eq_sq`. -/
theorem burton_pemantle_transfer_current {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : IsSymPD B) (x y : Fin d → ℝ) :
    (x ⬝ᵥ (B⁻¹ *ᵥ x)) * (y ⬝ᵥ (B⁻¹ *ᵥ y)) - (gram2 B⁻¹ x y).det =
      (x ⬝ᵥ (B⁻¹ *ᵥ y)) ^ 2 :=
  gram2_inv_det_eq_sq hB x y

/-! ## 2. Linear Matroids, Spanning Trees & DPPs: Non-Pólya–Schur Lower-Cutoff Negative Correlation -/

/-- Rank-1 PSD matrix `v vᵀ` built from a vector `v : Fin d → ℝ`. -/
def rank1Mat {d : ℕ} (v : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => v i * v j

/-- `rank1Mat v` factors as `Xᵀ * X` for the matrix `X` with first row `v` and all other rows `0`
(for `d ≥ 1`, i.e., `NeZero d`). -/
def rank1Factor {d : ℕ} [NeZero d] (v : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => if i = 0 then v j else 0

lemma rank1Factor_transpose_mul_self {d : ℕ} [NeZero d] (v : Fin d → ℝ) :
    (rank1Factor v).transpose * rank1Factor v = rank1Mat v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rank1Factor, rank1Mat, Matrix.of_apply]
  rw [Finset.sum_eq_single (0 : Fin d)]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma isSymPSD_rank1Mat {d : ℕ} (v : Fin d → ℝ) : IsSymPSD (rank1Mat v) := by
  refine ⟨by ext i j; simp [rank1Mat, mul_comm], fun w => ?_⟩
  have h : w ⬝ᵥ (rank1Mat v *ᵥ w) = (v ⬝ᵥ w) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, rank1Mat, Matrix.of_apply, sq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  exact sq_nonneg _

/-- **Non-Pólya–Schur Subset-Conditioned Negative Correlation for Linear Matroids,
Spanning Trees (Kirchhoff's Matrix-Tree Theorem), and Determinantal Point Processes**:

Let `v : Fin m → (Fin d → ℝ)` be any collection of `m` vectors in `ℝ^d` (e.g., columns of a
linear matroid representation, or weighted edge incidence vectors `√w_e b_e` of a graph `G`
on `d + 1` vertices). Fix any two elements `e, f : Fin m`, any conditioning subset
`R : Finset (Fin m)` (e.g., a cutset or edge-block of arbitrary size), and any background
subset `S : Finset (Fin m)` (typically `Finset.univ \ ({e, f} ∪ R)`).

Let `A_e = v_e v_eᵀ`, `A_f = v_f v_fᵀ`, `E = ∑ r ∈ R, v_r v_rᵀ`, `B = ∑ k ∈ S, v_k v_kᵀ`.
For any `α ≤ 1` (in particular `α = 0`, which conditions a random basis / spanning tree `T`
on the **non-Pólya–Schur event `|T ∩ R| ≥ 1`**), the bivariate generating polynomial
`P_α(x, y) := det(x A_e + y A_f + B + E) - (1 - α) det(x A_e + y A_f + B)`
satisfies:
1. `p₀₀ * p₁₁ ≤ p₁₀ * p₀₁` (`RR₂`), and
2. `p₁₁ * (p₀₀ + p₁₀ + p₀₁ + p₁₁) ≤ (p₁₀ + p₁₁) * (p₀₁ + p₁₁)`,
   i.e., **pairwise negative correlation** `ℙ(e ∈ T, f ∈ T | |T ∩ R| ≥ 1) ≤ ℙ(e ∈ T | |T ∩ R| ≥ 1) · ℙ(f ∈ T | |T ∩ R| ≥ 1)`! -/
theorem dpp_lower_cutoff_neg_corr {d m : ℕ} [NeZero d]
    (v : Fin m → (Fin d → ℝ)) (e f : Fin m) (R S : Finset (Fin m))
    {α : ℝ} (hα : α ≤ 1) :
    let Ae := rank1Mat (v e)
    let Af := rank1Mat (v f)
    let E := ∑ r ∈ R, rank1Mat (v r)
    let B := ∑ k ∈ S, rank1Mat (v k)
    let P_α := detBivar (B + E) Ae Af - Polynomial.C (Polynomial.C (1 - α)) * detBivar B Ae Af
    let p00 := bivarCoeff P_α 0 0
    let p10 := bivarCoeff P_α 1 0
    let p01 := bivarCoeff P_α 0 1
    let p11 := bivarCoeff P_α 1 1
    p00 * p11 ≤ p10 * p01 ∧ p11 * (p00 + p10 + p01 + p11) ≤ (p10 + p11) * (p01 + p11) := by
  intro Ae Af E B P_α p00 p10 p01 p11
  have hrr2 : p00 * p11 ≤ p10 * p01 := by
    have hE : IsSymPSD E := isSymPSD_sum R _ fun r _ => isSymPSD_rank1Mat (v r)
    have hB : IsSymPSD B := isSymPSD_sum S _ fun k _ => isSymPSD_rank1Mat (v k)
    -- Apply the same `B + ε • 1` perturbation + `det_all_deg_matrix_rr2` via `rank1Factor`!
    let P_eps (ε : ℝ) : Polynomial (Polynomial ℝ) :=
      detBivar (B + ε • (1 : Matrix (Fin d) (Fin d) ℝ) + E) Ae Af -
        Polynomial.C (Polynomial.C (1 - α)) *
          detBivar (B + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) Ae Af
    have hcoeff_eps (ε : ℝ) (i j : ℕ) :
        bivarCoeff (P_eps ε) i j =
        bivarCoeff (detBivar ((B + E) + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) Ae Af) i j -
          (1 - α) * bivarCoeff (detBivar (B + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) Ae Af) i j := by
      have hcomm : B + ε • (1 : Matrix (Fin d) (Fin d) ℝ) + E = (B + E) + ε • 1 := by abel
      simp only [P_eps, hcomm, bivarCoeff, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hcont (i j : ℕ) : Continuous (fun ε : ℝ => bivarCoeff (P_eps ε) i j) := by
      simp_rw [hcoeff_eps]
      exact (continuous_bivarCoeff_detBivar (B + E) Ae Af i j).sub
        (continuous_const.mul (continuous_bivarCoeff_detBivar B Ae Af i j))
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
      have hBeq := detBivar_coeffs_of_isUnit (B + ε • 1) Ae Af hBunit
      have hAeq := detBivar_coeffs_of_isUnit (B + ε • 1 + E) Ae Af hAunit
      have hsub (i j : ℕ) : bivarCoeff (P_eps ε) i j =
          bivarCoeff (detBivar (B + ε • 1 + E) Ae Af) i j -
          (1 - α) * bivarCoeff (detBivar (B + ε • 1) Ae Af) i j := by
        simp only [P_eps, bivarCoeff, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rw [hsub 0 0, hsub 1 1, hsub 1 0, hsub 0 1,
          hAeq.1, hAeq.2.1, hAeq.2.2.1, hAeq.2.2.2,
          hBeq.1, hBeq.2.1, hBeq.2.2.1, hBeq.2.2.2]
      have hrr2' := det_all_deg_matrix_rr2 hBε hE hα (rank1Factor (v e)) (rank1Factor (v f))
      dsimp only at hrr2'
      rw [rank1Factor_transpose_mul_self (v e), rank1Factor_transpose_mul_self (v f)] at hrr2'
      have hmul : ∀ x y z : ℝ, x * (y * z) = x * y * z := fun x y z => (mul_assoc x y z).symm
      rw [hmul (1 - α), hmul (1 - α), hmul (1 - α)]
      exact hrr2'
    have hlim := le_of_tendsto_of_tendsto hL hR hev
    have hP0 : P_eps 0 = P_α := by
      dsimp only [P_eps, P_α]; simp only [zero_smul, add_zero]
    rw [hP0] at hlim
    exact hlim
  exact ⟨hrr2, by linarith⟩

/-! ## 3. Sharp Phase Transition at `α = 1` in Every Dimension `d ≥ 2` -/

/-- **Exact All-Degree (`d ≥ 2`) Phase-Transition Evaluation**:
For `B = I_d`, `E = I_d` (`A = 2 • I_d`) and orthogonal standard basis vectors `e₀, e₁ : Fin d → ℝ`,
the SOS defect in `det_all_deg_basis_free_sos_id` equals `(1 - α) * (2 : ℝ) ^ (d - 2)`! -/
theorem det_all_deg_phase_transition_exact {d : ℕ} (hd : 2 ≤ d) (α : ℝ) :
    let B : Matrix (Fin d) (Fin d) ℝ := 1
    let E : Matrix (Fin d) (Fin d) ℝ := 1
    let A := B + E
    let c := 1 - α
    let W := A.det • A⁻¹ - (c * B.det) • B⁻¹
    let e0 : Fin d → ℝ := Pi.single ⟨0, by omega⟩ 1
    let e1 : Fin d → ℝ := Pi.single ⟨1, by omega⟩ 1
    (e0 ⬝ᵥ (W *ᵥ e0)) * (e1 ⬝ᵥ (W *ᵥ e1)) -
      (A.det - c * B.det) * (A.det * (gram2 A⁻¹ e0 e1).det - c * B.det * (gram2 B⁻¹ e0 e1).det) =
    (1 - α) * (2 : ℝ) ^ (d - 2) := by
  intro B E A c W e0 e1
  have hB : IsSymPD B := by
    refine ⟨Matrix.transpose_one, fun v hv => ?_⟩
    rw [Matrix.one_mulVec]
    have hex : ∃ i : Fin d, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg (v i)) ⟨i₀, Finset.mem_univ _, mul_self_pos.mpr hi₀⟩
  have hE : IsSymPSD E := ⟨Matrix.transpose_one, fun v => by
    rw [Matrix.one_mulVec]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)⟩
  have hid := det_all_deg_basis_free_sos_id hB hE α e0 e1
  dsimp only at hid
  change (e0 ⬝ᵥ (W *ᵥ e0)) * (e1 ⬝ᵥ (W *ᵥ e1)) -
      (A.det - c * B.det) * (A.det * (gram2 A⁻¹ e0 e1).det - c * B.det * (gram2 B⁻¹ e0 e1).det) = _
  rw [hid]
  have hA_eq : A = (2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j; simp [A, B, E]; ring
  have hAdet : A.det = (2 : ℝ) ^ d := by
    rw [hA_eq, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  have hBdet : B.det = 1 := Matrix.det_one
  have hBinv : B⁻¹ = 1 := by
    calc B⁻¹ = B⁻¹ * B := by simp [B]
      _ = 1 := Matrix.nonsing_inv_mul B (by simp [B])
  have hAinv : A⁻¹ = ((1 / 2 : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have hmul : A * (((1 / 2 : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
      rw [hA_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
    have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (by rw [hAdet]; positivity)
    calc A⁻¹ = A⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = A⁻¹ * (A * ((1 / 2 : ℝ) • 1)) := by rw [hmul]
      _ = (A⁻¹ * A) * ((1 / 2 : ℝ) • 1) := (Matrix.mul_assoc _ _ _).symm
      _ = (1 / 2 : ℝ) • 1 := by rw [Matrix.nonsing_inv_mul A hunit, Matrix.one_mul]
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp
  have he0e0 : e0 ⬝ᵥ e0 = 1 := by simp [e0]
  have he1e1 : e1 ⬝ᵥ e1 = 1 := by simp [e1]
  have he0e1 : e0 ⬝ᵥ e1 = 0 := by simp [e0, e1, dotProduct, Pi.single_apply, h01]
  have he1e0 : e1 ⬝ᵥ e0 = 0 := by rw [dotProduct_comm, he0e1]
  have hWe1 : e0 ⬝ᵥ (W *ᵥ e1) = 0 := by
    dsimp only [W]
    rw [hAinv, hBinv, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
        dotProduct_smul, dotProduct_smul, he0e1]
    simp
  have hdiff : B⁻¹ - A⁻¹ = ((1 / 2 : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [hBinv, hAinv]; ext i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
  have hgram : (gram2 (B⁻¹ - A⁻¹) e0 e1).det = 1 / 4 := by
    rw [hdiff, gram2_det]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      he0e0, he1e1, he0e1, he1e0]
    norm_num
  rw [hWe1, hgram, hAdet, hBdet]
  have hpow : (2 : ℝ) ^ d * (1 / 4 : ℝ) = (2 : ℝ) ^ (d - 2) := by
    have hd2 : d = (d - 2) + 2 := by omega
    conv_lhs => rw [hd2]
    rw [pow_add]
    ring
  linarith [congrArg (fun t => (1 - α) * t) hpow]

/-- **Sharp Counterexample for `α > 1` in Every Dimension `d ≥ 2`**:
For every `d ≥ 2` and every `α > 1`, the lower-cutoff `RR₂` inequality fails strictly! -/
theorem det_all_deg_phase_transition_counterexample {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : 1 < α) :
    let B : Matrix (Fin d) (Fin d) ℝ := 1
    let E : Matrix (Fin d) (Fin d) ℝ := 1
    let A := B + E
    let c := 1 - α
    let W := A.det • A⁻¹ - (c * B.det) • B⁻¹
    let e0 : Fin d → ℝ := Pi.single ⟨0, by omega⟩ 1
    let e1 : Fin d → ℝ := Pi.single ⟨1, by omega⟩ 1
    (e0 ⬝ᵥ (W *ᵥ e0)) * (e1 ⬝ᵥ (W *ᵥ e1)) <
      (A.det - c * B.det) * (A.det * (gram2 A⁻¹ e0 e1).det - c * B.det * (gram2 B⁻¹ e0 e1).det) := by
  have hex := det_all_deg_phase_transition_exact hd α
  dsimp only at hex ⊢
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (d - 2) := by positivity
  have hneg : (1 - α) * (2 : ℝ) ^ (d - 2) < 0 := mul_neg_of_neg_of_pos (by linarith) hpos
  linarith

/-! ## 4. Explicit Proof That `B_{r₀} ≥ 1` Destroys Real Stability at Degree 3 -/

/-- **Non-Pólya–Schur Barrier Witness**:
For the real-stable PSD determinantal cubic `P(x, y, z) = (x + y + z)³ = det(x I₃ + y I₃ + z I₃)`,
conditioning on `B₂ ≥ 1` produces `Q(x, y, z) = (x + y + z)³ - (x + y)³`, which vanishes at an
explicit point `(x, y, z) ∈ ℍ³` with all three imaginary parts strictly positive!
Thus `B₂ ≥ 1` genuinely breaks real stability, even though `det_all_deg_lower_cutoff_rr2`
(and `det3_interval_cna`) prove it preserves `RR₂` and full interval-report CNA. -/
theorem non_polya_schur_lower_cutoff_witness :
    ∃ x y z : ℂ, 0 < x.im ∧ 0 < y.im ∧ 0 < z.im ∧ (x + y + z) ^ 3 - (x + y) ^ 3 = 0 := by
  let t : ℂ := ⟨1, 1 / 2⟩
  let r : ℂ := ⟨-3, Real.sqrt 3⟩
  refine ⟨t, t, t * r, ?_, ?_, ?_, ?_⟩
  · simp [t]
  · simp [t]
  · have hsqrt : (3 / 2 : ℝ) < Real.sqrt 3 := by
      rw [show (3 / 2 : ℝ) = Real.sqrt (9 / 4) by
        rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simp only [Complex.mul_im, t, r]
    linarith
  · have hr : r ^ 2 + 6 * r + 12 = 0 := by
      apply Complex.ext
      · simp only [r, sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_re, Complex.re_ofNat, Complex.im_ofNat]
        have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        linarith
      · simp only [r, sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_im, Complex.re_ofNat, Complex.im_ofNat]
        ring
    have hfac : (t + t + t * r) ^ 3 - (t + t) ^ 3 = t ^ 3 * r * (r ^ 2 + 6 * r + 12) := by ring
    rw [hfac, hr, mul_zero]

/-! ## 5. Universal All-Degree `2`-nd Compound-Matrix / Exterior-Power Identity -/

/-- The `(i₁, i₂; j₁, j₂)` minor of a `d × d` matrix `M`: `M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁`. -/
def minor2 {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (i₁ i₂ j₁ j₂ : Fin d) : ℝ :=
  M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁

/-- **Universal All-Degree `2`-nd Compound-Matrix Identity**:
For ANY `d`, ANY invertible `A, B : Matrix (Fin d) (Fin d) ℝ`, ANY `c : ℝ`, and ANY
`i₁, i₂, j₁, j₂ : Fin d`, letting `W := A.det • A⁻¹ - (c * B.det) • B⁻¹`:
`Λ²(W) - (det A - c det B) * (det A * Λ²(A⁻¹) - c det B * Λ²(B⁻¹)) = c * det A * det B * Λ²(B⁻¹ - A⁻¹)`. -/
theorem det_all_deg_compound2_id {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (i₁ i₂ j₁ j₂ : Fin d) :
    let W := A.det • A⁻¹ - (c * B.det) • B⁻¹
    minor2 W i₁ i₂ j₁ j₂ -
      (A.det - c * B.det) * (A.det * minor2 A⁻¹ i₁ i₂ j₁ j₂ - c * B.det * minor2 B⁻¹ i₁ i₂ j₁ j₂) =
    c * A.det * B.det * minor2 (B⁻¹ - A⁻¹) i₁ i₂ j₁ j₂ := by
  intro W
  simp only [W, minor2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end IntervalUrns.DetAllDegApplications
