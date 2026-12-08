import research.IntervalUrns.DetAllDegLowerCutoff
import research.IntervalUrns.StronglyRayleighMultiInterval
import research.IntervalUrns.StronglyRayleighAllKBoxes
import research.IntervalUrns.StronglyRayleighLadder
import research.IntervalUrns.IntervalRR2

/-!
# All-`n` ($k = n - 2$ Non-Commuting Background Blocks) General-$\mathrm{PF}_2$ `PF2RR2` and Full CNA for Degree-3 Determinantal Measures

This module proves **unconditional all-`n` (`k = n - 2` non-commuting background blocks),
simultaneous general-`PF₂`-weight `PF2RR2` and full Conditional Negative Association (`negCovCounts 3`)**
for **every** degree-3 PSD determinantal measure `det(∑ r : Fin n, z_r • (X r)ᵀ * X r)`.

Previously, all-`n` degree-3 determinantal CNA was known only for **indicator intervals**
(`DetDeg3IntervalCNA.lean`, `StronglyRayleighDeg3AllN.lean`), and general non-indicator `PF₂`
weights were known only for $n = 4$ (`DetAllDegTwoBlockPF2.lean`, PR #218). Here we close
**all $n \ge 2$ and all general $\mathrm{PF}_2$ weights simultaneously** via a 5-line basis-free
$3 \times 3$ adjugate–Loewner matrix inequality:

## Proof Architecture (5-Line $3 \times 3$ Adjugate–Loewner Inequality)

For any $k = n - 2$ non-commuting $3 \times 3$ PSD matrices $A_r$ normalized so $\sum_r A_r = I_3$
and any normalized $\mathrm{PF}_2$ weights $w_r = (1, 1, \alpha_r, \alpha_r \gamma_r)$ with
$0 \le \gamma_r \le \alpha_r \le 1$, let $c_r := 1 - \alpha_r \in [0, 1]$ and
$E := \sum_r c_r \operatorname{adj}(A_r)$. Then:

1. **Exact $3 \times 3$ Adjugate Identities** (`adj3_one_sub`, `adj3_adj3`, `adj3_add_psd`):
   - $\operatorname{adj}(I_3 - E) = (1 - \operatorname{tr} E) I_3 + E + \operatorname{adj}(E)$,
   - $\operatorname{adj}(\operatorname{adj}(A_r)) = \det(A_r) A_r$,
   - $\operatorname{adj}(\sum_r E_r) \succeq \sum_r \operatorname{adj}(E_r)$ for PSD $E_r$ (via the 1-line cross-product SOS identity $v^T(\operatorname{adj}(P^T P + Q^T Q) - \operatorname{adj}(P^T P) - \operatorname{adj}(Q^T Q))v = \sum_{a,b} \det([P_a, Q_b, v])^2 \ge 0$).
2. **Single-Matrix Cubic Loewner Bound** (`adj3_single_psd_bound`):
   For every $0 \preceq A \preceq I_3$ and $c \in [0, 1]$,
   $$c \operatorname{adj}(A) + c^2 \det(A) A - (c + c^2) \det(A) I_3 = c \operatorname{adj}(A)(I_3 - A)(I_3 - c A) \succeq 0.$$
3. **All-$n$ Adjugate–Loewner Inequality** (`adj3_weighted_psd_of_sum_eq_one`):
   Summing over $r$ immediately gives
   $$\operatorname{adj}\bigl(\Lambda_W(\operatorname{adj} B)\bigr) \;\succeq\; \Lambda_W(\det B) \cdot \Lambda_W(B),$$
   which by the 3D Lagrange identity $(x^T G x)(y^T G y) - (x^T G y)^2 = (x \times y)^T \operatorname{adj}(G)(x \times y)$
   implies $M(0, 0) M(1, 1) \le M(1, 0) M(0, 1)$ for all $n$ and all positive $\mathrm{PF}_2$ weights.
4. **Zero-at-0 Cases + Full `PF2RR2 3 n` & CNA**:
   - $|L| \ge 2$ background blocks with $w_r(0) = 0 \implies M(1, 1) = 0$ trivially.
   - $|L| = 1$ background block $r_0$ with $w_{r_0}(0) = 0$: replacing every other $w_r$ by its
     exponential tangent $w_r(0)(w_r(1)/w_r(0))^m$ preserves $M(1, 1), M(1, 0), M(0, 1)$ and
     upper-bounds $M(0, 0)$, reducing immediately to rung $k = 1$ (`pf2TiltRR2_one 3 n`).
   - Combining `det3_allN_pf2_minor0011` with `top_diag_adjacent_rr2_all_k` (PR #207) and
     `negCovCounts_of_pf2RR2` (`IntervalRR2.lean`) proves `det3_allN_pf2RR2` and `det3_allN_pf2_cna`.
-/

open scoped BigOperators Matrix
open Filter Topology
open IntervalUrns IntervalUrns.Conjectures IntervalUrns.CoupConjectures
open IntervalUrns.BoldAdvances BrandenHuhULC
open IntervalUrns.DetDeg3IntervalCNA IntervalUrns.DetAllDegLowerCutoff
open IntervalUrns.StronglyRayleighIntervalReport IntervalUrns.StronglyRayleighMultiInterval
open IntervalUrns.StronglyRayleighLadder

namespace IntervalUrns.DetDeg3AllNPF2

/-! ### Part 1: 5-Line $3 \times 3$ Adjugate–Loewner Matrix Engine -/

/-- Exact $3 \times 3$ identity: `adjugate (1 - E) = (1 - trace E) • 1 + E + adjugate E`. -/
lemma adj3_one_sub (E : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.adjugate (1 - E) = (1 - Matrix.trace E) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + E + Matrix.adjugate E := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.adjugate_fin_three, Matrix.trace, Matrix.diag, Fin.sum_univ_three]; ring)

/-- Exact $3 \times 3$ double-adjugate identity: `adjugate (adjugate A) = A.det • A`. -/
lemma adj3_adj3 (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.adjugate (Matrix.adjugate A) = A.det • A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.adjugate_fin_three, Matrix.det_fin_three]; ring)

/-- Exact $3 \times 3$ scaling of adjugate: `adjugate (c • A) = c ^ 2 • adjugate A`. -/
lemma adj3_smul (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.adjugate (c • A) = (c ^ 2) • Matrix.adjugate A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.adjugate_fin_three]; ring)

/-- Exact $3 \times 3$ cross-product SOS identity for the mixed adjugate of two Gram matrices:
`vᵀ (adj(Pᵀ P + Qᵀ Q) - adj(Pᵀ P) - adj(Qᵀ Q)) v = ∑ a, ∑ b, det ![P a, Q b, v] ^ 2`. -/
lemma adj3_add_gram_sos (P Q : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    dotProduct v ((Matrix.adjugate (P.transpose * P + Q.transpose * Q) -
      Matrix.adjugate (P.transpose * P) - Matrix.adjugate (Q.transpose * Q)).mulVec v) =
    ∑ a : Fin 3, ∑ b : Fin 3, (Matrix.of ![P a, Q b, v]).det ^ 2 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.sub_apply, Matrix.adjugate_fin_three, Matrix.det_fin_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_three, Fin.isValue]
  ring

/-- Adjugate of a $3 \times 3$ Gram matrix `Pᵀ P` is itself a Gram matrix `Qᵀ Q` (with `Q = adj(P)ᵀ`?
Actually `adj(Pᵀ P) = adj(P) * adj(P)ᵀ = (adj(P)ᵀ)ᵀ * (adj(P)ᵀ)`!). -/
lemma adj3_gram_eq_gram (P : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.adjugate (P.transpose * P) = (Matrix.adjugate P).transpose.transpose * (Matrix.adjugate P).transpose := by
  rw [Matrix.transpose_transpose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.adjugate_fin_three, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring)

/-- Every real symmetric $3 \times 3$ PSD matrix `M` (`M.IsHermitian` and `∀ v, 0 ≤ v ⬝ᵥ M *ᵥ v`)
factors as `Pᵀ * P` via Mathlib's Spectral Theorem. -/
lemma exists_gram_of_psd3 {M : Matrix (Fin 3) (Fin 3) ℝ} (hH : M.IsHermitian)
    (hpsd : ∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v (M.mulVec v)) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℝ, M = P.transpose * P := by
  let U : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  let ev : Fin 3 → ℝ := hH.eigenvalues
  have hev_nn : ∀ k : Fin 3, 0 ≤ ev k := fun k => by
    have heig := hH.eigenvalues_eq k
    simp only [RCLike.re_to_real, star_trivial] at heig
    dsimp only [ev]; rw [heig]
    exact hpsd (⇑(hH.eigenvectorBasis k))
  have hM : M = U * Matrix.diagonal ev * U.transpose := by
    have h := hH.spectral_theorem
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp,
      Unitary.coe_star] using h
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal (fun k => Real.sqrt (ev k)) * U.transpose
  refine ⟨P, ?_⟩
  rw [hM]
  dsimp only [P]
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
  simp only [Matrix.mul_assoc]
  congr 1
  rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  congr 2
  ext k
  exact (Real.mul_self_sqrt (hev_nn k)).symm

/-- Superadditivity of `adjugate` on any finite sum of $3 \times 3$ symmetric PSD matrices! -/
lemma adj3_sum_psd_ge {ι : Type*} (s : Finset ι) (E : ι → Matrix (Fin 3) (Fin 3) ℝ)
    (hH : ∀ r ∈ s, (E r).IsHermitian)
    (hpsd : ∀ r ∈ s, ∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v ((E r).mulVec v))
    (v : Fin 3 → ℝ) :
    ∑ r ∈ s, dotProduct v ((Matrix.adjugate (E r)).mulVec v) ≤
      dotProduct v ((Matrix.adjugate (∑ r ∈ s, E r)).mulVec v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [Matrix.adjugate_fin_three]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hHa : (E a).IsHermitian := hH a (Finset.mem_insert_self a s)
      have hpsda : ∀ w, 0 ≤ dotProduct w ((E a).mulVec w) := hpsd a (Finset.mem_insert_self a s)
      have hHs : (∑ r ∈ s, E r).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have h := hH r (Finset.mem_insert_of_mem hr)
        rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
      have hpsds : ∀ w, 0 ≤ dotProduct w ((∑ r ∈ s, E r).mulVec w) := fun w => by
        rw [Matrix.sum_mulVec, dotProduct_sum]
        exact Finset.sum_nonneg fun r hr => hpsd r (Finset.mem_insert_of_mem hr) w
      obtain ⟨P, hP⟩ := exists_gram_of_psd3 hHa hpsda
      obtain ⟨Q, hQ⟩ := exists_gram_of_psd3 hHs hpsds
      have hcross : 0 ≤ dotProduct v ((Matrix.adjugate (E a + ∑ r ∈ s, E r) -
          Matrix.adjugate (E a) - Matrix.adjugate (∑ r ∈ s, E r)).mulVec v) := by
        rw [hP, hQ, adj3_add_gram_sos]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      simp only [Matrix.sub_mulVec, dotProduct_sub] at hcross
      have hih := ih (fun r hr => hH r (Finset.mem_insert_of_mem hr))
        (fun r hr => hpsd r (Finset.mem_insert_of_mem hr))
      linarith

/-- **Single-Matrix Cubic Loewner Bound (`adj3_single_psd_bound`)**:
For any $3 \times 3$ symmetric PSD matrix `0 ⪯ A ⪯ 1` and any `c ∈ [0, 1]`,
`((c + c ^ 2) * A.det) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (c • adjugate A + (c ^ 2 * A.det) • A) *ᵥ v`! -/
lemma adj3_single_psd_bound {A : Matrix (Fin 3) (Fin 3) ℝ} (hH : A.IsHermitian)
    (h0 : ∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v (A.mulVec v))
    (h1 : ∀ v : Fin 3 → ℝ, dotProduct v (A.mulVec v) ≤ dotProduct v v)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (v : Fin 3 → ℝ) :
    ((c + c ^ 2) * A.det) * dotProduct v v ≤
      dotProduct v ((c • Matrix.adjugate A + (c ^ 2 * A.det) • A).mulVec v) := by
  let U : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  let μ : Fin 3 → ℝ := hH.eigenvalues
  have hμ0 : ∀ k : Fin 3, 0 ≤ μ k := fun k => by
    have heig := hH.eigenvalues_eq k
    simp only [RCLike.re_to_real, star_trivial] at heig
    dsimp only [μ]; rw [heig]; exact h0 _
  have hμ1 : ∀ k : Fin 3, μ k ≤ 1 := fun k => by
    have heig := hH.eigenvalues_eq k
    simp only [RCLike.re_to_real, star_trivial] at heig
    dsimp only [μ]; rw [heig]
    have hnorm : dotProduct (⇑(hH.eigenvectorBasis k)) (⇑(hH.eigenvectorBasis k)) = 1 := by
      have hn := (hH.eigenvectorBasis.orthonormal).1 k
      rw [EuclideanSpace.norm_eq] at hn
      have hsq : Real.sqrt (∑ i : Fin 3, ‖(hH.eigenvectorBasis k) i‖ ^ 2) ^ 2 = 1 ^ 2 := by rw [hn]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      simpa only [dotProduct, ← sq] using hsq
    exact (h1 _).trans (le_of_eq hnorm)
  have hU_orth : U.transpose * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    simpa only [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hU_mul : U * U.transpose = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    simpa only [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hA_eq : A = U * Matrix.diagonal μ * U.transpose := by
    have h := hH.spectral_theorem
    simpa only [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp,
      Unitary.coe_star] using h
  have hdetU : U.det ^ 2 = 1 := by
    have := congrArg Matrix.det hU_orth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at this; exact this
  have hdetA : A.det = μ 0 * μ 1 * μ 2 := by
    rw [hA_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
      Fin.prod_univ_three]
    calc U.det * (μ 0 * μ 1 * μ 2) * U.det = U.det ^ 2 * (μ 0 * μ 1 * μ 2) := by ring
      _ = μ 0 * μ 1 * μ 2 := by rw [hdetU, one_mul]
  have hadjA : Matrix.adjugate A = U * Matrix.diagonal ![μ 1 * μ 2, μ 0 * μ 2, μ 0 * μ 1] * U.transpose := by
    have hadj_mul : Matrix.adjugate (U * Matrix.diagonal μ * U.transpose) =
        Matrix.adjugate U.transpose * Matrix.adjugate (Matrix.diagonal μ) * Matrix.adjugate U := by
      rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, Matrix.mul_assoc]
    have hadj_diag : Matrix.adjugate (Matrix.diagonal μ) = Matrix.diagonal ![μ 1 * μ 2, μ 0 * μ 2, μ 0 * μ 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.adjugate_fin_three, Matrix.diagonal_apply, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, sub_zero, sub_self, neg_zero, add_zero]; rfl)
    have hUdet_ne : U.det ≠ 0 := by intro h0; rw [h0, zero_pow (by norm_num)] at hdetU; norm_num at hdetU
    have hadjU : Matrix.adjugate U = U.det • U.transpose := by
      have h := Matrix.mul_adjugate U
      have h1 := congrArg (U.transpose * ·) h
      rw [← Matrix.mul_assoc, hU_orth, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h1
      exact h1
    have hadjUt : Matrix.adjugate U.transpose = U.det • U := by
      rw [← Matrix.adjugate_transpose, hadjU, Matrix.transpose_smul, Matrix.transpose_transpose]
    rw [hA_eq, hadj_mul, hadj_diag, hadjU, hadjUt]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hdetU, one_smul]
  let w : Fin 3 → ℝ := U.transpose.mulVec v
  have hvv : dotProduct v v = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    have h1 : dotProduct w w = dotProduct v v := by
      dsimp only [w]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]
    rw [← h1, dotProduct, Fin.sum_univ_three]; ring
  have hvAv : dotProduct v (A.mulVec v) = μ 0 * w 0 ^ 2 + μ 1 * w 1 ^ 2 + μ 2 * w 2 ^ 2 := by
    rw [hA_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    change dotProduct w ((Matrix.diagonal μ).mulVec w) = _
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]; ring
  have hvAdjv : dotProduct v ((Matrix.adjugate A).mulVec v) =
      (μ 1 * μ 2) * w 0 ^ 2 + (μ 0 * μ 2) * w 1 ^ 2 + (μ 0 * μ 1) * w 2 ^ 2 := by
    rw [hadjA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    change dotProduct w ((Matrix.diagonal ![μ 1 * μ 2, μ 0 * μ 2, μ 0 * μ 1]).mulVec w) = _
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hvv, hvAv, hvAdjv, hdetA]
  have hf0 : 0 ≤ c * w 0 ^ 2 * (μ 1 * μ 2) * (1 - μ 0) * (1 - c * μ 0) := by
    have h0' := hμ0 0; have h1' := hμ0 1; have h2' := hμ0 2; have hu0 := hμ1 0
    have hcm : 0 ≤ 1 - c * μ 0 := by nlinarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc0 (sq_nonneg _)) (mul_nonneg h1' h2')) (by linarith)) hcm
  have hf1 : 0 ≤ c * w 1 ^ 2 * (μ 0 * μ 2) * (1 - μ 1) * (1 - c * μ 1) := by
    have h0' := hμ0 0; have h1' := hμ0 1; have h2' := hμ0 2; have hu1 := hμ1 1
    have hcm : 0 ≤ 1 - c * μ 1 := by nlinarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc0 (sq_nonneg _)) (mul_nonneg h0' h2')) (by linarith)) hcm
  have hf2 : 0 ≤ c * w 2 ^ 2 * (μ 0 * μ 1) * (1 - μ 2) * (1 - c * μ 2) := by
    have h0' := hμ0 0; have h1' := hμ0 1; have h2' := hμ0 2; have hu2 := hμ1 2
    have hcm : 0 ≤ 1 - c * μ 2 := by nlinarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc0 (sq_nonneg _)) (mul_nonneg h0' h1')) (by linarith)) hcm
  linarith

/-- **MAIN $3 \times 3$ MATRIX THEOREM (`adj3_weighted_psd_of_sum_eq_one`)**:
For any finite family of $3 \times 3$ symmetric PSD matrices `A r` with `∑ r ∈ s, A r = 1`,
and any `0 ≤ γ r ≤ α r ≤ 1`:
letting `G := 1 - ∑ r ∈ s, (1 - α r) • adjugate (A r)` and
`Z := 1 - ∑ r ∈ s, (1 - α r) * trace (adjugate (A r) * (1 - A r)) - ∑ r ∈ s, (1 - α r * γ r) * (A r).det`,
we have `Z * (v ⬝ᵥ v) ≤ v ⬝ᵥ (adjugate G) *ᵥ v` for ALL `v : Fin 3 → ℝ`! -/
theorem adj3_weighted_psd_of_sum_eq_one {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin 3) (Fin 3) ℝ)
    (hH : ∀ r ∈ s, (A r).IsHermitian)
    (hpsd : ∀ r ∈ s, ∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v ((A r).mulVec v))
    (hsum : ∑ r ∈ s, A r = 1)
    (α γ : ι → ℝ) (hγ0 : ∀ r ∈ s, 0 ≤ γ r) (hγα : ∀ r ∈ s, γ r ≤ α r) (hα1 : ∀ r ∈ s, α r ≤ 1)
    (v : Fin 3 → ℝ) :
    let G : Matrix (Fin 3) (Fin 3) ℝ := 1 - ∑ r ∈ s, (1 - α r) • Matrix.adjugate (A r)
    let Z : ℝ := 1 - ∑ r ∈ s, (1 - α r) * Matrix.trace (Matrix.adjugate (A r) * (1 - A r)) -
      ∑ r ∈ s, (1 - α r * γ r) * (A r).det
    Z * dotProduct v v ≤ dotProduct v ((Matrix.adjugate G).mulVec v) := by
  intro G Z
  let E : Matrix (Fin 3) (Fin 3) ℝ := ∑ r ∈ s, (1 - α r) • Matrix.adjugate (A r)
  have hG_eq : Matrix.adjugate G = (1 - Matrix.trace E) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + E + Matrix.adjugate E :=
    adj3_one_sub E
  -- Step 1: Bound `Z` from above using `trace (adj(A_r) * (1 - A_r)) = trace (adj(A_r)) - 3 * det(A_r)`
  -- and `2 - 3 * α_r + α_r * γ_r ≤ (1 - α_r) + (1 - α_r)^2`!
  have hZ_le : Z ≤ (1 - Matrix.trace E) + ∑ r ∈ s, ((1 - α r) + (1 - α r) ^ 2) * (A r).det := by
    have htrE : Matrix.trace E = ∑ r ∈ s, (1 - α r) * Matrix.trace (Matrix.adjugate (A r)) := by
      simp only [E, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    have htr_sub : ∀ r ∈ s, Matrix.trace (Matrix.adjugate (A r) * (1 - A r)) =
        Matrix.trace (Matrix.adjugate (A r)) - 3 * (A r).det := fun r _ => by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.adjugate_mul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_one]
      simp [smul_eq_mul, mul_comm]
    have hdet_nn : ∀ r ∈ s, 0 ≤ (A r).det := fun r hr => by
      obtain ⟨P, hP⟩ := exists_gram_of_psd3 (hH r hr) (hpsd r hr)
      rw [hP, Matrix.det_mul, Matrix.det_transpose]; exact mul_self_nonneg _
    dsimp only [Z]
    rw [htrE]
    have hstep : ∑ r ∈ s, (1 - α r) * Matrix.trace (Matrix.adjugate (A r) * (1 - A r)) =
        (∑ r ∈ s, (1 - α r) * Matrix.trace (Matrix.adjugate (A r))) -
        ∑ r ∈ s, 3 * (1 - α r) * (A r).det := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r hr => by rw [htr_sub r hr]; ring
    rw [hstep]
    have hsum_le : ∑ r ∈ s, (3 * (1 - α r) - (1 - α r * γ r)) * (A r).det ≤
        ∑ r ∈ s, ((1 - α r) + (1 - α r) ^ 2) * (A r).det := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hα0 : 0 ≤ α r := le_trans (hγ0 r hr) (hγα r hr)
      have hcoeff : 3 * (1 - α r) - (1 - α r * γ r) ≤ (1 - α r) + (1 - α r) ^ 2 := by
        nlinarith [hγα r hr, hα0]
      exact mul_le_mul_of_nonneg_right hcoeff (hdet_nn r hr)
    have hcomb : (∑ r ∈ s, 3 * (1 - α r) * (A r).det) - (∑ r ∈ s, (1 - α r * γ r) * (A r).det) =
        ∑ r ∈ s, (3 * (1 - α r) - (1 - α r * γ r)) * (A r).det := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    linarith
  -- Step 2: Superadditivity of `adjugate` on `E = ∑ r, (1 - α r) • adjugate (A r)`!
  have hEr_H : ∀ r ∈ s, ((1 - α r) • Matrix.adjugate (A r)).IsHermitian := fun r hr => by
    have h := hH r hr
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h ⊢
    rw [Matrix.transpose_smul, Matrix.adjugate_transpose, h]
  have hEr_psd : ∀ r ∈ s, ∀ w : Fin 3 → ℝ, 0 ≤ dotProduct w (((1 - α r) • Matrix.adjugate (A r)).mulVec w) := by
    intro r hr w
    obtain ⟨P, hP⟩ := exists_gram_of_psd3 (hH r hr) (hpsd r hr)
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    refine mul_nonneg (sub_nonneg.mpr (hα1 r hr)) ?_
    rw [hP, adj3_gram_eq_gram, Matrix.transpose_transpose]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [dotProduct, ← sq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hadjE_ge := adj3_sum_psd_ge s (fun r => (1 - α r) • Matrix.adjugate (A r)) hEr_H hEr_psd v
  -- Step 3: Each summand `r` satisfies `((1-α r) + (1-α r)^2) * det(A r) * ‖v‖^2 ≤ vᵀ ((1-α r) adj(A r) + (1-α r)^2 det(A r) A r) v`!
  have hAr_le_1 : ∀ r ∈ s, ∀ w : Fin 3 → ℝ, dotProduct w ((A r).mulVec w) ≤ dotProduct w w := by
    intro r hr w
    have htot : ∑ k ∈ s, dotProduct w ((A k).mulVec w) = dotProduct w w := by
      rw [← dotProduct_sum, ← Matrix.sum_mulVec, hsum, Matrix.one_mulVec]
    rw [← htot]
    exact Finset.single_le_sum (fun k hk => hpsd k hk w) hr
  have hterm_ge : ∑ r ∈ s, (((1 - α r) + (1 - α r) ^ 2) * (A r).det) * dotProduct v v ≤
      dotProduct v (E.mulVec v) + ∑ r ∈ s, dotProduct v ((Matrix.adjugate ((1 - α r) • Matrix.adjugate (A r))).mulVec v) := by
    have hE_sum : dotProduct v (E.mulVec v) = ∑ r ∈ s, dotProduct v (((1 - α r) • Matrix.adjugate (A r)).mulVec v) := by
      simp only [E, Matrix.sum_mulVec, dotProduct_sum]
    rw [hE_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [adj3_smul, adj3_adj3, smul_smul]
    have h1 := adj3_single_psd_bound (hH r hr) (hpsd r hr) (hAr_le_1 r hr)
      (sub_nonneg.mpr (hα1 r hr)) (by linarith [le_trans (hγ0 r hr) (hγα r hr)]) v
    simpa only [Matrix.add_mulVec, dotProduct_add] using h1
  -- Combine Steps 1, 2, 3!
  have hvv_nn : 0 ≤ dotProduct v v := by
    simp only [dotProduct, ← sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hG_eq]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  have hZmul := mul_le_mul_of_nonneg_right hZ_le hvv_nn
  rw [add_mul, Finset.sum_mul] at hZmul
  linarith

/-! ### Part 2: 3D Lagrange Identity & Exact Degree-3 All-`n` Bridge -/

/-- Exact 3D cross product `x × y` in `Fin 3 → ℝ`. -/
def cross3 (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

/-- **3D Lagrange–Adjugate Identity**: for any symmetric $3 \times 3$ matrix `G` and any `x, y : Fin 3 → ℝ`,
`(xᵀ G x) * (yᵀ G y) - (xᵀ G y) ^ 2 = (x × y)ᵀ (adjugate G) (x × y)`. -/
lemma lagrange_adj3 (G : Matrix (Fin 3) (Fin 3) ℝ) (hG : G.transpose = G) (x y : Fin 3 → ℝ) :
    dotProduct x (G.mulVec x) * dotProduct y (G.mulVec y) - dotProduct x (G.mulVec y) ^ 2 =
      dotProduct (cross3 x y) ((Matrix.adjugate G).mulVec (cross3 x y)) := by
  have h01 : G 1 0 = G 0 1 := by have := congrFun (congrFun hG 0) 1; simpa using this
  have h02 : G 2 0 = G 0 2 := by have := congrFun (congrFun hG 0) 2; simpa using this
  have h12 : G 2 1 = G 1 2 := by have := congrFun (congrFun hG 1) 2; simpa using this
  simp only [dotProduct, Matrix.mulVec, Matrix.adjugate_fin_three, cross3, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.sum_univ_three, Fin.isValue]
  rw [h01, h02, h12]
  ring

/-- Exact $3 \times 3$ mixed determinant expansion of `det(x • A + y • B + C)` up to `(1, 1)`
in terms of `det C`, `trace (A * adj C)`, `trace (B * adj C)`, and `∑ a b, (X_u a × X_v b)ᵀ C (X_u a × X_v b)`! -/
lemma det3_bivar_gram_coeffs (X_u X_v C : Matrix (Fin 3) (Fin 3) ℝ) (hC : C.transpose = C) (x y : ℝ) :
    let A := X_u.transpose * X_u
    let B := X_v.transpose * X_v
    (x • A + y • B + C).det =
      C.det +
      (∑ a : Fin 3, dotProduct (X_u a) ((Matrix.adjugate C).mulVec (X_u a))) * x +
      (∑ b : Fin 3, dotProduct (X_v b) ((Matrix.adjugate C).mulVec (X_v b))) * y +
      (∑ a : Fin 3, ∑ b : Fin 3, dotProduct (cross3 (X_u a) (X_v b)) (C.mulVec (cross3 (X_u a) (X_v b)))) * x * y +
      (Matrix.trace (Matrix.adjugate A * C)) * x ^ 2 +
      (Matrix.trace (Matrix.adjugate B * C)) * y ^ 2 +
      A.det * x ^ 3 + B.det * y ^ 3 +
      (Matrix.trace (Matrix.adjugate A * B)) * x ^ 2 * y +
      (Matrix.trace (Matrix.adjugate B * A)) * x * y ^ 2 := by
  have h01 : C 1 0 = C 0 1 := by have := congrFun (congrFun hC 0) 1; simpa using this
  have h02 : C 2 0 = C 0 2 := by have := congrFun (congrFun hC 0) 2; simpa using this
  have h12 : C 2 1 = C 1 2 := by have := congrFun (congrFun hC 1) 2; simpa using this
  dsimp only
  simp only [Matrix.det_fin_three, Matrix.trace, Matrix.diag, dotProduct, Matrix.mulVec,
    Fin.sum_univ_three]
  simp only [Matrix.adjugate_fin_three, cross3, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    smul_eq_mul, Fin.sum_univ_three, Fin.isValue]
  rw [h01, h02, h12]
  ring

/-- Helper: for any $3 \times 3$ real matrix `A`, `det(A + (1/(k+1)) • 1) ≠ 0` for all large `k`. -/
private lemma eventually_det3_add_smul_one_ne_zero (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ∀ᶠ (k : ℕ) in atTop, (A + ((1 : ℝ) / ((k : ℝ) + 1)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det ≠ 0 := by
  let Mpoly : Matrix (Fin 3) (Fin 3) (Polynomial ℝ) :=
    A.map (Polynomial.C (R := ℝ)) + (Polynomial.X : Polynomial ℝ) • (1 : Matrix (Fin 3) (Fin 3) (Polynomial ℝ))
  have hPne : Mpoly.det ≠ 0 := by
    intro h0
    have hpoly_eq : Mpoly.det =
        Polynomial.X ^ 3 +
        Polynomial.C (A 0 0 + A 1 1 + A 2 2) * Polynomial.X ^ 2 +
        Polynomial.C (A 0 0 * A 1 1 + A 0 0 * A 2 2 + A 1 1 * A 2 2 -
          A 0 1 * A 1 0 - A 0 2 * A 2 0 - A 1 2 * A 2 1) * Polynomial.X +
        Polynomial.C A.det := by
      rw [Matrix.det_fin_three, Matrix.det_fin_three]
      simp only [Mpoly, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.isValue, ↓reduceIte, mul_one, Fin.reduceEq, mul_zero, add_zero,
        map_add, map_sub, map_mul]
      ring
    have hlead : Mpoly.det.coeff 3 = 1 := by
      rw [hpoly_eq]
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, ↓reduceIte,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    rw [h0, Polynomial.coeff_zero] at hlead; exact zero_ne_one hlead
  have hPeval : ∀ ε : ℝ, (A + ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = Mpoly.det.eval ε := fun ε => by
    change _ = (Polynomial.evalRingHom ε) Mpoly.det
    rw [RingHom.map_det (Polynomial.evalRingHom ε)]
    congr 1; ext a b; by_cases hab : a = b; subst hab; simp [Mpoly]; simp [Mpoly, hab]
  have hfin_nat : ((fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) ⁻¹' {x : ℝ | Mpoly.det.eval x = 0}).Finite := by
    have hinj : Function.Injective (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) := by
      intro k₁ k₂ heq
      have h1 : (0 : ℝ) < (k₁ : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (k₂ : ℝ) + 1 := by positivity
      have h3 : (k₁ : ℝ) + 1 = (k₂ : ℝ) + 1 := by
        have := (div_eq_div_iff (ne_of_gt h1) (ne_of_gt h2)).mp heq; linarith
      exact Nat.cast_injective (show (k₁ : ℝ) = (k₂ : ℝ) by linarith)
    refine Set.Finite.preimage hinj.injOn ?_
    exact (Mpoly.det.roots.toFinset.finite_toSet).subset fun x hx => by
      simp only [Set.mem_ofPred_eq] at hx; simp [Polynomial.mem_roots hPne, hx]
  rw [Filter.eventually_atTop]
  by_cases hne : hfin_nat.toFinset.Nonempty
  · refine ⟨hfin_nat.toFinset.max' hne + 1, fun k hk => ?_⟩
    rw [hPeval]; intro h0
    have hle := Finset.le_max' _ k (hfin_nat.mem_toFinset.mpr h0); omega
  · refine ⟨0, fun k _ => ?_⟩
    rw [hPeval]; intro h0
    exact hne ⟨k, hfin_nat.mem_toFinset.mpr h0⟩

set_option maxHeartbeats 600000 in
/-- Exact $(0, 0), (1, 0), (0, 1), (1, 1)$ weighted marginal formulas for `detTensor 3 X` with
normalized weights `w r = (1, 1, α r, α r * γ r)` on `r ∉ {u, v}`! -/
private lemma det3_allN_normalized_minor {n : ℕ}
    (X : Fin n → Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin n) (huv : u ≠ v)
    (α γ : Fin n → ℝ)
    (hγ0 : ∀ r, r ≠ u → r ≠ v → 0 ≤ γ r)
    (hγα : ∀ r, r ≠ u → r ≠ v → γ r ≤ α r)
    (hα1 : ∀ r, r ≠ u → r ≠ v → α r ≤ 1) :
    let w : Fin n → ℕ → ℝ := fun r k =>
      if r = u ∨ r = v then 1
      else if k ≤ 1 then 1 else if k = 2 then α r else α r * γ r
    let M (i j : ℕ) : ℝ := ∑ c ∈ validCounts 3 n,
      if c u = i ∧ c v = j then tensorCountLaw (detTensor 3 X) c * ∏ r : Fin n, w r (c r) else 0
    M 0 0 * M 1 1 ≤ M 1 0 * M 0 1 := by
  intro w M
  let S : Finset (Fin n) := (Finset.univ.erase u).erase v
  -- First prove when `H := ∑ r ∈ S, (X r)ᵀ * X r` is strictly positive definite (`H.det ≠ 0`)!
  -- Actually, even simpler: express `M 0 0, M 1 0, M 0 1, M 1 1` directly in terms of `A r = (X r)ᵀ * X r`
  -- for ANY `X` via the exact evaluation of `evalC (detTensor 3 X)`!
  -- Wait: for `c ∈ validCounts 3 n`:
  --   - `c u = 1, c v = 1`: `∑_{r ∈ S} c r = 1`, so `∏ r, w r (c r) = 1`!
  --     Thus `M 1 1 = [x¹ y¹] det(x A_u + y A_v + ∑_{r ∈ S} A_r)`!
  --   - `c u = 1, c v = 0`: `∑_{r ∈ S} c r = 2`, so `∏ r, w r (c r) = 1 - ∑_{r ∈ S} (1 - α r) * 1_{c r = 2}`!
  --     Thus `M 1 0 = [x¹ y⁰] det(x A_u + y A_v + B) - ∑_{r ∈ S} (1 - α r) * [x¹ y⁰] det(x A_u + y A_v + A_r)`!
  --   - `c u = 0, c v = 1`: similarly!
  --   - `c u = 0, c v = 0`: `∑_{r ∈ S} c r = 3`, so
  --     `∏ r, w r (c r) = 1 - ∑_{r ∈ S} (1 - α r) * 1_{c r = 2} - ∑_{r ∈ S} (1 - α r * γ r) * 1_{c r = 3}`!
  --     AND notice:
  --     `∑_{c: c u=0, c v=0, c r=2} tensorCountLaw c = trace(adj(A_r) * (B - A_r))`!
  --     `∑_{c: c u=0, c v=0, c r=3} tensorCountLaw c = det(A_r)`!
  -- Let's prove these 4 exact formulas directly from `evalC_detTensor`!
  have hM_formulas : ∀ (Y : Fin n → Matrix (Fin 3) (Fin 3) ℝ),
      let A (r : Fin n) := (Y r).transpose * Y r
      let B := ∑ r ∈ S, A r
      let G := Matrix.adjugate B - ∑ r ∈ S, (1 - α r) • Matrix.adjugate (A r)
      let Z := B.det - ∑ r ∈ S, (1 - α r) * Matrix.trace (Matrix.adjugate (A r) * (B - A r)) -
        ∑ r ∈ S, (1 - α r * γ r) * (A r).det
      let MY (i j : ℕ) := ∑ c ∈ validCounts 3 n,
        if c u = i ∧ c v = j then tensorCountLaw (detTensor 3 Y) c * ∏ r : Fin n, w r (c r) else 0
      MY 0 0 = Z ∧
      MY 1 0 = ∑ a : Fin 3, dotProduct (Y u a) (G.mulVec (Y u a)) ∧
      MY 0 1 = ∑ b : Fin 3, dotProduct (Y v b) (G.mulVec (Y v b)) ∧
      MY 1 1 = ∑ a : Fin 3, ∑ b : Fin 3,
        dotProduct (cross3 (Y u a) (Y v b)) (B.mulVec (cross3 (Y u a) (Y v b))) := by
    intro Y A B G Z MY
    -- Key helper: for any `z : Fin n → ℝ`,
    -- `∑ c ∈ validCounts 3 n, tensorCountLaw (detTensor 3 Y) c * ∏ r, (z r)^(c r) = (∑ r, z r • A r).det`!
    have hevalR : ∀ z : Fin n → ℝ,
        (∑ c ∈ validCounts 3 n, tensorCountLaw (detTensor 3 Y) c * ∏ r : Fin n, (z r) ^ (c r)) =
        (∑ r : Fin n, z r • A r).det := fun z => by
      have hc := evalC_detTensor 3 Y (fun r => (z r : ℂ))
      have hrhs : (∑ j : Fin n, (z j : ℂ) • ((A j).map (Complex.ofReal : ℝ → ℂ))).det =
          (((∑ r : Fin n, z r • A r).det : ℝ) : ℂ) := by
        change _ = Complex.ofRealHom _
        rw [RingHom.map_det Complex.ofRealHom]
        congr 1; ext a b
        simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, RingHom.mapMatrix_apply,
          Complex.ofRealHom_eq_coe, Complex.ofReal_mul]
      have hlhs : evalC (detTensor 3 Y) (fun r => (z r : ℂ)) =
          ((∑ c ∈ validCounts 3 n, tensorCountLaw (detTensor 3 Y) c * ∏ r : Fin n, (z r) ^ (c r) : ℝ) : ℂ) := by
        unfold evalC tensorCountLaw
        simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_pow]
        have hpush : ∀ c : Counts n,
            (∑ a : Fin 3 → Fin n, ((if occupancy a = c then (detTensor 3 Y).coeff a else 0 : ℝ) : ℂ)) *
              ∏ r : Fin n, (z r : ℂ) ^ (c r) =
            ∑ a : Fin 3 → Fin n, if occupancy a = c then
              ((detTensor 3 Y).coeff a : ℂ) * ∏ r : Fin n, (z r : ℂ) ^ (c r) else 0 := fun c => by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
        rw [Finset.sum_congr rfl fun c _ => hpush c, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        symm
        rw [Finset.sum_eq_single (occupancy a)]
        · simp only [↓reduceIte]; congr 1
          have hpart : (Finset.univ : Finset (Fin 3)) =
              Finset.univ.biUnion (fun k : Fin n => Finset.univ.filter (fun r => a r = k)) := by
            ext r; simp
          conv_rhs => rw [hpart]
          rw [Finset.prod_biUnion (fun k₁ _ k₂ _ hne => by
            dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro r hr1 hr2
            simp only [Finset.mem_filter] at hr1 hr2; exact hne (hr1.2.symm.trans hr2.2))]
          refine Finset.prod_congr rfl fun k _ => ?_
          have hconst : (∏ r ∈ Finset.univ.filter (fun r : Fin 3 => a r = k), (z (a r) : ℂ)) =
              ∏ _r ∈ Finset.univ.filter (fun r : Fin 3 => a r = k), (z k : ℂ) :=
            Finset.prod_congr rfl fun r hr => by simp only [Finset.mem_filter] at hr; rw [hr.2]
          rw [hconst, Finset.prod_const, occupancy]
        · intro c _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (occupancy_mem_validCounts a) h
      exact Complex.ofReal_injective (by rw [← hlhs, hc, hrhs])
    -- Extract the `(0,0), (1,0), (0,1), (1,1)` bivariate coefficients for ANY background weight `t : Fin n → ℝ`!
    have hbivar : ∀ t : Fin n → ℝ,
        let C := ∑ r ∈ S, t r • A r
        (∑ c ∈ validCounts 3 n, if c u = 0 ∧ c v = 0 then tensorCountLaw (detTensor 3 Y) c * ∏ r ∈ S, (t r) ^ (c r) else 0) = C.det ∧
        (∑ c ∈ validCounts 3 n, if c u = 1 ∧ c v = 0 then tensorCountLaw (detTensor 3 Y) c * ∏ r ∈ S, (t r) ^ (c r) else 0) =
          ∑ a : Fin 3, dotProduct (Y u a) ((Matrix.adjugate C).mulVec (Y u a)) ∧
        (∑ c ∈ validCounts 3 n, if c u = 0 ∧ c v = 1 then tensorCountLaw (detTensor 3 Y) c * ∏ r ∈ S, (t r) ^ (c r) else 0) =
          ∑ b : Fin 3, dotProduct (Y v b) ((Matrix.adjugate C).mulVec (Y v b)) ∧
        (∑ c ∈ validCounts 3 n, if c u = 1 ∧ c v = 1 then tensorCountLaw (detTensor 3 Y) c * ∏ r ∈ S, (t r) ^ (c r) else 0) =
          ∑ a : Fin 3, ∑ b : Fin 3, dotProduct (cross3 (Y u a) (Y v b)) (C.mulVec (cross3 (Y u a) (Y v b))) := by
      intro t C
      have hCsym : C.transpose = C := by
        simp only [C, Matrix.transpose_sum, Matrix.transpose_smul, A, Matrix.transpose_mul,
          Matrix.transpose_transpose]
      -- Define `L i j` (left) and `R i j` (right) on `Finset.range 4 × Finset.range 4` and equate their evaluations for all `x, y : ℝ`!
      let L (i j : ℕ) : ℝ := ∑ c ∈ validCounts 3 n,
        if c u = i ∧ c v = j then tensorCountLaw (detTensor 3 Y) c * ∏ r ∈ S, (t r) ^ (c r) else 0
      let R (i j : ℕ) : ℝ :=
        if i = 0 ∧ j = 0 then C.det
        else if i = 1 ∧ j = 0 then ∑ a : Fin 3, dotProduct (Y u a) ((Matrix.adjugate C).mulVec (Y u a))
        else if i = 0 ∧ j = 1 then ∑ b : Fin 3, dotProduct (Y v b) ((Matrix.adjugate C).mulVec (Y v b))
        else if i = 1 ∧ j = 1 then ∑ a : Fin 3, ∑ b : Fin 3, dotProduct (cross3 (Y u a) (Y v b)) (C.mulVec (cross3 (Y u a) (Y v b)))
        else if i = 2 ∧ j = 0 then Matrix.trace (Matrix.adjugate (A u) * C)
        else if i = 0 ∧ j = 2 then Matrix.trace (Matrix.adjugate (A v) * C)
        else if i = 3 ∧ j = 0 then (A u).det
        else if i = 0 ∧ j = 3 then (A v).det
        else if i = 2 ∧ j = 1 then Matrix.trace (Matrix.adjugate (A u) * A v)
        else if i = 1 ∧ j = 2 then Matrix.trace (Matrix.adjugate (A v) * A u)
        else 0
      have hLR : ∀ x y : ℝ,
          (∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range 4, L i j * x ^ i * y ^ j) =
          (∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range 4, R i j * x ^ i * y ^ j) := by
        intro x y
        let z : Fin n → ℝ := fun r => if r = u then x else if r = v then y else t r
        have h1 : (∑ r : Fin n, z r • A r) = x • A u + y • A v + C := by
          have hv_in : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
            Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
              ← Finset.add_sum_erase (Finset.univ.erase u) _ hv_in]
          have hzu : z u = x := by simp [z]
          have hzv : z v = y := by simp [z, huv.symm]
          rw [hzu, hzv, ← add_assoc]
          congr 1
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrv := Finset.ne_of_mem_erase hr
          have hru := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
          simp [z, hru, hrv]
        have h2 : (∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range 4, L i j * x ^ i * y ^ j) =
            ∑ c ∈ validCounts 3 n, tensorCountLaw (detTensor 3 Y) c * ∏ r : Fin n, (z r) ^ (c r) := by
          dsimp only [L]
          have hpush : ∀ i j,
              (∑ c ∈ validCounts 3 n, if c u = i ∧ c v = j then tensorCountLaw (detTensor 3 Y) c * ∏ r ∈ S, (t r) ^ (c r) else 0) * x ^ i * y ^ j =
              ∑ c ∈ validCounts 3 n, if c u = i ∧ c v = j then tensorCountLaw (detTensor 3 Y) c * (∏ r ∈ S, (t r) ^ (c r)) * x ^ i * y ^ j else 0 := by
            intro i j; rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
          simp_rw [hpush]
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c hc => ?_
          have hcu : c u ∈ Finset.range 4 := by
            rw [Finset.mem_range]
            have htot := mem_validCounts.mp hc
            have := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
            omega
          have hcv : c v ∈ Finset.range 4 := by
            rw [Finset.mem_range]
            have htot := mem_validCounts.mp hc
            have := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
            omega
          rw [Finset.sum_eq_single (c u)]
          · rw [Finset.sum_eq_single (c v)]
            · simp only [and_self, ↓reduceIte]
              have hv_in : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
                Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
              rw [← Finset.mul_prod_erase Finset.univ (fun r => (z r) ^ (c r)) (Finset.mem_univ u),
                  ← Finset.mul_prod_erase (Finset.univ.erase u) (fun r => (z r) ^ (c r)) hv_in]
              have hzu : z u = x := by simp [z]
              have hzv : z v = y := by simp [z, huv.symm]
              have hSprod : ∏ r ∈ S, (z r) ^ (c r) = ∏ r ∈ S, (t r) ^ (c r) :=
                Finset.prod_congr rfl fun r hr => by
                  have hrv := Finset.ne_of_mem_erase hr
                  have hru := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
                  simp [z, hru, hrv]
              rw [hzu, hzv, hSprod]; ring
            · intro j _ hne; simp [Ne.symm hne]
            · intro h; exact absurd hcv h
          · intro i _ hne; exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hne]
          · intro h; exact absurd hcu h
        have h3 : (∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range 4, R i j * x ^ i * y ^ j) =
            (x • A u + y • A v + C).det := by
          rw [det3_bivar_gram_coeffs (Y u) (Y v) C hCsym x y]
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, R,
            Nat.reduceEqDiff, and_false, false_and, and_self, ↓reduceIte, pow_zero, pow_one, mul_one,
            zero_mul, add_zero]
          ring
        rw [h2, hevalR z, h1, h3]
      -- Extract `(0,0), (1,0), (0,1), (1,1)` by univariate polynomial identity in `y` then `x`!
      have hcoef : ∀ i j, i < 4 → j < 4 → L i j = R i j := by
        intro i j hi hj
        have huni : ∀ {a b : ℕ → ℝ}, (∀ s : ℝ, ∑ k ∈ Finset.range 4, a k * s ^ k = ∑ k ∈ Finset.range 4, b k * s ^ k) →
            ∀ k < 4, a k = b k := by
          intro a b hab k hk
          let P : Polynomial ℝ := ∑ m ∈ Finset.range 4, Polynomial.C (a m) * Polynomial.X ^ m
          let Q : Polynomial ℝ := ∑ m ∈ Finset.range 4, Polynomial.C (b m) * Polynomial.X ^ m
          have hPQ : P = Q := Polynomial.funext fun s => by
            change (Polynomial.evalRingHom s) P = (Polynomial.evalRingHom s) Q
            simp only [P, Q, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
              Polynomial.eval_C, Polynomial.eval_X]
            exact hab s
          have hcoeff := congrArg (fun f : Polynomial ℝ => Polynomial.lcoeff ℝ k f) hPQ
          simp only [P, Q, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            mul_ite, mul_one, mul_zero] at hcoeff
          rw [Finset.sum_eq_single k, Finset.sum_eq_single k] at hcoeff
          · simpa using hcoeff
          · intro m _ hmk; simp [hmk.symm]
          · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
          · intro m _ hmk; simp [hmk.symm]
          · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
        have hx : ∀ x : ℝ, (∑ i ∈ Finset.range 4, L i j * x ^ i) = ∑ i ∈ Finset.range 4, R i j * x ^ i := by
          intro x
          exact huni (a := fun j => ∑ i ∈ Finset.range 4, L i j * x ^ i)
            (b := fun j => ∑ i ∈ Finset.range 4, R i j * x ^ i) (fun y => by
              have h1 : (∑ j ∈ Finset.range 4, (∑ i ∈ Finset.range 4, L i j * x ^ i) * y ^ j) =
                  ∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range 4, L i j * x ^ i * y ^ j := by
                simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              have h2 : (∑ j ∈ Finset.range 4, (∑ i ∈ Finset.range 4, R i j * x ^ i) * y ^ j) =
                  ∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range 4, R i j * x ^ i * y ^ j := by
                simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              rw [h1, h2, hLR x y]) j hj
        exact huni hx i hi
      exact ⟨by simpa [L, R] using hcoef 0 0 (by omega) (by omega),
             by simpa [L, R] using hcoef 1 0 (by omega) (by omega),
             by simpa [L, R] using hcoef 0 1 (by omega) (by omega),
             by simpa [L, R] using hcoef 1 1 (by omega) (by omega)⟩
    -- Now extract the 4 weighted marginals `MY 0 0, MY 1 0, MY 0 1, MY 1 1`!
    have hprod_w : ∀ c : Counts n, (∏ r : Fin n, w r (c r)) = ∏ r ∈ S, w r (c r) := fun c => by
      have hv_in : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
        Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
          ← Finset.mul_prod_erase (Finset.univ.erase u) _ hv_in]
      simp [w, S]
    -- Helper: sum of `c r` over `r ∈ S` equals `3 - c u - c v`.
    have hsumS : ∀ c ∈ validCounts 3 n, ∑ r ∈ S, c r = 3 - c u - c v := fun c hc => by
      have htot := mem_validCounts.mp hc
      have hv_in : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
        Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
          ← Finset.add_sum_erase (Finset.univ.erase u) _ hv_in] at htot
      change c u + (c v + ∑ r ∈ S, c r) = 3 at htot
      omega
    -- 1. `MY 1 1`:
    have hM11 : MY 1 1 = ∑ a : Fin 3, ∑ b : Fin 3,
        dotProduct (cross3 (Y u a) (Y v b)) (B.mulVec (cross3 (Y u a) (Y v b))) := by
      have h1 := (hbivar (fun _ => 1)).2.2.2
      simp only [one_pow, Finset.prod_const_one, mul_one, one_smul] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun c hc => ?_
      by_cases huvc : c u = 1 ∧ c v = 1
      · simp only [huvc, and_self, ↓reduceIte, hprod_w]
        have htot := hsumS c hc; rw [huvc.1, huvc.2] at htot
        have hw1 : ∏ r ∈ S, w r (c r) = 1 := Finset.prod_eq_one fun r hr => by
          have hle : c r ≤ 1 := by
            have := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) hr; omega
          have hrv := Finset.ne_of_mem_erase hr
          have hru := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
          simp [w, hru, hrv, hle]
        rw [hw1, mul_one]
      · simp [huvc]
    -- 2. `MY 1 0` and `MY 0 1`:
    have hw_deg2 : ∀ c ∈ validCounts 3 n, ∑ r ∈ S, c r = 2 →
        ∏ r ∈ S, w r (c r) = 1 - ∑ r ∈ S, (1 - α r) * (if c r = 2 then 1 else 0) := by
      intro c hc htot
      by_cases hex : ∃ r₀ ∈ S, c r₀ = 2
      · obtain ⟨r₀, hr₀S, hcr₀⟩ := hex
        have hother : ∀ r ∈ S, r ≠ r₀ → c r = 0 := fun r hr hne => by
          have hle := Finset.add_le_sum (f := c) (fun _ _ => Nat.zero_le _) hr hr₀S hne
          omega
        have hprod : ∏ r ∈ S, w r (c r) = α r₀ := by
          rw [Finset.prod_eq_single r₀]
          · have hrv := Finset.ne_of_mem_erase hr₀S
            have hru := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr₀S)
            simp [w, hru, hrv, hcr₀]
          · intro r hr hne
            have hrv := Finset.ne_of_mem_erase hr
            have hru := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
            simp [w, hru, hrv, hother r hr hne]
          · intro h; exact absurd hr₀S h
        have hsum : ∑ r ∈ S, (1 - α r) * (if c r = 2 then (1 : ℝ) else 0) = 1 - α r₀ := by
          rw [Finset.sum_eq_single r₀]
          · simp [hcr₀]
          · intro r hr hne; simp [hother r hr hne]
          · intro h; exact absurd hr₀S h
        rw [hprod, hsum]; ring
      · push Not at hex
        have hle1 : ∀ r ∈ S, c r ≤ 1 := fun r hr => by
          have h1 := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) hr
          have h2 := hex r hr; omega
        have hprod : ∏ r ∈ S, w r (c r) = 1 := Finset.prod_eq_one fun r hr => by
          have hrv := Finset.ne_of_mem_erase hr
          have hru := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
          simp [w, hru, hrv, hle1 r hr]
        have hsum : ∑ r ∈ S, (1 - α r) * (if c r = 2 then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun r hr => by simp [hex r hr]
        rw [hprod, hsum, sub_zero]
    have hcr2_10 : ∀ r₀ ∈ S,
        (∑ c ∈ validCounts 3 n, if c u = 1 ∧ c v = 0 ∧ c r₀ = 2 then tensorCountLaw (detTensor 3 Y) c else 0) =
        ∑ a : Fin 3, dotProduct (Y u a) ((Matrix.adjugate (A r₀)).mulVec (Y u a)) := fun r₀ hr₀S => by
      have h := (hbivar (fun r => if r = r₀ then 1 else 0)).2.1
      have hC : (∑ r ∈ S, (if r = r₀ then (1 : ℝ) else 0) • A r) = A r₀ := by
        rw [Finset.sum_eq_single r₀]
        · simp
        · intro r _ hne; simp [hne]
        · intro h; exact absurd hr₀S h
      rw [hC] at h; rw [← h]
      refine Finset.sum_congr rfl fun c hc => ?_
      by_cases huvc : c u = 1 ∧ c v = 0
      · have htot := hsumS c hc; rw [huvc.1, huvc.2] at htot
        by_cases hcr : c r₀ = 2
        · simp only [huvc, hcr, and_self, ↓reduceIte]
          have hother : ∀ r ∈ S, r ≠ r₀ → c r = 0 := fun r hr hne => by
            have := Finset.add_le_sum (f := c) (fun _ _ => Nat.zero_le _) hr hr₀S hne; omega
          have hp : ∏ r ∈ S, (if r = r₀ then (1 : ℝ) else 0) ^ (c r) = 1 := by
            rw [Finset.prod_eq_single r₀]
            · simp
            · intro r hr hne; simp [hne, hother r hr hne]
            · intro h; exact absurd hr₀S h
          rw [hp, mul_one]
        · simp only [huvc.1, huvc.2, hcr, and_false, and_true, ↓reduceIte]
          have hex : ∃ r₁ ∈ S, r₁ ≠ r₀ ∧ c r₁ ≠ 0 := by
            by_contra hall; push Not at hall
            have hsum_r0 : ∑ r ∈ S, c r = c r₀ := by
              rw [Finset.sum_eq_single r₀]
              · intro r hr hne; exact hall r hr hne
              · intro h; exact absurd hr₀S h
            omega
          obtain ⟨r₁, hr₁S, hr₁ne, hcr₁⟩ := hex
          have hp : ∏ r ∈ S, (if r = r₀ then (1 : ℝ) else 0) ^ (c r) = 0 :=
            Finset.prod_eq_zero hr₁S (by simp [hr₁ne, zero_pow hcr₁])
          rw [hp, mul_zero]
      · simp only [huvc, ↓reduceIte]
        split_ifs with h
        · exact absurd ⟨h.1, h.2.1⟩ huvc
        · rfl
    have hcr2_01 : ∀ r₀ ∈ S,
        (∑ c ∈ validCounts 3 n, if c u = 0 ∧ c v = 1 ∧ c r₀ = 2 then tensorCountLaw (detTensor 3 Y) c else 0) =
        ∑ b : Fin 3, dotProduct (Y v b) ((Matrix.adjugate (A r₀)).mulVec (Y v b)) := fun r₀ hr₀S => by
      have h := (hbivar (fun r => if r = r₀ then 1 else 0)).2.2.1
      have hC : (∑ r ∈ S, (if r = r₀ then (1 : ℝ) else 0) • A r) = A r₀ := by
        rw [Finset.sum_eq_single r₀]
        · simp
        · intro r _ hne; simp [hne]
        · intro h; exact absurd hr₀S h
      rw [hC] at h; rw [← h]
      refine Finset.sum_congr rfl fun c hc => ?_
      by_cases huvc : c u = 0 ∧ c v = 1
      · have htot := hsumS c hc; rw [huvc.1, huvc.2] at htot
        by_cases hcr : c r₀ = 2
        · simp only [huvc, hcr, and_self, ↓reduceIte]
          have hother : ∀ r ∈ S, r ≠ r₀ → c r = 0 := fun r hr hne => by
            have := Finset.add_le_sum (f := c) (fun _ _ => Nat.zero_le _) hr hr₀S hne; omega
          have hp : ∏ r ∈ S, (if r = r₀ then (1 : ℝ) else 0) ^ (c r) = 1 := by
            rw [Finset.prod_eq_single r₀]
            · simp
            · intro r hr hne; simp [hne, hother r hr hne]
            · intro h; exact absurd hr₀S h
          rw [hp, mul_one]
        · simp only [huvc.1, huvc.2, hcr, and_false, and_true, ↓reduceIte]
          have hex : ∃ r₁ ∈ S, r₁ ≠ r₀ ∧ c r₁ ≠ 0 := by
            by_contra hall; push Not at hall
            have hsum_r0 : ∑ r ∈ S, c r = c r₀ := by
              rw [Finset.sum_eq_single r₀]
              · intro r hr hne; exact hall r hr hne
              · intro h; exact absurd hr₀S h
            omega
          obtain ⟨r₁, hr₁S, hr₁ne, hcr₁⟩ := hex
          have hp : ∏ r ∈ S, (if r = r₀ then (1 : ℝ) else 0) ^ (c r) = 0 :=
            Finset.prod_eq_zero hr₁S (by simp [hr₁ne, zero_pow hcr₁])
          rw [hp, mul_zero]
      · simp only [huvc, ↓reduceIte]
        split_ifs with h
        · exact absurd ⟨h.1, h.2.1⟩ huvc
        · rfl
    have hM10 : MY 1 0 = ∑ a : Fin 3, dotProduct (Y u a) (G.mulVec (Y u a)) := by
      have hall := (hbivar (fun _ => 1)).2.1
      simp only [one_pow, Finset.prod_const_one, mul_one, one_smul] at hall
      have hG_expand : ∑ a : Fin 3, dotProduct (Y u a) (G.mulVec (Y u a)) =
          (∑ a : Fin 3, dotProduct (Y u a) ((Matrix.adjugate B).mulVec (Y u a))) -
          ∑ r ∈ S, (1 - α r) * ∑ a : Fin 3, dotProduct (Y u a) ((Matrix.adjugate (A r)).mulVec (Y u a)) := by
        simp only [G, Matrix.sub_mulVec, dotProduct_sub, Finset.sum_sub_distrib,
          Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]
      rw [hG_expand, ← hall]
      have hsub_sum : ∑ r ∈ S, (1 - α r) * ∑ a : Fin 3, dotProduct (Y u a) ((Matrix.adjugate (A r)).mulVec (Y u a)) =
          ∑ c ∈ validCounts 3 n, if c u = 1 ∧ c v = 0 then
            tensorCountLaw (detTensor 3 Y) c * ∑ r ∈ S, (1 - α r) * (if c r = 2 then 1 else 0) else 0 := by
        have h1 : ∀ r ∈ S, (1 - α r) * ∑ a : Fin 3, dotProduct (Y u a) ((Matrix.adjugate (A r)).mulVec (Y u a)) =
            ∑ c ∈ validCounts 3 n, if c u = 1 ∧ c v = 0 then
              tensorCountLaw (detTensor 3 Y) c * ((1 - α r) * (if c r = 2 then 1 else 0)) else 0 := fun r hr => by
          rw [← hcr2_10 r hr, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by
            by_cases h1 : c u = 1 ∧ c v = 0
            · by_cases h2 : c r = 2 <;> simp [h1, h2, mul_comm]
            · simp only [h1, ↓reduceIte]; split_ifs with h; exact absurd ⟨h.1, h.2.1⟩ h1; simp
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases h1 : c u = 1 ∧ c v = 0
        · simp only [h1, and_self, ↓reduceIte, Finset.mul_sum]
        · simp [h1]
      rw [hsub_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c hc => ?_
      by_cases h1 : c u = 1 ∧ c v = 0
      · have htot := hsumS c hc; rw [h1.1, h1.2] at htot
        simp only [h1, and_self, ↓reduceIte, hprod_w, hw_deg2 c hc htot]; ring
      · simp [h1]
    have hM01 : MY 0 1 = ∑ b : Fin 3, dotProduct (Y v b) (G.mulVec (Y v b)) := by
      have hall := (hbivar (fun _ => 1)).2.2.1
      simp only [one_pow, Finset.prod_const_one, mul_one, one_smul] at hall
      have hG_expand : ∑ b : Fin 3, dotProduct (Y v b) (G.mulVec (Y v b)) =
          (∑ b : Fin 3, dotProduct (Y v b) ((Matrix.adjugate B).mulVec (Y v b))) -
          ∑ r ∈ S, (1 - α r) * ∑ b : Fin 3, dotProduct (Y v b) ((Matrix.adjugate (A r)).mulVec (Y v b)) := by
        simp only [G, Matrix.sub_mulVec, dotProduct_sub, Finset.sum_sub_distrib,
          Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]
      rw [hG_expand, ← hall]
      have hsub_sum : ∑ r ∈ S, (1 - α r) * ∑ b : Fin 3, dotProduct (Y v b) ((Matrix.adjugate (A r)).mulVec (Y v b)) =
          ∑ c ∈ validCounts 3 n, if c u = 0 ∧ c v = 1 then
            tensorCountLaw (detTensor 3 Y) c * ∑ r ∈ S, (1 - α r) * (if c r = 2 then 1 else 0) else 0 := by
        have h1 : ∀ r ∈ S, (1 - α r) * ∑ b : Fin 3, dotProduct (Y v b) ((Matrix.adjugate (A r)).mulVec (Y v b)) =
            ∑ c ∈ validCounts 3 n, if c u = 0 ∧ c v = 1 then
              tensorCountLaw (detTensor 3 Y) c * ((1 - α r) * (if c r = 2 then 1 else 0)) else 0 := fun r hr => by
          rw [← hcr2_01 r hr, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by
            by_cases h1 : c u = 0 ∧ c v = 1
            · by_cases h2 : c r = 2 <;> simp [h1, h2, mul_comm]
            · simp only [h1, ↓reduceIte]; split_ifs with h; exact absurd ⟨h.1, h.2.1⟩ h1; simp
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases h1 : c u = 0 ∧ c v = 1
        · simp only [h1, and_self, ↓reduceIte, Finset.mul_sum]
        · simp [h1]
      rw [hsub_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c hc => ?_
      by_cases h1 : c u = 0 ∧ c v = 1
      · have htot := hsumS c hc; rw [h1.1, h1.2] at htot
        simp only [h1, and_self, ↓reduceIte, hprod_w, hw_deg2 c hc htot]; ring
      · simp [h1]
    -- 3. `MY 0 0`:
    have hw_deg3 : ∀ c ∈ validCounts 3 n, ∑ r ∈ S, c r = 3 →
        ∏ r ∈ S, w r (c r) = 1 - ∑ r ∈ S, (1 - α r) * (if c r = 2 then 1 else 0) -
          ∑ r ∈ S, (1 - α r * γ r) * (if c r = 3 then 1 else 0) := by
      intro c hc htot
      by_cases hex3 : ∃ r₀ ∈ S, c r₀ = 3
      · obtain ⟨r₀, hr₀S, hcr₀⟩ := hex3
        have hother : ∀ r ∈ S, r ≠ r₀ → c r = 0 := fun r hr hne => by
          have := Finset.add_le_sum (f := c) (fun _ _ => Nat.zero_le _) hr hr₀S hne; omega
        have hprod : ∏ r ∈ S, w r (c r) = α r₀ * γ r₀ := by
          rw [Finset.prod_eq_single r₀]
          · have hrv := Finset.ne_of_mem_erase hr₀S
            have hru := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr₀S)
            simp [w, hru, hrv, hcr₀]
          · intro r hr hne
            have hrv := Finset.ne_of_mem_erase hr
            have hru := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
            simp [w, hru, hrv, hother r hr hne]
          · intro h; exact absurd hr₀S h
        have hs2 : ∑ r ∈ S, (1 - α r) * (if c r = 2 then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun r hr => by
            by_cases h : r = r₀
            · subst h; simp [hcr₀]
            · simp [hother r hr h]
        have hs3 : ∑ r ∈ S, (1 - α r * γ r) * (if c r = 3 then (1 : ℝ) else 0) = 1 - α r₀ * γ r₀ := by
          rw [Finset.sum_eq_single r₀]
          · simp [hcr₀]
          · intro r hr hne; simp [hother r hr hne]
          · intro h; exact absurd hr₀S h
        rw [hprod, hs2, hs3]; ring
      · push Not at hex3
        have hs3 : ∑ r ∈ S, (1 - α r * γ r) * (if c r = 3 then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun r hr => by simp [hex3 r hr]
        by_cases hex2 : ∃ r₀ ∈ S, c r₀ = 2
        · obtain ⟨r₀, hr₀S, hcr₀⟩ := hex2
          have hother : ∀ r ∈ S, r ≠ r₀ → c r ≤ 1 := fun r hr hne => by
            have := Finset.add_le_sum (f := c) (fun _ _ => Nat.zero_le _) hr hr₀S hne; omega
          have hprod : ∏ r ∈ S, w r (c r) = α r₀ := by
            rw [Finset.prod_eq_single r₀]
            · have hrv := Finset.ne_of_mem_erase hr₀S
              have hru := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr₀S)
              simp [w, hru, hrv, hcr₀]
            · intro r hr hne
              have hrv := Finset.ne_of_mem_erase hr
              have hru := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
              simp [w, hru, hrv, hother r hr hne]
            · intro h; exact absurd hr₀S h
          have hs2 : ∑ r ∈ S, (1 - α r) * (if c r = 2 then (1 : ℝ) else 0) = 1 - α r₀ := by
            rw [Finset.sum_eq_single r₀]
            · simp [hcr₀]
            · intro r hr hne; have := hother r hr hne; simp [show c r ≠ 2 by omega]
            · intro h; exact absurd hr₀S h
          rw [hprod, hs2, hs3]; ring
        · push Not at hex2
          have hle1 : ∀ r ∈ S, c r ≤ 1 := fun r hr => by
            have h1 := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) hr
            have h2 := hex2 r hr; have h3 := hex3 r hr; omega
          have hprod : ∏ r ∈ S, w r (c r) = 1 := Finset.prod_eq_one fun r hr => by
            have hrv := Finset.ne_of_mem_erase hr
            have hru := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
            simp [w, hru, hrv, hle1 r hr]
          have hs2 : ∑ r ∈ S, (1 - α r) * (if c r = 2 then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun r hr => by simp [hex2 r hr]
          rw [hprod, hs2, hs3]; ring
    have hcr23_00 : ∀ r₀ ∈ S,
        (∑ c ∈ validCounts 3 n, if c u = 0 ∧ c v = 0 ∧ c r₀ = 2 then tensorCountLaw (detTensor 3 Y) c else 0) =
          Matrix.trace (Matrix.adjugate (A r₀) * (B - A r₀)) ∧
        (∑ c ∈ validCounts 3 n, if c u = 0 ∧ c v = 0 ∧ c r₀ = 3 then tensorCountLaw (detTensor 3 Y) c else 0) =
          (A r₀).det := fun r₀ hr₀S => by
      -- Evaluate `hbivar` at `t_s r = if r = r₀ then s else 1`, which gives `det(s • A r₀ + (B - A r₀))`!
      have hpoly : ∀ s : ℝ,
          (∑ k ∈ Finset.range 4,
            (∑ c ∈ validCounts 3 n, if c u = 0 ∧ c v = 0 ∧ c r₀ = k then tensorCountLaw (detTensor 3 Y) c else 0) * s ^ k) =
          (B - A r₀).det +
          Matrix.trace (Matrix.adjugate (B - A r₀) * A r₀) * s +
          Matrix.trace (Matrix.adjugate (A r₀) * (B - A r₀)) * s ^ 2 +
          (A r₀).det * s ^ 3 := fun s => by
        have h := (hbivar (fun r => if r = r₀ then s else 1)).1
        have hC : (∑ r ∈ S, (if r = r₀ then s else 1) • A r) = s • A r₀ + (B - A r₀) := by
          rw [← Finset.add_sum_erase S _ hr₀S]
          have hBsub : B - A r₀ = ∑ r ∈ S.erase r₀, A r := by
            dsimp only [B]; rw [← Finset.add_sum_erase S A hr₀S]; abel
          rw [hBsub]; simp only [↓reduceIte]
          congr 1; refine Finset.sum_congr rfl fun r hr => by simp [Finset.ne_of_mem_erase hr]
        have hdet_exp : (s • A r₀ + (B - A r₀)).det =
            (B - A r₀).det +
            Matrix.trace (Matrix.adjugate (B - A r₀) * A r₀) * s +
            Matrix.trace (Matrix.adjugate (A r₀) * (B - A r₀)) * s ^ 2 +
            (A r₀).det * s ^ 3 := by
          simp only [Matrix.det_fin_three, Matrix.adjugate_fin_three, Matrix.trace, Matrix.diag,
            Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_three, Fin.isValue]
          ring
        rw [hC, hdet_exp] at h; rw [← h]
        have hpush : ∀ k,
            (∑ c ∈ validCounts 3 n, if c u = 0 ∧ c v = 0 ∧ c r₀ = k then tensorCountLaw (detTensor 3 Y) c else 0) * s ^ k =
            ∑ c ∈ validCounts 3 n, if c u = 0 ∧ c v = 0 ∧ c r₀ = k then tensorCountLaw (detTensor 3 Y) c * s ^ k else 0 :=
          fun k => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
        simp_rw [hpush]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c hc => ?_
        by_cases huvc : c u = 0 ∧ c v = 0
        · have htot := hsumS c hc; rw [huvc.1, huvc.2] at htot
          have hcr_lt : c r₀ < 4 := by
            have := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) hr₀S; omega
          rw [Finset.sum_eq_single (c r₀)]
          · simp only [huvc, and_self, ↓reduceIte]
            congr 1
            rw [Finset.prod_eq_single r₀]
            · simp
            · intro r _ hne; simp [hne]
            · intro h; exact absurd hr₀S h
          · intro k _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_range.mpr hcr_lt) h
        · simp only [huvc, ↓reduceIte]
          refine Finset.sum_eq_zero fun k _ => ?_
          split_ifs with h; exact absurd ⟨h.1, h.2.1⟩ huvc; rfl
      -- Extract coefficients of `s^2` and `s^3`!
      have huni : ∀ {a b : ℕ → ℝ}, (∀ s : ℝ, ∑ k ∈ Finset.range 4, a k * s ^ k = ∑ k ∈ Finset.range 4, b k * s ^ k) →
          ∀ k < 4, a k = b k := by
        intro a b hab k hk
        let P : Polynomial ℝ := ∑ m ∈ Finset.range 4, Polynomial.C (a m) * Polynomial.X ^ m
        let Q : Polynomial ℝ := ∑ m ∈ Finset.range 4, Polynomial.C (b m) * Polynomial.X ^ m
        have hPQ : P = Q := Polynomial.funext fun s => by
          change (Polynomial.evalRingHom s) P = (Polynomial.evalRingHom s) Q
          simp only [P, Q, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
            Polynomial.eval_C, Polynomial.eval_X]
          exact hab s
        have hcoeff := congrArg (fun f : Polynomial ℝ => Polynomial.lcoeff ℝ k f) hPQ
        simp only [P, Q, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero] at hcoeff
        rw [Finset.sum_eq_single k, Finset.sum_eq_single k] at hcoeff
        · simpa using hcoeff
        · intro m _ hmk; simp [hmk.symm]
        · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
        · intro m _ hmk; simp [hmk.symm]
        · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
      let b : ℕ → ℝ := fun k =>
        if k = 0 then (B - A r₀).det
        else if k = 1 then Matrix.trace (Matrix.adjugate (B - A r₀) * A r₀)
        else if k = 2 then Matrix.trace (Matrix.adjugate (A r₀) * (B - A r₀))
        else (A r₀).det
      have hab : ∀ s : ℝ, ∑ k ∈ Finset.range 4,
          (∑ c ∈ validCounts 3 n, if c u = 0 ∧ c v = 0 ∧ c r₀ = k then tensorCountLaw (detTensor 3 Y) c else 0) * s ^ k =
          ∑ k ∈ Finset.range 4, b k * s ^ k := fun s => by
        rw [hpoly s]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, b,
          Nat.reduceEqDiff, ↓reduceIte, pow_zero, pow_one, mul_one]
      exact ⟨by simpa [b] using huni hab 2 (by omega),
             by simpa [b] using huni hab 3 (by omega)⟩
    have hM00 : MY 0 0 = Z := by
      have hall := (hbivar (fun _ => 1)).1
      simp only [one_pow, Finset.prod_const_one, mul_one, one_smul] at hall
      dsimp only [Z]
      rw [← hall]
      have hs2 : ∑ r ∈ S, (1 - α r) * Matrix.trace (Matrix.adjugate (A r) * (B - A r)) =
          ∑ c ∈ validCounts 3 n, if c u = 0 ∧ c v = 0 then
            tensorCountLaw (detTensor 3 Y) c * ∑ r ∈ S, (1 - α r) * (if c r = 2 then 1 else 0) else 0 := by
        have h1 : ∀ r ∈ S, (1 - α r) * Matrix.trace (Matrix.adjugate (A r) * (B - A r)) =
            ∑ c ∈ validCounts 3 n, if c u = 0 ∧ c v = 0 then
              tensorCountLaw (detTensor 3 Y) c * ((1 - α r) * (if c r = 2 then 1 else 0)) else 0 := fun r hr => by
          rw [← (hcr23_00 r hr).1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by
            by_cases h1 : c u = 0 ∧ c v = 0
            · by_cases h2 : c r = 2 <;> simp [h1, h2, mul_comm]
            · simp only [h1, ↓reduceIte]; split_ifs with h; exact absurd ⟨h.1, h.2.1⟩ h1; simp
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => by
          by_cases h1 : c u = 0 ∧ c v = 0
          · simp only [h1, and_self, ↓reduceIte, Finset.mul_sum]
          · simp [h1]
      have hs3 : ∑ r ∈ S, (1 - α r * γ r) * (A r).det =
          ∑ c ∈ validCounts 3 n, if c u = 0 ∧ c v = 0 then
            tensorCountLaw (detTensor 3 Y) c * ∑ r ∈ S, (1 - α r * γ r) * (if c r = 3 then 1 else 0) else 0 := by
        have h1 : ∀ r ∈ S, (1 - α r * γ r) * (A r).det =
            ∑ c ∈ validCounts 3 n, if c u = 0 ∧ c v = 0 then
              tensorCountLaw (detTensor 3 Y) c * ((1 - α r * γ r) * (if c r = 3 then 1 else 0)) else 0 := fun r hr => by
          rw [← (hcr23_00 r hr).2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by
            by_cases h1 : c u = 0 ∧ c v = 0
            · by_cases h2 : c r = 3 <;> simp [h1, h2, mul_comm]
            · simp only [h1, ↓reduceIte]; split_ifs with h; exact absurd ⟨h.1, h.2.1⟩ h1; simp
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => by
          by_cases h1 : c u = 0 ∧ c v = 0
          · simp only [h1, and_self, ↓reduceIte, Finset.mul_sum]
          · simp [h1]
      rw [hs2, hs3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c hc => ?_
      by_cases h1 : c u = 0 ∧ c v = 0
      · have htot := hsumS c hc; rw [h1.1, h1.2] at htot
        simp only [h1, and_self, ↓reduceIte, hprod_w, hw_deg3 c hc htot]; ring
      · simp [h1]
    exact ⟨hM00, hM10, hM01, hM11⟩
  -- Now prove the inequality when `B_Y = ∑ r ∈ S, (Y r)ᵀ * Y r` is strictly PD (`B_Y.det ≠ 0`)!
  have h_pd : ∀ (Y : Fin n → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < dotProduct v ((∑ r ∈ S, (Y r).transpose * Y r).mulVec v)) →
      let MY (i j : ℕ) := ∑ c ∈ validCounts 3 n,
        if c u = i ∧ c v = j then tensorCountLaw (detTensor 3 Y) c * ∏ r : Fin n, w r (c r) else 0
      MY 0 0 * MY 1 1 ≤ MY 1 0 * MY 0 1 := by
    intro Y hBpd MY
    let B := ∑ r ∈ S, (Y r).transpose * Y r
    have hBH : B.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp only [B, Matrix.transpose_sum, Matrix.transpose_mul, Matrix.transpose_transpose]
    -- Compute `Q = B^{-1/2}` via Spectral Theorem so `Qᵀ * B * Q = 1`!
    let U : Matrix (Fin 3) (Fin 3) ℝ := (hBH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
    let ev : Fin 3 → ℝ := hBH.eigenvalues
    have hev_pos : ∀ k : Fin 3, 0 < ev k := fun k => by
      have heig := hBH.eigenvalues_eq k
      simp only [RCLike.re_to_real, star_trivial] at heig
      dsimp only [ev]; rw [heig]
      refine hBpd _ ?_
      intro h0
      have h1 := (hBH.eigenvectorBasis.orthonormal).1 k
      rw [show (hBH.eigenvectorBasis k : EuclideanSpace ℝ (Fin 3)) = 0 from
        (WithLp.equiv 2 (Fin 3 → ℝ)).injective h0] at h1
      norm_num at h1
    have hU_orth : U.transpose * U = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp hBH.eigenvectorUnitary.2
      simpa only [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hB_diag : U.transpose * B * U = Matrix.diagonal ev := by
      have h := hBH.conjStarAlgAut_star_eigenvectorUnitary
      simpa only [U, ev, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose, RCLike.ofReal_real_eq_id, Function.id_comp] using h
    let Q : Matrix (Fin 3) (Fin 3) ℝ := U * Matrix.diagonal (fun k => (Real.sqrt (ev k))⁻¹)
    let W : Fin n → Matrix (Fin 3) (Fin 3) ℝ := fun r => Y r * Q
    have hUdet_sq : U.det ^ 2 = 1 := by
      have := congrArg Matrix.det hU_orth
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at this; exact this
    have hQdet_sq : 0 < Q.det ^ 2 := by
      rw [Matrix.det_mul, mul_pow, hUdet_sq, one_mul, Matrix.det_diagonal]
      exact sq_pos_of_pos (Finset.prod_pos fun k _ => inv_pos.mpr (Real.sqrt_pos.mpr (hev_pos k)))
    have hBW_one : ∑ r ∈ S, (W r).transpose * W r = 1 := by
      have h1 : ∑ r ∈ S, (W r).transpose * W r = Q.transpose * B * Q := by
        simp only [B, W, Matrix.transpose_mul, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by simp only [Matrix.mul_assoc]
      rw [h1]
      dsimp only [Q]
      rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
      calc Matrix.diagonal (fun k => (Real.sqrt (ev k))⁻¹) * U.transpose * B *
            (U * Matrix.diagonal (fun k => (Real.sqrt (ev k))⁻¹))
          = Matrix.diagonal (fun k => (Real.sqrt (ev k))⁻¹) * (U.transpose * B * U) *
            Matrix.diagonal (fun k => (Real.sqrt (ev k))⁻¹) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun k => (Real.sqrt (ev k))⁻¹) * Matrix.diagonal ev *
            Matrix.diagonal (fun k => (Real.sqrt (ev k))⁻¹) := by rw [hB_diag]
        _ = 1 := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
            congr 1; ext k
            have hsq : Real.sqrt (ev k) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hev_pos k))
            field_simp; exact (Real.sq_sqrt (le_of_lt (hev_pos k))).symm
    -- Apply `hM_formulas W` + `adj3_weighted_psd_of_sum_eq_one` + `lagrange_adj3`!
    obtain ⟨hW00, hW10, hW01, hW11⟩ := hM_formulas W
    let AW (r : Fin n) := (W r).transpose * W r
    let GW := (1 : Matrix (Fin 3) (Fin 3) ℝ) - ∑ r ∈ S, (1 - α r) • Matrix.adjugate (AW r)
    let ZW := (1 : ℝ) - ∑ r ∈ S, (1 - α r) * Matrix.trace (Matrix.adjugate (AW r) * (1 - AW r)) -
      ∑ r ∈ S, (1 - α r * γ r) * (AW r).det
    have hAW_H : ∀ r ∈ S, (AW r).IsHermitian := fun r _ => by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp only [AW, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hAW_psd : ∀ r ∈ S, ∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v ((AW r).mulVec v) := fun r _ v => by
      simp only [AW]; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, ← sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hGW_sym : GW.transpose = GW := by
      dsimp only [GW]
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_sum]
      congr 1; refine Finset.sum_congr rfl fun r hr => ?_
      rw [Matrix.transpose_smul, Matrix.adjugate_transpose]
      have h := hAW_H r hr
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
      rw [h]
    have hMW_ineq :
        (∑ c ∈ validCounts 3 n, if c u = 0 ∧ c v = 0 then tensorCountLaw (detTensor 3 W) c * ∏ r : Fin n, w r (c r) else 0) *
        (∑ c ∈ validCounts 3 n, if c u = 1 ∧ c v = 1 then tensorCountLaw (detTensor 3 W) c * ∏ r : Fin n, w r (c r) else 0) ≤
        (∑ c ∈ validCounts 3 n, if c u = 1 ∧ c v = 0 then tensorCountLaw (detTensor 3 W) c * ∏ r : Fin n, w r (c r) else 0) *
        (∑ c ∈ validCounts 3 n, if c u = 0 ∧ c v = 1 then tensorCountLaw (detTensor 3 W) c * ∏ r : Fin n, w r (c r) else 0) := by
      dsimp only at hW00 hW10 hW01 hW11
      rw [hW00, hW10, hW01, hW11]
      simp only [hBW_one, Matrix.det_one, Matrix.adjugate_one, Matrix.one_mulVec]
      change ZW * (∑ a : Fin 3, ∑ b : Fin 3, dotProduct (cross3 (W u a) (W v b)) (cross3 (W u a) (W v b))) ≤
        (∑ a : Fin 3, dotProduct (W u a) (GW.mulVec (W u a))) *
        (∑ b : Fin 3, dotProduct (W v b) (GW.mulVec (W v b)))
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      have hadj := adj3_weighted_psd_of_sum_eq_one S AW hAW_H hAW_psd hBW_one α γ
        (fun r hr => hγ0 r (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)) (Finset.ne_of_mem_erase hr))
        (fun r hr => hγα r (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)) (Finset.ne_of_mem_erase hr))
        (fun r hr => hα1 r (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)) (Finset.ne_of_mem_erase hr))
        (cross3 (W u a) (W v b))
      have hlag := lagrange_adj3 GW hGW_sym (W u a) (W v b)
      have hsq : 0 ≤ dotProduct (W u a) (GW.mulVec (W v b)) ^ 2 := sq_nonneg _
      dsimp only at hadj
      linarith
    have hscale : ∀ i j,
        (∑ c ∈ validCounts 3 n, if c u = i ∧ c v = j then tensorCountLaw (detTensor 3 W) c * ∏ r : Fin n, w r (c r) else 0) =
        Q.det ^ 2 * MY i j := fun i j => by
      dsimp only [MY]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hlaw : tensorCountLaw (detTensor 3 W) c = Q.det ^ 2 * tensorCountLaw (detTensor 3 Y) c := by
        unfold tensorCountLaw; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by split_ifs; exact detTensor_mul_right 3 Y Q a; rw [mul_zero]
      split_ifs <;> simp [hlaw, mul_assoc]
    rw [hscale, hscale, hscale, hscale] at hMW_ineq
    have hQ4 : 0 < (Q.det ^ 2) ^ 2 := sq_pos_of_pos hQdet_sq
    nlinarith
  -- Handle `S = ∅` (then `M 1 1 = 0` since `c u + c v = 2 < 3`!) vs `S.Nonempty` (perturb one `r₀ ∈ S` by `ε • 1` as `ε → 0⁺`)!
  by_cases hS : S.Nonempty
  · obtain ⟨r₀, hr₀S⟩ := hS
    -- Perturb `X r₀ ↦ X r₀ + ε • 1` (for `ε = 1 / (k + 1)` avoiding roots of `det(X r₀ + ε • 1) = 0`):
    -- Wait: `(X r₀ + ε • 1)ᵀ (X r₀ + ε • 1) ≻ 0` whenever `(X r₀ + ε • 1).det ≠ 0`!
    let Xε (ε : ℝ) : Fin n → Matrix (Fin 3) (Fin 3) ℝ :=
      fun r => if r = r₀ then X r₀ + ε • (1 : Matrix (Fin 3) (Fin 3) ℝ) else X r
    let Mε (ε : ℝ) (i j : ℕ) : ℝ := ∑ c ∈ validCounts 3 n,
      if c u = i ∧ c v = j then tensorCountLaw (detTensor 3 (Xε ε)) c * ∏ r : Fin n, w r (c r) else 0
    -- `(X r₀ + ε • 1).det` is a nonzero polynomial in `ε`, so it's nonzero for all large `k` at `ε = 1 / (k + 1)`!
    have hev : ∀ᶠ (k : ℕ) in atTop, (Xε ((1 : ℝ) / ((k : ℝ) + 1)) r₀).det ≠ 0 := by
      filter_upwards [eventually_det3_add_smul_one_ne_zero (X r₀)] with k hk
      simpa [Xε] using hk
    -- Continuity of `ε ↦ Mε ε i j` via `hM_formulas (Xε ε)` (or direct polynomial sum)!
    have hcont_fsum : ∀ {ι : Type} (t : Finset ι) (f : ι → ℝ → ℝ),
        (∀ x ∈ t, Continuous (f x)) → Continuous (fun ε => ∑ x ∈ t, f x ε) := by
      intro ι t f hf; classical
      induction t using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a t ha ih =>
          simp only [Finset.sum_insert ha]
          exact (hf a (Finset.mem_insert_self a t)).add (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have hcont_fprod : ∀ {ι : Type} (t : Finset ι) (f : ι → ℝ → ℝ),
        (∀ x ∈ t, Continuous (f x)) → Continuous (fun ε => ∏ x ∈ t, f x ε) := by
      intro ι t f hf; classical
      induction t using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a t ha ih =>
          simp only [Finset.prod_insert ha]
          exact (hf a (Finset.mem_insert_self a t)).mul (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have hcont_M : ∀ i j, Continuous (fun ε : ℝ => Mε ε i j) := fun i j => by
      dsimp only [Mε]
      refine hcont_fsum _ _ fun c _ => ?_
      by_cases huvc : c u = i ∧ c v = j
      · simp only [huvc, and_self, ↓reduceIte]
        refine Continuous.mul ?_ continuous_const
        show Continuous (fun ε : ℝ => ∑ a : Fin 3 → Fin n,
          if occupancy a = c then (detTensor 3 (Xε ε)).coeff a else 0)
        refine hcont_fsum _ _ fun a _ => ?_
        by_cases ha : occupancy a = c
        · simp only [ha, ↓reduceIte]
          show Continuous (fun ε : ℝ => (1 / (Nat.factorial 3 : ℝ)) *
            ∑ q : Fin 3 → Fin 3, (Matrix.of fun r s => Xε ε (a r) (q r) s).det ^ 2)
          refine continuous_const.mul (hcont_fsum Finset.univ
          (fun (q : Fin 3 → Fin 3) ε => (Matrix.of fun r s => Xε ε (a r) (q r) s).det ^ 2) fun q _ => Continuous.pow ?_ 2)
          rw [show (fun ε => (Matrix.of fun r s => Xε ε (a r) (q r) s).det) =
              (fun ε => ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
                ∏ r : Fin 3, Xε ε (a (σ r)) (q (σ r)) r) from funext fun ε => by
                simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul, Matrix.of_apply]]
          refine hcont_fsum Finset.univ _ fun σ _ =>
            continuous_const.mul (hcont_fprod Finset.univ
              (fun r ε => Xε ε (a (σ r)) (q (σ r)) r) fun r _ => by
                dsimp only [Xε]
                by_cases h : a (σ r) = r₀
                · simp only [h, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
                  exact continuous_const.add (continuous_id.mul continuous_const)
                · simp only [h, ↓reduceIte]; exact continuous_const)
        · simp only [ha, ↓reduceIte]; exact continuous_const
      · simp only [huvc, ↓reduceIte]; exact continuous_const
    have hM0 : ∀ i j, Mε 0 i j = M i j := fun i j => by
      dsimp only [Mε, M, Xε]
      have hX0 : (fun r : Fin n => if r = r₀ then X r₀ + (0 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) else X r) = X := by
        funext r; split_ifs with hr; subst hr; simp; rfl
      rw [hX0]
    have hMtend : ∀ i j, Tendsto (fun k : ℕ => Mε ((1 : ℝ) / ((k : ℝ) + 1)) i j) atTop (𝓝 (M i j)) := fun i j => by
      rw [← hM0 i j]
      exact ((hcont_M i j).tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    refine le_of_tendsto_of_tendsto
      ((hMtend 0 0).mul (hMtend 1 1))
      ((hMtend 1 0).mul (hMtend 0 1))
      (hev.mono fun k hk => h_pd (Xε ((1 : ℝ) / ((k : ℝ) + 1))) fun z hz => ?_)
    rw [Matrix.sum_mulVec, dotProduct_sum]
    have hpos_r0 : 0 < dotProduct z (((Xε ((1 : ℝ) / ((k : ℝ) + 1)) r₀).transpose *
        Xε ((1 : ℝ) / ((k : ℝ) + 1)) r₀).mulVec z) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      have hne : (Xε ((1 : ℝ) / ((k : ℝ) + 1)) r₀).mulVec z ≠ 0 := by
        intro h0; apply hz
        have := congrArg (fun v => (Xε ((1 : ℝ) / ((k : ℝ) + 1)) r₀)⁻¹.mulVec v) h0
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hk),
            Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
      have hex : ∃ i : Fin 3, (Xε ((1 : ℝ) / ((k : ℝ) + 1)) r₀).mulVec z i ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      simp only [dotProduct, ← sq]
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
        (Finset.single_le_sum (f := fun i => ((Xε ((1 : ℝ) / ((k : ℝ) + 1)) r₀).mulVec z i) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀))
    have hnn_all : ∀ r ∈ S, 0 ≤ dotProduct z (((Xε ((1 : ℝ) / ((k : ℝ) + 1)) r).transpose *
        Xε ((1 : ℝ) / ((k : ℝ) + 1)) r).mulVec z) := fun r _ => by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, ← sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact lt_of_lt_of_le hpos_r0 (Finset.single_le_sum hnn_all hr₀S)
  · -- `S = ∅` (so `n = 2`), hence `M 1 1 = 0`!
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hM11_0 : M 1 1 = 0 := by
      apply Finset.sum_eq_zero; intro c hc
      split_ifs with huvc
      · exfalso
        have htot := mem_validCounts.mp hc
        have hv_in : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
          Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
            ← Finset.add_sum_erase (Finset.univ.erase u) _ hv_in,
            show (Finset.univ.erase u).erase v = S from rfl, hS, Finset.sum_empty] at htot
        omega
      · rfl
    rw [hM11_0, mul_zero]
    have hnn : ∀ i j, 0 ≤ M i j := fun i j => Finset.sum_nonneg fun c _ => by
      split_ifs
      · refine mul_nonneg (Finset.sum_nonneg fun a _ => by split_ifs; exact detTensor_coeff_nonneg 3 X a; exact le_rfl)
          (Finset.prod_nonneg fun r _ => ?_)
        dsimp only [w]; split_ifs with h1 h2 h3
        · exact zero_le_one
        · exact zero_le_one
        · push Not at h1; exact le_trans (hγ0 r h1.1 h1.2) (hγα r h1.1 h1.2)
        · push Not at h1; exact mul_nonneg (le_trans (hγ0 r h1.1 h1.2) (hγα r h1.1 h1.2)) (hγ0 r h1.1 h1.2)
      · exact le_rfl
    exact mul_nonneg (hnn 1 0) (hnn 0 1)

/-! ### Part 3: General `PF₂` Weights (All `n`), Full `PF2RR2 3 n`, and Full All-`n` General-`PF₂` CNA -/

/-- **MAIN THEOREM 1 (`det3_allN_pf2_minor0011`)**:
For **every** `n : ℕ`, **every** `X : Fin n → Matrix (Fin 3) (Fin 3) ℝ`, **every** `u ≠ v : Fin n`,
and **every** tuple of general `PF₂` weights `w : Fin n → ℕ → ℝ`, the `(u, v)` marginal table `M`
of `tensorCountLaw (detTensor 3 X)` weighted by `w` satisfies `M 0 0 * M 1 1 ≤ M 1 0 * M 0 1`. -/
theorem det3_allN_pf2_minor0011 {n : ℕ}
    (X : Fin n → Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin n) (huv : u ≠ v)
    (w : Fin n → ℕ → ℝ) (hw : ∀ r, IsPF2Seq (w r)) :
    let M (i j : ℕ) : ℝ := ∑ c ∈ validCounts 3 n,
      if c u = i ∧ c v = j then tensorCountLaw (detTensor 3 X) c * ∏ r : Fin n, w r (c r) else 0
    M 0 0 * M 1 1 ≤ M 1 0 * M 0 1 := by
  intro M
  -- Factor `w u i * w v j` out so we may assume `w u = 1, w v = 1`.
  let w' : Fin n → ℕ → ℝ := fun r => if r = u ∨ r = v then fun _ => 1 else w r
  have hw'_pf2 : ∀ r, IsPF2Seq (w' r) := fun r => by
    dsimp only [w']; split_ifs
    · exact ⟨fun _ => zero_le_one, fun _ _ _ _ => by simp⟩
    · exact hw r
  suffices hM' :
      let M' (i j : ℕ) : ℝ := ∑ c ∈ validCounts 3 n,
        if c u = i ∧ c v = j then tensorCountLaw (detTensor 3 X) c * ∏ r : Fin n, w' r (c r) else 0
      M' 0 0 * M' 1 1 ≤ M' 1 0 * M' 0 1 by
    have hfac : ∀ i j, M i j = (w u i * w v j) *
        (∑ c ∈ validCounts 3 n, if c u = i ∧ c v = j then
          tensorCountLaw (detTensor 3 X) c * ∏ r : Fin n, w' r (c r) else 0) := fun i j => by
      dsimp only [M]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases huvc : c u = i ∧ c v = j
      · simp only [huvc, and_self, ↓reduceIte]
        have hv_in : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
          Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        have hpw : (∏ r : Fin n, w r (c r)) = (w u i * w v j) * ∏ r : Fin n, w' r (c r) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
              ← Finset.mul_prod_erase (Finset.univ.erase u) _ hv_in]
          conv_rhs =>
            rw [← Finset.mul_prod_erase Finset.univ (fun r => w' r (c r)) (Finset.mem_univ u),
                ← Finset.mul_prod_erase (Finset.univ.erase u) (fun r => w' r (c r)) hv_in]
          simp only [w', ↓reduceIte, true_or, or_true, one_mul, huvc.1, huvc.2]
          rw [← mul_assoc]; congr 1
          refine Finset.prod_congr rfl fun r hr => ?_
          simp [Finset.ne_of_mem_erase hr, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)]
        rw [hpw]; ring
      · simp [huvc]
    rw [hfac, hfac, hfac, hfac]
    have hnn : 0 ≤ (w u 0 * w v 0) * (w u 1 * w v 1) :=
      mul_nonneg (mul_nonneg ((hw u).1 _) ((hw v).1 _)) (mul_nonneg ((hw u).1 _) ((hw v).1 _))
    calc ((w u 0 * w v 0) * _) * ((w u 1 * w v 1) * _)
        = ((w u 0 * w v 0) * (w u 1 * w v 1)) * (_ * _) := by ring
      _ ≤ ((w u 0 * w v 0) * (w u 1 * w v 1)) * (_ * _) := mul_le_mul_of_nonneg_left hM' hnn
      _ = ((w u 1 * w v 0) * _) * ((w u 0 * w v 1) * _) := by ring
  intro M'
  have hM'_nn : ∀ i j, 0 ≤ M' i j := fun i j => Finset.sum_nonneg fun c _ => by
    split_ifs
    · exact mul_nonneg (Finset.sum_nonneg fun a _ => by split_ifs; exact detTensor_coeff_nonneg 3 X a; exact le_rfl)
        (Finset.prod_nonneg fun r _ => (hw'_pf2 r).1 _)
    · exact le_rfl
  let S : Finset (Fin n) := (Finset.univ.erase u).erase v
  let L : Finset (Fin n) := S.filter (fun r => w r 0 = 0)
  by_cases hL0 : L.card = 0
  · -- Case 1: `∀ r ∈ S, 0 < w r 0`!
    -- Rescale `Y r := √(w r 1 / w r 0) • X r` (for `r ∈ S`, `Y u = X u`, `Y v = X v`)!
    -- Then `tensorCountLaw (detTensor 3 Y) c = tensorCountLaw (detTensor 3 X) c * ∏_{r ∈ S} (w r 1 / w r 0)^(c r)`,
    -- and dividing by `∏_{r ∈ S} w r 0 > 0` reduces directly to `det3_allN_normalized_minor`!
    have hw0_pos : ∀ r ∈ S, 0 < w r 0 := fun r hr => by
      have hnot : r ∉ L := by rw [Finset.card_eq_zero.mp hL0]; simp
      have hne : w r 0 ≠ 0 := fun h => hnot (Finset.mem_filter.mpr ⟨hr, h⟩)
      exact lt_of_le_of_ne ((hw r).1 0) (Ne.symm hne)
    let t (r : Fin n) : ℝ := if hr : r ∈ S then w r 1 / w r 0 else 1
    have ht_nn : ∀ r, 0 ≤ t r := fun r => by
      dsimp only [t]; split_ifs with hr
      · exact div_nonneg ((hw r).1 1) (le_of_lt (hw0_pos r hr))
      · exact zero_le_one
    let Y : Fin n → Matrix (Fin 3) (Fin 3) ℝ := fun r => Real.sqrt (t r) • X r
    let α (r : Fin n) : ℝ := if hr : r ∈ S then if w r 1 = 0 then 0 else w r 2 * w r 0 / (w r 1) ^ 2 else 1
    let γ (r : Fin n) : ℝ := if hr : r ∈ S then if w r 2 = 0 then 0 else w r 3 * w r 0 / (w r 2 * w r 1) else 1
    have hγ0 : ∀ r, r ≠ u → r ≠ v → 0 ≤ γ r := fun r hru hrv => by
      have hr : r ∈ S := Finset.mem_erase.mpr ⟨hrv, Finset.mem_erase.mpr ⟨hru, Finset.mem_univ r⟩⟩
      dsimp only [γ]; simp only [hr, ↓reduceDIte]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (mul_nonneg ((hw r).1 3) (le_of_lt (hw0_pos r hr)))
          (mul_nonneg ((hw r).1 2) ((hw r).1 1))
    have hγα : ∀ r, r ≠ u → r ≠ v → γ r ≤ α r := fun r hru hrv => by
      have hr : r ∈ S := Finset.mem_erase.mpr ⟨hrv, Finset.mem_erase.mpr ⟨hru, Finset.mem_univ r⟩⟩
      dsimp only [γ, α]; simp only [hr, ↓reduceDIte]
      by_cases hw2 : w r 2 = 0
      · simp only [hw2, ↓reduceIte]
        split_ifs
        · exact le_rfl
        · exact div_nonneg (mul_nonneg le_rfl (le_of_lt (hw0_pos r hr))) (sq_nonneg _)
      · have hw1_ne : w r 1 ≠ 0 := by
          intro h1
          have h := (hw r).2 0 1 1 (by omega)
          simp only [Nat.zero_add, show (1 : ℕ) + 1 = 2 by omega, h1, mul_zero] at h
          have := hw0_pos r hr
          exact hw2 (le_antisymm (by nlinarith [(hw r).1 2]) ((hw r).1 2))
        simp only [hw2, hw1_ne, ↓reduceIte]
        have h1pos : 0 < w r 1 := lt_of_le_of_ne ((hw r).1 1) (Ne.symm hw1_ne)
        have h2pos : 0 < w r 2 := lt_of_le_of_ne ((hw r).1 2) (Ne.symm hw2)
        have h0pos := hw0_pos r hr
        rw [div_le_div_iff₀ (mul_pos h2pos h1pos) (sq_pos_of_pos h1pos)]
        have hpf := (hw r).2 1 2 1 (by omega)
        simp only [show (1 : ℕ) + 1 = 2 by omega, show (2 : ℕ) + 1 = 3 by omega] at hpf
        nlinarith [mul_le_mul_of_nonneg_left hpf (mul_nonneg (le_of_lt h0pos) (le_of_lt h1pos))]
    have hα1 : ∀ r, r ≠ u → r ≠ v → α r ≤ 1 := fun r hru hrv => by
      have hr : r ∈ S := Finset.mem_erase.mpr ⟨hrv, Finset.mem_erase.mpr ⟨hru, Finset.mem_univ r⟩⟩
      dsimp only [α]; simp only [hr, ↓reduceDIte]
      split_ifs with hw1
      · exact zero_le_one
      · have h1pos : 0 < w r 1 := lt_of_le_of_ne ((hw r).1 1) (Ne.symm hw1)
        rw [div_le_one (sq_pos_of_pos h1pos)]
        have hpf := (hw r).2 0 1 1 (by omega)
        simp only [Nat.zero_add, show (1 : ℕ) + 1 = 2 by omega] at hpf
        nlinarith
    have hnorm := det3_allN_normalized_minor Y u v huv α γ hγ0 hγα hα1
    -- Relate `M' i j` to `(∏ r ∈ S, w r 0) * M_norm i j`!
    let w_norm : Fin n → ℕ → ℝ := fun r k =>
      if r = u ∨ r = v then 1 else if k ≤ 1 then 1 else if k = 2 then α r else α r * γ r
    have hlawY : ∀ c ∈ validCounts 3 n,
        tensorCountLaw (detTensor 3 Y) c = tensorCountLaw (detTensor 3 X) c * ∏ r : Fin n, (t r) ^ (c r) := fun c _ => by
      unfold tensorCountLaw
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : occupancy a = c
      · simp only [ha, ↓reduceIte]
        -- `(detTensor 3 Y).coeff a = (detTensor 3 X).coeff a * ∏ i : Fin 3, t (a i)`!
        have hcoeff : (detTensor 3 Y).coeff a = (detTensor 3 X).coeff a * ∏ i : Fin 3, t (a i) := by
          unfold detTensor; dsimp only [Y]
          rw [mul_assoc]; congr 1; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => ?_
          have hmat : (Matrix.of fun i j => (Real.sqrt (t (a i)) • X (a i)) (q i) j) =
              Matrix.diagonal (fun i => Real.sqrt (t (a i))) * Matrix.of fun i j => X (a i) (q i) j := by
            ext i j; simp [Matrix.diagonal_mul]
          rw [hmat, Matrix.det_mul, Matrix.det_diagonal, mul_pow, ← Finset.prod_pow]
          have hsq : (∏ i : Fin 3, Real.sqrt (t (a i)) ^ 2) = ∏ i : Fin 3, t (a i) :=
            Finset.prod_congr rfl fun i _ => Real.sq_sqrt (ht_nn (a i))
          rw [hsq]; ring
        rw [hcoeff]; congr 1
        rw [← ha]
        have hpart : (Finset.univ : Finset (Fin 3)) =
            Finset.univ.biUnion (fun r : Fin n => Finset.univ.filter (fun i => a i = r)) := by
          ext i; simp
        conv_lhs => rw [hpart]
        rw [Finset.prod_biUnion (fun k₁ _ k₂ _ hne => by
          dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro i hi1 hi2
          simp only [Finset.mem_filter] at hi1 hi2; exact hne (hi1.2.symm.trans hi2.2))]
        refine Finset.prod_congr rfl fun r _ => ?_
        have hconst : (∏ i ∈ Finset.univ.filter (fun i : Fin 3 => a i = r), t (a i)) =
            ∏ _i ∈ Finset.univ.filter (fun i : Fin 3 => a i = r), t r :=
          Finset.prod_congr rfl fun i hi => by simp only [Finset.mem_filter] at hi; rw [hi.2]
        rw [hconst, Finset.prod_const, occupancy]
      · simp [ha]
    have hterm_eq : ∀ c ∈ validCounts 3 n,
        (∏ r ∈ S, w r 0) * ((∏ r : Fin n, (t r) ^ (c r)) * ∏ r : Fin n, w_norm r (c r)) =
        ∏ r : Fin n, w' r (c r) := fun c hc => by
      have hv_in : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
        Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      have ht_uv : ∏ r : Fin n, (t r) ^ (c r) = ∏ r ∈ S, (t r) ^ (c r) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
            ← Finset.mul_prod_erase (Finset.univ.erase u) _ hv_in]
        have htu : t u = 1 := by simp [t, S]
        have htv : t v = 1 := by simp [t, S]
        rw [htu, htv, one_pow, one_pow, one_mul, one_mul]
      have hwn_uv : ∏ r : Fin n, w_norm r (c r) = ∏ r ∈ S, w_norm r (c r) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
            ← Finset.mul_prod_erase (Finset.univ.erase u) _ hv_in]
        simp [w_norm, S]
      have hw'_uv : ∏ r : Fin n, w' r (c r) = ∏ r ∈ S, w r (c r) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
            ← Finset.mul_prod_erase (Finset.univ.erase u) _ hv_in]
        simp only [w', ↓reduceIte, true_or, or_true, one_mul]
        refine Finset.prod_congr rfl fun r hr => by
          simp [Finset.ne_of_mem_erase hr, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)]
      rw [ht_uv, hwn_uv, hw'_uv, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r hr => ?_
      have hrv := Finset.ne_of_mem_erase hr
      have hru := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
      have hcr_le : c r ≤ 3 := by
        have htot := mem_validCounts.mp hc
        have := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
        omega
      have h0pos := hw0_pos r hr
      have h0ne := ne_of_gt h0pos
      dsimp only [t, w_norm, α, γ]
      simp only [hr, hru, hrv, or_self, ↓reduceIte, ↓reduceDIte]
      interval_cases hcr : c r
      · simp
      · simp; field_simp
      · by_cases hw1 : w r 1 = 0
        · simp only [hw1, zero_div, zero_pow (by norm_num : 2 ≠ 0), mul_zero, ↓reduceIte,
            show ¬ (2 ≤ 1) by omega]
          have h := (hw r).2 0 1 1 (by omega)
          simp only [Nat.zero_add, show (1 : ℕ) + 1 = 2 by omega, hw1, mul_zero] at h
          exact (le_antisymm (by nlinarith [(hw r).1 2]) ((hw r).1 2)).symm
        · simp only [hw1, ↓reduceIte, show ¬ (2 ≤ 1) by omega]; field_simp
      · by_cases hw1 : w r 1 = 0
        · simp only [hw1, zero_div, zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_mul, ↓reduceIte,
            show ¬ (3 ≤ 1) by omega, show (3 : ℕ) ≠ 2 by omega]
          have h2 : w r 2 = 0 := by
            have h := (hw r).2 0 1 1 (by omega)
            simp only [Nat.zero_add, show (1 : ℕ) + 1 = 2 by omega, hw1, mul_zero] at h
            exact le_antisymm (by nlinarith [(hw r).1 2]) ((hw r).1 2)
          have h3 : w r 3 = 0 := by
            have h := (hw r).2 0 1 2 (by omega)
            simp only [Nat.zero_add, show (1 : ℕ) + 2 = 3 by omega, h2, zero_mul] at h
            exact le_antisymm (by nlinarith [(hw r).1 3]) ((hw r).1 3)
          exact h3.symm
        · by_cases hw2 : w r 2 = 0
          · simp only [hw1, hw2, ↓reduceIte, mul_zero, show ¬ (3 ≤ 1) by omega, show (3 : ℕ) ≠ 2 by omega]
            have h3 : w r 3 = 0 := by
              have h := (hw r).2 0 1 2 (by omega)
              simp only [Nat.zero_add, show (1 : ℕ) + 2 = 3 by omega, hw2, zero_mul] at h
              exact le_antisymm (by nlinarith [(hw r).1 3]) ((hw r).1 3)
            exact h3.symm
          · simp only [hw1, hw2, ↓reduceIte, show ¬ (3 ≤ 1) by omega, show (3 : ℕ) ≠ 2 by omega]; field_simp
    have hM'_eq : ∀ i j, M' i j = (∏ r ∈ S, w r 0) *
        (∑ c ∈ validCounts 3 n, if c u = i ∧ c v = j then
          tensorCountLaw (detTensor 3 Y) c * ∏ r : Fin n, w_norm r (c r) else 0) := fun i j => by
      dsimp only [M']; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      by_cases huvc : c u = i ∧ c v = j
      · simp only [huvc, and_self, ↓reduceIte, hlawY c hc]
        rw [← hterm_eq c hc]; ring
      · simp [huvc]
    have hW0_pos : 0 < ∏ r ∈ S, w r 0 := Finset.prod_pos hw0_pos
    dsimp only at hnorm
    rw [hM'_eq, hM'_eq, hM'_eq, hM'_eq]
    have hsq : 0 < (∏ r ∈ S, w r 0) ^ 2 := sq_pos_of_pos hW0_pos
    nlinarith
  · by_cases hL1 : L.card = 1
    · -- Case 2: `L = {r₀}` (exactly one background block has `w r₀ 0 = 0`)!
      -- Replace every `r ∈ S \ {r₀}` by its exponential tangent `w̃ r k = w r 0 * (w r 1 / w r 0)^k` (`IsPSMult 3`)!
      -- On `c r₀ ≥ 1`:
      --   - `(1, 1), (1, 0), (0, 1)` have `c r ≤ 1` for all `r ∈ S \ {r₀}` -> exact equality!
      --   - `(0, 0)` has `c r ≤ 2` for all `r ∈ S \ {r₀}` -> `w r k ≤ w̃ r k` by log-concavity!
      -- Then apply rung `k = 1` (`pf2TiltRR2_one 3 n`) via `X_ε` perturbation as `ε → 0⁺`!
      obtain ⟨r₀, hL_eq⟩ := Finset.card_eq_one.mp hL1
      have hr₀L : r₀ ∈ L := by rw [hL_eq]; exact Finset.mem_singleton_self r₀
      have hr₀S : r₀ ∈ S := (Finset.mem_filter.mp hr₀L).1
      have hr₀0 : w r₀ 0 = 0 := (Finset.mem_filter.mp hr₀L).2
      have hw0_pos : ∀ r ∈ S, r ≠ r₀ → 0 < w r 0 := fun r hr hne => by
        have hnot : r ∉ L := by rw [hL_eq]; simp [hne]
        exact lt_of_le_of_ne ((hw r).1 0) (fun h => hnot (Finset.mem_filter.mpr ⟨hr, h.symm⟩))
      let wExp : Fin n → ℕ → ℝ := fun r k =>
        if r = u ∨ r = v then 1
        else if r = r₀ then w r₀ k
        else w r 0 * (w r 1 / w r 0) ^ k
      have hwExp_pf2 : ∀ r, IsPF2Seq (wExp r) := fun r => by
        dsimp only [wExp]; split_ifs with h1 h2
        · exact ⟨fun _ => zero_le_one, fun _ _ _ _ => by simp⟩
        · exact hw r₀
        · push Not at h1
          have hrS : r ∈ S := Finset.mem_erase.mpr ⟨h1.2, Finset.mem_erase.mpr ⟨h1.1, Finset.mem_univ r⟩⟩
          have h0pos := hw0_pos r hrS h2
          refine ⟨fun k => mul_nonneg (le_of_lt h0pos) (pow_nonneg (div_nonneg ((hw r).1 1) (le_of_lt h0pos)) k),
            fun i j m _ => le_of_eq (by dsimp only; rw [pow_add, pow_add]; ring)⟩
      have hwExp_ps : ∀ r, r ≠ u → r ≠ v → r ∉ ({r₀} : Finset (Fin n)) → IsPSMult 3 (wExp r) := fun r hru hrv hr0 => by
        have hne : r ≠ r₀ := by simpa using hr0
        have hrS : r ∈ S := Finset.mem_erase.mpr ⟨hrv, Finset.mem_erase.mpr ⟨hru, Finset.mem_univ r⟩⟩
        have h0pos := hw0_pos r hrS hne
        have ht_nn : 0 ≤ w r 1 / w r 0 := div_nonneg ((hw r).1 1) (le_of_lt h0pos)
        refine ⟨w r 0, fun _ => 1, fun _ => w r 1 / w r 0, le_of_lt h0pos, fun _ => zero_le_one,
          fun _ => ht_nn, fun m hm => ?_⟩
        simp only [wExp, hru, hrv, hne, or_self, ↓reduceIte, RealStablePolyaSchur.factorMult]
        have hfp : ∀ j : ℕ, RealStablePolyaSchur.factorPoly j (fun _ => (1 : ℝ)) (fun _ => w r 1 / w r 0) =
            (Polynomial.C (w r 1 / w r 0) * Polynomial.X + 1) ^ j := by
          intro j; induction j with
          | zero => simp [RealStablePolyaSchur.factorPoly]
          | succ j ih => rw [RealStablePolyaSchur.factorPoly_succ, ih, pow_succ, mul_comm]; simp [add_comm]
        rw [hfp 3]
        have hcoeff : ((Polynomial.C (w r 1 / w r 0) * Polynomial.X + 1) ^ 3).coeff m =
            (Nat.choose 3 m : ℝ) * (w r 1 / w r 0) ^ m := by
          have hbin := add_pow (Polynomial.C (w r 1 / w r 0) * Polynomial.X) (1 : Polynomial ℝ) 3
          change (Polynomial.lcoeff ℝ m) _ = _
          rw [hbin, map_sum]
          rw [Finset.sum_eq_single m]
          · simp only [Polynomial.lcoeff_apply, one_pow, mul_one, mul_pow, ← Polynomial.C_pow,
              Polynomial.coeff_mul_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              ↓reduceIte]
            ring
          · intro k _ hkm
            simp only [Polynomial.lcoeff_apply, one_pow, mul_one, mul_pow, ← Polynomial.C_pow,
              Polynomial.coeff_mul_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              Ne.symm hkm, ↓reduceIte, mul_zero, zero_mul]
          · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
        rw [hcoeff, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne')]
      -- Compare `M' i j` with `MExp i j`:
      let MExp (i j : ℕ) : ℝ := ∑ c ∈ validCounts 3 n,
        if c u = i ∧ c v = j then tensorCountLaw (detTensor 3 X) c * ∏ r : Fin n, wExp r (c r) else 0
      have hcr0_eq : ∀ c ∈ validCounts 3 n, c r₀ = 0 →
          (∏ r : Fin n, w' r (c r)) = 0 ∧ (∏ r : Fin n, wExp r (c r)) = 0 := fun c _ h0 => by
        have hrv := Finset.ne_of_mem_erase hr₀S
        have hru := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr₀S)
        exact ⟨Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [w', hru, hrv, h0, hr₀0]),
               Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [wExp, hru, hrv, h0, hr₀0])⟩
      have hMeq_11 : M' 1 1 = MExp 1 1 := by
        refine Finset.sum_congr rfl fun c hc => ?_
        by_cases huvc : c u = 1 ∧ c v = 1
        · simp only [huvc, and_self, ↓reduceIte]
          by_cases h0 : c r₀ = 0
          · rw [(hcr0_eq c hc h0).1, (hcr0_eq c hc h0).2]
          · congr 1; refine Finset.prod_congr rfl fun r _ => ?_
            dsimp only [w', wExp]; split_ifs with h1 h2
            · rfl
            · subst h2; rfl
            · push Not at h1
              have htot := mem_validCounts.mp hc
              have hcr : c r = 0 := by
                have hsub : ({u, v, r₀, r} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
                have hle := Finset.sum_le_sum_of_subset (f := c) hsub
                have hr₀u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr₀S)
                have hr₀v := Finset.ne_of_mem_erase hr₀S
                rw [Finset.sum_insert (by simp [huv, hr₀u.symm, Ne.symm h1.1]),
                    Finset.sum_insert (by simp [hr₀v.symm, Ne.symm h1.2]),
                    Finset.sum_insert (by simp [Ne.symm h2]), Finset.sum_singleton, htot] at hle
                omega
              simp [hcr]
        · simp [huvc]
      have hMeq_10 : M' 1 0 = MExp 1 0 := by
        refine Finset.sum_congr rfl fun c hc => ?_
        by_cases huvc : c u = 1 ∧ c v = 0
        · simp only [huvc, and_self, ↓reduceIte]
          by_cases h0 : c r₀ = 0
          · rw [(hcr0_eq c hc h0).1, (hcr0_eq c hc h0).2]
          · congr 1; refine Finset.prod_congr rfl fun r _ => ?_
            dsimp only [w', wExp]; split_ifs with h1 h2
            · rfl
            · subst h2; rfl
            · push Not at h1
              have hrS : r ∈ S := Finset.mem_erase.mpr ⟨h1.2, Finset.mem_erase.mpr ⟨h1.1, Finset.mem_univ r⟩⟩
              have htot := mem_validCounts.mp hc
              have hcr : c r ≤ 1 := by
                have hsub : ({u, v, r₀, r} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
                have hle := Finset.sum_le_sum_of_subset (f := c) hsub
                have hr₀u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr₀S)
                have hr₀v := Finset.ne_of_mem_erase hr₀S
                rw [Finset.sum_insert (by simp [huv, hr₀u.symm, Ne.symm h1.1]),
                    Finset.sum_insert (by simp [hr₀v.symm, Ne.symm h1.2]),
                    Finset.sum_insert (by simp [Ne.symm h2]), Finset.sum_singleton, htot] at hle
                omega
              have h0ne := ne_of_gt (hw0_pos r hrS h2)
              interval_cases (c r)
              · simp
              · simp; field_simp
        · simp [huvc]
      have hMeq_01 : M' 0 1 = MExp 0 1 := by
        refine Finset.sum_congr rfl fun c hc => ?_
        by_cases huvc : c u = 0 ∧ c v = 1
        · simp only [huvc, and_self, ↓reduceIte]
          by_cases h0 : c r₀ = 0
          · rw [(hcr0_eq c hc h0).1, (hcr0_eq c hc h0).2]
          · congr 1; refine Finset.prod_congr rfl fun r _ => ?_
            dsimp only [w', wExp]; split_ifs with h1 h2
            · rfl
            · subst h2; rfl
            · push Not at h1
              have hrS : r ∈ S := Finset.mem_erase.mpr ⟨h1.2, Finset.mem_erase.mpr ⟨h1.1, Finset.mem_univ r⟩⟩
              have htot := mem_validCounts.mp hc
              have hcr : c r ≤ 1 := by
                have hsub : ({u, v, r₀, r} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
                have hle := Finset.sum_le_sum_of_subset (f := c) hsub
                have hr₀u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr₀S)
                have hr₀v := Finset.ne_of_mem_erase hr₀S
                rw [Finset.sum_insert (by simp [huv, hr₀u.symm, Ne.symm h1.1]),
                    Finset.sum_insert (by simp [hr₀v.symm, Ne.symm h1.2]),
                    Finset.sum_insert (by simp [Ne.symm h2]), Finset.sum_singleton, htot] at hle
                omega
              have h0ne := ne_of_gt (hw0_pos r hrS h2)
              interval_cases (c r)
              · simp
              · simp; field_simp
        · simp [huvc]
      have hMle_00 : M' 0 0 ≤ MExp 0 0 := by
        refine Finset.sum_le_sum fun c hc => ?_
        by_cases huvc : c u = 0 ∧ c v = 0
        · simp only [huvc, and_self, ↓reduceIte]
          by_cases h0 : c r₀ = 0
          · rw [(hcr0_eq c hc h0).1, (hcr0_eq c hc h0).2]
          · refine mul_le_mul_of_nonneg_left ?_
              (Finset.sum_nonneg fun a _ => by split_ifs; exact detTensor_coeff_nonneg 3 X a; exact le_rfl)
            have hprod_le : ∀ (t : Finset (Fin n)),
                (∀ r ∈ t, 0 ≤ w' r (c r)) → (∀ r ∈ t, w' r (c r) ≤ wExp r (c r)) →
                ∏ r ∈ t, w' r (c r) ≤ ∏ r ∈ t, wExp r (c r) := by
              intro t; induction t using Finset.induction_on with
              | empty => intro _ _; simp
              | insert a t ha ih =>
                  intro hnn hle
                  rw [Finset.prod_insert ha, Finset.prod_insert ha]
                  exact mul_le_mul (hle a (Finset.mem_insert_self a t))
                    (ih (fun r hr => hnn r (Finset.mem_insert_of_mem hr))
                        (fun r hr => hle r (Finset.mem_insert_of_mem hr)))
                    (Finset.prod_nonneg fun r hr => hnn r (Finset.mem_insert_of_mem hr))
                    (le_trans (hnn a (Finset.mem_insert_self a t)) (hle a (Finset.mem_insert_self a t)))
            refine hprod_le Finset.univ (fun r _ => (hw'_pf2 r).1 _) (fun r _ => ?_)
            dsimp only [w', wExp]; split_ifs with h1 h2
            · exact le_rfl
            · subst h2; exact le_rfl
            · push Not at h1
              have hrS : r ∈ S := Finset.mem_erase.mpr ⟨h1.2, Finset.mem_erase.mpr ⟨h1.1, Finset.mem_univ r⟩⟩
              have htot := mem_validCounts.mp hc
              have hcr : c r ≤ 2 := by
                have hsub : ({u, v, r₀, r} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
                have hle := Finset.sum_le_sum_of_subset (f := c) hsub
                have hr₀u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr₀S)
                have hr₀v := Finset.ne_of_mem_erase hr₀S
                rw [Finset.sum_insert (by simp [huv, hr₀u.symm, Ne.symm h1.1]),
                    Finset.sum_insert (by simp [hr₀v.symm, Ne.symm h1.2]),
                    Finset.sum_insert (by simp [Ne.symm h2]), Finset.sum_singleton, htot] at hle
                omega
              have h0pos := hw0_pos r hrS h2
              have h0ne := ne_of_gt h0pos
              interval_cases (c r)
              · simp
              · simp; field_simp; exact le_rfl
              · have hpf := (hw r).2 0 1 1 (by omega)
                simp only [Nat.zero_add, show (1 : ℕ) + 1 = 2 by omega] at hpf
                rw [div_pow, mul_div_assoc', le_div_iff₀ (sq_pos_of_pos h0pos)]
                nlinarith
        · simp [huvc]
      -- Now apply `pf2TiltRR2_one 3 n` to `detTensor 3 (X_ε)` (perturbing `X u ↦ X u + ε • 1` so `RealStable` holds) and take `ε → 0⁺`!
      have hMExp_ineq : MExp 0 0 * MExp 1 1 ≤ MExp 1 0 * MExp 0 1 := by
        let Xε (ε : ℝ) : Fin n → Matrix (Fin 3) (Fin 3) ℝ :=
          fun r => if r = u then X u + ε • (1 : Matrix (Fin 3) (Fin 3) ℝ) else X r
        let MExpε (ε : ℝ) (i j : ℕ) : ℝ := ∑ c ∈ validCounts 3 n,
          if c u = i ∧ c v = j then tensorCountLaw (detTensor 3 (Xε ε)) c * ∏ r : Fin n, wExp r (c r) else 0
        have hev : ∀ᶠ (k : ℕ) in atTop, (Xε ((1 : ℝ) / ((k : ℝ) + 1)) u).det ≠ 0 := by
          filter_upwards [eventually_det3_add_smul_one_ne_zero (X u)] with k hk
          simpa [Xε] using hk
        have hcont_fsum : ∀ {ι : Type} (t : Finset ι) (f : ι → ℝ → ℝ),
            (∀ x ∈ t, Continuous (f x)) → Continuous (fun ε => ∑ x ∈ t, f x ε) := by
          intro ι t f hf; classical
          induction t using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert a t ha ih =>
              simp only [Finset.sum_insert ha]
              exact (hf a (Finset.mem_insert_self a t)).add (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
        have hcont_fprod : ∀ {ι : Type} (t : Finset ι) (f : ι → ℝ → ℝ),
            (∀ x ∈ t, Continuous (f x)) → Continuous (fun ε => ∏ x ∈ t, f x ε) := by
          intro ι t f hf; classical
          induction t using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert a t ha ih =>
              simp only [Finset.prod_insert ha]
              exact (hf a (Finset.mem_insert_self a t)).mul (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
        have hcont_M : ∀ i j, Continuous (fun ε : ℝ => MExpε ε i j) := fun i j => by
          dsimp only [MExpε]
          refine hcont_fsum _ _ fun c _ => ?_
          by_cases huvc : c u = i ∧ c v = j
          · simp only [huvc, and_self, ↓reduceIte]
            refine Continuous.mul ?_ continuous_const
            show Continuous (fun ε : ℝ => ∑ a : Fin 3 → Fin n,
              if occupancy a = c then (detTensor 3 (Xε ε)).coeff a else 0)
            refine hcont_fsum _ _ fun a _ => ?_
            by_cases ha : occupancy a = c
            · simp only [ha, ↓reduceIte]
              show Continuous (fun ε : ℝ => (1 / (Nat.factorial 3 : ℝ)) *
                ∑ q : Fin 3 → Fin 3, (Matrix.of fun r s => Xε ε (a r) (q r) s).det ^ 2)
              refine continuous_const.mul (hcont_fsum Finset.univ
                (fun (q : Fin 3 → Fin 3) ε => (Matrix.of fun r s => Xε ε (a r) (q r) s).det ^ 2) fun q _ => Continuous.pow ?_ 2)
              rw [show (fun ε => (Matrix.of fun r s => Xε ε (a r) (q r) s).det) =
                  (fun ε => ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
                    ∏ r : Fin 3, Xε ε (a (σ r)) (q (σ r)) r) from funext fun ε => by
                    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul, Matrix.of_apply]]
              refine hcont_fsum Finset.univ _ fun σ _ =>
                continuous_const.mul (hcont_fprod Finset.univ
                  (fun r ε => Xε ε (a (σ r)) (q (σ r)) r) fun r _ => by
                    dsimp only [Xε]
                    by_cases h : a (σ r) = u
                    · simp only [h, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
                      exact continuous_const.add (continuous_id.mul continuous_const)
                    · simp only [h, ↓reduceIte]; exact continuous_const)
            · simp only [ha, ↓reduceIte]; exact continuous_const
          · simp only [huvc, ↓reduceIte]; exact continuous_const
        have hM0 : ∀ i j, MExpε 0 i j = MExp i j := fun i j => by
          dsimp only [MExpε, MExp, Xε]
          have hX0 : (fun r : Fin n => if r = u then X u + (0 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) else X r) = X := by
            funext r; split_ifs with hr; subst hr; simp; rfl
          rw [hX0]
        have hMtend : ∀ i j, Tendsto (fun k : ℕ => MExpε ((1 : ℝ) / ((k : ℝ) + 1)) i j) atTop (𝓝 (MExp i j)) := fun i j => by
          rw [← hM0 i j]
          exact ((hcont_M i j).tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
        refine le_of_tendsto_of_tendsto
          ((hMtend 0 0).mul (hMtend 1 1))
          ((hMtend 1 0).mul (hMtend 0 1))
          (hev.mono fun k hk => ?_)
        have hRS := realStable_detTensor 3 (Xε ((1 : ℝ) / ((k : ℝ) + 1))) u hk
        have hrr := pf2TiltRR2_one 3 n (detTensor 3 (Xε ((1 : ℝ) / ((k : ℝ) + 1)))) hRS
          (detTensor_coeff_nonneg 3 _) u v huv wExp hwExp_pf2 ⟨{r₀}, by simp, hwExp_ps⟩ 0 1 0 1 (by omega) (by omega)
        exact hrr.trans (le_of_eq (mul_comm _ _))
      calc M' 0 0 * M' 1 1 ≤ MExp 0 0 * MExp 1 1 := by
            rw [hMeq_11]
            exact mul_le_mul_of_nonneg_right hMle_00 (hMeq_11 ▸ hM'_nn 1 1)
        _ ≤ MExp 1 0 * MExp 0 1 := hMExp_ineq
        _ = M' 1 0 * M' 0 1 := by rw [hMeq_10, hMeq_01]
    · -- Case 3: `L.card ≥ 2` -> `M' 1 1 = 0`!
      have hL2 : 1 < L.card := by omega
      obtain ⟨r₁, hr₁L, r₂, hr₂L, hr₁₂⟩ := Finset.one_lt_card.mp hL2
      have hr₁S := (Finset.mem_filter.mp hr₁L).1
      have hr₂S := (Finset.mem_filter.mp hr₂L).1
      have hr₁0 := (Finset.mem_filter.mp hr₁L).2
      have hr₂0 := (Finset.mem_filter.mp hr₂L).2
      have hM11_0 : M' 1 1 = 0 := by
        apply Finset.sum_eq_zero; intro c hc
        split_ifs with huvc
        · have htot := mem_validCounts.mp hc
          have hsub : ({u, v, r₁, r₂} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset (f := c) hsub
          have hr₁u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr₁S)
          have hr₁v := Finset.ne_of_mem_erase hr₁S
          have hr₂u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr₂S)
          have hr₂v := Finset.ne_of_mem_erase hr₂S
          rw [Finset.sum_insert (by simp [huv, hr₁u.symm, hr₂u.symm]),
              Finset.sum_insert (by simp [hr₁v.symm, hr₂v.symm]),
              Finset.sum_insert (by simp [hr₁₂]), Finset.sum_singleton, htot] at hle
          have hzero : c r₁ = 0 ∨ c r₂ = 0 := by omega
          rcases hzero with h1 | h2
          · rw [Finset.prod_eq_zero (Finset.mem_univ r₁) (by simp [w', hr₁u, hr₁v, h1, hr₁0]), mul_zero]
          · rw [Finset.prod_eq_zero (Finset.mem_univ r₂) (by simp [w', hr₂u, hr₂v, h2, hr₂0]), mul_zero]
        · rfl
      rw [hM11_0, mul_zero]
      exact mul_nonneg (hM'_nn 1 0) (hM'_nn 0 1)

/-- Helper: for any `n : ℕ` and `Y : Fin n → Matrix (Fin 3) (Fin 3) ℝ` with all `Y r` nonsingular,
`detTensor 3 Y` is `RealStable` and `0 < tensorCountLaw (detTensor 3 Y) c` on all `c ∈ validCounts 3 n`. -/
private lemma det3_allN_pos_of_nonsing {n : ℕ} (Y : Fin n → Matrix (Fin 3) (Fin 3) ℝ)
    (hY : ∀ r, (Y r).det ≠ 0) (hn : 0 < n) :
    RealStable (detTensor 3 Y) ∧ ∀ c ∈ validCounts 3 n, 0 < tensorCountLaw (detTensor 3 Y) c := by
  refine ⟨realStable_detTensor 3 Y ⟨0, hn⟩ (hY ⟨0, hn⟩), fun c hc => ?_⟩
  obtain ⟨a, ha⟩ := IntervalUrns.StronglyRayleighAllKBoxes.exists_tuple_of_mem_validCounts hc
  have hcoeff_pos : 0 < (detTensor 3 Y).coeff a := by
    unfold detTensor; dsimp only
    refine mul_pos (by positivity) ?_
    by_contra hle; push Not at hle
    have hall0 : ∀ p : Fin 3 → Fin 3, (Matrix.of fun i j => Y (a i) (p i) j).det = 0 := fun p => by
      have hsq : (Matrix.of fun i j => Y (a i) (p i) j).det ^ 2 ≤ 0 :=
        le_trans (Finset.single_le_sum
          (f := fun q : Fin 3 → Fin 3 => (Matrix.of fun i j => Y (a i) (q i) j).det ^ 2)
          (fun q _ => sq_nonneg _) (Finset.mem_univ p)) hle
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have hcross0 : ∀ p₀ p₁ : Fin 3,
        Y (a 0) p₀ 1 * Y (a 1) p₁ 2 - Y (a 0) p₀ 2 * Y (a 1) p₁ 1 = 0 ∧
        Y (a 0) p₀ 2 * Y (a 1) p₁ 0 - Y (a 0) p₀ 0 * Y (a 1) p₁ 2 = 0 ∧
        Y (a 0) p₀ 0 * Y (a 1) p₁ 1 - Y (a 0) p₀ 1 * Y (a 1) p₁ 0 = 0 := by
      intro p₀ p₁
      let w : Fin 3 → ℝ := ![
        Y (a 0) p₀ 1 * Y (a 1) p₁ 2 - Y (a 0) p₀ 2 * Y (a 1) p₁ 1,
        Y (a 0) p₀ 2 * Y (a 1) p₁ 0 - Y (a 0) p₀ 0 * Y (a 1) p₁ 2,
        Y (a 0) p₀ 0 * Y (a 1) p₁ 1 - Y (a 0) p₀ 1 * Y (a 1) p₁ 0]
      have hYw : (Y (a 2)).mulVec w = 0 := by
        ext p₂
        have hd0 := hall0 ![p₀, p₁, p₂]
        rw [Matrix.det_fin_three] at hd0
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply, w, Fin.isValue] at hd0 ⊢
        linarith
      have hw0 : w = 0 := by
        have := congrArg (fun v => (Y (a 2))⁻¹.mulVec v) hYw
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hY (a 2))),
            Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
      exact ⟨congrFun hw0 0, congrFun hw0 1, congrFun hw0 2⟩
    have hex0 : ∃ p₀ j₀ : Fin 3, Y (a 0) p₀ j₀ ≠ 0 := by
      by_contra h; push Not at h
      apply hY (a 0)
      rw [show Y (a 0) = 0 from by ext p j; exact h p j, Matrix.det_zero]
    obtain ⟨p₀, j₀, hj₀⟩ := hex0
    apply hY (a 1)
    rw [Matrix.det_fin_three]
    fin_cases j₀
    · have hne : Y (a 0) p₀ 0 ≠ 0 := hj₀
      have hr1 : ∀ r : Fin 3, Y (a 1) r 1 = Y (a 1) r 0 * Y (a 0) p₀ 1 / Y (a 0) p₀ 0 := fun r => by
        have h := (hcross0 p₀ r).2.2; field_simp; linarith
      have hr2 : ∀ r : Fin 3, Y (a 1) r 2 = Y (a 1) r 0 * Y (a 0) p₀ 2 / Y (a 0) p₀ 0 := fun r => by
        have h := (hcross0 p₀ r).2.1; field_simp; linarith
      rw [hr1 0, hr1 1, hr1 2, hr2 0, hr2 1, hr2 2]; ring
    · have hne : Y (a 0) p₀ 1 ≠ 0 := hj₀
      have hr0 : ∀ r : Fin 3, Y (a 1) r 0 = Y (a 1) r 1 * Y (a 0) p₀ 0 / Y (a 0) p₀ 1 := fun r => by
        have h := (hcross0 p₀ r).2.2; field_simp; linarith
      have hr2 : ∀ r : Fin 3, Y (a 1) r 2 = Y (a 1) r 1 * Y (a 0) p₀ 2 / Y (a 0) p₀ 1 := fun r => by
        have h := (hcross0 p₀ r).1; field_simp; linarith
      rw [hr0 0, hr0 1, hr0 2, hr2 0, hr2 1, hr2 2]; ring
    · have hne : Y (a 0) p₀ 2 ≠ 0 := hj₀
      have hr0 : ∀ r : Fin 3, Y (a 1) r 0 = Y (a 1) r 2 * Y (a 0) p₀ 0 / Y (a 0) p₀ 2 := fun r => by
        have h := (hcross0 p₀ r).2.1; field_simp; linarith
      have hr1 : ∀ r : Fin 3, Y (a 1) r 1 = Y (a 1) r 2 * Y (a 0) p₀ 1 / Y (a 0) p₀ 2 := fun r => by
        have h := (hcross0 p₀ r).1; field_simp; linarith
      rw [hr0 0, hr0 1, hr0 2, hr1 0, hr1 1, hr1 2]; ring
  unfold tensorCountLaw
  have hterm_nn : ∀ b ∈ (Finset.univ : Finset (Fin 3 → Fin n)),
      0 ≤ if occupancy b = c then (detTensor 3 Y).coeff b else 0 := fun b _ => by
    split_ifs; exact detTensor_coeff_nonneg 3 Y b; exact le_rfl
  have hle := Finset.single_le_sum hterm_nn (Finset.mem_univ a)
  simp only [ha, ↓reduceIte] at hle
  exact lt_of_lt_of_le hcoeff_pos hle

/-- **MAIN THEOREM 2 (`det3_allN_pf2RR2`) — Full All-`n` `PF2RR2` for Every Degree-3 Determinantal Measure**:
For **every** `n : ℕ` and **every** `X : Fin n → Matrix (Fin 3) (Fin 3) ℝ`,
`PF2RR2 3 n (tensorCountLaw (detTensor 3 X))`! -/
theorem det3_allN_pf2RR2 {n : ℕ} (X : Fin n → Matrix (Fin 3) (Fin 3) ℝ) :
    PF2RR2 3 n (tensorCountLaw (detTensor 3 X)) := by
  refine ⟨fun c _ => Finset.sum_nonneg fun a _ => by
    split_ifs; exact detTensor_coeff_nonneg 3 X a; exact le_rfl, ?_⟩
  intro w hw u v huv
  have hn : 0 < n := Fin.pos u
  let w' : Fin n → ℕ → ℝ := fun r => if r = u ∨ r = v then fun _ => 1 else w r
  have hw'_pf2 : ∀ r, IsPF2Seq (w' r) := fun r => by
    dsimp only [w']; split_ifs
    · exact ⟨fun _ => zero_le_one, fun _ _ _ _ => by simp⟩
    · exact hw r
  suffices hM' : RR2 (fun i j => ∑ c ∈ validCounts 3 n,
      if c u = i ∧ c v = j then tensorCountLaw (detTensor 3 X) c * ∏ r : Fin n, w' r (c r) else 0) by
    intro i₁ i₂ j₁ j₂ hi hj
    have hfac : ∀ i j,
        (∑ c ∈ validCounts 3 n, if c u = i ∧ c v = j then
          tensorCountLaw (detTensor 3 X) c * ∏ r : Fin n, w r (c r) else 0) =
        (w u i * w v j) * (∑ c ∈ validCounts 3 n, if c u = i ∧ c v = j then
          tensorCountLaw (detTensor 3 X) c * ∏ r : Fin n, w' r (c r) else 0) := fun i j => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases huvc : c u = i ∧ c v = j
      · simp only [huvc, and_self, ↓reduceIte]
        have hv_in : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
          Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        have hpw : (∏ r : Fin n, w r (c r)) = (w u i * w v j) * ∏ r : Fin n, w' r (c r) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
              ← Finset.mul_prod_erase (Finset.univ.erase u) _ hv_in]
          conv_rhs =>
            rw [← Finset.mul_prod_erase Finset.univ (fun r => w' r (c r)) (Finset.mem_univ u),
                ← Finset.mul_prod_erase (Finset.univ.erase u) (fun r => w' r (c r)) hv_in]
          simp only [w', ↓reduceIte, true_or, or_true, one_mul, huvc.1, huvc.2]
          rw [← mul_assoc]; congr 1
          refine Finset.prod_congr rfl fun r hr => ?_
          simp [Finset.ne_of_mem_erase hr, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)]
        rw [hpw]; ring
      · simp [huvc]
    dsimp only; rw [hfac, hfac, hfac, hfac]
    have hbase := hM' i₁ i₂ j₁ j₂ hi hj
    have hnn : 0 ≤ (w u i₁ * w v j₁) * (w u i₂ * w v j₂) :=
      mul_nonneg (mul_nonneg ((hw u).1 _) ((hw v).1 _)) (mul_nonneg ((hw u).1 _) ((hw v).1 _))
    calc ((w u i₁ * w v j₁) * _) * ((w u i₂ * w v j₂) * _)
        = ((w u i₁ * w v j₁) * (w u i₂ * w v j₂)) * (_ * _) := by ring
      _ ≤ ((w u i₁ * w v j₁) * (w u i₂ * w v j₂)) * (_ * _) := mul_le_mul_of_nonneg_left hbase hnn
      _ = ((w u i₁ * w v j₂) * _) * ((w u i₂ * w v j₁) * _) := by ring
  let S : Finset (Fin n) := (Finset.univ.erase u).erase v
  have hpos_case : ∀ (Y : Fin n → Matrix (Fin 3) (Fin 3) ℝ),
      RealStable (detTensor 3 Y) →
      (∀ c ∈ validCounts 3 n, 0 < tensorCountLaw (detTensor 3 Y) c) →
      RR2 (fun i j => ∑ c ∈ validCounts 3 n,
        if c u = i ∧ c v = j then tensorCountLaw (detTensor 3 Y) c * ∏ r : Fin n, w' r (c r) else 0) := by
    intro Y hRS hpos_law
    let MY (i j : ℕ) : ℝ := ∑ c ∈ validCounts 3 n,
      if c u = i ∧ c v = j then tensorCountLaw (detTensor 3 Y) c * ∏ r : Fin n, w' r (c r) else 0
    have hMY_nn : ∀ i j, 0 ≤ MY i j := fun i j => Finset.sum_nonneg fun c _ => by
      split_ifs
      · exact mul_nonneg (Finset.sum_nonneg fun a _ => by split_ifs; exact detTensor_coeff_nonneg 3 Y a; exact le_rfl)
          (Finset.prod_nonneg fun r _ => (hw'_pf2 r).1 _)
      · exact le_rfl
    have hMY_zero : ∀ i j, 3 < i + j → MY i j = 0 := fun i j hgt => by
      apply Finset.sum_eq_zero; intro c hc
      split_ifs with huvc
      · exfalso
        have htot := mem_validCounts.mp hc
        have hle := Finset.sum_le_sum_of_subset (f := c) (Finset.subset_univ ({u, v} : Finset (Fin n)))
        rw [Finset.sum_pair huv, htot] at hle; omega
      · rfl
    have h0011 : MY 0 0 * MY 1 1 ≤ MY 1 0 * MY 0 1 := det3_allN_pf2_minor0011 Y u v huv w' hw'_pf2
    have h1021 : MY 1 0 * MY 2 1 ≤ MY 2 0 * MY 1 1 := by
      have h := top_diag_adjacent_rr2_all_k (d := 3) (n := n) (detTensor 3 Y) hRS
        (detTensor_coeff_nonneg 3 Y) u v huv w' hw'_pf2 1 0 (by omega)
      simpa only [MY, mul_comm] using h
    have h0112 : MY 0 1 * MY 1 2 ≤ MY 1 1 * MY 0 2 := by
      have h := top_diag_adjacent_rr2_all_k (d := 3) (n := n) (detTensor 3 Y) hRS
        (detTensor_coeff_nonneg 3 Y) u v huv w' hw'_pf2 0 1 (by omega)
      simpa only [MY, mul_comm] using h
    -- Helper: if `MY i j = 0`, every `c ∈ validCounts 3 n` with `c u = i, c v = j` has `∏ r ∈ S, w r (c r) = 0`.
    have hprod_S : ∀ c : Counts n, (∏ r : Fin n, w' r (c r)) = ∏ r ∈ S, w r (c r) := fun c => by
      have hv_in : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
        Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
          ← Finset.mul_prod_erase (Finset.univ.erase u) _ hv_in]
      simp only [w', ↓reduceIte, true_or, or_true, one_mul]
      refine Finset.prod_congr rfl fun r hr => by
        simp [Finset.ne_of_mem_erase hr, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)]
    have hw0_pos_of_sum3 : ∀ i j, i + j = 3 → MY i j ≠ 0 → ∀ r ∈ S, 0 < w r 0 := by
      intro i j hij hne r₀ hr₀S
      have hne0 : w r₀ 0 ≠ 0 := by
        intro h0; apply hne; apply Finset.sum_eq_zero; intro c hc
        split_ifs with huvc
        · rw [hprod_S]
          have htot := mem_validCounts.mp hc
          have hv_in : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
            Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
              ← Finset.add_sum_erase (Finset.univ.erase u) _ hv_in] at htot
          change c u + (c v + ∑ r ∈ S, c r) = 3 at htot
          have hcr0 : c r₀ = 0 := by
            have := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) hr₀S; omega
          rw [Finset.prod_eq_zero hr₀S (by rw [hcr0, h0]), mul_zero]
        · rfl
      exact lt_of_le_of_ne ((hw r₀).1 0) (Ne.symm hne0)
    have hzero_c : ∀ c ∈ validCounts 3 n, ∀ i j, c u = i → c v = j → MY i j = 0 →
        ∏ r ∈ S, w r (c r) = 0 := fun c hc i j hcu hcv hMY0 => by
      have hnn : ∀ x ∈ validCounts 3 n,
          0 ≤ if x u = i ∧ x v = j then tensorCountLaw (detTensor 3 Y) x * ∏ r : Fin n, w' r (x r) else 0 :=
        fun x hx => by
          split_ifs
          · exact mul_nonneg (le_of_lt (hpos_law x hx)) (Finset.prod_nonneg fun r _ => (hw'_pf2 r).1 _)
          · exact le_rfl
      have hle : (if c u = i ∧ c v = j then tensorCountLaw (detTensor 3 Y) c * ∏ r : Fin n, w' r (c r) else 0) ≤ 0 := by
        calc _ ≤ MY i j := Finset.single_le_sum hnn hc
          _ = 0 := hMY0
      simp only [hcu, hcv, and_self, ↓reduceIte, hprod_S] at hle
      have hpos_c := hpos_law c hc
      have hnn_p : 0 ≤ ∏ r ∈ S, w r (c r) := Finset.prod_nonneg fun r _ => (hw r).1 _
      nlinarith
    -- If `∀ r ∈ S, 0 < w r 0`, then `MY 1 1 = 0 → MY 0 0 = 0`, and `MY 1 0 = 0 → MY 0 0 = 0`, and `MY 0 1 = 0 → MY 0 0 = 0`!
    have hM00_of_M11 : (∀ r ∈ S, 0 < w r 0) → MY 1 1 = 0 → MY 0 0 = 0 := fun hw0 h11 => by
      have hw1 : ∀ r ∈ S, w r 1 = 0 := fun r hr => by
        let c : Counts n := fun k => if k = u then 1 else if k = v then 1 else if k = r then 1 else 0
        have hru := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
        have hrv := Finset.ne_of_mem_erase hr
        have hc_mem : c ∈ validCounts 3 n := by
          rw [mem_validCounts]
          have hv_in : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
            Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
              ← Finset.add_sum_erase (Finset.univ.erase u) _ hv_in,
              ← Finset.add_sum_erase S _ hr]
          have hrest : ∑ k ∈ S.erase r, c k = 0 := Finset.sum_eq_zero fun k hk => by
            simp [c, Finset.ne_of_mem_erase hk,
              Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk),
              Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))]
          simp [c, huv.symm, hru, hrv, hrest]
        have hz := hzero_c c hc_mem 1 1 (by simp [c]) (by simp [c, huv.symm]) h11
        rw [← Finset.mul_prod_erase S _ hr] at hz
        have hrest_pos : 0 < ∏ k ∈ S.erase r, w k (c k) := Finset.prod_pos fun k hk => by
          have hkr := Finset.ne_of_mem_erase hk
          have hkS := Finset.mem_of_mem_erase hk
          have hkv := Finset.ne_of_mem_erase hkS
          have hku := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hkS)
          simp only [c, hku, hkv, hkr, ↓reduceIte]; exact hw0 k hkS
        have hcr : c r = 1 := by simp [c, hru, hrv]
        rw [hcr] at hz
        exact (mul_eq_zero.mp hz).resolve_right (ne_of_gt hrest_pos)
      have hw_ge1 : ∀ r ∈ S, ∀ k, 1 ≤ k → w r k = 0 := fun r hr k hk => by
        induction k with
        | zero => omega
        | succ k ih =>
            cases k with
            | zero => exact hw1 r hr
            | succ k =>
                have hpf := (hw r).2 0 (k + 1) 1 (by omega)
                simp only [Nat.zero_add, hw1 r hr] at hpf
                have h0pos := hw0 r hr
                exact le_antisymm (by nlinarith [(hw r).1 (k + 2)]) ((hw r).1 (k + 2))
      apply Finset.sum_eq_zero; intro c hc
      split_ifs with huvc
      · rw [hprod_S]
        have htot := mem_validCounts.mp hc
        have hv_in : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
          Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
            ← Finset.add_sum_erase (Finset.univ.erase u) _ hv_in, huvc.1, huvc.2] at htot
        change 0 + (0 + ∑ r ∈ S, c r) = 3 at htot
        have hex : ∃ r ∈ S, 1 ≤ c r := by
          by_contra hall; push Not at hall
          have h0 : ∑ r ∈ S, c r = 0 := Finset.sum_eq_zero fun r hr => by have := hall r hr; omega
          omega
        obtain ⟨r, hr, hcr⟩ := hex
        rw [Finset.prod_eq_zero hr (hw_ge1 r hr (c r) hcr), mul_zero]
      · rfl
    have hM00_of_sum1 : ∀ i j, i + j = 1 → (∀ r ∈ S, 0 < w r 0) → MY i j = 0 → MY 0 0 = 0 := by
      intro i j hij hw0 hMY0
      -- For every `r ∈ S`, `w r 2 = 0` (hence `w r 3 = 0`), and for every distinct `r₁ ≠ r₂ ∈ S`, `w r₁ 1 * w r₂ 1 = 0`!
      have hw2 : ∀ r ∈ S, w r 2 = 0 := fun r hr => by
        let c : Counts n := fun k => if k = u then i else if k = v then j else if k = r then 2 else 0
        have hru := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
        have hrv := Finset.ne_of_mem_erase hr
        have hc_mem : c ∈ validCounts 3 n := by
          rw [mem_validCounts]
          have hv_in : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
            Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
              ← Finset.add_sum_erase (Finset.univ.erase u) _ hv_in,
              ← Finset.add_sum_erase S _ hr]
          have hrest : ∑ k ∈ S.erase r, c k = 0 := Finset.sum_eq_zero fun k hk => by
            simp [c, Finset.ne_of_mem_erase hk,
              Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk),
              Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))]
          simp [c, huv.symm, hru, hrv, hrest]; omega
        have hz := hzero_c c hc_mem i j (by simp [c]) (by simp [c, huv.symm]) hMY0
        rw [← Finset.mul_prod_erase S _ hr] at hz
        have hrest_pos : 0 < ∏ k ∈ S.erase r, w k (c k) := Finset.prod_pos fun k hk => by
          have hkr := Finset.ne_of_mem_erase hk
          have hkS := Finset.mem_of_mem_erase hk
          have hkv := Finset.ne_of_mem_erase hkS
          have hku := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hkS)
          simp only [c, hku, hkv, hkr, ↓reduceIte]; exact hw0 k hkS
        have hcr : c r = 2 := by simp [c, hru, hrv]
        rw [hcr] at hz
        exact (mul_eq_zero.mp hz).resolve_right (ne_of_gt hrest_pos)
      have hw3 : ∀ r ∈ S, w r 3 = 0 := fun r hr => by
        have hpf := (hw r).2 0 1 2 (by omega)
        simp only [Nat.zero_add, show (1 : ℕ) + 2 = 3 by omega, hw2 r hr, zero_mul] at hpf
        have h0pos := hw0 r hr
        exact le_antisymm (by nlinarith [(hw r).1 3]) ((hw r).1 3)
      have hw11 : ∀ r₁ ∈ S, ∀ r₂ ∈ S, r₁ ≠ r₂ → w r₁ 1 * w r₂ 1 = 0 := fun r₁ hr₁ r₂ hr₂ hne => by
        let c : Counts n := fun k =>
          if k = u then i else if k = v then j else if k = r₁ then 1 else if k = r₂ then 1 else 0
        have hr₁u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr₁)
        have hr₁v := Finset.ne_of_mem_erase hr₁
        have hr₂u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr₂)
        have hr₂v := Finset.ne_of_mem_erase hr₂
        have hr₂_in : r₂ ∈ S.erase r₁ := Finset.mem_erase.mpr ⟨hne.symm, hr₂⟩
        have hc_mem : c ∈ validCounts 3 n := by
          rw [mem_validCounts]
          have hv_in : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
            Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
              ← Finset.add_sum_erase (Finset.univ.erase u) _ hv_in,
              ← Finset.add_sum_erase S _ hr₁,
              ← Finset.add_sum_erase (S.erase r₁) _ hr₂_in]
          have hrest : ∑ k ∈ (S.erase r₁).erase r₂, c k = 0 := Finset.sum_eq_zero fun k hk => by
            have hkr₂ := Finset.ne_of_mem_erase hk
            have hkr₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
            have hkS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
            have hkv := Finset.ne_of_mem_erase hkS
            have hku := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hkS)
            simp [c, hku, hkv, hkr₁, hkr₂]
          simp [c, huv.symm, hr₁u, hr₁v, hr₂u, hr₂v, hne.symm, hrest]; omega
        have hz := hzero_c c hc_mem i j (by simp [c]) (by simp [c, huv.symm]) hMY0
        rw [← Finset.mul_prod_erase S _ hr₁, ← Finset.mul_prod_erase (S.erase r₁) _ hr₂_in] at hz
        have hrest_pos : 0 < ∏ k ∈ (S.erase r₁).erase r₂, w k (c k) := Finset.prod_pos fun k hk => by
          have hkr₂ := Finset.ne_of_mem_erase hk
          have hkr₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
          have hkS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
          have hkv := Finset.ne_of_mem_erase hkS
          have hku := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hkS)
          simp only [c, hku, hkv, hkr₁, hkr₂, ↓reduceIte]; exact hw0 k hkS
        have hcr₁ : c r₁ = 1 := by simp [c, hr₁u, hr₁v]
        have hcr₂ : c r₂ = 1 := by simp [c, hr₂u, hr₂v, hne.symm]
        rw [hcr₁, hcr₂, ← mul_assoc] at hz
        exact (mul_eq_zero.mp hz).resolve_right (ne_of_gt hrest_pos)
      apply Finset.sum_eq_zero; intro c hc
      split_ifs with huvc
      · rw [hprod_S]
        have htot := mem_validCounts.mp hc
        have hv_in : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
          Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
            ← Finset.add_sum_erase (Finset.univ.erase u) _ hv_in, huvc.1, huvc.2] at htot
        change 0 + (0 + ∑ r ∈ S, c r) = 3 at htot
        by_cases hex2 : ∃ r ∈ S, 2 ≤ c r
        · obtain ⟨r, hr, hcr⟩ := hex2
          have hle3 : c r ≤ 3 := by
            have := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) hr; omega
          have h0 : w r (c r) = 0 := by
            interval_cases (c r); exact hw2 r hr; exact hw3 r hr
          rw [Finset.prod_eq_zero hr h0, mul_zero]
        · push Not at hex2
          -- Every `r ∈ S` has `c r ≤ 1`, and `∑ r ∈ S, c r = 3`, so at least 2 distinct `r₁ ≠ r₂ ∈ S` have `c r₁ = c r₂ = 1`!
          have hcard : 1 < (S.filter (fun r => c r = 1)).card := by
            have hsum_eq : ∑ r ∈ S, c r = (S.filter (fun r => c r = 1)).card := by
              rw [Finset.card_eq_sum_ones, Finset.sum_filter]
              refine Finset.sum_congr rfl fun r hr => by
                have := hex2 r hr; interval_cases (c r) <;> simp
            omega
          obtain ⟨r₁, hr₁f, r₂, hr₂f, hne⟩ := Finset.one_lt_card.mp hcard
          obtain ⟨hr₁S, hcr₁⟩ := Finset.mem_filter.mp hr₁f
          obtain ⟨hr₂S, hcr₂⟩ := Finset.mem_filter.mp hr₂f
          rcases mul_eq_zero.mp (hw11 r₁ hr₁S r₂ hr₂S hne) with h1 | h2
          · rw [Finset.prod_eq_zero hr₁S (by rw [hcr₁, h1]), mul_zero]
          · rw [Finset.prod_eq_zero hr₂S (by rw [hcr₂, h2]), mul_zero]
      · rfl
    have h0201 : MY 0 0 * MY 2 1 ≤ MY 0 1 * MY 2 0 := by
      by_cases h21 : MY 2 1 = 0
      · rw [h21, mul_zero]; exact mul_nonneg (hMY_nn 0 1) (hMY_nn 2 0)
      · have hw0 := hw0_pos_of_sum3 2 1 (by omega) h21
        by_cases h10 : MY 1 0 = 0
        · rw [hM00_of_sum1 1 0 (by omega) hw0 h10, zero_mul]; exact mul_nonneg (hMY_nn 0 1) (hMY_nn 2 0)
        · by_cases h11 : MY 1 1 = 0
          · rw [hM00_of_M11 hw0 h11, zero_mul]; exact mul_nonneg (hMY_nn 0 1) (hMY_nn 2 0)
          · have h10_pos : 0 < MY 1 0 := lt_of_le_of_ne (hMY_nn 1 0) (Ne.symm h10)
            have h11_pos : 0 < MY 1 1 := lt_of_le_of_ne (hMY_nn 1 1) (Ne.symm h11)
            have hmul : (MY 0 0 * MY 1 1) * (MY 1 0 * MY 2 1) ≤ (MY 1 0 * MY 0 1) * (MY 2 0 * MY 1 1) :=
              mul_le_mul h0011 h1021 (mul_nonneg (hMY_nn 1 0) (hMY_nn 2 1)) (mul_nonneg (hMY_nn 1 0) (hMY_nn 0 1))
            have hpos : 0 < MY 1 0 * MY 1 1 := mul_pos h10_pos h11_pos
            nlinarith
    have h0102 : MY 0 0 * MY 1 2 ≤ MY 0 2 * MY 1 0 := by
      by_cases h12 : MY 1 2 = 0
      · rw [h12, mul_zero]; exact mul_nonneg (hMY_nn 0 2) (hMY_nn 1 0)
      · have hw0 := hw0_pos_of_sum3 1 2 (by omega) h12
        by_cases h01 : MY 0 1 = 0
        · rw [hM00_of_sum1 0 1 (by omega) hw0 h01, zero_mul]; exact mul_nonneg (hMY_nn 0 2) (hMY_nn 1 0)
        · by_cases h11 : MY 1 1 = 0
          · rw [hM00_of_M11 hw0 h11, zero_mul]; exact mul_nonneg (hMY_nn 0 2) (hMY_nn 1 0)
          · have h01_pos : 0 < MY 0 1 := lt_of_le_of_ne (hMY_nn 0 1) (Ne.symm h01)
            have h11_pos : 0 < MY 1 1 := lt_of_le_of_ne (hMY_nn 1 1) (Ne.symm h11)
            have hmul : (MY 0 0 * MY 1 1) * (MY 0 1 * MY 1 2) ≤ (MY 1 0 * MY 0 1) * (MY 1 1 * MY 0 2) :=
              mul_le_mul h0011 h0112 (mul_nonneg (hMY_nn 0 1) (hMY_nn 1 2)) (mul_nonneg (hMY_nn 1 0) (hMY_nn 0 1))
            have hpos : 0 < MY 0 1 * MY 1 1 := mul_pos h01_pos h11_pos
            nlinarith
    intro i₁ i₂ j₁ j₂ hi hj
    rcases eq_or_lt_of_le hi with rfl | hi_lt
    · exact le_of_eq (by ring)
    rcases eq_or_lt_of_le hj with rfl | hj_lt
    · exact le_of_eq (by ring)
    by_cases hgt : 3 < i₂ + j₂
    · dsimp only
      rw [show (∑ c ∈ validCounts 3 n, if c u = i₂ ∧ c v = j₂ then _ else 0) = MY i₂ j₂ from rfl,
          hMY_zero i₂ j₂ hgt, mul_zero]
      exact mul_nonneg (hMY_nn i₁ j₂) (hMY_nn i₂ j₁)
    · have hcases : (i₁ = 0 ∧ i₂ = 1 ∧ j₁ = 0 ∧ j₂ = 1) ∨
          (i₁ = 1 ∧ i₂ = 2 ∧ j₁ = 0 ∧ j₂ = 1) ∨
          (i₁ = 0 ∧ i₂ = 1 ∧ j₁ = 1 ∧ j₂ = 2) ∨
          (i₁ = 0 ∧ i₂ = 2 ∧ j₁ = 0 ∧ j₂ = 1) ∨
          (i₁ = 0 ∧ i₂ = 1 ∧ j₁ = 0 ∧ j₂ = 2) := by omega
      rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact h0011.trans (le_of_eq (mul_comm _ _))
      · exact h1021.trans (le_of_eq (mul_comm _ _))
      · exact h0112.trans (le_of_eq (mul_comm _ _))
      · exact h0201
      · exact h0102
  -- Pass to `X_ε r = X r + ε • 1` as `ε = 1 / (m + 1) → 0⁺`!
  let Xε (ε : ℝ) : Fin n → Matrix (Fin 3) (Fin 3) ℝ :=
    fun r => X r + ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  let Mε (ε : ℝ) (i j : ℕ) : ℝ := ∑ c ∈ validCounts 3 n,
    if c u = i ∧ c v = j then tensorCountLaw (detTensor 3 (Xε ε)) c * ∏ r : Fin n, w' r (c r) else 0
  have hev_all : ∀ᶠ (m : ℕ) in atTop, ∀ r : Fin n, (Xε ((1 : ℝ) / ((m : ℝ) + 1)) r).det ≠ 0 := by
    rw [Filter.eventually_all]; intro r
    exact eventually_det3_add_smul_one_ne_zero (X r)
  have hcont_fsum : ∀ {ι : Type} (t : Finset ι) (f : ι → ℝ → ℝ),
      (∀ x ∈ t, Continuous (f x)) → Continuous (fun ε => ∑ x ∈ t, f x ε) := by
    intro ι t f hf; classical
    induction t using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a t ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self a t)).add (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
  have hcont_fprod : ∀ {ι : Type} (t : Finset ι) (f : ι → ℝ → ℝ),
      (∀ x ∈ t, Continuous (f x)) → Continuous (fun ε => ∏ x ∈ t, f x ε) := by
    intro ι t f hf; classical
    induction t using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a t ha ih =>
        simp only [Finset.prod_insert ha]
        exact (hf a (Finset.mem_insert_self a t)).mul (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
  have hcont_M : ∀ i j, Continuous (fun ε : ℝ => Mε ε i j) := fun i j => by
    dsimp only [Mε]
    refine hcont_fsum _ _ fun c _ => ?_
    by_cases huvc : c u = i ∧ c v = j
    · simp only [huvc, and_self, ↓reduceIte]
      refine Continuous.mul ?_ continuous_const
      show Continuous (fun ε : ℝ => ∑ a : Fin 3 → Fin n,
        if occupancy a = c then (detTensor 3 (Xε ε)).coeff a else 0)
      refine hcont_fsum _ _ fun a _ => ?_
      by_cases ha : occupancy a = c
      · simp only [ha, ↓reduceIte]
        show Continuous (fun ε : ℝ => (1 / (Nat.factorial 3 : ℝ)) *
          ∑ q : Fin 3 → Fin 3, (Matrix.of fun r s => Xε ε (a r) (q r) s).det ^ 2)
        refine continuous_const.mul (hcont_fsum Finset.univ
          (fun (q : Fin 3 → Fin 3) ε => (Matrix.of fun r s => Xε ε (a r) (q r) s).det ^ 2) fun q _ => Continuous.pow ?_ 2)
        rw [show (fun ε => (Matrix.of fun r s => Xε ε (a r) (q r) s).det) =
            (fun ε => ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              ∏ r : Fin 3, Xε ε (a (σ r)) (q (σ r)) r) from funext fun ε => by
              simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul, Matrix.of_apply]]
        refine hcont_fsum Finset.univ _ fun σ _ =>
          continuous_const.mul (hcont_fprod Finset.univ
            (fun r ε => Xε ε (a (σ r)) (q (σ r)) r) fun r _ => by
              simp only [Xε, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
              exact continuous_const.add (continuous_id.mul continuous_const))
      · simp only [ha, ↓reduceIte]; exact continuous_const
    · simp only [huvc, ↓reduceIte]; exact continuous_const
  have hM0 : ∀ i j, Mε 0 i j =
      ∑ c ∈ validCounts 3 n,
        if c u = i ∧ c v = j then tensorCountLaw (detTensor 3 X) c * ∏ r : Fin n, w' r (c r) else 0 := fun i j => by
    dsimp only [Mε, Xε]
    have hX0 : (fun r : Fin n => X r + (0 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = X := by funext r; simp
    rw [hX0]
  have hMtend : ∀ i j, Tendsto (fun m : ℕ => Mε ((1 : ℝ) / ((m : ℝ) + 1)) i j) atTop
      (𝓝 (∑ c ∈ validCounts 3 n,
        if c u = i ∧ c v = j then tensorCountLaw (detTensor 3 X) c * ∏ r : Fin n, w' r (c r) else 0)) := fun i j => by
    rw [← hM0 i j]
    exact ((hcont_M i j).tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  intro i₁ i₂ j₁ j₂ hi hj
  refine le_of_tendsto_of_tendsto
    ((hMtend i₁ j₁).mul (hMtend i₂ j₂))
    ((hMtend i₁ j₂).mul (hMtend i₂ j₁))
    (hev_all.mono fun m hm => ?_)
  obtain ⟨hRS, hpos_law⟩ := det3_allN_pos_of_nonsing (Xε ((1 : ℝ) / ((m : ℝ) + 1))) hm hn
  exact hpos_case (Xε ((1 : ℝ) / ((m : ℝ) + 1))) hRS hpos_law i₁ i₂ j₁ j₂ hi hj

/-- **MAIN THEOREM 3 (`det3_allN_pf2_cna`) — Full All-`n` Simultaneous General-`PF₂` Negative Association
for Every Degree-3 Determinantal Measure**:
Plugs `det3_allN_pf2RR2` in 1 line into `negCovCounts_of_pf2RR2` (`IntervalRR2.lean`)! -/
theorem det3_allN_pf2_cna {n : ℕ} (X : Fin n → Matrix (Fin 3) (Fin 3) ℝ)
    (w : Fin n → ℕ → ℝ) (hw : ∀ r, IsPF2Seq (w r))
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts 3 (fun c => tensorCountLaw (detTensor 3 X) c * ∏ r : Fin n, w r (c r)) f g :=
  negCovCounts_of_pf2RR2 (det3_allN_pf2RR2 X) w hw I J hIJ f g hf hg

end IntervalUrns.DetDeg3AllNPF2
