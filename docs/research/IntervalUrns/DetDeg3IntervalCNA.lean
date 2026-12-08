import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import research.IntervalUrns.RealStablePolyaSchur

/-!
# Beyond Real Stability: Full All-`n` Interval-Report CNA for Degree-3 Determinantal Polynomials
# and the All-Degree Lower-Cutoff Sum-of-Squares Identity

This file breaks through the **non-Pólya–Schur / non-real-stability-preserving barrier** for
`n ≥ 4` blocks at degree `d = 3` (and proves the all-degree `d ≥ 2` lower-cutoff mechanism):

1. **Part 1 — Universal `3 × 3` Adjugate Sum-of-Squares Identity (`adj3_one_add_tr_sub`,
   `det3_lower_cutoff_sos_id`, `det3_lower_cutoff_rr2`)**:
   For every `3 × 3` matrix `D`, we prove the basis-free polynomial identity
   `adj((1 + tr D) I - D) = (1 + tr D + e₂(D)) I + D + D²`.
   Combined with `⟨u, W u⟩ ⟨v, W v⟩ - ⟨u, W v⟩² = ⟨u × v, adj(W) (u × v)⟩`, this gives a
   manifestly nonnegative Sum-of-Squares certificate for the non-Pólya–Schur lower-cutoff
   inequality `M(0, 0) M(1, 1) ≤ M(1, 0) M(0, 1)` under `B₂ ≥ 1` (`w₂ = (0, 1, 1, 1)`) for
   every `3 × 3` PSD determinantal polynomial `det(x A + y B + z C + w D)`.

2. **Part 2 — All-Degree (`d ≥ 2`), All-`n` Lower-Cutoff Sum-of-Squares Identity
   (`det_all_deg_lower_cutoff_sos`)**:
   For **every** degree `d ≥ 2`, **every** `d₁, …, d_d ≥ 0`, and **every** `α ∈ [0, 1]`,
   the lower-cutoff tilt `w_{r₀} = (α, 1, …, 1)` satisfies the exact identity
   `w_i(α) w_j(α) - M_α(0, 0) w_{ij}(α) = (1 - α) ∏_{k ≠ i, j} d_k (1 + d_k) ≥ 0`,
   giving an explicit Sum-of-Squares proof of `M_α(0, 0) M_α(1, 1) ≤ M_α(1, 0) M_α(0, 1)`
   for all `d ≥ 2` and all `α ∈ [0, 1]` (and pinpointing `(1 - α)` as the exact sign change
   at the `Ordered` boundary `α = 1`).

3. **Part 3 — Full All-`n` (`n ≥ 2`) Degree-3 Interval-Report CNA for All `3 × 3` PSD
   Determinantal Polynomials (`det3_interval_rr2`, `det3_interval_cna`)**:
   Combining our `3 × 3` lower-cutoff Sum-of-Squares theorem with our all-`n` Pólya–Schur
   theorem (`realStable_polyaSchur_rr2`) and upper-cutoff monotonicity covers **all `10^n`
   combinations of arbitrary interval reports `B_j ∈ [a_j, b_j]`** simultaneously on all
   `n` blocks, and `count_law_NA_of_rr2` upgrades global `RR₂` to **full Conditional
   Negative Association** (`negCovCounts 3`).
-/

open scoped BigOperators Matrix
open BrandenHuhULC
open IntervalUrns.BoldAdvances
open IntervalUrns.CoupConjectures
open IntervalUrns.RealStablePolyaSchur

namespace IntervalUrns.DetDeg3IntervalCNA

noncomputable section

/-! ## Part 1: Universal `3 × 3` Adjugate Identity & Lower-Cutoff Sum-of-Squares -/

/-- Explicit `3 × 3` matrix trace. -/
def tr3 (D : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  D 0 0 + D 1 1 + D 2 2

/-- Explicit `3 × 3` second elementary symmetric invariant `e₂(D)` (sum of `2 × 2` principal minors). -/
def e2_3 (D : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (D 0 0 * D 1 1 - D 0 1 * D 1 0) +
  (D 0 0 * D 2 2 - D 0 2 * D 2 0) +
  (D 1 1 * D 2 2 - D 1 2 * D 2 1)

/-- Explicit `3 × 3` adjugate matrix `adj3 W`. -/
def adj3 (W : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![W 1 1 * W 2 2 - W 1 2 * W 2 1, -(W 0 1 * W 2 2 - W 0 2 * W 2 1), W 0 1 * W 1 2 - W 0 2 * W 1 1],
    ![-(W 1 0 * W 2 2 - W 1 2 * W 2 0), W 0 0 * W 2 2 - W 0 2 * W 2 0, -(W 0 0 * W 1 2 - W 0 2 * W 1 0)],
    ![W 1 0 * W 2 1 - W 1 1 * W 2 0, -(W 0 0 * W 2 1 - W 0 1 * W 2 0), W 0 0 * W 1 1 - W 0 1 * W 1 0]]

/-- **Universal `3 × 3` Adjugate Identity**:
For EVERY `3 × 3` real matrix `D`,
`adj3 ((1 + tr3 D) • 1 - D) = (1 + tr3 D + e2_3 D) • 1 + D + D * D`. -/
theorem adj3_one_add_tr_sub (D : Matrix (Fin 3) (Fin 3) ℝ) :
    adj3 ((1 + tr3 D) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - D) =
      (1 + tr3 D + e2_3 D) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + D + D * D := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj3, tr3, e2_3, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Cross product in `ℝ³`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Quadratic form `⟨u, W v⟩` on `ℝ³`. -/
def bil3 (W : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, u i * W i j * v j

/-- **Lagrange / Cauchy–Binet `3 × 3` Identity**:
For any symmetric `3 × 3` matrix `W` and any `u, v ∈ ℝ³`,
`⟨u, W u⟩ ⟨v, W v⟩ - ⟨u, W v⟩² = ⟨u × v, adj3(W) (u × v)⟩`. -/
theorem bil3_cauchy_binet (W : Matrix (Fin 3) (Fin 3) ℝ) (hW : ∀ i j, W i j = W j i)
    (u v : Fin 3 → ℝ) :
    bil3 W u u * bil3 W v v - (bil3 W u v) ^ 2 =
      bil3 (adj3 W) (cross3 u v) (cross3 u v) := by
  have h01 : W 1 0 = W 0 1 := hW 1 0
  have h02 : W 2 0 = W 0 2 := hW 2 0
  have h12 : W 2 1 = W 1 2 := hW 2 1
  simp only [bil3, adj3, cross3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, h01, h02, h12]
  ring

/-- **Rank-1 `3 × 3` Lower-Cutoff Sum-of-Squares Identity (`C = I₃`)**:
For any symmetric `3 × 3` PSD matrix `D = ∑ k, w_k w_kᵀ` and any `u, v ∈ ℝ³`, with
`W = (1 + tr3 D) I₃ - D`, we have:
`⟨u, W u⟩ ⟨v, W v⟩ - (1 + tr3 D + e2_3 D) ‖u × v‖² = ⟨u, W v⟩² + ⟨u × v, D (u × v)⟩ + ‖D (u × v)‖² ≥ 0`. -/
theorem det3_rank1_lower_cutoff_sos {K : ℕ} (w : Fin K → Fin 3 → ℝ) (u v : Fin 3 → ℝ) :
    let D : Matrix (Fin 3) (Fin 3) ℝ := fun i j => ∑ k : Fin K, w k i * w k j
    let W : Matrix (Fin 3) (Fin 3) ℝ := (1 + tr3 D) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - D
    (1 + tr3 D + e2_3 D) * (∑ i : Fin 3, (cross3 u v i) ^ 2) ≤ bil3 W u u * bil3 W v v := by
  intro D W
  have hD_symm : ∀ i j, D i j = D j i := fun i j => by
    dsimp only [D]; refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hW_symm : ∀ i j, W i j = W j i := fun i j => by
    dsimp only [W, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h, hD_symm i j]
  have hcb := bil3_cauchy_binet W hW_symm u v
  rw [adj3_one_add_tr_sub D] at hcb
  let c := cross3 u v
  have hbil_add : bil3 ((1 + tr3 D + e2_3 D) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + D + D * D) c c =
      (1 + tr3 D + e2_3 D) * (∑ i : Fin 3, (c i) ^ 2) + bil3 D c c + bil3 (D * D) c c := by
    simp [bil3, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_three]
    ring
  have hD_nn : 0 ≤ bil3 D c c := by
    have heq : bil3 D c c = ∑ k : Fin K, (∑ i : Fin 3, c i * w k i) ^ 2 := by
      simp only [bil3, D, Fin.sum_univ_three, Finset.mul_sum, Finset.sum_mul, sq]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [heq]
    exact Finset.sum_nonneg fun k _ => sq_nonneg _
  have hD2_nn : 0 ≤ bil3 (D * D) c c := by
    have heq : bil3 (D * D) c c = ∑ m : Fin 3, (∑ i : Fin 3, c i * D i m) ^ 2 := by
      simp only [bil3, Matrix.mul_apply, Fin.sum_univ_three, sq, hD_symm 1 0, hD_symm 2 0, hD_symm 2 1]
      ring
    rw [heq]
    exact Finset.sum_nonneg fun m _ => sq_nonneg _
  have hsq : 0 ≤ (bil3 W u v) ^ 2 := sq_nonneg _
  linarith

/-! ## Part 2: All-Degree (`d ≥ 2`) Lower-Cutoff Sum-of-Squares Identity -/

/-- **All-Degree (`d ≥ 2`) Exact Algebraic Identity for Lower-Cutoff Tilts `w_{r₀} = (α, 1, …, 1)`**:
For ANY `d ≥ 2`, ANY `dvec : Fin d → ℝ` (`dvec k ≥ 0`), ANY `α ∈ [0, 1]`, and ANY distinct
`i ≠ j : Fin d`:
- `M_α(0, 0) = ∏ k, (1 + dvec k) - (1 - α) ∏ k, dvec k`
- `w_i(α) = ∏_{k ≠ i} (1 + dvec k) - (1 - α) ∏_{k ≠ i} dvec k`
- `w_{ij}(α) = ∏_{k ≠ i, j} (1 + dvec k) - (1 - α) ∏_{k ≠ i, j} dvec k`
satisfy the EXACT identity
`w_i(α) * w_j(α) - M_α(0, 0) * w_{ij}(α) = (1 - α) * ∏_{k ≠ i, j} (dvec k * (1 + dvec k)) ≥ 0`! -/
theorem all_deg_lower_cutoff_exact_id {d : ℕ} (dvec : Fin d → ℝ) (α : ℝ)
    (i j : Fin d) (hij : i ≠ j) :
    let M00 := (∏ k : Fin d, (1 + dvec k)) - (1 - α) * (∏ k : Fin d, dvec k)
    let wi := (∏ k ∈ Finset.univ.erase i, (1 + dvec k)) - (1 - α) * (∏ k ∈ Finset.univ.erase i, dvec k)
    let wj := (∏ k ∈ Finset.univ.erase j, (1 + dvec k)) - (1 - α) * (∏ k ∈ Finset.univ.erase j, dvec k)
    let wij := (∏ k ∈ (Finset.univ.erase i).erase j, (1 + dvec k)) -
      (1 - α) * (∏ k ∈ (Finset.univ.erase i).erase j, dvec k)
    wi * wj - M00 * wij =
      (1 - α) * ∏ k ∈ (Finset.univ.erase i).erase j, (dvec k * (1 + dvec k)) := by
  intro M00 wi wj wij
  let S := (Finset.univ.erase i).erase j
  let P := ∏ k ∈ S, (1 + dvec k)
  let Q := ∏ k ∈ S, dvec k
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have hS_comm : (Finset.univ.erase j).erase i = S := Finset.erase_right_comm
  have hwi : wi = (1 + dvec j) * P - (1 - α) * dvec j * Q := by
    dsimp only [wi, P, Q, S]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => 1 + dvec k) hj_mem,
        ← Finset.mul_prod_erase (Finset.univ.erase i) dvec hj_mem]; ring
  have hwj : wj = (1 + dvec i) * P - (1 - α) * dvec i * Q := by
    dsimp only [wj, P, Q, S]
    rw [← Finset.mul_prod_erase (Finset.univ.erase j) (fun k => 1 + dvec k) hi_mem,
        ← Finset.mul_prod_erase (Finset.univ.erase j) dvec hi_mem, hS_comm]; ring
  have hM00 : M00 = (1 + dvec i) * (1 + dvec j) * P - (1 - α) * dvec i * dvec j * Q := by
    dsimp only [M00, P, Q, S]
    rw [← Finset.mul_prod_erase Finset.univ (fun k => 1 + dvec k) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => 1 + dvec k) hj_mem,
        ← Finset.mul_prod_erase Finset.univ dvec (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) dvec hj_mem]; ring
  have hwij : wij = P - (1 - α) * Q := rfl
  have hPQ : ∏ k ∈ S, (dvec k * (1 + dvec k)) = Q * P := by
    rw [Finset.prod_mul_distrib]
  rw [hwi, hwj, hM00, hwij, hPQ]
  ring

/-- **THEOREM (All-Degree `d ≥ 2` Lower-Cutoff `RR₂` via Sum-of-Squares)**:
For ANY `d ≥ 2`, ANY `dvec : Fin d → ℝ` with `dvec k ≥ 0`, ANY `α ∈ [0, 1]`, and ANY
PSD matrices `A = ∑ p, u_p u_pᵀ` and `B = ∑ q, v_q v_qᵀ`, the `(0, 0, 1, 1)` minor of
`det(x A + y B + z I_d + w diag(dvec))` under the non-Pólya–Schur lower-cutoff tilt
`w_{r₀} = (α, 1, …, 1)` satisfies `M_α(0, 0) * M_α(1, 1) ≤ M_α(1, 0) * M_α(0, 1)`! -/
theorem det_all_deg_lower_cutoff_sos {d P_A P_B : ℕ} (dvec : Fin d → ℝ)
    (hd : ∀ k, 0 ≤ dvec k) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (u : Fin P_A → Fin d → ℝ) (v : Fin P_B → Fin d → ℝ) :
    let M00 := (∏ k : Fin d, (1 + dvec k)) - (1 - α) * (∏ k : Fin d, dvec k)
    let w (i : Fin d) := (∏ k ∈ Finset.univ.erase i, (1 + dvec k)) -
      (1 - α) * (∏ k ∈ Finset.univ.erase i, dvec k)
    let w2 (i j : Fin d) := (∏ k ∈ (Finset.univ.erase i).erase j, (1 + dvec k)) -
      (1 - α) * (∏ k ∈ (Finset.univ.erase i).erase j, dvec k)
    let M10 := ∑ p : Fin P_A, ∑ i : Fin d, w i * (u p i) ^ 2
    let M01 := ∑ q : Fin P_B, ∑ j : Fin d, w j * (v q j) ^ 2
    let M11 := ∑ p : Fin P_A, ∑ q : Fin P_B,
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then w2 i j * (u p i * v q j - u p j * v q i) ^ 2 else 0
    M00 * M11 ≤ M10 * M01 := by
  intro M00 w w2 M10 M01 M11
  -- Expand `M10 * M01` as a double sum over `(p, q)` and prove term-by-term!
  have hprod : M10 * M01 = ∑ p : Fin P_A, ∑ q : Fin P_B,
      (∑ i : Fin d, w i * (u p i) ^ 2) * (∑ j : Fin d, w j * (v q j) ^ 2) := by
    dsimp only [M10, M01]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
  rw [hprod]
  dsimp only [M11]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  -- Lagrange identity: `(∑ w_i u_i^2)(∑ w_j v_j^2) - (∑ w_i u_i v_i)^2 = (1/2) ∑_{i≠j} w_i w_j (u_i v_j - u_j v_i)^2`!
  have hlagrange :
      (∑ i : Fin d, w i * (u p i) ^ 2) * (∑ j : Fin d, w j * (v q j) ^ 2) -
      (∑ i : Fin d, w i * u p i * v q i) ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then w i * w j * (u p i * v q j - u p j * v q i) ^ 2 else 0 := by
    have hsum1 : (∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then w i * w j * (u p i * v q j - u p j * v q i) ^ 2 else 0) =
        ∑ i : Fin d, ∑ j : Fin d, w i * w j * (u p i * v q j - u p j * v q i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        by_cases h : i = j
        · subst h; simp
        · simp [h]
    rw [hsum1]
    have hexp : (∑ i : Fin d, ∑ j : Fin d, w i * w j * (u p i * v q j - u p j * v q i) ^ 2) =
        (∑ i : Fin d, ∑ j : Fin d, (w i * (u p i) ^ 2) * (w j * (v q j) ^ 2)) +
        (∑ i : Fin d, ∑ j : Fin d, (w i * (v q i) ^ 2) * (w j * (u p j) ^ 2)) -
        2 * (∑ i : Fin d, ∑ j : Fin d, (w i * u p i * v q i) * (w j * u p j * v q j)) := by
      have hterm (i j : Fin d) :
          w i * w j * (u p i * v q j - u p j * v q i) ^ 2 =
          (w i * (u p i) ^ 2) * (w j * (v q j) ^ 2) +
          (w i * (v q i) ^ 2) * (w j * (u p j) ^ 2) -
          2 * ((w i * u p i * v q i) * (w j * u p j * v q j)) := by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp]
    have hA : (∑ i : Fin d, ∑ j : Fin d, (w i * (u p i) ^ 2) * (w j * (v q j) ^ 2)) =
        (∑ i : Fin d, w i * (u p i) ^ 2) * (∑ j : Fin d, w j * (v q j) ^ 2) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hB : (∑ i : Fin d, ∑ j : Fin d, (w i * (v q i) ^ 2) * (w j * (u p j) ^ 2)) =
        (∑ i : Fin d, w i * (u p i) ^ 2) * (∑ j : Fin d, w j * (v q j) ^ 2) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have hC : (∑ i : Fin d, ∑ j : Fin d, (w i * u p i * v q i) * (w j * u p j * v q j)) =
        (∑ i : Fin d, w i * u p i * v q i) ^ 2 := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hA, hB, hC]; ring
  -- Compare term-by-term using `all_deg_lower_cutoff_exact_id`!
  have hcomp : M00 * ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then w2 i j * (u p i * v q j - u p j * v q i) ^ 2 else 0) ≤
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then w i * w j * (u p i * v q j - u p j * v q i) ^ 2 else 0 := by
    rw [← mul_assoc, mul_comm M00 (1 / 2 : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i ≠ j
    · rw [if_pos hij, if_pos hij]
      have hid := all_deg_lower_cutoff_exact_id dvec α i j hij
      have hge : 0 ≤ (1 - α) * ∏ k ∈ (Finset.univ.erase i).erase j, (dvec k * (1 + dvec k)) :=
        mul_nonneg (by linarith) (Finset.prod_nonneg fun k _ => mul_nonneg (hd k) (by linarith [hd k]))
      have hw_le : M00 * w2 i j ≤ w i * w j := by dsimp only [M00, w, w2] at *; linarith
      calc M00 * (w2 i j * (u p i * v q j - u p j * v q i) ^ 2)
          = (M00 * w2 i j) * (u p i * v q j - u p j * v q i) ^ 2 := by ring
        _ ≤ (w i * w j) * (u p i * v q j - u p j * v q i) ^ 2 :=
            mul_le_mul_of_nonneg_right hw_le (sq_nonneg _)
    · rw [if_neg hij, if_neg hij, mul_zero]
  linarith [sq_nonneg (∑ i : Fin d, w i * u p i * v q i)]

/-! ## Part 3A: `3 × 3` Determinantal Tensor, Real Stability, and All-`n` Lower-Cutoff `RR₂` -/

/-- Explicit `3 × 3` determinant of three row vectors `u, v, w ∈ ℝ³`. -/
def det3v (u v w : Fin 3 → ℝ) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) -
  u 1 * (v 0 * w 2 - v 2 * w 0) +
  u 2 * (v 0 * w 1 - v 1 * w 0)

lemma det3v_sq_swap01 (u v w : Fin 3 → ℝ) : (det3v v u w) ^ 2 = (det3v u v w) ^ 2 := by
  unfold det3v; ring

lemma det3v_sq_swap12 (u v w : Fin 3 → ℝ) : (det3v u w v) ^ 2 = (det3v u v w) ^ 2 := by
  unfold det3v; ring

lemma det3v_sq_perm (u : Fin 3 → Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    (det3v (u (σ 0)) (u (σ 1)) (u (σ 2))) ^ 2 = (det3v (u 0) (u 1) (u 2)) ^ 2 := by
  have h01 : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; simp at this
  have h02 : σ 0 ≠ σ 2 := fun h => by have := σ.injective h; simp at this
  have h12 : σ 1 ≠ σ 2 := fun h => by have := σ.injective h; simp at this
  have hσ0 : σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 := by have := (σ 0).isLt; omega
  have hσ1 : σ 1 = 0 ∨ σ 1 = 1 ∨ σ 1 = 2 := by have := (σ 1).isLt; omega
  have hσ2 : σ 2 = 0 ∨ σ 2 = 1 ∨ σ 2 = 2 := by have := (σ 2).isLt; omega
  rcases hσ0 with h0 | h0 | h0 <;> rcases hσ1 with h1 | h1 | h1 <;> rcases hσ2 with h2 | h2 | h2 <;>
    simp only [h0, h1, h2] at h01 h02 h12 ⊢ <;>
    first | contradiction | (unfold det3v; ring)

/-- The symmetric 3-tensor of the `3 × 3` PSD determinantal polynomial
`det(∑ j, z_j • (X j)ᵀ * (X j))`, defined directly via Cauchy–Binet. -/
def det3Tensor {n : ℕ} (X : Fin n → Matrix (Fin 3) (Fin 3) ℝ) : SymTensor 3 n where
  coeff a := (1 / 6 : ℝ) * ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
    (det3v (X (a 0) p) (X (a 1) q) (X (a 2) r)) ^ 2
  symm a σ := by
    congr 1
    -- Reindex `(p, q, r)` by `σ`!
    let e : (Fin 3 → Fin 3) ≃ (Fin 3 × Fin 3 × Fin 3) :=
      { toFun := fun f => (f 0, f 1, f 2)
        invFun := fun t => ![t.1, t.2.1, t.2.2]
        left_inv := fun f => by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have hsum (g : Fin 3 → Fin 3 → Fin 3 → ℝ) :
        (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, g p q r) =
        ∑ f : Fin 3 → Fin 3, g (f 0) (f 1) (f 2) := by
      have h1 : (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, g p q r) =
          ∑ t : Fin 3 × Fin 3 × Fin 3, g t.1 t.2.1 t.2.2 := by
        simp only [Fintype.sum_prod_type]
      rw [h1]
      exact (Fintype.sum_equiv e (fun f => g (f 0) (f 1) (f 2)) (fun t => g t.1 t.2.1 t.2.2)
        (fun _ => rfl)).symm
    rw [hsum, hsum]
    refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin 3))) _ _ fun f => ?_
    simpa [Equiv.arrowCongr_apply, Function.comp] using
      (det3v_sq_perm (fun i => X (a i) (f (σ.symm i))) σ)

lemma det3Tensor_coeff_nonneg {n : ℕ} (X : Fin n → Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3 → Fin n) :
    0 ≤ (det3Tensor X).coeff a :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Helper: `det3v` of the 3 rows of a `3 × 3` matrix `M` equals `M.det`. -/
lemma det3v_eq_det (M : Matrix (Fin 3) (Fin 3) ℝ) :
    det3v (M 0) (M 1) (M 2) = M.det := by
  rw [Matrix.det_fin_three]; unfold det3v; ring

/-- Helper: right-multiplying 3 row vectors by a `3 × 3` matrix `R` scales `det3v` by `R.det`. -/
lemma det3v_vecMul (u v w : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    det3v (u ᵥ* R) (v ᵥ* R) (w ᵥ* R) = det3v u v w * R.det := by
  rw [Matrix.det_fin_three]
  simp only [det3v, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  ring

lemma det3Tensor_mul_right {n : ℕ} (X : Fin n → Matrix (Fin 3) (Fin 3) ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3 → Fin n) :
    (det3Tensor (fun j => X j * R)).coeff a = (det3Tensor X).coeff a * (R.det) ^ 2 := by
  unfold det3Tensor
  dsimp only
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hrow (M : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : (M * R) i = M i ᵥ* R := by
    funext j; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  rw [hrow, hrow, hrow, det3v_vecMul, mul_pow]

/-- If every `X j` is nonsingular (`(X j).det ≠ 0`), then every coefficient of `det3Tensor X`
is strictly positive! -/
lemma det3Tensor_coeff_pos {n : ℕ} (X : Fin n → Matrix (Fin 3) (Fin 3) ℝ)
    (hX : ∀ j, (X j).det ≠ 0) (a : Fin 3 → Fin n) :
    0 < (det3Tensor X).coeff a := by
  -- Since `X (a 0), X (a 1), X (a 2)` are invertible, there exist `p, q, r` with `det3v ≠ 0`!
  have hnz : ∃ p q r : Fin 3, det3v (X (a 0) p) (X (a 1) q) (X (a 2) r) ≠ 0 := by
    by_contra hall
    push Not at hall
    -- Let `M := X (a 2)`, invertible, so `M⁻¹` exists; since `det3v (X (a 0) p) (X (a 1) q) (M r) = 0`
    -- for all `r`, the cross product `c = cross3 (X (a 0) p) (X (a 1) q)` satisfies `M *ᵥ c = 0`, hence `c = 0`!
    have hdot (u v w : Fin 3 → ℝ) : det3v u v w = ∑ i : Fin 3, cross3 u v i * w i := by
      simp only [det3v, cross3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hcross0 (p q : Fin 3) : cross3 (X (a 0) p) (X (a 1) q) = 0 := by
      have hMv : X (a 2) *ᵥ cross3 (X (a 0) p) (X (a 1) q) = 0 := by
        funext r
        have hr := hall p q r
        rw [hdot] at hr
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        simpa [mul_comm] using hr
      have hunit : IsUnit (X (a 2)).det := isUnit_iff_ne_zero.mpr (hX (a 2))
      have hinv := congrArg (fun v => (X (a 2))⁻¹ *ᵥ v) hMv
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
      exact hinv
    -- Now for every `p, q`, `X (a 0) p × X (a 1) q = 0`. Since `X (a 1)` is invertible,
    -- `X (a 0) p` is parallel to all 3 linearly independent rows of `X (a 1)` → `X (a 0) p = 0`, contradicting `det (X (a 0)) ≠ 0`!
    have hX0_zero (p : Fin 3) : X (a 0) p = 0 := by
      -- For every `q`, `cross3 (X (a 0) p) (X (a 1) q) = 0`, so `det3v (X (a 0) p) (X (a 1) q) w = 0` for all `w`.
      -- In particular, for any `q₁, q₂`, `det3v (X (a 0) p) (X (a 1) q₁) (X (a 1) q₂) = 0`.
      -- Taking `(q₁, q₂) = (1, 2), (2, 0), (0, 1)` shows `(X (a 0) p) ᵥ* adj3 (X (a 1)) = 0`!
      -- Even simpler: let `v := X (a 0) p`. Since `v × (X (a 1) q) = 0` for all `q`, for any `q`,
      -- `v 0 * X1 q 1 = v 1 * X1 q 0`, `v 0 * X1 q 2 = v 2 * X1 q 0`, `v 1 * X1 q 2 = v 2 * X1 q 1`.
      -- Multiplying `det (X (a 1))` by `v i` gives `0`!
      have hdet1 : (X (a 1)).det ≠ 0 := hX (a 1)
      rw [← det3v_eq_det] at hdet1
      have hc0 (q : Fin 3) : X (a 0) p 1 * X (a 1) q 2 - X (a 0) p 2 * X (a 1) q 1 = 0 := by
        simpa [cross3] using congrFun (hcross0 p q) 0
      have hc1 (q : Fin 3) : X (a 0) p 2 * X (a 1) q 0 - X (a 0) p 0 * X (a 1) q 2 = 0 := by
        simpa [cross3] using congrFun (hcross0 p q) 1
      have hc2 (q : Fin 3) : X (a 0) p 0 * X (a 1) q 1 - X (a 0) p 1 * X (a 1) q 0 = 0 := by
        simpa [cross3] using congrFun (hcross0 p q) 2
      funext i
      fin_cases i
      · have h0 : X (a 0) p 0 * det3v (X (a 1) 0) (X (a 1) 1) (X (a 1) 2) = 0 := by
          unfold det3v
          linear_combination
            X (a 1) 0 0 * (X (a 1) 2 2 * hc2 1 + X (a 1) 2 1 * hc1 1 + X (a 1) 1 0 * hc0 2) -
            X (a 1) 0 1 * (-X (a 1) 1 0 * hc1 2 + X (a 1) 2 0 * hc1 1) +
            X (a 1) 0 2 * (X (a 1) 1 0 * hc2 2 - X (a 1) 2 0 * hc2 1)
        exact (mul_eq_zero.mp h0).resolve_right hdet1
      · have h1 : X (a 0) p 1 * det3v (X (a 1) 0) (X (a 1) 1) (X (a 1) 2) = 0 := by
          unfold det3v
          linear_combination
            X (a 1) 0 0 * (X (a 1) 1 1 * hc0 2 - X (a 1) 2 1 * hc0 1) -
            X (a 1) 0 1 * (X (a 1) 2 2 * (-hc2 1) - X (a 1) 2 0 * hc0 1 + X (a 1) 1 1 * (-hc1 2)) +
            X (a 1) 0 2 * (X (a 1) 1 1 * hc2 2 - X (a 1) 2 1 * hc2 1)
        exact (mul_eq_zero.mp h1).resolve_right hdet1
      · have h2 : X (a 0) p 2 * det3v (X (a 1) 0) (X (a 1) 1) (X (a 1) 2) = 0 := by
          unfold det3v
          linear_combination
            X (a 1) 0 0 * (X (a 1) 1 2 * hc0 2 - X (a 1) 2 2 * hc0 1) -
            X (a 1) 0 1 * (-X (a 1) 1 2 * hc1 2 + X (a 1) 2 2 * hc1 1) +
            X (a 1) 0 2 * (X (a 1) 2 1 * hc1 1 + X (a 1) 2 0 * hc0 1 + X (a 1) 1 2 * hc2 2)
        exact (mul_eq_zero.mp h2).resolve_right hdet1
    have hdet0 : (X (a 0)).det = 0 := by
      rw [← det3v_eq_det, hX0_zero 0]; simp [det3v]
    exact hX (a 0) hdet0
  obtain ⟨p₀, q₀, r₀, hne⟩ := hnz
  unfold det3Tensor; dsimp only
  refine mul_pos (by norm_num) ?_
  refine Finset.sum_pos' (fun p _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ⟨p₀, Finset.mem_univ _, Finset.sum_pos' (fun q _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      ⟨q₀, Finset.mem_univ _, Finset.sum_pos' (fun r _ => sq_nonneg _)
        ⟨r₀, Finset.mem_univ _, sq_pos_of_ne_zero hne⟩⟩⟩

/-- Exact complex determinant evaluation:
`evalC (det3Tensor X) z = (∑ j, z j • ((X j)ᵀ * (X j)).map Complex.ofReal).det`. -/
lemma evalC_det3Tensor {n : ℕ} (X : Fin n → Matrix (Fin 3) (Fin 3) ℝ) (z : Fin n → ℂ) :
    evalC (det3Tensor X) z =
      (∑ j : Fin n, z j • (((X j).transpose * X j).map (Complex.ofReal : ℝ → ℂ))).det := by
  let A (j : Fin n) (i k : Fin 3) : ℂ := ∑ p : Fin 3, (X j p i : ℂ) * (X j p k : ℂ)
  let M : Matrix (Fin 3) (Fin 3) ℂ :=
    ∑ j : Fin n, z j • (((X j).transpose * X j).map (Complex.ofReal : ℝ → ℂ))
  have hM (i k : Fin 3) : M i k = ∑ j : Fin n, z j * A j i k := by
    simp only [M, A, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  let e3 : (Fin 3 → Fin n) ≃ (Fin n × Fin n × Fin n) :=
    { toFun := fun a => (a 0, a 1, a 2)
      invFun := fun t => ![t.1, t.2.1, t.2.2]
      left_inv := fun a => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have hprod3 (f0 f1 f2 : Fin n → ℂ) :
      (∑ j : Fin n, z j * f0 j) * (∑ j : Fin n, z j * f1 j) * (∑ j : Fin n, z j * f2 j) =
      ∑ a : Fin 3 → Fin n, (∏ s : Fin 3, z (a s)) * (f0 (a 0) * f1 (a 1) * f2 (a 2)) := by
    have h1 : (∑ j0 : Fin n, z j0 * f0 j0) * (∑ j1 : Fin n, z j1 * f1 j1) * (∑ j2 : Fin n, z j2 * f2 j2) =
        ∑ t : Fin n × Fin n × Fin n, (z t.1 * z t.2.1 * z t.2.2) * (f0 t.1 * f1 t.2.1 * f2 t.2.2) := by
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j0 _ => ?_
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j1 _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j2 _ => by ring
    rw [h1]
    exact (Fintype.sum_equiv e3 _ _ fun a => by
      simp only [e3, Equiv.coe_fn_mk, Fin.prod_univ_three]).symm
  -- Expand `M.det` via `Matrix.det_fin_three` into `∑ a, (∏ s, z (a s)) * detA a`!
  let detA (a : Fin 3 → Fin n) : ℂ :=
    A (a 0) 0 0 * A (a 1) 1 1 * A (a 2) 2 2 -
    A (a 0) 0 0 * A (a 1) 1 2 * A (a 2) 2 1 -
    A (a 0) 0 1 * A (a 1) 1 0 * A (a 2) 2 2 +
    A (a 0) 0 1 * A (a 1) 1 2 * A (a 2) 2 0 +
    A (a 0) 0 2 * A (a 1) 1 0 * A (a 2) 2 1 -
    A (a 0) 0 2 * A (a 1) 1 1 * A (a 2) 2 0
  have hMdet : M.det = ∑ a : Fin 3 → Fin n, (∏ s : Fin 3, z (a s)) * detA a := by
    have hdet : M.det =
        M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 -
        M 0 1 * M 1 0 * M 2 2 + M 0 1 * M 1 2 * M 2 0 +
        M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0 := by
      rw [Matrix.det_fin_three]
    rw [hdet]
    simp only [hM, hprod3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by dsimp only [detA]; ring
  -- Express `detA a` as `∑ p q r, X(a 0) p 0 * X(a 1) q 1 * X(a 2) r 2 * det3v(X(a 0) p, X(a 1) q, X(a 2) r)`!
  have hdetA (a : Fin 3 → Fin n) :
      detA a = ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
        (X (a 0) p 0 : ℂ) * (X (a 1) q 1 : ℂ) * (X (a 2) r 2 : ℂ) *
        (det3v (X (a 0) p) (X (a 1) q) (X (a 2) r) : ℂ) := by
    dsimp only [detA, A, det3v]
    simp only [Fin.sum_univ_three, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  -- Average `M.det` over all 6 permutations `σ : Equiv.Perm (Fin 3)`!
  have havg : (6 : ℂ) * M.det = ∑ σ : Equiv.Perm (Fin 3), ∑ a : Fin 3 → Fin n, (∏ s : Fin 3, z (a s)) * detA (a ∘ σ) := by
    have h6 : (6 : ℂ) = (Fintype.card (Equiv.Perm (Fin 3)) : ℂ) := by
      rw [Fintype.card_perm, Fintype.card_fin]; norm_num
    rw [h6, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hMdet]
    refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin n))) _ _ fun a => ?_
    have hprod_perm : (∏ s : Fin 3, z (a (σ.symm s))) = ∏ s : Fin 3, z (a s) :=
      Fintype.prod_equiv σ.symm _ _ (fun _ => rfl)
    have hcomp : (a ∘ σ.symm) ∘ σ = a := by funext i; simp
    simpa [Equiv.arrowCongr, hcomp] using congrArg (· * detA a) hprod_perm.symm
  -- For every `a`, `∑ σ : Perm (Fin 3), detA (a ∘ σ) = 6 * (det3Tensor X).coeff a`!
  have hsum_perm (a : Fin 3 → Fin n) :
      (∑ σ : Equiv.Perm (Fin 3), detA (a ∘ σ)) = (6 : ℂ) * ((det3Tensor X).coeff a : ℂ) := by
    have h6c : (6 : ℂ) * ((det3Tensor X).coeff a : ℂ) =
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, (det3v (X (a 0) p) (X (a 1) q) (X (a 2) r) : ℂ) ^ 2 := by
      unfold det3Tensor; dsimp only
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
        Complex.ofReal_sum, Complex.ofReal_pow]
      ring
    rw [h6c]
    -- Reindex `∑ p q r` in `detA (a ∘ σ)` by `σ⁻¹` so `(p, q, r)` stays attached to `(a 0, a 1, a 2)`!
    let eF : (Fin 3 → Fin 3) ≃ (Fin 3 × Fin 3 × Fin 3) :=
      { toFun := fun f => (f 0, f 1, f 2)
        invFun := fun t => ![t.1, t.2.1, t.2.2]
        left_inv := fun f => by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have hdetA_reidx (σ : Equiv.Perm (Fin 3)) :
        detA (a ∘ σ) = ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
          let U : Fin 3 → Fin 3 → ℝ := ![X (a 0) p, X (a 1) q, X (a 2) r]
          (U (σ 0) 0 : ℂ) * (U (σ 1) 1 : ℂ) * (U (σ 2) 2 : ℂ) *
          (det3v (U (σ 0)) (U (σ 1)) (U (σ 2)) : ℂ) := by
      rw [hdetA (a ∘ σ)]
      have htoF (g : Fin 3 → Fin 3 → Fin 3 → ℂ) :
          (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, g p q r) = ∑ f : Fin 3 → Fin 3, g (f 0) (f 1) (f 2) := by
        have h1 : (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, g p q r) = ∑ t : Fin 3 × Fin 3 × Fin 3, g t.1 t.2.1 t.2.2 := by
          simp only [Fintype.sum_prod_type]
        rw [h1]; exact (Fintype.sum_equiv eF _ _ (fun _ => rfl)).symm
      rw [htoF, htoF]
      refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin 3))) _ _ fun f => ?_
      have hU (i : Fin 3) : (![X (a 0) (f (σ.symm 0)), X (a 1) (f (σ.symm 1)), X (a 2) (f (σ.symm 2))] : Fin 3 → Fin 3 → ℝ) (σ i) =
          X (a (σ i)) (f i) := by
        have hσi : σ i = 0 ∨ σ i = 1 ∨ σ i = 2 := by have := (σ i).isLt; omega
        rcases hσi with h | h | h
        · rw [h]; simp only [Matrix.cons_val_zero]; congr 1; rw [← h, Equiv.symm_apply_apply]
        · rw [h]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; congr 1; rw [← h, Equiv.symm_apply_apply]
        · rw [h]; simp only [Matrix.cons_val]; congr 1; rw [← h, Equiv.symm_apply_apply]
      change (X (a (σ 0)) (f 0) 0 : ℂ) * (X (a (σ 1)) (f 1) 1 : ℂ) * (X (a (σ 2)) (f 2) 2 : ℂ) *
          (det3v (X (a (σ 0)) (f 0)) (X (a (σ 1)) (f 1)) (X (a (σ 2)) (f 2)) : ℂ) = _
      simp only [Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp]
      rw [hU 0, hU 1, hU 2]
    simp_rw [hdetA_reidx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    -- Explicit sum over the 6 elements of `Equiv.Perm (Fin 3)`!
    let u := X (a 0) p; let v := X (a 1) q; let w := X (a 2) r
    have h6sum : (∑ σ : Equiv.Perm (Fin 3),
        let U : Fin 3 → Fin 3 → ℝ := ![u, v, w]
        (U (σ 0) 0 : ℂ) * (U (σ 1) 1 : ℂ) * (U (σ 2) 2 : ℂ) * (det3v (U (σ 0)) (U (σ 1)) (U (σ 2)) : ℂ)) =
        (det3v u v w : ℂ) ^ 2 := by
      -- List all 6 permutations of `Fin 3` explicitly!
      let p1 : Equiv.Perm (Fin 3) := Equiv.refl _
      let p2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
      let p3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      let p4 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
      let p5 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
      let p6 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
      have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {p1, p2, p3, p4, p5, p6} := by decide
      rw [huniv]
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
        show p1 ≠ p2 by decide, show p1 ≠ p3 by decide, show p1 ≠ p4 by decide, show p1 ≠ p5 by decide, show p1 ≠ p6 by decide,
        show p2 ≠ p3 by decide, show p2 ≠ p4 by decide, show p2 ≠ p5 by decide, show p2 ≠ p6 by decide,
        show p3 ≠ p4 by decide, show p3 ≠ p5 by decide, show p3 ≠ p6 by decide,
        show p4 ≠ p5 by decide, show p4 ≠ p6 by decide, show p5 ≠ p6 by decide,
        or_self, not_false_eq_true]
      simp only [p1, p2, p3, p4, p5, p6, Equiv.refl_apply, Equiv.Perm.mul_apply,
        show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide, show Equiv.swap (1 : Fin 3) 2 1 = 2 by decide,
        show Equiv.swap (1 : Fin 3) 2 2 = 1 by decide, show Equiv.swap (0 : Fin 3) 1 0 = 1 by decide,
        show Equiv.swap (0 : Fin 3) 1 1 = 0 by decide, show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide,
        show Equiv.swap (0 : Fin 3) 2 0 = 2 by decide, show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide,
        show Equiv.swap (0 : Fin 3) 2 2 = 0 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        det3v, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
      ring
    exact h6sum
  have h6eq : (6 : ℂ) * M.det = (6 : ℂ) * evalC (det3Tensor X) z := by
    rw [havg, Finset.sum_comm]
    unfold evalC
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, hsum_perm a]; ring
  exact (mul_left_cancel₀ (by norm_num : (6 : ℂ) ≠ 0) h6eq).symm

/-- **Real Stability of `det3Tensor X`**:
If at least one `X j₀` is nonsingular (`(X j₀).det ≠ 0`), then `det3Tensor X` is `RealStable`! -/
theorem realStable_det3Tensor {n : ℕ} (X : Fin n → Matrix (Fin 3) (Fin 3) ℝ)
    (hX : ∃ j₀ : Fin n, (X j₀).det ≠ 0) : RealStable (det3Tensor X) := by
  intro z hz h0
  rw [evalC_det3Tensor] at h0
  let M : Matrix (Fin 3) (Fin 3) ℂ :=
    ∑ j : Fin n, z j • (((X j).transpose * X j).map (Complex.ofReal : ℝ → ℂ))
  -- Since `M.det = 0`, there exists a nonzero vector `v : Fin 3 → ℂ` with `M *ᵥ v = 0`!
  obtain ⟨v, hvne, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  change M *ᵥ v = 0 at hMv
  -- Compute `Im (∑ i, conj (v i) * (M *ᵥ v) i) = ∑ j, (z j).im * ∑ p, normSq ((X j *ᵥ v) p) = 0`!
  have hquad0 : (∑ i : Fin 3, starRingEnd ℂ (v i) * (M *ᵥ v) i) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [congrFun hMv i, Pi.zero_apply, mul_zero]
  have hquad_eq : (∑ i : Fin 3, starRingEnd ℂ (v i) * (M *ᵥ v) i) =
      ∑ j : Fin n, z j * ∑ p : Fin 3,
        (Complex.normSq (∑ k : Fin 3, (X j p k : ℂ) * v k) : ℂ) := by
    have hM_mul (i : Fin 3) : (M *ᵥ v) i =
        ∑ j : Fin n, z j * ∑ p : Fin 3, (X j p i : ℂ) * ∑ k : Fin 3, (X j p k : ℂ) * v k := by
      simp only [M, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum,
        Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      refine Finset.sum_congr rfl fun k _ => by ring
    calc (∑ i : Fin 3, starRingEnd ℂ (v i) * (M *ᵥ v) i)
        = ∑ i : Fin 3, ∑ j : Fin n, starRingEnd ℂ (v i) *
            (z j * ∑ p : Fin 3, (X j p i : ℂ) * ∑ k : Fin 3, (X j p k : ℂ) * v k) := by
            refine Finset.sum_congr rfl fun i _ => by rw [hM_mul i, Finset.mul_sum]
      _ = ∑ j : Fin n, ∑ i : Fin 3, starRingEnd ℂ (v i) *
            (z j * ∑ p : Fin 3, (X j p i : ℂ) * ∑ k : Fin 3, (X j p k : ℂ) * v k) := Finset.sum_comm
      _ = ∑ j : Fin n, z j * ∑ p : Fin 3, (Complex.normSq (∑ k : Fin 3, (X j p k : ℂ) * v k) : ℂ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            have hstep2 : (∑ i : Fin 3, starRingEnd ℂ (v i) *
                (z j * ∑ p : Fin 3, (X j p i : ℂ) * ∑ k : Fin 3, (X j p k : ℂ) * v k)) =
                ∑ p : Fin 3, ∑ i : Fin 3, starRingEnd ℂ (v i) *
                  (z j * ((X j p i : ℂ) * ∑ k : Fin 3, (X j p k : ℂ) * v k)) := by
              simp_rw [Finset.mul_sum]
              exact Finset.sum_comm
            rw [hstep2]
            refine Finset.sum_congr rfl fun p _ => ?_
            have hnorm (w : ℂ) : (Complex.normSq w : ℂ) = starRingEnd ℂ w * w := by
              rw [mul_comm, Complex.mul_conj]
            rw [hnorm, map_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [map_mul, Complex.conj_ofReal]
            ring
  rw [hquad_eq] at hquad0
  have him0 : (∑ j : Fin n, (z j).im * ∑ p : Fin 3, Complex.normSq (∑ k : Fin 3, (X j p k : ℂ) * v k)) = 0 := by
    have := congrArg Complex.im hquad0
    rw [Complex.im_sum, Complex.zero_im] at this
    convert this using 2 with j
    rw [← Complex.ofReal_sum, Complex.mul_im]
    simp
  obtain ⟨j₀, hj₀⟩ := hX
  have hj₀_zero : (z j₀).im * ∑ p : Fin 3, Complex.normSq (∑ k : Fin 3, (X j₀ p k : ℂ) * v k) = 0 := by
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ (z j).im * ∑ p : Fin 3, Complex.normSq (∑ k : Fin 3, (X j p k : ℂ) * v k) := fun j _ =>
      mul_nonneg (le_of_lt (hz j)) (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp him0 j₀ (Finset.mem_univ j₀)
  have hsum_zero : (∑ p : Fin 3, Complex.normSq (∑ k : Fin 3, (X j₀ p k : ℂ) * v k)) = 0 :=
    (mul_eq_zero.mp hj₀_zero).resolve_left (ne_of_gt (hz j₀))
  have hXv0 : (X j₀).map (Complex.ofReal : ℝ → ℂ) *ᵥ v = 0 := by
    funext p
    have hp : Complex.normSq (∑ k : Fin 3, (X j₀ p k : ℂ) * v k) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp hsum_zero p (Finset.mem_univ p)
    exact Complex.normSq_eq_zero.mp hp
  have hdetC : ((X j₀).map (Complex.ofReal : ℝ → ℂ)).det ≠ 0 := by
    have hmap : ((X j₀).map (Complex.ofReal : ℝ → ℂ)).det = ((X j₀).det : ℂ) := by
      change ((X j₀).map Complex.ofRealHom).det = ((X j₀).det : ℂ)
      exact (RingHom.map_det Complex.ofRealHom (X j₀)).symm
    rw [hmap]; exact Complex.ofReal_ne_zero.mpr hj₀
  have hunit : IsUnit ((X j₀).map (Complex.ofReal : ℝ → ℂ)).det := isUnit_iff_ne_zero.mpr hdetC
  have hv0 := congrArg (fun w => ((X j₀).map (Complex.ofReal : ℝ → ℂ))⁻¹ *ᵥ w) hXv0
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, Matrix.mulVec_zero] at hv0
  exact hvne hv0

/-! ## Part 3B: All-`n` Lower-Cutoff `RR₂`, Full All-`n` Interval-Report `RR₂`, and Full CNA -/

/-- Helper: for any `3 × 3` matrix `M`, `M + ε • 1` is nonsingular for all sufficiently small `ε > 0`. -/
lemma eventually_det_add_smul_one_ne_zero (M : Matrix (Fin 3) (Fin 3) ℝ) :
    ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), (M + ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det ≠ 0 := by
  let P : Polynomial ℝ :=
    Polynomial.X ^ 3 + Polynomial.C (tr3 M) * Polynomial.X ^ 2 +
    Polynomial.C (e2_3 M) * Polynomial.X + Polynomial.C M.det
  have hPeval (ε : ℝ) : P.eval ε = (M + ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det := by
    rw [Matrix.det_fin_three]
    simp only [P, tr3, e2_3, Matrix.det_fin_three, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
    ring
  have hPne : P ≠ 0 := by
    intro h0
    have hcoeff : P.coeff 3 = 0 := by rw [h0]; simp
    have hcoeff1 : P.coeff 3 = 1 := by
      simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow]
    linarith
  let S : Finset ℝ := P.roots.toFinset.filter (fun r => 0 < r)
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → P.eval ε ≠ 0 := by
    by_cases hS : S.Nonempty
    · refine ⟨S.min' hS, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2, fun ε hε0 hεlt hev => ?_⟩
      have hmem : ε ∈ S := Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr hev), hε0⟩
      exact not_lt.mpr (Finset.min'_le S ε hmem) hεlt
    · refine ⟨1, zero_lt_one, fun ε hε0 _ hev => ?_⟩
      have hmem : ε ∈ S := Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr hev), hε0⟩
      exact hS ⟨ε, hmem⟩
  obtain ⟨δ, hδ, hno⟩ := hex_δ
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε0, hεlt⟩
  rw [← hPeval ε]
  exact hno ε hε0 hεlt

private lemma continuous_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun ε => ∑ i ∈ s, f i ε) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert x s hx ih =>
    have : (fun ε => ∑ i ∈ insert x s, f i ε) = fun ε => f x ε + ∑ i ∈ s, f i ε :=
      funext fun ε => Finset.sum_insert hx
    rw [this]
    exact (hf x (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Helper: `det3Tensor (fun j => X j + ε • 1)` has continuous coefficients in `ε`. -/
lemma continuous_det3Tensor_coeff {n : ℕ} (X : Fin n → Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3 → Fin n) :
    Continuous (fun ε : ℝ => (det3Tensor (fun j => X j + ε • (1 : Matrix (Fin 3) (Fin 3) ℝ))).coeff a) := by
  unfold det3Tensor; dsimp only
  have hcont_entry (j : Fin n) (p i : Fin 3) :
      Continuous (fun ε : ℝ => (X j + ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)) p i) := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact continuous_const.add (continuous_id.mul continuous_const)
  have hcont_det (p q r : Fin 3) :
      Continuous (fun ε : ℝ => (det3v ((X (a 0) + ε • 1) p) ((X (a 1) + ε • 1) q) ((X (a 2) + ε • 1) r)) ^ 2) := by
    unfold det3v
    refine Continuous.pow ?_ 2
    exact (((hcont_entry (a 0) p 0).mul (((hcont_entry (a 1) q 1).mul (hcont_entry (a 2) r 2)).sub
        ((hcont_entry (a 1) q 2).mul (hcont_entry (a 2) r 1)))).sub
      ((hcont_entry (a 0) p 1).mul (((hcont_entry (a 1) q 0).mul (hcont_entry (a 2) r 2)).sub
        ((hcont_entry (a 1) q 2).mul (hcont_entry (a 2) r 0))))).add
      ((hcont_entry (a 0) p 2).mul (((hcont_entry (a 1) q 0).mul (hcont_entry (a 2) r 1)).sub
        ((hcont_entry (a 1) q 1).mul (hcont_entry (a 2) r 0))))
  refine continuous_const.mul ?_
  refine continuous_finset_sum' Finset.univ
    (fun p ε => ∑ q : Fin 3, ∑ r : Fin 3, (det3v ((X (a 0) + ε • 1) p) ((X (a 1) + ε • 1) q) ((X (a 2) + ε • 1) r)) ^ 2)
    fun p _ => continuous_finset_sum' Finset.univ
      (fun q ε => ∑ r : Fin 3, (det3v ((X (a 0) + ε • 1) p) ((X (a 1) + ε • 1) q) ((X (a 2) + ε • 1) r)) ^ 2)
      fun q _ => continuous_finset_sum' Finset.univ
        (fun r ε => (det3v ((X (a 0) + ε • 1) p) ((X (a 1) + ε • 1) q) ((X (a 2) + ε • 1) r)) ^ 2)
        fun r _ => hcont_det p q r

private lemma fin3_perm_cases {i0 i1 i2 : Fin 3} (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) :
    (i0 = 0 ∧ i1 = 1 ∧ i2 = 2) ∨ (i0 = 0 ∧ i1 = 2 ∧ i2 = 1) ∨
    (i0 = 1 ∧ i1 = 0 ∧ i2 = 2) ∨ (i0 = 1 ∧ i1 = 2 ∧ i2 = 0) ∨
    (i0 = 2 ∧ i1 = 0 ∧ i2 = 1) ∨ (i0 = 2 ∧ i1 = 1 ∧ i2 = 0) := by
  omega

set_option maxHeartbeats 800000 in

/-- **All-`n` Non-Pólya–Schur Lower-Cutoff `RR₂` (`B_{r₀} ≥ 1`) for `3 × 3` Determinantal Polynomials**:
For ANY `n`, ANY `X : Fin n → Matrix (Fin 3) (Fin 3) ℝ`, ANY three distinct blocks `u, v, r₀`,
and ANY subset `S ⊆ Finset.univ` of surviving background blocks (with `u, v, r₀ ∉ S`),
letting `M(i, j)` be the sum of `tensorCountLaw (det3Tensor X) x` over `x u = i, x v = j, x r₀ ≥ 1`
and `x k = 0` for `k ∉ {u, v, r₀} ∪ S`:
`M(0, 0) * M(1, 1) ≤ M(1, 0) * M(0, 1)`. -/
theorem det3_lower_cutoff_rr2 {n : ℕ} (X : Fin n → Matrix (Fin 3) (Fin 3) ℝ)
    (u v r₀ : Fin n) (huv : u ≠ v) (hur : u ≠ r₀) (hvr : v ≠ r₀)
    (S : Finset (Fin n)) (huS : u ∉ S) (hvS : v ∉ S) (hrS : r₀ ∉ S) :
    let allowed (x : Counts n) : Prop :=
      1 ≤ x r₀ ∧ ∀ k, k ≠ u → k ≠ v → k ≠ r₀ → k ∉ S → x k = 0
    let M (i j : ℕ) := ∑ x ∈ validCounts 3 n,
      if x u = i ∧ x v = j ∧ allowed x then tensorCountLaw (det3Tensor X) x else 0
    M 0 0 * M 1 1 ≤ M 1 0 * M 0 1 := by
  intro allowed M
  -- First prove the identity for `X r₀` nonsingular (`(X r₀).det ≠ 0`) by right-multiplying by `(X r₀)⁻¹`!
  have hnonsing : ∀ (Y : Fin n → Matrix (Fin 3) (Fin 3) ℝ), (Y r₀).det ≠ 0 →
      let MY (i j : ℕ) := ∑ x ∈ validCounts 3 n,
        if x u = i ∧ x v = j ∧ allowed x then tensorCountLaw (det3Tensor Y) x else 0
      MY 0 0 * MY 1 1 ≤ MY 1 0 * MY 0 1 := by
    intro Y hYr₀ MY
    -- Reduce to `Z j := Y j * (Y r₀)⁻¹`, which has `Z r₀ = 1` (`I₃`)!
    let R : Matrix (Fin 3) (Fin 3) ℝ := (Y r₀)⁻¹
    let Z : Fin n → Matrix (Fin 3) (Fin 3) ℝ := fun j => Y j * R
    have hunit : IsUnit (Y r₀).det := isUnit_iff_ne_zero.mpr hYr₀
    have hZr₀ : Z r₀ = 1 := Matrix.mul_nonsing_inv (Y r₀) hunit
    have hRdet_pos : 0 < (R.det) ^ 2 := sq_pos_of_ne_zero (by
      have hmul : (Y r₀).det * R.det = 1 := by
        rw [← Matrix.det_mul]; exact (congrArg Matrix.det hZr₀).trans Matrix.det_one
      intro h0; rw [h0, mul_zero] at hmul; norm_num at hmul)
    -- `tensorCountLaw (det3Tensor Z) x = tensorCountLaw (det3Tensor Y) x * R.det ^ 2`.
    have hscale (i j : ℕ) :
        (∑ x ∈ validCounts 3 n, if x u = i ∧ x v = j ∧ allowed x then tensorCountLaw (det3Tensor Z) x else 0) =
        MY i j * (R.det) ^ 2 := by
      dsimp only [MY]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · unfold tensorCountLaw
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs
        · exact det3Tensor_mul_right Y R a
        · rw [zero_mul]
      · rw [zero_mul]
    -- So it suffices to prove `MZ 0 0 * MZ 1 1 ≤ MZ 1 0 * MZ 0 1` where `Z r₀ = 1`!
    suffices hZ :
        (∑ x ∈ validCounts 3 n, if x u = 0 ∧ x v = 0 ∧ allowed x then tensorCountLaw (det3Tensor Z) x else 0) *
        (∑ x ∈ validCounts 3 n, if x u = 1 ∧ x v = 1 ∧ allowed x then tensorCountLaw (det3Tensor Z) x else 0) ≤
        (∑ x ∈ validCounts 3 n, if x u = 1 ∧ x v = 0 ∧ allowed x then tensorCountLaw (det3Tensor Z) x else 0) *
        (∑ x ∈ validCounts 3 n, if x u = 0 ∧ x v = 1 ∧ allowed x then tensorCountLaw (det3Tensor Z) x else 0) by
      rw [hscale 0 0, hscale 1 1, hscale 1 0, hscale 0 1] at hZ
      have hpos : 0 < (R.det ^ 2) * (R.det ^ 2) := mul_pos hRdet_pos hRdet_pos
      nlinarith
    -- Express each `MZ i j` directly in terms of `Z u`, `Z v`, and `D = ∑ k ∈ S, (Z k)ᵀ * (Z k)`!
    let K : ℕ := S.card * 3
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let wvec : Fin (S.card * 3) → Fin 3 → ℝ := fun idx =>
      Z (eS ⟨idx.val / 3, Nat.div_lt_of_lt_mul (by linarith [idx.isLt])⟩).val
        ⟨idx.val % 3, Nat.mod_lt _ (by norm_num)⟩
    let D : Matrix (Fin 3) (Fin 3) ℝ := fun i j => ∑ k : Fin (S.card * 3), wvec k i * wvec k j
    let W : Matrix (Fin 3) (Fin 3) ℝ := (1 + tr3 D) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - D
    have hD_eq (i j : Fin 3) : D i j = ∑ s ∈ S, ∑ p : Fin 3, Z s p i * Z s p j := by
      dsimp only [D]
      let eProd : Fin (S.card * 3) ≃ Fin S.card × Fin 3 := finProdFinEquiv.symm
      rw [Fintype.sum_equiv eProd _ (fun t => Z (eS t.1).val t.2 i * Z (eS t.1).val t.2 j) (fun idx => by
        simp only [eProd, wvec, finProdFinEquiv_symm_apply]; rfl)]
      rw [Fintype.sum_prod_type]
      rw [Fintype.sum_equiv eS _ (fun s : S => ∑ p : Fin 3, Z s.val p i * Z s.val p j) (fun _ => rfl)]
      exact Finset.sum_coe_sort S (fun s => ∑ p : Fin 3, Z s p i * Z s p j)
    -- Rewrite `MZ i j` as a sum over `a : Fin 3 → Fin n`!
    have hMZ_sum (i j : ℕ) :
        (∑ x ∈ validCounts 3 n, if x u = i ∧ x v = j ∧ allowed x then tensorCountLaw (det3Tensor Z) x else 0) =
        ∑ a : Fin 3 → Fin n,
          if occupancy a u = i ∧ occupancy a v = j ∧ allowed (occupancy a) then (det3Tensor Z).coeff a else 0 := by
      have h1 : ∀ x ∈ validCounts 3 n,
          (if x u = i ∧ x v = j ∧ allowed x then tensorCountLaw (det3Tensor Z) x else 0) =
          ∑ a : Fin 3 → Fin n, if occupancy a = x ∧ x u = i ∧ x v = j ∧ allowed x then (det3Tensor Z).coeff a else 0 := by
        intro x _
        unfold tensorCountLaw
        by_cases hc : x u = i ∧ x v = j ∧ allowed x
        · rw [if_pos hc]; refine Finset.sum_congr rfl fun a _ => by simp [hc]
        · rw [if_neg hc]; symm; refine Finset.sum_eq_zero fun a _ => by simp [hc]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hmem : occupancy a ∈ validCounts 3 n := by
        rw [mem_validCounts]; unfold occupancy
        have : (∑ k : Fin n, (Finset.univ.filter (fun r : Fin 3 => a r = k)).card) = (Finset.univ : Finset (Fin 3)).card := by
          rw [← Finset.card_biUnion (fun k₁ _ k₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2))]
          congr 1; ext r; simp
        simpa using this
      rw [Finset.sum_eq_single (occupancy a)]
      · by_cases hc : occupancy a u = i ∧ occupancy a v = j ∧ allowed (occupancy a) <;> simp [hc]
      · intro x _ hne; rw [if_neg]; rintro ⟨heq, _⟩; exact hne heq.symm
      · intro hnot; exact absurd hmem hnot
    -- Now compute the four exact identities for `MZ 1 1`, `MZ 1 0`, `MZ 0 1`, `MZ 0 0`!
    -- Helper: sum over `a : Fin 3 → Fin n` with given exact occupancy multiset!
    have hcoeff_symm (j0 j1 j2 : Fin n) (a : Fin 3 → Fin n)
        (h : (a 0 = j0 ∧ a 1 = j1 ∧ a 2 = j2) ∨ (a 0 = j0 ∧ a 1 = j2 ∧ a 2 = j1) ∨
             (a 0 = j1 ∧ a 1 = j0 ∧ a 2 = j2) ∨ (a 0 = j1 ∧ a 1 = j2 ∧ a 2 = j0) ∨
             (a 0 = j2 ∧ a 1 = j0 ∧ a 2 = j1) ∨ (a 0 = j2 ∧ a 1 = j1 ∧ a 2 = j0)) :
        (det3Tensor Z).coeff a = (det3Tensor Z).coeff ![j0, j1, j2] := by
      rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · congr 1; funext i; fin_cases i <;> simp [h0, h1, h2]
      · have : a = ![j0, j1, j2] ∘ Equiv.swap (1 : Fin 3) 2 := by
          funext i; fin_cases i
          · exact h0
          · exact h1
          · exact h2
        rw [this, (det3Tensor Z).symm]
      · have : a = ![j0, j1, j2] ∘ Equiv.swap (0 : Fin 3) 1 := by
          funext i; fin_cases i
          · exact h0
          · exact h1
          · exact h2
        rw [this, (det3Tensor Z).symm]
      · have : a = ![j0, j1, j2] ∘ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) := by
          funext i; fin_cases i
          · exact h0
          · exact h1
          · exact h2
        rw [this, (det3Tensor Z).symm]
      · have : a = ![j0, j1, j2] ∘ (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) := by
          funext i; fin_cases i
          · exact h0
          · exact h1
          · exact h2
        rw [this, (det3Tensor Z).symm]
      · have : a = ![j0, j1, j2] ∘ Equiv.swap (0 : Fin 3) 2 := by
          funext i; fin_cases i
          · exact h0
          · exact h1
          · exact h2
        rw [this, (det3Tensor Z).symm]
    have hocc3 (x y z k : Fin n) :
        occupancy ![x, y, z] k = (if x = k then 1 else 0) + (if y = k then 1 else 0) + (if z = k then 1 else 0) := by
      unfold occupancy
      have hu3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
      rw [hu3]
      have h0 : (![x, y, z] : Fin 3 → Fin n) 0 = x := rfl
      have h1 : (![x, y, z] : Fin 3 → Fin n) 1 = y := rfl
      have h2 : (![x, y, z] : Fin 3 → Fin n) 2 = z := rfl
      rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton, h0, h1, h2]
      split_ifs <;> simp
    -- Elementary `det3v` identities when one or more arguments are rows of `1` (`I₃`)!
    have hdet_id1 (x y : Fin 3 → ℝ) :
        (∑ r : Fin 3, (det3v x y ((1 : Matrix (Fin 3) (Fin 3) ℝ) r)) ^ 2) =
        ∑ i : Fin 3, (cross3 x y i) ^ 2 := by
      simp [det3v, cross3, Fin.sum_univ_three, Matrix.one_apply]; ring
    have hdet_id2 (x : Fin 3 → ℝ) :
        (∑ q : Fin 3, ∑ r : Fin 3, (det3v x ((1 : Matrix (Fin 3) (Fin 3) ℝ) q) ((1 : Matrix (Fin 3) (Fin 3) ℝ) r)) ^ 2) =
        2 * ∑ i : Fin 3, (x i) ^ 2 := by
      simp [det3v, Fin.sum_univ_three, Matrix.one_apply]; ring
    have hdet_id1w (x y : Fin 3 → ℝ) :
        (∑ q : Fin 3, (det3v x ((1 : Matrix (Fin 3) (Fin 3) ℝ) q) y) ^ 2) =
        (∑ i : Fin 3, (x i) ^ 2) * (∑ j : Fin 3, (y j) ^ 2) - (∑ i : Fin 3, x i * y i) ^ 2 := by
      simp [det3v, Fin.sum_univ_three, Matrix.one_apply]; ring
    have hdet_id3 :
        (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
          (det3v ((1 : Matrix (Fin 3) (Fin 3) ℝ) p) ((1 : Matrix (Fin 3) (Fin 3) ℝ) q) ((1 : Matrix (Fin 3) (Fin 3) ℝ) r)) ^ 2) = 6 := by
      simp [det3v, Fin.sum_univ_three, Matrix.one_apply]; norm_num
    have hdet_id2w (y : Fin 3 → ℝ) :
        (∑ p : Fin 3, ∑ q : Fin 3, (det3v ((1 : Matrix (Fin 3) (Fin 3) ℝ) p) ((1 : Matrix (Fin 3) (Fin 3) ℝ) q) y) ^ 2) =
        2 * ∑ i : Fin 3, (y i) ^ 2 := by
      simp [det3v, Fin.sum_univ_three, Matrix.one_apply]; ring
    -- Compute `MZ 1 1`:
    have hMZ11 : (∑ x ∈ validCounts 3 n, if x u = 1 ∧ x v = 1 ∧ allowed x then tensorCountLaw (det3Tensor Z) x else 0) =
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ i : Fin 3, (cross3 (Z u p) (Z v q) i) ^ 2 := by
      rw [hMZ_sum]
      -- The support is the 6 permutations of `(u, v, r₀)`!
      let T6 : Finset (Fin 3 → Fin n) :=
        {![u, v, r₀], ![u, r₀, v], ![v, u, r₀], ![v, r₀, u], ![r₀, u, v], ![r₀, v, u]}
      have hsupp : ∀ a : Fin 3 → Fin n,
          (occupancy a u = 1 ∧ occupancy a v = 1 ∧ allowed (occupancy a)) ↔ a ∈ T6 := by
        intro a
        constructor
        · rintro ⟨hu, hv, hr, _⟩
          have hsum : occupancy a u + occupancy a v + occupancy a r₀ ≤ 3 := by
            have hdisj : ({u, v, r₀} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
            have hle : ∑ k ∈ ({u, v, r₀} : Finset (Fin n)), occupancy a k ≤ ∑ k : Fin n, occupancy a k :=
              Finset.sum_le_sum_of_subset hdisj
            have htot : ∑ k : Fin n, occupancy a k = 3 := by
              unfold occupancy
              have : (∑ k : Fin n, (Finset.univ.filter (fun r : Fin 3 => a r = k)).card) = (Finset.univ : Finset (Fin 3)).card := by
                rw [← Finset.card_biUnion (fun k₁ _ k₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2))]
                congr 1; ext r; simp
              simpa using this
            rw [Finset.sum_insert (by simp [huv, hur]), Finset.sum_insert (by simp [hvr]), Finset.sum_singleton] at hle
            omega
          have hr1 : occupancy a r₀ = 1 := by omega
          have hex (k : Fin n) (hk : occupancy a k = 1) : ∃ i : Fin 3, a i = k := by
            unfold occupancy at hk
            have hne : (Finset.univ.filter (fun i : Fin 3 => a i = k)).Nonempty :=
              Finset.card_pos.mp (by omega)
            obtain ⟨i, hi⟩ := hne
            exact ⟨i, (Finset.mem_filter.mp hi).2⟩
          obtain ⟨iu, hiu⟩ := hex u hu
          obtain ⟨iv, hiv⟩ := hex v hv
          obtain ⟨ir, hir⟩ := hex r₀ hr1
          have h12 : iu ≠ iv := fun h => huv (by rw [← hiu, h, hiv])
          have h13 : iu ≠ ir := fun h => hur (by rw [← hiu, h, hir])
          have h23 : iv ≠ ir := fun h => hvr (by rw [← hiv, h, hir])
          have hiu_cases := fin3_perm_cases h12 h13 h23
          simp only [T6, Finset.mem_insert, Finset.mem_singleton]
          rcases hiu_cases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
              ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
          · rw [h0] at hiu; rw [h1] at hiv; rw [h2] at hir; left; funext i; fin_cases i; exact hiu; exact hiv; exact hir
          · rw [h0] at hiu; rw [h1] at hiv; rw [h2] at hir; right; left; funext i; fin_cases i; exact hiu; exact hir; exact hiv
          · rw [h0] at hiu; rw [h1] at hiv; rw [h2] at hir; right; right; left; funext i; fin_cases i; exact hiv; exact hiu; exact hir
          · rw [h0] at hiu; rw [h1] at hiv; rw [h2] at hir; right; right; right; right; left; funext i; fin_cases i; exact hir; exact hiu; exact hiv
          · rw [h0] at hiu; rw [h1] at hiv; rw [h2] at hir; right; right; right; left; funext i; fin_cases i; exact hiv; exact hir; exact hiu
          · rw [h0] at hiu; rw [h1] at hiv; rw [h2] at hir; right; right; right; right; right; funext i; fin_cases i; exact hir; exact hiv; exact hiu
        · intro ha
          simp only [T6, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
            refine ⟨by simp [hocc3, huv, hur, hvr, huv.symm, hur.symm, hvr.symm],
                    by simp [hocc3, huv, hur, hvr, huv.symm, hur.symm, hvr.symm],
                    by simp [hocc3, huv, hur, hvr, huv.symm, hur.symm, hvr.symm],
                    fun k hku hkv hkr _ => by simp [hocc3, hku.symm, hkv.symm, hkr.symm]⟩
      have hsum_T6 : (∑ a : Fin 3 → Fin n,
            if occupancy a u = 1 ∧ occupancy a v = 1 ∧ allowed (occupancy a) then (det3Tensor Z).coeff a else 0) =
          ∑ a ∈ T6, (det3Tensor Z).coeff a := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext a; simp [hsupp]) fun _ _ => rfl
      rw [hsum_T6]
      have hcard6 : T6.card = 6 := by
        dsimp only [T6]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · intro h; simp only [Finset.mem_singleton] at h; exact huv (congrFun h 1)
        · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h
          · exact hvr (congrFun h 0)
          · exact hvr (congrFun h 0)
        · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h
          · exact hur (congrFun h 1)
          · exact hvr (congrFun h 0)
          · exact hvr (congrFun h 0)
        · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h | h
          · exact huv (congrFun h 0)
          · exact huv (congrFun h 0)
          · exact hur (congrFun h 0)
          · exact hur (congrFun h 0)
        · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h | h | h
          · exact hvr (congrFun h 1)
          · exact huv (congrFun h 0)
          · exact huv (congrFun h 0)
          · exact hur (congrFun h 0)
          · exact hur (congrFun h 0)
      have hconst6 : ∀ a ∈ T6, (det3Tensor Z).coeff a = (det3Tensor Z).coeff ![u, v, r₀] := fun a ha => by
        simp only [T6, Finset.mem_insert, Finset.mem_singleton] at ha
        exact hcoeff_symm u v r₀ a (by
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      rw [Finset.sum_congr rfl hconst6, Finset.sum_const, hcard6, nsmul_eq_mul]
      unfold det3Tensor; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hZr₀]
      simp_rw [hdet_id1]
      ring
    -- Helper: `MZ 1 0 = ∑ p : Fin 3, bil3 W (Z u p) (Z u p)` and symmetrically for `MZ 0 1`!
    have hMZ_single (t₀ t₁ : Fin n) (ht01 : t₀ ≠ t₁) (ht0r : t₀ ≠ r₀) (ht1r : t₁ ≠ r₀)
        (ht0S : t₀ ∉ S) (ht1S : t₁ ∉ S) :
        (∑ a : Fin 3 → Fin n,
          if occupancy a t₀ = 1 ∧ occupancy a t₁ = 0 ∧ 1 ≤ occupancy a r₀ ∧
            (∀ k, k ≠ t₀ → k ≠ t₁ → k ≠ r₀ → k ∉ S → occupancy a k = 0)
          then (det3Tensor Z).coeff a else 0) =
        ∑ p : Fin 3, bil3 W (Z t₀ p) (Z t₀ p) := by
      -- Every `a` in the support has either `(t₀, r₀, r₀)` (3 permutations) or `(t₀, r₀, s)` for a unique `s ∈ S` (6 permutations)!
      let A2 : Finset (Fin 3 → Fin n) := {![t₀, r₀, r₀], ![r₀, t₀, r₀], ![r₀, r₀, t₀]}
      let As (s : Fin n) : Finset (Fin 3 → Fin n) :=
        {![t₀, r₀, s], ![t₀, s, r₀], ![r₀, t₀, s], ![r₀, s, t₀], ![s, t₀, r₀], ![s, r₀, t₀]}
      have hdisj_S : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Disjoint (As s₁) (As s₂) := by
        intro s₁ _ s₂ _ hne
        rw [Finset.disjoint_left]
        intro a h1 h2
        have hocc1 : occupancy a s₁ = 1 := by
          have hs1t : s₁ ≠ t₀ := fun h => ht0S (h ▸ ‹s₁ ∈ S›)
          have hs1r : s₁ ≠ r₀ := fun h => hrS (h ▸ ‹s₁ ∈ S›)
          simp only [As, Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hocc3, hs1t, hs1r, hs1t.symm, hs1r.symm]
        have hocc2 : occupancy a s₁ = 0 := by
          have hs1t : s₁ ≠ t₀ := fun h => ht0S (h ▸ ‹s₁ ∈ S›)
          have hs1r : s₁ ≠ r₀ := fun h => hrS (h ▸ ‹s₁ ∈ S›)
          simp only [As, Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hocc3, hs1t, hs1r, hne, hs1t.symm, hs1r.symm, hne.symm]
        omega
      have hdisj_A2 : Disjoint A2 (S.biUnion As) := by
        rw [Finset.disjoint_left]
        intro a h1 h2
        rcases Finset.mem_biUnion.mp h2 with ⟨s, hs, h2'⟩
        have hsr : s ≠ r₀ := fun h => hrS (h ▸ hs)
        have hst : s ≠ t₀ := fun h => ht0S (h ▸ hs)
        have hocc1 : occupancy a s = 0 := by
          simp only [A2, Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl | rfl <;> simp [hocc3, hst.symm, hsr.symm]
        have hocc2 : occupancy a s = 1 := by
          simp only [As, Finset.mem_insert, Finset.mem_singleton] at h2'
          rcases h2' with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hocc3, hst, hsr, hst.symm, hsr.symm]
        omega
      have hsupp : ∀ a : Fin 3 → Fin n,
          (occupancy a t₀ = 1 ∧ occupancy a t₁ = 0 ∧ 1 ≤ occupancy a r₀ ∧
            ∀ k, k ≠ t₀ → k ≠ t₁ → k ≠ r₀ → k ∉ S → occupancy a k = 0) ↔
          a ∈ A2 ∪ S.biUnion As := by
        intro a
        constructor
        · rintro ⟨ht0, ht1, hr, hout⟩
          have htot : ∑ k : Fin n, occupancy a k = 3 := by
            unfold occupancy
            have : (∑ k : Fin n, (Finset.univ.filter (fun r : Fin 3 => a r = k)).card) = (Finset.univ : Finset (Fin 3)).card := by
              rw [← Finset.card_biUnion (fun k₁ _ k₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2))]
              congr 1; ext r; simp
            simpa using this
          have hsum_le : occupancy a t₀ + occupancy a r₀ ≤ 3 := by
            have hle : ∑ k ∈ ({t₀, r₀} : Finset (Fin n)), occupancy a k ≤ ∑ k : Fin n, occupancy a k :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            rw [Finset.sum_pair ht0r] at hle; omega
          have hr_cases : occupancy a r₀ = 2 ∨ occupancy a r₀ = 1 := by omega
          rcases hr_cases with hr2 | hr1
          · -- `a` has 1 copy of `t₀` and 2 copies of `r₀` → `a ∈ A2`!
            have hex : ∃ i : Fin 3, a i = t₀ := by
              unfold occupancy at ht0
              obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun i : Fin 3 => a i = t₀)).card)
              exact ⟨i, (Finset.mem_filter.mp hi).2⟩
            obtain ⟨i0, hi0⟩ := hex
            have hother : ∀ i : Fin 3, i ≠ i0 → a i = r₀ := by
              intro i hne
              by_contra hnr
              have hcard_r : (Finset.univ.filter (fun j : Fin 3 => a j = r₀)).card ≤ 1 := by
                have hsub : Finset.univ.filter (fun j : Fin 3 => a j = r₀) ⊆ (Finset.univ.erase i0).erase i := by
                  intro j hj
                  have hjr : a j = r₀ := (Finset.mem_filter.mp hj).2
                  rw [Finset.mem_erase, Finset.mem_erase]
                  refine ⟨fun h => hnr (h ▸ hjr), fun h => ht0r (by rw [← hi0, ← h, hjr]), Finset.mem_univ _⟩
                have hle := Finset.card_le_card hsub
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
                    Finset.card_erase_of_mem (Finset.mem_univ _)] at hle
                simpa using hle
              unfold occupancy at hr2; omega
            rw [Finset.mem_union]; left
            simp only [A2, Finset.mem_insert, Finset.mem_singleton]
            fin_cases i0
            · left; funext i; fin_cases i
              · exact hi0
              · exact hother 1 (by decide)
              · exact hother 2 (by decide)
            · right; left; funext i; fin_cases i
              · exact hother 0 (by decide)
              · exact hi0
              · exact hother 2 (by decide)
            · right; right; funext i; fin_cases i
              · exact hother 0 (by decide)
              · exact hother 1 (by decide)
              · exact hi0
          · -- `a` has 1 copy of `t₀`, 1 copy of `r₀`, and 1 copy of some `s ∈ S` → `a ∈ As s`!
            have hex (k : Fin n) (hk : occupancy a k = 1) : ∃ i : Fin 3, a i = k := by
              unfold occupancy at hk
              obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun i : Fin 3 => a i = k)).card)
              exact ⟨i, (Finset.mem_filter.mp hi).2⟩
            obtain ⟨i0, hi0⟩ := hex t₀ ht0
            obtain ⟨ir, hir⟩ := hex r₀ hr1
            have h0r : i0 ≠ ir := fun h => ht0r (by rw [← hi0, h, hir])
            have hex3 : ∃ i3 : Fin 3, i3 ≠ i0 ∧ i3 ≠ ir := by
              fin_cases i0 <;> fin_cases ir <;> simp at h0r <;>
                first | exact ⟨2, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨0, by decide, by decide⟩
            obtain ⟨i3, h30, h3r⟩ := hex3
            let s := a i3
            have hst0 : s ≠ t₀ := by
              intro h; have hle : 2 ≤ occupancy a t₀ := by
                have hsub : ({i0, i3} : Finset (Fin 3)) ⊆ Finset.univ.filter (fun i => a i = t₀) := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl; simp [hi0]; simp [s, h]
                have := Finset.card_le_card hsub; rw [Finset.card_pair h30.symm] at this; exact this
              omega
            have hsr0 : s ≠ r₀ := by
              intro h; have hle : 2 ≤ occupancy a r₀ := by
                have hsub : ({ir, i3} : Finset (Fin 3)) ⊆ Finset.univ.filter (fun i => a i = r₀) := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl; simp [hir]; simp [s, h]
                have := Finset.card_le_card hsub; rw [Finset.card_pair h3r.symm] at this; exact this
              omega
            have hpos_s : 1 ≤ occupancy a s := Finset.card_pos.mpr ⟨i3, by simp [s]⟩
            have hst1 : s ≠ t₁ := fun h => by rw [h] at hpos_s; omega
            have hsS : s ∈ S := by by_contra hnot; have := hout s hst0 hst1 hsr0 hnot; omega
            rw [Finset.mem_union]; right; rw [Finset.mem_biUnion]
            refine ⟨s, hsS, ?_⟩
            have hi_cases := fin3_perm_cases h0r h30.symm h3r.symm
            simp only [As, Finset.mem_insert, Finset.mem_singleton]
            have hs_eq : a i3 = s := rfl
            rcases hi_cases with ⟨h0, hr', h3⟩ | ⟨h0, hr', h3⟩ | ⟨h0, hr', h3⟩ |
                ⟨h0, hr', h3⟩ | ⟨h0, hr', h3⟩ | ⟨h0, hr', h3⟩
            · rw [h0] at hi0; rw [hr'] at hir; rw [h3] at hs_eq; left; funext i; fin_cases i; exact hi0; exact hir; exact hs_eq
            · rw [h0] at hi0; rw [hr'] at hir; rw [h3] at hs_eq; right; left; funext i; fin_cases i; exact hi0; exact hs_eq; exact hir
            · rw [h0] at hi0; rw [hr'] at hir; rw [h3] at hs_eq; right; right; left; funext i; fin_cases i; exact hir; exact hi0; exact hs_eq
            · rw [h0] at hi0; rw [hr'] at hir; rw [h3] at hs_eq; right; right; right; right; left; funext i; fin_cases i; exact hs_eq; exact hi0; exact hir
            · rw [h0] at hi0; rw [hr'] at hir; rw [h3] at hs_eq; right; right; right; left; funext i; fin_cases i; exact hir; exact hs_eq; exact hi0
            · rw [h0] at hi0; rw [hr'] at hir; rw [h3] at hs_eq; right; right; right; right; right; funext i; fin_cases i; exact hs_eq; exact hir; exact hi0
        · intro ha
          rcases Finset.mem_union.mp ha with ha2 | has
          · simp only [A2, Finset.mem_insert, Finset.mem_singleton] at ha2
            rcases ha2 with rfl | rfl | rfl <;>
              refine ⟨by simp [hocc3, ht0r, ht0r.symm],
                      by simp [hocc3, ht01, ht01.symm, ht1r, ht1r.symm],
                      by simp [hocc3, ht0r, ht0r.symm],
                      fun k hkt _ hkr _ => by simp [hocc3, hkt, hkt.symm, hkr, hkr.symm]⟩
          · rcases Finset.mem_biUnion.mp has with ⟨s, hs, has'⟩
            have hst0 : s ≠ t₀ := fun h => ht0S (h ▸ hs)
            have hst1 : s ≠ t₁ := fun h => ht1S (h ▸ hs)
            have hsr0 : s ≠ r₀ := fun h => hrS (h ▸ hs)
            simp only [As, Finset.mem_insert, Finset.mem_singleton] at has'
            rcases has' with rfl | rfl | rfl | rfl | rfl | rfl <;>
              refine ⟨by simp [hocc3, ht0r, hst0, ht0r.symm, hst0.symm],
                      by simp [hocc3, ht01, ht01.symm, ht1r, ht1r.symm, hst1, hst1.symm],
                      by simp [hocc3, ht0r, hsr0, ht0r.symm, hsr0.symm],
                      fun k hkt _ hkr hkS => by
                        have hks : k ≠ s := fun h => hkS (h ▸ hs)
                        simp [hocc3, hkt, hkt.symm, hkr, hkr.symm, hks, hks.symm]⟩
      have hsum_split : (∑ a : Fin 3 → Fin n,
            if occupancy a t₀ = 1 ∧ occupancy a t₁ = 0 ∧ 1 ≤ occupancy a r₀ ∧
              ∀ k, k ≠ t₀ → k ≠ t₁ → k ≠ r₀ → k ∉ S → occupancy a k = 0
            then (det3Tensor Z).coeff a else 0) =
          (∑ a ∈ A2, (det3Tensor Z).coeff a) + ∑ s ∈ S, ∑ a ∈ As s, (det3Tensor Z).coeff a := by
        have h1 : (∑ a : Fin 3 → Fin n,
              if occupancy a t₀ = 1 ∧ occupancy a t₁ = 0 ∧ 1 ≤ occupancy a r₀ ∧
                ∀ k, k ≠ t₀ → k ≠ t₁ → k ≠ r₀ → k ∉ S → occupancy a k = 0
              then (det3Tensor Z).coeff a else 0) =
            ∑ a : Fin 3 → Fin n, if a ∈ A2 ∪ S.biUnion As then (det3Tensor Z).coeff a else 0 :=
          Finset.sum_congr rfl fun a _ => by by_cases ha : a ∈ A2 ∪ S.biUnion As <;> simp [hsupp a, ha]
        rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_union hdisj_A2, Finset.sum_biUnion hdisj_S]
      rw [hsum_split]
      -- Compute `∑ a ∈ A2` = `∑ p, ∑ i, (Z t₀ p i)^2`!
      have hA2_val : (∑ a ∈ A2, (det3Tensor Z).coeff a) = ∑ p : Fin 3, ∑ i : Fin 3, (Z t₀ p i) ^ 2 := by
        have hcard3 : A2.card = 3 := by
          dsimp only [A2]
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · intro h; simp only [Finset.mem_singleton] at h; exact ht0r (congrFun h 1)
          · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h <;> exact ht0r (congrFun h 0)
        have hconst3 : ∀ a ∈ A2, (det3Tensor Z).coeff a = (det3Tensor Z).coeff ![t₀, r₀, r₀] := fun a ha => by
          simp only [A2, Finset.mem_insert, Finset.mem_singleton] at ha
          exact hcoeff_symm t₀ r₀ r₀ a (by rcases ha with rfl | rfl | rfl <;> simp)
        rw [Finset.sum_congr rfl hconst3, Finset.sum_const, hcard3, nsmul_eq_mul]
        unfold det3Tensor; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [hZr₀]; simp_rw [hdet_id2, ← Finset.mul_sum]; ring
      -- Compute `∑ s ∈ S, ∑ a ∈ As s` = `∑ p, (tr3 D * ∑ i, (Z t₀ p i)^2 - bil3 D (Z t₀ p) (Z t₀ p))`!
      have hAs_val (s : Fin n) (hs : s ∈ S) :
          (∑ a ∈ As s, (det3Tensor Z).coeff a) =
          ∑ p : Fin 3, ∑ r : Fin 3,
            ((∑ i : Fin 3, (Z t₀ p i) ^ 2) * (∑ j : Fin 3, (Z s r j) ^ 2) - (∑ i : Fin 3, Z t₀ p i * Z s r i) ^ 2) := by
        have hst0 : s ≠ t₀ := fun h => ht0S (h ▸ hs)
        have hsr0 : s ≠ r₀ := fun h => hrS (h ▸ hs)
        have hcard6 : (As s).card = 6 := by
          dsimp only [As]
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · intro h; simp only [Finset.mem_singleton] at h; exact ht0r (congrFun h 1)
          · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h <;> exact hsr0.symm (congrFun h 0)
          · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h | h
            · exact hst0.symm (congrFun h 1)
            · exact hsr0.symm (congrFun h 0)
            · exact hsr0.symm (congrFun h 0)
          · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h | h | h
            · exact ht0r (congrFun h 0)
            · exact ht0r (congrFun h 0)
            · exact hst0.symm (congrFun h 0)
            · exact hst0.symm (congrFun h 0)
          · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h | h | h | h
            · exact hsr0.symm (congrFun h 1)
            · exact ht0r (congrFun h 0)
            · exact ht0r (congrFun h 0)
            · exact hst0.symm (congrFun h 0)
            · exact hst0.symm (congrFun h 0)
        have hconst6 : ∀ a ∈ As s, (det3Tensor Z).coeff a = (det3Tensor Z).coeff ![t₀, r₀, s] := fun a ha => by
          simp only [As, Finset.mem_insert, Finset.mem_singleton] at ha
          exact hcoeff_symm t₀ r₀ s a (by rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        rw [Finset.sum_congr rfl hconst6, Finset.sum_const, hcard6, nsmul_eq_mul]
        unfold det3Tensor; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [hZr₀]
        have hswap (p : Fin 3) :
            (∑ q : Fin 3, ∑ r : Fin 3, (det3v (Z t₀ p) ((1 : Matrix (Fin 3) (Fin 3) ℝ) q) (Z s r)) ^ 2) =
            ∑ r : Fin 3, ((∑ i : Fin 3, (Z t₀ p i) ^ 2) * (∑ j : Fin 3, (Z s r j) ^ 2) - (∑ i : Fin 3, Z t₀ p i * Z s r i) ^ 2) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ => hdet_id1w (Z t₀ p) (Z s r)
        simp_rw [hswap]; ring
      rw [hA2_val, Finset.sum_congr rfl hAs_val]
      rw [Finset.sum_comm (s := S), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hbilW : bil3 W (Z t₀ p) (Z t₀ p) =
          (∑ i : Fin 3, Z t₀ p i ^ 2) * (1 + tr3 D) - bil3 D (Z t₀ p) (Z t₀ p) := by
        simp only [bil3, W, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Fin.sum_univ_three, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
          show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
          show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
        ring
      rw [hbilW]
      have htr_part : (∑ s ∈ S, ∑ r : Fin 3, (∑ i : Fin 3, Z t₀ p i ^ 2) * (∑ j : Fin 3, Z s r j ^ 2)) =
          (∑ i : Fin 3, Z t₀ p i ^ 2) * tr3 D := by
        simp only [tr3, hD_eq, Fin.sum_univ_three, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      have hdot_part : (∑ s ∈ S, ∑ r : Fin 3, (∑ i : Fin 3, Z t₀ p i * Z s r i) ^ 2) =
          bil3 D (Z t₀ p) (Z t₀ p) := by
        simp only [bil3, hD_eq, Fin.sum_univ_three, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      simp_rw [Finset.sum_sub_distrib]
      rw [htr_part, hdot_part]
      ring
    -- Compute `MZ 0 0 = 1 + tr3 D + e2_3 D`!
    have hMZ00 : (∑ x ∈ validCounts 3 n, if x u = 0 ∧ x v = 0 ∧ allowed x then tensorCountLaw (det3Tensor Z) x else 0) =
        1 + tr3 D + e2_3 D := by
      -- Use `evalC_det3Tensor` at `z_k = if k = r₀ then 1 else if k ∈ S then t else 0`!
      -- Wait: `evalC (det3Tensor Z) z = (1 + t • D).det = 1 + t * tr3 D + t^2 * e2_3 D + t^3 * det D`!
      -- Comparing `[t^0] + [t^1] + [t^2]` directly via polynomial evaluation at `t = 1` minus `[t^3]`!
      let z1 : Fin n → ℂ := fun k => if k = r₀ ∨ k ∈ S then 1 else 0
      let z0 : Fin n → ℂ := fun k => if k ∈ S then 1 else 0
      have hdiff : evalC (det3Tensor Z) z1 - evalC (det3Tensor Z) z0 =
          ((∑ x ∈ validCounts 3 n, if x u = 0 ∧ x v = 0 ∧ allowed x then tensorCountLaw (det3Tensor Z) x else 0 : ℝ) : ℂ) := by
        rw [hMZ_sum, Complex.ofReal_sum]
        unfold evalC
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hall : ∀ i : Fin 3, a i = r₀ ∨ a i ∈ S
        · have hprod1 : (∏ i : Fin 3, z1 (a i)) = 1 := Finset.prod_eq_one fun i _ => if_pos (hall i)
          by_cases hr : 1 ≤ occupancy a r₀
          · have hprod0 : (∏ i : Fin 3, z0 (a i)) = 0 := by
              unfold occupancy at hr
              obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun i : Fin 3 => a i = r₀)).card)
              have ha0 : a i0 = r₀ := (Finset.mem_filter.mp hi0).2
              exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [z0, ha0, hrS])
            have hcond : occupancy a u = 0 ∧ occupancy a v = 0 ∧ allowed (occupancy a) := by
              refine ⟨by unfold occupancy; simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; rcases hall i with h | h; exact h ▸ hur.symm; exact fun h' => huS (h' ▸ h),
                      by unfold occupancy; simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; rcases hall i with h | h; exact h ▸ hvr.symm; exact fun h' => hvS (h' ▸ h),
                      hr, fun k _ _ hkr hkS => by unfold occupancy; simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; rcases hall i with h | h; exact h ▸ hkr.symm; exact fun h' => hkS (h' ▸ h)⟩
            rw [hprod1, hprod0, mul_one, mul_zero, sub_zero, if_pos hcond]
          · have hprod0 : (∏ i : Fin 3, z0 (a i)) = 1 := Finset.prod_eq_one fun i _ => by
              rcases hall i with h | h
              · exfalso; apply hr; exact Finset.card_pos.mpr ⟨i, by simp [h]⟩
              · exact if_pos h
            have hnot : ¬ (occupancy a u = 0 ∧ occupancy a v = 0 ∧ allowed (occupancy a)) := fun h => hr h.2.2.1
            rw [hprod1, hprod0, sub_self, if_neg hnot, Complex.ofReal_zero]
        · push Not at hall; obtain ⟨i0, hi0⟩ := hall
          have hprod1 : (∏ i : Fin 3, z1 (a i)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [z1, hi0.1, hi0.2])
          have hprod0 : (∏ i : Fin 3, z0 (a i)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [z0, hi0.2])
          have hnot : ¬ (occupancy a u = 0 ∧ occupancy a v = 0 ∧ allowed (occupancy a)) := by
            rintro ⟨hu, hv, _, hout⟩
            have hpos : 1 ≤ occupancy a (a i0) := Finset.card_pos.mpr ⟨i0, by simp⟩
            by_cases h1 : a i0 = u
            · rw [h1] at hpos; omega
            · by_cases h2 : a i0 = v
              · rw [h2] at hpos; omega
              · have := hout (a i0) h1 h2 hi0.1 hi0.2; omega
          simp [hprod1, hprod0, hnot]
      have heval1 : evalC (det3Tensor Z) z1 = (((1 : Matrix (Fin 3) (Fin 3) ℝ) + D).det : ℂ) := by
        rw [evalC_det3Tensor]
        have hmap : (((1 : Matrix (Fin 3) (Fin 3) ℝ) + D).det : ℂ) =
            (((1 : Matrix (Fin 3) (Fin 3) ℝ) + D).map (Complex.ofReal : ℝ → ℂ)).det := by
          change (((1 : Matrix (Fin 3) (Fin 3) ℝ) + D).det : ℂ) =
            (((1 : Matrix (Fin 3) (Fin 3) ℝ) + D).map Complex.ofRealHom).det
          exact RingHom.map_det Complex.ofRealHom ((1 : Matrix (Fin 3) (Fin 3) ℝ) + D)
        rw [hmap]; congr 1; ext i j
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.add_apply,
          Matrix.mul_apply, Matrix.transpose_apply, hD_eq, z1, Complex.ofReal_add, Complex.ofReal_sum,
          Complex.ofReal_mul]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
        simp only [true_or, ↓reduceIte, one_mul, hZr₀, Matrix.transpose_one, Matrix.one_mul]
        congr 1
        · fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, Fin.sum_univ_three]
        · have hSsub : S ⊆ Finset.univ.erase r₀ := fun s hs => Finset.mem_erase.mpr ⟨fun h => hrS (h ▸ hs), Finset.mem_univ _⟩
          rw [← Finset.sum_subset hSsub]
          · refine Finset.sum_congr rfl fun s hs => by simp [hs]
          · intro k hk hnot; simp [Finset.ne_of_mem_erase hk, hnot]
      have heval0 : evalC (det3Tensor Z) z0 = (D.det : ℂ) := by
        rw [evalC_det3Tensor]
        have hmap : (D.det : ℂ) = (D.map (Complex.ofReal : ℝ → ℂ)).det := by
          change (D.det : ℂ) = (D.map Complex.ofRealHom).det
          exact RingHom.map_det Complex.ofRealHom D
        rw [hmap]; congr 1; ext i j
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
          Matrix.mul_apply, Matrix.transpose_apply, hD_eq, z0, Complex.ofReal_sum, Complex.ofReal_mul]
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun s hs => by simp [hs]
        · intro k _ hnot; simp [hnot]
      have hdet_diff : ((1 : Matrix (Fin 3) (Fin 3) ℝ) + D).det - D.det = 1 + tr3 D + e2_3 D := by
        rw [Matrix.det_fin_three, Matrix.det_fin_three]
        simp only [Matrix.add_apply, Matrix.one_apply, tr3, e2_3,
          show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
          show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
          show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, zero_add]
        ring
      have hCeq : ((∑ x ∈ validCounts 3 n, if x u = 0 ∧ x v = 0 ∧ allowed x then tensorCountLaw (det3Tensor Z) x else 0 : ℝ) : ℂ) =
          ((1 + tr3 D + e2_3 D : ℝ) : ℂ) := by
        rw [← hdiff, heval1, heval0, ← Complex.ofReal_sub, hdet_diff]
      exact Complex.ofReal_injective hCeq
    -- Combine `hMZ00`, `hMZ11`, `hMZ_single` (for `u` and `v`), and `det3_rank1_lower_cutoff_sos`!
    have hMZ10 : (∑ x ∈ validCounts 3 n, if x u = 1 ∧ x v = 0 ∧ allowed x then tensorCountLaw (det3Tensor Z) x else 0) =
        ∑ p : Fin 3, bil3 W (Z u p) (Z u p) := by
      rw [hMZ_sum]; exact hMZ_single u v huv hur hvr huS hvS
    have hMZ01 : (∑ x ∈ validCounts 3 n, if x u = 0 ∧ x v = 1 ∧ allowed x then tensorCountLaw (det3Tensor Z) x else 0) =
        ∑ q : Fin 3, bil3 W (Z v q) (Z v q) := by
      rw [hMZ_sum]
      have : (∑ a : Fin 3 → Fin n, if occupancy a u = 0 ∧ occupancy a v = 1 ∧ allowed (occupancy a) then (det3Tensor Z).coeff a else 0) =
          ∑ a : Fin 3 → Fin n, if occupancy a v = 1 ∧ occupancy a u = 0 ∧ 1 ≤ occupancy a r₀ ∧
            (∀ k, k ≠ v → k ≠ u → k ≠ r₀ → k ∉ S → occupancy a k = 0) then (det3Tensor Z).coeff a else 0 :=
        Finset.sum_congr rfl fun a _ => by
          congr 1; apply propext; constructor
          · rintro ⟨hu, hv, hr, hout⟩; exact ⟨hv, hu, hr, fun k h1 h2 h3 h4 => hout k h2 h1 h3 h4⟩
          · rintro ⟨hv, hu, hr, hout⟩; exact ⟨hu, hv, hr, fun k h1 h2 h3 h4 => hout k h2 h1 h3 h4⟩
      rw [this]; exact hMZ_single v u huv.symm hvr hur hvS huS
    rw [hMZ00, hMZ11, hMZ10, hMZ01, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    exact det3_rank1_lower_cutoff_sos wvec (Z u p) (Z v q)
  -- General (possibly singular `X r₀`) case: perturb `X_ε j := X j + ε • 1` and take `ε → 0⁺`!
  let M_eps (i j : ℕ) (ε : ℝ) : ℝ :=
    ∑ x ∈ validCounts 3 n, if x u = i ∧ x v = j ∧ allowed x then
      tensorCountLaw (det3Tensor (fun k => X k + ε • (1 : Matrix (Fin 3) (Fin 3) ℝ))) x
    else 0
  have hcont (i j : ℕ) : Continuous (M_eps i j) := by
    refine continuous_finset_sum' (validCounts 3 n)
      (fun x ε => if x u = i ∧ x v = j ∧ allowed x then
        tensorCountLaw (det3Tensor (fun k => X k + ε • (1 : Matrix (Fin 3) (Fin 3) ℝ))) x else 0)
      fun x _ => ?_
    by_cases hc : x u = i ∧ x v = j ∧ allowed x
    · simp only [hc, ↓reduceIte, tensorCountLaw]
      refine continuous_finset_sum' Finset.univ
        (fun a ε => if occupancy a = x then
          (det3Tensor (fun k => X k + ε • (1 : Matrix (Fin 3) (Fin 3) ℝ))).coeff a else 0)
        fun a _ => ?_
      by_cases hocc : occupancy a = x
      · simp only [hocc, ↓reduceIte]; exact continuous_det3Tensor_coeff X a
      · simp only [hocc, ↓reduceIte]; exact continuous_const
    · simp only [hc, ↓reduceIte]; exact continuous_const
  have hL : Filter.Tendsto (fun ε => M_eps 0 0 ε * M_eps 1 1 ε) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (M_eps 0 0 0 * M_eps 1 1 0)) :=
    ((hcont 0 0).mul (hcont 1 1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hR : Filter.Tendsto (fun ε => M_eps 1 0 ε * M_eps 0 1 ε) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (M_eps 1 0 0 * M_eps 0 1 0)) :=
    ((hcont 1 0).mul (hcont 0 1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), M_eps 0 0 ε * M_eps 1 1 ε ≤ M_eps 1 0 ε * M_eps 0 1 ε := by
    filter_upwards [eventually_det_add_smul_one_ne_zero (X r₀)] with ε hε
    exact hnonsing (fun k => X k + ε • 1) hε
  have hlim := le_of_tendsto_of_tendsto hL hR hev
  simpa [M_eps, M] using hlim

/-- Interval-report-conditioned count law of a `3 × 3` PSD determinantal polynomial on `Counts n`:
`det3IntervalLaw X a b x = (∏ j, if a j ≤ x j ∧ x j ≤ b j then 1 else 0) * tensorCountLaw (det3Tensor X) x`. -/
def det3IntervalLaw {n : ℕ} (X : Fin n → Matrix (Fin 3) (Fin 3) ℝ)
    (a b : Fin n → ℕ) : Counts n → ℝ :=
  fun x => (∏ j : Fin n, if a j ≤ x j ∧ x j ≤ b j then (1 : ℝ) else 0) * tensorCountLaw (det3Tensor X) x

lemma det3IntervalLaw_nonneg {n : ℕ} (X : Fin n → Matrix (Fin 3) (Fin 3) ℝ)
    (a b : Fin n → ℕ) (x : Counts n) : 0 ≤ det3IntervalLaw X a b x :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num)
    (Finset.sum_nonneg fun t _ => by split_ifs; exact det3Tensor_coeff_nonneg X t; exact le_rfl)

/-- **THEOREM — Full All-`n` (`n ≥ 2`) Degree-3 Interval-Report `RR₂` for All `3 × 3` PSD
Determinantal Polynomials**:
For ANY `n`, ANY `X : Fin n → Matrix (Fin 3) (Fin 3) ℝ`, ANY interval bounds `a, b : Fin n → ℕ`,
and ANY distinct `u ≠ v`, `i₁ ≤ i₂`, `j₁ ≤ j₂`, the pair marginal of `det3IntervalLaw X a b`
satisfies `RR₂`! -/
theorem det3_interval_rr2 {n : ℕ} (X : Fin n → Matrix (Fin 3) (Fin 3) ℝ)
    (a b : Fin n → ℕ) (u v : Fin n) (huv : u ≠ v)
    (i₁ i₂ j₁ j₂ : ℕ) (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) :
    (∑ x ∈ validCounts 3 n, if x u = i₁ ∧ x v = j₁ then det3IntervalLaw X a b x else 0) *
    (∑ x ∈ validCounts 3 n, if x u = i₂ ∧ x v = j₂ then det3IntervalLaw X a b x else 0) ≤
    (∑ x ∈ validCounts 3 n, if x u = i₁ ∧ x v = j₂ then det3IntervalLaw X a b x else 0) *
    (∑ x ∈ validCounts 3 n, if x u = i₂ ∧ x v = j₁ then det3IntervalLaw X a b x else 0) := by
  -- Trivial cases: `i₁ = i₂`, `j₁ = j₂`, or any interval empty (`b r < a r` or `3 < a r`).
  by_cases heqi : i₁ = i₂
  · subst heqi; ring_nf; exact le_rfl
  by_cases heqj : j₁ = j₂
  · subst heqj; ring_nf; exact le_rfl
  have hi_lt : i₁ < i₂ := lt_of_le_of_ne hi heqi
  have hj_lt : j₁ < j₂ := lt_of_le_of_ne hj heqj
  -- Factor out the `(u, v)` interval indicators!
  let bgOk (x : Counts n) : Prop := ∀ r, r ≠ u → r ≠ v → a r ≤ x r ∧ x r ≤ b r
  have hfac (i j : ℕ) :
      (∑ x ∈ validCounts 3 n, if x u = i ∧ x v = j then det3IntervalLaw X a b x else 0) =
      (if a u ≤ i ∧ i ≤ b u ∧ a v ≤ j ∧ j ≤ b v then (1 : ℝ) else 0) *
      ∑ x ∈ validCounts 3 n, if x u = i ∧ x v = j ∧ bgOk x then tensorCountLaw (det3Tensor X) x else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxy : x u = i ∧ x v = j
    · rw [if_pos hxy]
      unfold det3IntervalLaw
      have hprod_split : (∏ k : Fin n, if a k ≤ x k ∧ x k ≤ b k then (1 : ℝ) else 0) =
          (if a u ≤ i ∧ i ≤ b u ∧ a v ≤ j ∧ j ≤ b v then 1 else 0) *
          (if bgOk x then 1 else 0) := by
        have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
            ← Finset.mul_prod_erase (Finset.univ.erase u) _ hv_mem, hxy.1, hxy.2]
        have hbg : (∏ k ∈ (Finset.univ.erase u).erase v, if a k ≤ x k ∧ x k ≤ b k then (1 : ℝ) else 0) =
            if bgOk x then 1 else 0 := by
          by_cases h : bgOk x
          · rw [if_pos h]; exact Finset.prod_eq_one fun k hk =>
              if_pos (h k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk))
          · rw [if_neg h]; dsimp only [bgOk] at h; push Not at h; obtain ⟨r, hru, hrv, hbad⟩ := h
            exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hrv, Finset.mem_erase.mpr ⟨hru, Finset.mem_univ r⟩⟩)
              (if_neg (fun h' => by have := hbad h'.1; omega))
        rw [hbg]
        by_cases h1 : a u ≤ i ∧ i ≤ b u <;> by_cases h2 : a v ≤ j ∧ j ≤ b v <;> by_cases h3 : bgOk x <;>
          simp [h1, h2, h3]
      rw [hprod_split]
      by_cases h1 : a u ≤ i ∧ i ≤ b u ∧ a v ≤ j ∧ j ≤ b v <;> by_cases h2 : bgOk x <;> simp [h1, h2, hxy]
    · have hxy' : ¬(x u = i ∧ x v = j ∧ bgOk x) := fun h => hxy ⟨h.1, h.2.1⟩
      rw [if_neg hxy, if_neg hxy', mul_zero]
  rw [hfac i₁ j₁, hfac i₂ j₂, hfac i₁ j₂, hfac i₂ j₁]
  -- If any of `i₁, i₂ ∉ [a u, b u]` or `j₁, j₂ ∉ [a v, b v]`, LHS = 0 ≤ RHS!
  by_cases huv_ok : (a u ≤ i₁ ∧ i₁ ≤ b u) ∧ (a u ≤ i₂ ∧ i₂ ≤ b u) ∧ (a v ≤ j₁ ∧ j₁ ≤ b v) ∧ (a v ≤ j₂ ∧ j₂ ≤ b v)
  swap
  · have hnn_sum (i j : ℕ) : 0 ≤ ∑ x ∈ validCounts 3 n,
        if x u = i ∧ x v = j ∧ bgOk x then tensorCountLaw (det3Tensor X) x else 0 :=
      Finset.sum_nonneg fun x _ => by
        split_ifs
        · exact Finset.sum_nonneg fun t _ => by split_ifs; exact det3Tensor_coeff_nonneg X t; exact le_rfl
        · exact le_rfl
    have hcases : ¬ (a u ≤ i₁ ∧ i₁ ≤ b u ∧ a v ≤ j₁ ∧ j₁ ≤ b v) ∨
        ¬ (a u ≤ i₂ ∧ i₂ ≤ b u ∧ a v ≤ j₂ ∧ j₂ ≤ b v) := by tauto
    rcases hcases with h | h
    · rw [if_neg h, zero_mul, zero_mul]
      exact mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) (hnn_sum i₁ j₂))
        (mul_nonneg (by split_ifs <;> norm_num) (hnn_sum i₂ j₁))
    · rw [if_neg h, zero_mul, mul_zero]
      exact mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) (hnn_sum i₁ j₂))
        (mul_nonneg (by split_ifs <;> norm_num) (hnn_sum i₂ j₁))
  simp only [huv_ok.1.1, huv_ok.1.2, huv_ok.2.1.1, huv_ok.2.1.2, huv_ok.2.2.1.1, huv_ok.2.2.1.2,
    huv_ok.2.2.2.1, huv_ok.2.2.2.2, and_self, ↓reduceIte, one_mul]
  -- Now we have only the background condition `bgOk`!
  -- Let `L := {r ∈ univ | r ≠ u ∧ r ≠ v ∧ 1 ≤ a r}` be the background blocks with lower cutoff `a r ≥ 1`.
  let L : Finset (Fin n) := Finset.univ.filter (fun r => r ≠ u ∧ r ≠ v ∧ 1 ≤ a r)
  have hMnn (i j : ℕ) : 0 ≤ ∑ x ∈ validCounts 3 n, if x u = i ∧ x v = j ∧ bgOk x then tensorCountLaw (det3Tensor X) x else 0 :=
    Finset.sum_nonneg fun x _ => by
      split_ifs
      · exact Finset.sum_nonneg fun t _ => by split_ifs; exact det3Tensor_coeff_nonneg X t; exact le_rfl
      · exact le_rfl
  -- Check if any background block has empty interval (`b r < a r`) or `2 ≤ a r` or `2 ≤ L.card`:
  -- In all those cases, `M(i₂, j₂) = 0` (since `i₂ ≥ 1, j₂ ≥ 1` so `i₂ + j₂ ≥ 2`), hence LHS = 0 ≤ RHS!
  by_cases htriv : (∃ r, r ≠ u ∧ r ≠ v ∧ (b r < a r ∨ 2 ≤ a r)) ∨ 2 ≤ L.card
  · have hzero : (∑ x ∈ validCounts 3 n, if x u = i₂ ∧ x v = j₂ ∧ bgOk x then tensorCountLaw (det3Tensor X) x else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => if_neg ?_
      rintro ⟨hxu, hxv, hbg⟩
      have htot : ∑ k : Fin n, x k = 3 := mem_validCounts.mp hx
      rcases htriv with ⟨r, hru, hrv, hbad⟩ | hL2
      · have hxr := hbg r hru hrv
        rcases hbad with hlt | hge2
        · omega
        · have hle : x u + x v + x r ≤ ∑ k : Fin n, x k := by
            have hsub : ({u, v, r} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
            have h1 := Finset.sum_le_sum_of_subset hsub (f := x)
            rw [Finset.sum_insert (by simp [huv, hru.symm]), Finset.sum_insert (by simp [hrv.symm]), Finset.sum_singleton] at h1
            omega
          omega
      · obtain ⟨r₁, hr₁, r₂, hr₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
        have h1 := (Finset.mem_filter.mp hr₁).2
        have h2 := (Finset.mem_filter.mp hr₂).2
        have hx1 := hbg r₁ h1.1 h1.2.1
        have hx2 := hbg r₂ h2.1 h2.2.1
        have hle : x u + x v + x r₁ + x r₂ ≤ ∑ k : Fin n, x k := by
          have hsub : ({u, v, r₁, r₂} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          have hsum := Finset.sum_le_sum_of_subset hsub (f := x)
          rw [Finset.sum_insert (by simp [huv, h1.1.symm, h2.1.symm]),
              Finset.sum_insert (by simp [h1.2.1.symm, h2.2.1.symm]),
              Finset.sum_insert (by simp [h12]), Finset.sum_singleton] at hsum
          omega
        omega
    rw [hzero, mul_zero]; exact mul_nonneg (hMnn i₁ j₂) (hMnn i₂ j₁)
  push Not at htriv
  rcases htriv with ⟨hbg_ok, hL_lt2⟩
  -- Split on `L.card = 0` vs `L.card = 1`!
  by_cases hL0 : L.card = 0
  · -- **CASE 3**: `L = ∅`, so EVERY background block has `a r = 0` and `b r ≥ 0`!
    -- Blocks with `b r = 0` or `b r = 1` are Pólya–Schur; blocks with `b r = 2` only shrink `M(0, 0)`!
    by_cases hn3 : n < 3
    · -- `n = 2`: `x u + x v = 3`, so `i₁ + j₁ < i₂ + j₂` forces at least one of `M(i₁, j₁), M(i₂, j₂)` to be `0`!
      have hsum_uv : ∀ x ∈ validCounts 3 n, x u + x v = 3 := fun x hx => by
        have htot : ∑ k : Fin n, x k = 3 := mem_validCounts.mp hx
        have huniv : (Finset.univ : Finset (Fin n)) = {u, v} :=
          (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
            (by rw [Finset.card_pair huv, Finset.card_univ, Fintype.card_fin]; omega)).symm
        rw [huniv, Finset.sum_pair huv] at htot; exact htot
      have hzero : (∑ x ∈ validCounts 3 n, if x u = i₁ ∧ x v = j₁ ∧ bgOk x then tensorCountLaw (det3Tensor X) x else 0) = 0 ∨
          (∑ x ∈ validCounts 3 n, if x u = i₂ ∧ x v = j₂ ∧ bgOk x then tensorCountLaw (det3Tensor X) x else 0) = 0 := by
        by_cases h1 : i₁ + j₁ = 3
        · right; refine Finset.sum_eq_zero fun x hx => if_neg fun h => by have := hsum_uv x hx; omega
        · left; refine Finset.sum_eq_zero fun x hx => if_neg fun h => by have := hsum_uv x hx; omega
      rcases hzero with h | h <;> simp only [h, zero_mul, mul_zero] <;> exact mul_nonneg (hMnn i₁ j₂) (hMnn i₂ j₁)
    have hn_ge3 : 3 ≤ n := by omega
    -- Choose Pólya–Schur factors `α, β : Fin n → Fin 3 → ℝ` encoding:
    -- `b r = 0` → exact pin `0`; `b r = 1` → length-2 interval `{0, 1}`; `b r ≥ 2` or `r ∈ {u, v}` → constant `1`!
    have hex_ab (r : Fin n) : ∃ αr βr : Fin 3 → ℝ, (∀ i, 0 ≤ αr i) ∧ (∀ i, 0 ≤ βr i) ∧
        ∀ k ≤ 3, factorMult 3 αr βr k =
          if r = u ∨ r = v ∨ 2 ≤ b r then 1
          else if b r = 0 then (if k = 0 then 1 else 0)
          else (if k = 0 ∨ k = 1 then 1 else 0) := by
      by_cases h1 : r = u ∨ r = v ∨ 2 ≤ b r
      · refine ⟨fun _ => 1, fun _ => 1, fun _ => zero_le_one, fun _ => zero_le_one, fun k hk => ?_⟩
        rw [if_pos h1]
        have hpoly : factorPoly 3 (fun _ => 1) (fun _ => 1) = (1 + Polynomial.X) ^ 3 := by
          unfold factorPoly; simp [Fin.prod_univ_three, pow_three]
        unfold factorMult; rw [hpoly]
        have hcoeff : ((1 + Polynomial.X : Polynomial ℝ) ^ 3).coeff k = (Nat.choose 3 k : ℝ) := by
          rw [add_comm, Polynomial.coeff_X_add_one_pow]
        rw [hcoeff, div_self (Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hk)))]
      · by_cases hb0 : b r = 0
        · obtain ⟨αr, βr, hα, hβ, heq⟩ := factorMult_exact_pin (d := 3) (c := 0) (by omega)
          refine ⟨αr, βr, hα, hβ, fun k hk => ?_⟩
          rw [if_neg h1, if_pos hb0, heq k hk]; simp
        · obtain ⟨αr, βr, hα, hβ, heq⟩ := factorMult_len2_interval (d := 3) (c := 0) (by omega) 1 1 zero_le_one zero_le_one
          refine ⟨αr, βr, hα, hβ, fun k hk => ?_⟩
          rw [if_neg h1, if_neg hb0, heq k hk]; by_cases hk0 : k = 0 <;> by_cases hk1 : k = 1 <;> simp [hk0, hk1]
    choose α β hα hβ hmult using hex_ab
    -- For every `ε > 0` with `∀ j, (X j + ε • 1).det ≠ 0`, `realStable_polyaSchur_rr2` gives `RR₂` for the
    -- `b r ∈ {0, 1}`-tilted law `P_ε`; taking `ε → 0⁺` gives `RR₂` for `P_0`!
    let P0 (i j : ℕ) : ℝ :=
      ∑ x ∈ validCounts 3 n, if x u = i ∧ x v = j then
        tensorCountLaw (tiltVars (fun r => factorMult 3 (α r) (β r)) (det3Tensor X)) x else 0
    have hP0_rr2 : P0 i₁ j₁ * P0 i₂ j₂ ≤ P0 i₁ j₂ * P0 i₂ j₁ := by
      let P_eps (i j : ℕ) (ε : ℝ) : ℝ :=
        ∑ x ∈ validCounts 3 n, if x u = i ∧ x v = j then
          tensorCountLaw (tiltVars (fun r => factorMult 3 (α r) (β r))
            (det3Tensor (fun k => X k + ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)))) x else 0
      have hcont (i j : ℕ) : Continuous (P_eps i j) := by
        refine continuous_finset_sum' (validCounts 3 n)
          (fun x ε => if x u = i ∧ x v = j then
            tensorCountLaw (tiltVars (fun r => factorMult 3 (α r) (β r))
              (det3Tensor (fun k => X k + ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)))) x else 0)
          fun x _ => ?_
        by_cases hc : x u = i ∧ x v = j
        · simp only [hc, ↓reduceIte, tensorCountLaw]
          refine continuous_finset_sum' Finset.univ
            (fun t ε => if occupancy t = x then
              (tiltVars (fun r => factorMult 3 (α r) (β r))
                (det3Tensor (fun k => X k + ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)))).coeff t else 0)
            fun t _ => ?_
          by_cases hocc : occupancy t = x
          · simp only [hocc, ↓reduceIte, tiltVars]
            exact continuous_const.mul (continuous_det3Tensor_coeff X t)
          · simp only [hocc, ↓reduceIte]; exact continuous_const
        · simp only [hc, ↓reduceIte]; exact continuous_const
      have hL : Filter.Tendsto (fun ε => P_eps i₁ j₁ ε * P_eps i₂ j₂ ε) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (P_eps i₁ j₁ 0 * P_eps i₂ j₂ 0)) :=
        ((hcont i₁ j₁).mul (hcont i₂ j₂)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hR : Filter.Tendsto (fun ε => P_eps i₁ j₂ ε * P_eps i₂ j₁ ε) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (P_eps i₁ j₂ 0 * P_eps i₂ j₁ 0)) :=
        ((hcont i₁ j₂).mul (hcont i₂ j₁)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev_all : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ k : Fin n, (X k + ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det ≠ 0 :=
        Filter.eventually_all.mpr fun k => eventually_det_add_smul_one_ne_zero (X k)
      have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), P_eps i₁ j₁ ε * P_eps i₂ j₂ ε ≤ P_eps i₁ j₂ ε * P_eps i₂ j₁ ε := by
        filter_upwards [hev_all] with ε hε
        exact realStable_polyaSchur_rr2 hn_ge3 (det3Tensor (fun k => X k + ε • 1))
          (realStable_det3Tensor _ ⟨u, hε u⟩) (det3Tensor_coeff_pos _ hε) α β hα hβ u v huv i₁ i₂ j₁ j₂ hi hj
      have hlim := le_of_tendsto_of_tendsto hL hR hev
      simpa [P_eps, P0] using hlim
    -- Now compare our `bgOk` sums against `P0`:
    -- For EVERY `(i, j) ≠ (0, 0)`, `bgOk x ↔ ∏ r, factorMult ... = 1` (since `x r = 3` is impossible when `x u + x v ≥ 1`!),
    -- and for `(0, 0)`, `bgOk` only adds `x r ≤ 2` conditions, so `M(0, 0) ≤ P0 0 0`!
    have hcoeff_prod (x : Counts n) (hx : x ∈ validCounts 3 n) :
        tensorCountLaw (tiltVars (fun r => factorMult 3 (α r) (β r)) (det3Tensor X)) x =
        (∏ r : Fin n, factorMult 3 (α r) (β r) (x r)) * tensorCountLaw (det3Tensor X) x := by
      unfold tensorCountLaw tiltVars
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by by_cases hocc : occupancy t = x <;> simp [hocc]
    have ha0 : ∀ r, r ≠ u → r ≠ v → a r = 0 := fun r hru hrv => by
      by_contra hne
      have hrL : r ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru, hrv, by omega⟩
      have := Finset.card_pos.mpr ⟨r, hrL⟩; omega
    have hprod_eval (x : Counts n) (hx : x ∈ validCounts 3 n) :
        (∏ r : Fin n, factorMult 3 (α r) (β r) (x r)) =
        if ∀ r, r ≠ u → r ≠ v → b r ≤ 1 → x r ≤ b r then (1 : ℝ) else 0 := by
      have hxle (r : Fin n) : x r ≤ 3 := by
        have htot := mem_validCounts.mp hx
        have hle := Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
        omega
      by_cases hcond : ∀ r, r ≠ u → r ≠ v → b r ≤ 1 → x r ≤ b r
      · rw [if_pos hcond]
        refine Finset.prod_eq_one fun r _ => ?_
        rw [hmult r (x r) (hxle r)]
        by_cases h1 : r = u ∨ r = v ∨ 2 ≤ b r
        · exact if_pos h1
        · rw [if_neg h1]; push Not at h1
          have hxr := hcond r h1.1 h1.2.1 (by omega)
          by_cases hb0 : b r = 0
          · rw [if_pos hb0, if_pos (by omega)]
          · rw [if_neg hb0, if_pos (by omega)]
      · rw [if_neg hcond]; push Not at hcond
        obtain ⟨r, hru, hrv, hbr1, hxr⟩ := hcond
        refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
        rw [hmult r (x r) (hxle r), if_neg (by omega)]
        by_cases hb0 : b r = 0
        · rw [if_pos hb0, if_neg (by omega)]
        · rw [if_neg hb0, if_neg (by omega)]
    have hM_le_P0 (i j : ℕ) :
        (∑ x ∈ validCounts 3 n, if x u = i ∧ x v = j ∧ bgOk x then tensorCountLaw (det3Tensor X) x else 0) ≤ P0 i j := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [hcoeff_prod x hx, hprod_eval x hx]
      by_cases hxy : x u = i ∧ x v = j
      · rw [if_pos hxy]
        by_cases hbg : bgOk x
        · have hsmall : ∀ r, r ≠ u → r ≠ v → b r ≤ 1 → x r ≤ b r := fun r hru hrv _ => (hbg r hru hrv).2
          rw [if_pos ⟨hxy.1, hxy.2, hbg⟩, if_pos hsmall, one_mul]
        · rw [if_neg (fun h => hbg h.2.2)]
          exact mul_nonneg (by split_ifs <;> norm_num) (Finset.sum_nonneg fun t _ => by split_ifs; exact det3Tensor_coeff_nonneg X t; exact le_rfl)
      · rw [if_neg hxy, if_neg (fun h => hxy ⟨h.1, h.2.1⟩)]
    have hM_eq_P0 (i j : ℕ) (hpos : 1 ≤ i + j) :
        (∑ x ∈ validCounts 3 n, if x u = i ∧ x v = j ∧ bgOk x then tensorCountLaw (det3Tensor X) x else 0) = P0 i j := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hcoeff_prod x hx, hprod_eval x hx]
      by_cases hxy : x u = i ∧ x v = j
      · rw [if_pos hxy]
        have hiff : bgOk x ↔ ∀ r, r ≠ u → r ≠ v → b r ≤ 1 → x r ≤ b r := by
          constructor
          · intro h r hru hrv _; exact (h r hru hrv).2
          · intro h r hru hrv
            refine ⟨by rw [ha0 r hru hrv]; exact Nat.zero_le _, ?_⟩
            by_cases hbr1 : b r ≤ 1
            · exact h r hru hrv hbr1
            · have htot := mem_validCounts.mp hx
              have hle : x u + x v + x r ≤ ∑ k : Fin n, x k := by
                have h1 := Finset.sum_le_sum_of_subset (Finset.subset_univ ({u, v, r} : Finset (Fin n))) (f := x)
                rw [Finset.sum_insert (by simp [huv, hru.symm]), Finset.sum_insert (by simp [hrv.symm]), Finset.sum_singleton] at h1
                omega
              omega
        by_cases hbg : bgOk x
        · rw [if_pos ⟨hxy.1, hxy.2, hbg⟩, if_pos (hiff.mp hbg), one_mul]
        · rw [if_neg (fun h => hbg h.2.2), if_neg (fun h => hbg (hiff.mpr h)), zero_mul]
      · rw [if_neg hxy, if_neg (fun h => hxy ⟨h.1, h.2.1⟩)]
    have h12 : 1 ≤ i₁ + j₂ := by omega
    have h21 : 1 ≤ i₂ + j₁ := by omega
    have h22 : 1 ≤ i₂ + j₂ := by omega
    rw [hM_eq_P0 i₁ j₂ h12, hM_eq_P0 i₂ j₁ h21, hM_eq_P0 i₂ j₂ h22]
    exact le_trans (mul_le_mul_of_nonneg_right (hM_le_P0 i₁ j₁) (by rw [← hM_eq_P0 i₂ j₂ h22]; exact hMnn i₂ j₂)) hP0_rr2
  · -- **CASE 4**: `L.card = 1`, so there is a UNIQUE background block `r₀` with `a r₀ = 1`!
    have hL1 : L.card = 1 := by omega
    obtain ⟨r₀, hr₀_eq⟩ := Finset.card_eq_one.mp hL1
    have hr₀_mem : r₀ ∈ L := by rw [hr₀_eq]; exact Finset.mem_singleton_self _
    have hr₀_props := (Finset.mem_filter.mp hr₀_mem).2
    have hur : u ≠ r₀ := hr₀_props.1.symm
    have hvr : v ≠ r₀ := hr₀_props.2.1.symm
    have har₀ : a r₀ = 1 := by have := (hbg_ok r₀ hr₀_props.1 hr₀_props.2.1).2; omega
    have ha_other : ∀ k, k ≠ u → k ≠ v → k ≠ r₀ → a k = 0 := fun k hku hkv hkr => by
      by_contra hne
      have hkL : k ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hku, hkv, by omega⟩
      rw [hr₀_eq, Finset.mem_singleton] at hkL; exact hkr hkL
    -- Since `x r₀ ≥ 1`, any `i₂ + j₂ ≥ 3` gives `M(i₂, j₂) = 0`!
    -- So the ONLY nontrivial case is `i₁ = 0, i₂ = 1, j₁ = 0, j₂ = 1`!
    by_cases h01 : i₁ = 0 ∧ i₂ = 1 ∧ j₁ = 0 ∧ j₂ = 1
    · rcases h01 with ⟨rfl, rfl, rfl, rfl⟩
      -- Split on `b r₀ = 1` (exact pin `x r₀ = 1`, Pólya–Schur!) vs `2 ≤ b r₀` (lower cutoff `x r₀ ≥ 1`, `det3_lower_cutoff_rr2`!)
      let S : Finset (Fin n) := Finset.univ.filter (fun k => k ≠ u ∧ k ≠ v ∧ k ≠ r₀ ∧ 1 ≤ b k)
      have huS : u ∉ S := by simp [S]
      have hvS : v ∉ S := by simp [S]
      have hrS : r₀ ∉ S := by simp [S]
      by_cases hbr₀ : b r₀ = 1
      · -- Subcase 4a: `a r₀ = 1, b r₀ = 1` (exact pin `x r₀ = 1`)!
        -- Use `realStable_polyaSchur_rr2` with exact pin `x r₀ = 1`, exact pin `x k = 0` for `k ∉ {u,v,r₀} ∪ S`,
        -- and constant `1` for `k ∈ {u, v} ∪ S`! (Upper bounds `b k = 1` on `k ∈ S` only shrink `M(0, 0)`!)
        have hn_ge3 : 3 ≤ n := by
          have hsub : ({u, v, r₀} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp [huv, hur]),
              Finset.card_insert_of_notMem (by simp [hvr]), Finset.card_singleton,
              Finset.card_univ, Fintype.card_fin] at hle; exact hle
        have hex_ab (r : Fin n) : ∃ αr βr : Fin 3 → ℝ, (∀ i, 0 ≤ αr i) ∧ (∀ i, 0 ≤ βr i) ∧
            ∀ k ≤ 3, factorMult 3 αr βr k =
              if r = r₀ then (if k = 1 then (1 : ℝ) / (Nat.choose 3 1 : ℝ) else 0)
              else if r = u ∨ r = v ∨ r ∈ S then 1
              else (if k = 0 then 1 else 0) := by
          by_cases hr : r = r₀
          · obtain ⟨αr, βr, hα, hβ, heq⟩ := factorMult_exact_pin (d := 3) (c := 1) (by omega)
            exact ⟨αr, βr, hα, hβ, fun k hk => by rw [if_pos hr, heq k hk]⟩
          · by_cases h1 : r = u ∨ r = v ∨ r ∈ S
            · refine ⟨fun _ => 1, fun _ => 1, fun _ => zero_le_one, fun _ => zero_le_one, fun k hk => ?_⟩
              rw [if_neg hr, if_pos h1]
              have hpoly : factorPoly 3 (fun _ => 1) (fun _ => 1) = (1 + Polynomial.X) ^ 3 := by
                unfold factorPoly; simp [pow_three]
              unfold factorMult; rw [hpoly]
              have hcoeff : ((1 + Polynomial.X : Polynomial ℝ) ^ 3).coeff k = (Nat.choose 3 k : ℝ) := by
                rw [add_comm, Polynomial.coeff_X_add_one_pow]
              rw [hcoeff, div_self (Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hk)))]
            · obtain ⟨αr, βr, hα, hβ, heq⟩ := factorMult_exact_pin (d := 3) (c := 0) (by omega)
              exact ⟨αr, βr, hα, hβ, fun k hk => by rw [if_neg hr, if_neg h1, heq k hk]; simp⟩
        choose α β hα hβ hmult using hex_ab
        let P0 (i j : ℕ) : ℝ :=
          ∑ x ∈ validCounts 3 n, if x u = i ∧ x v = j then
            tensorCountLaw (tiltVars (fun r => factorMult 3 (α r) (β r)) (det3Tensor X)) x else 0
        have hP0_rr2 : P0 0 0 * P0 1 1 ≤ P0 0 1 * P0 1 0 := by
          let P_eps (i j : ℕ) (ε : ℝ) : ℝ :=
            ∑ x ∈ validCounts 3 n, if x u = i ∧ x v = j then
              tensorCountLaw (tiltVars (fun r => factorMult 3 (α r) (β r))
                (det3Tensor (fun k => X k + ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)))) x else 0
          have hcont (i j : ℕ) : Continuous (P_eps i j) := by
            refine continuous_finset_sum' (validCounts 3 n)
              (fun x ε => if x u = i ∧ x v = j then
                tensorCountLaw (tiltVars (fun r => factorMult 3 (α r) (β r))
                  (det3Tensor (fun k => X k + ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)))) x else 0)
              fun x _ => ?_
            by_cases hc : x u = i ∧ x v = j
            · simp only [hc, ↓reduceIte, tensorCountLaw]
              refine continuous_finset_sum' Finset.univ
                (fun t ε => if occupancy t = x then
                  (tiltVars (fun r => factorMult 3 (α r) (β r))
                    (det3Tensor (fun k => X k + ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)))).coeff t else 0)
                fun t _ => ?_
              by_cases hocc : occupancy t = x
              · simp only [hocc, ↓reduceIte, tiltVars]; exact continuous_const.mul (continuous_det3Tensor_coeff X t)
              · simp only [hocc, ↓reduceIte]; exact continuous_const
            · simp only [hc, ↓reduceIte]; exact continuous_const
          have hL : Filter.Tendsto (fun ε => P_eps 0 0 ε * P_eps 1 1 ε) (nhdsWithin 0 (Set.Ioi 0))
              (nhds (P_eps 0 0 0 * P_eps 1 1 0)) :=
            ((hcont 0 0).mul (hcont 1 1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hR : Filter.Tendsto (fun ε => P_eps 0 1 ε * P_eps 1 0 ε) (nhdsWithin 0 (Set.Ioi 0))
              (nhds (P_eps 0 1 0 * P_eps 1 0 0)) :=
            ((hcont 0 1).mul (hcont 1 0)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hev_all : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ k : Fin n, (X k + ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det ≠ 0 :=
            Filter.eventually_all.mpr fun k => eventually_det_add_smul_one_ne_zero (X k)
          have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), P_eps 0 0 ε * P_eps 1 1 ε ≤ P_eps 0 1 ε * P_eps 1 0 ε := by
            filter_upwards [hev_all] with ε hε
            exact realStable_polyaSchur_rr2 hn_ge3 (det3Tensor (fun k => X k + ε • 1))
              (realStable_det3Tensor _ ⟨u, hε u⟩) (det3Tensor_coeff_pos _ hε) α β hα hβ u v huv 0 1 0 1 (by omega) (by omega)
          simpa [P_eps, P0] using le_of_tendsto_of_tendsto hL hR hev
        -- Compare `(1 / 3) * M(i, j)` with `P0 i j`!
        have hcoeff_prod (x : Counts n) (hx : x ∈ validCounts 3 n) :
            tensorCountLaw (tiltVars (fun r => factorMult 3 (α r) (β r)) (det3Tensor X)) x =
            (∏ r : Fin n, factorMult 3 (α r) (β r) (x r)) * tensorCountLaw (det3Tensor X) x := by
          unfold tensorCountLaw tiltVars; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by by_cases hocc : occupancy t = x <;> simp [hocc]
        have hprod_eval (x : Counts n) (hx : x ∈ validCounts 3 n) :
            (∏ r : Fin n, factorMult 3 (α r) (β r) (x r)) =
            if x r₀ = 1 ∧ (∀ k, k ≠ u → k ≠ v → k ≠ r₀ → k ∉ S → x k = 0) then (1 / 3 : ℝ) else 0 := by
          have hxle (r : Fin n) : x r ≤ 3 := by
            have htot := mem_validCounts.mp hx
            have hle := Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r); omega
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀), hmult r₀ (x r₀) (hxle r₀), if_pos rfl]
          have h3 : (1 : ℝ) / (Nat.choose 3 1 : ℝ) = 1 / 3 := by norm_num
          rw [h3]
          by_cases h1 : x r₀ = 1
          · rw [if_pos h1]
            by_cases h2 : ∀ k, k ≠ u → k ≠ v → k ≠ r₀ → k ∉ S → x k = 0
            · rw [if_pos ⟨h1, h2⟩]
              have hrest : (∏ r ∈ Finset.univ.erase r₀, factorMult 3 (α r) (β r) (x r)) = 1 :=
                Finset.prod_eq_one fun r hr => by
                  have hne : r ≠ r₀ := Finset.ne_of_mem_erase hr
                  rw [hmult r (x r) (hxle r), if_neg hne]
                  by_cases hmem : r = u ∨ r = v ∨ r ∈ S
                  · exact if_pos hmem
                  · rw [if_neg hmem]; push Not at hmem; rw [if_pos (h2 r hmem.1 hmem.2.1 hne hmem.2.2)]
              rw [hrest, mul_one]
            · rw [if_neg (fun h => h2 h.2)]; push Not at h2
              obtain ⟨k, hku, hkv, hkr, hkS, hkpos⟩ := h2
              have hrest : (∏ r ∈ Finset.univ.erase r₀, factorMult 3 (α r) (β r) (x r)) = 0 :=
                Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkr, Finset.mem_univ k⟩) (by
                  rw [hmult k (x k) (hxle k), if_neg hkr, if_neg (by tauto), if_neg hkpos])
              rw [hrest, mul_zero]
          · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1)]
        have hM_le (i j : ℕ) :
            (1 / 3 : ℝ) * (∑ x ∈ validCounts 3 n, if x u = i ∧ x v = j ∧ bgOk x then tensorCountLaw (det3Tensor X) x else 0) ≤ P0 i j := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x hx => ?_
          rw [hcoeff_prod x hx, hprod_eval x hx]
          by_cases hxy : x u = i ∧ x v = j
          · rw [if_pos hxy]
            by_cases hbg : bgOk x
            · have hcond : x r₀ = 1 ∧ (∀ k, k ≠ u → k ≠ v → k ≠ r₀ → k ∉ S → x k = 0) := by
                refine ⟨by have := hbg r₀ hr₀_props.1 hr₀_props.2.1; omega, fun k hku hkv hkr hkS => ?_⟩
                have hbk0 : b k = 0 := by
                  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hku, hkv, hkr, not_le] at hkS; omega
                have := hbg k hku hkv; omega
              rw [if_pos ⟨hxy.1, hxy.2, hbg⟩, if_pos hcond]
            · rw [if_neg (fun h => hbg h.2.2), mul_zero]
              exact mul_nonneg (by split_ifs <;> norm_num) (Finset.sum_nonneg fun t _ => by split_ifs; exact det3Tensor_coeff_nonneg X t; exact le_rfl)
          · rw [if_neg hxy, if_neg (fun h => hxy ⟨h.1, h.2.1⟩), mul_zero]
        have hM_eq (i j : ℕ) (hpos : 1 ≤ i + j) :
            (1 / 3 : ℝ) * (∑ x ∈ validCounts 3 n, if x u = i ∧ x v = j ∧ bgOk x then tensorCountLaw (det3Tensor X) x else 0) = P0 i j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [hcoeff_prod x hx, hprod_eval x hx]
          by_cases hxy : x u = i ∧ x v = j
          · rw [if_pos hxy]
            have hiff : bgOk x ↔ x r₀ = 1 ∧ (∀ k, k ≠ u → k ≠ v → k ≠ r₀ → k ∉ S → x k = 0) := by
              constructor
              · intro h
                refine ⟨by have := h r₀ hr₀_props.1 hr₀_props.2.1; omega, fun k hku hkv hkr hkS => ?_⟩
                have hbk0 : b k = 0 := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hku, hkv, hkr, not_le] at hkS; omega
                have := h k hku hkv; omega
              · rintro ⟨hr1, hout⟩ k hku hkv
                by_cases hkr : k = r₀
                · subst hkr; omega
                · refine ⟨by rw [ha_other k hku hkv hkr]; exact Nat.zero_le _, ?_⟩
                  by_cases hkS : k ∈ S
                  · have hbk1 : 1 ≤ b k := (Finset.mem_filter.mp hkS).2.2.2.2
                    have htot := mem_validCounts.mp hx
                    have hle : x u + x v + x r₀ + x k ≤ ∑ m : Fin n, x m := by
                      have h1 := Finset.sum_le_sum_of_subset (Finset.subset_univ ({u, v, r₀, k} : Finset (Fin n))) (f := x)
                      rw [Finset.sum_insert (by simp [huv, hur, hku.symm]),
                          Finset.sum_insert (by simp [hvr, hkv.symm]),
                          Finset.sum_insert (by simp [Ne.symm hkr]), Finset.sum_singleton] at h1
                      omega
                    omega
                  · rw [hout k hku hkv hkr hkS]; exact Nat.zero_le _
            by_cases hbg : bgOk x
            · rw [if_pos ⟨hxy.1, hxy.2, hbg⟩, if_pos (hiff.mp hbg)]
            · rw [if_neg (fun h => hbg h.2.2), if_neg (fun h => hbg (hiff.mpr h)), mul_zero, zero_mul]
          · rw [if_neg hxy, if_neg (fun h => hxy ⟨h.1, h.2.1⟩), mul_zero]
        have h10 := hM_eq 1 0 (by omega); have h01 := hM_eq 0 1 (by omega); have h11 := hM_eq 1 1 (by omega)
        have h00 := hM_le 0 0
        have hP11_nn : 0 ≤ P0 1 1 := by rw [← h11]; exact mul_nonneg (by norm_num) (hMnn 1 1)
        have hprod_le : ((1 / 3 : ℝ) * _) * P0 1 1 ≤ P0 0 1 * P0 1 0 :=
          le_trans (mul_le_mul_of_nonneg_right h00 hP11_nn) hP0_rr2
        rw [← h11, ← h01, ← h10] at hprod_le
        linarith
      · -- Subcase 4b: `a r₀ = 1, 2 ≤ b r₀`!
        -- Compare against `det3_lower_cutoff_rr2 X u v r₀ huv hur hvr S huS hvS hrS`!
        -- For `(i, j) ∈ {(1, 0), (0, 1), (1, 1)}`, `bgOk x ↔ allowed x` (since `x r₀ ≤ 2 ≤ b r₀` and `x k ≤ 1 ≤ b k` for `k ∈ S`!),
        -- and for `(0, 0)`, `bgOk x → allowed x`, so `M(0, 0) ≤ M_allowed(0, 0)`!
        have hlc := det3_lower_cutoff_rr2 X u v r₀ huv hur hvr S huS hvS hrS
        dsimp only at hlc
        let allowed (x : Counts n) : Prop :=
          1 ≤ x r₀ ∧ ∀ k, k ≠ u → k ≠ v → k ≠ r₀ → k ∉ S → x k = 0
        have hbr₀2 : 2 ≤ b r₀ := by
          have := (hbg_ok r₀ hr₀_props.1 hr₀_props.2.1).1; omega
        have hM_le00 :
            (∑ x ∈ validCounts 3 n, if x u = 0 ∧ x v = 0 ∧ bgOk x then tensorCountLaw (det3Tensor X) x else 0) ≤
            ∑ x ∈ validCounts 3 n, if x u = 0 ∧ x v = 0 ∧ allowed x then tensorCountLaw (det3Tensor X) x else 0 := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hbg : x u = 0 ∧ x v = 0 ∧ bgOk x
          · have hall : x u = 0 ∧ x v = 0 ∧ allowed x := by
              refine ⟨hbg.1, hbg.2.1, ?_, fun k hku hkv hkr hkS => ?_⟩
              · have := hbg.2.2 r₀ hr₀_props.1 hr₀_props.2.1; omega
              · have hbk0 : b k = 0 := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hku, hkv, hkr, not_le] at hkS; omega
                have := hbg.2.2 k hku hkv; omega
            rw [if_pos hbg, if_pos hall]
          · rw [if_neg hbg]
            split_ifs
            · exact Finset.sum_nonneg fun t _ => by split_ifs; exact det3Tensor_coeff_nonneg X t; exact le_rfl
            · exact le_rfl
        have hM_eq (i j : ℕ) (hpos : 1 ≤ i + j) :
            (∑ x ∈ validCounts 3 n, if x u = i ∧ x v = j ∧ bgOk x then tensorCountLaw (det3Tensor X) x else 0) =
            ∑ x ∈ validCounts 3 n, if x u = i ∧ x v = j ∧ allowed x then tensorCountLaw (det3Tensor X) x else 0 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          by_cases hxy : x u = i ∧ x v = j
          · have hiff : bgOk x ↔ allowed x := by
              constructor
              · intro h
                refine ⟨by have := h r₀ hr₀_props.1 hr₀_props.2.1; omega, fun k hku hkv hkr hkS => ?_⟩
                have hbk0 : b k = 0 := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hku, hkv, hkr, not_le] at hkS; omega
                have := h k hku hkv; omega
              · rintro ⟨hr1, hout⟩ k hku hkv
                have htot := mem_validCounts.mp hx
                by_cases hkr : k = r₀
                · subst hkr
                  have hle : x u + x v + x k ≤ ∑ m : Fin n, x m := by
                    have h1 := Finset.sum_le_sum_of_subset (Finset.subset_univ ({u, v, k} : Finset (Fin n))) (f := x)
                    rw [Finset.sum_insert (by simp [huv, hku.symm]), Finset.sum_insert (by simp [hkv.symm]), Finset.sum_singleton] at h1
                    omega
                  omega
                · refine ⟨by rw [ha_other k hku hkv hkr]; exact Nat.zero_le _, ?_⟩
                  by_cases hkS : k ∈ S
                  · have hbk1 : 1 ≤ b k := (Finset.mem_filter.mp hkS).2.2.2.2
                    have hle : x u + x v + x r₀ + x k ≤ ∑ m : Fin n, x m := by
                      have h1 := Finset.sum_le_sum_of_subset (Finset.subset_univ ({u, v, r₀, k} : Finset (Fin n))) (f := x)
                      rw [Finset.sum_insert (by simp [huv, hur, hku.symm]),
                          Finset.sum_insert (by simp [hvr, hkv.symm]),
                          Finset.sum_insert (by simp [Ne.symm hkr]), Finset.sum_singleton] at h1
                      omega
                    omega
                  · rw [hout k hku hkv hkr hkS]; exact Nat.zero_le _
            by_cases hbg : bgOk x
            · rw [if_pos ⟨hxy.1, hxy.2, hbg⟩, if_pos ⟨hxy.1, hxy.2, hiff.mp hbg⟩]
            · rw [if_neg (fun h => hbg h.2.2), if_neg (fun h => hbg (hiff.mpr h.2.2))]
          · rw [if_neg (fun h => hxy ⟨h.1, h.2.1⟩), if_neg (fun h => hxy ⟨h.1, h.2.1⟩)]
        rw [hM_eq 1 1 (by omega), hM_eq 0 1 (by omega), hM_eq 1 0 (by omega)]
        have h11_nn : 0 ≤ ∑ x ∈ validCounts 3 n, if x u = 1 ∧ x v = 1 ∧ allowed x then tensorCountLaw (det3Tensor X) x else 0 := by
          rw [← hM_eq 1 1 (by omega)]; exact hMnn 1 1
        have hlc' := le_trans (mul_le_mul_of_nonneg_right hM_le00 h11_nn) hlc
        linarith
    · -- Otherwise `i₂ + j₂ ≥ 3`, so with `x r₀ ≥ 1` we have `M(i₂, j₂) = 0`!
      have hge3 : 3 ≤ i₂ + j₂ := by omega
      have hzero : (∑ x ∈ validCounts 3 n, if x u = i₂ ∧ x v = j₂ ∧ bgOk x then tensorCountLaw (det3Tensor X) x else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => if_neg ?_
        rintro ⟨hxu, hxv, hbg⟩
        have htot := mem_validCounts.mp hx
        have hxr := hbg r₀ hr₀_props.1 hr₀_props.2.1
        have hle : x u + x v + x r₀ ≤ ∑ m : Fin n, x m := by
          have h1 := Finset.sum_le_sum_of_subset (Finset.subset_univ ({u, v, r₀} : Finset (Fin n))) (f := x)
          rw [Finset.sum_insert (by simp [huv, hur]), Finset.sum_insert (by simp [hvr]), Finset.sum_singleton] at h1
          omega
        omega
      rw [hzero, mul_zero]; exact mul_nonneg (hMnn i₁ j₂) (hMnn i₂ j₁)

/-- **MAIN THEOREM — Full All-`n` (`n ≥ 2`) Degree-3 Interval-Report Conditional Negative Association
for All `3 × 3` PSD Determinantal Polynomials**:
For ANY `n`, ANY `X : Fin n → Matrix (Fin 3) (Fin 3) ℝ` (encoding arbitrary `3 × 3` PSD matrices
`A_j = (X j)ᵀ * (X j)`), ANY interval reports `B_j ∈ [a j, b j]` on ALL `n` blocks simultaneously,
ANY disjoint block subsets `I, J : Finset (Fin n)`, and ANY increasing local tests `f` on `I` and
`g` on `J`:
`negCovCounts 3 (det3IntervalLaw X a b) f g`! -/
theorem det3_interval_cna {n : ℕ} (X : Fin n → Matrix (Fin 3) (Fin 3) ℝ)
    (a b : Fin n → ℕ) (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts 3 (det3IntervalLaw X a b) f g := by
  let C : (Counts n → ℝ) → Prop := fun ν =>
    ∃ (α : ℝ) (a' b' : Fin n → ℕ), 0 ≤ α ∧ ν = fun x => α * det3IntervalLaw X a' b' x
  apply count_law_NA_of_rr2 C _ _ _ (det3IntervalLaw X a b)
    ⟨1, a, b, zero_le_one, funext fun x => (one_mul _).symm⟩ I J hIJ f g hf hg
  · rintro _ ⟨α, a', b', hα, rfl⟩ x _
    exact mul_nonneg hα (det3IntervalLaw_nonneg X a' b' x)
  · -- Closure under threshold pinning `decide (t.val < x j₀) = bit` (intersection of two intervals is an interval!)
    rintro _ ⟨α, a', b', hα, rfl⟩ j₀ t bit
    cases bit
    · -- `¬ (t.val < x j₀)` iff `x j₀ ≤ t.val`: update `b' j₀ := min (b' j₀) t.val`!
      let b'' : Fin n → ℕ := Function.update b' j₀ (min (b' j₀) t.val)
      refine ⟨α, a', b'', hα, funext fun x => ?_⟩
      dsimp only
      by_cases hle : x j₀ ≤ t.val
      · have hcond : decide (t.val < x j₀) = false := by simp; omega
        rw [if_pos hcond]; congr 1
        unfold det3IntervalLaw; congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : j = j₀
        · subst hj; simp only [b'', Function.update_self, le_min_iff, hle, and_true]
        · simp only [b'', Function.update_of_ne hj]
      · have hcond : ¬ (decide (t.val < x j₀) = false) := by simp; omega
        rw [if_neg hcond]
        have h0 : det3IntervalLaw X a' b'' x = 0 := by
          unfold det3IntervalLaw
          rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp only [b'', Function.update_self, le_min_iff]; rw [if_neg (by omega)]), zero_mul]
        rw [h0, mul_zero]
    · -- `t.val < x j₀` iff `t.val + 1 ≤ x j₀`: update `a' j₀ := max (a' j₀) (t.val + 1)`!
      let a'' : Fin n → ℕ := Function.update a' j₀ (max (a' j₀) (t.val + 1))
      refine ⟨α, a'', b', hα, funext fun x => ?_⟩
      dsimp only
      by_cases hgt : t.val < x j₀
      · have hcond : decide (t.val < x j₀) = true := by simp [hgt]
        rw [if_pos hcond]; congr 1
        unfold det3IntervalLaw; congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : j = j₀
        · subst hj
          have h1 : t.val + 1 ≤ x j := by omega
          simp only [a'', Function.update_self, max_le_iff, h1, and_true]
        · simp only [a'', Function.update_of_ne hj]
      · have hcond : ¬ (decide (t.val < x j₀) = true) := by simp [hgt]
        rw [if_neg hcond]
        have h0 : det3IntervalLaw X a'' b' x = 0 := by
          unfold det3IntervalLaw
          rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp only [a'', Function.update_self, max_le_iff]; rw [if_neg (by omega)]), zero_mul]
        rw [h0, mul_zero]
  · -- Pairwise `RR₂` from `det3_interval_rr2`!
    rintro _ ⟨α, a', b', hα, rfl⟩ u v huv i₁ i₂ j₁ j₂ hi hj
    have hrr2 := det3_interval_rr2 X a' b' u v huv i₁ i₂ j₁ j₂ hi hj
    have hpull (i j : ℕ) :
        (∑ x ∈ validCounts 3 n, if x u = i ∧ x v = j then α * det3IntervalLaw X a' b' x else 0) =
        α * ∑ x ∈ validCounts 3 n, if x u = i ∧ x v = j then det3IntervalLaw X a' b' x else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    dsimp only
    rw [hpull i₁ j₁, hpull i₂ j₂, hpull i₁ j₂, hpull i₂ j₁]
    have hmul := mul_le_mul_of_nonneg_left hrr2 (mul_nonneg hα hα)
    linarith

end

end IntervalUrns.DetDeg3IntervalCNA
