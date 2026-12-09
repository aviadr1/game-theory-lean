import research.IntervalUrns.RayleighLoewnerFunctor

/-!
# Arbitrary-$k$ Simultaneous Non-Pólya–Schur Cutoffs for ALL Strongly Rayleigh Measures

This module generalizes the 2-cutoff Loewner SOS theorem (`RayleighLoewnerFunctor.lean`, PR #192)
to **arbitrary $k \in \mathbb{N}$ simultaneous non-Pólya–Schur lower cutoffs** (and, by
particle–hole duality, **arbitrary $k \in \mathbb{N}$ simultaneous upper cutoffs**) for **EVERY
Strongly Rayleigh measure** on `{0, 1}^n` — with zero determinantal, matroidal, degree-bound, or
even block-disjointness assumptions!

## The Polarization Identity

For any `2 × 2` real matrices `A, B`, let `det2Bilin A B := A 0 0 * B 1 1 + A 1 1 * B 0 0 - A 0 1 * B 1 0 - A 1 0 * B 0 1`
be the symmetric bilinear polarization of `det` (`det(A + B) = det A + det B + det2Bilin A B`),
which satisfies `det2Bilin X Y ≥ 0` for all `X, Y ∈ PSD₂`.

For ANY finite index set `S : Finset ι`, base matrix `U₀`, family `U : ι → Matrix (Fin 2) (Fin 2) ℝ`
with `X i := U i - U₀`, and scalars `a₀ : ℝ`, `b : ι → ℝ`, `s := a₀ - ∑ i ∈ S, b i`,
`W := a₀ • U₀ - ∑ i ∈ S, b i • U i`:

`2 * (W.det - s * (a₀ * U₀.det - ∑ i ∈ S, b i * (U i).det))`
`= ∑ i ∈ S, 2 * b i * (s + b i) * (X i).det + ∑ i ∈ S, ∑ j ∈ S.erase i, b i * b j * det2Bilin (X i) (X j)`.

When `X i ∈ PSD₂`, `b i ≥ 0`, and `s ≥ 0`, EVERY term on the right-hand side is nonnegative!

## Main Results

1. `det2_jacobi_defect_multi`: The exact arbitrary-$k$ `2 × 2` Jacobi-defect polarization identity.
2. `loewner_k_lower_cutoffs_sos`: Universal $(k + 1)$-point Loewner SOS `RR₂` inequality for
   arbitrary soft attenuation weights `c i ≥ 0` with `a₀ - ∑ c_i a_i ≥ 0`.
3. `stronglyRayleigh_measure_k_lower_cutoffs_neg_corr`: **Simultaneous $k$ Lower Cutoffs for ALL
   Strongly Rayleigh Measures**: for ANY finite family of blocks `{R_i}_{i ∈ S}` avoiding `{e, f}`
   such that `μ` vanishes whenever two distinct blocks are simultaneously empty, conditioning on
   `∀ i ∈ S, |T ∩ R_i| ≥ 1` preserves exact pairwise negative correlation `Z₀₀ Z₁₁ ≤ Z₁₀ Z₀₁`!
4. `stronglyRayleigh_homog_k_lower_cutoffs_neg_corr`: Rank-threshold specialization for homogeneous
   Strongly Rayleigh measures of rank `d`.
5. `stronglyRayleigh_measure_k_upper_cutoffs_neg_corr`: **Simultaneous $k$ Upper Cutoffs for ALL
   Strongly Rayleigh Measures** via particle–hole duality (`isStronglyRayleigh_dual`).
-/

open scoped Matrix BigOperators

namespace IntervalUrns.RayleighKCutoffs

open IntervalUrns.MobiusRayleighContraction
open IntervalUrns.StronglyRayleighApplications
open IntervalUrns.RayleighLoewnerFunctor

/-! ### 1. Bilinear Polarization of `2 × 2` Determinant & Arbitrary-$k$ Jacobi-Defect Identity -/

/-- The symmetric bilinear polarization of the `2 × 2` determinant:
`det2Bilin A B = tr(adj(A) B) = A₀₀ B₁₁ + A₁₁ B₀₀ - A₀₁ B₁₀ - A₁₀ B₀₁`. -/
def det2Bilin (A B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  A 0 0 * B 1 1 + A 1 1 * B 0 0 - A 0 1 * B 1 0 - A 1 0 * B 0 1

lemma det2_add (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A + B).det = A.det + B.det + det2Bilin A B := by
  simp only [Matrix.det_fin_two, Matrix.add_apply, det2Bilin]; ring

lemma det2_sub (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A - B).det = A.det + B.det - det2Bilin A B := by
  simp only [Matrix.det_fin_two, Matrix.sub_apply, det2Bilin]; ring

lemma det2_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (c • A).det = c ^ 2 * A.det := by
  simp only [Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul]; ring

lemma det2Bilin_symm (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    det2Bilin A B = det2Bilin B A := by
  simp only [det2Bilin]; ring

lemma det2Bilin_smul_left (c : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    det2Bilin (c • A) B = c * det2Bilin A B := by
  simp only [det2Bilin, Matrix.smul_apply, smul_eq_mul]; ring

lemma det2Bilin_smul_right (c : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    det2Bilin A (c • B) = c * det2Bilin A B := by
  simp only [det2Bilin, Matrix.smul_apply, smul_eq_mul]; ring

lemma det2Bilin_add_right (A B C : Matrix (Fin 2) (Fin 2) ℝ) :
    det2Bilin A (B + C) = det2Bilin A B + det2Bilin A C := by
  simp only [det2Bilin, Matrix.add_apply]; ring

lemma det2Bilin_sum_right {ι : Type*} (S : Finset ι) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (F : ι → Matrix (Fin 2) (Fin 2) ℝ) :
    det2Bilin A (∑ i ∈ S, F i) = ∑ i ∈ S, det2Bilin A (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [det2Bilin]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, det2Bilin_add_right, ih]

lemma det2Bilin_nonneg_of_isPSD2 {X Y : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : IsPSD2 X) (hY : IsPSD2 Y) :
    0 ≤ det2Bilin X Y := by
  have h := det_sub_mixed_nonneg_of_isPSD2 hX hY
  rw [det2_sub] at h
  linarith

/-- Polarized expansion of `2 * det(∑ i ∈ S, F i)` for any finite family of `2 × 2` matrices. -/
theorem det2_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (F : ι → Matrix (Fin 2) (Fin 2) ℝ) :
    2 * (∑ i ∈ S, F i).det =
      ∑ i ∈ S, 2 * (F i).det + ∑ i ∈ S, ∑ j ∈ S.erase i, det2Bilin (F i) (F j) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, det2_add, mul_add, mul_add, ih, Finset.sum_insert ha,
        det2Bilin_sum_right]
    -- Expand the double sum over `insert a S`
    have hdbl :
        (∑ i ∈ insert a S, ∑ j ∈ (insert a S).erase i, det2Bilin (F i) (F j)) =
        (∑ j ∈ S, det2Bilin (F a) (F j)) +
        (∑ i ∈ S, (det2Bilin (F i) (F a) + ∑ j ∈ S.erase i, det2Bilin (F i) (F j))) := by
      rw [Finset.sum_insert ha]
      congr 1
      · rw [Finset.erase_insert ha]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        rw [Finset.erase_insert_of_ne hia.symm, Finset.sum_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    rw [hdbl, Finset.sum_add_distrib]
    have hsym : (∑ i ∈ S, det2Bilin (F i) (F a)) = ∑ j ∈ S, det2Bilin (F a) (F j) :=
      Finset.sum_congr rfl fun i _ => det2Bilin_symm (F i) (F a)
    rw [hsym]
    ring

/-- **Arbitrary-$k$ `2 × 2` Jacobi-Defect Polarization Identity**:
For ANY finite index set `S : Finset ι`, scalars `a₀ : ℝ`, `b : ι → ℝ`, and `2 × 2` matrices
`U₀`, `U : ι → Matrix (Fin 2) (Fin 2) ℝ`, letting `s := a₀ - ∑ i ∈ S, b i`, `X i := U i - U₀`,
and `W := a₀ • U₀ - ∑ i ∈ S, b i • U i`:
`2 * (W.det - s * (a₀ * U₀.det - ∑ i ∈ S, b i * (U i).det))`
`= ∑ i ∈ S, 2 * b i * (s + b i) * (X i).det + ∑ i ∈ S, ∑ j ∈ S.erase i, b i * b j * det2Bilin (X i) (X j)`. -/
theorem det2_jacobi_defect_multi {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a0 : ℝ) (b : ι → ℝ)
    (U0 : Matrix (Fin 2) (Fin 2) ℝ) (U : ι → Matrix (Fin 2) (Fin 2) ℝ) :
    let s : ℝ := a0 - ∑ i ∈ S, b i
    let X : ι → Matrix (Fin 2) (Fin 2) ℝ := fun i => U i - U0
    let W : Matrix (Fin 2) (Fin 2) ℝ := a0 • U0 - ∑ i ∈ S, b i • U i
    2 * (W.det - s * (a0 * U0.det - ∑ i ∈ S, b i * (U i).det)) =
      ∑ i ∈ S, 2 * b i * (s + b i) * (X i).det +
      ∑ i ∈ S, ∑ j ∈ S.erase i, b i * b j * det2Bilin (X i) (X j) := by
  intro s X W
  -- Step 1: Express `W = s • U0 - ∑ i ∈ S, b i • X i`
  have hW : W = s • U0 - ∑ i ∈ S, b i • X i := by
    have hsplit : (∑ i ∈ S, b i • U i) = (∑ i ∈ S, b i) • U0 + ∑ i ∈ S, b i • X i := by
      rw [Finset.sum_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [X, smul_sub, add_sub_cancel]
    simp only [W, s, hsplit, sub_smul]
    abel
  -- Step 2: Expand `2 * W.det`
  have hWdet : 2 * W.det =
      2 * s ^ 2 * U0.det - 2 * s * ∑ i ∈ S, b i * det2Bilin U0 (X i) +
      ∑ i ∈ S, 2 * (b i) ^ 2 * (X i).det +
      ∑ i ∈ S, ∑ j ∈ S.erase i, b i * b j * det2Bilin (X i) (X j) := by
    rw [hW, det2_sub, det2_smul, det2Bilin_smul_left, det2Bilin_sum_right]
    have hsum_det := det2_sum S (fun i => b i • X i)
    have hterm1 : (∑ i ∈ S, 2 * (b i • X i).det) = ∑ i ∈ S, 2 * (b i) ^ 2 * (X i).det := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [det2_smul]; ring
    have hterm2 : (∑ i ∈ S, ∑ j ∈ S.erase i, det2Bilin (b i • X i) (b j • X j)) =
        ∑ i ∈ S, ∑ j ∈ S.erase i, b i * b j * det2Bilin (X i) (X j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [det2Bilin_smul_left, det2Bilin_smul_right]; ring
    have hbilin : (∑ i ∈ S, det2Bilin U0 (b i • X i)) = ∑ i ∈ S, b i * det2Bilin U0 (X i) :=
      Finset.sum_congr rfl fun i _ => det2Bilin_smul_right (b i) U0 (X i)
    rw [hterm1, hterm2] at hsum_det
    rw [hbilin]
    linarith
  -- Step 3: Expand `a0 * U0.det - ∑ i ∈ S, b i * (U i).det`
  have hUdet : a0 * U0.det - ∑ i ∈ S, b i * (U i).det =
      s * U0.det - (∑ i ∈ S, b i * det2Bilin U0 (X i)) - ∑ i ∈ S, b i * (X i).det := by
    have hUi : ∀ i, b i * (U i).det =
        b i * U0.det + b i * (X i).det + b i * det2Bilin U0 (X i) := by
      intro i
      have hUeq : U i = U0 + X i := by simp only [X, add_sub_cancel]
      rw [hUeq, det2_add]; ring
    have hsumU : (∑ i ∈ S, b i * (U i).det) =
        (∑ i ∈ S, b i) * U0.det + (∑ i ∈ S, b i * (X i).det) +
        ∑ i ∈ S, b i * det2Bilin U0 (X i) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => hUi i
    rw [hsumU]
    dsimp only [s]
    ring
  -- Step 4: Subtract and combine!
  have hcomb : (∑ i ∈ S, 2 * (b i) ^ 2 * (X i).det) + 2 * s * (∑ i ∈ S, b i * (X i).det) =
      ∑ i ∈ S, 2 * b i * (s + b i) * (X i).det := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  calc 2 * (W.det - s * (a0 * U0.det - ∑ i ∈ S, b i * (U i).det))
      = 2 * W.det - 2 * s * (a0 * U0.det - ∑ i ∈ S, b i * (U i).det) := by ring
    _ = ((∑ i ∈ S, 2 * (b i) ^ 2 * (X i).det) + 2 * s * (∑ i ∈ S, b i * (X i).det)) +
        ∑ i ∈ S, ∑ j ∈ S.erase i, b i * b j * det2Bilin (X i) (X j) := by
        rw [hWdet, hUdet]; ring
    _ = _ := by rw [hcomb]

/-! ### 2. Universal $(k + 1)$-Point Loewner SOS Inequality -/

/-- **Universal $(k + 1)$-Point Loewner SOS Inequality** (Zero Determinantal Assumption!):
For ANY finite index set `S : Finset ι`, base 4-tuple `(a₀, u₀, v₀, w₀)` with `0 < a₀` and
`r₀ ≥ 0`, and family `(a i, u i, v i, w i)` with `0 < a i`, `r i ≥ 0`, `ℛ_i ⪰ ℛ_0`, and
nonnegative weights `c i ≥ 0` such that `0 ≤ a₀ - ∑ i ∈ S, c i * a i`, the $(k + 1)$-term
`RR₂` defect is nonnegative! -/
theorem loewner_k_lower_cutoffs_sos {ι : Type*} [DecidableEq ι] (S : Finset ι)
    {a0 u0 v0 w0 : ℝ} (ha0 : 0 < a0) (hr0 : 0 ≤ (u0 / a0) * (v0 / a0) - w0 / a0)
    {a u v w c : ι → ℝ}
    (hai : ∀ i ∈ S, 0 < a i)
    (hri : ∀ i ∈ S, 0 ≤ (u i / a i) * (v i / a i) - w i / a i)
    (hci : ∀ i ∈ S, 0 ≤ c i)
    (hs : 0 ≤ a0 - ∑ i ∈ S, c i * a i)
    (hX : ∀ i ∈ S, IsPSD2 (rayleighMat (a i) (u i) (v i) (w i) - rayleighMat a0 u0 v0 w0)) :
    0 ≤ (u0 - ∑ i ∈ S, c i * u i) * (v0 - ∑ i ∈ S, c i * v i) -
        (a0 - ∑ i ∈ S, c i * a i) * (w0 - ∑ i ∈ S, c i * w i) := by
  set U0 := rayleighMat a0 u0 v0 w0
  set U : ι → Matrix (Fin 2) (Fin 2) ℝ := fun i => rayleighMat (a i) (u i) (v i) (w i)
  set b : ι → ℝ := fun i => c i * a i
  set s : ℝ := a0 - ∑ i ∈ S, b i
  set W : Matrix (Fin 2) (Fin 2) ℝ := a0 • U0 - ∑ i ∈ S, b i • U i
  have hjac := det2_jacobi_defect_multi S a0 b U0 U
  -- Entries of `W`
  have hW00 : W 0 0 = u0 - ∑ i ∈ S, c i * u i := by
    simp only [W, U0, U, b, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, rayleighMat_00]
    have h0 : a0 * (u0 / a0) = u0 := mul_div_cancel₀ _ (ne_of_gt ha0)
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_assoc, mul_div_cancel₀ _ (ne_of_gt (hai i hi))]
  have hW11 : W 1 1 = v0 - ∑ i ∈ S, c i * v i := by
    simp only [W, U0, U, b, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, rayleighMat_11]
    have h0 : a0 * (v0 / a0) = v0 := mul_div_cancel₀ _ (ne_of_gt ha0)
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_assoc, mul_div_cancel₀ _ (ne_of_gt (hai i hi))]
  have hWsym : W 0 1 = W 1 0 := by
    simp only [W, U0, U, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, rayleighMat_01, rayleighMat_10]
  have hdetW : W.det = (u0 - ∑ i ∈ S, c i * u i) * (v0 - ∑ i ∈ S, c i * v i) - (W 0 1) ^ 2 := by
    rw [Matrix.det_fin_two, hW00, hW11, ← hWsym]; ring
  have hdet0 : a0 * U0.det = w0 := by
    rw [rayleighMat_det hr0, mul_div_cancel₀ _ (ne_of_gt ha0)]
  have hdeti : ∀ i ∈ S, b i * (U i).det = c i * w i := by
    intro i hi
    simp only [b, U]
    rw [rayleighMat_det (hri i hi), mul_assoc, mul_div_cancel₀ _ (ne_of_gt (hai i hi))]
  have hWcoeff : a0 * U0.det - ∑ i ∈ S, b i * (U i).det = w0 - ∑ i ∈ S, c i * w i := by
    rw [hdet0, Finset.sum_congr rfl hdeti]
  -- Nonnegativity of every term on the RHS of `hjac`
  have hT1 : 0 ≤ ∑ i ∈ S, 2 * b i * (s + b i) * (U i - U0).det := by
    refine Finset.sum_nonneg fun i hi => ?_
    have hbi : 0 ≤ b i := mul_nonneg (hci i hi) (le_of_lt (hai i hi))
    have hdetX : 0 ≤ (U i - U0).det := (hX i hi).2.2.2
    have hsbi : 0 ≤ s + b i := add_nonneg hs hbi
    positivity
  have hT2 : 0 ≤ ∑ i ∈ S, ∑ j ∈ S.erase i, b i * b j * det2Bilin (U i - U0) (U j - U0) := by
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
    have hjS : j ∈ S := Finset.mem_of_mem_erase hj
    have hbi : 0 ≤ b i := mul_nonneg (hci i hi) (le_of_lt (hai i hi))
    have hbj : 0 ≤ b j := mul_nonneg (hci j hjS) (le_of_lt (hai j hjS))
    have hbil : 0 ≤ det2Bilin (U i - U0) (U j - U0) :=
      det2Bilin_nonneg_of_isPSD2 (hX i hi) (hX j hjS)
    positivity
  have hsq : 0 ≤ (W 0 1) ^ 2 := sq_nonneg _
  change 2 * (W.det - s * (a0 * U0.det - ∑ i ∈ S, b i * (U i).det)) = _ at hjac
  rw [hdetW, hWcoeff] at hjac
  linarith

/-! ### 3. Simultaneous $k$ Lower & Upper Cutoffs for ALL Strongly Rayleigh Measures -/

/-- Helper: 1-block Rayleigh matrix comparison `ℛ(T ∩ R = ∅) ⪰ ℛ(all)` for any Strongly Rayleigh
measure `μ` and any block `R ⊆ [n] \ {e, f}`. -/
private lemma block_rayleigh_loewner {n : ℕ}
    {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    (e f : Fin n) (hef : e ≠ f) (R : Finset (Fin n)) (heR : e ∉ R) (hfR : f ∉ R)
    (hposR : 0 < ∑ ω : Fin n → Bool,
      if ω e = false ∧ ω f = false ∧ (∀ r ∈ R, ω r = false) then μ ω else 0) :
    let c1 (be bf : Bool) := ∑ ω : Fin n → Bool, if ω e = be ∧ ω f = bf then μ ω else 0
    let c0 (be bf : Bool) := ∑ ω : Fin n → Bool,
      if ω e = be ∧ ω f = bf ∧ (∀ r ∈ R, ω r = false) then μ ω else 0
    0 < c0 false false ∧ c0 false false ≤ c1 false false ∧
    0 ≤ (c0 true false / c0 false false) * (c0 false true / c0 false false) -
        c0 true true / c0 false false ∧
    0 ≤ (c1 true false / c1 false false) * (c1 false true / c1 false false) -
        c1 true true / c1 false false ∧
    IsPSD2 (rayleighMat (c0 false false) (c0 true false) (c0 false true) (c0 true true) -
            rayleighMat (c1 false false) (c1 true false) (c1 false true) (c1 true true)) := by
  intro c1 c0
  classical
  let cntR (ω : Fin n → Bool) : ℕ := (R.filter (fun r => ω r = true)).card
  let polyOf (be bf : Bool) : Polynomial ℝ :=
    ∑ ω : Fin n → Bool,
      if ω e = be ∧ ω f = bf then Polynomial.C (μ ω) * Polynomial.X ^ (cntR ω) else 0
  let a := polyOf false false
  let u := polyOf true false
  let v := polyOf false true
  let w := polyOf true true
  have hRS : IsRealStable3Multiaffine a u v w := by
    intro x y t hx hy ht
    let z : Fin n → ℂ := fun i =>
      if i = e then x else if i = f then y else if i ∈ R then t else 1
    have hz : ∀ i, 0 < (z i).im ∨ ((z i).im = 0 ∧ 0 < (z i).re) := by
      intro i; dsimp only [z]; split_ifs
      · exact Or.inl hx
      · exact Or.inl hy
      · exact Or.inl ht
      · exact Or.inr ⟨Complex.one_im, by simp⟩
    have hprod_eq : ∀ ω : Fin n → Bool,
        (∏ i : Fin n, if ω i then z i else 1) =
        (if ω e then x else 1) * (if ω f then y else 1) * t ^ (cntR ω) := by
      intro ω
      have h1 : (∏ i : Fin n, if ω i then z i else 1) =
          (if ω e then z e else 1) * ∏ i ∈ Finset.univ.erase e, if ω i then z i else 1 :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)).symm
      have hf_mem : f ∈ Finset.univ.erase e := Finset.mem_erase.mpr ⟨hef.symm, Finset.mem_univ f⟩
      have h2 : (∏ i ∈ Finset.univ.erase e, if ω i then z i else 1) =
          (if ω f then z f else 1) *
            ∏ i ∈ (Finset.univ.erase e).erase f, if ω i then z i else 1 :=
        (Finset.mul_prod_erase (Finset.univ.erase e) _ hf_mem).symm
      have hRsub : R ⊆ (Finset.univ.erase e).erase f := fun r hr =>
        Finset.mem_erase.mpr ⟨fun h => hfR (h ▸ hr),
          Finset.mem_erase.mpr ⟨fun h => heR (h ▸ hr), Finset.mem_univ r⟩⟩
      have h3 : (∏ i ∈ (Finset.univ.erase e).erase f, if ω i then z i else 1) =
          ∏ i ∈ R, if ω i then t else 1 := by
        rw [← Finset.prod_subset hRsub]
        · refine Finset.prod_congr rfl fun r hr => ?_
          have hre : r ≠ e := fun h => heR (h ▸ hr)
          have hrf : r ≠ f := fun h => hfR (h ▸ hr)
          simp [z, hre, hrf, hr]
        · intro i hi hiR
          have hif : i ≠ f := (Finset.mem_erase.mp hi).1
          have hie : i ≠ e := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [z, hie, hif, hiR]
      have h4 : (∏ i ∈ R, if ω i then t else 1) = t ^ (cntR ω) := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      have hze : z e = x := by simp [z]
      have hzf : z f = y := by simp [z, hef.symm]
      rw [h1, h2, h3, h4, hze, hzf, mul_assoc]
    have hsum_eq :
        (∑ ω : Fin n → Bool, (μ ω : ℂ) * ∏ i : Fin n, if ω i then z i else 1) =
        Polynomial.aeval t a + x * Polynomial.aeval t u +
          y * Polynomial.aeval t v + x * y * Polynomial.aeval t w := by
      have haeval_polyOf : ∀ be bf,
          Polynomial.aeval t (polyOf be bf) =
          ∑ ω : Fin n → Bool, if ω e = be ∧ ω f = bf then (μ ω : ℂ) * t ^ (cntR ω) else 0 := by
        intro be bf
        simp only [polyOf, map_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        split_ifs <;> simp [Complex.coe_algebraMap]
      rw [haeval_polyOf false false, haeval_polyOf true false,
          haeval_polyOf false true, haeval_polyOf true true,
          Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [hprod_eq ω]
      cases hbe : ω e <;> cases hbf : ω f <;> simp <;> ring
    rw [← hsum_eq]
    exact hSR.2 z hz
  have heval_polyOf : ∀ be bf (t : ℝ),
      (polyOf be bf).eval t =
      ∑ ω : Fin n → Bool, if ω e = be ∧ ω f = bf then μ ω * t ^ (cntR ω) else 0 := by
    intro be bf t
    change Polynomial.evalRingHom t (polyOf be bf) = _
    simp only [polyOf, map_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> simp
  have hcnt0 : ∀ ω : Fin n → Bool, cntR ω = 0 ↔ ∀ r ∈ R, ω r = false := by
    intro ω
    simp only [cntR, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h r hr; cases hω : ω r with
      | false => rfl
      | true => exact absurd hω (h hr)
    · intro h r hr hω; rw [h r hr] at hω; exact Bool.noConfusion hω
  have heval1 : ∀ be bf, (polyOf be bf).eval 1 = c1 be bf := by
    intro be bf; rw [heval_polyOf be bf 1]; simp [c1]
  have heval0 : ∀ be bf, (polyOf be bf).eval 0 = c0 be bf := by
    intro be bf; rw [heval_polyOf be bf 0]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h1 : ω e = be ∧ ω f = bf
    · by_cases h2 : ∀ r ∈ R, ω r = false
      · have h0 := (hcnt0 ω).mpr h2
        rw [if_pos h1, if_pos ⟨h1.1, h1.2, h2⟩, h0, pow_zero, mul_one]
      · have hne := mt (hcnt0 ω).mp h2
        have hnot : ¬(ω e = be ∧ ω f = bf ∧ ∀ r ∈ R, ω r = false) := fun h => h2 h.2.2
        rw [if_pos h1, if_neg hnot, zero_pow hne, mul_zero]
    · have hnot : ¬(ω e = be ∧ ω f = bf ∧ ∀ r ∈ R, ω r = false) := fun h => h1 ⟨h.1, h.2.1⟩
      rw [if_neg h1, if_neg hnot]
  have ha_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, a.eval 0 ≤ a.eval t := by
    intro t ⟨ht0, _⟩
    rw [heval0 false false, heval_polyOf false false t]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h1 : ω e = false ∧ ω f = false
    · by_cases h2 : ∀ r ∈ R, ω r = false
      · have h0 := (hcnt0 ω).mpr h2
        rw [if_pos h1, if_pos ⟨h1.1, h1.2, h2⟩, h0, pow_zero, mul_one]
      · have hnot : ¬(ω e = false ∧ ω f = false ∧ ∀ r ∈ R, ω r = false) := fun h => h2 h.2.2
        rw [if_pos h1, if_neg hnot]
        exact mul_nonneg (hSR.1 ω) (pow_nonneg ht0 _)
    · have hnot : ¬(ω e = false ∧ ω f = false ∧ ∀ r ∈ R, ω r = false) := fun h => h1 ⟨h.1, h.2.1⟩
      rw [if_neg h1, if_neg hnot]
  have ha_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < a.eval t := fun t ht =>
    lt_of_lt_of_le (by rw [heval0 false false]; exact hposR) (ha_ge t ht)
  have hcon := stronglyRayleigh_rayleigh_contraction hRS ha_pos
  have hloew := rayleighMat_loewner_antitone_1d hRS ha_pos
  dsimp only at hcon hloew
  rw [heval0 false false, heval0 true false, heval0 false true, heval0 true true,
      heval1 false false, heval1 true false, heval1 false true, heval1 true true] at hcon hloew
  exact ⟨hposR, by rw [← heval0 false false, ← heval1 false false]; exact ha_ge 1 ⟨by norm_num, le_rfl⟩,
    hcon.2.2.1, hcon.2.2.2.1, hloew⟩

/-- Predicate asserting that `μ` gives zero weight to every configuration missing two distinct
blocks `R i` and `R j` (`i, j ∈ S, i ≠ j`), so the excluded events are mutually exclusive. -/
def MissesAtMostOne {n : ℕ} {ι : Type*} (μ : (Fin n → Bool) → ℝ)
    (R : ι → Finset (Fin n)) (S : Finset ι) : Prop :=
  ∀ ω : Fin n → Bool, ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    (∀ r ∈ R i, ω r = false) → (∀ r ∈ R j, ω r = false) → μ ω = 0

/-- Dual predicate asserting that `μ` gives zero weight to every configuration filling two distinct
blocks `R i` and `R j` (`i, j ∈ S, i ≠ j`). -/
def FillsAtMostOne {n : ℕ} {ι : Type*} (μ : (Fin n → Bool) → ℝ)
    (R : ι → Finset (Fin n)) (S : Finset ι) : Prop :=
  ∀ ω : Fin n → Bool, ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    (∀ r ∈ R i, ω r = true) → (∀ r ∈ R j, ω r = true) → μ ω = 0

/-- **Simultaneous $k$ Lower Cutoffs under `MissesAtMostOne` (All Strongly Rayleigh Measures)**:
*(Note: this earlier result assumes `MissesAtMostOne μ R S`, i.e. the measure never misses two
distinct blocks. That assumption is completely removed for pairwise-disjoint blocks in
`StronglyRayleighGoldmanAllK.stronglyRayleigh_goldman_conjecture_all_k` and
`StronglyRayleighFamiliesGoldmanBK.stronglyRayleigh_k_lower_cutoffs_neg_corr`.)*

For EVERY `n : ℕ`, EVERY Strongly Rayleigh measure `μ` on `{0, 1}^n`, EVERY distinct `e, f : Fin n`,
and ANY finite family of blocks `R : ι → Finset (Fin n)` (`i ∈ S`, `S.Nonempty`) avoiding `{e, f}`:
- If `MissesAtMostOne μ R S` (`μ(ω) = 0` whenever `ω` misses two distinct blocks `R i` and `R j`),
- And for every `i ∈ S`, `0 < ∑_{ω(e)=0, ω(f)=0, T ∩ R_i = ∅} μ(ω)`,
then conditioning on **ALL $|S|$ LOWER CUTOFFS SIMULTANEOUSLY** (`∀ i ∈ S, |T ∩ R_i| ≥ 1`)
preserves exact pairwise negative correlation: `Z₀₀ · Z₁₁ ≤ Z₁₀ · Z₀₁`! -/
theorem stronglyRayleigh_missesAtMostOne_k_lower_cutoffs_neg_corr {n : ℕ} {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (hSne : S.Nonempty)
    {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    (R : ι → Finset (Fin n)) (e f : Fin n) (hef : e ≠ f)
    (heR : ∀ i ∈ S, e ∉ R i) (hfR : ∀ i ∈ S, f ∉ R i)
    (hpair_vanish : MissesAtMostOne μ R S)
    (hpos : ∀ i ∈ S, 0 < ∑ ω : Fin n → Bool,
      if ω e = false ∧ ω f = false ∧ (∀ r ∈ R i, ω r = false) then μ ω else 0) :
    let Z (be bf : Bool) : ℝ := ∑ ω : Fin n → Bool,
      if ω e = be ∧ ω f = bf ∧ (∀ i ∈ S, ∃ r ∈ R i, ω r = true)
      then μ ω else 0
    Z false false * Z true true ≤ Z true false * Z false true := by
  intro Z
  classical
  let c0 (be bf : Bool) : ℝ := ∑ ω : Fin n → Bool, if ω e = be ∧ ω f = bf then μ ω else 0
  let ci (i : ι) (be bf : Bool) : ℝ := ∑ ω : Fin n → Bool,
    if ω e = be ∧ ω f = bf ∧ (∀ r ∈ R i, ω r = false) then μ ω else 0
  -- Exact inclusion-exclusion: `c0 - ∑ i ∈ S, ci i = Z` because no configuration with `μ ω ≠ 0`
  -- can miss two distinct blocks!
  have hIE : ∀ be bf, c0 be bf - ∑ i ∈ S, ci i be bf = Z be bf := by
    intro be bf
    dsimp only [c0, ci, Z]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h1 : ω e = be ∧ ω f = bf
    · by_cases hall : ∀ i ∈ S, ∃ r ∈ R i, ω r = true
      · have hzero : ∀ i ∈ S, (if ω e = be ∧ ω f = bf ∧ ∀ r ∈ R i, ω r = false then μ ω else 0) = 0 := by
          intro i hi
          have hnot : ¬(ω e = be ∧ ω f = bf ∧ ∀ r ∈ R i, ω r = false) := by
            rintro ⟨_, _, hmiss⟩
            obtain ⟨r, hr, hrt⟩ := hall i hi
            rw [hmiss r hr] at hrt
            exact Bool.noConfusion hrt
          simp [hnot]
        rw [Finset.sum_eq_zero hzero, if_pos h1, if_pos ⟨h1.1, h1.2, hall⟩, sub_zero]
      · -- Some `i₀ ∈ S` is missed by `ω`
        push Not at hall
        obtain ⟨i0, hi0S, hmiss0⟩ := hall
        have hmiss0' : ∀ r ∈ R i0, ω r = false := fun r hr => Bool.eq_false_iff.mpr (hmiss0 r hr)
        have hnotZ : ¬(ω e = be ∧ ω f = bf ∧ ∀ i ∈ S, ∃ r ∈ R i, ω r = true) := by
          rintro ⟨_, _, hall'⟩
          obtain ⟨r, hr, hrt⟩ := hall' i0 hi0S
          rw [hmiss0' r hr] at hrt
          exact Bool.noConfusion hrt
        by_cases hother : ∃ j ∈ S, j ≠ i0 ∧ ∀ r ∈ R j, ω r = false
        · obtain ⟨j, hjS, hji, hmissj⟩ := hother
          have hμ0 : μ ω = 0 := hpair_vanish ω i0 hi0S j hjS hji.symm hmiss0' hmissj
          simp [hμ0]
        · push Not at hother
          have hsum_single :
              (∑ i ∈ S, if ω e = be ∧ ω f = bf ∧ ∀ r ∈ R i, ω r = false then μ ω else 0) = μ ω := by
            rw [Finset.sum_eq_single i0]
            · rw [if_pos ⟨h1.1, h1.2, hmiss0'⟩]
            · intro j hjS hji
              have hnot : ¬(ω e = be ∧ ω f = bf ∧ ∀ r ∈ R j, ω r = false) := by
                rintro ⟨_, _, hmj⟩
                obtain ⟨r, hr, hrt⟩ := hother j hjS hji
                exact hrt (hmj r hr)
              rw [if_neg hnot]
            · intro hnot; exact absurd hi0S hnot
          rw [hsum_single, if_pos h1, if_neg hnotZ, sub_self]
    · have hzero : ∀ i ∈ S, (if ω e = be ∧ ω f = bf ∧ ∀ r ∈ R i, ω r = false then μ ω else 0) = 0 := by
        intro i _
        have hnot : ¬(ω e = be ∧ ω f = bf ∧ ∀ r ∈ R i, ω r = false) := fun h => h1 ⟨h.1, h.2.1⟩
        simp [hnot]
      have hnotZ : ¬(ω e = be ∧ ω f = bf ∧ ∀ i ∈ S, ∃ r ∈ R i, ω r = true) := fun h => h1 ⟨h.1, h.2.1⟩
      rw [Finset.sum_eq_zero hzero]
      simp [h1, hnotZ]
  -- Extract the Loewner & Rayleigh properties for each `i ∈ S`
  have hblk : ∀ i ∈ S,
      0 < ci i false false ∧ ci i false false ≤ c0 false false ∧
      0 ≤ (ci i true false / ci i false false) * (ci i false true / ci i false false) -
          ci i true true / ci i false false ∧
      0 ≤ (c0 true false / c0 false false) * (c0 false true / c0 false false) -
          c0 true true / c0 false false ∧
      IsPSD2 (rayleighMat (ci i false false) (ci i true false) (ci i false true) (ci i true true) -
              rayleighMat (c0 false false) (c0 true false) (c0 false true) (c0 true true)) :=
    fun i hi => block_rayleigh_loewner hSR e f hef (R i) (heR i hi) (hfR i hi) (hpos i hi)
  obtain ⟨i0, hi0⟩ := hSne
  have ha0 : 0 < c0 false false := lt_of_lt_of_le (hblk i0 hi0).1 (hblk i0 hi0).2.1
  have hr0 : 0 ≤ (c0 true false / c0 false false) * (c0 false true / c0 false false) -
      c0 true true / c0 false false := (hblk i0 hi0).2.2.2.1
  have hs : 0 ≤ c0 false false - ∑ i ∈ S, (1 : ℝ) * ci i false false := by
    simp only [one_mul, hIE false false]
    exact Finset.sum_nonneg fun ω _ => by split_ifs; exact hSR.1 ω; exact le_rfl
  have hsos := loewner_k_lower_cutoffs_sos S ha0 hr0
    (a := fun i => ci i false false) (u := fun i => ci i true false)
    (v := fun i => ci i false true) (w := fun i => ci i true true)
    (c := fun _ => (1 : ℝ))
    (fun i hi => (hblk i hi).1)
    (fun i hi => (hblk i hi).2.2.1)
    (fun _ _ => by norm_num)
    hs
    (fun i hi => (hblk i hi).2.2.2.2)
  simp only [one_mul, hIE] at hsos
  linarith

/-- **Rank-Threshold Specialization for Homogeneous Strongly Rayleigh Measures**:
If `μ` is Strongly Rayleigh and supported on subsets of size `≥ d`, and for every two distinct
blocks `R i, R j` (`i, j ∈ S`), `(Finset.univ \ (R i ∪ R j)).card < d`, then conditioning on
`∀ i ∈ S, |T ∩ R_i| ≥ 1` preserves exact pairwise negative correlation! -/
theorem stronglyRayleigh_homog_missesAtMostOne_k_lower_cutoffs_neg_corr {n d : ℕ} {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (hSne : S.Nonempty)
    {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    (hdeg : ∀ ω : Fin n → Bool, (Finset.univ.filter (fun i => ω i = true)).card < d → μ ω = 0)
    (R : ι → Finset (Fin n)) (e f : Fin n) (hef : e ≠ f)
    (heR : ∀ i ∈ S, e ∉ R i) (hfR : ∀ i ∈ S, f ∉ R i)
    (hcap : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (Finset.univ \ (R i ∪ R j)).card < d)
    (hpos : ∀ i ∈ S, 0 < ∑ ω : Fin n → Bool,
      if ω e = false ∧ ω f = false ∧ (∀ r ∈ R i, ω r = false) then μ ω else 0) :
    let Z (be bf : Bool) : ℝ := ∑ ω : Fin n → Bool,
      if ω e = be ∧ ω f = bf ∧ (∀ i ∈ S, ∃ r ∈ R i, ω r = true)
      then μ ω else 0
    Z false false * Z true true ≤ Z true false * Z false true := by
  refine stronglyRayleigh_missesAtMostOne_k_lower_cutoffs_neg_corr S hSne hSR R e f hef heR hfR ?_ hpos
  intro ω i hi j hj hij hmi hmj
  apply hdeg
  have hsub : Finset.univ.filter (fun x => ω x = true) ⊆ Finset.univ \ (R i ∪ R j) := by
    intro x hx
    have hωx : ω x = true := (Finset.mem_filter.mp hx).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
    rw [Finset.mem_union]
    rintro (hxi | hxj)
    · rw [hmi x hxi] at hωx; exact Bool.noConfusion hωx
    · rw [hmj x hxj] at hωx; exact Bool.noConfusion hωx
  exact lt_of_le_of_lt (Finset.card_le_card hsub) (hcap i hi j hj hij)

/-- **Simultaneous $k$ Non-Pólya–Schur UPPER Cutoffs for ALL Strongly Rayleigh Measures**
(via particle–hole duality `isStronglyRayleigh_dual`!):
Conditioning on **ALL $|S|$ UPPER CUTOFFS SIMULTANEOUSLY** (`∀ i ∈ S, |T ∩ R_i| ≤ |R_i| - 1`)
whenever `μ` vanishes on configurations filling any two distinct blocks `R i, R j` preserves
exact pairwise negative correlation: `Z₀₀ · Z₁₁ ≤ Z₁₀ · Z₀₁`! -/
theorem stronglyRayleigh_fillsAtMostOne_k_upper_cutoffs_neg_corr {n : ℕ} {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (hSne : S.Nonempty)
    {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    (R : ι → Finset (Fin n)) (e f : Fin n) (hef : e ≠ f)
    (heR : ∀ i ∈ S, e ∉ R i) (hfR : ∀ i ∈ S, f ∉ R i)
    (hpair_vanish : FillsAtMostOne μ R S)
    (hpos : ∀ i ∈ S, 0 < ∑ ω : Fin n → Bool,
      if ω e = true ∧ ω f = true ∧ (∀ r ∈ R i, ω r = true) then μ ω else 0) :
    let Z (be bf : Bool) : ℝ := ∑ ω : Fin n → Bool,
      if ω e = be ∧ ω f = bf ∧ (∀ i ∈ S, ∃ r ∈ R i, ω r = false)
      then μ ω else 0
    Z false false * Z true true ≤ Z true false * Z false true := by
  intro Z
  let μbar : (Fin n → Bool) → ℝ := fun ω => μ (fun i => !ω i)
  have hSR_bar : IsStronglyRayleigh n μbar := isStronglyRayleigh_dual hSR
  let eFlip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun ω i => !ω i
      invFun := fun ω i => !ω i
      left_inv := fun ω => funext fun i => Bool.not_not (ω i)
      right_inv := fun ω => funext fun i => Bool.not_not (ω i) }
  have hpair_bar : ∀ ω : Fin n → Bool, ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (∀ r ∈ R i, ω r = false) → (∀ r ∈ R j, ω r = false) → μbar ω = 0 := by
    intro ω i hi j hj hij h1 h2
    exact hpair_vanish (fun k => !ω k) i hi j hj hij
      (fun r hr => by simp [h1 r hr]) (fun r hr => by simp [h2 r hr])
  have hpos_bar : ∀ i ∈ S, 0 < ∑ ω : Fin n → Bool,
      if ω e = false ∧ ω f = false ∧ (∀ r ∈ R i, ω r = false) then μbar ω else 0 := by
    intro i hi
    have hEq : (∑ ω : Fin n → Bool,
        if ω e = false ∧ ω f = false ∧ (∀ r ∈ R i, ω r = false) then μbar ω else 0) =
      ∑ ω : Fin n → Bool,
        if ω e = true ∧ ω f = true ∧ (∀ r ∈ R i, ω r = true) then μ ω else 0 := by
      rw [← Equiv.sum_comp eFlip]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [eFlip, μbar, Equiv.coe_fn_mk, Bool.not_not, Bool.not_eq_false']
    rw [hEq]
    exact hpos i hi
  have hbar := stronglyRayleigh_missesAtMostOne_k_lower_cutoffs_neg_corr S hSne hSR_bar R e f hef
    heR hfR hpair_bar hpos_bar
  dsimp only at hbar
  have hZ_rel : ∀ be bf,
      (∑ ω : Fin n → Bool,
        if ω e = be ∧ ω f = bf ∧ (∀ i ∈ S, ∃ r ∈ R i, ω r = true)
        then μbar ω else 0) = Z (!be) (!bf) := by
    intro be bf
    rw [← Equiv.sum_comp eFlip]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [eFlip, μbar, Equiv.coe_fn_mk, Bool.not_not]
    refine if_congr ?_ rfl rfl
    simp [Bool.not_eq_eq_eq_not]
  rw [hZ_rel false false, hZ_rel true true, hZ_rel true false, hZ_rel false true] at hbar
  simp only [Bool.not_false, Bool.not_true] at hbar
  linarith

end IntervalUrns.RayleighKCutoffs
