import research.IntervalUrns.StronglyRayleighLadder

/-!
# Frontier B: Multi-Block Simultaneous Arbitrary-Interval & `PF₂` CNA for Strongly Rayleigh Measures

This module advances **Frontier B** (`PF2TiltRR2 d n k` for `k ≥ 2`, introduced in PR #203
`StronglyRayleighLadder.lean`), breaking through the `n = 3` (`k = 1`) barrier of PR #203 via
a new elementary mechanism — the **Exponential Tangent Upper Envelope** — and plugging directly
into the repository's existing `count_law_NA_of_rr2` catapult (`CoupConjectures.lean`) and
`StronglyRayleighLadder.lean`.

## Main Results

1. **Exponential Tangent Upper Envelope (`top_diag_adjacent_rr2_all_k`)**:
   For **every** degree `d`, **every** number of blocks `n`, and **all** `n` blocks simultaneously
   carrying arbitrary `PF₂` weights `w : Fin n → ℕ → ℝ`, every top-diagonal adjacent `2 × 2` minor
   (`i₁ + j₁ + 2 = d`) of the `(u, v)` marginal table satisfies `RR₂`.
2. **Complete Solution of Degree `d = 2` for ALL `n` (`pf2TiltRR2_deg2_all_n`)**:
   Proves `PF2TiltRR2 2 n (n - 2)` for every `n : ℕ`. Plugging directly into
   `srBlockLaw_pf2_cna_of_pf2TiltRR2` (PR #203) yields:
   - `tensor_deg2_all_n_pf2_cna`
   - `stronglyRayleigh_deg2_all_n_pf2_cna`
   - `stronglyRayleigh_deg2_all_n_interval_cna`: **unconditional all-`n`-block simultaneous
     arbitrary-interval full CNA** for every degree-2 homogeneous Strongly Rayleigh measure.
3. **Unconditional 4-Block Simultaneous Arbitrary-Interval Full CNA for Degree `d = 3`**:
   - `tensor_deg3_4block_interval_rr2`: proves `RR₂` for EVERY `2 × 2` minor of the `(u, v)`
     marginal table under ANY four simultaneous arbitrary intervals `L r ≤ x r ≤ U r` (`r : Fin 4`)
     for every nonnegative `RealStable` `T : SymTensor 3 4`.
   - `tensor_deg3_4block_simultaneous_interval_cna` and
     `stronglyRayleigh_deg3_4block_simultaneous_interval_cna`: wires `tensor_deg3_4block_interval_rr2`
     into `count_law_NA_of_rr2` to prove **unconditional 4-block simultaneous arbitrary-interval
     full CNA** for every degree-3 homogeneous Strongly Rayleigh measure (covering non-determinantal
     measures such as SEP as well as determinantal ones).
-/

open scoped BigOperators
open IntervalUrns IntervalUrns.Conjectures IntervalUrns.CoupConjectures
open IntervalUrns.BoldAdvances IntervalUrns.RealStablePolyaSchur
open IntervalUrns.StronglyRayleighLowerCutoff
open IntervalUrns.StronglyRayleighGlobalCNA
open IntervalUrns.StronglyRayleighIntervalReport
open IntervalUrns.StronglyRayleighLadder

namespace IntervalUrns.StronglyRayleighMultiInterval

/-- Indicator weight of the closed integer interval `[L, U]`. -/
def intervalWeight (L U k : ℕ) : ℝ :=
  if L ≤ k ∧ k ≤ U then 1 else 0

private lemma intervalWeight_eq_one {L U k : ℕ} (h : L ≤ k ∧ k ≤ U) :
    intervalWeight L U k = 1 :=
  ite_eq_left_iff.mpr fun hc => (hc h).elim

private lemma intervalWeight_eq_zero {L U k : ℕ} (h : ¬ (L ≤ k ∧ k ≤ U)) :
    intervalWeight L U k = 0 :=
  ite_eq_right_iff.mpr fun hc => (h hc).elim

private lemma finset_prod_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hle_a : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa hle_a
    have hps : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hle_s : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hle_a hle_s hps hga

/-! ### Part 1: Exponential Weights as `IsPSMult` & The Exponential Tangent Upper Envelope -/

/-- Any exponential sequence `m ↦ c * lam ^ m` (`c ≥ 0`, `lam ≥ 0`) is a Pólya–Schur multiplier
of degree `d` (`IsPSMult d`). -/
lemma isPSMult_exp (d : ℕ) {c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 ≤ lam) :
    IsPSMult d (fun m => c * lam ^ m) := by
  refine ⟨c, fun _ => 1, fun _ => lam, hc, fun _ => zero_le_one, fun _ => hlam, fun m hm => ?_⟩
  have hfp : ∀ j : ℕ, factorPoly j (fun _ => (1 : ℝ)) (fun _ => lam) =
      (1 + Polynomial.C lam * Polynomial.X) ^ j := by
    intro j; induction j with
    | zero => simp [factorPoly]
    | succ j ih => rw [factorPoly_succ, ih, pow_succ, mul_comm]; simp
  have hcoeff : ((1 + Polynomial.C lam * Polynomial.X) ^ d).coeff m =
      (Nat.choose d m : ℝ) * lam ^ m := by
    rw [add_comm, add_pow]
    change (Polynomial.lcoeff ℝ m) (∑ k ∈ Finset.range (d + 1),
      (Polynomial.C lam * Polynomial.X) ^ k * 1 ^ (d - k) * ((d.choose k : ℕ) : Polynomial ℝ)) = _
    rw [map_sum]
    simp only [one_pow, mul_one, mul_pow, ← Polynomial.C_pow, Polynomial.lcoeff_apply,
      Polynomial.coeff_mul_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    have hm_mem : m ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
    simp only [hm_mem, ↓reduceIte]
    ring
  simp only [factorMult, hfp d, hcoeff]
  have hch : (Nat.choose d m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'
  field_simp [hch]

/-- Any exponential sequence `m ↦ c * lam ^ m` (`c ≥ 0`, `lam ≥ 0`) is `PF₂`. -/
lemma isPF2Seq_exp {c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 ≤ lam) :
    IsPF2Seq (fun m => c * lam ^ m) := by
  refine ⟨fun m => mul_nonneg hc (pow_nonneg hlam m), fun i j m _ => ?_⟩
  have h : (c * lam ^ i) * (c * lam ^ (j + m)) = (c * lam ^ (i + m)) * (c * lam ^ j) := by
    rw [pow_add, pow_add]; ring
  exact le_of_eq h

/-- The constant-1 sequence is `PF₂`. -/
lemma isPF2Seq_one : IsPF2Seq (fun _ => (1 : ℝ)) := by
  have heq : (fun _ : ℕ => (1 : ℝ)) = fun m => 1 * (1 : ℝ) ^ m := by funext m; simp
  rw [heq]
  exact isPF2Seq_exp zero_le_one zero_le_one

/-- **The Exponential Tangent Upper Envelope (`top_diag_adjacent_rr2_all_k`)**:
For EVERY degree `d`, EVERY `n`, EVERY nonnegative `RealStable` `T : SymTensor d n`, EVERY `u ≠ v`,
and ALL `n` blocks simultaneously carrying arbitrary `PF₂` weights `w : Fin n → ℕ → ℝ`,
every top-diagonal adjacent `2 × 2` minor (`i₁ + j₁ + 2 = d`) of the `(u, v)` marginal table
satisfies `M i₁ j₁ * M (i₁ + 1) (j₁ + 1) ≤ M i₁ (j₁ + 1) * M (i₁ + 1) j₁`! -/
theorem top_diag_adjacent_rr2_all_k {d n : ℕ}
    (T : SymTensor d n) (hRS : RealStable T) (hnn : ∀ a, 0 ≤ T.coeff a)
    (u v : Fin n) (huv : u ≠ v)
    (w : Fin n → ℕ → ℝ) (hw : ∀ r, IsPF2Seq (w r))
    (i₁ j₁ : ℕ) (hdiag : i₁ + j₁ + 2 = d) :
    let M : ℕ → ℕ → ℝ := fun i j => ∑ x ∈ validCounts d n,
      if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0
    M i₁ j₁ * M (i₁ + 1) (j₁ + 1) ≤ M i₁ (j₁ + 1) * M (i₁ + 1) j₁ := by
  intro M
  have hTnn : ∀ x, 0 ≤ tensorCountLaw T x := fun x =>
    Finset.sum_nonneg fun a _ => by split_ifs; exact hnn a; exact le_rfl
  have hMnn : ∀ i j, 0 ≤ M i j := fun i j =>
    Finset.sum_nonneg fun x _ => by
      split_ifs
      · exact mul_nonneg (hTnn x) (Finset.prod_nonneg fun r _ => (hw r).1 _)
      · exact le_rfl
  -- Case 1: some `r₀ ∉ {u, v}` has `w r₀ 0 = 0`. Then `M (i₁ + 1) (j₁ + 1) = 0`!
  by_cases hzero : ∃ r₀ : Fin n, r₀ ≠ u ∧ r₀ ≠ v ∧ w r₀ 0 = 0
  · obtain ⟨r₀, hru, hrv, hw0⟩ := hzero
    have hM11_zero : M (i₁ + 1) (j₁ + 1) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      split_ifs with hij
      · have hsum : ∑ r : Fin n, x r = d := (Finset.mem_filter.mp hx).2
        have hxr0 : x r₀ = 0 := by
          have hsub : ({u, v, r₀} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset (f := x) hsub
          have hu_not : u ∉ ({v, r₀} : Finset (Fin n)) := by
            simp [huv, hru.symm]
          have hv_not : v ∉ ({r₀} : Finset (Fin n)) := by
            simp [hrv.symm]
          rw [Finset.sum_insert hu_not, Finset.sum_insert hv_not, Finset.sum_singleton, hsum] at hle
          omega
        have hprod0 : ∏ r : Fin n, w r (x r) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r₀) (by rw [hxr0, hw0])
        rw [hprod0, mul_zero]
      · rfl
    rw [hM11_zero, mul_zero]
    exact mul_nonneg (hMnn _ _) (hMnn _ _)
  · -- Case 2: `0 < w r 0` for all `r ∉ {u, v}`. Replace each `w r` (`r ∉ {u, v}`) by its
    -- exponential tangent `w̃ r m = w r 0 * (w r 1 / w r 0) ^ m`!
    push Not at hzero
    have hw0_pos : ∀ r : Fin n, r ≠ u → r ≠ v → 0 < w r 0 := fun r hru hrv =>
      lt_of_le_of_ne ((hw r).1 0) (Ne.symm (hzero r hru hrv))
    let w_tilde : Fin n → ℕ → ℝ := fun r m =>
      if r = u ∨ r = v then w r m else w r 0 * (w r 1 / w r 0) ^ m
    have hwt_pf2 : ∀ r : Fin n, IsPF2Seq (w_tilde r) := fun r => by
      dsimp only [w_tilde]
      split_ifs
      · exact hw r
      · rename_i hnot
        have hru : r ≠ u := fun h => hnot (Or.inl h)
        have hrv : r ≠ v := fun h => hnot (Or.inr h)
        exact isPF2Seq_exp ((hw r).1 0) (div_nonneg ((hw r).1 1) (le_of_lt (hw0_pos r hru hrv)))
    have hwt_ps : ∀ r : Fin n, r ≠ u → r ≠ v → IsPSMult d (w_tilde r) := fun r hru hrv => by
      have heq : w_tilde r = fun m => w r 0 * (w r 1 / w r 0) ^ m := by
        funext m; simp [w_tilde, hru, hrv]
      rw [heq]
      exact isPSMult_exp d ((hw r).1 0) (div_nonneg ((hw r).1 1) (le_of_lt (hw0_pos r hru hrv)))
    -- Apply `pf2TiltRR2_zero d n` (rung `k = 0`) to `w_tilde`!
    let M_tilde : ℕ → ℕ → ℝ := fun i j => ∑ x ∈ validCounts d n,
      if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w_tilde r (x r) else 0
    have hrr2_tilde : M_tilde i₁ j₁ * M_tilde (i₁ + 1) (j₁ + 1) ≤
        M_tilde i₁ (j₁ + 1) * M_tilde (i₁ + 1) j₁ :=
      pf2TiltRR2_zero d n T hRS hnn u v huv w_tilde hwt_pf2
        ⟨∅, Finset.card_empty.le, fun r hru hrv _ => hwt_ps r hru hrv⟩
        i₁ (i₁ + 1) j₁ (j₁ + 1) (Nat.le_succ i₁) (Nat.le_succ j₁)
    -- Compare `w r m` and `w_tilde r m` for `m ∈ {0, 1, 2}`:
    have hwt_eq01 : ∀ r : Fin n, ∀ m ≤ 1, w r m = w_tilde r m := fun r m hm => by
      dsimp only [w_tilde]
      split_ifs with huv'
      · rfl
      · have hru : r ≠ u := fun h => huv' (Or.inl h)
        have hrv : r ≠ v := fun h => huv' (Or.inr h)
        have hpos := hw0_pos r hru hrv
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
        · simp
        · simp [pow_one, mul_div_cancel₀ _ (ne_of_gt hpos)]
    have hwt_le2 : ∀ r : Fin n, ∀ m ≤ 2, w r m ≤ w_tilde r m := fun r m hm => by
      by_cases hm1 : m ≤ 1
      · exact le_of_eq (hwt_eq01 r m hm1)
      · have hm2 : m = 2 := by omega
        subst hm2
        dsimp only [w_tilde]
        split_ifs with huv'
        · exact le_rfl
        · have hru : r ≠ u := fun h => huv' (Or.inl h)
          have hrv : r ≠ v := fun h => huv' (Or.inr h)
          have hpos := hw0_pos r hru hrv
          have hlc : w r 0 * w r 2 ≤ (w r 1) ^ 2 := by
            have := (hw r).2 0 1 1 (Nat.zero_le 1)
            linarith [sq (w r 1)]
          rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hpos 2)]
          nlinarith [hlc, hpos]
    -- Helper: for any `x ∈ validCounts d n` and `r ∉ {u, v}`, `x r ≤ d - (x u + x v)`.
    have hxr_le : ∀ x ∈ validCounts d n, ∀ r : Fin n, r ≠ u → r ≠ v → x u + x v + x r ≤ d := by
      intro x hx r hru hrv
      have hsum : ∑ k : Fin n, x k = d := (Finset.mem_filter.mp hx).2
      have hle := Finset.sum_le_sum_of_subset (f := x) (Finset.subset_univ ({u, v, r} : Finset (Fin n)))
      have hu_not : u ∉ ({v, r} : Finset (Fin n)) := by simp [huv, hru.symm]
      have hv_not : v ∉ ({r} : Finset (Fin n)) := by simp [hrv.symm]
      rw [Finset.sum_insert hu_not, Finset.sum_insert hv_not, Finset.sum_singleton, hsum] at hle
      omega
    -- Exact equalities on `(i₁+1, j₁+1)`, `(i₁, j₁+1)`, `(i₁+1, j₁)` and `≤` on `(i₁, j₁)`:
    have hEq_of_sum_ge : ∀ i j, d - 1 ≤ i + j → M i j = M_tilde i j := by
      intro i j hij_ge
      refine Finset.sum_congr rfl fun x hx => ?_
      split_ifs with hxy
      · congr 1
        refine Finset.prod_congr rfl fun r _ => ?_
        by_cases huv' : r = u ∨ r = v
        · simp [w_tilde, huv']
        · have hru : r ≠ u := fun h => huv' (Or.inl h)
          have hrv : r ≠ v := fun h => huv' (Or.inr h)
          have hle := hxr_le x hx r hru hrv
          exact hwt_eq01 r (x r) (by omega)
      · rfl
    have hLe_00 : M i₁ j₁ ≤ M_tilde i₁ j₁ := by
      apply Finset.sum_le_sum
      intro x hx
      split_ifs with hxy
      · apply mul_le_mul_of_nonneg_left _ (hTnn x)
        apply finset_prod_le_prod_real Finset.univ _ _ (fun r _ => (hw r).1 _)
        intro r _
        by_cases huv' : r = u ∨ r = v
        · simp [w_tilde, huv']
        · have hru : r ≠ u := fun h => huv' (Or.inl h)
          have hrv : r ≠ v := fun h => huv' (Or.inr h)
          have hle := hxr_le x hx r hru hrv
          exact hwt_le2 r (x r) (by omega)
      · exact le_rfl
    have h11 : M (i₁ + 1) (j₁ + 1) = M_tilde (i₁ + 1) (j₁ + 1) := hEq_of_sum_ge _ _ (by omega)
    have h01 : M i₁ (j₁ + 1) = M_tilde i₁ (j₁ + 1) := hEq_of_sum_ge _ _ (by omega)
    have h10 : M (i₁ + 1) j₁ = M_tilde (i₁ + 1) j₁ := hEq_of_sum_ge _ _ (by omega)
    calc M i₁ j₁ * M (i₁ + 1) (j₁ + 1)
        = M i₁ j₁ * M_tilde (i₁ + 1) (j₁ + 1) := by rw [h11]
      _ ≤ M_tilde i₁ j₁ * M_tilde (i₁ + 1) (j₁ + 1) :=
          mul_le_mul_of_nonneg_right hLe_00 (by rw [← h11]; exact hMnn _ _)
      _ ≤ M_tilde i₁ (j₁ + 1) * M_tilde (i₁ + 1) j₁ := hrr2_tilde
      _ = M i₁ (j₁ + 1) * M (i₁ + 1) j₁ := by rw [h01, h10]

/-! ### Part 2: Complete Solution of Degree `d = 2` for ALL `n` (`PF2TiltRR2 2 n (n - 2)`) -/

/-- **Degree-2 Full Ladder Theorem (`pf2TiltRR2_deg2_all_n`)**:
For degree `d = 2` and ANY number of blocks `n`, rung `n - 2` of the `PF₂` ladder holds
unconditionally! Every non-trivial `2 × 2` minor at `d = 2` is top-diagonal (`(0, 0)-(1, 1)`). -/
theorem pf2TiltRR2_deg2_all_n (n : ℕ) : PF2TiltRR2 2 n (n - 2) := by
  intro T hRS hnn u v huv w hw _ i₁ i₂ j₁ j₂ hi hj
  rcases eq_or_lt_of_le hi with rfl | hi_lt
  · exact le_of_eq (by ring)
  rcases eq_or_lt_of_le hj with rfl | hj_lt
  · exact le_of_eq (by ring)
  set M : ℕ → ℕ → ℝ := fun i j => ∑ x ∈ validCounts 2 n,
    if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0
  have hTnn : ∀ x, 0 ≤ tensorCountLaw T x := fun x =>
    Finset.sum_nonneg fun a _ => by split_ifs; exact hnn a; exact le_rfl
  have hMnn : ∀ i j, 0 ≤ M i j := fun i j =>
    Finset.sum_nonneg fun x _ => by
      split_ifs
      · exact mul_nonneg (hTnn x) (Finset.prod_nonneg fun r _ => (hw r).1 _)
      · exact le_rfl
  have hM_gt : ∀ i j, 2 < i + j → M i j = 0 := fun i j hgt => by
    apply Finset.sum_eq_zero
    intro x hx
    split_ifs with hxy
    · exfalso
      have hsum : ∑ r : Fin n, x r = 2 := (Finset.mem_filter.mp hx).2
      have hle := Finset.sum_le_sum_of_subset (f := x) (Finset.subset_univ ({u, v} : Finset (Fin n)))
      rw [Finset.sum_pair huv, hsum] at hle
      omega
    · rfl
  by_cases hle2 : i₂ + j₂ ≤ 2
  · have h0 : i₁ = 0 := by omega
    have h1 : j₁ = 0 := by omega
    have h2 : i₂ = 1 := by omega
    have h3 : j₂ = 1 := by omega
    subst h0; subst h1; subst h2; subst h3
    exact top_diag_adjacent_rr2_all_k T hRS hnn u v huv w hw 0 0 rfl
  · rw [hM_gt i₂ j₂ (by omega), mul_zero]
    exact mul_nonneg (hMnn _ _) (hMnn _ _)

/-- **Unconditional All-`n`-Block Simultaneous `PF₂` Full CNA for Degree `d = 2` (Tensor Form)**. -/
theorem tensor_deg2_all_n_pf2_cna {n : ℕ}
    (T : SymTensor 2 n) (hRS : RealStable T) (hnn : ∀ a, 0 ≤ T.coeff a)
    (w : Fin n → ℕ → ℝ) (hw : ∀ r, IsPF2Seq (w r))
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts 2 (fun x => tensorCountLaw T x * ∏ r : Fin n, w r (x r)) f g :=
  tensor_pf2_cna_of_pf2TiltRR2 (pf2TiltRR2_deg2_all_n n) T hRS hnn w hw I J hIJ f g hf hg

/-- **Unconditional All-`n`-Block Simultaneous `PF₂` Full CNA for All Degree-2 Homogeneous SR Measures**. -/
theorem stronglyRayleigh_deg2_all_n_pf2_cna {N n : ℕ}
    (μ : Finset (Fin N) → ℝ) (hSR : IsHomogeneousSR 2 μ) (block : Fin N → Fin n)
    (w : Fin n → ℕ → ℝ) (hw : ∀ r, IsPF2Seq (w r))
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts 2 (fun x => srBlockLaw 2 μ ∅ (fun _ => 1) block x * ∏ r : Fin n, w r (x r)) f g :=
  srBlockLaw_pf2_cna_of_pf2TiltRR2 (pf2TiltRR2_deg2_all_n n) μ hSR block w hw I J hIJ f g hf hg

/-- **Unconditional All-`n`-Block Simultaneous Arbitrary-Interval Full CNA for All Degree-2
Homogeneous Strongly Rayleigh Measures** (arbitrary `n`, arbitrary `N`, arbitrary intervals
`L r ≤ B_r ≤ U r` on ALL `n` blocks simultaneously!). -/
theorem stronglyRayleigh_deg2_all_n_interval_cna {N n : ℕ}
    (μ : Finset (Fin N) → ℝ) (hSR : IsHomogeneousSR 2 μ) (block : Fin N → Fin n)
    (L U : Fin n → ℕ)
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts 2
      (fun x => srBlockLaw 2 μ ∅ (fun _ => 1) block x *
        ∏ r : Fin n, intervalWeight (L r) (U r) (x r)) f g :=
  stronglyRayleigh_deg2_all_n_pf2_cna μ hSR block
    (fun r => intervalWeight (L r) (U r)) (fun r => isPF2Seq_interval (L r) (U r))
    I J hIJ f g hf hg

/-! ### Part 3: Unconditional 4-Block Simultaneous Arbitrary-Interval `RR₂` & Full CNA for `d = 3` -/

/-- Helper: `intervalWeight L U` is constant `1` on `{0, 1, 2, 3}` when `L = 0` and `3 ≤ U`. -/
private lemma intervalWeight_eq_one_of_zero_ge3 {L U m : ℕ} (hL : L = 0) (hU : 3 ≤ U) (hm : m ≤ 3) :
    intervalWeight L U m = 1 := by
  unfold intervalWeight
  have h : L ≤ m ∧ m ≤ U := ⟨by omega, by omega⟩
  simp [h]

/-- Helper: `intervalWeight L U` is an exact pin at `q` (`IsPSMult 3`) when `L = U`. -/
private lemma isPSMult_interval_eq {L : ℕ} (hL : L ≤ 3) :
    IsPSMult 3 (intervalWeight L L) := by
  have heq : intervalWeight L L = fun m => if m = L then (1 : ℝ) else 0 := by
    funext m; unfold intervalWeight
    by_cases h : m = L
    · subst h; simp
    · have hnot : ¬ (L ≤ m ∧ m ≤ L) := by omega
      simp [h, hnot]
  rw [heq]
  exact isPSMult_exact_pin hL

/-- Helper: if `U < L`, `intervalWeight L U` is identically zero (`IsPSMult 3`). -/
private lemma isPSMult_interval_empty {L U : ℕ} (h : U < L) :
    IsPSMult 3 (intervalWeight L U) := by
  refine ⟨0, fun _ => 1, fun _ => 1, le_rfl, fun _ => zero_le_one, fun _ => zero_le_one, fun m _ => ?_⟩
  unfold intervalWeight
  have hnot : ¬ (L ≤ m ∧ m ≤ U) := by omega
  simp [hnot]

/-- Helper: for `n = 4` and `u ≠ v : Fin 4`, there exist distinct `r₁, r₂ : Fin 4` such that
`univ = {u, v, r₁, r₂}`. -/
private lemma fin4_complement_pair (u v : Fin 4) (huv : u ≠ v) :
    ∃ r₁ r₂ : Fin 4, r₁ ≠ r₂ ∧ r₁ ≠ u ∧ r₁ ≠ v ∧ r₂ ≠ u ∧ r₂ ≠ v ∧
      ∀ r : Fin 4, r = u ∨ r = v ∨ r = r₁ ∨ r = r₂ := by
  let S : Finset (Fin 4) := (Finset.univ.erase u).erase v
  have hSc : S.card = 2 := by
    have hv_mem : v ∈ (Finset.univ : Finset (Fin 4)).erase u :=
      Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    simp only [S, Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Fintype.card_fin]
  obtain ⟨r₁, r₂, hr12, hSeq⟩ := Finset.card_eq_two.mp hSc
  have hr₁_mem : r₁ ∈ S := hSeq.symm ▸ Finset.mem_insert_self r₁ {r₂}
  have hr₂_mem : r₂ ∈ S := hSeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂)
  have h1 := Finset.mem_erase.mp hr₁_mem
  have h1' := Finset.mem_erase.mp h1.2
  have h2 := Finset.mem_erase.mp hr₂_mem
  have h2' := Finset.mem_erase.mp h2.2
  refine ⟨r₁, r₂, hr12, h1'.1, h1.1, h2'.1, h2.1, fun r => ?_⟩
  by_cases hru : r = u
  · exact Or.inl hru
  · by_cases hrv : r = v
    · exact Or.inr (Or.inl hrv)
    · have hrS : r ∈ S := Finset.mem_erase.mpr ⟨hrv, Finset.mem_erase.mpr ⟨hru, Finset.mem_univ r⟩⟩
      rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at hrS
      exact Or.inr (Or.inr hrS)

/-- **4-Block Simultaneous Arbitrary-Interval `RR₂` for ALL Degree-3 Real-Stable Tensors
(`tensor_deg3_4block_interval_rr2`)**:
For EVERY nonnegative `RealStable` `T : SymTensor 3 4`, EVERY `u ≠ v : Fin 4`, and ANY four
arbitrary intervals `L r ≤ x r ≤ U r` (`r : Fin 4`), the `(u, v)` marginal table is `RR₂`! -/
theorem tensor_deg3_4block_interval_rr2
    (T : SymTensor 3 4) (hRS : RealStable T) (hnn : ∀ a, 0 ≤ T.coeff a)
    (u v : Fin 4) (huv : u ≠ v) (L U : Fin 4 → ℕ) :
    RR2 (fun i j => ∑ x ∈ validCounts 3 4,
      if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin 4, intervalWeight (L r) (U r) (x r)
      else 0) := by
  let w : Fin 4 → ℕ → ℝ := fun r => intervalWeight (L r) (U r)
  have hw : ∀ r, IsPF2Seq (w r) := fun r => isPF2Seq_interval (L r) (U r)
  set M : ℕ → ℕ → ℝ := fun i j => ∑ x ∈ validCounts 3 4,
    if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin 4, w r (x r) else 0
  have hTnn : ∀ x, 0 ≤ tensorCountLaw T x := fun x =>
    Finset.sum_nonneg fun a _ => by split_ifs; exact hnn a; exact le_rfl
  have hMnn : ∀ i j, 0 ≤ M i j := fun i j =>
    Finset.sum_nonneg fun x _ => by
      split_ifs
      · exact mul_nonneg (hTnn x) (Finset.prod_nonneg fun r _ => (hw r).1 _)
      · exact le_rfl
  obtain ⟨r₁, r₂, hr12, hr1u, hr1v, hr2u, hr2v, hall⟩ := fin4_complement_pair u v huv
  have hsum4 : ∀ x ∈ validCounts 3 4, x u + x v + x r₁ + x r₂ = 3 := fun x hx => by
    have hsum : ∑ r : Fin 4, x r = 3 := (Finset.mem_filter.mp hx).2
    have huniv : (Finset.univ : Finset (Fin 4)) = {u, v, r₁, r₂} := by
      ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hall r
    rw [huniv] at hsum
    have h1 : u ∉ ({v, r₁, r₂} : Finset (Fin 4)) := by simp [huv, hr1u.symm, hr2u.symm]
    have h2 : v ∉ ({r₁, r₂} : Finset (Fin 4)) := by simp [hr1v.symm, hr2v.symm]
    have h3 : r₁ ∉ ({r₂} : Finset (Fin 4)) := by simp [hr12]
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton] at hsum
    omega
  -- Helper: if either `w r₁` or `w r₂` is `IsPSMult 3`, then `pf2TiltRR2_one 3 4` closes the entire `RR2`!
  have h_of_ps1 : IsPSMult 3 (w r₁) → RR2 M := fun hps =>
    pf2TiltRR2_one 3 4 T hRS hnn u v huv w hw ⟨{r₂}, by simp, fun r hru hrv hr2 => by
      have : r = r₁ := by
        rcases hall r with h | h | h | h
        · exact (hru h).elim
        · exact (hrv h).elim
        · exact h
        · exact (hr2 (h ▸ Finset.mem_singleton_self r₂)).elim
      exact this ▸ hps⟩
  have h_of_ps2 : IsPSMult 3 (w r₂) → RR2 M := fun hps =>
    pf2TiltRR2_one 3 4 T hRS hnn u v huv w hw ⟨{r₁}, by simp, fun r hru hrv hr1 => by
      have : r = r₂ := by
        rcases hall r with h | h | h | h
        · exact (hru h).elim
        · exact (hrv h).elim
        · exact (hr1 (h ▸ Finset.mem_singleton_self r₁)).elim
        · exact h
      exact this ▸ hps⟩
  -- Helper: replacing `w r₁` or `w r₂` by `1` (constant-1, `IsPSMult 3`) when it matches on the
  -- 3 non-`(0,0)` corners and upper-bounds on `(0,0)`!
  have h_replace_r1 : ∀ i₁ i₂ j₁ j₂, i₁ ≤ i₂ → j₁ ≤ j₂ →
      (∀ x ∈ validCounts 3 4, (x u = i₂ ∧ x v = j₂) ∨ (x u = i₁ ∧ x v = j₂) ∨ (x u = i₂ ∧ x v = j₁) →
        w r₂ (x r₂) ≠ 0 → w r₁ (x r₁) = 1) →
      M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁ := by
    intro i₁ i₂ j₁ j₂ hi hj heq1
    let w' : Fin 4 → ℕ → ℝ := Function.update w r₁ (fun _ => 1)
    have hw' : ∀ r, IsPF2Seq (w' r) := fun r => by
      by_cases hr : r = r₁
      · subst hr; simp only [w', Function.update_self]; exact isPF2Seq_one
      · simp [w', hr]; exact hw r
    let M' : ℕ → ℕ → ℝ := fun i j => ∑ x ∈ validCounts 3 4,
      if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin 4, w' r (x r) else 0
    have hrr2' : M' i₁ j₁ * M' i₂ j₂ ≤ M' i₁ j₂ * M' i₂ j₁ :=
      pf2TiltRR2_one 3 4 T hRS hnn u v huv w' hw' ⟨{r₂}, by simp, fun r hru hrv hr2 => by
        have hr : r = r₁ := by
          rcases hall r with h | h | h | h
          · exact (hru h).elim
          · exact (hrv h).elim
          · exact h
          · exact (hr2 (h ▸ Finset.mem_singleton_self r₂)).elim
        subst hr; simp only [w', Function.update_self]; exact isPSMult_one 3⟩
        i₁ i₂ j₁ j₂ hi hj
    have hle : ∀ i j, M i j ≤ M' i j := fun i j => by
      apply Finset.sum_le_sum; intro x _
      split_ifs
      · apply mul_le_mul_of_nonneg_left _ (hTnn x)
        apply finset_prod_le_prod_real Finset.univ _ _ (fun r _ => (hw r).1 _)
        intro r _
        by_cases hr : r = r₁
        · subst hr; simp only [w', Function.update_self, w, intervalWeight]
          split_ifs <;> norm_num
        · simp [w', hr]
      · exact le_rfl
    have hcorner : ∀ i j,
        (∀ x ∈ validCounts 3 4, x u = i ∧ x v = j → w r₂ (x r₂) ≠ 0 → w r₁ (x r₁) = 1) →
        M i j = M' i j := fun i j hc => by
      refine Finset.sum_congr rfl fun x hx => ?_
      split_ifs with hxy
      · by_cases hw2 : w r₂ (x r₂) = 0
        · have hp1 : ∏ r : Fin 4, w r (x r) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ r₂) hw2
          have hp2 : ∏ r : Fin 4, w' r (x r) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ r₂) (by simp [w', hr12.symm, hw2])
          rw [hp1, hp2]
        · congr 1
          refine Finset.prod_congr rfl fun r _ => ?_
          by_cases hr : r = r₁
          · subst hr; simp only [w', Function.update_self]; exact hc x hx hxy hw2
          · simp [w', hr]
      · rfl
    have h22 : M i₂ j₂ = M' i₂ j₂ := hcorner i₂ j₂ fun x hx hxy => heq1 x hx (Or.inl hxy)
    have h12 : M i₁ j₂ = M' i₁ j₂ := hcorner i₁ j₂ fun x hx hxy => heq1 x hx (Or.inr (Or.inl hxy))
    have h21 : M i₂ j₁ = M' i₂ j₁ := hcorner i₂ j₁ fun x hx hxy => heq1 x hx (Or.inr (Or.inr hxy))
    calc M i₁ j₁ * M i₂ j₂
        = M i₁ j₁ * M' i₂ j₂ := by rw [h22]
      _ ≤ M' i₁ j₁ * M' i₂ j₂ := mul_le_mul_of_nonneg_right (hle i₁ j₁) (by rw [← h22]; exact hMnn _ _)
      _ ≤ M' i₁ j₂ * M' i₂ j₁ := hrr2'
      _ = M i₁ j₂ * M i₂ j₁ := by rw [h12, h21]
  have h_replace_r2 : ∀ i₁ i₂ j₁ j₂, i₁ ≤ i₂ → j₁ ≤ j₂ →
      (∀ x ∈ validCounts 3 4, (x u = i₂ ∧ x v = j₂) ∨ (x u = i₁ ∧ x v = j₂) ∨ (x u = i₂ ∧ x v = j₁) →
        w r₁ (x r₁) ≠ 0 → w r₂ (x r₂) = 1) →
      M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁ := by
    intro i₁ i₂ j₁ j₂ hi hj heq2
    let w' : Fin 4 → ℕ → ℝ := Function.update w r₂ (fun _ => 1)
    have hw' : ∀ r, IsPF2Seq (w' r) := fun r => by
      by_cases hr : r = r₂
      · subst hr; simp only [w', Function.update_self]; exact isPF2Seq_one
      · simp [w', hr]; exact hw r
    let M' : ℕ → ℕ → ℝ := fun i j => ∑ x ∈ validCounts 3 4,
      if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin 4, w' r (x r) else 0
    have hrr2' : M' i₁ j₁ * M' i₂ j₂ ≤ M' i₁ j₂ * M' i₂ j₁ :=
      pf2TiltRR2_one 3 4 T hRS hnn u v huv w' hw' ⟨{r₁}, by simp, fun r hru hrv hr1 => by
        have hr : r = r₂ := by
          rcases hall r with h | h | h | h
          · exact (hru h).elim
          · exact (hrv h).elim
          · exact (hr1 (h ▸ Finset.mem_singleton_self r₁)).elim
          · exact h
        subst hr; simp only [w', Function.update_self]; exact isPSMult_one 3⟩
        i₁ i₂ j₁ j₂ hi hj
    have hle : ∀ i j, M i j ≤ M' i j := fun i j => by
      apply Finset.sum_le_sum; intro x _
      split_ifs
      · apply mul_le_mul_of_nonneg_left _ (hTnn x)
        apply finset_prod_le_prod_real Finset.univ _ _ (fun r _ => (hw r).1 _)
        intro r _
        by_cases hr : r = r₂
        · subst hr; simp only [w', Function.update_self, w, intervalWeight]
          split_ifs <;> norm_num
        · simp [w', hr]
      · exact le_rfl
    have hcorner : ∀ i j,
        (∀ x ∈ validCounts 3 4, x u = i ∧ x v = j → w r₁ (x r₁) ≠ 0 → w r₂ (x r₂) = 1) →
        M i j = M' i j := fun i j hc => by
      refine Finset.sum_congr rfl fun x hx => ?_
      split_ifs with hxy
      · by_cases hw1 : w r₁ (x r₁) = 0
        · have hp1 : ∏ r : Fin 4, w r (x r) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ r₁) hw1
          have hp2 : ∏ r : Fin 4, w' r (x r) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ r₁) (by simp [w', hr12, hw1])
          rw [hp1, hp2]
        · congr 1
          refine Finset.prod_congr rfl fun r _ => ?_
          by_cases hr : r = r₂
          · subst hr; simp only [w', Function.update_self]; exact hc x hx hxy hw1
          · simp [w', hr]
      · rfl
    have h22 : M i₂ j₂ = M' i₂ j₂ := hcorner i₂ j₂ fun x hx hxy => heq2 x hx (Or.inl hxy)
    have h12 : M i₁ j₂ = M' i₁ j₂ := hcorner i₁ j₂ fun x hx hxy => heq2 x hx (Or.inr (Or.inl hxy))
    have h21 : M i₂ j₁ = M' i₂ j₁ := hcorner i₂ j₁ fun x hx hxy => heq2 x hx (Or.inr (Or.inr hxy))
    calc M i₁ j₁ * M i₂ j₂
        = M i₁ j₁ * M' i₂ j₂ := by rw [h22]
      _ ≤ M' i₁ j₁ * M' i₂ j₂ := mul_le_mul_of_nonneg_right (hle i₁ j₁) (by rw [← h22]; exact hMnn _ _)
      _ ≤ M' i₁ j₂ * M' i₂ j₁ := hrr2'
      _ = M i₁ j₂ * M i₂ j₁ := by rw [h12, h21]
  -- Eliminate degenerate intervals (`U < L` or `L = U` with `L ≤ 3`) immediately via `pf2TiltRR2_one`!
  by_cases hempty1 : U r₁ < L r₁
  · exact h_of_ps1 (isPSMult_interval_empty hempty1)
  by_cases hempty2 : U r₂ < L r₂
  · exact h_of_ps2 (isPSMult_interval_empty hempty2)
  by_cases hpin1 : L r₁ = U r₁ ∧ L r₁ ≤ 3
  · apply h_of_ps1
    have heq : w r₁ = intervalWeight (L r₁) (L r₁) := by simp [w, hpin1.1]
    rw [heq]; exact isPSMult_interval_eq hpin1.2
  by_cases hpin2 : L r₂ = U r₂ ∧ L r₂ ≤ 3
  · apply h_of_ps2
    have heq : w r₂ = intervalWeight (L r₂) (L r₂) := by simp [w, hpin2.1]
    rw [heq]; exact isPSMult_interval_eq hpin2.2
  -- Now prove every `2 × 2` minor `(i₁, i₂, j₁, j₂)` with `i₁ ≤ i₂`, `j₁ ≤ j₂`!
  intro i₁ i₂ j₁ j₂ hi hj
  rcases eq_or_lt_of_le hi with rfl | hi_lt
  · exact le_of_eq (by ring)
  rcases eq_or_lt_of_le hj with rfl | hj_lt
  · exact le_of_eq (by ring)
  -- If `i₂ + j₂ > 3`, then `M i₂ j₂ = 0`!
  by_cases hgt3 : 3 < i₂ + j₂
  · have h0 : M i₂ j₂ = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      split_ifs with hxy
      · exfalso; have := hsum4 x hx; omega
      · rfl
    rw [h0, mul_zero]; exact mul_nonneg (hMnn _ _) (hMnn _ _)
  -- If `L r₁ > 3` or `L r₂ > 3`, then `M i₂ j₂ = 0`!
  by_cases hbigL : 3 < L r₁ ∨ 3 < L r₂
  · have h0 : M i₂ j₂ = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      split_ifs with hxy
      · have hs := hsum4 x hx
        rcases hbigL with hL | hL
        · have hw0 : w r₁ (x r₁) = 0 := intervalWeight_eq_zero (by omega)
          rw [Finset.prod_eq_zero (Finset.mem_univ r₁) hw0, mul_zero]
        · have hw0 : w r₂ (x r₂) = 0 := intervalWeight_eq_zero (by omega)
          rw [Finset.prod_eq_zero (Finset.mem_univ r₂) hw0, mul_zero]
      · rfl
    rw [h0, mul_zero]; exact mul_nonneg (hMnn _ _) (hMnn _ _)
  -- So `L r₁ ≤ 3`, `L r₂ ≤ 3`, `L r₁ < U r₁`, `L r₂ < U r₂`, and `i₂ + j₂ ≤ 3`!
  have hLU1 : L r₁ < U r₁ := by omega
  have hLU2 : L r₂ < U r₂ := by omega
  -- Case split on the 5 possible non-trivial minors `(i₁, i₂, j₁, j₂)` with `i₁ < i₂, j₁ < j₂, i₂ + j₂ ≤ 3`:
  -- Top-diagonal adjacent minors: `(1, 2, 0, 1)` and `(0, 1, 1, 2)`!
  by_cases htop : i₁ + j₁ + 2 = 3 ∧ i₂ = i₁ + 1 ∧ j₂ = j₁ + 1
  · rw [htop.2.1, htop.2.2]
    exact top_diag_adjacent_rr2_all_k T hRS hnn u v huv w hw i₁ j₁ htop.1
  -- Remaining 3 minors all have `i₁ = 0 ∧ j₁ = 0` and `(i₂, j₂) ∈ {(1, 1), (2, 1), (1, 2)}`!
  have hi1_0 : i₁ = 0 := by omega
  have hj1_0 : j₁ = 0 := by omega
  subst hi1_0; subst hj1_0
  -- Subcase 1: `i₂ + j₂ = 3` (Minors #3 & #4: `(0,0)-(2,1)` and `(0,0)-(1,2)`).
  by_cases h23 : i₂ + j₂ = 3
  · -- At `(i₂, j₂)`, `x r₁ = 0 ∧ x r₂ = 0`. If `L r₁ ≥ 1 ∨ L r₂ ≥ 1`, `M i₂ j₂ = 0`!
    by_cases hLpos : 1 ≤ L r₁ ∨ 1 ≤ L r₂
    · have h0 : M i₂ j₂ = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        split_ifs with hxy
        · have hs := hsum4 x hx
          rcases hLpos with hL | hL
          · have hw0 : w r₁ (x r₁) = 0 := intervalWeight_eq_zero (by omega)
            rw [Finset.prod_eq_zero (Finset.mem_univ r₁) hw0, mul_zero]
          · have hw0 : w r₂ (x r₂) = 0 := intervalWeight_eq_zero (by omega)
            rw [Finset.prod_eq_zero (Finset.mem_univ r₂) hw0, mul_zero]
        · rfl
      rw [h0, mul_zero]; exact mul_nonneg (hMnn _ _) (hMnn _ _)
    · -- Now `L r₁ = 0 ∧ L r₂ = 0` (and `1 ≤ U r₁`, `1 ≤ U r₂`)!
      have hL1 : L r₁ = 0 := by omega
      have hL2 : L r₂ = 0 := by omega
      by_cases hU1 : 2 ≤ U r₁
      · apply h_replace_r1 0 i₂ 0 j₂ hi hj
        intro x hx hcor _
        have hs := hsum4 x hx
        have hxr1 : x r₁ ≤ 2 := by rcases hcor with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        exact intervalWeight_eq_one (by omega)
      · by_cases hU2 : 2 ≤ U r₂
        · apply h_replace_r2 0 i₂ 0 j₂ hi hj
          intro x hx hcor _
          have hs := hsum4 x hx
          have hxr2 : x r₂ ≤ 2 := by rcases hcor with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          exact intervalWeight_eq_one (by omega)
        · -- `U r₁ = 1` and `U r₂ = 1`: then `M 0 0 = 0` (since `x r₁ + x r₂ = 3 > 2`)!
          have h00 : M 0 0 = 0 := by
            apply Finset.sum_eq_zero; intro x hx
            split_ifs with hxy
            · have hs := hsum4 x hx
              by_cases h1 : x r₁ ≤ 1
              · have hw0 : w r₂ (x r₂) = 0 := intervalWeight_eq_zero (by omega)
                rw [Finset.prod_eq_zero (Finset.mem_univ r₂) hw0, mul_zero]
              · have hw0 : w r₁ (x r₁) = 0 := intervalWeight_eq_zero (by omega)
                rw [Finset.prod_eq_zero (Finset.mem_univ r₁) hw0, mul_zero]
            · rfl
          rw [h00, zero_mul]; exact mul_nonneg (hMnn _ _) (hMnn _ _)
  · -- Subcase 2: `i₂ = 1 ∧ j₂ = 1` (Minor #5: `(0,0)-(1,1)`).
    have hi2_1 : i₂ = 1 := by omega
    have hj2_1 : j₂ = 1 := by omega
    subst hi2_1; subst hj2_1
    by_cases hL1pos : 1 ≤ L r₁
    · by_cases hL2pos : 1 ≤ L r₂
      · -- Both `L r₁ ≥ 1` and `L r₂ ≥ 1`: then `M 1 1 = 0` (since `x r₁ + x r₂ = 1 < 2`)!
        have h11 : M 1 1 = 0 := by
          apply Finset.sum_eq_zero; intro x hx
          split_ifs with hxy
          · have hs := hsum4 x hx
            by_cases h1 : x r₁ = 0
            · have hw0 : w r₁ (x r₁) = 0 := intervalWeight_eq_zero (by omega)
              rw [Finset.prod_eq_zero (Finset.mem_univ r₁) hw0, mul_zero]
            · have hw0 : w r₂ (x r₂) = 0 := intervalWeight_eq_zero (by omega)
              rw [Finset.prod_eq_zero (Finset.mem_univ r₂) hw0, mul_zero]
          · rfl
        rw [h11, mul_zero]; exact mul_nonneg (hMnn _ _) (hMnn _ _)
      · apply h_replace_r2 0 1 0 1 (Nat.zero_le 1) (Nat.zero_le 1)
        intro x hx hcor hw1_ne
        have hs := hsum4 x hx
        have hxr1_ge1 : 1 ≤ x r₁ := by
          by_contra hlt; push Not at hlt
          exact hw1_ne (intervalWeight_eq_zero (by omega))
        have hxr2 : x r₂ ≤ 1 := by rcases hcor with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        exact intervalWeight_eq_one (by omega)
    · by_cases hL2pos : 1 ≤ L r₂
      · apply h_replace_r1 0 1 0 1 (Nat.zero_le 1) (Nat.zero_le 1)
        intro x hx hcor hw2_ne
        have hs := hsum4 x hx
        have hxr2_ge1 : 1 ≤ x r₂ := by
          by_contra hlt; push Not at hlt
          exact hw2_ne (intervalWeight_eq_zero (by omega))
        have hxr1 : x r₁ ≤ 1 := by rcases hcor with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        exact intervalWeight_eq_one (by omega)
      · -- Both `L r₁ = 0` and `L r₂ = 0` (and `U r₁ ≥ 1, U r₂ ≥ 1`)!
        by_cases hU1 : 2 ≤ U r₁
        · apply h_replace_r1 0 1 0 1 (Nat.zero_le 1) (Nat.zero_le 1)
          intro x hx hcor _
          have hs := hsum4 x hx
          have hxr1 : x r₁ ≤ 2 := by rcases hcor with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          exact intervalWeight_eq_one (by omega)
        · by_cases hU2 : 2 ≤ U r₂
          · apply h_replace_r2 0 1 0 1 (Nat.zero_le 1) (Nat.zero_le 1)
            intro x hx hcor _
            have hs := hsum4 x hx
            have hxr2 : x r₂ ≤ 2 := by rcases hcor with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
            exact intervalWeight_eq_one (by omega)
          · -- `U r₁ = 1` and `U r₂ = 1`: `M 0 0 = 0`!
            have h00 : M 0 0 = 0 := by
              apply Finset.sum_eq_zero; intro x hx
              split_ifs with hxy
              · have hs := hsum4 x hx
                by_cases h1 : x r₁ ≤ 1
                · have hw0 : w r₂ (x r₂) = 0 := intervalWeight_eq_zero (by omega)
                  rw [Finset.prod_eq_zero (Finset.mem_univ r₂) hw0, mul_zero]
                · have hw0 : w r₁ (x r₁) = 0 := intervalWeight_eq_zero (by omega)
                  rw [Finset.prod_eq_zero (Finset.mem_univ r₁) hw0, mul_zero]
              · rfl
            rw [h00, zero_mul]; exact mul_nonneg (hMnn _ _) (hMnn _ _)

/-- **Unconditional 4-Block Simultaneous Arbitrary-Interval Full CNA for Degree `d = 3` (Tensor Form)**:
Wires `tensor_deg3_4block_interval_rr2` directly into `count_law_NA_of_rr2` (`CoupConjectures.lean`). -/
theorem tensor_deg3_4block_simultaneous_interval_cna
    (T : SymTensor 3 4) (hRS : RealStable T) (hnn : ∀ a, 0 ≤ T.coeff a)
    (L U : Fin 4 → ℕ)
    (I J : Finset (Fin 4)) (hIJ : Disjoint I J)
    (f g : Counts 4 → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts 3
      (fun x => tensorCountLaw T x * ∏ r : Fin 4, intervalWeight (L r) (U r) (x r)) f g := by
  let C : (Counts 4 → ℝ) → Prop := fun ν =>
    ∃ L' U' : Fin 4 → ℕ, ν = fun x =>
      tensorCountLaw T x * ∏ r : Fin 4, intervalWeight (L' r) (U' r) (x r)
  apply count_law_NA_of_rr2 C _ _ _ _ ⟨L, U, rfl⟩ I J hIJ f g hf hg
  · rintro _ ⟨L', U', rfl⟩ x _
    exact mul_nonneg
      (Finset.sum_nonneg fun a _ => by split_ifs; exact hnn a; exact le_rfl)
      (Finset.prod_nonneg fun r _ => (isPF2Seq_interval (L' r) (U' r)).1 _)
  · -- Closure under threshold pinning `decide (t.val < x j₀) = b` (intersections of intervals are intervals!)
    rintro _ ⟨L', U', rfl⟩ j₀ t b
    cases b with
    | false =>
      refine ⟨L', Function.update U' j₀ (min (U' j₀) t.val), ?_⟩
      funext x
      have hpin : (if decide (t.val < x j₀) = false then
            tensorCountLaw T x * ∏ r : Fin 4, intervalWeight (L' r) (U' r) (x r) else 0) =
          tensorCountLaw T x * ∏ r : Fin 4,
            intervalWeight (L' r) (Function.update U' j₀ (min (U' j₀) t.val) r) (x r) := by
        by_cases hle : x j₀ ≤ t.val
        · have hf_dec : decide (t.val < x j₀) = false := decide_eq_false (by omega)
          simp only [hf_dec, ↓reduceIte]
          congr 1; refine Finset.prod_congr rfl fun r _ => ?_
          by_cases hr : r = j₀
          · subst hr; simp only [Function.update_self]
            by_cases h : L' r ≤ x r ∧ x r ≤ U' r
            · rw [intervalWeight_eq_one h, intervalWeight_eq_one ⟨h.1, le_min h.2 hle⟩]
            · rw [intervalWeight_eq_zero h,
                intervalWeight_eq_zero (fun ⟨a, b⟩ => h ⟨a, le_trans b (min_le_left _ _)⟩)]
          · simp [Function.update_of_ne hr]
        · have ht_dec : decide (t.val < x j₀) = true := decide_eq_true (by omega)
          simp only [ht_dec, Bool.true_eq_false, ↓reduceIte]
          symm
          have hw0 : intervalWeight (L' j₀) (Function.update U' j₀ (min (U' j₀) t.val) j₀) (x j₀) = 0 := by
            simp only [Function.update_self]
            exact intervalWeight_eq_zero fun ⟨_, hb⟩ => by
              have := le_trans hb (min_le_right _ _); omega
          rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hw0, mul_zero]
      exact hpin
    | true =>
      refine ⟨Function.update L' j₀ (max (L' j₀) (t.val + 1)), U', ?_⟩
      funext x
      have hpin : (if decide (t.val < x j₀) = true then
            tensorCountLaw T x * ∏ r : Fin 4, intervalWeight (L' r) (U' r) (x r) else 0) =
          tensorCountLaw T x * ∏ r : Fin 4,
            intervalWeight (Function.update L' j₀ (max (L' j₀) (t.val + 1)) r) (U' r) (x r) := by
        by_cases hgt : t.val < x j₀
        · have ht_dec : decide (t.val < x j₀) = true := decide_eq_true hgt
          simp only [ht_dec, ↓reduceIte]
          congr 1; refine Finset.prod_congr rfl fun r _ => ?_
          by_cases hr : r = j₀
          · subst hr; simp only [Function.update_self]
            by_cases h : L' r ≤ x r ∧ x r ≤ U' r
            · rw [intervalWeight_eq_one h, intervalWeight_eq_one ⟨max_le h.1 (by omega), h.2⟩]
            · rw [intervalWeight_eq_zero h,
                intervalWeight_eq_zero (fun ⟨a, b⟩ => h ⟨le_trans (le_max_left _ _) a, b⟩)]
          · simp [Function.update_of_ne hr]
        · have hf_dec : decide (t.val < x j₀) = false := decide_eq_false hgt
          simp only [hf_dec, Bool.false_eq_true, ↓reduceIte]
          symm
          have hw0 : intervalWeight (Function.update L' j₀ (max (L' j₀) (t.val + 1)) j₀) (U' j₀) (x j₀) = 0 := by
            simp only [Function.update_self]
            exact intervalWeight_eq_zero fun ⟨ha, _⟩ => by
              have := le_trans (le_max_right _ _) ha; omega
          rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hw0, mul_zero]
      exact hpin
  · rintro _ ⟨L', U', rfl⟩ u v huv
    exact tensor_deg3_4block_interval_rr2 T hRS hnn u v huv L' U'

/-- **Unconditional 4-Block Simultaneous Arbitrary-Interval Full CNA for ALL Degree-3
Homogeneous Strongly Rayleigh Measures (`stronglyRayleigh_deg3_4block_simultaneous_interval_cna`)**:
Breaks through the `n = 3` (`k = 1`) barrier of PR #203 to `n = 4` (`k = 2`) for every degree-3
homogeneous Strongly Rayleigh measure (determinantal and non-determinantal alike, e.g. SEP). -/
theorem stronglyRayleigh_deg3_4block_simultaneous_interval_cna {N : ℕ}
    (μ : Finset (Fin N) → ℝ) (hSR : IsHomogeneousSR 3 μ) (block : Fin N → Fin 4)
    (L U : Fin 4 → ℕ)
    (I J : Finset (Fin 4)) (hIJ : Disjoint I J)
    (f g : Counts 4 → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts 3
      (fun x => srBlockLaw 3 μ ∅ (fun _ => 1) block x *
        ∏ r : Fin 4, intervalWeight (L r) (U r) (x r)) f g := by
  obtain ⟨T, hRS, hnn, hlaw⟩ := srBlockLaw_tensor_encoding (d := 3) μ hSR block
  have hfac : (0 : ℝ) < (Nat.factorial 3 : ℝ) := by positivity
  have ht := tensor_deg3_4block_simultaneous_interval_cna T hRS hnn L U I J hIJ f g hf hg
  have hlaw_w : ∀ x, tensorCountLaw T x * ∏ r : Fin 4, intervalWeight (L r) (U r) (x r) =
      (Nat.factorial 3 : ℝ) * (srBlockLaw 3 μ ∅ (fun _ => 1) block x *
        ∏ r : Fin 4, intervalWeight (L r) (U r) (x r)) := fun x => by
    rw [hlaw x]; ring
  unfold negCovCounts at ht ⊢
  simp only [hlaw_w, mul_assoc, ← Finset.mul_sum] at ht
  have hsq : 0 < (Nat.factorial 3 : ℝ) * (Nat.factorial 3 : ℝ) := mul_pos hfac hfac
  have h1 : ((Nat.factorial 3 : ℝ) * (Nat.factorial 3 : ℝ)) *
      ((∑ x ∈ validCounts 3 4, srBlockLaw 3 μ ∅ (fun _ => 1) block x *
          ((∏ r : Fin 4, intervalWeight (L r) (U r) (x r)) * (f x * g x))) *
        (∑ x ∈ validCounts 3 4, srBlockLaw 3 μ ∅ (fun _ => 1) block x *
          ∏ r : Fin 4, intervalWeight (L r) (U r) (x r))) ≤
      ((Nat.factorial 3 : ℝ) * (Nat.factorial 3 : ℝ)) *
      ((∑ x ∈ validCounts 3 4, srBlockLaw 3 μ ∅ (fun _ => 1) block x *
          ((∏ r : Fin 4, intervalWeight (L r) (U r) (x r)) * f x)) *
        (∑ x ∈ validCounts 3 4, srBlockLaw 3 μ ∅ (fun _ => 1) block x *
          ((∏ r : Fin 4, intervalWeight (L r) (U r) (x r)) * g x))) := by
    linarith
  have h2 := le_of_mul_le_mul_left h1 hsq
  simpa only [mul_assoc] using h2

end IntervalUrns.StronglyRayleighMultiInterval
