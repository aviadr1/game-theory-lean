import research.IntervalUrns.StronglyRayleighIntervalReport

/-!
# Applications of the Grand Unified `PF₂` & Arbitrary-Interval Strongly Rayleigh Theorem

This module builds four major pillars on top of `StronglyRayleighIntervalReport.lean` (PR #196)
and `StronglyRayleighGlobalCNA.lean` (PR #193):

1. **General `PF₂` Block-Count CNA, First-Order Stochastic Dominance, and Closure Corollaries**:
   - `stronglyRayleigh_pf2_block_cna`: full monotone-function negative covariance for ANY
     `IsPF2Seq` weight `wr` (not just intervals!) on any homogeneous Strongly Rayleigh measure.
   - `stronglyRayleigh_pf2_stoch_dom` & `stronglyRayleigh_interval_stoch_dom`: first-order
     stochastic dominance `E[g(|T ∩ V|) | |T ∩ U| = i₂, L ≤ |T ∩ R| ≤ U] ≤ E[g(|T ∩ V|) | |T ∩ U| = i₁, L ≤ |T ∩ R| ≤ U]`
     for all `i₁ ≤ i₂` and all monotone `g : ℕ → ℝ`.
   - `sep_interval_stoch_dom`, `externalField_interval_block_cna`, `prod_interval_block_cna`.

2. **Determinantal / Linear Matroid / Uniform Spanning Tree Bridge (`detGram_isHomogeneousSR`)**:
   - Self-contained Cauchy–Binet identity `cauchyBinet_diag`:
     `det (B * diagonal z * Bᵀ) = ∑ T ∈ univ.powersetCard d, (det (B.submatrix id (e_T)))^2 * ∏ k ∈ T, z k`.
   - `detGram_isHomogeneousSR`: every `d × N` real matrix `B` with a nonsingular `d × d` minor
     induces a homogeneous Strongly Rayleigh measure `detGramMeasure B T = (det B_{:, T})²`
     (covering all projection DPPs, linear matroids, and uniform spanning trees via Kirchhoff's
     Matrix-Tree Theorem).
   - `detGram_pf2_block_cna`, `detGram_interval_block_cna`, `detGram_interval_stoch_dom`.

3. **Schoenberg / Karlin–Proschan Discrete `PF₂` Convolution Closure & All-`m` Simultaneous
   Arbitrary-Interval Theorem for Weighted `k`-Subsets / Conditional Bernoulli (Competing Urns)**:
   - `isPF2Seq_mul`: pointwise product preserves `IsPF2Seq`.
   - `isPF2Seq_conv`: discrete convolution `(a * b)(n) = ∑ k ∈ range (n + 1), a k * b (n - k)`
     preserves `IsPF2Seq` (15-line `2 × 2` Cauchy–Binet proof!).
   - `elemSym_isPF2Seq`: elementary symmetric polynomials `k ↦ ∑ S ∈ B.powersetCard k, ∏ i ∈ S, w i`
     are `IsPF2Seq` for all `w ≥ 0` (by induction via `isPF2Seq_backward_step`).
   - `weightedSubset_multi_pf2_global_rr2`, `weightedSubset_multi_interval_block_cna`,
     `weightedSubset_multi_interval_stoch_dom`: for EVERY weighted `k`-subset / conditional
     Bernoulli measure of size `d` on `{0, 1}^N` and **ARBITRARILY MANY (`m ≥ 1`) DISJOINT BLOCKS**
     `R₁, …, Rₘ` with **SIMULTANEOUS ARBITRARY INTERVAL REPORTS** `Lᵣ ≤ |T ∩ Rᵣ| ≤ Uᵣ`
     (or arbitrary `PF₂` weights `wᵣ`), global all-pairs `RR₂`, full block-count CNA, and
     first-order stochastic dominance hold unconditionally!
-/

open scoped Matrix BigOperators
open IntervalUrns.RealStablePolyaSchur
open IntervalUrns.StronglyRayleighLowerCutoff
open IntervalUrns.StronglyRayleighGlobalCNA
open IntervalUrns.StronglyRayleighIntervalReport

namespace IntervalUrns.StronglyRayleighApplicationsPF2

/-! ## Part 1: General `PF₂` Block-Count CNA, Stochastic Dominance & Closure Corollaries -/

/-- **General `PF₂` Block-Count CNA for Homogeneous Strongly Rayleigh Measures**:
For ANY homogeneous Strongly Rayleigh measure `μ` of size `d`, ANY pairwise disjoint blocks
`U, V, R, S`, ANY `IsPF2Seq` weight `wr`, and ANY monotone `f, g : ℕ → ℝ`,
`Cov(f(|T ∩ U|), g(|T ∩ V|) | wr(|T ∩ R|)) ≤ 0`. -/
theorem stronglyRayleigh_pf2_block_cna {N d : ℕ} (μ : Finset (Fin N) → ℝ)
    (hSR : IsHomogeneousSR d μ)
    (U V R S : Finset (Fin N))
    (hUV : Disjoint U V) (hUR : Disjoint U R) (hUS : Disjoint U S)
    (hVR : Disjoint V R) (hVS : Disjoint V S) (hRS : Disjoint R S)
    {wr : ℕ → ℝ} (hwr : IsPF2Seq wr)
    (f g : ℕ → ℝ) (hf : Monotone f) (hg : Monotone g) :
    let wS : Finset (Fin N) → ℝ := fun T =>
      if T ⊆ U ∪ V ∪ R ∪ S then wr (T ∩ R).card else 0
    let P := (Finset.univ : Finset (Fin N)).powersetCard d
    (∑ T ∈ P, μ T * wS T) * (∑ T ∈ P, μ T * wS T * f (T ∩ U).card * g (T ∩ V).card) ≤
    (∑ T ∈ P, μ T * wS T * f (T ∩ U).card) * (∑ T ∈ P, μ T * wS T * g (T ∩ V).card) := by
  intro wS P
  let M (i j : ℕ) : ℝ := ∑ T ∈ P,
    if (T ∩ U).card = i ∧ (T ∩ V).card = j then μ T * wS T else 0
  have hrr2 : ∀ i₁ i₂ j₁ j₂, i₁ ≤ i₂ → j₁ ≤ j₂ → M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁ :=
    fun i₁ i₂ j₁ j₂ hi hj =>
      stronglyRayleigh_pf2_block_rr2 μ hSR U V R S hUV hUR hUS hVR hVS hRS hwr hi hj
  have hsum_gen : ∀ (φ : ℕ → ℕ → ℝ),
      (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), M i j * φ i j) =
      ∑ T ∈ P, μ T * wS T * φ (T ∩ U).card (T ∩ V).card := by
    intro φ
    calc ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), M i j * φ i j
        = ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), ∑ T ∈ P,
            (if (T ∩ U).card = i ∧ (T ∩ V).card = j then μ T * wS T * φ i j else 0) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
      _ = ∑ T ∈ P, ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
            (if (T ∩ U).card = i ∧ (T ∩ V).card = j then μ T * wS T * φ i j else 0) :=
          (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
      _ = ∑ T ∈ P, μ T * wS T * φ (T ∩ U).card (T ∩ V).card := by
          refine Finset.sum_congr rfl fun T hT => ?_
          have hTcard : T.card = d := (Finset.mem_powersetCard.mp hT).2
          have hU_lt : (T ∩ U).card ∈ Finset.range (d + 1) :=
            Finset.mem_range.mpr (Nat.lt_succ_of_le (hTcard ▸ Finset.card_le_card Finset.inter_subset_left))
          have hV_lt : (T ∩ V).card ∈ Finset.range (d + 1) :=
            Finset.mem_range.mpr (Nat.lt_succ_of_le (hTcard ▸ Finset.card_le_card Finset.inter_subset_left))
          rw [Finset.sum_eq_single (T ∩ U).card]
          · rw [Finset.sum_eq_single (T ∩ V).card]
            · simp
            · intro j _ hne; simp [Ne.symm hne]
            · intro h; exact absurd hV_lt h
          · intro i _ hne; refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hne]
          · intro h; exact absurd hU_lt h
  have hcov := rr2_implies_neg_cov d M hrr2 f g hf hg
  have h0 := hsum_gen (fun _ _ => 1)
  have hf' := hsum_gen (fun i _ => f i)
  have hg' := hsum_gen (fun _ j => g j)
  have hfg := hsum_gen (fun i j => f i * g j)
  simp only [mul_one] at h0
  have hfg' : (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), M i j * f i * g j) =
      ∑ T ∈ P, μ T * wS T * f (T ∩ U).card * g (T ∩ V).card := by
    calc _ = ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), M i j * (f i * g j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ T ∈ P, μ T * wS T * (f (T ∩ U).card * g (T ∩ V).card) := hfg
      _ = ∑ T ∈ P, μ T * wS T * f (T ∩ U).card * g (T ∩ V).card :=
          Finset.sum_congr rfl fun T _ => by ring
  rw [h0, hf', hg', hfg'] at hcov
  exact hcov

/-- **General `PF₂` First-Order Stochastic Dominance for Homogeneous Strongly Rayleigh Measures**:
For ANY homogeneous Strongly Rayleigh measure `μ`, ANY `IsPF2Seq` weight `wr`, ANY `i₁ ≤ i₂`,
and ANY nondecreasing `g : ℕ → ℝ`,
`E[g(|T ∩ V|) | |T ∩ U| = i₂, wr(|T ∩ R|)] ≤ E[g(|T ∩ V|) | |T ∩ U| = i₁, wr(|T ∩ R|)]`
(cleared of denominators). -/
theorem stronglyRayleigh_pf2_stoch_dom {N d : ℕ} (μ : Finset (Fin N) → ℝ)
    (hSR : IsHomogeneousSR d μ)
    (U V R S : Finset (Fin N))
    (hUV : Disjoint U V) (hUR : Disjoint U R) (hUS : Disjoint U S)
    (hVR : Disjoint V R) (hVS : Disjoint V S) (hRS : Disjoint R S)
    {wr : ℕ → ℝ} (hwr : IsPF2Seq wr)
    {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) (g : ℕ → ℝ) (hg : Monotone g) :
    let wS : Finset (Fin N) → ℝ := fun T =>
      if T ⊆ U ∪ V ∪ R ∪ S then wr (T ∩ R).card else 0
    let P := (Finset.univ : Finset (Fin N)).powersetCard d
    (∑ T ∈ P, if (T ∩ U).card = i₁ then μ T * wS T else 0) *
      (∑ T ∈ P, if (T ∩ U).card = i₂ then μ T * wS T * g (T ∩ V).card else 0) ≤
    (∑ T ∈ P, if (T ∩ U).card = i₂ then μ T * wS T else 0) *
      (∑ T ∈ P, if (T ∩ U).card = i₁ then μ T * wS T * g (T ∩ V).card else 0) := by
  intro wS P
  let M (i j : ℕ) : ℝ := ∑ T ∈ P,
    if (T ∩ U).card = i ∧ (T ∩ V).card = j then μ T * wS T else 0
  have hrr2 : ∀ a₁ a₂ b₁ b₂, a₁ ≤ a₂ → b₁ ≤ b₂ → M a₁ b₁ * M a₂ b₂ ≤ M a₁ b₂ * M a₂ b₁ :=
    fun a₁ a₂ b₁ b₂ ha hb =>
      stronglyRayleigh_pf2_block_rr2 μ hSR U V R S hUV hUR hUS hVR hVS hRS hwr ha hb
  have hrow : ∀ (i : ℕ) (φ : ℕ → ℝ),
      (∑ j ∈ Finset.range (d + 1), M i j * φ j) =
      ∑ T ∈ P, if (T ∩ U).card = i then μ T * wS T * φ (T ∩ V).card else 0 := by
    intro i φ
    calc ∑ j ∈ Finset.range (d + 1), M i j * φ j
        = ∑ j ∈ Finset.range (d + 1), ∑ T ∈ P,
            if (T ∩ U).card = i ∧ (T ∩ V).card = j then μ T * wS T * φ j else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
      _ = ∑ T ∈ P, ∑ j ∈ Finset.range (d + 1),
            if (T ∩ U).card = i ∧ (T ∩ V).card = j then μ T * wS T * φ j else 0 := Finset.sum_comm
      _ = ∑ T ∈ P, if (T ∩ U).card = i then μ T * wS T * φ (T ∩ V).card else 0 := by
          refine Finset.sum_congr rfl fun T hT => ?_
          by_cases hU : (T ∩ U).card = i
          · simp only [hU, true_and, ↓reduceIte]
            have hTcard : T.card = d := (Finset.mem_powersetCard.mp hT).2
            have hV_lt : (T ∩ V).card ∈ Finset.range (d + 1) :=
              Finset.mem_range.mpr (Nat.lt_succ_of_le (hTcard ▸ Finset.card_le_card Finset.inter_subset_left))
            rw [Finset.sum_eq_single (T ∩ V).card]
            · simp
            · intro j _ hne; simp [Ne.symm hne]
            · intro h; exact absurd hV_lt h
          · simp only [hU, false_and, ↓reduceIte, Finset.sum_const_zero]
  have hsd := rr2_implies_stoch_dom d M hrr2 hi g hg
  have h1 := hrow i₁ (fun _ => 1)
  have h2 := hrow i₂ (fun _ => 1)
  have h1g := hrow i₁ g
  have h2g := hrow i₂ g
  simp only [mul_one] at h1 h2
  rw [h1, h2, h1g, h2g] at hsd
  exact hsd

/-- **Arbitrary-Interval First-Order Stochastic Dominance for Homogeneous Strongly Rayleigh Measures**:
Specializes `stronglyRayleigh_pf2_stoch_dom` to ANY interval report `L ≤ |T ∩ R| ≤ U_hi`. -/
theorem stronglyRayleigh_interval_stoch_dom {N d : ℕ} (μ : Finset (Fin N) → ℝ)
    (hSR : IsHomogeneousSR d μ)
    (U V R S : Finset (Fin N))
    (hUV : Disjoint U V) (hUR : Disjoint U R) (hUS : Disjoint U S)
    (hVR : Disjoint V R) (hVS : Disjoint V S) (hRS : Disjoint R S)
    (L U_hi : ℕ) {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) (g : ℕ → ℝ) (hg : Monotone g) :
    let wS : Finset (Fin N) → ℝ := fun T =>
      if T ⊆ U ∪ V ∪ R ∪ S ∧ L ≤ (T ∩ R).card ∧ (T ∩ R).card ≤ U_hi then 1 else 0
    let P := (Finset.univ : Finset (Fin N)).powersetCard d
    (∑ T ∈ P, if (T ∩ U).card = i₁ then μ T * wS T else 0) *
      (∑ T ∈ P, if (T ∩ U).card = i₂ then μ T * wS T * g (T ∩ V).card else 0) ≤
    (∑ T ∈ P, if (T ∩ U).card = i₂ then μ T * wS T else 0) *
      (∑ T ∈ P, if (T ∩ U).card = i₁ then μ T * wS T * g (T ∩ V).card else 0) := by
  intro wS P
  have h := stronglyRayleigh_pf2_stoch_dom μ hSR U V R S hUV hUR hUS hVR hVS hRS
    (isPF2Seq_interval L U_hi) hi g hg
  have hw_eq : ∀ T : Finset (Fin N),
      (if T ⊆ U ∪ V ∪ R ∪ S then (if L ≤ (T ∩ R).card ∧ (T ∩ R).card ≤ U_hi then (1 : ℝ) else 0) else 0) =
      wS T := by
    intro T; dsimp only [wS]; split_ifs <;> tauto
  simpa only [hw_eq] using h

/-- **Symmetric Exclusion Process (SEP) Arbitrary-Interval Stochastic Dominance**. -/
theorem sep_interval_stoch_dom {N d : ℕ} (T₀ : Finset (Fin N)) (hT₀ : T₀.card = d)
    (steps : List (Fin N × Fin N × ℝ)) (hsteps : ∀ s ∈ steps, 0 ≤ s.2.2 ∧ s.2.2 ≤ 1)
    (U V R S : Finset (Fin N))
    (hUV : Disjoint U V) (hUR : Disjoint U R) (hUS : Disjoint U S)
    (hVR : Disjoint V R) (hVS : Disjoint V S) (hRS : Disjoint R S)
    (L U_hi : ℕ) {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) (g : ℕ → ℝ) (hg : Monotone g) :
    let μ := sepChain steps (fun T => if T = T₀ then 1 else 0)
    let wS : Finset (Fin N) → ℝ := fun T =>
      if T ⊆ U ∪ V ∪ R ∪ S ∧ L ≤ (T ∩ R).card ∧ (T ∩ R).card ≤ U_hi then 1 else 0
    let P := (Finset.univ : Finset (Fin N)).powersetCard d
    (∑ T ∈ P, if (T ∩ U).card = i₁ then μ T * wS T else 0) *
      (∑ T ∈ P, if (T ∩ U).card = i₂ then μ T * wS T * g (T ∩ V).card else 0) ≤
    (∑ T ∈ P, if (T ∩ U).card = i₂ then μ T * wS T else 0) *
      (∑ T ∈ P, if (T ∩ U).card = i₁ then μ T * wS T * g (T ∩ V).card else 0) :=
  stronglyRayleigh_interval_stoch_dom _
    (sepChain_preserves_isHomogeneousSR steps hsteps _ (singleton_isHomogeneousSR T₀ hT₀))
    U V R S hUV hUR hUS hVR hVS hRS L U_hi hi g hg

/-- **External-Field Tilted Homogeneous Strongly Rayleigh Arbitrary-Interval Block-Count CNA**. -/
theorem externalField_interval_block_cna {N d : ℕ} (μ : Finset (Fin N) → ℝ)
    (hSR : IsHomogeneousSR d μ) (w : Fin N → ℝ) (hw : ∀ i, 0 < w i)
    (U V R S : Finset (Fin N))
    (hUV : Disjoint U V) (hUR : Disjoint U R) (hUS : Disjoint U S)
    (hVR : Disjoint V R) (hVS : Disjoint V S) (hRS : Disjoint R S)
    (L U_hi : ℕ) (f g : ℕ → ℝ) (hf : Monotone f) (hg : Monotone g) :
    let μ' : Finset (Fin N) → ℝ := fun T => μ T * ∏ i ∈ T, w i
    let wS : Finset (Fin N) → ℝ := fun T =>
      if T ⊆ U ∪ V ∪ R ∪ S ∧ L ≤ (T ∩ R).card ∧ (T ∩ R).card ≤ U_hi then 1 else 0
    let P := (Finset.univ : Finset (Fin N)).powersetCard d
    (∑ T ∈ P, μ' T * wS T) * (∑ T ∈ P, μ' T * wS T * f (T ∩ U).card * g (T ∩ V).card) ≤
    (∑ T ∈ P, μ' T * wS T * f (T ∩ U).card) * (∑ T ∈ P, μ' T * wS T * g (T ∩ V).card) :=
  stronglyRayleigh_interval_block_cna _ (externalField_isHomogeneousSR μ hSR w hw)
    U V R S hUV hUR hUS hVR hVS hRS L U_hi f g hf hg

/-! ## Part 2: Determinantal / Linear Matroid / Spanning Tree Bridge (`detGram_isHomogeneousSR`) -/

/-- The Gram determinantal measure `detGramMeasure B T = (det B_{:, T})²` associated to any
`d × N` real matrix `B` (covering linear matroids, projection DPPs, and uniform spanning trees). -/
noncomputable def detGramMeasure {d N : ℕ} (B : Matrix (Fin d) (Fin N) ℝ)
    (T : Finset (Fin N)) : ℝ :=
  if hT : T.card = d then
    ((B.submatrix id (fun r => (T.orderIsoOfFin hT r : Fin N))).det) ^ 2
  else 0

/-- **Cauchy–Binet Formula for `det (B * diagonal z * Bᵀ)`** over `ℂ`:
`det (B * diagonal z * Bᵀ) = ∑ T ∈ univ.powersetCard d, (det B_{:, T})² * ∏ k ∈ T, z k`. -/
lemma cauchyBinet_diag {d N : ℕ} (B : Matrix (Fin d) (Fin N) ℂ) (z : Fin N → ℂ) :
    (B * Matrix.diagonal z * Bᵀ).det =
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
        (if hT : T.card = d then
          ((B.submatrix id (fun r => (T.orderIsoOfFin hT r : Fin N))).det) ^ 2 * ∏ k ∈ T, z k
        else 0) := by
  have hentry : ∀ i j : Fin d,
      (B * Matrix.diagonal z * Bᵀ) i j = ∑ k : Fin N, B i k * z k * B j k := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
    trans ∑ k : Fin N, (∑ l : Fin N, B i l * if l = k then z l else 0) * B j k
    · rfl
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [hlk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [Matrix.det_apply]
  have hsmul : ∀ (σ : Equiv.Perm (Fin d)) (x : ℂ),
      Equiv.Perm.sign σ • x = ((Equiv.Perm.sign σ : ℤ) : ℂ) * x := fun σ x => by
    rw [Units.smul_def, zsmul_eq_mul]
  simp_rw [hsmul]
  have hexp :
      (∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : Fin d, (B * Matrix.diagonal z * Bᵀ) (σ i) i) =
      ∑ f : Fin d → Fin N,
        (∏ i : Fin d, z (f i) * B i (f i)) * (B.submatrix id f).det := by
    calc ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ i : Fin d, (B * Matrix.diagonal z * Bᵀ) (σ i) i
        = ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ i : Fin d, ∑ k : Fin N, B (σ i) k * z k * B i k := by
          refine Finset.sum_congr rfl fun σ _ => by
            congr 1; exact Finset.prod_congr rfl fun i _ => hentry (σ i) i
      _ = ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∑ f : Fin d → Fin N, ∏ i : Fin d, (B (σ i) (f i) * z (f i) * B i (f i)) := by
          refine Finset.sum_congr rfl fun σ _ => by
            congr 1; exact Fintype.prod_sum (fun i k => B (σ i) k * z k * B i k)
      _ = ∑ f : Fin d → Fin N, ∑ σ : Equiv.Perm (Fin d),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin d, (B (σ i) (f i) * z (f i) * B i (f i)) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ f : Fin d → Fin N,
            (∏ i : Fin d, z (f i) * B i (f i)) * (B.submatrix id f).det := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Matrix.det_apply]; simp_rw [hsmul]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp only [Matrix.submatrix_apply, id_eq]
          have hprod : (∏ i : Fin d, (B (σ i) (f i) * z (f i) * B i (f i))) =
              (∏ i : Fin d, z (f i) * B i (f i)) * (∏ i : Fin d, B (σ i) (f i)) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun i _ => by ring
          rw [hprod]; ring
  rw [hexp]
  -- Non-injective `f` have duplicate columns, so `(B.submatrix id f).det = 0`.
  have hnoninj : ∀ f : Fin d → Fin N, ¬Function.Injective f →
      (B.submatrix id f).det = 0 := by
    intro f hni
    rw [Function.Injective] at hni; push Not at hni
    rcases hni with ⟨i, j, hfeq, hne⟩
    exact Matrix.det_zero_of_column_eq hne (fun r => by simp [hfeq])
  -- Partition injective `f` by their image `T = Finset.univ.image f ∈ powersetCard d`.
  have hsplit :
      (∑ f : Fin d → Fin N, (∏ i : Fin d, z (f i) * B i (f i)) * (B.submatrix id f).det) =
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
        ∑ f : Fin d → Fin N,
          if Finset.univ.image f = T then
            (∏ i : Fin d, z (f i) * B i (f i)) * (B.submatrix id f).det
          else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hinj : Function.Injective f
    · have hcard : (Finset.univ.image f).card = d := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hmem : Finset.univ.image f ∈ (Finset.univ : Finset (Fin N)).powersetCard d :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
      rw [Finset.sum_eq_single (Finset.univ.image f)]
      · simp
      · intro T _ hne; simp [Ne.symm hne]
      · intro h; exact absurd hmem h
    · rw [hnoninj f hinj, mul_zero]
      exact (Finset.sum_eq_zero fun T _ => by simp).symm
  rw [hsplit]
  refine Finset.sum_congr rfl fun T hTmem => ?_
  have hT : T.card = d := (Finset.mem_powersetCard.mp hTmem).2
  simp only [hT, ↓reduceDIte]
  let e : Fin d → Fin N := fun r => (T.orderIsoOfFin hT r : Fin N)
  have he_inj : Function.Injective e := fun r₁ r₂ h =>
    (T.orderIsoOfFin hT).injective (Subtype.ext h)
  have he_img : Finset.univ.image e = T := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, e]
    constructor
    · rintro ⟨r, rfl⟩; exact (T.orderIsoOfFin hT r).2
    · intro hx; exact ⟨(T.orderIsoOfFin hT).symm ⟨x, hx⟩, by simp⟩
  -- Every `f` with `univ.image f = T` is uniquely of the form `e ∘ τ` for `τ : Equiv.Perm (Fin d)`.
  have hbij :
      (∑ f : Fin d → Fin N,
        if Finset.univ.image f = T then
          (∏ i : Fin d, z (f i) * B i (f i)) * (B.submatrix id f).det
        else 0) =
      ∑ τ : Equiv.Perm (Fin d),
        (∏ i : Fin d, z (e (τ i)) * B i (e (τ i))) * (B.submatrix id (e ∘ τ)).det := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun f hf => ?_) ?_ ?_ ?_ ?_
    · -- Construct `τ : Equiv.Perm (Fin d)` from `f` with `univ.image f = T`.
      have hfT : Finset.univ.image f = T := (Finset.mem_filter.mp hf).2
      have hfinj : Function.Injective f := by
        intro a b hab
        exact Finset.card_image_iff.mp (by rw [hfT, hT, Finset.card_univ, Fintype.card_fin])
          (Finset.mem_univ a) (Finset.mem_univ b) hab
      have hf_mem : ∀ i : Fin d, f i ∈ T := fun i => hfT ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
      let g : Fin d → Fin d := fun i => (T.orderIsoOfFin hT).symm ⟨f i, hf_mem i⟩
      have hginj : Function.Injective g := fun i j hij => by
        have h1 := congrArg (fun x => (T.orderIsoOfFin hT x : Fin N)) hij
        simp only [g, OrderIso.apply_symm_apply] at h1
        exact hfinj h1
      exact Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
    · intro _ _; exact Finset.mem_univ _
    · intro f₁ hf₁ f₂ hf₂ heq
      funext i
      have h1 := congrArg (fun τ : Equiv.Perm (Fin d) => (T.orderIsoOfFin hT (τ i) : Fin N)) heq
      simp only [Equiv.ofBijective_apply, OrderIso.apply_symm_apply] at h1
      exact h1
    · intro τ _
      refine ⟨e ∘ τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        constructor
        · rintro ⟨i, rfl⟩; exact (T.orderIsoOfFin hT (τ i)).2
        · intro hx
          refine ⟨τ.symm ((T.orderIsoOfFin hT).symm ⟨x, hx⟩), ?_⟩
          simp only [e, Equiv.apply_symm_apply]
          exact congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply ⟨x, hx⟩)
      · ext i
        simp only [Equiv.ofBijective_apply, Function.comp_apply, e, Subtype.coe_eta,
          OrderIso.symm_apply_apply]
    · intro f hf
      have harg : ∀ i : Fin d,
          (T.orderIsoOfFin hT ((T.orderIsoOfFin hT).symm
            ⟨f i, (Finset.mem_filter.mp hf).2 ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)⟩) : Fin N) = f i :=
        fun i => congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply _)
      have hfun : (e ∘ _) = f := funext fun i => by
        simp only [Function.comp_apply, e]; exact harg i
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        simp only [Equiv.ofBijective_apply, e, harg i]
      · exact congrArg (fun g => (B.submatrix id g).det) hfun.symm
  rw [hbij]
  -- Now `(B.submatrix id (e ∘ τ)).det = sign τ * (B.submatrix id e).det` and
  -- `∏ i, z (e (τ i)) = ∏ k ∈ T, z k`.
  have hprod_z : ∀ τ : Equiv.Perm (Fin d), (∏ i : Fin d, z (e (τ i))) = ∏ k ∈ T, z k := by
    intro τ
    calc (∏ i : Fin d, z (e (τ i)))
        = ∏ i : Fin d, z (e i) := Equiv.prod_comp τ (fun i => z (e i))
      _ = ∏ k ∈ Finset.univ.image e, z k := (Finset.prod_image (fun a _ b _ h => he_inj h)).symm
      _ = ∏ k ∈ T, z k := by rw [he_img]
  have hdet_τ : ∀ τ : Equiv.Perm (Fin d),
      (B.submatrix id (e ∘ τ)).det = ((Equiv.Perm.sign τ : ℤ) : ℂ) * (B.submatrix id e).det := by
    intro τ
    have hsub : B.submatrix id (e ∘ τ) = (B.submatrix id e).submatrix id τ := rfl
    rw [hsub, Matrix.det_permute']
  have hsum_τ :
      (∑ τ : Equiv.Perm (Fin d),
        (∏ i : Fin d, z (e (τ i)) * B i (e (τ i))) * (B.submatrix id (e ∘ τ)).det) =
      (B.submatrix id e).det ^ 2 * ∏ k ∈ T, z k := by
    calc ∑ τ : Equiv.Perm (Fin d),
            (∏ i : Fin d, z (e (τ i)) * B i (e (τ i))) * (B.submatrix id (e ∘ τ)).det
        = ∑ τ : Equiv.Perm (Fin d),
            (((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ i : Fin d, B i (e (τ i))) *
              ((B.submatrix id e).det * ∏ k ∈ T, z k) := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Finset.prod_mul_distrib, hprod_z τ, hdet_τ τ]; ring
      _ = (∑ τ : Equiv.Perm (Fin d), ((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ i : Fin d, B i (e (τ i))) *
            ((B.submatrix id e).det * ∏ k ∈ T, z k) := (Finset.sum_mul _ _ _).symm
      _ = (B.submatrix id e).det * ((B.submatrix id e).det * ∏ k ∈ T, z k) := by
          congr 1
          rw [← Matrix.det_transpose, Matrix.det_apply]; simp_rw [hsmul]
          refine Finset.sum_congr rfl fun τ _ => ?_
          simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      _ = (B.submatrix id e).det ^ 2 * ∏ k ∈ T, z k := by ring
  exact hsum_τ

/-- **Every Real Gram Determinantal Measure Is Homogeneous Strongly Rayleigh (`detGram_isHomogeneousSR`)**:
For EVERY `d × N` real matrix `B` with at least one nonsingular `d × d` submatrix (covering
all linear matroids, projection DPPs, and uniform spanning trees via Kirchhoff's Matrix-Tree
Theorem), `detGramMeasure B` satisfies `IsHomogeneousSR d (detGramMeasure B)`. -/
theorem detGram_isHomogeneousSR {d N : ℕ} (B : Matrix (Fin d) (Fin N) ℝ)
    (hfull : ∃ (T₀ : Finset (Fin N)) (hT₀ : T₀.card = d),
      (B.submatrix id (fun r => (T₀.orderIsoOfFin hT₀ r : Fin N))).det ≠ 0) :
    IsHomogeneousSR d (detGramMeasure B) := by
  refine ⟨fun T _ => by
    dsimp only [detGramMeasure]; split_ifs
    · exact sq_nonneg _
    · exact le_rfl, ?_⟩
  intro z hz
  unfold srPoly
  let BC : Matrix (Fin d) (Fin N) ℂ := B.map (algebraMap ℝ ℂ)
  -- Show the generating polynomial equals `det (BC * diagonal z * BCᵀ)`.
  have hgen_eq :
      (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
        ((detGramMeasure B T : ℝ) : ℂ) * ∏ i ∈ T, z i) =
      (BC * Matrix.diagonal z * BCᵀ).det := by
    rw [cauchyBinet_diag BC z]
    refine Finset.sum_congr rfl fun T hTmem => ?_
    have hT : T.card = d := (Finset.mem_powersetCard.mp hTmem).2
    simp only [detGramMeasure, hT, ↓reduceDIte]
    have hdet_map :
        (BC.submatrix id (fun r => (T.orderIsoOfFin hT r : Fin N))).det =
        (((B.submatrix id (fun r => (T.orderIsoOfFin hT r : Fin N))).det : ℝ) : ℂ) := by
      exact (RingHom.map_det (algebraMap ℝ ℂ)
        (B.submatrix id (fun r => (T.orderIsoOfFin hT r : Fin N)))).symm
    rw [hdet_map]; push_cast; ring
  rw [hgen_eq]
  -- Prove `(BC * diagonal z * BCᵀ).det ≠ 0` via the positive-definite imaginary part!
  intro hdet0
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  -- Compute `Im (∑ i, star (v i) * ((BC * diagonal z * BCᵀ) *ᵥ v) i) = 0`.
  have hquad0 : (∑ i : Fin d, starRingEnd ℂ (v i) * ((BC * Matrix.diagonal z * BCᵀ) *ᵥ v) i) = 0 := by
    rw [hv_mul]; simp
  have hquad_eq :
      (∑ i : Fin d, starRingEnd ℂ (v i) * ((BC * Matrix.diagonal z * BCᵀ) *ᵥ v) i) =
      ∑ k : Fin N, z k * ((Complex.normSq (∑ i : Fin d, ((B i k : ℝ) : ℂ) * v i) : ℝ) : ℂ) := by
    have hmul : ∀ i : Fin d,
        ((BC * Matrix.diagonal z * BCᵀ) *ᵥ v) i =
        ∑ k : Fin N, ((B i k : ℝ) : ℂ) * z k * (∑ j : Fin d, ((B j k : ℝ) : ℂ) * v j) := by
      intro i
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.transpose_apply, BC, Matrix.map_apply, Complex.coe_algebraMap]
      have h1 : ∀ j : Fin d,
          (∑ k : Fin N, (∑ l : Fin N, ((B i l : ℝ) : ℂ) * if l = k then z l else 0) * ((B j k : ℝ) : ℂ)) * v j =
          ∑ k : Fin N, ((B i k : ℝ) : ℂ) * z k * (((B j k : ℝ) : ℂ) * v j) := by
        intro j
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single k]
        · simp; ring
        · intro l _ hlk; simp [hlk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hmul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    let w : ℂ := ∑ i : Fin d, ((B i k : ℝ) : ℂ) * v i
    have hstar : starRingEnd ℂ w = ∑ i : Fin d, ((B i k : ℝ) : ℂ) * starRingEnd ℂ (v i) := by
      simp only [w, map_sum, map_mul, Complex.conj_ofReal]
    have hnorm : ((Complex.normSq w : ℝ) : ℂ) = starRingEnd ℂ w * w := by
      rw [mul_comm, Complex.mul_conj]
    rw [hnorm, hstar, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [w]
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hquad_eq] at hquad0
  have him0 : (∑ k : Fin N, (z k).im * Complex.normSq (∑ i : Fin d, ((B i k : ℝ) : ℂ) * v i)) = 0 := by
    have h := congrArg Complex.im hquad0
    simp only [Complex.zero_im, Complex.im_sum] at h
    convert h using 2 with k _
    simp [Complex.mul_im]
  -- Every term in `him0` is `≥ 0`, and `(z k).im > 0`, so every `∑ i, B i k * v i = 0`.
  have hall0 : ∀ k : Fin N, (∑ i : Fin d, ((B i k : ℝ) : ℂ) * v i) = 0 := by
    intro k
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        0 ≤ (z j).im * Complex.normSq (∑ i : Fin d, ((B i j : ℝ) : ℂ) * v i) :=
      fun j _ => mul_nonneg (le_of_lt (hz j)) (Complex.normSq_nonneg _)
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp him0 k (Finset.mem_univ k)
    rcases mul_eq_zero.mp hk0 with him_eq | hns_eq
    · exact absurd him_eq (ne_of_gt (hz k))
    · exact Complex.normSq_eq_zero.mp hns_eq
  -- Restrict to the nonsingular `d × d` submatrix `T₀`: `(B_{:, T₀})ᵀ v = 0`, contradicting `v ≠ 0`!
  rcases hfull with ⟨T₀, hT₀, hdetT₀⟩
  let S₀ : Matrix (Fin d) (Fin d) ℂ :=
    (B.submatrix id (fun r => (T₀.orderIsoOfFin hT₀ r : Fin N))).map (algebraMap ℝ ℂ)
  have hS₀_det : S₀ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]
    have hmap : S₀.det =
        (((B.submatrix id (fun r => (T₀.orderIsoOfFin hT₀ r : Fin N))).det : ℝ) : ℂ) :=
      (RingHom.map_det (algebraMap ℝ ℂ)
        (B.submatrix id (fun r => (T₀.orderIsoOfFin hT₀ r : Fin N)))).symm
    rw [hmap]
    exact Complex.ofReal_ne_zero.mpr hdetT₀
  have hS₀_mul : S₀ᵀ *ᵥ v = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, S₀,
      Matrix.map_apply, Matrix.submatrix_apply, id_eq, Complex.coe_algebraMap]
    exact hall0 (T₀.orderIsoOfFin hT₀ r : Fin N)
  exact hS₀_det (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hS₀_mul⟩)

/-- **Corollary (Determinantal / Linear Matroid / Spanning Tree Arbitrary-Interval Block-Count CNA)**:
For EVERY `d × N` real matrix `B` with a nonsingular `d × d` minor, EVERY disjoint partition
`U, V, R, S`, EVERY arbitrary interval report `L ≤ |T ∩ R| ≤ U_hi`, and ALL monotone `f, g : ℕ → ℝ`,
full block-count CNA holds! -/
theorem detGram_interval_block_cna {d N : ℕ} (B : Matrix (Fin d) (Fin N) ℝ)
    (hfull : ∃ (T₀ : Finset (Fin N)) (hT₀ : T₀.card = d),
      (B.submatrix id (fun r => (T₀.orderIsoOfFin hT₀ r : Fin N))).det ≠ 0)
    (U V R S : Finset (Fin N))
    (hUV : Disjoint U V) (hUR : Disjoint U R) (hUS : Disjoint U S)
    (hVR : Disjoint V R) (hVS : Disjoint V S) (hRS : Disjoint R S)
    (L U_hi : ℕ) (f g : ℕ → ℝ) (hf : Monotone f) (hg : Monotone g) :
    let μ := detGramMeasure B
    let wS : Finset (Fin N) → ℝ := fun T =>
      if T ⊆ U ∪ V ∪ R ∪ S ∧ L ≤ (T ∩ R).card ∧ (T ∩ R).card ≤ U_hi then 1 else 0
    let P := (Finset.univ : Finset (Fin N)).powersetCard d
    (∑ T ∈ P, μ T * wS T) * (∑ T ∈ P, μ T * wS T * f (T ∩ U).card * g (T ∩ V).card) ≤
    (∑ T ∈ P, μ T * wS T * f (T ∩ U).card) * (∑ T ∈ P, μ T * wS T * g (T ∩ V).card) :=
  stronglyRayleigh_interval_block_cna (detGramMeasure B) (detGram_isHomogeneousSR B hfull)
    U V R S hUV hUR hUS hVR hVS hRS L U_hi f g hf hg

/-- **Corollary (Determinantal / Linear Matroid / Spanning Tree Arbitrary-Interval Stochastic Dominance)**. -/
theorem detGram_interval_stoch_dom {d N : ℕ} (B : Matrix (Fin d) (Fin N) ℝ)
    (hfull : ∃ (T₀ : Finset (Fin N)) (hT₀ : T₀.card = d),
      (B.submatrix id (fun r => (T₀.orderIsoOfFin hT₀ r : Fin N))).det ≠ 0)
    (U V R S : Finset (Fin N))
    (hUV : Disjoint U V) (hUR : Disjoint U R) (hUS : Disjoint U S)
    (hVR : Disjoint V R) (hVS : Disjoint V S) (hRS : Disjoint R S)
    (L U_hi : ℕ) {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) (g : ℕ → ℝ) (hg : Monotone g) :
    let μ := detGramMeasure B
    let wS : Finset (Fin N) → ℝ := fun T =>
      if T ⊆ U ∪ V ∪ R ∪ S ∧ L ≤ (T ∩ R).card ∧ (T ∩ R).card ≤ U_hi then 1 else 0
    let P := (Finset.univ : Finset (Fin N)).powersetCard d
    (∑ T ∈ P, if (T ∩ U).card = i₁ then μ T * wS T else 0) *
      (∑ T ∈ P, if (T ∩ U).card = i₂ then μ T * wS T * g (T ∩ V).card else 0) ≤
    (∑ T ∈ P, if (T ∩ U).card = i₂ then μ T * wS T else 0) *
      (∑ T ∈ P, if (T ∩ U).card = i₁ then μ T * wS T * g (T ∩ V).card else 0) :=
  stronglyRayleigh_interval_stoch_dom (detGramMeasure B) (detGram_isHomogeneousSR B hfull)
    U V R S hUV hUR hUS hVR hVS hRS L U_hi hi g hg

/-! ## Part 3: Discrete `PF₂` Convolution Closure & All-`m` Simultaneous Arbitrary-Interval Theorem -/

/-- Pointwise product of two `PF₂` sequences is `PF₂`. -/
lemma isPF2Seq_mul {a b : ℕ → ℝ} (ha : IsPF2Seq a) (hb : IsPF2Seq b) :
    IsPF2Seq (fun k => a k * b k) := by
  refine ⟨fun k => mul_nonneg (ha.1 k) (hb.1 k), fun i j m hij => ?_⟩
  have h1 := ha.2 i j m hij
  have h2 := hb.2 i j m hij
  have ha0 : 0 ≤ a i * a (j + m) := mul_nonneg (ha.1 i) (ha.1 (j + m))
  have hb0 : 0 ≤ b (i + m) * b j := mul_nonneg (hb.1 (i + m)) (hb.1 j)
  nlinarith

/-- Indicator of `{0}` (unit for discrete convolution) is `PF₂`. -/
lemma isPF2Seq_delta0 : IsPF2Seq (fun k => if k = 0 then (1 : ℝ) else 0) := by
  have h := isPF2Seq_interval 0 0
  refine ⟨fun k => by have := h.1 k; simpa using this, fun i j m hij => ?_⟩
  have := h.2 i j m hij
  simpa using this

/-- Discrete convolution `(pf2Conv a b) n = ∑ k ∈ Finset.range (n + 1), a k * b (n - k)`. -/
def pf2Conv (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), a k * b (n - k)

/-- Zero-extended version `extZ a : ℤ → ℝ` of `a : ℕ → ℝ` (returns `0` on negative integers). -/
def extZ (a : ℕ → ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then a k.toNat else 0

lemma extZ_pf2 {a : ℕ → ℝ} (ha : IsPF2Seq a) {p q d : ℤ} (hpq : p ≤ q) (hd : 0 ≤ d) :
    extZ a p * extZ a (q + d) ≤ extZ a (p + d) * extZ a q := by
  dsimp only [extZ]
  split_ifs with h1 h2 h3 h4 h5 h6
  · have hle : p.toNat ≤ q.toNat := by omega
    have hpd : (p + d).toNat = p.toNat + d.toNat := by omega
    have hqd : (q + d).toNat = q.toNat + d.toNat := by omega
    rw [hpd, hqd]; exact ha.2 p.toNat q.toNat d.toNat hle
  all_goals first | omega | (nlinarith [ha.1 p.toNat, ha.1 q.toNat, ha.1 (p + d).toNat, ha.1 (q + d).toNat])

/-- **Schoenberg / Karlin–Proschan Discrete Convolution Closure of `PF₂`**:
If `a, b : ℕ → ℝ` are `IsPF2Seq`, then their discrete convolution `pf2Conv a b` is `IsPF2Seq`!
Proved cleanly via the `2 × 2` Cauchy–Binet Toeplitz minor identity. -/
theorem isPF2Seq_conv {a b : ℕ → ℝ} (ha : IsPF2Seq a) (hb : IsPF2Seq b) :
    IsPF2Seq (pf2Conv a b) := by
  refine ⟨fun n => Finset.sum_nonneg fun k _ => mul_nonneg (ha.1 k) (hb.1 (n - k)),
    fun i j m hij => ?_⟩
  let N := j + m + 1
  -- Rewrite `pf2Conv a b n` as `∑ r ∈ range N, extZ a (n - r) * extZ b r` for `n ≤ j + m`.
  have hconv_eq : ∀ n ≤ j + m,
      pf2Conv a b n = ∑ r ∈ Finset.range N, extZ a ((n : ℤ) - (r : ℤ)) * extZ b (r : ℤ) := by
    intro n hn
    dsimp only [pf2Conv]
    -- Reverse index `k ↦ n - k` in `range (n + 1)`.
    have hrev : (∑ k ∈ Finset.range (n + 1), a k * b (n - k)) =
        ∑ r ∈ Finset.range (n + 1), a (n - r) * b r := by
      refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
      · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega
      · intro r hr
        refine ⟨n - r, Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega), ?_⟩
        have := Finset.mem_range.mp hr; omega
      · intro k hk
        have := Finset.mem_range.mp hk
        have : n - (n - k) = k := by omega
        rw [this]
    rw [hrev]
    calc (∑ r ∈ Finset.range (n + 1), a (n - r) * b r)
        = ∑ r ∈ Finset.range (n + 1), extZ a ((n : ℤ) - (r : ℤ)) * extZ b (r : ℤ) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr_le : r ≤ n := by have := Finset.mem_range.mp hr; omega
          have hnn1 : 0 ≤ (n : ℤ) - (r : ℤ) := by omega
          have hnn2 : 0 ≤ (r : ℤ) := by omega
          have hto : ((n : ℤ) - (r : ℤ)).toNat = n - r := by omega
          simp only [extZ, hnn1, hnn2, ↓reduceIte, hto, Int.toNat_natCast]
      _ = ∑ r ∈ Finset.range N, extZ a ((n : ℤ) - (r : ℤ)) * extZ b (r : ℤ) := by
          refine Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ N)) fun r hr hnot => ?_
          have hr_gt : n < r := by simp only [Finset.mem_range] at hr hnot; omega
          have hneg : ¬ (0 ≤ (n : ℤ) - (r : ℤ)) := by omega
          simp only [extZ, hneg, ↓reduceIte, zero_mul]
  -- Also shift `b` by `m` for `pf2Conv a b i` and `pf2Conv a b j`:
  -- `pf2Conv a b (p - m) = ∑ r ∈ range N, extZ a (p - r) * extZ b (r - m)`.
  have hconv_shift : ∀ n ≤ j,
      pf2Conv a b n = ∑ r ∈ Finset.range N, extZ a ((n : ℤ) + (m : ℤ) - (r : ℤ)) * extZ b ((r : ℤ) - (m : ℤ)) := by
    intro n hn
    rw [hconv_eq n (by omega)]
    have hsub1 :
        (∑ r ∈ Finset.range N, extZ a ((n : ℤ) - (r : ℤ)) * extZ b (r : ℤ)) =
        ∑ r ∈ Finset.range (n + 1), extZ a ((n : ℤ) - (r : ℤ)) * extZ b (r : ℤ) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ N)) fun r hr hnot => ?_
      have hr_gt : n < r := by simp only [Finset.mem_range] at hr hnot; omega
      have hneg : ¬ (0 ≤ (n : ℤ) - (r : ℤ)) := by omega
      simp only [extZ, hneg, ↓reduceIte, zero_mul]
    rw [hsub1]
    symm
    refine Finset.sum_bij_ne_zero (fun r _ _ => r - m) ?_ ?_ ?_ ?_
    · intro r _ hne
      have hr1 : m ≤ r := by
        by_contra hlt
        have hneg : ¬ (0 ≤ (r : ℤ) - (m : ℤ)) := by omega
        exact hne (by simp only [extZ, hneg, ↓reduceIte, mul_zero])
      have hr2 : r ≤ n + m := by
        by_contra hgt
        have hneg : ¬ (0 ≤ (n : ℤ) + (m : ℤ) - (r : ℤ)) := by omega
        exact hne (by simp only [extZ, hneg, ↓reduceIte, zero_mul])
      exact Finset.mem_range.mpr (by omega)
    · intro r₁ _ hne₁ r₂ _ hne₂ heq
      have h1 : m ≤ r₁ := by
        by_contra hlt
        have hneg : ¬ (0 ≤ (r₁ : ℤ) - (m : ℤ)) := by omega
        exact hne₁ (by simp only [extZ, hneg, ↓reduceIte, mul_zero])
      have h2 : m ≤ r₂ := by
        by_contra hlt
        have hneg : ¬ (0 ≤ (r₂ : ℤ) - (m : ℤ)) := by omega
        exact hne₂ (by simp only [extZ, hneg, ↓reduceIte, mul_zero])
      omega
    · intro r hr hne
      refine ⟨r + m, Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega), ?_, by omega⟩
      have h1 : (n : ℤ) + (m : ℤ) - ((r + m : ℕ) : ℤ) = (n : ℤ) - (r : ℤ) := by push_cast; ring
      have h2 : ((r + m : ℕ) : ℤ) - (m : ℤ) = (r : ℤ) := by push_cast; ring
      rw [h1, h2]; exact hne
    · intro r _ hne
      have h1 : m ≤ r := by
        by_contra hlt
        have hneg : ¬ (0 ≤ (r : ℤ) - (m : ℤ)) := by omega
        exact hne (by simp only [extZ, hneg, ↓reduceIte, mul_zero])
      have h2 : (n : ℤ) - ((r - m : ℕ) : ℤ) = (n : ℤ) + (m : ℤ) - (r : ℤ) := by omega
      have h3 : ((r - m : ℕ) : ℤ) = (r : ℤ) - (m : ℤ) := by omega
      rw [h2, h3]
  -- Define `A0 r = extZ a (i + m - r)`, `A1 r = extZ a (j + m - r)`,
  -- `B0 r = extZ b r`, `B1 r = extZ b (r - m)`.
  let A0 (r : ℕ) : ℝ := extZ a ((i : ℤ) + (m : ℤ) - (r : ℤ))
  let A1 (r : ℕ) : ℝ := extZ a ((j : ℤ) + (m : ℤ) - (r : ℤ))
  let B0 (r : ℕ) : ℝ := extZ b (r : ℤ)
  let B1 (r : ℕ) : ℝ := extZ b ((r : ℤ) - (m : ℤ))
  have hc_im : pf2Conv a b (i + m) = ∑ r ∈ Finset.range N, A0 r * B0 r := by
    rw [hconv_eq (i + m) (by omega)]
    exact Finset.sum_congr rfl fun r _ => by simp [A0, B0]
  have hc_jm : pf2Conv a b (j + m) = ∑ r ∈ Finset.range N, A1 r * B0 r := by
    rw [hconv_eq (j + m) (by omega)]
    exact Finset.sum_congr rfl fun r _ => by simp [A1, B0]
  have hc_i : pf2Conv a b i = ∑ r ∈ Finset.range N, A0 r * B1 r := hconv_shift i (by omega)
  have hc_j : pf2Conv a b j = ∑ r ∈ Finset.range N, A1 r * B1 r := hconv_shift j le_rfl
  rw [hc_im, hc_jm, hc_i, hc_j]
  -- 2×2 Cauchy–Binet identity:
  -- `2 * ((∑ A0 B0)(∑ A1 B1) - (∑ A0 B1)(∑ A1 B0)) = ∑ r, ∑ s, (A0 r A1 s - A0 s A1 r)(B0 r B1 s - B0 s B1 r)`.
  have hcb :
      2 * ((∑ r ∈ Finset.range N, A0 r * B0 r) * (∑ s ∈ Finset.range N, A1 s * B1 s) -
           (∑ r ∈ Finset.range N, A0 r * B1 r) * (∑ s ∈ Finset.range N, A1 s * B0 s)) =
      ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
        (A0 r * A1 s - A0 s * A1 r) * (B0 r * B1 s - B0 s * B1 r) := by
    have hexp1 :
        (∑ r ∈ Finset.range N, A0 r * B0 r) * (∑ s ∈ Finset.range N, A1 s * B1 s) =
        ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, A0 r * B0 r * A1 s * B1 s := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    have hexp2 :
        (∑ r ∈ Finset.range N, A0 r * B1 r) * (∑ s ∈ Finset.range N, A1 s * B0 s) =
        ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, A0 r * B1 r * A1 s * B0 s := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    have hsym :
        (∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, (A0 r * B0 r * A1 s * B1 s - A0 r * B1 r * A1 s * B0 s)) =
        ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, (A0 s * B0 s * A1 r * B1 r - A0 s * B1 s * A1 r * B0 r) :=
      Finset.sum_comm
    rw [hexp1, hexp2]
    have hsub :
        (∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, A0 r * B0 r * A1 s * B1 s) -
        (∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, A0 r * B1 r * A1 s * B0 s) =
        ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
          (A0 r * B0 r * A1 s * B1 s - A0 r * B1 r * A1 s * B0 s) := by
      simp_rw [← Finset.sum_sub_distrib]
    rw [hsub]
    calc 2 * (∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
            (A0 r * B0 r * A1 s * B1 s - A0 r * B1 r * A1 s * B0 s))
        = (∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
            (A0 r * B0 r * A1 s * B1 s - A0 r * B1 r * A1 s * B0 s)) +
          (∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
            (A0 s * B0 s * A1 r * B1 r - A0 s * B1 s * A1 r * B0 r)) := by
          rw [two_mul]
          exact congrArg (fun x => _ + x) hsym
      _ = ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
            (A0 r * A1 s - A0 s * A1 r) * (B0 r * B1 s - B0 s * B1 r) := by
          simp_rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  -- Every summand `(A0 r * A1 s - A0 s * A1 r) * (B0 r * B1 s - B0 s * B1 r)` is `≥ 0`!
  have hterm_nn : ∀ r s : ℕ, 0 ≤ (A0 r * A1 s - A0 s * A1 r) * (B0 r * B1 s - B0 s * B1 r) := by
    intro r s
    have hle_case : ∀ u v : ℕ, u ≤ v →
        0 ≤ A0 u * A1 v - A0 v * A1 u ∧ 0 ≤ B0 u * B1 v - B0 v * B1 u := by
      intro u v huv
      constructor
      · have h := extZ_pf2 ha (p := (i + m : ℤ) - (v : ℤ)) (q := (j + m : ℤ) - (v : ℤ))
          (d := (v : ℤ) - (u : ℤ)) (by omega) (by omega)
        have h1 : ((i + m : ℤ) - (v : ℤ)) + ((v : ℤ) - (u : ℤ)) = (i + m : ℤ) - (u : ℤ) := by ring
        have h2 : ((j + m : ℤ) - (v : ℤ)) + ((v : ℤ) - (u : ℤ)) = (j + m : ℤ) - (u : ℤ) := by ring
        rw [h1, h2] at h
        dsimp only [A0, A1]; linarith
      · have h := extZ_pf2 hb (p := (u : ℤ) - (m : ℤ)) (q := (v : ℤ) - (m : ℤ))
          (d := (m : ℤ)) (by omega) (by omega)
        have h1 : ((u : ℤ) - (m : ℤ)) + (m : ℤ) = (u : ℤ) := by ring
        have h2 : ((v : ℤ) - (m : ℤ)) + (m : ℤ) = (v : ℤ) := by ring
        rw [h1, h2] at h
        dsimp only [B0, B1]; linarith
    rcases le_total r s with hrs | hsr
    · obtain ⟨hA, hB⟩ := hle_case r s hrs
      exact mul_nonneg hA hB
    · obtain ⟨hA, hB⟩ := hle_case s r hsr
      nlinarith
  have hsum_nn : 0 ≤ ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
      (A0 r * A1 s - A0 s * A1 r) * (B0 r * B1 s - B0 s * B1 r) :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => hterm_nn r s
  linarith

/-- Elementary symmetric polynomial sequence `elemSym w B k = ∑ S ∈ B.powersetCard k, ∏ i ∈ S, w i`. -/
def elemSym {N : ℕ} (w : Fin N → ℝ) (B : Finset (Fin N)) (k : ℕ) : ℝ :=
  ∑ S ∈ B.powersetCard k, ∏ i ∈ S, w i

/-- **Newton's `PF₂` Inequality for Elementary Symmetric Polynomials**:
For ANY nonnegative weights `w : Fin N → ℝ` and ANY finite set `B : Finset (Fin N)`,
`k ↦ elemSym w B k` is `IsPF2Seq`! -/
lemma elemSym_isPF2Seq {N : ℕ} (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i) (B : Finset (Fin N)) :
    IsPF2Seq (elemSym w B) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    have heq : elemSym w ∅ = fun k => if k = 0 then (1 : ℝ) else 0 := by
      funext k
      cases k with
      | zero => simp [elemSym]
      | succ k =>
        simp only [elemSym, Nat.succ_ne_zero, ↓reduceIte]
        exact Finset.sum_eq_zero fun t ht => by
          have := (Finset.mem_powersetCard.mp ht).1
          have hcard := (Finset.mem_powersetCard.mp ht).2
          rw [Finset.subset_empty.mp this] at hcard; simp at hcard
    rw [heq]; exact isPF2Seq_delta0
  | @insert a s ha ih =>
    have hstep : elemSym w (insert a s) =
        fun k => 1 * elemSym w s k + w a * (if k = 0 then 0 else elemSym w s (k - 1)) := by
      funext k
      cases k with
      | zero => simp [elemSym]
      | succ k =>
        simp only [one_mul, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        dsimp only [elemSym]
        rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
        · congr 1
          rw [Finset.sum_image, Finset.mul_sum]
          · refine Finset.sum_congr rfl fun t ht => ?_
            have hat : a ∉ t := fun h => ha ((Finset.mem_powersetCard.mp ht).1 h)
            rw [Finset.prod_insert hat]
          · intro t₁ ht₁ t₂ ht₂ heq
            have h1 : a ∉ t₁ := fun h => ha ((Finset.mem_powersetCard.mp ht₁).1 h)
            have h2 : a ∉ t₂ := fun h => ha ((Finset.mem_powersetCard.mp ht₂).1 h)
            have := congrArg (fun u => Finset.erase u a) heq
            simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
        · rw [Finset.disjoint_left]
          intro t ht1 ht2
          rw [Finset.mem_image] at ht2
          rcases ht2 with ⟨u, _, rfl⟩
          exact ha ((Finset.mem_powersetCard.mp ht1).1 (Finset.mem_insert_self a u))
    rw [hstep]
    exact isPF2Seq_backward_step ih zero_le_one (hw a)

/-- Iterated convolution of a list of sequences `ℕ → ℝ`. -/
def listConv : List (ℕ → ℝ) → ℕ → ℝ
  | [] => fun k => if k = 0 then 1 else 0
  | f :: fs => pf2Conv f (listConv fs)

lemma isPF2Seq_listConv (L : List (ℕ → ℝ)) (hL : ∀ f ∈ L, IsPF2Seq f) :
    IsPF2Seq (listConv L) := by
  induction L with
  | nil => exact isPF2Seq_delta0
  | cons f fs ih =>
    exact isPF2Seq_conv (hL f (by simp)) (ih fun g hg => hL g (by simp [hg]))

/-- Helper: decomposing `∑ T ∈ (A ∪ B).powersetCard n` for disjoint `A, B` into convolution! -/
lemma sum_powersetCard_union_disjoint {N : ℕ} {A B : Finset (Fin N)} (hAB : Disjoint A B)
    (n : ℕ) (fA fB : Finset (Fin N) → ℝ) :
    (∑ T ∈ (A ∪ B).powersetCard n, fA (T ∩ A) * fB (T ∩ B)) =
    pf2Conv (fun k => ∑ S ∈ A.powersetCard k, fA S) (fun k => ∑ S ∈ B.powersetCard k, fB S) n := by
  classical
  dsimp only [pf2Conv]
  -- Group `T ∈ (A ∪ B).powersetCard n` by `k = (T ∩ A).card`.
  have hgroup :
      (∑ T ∈ (A ∪ B).powersetCard n, fA (T ∩ A) * fB (T ∩ B)) =
      ∑ k ∈ Finset.range (n + 1),
        ∑ T ∈ (A ∪ B).powersetCard n,
          if (T ∩ A).card = k then fA (T ∩ A) * fB (T ∩ B) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTcard : T.card = n := (Finset.mem_powersetCard.mp hT).2
    have hk : (T ∩ A).card ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hTcard ▸ Finset.card_le_card Finset.inter_subset_left))
    rw [Finset.sum_eq_single (T ∩ A).card]
    · simp
    · intro k _ hne; simp [Ne.symm hne]
    · intro h; exact absurd hk h
  rw [hgroup]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Finset.sum_filter, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun T _ => (T ∩ A, T ∩ B)) ?_ ?_ ?_ ?_
  · intro T hT
    have hTmem := (Finset.mem_filter.mp hT).1
    have hTk : (T ∩ A).card = k := (Finset.mem_filter.mp hT).2
    have hTsub : T ⊆ A ∪ B := (Finset.mem_powersetCard.mp hTmem).1
    have hTcard : T.card = n := (Finset.mem_powersetCard.mp hTmem).2
    have hdisj : Disjoint (T ∩ A) (T ∩ B) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hAB
    have hunion : (T ∩ A) ∪ (T ∩ B) = T := by
      rw [← Finset.inter_union_distrib_left]; exact Finset.inter_eq_left.mpr hTsub
    have hcardB : (T ∩ B).card = n - k := by
      have := Finset.card_union_of_disjoint hdisj
      rw [hunion, hTcard, hTk] at this; omega
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hTk⟩,
       Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hcardB⟩⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    have hsub₁ : T₁ ⊆ A ∪ B := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT₁).1).1
    have hsub₂ : T₂ ⊆ A ∪ B := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT₂).1).1
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only at h1 h2
    calc T₁ = T₁ ∩ (A ∪ B) := (Finset.inter_eq_left.mpr hsub₁).symm
      _ = (T₁ ∩ A) ∪ (T₁ ∩ B) := Finset.inter_union_distrib_left T₁ A B
      _ = (T₂ ∩ A) ∪ (T₂ ∩ B) := by rw [h1, h2]
      _ = T₂ ∩ (A ∪ B) := (Finset.inter_union_distrib_left T₂ A B).symm
      _ = T₂ := Finset.inter_eq_left.mpr hsub₂
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_powersetCard.mp hp1 with ⟨h1sub, h1card⟩
    rcases Finset.mem_powersetCard.mp hp2 with ⟨h2sub, h2card⟩
    have hdisj : Disjoint p.1 p.2 := Disjoint.mono h1sub h2sub hAB
    have hint1 : (p.1 ∪ p.2) ∩ A = p.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h1sub,
          Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left h2sub hAB.symm),
          Finset.union_empty]
    have hint2 : (p.1 ∪ p.2) ∩ B = p.2 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h2sub,
          Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left h1sub hAB),
          Finset.empty_union]
    refine ⟨p.1 ∪ p.2, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact Finset.union_subset (h1sub.trans Finset.subset_union_left)
        (h2sub.trans Finset.subset_union_right)
    · rw [Finset.card_union_of_disjoint hdisj, h1card, h2card]; omega
    · rw [hint1, h1card]
    · exact Prod.ext hint1 hint2
  · intro T _; rfl

/-- Multi-block factorization for weighted `k`-subsets over a list of pairwise disjoint blocks! -/
lemma weightedSubset_list_conv {N : ℕ} (w : Fin N → ℝ) :
    ∀ (Rs : List (Finset (Fin N))) (ws : List (ℕ → ℝ)),
      Rs.length = ws.length →
      Rs.Pairwise Disjoint →
      ∀ n : ℕ,
        (∑ T ∈ (Rs.foldr (fun a b : Finset (Fin N) => a ∪ b) ∅).powersetCard n,
          (∏ i ∈ T, w i) * (List.zipWith (fun R wr => wr (T ∩ R).card) Rs ws).prod) =
        listConv (List.zipWith (fun R wr => fun k => elemSym w R k * wr k) Rs ws) n := by
  classical
  intro Rs
  induction Rs with
  | nil =>
    intro ws hlen _ n
    cases ws with
    | nil =>
      cases n with
      | zero => simp [listConv]
      | succ n =>
        simp only [List.foldr_nil]
        exact Finset.sum_eq_zero fun t ht => by
          have hsub := (Finset.mem_powersetCard.mp ht).1
          have hcard := (Finset.mem_powersetCard.mp ht).2
          rw [Finset.subset_empty.mp hsub] at hcard; simp at hcard
    | cons _ _ => simp at hlen
  | cons R Rs' ih =>
    intro ws hlen hpw n
    cases ws with
    | nil => simp at hlen
    | cons wr ws' =>
      have hlen' : Rs'.length = ws'.length := by simpa using hlen
      have hpw' : Rs'.Pairwise Disjoint := (List.pairwise_cons.mp hpw).2
      have hdisj_head : Disjoint R (Rs'.foldr (fun a b : Finset (Fin N) => a ∪ b) ∅) := by
        have hall := (List.pairwise_cons.mp hpw).1
        clear ih hpw hpw' hlen hlen'
        induction Rs' with
        | nil => simp
        | cons R₂ rest ih2 =>
          simp only [List.foldr_cons]
          exact Finset.disjoint_union_right.mpr
            ⟨hall R₂ (by simp), ih2 fun R' hR' => hall R' (by simp [hR'])⟩
      simp only [List.zipWith_cons_cons, listConv]
      let B := Rs'.foldr (fun a b : Finset (Fin N) => a ∪ b) ∅
      have hprod_split : ∀ T ∈ (R ∪ B).powersetCard n,
          (∏ i ∈ T, w i) * (wr (T ∩ R).card * (List.zipWith (fun R' wr' => wr' (T ∩ R').card) Rs' ws').prod) =
          ((∏ i ∈ T ∩ R, w i) * wr (T ∩ R).card) *
          ((∏ i ∈ T ∩ B, w i) * (List.zipWith (fun R' wr' => wr' ((T ∩ B) ∩ R').card) Rs' ws').prod) := by
        intro T hT
        have hTsub : T ⊆ R ∪ B := (Finset.mem_powersetCard.mp hT).1
        have hdisjT : Disjoint (T ∩ R) (T ∩ B) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_head
        have hunionT : (T ∩ R) ∪ (T ∩ B) = T := by
          rw [← Finset.inter_union_distrib_left]; exact Finset.inter_eq_left.mpr hTsub
        have hprodW : (∏ i ∈ T, w i) = (∏ i ∈ T ∩ R, w i) * (∏ i ∈ T ∩ B, w i) := by
          conv_lhs => rw [← hunionT]
          exact Finset.prod_union hdisjT
        have hsub_gen : ∀ (L : List (Finset (Fin N))), ∀ R' ∈ L,
            R' ⊆ L.foldr (fun a b : Finset (Fin N) => a ∪ b) ∅ := by
          intro L
          induction L with
          | nil => intro R' hR'; simp at hR'
          | cons R₂ rest ih2 =>
            intro R' hR'
            simp only [List.foldr_cons]
            rcases List.mem_cons.mp hR' with rfl | hmem
            · exact Finset.subset_union_left
            · exact (ih2 R' hmem).trans Finset.subset_union_right
        have hsub_all : ∀ R' ∈ Rs', R' ⊆ B := hsub_gen Rs'
        have hzip_gen : ∀ (L : List (Finset (Fin N))) (W : List (ℕ → ℝ)),
            (∀ R' ∈ L, R' ⊆ B) →
            (List.zipWith (fun R' wr' => wr' ((T ∩ B) ∩ R').card) L W) =
            (List.zipWith (fun R' wr' => wr' (T ∩ R').card) L W) := by
          intro L
          induction L with
          | nil => intro W _; simp
          | cons R₂ rest ih2 =>
            intro W hL
            cases W with
            | nil => simp
            | cons w₂ wsr =>
              simp only [List.zipWith_cons_cons]
              congr 1
              · have hR₂ : R₂ ⊆ B := hL R₂ (by simp)
                rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hR₂]
              · exact ih2 wsr fun R' hR' => hL R' (by simp [hR'])
        rw [hprodW, hzip_gen Rs' ws' hsub_all]; ring
      calc (∑ T ∈ (R ∪ B).powersetCard n,
              (∏ i ∈ T, w i) * (wr (T ∩ R).card * (List.zipWith (fun R' wr' => wr' (T ∩ R').card) Rs' ws').prod))
          = ∑ T ∈ (R ∪ B).powersetCard n,
              ((∏ i ∈ T ∩ R, w i) * wr (T ∩ R).card) *
              ((∏ i ∈ T ∩ B, w i) * (List.zipWith (fun R' wr' => wr' ((T ∩ B) ∩ R').card) Rs' ws').prod) :=
            Finset.sum_congr rfl hprod_split
        _ = pf2Conv
              (fun k => ∑ S ∈ R.powersetCard k, (∏ i ∈ S, w i) * wr S.card)
              (fun k => ∑ S ∈ B.powersetCard k,
                (∏ i ∈ S, w i) * (List.zipWith (fun R' wr' => wr' (S ∩ R').card) Rs' ws').prod) n :=
            sum_powersetCard_union_disjoint hdisj_head n
              (fun S => (∏ i ∈ S, w i) * wr S.card)
              (fun S => (∏ i ∈ S, w i) * (List.zipWith (fun R' wr' => wr' (S ∩ R').card) Rs' ws').prod)
        _ = pf2Conv (fun k => elemSym w R k * wr k)
              (listConv (List.zipWith (fun R' wr' => fun k => elemSym w R' k * wr' k) Rs' ws')) n := by
            dsimp only [pf2Conv]
            refine Finset.sum_congr rfl fun k _ => ?_
            congr 1
            · dsimp only [elemSym]; rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
            · exact ih ws' hlen' hpw' (n - k)

/-- **GRAND ALL-`m` SIMULTANEOUS ARBITRARY-`PF₂` GLOBAL `RR₂` THEOREM FOR WEIGHTED `k`-SUBSETS /
CONDITIONAL BERNOULLI (COMPETING URNS)**:
For EVERY nonnegative weight vector `w : Fin N → ℝ`, EVERY cardinality `d`, ANY two disjoint blocks
`U, V`, and **ARBITRARILY MANY (`m ≥ 1`) PAIRWISE DISJOINT BLOCKS** `Rs` (disjoint from `U` and `V`)
with **ARBITRARY `PF₂` WEIGHTS** `ws` (in particular, **ARBITRARILY MANY SIMULTANEOUS ARBITRARY
INTERVAL REPORTS** `Lᵣ ≤ |T ∩ Rᵣ| ≤ Uᵣ`), the joint block-count distribution of `(|T ∩ U|, |T ∩ V|)`
satisfies **global all-pairs `RR₂`**:
`M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁` for ALL `i₁ ≤ i₂`, `j₁ ≤ j₂`! -/
theorem weightedSubset_multi_pf2_global_rr2 {N d : ℕ} (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i)
    (U V : Finset (Fin N)) (hUV : Disjoint U V)
    (Rs : List (Finset (Fin N))) (ws : List (ℕ → ℝ))
    (hlen : Rs.length = ws.length)
    (hRs_pw : Rs.Pairwise Disjoint)
    (hURs : ∀ R ∈ Rs, Disjoint U R) (hVRs : ∀ R ∈ Rs, Disjoint V R)
    (hws : ∀ wr ∈ ws, IsPF2Seq wr)
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) :
    let B := Rs.foldr (fun a b : Finset (Fin N) => a ∪ b) ∅
    let wS : Finset (Fin N) → ℝ := fun T =>
      if T ⊆ U ∪ V ∪ B then (List.zipWith (fun R wr => wr (T ∩ R).card) Rs ws).prod else 0
    let M (i j : ℕ) : ℝ := ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      if (T ∩ U).card = i ∧ (T ∩ V).card = j then (∏ x ∈ T, w x) * wS T else 0
    M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁ := by
  classical
  intro B wS M
  have hUB : Disjoint U B := by
    dsimp only [B]
    clear hlen hRs_pw hVRs hws
    induction Rs with
    | nil => simp
    | cons R rest ih =>
      simp only [List.foldr_cons]
      exact Finset.disjoint_union_right.mpr
        ⟨hURs R (by simp), ih fun R' hR' => hURs R' (by simp [hR'])⟩
  have hVB : Disjoint V B := by
    dsimp only [B]
    clear hlen hRs_pw hURs hws hUB
    induction Rs with
    | nil => simp
    | cons R rest ih =>
      simp only [List.foldr_cons]
      exact Finset.disjoint_union_right.mpr
        ⟨hVRs R (by simp), ih fun R' hR' => hVRs R' (by simp [hR'])⟩
  let H : ℕ → ℝ := listConv (List.zipWith (fun R wr => fun k => elemSym w R k * wr k) Rs ws)
  have hH_pf2 : IsPF2Seq H := by
    refine isPF2Seq_listConv _ ?_
    intro f hf
    rw [List.mem_iff_get] at hf
    rcases hf with ⟨idx, rfl⟩
    simp only [List.get_eq_getElem, List.getElem_zipWith]
    exact isPF2Seq_mul (elemSym_isPF2Seq w hw _) (hws _ (List.getElem_mem _))
  -- Exact factorization: `M i j = if i + j ≤ d then elemSym w U i * elemSym w V j * H (d - i - j) else 0`!
  have hM_eq : ∀ i j : ℕ,
      M i j = if i + j ≤ d then elemSym w U i * elemSym w V j * H (d - i - j) else 0 := by
    intro i j
    dsimp only [M]
    by_cases hij_le : i + j ≤ d
    · simp only [hij_le, ↓reduceIte]
      dsimp only [H]
      rw [← weightedSubset_list_conv w Rs ws hlen hRs_pw (d - i - j)]
      -- Bijection between `T ∈ powersetCard d` with `T ⊆ U ∪ V ∪ B, |T∩U|=i, |T∩V|=j`
      -- and triples `(TU, TV, TB) ∈ U.powersetCard i × V.powersetCard j × B.powersetCard (d - i - j)`!
      dsimp only [elemSym]
      have htriple :
          (∑ TU ∈ U.powersetCard i, ∑ TV ∈ V.powersetCard j,
            ∑ TB ∈ B.powersetCard (d - i - j),
              (∏ x ∈ TU, w x) * (∏ x ∈ TV, w x) *
                ((∏ x ∈ TB, w x) * (List.zipWith (fun R wr => wr (TB ∩ R).card) Rs ws).prod)) =
          ∑ p ∈ (U.powersetCard i ×ˢ V.powersetCard j) ×ˢ B.powersetCard (d - i - j),
            (∏ x ∈ p.1.1, w x) * (∏ x ∈ p.1.2, w x) *
              ((∏ x ∈ p.2, w x) * (List.zipWith (fun R wr => wr (p.2 ∩ R).card) Rs ws).prod) := by
        symm
        rw [Finset.sum_product, Finset.sum_product]
      have hfactor_lhs :
          (∑ TU ∈ U.powersetCard i, ∑ TV ∈ V.powersetCard j,
            (∏ x ∈ TU, w x) * (∏ x ∈ TV, w x) *
              ∑ TB ∈ B.powersetCard (d - i - j),
                (∏ x ∈ TB, w x) * (List.zipWith (fun R wr => wr (TB ∩ R).card) Rs ws).prod) =
          ∑ p ∈ (U.powersetCard i ×ˢ V.powersetCard j) ×ˢ B.powersetCard (d - i - j),
            (∏ x ∈ p.1.1, w x) * (∏ x ∈ p.1.2, w x) *
              ((∏ x ∈ p.2, w x) * (List.zipWith (fun R wr => wr (p.2 ∩ R).card) Rs ws).prod) := by
        rw [← htriple]
        refine Finset.sum_congr rfl fun TU _ => Finset.sum_congr rfl fun TV _ => by
          rw [Finset.mul_sum]
      have hrhs :
          (∑ TU ∈ U.powersetCard i, ∏ x ∈ TU, w x) * (∑ TV ∈ V.powersetCard j, ∏ x ∈ TV, w x) *
            (∑ TB ∈ B.powersetCard (d - i - j),
              (∏ x ∈ TB, w x) * (List.zipWith (fun R wr => wr (TB ∩ R).card) Rs ws).prod) =
          ∑ p ∈ (U.powersetCard i ×ˢ V.powersetCard j) ×ˢ B.powersetCard (d - i - j),
            (∏ x ∈ p.1.1, w x) * (∏ x ∈ p.1.2, w x) *
              ((∏ x ∈ p.2, w x) * (List.zipWith (fun R wr => wr (p.2 ∩ R).card) Rs ws).prod) := by
        rw [← hfactor_lhs, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun TU _ => ?_
        rw [Finset.mul_sum (s := V.powersetCard j), Finset.sum_mul]
      rw [hrhs]
      -- Now match LHS sum over `T ∈ univ.powersetCard d` (filtered by `T ⊆ U ∪ V ∪ B ∧ |T∩U|=i ∧ |T∩V|=j`)
      have hlhs_filt :
          (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
            if (T ∩ U).card = i ∧ (T ∩ V).card = j then (∏ x ∈ T, w x) * wS T else 0) =
          ∑ T ∈ ((Finset.univ : Finset (Fin N)).powersetCard d).filter
              (fun T => T ⊆ U ∪ V ∪ B ∧ (T ∩ U).card = i ∧ (T ∩ V).card = j),
            (∏ x ∈ T, w x) * (List.zipWith (fun R wr => wr (T ∩ R).card) Rs ws).prod := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun T _ => ?_
        dsimp only [wS]
        split_ifs <;> simp_all
      rw [hlhs_filt]
      refine Finset.sum_bij (fun T _ => ((T ∩ U, T ∩ V), T ∩ B)) ?_ ?_ ?_ ?_
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTmem, hTsub, hTU, hTV⟩
        have hTcard : T.card = d := (Finset.mem_powersetCard.mp hTmem).2
        have hdisjUV : Disjoint (T ∩ U) (T ∩ V) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hUV
        have hdisjUV_B : Disjoint ((T ∩ U) ∪ (T ∩ V)) (T ∩ B) := by
          refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
          · exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hUB
          · exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hVB
        have hunion : ((T ∩ U) ∪ (T ∩ V)) ∪ (T ∩ B) = T := by
          rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left]
          exact Finset.inter_eq_left.mpr hTsub
        have hTB : (T ∩ B).card = d - i - j := by
          have h1 := Finset.card_union_of_disjoint hdisjUV_B
          have h2 := Finset.card_union_of_disjoint hdisjUV
          rw [hunion, hTcard, h2, hTU, hTV] at h1; omega
        exact Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hTU⟩,
             Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hTV⟩⟩,
           Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hTB⟩⟩
      · intro T₁ hT₁ T₂ hT₂ heq
        have hsub₁ : T₁ ⊆ U ∪ V ∪ B := (Finset.mem_filter.mp hT₁).2.1
        have hsub₂ : T₂ ⊆ U ∪ V ∪ B := (Finset.mem_filter.mp hT₂).2.1
        have h1 : T₁ ∩ U = T₂ ∩ U := congrArg (fun p => p.1.1) heq
        have h2 : T₁ ∩ V = T₂ ∩ V := congrArg (fun p => p.1.2) heq
        have h3 : T₁ ∩ B = T₂ ∩ B := congrArg (fun p => p.2) heq
        calc T₁ = T₁ ∩ (U ∪ V ∪ B) := (Finset.inter_eq_left.mpr hsub₁).symm
          _ = ((T₁ ∩ U) ∪ (T₁ ∩ V)) ∪ (T₁ ∩ B) := by
            rw [Finset.inter_union_distrib_left, Finset.inter_union_distrib_left]
          _ = ((T₂ ∩ U) ∪ (T₂ ∩ V)) ∪ (T₂ ∩ B) := by rw [h1, h2, h3]
          _ = T₂ ∩ (U ∪ V ∪ B) := by
            rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left]
          _ = T₂ := Finset.inter_eq_left.mpr hsub₂
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp12, hp3⟩
        rcases Finset.mem_product.mp hp12 with ⟨hp1, hp2⟩
        rcases Finset.mem_powersetCard.mp hp1 with ⟨h1sub, h1card⟩
        rcases Finset.mem_powersetCard.mp hp2 with ⟨h2sub, h2card⟩
        rcases Finset.mem_powersetCard.mp hp3 with ⟨h3sub, h3card⟩
        let T := (p.1.1 ∪ p.1.2) ∪ p.2
        have h12 : Disjoint p.1.1 p.1.2 := Disjoint.mono h1sub h2sub hUV
        have h13 : Disjoint p.1.1 p.2 := Disjoint.mono h1sub h3sub hUB
        have h23 : Disjoint p.1.2 p.2 := Disjoint.mono h2sub h3sub hVB
        have h12_3 : Disjoint (p.1.1 ∪ p.1.2) p.2 := Finset.disjoint_union_left.mpr ⟨h13, h23⟩
        have hintU : T ∩ U = p.1.1 := by
          dsimp only [T]
          rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
              Finset.inter_eq_left.mpr h1sub,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left h2sub hUV.symm),
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left h3sub hUB.symm),
              Finset.union_empty, Finset.union_empty]
        have hintV : T ∩ V = p.1.2 := by
          dsimp only [T]
          rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
              Finset.inter_eq_left.mpr h2sub,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left h1sub hUV),
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left h3sub hVB.symm),
              Finset.empty_union, Finset.union_empty]
        have hintB : T ∩ B = p.2 := by
          dsimp only [T]
          rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
              Finset.inter_eq_left.mpr h3sub,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left h1sub hUB),
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left h2sub hVB),
              Finset.empty_union, Finset.empty_union]
        refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
            ?_, by rw [hintU, h1card], by rw [hintV, h2card]⟩, ?_⟩
        · dsimp only [T]
          rw [Finset.card_union_of_disjoint h12_3, Finset.card_union_of_disjoint h12,
              h1card, h2card, h3card]; omega
        · exact Finset.union_subset
            (Finset.union_subset (h1sub.trans (Finset.subset_union_left.trans Finset.subset_union_left))
              (h2sub.trans (Finset.subset_union_right.trans Finset.subset_union_left)))
            (h3sub.trans Finset.subset_union_right)
        · exact Prod.ext (Prod.ext hintU hintV) hintB
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨_, hTsub, _, _⟩
        have hdisjUV : Disjoint (T ∩ U) (T ∩ V) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hUV
        have hdisjUV_B : Disjoint ((T ∩ U) ∪ (T ∩ V)) (T ∩ B) := Finset.disjoint_union_left.mpr
          ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hUB,
           Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hVB⟩
        have hunion : ((T ∩ U) ∪ (T ∩ V)) ∪ (T ∩ B) = T := by
          rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left]
          exact Finset.inter_eq_left.mpr hTsub
        have hprodW : (∏ x ∈ T, w x) = (∏ x ∈ T ∩ U, w x) * (∏ x ∈ T ∩ V, w x) * (∏ x ∈ T ∩ B, w x) := by
          conv_lhs => rw [← hunion]
          rw [Finset.prod_union hdisjUV_B, Finset.prod_union hdisjUV]
        have hsub_gen : ∀ (L : List (Finset (Fin N))), ∀ R ∈ L,
            R ⊆ L.foldr (fun a b : Finset (Fin N) => a ∪ b) ∅ := by
          intro L
          induction L with
          | nil => intro R hR; simp at hR
          | cons R₂ rest ih =>
            intro R hR
            simp only [List.foldr_cons]
            rcases List.mem_cons.mp hR with rfl | hmem
            · exact Finset.subset_union_left
            · exact (ih R hmem).trans Finset.subset_union_right
        have hzip_gen : ∀ (L : List (Finset (Fin N))) (W : List (ℕ → ℝ)),
            (∀ R ∈ L, R ⊆ B) →
            (List.zipWith (fun R wr => wr ((T ∩ B) ∩ R).card) L W) =
            (List.zipWith (fun R wr => wr (T ∩ R).card) L W) := by
          intro L
          induction L with
          | nil => intro W _; simp
          | cons R₂ rest ih =>
            intro W hL
            cases W with
            | nil => simp
            | cons w₂ wsr =>
              simp only [List.zipWith_cons_cons]
              congr 1
              · have hR₂ : R₂ ⊆ B := hL R₂ (by simp)
                rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hR₂]
              · exact ih wsr fun R hR => hL R (by simp [hR])
        rw [hprodW, hzip_gen Rs ws (hsub_gen Rs)]; ring
    · simp only [hij_le, ↓reduceIte]
      refine Finset.sum_eq_zero fun T hT => ?_
      split_ifs with hcond
      · rcases hcond with ⟨hU, hV⟩
        have hTcard : T.card = d := (Finset.mem_powersetCard.mp hT).2
        have hdisj : Disjoint (T ∩ U) (T ∩ V) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hUV
        have hle : (T ∩ U).card + (T ∩ V).card ≤ T.card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
        omega
      · rfl
  -- Now `RR₂` follows in 5 lines from `hH_pf2`!
  rw [hM_eq i₁ j₁, hM_eq i₂ j₂, hM_eq i₁ j₂, hM_eq i₂ j₁]
  have heU_nn : ∀ k, 0 ≤ elemSym w U k := fun k =>
    Finset.sum_nonneg fun S _ => Finset.prod_nonneg fun x _ => hw x
  have heV_nn : ∀ k, 0 ≤ elemSym w V k := fun k =>
    Finset.sum_nonneg fun S _ => Finset.prod_nonneg fun x _ => hw x
  split_ifs with h11 h22 h12 h21
  · have hpf := hH_pf2.2 (d - i₂ - j₂) (d - i₁ - j₂) (j₂ - j₁) (by omega)
    have h1 : d - i₂ - j₂ + (j₂ - j₁) = d - i₂ - j₁ := by omega
    have h2 : d - i₁ - j₂ + (j₂ - j₁) = d - i₁ - j₁ := by omega
    rw [h1, h2] at hpf
    have hcoeff : 0 ≤ elemSym w U i₁ * elemSym w U i₂ * (elemSym w V j₁ * elemSym w V j₂) :=
      mul_nonneg (mul_nonneg (heU_nn i₁) (heU_nn i₂)) (mul_nonneg (heV_nn j₁) (heV_nn j₂))
    nlinarith
  all_goals first
    | omega
    | (simp only [mul_zero, zero_mul]; exact mul_nonneg (mul_nonneg (mul_nonneg (heU_nn _) (heV_nn _)) (hH_pf2.1 _)) (mul_nonneg (mul_nonneg (heU_nn _) (heV_nn _)) (hH_pf2.1 _)))
    | (simp only [mul_zero, zero_mul]; exact le_rfl)

/-- **GRAND ALL-`m` SIMULTANEOUS ARBITRARY-INTERVAL BLOCK-COUNT CNA FOR WEIGHTED `k`-SUBSETS /
CONDITIONAL BERNOULLI (COMPETING URNS)**:
Conditioning a weighted `k`-subset / conditional Bernoulli measure on **ARBITRARILY MANY (`m ≥ 1`)
SIMULTANEOUS ARBITRARY INTERVAL REPORTS** `Lᵣ ≤ |T ∩ Rᵣ| ≤ Uᵣ` across pairwise disjoint blocks
`R₁, …, Rₘ` preserves **full block-count CNA** for all monotone `f, g : ℕ → ℝ`! -/
theorem weightedSubset_multi_interval_block_cna {N d : ℕ} (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i)
    (U V : Finset (Fin N)) (hUV : Disjoint U V)
    (Rs : List (Finset (Fin N))) (bounds : List (ℕ × ℕ))
    (hlen : Rs.length = bounds.length)
    (hRs_pw : Rs.Pairwise Disjoint)
    (hURs : ∀ R ∈ Rs, Disjoint U R) (hVRs : ∀ R ∈ Rs, Disjoint V R)
    (f g : ℕ → ℝ) (hf : Monotone f) (hg : Monotone g) :
    let B := Rs.foldr (fun a b : Finset (Fin N) => a ∪ b) ∅
    let ws : List (ℕ → ℝ) := bounds.map (fun lu k => if lu.1 ≤ k ∧ k ≤ lu.2 then 1 else 0)
    let wS : Finset (Fin N) → ℝ := fun T =>
      if T ⊆ U ∪ V ∪ B then (List.zipWith (fun R wr => wr (T ∩ R).card) Rs ws).prod else 0
    let P := (Finset.univ : Finset (Fin N)).powersetCard d
    (∑ T ∈ P, (∏ x ∈ T, w x) * wS T) *
      (∑ T ∈ P, (∏ x ∈ T, w x) * wS T * f (T ∩ U).card * g (T ∩ V).card) ≤
    (∑ T ∈ P, (∏ x ∈ T, w x) * wS T * f (T ∩ U).card) *
      (∑ T ∈ P, (∏ x ∈ T, w x) * wS T * g (T ∩ V).card) := by
  intro B ws wS P
  let M (i j : ℕ) : ℝ := ∑ T ∈ P,
    if (T ∩ U).card = i ∧ (T ∩ V).card = j then (∏ x ∈ T, w x) * wS T else 0
  have hws : ∀ wr ∈ ws, IsPF2Seq wr := by
    intro wr hwr
    rw [List.mem_map] at hwr
    rcases hwr with ⟨lu, _, rfl⟩
    exact isPF2Seq_interval lu.1 lu.2
  have hrr2 : ∀ i₁ i₂ j₁ j₂, i₁ ≤ i₂ → j₁ ≤ j₂ → M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁ :=
    fun i₁ i₂ j₁ j₂ hi hj =>
      weightedSubset_multi_pf2_global_rr2 w hw U V hUV Rs ws (by simp [ws, hlen]) hRs_pw hURs hVRs hws hi hj
  have hsum_gen : ∀ (φ : ℕ → ℕ → ℝ),
      (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), M i j * φ i j) =
      ∑ T ∈ P, (∏ x ∈ T, w x) * wS T * φ (T ∩ U).card (T ∩ V).card := by
    intro φ
    calc ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), M i j * φ i j
        = ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), ∑ T ∈ P,
            (if (T ∩ U).card = i ∧ (T ∩ V).card = j then (∏ x ∈ T, w x) * wS T * φ i j else 0) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
      _ = ∑ T ∈ P, ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
            (if (T ∩ U).card = i ∧ (T ∩ V).card = j then (∏ x ∈ T, w x) * wS T * φ i j else 0) :=
          (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
      _ = ∑ T ∈ P, (∏ x ∈ T, w x) * wS T * φ (T ∩ U).card (T ∩ V).card := by
          refine Finset.sum_congr rfl fun T hT => ?_
          have hTcard : T.card = d := (Finset.mem_powersetCard.mp hT).2
          have hU_lt : (T ∩ U).card ∈ Finset.range (d + 1) :=
            Finset.mem_range.mpr (Nat.lt_succ_of_le (hTcard ▸ Finset.card_le_card Finset.inter_subset_left))
          have hV_lt : (T ∩ V).card ∈ Finset.range (d + 1) :=
            Finset.mem_range.mpr (Nat.lt_succ_of_le (hTcard ▸ Finset.card_le_card Finset.inter_subset_left))
          rw [Finset.sum_eq_single (T ∩ U).card]
          · rw [Finset.sum_eq_single (T ∩ V).card]
            · simp
            · intro j _ hne; simp [Ne.symm hne]
            · intro h; exact absurd hV_lt h
          · intro i _ hne; refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hne]
          · intro h; exact absurd hU_lt h
  have hcov := rr2_implies_neg_cov d M hrr2 f g hf hg
  have h0 := hsum_gen (fun _ _ => 1)
  have hf' := hsum_gen (fun i _ => f i)
  have hg' := hsum_gen (fun _ j => g j)
  have hfg := hsum_gen (fun i j => f i * g j)
  simp only [mul_one] at h0
  have hfg' : (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), M i j * f i * g j) =
      ∑ T ∈ P, (∏ x ∈ T, w x) * wS T * f (T ∩ U).card * g (T ∩ V).card := by
    calc _ = ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), M i j * (f i * g j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ T ∈ P, (∏ x ∈ T, w x) * wS T * (f (T ∩ U).card * g (T ∩ V).card) := hfg
      _ = ∑ T ∈ P, (∏ x ∈ T, w x) * wS T * f (T ∩ U).card * g (T ∩ V).card :=
          Finset.sum_congr rfl fun T _ => by ring
  rw [h0, hf', hg', hfg'] at hcov
  exact hcov

/-- **GRAND ALL-`m` SIMULTANEOUS ARBITRARY-INTERVAL STOCHASTIC DOMINANCE FOR WEIGHTED `k`-SUBSETS /
CONDITIONAL BERNOULLI (COMPETING URNS)**. -/
theorem weightedSubset_multi_interval_stoch_dom {N d : ℕ} (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i)
    (U V : Finset (Fin N)) (hUV : Disjoint U V)
    (Rs : List (Finset (Fin N))) (bounds : List (ℕ × ℕ))
    (hlen : Rs.length = bounds.length)
    (hRs_pw : Rs.Pairwise Disjoint)
    (hURs : ∀ R ∈ Rs, Disjoint U R) (hVRs : ∀ R ∈ Rs, Disjoint V R)
    {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) (g : ℕ → ℝ) (hg : Monotone g) :
    let B := Rs.foldr (fun a b : Finset (Fin N) => a ∪ b) ∅
    let ws : List (ℕ → ℝ) := bounds.map (fun lu k => if lu.1 ≤ k ∧ k ≤ lu.2 then 1 else 0)
    let wS : Finset (Fin N) → ℝ := fun T =>
      if T ⊆ U ∪ V ∪ B then (List.zipWith (fun R wr => wr (T ∩ R).card) Rs ws).prod else 0
    let P := (Finset.univ : Finset (Fin N)).powersetCard d
    (∑ T ∈ P, if (T ∩ U).card = i₁ then (∏ x ∈ T, w x) * wS T else 0) *
      (∑ T ∈ P, if (T ∩ U).card = i₂ then (∏ x ∈ T, w x) * wS T * g (T ∩ V).card else 0) ≤
    (∑ T ∈ P, if (T ∩ U).card = i₂ then (∏ x ∈ T, w x) * wS T else 0) *
      (∑ T ∈ P, if (T ∩ U).card = i₁ then (∏ x ∈ T, w x) * wS T * g (T ∩ V).card else 0) := by
  intro B ws wS P
  let M (i j : ℕ) : ℝ := ∑ T ∈ P,
    if (T ∩ U).card = i ∧ (T ∩ V).card = j then (∏ x ∈ T, w x) * wS T else 0
  have hws : ∀ wr ∈ ws, IsPF2Seq wr := by
    intro wr hwr
    rw [List.mem_map] at hwr
    rcases hwr with ⟨lu, _, rfl⟩
    exact isPF2Seq_interval lu.1 lu.2
  have hrr2 : ∀ a₁ a₂ b₁ b₂, a₁ ≤ a₂ → b₁ ≤ b₂ → M a₁ b₁ * M a₂ b₂ ≤ M a₁ b₂ * M a₂ b₁ :=
    fun a₁ a₂ b₁ b₂ ha hb =>
      weightedSubset_multi_pf2_global_rr2 w hw U V hUV Rs ws (by simp [ws, hlen]) hRs_pw hURs hVRs hws ha hb
  have hrow : ∀ (i : ℕ) (φ : ℕ → ℝ),
      (∑ j ∈ Finset.range (d + 1), M i j * φ j) =
      ∑ T ∈ P, if (T ∩ U).card = i then (∏ x ∈ T, w x) * wS T * φ (T ∩ V).card else 0 := by
    intro i φ
    calc ∑ j ∈ Finset.range (d + 1), M i j * φ j
        = ∑ j ∈ Finset.range (d + 1), ∑ T ∈ P,
            if (T ∩ U).card = i ∧ (T ∩ V).card = j then (∏ x ∈ T, w x) * wS T * φ j else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
      _ = ∑ T ∈ P, ∑ j ∈ Finset.range (d + 1),
            if (T ∩ U).card = i ∧ (T ∩ V).card = j then (∏ x ∈ T, w x) * wS T * φ j else 0 := Finset.sum_comm
      _ = ∑ T ∈ P, if (T ∩ U).card = i then (∏ x ∈ T, w x) * wS T * φ (T ∩ V).card else 0 := by
          refine Finset.sum_congr rfl fun T hT => ?_
          by_cases hU : (T ∩ U).card = i
          · simp only [hU, true_and, ↓reduceIte]
            have hTcard : T.card = d := (Finset.mem_powersetCard.mp hT).2
            have hV_lt : (T ∩ V).card ∈ Finset.range (d + 1) :=
              Finset.mem_range.mpr (Nat.lt_succ_of_le (hTcard ▸ Finset.card_le_card Finset.inter_subset_left))
            rw [Finset.sum_eq_single (T ∩ V).card]
            · simp
            · intro j _ hne; simp [Ne.symm hne]
            · intro h; exact absurd hV_lt h
          · simp only [hU, false_and, ↓reduceIte, Finset.sum_const_zero]
  have hsd := rr2_implies_stoch_dom d M hrr2 hi g hg
  have h1 := hrow i₁ (fun _ => 1)
  have h2 := hrow i₂ (fun _ => 1)
  have h1g := hrow i₁ g
  have h2g := hrow i₂ g
  simp only [mul_one] at h1 h2
  rw [h1, h2, h1g, h2g] at hsd
  exact hsd

end IntervalUrns.StronglyRayleighApplicationsPF2
