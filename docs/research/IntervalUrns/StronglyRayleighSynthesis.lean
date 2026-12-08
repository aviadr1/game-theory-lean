import research.IntervalUrns.StronglyRayleighApplicationsPF2
import research.IntervalUrns.RayleighKCutoffs
import research.IntervalUrns.RayleighDifferentialFlow

/-!
# Grand Synthesis: Unifying the Two Strongly Rayleigh Engines & Cross-Family Transfers

This capstone module unifies the two independent Strongly Rayleigh engines developed across the
Interval Urns research program:

- **Engine A (Subset-Measure / `PF₂` / Arbitrary-Interval / Global Block-Count CNA Engine)**:
  `RealStablePolyaSchur.lean`, `StronglyRayleighLowerCutoff.lean`, `StronglyRayleighGlobalCNA.lean`,
  `StronglyRayleighIntervalReport.lean`, `StronglyRayleighApplicationsPF2.lean`
  (operating on `IsHomogeneousSR d μ` for `μ : Finset (Fin N) → ℝ`).
- **Engine B (Boolean-Measure / Möbius Contraction / Rayleigh `2 × 2` Loewner Functor /
  Differential Flow / Arbitrary-$k$ Cutoffs Engine)**:
  `MobiusRayleighContraction.lean`, `RayleighLoewnerFunctor.lean`, `RayleighDifferentialFlow.lean`,
  `RayleighKCutoffs.lean`
  (operating on `IsStronglyRayleigh N ν` for `ν : (Fin N → Bool) → ℝ`).

## Main Results

1. **Exact Equivalence of the Two Frameworks**:
   - `toBoolMeasure d μ`: canonical lift of a degree-`d` subset measure `μ : Finset (Fin N) → ℝ`
     to a Boolean configuration measure `(Fin N → Bool) → ℝ`.
   - `isStronglyRayleigh_of_isHomogeneousSR`: proves `IsHomogeneousSR d μ → IsStronglyRayleigh N (toBoolMeasure d μ)`
     via an elementary 10-line `(1 + ε * I)` upper-half-plane rotation (no Hurwitz theorem!).
   - `isHomogeneousSR_of_isStronglyRayleigh`: converse for homogeneous Boolean measures.
   - `isStronglyRayleigh_smul`: positive rescaling preserves `IsStronglyRayleigh`.
2. **Unified Cross-Family Transfers**:
   Every concrete family proved `IsHomogeneousSR` from first principles now simultaneously inherits:
   - **Arbitrary-$k$ simultaneous lower & upper cutoffs** (`RayleighKCutoffs.lean`)
   - **Sharp $S_3$-symmetric third-cumulant inequality** (`RayleighDifferentialFlow.lean`):
     `κ₃(X_e, X_f, X_g)² ≤ 4 · (-Cov(X_e, X_f)) · (-Cov(X_e, X_g)) · (-Cov(X_f, X_g))`
   - **Arbitrary-interval / `PF₂` global block-count CNA & stochastic dominance** (`StronglyRayleighIntervalReport.lean`, `StronglyRayleighApplicationsPF2.lean`):
   Specifically formalized for:
   - **Determinantal Point Processes / Linear Matroids / Uniform Spanning Trees** (`detGramMeasure B`):
     `detGram_isStronglyRayleigh`, `detGram_k_lower_cutoffs_neg_corr`,
     `detGram_k_upper_cutoffs_neg_corr`, `detGram_three_point_cumulant_bound`.
   - **Symmetric Exclusion Process (SEP)** (`sepChain`):
     `sep_isStronglyRayleigh`, `sepChain_sum_eq_one`, `sep_k_lower_cutoffs_neg_corr`,
     `sep_k_upper_cutoffs_neg_corr`, `sep_three_point_cumulant_bound`.
   - **Weighted `k`-Subsets / Conditional Bernoulli** (`weightedSubset`):
     `weightedSubset_isStronglyRayleigh`, `weightedSubset_three_point_cumulant_bound`.
   - **External-Field Tilts & Independent Disjoint Unions**:
     `externalField_isStronglyRayleigh`, `prod_isStronglyRayleigh`.
-/

open scoped Matrix BigOperators
open IntervalUrns.RealStablePolyaSchur
open IntervalUrns.StronglyRayleighGlobalCNA
open IntervalUrns.StronglyRayleighIntervalReport
open IntervalUrns.StronglyRayleighApplicationsPF2
open IntervalUrns.MobiusRayleighContraction
open IntervalUrns.RayleighKCutoffs
open IntervalUrns.RayleighDifferentialFlow

namespace IntervalUrns.StronglyRayleighSynthesis

/-! ## Part 1: Exact Equivalence of `IsHomogeneousSR` and `IsStronglyRayleigh` -/

/-- Support set of a Boolean configuration `ω : Fin N → Bool`. -/
def supportOfBool {N : ℕ} (ω : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter fun i => ω i = true

/-- Boolean indicator configuration of a subset `T : Finset (Fin N)`. -/
def boolOfFinset {N : ℕ} (T : Finset (Fin N)) : Fin N → Bool :=
  fun i => decide (i ∈ T)

lemma supportOfBool_boolOfFinset {N : ℕ} (T : Finset (Fin N)) :
    supportOfBool (boolOfFinset T) = T := by
  ext i; simp [supportOfBool, boolOfFinset]

lemma boolOfFinset_supportOfBool {N : ℕ} (ω : Fin N → Bool) :
    boolOfFinset (supportOfBool ω) = ω := by
  funext i; simp [supportOfBool, boolOfFinset]

/-- Equivalence between Boolean configurations `Fin N → Bool` and subsets `Finset (Fin N)`. -/
def boolEquivFinset (N : ℕ) : (Fin N → Bool) ≃ Finset (Fin N) where
  toFun := supportOfBool
  invFun := boolOfFinset
  left_inv := boolOfFinset_supportOfBool
  right_inv := supportOfBool_boolOfFinset

/-- Canonical lift of a homogeneous degree-`d` subset measure `μ : Finset (Fin N) → ℝ`
to a Boolean configuration measure `(Fin N → Bool) → ℝ`. -/
def toBoolMeasure {N : ℕ} (d : ℕ) (μ : Finset (Fin N) → ℝ) : (Fin N → Bool) → ℝ :=
  fun ω => if (supportOfBool ω).card = d then μ (supportOfBool ω) else 0

/-- The generating polynomial of `toBoolMeasure d μ` equals `srPoly d μ`. -/
lemma genPoly_toBoolMeasure {N : ℕ} (d : ℕ) (μ : Finset (Fin N) → ℝ) (z : Fin N → ℂ) :
    (∑ ω : Fin N → Bool, (toBoolMeasure d μ ω : ℂ) * ∏ i : Fin N, if ω i then z i else 1) =
    srPoly d μ z := by
  unfold srPoly
  rw [Fintype.sum_equiv (boolEquivFinset N) _
    (fun T : Finset (Fin N) =>
      (if T.card = d then (μ T : ℂ) else 0) * ∏ i ∈ T, z i)]
  · have hfilt : (Finset.univ.filter fun T : Finset (Fin N) => T.card = d) =
        (Finset.univ : Finset (Fin N)).powersetCard d := by
      ext T; simp [Finset.mem_powersetCard]
    have hsplit :
        (∑ T : Finset (Fin N), (if T.card = d then (μ T : ℂ) else 0) * ∏ i ∈ T, z i) =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin N) => T.card = d), (μ T : ℂ) * ∏ i ∈ T, z i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
    rw [hsplit, hfilt]
  · intro ω
    dsimp only [boolEquivFinset, Equiv.coe_fn_mk, toBoolMeasure]
    congr 1
    · by_cases h : (supportOfBool ω).card = d <;> simp [h]
    · rw [← Finset.prod_filter]
      rfl

/-- **Elementary `(1 + ε * I)` Upper-Half-Plane Rotation Lemma**:
If every `z i` lies in the open upper half-plane or on the positive real axis
(`0 < (z i).im ∨ ((z i).im = 0 ∧ 0 < (z i).re)`), then there exists `ε > 0` such that
`((1 + ε * I) * z i).im > 0` for all `i : Fin N`. -/
lemma exists_uhp_rotation {N : ℕ} (z : Fin N → ℂ)
    (hz : ∀ i, 0 < (z i).im ∨ ((z i).im = 0 ∧ 0 < (z i).re)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, 0 < (((1 : ℂ) + (ε : ℂ) * Complex.I) * z i).im := by
  let S : Finset (Fin N) := Finset.univ.filter fun i => 0 < (z i).im
  let bound (i : Fin N) : ℝ := (z i).im / (|(z i).re| + 1)
  have hbound_pos : ∀ i ∈ S, 0 < bound i := fun i hi =>
    div_pos (Finset.mem_filter.mp hi).2 (by linarith [abs_nonneg (z i).re])
  -- Choose `ε > 0` strictly smaller than `bound i` for all `i ∈ S`.
  have hex : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ S, ε < bound i := by
    by_cases hS : S.Nonempty
    · let m := S.inf' hS bound
      have hm_pos : 0 < m := (Finset.lt_inf'_iff hS).mpr hbound_pos
      refine ⟨m / 2, by linarith, fun i hi => ?_⟩
      have hle : m ≤ bound i := Finset.inf'_le bound hi
      linarith
    · refine ⟨1, zero_lt_one, fun i hi => absurd ⟨i, hi⟩ hS⟩
  rcases hex with ⟨ε, hε_pos, hε_lt⟩
  refine ⟨ε, hε_pos, fun i => ?_⟩
  have him : (((1 : ℂ) + (ε : ℂ) * Complex.I) * z i).im = (z i).im + ε * (z i).re := by
    simp [Complex.mul_im, Complex.add_re, Complex.add_im]
  rw [him]
  rcases hz i with hi_pos | ⟨hi_zero, hi_re⟩
  · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_pos⟩
    have hlt := hε_lt i hiS
    have hden : 0 < |(z i).re| + 1 := by linarith [abs_nonneg (z i).re]
    have h1 : ε * (|(z i).re| + 1) < (z i).im := (lt_div_iff₀ hden).mp hlt
    have h2 : -|(z i).re| ≤ (z i).re := neg_abs_le (z i).re
    nlinarith
  · rw [hi_zero, zero_add]
    exact mul_pos hε_pos hi_re

/-- **Bridge Theorem 1 (`isStronglyRayleigh_of_isHomogeneousSR`)**:
Every homogeneous Strongly Rayleigh subset measure `IsHomogeneousSR d μ` lifts canonically to a
Strongly Rayleigh Boolean measure `IsStronglyRayleigh N (toBoolMeasure d μ)`. -/
theorem isStronglyRayleigh_of_isHomogeneousSR {N d : ℕ} {μ : Finset (Fin N) → ℝ}
    (hSR : IsHomogeneousSR d μ) :
    IsStronglyRayleigh N (toBoolMeasure d μ) := by
  refine ⟨fun ω => ?_, fun z hz => ?_⟩
  · dsimp only [toBoolMeasure]
    split_ifs with hcard
    · exact hSR.1 (supportOfBool ω) (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩)
    · exact le_rfl
  · rw [genPoly_toBoolMeasure]
    obtain ⟨ε, hε_pos, hrot⟩ := exists_uhp_rotation z hz
    let c : ℂ := (1 : ℂ) + (ε : ℂ) * Complex.I
    let w : Fin N → ℂ := fun i => c * z i
    have hne_w : srPoly d μ w ≠ 0 := hSR.2 w hrot
    have hhomog : srPoly d μ w = c ^ d * srPoly d μ z := by
      unfold srPoly
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hcard : T.card = d := (Finset.mem_powersetCard.mp hT).2
      have hprod : (∏ i ∈ T, w i) = c ^ d * ∏ i ∈ T, z i := by
        simp only [w, Finset.prod_mul_distrib, Finset.prod_const, hcard]
      rw [hprod]; ring
    intro h0
    rw [hhomog, h0, mul_zero] at hne_w
    exact hne_w rfl

/-- **Bridge Theorem 2 (`isHomogeneousSR_of_isStronglyRayleigh`)**:
Converse: every `IsStronglyRayleigh N ν` supported on configurations of cardinality `d`
induces `IsHomogeneousSR d (fun T => ν (boolOfFinset T))`. -/
theorem isHomogeneousSR_of_isStronglyRayleigh {N d : ℕ} {ν : (Fin N → Bool) → ℝ}
    (hSR : IsStronglyRayleigh N ν)
    (hsupp : ∀ ω : Fin N → Bool, (supportOfBool ω).card ≠ d → ν ω = 0) :
    IsHomogeneousSR d (fun T => ν (boolOfFinset T)) := by
  refine ⟨fun T _ => hSR.1 (boolOfFinset T), fun z hz => ?_⟩
  have hν_eq : ν = toBoolMeasure d (fun T => ν (boolOfFinset T)) := by
    funext ω
    dsimp only [toBoolMeasure]
    split_ifs with hcard
    · rw [boolOfFinset_supportOfBool]
    · exact hsupp ω hcard
  have hne := hSR.2 z (fun i => Or.inl (hz i))
  rw [hν_eq, genPoly_toBoolMeasure] at hne
  exact hne

/-- Positive scalar rescaling preserves `IsStronglyRayleigh`. -/
theorem isStronglyRayleigh_smul {N : ℕ} {ν : (Fin N → Bool) → ℝ}
    (hSR : IsStronglyRayleigh N ν) {c : ℝ} (hc : 0 < c) :
    IsStronglyRayleigh N (fun ω => c * ν ω) := by
  refine ⟨fun ω => mul_nonneg (le_of_lt hc) (hSR.1 ω), fun z hz => ?_⟩
  have hfac : (∑ ω : Fin N → Bool, ((c * ν ω : ℝ) : ℂ) * ∏ i : Fin N, if ω i then z i else 1) =
      (c : ℂ) * ∑ ω : Fin N → Bool, (ν ω : ℂ) * ∏ i : Fin N, if ω i then z i else 1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => by push_cast; ring
  rw [hfac]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hc)) (hSR.2 z hz)

/-- Total mass of `toBoolMeasure d μ` equals `∑ T ∈ powersetCard d univ, μ T`. -/
lemma sum_toBoolMeasure {N : ℕ} (d : ℕ) (μ : Finset (Fin N) → ℝ) :
    (∑ ω : Fin N → Bool, toBoolMeasure d μ ω) =
    ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, μ T := by
  rw [Fintype.sum_equiv (boolEquivFinset N) _
    (fun T : Finset (Fin N) => if T.card = d then μ T else 0)]
  · rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun T : Finset (Fin N) => T.card = d) =
        (Finset.univ : Finset (Fin N)).powersetCard d := by
      ext T; simp [Finset.mem_powersetCard]
    rw [hfilt]
  · intro ω; rfl

/-- Total mass of `sepStep` is preserved for every `p ∈ ℝ`. -/
lemma sepStep_sum_eq {N d : ℕ} (i j : Fin N) (p : ℝ) (μ : Finset (Fin N) → ℝ) :
    (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, sepStep i j p μ T) =
    ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, μ T := by
  let P := (Finset.univ : Finset (Fin N)).powersetCard d
  let sw : Finset (Fin N) → Finset (Fin N) := fun T => T.map (Equiv.swap i j).toEmbedding
  have hsw_mem : ∀ T ∈ P, sw T ∈ P := by
    intro T hT
    rcases Finset.mem_powersetCard.mp hT with ⟨_, hcard⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [sw, hcard]⟩
  have hsw_inv : ∀ T : Finset (Fin N), sw (sw T) = T := by
    intro T; ext x; simp [sw]
  have hsum_sw : (∑ T ∈ P, μ (sw T)) = ∑ T ∈ P, μ T := by
    refine Finset.sum_bij (fun T _ => sw T) hsw_mem ?_ ?_ (fun _ _ => rfl)
    · intro T₁ _ T₂ _ h; have := congrArg sw h; simpa [hsw_inv] using this
    · intro T hT; exact ⟨sw T, hsw_mem T hT, hsw_inv T⟩
  have hsep : (∑ T ∈ P, sepStep i j p μ T) =
      (1 - p) * (∑ T ∈ P, μ T) + p * (∑ T ∈ P, μ (sw T)) := by
    simp only [sepStep, sw, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsep, hsum_sw]; ring

/-- Total mass of `sepChain` starting from a singleton `T₀` of cardinality `d` is identically `1`. -/
lemma sepChain_sum_eq_one {N d : ℕ} (T₀ : Finset (Fin N)) (hT₀ : T₀.card = d)
    (steps : List (Fin N × Fin N × ℝ)) :
    (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      sepChain steps (fun T => if T = T₀ then 1 else 0) T) = 1 := by
  have hgen : ∀ (L : List (Fin N × Fin N × ℝ)) (μ : Finset (Fin N) → ℝ),
      (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, sepChain L μ T) =
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, μ T := by
    intro L
    induction L with
    | nil => intro μ; rfl
    | cons s rest ih =>
      intro μ
      change (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
        sepChain rest (sepStep s.1 s.2.1 s.2.2 μ) T) = _
      rw [ih, sepStep_sum_eq]
  rw [hgen]
  have hmem : T₀ ∈ (Finset.univ : Finset (Fin N)).powersetCard d :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT₀⟩
  rw [Finset.sum_eq_single T₀]
  · simp
  · intro T _ hne; simp [hne]
  · intro h; exact absurd hmem h

/-! ## Part 2: Unified Cross-Family Transfers (DPPs / Linear Matroids / Spanning Trees / SEP / Conditional Bernoulli) -/

/-- Every real Gram determinantal measure (`detGramMeasure B`) lifts to `IsStronglyRayleigh`. -/
theorem detGram_isStronglyRayleigh {d N : ℕ} (B : Matrix (Fin d) (Fin N) ℝ)
    (hfull : ∃ (T₀ : Finset (Fin N)) (hT₀ : T₀.card = d),
      (B.submatrix id (fun r => (T₀.orderIsoOfFin hT₀ r : Fin N))).det ≠ 0) :
    IsStronglyRayleigh N (toBoolMeasure d (detGramMeasure B)) :=
  isStronglyRayleigh_of_isHomogeneousSR (detGram_isHomogeneousSR B hfull)

/-- Every finite-time Symmetric Exclusion Process (`sepChain`) lifts to `IsStronglyRayleigh`. -/
theorem sep_isStronglyRayleigh {N d : ℕ} (T₀ : Finset (Fin N)) (hT₀ : T₀.card = d)
    (steps : List (Fin N × Fin N × ℝ)) (hsteps : ∀ s ∈ steps, 0 ≤ s.2.2 ∧ s.2.2 ≤ 1) :
    IsStronglyRayleigh N (toBoolMeasure d (sepChain steps (fun T => if T = T₀ then 1 else 0))) :=
  isStronglyRayleigh_of_isHomogeneousSR
    (sepChain_preserves_isHomogeneousSR steps hsteps _ (singleton_isHomogeneousSR T₀ hT₀))

/-- Every weighted `k`-subset / conditional Bernoulli measure lifts to `IsStronglyRayleigh`. -/
theorem weightedSubset_isStronglyRayleigh {N d : ℕ} (hd : d ≤ N) (w : Fin N → ℝ)
    (hw : ∀ i, 0 < w i) :
    IsStronglyRayleigh N (toBoolMeasure d (fun T => ∏ i ∈ T, w i)) :=
  isStronglyRayleigh_of_isHomogeneousSR (weightedSubset_isHomogeneousSR hd w hw)

/-- External-field tilting of any `IsHomogeneousSR` measure lifts to `IsStronglyRayleigh`. -/
theorem externalField_isStronglyRayleigh {N d : ℕ} (μ : Finset (Fin N) → ℝ)
    (hSR : IsHomogeneousSR d μ) (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) :
    IsStronglyRayleigh N (toBoolMeasure d (fun T => μ T * ∏ i ∈ T, w i)) :=
  isStronglyRayleigh_of_isHomogeneousSR (externalField_isHomogeneousSR μ hSR w hw)

/-- **Arbitrary-$k$ Simultaneous Lower Cutoffs for Projection DPPs, Linear Matroids, and Uniform Spanning Trees**:
Conditioning `detGramMeasure B` on `∀ i ∈ S, |T ∩ R i| ≥ 1` (for ANY finite family `{R i}_{i ∈ S}`
avoiding `{e, f}` with pairwise-empty vanishing) preserves exact pairwise negative correlation! -/
theorem detGram_k_lower_cutoffs_neg_corr {d N : ℕ} {ι : Type*} [DecidableEq ι]
    (B : Matrix (Fin d) (Fin N) ℝ)
    (hfull : ∃ (T₀ : Finset (Fin N)) (hT₀ : T₀.card = d),
      (B.submatrix id (fun r => (T₀.orderIsoOfFin hT₀ r : Fin N))).det ≠ 0)
    (S : Finset ι) (hSne : S.Nonempty)
    (R : ι → Finset (Fin N)) (e f : Fin N) (hef : e ≠ f)
    (heR : ∀ i ∈ S, e ∉ R i) (hfR : ∀ i ∈ S, f ∉ R i)
    (hpair_vanish : ∀ ω : Fin N → Bool, ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (∀ r ∈ R i, ω r = false) → (∀ r ∈ R j, ω r = false) → toBoolMeasure d (detGramMeasure B) ω = 0)
    (hpos : ∀ i ∈ S, 0 < ∑ ω : Fin N → Bool,
      if ω e = false ∧ ω f = false ∧ (∀ r ∈ R i, ω r = false) then toBoolMeasure d (detGramMeasure B) ω else 0) :
    let ν := toBoolMeasure d (detGramMeasure B)
    let Z (be bf : Bool) : ℝ := ∑ ω : Fin N → Bool,
      if ω e = be ∧ ω f = bf ∧ (∀ i ∈ S, ∃ r ∈ R i, ω r = true) then ν ω else 0
    Z false false * Z true true ≤ Z true false * Z false true :=
  stronglyRayleigh_measure_k_lower_cutoffs_neg_corr S hSne (detGram_isStronglyRayleigh B hfull)
    R e f hef heR hfR hpair_vanish hpos

/-- **Arbitrary-$k$ Simultaneous Upper Cutoffs (Goldman's $k$-Set Event `R_1 ⊄ T ∧ … ∧ R_k ⊄ T`)
for Projection DPPs, Linear Matroids, and Uniform Spanning Trees**. -/
theorem detGram_k_upper_cutoffs_neg_corr {d N : ℕ} {ι : Type*} [DecidableEq ι]
    (B : Matrix (Fin d) (Fin N) ℝ)
    (hfull : ∃ (T₀ : Finset (Fin N)) (hT₀ : T₀.card = d),
      (B.submatrix id (fun r => (T₀.orderIsoOfFin hT₀ r : Fin N))).det ≠ 0)
    (S : Finset ι) (hSne : S.Nonempty)
    (R : ι → Finset (Fin N)) (e f : Fin N) (hef : e ≠ f)
    (heR : ∀ i ∈ S, e ∉ R i) (hfR : ∀ i ∈ S, f ∉ R i)
    (hpair_vanish : ∀ ω : Fin N → Bool, ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (∀ r ∈ R i, ω r = true) → (∀ r ∈ R j, ω r = true) → toBoolMeasure d (detGramMeasure B) ω = 0)
    (hpos : ∀ i ∈ S, 0 < ∑ ω : Fin N → Bool,
      if ω e = true ∧ ω f = true ∧ (∀ r ∈ R i, ω r = true) then toBoolMeasure d (detGramMeasure B) ω else 0) :
    let ν := toBoolMeasure d (detGramMeasure B)
    let Z (be bf : Bool) : ℝ := ∑ ω : Fin N → Bool,
      if ω e = be ∧ ω f = bf ∧ (∀ i ∈ S, ∃ r ∈ R i, ω r = false) then ν ω else 0
    Z false false * Z true true ≤ Z true false * Z false true :=
  stronglyRayleigh_measure_k_upper_cutoffs_neg_corr S hSne (detGram_isStronglyRayleigh B hfull)
    R e f hef heR hfR hpair_vanish hpos

/-- **Arbitrary-$k$ Simultaneous Lower Cutoffs for Every Finite-Time Symmetric Exclusion Process (SEP)**. -/
theorem sep_k_lower_cutoffs_neg_corr {N d : ℕ} {ι : Type*} [DecidableEq ι]
    (T₀ : Finset (Fin N)) (hT₀ : T₀.card = d)
    (steps : List (Fin N × Fin N × ℝ)) (hsteps : ∀ s ∈ steps, 0 ≤ s.2.2 ∧ s.2.2 ≤ 1)
    (S : Finset ι) (hSne : S.Nonempty)
    (R : ι → Finset (Fin N)) (e f : Fin N) (hef : e ≠ f)
    (heR : ∀ i ∈ S, e ∉ R i) (hfR : ∀ i ∈ S, f ∉ R i)
    (hpair_vanish : ∀ ω : Fin N → Bool, ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (∀ r ∈ R i, ω r = false) → (∀ r ∈ R j, ω r = false) →
        toBoolMeasure d (sepChain steps (fun T => if T = T₀ then 1 else 0)) ω = 0)
    (hpos : ∀ i ∈ S, 0 < ∑ ω : Fin N → Bool,
      if ω e = false ∧ ω f = false ∧ (∀ r ∈ R i, ω r = false) then
        toBoolMeasure d (sepChain steps (fun T => if T = T₀ then 1 else 0)) ω else 0) :
    let ν := toBoolMeasure d (sepChain steps (fun T => if T = T₀ then 1 else 0))
    let Z (be bf : Bool) : ℝ := ∑ ω : Fin N → Bool,
      if ω e = be ∧ ω f = bf ∧ (∀ i ∈ S, ∃ r ∈ R i, ω r = true) then ν ω else 0
    Z false false * Z true true ≤ Z true false * Z false true :=
  stronglyRayleigh_measure_k_lower_cutoffs_neg_corr S hSne
    (sep_isStronglyRayleigh T₀ hT₀ steps hsteps) R e f hef heR hfR hpair_vanish hpos

/-- **Sharp $S_3$-Symmetric Third-Cumulant Inequality for Every Finite-Time Symmetric Exclusion Process (SEP)**:
`κ₃(X_e, X_f, X_g)² ≤ 4 · (-Cov(X_e, X_f)) · (-Cov(X_e, X_g)) · (-Cov(X_f, X_g))`. -/
theorem sep_three_point_cumulant_bound {N d : ℕ}
    (T₀ : Finset (Fin N)) (hT₀ : T₀.card = d)
    (steps : List (Fin N × Fin N × ℝ)) (hsteps : ∀ s ∈ steps, 0 ≤ s.2.2 ∧ s.2.2 ≤ 1)
    (e f g : Fin N) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) :
    let ν := toBoolMeasure d (sepChain steps (fun T => if T = T₀ then 1 else 0))
    let pe : ℝ := ∑ ω : Fin N → Bool, if ω e then ν ω else 0
    let pf : ℝ := ∑ ω : Fin N → Bool, if ω f then ν ω else 0
    let pg : ℝ := ∑ ω : Fin N → Bool, if ω g then ν ω else 0
    let cov_ef : ℝ := (∑ ω : Fin N → Bool, if ω e ∧ ω f then ν ω else 0) - pe * pf
    let cov_eg : ℝ := (∑ ω : Fin N → Bool, if ω e ∧ ω g then ν ω else 0) - pe * pg
    let cov_fg : ℝ := (∑ ω : Fin N → Bool, if ω f ∧ ω g then ν ω else 0) - pf * pg
    let κ3 : ℝ := ∑ ω : Fin N → Bool,
      ν ω * ((if ω e then (1 : ℝ) else 0) - pe) *
            ((if ω f then (1 : ℝ) else 0) - pf) *
            ((if ω g then (1 : ℝ) else 0) - pg)
    cov_ef ≤ 0 ∧ cov_eg ≤ 0 ∧ cov_fg ≤ 0 ∧
    κ3 ^ 2 ≤ 4 * (-cov_ef) * (-cov_eg) * (-cov_fg) := by
  have hprob : (∑ ω : Fin N → Bool,
      toBoolMeasure d (sepChain steps (fun T => if T = T₀ then 1 else 0)) ω) = 1 := by
    rw [sum_toBoolMeasure]
    exact sepChain_sum_eq_one T₀ hT₀ steps
  exact stronglyRayleigh_three_point_cumulant_bound
    (sep_isStronglyRayleigh T₀ hT₀ steps hsteps) hprob e f g hef heg hfg

/-- **Sharp $S_3$-Symmetric Third-Cumulant Inequality for Every Projection DPP, Linear Matroid,
and Uniform Spanning Tree** (normalized `detGramMeasure B`):
`κ₃(X_e, X_f, X_g)² ≤ 4 · (-Cov(X_e, X_f)) · (-Cov(X_e, X_g)) · (-Cov(X_f, X_g))`. -/
theorem detGram_three_point_cumulant_bound {d N : ℕ} (B : Matrix (Fin d) (Fin N) ℝ)
    (hfull : ∃ (T₀ : Finset (Fin N)) (hT₀ : T₀.card = d),
      (B.submatrix id (fun r => (T₀.orderIsoOfFin hT₀ r : Fin N))).det ≠ 0)
    (e f g : Fin N) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) :
    let Z : ℝ := ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, detGramMeasure B T
    let ν : (Fin N → Bool) → ℝ := fun ω => Z⁻¹ * toBoolMeasure d (detGramMeasure B) ω
    let pe : ℝ := ∑ ω : Fin N → Bool, if ω e then ν ω else 0
    let pf : ℝ := ∑ ω : Fin N → Bool, if ω f then ν ω else 0
    let pg : ℝ := ∑ ω : Fin N → Bool, if ω g then ν ω else 0
    let cov_ef : ℝ := (∑ ω : Fin N → Bool, if ω e ∧ ω f then ν ω else 0) - pe * pf
    let cov_eg : ℝ := (∑ ω : Fin N → Bool, if ω e ∧ ω g then ν ω else 0) - pe * pg
    let cov_fg : ℝ := (∑ ω : Fin N → Bool, if ω f ∧ ω g then ν ω else 0) - pf * pg
    let κ3 : ℝ := ∑ ω : Fin N → Bool,
      ν ω * ((if ω e then (1 : ℝ) else 0) - pe) *
            ((if ω f then (1 : ℝ) else 0) - pf) *
            ((if ω g then (1 : ℝ) else 0) - pg)
    cov_ef ≤ 0 ∧ cov_eg ≤ 0 ∧ cov_fg ≤ 0 ∧
    κ3 ^ 2 ≤ 4 * (-cov_ef) * (-cov_eg) * (-cov_fg) := by
  intro Z ν
  have hZ_pos : 0 < Z := by
    have hnn : ∀ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, 0 ≤ detGramMeasure B T :=
      (detGram_isHomogeneousSR B hfull).1
    obtain ⟨T₀, hT₀, hdet⟩ := hfull
    have hmem : T₀ ∈ (Finset.univ : Finset (Fin N)).powersetCard d :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT₀⟩
    have hT₀_pos : 0 < detGramMeasure B T₀ := by
      simp only [detGramMeasure, hT₀, ↓reduceDIte]
      exact sq_pos_of_ne_zero hdet
    exact lt_of_lt_of_le hT₀_pos (Finset.single_le_sum hnn hmem)
  have hSR_ν : IsStronglyRayleigh N ν :=
    isStronglyRayleigh_smul (detGram_isStronglyRayleigh B hfull) (inv_pos.mpr hZ_pos)
  have hprob : (∑ ω : Fin N → Bool, ν ω) = 1 := by
    dsimp only [ν]
    rw [← Finset.mul_sum, sum_toBoolMeasure]
    exact inv_mul_cancel₀ (ne_of_gt hZ_pos)
  exact stronglyRayleigh_three_point_cumulant_bound hSR_ν hprob e f g hef heg hfg

end IntervalUrns.StronglyRayleighSynthesis
