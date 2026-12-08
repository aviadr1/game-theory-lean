import research.IntervalUrns.StronglyRayleighGoldmanTwoBlocks
import research.IntervalUrns.StronglyRayleighGeneral
import research.IntervalUrns.StronglyRayleighHomogenization
import research.IntervalUrns.StronglyRayleighLadder

/-!
# Multi-Probe All-Minor Two-Block `PF₂` Square & Goldman's Theorem 3 for All Strongly Rayleigh Measures

This file upgrades PR #217 (`StronglyRayleighGoldmanTwoBlocks.lean`) from single-element probes
`e ≠ f` to **arbitrary disjoint multi-element probe blocks `A, B ⊆ Fin n`** and **all higher
minors `(i₁, j₁) < (i₂, j₂)` (`RR2`)** for **every** Strongly Rayleigh measure `μ : (Fin n → Bool) → ℝ`
(homogeneous or non-homogeneous, determinantal or non-determinantal).

## Main Theorems
- `stronglyRayleigh_two_blocks_pf2_multiProbe_rr2`: For every `IsStronglyRayleigh n μ`, every
  pairwise disjoint `A, B, R₁, R₂ : Finset (Fin n)`, and every `α₁, α₂ ∈ [0, 1]`, the `(A, B)`
  count-marginal table
  `M(i, j) = ∑_{ω : |ω ∩ A| = i, |ω ∩ B| = j} μ(ω) * 1_{ω ∩ R₁ ≠ ∅}^{(α₁)} * 1_{ω ∩ R₂ ≠ ∅}^{(α₂)}`
  is `RR2`: `M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁` for **all** `i₁ ≤ i₂` and `j₁ ≤ j₂`.
- `stronglyRayleigh_goldman_theorem3_multiProbe_rr2`: Corollary at `α₁ = α₂ = 0` (Goldman's
  Theorem 3 for multi-element probe blocks and all higher minors `(i₁, j₁) < (i₂, j₂)`).

## Proof Architecture
1. **Strictly positive SR perturbation (`srMobiusAll`, `srFullPos`)**: Composing `srShift n ε` with
   the all-coordinate Möbius map `z_i ↦ z_i / (1 + ε z_i)` produces `srFullPos n ε μ`, which is
   `IsStronglyRayleigh n`, assigns strictly positive weight to every `ω ∈ {0, 1}^n`, and converges
   to `μ` as `ε → 0⁺`.
2. **Block symmetrization via Grace–Walsh–Szegő (`symBlock`, `isStronglyRayleigh_symBlock_of_pos`)**:
   Averaging `μ` uniformly over subsets of `A` of the same cardinality preserves nonvanishing on
   `ℍ^n` by `grace_walsh_szego_uhp` (`StronglyRayleighGeneral.lean`). For strictly positive
   measures, `norm_eval_ge_pow_of_roots_far` (`StronglyRayleighHomogenization.lean`) upgrades
   nonvanishing on `ℍ^n` to full `IsStronglyRayleigh n`.
3. **External-field pinning limit (`srPinField`, `twoBlockEntry_pin_rr2`)**: Weighting coordinates in
   `P_true` by `1` vs `ε` and coordinates in `P_false` by `ε` vs `1` preserves `IsStronglyRayleigh n`
   for all `ε > 0`. Applying `stronglyRayleigh_two_blocks_pf2_rr2` and taking `ε → 0⁺` yields the
   `(e, f)` `RR2` inequality on the pinned configuration slice.
4. **Adjacent minors + 2D telescoping (`rr2_of_pos_adjacent`)**: Pinning `i` elements of `A \ {e}`
   to `true` and `j` elements of `B \ {f}` to `true` in `symBlock (symBlock ν A) B` makes the
   binomial denominators `C(|A|, i) C(|B|, j)` cancel identically, yielding every adjacent minor
   `M(i, j) M(i+1, j+1) ≤ M(i+1, j) M(i, j+1)`. Strict positivity chains these to all `(i₁, j₁) < (i₂, j₂)`,
   and taking `ε → 0⁺` removes the perturbation.
-/

open scoped BigOperators Topology
open Filter

namespace IntervalUrns.StronglyRayleighTwoBlocksMultiProbe

open IntervalUrns.MobiusRayleighContraction
open IntervalUrns.StronglyRayleighGoldmanTwoBlocks
open IntervalUrns.StronglyRayleighGeneral
open IntervalUrns.StronglyRayleighHomogenization
open IntervalUrns.StronglyRayleighLadder

private lemma cont_fsum {ι : Type} {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) (f : ι → ℝ → α) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma cont_fprod {ι : Type} {α : Type*} [CommMonoid α] [TopologicalSpace α]
    [ContinuousMul α] (s : Finset ι) (f : ι → ℝ → α) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### Part 1: Strictly Positive Strongly Rayleigh Perturbation (`srMobiusAll`, `srFullPos`) -/

/-- All-coordinate Möbius perturbation `srMobiusAll n ε μ` whose generating polynomial is
`(∏ i, (1 + ε z_i)) * g_μ(z_i / (1 + ε z_i))`. -/
def srMobiusAll (n : ℕ) (ε : ℝ) (μ : (Fin n → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun ω => ∑ τ : Fin n → Bool,
    if ∀ i, τ i = true → ω i = true
    then μ τ * ε ^ (Finset.univ.filter (fun i : Fin n => ω i = true ∧ τ i = false)).card
    else 0

lemma srMobiusAll_genPoly {n : ℕ} (ε : ℝ) (μ : (Fin n → Bool) → ℝ) (z : Fin n → ℂ)
    (hne : ∀ i : Fin n, 1 + (ε : ℂ) * z i ≠ 0) :
    srEvalC (srMobiusAll n ε μ) z =
      (∏ i : Fin n, (1 + (ε : ℂ) * z i)) *
        srEvalC μ (fun i => z i / (1 + (ε : ℂ) * z i)) := by
  unfold srEvalC srMobiusAll
  simp only [Complex.ofReal_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hterm :
      (∏ i : Fin n, (1 + (ε : ℂ) * z i)) *
        ((μ τ : ℂ) * ∏ i : Fin n, if τ i then z i / (1 + (ε : ℂ) * z i) else 1) =
      (μ τ : ℂ) * ∏ i : Fin n, if τ i then z i else (ε : ℂ) * z i + 1 := by
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    cases τ i
    · simp [add_comm]
    · simp only [↓reduceIte]; exact mul_div_cancel₀ (z i) (hne i)
  rw [hterm]
  let F : Finset (Fin n) := Finset.univ.filter (fun i => τ i = false)
  let T : Finset (Fin n) := Finset.univ.filter (fun i => τ i = true)
  have hprod_split :
      (∏ i : Fin n, if τ i then z i else (ε : ℂ) * z i + 1) =
      (∏ i ∈ T, z i) * ∏ i ∈ F, ((ε : ℂ) * z i + 1) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => τ i = true)]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
    · have hF : Finset.univ.filter (fun i : Fin n => ¬ τ i = true) = F := by
        ext i; cases τ i <;> simp [F]
      rw [hF]
      refine Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
  rw [hprod_split, Finset.prod_add, Finset.mul_sum, Finset.mul_sum]
  symm
  have hite : ∀ x : Fin n → Bool,
      ((if ∀ i, τ i = true → x i = true then μ τ * ε ^ (Finset.univ.filter (fun i : Fin n => x i = true ∧ τ i = false)).card else 0 : ℝ) : ℂ) *
        (∏ i : Fin n, if x i then z i else 1) =
      if ∀ i, τ i = true → x i = true then
        ((μ τ * ε ^ (Finset.univ.filter (fun i : Fin n => x i = true ∧ τ i = false)).card : ℝ) : ℂ) *
          (∏ i : Fin n, if x i then z i else 1)
      else 0 := fun x => by split_ifs <;> simp
  simp_rw [hite]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun A _ => fun i => decide (i ∈ T ∪ A)) ?_ ?_ ?_ ?_
  · intro A _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
    simp only [decide_eq_true_eq, Finset.mem_union, T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inl hi
  · intro A₁ hA₁ A₂ hA₂ heq
    have hA₁F : A₁ ⊆ F := Finset.mem_powerset.mp hA₁
    have hA₂F : A₂ ⊆ F := Finset.mem_powerset.mp hA₂
    ext i
    have hi := congrFun heq i
    simp only [decide_eq_decide, Finset.mem_union] at hi
    constructor
    · intro h1
      have hnotT : i ∉ T := by
        have hF := (Finset.mem_filter.mp (hA₁F h1)).2
        simp [T, hF]
      exact (hi.mp (Or.inr h1)).resolve_left hnotT
    · intro h2
      have hnotT : i ∉ T := by
        have hF := (Finset.mem_filter.mp (hA₂F h2)).2
        simp [T, hF]
      exact (hi.mpr (Or.inr h2)).resolve_left hnotT
  · intro ω hω
    have hle := (Finset.mem_filter.mp hω).2
    let A : Finset (Fin n) := Finset.univ.filter (fun i => ω i = true ∧ τ i = false)
    refine ⟨A, Finset.mem_powerset.mpr fun i hi => Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.2⟩, ?_⟩
    funext i
    simp only [A, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hωi : ω i <;> cases hτi : τ i <;> simp
    · exact absurd (hle i hτi) (by simp [hωi])
  · intro A hA
    have hAF : A ⊆ F := Finset.mem_powerset.mp hA
    have hdisj : Disjoint T A := by
      rw [Finset.disjoint_left]
      intro i hiT hiA
      have h1 := (Finset.mem_filter.mp hiT).2
      have h2 := (Finset.mem_filter.mp (hAF hiA)).2
      rw [h1] at h2; cases h2
    have hfilt : Finset.univ.filter (fun i : Fin n => decide (i ∈ T ∪ A) = true ∧ τ i = false) = A := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_union]
      constructor
      · rintro ⟨hT | hAi, hτf⟩
        · have h1 := (Finset.mem_filter.mp hT).2; rw [h1] at hτf; cases hτf
        · exact hAi
      · intro hAi; exact ⟨Or.inr hAi, (Finset.mem_filter.mp (hAF hAi)).2⟩
    have hprod_z : (∏ i : Fin n, if decide (i ∈ T ∪ A) then z i else 1) =
        (∏ i ∈ T, z i) * (∏ i ∈ A, z i) := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, ← Finset.prod_union hdisj]
      congr 1; ext i; simp
    rw [hfilt, hprod_z, Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]
    push_cast; ring

/-- `srMobiusAll n ε` preserves `IsStronglyRayleigh n` for every `ε ≥ 0`. -/
lemma isStronglyRayleigh_srMobiusAll {n : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsStronglyRayleigh n (srMobiusAll n ε μ) := by
  refine ⟨fun ω => Finset.sum_nonneg fun τ _ => by
      split_ifs
      · exact mul_nonneg (hSR.1 τ) (pow_nonneg hε _)
      · exact le_rfl,
    fun z hz => ?_⟩
  have hstep : ∀ i : Fin n,
      1 + (ε : ℂ) * z i ≠ 0 ∧
      (0 < (z i / (1 + (ε : ℂ) * z i)).im ∨
        ((z i / (1 + (ε : ℂ) * z i)).im = 0 ∧ 0 < (z i / (1 + (ε : ℂ) * z i)).re)) := fun i => by
    rcases hz i with him | ⟨him0, hre⟩
    · have h := im_mobius_pos ε him
      exact ⟨h.1, Or.inl h.2⟩
    · have hpos : 0 < 1 + ε * (z i).re := by nlinarith
      have hden : 1 + (ε : ℂ) * z i = ((1 + ε * (z i).re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [him0]
      have hz_eq : z i = ((z i).re : ℂ) := by apply Complex.ext <;> simp [him0]
      have hq : z i / (1 + (ε : ℂ) * z i) = (((z i).re / (1 + ε * (z i).re) : ℝ) : ℂ) := by
        rw [hden]; conv_lhs => arg 1; rw [hz_eq]
        exact (Complex.ofReal_div _ _).symm
      refine ⟨by rw [hden]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos),
        Or.inr ⟨by rw [hq, Complex.ofReal_im], by rw [hq, Complex.ofReal_re]; exact div_pos hre hpos⟩⟩
  change srEvalC (srMobiusAll n ε μ) z ≠ 0
  rw [srMobiusAll_genPoly ε μ z (fun i => (hstep i).1)]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (hstep i).1) ?_
  exact hSR.2 (fun i => z i / (1 + (ε : ℂ) * z i)) (fun i => (hstep i).2)

/-- Full strictly positive Strongly Rayleigh perturbation: `srFullPos n ε μ := srMobiusAll n ε (srShift n ε μ)`. -/
def srFullPos (n : ℕ) (ε : ℝ) (μ : (Fin n → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  srMobiusAll n ε (srShift n ε μ)

lemma isStronglyRayleigh_srFullPos {n : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ) {ε : ℝ} (hε : 0 < ε) :
    IsStronglyRayleigh n (srFullPos n ε μ) ∧ ∀ ω : Fin n → Bool, 0 < srFullPos n ε μ ω := by
  obtain ⟨hSRs, hpos0⟩ := isStronglyRayleigh_shift hSR hε
  refine ⟨isStronglyRayleigh_srMobiusAll hSRs (le_of_lt hε), fun ω => ?_⟩
  unfold srFullPos srMobiusAll
  refine Finset.sum_pos' (fun τ _ => by
    split_ifs
    · exact mul_nonneg (hSRs.1 τ) (pow_nonneg (le_of_lt hε) _)
    · exact le_rfl)
    ⟨fun _ => false, Finset.mem_univ _, by
      simp only [Bool.false_eq_true, false_implies, implies_true, ↓reduceIte]
      exact mul_pos hpos0 (pow_pos hε _)⟩

lemma srFullPos_zero {n : ℕ} (μ : (Fin n → Bool) → ℝ) (ω : Fin n → Bool) :
    srFullPos n 0 μ ω = μ ω := by
  have hshift0 : ∀ τ, srShift n 0 μ τ = μ τ := fun τ => by
    unfold srShift
    rw [Finset.sum_eq_single τ]
    · simp
    · intro σ _ hne
      split_ifs with hle
      · have hex : ∃ i, σ i = true ∧ τ i = false := by
          by_contra hall; push Not at hall
          apply hne; funext i
          cases hσ : σ i <;> cases hτ : τ i <;> simp_all
        obtain ⟨i, hi⟩ := hex
        have hpos : 0 < (Finset.univ.filter (fun j : Fin n => σ j = true ∧ τ j = false)).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        rw [zero_pow (by omega), mul_zero]
      · rfl
    · intro h; exact absurd (Finset.mem_univ τ) h
  unfold srFullPos srMobiusAll
  rw [Finset.sum_eq_single ω]
  · simp [hshift0]
  · intro τ _ hne
    split_ifs with hle
    · have hex : ∃ i, ω i = true ∧ τ i = false := by
        by_contra hall; push Not at hall
        apply hne; funext i
        cases hω : ω i <;> cases hτ : τ i <;> simp_all
      obtain ⟨i, hi⟩ := hex
      have hpos : 0 < (Finset.univ.filter (fun j : Fin n => ω j = true ∧ τ j = false)).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      rw [zero_pow (by omega), mul_zero]
    · rfl
  · intro h; exact absurd (Finset.mem_univ ω) h

lemma continuous_srFullPos {n : ℕ} (μ : (Fin n → Bool) → ℝ) (ω : Fin n → Bool) :
    Continuous (fun ε : ℝ => srFullPos n ε μ ω) := by
  have hshift : ∀ τ, Continuous (fun ε : ℝ => srShift n ε μ τ) := fun τ => by
    unfold srShift
    refine cont_fsum Finset.univ _ fun σ _ => ?_
    split_ifs
    · exact continuous_const.mul (continuous_pow _)
    · exact continuous_const
  unfold srFullPos srMobiusAll
  refine cont_fsum Finset.univ _ fun τ _ => ?_
  split_ifs
  · exact (hshift τ).mul (continuous_pow _)
  · exact continuous_const

/-! ### Part 2: Upgrading Strict-UHP Stability to Full `IsStronglyRayleigh` & Block Symmetrization -/

/-- For any strictly positive measure `ν > 0` on `{0, 1}^n`, nonvanishing of `srEvalC ν` on `ℍ^n`
implies full `IsStronglyRayleigh n ν` (on `(ℍ ∪ ℝ_{>0})^n`) via `norm_eval_ge_pow_of_roots_far`! -/
lemma isStronglyRayleigh_of_uhp_pos {n : ℕ} {ν : (Fin n → Bool) → ℝ}
    (hpos : ∀ ω, 0 < ν ω)
    (huhp : ∀ z : Fin n → ℂ, (∀ i, 0 < (z i).im) → srEvalC ν z ≠ 0) :
    IsStronglyRayleigh n ν := by
  refine ⟨fun ω => le_of_lt (hpos ω), fun z hz => ?_⟩
  let Ipos : Finset (Fin n) := Finset.univ.filter (fun i => 0 < (z i).im)
  let Ireal : Finset (Fin n) := Finset.univ.filter (fun i => ¬ 0 < (z i).im)
  by_cases hIpos : Ipos = ∅
  · -- Every coordinate is strictly positive real: every term has `im = 0` and `re > 0`!
    have hre : ∀ i : Fin n, (z i).im = 0 ∧ 0 < (z i).re := fun i => by
      rcases hz i with him | h
      · exfalso
        have : i ∈ Ipos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, him⟩
        rw [hIpos] at this; exact Finset.notMem_empty i this
      · exact h
    have hsum_pos : 0 < (srEvalC ν z).re := by
      unfold srEvalC
      rw [Complex.re_sum]
      refine Finset.sum_pos (fun ω _ => ?_) Finset.univ_nonempty
      have hprod_eq : (∏ i : Fin n, if ω i then z i else 1) =
          ((∏ i : Fin n, if ω i then (z i).re else 1 : ℝ) : ℂ) := by
        push_cast
        refine Finset.prod_congr rfl fun i _ => ?_
        cases ω i
        · simp
        · simp only [↓reduceIte]; apply Complex.ext <;> simp [(hre i).1]
      rw [hprod_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_pos (hpos ω) (Finset.prod_pos fun i _ => by cases ω i; exact zero_lt_one; exact (hre i).2)
    intro h0; change srEvalC ν z = 0 at h0; rw [h0, Complex.zero_re] at hsum_pos; linarith
  · -- At least one coordinate has `0 < (z i).im`. Let `m := min_{i ∈ Ipos} (z i).im > 0`.
    have hne : Ipos.Nonempty := Finset.nonempty_iff_ne_empty.mpr hIpos
    let m : ℝ := (Ipos.image (fun i => (z i).im)).min' (hne.image _)
    have hm_pos : 0 < m := by
      have hmem := Finset.min'_mem (Ipos.image (fun i => (z i).im)) (hne.image _)
      obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
      dsimp only [m]; rw [← heq]; exact (Finset.mem_filter.mp hi).2
    have hm_le : ∀ i ∈ Ipos, m ≤ (z i).im := fun i hi =>
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)
    have hIreal_pos : ∀ i ∈ Ireal, (z i).im = 0 ∧ 0 < (z i).re := fun i hi => by
      have hnot := (Finset.mem_filter.mp hi).2
      exact (hz i).resolve_left hnot
    -- Univariate polynomial `p δ t := srEvalC ν (fun i => if i ∈ Ipos then z i + t else z i + δ * I)`!
    let p (δ : ℝ) : Polynomial ℂ :=
      ∑ ω : Fin n → Bool,
        Polynomial.C ((ν ω : ℂ) * ∏ i ∈ Ireal, if ω i then z i + (δ : ℂ) * Complex.I else 1) *
          ∏ i ∈ Ipos, if ω i then Polynomial.C (z i) + Polynomial.X else 1
    have hp_eval : ∀ δ : ℝ, ∀ t : ℂ,
        (p δ).eval t = srEvalC ν (fun i => if i ∈ Ipos then z i + t else z i + (δ : ℂ) * Complex.I) := by
      intro δ t
      unfold p srEvalC
      change (Polynomial.evalRingHom t) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        ← Polynomial.coe_evalRingHom, map_prod]
      have hpart : (∏ i : Fin n, if ω i then (if i ∈ Ipos then z i + t else z i + (δ : ℂ) * Complex.I) else 1) =
          (∏ i ∈ Ireal, if ω i then z i + (δ : ℂ) * Complex.I else 1) *
          (∏ i ∈ Ipos, if ω i then z i + t else 1) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => ¬ 0 < (z i).im)]
        congr 1
        · refine Finset.prod_congr rfl fun i hi => by
            have hni : i ∉ Ipos := by simp [Ipos, (Finset.mem_filter.mp hi).2]
            simp [hni]
        · have hIp : Finset.univ.filter (fun i : Fin n => ¬ ¬ 0 < (z i).im) = Ipos := by
            ext i; simp [Ipos]
          rw [hIp]
          refine Finset.prod_congr rfl fun i hi => by simp [hi]
      rw [hpart, mul_assoc]; congr 2
      refine Finset.prod_congr rfl fun i _ => ?_
      cases ω i <;> simp
    -- Leading coefficient of `p δ` at degree `Ipos.card`!
    let leadC (δ : ℝ) : ℂ :=
      ∑ ω : Fin n → Bool,
        if ∀ i ∈ Ipos, ω i = true
        then (ν ω : ℂ) * ∏ i ∈ Ireal, if ω i then z i + (δ : ℂ) * Complex.I else 1
        else 0
    have hlead0_pos : 0 < (leadC 0).re := by
      unfold leadC
      rw [Complex.re_sum]
      refine Finset.sum_pos' (fun ω _ => ?_) ⟨fun _ => true, Finset.mem_univ _, ?_⟩
      · split_ifs
        · have hpr : (∏ i ∈ Ireal, if ω i then z i + ((0 : ℝ) : ℂ) * Complex.I else 1) =
              ((∏ i ∈ Ireal, if ω i then (z i).re else 1 : ℝ) : ℂ) := by
            push_cast; refine Finset.prod_congr rfl fun i hi => ?_
            cases ω i; simp; simp only [↓reduceIte, zero_mul, add_zero]
            apply Complex.ext <;> simp [(hIreal_pos i hi).1]
          rw [hpr, ← Complex.ofReal_mul, Complex.ofReal_re]
          exact mul_nonneg (le_of_lt (hpos ω)) (Finset.prod_nonneg fun i hi => by
            cases ω i; exact zero_le_one; exact le_of_lt (hIreal_pos i hi).2)
        · simp
      · simp only [implies_true, ↓reduceIte]
        have hpr : (∏ i ∈ Ireal, (z i + ((0 : ℝ) : ℂ) * Complex.I)) =
            ((∏ i ∈ Ireal, (z i).re : ℝ) : ℂ) := by
          push_cast; refine Finset.prod_congr rfl fun i hi => ?_
          simp only [zero_mul, add_zero]; apply Complex.ext <;> simp [(hIreal_pos i hi).1]
        rw [hpr, ← Complex.ofReal_mul, Complex.ofReal_re]
        exact mul_pos (hpos _) (Finset.prod_pos fun i hi => (hIreal_pos i hi).2)
    -- Degree of each summand in `p δ` is `≤ Ipos.card`, with exact coeff `leadC δ` at `Ipos.card`!
    have hp_deg_le : ∀ δ : ℝ, (p δ).natDegree ≤ Ipos.card := fun δ => by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun ω _ => ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc ∑ i ∈ Ipos, (if ω i then Polynomial.C (z i) + Polynomial.X else (1 : Polynomial ℂ)).natDegree
          ≤ ∑ _i ∈ Ipos, 1 := Finset.sum_le_sum fun i _ => by
            cases ω i
            · simp
            · simp only [↓reduceIte]; rw [add_comm, Polynomial.natDegree_X_add_C]
        _ = Ipos.card := by simp
    have hp_coeff_top : ∀ δ : ℝ, (p δ).coeff Ipos.card = leadC δ := fun δ => by
      unfold p leadC
      change (Polynomial.lcoeff ℂ Ipos.card) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      change (Polynomial.C ((ν ω : ℂ) * ∏ i ∈ Ireal, if ω i then z i + (δ : ℂ) * Complex.I else 1) *
        ∏ i ∈ Ipos, if ω i then Polynomial.C (z i) + Polynomial.X else 1).coeff Ipos.card = _
      rw [Polynomial.coeff_C_mul]
      by_cases hall : ∀ i ∈ Ipos, ω i = true
      · rw [ite_eq_left_iff.mpr fun hn => absurd hall hn]
        have hprod : (∏ i ∈ Ipos, if ω i then Polynomial.C (z i) + Polynomial.X else (1 : Polynomial ℂ)) =
            ∏ i ∈ Ipos, (Polynomial.X + Polynomial.C (z i)) :=
          Finset.prod_congr rfl fun i hi => by simp [hall i hi, add_comm]
        rw [hprod]
        have hmonic : (∏ i ∈ Ipos, (Polynomial.X + Polynomial.C (z i))).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C (z i)
        have hdeg : (∏ i ∈ Ipos, (Polynomial.X + Polynomial.C (z i))).natDegree = Ipos.card := by
          rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C (z i)]
          simp
        have hl := hmonic.leadingCoeff
        rw [Polynomial.leadingCoeff, hdeg] at hl
        rw [hl, mul_one]
      · simp only [hall, ↓reduceIte]
        push Not at hall
        obtain ⟨i₀, hi₀, hωi₀⟩ := hall
        have hlt : (∏ i ∈ Ipos, if ω i then Polynomial.C (z i) + Polynomial.X else (1 : Polynomial ℂ)).natDegree <
            Ipos.card := by
          refine lt_of_le_of_lt (Polynomial.natDegree_prod_le _ _) ?_
          rw [← Finset.add_sum_erase Ipos _ hi₀]
          have h0 : (if ω i₀ then Polynomial.C (z i₀) + Polynomial.X else (1 : Polynomial ℂ)).natDegree = 0 := by
            rw [ite_eq_right_iff.mpr (fun h => absurd h hωi₀), Polynomial.natDegree_one]
          have hrest : ∑ i ∈ Ipos.erase i₀,
              (if ω i then Polynomial.C (z i) + Polynomial.X else (1 : Polynomial ℂ)).natDegree ≤
              (Ipos.erase i₀).card := by
            calc _ ≤ ∑ _i ∈ Ipos.erase i₀, 1 := Finset.sum_le_sum fun i _ => by
                  cases ω i; simp; simp only [↓reduceIte]; rw [add_comm, Polynomial.natDegree_X_add_C]
              _ = (Ipos.erase i₀).card := by simp
          have hcard := Finset.card_erase_lt_of_mem hi₀
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    -- Continuity of `leadC δ` and `p δ.eval 0` as `δ → 0⁺`!
    have hcont_lead : Continuous leadC := by
      unfold leadC
      refine cont_fsum Finset.univ _ fun ω _ => ?_
      split_ifs
      · refine continuous_const.mul (cont_fprod Ireal _ fun i _ => ?_)
        cases ω i
        · exact continuous_const
        · exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      · exact continuous_const
    have hcont_eval0 : Continuous (fun δ : ℝ => (p δ).eval 0) := by
      have heq : (fun δ : ℝ => (p δ).eval 0) =
          fun (δ : ℝ) => srEvalC ν (fun i => if i ∈ Ipos then z i + 0 else z i + (δ : ℂ) * Complex.I) :=
        funext fun δ => hp_eval δ 0
      rw [heq]; unfold srEvalC
      refine cont_fsum Finset.univ _ fun ω _ =>
        continuous_const.mul (cont_fprod Finset.univ _ fun i _ => ?_)
      cases ω i
      · exact continuous_const
      · by_cases hi : i ∈ Ipos
        · simp only [hi, ↓reduceIte]; exact continuous_const
        · simp only [hi, ↓reduceIte]
          exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hev_lead : ∀ᶠ (k : ℕ) in atTop, (leadC 0).re / 2 ≤ ‖leadC ((1 : ℝ) / ((k : ℝ) + 1))‖ := by
      have htend : Tendsto (fun k : ℕ => ‖leadC ((1 : ℝ) / ((k : ℝ) + 1))‖) atTop (𝓝 ‖leadC 0‖) :=
        ((hcont_lead.norm).tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      have hlt : (leadC 0).re / 2 < ‖leadC 0‖ := by
        have := Complex.re_le_norm (leadC 0); linarith
      exact (htend.eventually (lt_mem_nhds hlt)).mono fun _ h => le_of_lt h
    have hbound : ∀ᶠ (k : ℕ) in atTop,
        ((leadC 0).re / 2) * m ^ Ipos.card ≤ ‖(p ((1 : ℝ) / ((k : ℝ) + 1))).eval 0‖ := by
      refine hev_lead.mono fun k hk => ?_
      set δ : ℝ := (1 : ℝ) / ((k : ℝ) + 1)
      have hδ_pos : 0 < δ := by positivity
      have hlead_ne : leadC δ ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hk; linarith
      have hp_deg : (p δ).natDegree = Ipos.card :=
        le_antisymm (hp_deg_le δ) (Polynomial.le_natDegree_of_ne_zero (by rw [hp_coeff_top]; exact hlead_ne))
      have hp_ne : p δ ≠ 0 := by
        intro h0
        have h0' := congrArg (fun q => q.coeff Ipos.card) h0
        rw [hp_coeff_top, Polynomial.coeff_zero] at h0'
        exact hlead_ne h0'
      have hfar : ∀ r ∈ (p δ).roots, m ≤ ‖(0 : ℂ) - r‖ := fun r hr => by
        have hroot : (p δ).eval r = 0 := (Polynomial.mem_roots hp_ne).mp hr
        rw [hp_eval δ r] at hroot
        have hnot : ¬ ∀ i : Fin n, 0 < (if i ∈ Ipos then z i + r else z i + (δ : ℂ) * Complex.I).im :=
          fun hall => huhp _ hall hroot
        push Not at hnot
        obtain ⟨i, hi⟩ := hnot
        by_cases hiP : i ∈ Ipos
        · simp only [hiP, ↓reduceIte, Complex.add_im] at hi
          have hmi := hm_le i hiP
          have hrim : m ≤ -r.im := by linarith
          calc m ≤ |(-r).im| := by rw [Complex.neg_im]; exact hrim.trans (le_abs_self _)
            _ ≤ ‖-r‖ := Complex.abs_im_le_norm (-r)
            _ = ‖(0 : ℂ) - r‖ := by simp
        · simp only [hiP, ↓reduceIte, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] at hi
          have hiR : i ∈ Ireal := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simpa [Ipos] using hiP⟩
          rw [(hIreal_pos i hiR).1, zero_add] at hi
          linarith
      have hlow := norm_eval_ge_pow_of_roots_far (p δ) hp_ne 0 (le_of_lt hm_pos) hfar
      rw [Polynomial.leadingCoeff, hp_deg, hp_coeff_top δ] at hlow
      calc ((leadC 0).re / 2) * m ^ Ipos.card
          ≤ ‖leadC δ‖ * m ^ Ipos.card := mul_le_mul_of_nonneg_right hk (pow_nonneg (le_of_lt hm_pos) _)
        _ ≤ ‖(p δ).eval 0‖ := hlow
    have htend0 : Tendsto (fun k : ℕ => ‖(p ((1 : ℝ) / ((k : ℝ) + 1))).eval 0‖) atTop (𝓝 ‖(p 0).eval 0‖) :=
      ((hcont_eval0.norm).tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim_ge : ((leadC 0).re / 2) * m ^ Ipos.card ≤ ‖(p 0).eval 0‖ :=
      ge_of_tendsto htend0 hbound
    have hp0_eq : (p 0).eval 0 = srEvalC ν z := by
      rw [hp_eval 0 0]; congr 1; funext i; split_ifs <;> simp
    rw [hp0_eq] at hlim_ge
    intro h0; change srEvalC ν z = 0 at h0; rw [h0, norm_zero] at hlim_ge
    have hpos_lhs : 0 < ((leadC 0).re / 2) * m ^ Ipos.card :=
      mul_pos (by linarith) (pow_pos hm_pos _)
    linarith

/-- Block symmetrization `symBlock μ A`: averages `μ` uniformly over all configurations agreeing
with `ω` outside `A` and having the same cardinality on `A`. -/
noncomputable def symBlock {n : ℕ} (μ : (Fin n → Bool) → ℝ) (A : Finset (Fin n)) :
    (Fin n → Bool) → ℝ :=
  fun ω =>
    (∑ ω' : Fin n → Bool,
      if (∀ i, i ∉ A → ω' i = ω i) ∧
         (A.filter (fun i => ω' i = true)).card = (A.filter (fun i => ω i = true)).card
      then μ ω' else 0) /
    ((Nat.choose A.card (A.filter (fun i => ω i = true)).card : ℕ) : ℝ)

lemma symBlock_pos_of_pos {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hpos : ∀ ω, 0 < μ ω)
    (A : Finset (Fin n)) (ω : Fin n → Bool) :
    0 < symBlock μ A ω := by
  unfold symBlock
  have hle : (A.filter (fun i => ω i = true)).card ≤ A.card := Finset.card_filter_le _ _
  refine div_pos (Finset.sum_pos' (fun ω' _ => by split_ifs; exact le_of_lt (hpos ω'); exact le_rfl)
    ⟨ω, Finset.mem_univ ω, by simp [hpos ω]⟩)
    (Nat.cast_pos.mpr (Nat.choose_pos hle))

/-- **Grace–Walsh–Szegő Block Symmetrization Theorem**:
If `μ` is `IsStronglyRayleigh n`, then `symBlock μ A` has nonvanishing generating polynomial on `ℍ^n`! -/
lemma symBlock_uhp_ne_zero {n : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ) (A : Finset (Fin n))
    (z : Fin n → ℂ) (hz : ∀ i, 0 < (z i).im) :
    srEvalC (symBlock μ A) z ≠ 0 := by
  let e : A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let p : Polynomial ℂ :=
    ∑ ω : Fin n → Bool,
      Polynomial.C ((μ ω : ℂ) * ∏ i ∈ Finset.univ \ A, if ω i then z i else 1) *
        Polynomial.X ^ (A.filter (fun i => ω i = true)).card
  have hp_deg : p.natDegree ≤ A.card := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun ω _ => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]
    exact Finset.card_filter_le _ _
  have hp_eval : ∀ y : ℂ, p.eval y = srEvalC μ (fun i => if i ∈ A then y else z i) := fun y => by
    unfold p srEvalC
    change (Polynomial.evalRingHom y) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      mul_assoc]
    congr 1
    rw [← Finset.prod_sdiff (Finset.subset_univ A)]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => by
        simp [(Finset.mem_sdiff.mp hi).2]
    · have h1 : (∏ i ∈ A, if ω i then (if i ∈ A then y else z i) else 1) =
          ∏ i ∈ A, if ω i then y else 1 :=
        Finset.prod_congr rfl fun i hi => by simp [hi]
      rw [h1, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hp_no : ∀ y : ℂ, 0 < y.im → p.eval y ≠ 0 := fun y hy => by
    rw [hp_eval y]
    exact hSR.2 (fun i => if i ∈ A then y else z i) (fun i => Or.inl (by split_ifs; exact hy; exact hz i))
  let w : Fin A.card → ℂ := fun j => z (e.symm j).1
  have hpol_ne : polarize A.card p w ≠ 0 :=
    grace_walsh_szego_uhp A.card p hp_deg hp_no w (fun j => hz (e.symm j).1)
  suffices hEq : srEvalC (symBlock μ A) z = polarize A.card p w by
    rw [hEq]; exact hpol_ne
  -- Match `srEvalC (symBlock μ A) z` with `polarize A.card p w`!
  have hp_coeff : ∀ k, p.coeff k =
      ∑ ω' : Fin n → Bool, if (A.filter (fun i => ω' i = true)).card = k then
        (μ ω' : ℂ) * ∏ i ∈ Finset.univ \ A, if ω' i then z i else 1 else 0 := fun k => by
    unfold p
    change (Polynomial.lcoeff ℂ k) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    change (Polynomial.C _ * Polynomial.X ^ _).coeff k = _
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : (A.filter (fun i => ω' i = true)).card = k
    · simp [h]
    · simp [h, Ne.symm h]
  have hpow_bij : ∀ k : ℕ,
      (∑ W ∈ (Finset.univ : Finset (Fin A.card)).powersetCard k, ∏ j ∈ W, w j) =
      ∑ S ∈ A.powersetCard k, ∏ i ∈ S, z i := fun k => by
    let emb : Fin A.card ↪ Fin n := ⟨fun j => (e.symm j).1, fun a b h => e.symm.injective (Subtype.ext h)⟩
    refine Finset.sum_bij (fun W _ => W.map emb) ?_ ?_ ?_ ?_
    · intro W hW
      obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hW
      refine Finset.mem_powersetCard.mpr ⟨fun i hi => ?_, by simp [hcard]⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact (e.symm j).2
    · intro W₁ _ W₂ _ heq
      ext j
      have h1 := Finset.ext_iff.mp heq (emb j)
      simpa only [Finset.mem_map_equiv, Finset.mem_map, emb.injective.eq_iff, exists_eq_right] using h1
    · intro S hS
      obtain ⟨hSA, hcard⟩ := Finset.mem_powersetCard.mp hS
      let embS : {x // x ∈ S} ↪ Fin A.card := ⟨fun x => e ⟨x.1, hSA x.2⟩,
        fun a b h => Subtype.ext (congrArg (fun y : A => y.1) (e.injective h))⟩
      let W : Finset (Fin A.card) := S.attach.map embS
      refine ⟨W, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [W, hcard]⟩, ?_⟩
      ext i; simp only [W, Finset.mem_map, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨j, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
        change (e.symm (e ⟨x, hSA hx⟩)).1 ∈ S
        simpa using hx
      · intro hi
        refine ⟨e ⟨i, hSA hi⟩, ⟨⟨i, hi⟩, rfl⟩, ?_⟩
        change (e.symm (e ⟨i, hSA hi⟩)).1 = i
        simp
    · intro W _
      rw [Finset.prod_map]; rfl
  -- Expand LHS (`srEvalC (symBlock μ A) z`) by splitting `ω` into `(ω_out, S ⊆ A)`!
  unfold srEvalC symBlock polarize
  simp_rw [hp_coeff, hpow_bij]
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  have hiteC : ∀ ω ω' : Fin n → Bool,
      ((if (∀ i, i ∉ A → ω' i = ω i) ∧
           (A.filter (fun i => ω' i = true)).card = (A.filter (fun i => ω i = true)).card
        then μ ω' else 0 : ℝ) : ℂ) =
      if (∀ i, i ∉ A → ω' i = ω i) ∧
         (A.filter (fun i => ω' i = true)).card = (A.filter (fun i => ω i = true)).card
      then (μ ω' : ℂ) else 0 := fun _ _ => by split_ifs <;> simp
  simp_rw [hiteC]
  -- Pull `∏ i, if ω i then z i else 1` inside the inner sum over `ω'` and swap sums!
  have hLHS :
      (∑ ω : Fin n → Bool,
        (∑ ω' : Fin n → Bool,
          if (∀ i, i ∉ A → ω' i = ω i) ∧
             (A.filter (fun i => ω' i = true)).card = (A.filter (fun i => ω i = true)).card
          then (μ ω' : ℂ) else 0) /
          ((Nat.choose A.card (A.filter (fun i => ω i = true)).card : ℕ) : ℂ) *
        ∏ i : Fin n, if ω i then z i else 1) =
      ∑ ω' : Fin n → Bool,
        ((μ ω' : ℂ) * ∏ i ∈ Finset.univ \ A, if ω' i then z i else 1) *
        (∑ S ∈ A.powersetCard (A.filter (fun i => ω' i = true)).card, ∏ i ∈ S, z i) /
        ((Nat.choose A.card (A.filter (fun i => ω' i = true)).card : ℕ) : ℂ) := by
    have hpush : ∀ ω : Fin n → Bool,
        (∑ ω' : Fin n → Bool,
          if (∀ i, i ∉ A → ω' i = ω i) ∧
             (A.filter (fun i => ω' i = true)).card = (A.filter (fun i => ω i = true)).card
          then (μ ω' : ℂ) else 0) /
          ((Nat.choose A.card (A.filter (fun i => ω i = true)).card : ℕ) : ℂ) *
        (∏ i : Fin n, if ω i then z i else 1) =
        ∑ ω' : Fin n → Bool,
          if (∀ i, i ∉ A → ω' i = ω i) ∧
             (A.filter (fun i => ω' i = true)).card = (A.filter (fun i => ω i = true)).card
          then (μ ω' : ℂ) * (∏ i : Fin n, if ω i then z i else 1) /
            ((Nat.choose A.card (A.filter (fun i => ω' i = true)).card : ℕ) : ℂ)
          else 0 := fun ω => by
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω' _ => ?_
      split_ifs with h
      · rw [h.2]; ring
      · simp
    simp_rw [hpush]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    rw [← Finset.sum_filter, Finset.mul_sum, Finset.sum_div]
    symm
    refine Finset.sum_bij (fun S _ => fun i => if i ∈ A then decide (i ∈ S) else ω' i) ?_ ?_ ?_ ?_
    · intro S hS
      obtain ⟨hSA, hcard⟩ := Finset.mem_powersetCard.mp hS
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [hi], ?_⟩
      have hfilt : A.filter (fun i => (if i ∈ A then decide (i ∈ S) else ω' i) = true) = S := by
        ext i; simp only [Finset.mem_filter]
        by_cases hi : i ∈ A
        · simp [hi]
        · simp only [hi, false_and, false_iff]; exact fun h => hi (hSA h)
      rw [hfilt, hcard]
    · intro S₁ hS₁ S₂ hS₂ heq
      have hS₁A := (Finset.mem_powersetCard.mp hS₁).1
      have hS₂A := (Finset.mem_powersetCard.mp hS₂).1
      ext i
      by_cases hi : i ∈ A
      · have := congrFun heq i; simpa [hi] using this
      · exact ⟨fun h => absurd (hS₁A h) hi, fun h => absurd (hS₂A h) hi⟩
    · intro ω hω
      obtain ⟨hout, hcard⟩ := (Finset.mem_filter.mp hω).2
      refine ⟨A.filter (fun i => ω i = true),
        Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hcard.symm⟩, ?_⟩
      funext i
      by_cases hi : i ∈ A
      · simp [hi]
      · simp [hi, hout i hi]
    · intro S hS
      have hSA := (Finset.mem_powersetCard.mp hS).1
      have hprod : (∏ i : Fin n, if (if i ∈ A then decide (i ∈ S) else ω' i) then z i else 1) =
          (∏ i ∈ Finset.univ \ A, if ω' i then z i else 1) * (∏ i ∈ S, z i) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ A)]
        congr 1
        · refine Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]
        · have h1 : (∏ i ∈ A, if (if i ∈ A then decide (i ∈ S) else ω' i) then z i else 1) =
              ∏ i ∈ A, if i ∈ S then z i else 1 :=
            Finset.prod_congr rfl fun i hi => by simp [hi]
          rw [h1, Finset.prod_ite, Finset.prod_const_one, mul_one]
          congr 1; ext i; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hSA h, h⟩⟩
      rw [hprod]; ring
  rw [hLHS]
  -- Match RHS (`∑ k ∈ range (A.card + 1), ...`) by partitioning `ω'` by `(A.filter (ω' · = true)).card`!
  symm
  have hpushR : ∀ k : ℕ,
      (∑ ω' : Fin n → Bool, if (A.filter (fun i => ω' i = true)).card = k then
        (μ ω' : ℂ) * ∏ i ∈ Finset.univ \ A, if ω' i then z i else 1 else 0) *
      (∑ S ∈ A.powersetCard k, ∏ i ∈ S, z i) / ((Nat.choose A.card k : ℕ) : ℂ) =
      ∑ ω' : Fin n → Bool, if (A.filter (fun i => ω' i = true)).card = k then
        ((μ ω' : ℂ) * ∏ i ∈ Finset.univ \ A, if ω' i then z i else 1) *
        (∑ S ∈ A.powersetCard (A.filter (fun i => ω' i = true)).card, ∏ i ∈ S, z i) /
        ((Nat.choose A.card (A.filter (fun i => ω' i = true)).card : ℕ) : ℂ)
      else 0 := fun k => by
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    split_ifs with h
    · rw [h]
    · simp
  simp_rw [hpushR]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  rw [Finset.sum_eq_single (A.filter (fun i => ω' i = true)).card]
  · simp
  · intro k _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _))) h

/-- Block symmetrization preserves `IsStronglyRayleigh n` on strictly positive SR measures! -/
lemma isStronglyRayleigh_symBlock_of_pos {n : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ) (hpos : ∀ ω, 0 < μ ω) (A : Finset (Fin n)) :
    IsStronglyRayleigh n (symBlock μ A) ∧ ∀ ω, 0 < symBlock μ A ω :=
  ⟨isStronglyRayleigh_of_uhp_pos (symBlock_pos_of_pos hpos A) (symBlock_uhp_ne_zero hSR A),
   symBlock_pos_of_pos hpos A⟩

/-! ### Part 3: External-Field Pinning Limit (`srPinField`, `twoBlockEntry_pin_rr2`) -/

/-- External-field approximation to pinning `P_true` to `true` and `P_false` to `false`:
multiplies by `ε` for every violation of the pinned values. -/
def srPinField {n : ℕ} (ε : ℝ) (μ : (Fin n → Bool) → ℝ)
    (P_true P_false : Finset (Fin n)) : (Fin n → Bool) → ℝ :=
  fun ω => μ ω *
    (∏ i ∈ P_true, if ω i then (1 : ℝ) else ε) *
    (∏ i ∈ P_false, if ω i then ε else (1 : ℝ))

lemma isStronglyRayleigh_pinField {n : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ) {ε : ℝ} (hε : 0 < ε)
    {P_true P_false : Finset (Fin n)} (hdisj : Disjoint P_true P_false) :
    IsStronglyRayleigh n (srPinField ε μ P_true P_false) := by
  refine ⟨fun ω => mul_nonneg (mul_nonneg (hSR.1 ω)
      (Finset.prod_nonneg fun i _ => by cases ω i; exact le_of_lt hε; exact zero_le_one))
      (Finset.prod_nonneg fun i _ => by cases ω i; exact zero_le_one; exact le_of_lt hε),
    fun z hz => ?_⟩
  let z' : Fin n → ℂ := fun i =>
    if i ∈ P_true then z i / (ε : ℂ) else if i ∈ P_false then (ε : ℂ) * z i else z i
  have hpoly : srEvalC (srPinField ε μ P_true P_false) z =
      ((ε : ℂ) ^ P_true.card) * srEvalC μ z' := by
    unfold srEvalC srPinField
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hεne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hε)
    have hprod :
        ((∏ i ∈ P_true, if ω i then (1 : ℝ) else ε : ℝ) : ℂ) *
        ((∏ i ∈ P_false, if ω i then ε else (1 : ℝ) : ℝ) : ℂ) *
        (∏ i : Fin n, if ω i then z i else 1) =
        ((ε : ℂ) ^ P_true.card) * (∏ i : Fin n, if ω i then z' i else 1) := by
      have h1 : ((ε : ℂ) ^ P_true.card) = ∏ _i ∈ P_true, (ε : ℂ) := by rw [Finset.prod_const]
      have h2 : (∏ i : Fin n, if ω i then z' i else 1) =
          (∏ i ∈ P_true, if ω i then z i / (ε : ℂ) else 1) *
          (∏ i ∈ P_false, if ω i then (ε : ℂ) * z i else 1) *
          (∏ i ∈ (Finset.univ \ P_true) \ P_false, if ω i then z i else 1) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ P_true), mul_comm (∏ i ∈ P_true, _)]
        have hPf : P_false ⊆ Finset.univ \ P_true := fun i hi =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.disjoint_right.mp hdisj hi⟩
        rw [← Finset.prod_sdiff hPf]
        have hA : (∏ i ∈ P_true, if ω i then z' i else 1) =
            ∏ i ∈ P_true, if ω i then z i / (ε : ℂ) else 1 :=
          Finset.prod_congr rfl fun i hi => by simp [z', hi]
        have hB : (∏ i ∈ P_false, if ω i then z' i else 1) =
            ∏ i ∈ P_false, if ω i then (ε : ℂ) * z i else 1 :=
          Finset.prod_congr rfl fun i hi => by
            have hnt : i ∉ P_true := Finset.disjoint_right.mp hdisj hi
            simp [z', hnt, hi]
        have hC : (∏ i ∈ (Finset.univ \ P_true) \ P_false, if ω i then z' i else 1) =
            ∏ i ∈ (Finset.univ \ P_true) \ P_false, if ω i then z i else 1 :=
          Finset.prod_congr rfl fun i hi => by
            have hnf := (Finset.mem_sdiff.mp hi).2
            have hnt := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2
            simp [z', hnt, hnf]
        rw [hA, hB, hC]; ring
      have h3 : (∏ i : Fin n, if ω i then z i else 1) =
          (∏ i ∈ P_true, if ω i then z i else 1) *
          (∏ i ∈ P_false, if ω i then z i else 1) *
          (∏ i ∈ (Finset.univ \ P_true) \ P_false, if ω i then z i else 1) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ P_true), mul_comm (∏ i ∈ P_true, _)]
        have hPf : P_false ⊆ Finset.univ \ P_true := fun i hi =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.disjoint_right.mp hdisj hi⟩
        rw [← Finset.prod_sdiff hPf]; ring
      rw [h1, h2, h3]
      push_cast
      have hT : (∏ i ∈ P_true, if ω i then (1 : ℂ) else (ε : ℂ)) * (∏ i ∈ P_true, if ω i then z i else 1) =
          (∏ _i ∈ P_true, (ε : ℂ)) * (∏ i ∈ P_true, if ω i then z i / (ε : ℂ) else 1) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        cases ω i
        · simp
        · simp only [↓reduceIte, one_mul]; exact (mul_div_cancel₀ (z i) hεne).symm
      have hF : (∏ i ∈ P_false, if ω i then (ε : ℂ) else (1 : ℂ)) * (∏ i ∈ P_false, if ω i then z i else 1) =
          ∏ i ∈ P_false, if ω i then (ε : ℂ) * z i else 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => by cases ω i <;> simp
      have hcastT : (∏ i ∈ P_true, ((if ω i then (1 : ℝ) else ε : ℝ) : ℂ)) =
          ∏ i ∈ P_true, if ω i then (1 : ℂ) else (ε : ℂ) :=
        Finset.prod_congr rfl fun i _ => by cases ω i <;> simp
      have hcastF : (∏ i ∈ P_false, ((if ω i then ε else (1 : ℝ) : ℝ) : ℂ)) =
          ∏ i ∈ P_false, if ω i then (ε : ℂ) else (1 : ℂ) :=
        Finset.prod_congr rfl fun i _ => by cases ω i <;> simp
      rw [hcastT, hcastF]
      calc _ = ((∏ i ∈ P_true, if ω i then (1 : ℂ) else (ε : ℂ)) * (∏ i ∈ P_true, if ω i then z i else 1)) *
            ((∏ i ∈ P_false, if ω i then (ε : ℂ) else (1 : ℂ)) * (∏ i ∈ P_false, if ω i then z i else 1)) *
            (∏ i ∈ (Finset.univ \ P_true) \ P_false, if ω i then z i else 1) := by ring
        _ = _ := by rw [hT, hF]; ring
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
    calc ((μ ω : ℂ) * ((∏ i ∈ P_true, if ω i then (1 : ℝ) else ε : ℝ) : ℂ) *
            ((∏ i ∈ P_false, if ω i then ε else (1 : ℝ) : ℝ) : ℂ)) *
            (∏ i : Fin n, if ω i then z i else 1)
        = (μ ω : ℂ) * (((∏ i ∈ P_true, if ω i then (1 : ℝ) else ε : ℝ) : ℂ) *
            ((∏ i ∈ P_false, if ω i then ε else (1 : ℝ) : ℝ) : ℂ) *
            (∏ i : Fin n, if ω i then z i else 1)) := by ring
      _ = (μ ω : ℂ) * (((ε : ℂ) ^ P_true.card) * (∏ i : Fin n, if ω i then z' i else 1)) := by rw [hprod]
      _ = ((ε : ℂ) ^ P_true.card) * ((μ ω : ℂ) * ∏ i : Fin n, if ω i then z' i else 1) := by ring
  change srEvalC (srPinField ε μ P_true P_false) z ≠ 0
  rw [hpoly]
  refine mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hε))) ?_
  refine hSR.2 z' fun i => ?_
  dsimp only [z']
  split_ifs with h1 h2
  · rcases hz i with him | ⟨him0, hre⟩
    · left; rw [Complex.div_ofReal_im]; exact div_pos him hε
    · right; rw [Complex.div_ofReal_im, Complex.div_ofReal_re]; exact ⟨by simp [him0], div_pos hre hε⟩
  · rcases hz i with him | ⟨him0, hre⟩
    · left; simpa [Complex.mul_im] using mul_pos hε him
    · right; exact ⟨by simp [Complex.mul_im, him0], by simpa [Complex.mul_re] using mul_pos hε hre⟩
  · exact hz i

/-- Pinned measure `srPin μ P_true P_false`: restricts `μ` to configurations with `ω = true` on
`P_true` and `ω = false` on `P_false`. -/
def srPin {n : ℕ} (μ : (Fin n → Bool) → ℝ) (P_true P_false : Finset (Fin n)) :
    (Fin n → Bool) → ℝ :=
  fun ω => if (∀ i ∈ P_true, ω i = true) ∧ (∀ i ∈ P_false, ω i = false) then μ ω else 0

/-- Two-block `PF₂` `RR₂` inequality for any pinned slice of a Strongly Rayleigh measure! -/
lemma twoBlockEntry_pin_rr2 {n : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ) {e f : Fin n} (hef : e ≠ f)
    {R₁ R₂ P_true P_false : Finset (Fin n)}
    (hR₁R₂ : Disjoint R₁ R₂) (heR₁ : e ∉ R₁) (hfR₁ : f ∉ R₁) (heR₂ : e ∉ R₂) (hfR₂ : f ∉ R₂)
    (hPdisj : Disjoint P_true P_false)
    {α₁ α₂ : ℝ} (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) :
    twoBlockEntry (srPin μ P_true P_false) e f R₁ R₂ α₁ α₂ false false *
      twoBlockEntry (srPin μ P_true P_false) e f R₁ R₂ α₁ α₂ true true ≤
    twoBlockEntry (srPin μ P_true P_false) e f R₁ R₂ α₁ α₂ true false *
      twoBlockEntry (srPin μ P_true P_false) e f R₁ R₂ α₁ α₂ false true := by
  have hcont_pin : ∀ ω, Continuous (fun ε : ℝ => srPinField ε μ P_true P_false ω) := fun ω => by
    unfold srPinField
    refine (continuous_const.mul (cont_fprod P_true _ fun i _ => ?_)).mul
      (cont_fprod P_false _ fun i _ => ?_)
    · cases ω i; exact continuous_id; exact continuous_const
    · cases ω i; exact continuous_const; exact continuous_id
  have hpin0 : ∀ ω, srPinField 0 μ P_true P_false ω = srPin μ P_true P_false ω := fun ω => by
    unfold srPinField srPin
    by_cases h : (∀ i ∈ P_true, ω i = true) ∧ (∀ i ∈ P_false, ω i = false)
    · have h1 : (∏ i ∈ P_true, if ω i then (1 : ℝ) else 0) = 1 :=
        Finset.prod_eq_one fun i hi => by simp [h.1 i hi]
      have h2 : (∏ i ∈ P_false, if ω i then (0 : ℝ) else 1) = 1 :=
        Finset.prod_eq_one fun i hi => by simp [h.2 i hi]
      rw [h1, h2, mul_one, mul_one]
      exact (ite_eq_left_iff.mpr fun hn => absurd h hn).symm
    · simp only [h, ↓reduceIte]
      rw [not_and_or] at h
      rcases h with h1 | h2
      · push Not at h1; obtain ⟨i, hi, hωi⟩ := h1
        have hp : (∏ j ∈ P_true, if ω j then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero hi (by simp [Bool.eq_false_iff.mpr hωi])
        rw [hp, mul_zero, zero_mul]
      · push Not at h2; obtain ⟨i, hi, hωi⟩ := h2
        have htrue : ω i = true := by cases h' : ω i <;> simp_all
        have hp : (∏ j ∈ P_false, if ω j then (0 : ℝ) else 1) = 0 :=
          Finset.prod_eq_zero hi (by simp [htrue])
        rw [hp, mul_zero]
  have hcont_entry : ∀ be bf,
      Continuous (fun ε : ℝ => twoBlockEntry (srPinField ε μ P_true P_false) e f R₁ R₂ α₁ α₂ be bf) :=
    fun be bf => by
      unfold twoBlockEntry
      refine cont_fsum Finset.univ _ fun ω _ => ?_
      by_cases h : ω e = be ∧ ω f = bf
      · simp only [h]
        exact ((hcont_pin ω).mul continuous_const).mul continuous_const
      · simp only [h, ↓reduceIte]; exact continuous_const
  have htend : ∀ be bf,
      Tendsto (fun k : ℕ => twoBlockEntry (srPinField ((1 : ℝ) / ((k : ℝ) + 1)) μ P_true P_false) e f R₁ R₂ α₁ α₂ be bf)
        atTop (𝓝 (twoBlockEntry (srPin μ P_true P_false) e f R₁ R₂ α₁ α₂ be bf)) := fun be bf => by
    have h0 : twoBlockEntry (srPinField 0 μ P_true P_false) e f R₁ R₂ α₁ α₂ be bf =
        twoBlockEntry (srPin μ P_true P_false) e f R₁ R₂ α₁ α₂ be bf := by
      unfold twoBlockEntry
      refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp [hpin0]
    rw [← h0]
    exact ((hcont_entry be bf).tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  refine le_of_tendsto_of_tendsto
    ((htend false false).mul (htend true true))
    ((htend true false).mul (htend false true))
    (Filter.Eventually.of_forall fun k => ?_)
  have hε : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
  exact stronglyRayleigh_two_blocks_pf2_rr2 (isStronglyRayleigh_pinField hSR hε hPdisj)
    hef hR₁R₂ heR₁ hfR₁ heR₂ hfR₂ hα₁0 hα₁1 hα₂0 hα₂1

/-! ### Part 4: Multi-Probe All-Minor Two-Block `PF₂` `RR₂` & Goldman's Theorem 3 -/

/-- The `(i, j)` entry of the multi-element probe `(A, B)` count-marginal table with two disjoint
lower-cutoff `PF₂` blocks `(R₁, α₁)` and `(R₂, α₂)`. -/
def twoBlockMultiEntry {n : ℕ} (μ : (Fin n → Bool) → ℝ)
    (A B R₁ R₂ : Finset (Fin n)) (α₁ α₂ : ℝ) (i j : ℕ) : ℝ :=
  ∑ ω : Fin n → Bool,
    if (A.filter (fun k => ω k = true)).card = i ∧ (B.filter (fun k => ω k = true)).card = j then
      μ ω *
        (if ∃ r ∈ R₁, ω r = true then (1 : ℝ) else α₁) *
        (if ∃ r ∈ R₂, ω r = true then (1 : ℝ) else α₂)
    else 0

/-- Block symmetrization on `A` preserves `twoBlockMultiEntry` whenever `A` is disjoint from `B, R₁, R₂`! -/
lemma twoBlockMultiEntry_symBlock_left {n : ℕ} (μ : (Fin n → Bool) → ℝ)
    {A B R₁ R₂ : Finset (Fin n)} (hAB : Disjoint A B) (hAR₁ : Disjoint A R₁) (hAR₂ : Disjoint A R₂)
    (α₁ α₂ : ℝ) (i j : ℕ) :
    twoBlockMultiEntry (symBlock μ A) A B R₁ R₂ α₁ α₂ i j =
      twoBlockMultiEntry μ A B R₁ R₂ α₁ α₂ i j := by
  unfold twoBlockMultiEntry symBlock
  have hpush : ∀ ω : Fin n → Bool,
      (if (A.filter (fun k => ω k = true)).card = i ∧ (B.filter (fun k => ω k = true)).card = j then
        ((∑ ω' : Fin n → Bool,
          if (∀ k, k ∉ A → ω' k = ω k) ∧
             (A.filter (fun k => ω' k = true)).card = (A.filter (fun k => ω k = true)).card
          then μ ω' else 0) /
          ((Nat.choose A.card (A.filter (fun k => ω k = true)).card : ℕ) : ℝ)) *
          (if ∃ r ∈ R₁, ω r = true then (1 : ℝ) else α₁) *
          (if ∃ r ∈ R₂, ω r = true then (1 : ℝ) else α₂)
      else 0) =
      ∑ ω' : Fin n → Bool,
        if (∀ k, k ∉ A → ω' k = ω k) ∧
           (A.filter (fun k => ω' k = true)).card = i ∧
           (A.filter (fun k => ω k = true)).card = i ∧
           (B.filter (fun k => ω' k = true)).card = j
        then (μ ω' * (if ∃ r ∈ R₁, ω' r = true then (1 : ℝ) else α₁) *
              (if ∃ r ∈ R₂, ω' r = true then (1 : ℝ) else α₂)) /
              ((Nat.choose A.card i : ℕ) : ℝ)
        else 0 := fun ω => by
    by_cases h : (A.filter (fun k => ω k = true)).card = i ∧ (B.filter (fun k => ω k = true)).card = j
    · simp only [h.1, h.2, and_self, ↓reduceIte]
      rw [Finset.sum_div, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω' _ => ?_
      by_cases h' : (∀ k, k ∉ A → ω' k = ω k) ∧ (A.filter (fun k => ω' k = true)).card = i
      · have hB : B.filter (fun k => ω' k = true) = B.filter (fun k => ω k = true) :=
          Finset.filter_congr fun k hk => by rw [h'.1 k (Finset.disjoint_right.mp hAB hk)]
        have hR₁ : (∃ r ∈ R₁, ω' r = true) ↔ (∃ r ∈ R₁, ω r = true) :=
          exists_congr fun r => and_congr_right fun hr => by rw [h'.1 r (Finset.disjoint_right.mp hAR₁ hr)]
        have hR₂ : (∃ r ∈ R₂, ω' r = true) ↔ (∃ r ∈ R₂, ω r = true) :=
          exists_congr fun r => and_congr_right fun hr => by rw [h'.1 r (Finset.disjoint_right.mp hAR₂ hr)]
        have hB' : (B.filter (fun k => ω' k = true)).card = j := by rw [hB, h.2]
        have hcond : (∀ k, k ∉ A → ω' k = ω k) ∧ (A.filter (fun k => ω' k = true)).card = i ∧
            True ∧ (B.filter (fun k => ω' k = true)).card = j := ⟨h'.1, h'.2, trivial, hB'⟩
        have hL_if : (if (∀ k, k ∉ A → ω' k = ω k) ∧ (A.filter (fun k => ω' k = true)).card = i then μ ω' else 0) = μ ω' :=
          ite_eq_left_iff.mpr fun hn => absurd h' hn
        have hR_if : (if (∀ k, k ∉ A → ω' k = ω k) ∧ (A.filter (fun k => ω' k = true)).card = i ∧
            True ∧ (B.filter (fun k => ω' k = true)).card = j then
            ((μ ω' * if ∃ r ∈ R₁, ω' r = true then (1 : ℝ) else α₁) *
              if ∃ r ∈ R₂, ω' r = true then (1 : ℝ) else α₂) / ((Nat.choose A.card i : ℕ) : ℝ) else 0) =
            ((μ ω' * if ∃ r ∈ R₁, ω' r = true then (1 : ℝ) else α₁) *
              if ∃ r ∈ R₂, ω' r = true then (1 : ℝ) else α₂) / ((Nat.choose A.card i : ℕ) : ℝ) :=
          ite_eq_left_iff.mpr fun hn => absurd hcond hn
        rw [hL_if, hR_if]; simp only [hR₁, hR₂]; ring
      · have hnot : ¬ ((∀ k, k ∉ A → ω' k = ω k) ∧ (A.filter (fun k => ω' k = true)).card = i ∧
            True ∧ (B.filter (fun k => ω' k = true)).card = j) := fun hc => h' ⟨hc.1, hc.2.1⟩
        simp only [h', hnot, ↓reduceIte, zero_div, zero_mul]
    · simp only [h, ↓reduceIte]
      symm; refine Finset.sum_eq_zero fun ω' _ => ?_
      by_cases hc : (∀ k, k ∉ A → ω' k = ω k) ∧ (A.filter (fun k => ω' k = true)).card = i ∧
          (A.filter (fun k => ω k = true)).card = i ∧ (B.filter (fun k => ω' k = true)).card = j
      · exfalso; apply h
        have hB : B.filter (fun k => ω k = true) = B.filter (fun k => ω' k = true) :=
          Finset.filter_congr fun k hk => by rw [hc.1 k (Finset.disjoint_right.mp hAB hk)]
        exact ⟨hc.2.2.1, by rw [hB, hc.2.2.2]⟩
      · simp [hc]
  simp_rw [hpush]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  by_cases h : (A.filter (fun k => ω' k = true)).card = i ∧ (B.filter (fun k => ω' k = true)).card = j
  · simp only [h.1, h.2, and_self, ↓reduceIte, true_and, and_true]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    -- Count `{ω | (∀ k ∉ A, ω' k = ω k) ∧ (A.filter (ω · = true)).card = i}` = `Nat.choose A.card i`!
    have hcard : (Finset.univ.filter fun ω : Fin n → Bool =>
        (∀ k, k ∉ A → ω' k = ω k) ∧ (A.filter (fun k => ω k = true)).card = i).card =
        Nat.choose A.card i := by
      rw [← Finset.card_powersetCard i A]
      refine Finset.card_bij (fun ω _ => A.filter (fun k => ω k = true)) ?_ ?_ ?_
      · intro ω hω
        exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, (Finset.mem_filter.mp hω).2.2⟩
      · intro ω₁ hω₁ ω₂ hω₂ heq
        have ho₁ := (Finset.mem_filter.mp hω₁).2.1
        have ho₂ := (Finset.mem_filter.mp hω₂).2.1
        funext k
        by_cases hk : k ∈ A
        · have h1 := Finset.ext_iff.mp heq k
          simp only [Finset.mem_filter, hk, true_and] at h1
          cases hω₁k : ω₁ k <;> cases hω₂k : ω₂ k <;> simp_all
        · rw [← ho₁ k hk, ← ho₂ k hk]
      · intro S hS
        obtain ⟨hSA, hScard⟩ := Finset.mem_powersetCard.mp hS
        refine ⟨fun k => if k ∈ A then decide (k ∈ S) else ω' k,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => by simp [hk], ?_⟩, ?_⟩
        · have hfilt : A.filter (fun k => (if k ∈ A then decide (k ∈ S) else ω' k) = true) = S := by
            ext k; simp only [Finset.mem_filter]
            by_cases hk : k ∈ A
            · simp [hk]
            · simp only [hk, false_and, false_iff]; exact fun h => hk (hSA h)
          rw [hfilt, hScard]
        · ext k; simp only [Finset.mem_filter]
          by_cases hk : k ∈ A
          · simp [hk]
          · simp only [hk, false_and, false_iff]; exact fun h => hk (hSA h)
    rw [hcard]
    have hle : i ≤ A.card := by rw [← h.1]; exact Finset.card_filter_le _ _
    have hne : ((Nat.choose A.card i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
    exact mul_div_cancel₀ _ hne
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun ω _ => ?_
    by_cases hc : (∀ k, k ∉ A → ω' k = ω k) ∧ (A.filter (fun k => ω' k = true)).card = i ∧
        (A.filter (fun k => ω k = true)).card = i ∧ (B.filter (fun k => ω' k = true)).card = j
    · exact absurd ⟨hc.2.1, hc.2.2.2⟩ h
    · simp [hc]

lemma twoBlockMultiEntry_swap {n : ℕ} (μ : (Fin n → Bool) → ℝ)
    (A B R₁ R₂ : Finset (Fin n)) (α₁ α₂ : ℝ) (i j : ℕ) :
    twoBlockMultiEntry μ B A R₁ R₂ α₁ α₂ j i =
      twoBlockMultiEntry μ A B R₁ R₂ α₁ α₂ i j := by
  unfold twoBlockMultiEntry
  refine Finset.sum_congr rfl fun ω _ => by simp only [and_comm]

/-- Adjacent minor inequality for any strictly positive Strongly Rayleigh measure! -/
lemma twoBlockMultiEntry_adjacent_of_pos {n : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ) (hpos : ∀ ω, 0 < μ ω)
    {A B R₁ R₂ : Finset (Fin n)}
    (hAB : Disjoint A B) (hAR₁ : Disjoint A R₁) (hAR₂ : Disjoint A R₂)
    (hBR₁ : Disjoint B R₁) (hBR₂ : Disjoint B R₂) (hR₁R₂ : Disjoint R₁ R₂)
    {α₁ α₂ : ℝ} (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    {i j : ℕ} (hi : i < A.card) (hj : j < B.card) :
    twoBlockMultiEntry μ A B R₁ R₂ α₁ α₂ i j *
      twoBlockMultiEntry μ A B R₁ R₂ α₁ α₂ (i + 1) (j + 1) ≤
    twoBlockMultiEntry μ A B R₁ R₂ α₁ α₂ (i + 1) j *
      twoBlockMultiEntry μ A B R₁ R₂ α₁ α₂ i (j + 1) := by
  -- Symmetrize `μ` on `A` and then on `B`!
  obtain ⟨hSR_A, hpos_A⟩ := isStronglyRayleigh_symBlock_of_pos hSR hpos A
  obtain ⟨hSR_AB, _⟩ := isStronglyRayleigh_symBlock_of_pos hSR_A hpos_A B
  let ν : (Fin n → Bool) → ℝ := symBlock (symBlock μ A) B
  have hM_eq : ∀ p q, twoBlockMultiEntry ν A B R₁ R₂ α₁ α₂ p q =
      twoBlockMultiEntry μ A B R₁ R₂ α₁ α₂ p q := fun p q => by
    rw [← twoBlockMultiEntry_swap ν A B R₁ R₂ α₁ α₂ p q,
      twoBlockMultiEntry_symBlock_left (symBlock μ A) hAB.symm hBR₁ hBR₂ α₁ α₂ q p,
      twoBlockMultiEntry_swap (symBlock μ A) A B R₁ R₂ α₁ α₂ p q,
      twoBlockMultiEntry_symBlock_left μ hAB hAR₁ hAR₂ α₁ α₂ p q]
  -- Pick `e ∈ A`, `f ∈ B`, `PA ⊆ A.erase e` of card `i`, `PB ⊆ B.erase f` of card `j`!
  obtain ⟨e, heA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨f, hfB⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have hef : e ≠ f := fun h => Finset.disjoint_left.mp hAB heA (h ▸ hfB)
  have hi_le : i ≤ (A.erase e).card := by rw [Finset.card_erase_of_mem heA]; omega
  have hj_le : j ≤ (B.erase f).card := by rw [Finset.card_erase_of_mem hfB]; omega
  obtain ⟨PA, hPA_sub, hPA_card⟩ := Finset.exists_subset_card_eq hi_le
  obtain ⟨PB, hPB_sub, hPB_card⟩ := Finset.exists_subset_card_eq hj_le
  let FA : Finset (Fin n) := (A.erase e) \ PA
  let FB : Finset (Fin n) := (B.erase f) \ PB
  let P_true : Finset (Fin n) := PA ∪ PB
  let P_false : Finset (Fin n) := FA ∪ FB
  have hPdisj : Disjoint P_true P_false := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨Finset.disjoint_sdiff, ?_⟩, ⟨?_, Finset.disjoint_sdiff⟩⟩
    · exact Disjoint.mono (hPA_sub.trans (Finset.erase_subset e A))
        (Finset.sdiff_subset.trans (Finset.erase_subset f B)) hAB
    · exact Disjoint.mono (hPB_sub.trans (Finset.erase_subset f B))
        (Finset.sdiff_subset.trans (Finset.erase_subset e A)) hAB.symm
  have hpin := twoBlockEntry_pin_rr2 hSR_AB hef hR₁R₂
    (Finset.disjoint_left.mp hAR₁ heA) (Finset.disjoint_left.mp hBR₁ hfB)
    (Finset.disjoint_left.mp hAR₂ heA) (Finset.disjoint_left.mp hBR₂ hfB)
    hPdisj hα₁0 hα₁1 hα₂0 hα₂1
  -- Show that for `(be, bf)`, `twoBlockEntry (srPin ν P_true P_false) e f R₁ R₂ α₁ α₂ be bf`
  -- equals `twoBlockMultiEntry μ A B R₁ R₂ α₁ α₂ (i + be) (j + bf) / (C(|A|, i + be) * C(|B|, j + bf))`!
  have hentry_eq : ∀ (be bf : Bool),
      let di := if be then 1 else 0
      let dj := if bf then 1 else 0
      twoBlockEntry (srPin ν P_true P_false) e f R₁ R₂ α₁ α₂ be bf =
        twoBlockMultiEntry μ A B R₁ R₂ α₁ α₂ (i + di) (j + dj) /
          (((Nat.choose A.card (i + di) : ℕ) : ℝ) * ((Nat.choose B.card (j + dj) : ℕ) : ℝ)) := by
    intro be bf di dj
    -- Key symmetry of `ν`: `ν ω` depends ONLY on `ω|_{outside A ∪ B}`, `|ω ∩ A|`, and `|ω ∩ B|`!
    have hν_inv : ∀ ω₁ ω₂ : Fin n → Bool,
        (∀ k, k ∉ A → k ∉ B → ω₁ k = ω₂ k) →
        (A.filter (fun k => ω₁ k = true)).card = (A.filter (fun k => ω₂ k = true)).card →
        (B.filter (fun k => ω₁ k = true)).card = (B.filter (fun k => ω₂ k = true)).card →
        ν ω₁ = ν ω₂ := by
      intro ω₁ ω₂ hout hAcard hBcard
      -- Construct intermediate `ωm` agreeing with `ω₁` on `A` and with `ω₂` outside `A`!
      let ωm : Fin n → Bool := fun k => if k ∈ A then ω₁ k else ω₂ k
      have hν_B : ∀ τ₁ τ₂ : Fin n → Bool,
          (∀ k, k ∉ B → τ₁ k = τ₂ k) →
          (B.filter (fun k => τ₁ k = true)).card = (B.filter (fun k => τ₂ k = true)).card →
          ν τ₁ = ν τ₂ := fun τ₁ τ₂ hBo hBc => by
        unfold ν symBlock
        rw [hBc]; congr 1
        refine Finset.sum_congr rfl fun ω' _ => ?_
        have heq : (∀ k, k ∉ B → ω' k = τ₁ k) ↔ (∀ k, k ∉ B → ω' k = τ₂ k) :=
          forall_congr' fun k => imp_congr_right fun hk => by rw [hBo k hk]
        simp [heq]
      have hν_A : ∀ τ₁ τ₂ : Fin n → Bool,
          (∀ k, k ∉ A → τ₁ k = τ₂ k) →
          (A.filter (fun k => τ₁ k = true)).card = (A.filter (fun k => τ₂ k = true)).card →
          ν τ₁ = ν τ₂ := fun τ₁ τ₂ hAo hAc => by
        unfold ν
        have hBsame : B.filter (fun k => τ₁ k = true) = B.filter (fun k => τ₂ k = true) :=
          Finset.filter_congr fun k hk => by rw [hAo k (Finset.disjoint_right.mp hAB hk)]
        unfold symBlock
        rw [hBsame]; congr 1
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_bij (fun ω' _ => fun k => if k ∈ B then ω' k else τ₂ k) ?_ ?_ ?_ ?_
        · intro ω' hω'
          obtain ⟨_, hBc⟩ := (Finset.mem_filter.mp hω').2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => by simp [hk], ?_⟩
          have hbf : B.filter (fun k => (if k ∈ B then ω' k else τ₂ k) = true) =
              B.filter (fun k => ω' k = true) :=
            Finset.filter_congr fun k hk => by simp [hk]
          rw [hbf, hBc]
        · intro ω₁' hω₁' ω₂' hω₂' heq
          have ho₁ := (Finset.mem_filter.mp hω₁').2.1
          have ho₂ := (Finset.mem_filter.mp hω₂').2.1
          funext k
          by_cases hk : k ∈ B
          · have := congrFun heq k; simpa [hk] using this
          · rw [ho₁ k hk, ho₂ k hk]
        · intro ω'' hω''
          obtain ⟨hBo, hBc⟩ := (Finset.mem_filter.mp hω'').2
          refine ⟨fun k => if k ∈ B then ω'' k else τ₁ k,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => by simp [hk], ?_⟩, ?_⟩
          · have hbf : B.filter (fun k => (if k ∈ B then ω'' k else τ₁ k) = true) =
                B.filter (fun k => ω'' k = true) :=
              Finset.filter_congr fun k hk => by simp [hk]
            rw [hbf, hBc]
          · funext k; by_cases hk : k ∈ B; simp [hk]; simp [hk, hBo k hk]
        · intro ω' hω'
          have hBo := (Finset.mem_filter.mp hω').2.1
          have hA1 : A.filter (fun k => ω' k = true) = A.filter (fun k => τ₁ k = true) :=
            Finset.filter_congr fun k hk => by rw [hBo k (Finset.disjoint_left.mp hAB hk)]
          have hA2 : A.filter (fun k => (if k ∈ B then ω' k else τ₂ k) = true) =
              A.filter (fun k => τ₂ k = true) :=
            Finset.filter_congr fun k hk => by simp [Finset.disjoint_left.mp hAB hk]
          rw [hA1, hA2, hAc]; congr 1
          refine Finset.sum_congr rfl fun σ _ => ?_
          have hout' : (∀ k, k ∉ A → σ k = ω' k) ↔ (∀ k, k ∉ A → σ k = if k ∈ B then ω' k else τ₂ k) :=
            forall_congr' fun k => imp_congr_right fun hkA => by
              by_cases hkB : k ∈ B
              · simp [hkB]
              · simp [hkB, hBo k hkB, hAo k hkA]
          simp [hout']
      have hωm_A : (A.filter (fun k => ωm k = true)).card = (A.filter (fun k => ω₂ k = true)).card := by
        have hf : A.filter (fun k => ωm k = true) = A.filter (fun k => ω₁ k = true) :=
          Finset.filter_congr fun k hk => by simp [ωm, hk]
        rw [hf, hAcard]
      have hωm_B : (B.filter (fun k => ωm k = true)).card = (B.filter (fun k => ω₂ k = true)).card := by
        have hf : B.filter (fun k => ωm k = true) = B.filter (fun k => ω₂ k = true) :=
          Finset.filter_congr fun k hk => by simp [ωm, Finset.disjoint_right.mp hAB hk]
        rw [hf]
      have h1 : ν ω₁ = ν ωm := hν_B ω₁ ωm (fun k hkB => by
        by_cases hkA : k ∈ A
        · simp [ωm, hkA]
        · simp [ωm, hkA, hout k hkA hkB]) (by rw [hBcard, ← hωm_B])
      have h2 : ν ωm = ν ω₂ := hν_A ωm ω₂ (fun k hkA => by simp [ωm, hkA]) hωm_A
      exact h1.trans h2
    -- Express `twoBlockMultiEntry ν` as `C(|A|, i+di) * C(|B|, j+dj) * twoBlockEntry (srPin ν ...)`:
    rw [← hM_eq (i + di) (j + dj)]
    have hchA : 0 < Nat.choose A.card (i + di) :=
      Nat.choose_pos (by dsimp only [di]; cases be <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
    have hchB : 0 < Nat.choose B.card (j + dj) :=
      Nat.choose_pos (by dsimp only [dj]; cases bf <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
    have hden_ne : (((Nat.choose A.card (i + di) : ℕ) : ℝ) * ((Nat.choose B.card (j + dj) : ℕ) : ℝ)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hchA.ne') (Nat.cast_ne_zero.mpr hchB.ne')
    rw [eq_div_iff hden_ne]
    -- Target set of `ω` pinned on `A` and `B`:
    let SA : Finset (Fin n) := if be then insert e PA else PA
    let SB : Finset (Fin n) := if bf then insert f PB else PB
    have hSA_sub : SA ⊆ A := by
      dsimp only [SA]; split_ifs
      · exact Finset.insert_subset heA (hPA_sub.trans (Finset.erase_subset e A))
      · exact hPA_sub.trans (Finset.erase_subset e A)
    have hSB_sub : SB ⊆ B := by
      dsimp only [SB]; split_ifs
      · exact Finset.insert_subset hfB (hPB_sub.trans (Finset.erase_subset f B))
      · exact hPB_sub.trans (Finset.erase_subset f B)
    have hSA_card : SA.card = i + di := by
      dsimp only [SA, di]; cases be
      · simp [hPA_card]
      · simp only [↓reduceIte]; rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_erase.mp (hPA_sub h)).1 rfl), hPA_card]
    have hSB_card : SB.card = j + dj := by
      dsimp only [SB, dj]; cases bf
      · simp [hPB_card]
      · simp only [↓reduceIte]; rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_erase.mp (hPB_sub h)).1 rfl), hPB_card]
    -- A configuration `ω` satisfies the pin condition iff `ω ∩ A = SA` and `ω ∩ B = SB`!
    have hpin_iff : ∀ ω : Fin n → Bool,
        ((ω e = be ∧ ω f = bf) ∧ (∀ k ∈ P_true, ω k = true) ∧ (∀ k ∈ P_false, ω k = false)) ↔
        (A.filter (fun k => ω k = true) = SA ∧ B.filter (fun k => ω k = true) = SB) := fun ω => by
      constructor
      · rintro ⟨⟨he, hf⟩, hT, hF⟩
        constructor
        · ext k; simp only [Finset.mem_filter]
          by_cases hkA : k ∈ A
          · by_cases hke : k = e
            · subst hke; simp only [hkA, true_and, SA]; cases be
              · simp [he]; exact fun h => (Finset.mem_erase.mp (hPA_sub h)).1 rfl
              · simp [he]
            · by_cases hkP : k ∈ PA
              · have hωk : ω k = true := hT k (Finset.mem_union_left _ hkP)
                simp only [hkA, true_and, hωk, SA]; cases be <;> simp [hkP]
              · have hkFA : k ∈ FA := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hke, hkA⟩, hkP⟩
                have hωk : ω k = false := hF k (Finset.mem_union_left _ hkFA)
                simp only [hkA, true_and, hωk, SA]; cases be <;> simp [hke, hkP]
          · simp only [hkA, false_and, false_iff]; exact fun h => hkA (hSA_sub h)
        · ext k; simp only [Finset.mem_filter]
          by_cases hkB : k ∈ B
          · by_cases hkf : k = f
            · subst hkf; simp only [hkB, true_and, SB]; cases bf
              · simp [hf]; exact fun h => (Finset.mem_erase.mp (hPB_sub h)).1 rfl
              · simp [hf]
            · by_cases hkP : k ∈ PB
              · have hωk : ω k = true := hT k (Finset.mem_union_right _ hkP)
                simp only [hkB, true_and, hωk, SB]; cases bf <;> simp [hkP]
              · have hkFB : k ∈ FB := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hkf, hkB⟩, hkP⟩
                have hωk : ω k = false := hF k (Finset.mem_union_right _ hkFB)
                simp only [hkB, true_and, hωk, SB]; cases bf <;> simp [hkf, hkP]
          · simp only [hkB, false_and, false_iff]; exact fun h => hkB (hSB_sub h)
      · rintro ⟨hAeq, hBeq⟩
        have hmemA : ∀ k ∈ A, ω k = true ↔ k ∈ SA := fun k hk => by
          rw [← hAeq]; simp [hk]
        have hmemB : ∀ k ∈ B, ω k = true ↔ k ∈ SB := fun k hk => by
          rw [← hBeq]; simp [hk]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · have h1 := hmemA e heA; dsimp only [SA] at h1
          cases be
          · simp only [Bool.false_eq_true, ↓reduceIte] at h1
            have hne : e ∉ PA := fun h => (Finset.mem_erase.mp (hPA_sub h)).1 rfl
            exact Bool.eq_false_iff.mpr fun ht => hne (h1.mp ht)
          · simp only [↓reduceIte, Finset.mem_insert, true_or, iff_true] at h1; exact h1
        · have h1 := hmemB f hfB; dsimp only [SB] at h1
          cases bf
          · simp only [Bool.false_eq_true, ↓reduceIte] at h1
            have hne : f ∉ PB := fun h => (Finset.mem_erase.mp (hPB_sub h)).1 rfl
            exact Bool.eq_false_iff.mpr fun ht => hne (h1.mp ht)
          · simp only [↓reduceIte, Finset.mem_insert, true_or, iff_true] at h1; exact h1
        · intro k hk
          rcases Finset.mem_union.mp hk with hkA | hkB
          · exact (hmemA k (Finset.mem_of_mem_erase (hPA_sub hkA))).mpr (by dsimp only [SA]; cases be <;> simp [hkA])
          · exact (hmemB k (Finset.mem_of_mem_erase (hPB_sub hkB))).mpr (by dsimp only [SB]; cases bf <;> simp [hkB])
        · intro k hk
          rcases Finset.mem_union.mp hk with hkFA | hkFB
          · obtain ⟨hkAe, hknP⟩ := Finset.mem_sdiff.mp hkFA
            obtain ⟨hke, hkA⟩ := Finset.mem_erase.mp hkAe
            exact Bool.eq_false_iff.mpr fun ht => by
              have h2 := (hmemA k hkA).mp ht
              dsimp only [SA] at h2; cases be <;> simp [hke, hknP] at h2
          · obtain ⟨hkBf, hknP⟩ := Finset.mem_sdiff.mp hkFB
            obtain ⟨hkf, hkB⟩ := Finset.mem_erase.mp hkBf
            exact Bool.eq_false_iff.mpr fun ht => by
              have h2 := (hmemB k hkB).mp ht
              dsimp only [SB] at h2; cases bf <;> simp [hkf, hknP] at h2
    -- Rewrite LHS as sum over `(TA, TB) ∈ A.powersetCard (i+di) × B.powersetCard (j+dj)` of the
    -- identical slice sum, and match with RHS (`twoBlockMultiEntry ν`)!
    let sliceSum (TA TB : Finset (Fin n)) : ℝ :=
      ∑ ω : Fin n → Bool,
        if A.filter (fun k => ω k = true) = TA ∧ B.filter (fun k => ω k = true) = TB then
          ν ω *
            (if ∃ r ∈ R₁, ω r = true then (1 : ℝ) else α₁) *
            (if ∃ r ∈ R₂, ω r = true then (1 : ℝ) else α₂)
        else 0
    have hpin_eq_slice : twoBlockEntry (srPin ν P_true P_false) e f R₁ R₂ α₁ α₂ be bf = sliceSum SA SB := by
      unfold twoBlockEntry sliceSum
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h1 : ω e = be ∧ ω f = bf
      · by_cases h2 : (∀ k ∈ P_true, ω k = true) ∧ (∀ k ∈ P_false, ω k = false)
        · have h3 := (hpin_iff ω).mp ⟨h1, h2⟩
          have hsr : srPin ν P_true P_false ω = ν ω := by
            unfold srPin; exact ite_eq_left_iff.mpr fun hn => absurd h2 hn
          simp only [h1, h3, hsr]
        · have h3 : ¬ (A.filter (fun k => ω k = true) = SA ∧ B.filter (fun k => ω k = true) = SB) :=
            fun hc => h2 ((hpin_iff ω).mpr hc).2
          have hsr : srPin ν P_true P_false ω = 0 := by
            unfold srPin; exact ite_eq_right_iff.mpr fun hc => absurd hc h2
          simp only [h1, h3, hsr, zero_mul, ite_self, ↓reduceIte]
      · have h3 : ¬ (A.filter (fun k => ω k = true) = SA ∧ B.filter (fun k => ω k = true) = SB) :=
          fun hc => h1 ((hpin_iff ω).mpr hc).1
        simp only [h1, h3, ↓reduceIte]
    have hslice_eq : ∀ TA ∈ A.powersetCard (i + di), ∀ TB ∈ B.powersetCard (j + dj),
        sliceSum TA TB = sliceSum SA SB := fun TA hTA TB hTB => by
      obtain ⟨hTAA, hTAc⟩ := Finset.mem_powersetCard.mp hTA
      obtain ⟨hTBB, hTBc⟩ := Finset.mem_powersetCard.mp hTB
      unfold sliceSum
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun ω _ => fun k => if k ∈ A then decide (k ∈ SA) else if k ∈ B then decide (k ∈ SB) else ω k) ?_ ?_ ?_ ?_
      · intro ω hω
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · ext k; simp only [Finset.mem_filter]
          by_cases hkA : k ∈ A
          · simp [hkA]
          · simp only [hkA, false_and, false_iff]; exact fun h => hkA (hSA_sub h)
        · ext k; simp only [Finset.mem_filter]
          by_cases hkB : k ∈ B
          · have hkA : k ∉ A := Finset.disjoint_right.mp hAB hkB
            simp [hkA, hkB]
          · simp only [hkB, false_and, false_iff]; exact fun h => hkB (hSB_sub h)
      · intro ω₁ hω₁ ω₂ hω₂ heq
        obtain ⟨hA₁, hB₁⟩ := (Finset.mem_filter.mp hω₁).2
        obtain ⟨hA₂, hB₂⟩ := (Finset.mem_filter.mp hω₂).2
        funext k
        by_cases hkA : k ∈ A
        · have h1 := Finset.ext_iff.mp (hA₁.trans hA₂.symm) k
          simp only [Finset.mem_filter, hkA, true_and] at h1
          cases hω₁k : ω₁ k <;> cases hω₂k : ω₂ k <;> simp_all
        · by_cases hkB : k ∈ B
          · have h1 := Finset.ext_iff.mp (hB₁.trans hB₂.symm) k
            simp only [Finset.mem_filter, hkB, true_and] at h1
            cases hω₁k : ω₁ k <;> cases hω₂k : ω₂ k <;> simp_all
          · have := congrFun heq k; simpa [hkA, hkB] using this
      · intro ω' hω'
        obtain ⟨hA', hB'⟩ := (Finset.mem_filter.mp hω').2
        refine ⟨fun k => if k ∈ A then decide (k ∈ TA) else if k ∈ B then decide (k ∈ TB) else ω' k,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · ext k; simp only [Finset.mem_filter]
          by_cases hkA : k ∈ A
          · simp [hkA]
          · simp only [hkA, false_and, false_iff]; exact fun h => hkA (hTAA h)
        · ext k; simp only [Finset.mem_filter]
          by_cases hkB : k ∈ B
          · have hkA : k ∉ A := Finset.disjoint_right.mp hAB hkB
            simp [hkA, hkB]
          · simp only [hkB, false_and, false_iff]; exact fun h => hkB (hTBB h)
        · funext k
          by_cases hkA : k ∈ A
          · have h1 := Finset.ext_iff.mp hA' k; simp only [Finset.mem_filter, hkA, true_and] at h1
            simp only [hkA, ↓reduceIte]; cases hω'k : ω' k <;> simp_all
          · by_cases hkB : k ∈ B
            · have h1 := Finset.ext_iff.mp hB' k; simp only [Finset.mem_filter, hkB, true_and] at h1
              simp only [hkA, hkB, ↓reduceIte]; cases hω'k : ω' k <;> simp_all
            · simp [hkA, hkB]
      · intro ω hω
        obtain ⟨hA, hB⟩ := (Finset.mem_filter.mp hω).2
        let ω' : Fin n → Bool := fun k => if k ∈ A then decide (k ∈ SA) else if k ∈ B then decide (k ∈ SB) else ω k
        have hν_eq : ν ω = ν ω' := hν_inv ω ω'
          (fun k hkA hkB => by simp [ω', hkA, hkB])
          (by
            have hA' : A.filter (fun k => ω' k = true) = SA := by
              ext k; simp only [Finset.mem_filter, ω']
              by_cases hkA : k ∈ A
              · simp [hkA]
              · simp only [hkA, false_and, false_iff]; exact fun h => hkA (hSA_sub h)
            rw [hA, hA', hTAc, hSA_card])
          (by
            have hB' : B.filter (fun k => ω' k = true) = SB := by
              ext k; simp only [Finset.mem_filter, ω']
              by_cases hkB : k ∈ B
              · simp [hkB, Finset.disjoint_right.mp hAB hkB]
              · simp only [hkB, false_and, false_iff]; exact fun h => hkB (hSB_sub h)
            rw [hB, hB', hTBc, hSB_card])
        have hR₁ : (∃ r ∈ R₁, ω r = true) ↔ (∃ r ∈ R₁, ω' r = true) :=
          exists_congr fun r => and_congr_right fun hr => by
            simp [ω', Finset.disjoint_right.mp hAR₁ hr, Finset.disjoint_right.mp hBR₁ hr]
        have hR₂ : (∃ r ∈ R₂, ω r = true) ↔ (∃ r ∈ R₂, ω' r = true) :=
          exists_congr fun r => and_congr_right fun hr => by
            simp [ω', Finset.disjoint_right.mp hAR₂ hr, Finset.disjoint_right.mp hBR₂ hr]
        simp only [hν_eq, hR₁, hR₂]; rfl
    have htot : twoBlockMultiEntry ν A B R₁ R₂ α₁ α₂ (i + di) (j + dj) =
        ∑ TA ∈ A.powersetCard (i + di), ∑ TB ∈ B.powersetCard (j + dj), sliceSum TA TB := by
      unfold twoBlockMultiEntry sliceSum
      have hswap : (∑ TA ∈ A.powersetCard (i + di), ∑ TB ∈ B.powersetCard (j + dj),
          ∑ ω : Fin n → Bool, if A.filter (fun k => ω k = true) = TA ∧ B.filter (fun k => ω k = true) = TB then
            ν ω * (if ∃ r ∈ R₁, ω r = true then (1 : ℝ) else α₁) * (if ∃ r ∈ R₂, ω r = true then (1 : ℝ) else α₂) else 0) =
          ∑ ω : Fin n → Bool, ∑ TB ∈ B.powersetCard (j + dj), ∑ TA ∈ A.powersetCard (i + di),
            if A.filter (fun k => ω k = true) = TA ∧ B.filter (fun k => ω k = true) = TB then
              ν ω * (if ∃ r ∈ R₁, ω r = true then (1 : ℝ) else α₁) * (if ∃ r ∈ R₂, ω r = true then (1 : ℝ) else α₂) else 0 := by
        calc _ = ∑ TA ∈ A.powersetCard (i + di), ∑ ω : Fin n → Bool, ∑ TB ∈ B.powersetCard (j + dj),
              if A.filter (fun k => ω k = true) = TA ∧ B.filter (fun k => ω k = true) = TB then
                ν ω * (if ∃ r ∈ R₁, ω r = true then (1 : ℝ) else α₁) * (if ∃ r ∈ R₂, ω r = true then (1 : ℝ) else α₂) else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ ω : Fin n → Bool, ∑ TA ∈ A.powersetCard (i + di), ∑ TB ∈ B.powersetCard (j + dj),
              if A.filter (fun k => ω k = true) = TA ∧ B.filter (fun k => ω k = true) = TB then
                ν ω * (if ∃ r ∈ R₁, ω r = true then (1 : ℝ) else α₁) * (if ∃ r ∈ R₂, ω r = true then (1 : ℝ) else α₂) else 0 :=
              Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : (A.filter (fun k => ω k = true)).card = i + di ∧ (B.filter (fun k => ω k = true)).card = j + dj
      · simp only [h, and_self, ↓reduceIte]
        rw [Finset.sum_eq_single (B.filter (fun k => ω k = true))]
        · rw [Finset.sum_eq_single (A.filter (fun k => ω k = true))]
          · simp
          · intro TA _ hne; simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, h.1⟩) hm
        · intro TB _ hne
          refine Finset.sum_eq_zero fun TA _ => by simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, h.2⟩) hm
      · simp only [h, ↓reduceIte]
        symm; refine Finset.sum_eq_zero fun TB hTB => Finset.sum_eq_zero fun TA hTA => ?_
        by_cases hc : A.filter (fun k => ω k = true) = TA ∧ B.filter (fun k => ω k = true) = TB
        · exfalso; apply h
          exact ⟨by rw [hc.1, (Finset.mem_powersetCard.mp hTA).2],
                 by rw [hc.2, (Finset.mem_powersetCard.mp hTB).2]⟩
        · simp [hc]
    rw [hpin_eq_slice, htot]
    have hconst : (∑ TA ∈ A.powersetCard (i + di), ∑ TB ∈ B.powersetCard (j + dj), sliceSum TA TB) =
        sliceSum SA SB * (((Nat.choose A.card (i + di) : ℕ) : ℝ) * ((Nat.choose B.card (j + dj) : ℕ) : ℝ)) := by
      have h1 : ∀ TA ∈ A.powersetCard (i + di),
          (∑ TB ∈ B.powersetCard (j + dj), sliceSum TA TB) =
          ((Nat.choose B.card (j + dj) : ℕ) : ℝ) * sliceSum SA SB := fun TA hTA => by
        rw [Finset.sum_congr rfl fun TB hTB => hslice_eq TA hTA TB hTB,
          Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      ring
    exact hconst.symm
  -- Substitute `hentry_eq` into `hpin` and cancel the identical positive binomial denominators!
  have h00 := hentry_eq false false
  have h11 := hentry_eq true true
  have h10 := hentry_eq true false
  have h01 := hentry_eq false true
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h00 h11 h10 h01
  rw [h00, h11, h10, h01] at hpin
  have hD_pos : 0 <
      (((Nat.choose A.card i : ℕ) : ℝ) * ((Nat.choose B.card j : ℕ) : ℝ)) *
      (((Nat.choose A.card (i + 1) : ℕ) : ℝ) * ((Nat.choose B.card (j + 1) : ℕ) : ℝ)) := by
    have c1 : 0 < Nat.choose A.card i := Nat.choose_pos (by omega)
    have c2 : 0 < Nat.choose B.card j := Nat.choose_pos (by omega)
    have c3 : 0 < Nat.choose A.card (i + 1) := Nat.choose_pos (by omega)
    have c4 : 0 < Nat.choose B.card (j + 1) := Nat.choose_pos (by omega)
    positivity
  have hD_ne : ((((Nat.choose A.card i : ℕ) : ℝ) * ((Nat.choose B.card j : ℕ) : ℝ)) *
      (((Nat.choose A.card (i + 1) : ℕ) : ℝ) * ((Nat.choose B.card (j + 1) : ℕ) : ℝ))) ≠ 0 :=
    ne_of_gt hD_pos
  have hL : twoBlockMultiEntry μ A B R₁ R₂ α₁ α₂ i j /
        (((Nat.choose A.card i : ℕ) : ℝ) * ((Nat.choose B.card j : ℕ) : ℝ)) *
      (twoBlockMultiEntry μ A B R₁ R₂ α₁ α₂ (i + 1) (j + 1) /
        (((Nat.choose A.card (i + 1) : ℕ) : ℝ) * ((Nat.choose B.card (j + 1) : ℕ) : ℝ))) =
      (twoBlockMultiEntry μ A B R₁ R₂ α₁ α₂ i j * twoBlockMultiEntry μ A B R₁ R₂ α₁ α₂ (i + 1) (j + 1)) /
        ((((Nat.choose A.card i : ℕ) : ℝ) * ((Nat.choose B.card j : ℕ) : ℝ)) *
        (((Nat.choose A.card (i + 1) : ℕ) : ℝ) * ((Nat.choose B.card (j + 1) : ℕ) : ℝ))) := by ring
  have hR : twoBlockMultiEntry μ A B R₁ R₂ α₁ α₂ (i + 1) j /
        (((Nat.choose A.card (i + 1) : ℕ) : ℝ) * ((Nat.choose B.card j : ℕ) : ℝ)) *
      (twoBlockMultiEntry μ A B R₁ R₂ α₁ α₂ i (j + 1) /
        (((Nat.choose A.card i : ℕ) : ℝ) * ((Nat.choose B.card (j + 1) : ℕ) : ℝ))) =
      (twoBlockMultiEntry μ A B R₁ R₂ α₁ α₂ (i + 1) j * twoBlockMultiEntry μ A B R₁ R₂ α₁ α₂ i (j + 1)) /
        ((((Nat.choose A.card i : ℕ) : ℝ) * ((Nat.choose B.card j : ℕ) : ℝ)) *
        (((Nat.choose A.card (i + 1) : ℕ) : ℝ) * ((Nat.choose B.card (j + 1) : ℕ) : ℝ))) := by ring
  rw [hL, hR, div_le_div_iff_of_pos_right hD_pos] at hpin
  exact hpin

/-- 2D telescoping: if `M : ℕ → ℕ → ℝ` is strictly positive on `[0..a] × [0..b]` and satisfies all
adjacent minors `M i j * M (i+1) (j+1) ≤ M (i+1) j * M i (j+1)` for `i < a, j < b`, then `M`
satisfies all minors `M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁` on `[0..a] × [0..b]`. -/
private lemma rr2_box_of_pos_adjacent {M : ℕ → ℕ → ℝ} {a b : ℕ}
    (hpos : ∀ i ≤ a, ∀ j ≤ b, 0 < M i j)
    (hadj : ∀ i < a, ∀ j < b, M i j * M (i + 1) (j + 1) ≤ M (i + 1) j * M i (j + 1)) :
    ∀ i₁ i₂ j₁ j₂, i₁ ≤ i₂ → i₂ ≤ a → j₁ ≤ j₂ → j₂ ≤ b →
      M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁ := by
  -- First fix `j < b` and induct on `i₂ - i₁` to get `M i₁ j * M i₂ (j+1) ≤ M i₁ (j+1) * M i₂ j`:
  have hcol : ∀ i₁ i₂ j, i₁ ≤ i₂ → i₂ ≤ a → j < b →
      M i₁ j * M i₂ (j + 1) ≤ M i₁ (j + 1) * M i₂ j := by
    intro i₁ i₂ j hi₁₂ hi₂ hj
    induction i₂ with
    | zero =>
        have : i₁ = 0 := by omega
        subst this; exact le_of_eq (by ring)
    | succ k ih =>
        rcases eq_or_lt_of_le hi₁₂ with rfl | hlt
        · exact le_of_eq (by ring)
        · have hk : i₁ ≤ k := by omega
          have h1 := ih hk (by omega)
          have h2 := hadj k (by omega) j hj
          have hpos_k : 0 < M k j * M k (j + 1) :=
            mul_pos (hpos k (by omega) j (by omega)) (hpos k (by omega) (j + 1) (by omega))
          have hmul : (M i₁ j * M k (j + 1)) * (M k j * M (k + 1) (j + 1)) ≤
              (M i₁ (j + 1) * M k j) * (M (k + 1) j * M k (j + 1)) :=
            mul_le_mul h1 h2
              (mul_nonneg (le_of_lt (hpos k (by omega) j (by omega))) (le_of_lt (hpos (k + 1) (by omega) (j + 1) (by omega))))
              (mul_nonneg (le_of_lt (hpos i₁ (by omega) (j + 1) (by omega))) (le_of_lt (hpos k (by omega) j (by omega))))
          nlinarith
  -- Now induct on `j₂ - j₁`:
  intro i₁ i₂ j₁ j₂ hi₁₂ hi₂ hj₁₂ hj₂
  induction j₂ with
  | zero =>
      have : j₁ = 0 := by omega
      subst this; exact le_of_eq (by ring)
  | succ m ih =>
      rcases eq_or_lt_of_le hj₁₂ with rfl | hlt
      · exact le_of_eq (by ring)
      · have hm : j₁ ≤ m := by omega
        have h1 := ih hm (by omega)
        have h2 := hcol i₁ i₂ m hi₁₂ hi₂ (by omega)
        have hpos_m : 0 < M i₁ m * M i₂ m :=
          mul_pos (hpos i₁ (by omega) m (by omega)) (hpos i₂ (by omega) m (by omega))
        have hmul : (M i₁ j₁ * M i₂ m) * (M i₁ m * M i₂ (m + 1)) ≤
            (M i₁ m * M i₂ j₁) * (M i₁ (m + 1) * M i₂ m) :=
          mul_le_mul h1 h2
            (mul_nonneg (le_of_lt (hpos i₁ (by omega) m (by omega))) (le_of_lt (hpos i₂ (by omega) (m + 1) (by omega))))
            (mul_nonneg (le_of_lt (hpos i₁ (by omega) m (by omega))) (le_of_lt (hpos i₂ (by omega) j₁ (by omega))))
        nlinarith

/-- **MAIN THEOREM — Multi-Probe All-Minor Two-Block `PF₂` Square for All Strongly Rayleigh Measures**:
For EVERY (homogeneous or non-homogeneous, determinantal or non-determinantal) Strongly Rayleigh
measure `μ : (Fin n → Bool) → ℝ`, EVERY pairwise disjoint `A, B, R₁, R₂ : Finset (Fin n)`, and
EVERY `α₁, α₂ ∈ [0, 1]`, the `(A, B)` count-marginal table `twoBlockMultiEntry μ A B R₁ R₂ α₁ α₂`
is `RR2` (all minors `(i₁, j₁) < (i₂, j₂)`). -/
theorem stronglyRayleigh_two_blocks_pf2_multiProbe_rr2 {n : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ)
    {A B R₁ R₂ : Finset (Fin n)}
    (hAB : Disjoint A B) (hAR₁ : Disjoint A R₁) (hAR₂ : Disjoint A R₂)
    (hBR₁ : Disjoint B R₁) (hBR₂ : Disjoint B R₂) (hR₁R₂ : Disjoint R₁ R₂)
    {α₁ α₂ : ℝ} (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) :
    IntervalUrns.Conjectures.RR2 (twoBlockMultiEntry μ A B R₁ R₂ α₁ α₂) := by
  intro i₁ i₂ j₁ j₂ hi₁₂ hj₁₂
  by_cases hgt : A.card < i₂ ∨ B.card < j₂
  · have hzero : twoBlockMultiEntry μ A B R₁ R₂ α₁ α₂ i₂ j₂ = 0 := by
      unfold twoBlockMultiEntry
      refine Finset.sum_eq_zero fun ω _ => ?_
      by_cases h : (A.filter (fun k => ω k = true)).card = i₂ ∧ (B.filter (fun k => ω k = true)).card = j₂
      · exfalso
        have hA := Finset.card_filter_le A (fun k => ω k = true)
        have hB := Finset.card_filter_le B (fun k => ω k = true)
        omega
      · simp [h]
    rw [hzero, mul_zero]
    have hnn : ∀ p q, 0 ≤ twoBlockMultiEntry μ A B R₁ R₂ α₁ α₂ p q := fun p q => by
      unfold twoBlockMultiEntry
      refine Finset.sum_nonneg fun ω _ => ?_
      by_cases h : (A.filter (fun k => ω k = true)).card = p ∧ (B.filter (fun k => ω k = true)).card = q
      · simp only [h]
        exact mul_nonneg (mul_nonneg (hSR.1 ω) (by split_ifs; exact zero_le_one; exact hα₁0))
          (by split_ifs; exact zero_le_one; exact hα₂0)
      · simp [h]
    exact mul_nonneg (hnn i₁ j₂) (hnn i₂ j₁)
  · push Not at hgt
    obtain ⟨hi₂, hj₂⟩ := hgt
    let μ_eps (ε : ℝ) : (Fin n → Bool) → ℝ := srFullPos n ε μ
    let a1e (ε : ℝ) : ℝ := (1 - ε) * α₁ + ε / 2
    let a2e (ε : ℝ) : ℝ := (1 - ε) * α₂ + ε / 2
    let Me (ε : ℝ) (p q : ℕ) : ℝ := twoBlockMultiEntry (μ_eps ε) A B R₁ R₂ (a1e ε) (a2e ε) p q
    have hcont_Me : ∀ p q, Continuous (fun ε : ℝ => Me ε p q) := fun p q => by
      unfold Me twoBlockMultiEntry
      refine cont_fsum Finset.univ _ fun ω _ => ?_
      by_cases h : (A.filter (fun k => ω k = true)).card = p ∧ (B.filter (fun k => ω k = true)).card = q
      · simp only [h]
        refine ((continuous_srFullPos μ ω).mul ?_).mul ?_
        · by_cases h1 : ∃ r ∈ R₁, ω r = true
          · simp only [h1, ↓reduceIte]; exact continuous_const
          · simp only [h1, ↓reduceIte]; dsimp only [a1e]; fun_prop
        · by_cases h2 : ∃ r ∈ R₂, ω r = true
          · simp only [h2, ↓reduceIte]; exact continuous_const
          · simp only [h2, ↓reduceIte]; dsimp only [a2e]; fun_prop
      · simp only [h, ↓reduceIte]; exact continuous_const
    have hMe0 : ∀ p q, Me 0 p q = twoBlockMultiEntry μ A B R₁ R₂ α₁ α₂ p q := fun p q => by
      unfold Me twoBlockMultiEntry μ_eps a1e a2e
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp [srFullPos_zero]
    have htend : ∀ p q, Tendsto (fun k : ℕ => Me ((1 : ℝ) / ((k : ℝ) + 2)) p q)
        atTop (𝓝 (twoBlockMultiEntry μ A B R₁ R₂ α₁ α₂ p q)) := fun p q => by
      rw [← hMe0 p q]
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        have heq : (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) =
            (fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) := funext fun k => by push_cast; ring
        rw [heq]
        exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      exact ((hcont_Me p q).tendsto 0).comp h0
    refine le_of_tendsto_of_tendsto
      ((htend i₁ j₁).mul (htend i₂ j₂))
      ((htend i₁ j₂).mul (htend i₂ j₁))
      (Filter.Eventually.of_forall fun k => ?_)
    set ε : ℝ := (1 : ℝ) / ((k : ℝ) + 2)
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := by
      dsimp only [ε]; rw [div_lt_one (by positivity)]; linarith
    have ha1_pos : 0 < a1e ε := by dsimp only [a1e]; nlinarith
    have ha1_le : a1e ε ≤ 1 := by dsimp only [a1e]; nlinarith
    have ha2_pos : 0 < a2e ε := by dsimp only [a2e]; nlinarith
    have ha2_le : a2e ε ≤ 1 := by dsimp only [a2e]; nlinarith
    obtain ⟨hSR_e, hpos_e⟩ := isStronglyRayleigh_srFullPos hSR hε0
    have hMe_pos : ∀ p ≤ A.card, ∀ q ≤ B.card, 0 < Me ε p q := fun p hp q hq => by
      obtain ⟨SA, hSA_sub, hSA_card⟩ := Finset.exists_subset_card_eq hp
      obtain ⟨SB, hSB_sub, hSB_card⟩ := Finset.exists_subset_card_eq hq
      let ω₀ : Fin n → Bool := fun r => decide (r ∈ SA ∪ SB)
      unfold Me twoBlockMultiEntry
      refine Finset.sum_pos' (fun ω _ => by
        by_cases h : (A.filter (fun k => ω k = true)).card = p ∧ (B.filter (fun k => ω k = true)).card = q
        · simp only [h]
          exact mul_nonneg (mul_nonneg (le_of_lt (hpos_e ω)) (by split_ifs; exact zero_le_one; exact le_of_lt ha1_pos))
            (by split_ifs; exact zero_le_one; exact le_of_lt ha2_pos)
        · simp [h])
        ⟨ω₀, Finset.mem_univ ω₀, ?_⟩
      have hA0 : A.filter (fun r => ω₀ r = true) = SA := by
        ext r; simp only [Finset.mem_filter, ω₀, decide_eq_true_eq, Finset.mem_union]
        constructor
        · rintro ⟨hrA, hrSA | hrSB⟩
          · exact hrSA
          · exact absurd (hSB_sub hrSB) (Finset.disjoint_left.mp hAB hrA)
        · intro hrSA; exact ⟨hSA_sub hrSA, Or.inl hrSA⟩
      have hB0 : B.filter (fun r => ω₀ r = true) = SB := by
        ext r; simp only [Finset.mem_filter, ω₀, decide_eq_true_eq, Finset.mem_union]
        constructor
        · rintro ⟨hrB, hrSA | hrSB⟩
          · exact absurd (hSA_sub hrSA) (Finset.disjoint_right.mp hAB hrB)
          · exact hrSB
        · intro hrSB; exact ⟨hSB_sub hrSB, Or.inr hrSB⟩
      simp only [hA0, hB0, hSA_card, hSB_card, and_self, ↓reduceIte]
      exact mul_pos (mul_pos (hpos_e ω₀) (by split_ifs; exact zero_lt_one; exact ha1_pos))
        (by split_ifs; exact zero_lt_one; exact ha2_pos)
    have hadj : ∀ p < A.card, ∀ q < B.card,
        Me ε p q * Me ε (p + 1) (q + 1) ≤ Me ε (p + 1) q * Me ε p (q + 1) := fun p hp q hq =>
      twoBlockMultiEntry_adjacent_of_pos hSR_e hpos_e hAB hAR₁ hAR₂ hBR₁ hBR₂ hR₁R₂
        (le_of_lt ha1_pos) ha1_le (le_of_lt ha2_pos) ha2_le hp hq
    exact rr2_box_of_pos_adjacent hMe_pos hadj i₁ i₂ j₁ j₂ hi₁₂ hi₂ hj₁₂ hj₂

/-- **COROLLARY — Goldman's Theorem 3 for Multi-Element Probe Blocks and All Higher Minors**:
For EVERY Strongly Rayleigh measure `μ : (Fin n → Bool) → ℝ` and EVERY pairwise disjoint
`A, B, R₁, R₂ : Finset (Fin n)`, conditioning on the two simultaneous non-Pólya–Schur events
`|ω ∩ R₁| ≥ 1` and `|ω ∩ R₂| ≥ 1` makes the `(A, B)` count-marginal table `RR2` for all
`(i₁, j₁) < (i₂, j₂)`. -/
theorem stronglyRayleigh_goldman_theorem3_multiProbe_rr2 {n : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ)
    {A B R₁ R₂ : Finset (Fin n)}
    (hAB : Disjoint A B) (hAR₁ : Disjoint A R₁) (hAR₂ : Disjoint A R₂)
    (hBR₁ : Disjoint B R₁) (hBR₂ : Disjoint B R₂) (hR₁R₂ : Disjoint R₁ R₂) :
    IntervalUrns.Conjectures.RR2 (twoBlockMultiEntry μ A B R₁ R₂ 0 0) :=
  stronglyRayleigh_two_blocks_pf2_multiProbe_rr2 hSR hAB hAR₁ hAR₂ hBR₁ hBR₂ hR₁R₂
    le_rfl zero_le_one le_rfl zero_le_one

end IntervalUrns.StronglyRayleighTwoBlocksMultiProbe
