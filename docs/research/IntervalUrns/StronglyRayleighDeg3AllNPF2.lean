import research.IntervalUrns.StronglyRayleighGoldmanAllKMultiProbe
import research.IntervalUrns.StronglyRayleighAllKBoxes
import research.IntervalUrns.StronglyRayleighSynthesis
import research.IntervalUrns.NonPolyaSchur
import research.IntervalUrns.IntervalRR2

/-!
# Unconditional All-`n` General-`PF₂` `RR₂` and Full Simultaneous CNA for Degree-3 Strongly Rayleigh Measures

This module proves **`PF2TiltRR2 3 n (n - 2)`** and **`PF2RR2 3 n`** for **EVERY `n : ℕ`** and
**EVERY** nonnegative degree-3 homogeneous real-stable tensor `T : SymTensor 3 n` (and hence every
degree-3 homogeneous Strongly Rayleigh measure — determinantal or non-determinantal, including
3-particle Symmetric Exclusion Processes), closing the general-`PF₂` Frontier B problem at degree 3!

## Main Theorems

1. **General `d, n` Tensor Polarization (`polarSetMeasure_isHomogeneousSR`)**:
   Every nonnegative `RealStable` symmetric tensor `T : SymTensor d n` polarizes via iterated
   Grace–Walsh–Szegő (`grace_walsh_szego_uhp`) into a degree-`d` homogeneous Strongly Rayleigh
   measure `polarSetMeasure T` on `Fin (n * d)` whose `n` blocks of size `d` recover
   `tensorCountLaw T` identically.
2. **All-`n` Degree-3 General-`PF₂` `(0, 0) < (1, 1)` Minor (`tensor_deg3_all_n_pf2_minor01_pos`)**:
   For strictly positive `T` and strictly positive `IsPF2Seq` weights `w : Fin n → ℕ → ℝ`, rescaling
   each `r ∉ {u, v}` by `λ r = w r 2 / w r 1` (`scaleTensor`) normalizes `w r` to `(α r, 1, 1, β r)`
   with `α r, β r ∈ (0, 1]`. Replacing `β r` by `1` only increases `M(0, 0)` while preserving
   `M(1, 0), M(0, 1), M(1, 1)`, reducing directly to `stronglyRayleigh_all_k_pf2_multiProbe_rr2` on
   `toBoolMeasure 3 (polarSetMeasure T')`.
3. **`pf2TiltRR2_deg3_all_n (n : ℕ) : PF2TiltRR2 3 n (n - 2)`** & **`tensor_deg3_all_n_pf2RR2`**:
   Combining (2) with `realStable_deg3_rr2_of_minor01` (`NonPolyaSchur.lean`), `perturbTensor`, and
   `smoothPF2` yields full all-minor `RR₂` for ALL `n : ℕ` and ALL `IsPF2Seq` weights.
4. **`srBlockLaw_deg3_all_n_pf2RR2`** & **`stronglyRayleigh_deg3_all_n_simultaneous_pf2_cna`**:
   Unconditional all-`n`-block simultaneous general-`PF₂` full Negative Association for every
   degree-3 homogeneous Strongly Rayleigh measure.
-/

namespace IntervalUrns.StronglyRayleighDeg3AllNPF2

open scoped BigOperators Topology
open Filter
open IntervalUrns IntervalUrns.Conjectures IntervalUrns.CoupConjectures
open IntervalUrns.BoldAdvances IntervalUrns.RealStablePolyaSchur
open IntervalUrns.RealStableMultiBlock IntervalUrns.NonPolyaSchur
open IntervalUrns.MobiusRayleighContraction
open IntervalUrns.StronglyRayleighGeneral
open IntervalUrns.StronglyRayleighSynthesis
open IntervalUrns.StronglyRayleighIntervalReport
open IntervalUrns.StronglyRayleighLadder
open IntervalUrns.StronglyRayleighAllKBoxes
open IntervalUrns.StronglyRayleighGoldmanAllKMultiProbe
open IntervalUrns.IntervalRR2

noncomputable section

/-! ### Part 1: General `d, n` Tensor Polarization `SymTensor d n → IsHomogeneousSR d` -/

/-- Block `r : Fin n` of size `d` inside `Fin (n * d)` via `finProdFinEquiv`. -/
def polarBlock (n d : ℕ) (r : Fin n) : Finset (Fin (n * d)) :=
  Finset.univ.map ⟨fun j : Fin d => finProdFinEquiv (r, j),
    fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2⟩

lemma polarBlock_card (n d : ℕ) (r : Fin n) : (polarBlock n d r).card = d := by
  simp [polarBlock]

lemma polarBlock_disjoint {n d : ℕ} {r s : Fin n} (hrs : r ≠ s) :
    Disjoint (polarBlock n d r) (polarBlock n d s) := by
  rw [Finset.disjoint_left]
  intro x hxr hxs
  rcases Finset.mem_map.mp hxr with ⟨j₁, _, rfl⟩
  rcases Finset.mem_map.mp hxs with ⟨j₂, _, hEq⟩
  exact hrs (Prod.mk.inj (finProdFinEquiv.injective hEq)).1.symm

/-- Block-count vector of a subset `S : Finset (Fin (n * d))`. -/
def polarCounts (n d : ℕ) (S : Finset (Fin (n * d))) : Counts n :=
  fun r => (S ∩ polarBlock n d r).card

lemma polarCounts_le (n d : ℕ) (S : Finset (Fin (n * d))) (r : Fin n) :
    polarCounts n d S r ≤ d := by
  calc (S ∩ polarBlock n d r).card ≤ (polarBlock n d r).card := Finset.card_le_card Finset.inter_subset_right
    _ = d := polarBlock_card n d r

lemma polarCounts_sum (n d : ℕ) (S : Finset (Fin (n * d))) :
    ∑ r : Fin n, polarCounts n d S r = S.card := by
  unfold polarCounts
  rw [← Finset.card_biUnion (fun r _ s _ hrs =>
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (polarBlock_disjoint hrs))]
  congr 1; ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter, polarBlock,
    Finset.mem_map]
  constructor
  · rintro ⟨_, hxS, _⟩; exact hxS
  · intro hxS
    refine ⟨(finProdFinEquiv.symm x).1, hxS, (finProdFinEquiv.symm x).2, ?_⟩
    exact finProdFinEquiv.apply_symm_apply x

/-- The multiaffine polarization of a symmetric tensor `T : SymTensor d n` on `Fin (n * d)`:
each subset `S` of size `d` with block counts `x = polarCounts n d S` receives weight
`tensorCountLaw T x / ∏ r, C(d, x r)`. -/
def polarSetMeasure {d n : ℕ} (T : SymTensor d n) (S : Finset (Fin (n * d))) : ℝ :=
  tensorCountLaw T (polarCounts n d S) /
    ∏ r : Fin n, ((Nat.choose d (polarCounts n d S r) : ℕ) : ℝ)

lemma polarCounts_eq_bool_filter {n d : ℕ} (ω : Fin (n * d) → Bool) (r : Fin n) :
    polarCounts n d (supportOfBool ω) r = (polarBlock n d r |>.filter (fun x => ω x = true)).card := by
  unfold polarCounts supportOfBool
  congr 1; ext x
  simp [and_comm]

/-- Counting subsets `S ⊆ Fin (n * d)` with given block counts `x : Counts n`:
there are exactly `∏ r, C(d, x r)` such subsets! -/
lemma card_subsets_with_polarCounts {n d : ℕ} (x : Counts n) (_hx : ∀ r, x r ≤ d) :
    (Finset.univ.filter fun S : Finset (Fin (n * d)) => polarCounts n d S = x).card =
      ∏ r : Fin n, Nat.choose d (x r) := by
  have hbij : (Finset.univ.filter fun S : Finset (Fin (n * d)) => polarCounts n d S = x).card =
      (Fintype.piFinset fun r : Fin n => (polarBlock n d r).powersetCard (x r)).card := by
    refine Finset.card_bij (fun S _ r => S ∩ polarBlock n d r) ?_ ?_ ?_
    · intro S hS
      rw [Fintype.mem_piFinset]; intro r
      refine Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, ?_⟩
      exact congrFun (Finset.mem_filter.mp hS).2 r
    · intro S₁ _ S₂ _ hEq
      ext y
      let r := (finProdFinEquiv.symm y).1
      have hyr : y ∈ polarBlock n d r := by
        simp only [polarBlock, Finset.mem_map, Finset.mem_univ, true_and]
        exact ⟨(finProdFinEquiv.symm y).2, finProdFinEquiv.apply_symm_apply y⟩
      have h1 := Finset.ext_iff.mp (congrFun hEq r) y
      simpa [hyr] using h1
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      refine ⟨Finset.univ.biUnion f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · funext r; unfold polarCounts
        have hEq : (Finset.univ.biUnion f) ∩ polarBlock n d r = f r := by
          ext y
          simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨s, hys⟩, hyr⟩
            have hsub := (Finset.mem_powersetCard.mp (hf s)).1 hys
            have hrs : s = r := by
              by_contra hne; exact Finset.disjoint_left.mp (polarBlock_disjoint hne) hsub hyr
            subst hrs; exact hys
          · intro hyr
            exact ⟨⟨r, hyr⟩, (Finset.mem_powersetCard.mp (hf r)).1 hyr⟩
        rw [hEq, (Finset.mem_powersetCard.mp (hf r)).2]
      · funext r
        ext y
        simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨s, hys⟩, hyr⟩
          have hsub := (Finset.mem_powersetCard.mp (hf s)).1 hys
          have hrs : s = r := by
            by_contra hne; exact Finset.disjoint_left.mp (polarBlock_disjoint hne) hsub hyr
          subst hrs; exact hys
        · intro hyr
          exact ⟨⟨r, hyr⟩, (Finset.mem_powersetCard.mp (hf r)).1 hyr⟩
  rw [hbij, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun r _ => by rw [Finset.card_powersetCard, polarBlock_card]

/-- Partial polarization of `T : SymTensor d n`: coordinates `< m` are polarized into `d` variables
`z (r, 0), ..., z (r, d - 1)`, while coordinates `≥ m` are evaluated at `w r`. -/
def partPolar {d n : ℕ} (T : SymTensor d n) (m : ℕ) (z : Fin (n * d) → ℂ) (w : Fin n → ℂ) : ℂ :=
  ∑ x ∈ validCounts d n,
    (tensorCountLaw T x : ℂ) *
      ∏ r : Fin n,
        if r.val < m then
          (∑ W ∈ (Finset.univ : Finset (Fin d)).powersetCard (x r),
              ∏ j ∈ W, z (finProdFinEquiv (r, j))) /
            ((Nat.choose d (x r) : ℕ) : ℂ)
        else (w r) ^ (x r)

lemma evalC_eq_sum_validCounts {d n : ℕ} (T : SymTensor d n) (w : Fin n → ℂ) :
    evalC T w = ∑ x ∈ validCounts d n, (tensorCountLaw T x : ℂ) * ∏ r : Fin n, (w r) ^ (x r) := by
  unfold evalC tensorCountLaw
  have hpush : ∀ x : Counts n,
      ((∑ a : Fin d → Fin n, if occupancy a = x then T.coeff a else 0 : ℝ) : ℂ) *
        ∏ r : Fin n, (w r) ^ (x r) =
      ∑ a : Fin d → Fin n, if occupancy a = x then (T.coeff a : ℂ) * ∏ t : Fin d, w (a t) else 0 := by
    intro x
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : occupancy a = x
    · simp only [h, ↓reduceIte]
      congr 1
      have hprod : ∏ t : Fin d, w (a t) = ∏ r : Fin n, (w r) ^ (occupancy a r) := by
        rw [← Finset.prod_fiberwise_of_maps_to (g := a) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun r _ => ?_
        calc (∏ t ∈ Finset.univ.filter (fun t => a t = r), w (a t))
            = ∏ _t ∈ Finset.univ.filter (fun t => a t = r), w r :=
                Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
          _ = (w r) ^ (occupancy a r) := by rw [Finset.prod_const]; rfl
      rw [hprod, h]
    · simp [h]
  simp_rw [hpush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hmem : occupancy a ∈ validCounts d n := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r => Finset.mem_range.mpr ?_, ?_⟩
    · have : occupancy a r ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
      simp only [Finset.card_univ, Fintype.card_fin] at this; omega
    · unfold occupancy
      rw [← Finset.card_biUnion (fun r _ s _ hrs => by
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro t ht1 ht2
        exact hrs ((Finset.mem_filter.mp ht1).2.symm.trans (Finset.mem_filter.mp ht2).2))]
      have hU : (Finset.univ.biUnion fun r : Fin n => Finset.univ.filter fun t : Fin d => a t = r) = Finset.univ := by
        ext t; simp
      rw [hU]; simp
  rw [Finset.sum_eq_single (occupancy a)]
  · simp
  · intro x _ hne; simp [Ne.symm hne]
  · intro hm; exact absurd hmem hm

lemma partPolar_zero {d n : ℕ} (T : SymTensor d n) (z : Fin (n * d) → ℂ) (w : Fin n → ℂ) :
    partPolar T 0 z w = evalC T w := by
  rw [evalC_eq_sum_validCounts]
  unfold partPolar
  simp

lemma partPolar_n {d n : ℕ} (T : SymTensor d n) (z : Fin (n * d) → ℂ) (w : Fin n → ℂ) :
    partPolar T n z w = srPoly d (polarSetMeasure T) z := by
  unfold partPolar srPoly polarSetMeasure
  have h1 : ∀ x ∈ validCounts d n,
      (tensorCountLaw T x : ℂ) *
        ∏ r : Fin n,
          (if r.val < n then
            (∑ W ∈ (Finset.univ : Finset (Fin d)).powersetCard (x r),
                ∏ j ∈ W, z (finProdFinEquiv (r, j))) /
              ((Nat.choose d (x r) : ℕ) : ℂ)
          else (w r) ^ (x r)) =
      ∑ S ∈ (Finset.univ : Finset (Fin (n * d))).powersetCard d,
        if polarCounts n d S = x then
          ((tensorCountLaw T (polarCounts n d S) /
            ∏ r : Fin n, ((Nat.choose d (polarCounts n d S r) : ℕ) : ℝ) : ℝ) : ℂ) *
            ∏ i ∈ S, z i
        else 0 := by
    intro x hx
    have hxsum : ∑ r : Fin n, x r = d := (Finset.mem_filter.mp hx).2
    have h1' : (∏ r : Fin n,
        (if r.val < n then
          (∑ W ∈ (Finset.univ : Finset (Fin d)).powersetCard (x r),
              ∏ j ∈ W, z (finProdFinEquiv (r, j))) /
            ((Nat.choose d (x r) : ℕ) : ℂ)
        else (w r) ^ (x r))) =
      (∏ r : Fin n, ∑ W ∈ (Finset.univ : Finset (Fin d)).powersetCard (x r),
          ∏ j ∈ W, z (finProdFinEquiv (r, j))) /
        ∏ r : Fin n, ((Nat.choose d (x r) : ℕ) : ℂ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun r _ => by simp [r.isLt]
    rw [h1', Finset.prod_univ_sum, ← mul_div_assoc, mul_div_right_comm, Finset.mul_sum]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun f _ => Finset.univ.biUnion fun r => (f r).map
        ⟨fun j => finProdFinEquiv (r, j), fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2⟩)
      ?_ ?_ ?_ ?_
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      have hdisj : ∀ r ∈ (Finset.univ : Finset (Fin n)), ∀ s ∈ (Finset.univ : Finset (Fin n)), r ≠ s →
          Disjoint ((f r).map ⟨fun j => finProdFinEquiv (r, j), fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2⟩)
            ((f s).map ⟨fun j => finProdFinEquiv (s, j), fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2⟩) := by
        intro r _ s _ hrs
        refine Disjoint.mono (Finset.map_subset_map.mpr (Finset.subset_univ _))
          (Finset.map_subset_map.mpr (Finset.subset_univ _)) (polarBlock_disjoint hrs)
      have hpc : polarCounts n d (Finset.univ.biUnion fun r => (f r).map
          ⟨fun j => finProdFinEquiv (r, j), fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2⟩) = x := by
        funext r; unfold polarCounts
        have hEq : (Finset.univ.biUnion fun s => (f s).map
            ⟨fun j => finProdFinEquiv (s, j), fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2⟩) ∩
            polarBlock n d r = (f r).map
            ⟨fun j => finProdFinEquiv (r, j), fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2⟩ := by
          ext y; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_map, polarBlock]
          constructor
          · rintro ⟨⟨s, j, hj, rfl⟩, j', hEq'⟩
            have hsr : s = r := (Prod.mk.inj (finProdFinEquiv.injective hEq')).1.symm
            subst hsr; exact ⟨j, hj, rfl⟩
          · rintro ⟨j, hj, rfl⟩; exact ⟨⟨r, j, hj, rfl⟩, j, rfl⟩
        rw [hEq, Finset.card_map, (Finset.mem_powersetCard.mp (hf r)).2]
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hpc⟩
      rw [← polarCounts_sum n d, hpc, hxsum]
    · intro f₁ _ f₂ _ hEq
      funext r; ext j
      have h1 := Finset.ext_iff.mp hEq (finProdFinEquiv (r, j))
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map] at h1
      constructor
      · intro hj
        rcases h1.mp ⟨r, j, hj, rfl⟩ with ⟨s, j', hj', hEq'⟩
        rcases Prod.mk.inj (finProdFinEquiv.injective hEq') with ⟨rfl, rfl⟩
        exact hj'
      · intro hj
        rcases h1.mpr ⟨r, j, hj, rfl⟩ with ⟨s, j', hj', hEq'⟩
        rcases Prod.mk.inj (finProdFinEquiv.injective hEq') with ⟨rfl, rfl⟩
        exact hj'
    · intro S hS
      obtain ⟨_, hpc⟩ := Finset.mem_filter.mp hS
      let f : Fin n → Finset (Fin d) := fun r =>
        Finset.univ.filter fun j : Fin d => finProdFinEquiv (r, j) ∈ S
      refine ⟨f, Fintype.mem_piFinset.mpr fun r => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · have hEq : (f r).map ⟨fun j => finProdFinEquiv (r, j),
            fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2⟩ = S ∩ polarBlock n d r := by
          ext y; simp only [f, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_inter, polarBlock]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨hj, j, rfl⟩
          · rintro ⟨hyS, j, rfl⟩; exact ⟨j, hyS, rfl⟩
        have hc := congrArg Finset.card hEq
        rw [Finset.card_map] at hc
        rw [hc]; exact congrFun hpc r
      · ext y
        simp only [f, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_filter]
        constructor
        · rintro ⟨r, j, hj, rfl⟩; exact hj
        · intro hyS
          have hy : finProdFinEquiv ((finProdFinEquiv.symm y).1, (finProdFinEquiv.symm y).2) = y :=
            finProdFinEquiv.apply_symm_apply y
          exact ⟨(finProdFinEquiv.symm y).1, (finProdFinEquiv.symm y).2, by rwa [hy], hy⟩
    · intro f hf
      have hdisj : ∀ r ∈ (Finset.univ : Finset (Fin n)), ∀ s ∈ (Finset.univ : Finset (Fin n)), r ≠ s →
          Disjoint ((f r).map ⟨fun j => finProdFinEquiv (r, j), fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2⟩)
            ((f s).map ⟨fun j => finProdFinEquiv (s, j), fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2⟩) := by
        intro r _ s _ hrs
        refine Disjoint.mono (Finset.map_subset_map.mpr (Finset.subset_univ _))
          (Finset.map_subset_map.mpr (Finset.subset_univ _)) (polarBlock_disjoint hrs)
      rw [Fintype.mem_piFinset] at hf
      have hpc : polarCounts n d (Finset.univ.biUnion fun r => (f r).map
          ⟨fun j => finProdFinEquiv (r, j), fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2⟩) = x := by
        funext r; unfold polarCounts
        have hEq : (Finset.univ.biUnion fun s => (f s).map
            ⟨fun j => finProdFinEquiv (s, j), fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2⟩) ∩
            polarBlock n d r = (f r).map
            ⟨fun j => finProdFinEquiv (r, j), fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2⟩ := by
          ext y; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_map, polarBlock]
          constructor
          · rintro ⟨⟨s, j, hj, rfl⟩, j', hEq'⟩
            have hsr : s = r := (Prod.mk.inj (finProdFinEquiv.injective hEq')).1.symm
            subst hsr; exact ⟨j, hj, rfl⟩
          · rintro ⟨j, hj, rfl⟩; exact ⟨⟨r, j, hj, rfl⟩, j, rfl⟩
        rw [hEq, Finset.card_map, (Finset.mem_powersetCard.mp (hf r)).2]
      rw [hpc, Complex.ofReal_div, Complex.ofReal_prod, Finset.prod_biUnion hdisj]
      simp only [Complex.ofReal_natCast, Finset.prod_map]
      rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hmem : polarCounts n d S ∈ validCounts d n := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (polarCounts_le n d S r)), ?_⟩
    rw [polarCounts_sum, (Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_eq_single (polarCounts n d S)]
  · simp
  · intro x _ hne; simp [Ne.symm hne]
  · intro hm; exact absurd hmem hm

/-- **THEOREM — General `d, n` Tensor Polarization Preserves Real Stability (`polarSetMeasure_isHomogeneousSR`)**:
For EVERY `d n : ℕ` and EVERY nonnegative `RealStable` `T : SymTensor d n`, `polarSetMeasure T`
is a degree-`d` homogeneous Strongly Rayleigh measure on `Fin (n * d)`! -/
theorem polarSetMeasure_isHomogeneousSR {d n : ℕ} {T : SymTensor d n}
    (hRS : RealStable T) (hnn : ∀ a, 0 ≤ T.coeff a) :
    IsHomogeneousSR d (polarSetMeasure T) := by
  refine ⟨fun S _ => div_nonneg
    (Finset.sum_nonneg fun a _ => by split_ifs; exact hnn a; exact le_rfl)
    (Finset.prod_nonneg fun r _ => Nat.cast_nonneg _), fun z hz => ?_⟩
  -- Prove `partPolar T m z w ≠ 0` for all `m ≤ n`, `z ∈ ℍ^{n*d}`, `w ∈ ℍ^n` by induction on `m`!
  have hind : ∀ m ≤ n, ∀ (w : Fin n → ℂ), (∀ r, 0 < (w r).im) → partPolar T m z w ≠ 0 := by
    intro m
    induction m with
    | zero =>
      intro _ w hw
      rw [partPolar_zero]; exact hRS w hw
    | succ m ih =>
      intro hm w hw
      have hm_lt : m < n := Nat.lt_of_succ_le hm
      let r₀ : Fin n := ⟨m, hm_lt⟩
      -- Express `t ↦ partPolar T m z (Function.update w r₀ t)` as a degree-`≤ d` polynomial `p(t)`!
      let coeffK (k : ℕ) : ℂ :=
        ∑ x ∈ validCounts d n,
          if x r₀ = k then
            (tensorCountLaw T x : ℂ) *
              ∏ r ∈ Finset.univ.erase r₀,
                if r.val < m then
                  (∑ W ∈ (Finset.univ : Finset (Fin d)).powersetCard (x r),
                      ∏ j ∈ W, z (finProdFinEquiv (r, j))) /
                    ((Nat.choose d (x r) : ℕ) : ℂ)
                else (w r) ^ (x r)
          else 0
      let p : Polynomial ℂ := ∑ k ∈ Finset.range (d + 1), Polynomial.C (coeffK k) * Polynomial.X ^ k
      have hp_deg : p.natDegree ≤ d := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
        exact le_trans (Polynomial.natDegree_C_mul_X_pow_le (coeffK k) k) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      have hp_coeff : ∀ k ≤ d, p.coeff k = coeffK k := fun k hk => by
        dsimp only [p]
        have hsc : (∑ j ∈ Finset.range (d + 1), Polynomial.C (coeffK j) * Polynomial.X ^ j).coeff k =
            ∑ j ∈ Finset.range (d + 1), (Polynomial.C (coeffK j) * Polynomial.X ^ j).coeff k :=
          map_sum (Polynomial.lcoeff ℂ k) _ _
        rw [hsc]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [hjk.symm]
        · intro hm'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hm'
      have hp_eval : ∀ y : ℂ, p.eval y = partPolar T m z (Function.update w r₀ y) := fun y => by
        dsimp only [p]
        have hse : (∑ k ∈ Finset.range (d + 1), Polynomial.C (coeffK k) * Polynomial.X ^ k).eval y =
            ∑ k ∈ Finset.range (d + 1), (Polynomial.C (coeffK k) * Polynomial.X ^ k).eval y :=
          map_sum (Polynomial.evalRingHom y) _ _
        rw [hse]
        simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        dsimp only [coeffK]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        unfold partPolar
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxr₀ : x r₀ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 r₀))
        rw [Finset.sum_eq_single (x r₀)]
        · simp only [↓reduceIte]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
          have hnotlt : ¬ r₀.val < m := by simp [r₀]
          simp only [hnotlt, ↓reduceIte, Function.update_self]
          have hrest : (∏ r ∈ Finset.univ.erase r₀,
              if r.val < m then
                (∑ W ∈ (Finset.univ : Finset (Fin d)).powersetCard (x r),
                    ∏ j ∈ W, z (finProdFinEquiv (r, j))) /
                  ((Nat.choose d (x r) : ℕ) : ℂ)
              else (Function.update w r₀ y r) ^ (x r)) =
            ∏ r ∈ Finset.univ.erase r₀,
              if r.val < m then
                (∑ W ∈ (Finset.univ : Finset (Fin d)).powersetCard (x r),
                    ∏ j ∈ W, z (finProdFinEquiv (r, j))) /
                  ((Nat.choose d (x r) : ℕ) : ℂ)
              else (w r) ^ (x r) :=
            Finset.prod_congr rfl fun r hr => by
              have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
              simp [Function.update_of_ne hne]
          rw [hrest]; ring
        · intro k _ hk; simp [Ne.symm hk]
        · intro hm'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hxr₀)) hm'
      have hp_no : ∀ y : ℂ, 0 < y.im → p.eval y ≠ 0 := fun y hy => by
        rw [hp_eval y]
        refine ih (Nat.le_of_succ_le hm) (Function.update w r₀ y) fun r => ?_
        by_cases hr : r = r₀
        · subst hr; simpa using hy
        · simp [Function.update_of_ne hr, hw r]
      have hpol_ne := grace_walsh_szego_uhp d p hp_deg hp_no (fun j => z (finProdFinEquiv (r₀, j)))
        (fun j => hz _)
      -- Show `polarize d p (fun j => z (r₀, j)) = partPolar T (m + 1) z w`!
      suffices hEq : polarize d p (fun j => z (finProdFinEquiv (r₀, j))) = partPolar T (m + 1) z w by
        rwa [← hEq]
      unfold polarize
      have hterm : ∀ k ∈ Finset.range (d + 1),
          p.coeff k * (∑ W ∈ (Finset.univ : Finset (Fin d)).powersetCard k, ∏ j ∈ W, z (finProdFinEquiv (r₀, j))) /
            ((Nat.choose d k : ℕ) : ℂ) =
          ∑ x ∈ validCounts d n,
            if x r₀ = k then
              (tensorCountLaw T x : ℂ) *
                ((∑ W ∈ (Finset.univ : Finset (Fin d)).powersetCard (x r₀), ∏ j ∈ W, z (finProdFinEquiv (r₀, j))) /
                  ((Nat.choose d (x r₀) : ℕ) : ℂ)) *
                ∏ r ∈ Finset.univ.erase r₀,
                  if r.val < m then
                    (∑ W ∈ (Finset.univ : Finset (Fin d)).powersetCard (x r),
                        ∏ j ∈ W, z (finProdFinEquiv (r, j))) /
                      ((Nat.choose d (x r) : ℕ) : ℂ)
                  else (w r) ^ (x r)
            else 0 := fun k hk => by
        rw [hp_coeff k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
        dsimp only [coeffK]
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hxr : x r₀ = k
        · subst hxr; simp only [↓reduceIte]; ring
        · simp [hxr]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      unfold partPolar
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxr₀ : x r₀ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 r₀))
      rw [Finset.sum_eq_single (x r₀)]
      · simp only [↓reduceIte]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
        have hlt : r₀.val < m + 1 := Nat.lt_succ_self m
        simp only [hlt, ↓reduceIte]
        have hrest : (∏ r ∈ Finset.univ.erase r₀,
            if r.val < m + 1 then
              (∑ W ∈ (Finset.univ : Finset (Fin d)).powersetCard (x r),
                  ∏ j ∈ W, z (finProdFinEquiv (r, j))) /
                ((Nat.choose d (x r) : ℕ) : ℂ)
            else (w r) ^ (x r)) =
          ∏ r ∈ Finset.univ.erase r₀,
            if r.val < m then
              (∑ W ∈ (Finset.univ : Finset (Fin d)).powersetCard (x r),
                  ∏ j ∈ W, z (finProdFinEquiv (r, j))) /
                ((Nat.choose d (x r) : ℕ) : ℂ)
            else (w r) ^ (x r) :=
          Finset.prod_congr rfl fun r hr => by
            have hne : r.val ≠ m := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
            have hiff : r.val < m + 1 ↔ r.val < m := by omega
            simp [hiff]
        rw [hrest]; ring
      · intro k _ hk; simp [Ne.symm hk]
      · intro hm'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hxr₀)) hm'
  rw [← partPolar_n T z (fun _ => Complex.I)]
  exact hind n le_rfl (fun _ => Complex.I) (fun _ => by simp)

/-- `allKMultiEntry` of the polarized Strongly Rayleigh measure `toBoolMeasure d (polarSetMeasure T)`
equals the exact `tensorCountLaw T` lower-cutoff marginal table! -/
lemma allKMultiEntry_polar_eq {d n : ℕ} (T : SymTensor d n)
    (u v : Fin n) (_huv : u ≠ v) (α : Fin n → ℝ) (i j : ℕ) :
    let rest := ((Finset.univ : Finset (Fin n)).erase u).erase v
    let k := rest.toList.length
    let R : Fin k → Finset (Fin (n * d)) := fun idx => polarBlock n d (rest.toList[idx.val])
    let α' : Fin k → ℝ := fun idx => α (rest.toList[idx.val])
    allKMultiEntry (toBoolMeasure d (polarSetMeasure T)) (polarBlock n d u) (polarBlock n d v) R α' i j =
      ∑ x ∈ validCounts d n,
        if x u = i ∧ x v = j then
          tensorCountLaw T x * ∏ r ∈ rest, (if 1 ≤ x r then (1 : ℝ) else α r)
        else 0 := by
  intro rest k R α'
  unfold allKMultiEntry allKTilted toBoolMeasure polarSetMeasure
  -- Match each `ω` with `S = supportOfBool ω` (via `supportOfBool` bijection on `Fin (n * d) → Bool`).
  have hnodup : rest.toList.Nodup := Finset.nodup_toList rest
  have hprod_eq : ∀ ω : Fin (n * d) → Bool,
      (∏ idx : Fin k, if ∃ y ∈ R idx, ω y = true then (1 : ℝ) else α' idx) =
      ∏ r ∈ rest, (if 1 ≤ polarCounts n d (supportOfBool ω) r then (1 : ℝ) else α r) := fun ω => by
    refine Finset.prod_bij (fun (idx : Fin k) _ => rest.toList[idx.val]) ?_ ?_ ?_ ?_
    · intro idx _; exact Finset.mem_toList.mp (List.getElem_mem idx.isLt)
    · intro idx₁ _ idx₂ _ hEq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hEq)
    · intro r hr
      rcases List.mem_iff_getElem.mp (Finset.mem_toList.mpr hr) with ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
    · intro idx _
      have hiff : (∃ y ∈ R idx, ω y = true) ↔ 1 ≤ polarCounts n d (supportOfBool ω) rest.toList[idx.val] := by
        dsimp only [R]
        rw [polarCounts_eq_bool_filter, Nat.one_le_iff_ne_zero, ne_eq, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        push Not; rfl
      simp [hiff, α']
  have hrew : (∑ ω : Fin (n * d) → Bool,
      if (polarBlock n d u |>.filter fun x => ω x = true).card = i ∧
         (polarBlock n d v |>.filter fun x => ω x = true).card = j then
        (if (supportOfBool ω).card = d then
          tensorCountLaw T (polarCounts n d (supportOfBool ω)) /
            ∏ r : Fin n, ((Nat.choose d (polarCounts n d (supportOfBool ω) r) : ℕ) : ℝ)
        else 0) * ∏ idx : Fin k, (if ∃ y ∈ R idx, ω y = true then (1 : ℝ) else α' idx)
      else 0) =
    ∑ S : Finset (Fin (n * d)),
      if polarCounts n d S u = i ∧ polarCounts n d S v = j ∧ S.card = d then
        (tensorCountLaw T (polarCounts n d S) /
          ∏ r : Fin n, ((Nat.choose d (polarCounts n d S r) : ℕ) : ℝ)) *
          ∏ r ∈ rest, (if 1 ≤ polarCounts n d S r then (1 : ℝ) else α r)
      else 0 := by
    refine Finset.sum_equiv (⟨supportOfBool, fun S => fun y => decide (y ∈ S),
      fun ω => by funext y; simp [supportOfBool],
      fun S => by ext y; simp [supportOfBool]⟩ : (Fin (n * d) → Bool) ≃ Finset (Fin (n * d)))
      (by simp) fun ω _ => ?_
    rw [← polarCounts_eq_bool_filter, ← polarCounts_eq_bool_filter, hprod_eq ω]
    by_cases h1 : polarCounts n d (supportOfBool ω) u = i ∧ polarCounts n d (supportOfBool ω) v = j
    · by_cases h2 : (supportOfBool ω).card = d
      · simp [h1.1, h1.2, h2]
      · simp [h1.1, h1.2, h2]
    · have hneg : ¬(polarCounts n d (supportOfBool ω) u = i ∧ polarCounts n d (supportOfBool ω) v = j ∧
          (supportOfBool ω).card = d) := fun hc => h1 ⟨hc.1, hc.2.1⟩
      simp [h1, hneg]
  rw [hrew]
  -- Group `S` by `x = polarCounts n d S ∈ validCounts d n`!
  have hgroup : (∑ S : Finset (Fin (n * d)),
      if polarCounts n d S u = i ∧ polarCounts n d S v = j ∧ S.card = d then
        (tensorCountLaw T (polarCounts n d S) /
          ∏ r : Fin n, ((Nat.choose d (polarCounts n d S r) : ℕ) : ℝ)) *
          ∏ r ∈ rest, (if 1 ≤ polarCounts n d S r then (1 : ℝ) else α r)
      else 0) =
    ∑ x ∈ validCounts d n, ∑ S ∈ Finset.univ.filter (fun S => polarCounts n d S = x),
      if x u = i ∧ x v = j then
        (tensorCountLaw T x / ∏ r : Fin n, ((Nat.choose d (x r) : ℕ) : ℝ)) *
          ∏ r ∈ rest, (if 1 ≤ x r then (1 : ℝ) else α r)
      else 0 := by
    have h1 : (∑ x ∈ validCounts d n, ∑ S ∈ Finset.univ.filter (fun S => polarCounts n d S = x),
        if x u = i ∧ x v = j then
          (tensorCountLaw T x / ∏ r : Fin n, ((Nat.choose d (x r) : ℕ) : ℝ)) *
            ∏ r ∈ rest, (if 1 ≤ x r then (1 : ℝ) else α r)
        else 0) =
      ∑ x ∈ validCounts d n, ∑ S ∈ Finset.univ.filter (fun S => polarCounts n d S = x),
        if polarCounts n d S u = i ∧ polarCounts n d S v = j ∧ S.card = d then
          (tensorCountLaw T (polarCounts n d S) /
            ∏ r : Fin n, ((Nat.choose d (polarCounts n d S r) : ℕ) : ℝ)) *
            ∏ r ∈ rest, (if 1 ≤ polarCounts n d S r then (1 : ℝ) else α r)
        else 0 := by
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun S hS => ?_
      have hpc : polarCounts n d S = x := (Finset.mem_filter.mp hS).2
      have hcard : S.card = d := by rw [← polarCounts_sum n d, hpc, (Finset.mem_filter.mp hx).2]
      simp [hpc, hcard]
    rw [h1, ← Finset.sum_biUnion]
    · symm
      refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot => ?_
      by_cases hcond : polarCounts n d S u = i ∧ polarCounts n d S v = j ∧ S.card = d
      · exfalso; apply hnot
        refine Finset.mem_biUnion.mpr ⟨polarCounts n d S, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (polarCounts_le n d S r)), ?_⟩
        rw [polarCounts_sum, hcond.2.2]
      · simp [hcond]
    · intro x _ y _ hxy
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro S hx hy
      exact hxy ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  rw [hgroup]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxle : ∀ r, x r ≤ d := fun r =>
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 r))
  rw [Finset.sum_const, card_subsets_with_polarCounts x hxle, nsmul_eq_mul]
  by_cases hij : x u = i ∧ x v = j
  · simp only [hij, and_self, ↓reduceIte, Nat.cast_prod]
    have hne : (∏ r : Fin n, ((Nat.choose d (x r) : ℕ) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ => Nat.cast_ne_zero.mpr (Nat.choose_pos (hxle r)).ne'
    field_simp [hne]
  · simp [hij]

/-! ### Part 2: All-`n` Degree-3 General-`PF₂` `RR₂` & Full Simultaneous CNA -/

/-- For strictly positive `RealStable` `T : SymTensor 3 n` and strictly positive `IsPF2Seq` weights
`w : Fin n → ℕ → ℝ`, the `(0, 0) < (1, 1)` minor of the `(u, v)` marginal table satisfies `RR₂`. -/
lemma tensor_deg3_all_n_pf2_minor01_pos {n : ℕ}
    (T : SymTensor 3 n) (hRS : RealStable T) (hpos : ∀ a, 0 < T.coeff a)
    (u v : Fin n) (huv : u ≠ v)
    (w : Fin n → ℕ → ℝ) (hw : ∀ r, IsPF2Seq (w r)) (hwpos : ∀ r k, k ≤ 3 → 0 < w r k) :
    let M : ℕ → ℕ → ℝ := fun i j => ∑ x ∈ validCounts 3 n,
      if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0
    M 0 0 * M 1 1 ≤ M 0 1 * M 1 0 := by
  intro M
  let rest : Finset (Fin n) := ((Finset.univ : Finset (Fin n)).erase u).erase v
  -- Rescale `T` by `lam r := if r ∈ rest then w r 2 / w r 1 else 1 > 0`!
  let lam : Fin n → ℝ := fun r => if r ∈ rest then w r 2 / w r 1 else 1
  have hlam_pos : ∀ r, 0 < lam r := fun r => by
    dsimp only [lam]; split_ifs
    · exact div_pos (hwpos r 2 (by omega)) (hwpos r 1 (by omega))
    · exact zero_lt_one
  let T' : SymTensor 3 n := RealStableMultiBlock.scaleTensor lam T
  have hRS' : RealStable T' := realStable_scaleTensor lam hlam_pos T hRS
  have hnn' : ∀ a, 0 ≤ T'.coeff a := fun a => le_of_lt (scaleTensor_pos lam hlam_pos T hpos a)
  have hSR_polar : IsStronglyRayleigh (n * 3) (toBoolMeasure 3 (polarSetMeasure T')) :=
    isStronglyRayleigh_of_isHomogeneousSR (polarSetMeasure_isHomogeneousSR hRS' hnn')
  let α : Fin n → ℝ := fun r => w r 0 * w r 2 / (w r 1) ^ 2
  have hα_bd : ∀ r, 0 ≤ α r ∧ α r ≤ 1 := fun r => by
    have h0 := hwpos r 0 (by omega)
    have h1 := hwpos r 1 (by omega)
    have h2 := hwpos r 2 (by omega)
    have hlc : w r 0 * w r 2 ≤ w r 1 * w r 1 := by
      simpa using (hw r).2 0 1 1 (by omega)
    exact ⟨by positivity, (div_le_one (sq_pos_of_pos h1)).mpr (by nlinarith)⟩
  let k := rest.toList.length
  let R : Fin k → Finset (Fin (n * 3)) := fun idx => polarBlock n 3 (rest.toList[idx.val])
  let α' : Fin k → ℝ := fun idx => α (rest.toList[idx.val])
  have hnodup : rest.toList.Nodup := Finset.nodup_toList rest
  have hmem_rest : ∀ idx : Fin k, rest.toList[idx.val] ∈ rest := fun idx =>
    Finset.mem_toList.mp (List.getElem_mem idx.isLt)
  have hRR2 := stronglyRayleigh_all_k_pf2_multiProbe_rr2 hSR_polar (R := R) (α := α')
    (polarBlock_disjoint huv)
    (fun idx => polarBlock_disjoint (fun h => by
      have hm := hmem_rest idx; rw [← h] at hm
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 rfl))
    (fun idx => polarBlock_disjoint (fun h => by
      have hm := hmem_rest idx; rw [← h] at hm
      exact (Finset.mem_erase.mp hm).1 rfl))
    (fun r s hrs => polarBlock_disjoint fun hEq => hrs (Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hEq)))
    (fun idx => hα_bd (rest.toList[idx.val]))
  have h01 := hRR2 0 1 0 1 (by omega) (by omega)
  rw [allKMultiEntry_polar_eq T' u v huv α 0 0, allKMultiEntry_polar_eq T' u v huv α 1 1,
      allKMultiEntry_polar_eq T' u v huv α 0 1, allKMultiEntry_polar_eq T' u v huv α 1 0] at h01
  -- Relate `tensorCountLaw T' x` to `tensorCountLaw T x * ∏ r, (lam r) ^ (x r)`!
  have hlaw' : ∀ x : Counts n, tensorCountLaw T' x = tensorCountLaw T x * ∏ r : Fin n, (lam r) ^ (x r) := by
    intro x; unfold T' tensorCountLaw RealStableMultiBlock.scaleTensor
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : occupancy a = x
    · simp only [h, ↓reduceIte]; congr 1
      have hprod : ∏ t : Fin 3, lam (a t) = ∏ r : Fin n, (lam r) ^ (occupancy a r) := by
        rw [← Finset.prod_fiberwise_of_maps_to (g := a) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun r _ => ?_
        calc (∏ t ∈ Finset.univ.filter (fun t => a t = r), lam (a t))
            = ∏ _t ∈ Finset.univ.filter (fun t => a t = r), lam r :=
                Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
          _ = (lam r) ^ (occupancy a r) := by rw [Finset.prod_const]; rfl
      rw [hprod, h]
    · simp [h]
  -- Define scale factor `C := ∏ r ∈ rest, (w r 1)^2 / w r 2 > 0`.
  let cR (r : Fin n) : ℝ := (w r 1) ^ 2 / w r 2
  have hcR_pos : ∀ r ∈ rest, 0 < cR r := fun r _ =>
    div_pos (sq_pos_of_pos (hwpos r 1 (by omega))) (hwpos r 2 (by omega))
  let C : ℝ := ∏ r ∈ rest, cR r
  have hC_pos : 0 < C := Finset.prod_pos hcR_pos
  have hw_eq_le2 : ∀ r ∈ rest, ∀ m ≤ 2,
      w r m = cR r * (lam r) ^ m * (if 1 ≤ m then (1 : ℝ) else α r) := fun r hr m hm => by
    have h1 := ne_of_gt (hwpos r 1 (by omega))
    have h2 := ne_of_gt (hwpos r 2 (by omega))
    dsimp only [cR, lam, α]; simp only [hr, ↓reduceIte]
    interval_cases m <;> simp <;> field_simp [h1, h2]
  have hw_le_3 : ∀ r ∈ rest, ∀ m ≤ 3,
      w r m ≤ cR r * (lam r) ^ m * (if 1 ≤ m then (1 : ℝ) else α r) := fun r hr m hm => by
    by_cases hm2 : m ≤ 2
    · exact le_of_eq (hw_eq_le2 r hr m hm2)
    · have hm3 : m = 3 := by omega
      subst hm3
      have h1 := hwpos r 1 (by omega)
      have h2 := hwpos r 2 (by omega)
      have hlc : w r 1 * w r 3 ≤ w r 2 * w r 2 := by
        simpa using (hw r).2 1 2 1 (by omega)
      dsimp only [cR, lam]; simp only [hr, ↓reduceIte, Nat.one_le_ofNat, mul_one]
      have heq : (w r 1) ^ 2 / w r 2 * (w r 2 / w r 1) ^ 3 = (w r 2) ^ 2 / w r 1 := by
        field_simp [ne_of_gt h1, ne_of_gt h2]
      rw [heq, le_div_iff₀ h1]; nlinarith
  -- Split `∏ r : Fin n, w r (x r) = w u (x u) * w v (x v) * ∏ r ∈ rest, w r (x r)`!
  have hprod_split : ∀ (f : Fin n → ℝ),
      ∏ r : Fin n, f r = f u * f v * ∏ r ∈ rest, f r := fun f => by
    have hv_mem : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
      Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ u),
        ← Finset.mul_prod_erase ((Finset.univ : Finset (Fin n)).erase u) f hv_mem]
    ring
  let M_hat (i j : ℕ) : ℝ :=
    ∑ x ∈ validCounts 3 n,
      if x u = i ∧ x v = j then
        tensorCountLaw T' x * ∏ r ∈ rest, (if 1 ≤ x r then (1 : ℝ) else α r)
      else 0
  have hM_eq : ∀ i j, 1 ≤ i + j →
      M i j = w u i * w v j * C * M_hat i j := fun i j hij => by
    dsimp only [M, M_hat]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    by_cases hc : x u = i ∧ x v = j
    · simp only [hc.1, hc.2, and_self, ↓reduceIte, hlaw']
      have hsum : ∑ r : Fin n, x r = 3 := (Finset.mem_filter.mp hx).2
      have hrem : ∀ r ∈ rest, x r ≤ 2 := fun r hr => by
        have h1 : x u + x v + ∑ s ∈ rest, x s = 3 := by
          have hv_mem : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
            Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
          rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ u),
              ← Finset.add_sum_erase ((Finset.univ : Finset (Fin n)).erase u) x hv_mem] at hsum
          change x u + (x v + ∑ s ∈ rest, x s) = 3 at hsum
          omega
        have hle : x r ≤ ∑ s ∈ rest, x s := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr
        omega
      rw [hprod_split (fun r => w r (x r)), hprod_split (fun r => (lam r) ^ (x r)), hc.1, hc.2]
      have hlam_uv : lam u = 1 ∧ lam v = 1 := by
        constructor <;> (dsimp only [lam, rest]; simp)
      rw [hlam_uv.1, hlam_uv.2, one_pow, one_pow, mul_one, one_mul]
      have hrest_eq : (∏ r ∈ rest, w r (x r)) =
          C * (∏ r ∈ rest, (lam r) ^ (x r)) * ∏ r ∈ rest, (if 1 ≤ x r then (1 : ℝ) else α r) := by
        dsimp only [C]; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun r hr => hw_eq_le2 r hr (x r) (hrem r hr)
      rw [hrest_eq]; ring
    · simp [hc]
  have hM00_le : M 0 0 ≤ w u 0 * w v 0 * C * M_hat 0 0 := by
    dsimp only [M, M_hat]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    by_cases hc : x u = 0 ∧ x v = 0
    · simp only [hc.1, hc.2, and_self, ↓reduceIte, hlaw']
      have hxle : ∀ r, x r ≤ 3 := fun r =>
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 r))
      rw [hprod_split (fun r => w r (x r)), hprod_split (fun r => (lam r) ^ (x r)), hc.1, hc.2]
      rw [pow_zero, pow_zero, one_mul, one_mul]
      have hrest_le : (∏ r ∈ rest, w r (x r)) ≤
          C * (∏ r ∈ rest, (lam r) ^ (x r)) * ∏ r ∈ rest, (if 1 ≤ x r then (1 : ℝ) else α r) := by
        dsimp only [C]; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        have hgen : ∀ (T : Finset (Fin n)) (f g : Fin n → ℝ),
            (∀ r ∈ T, 0 ≤ f r) → (∀ r ∈ T, f r ≤ g r) → ∏ r ∈ T, f r ≤ ∏ r ∈ T, g r := by
          intro T f g hf hfg
          induction T using Finset.induction with
          | empty => simp
          | insert a T' ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hfg a (Finset.mem_insert_self a T'))
              (ih (fun r hr => hf r (Finset.mem_insert_of_mem hr)) (fun r hr => hfg r (Finset.mem_insert_of_mem hr)))
              (Finset.prod_nonneg fun r hr => hf r (Finset.mem_insert_of_mem hr))
              (le_trans (hf a (Finset.mem_insert_self a T')) (hfg a (Finset.mem_insert_self a T')))
        exact hgen rest _ _ (fun r _ => (hw r).1 (x r)) (fun r hr => hw_le_3 r hr (x r) (hxle r))
      have hTnn : 0 ≤ tensorCountLaw T x :=
        Finset.sum_nonneg fun a _ => by split_ifs; exact le_of_lt (hpos a); exact le_rfl
      have hwu : 0 ≤ w u 0 * w v 0 := mul_nonneg ((hw u).1 0) ((hw v).1 0)
      have hmul := mul_le_mul_of_nonneg_left hrest_le (mul_nonneg hTnn hwu)
      linarith
    · simp [hc]
  have hM11_eq := hM_eq 1 1 (by omega)
  have hM01_eq := hM_eq 0 1 (by omega)
  have hM10_eq := hM_eq 1 0 (by omega)
  have hM11_nn : 0 ≤ M 1 1 := Finset.sum_nonneg fun x _ => by
    split_ifs
    · exact mul_nonneg (Finset.sum_nonneg fun a _ => by split_ifs; exact le_of_lt (hpos a); exact le_rfl)
        (Finset.prod_nonneg fun r _ => (hw r).1 _)
    · exact le_rfl
  have hfac_pos : 0 < (w u 0 * w v 0 * C) * (w u 1 * w v 1 * C) := by
    have hu0 := hwpos u 0 (by omega); have hv0 := hwpos v 0 (by omega)
    have hu1 := hwpos u 1 (by omega); have hv1 := hwpos v 1 (by omega)
    positivity
  have hstep1 : M 0 0 * M 1 1 ≤ (w u 0 * w v 0 * C * M_hat 0 0) * (w u 1 * w v 1 * C * M_hat 1 1) := by
    rw [← hM11_eq]; exact mul_le_mul_of_nonneg_right hM00_le hM11_nn
  have hstep2 : (w u 0 * w v 0 * C * M_hat 0 0) * (w u 1 * w v 1 * C * M_hat 1 1) ≤
      (w u 0 * w v 1 * C * M_hat 0 1) * (w u 1 * w v 0 * C * M_hat 1 0) := by
    have hmul := mul_le_mul_of_nonneg_left h01 (le_of_lt hfac_pos)
    dsimp only [M_hat] at *
    linarith
  rw [hM01_eq, hM10_eq]
  exact le_trans hstep1 hstep2

/-- Every `IsPF2Seq` sequence is `Ordered`. -/
private lemma ordered_of_isPF2Seq {w : ℕ → ℝ} (hw : IsPF2Seq w) : Ordered w :=
  fun i j hij => hw.2 i j 1 hij

private lemma cont_fsum' {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      have h1 : Continuous (fun x => f a x) := hf a (Finset.mem_insert_self a s)
      have h2 : Continuous (fun x => ∑ i ∈ s, f i x) :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
        funext fun x => Finset.sum_insert ha
      rw [heq]; exact h1.add h2

private lemma cont_fprod' {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      have h1 : Continuous (fun x => f a x) := hf a (Finset.mem_insert_self a s)
      have h2 : Continuous (fun x => ∏ i ∈ s, f i x) :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have heq : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x :=
        funext fun x => Finset.prod_insert ha
      rw [heq]; exact h1.mul h2

/-- **MAIN THEOREM 1 (`tensor_deg3_all_n_pf2_rr2`)**:
For EVERY `n : ℕ`, EVERY nonnegative `RealStable` `T : SymTensor 3 n`, EVERY `u ≠ v : Fin n`,
and EVERY product of arbitrary `IsPF2Seq` weights `w : Fin n → ℕ → ℝ`, the `(u, v)` marginal table
satisfies full all-minor `RR2`! -/
theorem tensor_deg3_all_n_pf2_rr2 {n : ℕ}
    (T : SymTensor 3 n) (hRS : RealStable T) (hnn : ∀ a, 0 ≤ T.coeff a)
    (u v : Fin n) (huv : u ≠ v) (w : Fin n → ℕ → ℝ) (hw : ∀ r, IsPF2Seq (w r)) :
    RR2 (fun i j => ∑ x ∈ validCounts 3 n,
      if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0) := by
  -- If some `r` has `w r k = 0` for all `k ≤ 3`, then every entry is `0`!
  by_cases hzero : ∃ r : Fin n, ∀ k ≤ 3, w r k = 0
  · obtain ⟨r₀, hr₀⟩ := hzero
    have hall0 : ∀ i j, (∑ x ∈ validCounts 3 n,
        if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0) = 0 := fun i j => by
      refine Finset.sum_eq_zero fun x hx => ?_
      split_ifs
      · have hle : x r₀ ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 r₀))
        rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (hr₀ (x r₀) hle), mul_zero]
      · rfl
    intro i₁ i₂ j₁ j₂ _ _; simp [hall0]
  · push Not at hzero
    have hex_pos : ∀ r : Fin n, ∃ k₀ ≤ 3, 0 < w r k₀ := fun r => by
      obtain ⟨k₀, hk₀, hne⟩ := hzero r
      exact ⟨k₀, hk₀, lt_of_le_of_ne ((hw r).1 k₀) (Ne.symm hne)⟩
    let Me (ε : ℝ) (i j : ℕ) : ℝ :=
      ∑ x ∈ validCounts 3 n,
        if x u = i ∧ x v = j then
          tensorCountLaw (perturbTensor ε T) x * ∏ r : Fin n, smoothPF2 3 ε (w r) (x r)
        else 0
    have hcont_Me : ∀ i j, Continuous (fun ε : ℝ => Me ε i j) := fun i j => by
      dsimp only [Me]
      refine cont_fsum' (validCounts 3 n) _ fun x _ => ?_
      by_cases hc : x u = i ∧ x v = j
      · simp only [hc, and_self, ↓reduceIte]
        refine Continuous.mul ?_ (cont_fprod' Finset.univ _ fun r _ => continuous_smoothPF2 3 (w r) (x r))
        refine cont_fsum' Finset.univ _ fun a _ => ?_
        by_cases ha : occupancy a = x
        · simp only [ha, ↓reduceIte]
          dsimp only [perturbTensor]
          refine cont_fsum' (Finset.univ : Finset (Fin 3 → Fin n)) _ fun c _ => continuous_const.mul ?_
          exact cont_fprod' (Finset.univ : Finset (Fin 3))
            (fun t ε => (if c t = a t then (1 : ℝ) else 0) + ε) fun t _ => continuous_const.add continuous_id
        · simp [ha]; exact continuous_const
      · simp [hc]; exact continuous_const
    have hMe0 : ∀ i j, Me 0 i j = ∑ x ∈ validCounts 3 n,
        if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0 := fun i j => by
      dsimp only [Me]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hc : x u = i ∧ x v = j
      · simp only [hc, and_self, ↓reduceIte, smoothPF2_zero]
        congr 1; unfold tensorCountLaw
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : occupancy a = x
        · simp only [ha, ↓reduceIte]
          dsimp only [perturbTensor]
          rw [Finset.sum_eq_single a]
          · simp
          · intro c _ hca
            have hex : ∃ t : Fin 3, c t ≠ a t := by
              by_contra hall; push Not at hall; exact hca (funext hall)
            rcases hex with ⟨t, ht⟩
            rw [Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht]), mul_zero]
          · intro hm; exact absurd (Finset.mem_univ a) hm
        · simp [ha]
      · simp [hc]
    intro i₁ i₂ j₁ j₂ hi₁₂ hj₁₂
    have htend : ∀ i j, Tendsto (fun m : ℕ => Me ((1 : ℝ) / ((m : ℝ) + 1)) i j)
        atTop (𝓝 (∑ x ∈ validCounts 3 n,
          if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0)) := fun i j => by
      rw [← hMe0 i j]
      exact ((hcont_Me i j).tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    refine le_of_tendsto_of_tendsto
      ((htend i₁ j₁).mul (htend i₂ j₂))
      ((htend i₁ j₂).mul (htend i₂ j₁))
      (Filter.Eventually.of_forall fun m => ?_)
    set ε : ℝ := (1 : ℝ) / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hRS_e : RealStable (perturbTensor ε T) := perturbTensor_realStable hε hRS
    have hpos_e : ∀ a, 0 < (perturbTensor ε T).coeff a := perturbTensor_pos hε hRS hnn
    have hw_e : ∀ r, IsPF2Seq (smoothPF2 3 ε (w r)) := fun r => isPF2Seq_smoothPF2 3 (le_of_lt hε) (hw r)
    have hwpos_e : ∀ r k, k ≤ 3 → 0 < smoothPF2 3 ε (w r) k := fun r k hk => by
      obtain ⟨k₀, hk₀, hpk₀⟩ := hex_pos r
      exact smoothPF2_pos 3 hε (hw r).1 hk₀ hpk₀ hk
    have h01 := tensor_deg3_all_n_pf2_minor01_pos (perturbTensor ε T) hRS_e hpos_e u v huv
      (fun r => smoothPF2 3 ε (w r)) hw_e hwpos_e
    exact realStable_deg3_rr2_of_minor01 (perturbTensor ε T) hpos_e hRS_e
      (fun r => smoothPF2 3 ε (w r)) (fun r k => (hw_e r).1 k) (fun r => ordered_of_isPF2Seq (hw_e r))
      u v huv h01 i₁ i₂ j₁ j₂ hi₁₂ hj₁₂

/-- **MAIN THEOREM 2 (`pf2TiltRR2_deg3_all_n`)**:
Closes the entire `PF2TiltRR2` ladder at degree `d = 3` for ALL `n : ℕ` (`k = n - 2`)! -/
theorem pf2TiltRR2_deg3_all_n (n : ℕ) : PF2TiltRR2 3 n (n - 2) :=
  fun T hRS hnn u v huv w hw _ => tensor_deg3_all_n_pf2_rr2 T hRS hnn u v huv w hw

/-- **MAIN THEOREM 3 (`tensor_deg3_all_n_pf2RR2` & `srBlockLaw_deg3_all_n_pf2RR2`)**:
Every degree-3 nonnegative `RealStable` tensor (and every degree-3 homogeneous Strongly Rayleigh
block-count law) satisfies `PF2RR2 3 n` unconditionally for ALL `n : ℕ`! -/
theorem tensor_deg3_all_n_pf2RR2 {n : ℕ} (T : SymTensor 3 n) (hRS : RealStable T)
    (hnn : ∀ a, 0 ≤ T.coeff a) :
    PF2RR2 3 n (tensorCountLaw T) :=
  tensor_pf2RR2_of_ladder (pf2TiltRR2_deg3_all_n n) T hRS hnn

theorem srBlockLaw_deg3_all_n_pf2RR2 {N n : ℕ} {μ : Finset (Fin N) → ℝ}
    (hSR : IsHomogeneousSR 3 μ) (block : Fin N → Fin n) :
    PF2RR2 3 n (srBlockLaw 3 μ ∅ (fun _ => 1) block) := by
  obtain ⟨T, hRS, hnn, hT_eq⟩ := srBlockLaw_tensor_encoding μ hSR block
  have hT := tensor_deg3_all_n_pf2RR2 T hRS hnn
  have hsc := hT.smul (c := (1 : ℝ) / ((Nat.factorial 3 : ℕ) : ℝ)) (by positivity)
  have heq : (fun x => ((1 : ℝ) / ((Nat.factorial 3 : ℕ) : ℝ)) * tensorCountLaw T x) =
      srBlockLaw 3 μ ∅ (fun _ => 1) block := by
    funext x; rw [hT_eq x]; field_simp
  rwa [← heq]

/-- **MAIN THEOREM 4 (`stronglyRayleigh_deg3_all_n_simultaneous_pf2_cna`)**:
Unconditional all-`n`-block simultaneous general-`PF₂` full Negative Association for EVERY
degree-3 homogeneous Strongly Rayleigh measure (determinantal or non-determinantal, including
3-particle Symmetric Exclusion Processes)! -/
theorem stronglyRayleigh_deg3_all_n_simultaneous_pf2_cna {N n : ℕ} {μ : Finset (Fin N) → ℝ}
    (hSR : IsHomogeneousSR 3 μ) (block : Fin N → Fin n)
    (w : Fin n → ℕ → ℝ) (hw : ∀ r, IsPF2Seq (w r))
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ)
    (hf : localTest I f) (hg : localTest J g) :
    negCovCounts 3 (fun x => srBlockLaw 3 μ ∅ (fun _ => 1) block x * ∏ r : Fin n, w r (x r)) f g :=
  srBlockLaw_pf2_cna_of_pf2TiltRR2 (pf2TiltRR2_deg3_all_n n) μ hSR block w hw I J hIJ f g hf hg

end

end IntervalUrns.StronglyRayleighDeg3AllNPF2
