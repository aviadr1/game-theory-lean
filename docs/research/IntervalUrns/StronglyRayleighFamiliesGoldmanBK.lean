import research.IntervalUrns.StronglyRayleighSynthesis
import research.IntervalUrns.StronglyRayleighGoldmanBKAllK

/-!
# Unconditional `k`-Cutoffs & Concrete Strongly Rayleigh Families for Goldman's Conjecture and BK

This module closes the gap between the abstract `IsStronglyRayleigh` theorems in
`StronglyRayleighGoldmanAllK.lean` / `StronglyRayleighGoldmanBKAllK.lean` and the concrete
probabilistic families from the literature:

1. **Unconditional `k`-Cutoff Negative Correlation (`stronglyRayleigh_k_lower_cutoffs_neg_corr`,
   `stronglyRayleigh_k_upper_cutoffs_neg_corr`)**:
   Removes the `MissesAtMostOne` / `FillsAtMostOne` and positivity hypotheses of the older
   `RayleighKCutoffs.lean` theorems for any pairwise-disjoint family `{R i}_{i ∈ S}` avoiding
   `{e, f}`.
2. **Uniform Spanning Trees (UST) of Finite Graphs (`reducedIncidence`, `IsSpanningTree`, `ustMeasure`)**:
   Formalizes the reduced vertex–edge incidence matrix of an arbitrary finite graph on `v + 1`
   vertices with `m` edges, proves **total unimodularity** (`isIncidenceCol_det_mem`: every
   square incidence submatrix has determinant in `{-1, 0, 1}`), proves **both directions of the
   spanning-tree characterization** (`ustMeasure_eq_one_iff_isSpanningTree`,
   `ustMeasure_eq_ite_isSpanningTree`: `ustMeasure edges ω = if IsSpanningTree edges (supportOfBool ω) then 1 else 0`,
   giving weight `1` to every spanning tree and `0` to every non-tree), proves `ust_isStronglyRayleigh`
   from the pure graph-theoretic hypothesis `∃ T₀, IsSpanningTree edges T₀`, and instantiates
   unconditional `k`-cutoffs, unbounded Goldman's Conjecture, and the unbounded disjoint-set BK
   inequality (`ust_k_lower_cutoffs_neg_corr`, `ust_goldman_conjecture_all_k`,
   `ust_bk_disjoint_sets_all_k`).
3. **Representable (Linear) and Regular Matroids (`IsLinearMatroidBasis`, `IsTotallyUnimodular`,
   `linearMatroidMeasure`)**:
   Formalizes real-representable matroid basis measures (`linearMatroidMeasure_pos_iff_basis`),
   proves that every totally unimodular (regular) matroid yields the **uniform `{0, 1}` basis
   measure** (`regularMatroid_uniform_on_bases`), and instantiates unconditional `k`-cutoffs,
   unbounded Goldman's Conjecture, and the unbounded BK inequality.
4. **Finite-Time Symmetric Exclusion Processes (`sepChain`) & Gram DPPs (`detGramMeasure`)**:
   Instantiates unconditional `k`-cutoffs (no `MissesAtMostOne`), unbounded Goldman's Conjecture,
   and the unbounded disjoint-set BK inequality for every finite-time SEP and every real Gram DPP.
-/

open scoped Matrix BigOperators
open IntervalUrns.MobiusRayleighContraction
open IntervalUrns.RealStablePolyaSchur
open IntervalUrns.StronglyRayleighGlobalCNA
open IntervalUrns.StronglyRayleighApplications
open IntervalUrns.StronglyRayleighApplicationsPF2
open IntervalUrns.StronglyRayleighSynthesis
open IntervalUrns.StronglyRayleighGoldmanAllK
open IntervalUrns.StronglyRayleighGoldmanBK
open IntervalUrns.StronglyRayleighGoldmanBKAllK

namespace IntervalUrns.StronglyRayleighFamiliesGoldmanBK

/-! ## Part 1: Unconditional `k`-Cutoff Negative Correlation (No `MissesAtMostOne` Assumption) -/

/-- **Unconditional Simultaneous `k` Lower Cutoffs for ALL Strongly Rayleigh Measures**:
Removes the `MissesAtMostOne` and positivity hypotheses of `RayleighKCutoffs.lean`:
for EVERY `n : ℕ`, EVERY Strongly Rayleigh measure `μ` on `{0, 1}^n`, EVERY distinct `e ≠ f`,
and EVERY finite family `R : ι → Finset (Fin n)` indexed by `S : Finset ι` that is pairwise
disjoint on `S` and avoids `{e, f}`, conditioning on `∀ i ∈ S, |ω ∩ R i| ≥ 1` preserves exact
pairwise negative correlation `Z false false * Z true true ≤ Z true false * Z false true`. -/
theorem stronglyRayleigh_k_lower_cutoffs_neg_corr {n : ℕ} {ι : Type*} [DecidableEq ι]
    (S : Finset ι) {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    (R : ι → Finset (Fin n)) (e f : Fin n) (hef : e ≠ f)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (R i) (R j))
    (heR : ∀ i ∈ S, e ∉ R i) (hfR : ∀ i ∈ S, f ∉ R i) :
    let Z (be bf : Bool) : ℝ := ∑ ω : Fin n → Bool,
      if ω e = be ∧ ω f = bf ∧ (∀ i ∈ S, ∃ r ∈ R i, ω r = true) then μ ω else 0
    Z false false * Z true true ≤ Z true false * Z false true := by
  classical
  let L := S.toList
  have hLnodup : L.Nodup := Finset.nodup_toList S
  let k := L.length
  let R' : Fin k → Finset (Fin n) := fun i => R L[i.val]
  have hmem_L : ∀ i : Fin k, L[i.val] ∈ S := fun i => Finset.mem_toList.mp (List.getElem_mem i.isLt)
  have hdisj' : ∀ i j : Fin k, i ≠ j → Disjoint (R' i) (R' j) := fun i j hij =>
    hdisj L[i.val] (hmem_L i) L[j.val] (hmem_L j) fun heq => by
      have := (List.Nodup.getElem_inj_iff hLnodup).mp heq
      exact hij (Fin.ext this)
  have hefR' : ∀ i : Fin k, e ∉ R' i ∧ f ∉ R' i := fun i => ⟨heR _ (hmem_L i), hfR _ (hmem_L i)⟩
  have hmain := stronglyRayleigh_goldman_conjecture_all_k hSR hef hdisj' hefR'
  have hentry : ∀ (be bf : Bool),
      allKEntry μ e f R' (fun _ => 0) be bf =
      ∑ ω : Fin n → Bool,
        if ω e = be ∧ ω f = bf ∧ (∀ i ∈ S, ∃ r ∈ R i, ω r = true) then μ ω else 0 := by
    intro be bf
    dsimp only [allKEntry]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hiff : (∀ i : Fin k, ∃ r ∈ R' i, ω r = true) ↔ (∀ i ∈ S, ∃ r ∈ R i, ω r = true) := by
      constructor
      · intro h i hiS
        rcases List.mem_iff_getElem.mp (Finset.mem_toList.mpr hiS) with ⟨idx, hidx, rfl⟩
        exact h ⟨idx, hidx⟩
      · intro h i
        exact h L[i.val] (hmem_L i)
    have hprod : (∏ i : Fin k, (if ∃ r ∈ R' i, ω r = true then (1 : ℝ) else 0)) =
        if ∀ i ∈ S, ∃ r ∈ R i, ω r = true then 1 else 0 := by
      by_cases h : ∀ i : Fin k, ∃ r ∈ R' i, ω r = true
      · simp only [eq_true (hiff.mp h), ↓reduceIte]
        exact Finset.prod_eq_one fun i _ => by simp [h i]
      · simp only [eq_false (fun h' => h (hiff.mpr h')), ↓reduceIte]
        push Not at h
        obtain ⟨i₀, hi₀⟩ := h
        have hnot : ¬∃ r ∈ R' i₀, ω r = true := by push Not; exact hi₀
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp only [eq_false hnot, ↓reduceIte])
    rw [hprod]
    by_cases he' : ω e = be <;> by_cases hf' : ω f = bf <;>
      by_cases h2 : ∀ i ∈ S, ∃ r ∈ R i, ω r = true <;> simp [he', hf', h2]
  dsimp only
  rw [← hentry false false, ← hentry true true, ← hentry true false, ← hentry false true]
  exact hmain

/-- **Unconditional Simultaneous `k` Upper Cutoffs for ALL Strongly Rayleigh Measures**:
Dual of `stronglyRayleigh_k_lower_cutoffs_neg_corr` via particle–hole duality (`isStronglyRayleigh_dual`),
removing the `FillsAtMostOne` hypothesis of `RayleighKCutoffs.lean`. -/
theorem stronglyRayleigh_k_upper_cutoffs_neg_corr {n : ℕ} {ι : Type*} [DecidableEq ι]
    (S : Finset ι) {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    (R : ι → Finset (Fin n)) (e f : Fin n) (hef : e ≠ f)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (R i) (R j))
    (heR : ∀ i ∈ S, e ∉ R i) (hfR : ∀ i ∈ S, f ∉ R i) :
    let Z (be bf : Bool) : ℝ := ∑ ω : Fin n → Bool,
      if ω e = be ∧ ω f = bf ∧ (∀ i ∈ S, ∃ r ∈ R i, ω r = false) then μ ω else 0
    Z false false * Z true true ≤ Z true false * Z false true := by
  classical
  let μbar : (Fin n → Bool) → ℝ := fun ω => μ (fun j => !(ω j))
  have hlow := stronglyRayleigh_k_lower_cutoffs_neg_corr S (isStronglyRayleigh_dual hSR)
    R e f hef hdisj heR hfR
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun ω j => !(ω j), invFun := fun ω j => !(ω j),
      left_inv := fun ω => funext fun j => Bool.not_not (ω j),
      right_inv := fun ω => funext fun j => Bool.not_not (ω j) }
  have hbij : ∀ (be bf : Bool),
      (∑ ω : Fin n → Bool, if ω e = be ∧ ω f = bf ∧ (∀ i ∈ S, ∃ r ∈ R i, ω r = true) then μbar ω else 0) =
      (∑ ω : Fin n → Bool, if ω e = !be ∧ ω f = !bf ∧ (∀ i ∈ S, ∃ r ∈ R i, ω r = false) then μ ω else 0) := by
    intro be bf
    refine Finset.sum_equiv flip (by simp) fun ω _ => ?_
    dsimp only [flip, Equiv.coe_fn_mk, μbar]
    have hiff : (ω e = be ∧ ω f = bf ∧ (∀ i ∈ S, ∃ r ∈ R i, ω r = true)) ↔
        ((!ω e) = !be ∧ (!ω f) = !bf ∧ (∀ i ∈ S, ∃ r ∈ R i, (!ω r) = false)) := by
      constructor
      · rintro ⟨he', hf', hS⟩
        exact ⟨by simp [he'], by simp [hf'], fun i hi => by
          obtain ⟨r, hr, hωr⟩ := hS i hi; exact ⟨r, hr, by simp [hωr]⟩⟩
      · rintro ⟨he', hf', hS⟩
        refine ⟨by cases h : ω e <;> cases be <;> simp_all,
                by cases h : ω f <;> cases bf <;> simp_all, fun i hi => ?_⟩
        obtain ⟨r, hr, hωr⟩ := hS i hi
        exact ⟨r, hr, by cases h : ω r <;> simp_all⟩
    simp only [hiff]
  dsimp only at hlow ⊢
  rw [hbij false false, hbij true true, hbij true false, hbij false true] at hlow
  simp only [Bool.not_false, Bool.not_true] at hlow
  linarith

/-! ## Part 2: Total Unimodularity & Uniform Spanning Trees (UST) of Finite Graphs -/

/-- A column vector `col : Fin k → ℝ` is an **incidence column** if it is either:
- identically zero,
- has a single nonzero entry equal to `1` or `-1`, or
- has exactly one `1`, one `-1`, and all other entries `0`. -/
def IsIncidenceCol {k : ℕ} (col : Fin k → ℝ) : Prop :=
  (∀ i, col i = 0) ∨
  (∃ i, (col i = 1 ∨ col i = -1) ∧ ∀ j, j ≠ i → col j = 0) ∨
  (∃ i j, i ≠ j ∧ col i = 1 ∧ col j = -1 ∧ ∀ l, l ≠ i → l ≠ j → col l = 0)

/-- Deleting any row `r : Fin (k + 1)` from an incidence column leaves an incidence column. -/
lemma isIncidenceCol_succAbove {k : ℕ} {col : Fin (k + 1) → ℝ} (h : IsIncidenceCol col)
    (r : Fin (k + 1)) : IsIncidenceCol (fun i : Fin k => col (r.succAbove i)) := by
  rcases h with h0 | ⟨i₀, hi₀, hrest⟩ | ⟨i₀, j₀, hij, hi₀, hj₀, hrest⟩
  · exact Or.inl fun i => h0 _
  · by_cases hri : i₀ = r
    · exact Or.inl fun i => hrest _ (by rw [hri]; exact Fin.succAbove_ne r i)
    · obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hri
      refine Or.inr (Or.inl ⟨i', ?_, fun j hj => hrest _ (fun heq => hj (Fin.succAbove_right_injective (heq.trans hi'.symm)))⟩)
      dsimp only; rw [hi']; exact hi₀
  · by_cases hri : i₀ = r
    · have hrj : j₀ ≠ r := fun h => hij (hri.trans h.symm)
      obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hrj
      refine Or.inr (Or.inl ⟨j', Or.inr (by dsimp only; rw [hj']; exact hj₀), fun l hl => ?_⟩)
      exact hrest _ (by rw [hri]; exact Fin.succAbove_ne r l)
        (fun heq => hl (Fin.succAbove_right_injective (heq.trans hj'.symm)))
    · by_cases hrj : j₀ = r
      · obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hri
        refine Or.inr (Or.inl ⟨i', Or.inl (by dsimp only; rw [hi']; exact hi₀), fun l hl => ?_⟩)
        exact hrest _ (fun heq => hl (Fin.succAbove_right_injective (heq.trans hi'.symm)))
          (by rw [hrj]; exact Fin.succAbove_ne r l)
      · obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hri
        obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hrj
        have hij' : i' ≠ j' := fun h => hij (by rw [← hi', ← hj', h])
        refine Or.inr (Or.inr ⟨i', j', hij', by dsimp only; rw [hi']; exact hi₀, by dsimp only; rw [hj']; exact hj₀, fun l hli hlj => ?_⟩)
        exact hrest _ (fun heq => hli (Fin.succAbove_right_injective (heq.trans hi'.symm)))
          (fun heq => hlj (Fin.succAbove_right_injective (heq.trans hj'.symm)))

/-- **Total Unimodularity of Incidence Matrices**:
Every square matrix whose columns are incidence columns has determinant in `{-1, 0, 1}`. -/
theorem isIncidenceCol_det_mem : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ),
    (∀ c : Fin k, IsIncidenceCol (fun r => M r c)) →
    M.det = -1 ∨ M.det = 0 ∨ M.det = 1 := by
  intro k
  induction k with
  | zero => intro M _; right; right; exact Matrix.det_fin_zero
  | succ k ih =>
    intro M hM
    -- Case 1: some column is identically zero → det = 0.
    by_cases hzero : ∃ c : Fin (k + 1), ∀ r, M r c = 0
    · obtain ⟨c, hc⟩ := hzero
      right; left
      exact Matrix.det_eq_zero_of_column_eq_zero c hc
    -- Case 2: some column has a single nonzero entry ±1 → Laplace-expand along that column!
    by_cases hsingle : ∃ c : Fin (k + 1), ∃ r₀ : Fin (k + 1),
        (M r₀ c = 1 ∨ M r₀ c = -1) ∧ ∀ r, r ≠ r₀ → M r c = 0
    · obtain ⟨c, r₀, hr₀, hrest⟩ := hsingle
      rw [Matrix.det_succ_column M c]
      rw [Finset.sum_eq_single r₀]
      · have hsub := ih (M.submatrix r₀.succAbove c.succAbove) fun j =>
          isIncidenceCol_succAbove (hM (c.succAbove j)) r₀
        have hsign : ((-1 : ℝ) ^ ((r₀ : ℕ) + (c : ℕ))) = 1 ∨ ((-1 : ℝ) ^ ((r₀ : ℕ) + (c : ℕ))) = -1 :=
          neg_one_pow_eq_or ℝ ((r₀ : ℕ) + (c : ℕ))
        rcases hsign with hs | hs <;> rcases hr₀ with h1 | h1 <;> rcases hsub with hd | hd | hd <;>
          simp [hs, h1, hd]
      · intro r _ hrr₀; simp [hrest r hrr₀]
      · intro h; exact absurd (Finset.mem_univ r₀) h
    -- Case 3: every column has both +1 and -1 → sum of all rows is 0 → Mᵀ * 1 = 0 → det = 0!
    · right; left
      have hcol_sum : ∀ c : Fin (k + 1), ∑ r : Fin (k + 1), M r c = 0 := by
        intro c
        rcases hM c with h0 | h1 | ⟨i₀, j₀, hij, hi₀, hj₀, hrest⟩
        · exact absurd ⟨c, h0⟩ hzero
        · exact absurd ⟨c, h1⟩ hsingle
        · dsimp only at hi₀ hj₀ hrest
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩)]
          have hrem : ∑ r ∈ (Finset.univ.erase i₀).erase j₀, M r c = 0 :=
            Finset.sum_eq_zero fun r hr =>
              hrest r (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)) (Finset.ne_of_mem_erase hr)
          rw [hi₀, hj₀, hrem]; ring
      have hMT_mul : Mᵀ.mulVec (fun _ => (1 : ℝ)) = 0 := by
        ext c; simp [Matrix.mulVec, dotProduct, hcol_sum c]
      have h1_ne : (fun _ : Fin (k + 1) => (1 : ℝ)) ≠ 0 := by
        intro h; have := congr_fun h 0; norm_num at this
      have hdetT : Mᵀ.det = 0 :=
        Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun _ => 1, h1_ne, hMT_mul⟩
      rwa [Matrix.det_transpose] at hdetT

/-- **Reduced Vertex–Edge Incidence Matrix** of a finite graph on `v + 1` vertices (`Fin (v + 1)`)
with `m` edges `edges : Fin m → Fin (v + 1) × Fin (v + 1)`, dropping vertex `v` as the root:
`(reducedIncidence edges) r e = 1` if edge `e` starts at `r`, `-1` if `e` ends at `r`,
and `0` otherwise (including self-loops). -/
def reducedIncidence {v m : ℕ} (edges : Fin m → Fin (v + 1) × Fin (v + 1)) :
    Matrix (Fin v) (Fin m) ℝ :=
  fun r e => (if (edges e).1.val = r.val then (1 : ℝ) else 0) -
             (if (edges e).2.val = r.val then (1 : ℝ) else 0)

lemma reducedIncidence_isIncidenceCol {v m : ℕ} (edges : Fin m → Fin (v + 1) × Fin (v + 1))
    (e : Fin m) : IsIncidenceCol (fun r : Fin v => reducedIncidence edges r e) := by
  set a := (edges e).1
  set b := (edges e).2
  by_cases hab : a = b
  · left; intro r; simp [reducedIncidence, a, b, hab]
  · by_cases ha : a.val < v
    · by_cases hb : b.val < v
      · right; right
        refine ⟨⟨a.val, ha⟩, ⟨b.val, hb⟩, fun h => hab (Fin.ext (Fin.mk.inj h)), ?_, ?_, ?_⟩
        · have hne : b.val ≠ a.val := fun h => hab (Fin.ext h.symm)
          simp [reducedIncidence, a, b, hne]
        · have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
          simp [reducedIncidence, a, b, hne]
        · intro l hla hlb
          have h1 : a.val ≠ l.val := fun h => hla (Fin.ext h.symm)
          have h2 : b.val ≠ l.val := fun h => hlb (Fin.ext h.symm)
          simp [reducedIncidence, a, b, h1, h2]
      · right; left
        refine ⟨⟨a.val, ha⟩, Or.inl ?_, fun j hj => ?_⟩
        · have hne : b.val ≠ a.val := by omega
          simp [reducedIncidence, a, b, hne]
        · have h1 : a.val ≠ j.val := fun h => hj (Fin.ext h.symm)
          have h2 : b.val ≠ j.val := by omega
          simp [reducedIncidence, a, b, h1, h2]
    · by_cases hb : b.val < v
      · right; left
        refine ⟨⟨b.val, hb⟩, Or.inr ?_, fun j hj => ?_⟩
        · have hne : a.val ≠ b.val := by omega
          simp [reducedIncidence, a, b, hne]
        · have h1 : a.val ≠ j.val := by omega
          have h2 : b.val ≠ j.val := fun h => hj (Fin.ext h.symm)
          simp [reducedIncidence, a, b, h1, h2]
      · left; intro r
        have h1 : a.val ≠ r.val := by omega
        have h2 : b.val ≠ r.val := by omega
        simp [reducedIncidence, a, b, h1, h2]

/-- **Uniform Spanning Tree (UST) Measure** on the edge set `Fin m` of a graph with `v + 1`
vertices (`edges : Fin m → Fin (v + 1) × Fin (v + 1)`):
`ustMeasure edges := toBoolMeasure v (detGramMeasure (reducedIncidence edges))`.
By total unimodularity (`ustMeasure_eq_zero_or_one`), every spanning tree has weight **exactly 1**
and every non-tree edge subset has weight **exactly 0**. -/
noncomputable def ustMeasure {v m : ℕ} (edges : Fin m → Fin (v + 1) × Fin (v + 1)) : (Fin m → Bool) → ℝ :=
  toBoolMeasure v (detGramMeasure (reducedIncidence edges))

/-- Every edge subset `ω` has weight **exactly `0` or `1`** under `ustMeasure edges`
(total unimodularity of the reduced vertex–edge incidence matrix). -/
theorem ustMeasure_eq_zero_or_one {v m : ℕ} (edges : Fin m → Fin (v + 1) × Fin (v + 1))
    (ω : Fin m → Bool) : ustMeasure edges ω = 0 ∨ ustMeasure edges ω = 1 := by
  dsimp only [ustMeasure, toBoolMeasure, detGramMeasure]
  split_ifs with hcard
  · have hdet := isIncidenceCol_det_mem
      ((reducedIncidence edges).submatrix id (fun r => (supportOfBool ω).orderEmbOfFin hcard r))
      (fun c => reducedIncidence_isIncidenceCol edges _)
    rcases hdet with h | h | h <;> simp [h]
  · left; rfl

/-- Any edge subset `T` disconnected from the root vertex `v` by a nonempty vertex cut `C ⊆ Fin v`
(no edge in `T` has one endpoint in `C` and the other outside `C`) has `ustMeasure = 0`. -/
theorem ustMeasure_eq_zero_of_cut {v m : ℕ} (edges : Fin m → Fin (v + 1) × Fin (v + 1))
    (T : Finset (Fin m)) (C : Finset (Fin v)) (hC : C.Nonempty)
    (hcut : ∀ e ∈ T,
      (∃ r ∈ C, (edges e).1.val = r.val) ↔ (∃ r ∈ C, (edges e).2.val = r.val)) :
    ustMeasure edges (boolOfFinset T) = 0 := by
  dsimp only [ustMeasure, toBoolMeasure, detGramMeasure]
  rw [supportOfBool_boolOfFinset]
  split_ifs with hcard
  · set M := (reducedIncidence edges).submatrix id (fun r => T.orderEmbOfFin hcard r)
    let w : Fin v → ℝ := fun r => if r ∈ C then 1 else 0
    have hw_ne : w ≠ 0 := by
      obtain ⟨r₀, hr₀⟩ := hC
      intro h; have := congr_fun h r₀; simp [w, hr₀] at this
    have hMT : Mᵀ.mulVec w = 0 := by
      ext j
      set e : Fin m := T.orderEmbOfFin hcard j
      have heT : e ∈ T := T.orderEmbOfFin_mem hcard j
      have hsum : (Mᵀ.mulVec w) j = ∑ r ∈ C, reducedIncidence edges r e := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.submatrix_apply,
          id_eq, w, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
        congr 1; ext r; simp
      rw [hsum]
      dsimp only [reducedIncidence]
      rw [Finset.sum_sub_distrib]
      have h1 : (∑ r ∈ C, if (edges e).1.val = r.val then (1 : ℝ) else 0) =
          if ∃ r ∈ C, (edges e).1.val = r.val then 1 else 0 := by
        by_cases hex : ∃ r ∈ C, (edges e).1.val = r.val
        · simp only [eq_true hex, ↓reduceIte]
          obtain ⟨r₀, hr₀C, hr₀⟩ := hex
          rw [Finset.sum_eq_single r₀]
          · simp [hr₀]
          · intro r _ hrr₀; have hne : (edges e).1.val ≠ r.val := fun h => hrr₀ (Fin.ext (h.symm.trans hr₀))
            simp [hne]
          · intro h; exact absurd hr₀C h
        · simp only [eq_false hex, ↓reduceIte]
          refine Finset.sum_eq_zero fun r hr => ?_
          have hne : (edges e).1.val ≠ r.val := fun h => hex ⟨r, hr, h⟩
          simp [hne]
      have h2 : (∑ r ∈ C, if (edges e).2.val = r.val then (1 : ℝ) else 0) =
          if ∃ r ∈ C, (edges e).2.val = r.val then 1 else 0 := by
        by_cases hex : ∃ r ∈ C, (edges e).2.val = r.val
        · simp only [eq_true hex, ↓reduceIte]
          obtain ⟨r₀, hr₀C, hr₀⟩ := hex
          rw [Finset.sum_eq_single r₀]
          · simp [hr₀]
          · intro r _ hrr₀; have hne : (edges e).2.val ≠ r.val := fun h => hrr₀ (Fin.ext (h.symm.trans hr₀))
            simp [hne]
          · intro h; exact absurd hr₀C h
        · simp only [eq_false hex, ↓reduceIte]
          refine Finset.sum_eq_zero fun r hr => ?_
          have hne : (edges e).2.val ≠ r.val := fun h => hex ⟨r, hr, h⟩
          simp [hne]
      simp [h1, h2, hcut e heT]
    have hdetT : M.det = 0 := by
      have h := Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hMT⟩
      rwa [Matrix.det_transpose] at h
    change M.det ^ 2 = 0
    rw [hdetT]; norm_num
  · rfl

/-- An edge subset `T` is **connected** on `Fin (v + 1)` (relative to the root vertex `v`) iff
every nonempty vertex cut `C ⊆ Fin v` (avoiding the root `v`) is crossed by at least one edge
`e ∈ T`. -/
def IsConnectedOn {v m : ℕ} (edges : Fin m → Fin (v + 1) × Fin (v + 1)) (T : Finset (Fin m)) : Prop :=
  ∀ C : Finset (Fin v), C.Nonempty →
    ∃ e ∈ T, ¬((∃ r ∈ C, (edges e).1.val = r.val) ↔ (∃ r ∈ C, (edges e).2.val = r.val))

/-- A subset `T` of edges of a graph on `v + 1` vertices is a **spanning tree** iff it has
`v` edges and is connected (`IsConnectedOn edges T`). -/
def IsSpanningTree {v m : ℕ} (edges : Fin m → Fin (v + 1) × Fin (v + 1)) (T : Finset (Fin m)) : Prop :=
  T.card = v ∧ IsConnectedOn edges T

/-- **Matrix-Tree Nonsingularity (Spanning Trees Have `det = ±1`)**:
If `T` is a spanning tree (`T.card = v` and `IsConnectedOn edges T`), then the `v × v` reduced
incidence submatrix indexed by `T` is nonsingular (`det ≠ 0`). -/
theorem reducedIncidence_det_ne_zero_of_isSpanningTree {v m : ℕ}
    (edges : Fin m → Fin (v + 1) × Fin (v + 1)) {T : Finset (Fin m)}
    (hT : IsSpanningTree edges T) :
    ((reducedIncidence edges).submatrix id (fun r => T.orderEmbOfFin hT.1 r)).det ≠ 0 := by
  classical
  set M := (reducedIncidence edges).submatrix id (fun r => T.orderEmbOfFin hT.1 r)
  intro hdet0
  have hdetT0 : Mᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet0
  obtain ⟨w, hw_ne, hMT⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT0
  -- Let `C := { r : Fin v | w r ≠ 0 }`: nonempty because `w ≠ 0`, and no edge in `T` crosses `C`!
  let C : Finset (Fin v) := Finset.univ.filter fun r => w r ≠ 0
  have hCne : C.Nonempty := by
    by_contra hemp
    apply hw_ne; ext r
    by_contra hwr
    exact hemp ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hwr⟩⟩
  obtain ⟨e, heT, hcross⟩ := hT.2 C hCne
  -- Locate the column index `j : Fin v` corresponding to `e ∈ T`:
  obtain ⟨j, hj⟩ : ∃ j : Fin v, T.orderEmbOfFin hT.1 j = e := by
    have hmem : e ∈ Set.range (T.orderEmbOfFin hT.1) := by
      rw [Finset.range_orderEmbOfFin]; exact heT
    exact hmem
  have hrow0 : (Mᵀ.mulVec w) j = 0 := congr_fun hMT j
  -- Compute `(Mᵀ *ᵥ w) j = w̃((edges e).1) - w̃((edges e).2)` where `w̃(v) = 0`:
  let wExt : Fin (v + 1) → ℝ := fun u => if h : u.val < v then w ⟨u.val, h⟩ else 0
  have hdot : (Mᵀ.mulVec w) j = wExt (edges e).1 - wExt (edges e).2 := by
    have h1 : (Mᵀ.mulVec w) j = ∑ r : Fin v, reducedIncidence edges r e * w r := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.submatrix_apply,
        id_eq, hj]
    rw [h1]
    dsimp only [reducedIncidence]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have hsum_pt : ∀ u : Fin (v + 1),
        (∑ r : Fin v, (if u.val = r.val then (1 : ℝ) else 0) * w r) = wExt u := by
      intro u
      by_cases hu : u.val < v
      · dsimp only [wExt]; simp only [hu, ↓reduceDIte]
        rw [Finset.sum_eq_single (⟨u.val, hu⟩ : Fin v)]
        · simp
        · intro r _ hru
          have hne : u.val ≠ r.val := fun h => hru (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · dsimp only [wExt]; simp only [hu, ↓reduceDIte]
        refine Finset.sum_eq_zero fun r _ => ?_
        have hne : u.val ≠ r.val := by omega
        simp [hne]
    rw [hsum_pt (edges e).1, hsum_pt (edges e).2]
  have heq_w : wExt (edges e).1 = wExt (edges e).2 := sub_eq_zero.mp (hdot.symm.trans hrow0)
  have hmem_iff : ∀ u : Fin (v + 1), (∃ r ∈ C, u.val = r.val) ↔ wExt u ≠ 0 := by
    intro u; constructor
    · rintro ⟨r, hrC, hur⟩
      have hu : u.val < v := by omega
      dsimp only [wExt]; simp only [hu, ↓reduceDIte]
      have hr : (⟨u.val, hu⟩ : Fin v) = r := Fin.ext hur
      rw [hr]; exact (Finset.mem_filter.mp hrC).2
    · intro hne
      by_cases hu : u.val < v
      · dsimp only [wExt] at hne; simp only [hu, ↓reduceDIte] at hne
        exact ⟨⟨u.val, hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
      · dsimp only [wExt] at hne; simp only [hu, ↓reduceDIte] at hne; exact absurd rfl hne
  apply hcross
  rw [hmem_iff (edges e).1, hmem_iff (edges e).2, heq_w]

/-- **Exact Spanning-Tree Weight Characterization**:
`ustMeasure edges (boolOfFinset T) = 1 ↔ IsSpanningTree edges T`. -/
theorem ustMeasure_eq_one_iff_isSpanningTree {v m : ℕ}
    (edges : Fin m → Fin (v + 1) × Fin (v + 1)) (T : Finset (Fin m)) :
    ustMeasure edges (boolOfFinset T) = 1 ↔ IsSpanningTree edges T := by
  constructor
  · intro h1
    have hcard : T.card = v := by
      by_contra hne
      dsimp only [ustMeasure, toBoolMeasure] at h1
      rw [supportOfBool_boolOfFinset] at h1
      simp only [hne, ↓reduceIte] at h1
      norm_num at h1
    refine ⟨hcard, fun C hC => ?_⟩
    by_contra hall; push Not at hall
    have h0 := ustMeasure_eq_zero_of_cut edges T C hC hall
    linarith
  · intro hT
    dsimp only [ustMeasure, toBoolMeasure, detGramMeasure]
    rw [supportOfBool_boolOfFinset]
    simp only [hT.1, ↓reduceIte, ↓reduceDIte]
    have hne := reducedIncidence_det_ne_zero_of_isSpanningTree edges hT
    have hmem := isIncidenceCol_det_mem
      ((reducedIncidence edges).submatrix id (fun r => T.orderEmbOfFin hT.1 r))
      (fun c => reducedIncidence_isIncidenceCol edges _)
    rcases hmem with h | h | h
    · simp [h]
    · exact absurd h hne
    · simp [h]

open Classical in
/-- **Uniform Spanning Tree Indicator Identity**:
`ustMeasure edges ω = if IsSpanningTree edges (supportOfBool ω) then 1 else 0`. -/
theorem ustMeasure_eq_ite_isSpanningTree {v m : ℕ}
    (edges : Fin m → Fin (v + 1) × Fin (v + 1)) (ω : Fin m → Bool) :
    ustMeasure edges ω = if IsSpanningTree edges (supportOfBool ω) then 1 else 0 := by
  have hiff : ustMeasure edges ω = 1 ↔ IsSpanningTree edges (supportOfBool ω) := by
    have := ustMeasure_eq_one_iff_isSpanningTree edges (supportOfBool ω)
    rwa [boolOfFinset_supportOfBool] at this
  rcases ustMeasure_eq_zero_or_one edges ω with h0 | h1
  · have hnot : ¬IsSpanningTree edges (supportOfBool ω) := fun h => by
      have := hiff.mpr h; linarith
    simp [h0, hnot]
  · simp [h1, hiff.mp h1]

/-- Every connected finite graph (having at least one spanning tree `∃ T₀, IsSpanningTree edges T₀`)
has a **Strongly Rayleigh** uniform spanning tree measure `ustMeasure edges`. -/
theorem ust_isStronglyRayleigh {v m : ℕ} (edges : Fin m → Fin (v + 1) × Fin (v + 1))
    (hconn : ∃ T₀ : Finset (Fin m), IsSpanningTree edges T₀) :
    IsStronglyRayleigh m (ustMeasure edges) := by
  obtain ⟨T₀, hT₀⟩ := hconn
  exact detGram_isStronglyRayleigh (reducedIncidence edges)
    ⟨T₀, hT₀.1, reducedIncidence_det_ne_zero_of_isSpanningTree edges hT₀⟩

/-- **Unconditional `k`-Cutoff Negative Correlation for Uniform Spanning Trees (UST)**. -/
theorem ust_k_lower_cutoffs_neg_corr {v m : ℕ} {ι : Type*} [DecidableEq ι]
    (edges : Fin m → Fin (v + 1) × Fin (v + 1))
    (hconn : ∃ T₀ : Finset (Fin m), IsSpanningTree edges T₀)
    (S : Finset ι) (R : ι → Finset (Fin m)) (e f : Fin m) (hef : e ≠ f)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (R i) (R j))
    (heR : ∀ i ∈ S, e ∉ R i) (hfR : ∀ i ∈ S, f ∉ R i) :
    let Z (be bf : Bool) : ℝ := ∑ ω : Fin m → Bool,
      if ω e = be ∧ ω f = bf ∧ (∀ i ∈ S, ∃ r ∈ R i, ω r = true) then ustMeasure edges ω else 0
    Z false false * Z true true ≤ Z true false * Z false true :=
  stronglyRayleigh_k_lower_cutoffs_neg_corr S (ust_isStronglyRayleigh edges hconn)
    R e f hef hdisj heR hfR

/-- **Full Unbounded Goldman's Conjecture for Uniform Spanning Trees (UST)**. -/
theorem ust_goldman_conjecture_all_k {v m : ℕ}
    (edges : Fin m → Fin (v + 1) × Fin (v + 1))
    (hconn : ∃ T₀ : Finset (Fin m), IsSpanningTree edges T₀)
    {B₁ B₂ : Finset (Fin m)} (hB₁B₂ : Disjoint B₁ B₂)
    {ℱ : Finset (Finset (Fin m))} (hdisj : PairwiseDisjointFam ℱ)
    (hne : ∀ A ∈ ℱ, A.Nonempty)
    (hB₁F : ∀ A ∈ ℱ, Disjoint B₁ A) (hB₂F : ∀ A ∈ ℱ, Disjoint B₂ A) :
    evMass (ustMeasure edges) (avoidAll (insert B₁ (insert B₂ ℱ))) * evMass (ustMeasure edges) (avoidAll ℱ) ≤
    evMass (ustMeasure edges) (avoidAll (insert B₁ ℱ)) * evMass (ustMeasure edges) (avoidAll (insert B₂ ℱ)) :=
  StronglyRayleighGoldmanBKAllK.sr_goldman_cond_ineq_all_k (ust_isStronglyRayleigh edges hconn) hB₁B₂ hdisj hne hB₁F hB₂F

open Classical in
/-- **Unbounded van den Berg–Kesten (BK) Inequality for Uniform Spanning Trees (UST)**. -/
theorem ust_bk_disjoint_sets_all_k {v m : ℕ}
    (edges : Fin m → Fin (v + 1) × Fin (v + 1))
    (hconn : ∃ T₀ : Finset (Fin m), IsSpanningTree edges T₀)
    {S₁ S₂ S : Finset (Finset (Fin m))}
    (h12 : Disjoint S₁ S₂) (h1S : Disjoint S₁ S) (h2S : Disjoint S₂ S)
    (hdisj : PairwiseDisjointFam (S₁ ∪ S₂ ∪ S))
    (hne : ∀ A ∈ S₁ ∪ S₂ ∪ S, A.Nonempty) :
    let 𝒜 := genInc (S₁ ∪ S)
    let ℬ := genInc (S₂ ∪ S)
    evMass (ustMeasure edges) (disjointOcc 𝒜 ℬ) * (∑ ω : Fin m → Bool, ustMeasure edges ω) ≤
      evMass (ustMeasure edges) 𝒜 * evMass (ustMeasure edges) ℬ :=
  stronglyRayleigh_bk_disjoint_sets_all_k (ust_isStronglyRayleigh edges hconn) h12 h1S h2S hdisj hne

/-! ## Part 3: Representable (Linear) Matroids & Regular (Totally Unimodular) Matroids -/

/-- A subset `S ⊆ Fin n` is a **basis of the real-representable linear matroid** of
`A : Matrix (Fin r) (Fin n) ℝ` iff `|S| = r` and the corresponding `r × r` submatrix is nonsingular. -/
def IsLinearMatroidBasis {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℝ) (S : Finset (Fin n)) : Prop :=
  ∃ hS : S.card = r, (A.submatrix id (fun i => S.orderEmbOfFin hS i)).det ≠ 0

/-- A real `r × n` matrix `A` is **totally unimodular (regular matroid representation)** on its
`r × r` submatrices if every `r × r` submatrix has determinant in `{-1, 0, 1}`. -/
def IsTotallyUnimodular {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℝ) : Prop :=
  ∀ (T : Finset (Fin n)) (hT : T.card = r),
    let d := (A.submatrix id (fun i => T.orderEmbOfFin hT i)).det
    d = -1 ∨ d = 0 ∨ d = 1

/-- Canonical Strongly Rayleigh basis measure of a real-representable linear matroid `A`. -/
noncomputable def linearMatroidMeasure {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℝ) : (Fin n → Bool) → ℝ :=
  toBoolMeasure r (detGramMeasure A)

/-- The support of `linearMatroidMeasure A` is **literally** the set of bases of the linear matroid `A`. -/
theorem linearMatroidMeasure_pos_iff_basis {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℝ)
    (ω : Fin n → Bool) :
    0 < linearMatroidMeasure A ω ↔ IsLinearMatroidBasis A (supportOfBool ω) := by
  dsimp only [linearMatroidMeasure, toBoolMeasure, detGramMeasure, IsLinearMatroidBasis]
  split_ifs with hcard
  · constructor
    · intro hpos; refine ⟨hcard, fun h0 => by simp [h0] at hpos⟩
    · rintro ⟨_, hne⟩; exact sq_pos_of_ne_zero hne
  · constructor
    · intro h; exact absurd h (lt_irrefl 0)
    · rintro ⟨h, _⟩; exact absurd h hcard

open Classical in
/-- For any totally unimodular (regular) matroid representation `A`, `linearMatroidMeasure A` is
**literally the uniform `{0, 1}` measure on all bases** of the matroid! -/
theorem regularMatroid_uniform_on_bases {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℝ)
    (hTU : IsTotallyUnimodular A) (ω : Fin n → Bool) :
    linearMatroidMeasure A ω = if IsLinearMatroidBasis A (supportOfBool ω) then 1 else 0 := by
  dsimp only [linearMatroidMeasure, toBoolMeasure, detGramMeasure]
  by_cases hcard : (supportOfBool ω).card = r
  · simp only [hcard, ↓reduceIte]
    by_cases hbasis : IsLinearMatroidBasis A (supportOfBool ω)
    · simp only [hbasis, ↓reduceIte]
      rcases hTU (supportOfBool ω) hcard with h | h | h
      · simp [h]
      · obtain ⟨_, hne⟩ := hbasis; exact absurd h hne
      · simp [h]
    · simp only [hbasis, ↓reduceIte]
      rcases hTU (supportOfBool ω) hcard with h | h | h
      · exfalso; exact hbasis ⟨hcard, by rw [h]; norm_num⟩
      · simp [h]
      · exfalso; exact hbasis ⟨hcard, by rw [h]; norm_num⟩
  · have hnb : ¬IsLinearMatroidBasis A (supportOfBool ω) := fun ⟨h, _⟩ => hcard h
    simp only [hcard, hnb, ↓reduceIte]

/-- Every full-row-rank real matrix `A` (i.e., having at least one basis) induces a
Strongly Rayleigh basis measure `linearMatroidMeasure A`. -/
theorem linearMatroid_isStronglyRayleigh {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℝ)
    (hbasis : ∃ T₀ : Finset (Fin n), IsLinearMatroidBasis A T₀) :
    IsStronglyRayleigh n (linearMatroidMeasure A) := by
  obtain ⟨T₀, hT₀, hdet⟩ := hbasis
  exact detGram_isStronglyRayleigh A ⟨T₀, hT₀, hdet⟩

/-- **Unconditional `k`-Cutoff Negative Correlation for Representable (Linear) & Regular Matroids**. -/
theorem linearMatroid_k_lower_cutoffs_neg_corr {r n : ℕ} {ι : Type*} [DecidableEq ι]
    (A : Matrix (Fin r) (Fin n) ℝ) (hbasis : ∃ T₀ : Finset (Fin n), IsLinearMatroidBasis A T₀)
    (S : Finset ι) (R : ι → Finset (Fin n)) (e f : Fin n) (hef : e ≠ f)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (R i) (R j))
    (heR : ∀ i ∈ S, e ∉ R i) (hfR : ∀ i ∈ S, f ∉ R i) :
    let Z (be bf : Bool) : ℝ := ∑ ω : Fin n → Bool,
      if ω e = be ∧ ω f = bf ∧ (∀ i ∈ S, ∃ x ∈ R i, ω x = true) then linearMatroidMeasure A ω else 0
    Z false false * Z true true ≤ Z true false * Z false true :=
  stronglyRayleigh_k_lower_cutoffs_neg_corr S (linearMatroid_isStronglyRayleigh A hbasis)
    R e f hef hdisj heR hfR

/-- **Full Unbounded Goldman's Conjecture for Representable (Linear) & Regular Matroids**. -/
theorem linearMatroid_goldman_conjecture_all_k {r n : ℕ}
    (A : Matrix (Fin r) (Fin n) ℝ) (hbasis : ∃ T₀ : Finset (Fin n), IsLinearMatroidBasis A T₀)
    {B₁ B₂ : Finset (Fin n)} (hB₁B₂ : Disjoint B₁ B₂)
    {ℱ : Finset (Finset (Fin n))} (hdisj : PairwiseDisjointFam ℱ)
    (hne : ∀ X ∈ ℱ, X.Nonempty)
    (hB₁F : ∀ X ∈ ℱ, Disjoint B₁ X) (hB₂F : ∀ X ∈ ℱ, Disjoint B₂ X) :
    evMass (linearMatroidMeasure A) (avoidAll (insert B₁ (insert B₂ ℱ))) *
      evMass (linearMatroidMeasure A) (avoidAll ℱ) ≤
    evMass (linearMatroidMeasure A) (avoidAll (insert B₁ ℱ)) *
      evMass (linearMatroidMeasure A) (avoidAll (insert B₂ ℱ)) :=
  StronglyRayleighGoldmanBKAllK.sr_goldman_cond_ineq_all_k (linearMatroid_isStronglyRayleigh A hbasis) hB₁B₂ hdisj hne hB₁F hB₂F

open Classical in
/-- **Unbounded van den Berg–Kesten (BK) Inequality for Representable (Linear) & Regular Matroids**. -/
theorem linearMatroid_bk_disjoint_sets_all_k {r n : ℕ}
    (A : Matrix (Fin r) (Fin n) ℝ) (hbasis : ∃ T₀ : Finset (Fin n), IsLinearMatroidBasis A T₀)
    {S₁ S₂ S : Finset (Finset (Fin n))}
    (h12 : Disjoint S₁ S₂) (h1S : Disjoint S₁ S) (h2S : Disjoint S₂ S)
    (hdisj : PairwiseDisjointFam (S₁ ∪ S₂ ∪ S))
    (hne : ∀ X ∈ S₁ ∪ S₂ ∪ S, X.Nonempty) :
    let 𝒜 := genInc (S₁ ∪ S)
    let ℬ := genInc (S₂ ∪ S)
    evMass (linearMatroidMeasure A) (disjointOcc 𝒜 ℬ) * (∑ ω : Fin n → Bool, linearMatroidMeasure A ω) ≤
      evMass (linearMatroidMeasure A) 𝒜 * evMass (linearMatroidMeasure A) ℬ :=
  stronglyRayleigh_bk_disjoint_sets_all_k (linearMatroid_isStronglyRayleigh A hbasis) h12 h1S h2S hdisj hne

/-! ## Part 4: Finite-Time Symmetric Exclusion Processes (SEP) & Gram DPPs (Unconditional + Unbounded) -/

/-- **Unconditional `k`-Cutoff Negative Correlation for Every Finite-Time Symmetric Exclusion Process (SEP)**
(no `MissesAtMostOne` assumption!). -/
theorem sep_k_lower_cutoffs_neg_corr {N d : ℕ} {ι : Type*} [DecidableEq ι]
    (T₀ : Finset (Fin N)) (hT₀ : T₀.card = d)
    (steps : List (Fin N × Fin N × ℝ)) (hsteps : ∀ s ∈ steps, 0 ≤ s.2.2 ∧ s.2.2 ≤ 1)
    (S : Finset ι) (R : ι → Finset (Fin N)) (e f : Fin N) (hef : e ≠ f)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (R i) (R j))
    (heR : ∀ i ∈ S, e ∉ R i) (hfR : ∀ i ∈ S, f ∉ R i) :
    let ν := toBoolMeasure d (sepChain steps (fun T => if T = T₀ then 1 else 0))
    let Z (be bf : Bool) : ℝ := ∑ ω : Fin N → Bool,
      if ω e = be ∧ ω f = bf ∧ (∀ i ∈ S, ∃ r ∈ R i, ω r = true) then ν ω else 0
    Z false false * Z true true ≤ Z true false * Z false true :=
  stronglyRayleigh_k_lower_cutoffs_neg_corr S (sep_isStronglyRayleigh T₀ hT₀ steps hsteps)
    R e f hef hdisj heR hfR

/-- **Full Unbounded Goldman's Conjecture for Every Finite-Time Symmetric Exclusion Process (SEP)**. -/
theorem sep_goldman_conjecture_all_k {N d : ℕ}
    (T₀ : Finset (Fin N)) (hT₀ : T₀.card = d)
    (steps : List (Fin N × Fin N × ℝ)) (hsteps : ∀ s ∈ steps, 0 ≤ s.2.2 ∧ s.2.2 ≤ 1)
    {B₁ B₂ : Finset (Fin N)} (hB₁B₂ : Disjoint B₁ B₂)
    {ℱ : Finset (Finset (Fin N))} (hdisj : PairwiseDisjointFam ℱ)
    (hne : ∀ A ∈ ℱ, A.Nonempty)
    (hB₁F : ∀ A ∈ ℱ, Disjoint B₁ A) (hB₂F : ∀ A ∈ ℱ, Disjoint B₂ A) :
    let ν := toBoolMeasure d (sepChain steps (fun T => if T = T₀ then 1 else 0))
    evMass ν (avoidAll (insert B₁ (insert B₂ ℱ))) * evMass ν (avoidAll ℱ) ≤
    evMass ν (avoidAll (insert B₁ ℱ)) * evMass ν (avoidAll (insert B₂ ℱ)) :=
  StronglyRayleighGoldmanBKAllK.sr_goldman_cond_ineq_all_k (sep_isStronglyRayleigh T₀ hT₀ steps hsteps) hB₁B₂ hdisj hne hB₁F hB₂F

open Classical in
/-- **Unbounded van den Berg–Kesten (BK) Inequality for Every Finite-Time Symmetric Exclusion Process (SEP)**. -/
theorem sep_bk_disjoint_sets_all_k {N d : ℕ}
    (T₀ : Finset (Fin N)) (hT₀ : T₀.card = d)
    (steps : List (Fin N × Fin N × ℝ)) (hsteps : ∀ s ∈ steps, 0 ≤ s.2.2 ∧ s.2.2 ≤ 1)
    {S₁ S₂ S : Finset (Finset (Fin N))}
    (h12 : Disjoint S₁ S₂) (h1S : Disjoint S₁ S) (h2S : Disjoint S₂ S)
    (hdisj : PairwiseDisjointFam (S₁ ∪ S₂ ∪ S))
    (hne : ∀ A ∈ S₁ ∪ S₂ ∪ S, A.Nonempty) :
    let ν := toBoolMeasure d (sepChain steps (fun T => if T = T₀ then 1 else 0))
    let 𝒜 := genInc (S₁ ∪ S)
    let ℬ := genInc (S₂ ∪ S)
    evMass ν (disjointOcc 𝒜 ℬ) * (∑ ω : Fin N → Bool, ν ω) ≤ evMass ν 𝒜 * evMass ν ℬ :=
  stronglyRayleigh_bk_disjoint_sets_all_k (sep_isStronglyRayleigh T₀ hT₀ steps hsteps) h12 h1S h2S hdisj hne

/-- **Unconditional `k`-Cutoff Negative Correlation for Every Real Gram Determinantal Measure**
(no `MissesAtMostOne` assumption!). -/
theorem detGram_k_lower_cutoffs_neg_corr {d N : ℕ} {ι : Type*} [DecidableEq ι]
    (B : Matrix (Fin d) (Fin N) ℝ)
    (hfull : ∃ (T₀ : Finset (Fin N)) (hT₀ : T₀.card = d),
      (B.submatrix id (fun r => (T₀.orderIsoOfFin hT₀ r : Fin N))).det ≠ 0)
    (S : Finset ι) (R : ι → Finset (Fin N)) (e f : Fin N) (hef : e ≠ f)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (R i) (R j))
    (heR : ∀ i ∈ S, e ∉ R i) (hfR : ∀ i ∈ S, f ∉ R i) :
    let ν := toBoolMeasure d (detGramMeasure B)
    let Z (be bf : Bool) : ℝ := ∑ ω : Fin N → Bool,
      if ω e = be ∧ ω f = bf ∧ (∀ i ∈ S, ∃ r ∈ R i, ω r = true) then ν ω else 0
    Z false false * Z true true ≤ Z true false * Z false true :=
  stronglyRayleigh_k_lower_cutoffs_neg_corr S (detGram_isStronglyRayleigh B hfull)
    R e f hef hdisj heR hfR

/-- **Full Unbounded Goldman's Conjecture for Every Real Gram Determinantal Measure**. -/
theorem detGram_goldman_conjecture_all_k {d N : ℕ}
    (B : Matrix (Fin d) (Fin N) ℝ)
    (hfull : ∃ (T₀ : Finset (Fin N)) (hT₀ : T₀.card = d),
      (B.submatrix id (fun r => (T₀.orderIsoOfFin hT₀ r : Fin N))).det ≠ 0)
    {B₁ B₂ : Finset (Fin N)} (hB₁B₂ : Disjoint B₁ B₂)
    {ℱ : Finset (Finset (Fin N))} (hdisj : PairwiseDisjointFam ℱ)
    (hne : ∀ A ∈ ℱ, A.Nonempty)
    (hB₁F : ∀ A ∈ ℱ, Disjoint B₁ A) (hB₂F : ∀ A ∈ ℱ, Disjoint B₂ A) :
    let ν := toBoolMeasure d (detGramMeasure B)
    evMass ν (avoidAll (insert B₁ (insert B₂ ℱ))) * evMass ν (avoidAll ℱ) ≤
    evMass ν (avoidAll (insert B₁ ℱ)) * evMass ν (avoidAll (insert B₂ ℱ)) :=
  StronglyRayleighGoldmanBKAllK.sr_goldman_cond_ineq_all_k (detGram_isStronglyRayleigh B hfull) hB₁B₂ hdisj hne hB₁F hB₂F

open Classical in
/-- **Unbounded van den Berg–Kesten (BK) Inequality for Every Real Gram Determinantal Measure**. -/
theorem detGram_bk_disjoint_sets_all_k {d N : ℕ}
    (B : Matrix (Fin d) (Fin N) ℝ)
    (hfull : ∃ (T₀ : Finset (Fin N)) (hT₀ : T₀.card = d),
      (B.submatrix id (fun r => (T₀.orderIsoOfFin hT₀ r : Fin N))).det ≠ 0)
    {S₁ S₂ S : Finset (Finset (Fin N))}
    (h12 : Disjoint S₁ S₂) (h1S : Disjoint S₁ S) (h2S : Disjoint S₂ S)
    (hdisj : PairwiseDisjointFam (S₁ ∪ S₂ ∪ S))
    (hne : ∀ A ∈ S₁ ∪ S₂ ∪ S, A.Nonempty) :
    let ν := toBoolMeasure d (detGramMeasure B)
    let 𝒜 := genInc (S₁ ∪ S)
    let ℬ := genInc (S₂ ∪ S)
    evMass ν (disjointOcc 𝒜 ℬ) * (∑ ω : Fin N → Bool, ν ω) ≤ evMass ν 𝒜 * evMass ν ℬ :=
  stronglyRayleigh_bk_disjoint_sets_all_k (detGram_isStronglyRayleigh B hfull) h12 h1S h2S hdisj hne

end IntervalUrns.StronglyRayleighFamiliesGoldmanBK
