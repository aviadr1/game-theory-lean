import research.IntervalUrns.StronglyRayleighGoldmanAllK
import research.IntervalUrns.StronglyRayleighTwoBlocksMultiProbe
import research.IntervalUrns.StronglyRayleighTwoBlocksNegCov

/-!
# Multi-Probe All-Minor All-$k$ `PF₂` Cube & Negative Covariance for All Strongly Rayleigh Measures

This file lifts PR #226 (`StronglyRayleighGoldmanAllK.lean`, single-element probes `(e, f)` and
all `k ∈ ℕ` lower-cutoff blocks) to **arbitrary disjoint multi-element probe blocks `(A, B)`**,
**all higher minors `(i₁, j₁) < (i₂, j₂)`**, and **monotone negative covariance** for **every**
Strongly Rayleigh measure `μ : (Fin n → Bool) → ℝ` (homogeneous or non-homogeneous, determinantal
or non-determinantal — including projection DPPs, uniform spanning trees, linear matroids, and
symmetric exclusion processes).

## Main Theorems

1. **`stronglyRayleigh_all_k_pf2_multiProbe_rr2`**:
   For every `n k : ℕ`, every Strongly Rayleigh measure `μ : (Fin n → Bool) → ℝ`, every pair of
   disjoint probe blocks `A, B : Finset (Fin n)`, every `k` pairwise-disjoint blocks
   `R : Fin k → Finset (Fin n)` disjoint from `A ∪ B` (with arbitrary unconstrained background
   elements), and every `α : Fin k → ℝ` with `α r ∈ [0, 1]`, the `(A, B)` count-marginal table
   `allKMultiEntry μ A B R α` is `RR2` (all minors `(i₁, j₁) < (i₂, j₂)`).
2. **`stronglyRayleigh_goldman_all_k_multiProbe_rr2`**:
   Specializing `α = 0`: conditioning on `k` simultaneous lower-cutoff events `∀ r, |ω ∩ R r| ≥ 1`
   (equivalently by duality, `k` simultaneous upper-cutoff events `∀ r, R r ⊄ ω`) makes the
   `(A, B)` count-marginal table `RR2` for all higher minors `(i₁, j₁) < (i₂, j₂)`.
3. **`stronglyRayleigh_all_k_pf2_negCov`** & **`stronglyRayleigh_goldman_all_k_negCov`**:
   Combining `stronglyRayleigh_all_k_pf2_multiProbe_rr2` with `negCov_of_rr2_table` yields
   unconditional monotone negative covariance
   `Cov_{μ_α}(f(|ω ∩ A|), g(|ω ∩ B|)) ≤ 0`
   for every pair of monotone functions `f, g : ℕ → ℝ`.
-/

namespace IntervalUrns.StronglyRayleighGoldmanAllKMultiProbe

open scoped BigOperators Topology
open Filter
open IntervalUrns.MobiusRayleighContraction
open IntervalUrns.StronglyRayleighGoldmanAllK
open IntervalUrns.StronglyRayleighTwoBlocksMultiProbe
open IntervalUrns.StronglyRayleighTwoBlocksNegCov
open IntervalUrns.Conjectures

private lemma cont_fsum {ι : Type} {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) (f : ι → ℝ → α) (hf : ∀ i ∈ s, Continuous (f i)) :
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

private lemma cont_fprod {ι : Type} {α : Type*} [CommMonoid α] [TopologicalSpace α]
    [ContinuousMul α] (s : Finset ι) (f : ι → ℝ → α) (hf : ∀ i ∈ s, Continuous (f i)) :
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

/-! ### Part 1: Pinned-Slice All-$k$ `PF₂` `RR₂` -/

/-- All-$k$ `PF₂` `RR₂` inequality for any pinned slice `srPin μ P_true P_false` of a Strongly
Rayleigh measure `μ`. -/
lemma allKEntry_pin_rr2 {n k : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ) {e f : Fin n} (hef : e ≠ f)
    {R : Fin k → Finset (Fin n)} {P_true P_false : Finset (Fin n)}
    (hdisjR : ∀ i j : Fin k, i ≠ j → Disjoint (R i) (R j))
    (hefR : ∀ i : Fin k, e ∉ R i ∧ f ∉ R i)
    (hPdisj : Disjoint P_true P_false)
    {α : Fin k → ℝ} (hα : ∀ i : Fin k, 0 ≤ α i ∧ α i ≤ 1) :
    allKEntry (srPin μ P_true P_false) e f R α false false *
      allKEntry (srPin μ P_true P_false) e f R α true true ≤
    allKEntry (srPin μ P_true P_false) e f R α true false *
      allKEntry (srPin μ P_true P_false) e f R α false true := by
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
      Continuous (fun ε : ℝ => allKEntry (srPinField ε μ P_true P_false) e f R α be bf) :=
    fun be bf => by
      unfold allKEntry
      refine cont_fsum Finset.univ _ fun ω _ => ?_
      by_cases h : ω e = be ∧ ω f = bf
      · simp only [h]; exact (hcont_pin ω).mul continuous_const
      · simp only [h, ↓reduceIte]; exact continuous_const
  have htend : ∀ be bf,
      Tendsto (fun m : ℕ => allKEntry (srPinField ((1 : ℝ) / ((m : ℝ) + 1)) μ P_true P_false) e f R α be bf)
        atTop (𝓝 (allKEntry (srPin μ P_true P_false) e f R α be bf)) := fun be bf => by
    have h0 : allKEntry (srPinField 0 μ P_true P_false) e f R α be bf =
        allKEntry (srPin μ P_true P_false) e f R α be bf := by
      unfold allKEntry
      refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp [hpin0]
    rw [← h0]
    exact ((hcont_entry be bf).tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  refine le_of_tendsto_of_tendsto
    ((htend false false).mul (htend true true))
    ((htend true false).mul (htend false true))
    (Filter.Eventually.of_forall fun m => ?_)
  have hε : 0 < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
  exact stronglyRayleigh_all_k_soft_lower_cutoff_rr2 (isStronglyRayleigh_pinField hSR hε hPdisj)
    hef hdisjR hefR hα

/-! ### Part 2: Multi-Probe All-Minor All-$k$ `PF₂` `RR₂` -/

/-- The all-$k$ lower-cutoff `PF₂`-tilted measure `allKTilted μ R α`. -/
def allKTilted {n k : ℕ} (μ : (Fin n → Bool) → ℝ)
    (R : Fin k → Finset (Fin n)) (α : Fin k → ℝ) : (Fin n → Bool) → ℝ :=
  fun ω => μ ω * ∏ r : Fin k, (if ∃ x ∈ R r, ω x = true then (1 : ℝ) else α r)

/-- The `(i, j)` entry of the multi-element probe `(A, B)` count-marginal table with `k` disjoint
lower-cutoff `PF₂` blocks `(R r, α r)`. -/
def allKMultiEntry {n k : ℕ} (μ : (Fin n → Bool) → ℝ)
    (A B : Finset (Fin n)) (R : Fin k → Finset (Fin n)) (α : Fin k → ℝ) (i j : ℕ) : ℝ :=
  ∑ ω : Fin n → Bool,
    if (A.filter (fun x => ω x = true)).card = i ∧ (B.filter (fun x => ω x = true)).card = j then
      allKTilted μ R α ω
    else 0

/-- Block symmetrization on `A` preserves `allKMultiEntry` whenever `A` is disjoint from `B` and
every `R r`. -/
lemma allKMultiEntry_symBlock_left {n k : ℕ} (μ : (Fin n → Bool) → ℝ)
    {A B : Finset (Fin n)} {R : Fin k → Finset (Fin n)}
    (hAB : Disjoint A B) (hAR : ∀ r : Fin k, Disjoint A (R r))
    (α : Fin k → ℝ) (i j : ℕ) :
    allKMultiEntry (symBlock μ A) A B R α i j = allKMultiEntry μ A B R α i j := by
  unfold allKMultiEntry allKTilted symBlock
  have hpush : ∀ ω : Fin n → Bool,
      (if (A.filter (fun x => ω x = true)).card = i ∧ (B.filter (fun x => ω x = true)).card = j then
        ((∑ ω' : Fin n → Bool,
          if (∀ x, x ∉ A → ω' x = ω x) ∧ (A.filter (fun x => ω' x = true)).card = (A.filter (fun x => ω x = true)).card
          then μ ω' else 0) / (Nat.choose A.card (A.filter (fun x => ω x = true)).card : ℝ)) *
          ∏ r : Fin k, (if ∃ x ∈ R r, ω x = true then (1 : ℝ) else α r)
      else 0) =
      ∑ ω' : Fin n → Bool,
        if (A.filter (fun x => ω x = true)).card = i ∧ (B.filter (fun x => ω x = true)).card = j ∧
           (∀ x, x ∉ A → ω' x = ω x) ∧ (A.filter (fun x => ω' x = true)).card = i then
          (μ ω' * ∏ r : Fin k, (if ∃ x ∈ R r, ω' x = true then (1 : ℝ) else α r)) /
            (Nat.choose A.card i : ℝ)
        else 0 := fun ω => by
    by_cases h1 : (A.filter (fun x => ω x = true)).card = i ∧ (B.filter (fun x => ω x = true)).card = j
    · simp only [h1, true_and, ↓reduceIte, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω' _ => ?_
      by_cases h2 : (∀ x, x ∉ A → ω' x = ω x) ∧ (A.filter (fun x => ω' x = true)).card = i
      · have hprod : (∏ r : Fin k, if ∃ x ∈ R r, ω x = true then (1 : ℝ) else α r) =
            ∏ r : Fin k, if ∃ x ∈ R r, ω' x = true then (1 : ℝ) else α r := by
          refine Finset.prod_congr rfl fun r _ => ?_
          have hR : (∃ x ∈ R r, ω x = true) ↔ (∃ x ∈ R r, ω' x = true) :=
            exists_congr fun x => and_congr_right fun hx => by
              rw [h2.1 x (Finset.disjoint_right.mp (hAR r) hx)]
          simp [hR]
        rw [hprod]
        simp only [eq_true h2.1, eq_true h2.2, and_self, ↓reduceIte]
        ring
      · simp [h2]
    · simp only [h1, ↓reduceIte]
      symm; refine Finset.sum_eq_zero fun ω' _ => ?_
      have hneg : ¬((A.filter (fun x => ω x = true)).card = i ∧ (B.filter (fun x => ω x = true)).card = j ∧
          (∀ x, x ∉ A → ω' x = ω x) ∧ (A.filter (fun x => ω' x = true)).card = i) := fun hc => h1 ⟨hc.1, hc.2.1⟩
      simp [hneg]
  simp_rw [hpush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  by_cases h' : (A.filter (fun x => ω' x = true)).card = i ∧ (B.filter (fun x => ω' x = true)).card = j
  · have hfilt : ∀ ω : Fin n → Bool,
        ((A.filter (fun x => ω x = true)).card = i ∧ (B.filter (fun x => ω x = true)).card = j ∧
         (∀ x, x ∉ A → ω' x = ω x) ∧ (A.filter (fun x => ω' x = true)).card = i) ↔
        ((∀ x, x ∉ A → ω x = ω' x) ∧ (A.filter (fun x => ω x = true)).card = i) := fun ω => by
      constructor
      · rintro ⟨hAi, _, hout, _⟩; exact ⟨fun x hx => (hout x hx).symm, hAi⟩
      · rintro ⟨hout, hAi⟩
        have hBeq : B.filter (fun x => ω x = true) = B.filter (fun x => ω' x = true) :=
          Finset.filter_congr fun x hx => by rw [hout x (Finset.disjoint_right.mp hAB hx)]
        exact ⟨hAi, hBeq.symm ▸ h'.2, fun x hx => (hout x hx).symm, h'.1⟩
    simp_rw [hfilt]
    simp only [h', and_self, ↓reduceIte]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun ω : Fin n → Bool =>
        (∀ x, x ∉ A → ω x = ω' x) ∧ (A.filter (fun x => ω x = true)).card = i).card =
        Nat.choose A.card i := by
      have hbij : (Finset.univ.filter fun ω : Fin n → Bool =>
          (∀ x, x ∉ A → ω x = ω' x) ∧ (A.filter (fun x => ω x = true)).card = i).card =
          (A.powersetCard i).card := by
        refine Finset.card_bij (fun ω _ => A.filter (fun x => ω x = true)) ?_ ?_ ?_
        · intro ω hω
          exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, (Finset.mem_filter.mp hω).2.2⟩
        · intro ω₁ hω₁ ω₂ hω₂ heq
          have ho₁ := (Finset.mem_filter.mp hω₁).2.1
          have ho₂ := (Finset.mem_filter.mp hω₂).2.1
          funext x
          by_cases hxA : x ∈ A
          · have h1 := Finset.ext_iff.mp heq x
            simp only [Finset.mem_filter, hxA, true_and] at h1
            cases h1' : ω₁ x <;> cases h2' : ω₂ x <;> simp_all
          · rw [ho₁ x hxA, ho₂ x hxA]
        · intro S hS
          obtain ⟨hSA, hSc⟩ := Finset.mem_powersetCard.mp hS
          refine ⟨fun x => if x ∈ A then decide (x ∈ S) else ω' x,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => by simp [hx], ?_⟩, ?_⟩
          · have hf : A.filter (fun x => (if x ∈ A then decide (x ∈ S) else ω' x) = true) = S := by
              ext x; simp only [Finset.mem_filter]
              by_cases hxA : x ∈ A
              · simp [hxA]
              · simp only [hxA, false_and, false_iff]; exact fun h => hxA (hSA h)
            rw [hf, hSc]
          · ext x; simp only [Finset.mem_filter]
            by_cases hxA : x ∈ A
            · simp [hxA]
            · simp only [hxA, false_and, false_iff]; exact fun h => hxA (hSA h)
      rw [hbij, Finset.card_powersetCard]
    rw [hcard]
    have hch_pos : 0 < Nat.choose A.card i :=
      Nat.choose_pos (h'.1 ▸ Finset.card_filter_le A (fun x => ω' x = true))
    have hch_ne : (Nat.choose A.card i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hch_pos.ne'
    field_simp [hch_ne]
  · simp only [h', ↓reduceIte]
    refine Finset.sum_eq_zero fun ω _ => ?_
    have hneg : ¬((A.filter (fun x => ω x = true)).card = i ∧ (B.filter (fun x => ω x = true)).card = j ∧
        (∀ x, x ∉ A → ω' x = ω x) ∧ (A.filter (fun x => ω' x = true)).card = i) := by
      rintro ⟨_, hBj, hout, hAi'⟩
      have hBeq : B.filter (fun x => ω' x = true) = B.filter (fun x => ω x = true) :=
        Finset.filter_congr fun x hx => by rw [hout x (Finset.disjoint_right.mp hAB hx)]
      exact h' ⟨hAi', hBeq ▸ hBj⟩
    simp [hneg]

lemma allKMultiEntry_swap {n k : ℕ} (μ : (Fin n → Bool) → ℝ)
    (A B : Finset (Fin n)) (R : Fin k → Finset (Fin n)) (α : Fin k → ℝ) (i j : ℕ) :
    allKMultiEntry μ B A R α j i = allKMultiEntry μ A B R α i j := by
  unfold allKMultiEntry
  refine Finset.sum_congr rfl fun ω _ => by simp only [and_comm]

/-- Adjacent minor inequality for any strictly positive Strongly Rayleigh measure and arbitrary
`k` disjoint lower-cutoff blocks! -/
lemma allKMultiEntry_adjacent_of_pos {n k : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ) (hpos : ∀ ω, 0 < μ ω)
    {A B : Finset (Fin n)} {R : Fin k → Finset (Fin n)}
    (hAB : Disjoint A B)
    (hAR : ∀ r : Fin k, Disjoint A (R r))
    (hBR : ∀ r : Fin k, Disjoint B (R r))
    (hdisjR : ∀ r s : Fin k, r ≠ s → Disjoint (R r) (R s))
    {α : Fin k → ℝ} (hα : ∀ r : Fin k, 0 ≤ α r ∧ α r ≤ 1)
    {i j : ℕ} (hi : i < A.card) (hj : j < B.card) :
    allKMultiEntry μ A B R α i j * allKMultiEntry μ A B R α (i + 1) (j + 1) ≤
    allKMultiEntry μ A B R α (i + 1) j * allKMultiEntry μ A B R α i (j + 1) := by
  obtain ⟨hSR_A, hpos_A⟩ := isStronglyRayleigh_symBlock_of_pos hSR hpos A
  obtain ⟨hSR_AB, _⟩ := isStronglyRayleigh_symBlock_of_pos hSR_A hpos_A B
  let ν : (Fin n → Bool) → ℝ := symBlock (symBlock μ A) B
  have hM_eq : ∀ p q, allKMultiEntry ν A B R α p q = allKMultiEntry μ A B R α p q := fun p q => by
    rw [← allKMultiEntry_swap ν A B R α p q,
      allKMultiEntry_symBlock_left (symBlock μ A) hAB.symm hBR α q p,
      allKMultiEntry_swap (symBlock μ A) A B R α p q,
      allKMultiEntry_symBlock_left μ hAB hAR α p q]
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
  have hpin := allKEntry_pin_rr2 hSR_AB hef hdisjR
    (fun r => ⟨Finset.disjoint_left.mp (hAR r) heA, Finset.disjoint_left.mp (hBR r) hfB⟩)
    hPdisj hα
  have hentry_eq : ∀ (be bf : Bool),
      let di := if be then 1 else 0
      let dj := if bf then 1 else 0
      allKEntry (srPin ν P_true P_false) e f R α be bf =
        allKMultiEntry μ A B R α (i + di) (j + dj) /
          (((Nat.choose A.card (i + di) : ℕ) : ℝ) * ((Nat.choose B.card (j + dj) : ℕ) : ℝ)) := by
    intro be bf di dj
    have hν_inv : ∀ ω₁ ω₂ : Fin n → Bool,
        (∀ x, x ∉ A → x ∉ B → ω₁ x = ω₂ x) →
        (A.filter (fun x => ω₁ x = true)).card = (A.filter (fun x => ω₂ x = true)).card →
        (B.filter (fun x => ω₁ x = true)).card = (B.filter (fun x => ω₂ x = true)).card →
        ν ω₁ = ν ω₂ := by
      intro ω₁ ω₂ hout hAcard hBcard
      let ωm : Fin n → Bool := fun x => if x ∈ A then ω₁ x else ω₂ x
      have hν_B : ∀ τ₁ τ₂ : Fin n → Bool,
          (∀ x, x ∉ B → τ₁ x = τ₂ x) →
          (B.filter (fun x => τ₁ x = true)).card = (B.filter (fun x => τ₂ x = true)).card →
          ν τ₁ = ν τ₂ := fun τ₁ τ₂ hBo hBc => by
        unfold ν symBlock
        rw [hBc]; congr 1
        refine Finset.sum_congr rfl fun ω' _ => ?_
        have heq : (∀ x, x ∉ B → ω' x = τ₁ x) ↔ (∀ x, x ∉ B → ω' x = τ₂ x) :=
          forall_congr' fun x => imp_congr_right fun hx => by rw [hBo x hx]
        simp [heq]
      have hν_A : ∀ τ₁ τ₂ : Fin n → Bool,
          (∀ x, x ∉ A → τ₁ x = τ₂ x) →
          (A.filter (fun x => τ₁ x = true)).card = (A.filter (fun x => τ₂ x = true)).card →
          ν τ₁ = ν τ₂ := fun τ₁ τ₂ hAo hAc => by
        unfold ν
        have hBsame : B.filter (fun x => τ₁ x = true) = B.filter (fun x => τ₂ x = true) :=
          Finset.filter_congr fun x hx => by rw [hAo x (Finset.disjoint_right.mp hAB hx)]
        unfold symBlock
        rw [hBsame]; congr 1
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_bij (fun ω' _ => fun x => if x ∈ B then ω' x else τ₂ x) ?_ ?_ ?_ ?_
        · intro ω' hω'
          obtain ⟨_, hBc⟩ := (Finset.mem_filter.mp hω').2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => by simp [hx], ?_⟩
          have hbf : B.filter (fun x => (if x ∈ B then ω' x else τ₂ x) = true) =
              B.filter (fun x => ω' x = true) :=
            Finset.filter_congr fun x hx => by simp [hx]
          rw [hbf, hBc]
        · intro ω₁' hω₁' ω₂' hω₂' heq
          have ho₁ := (Finset.mem_filter.mp hω₁').2.1
          have ho₂ := (Finset.mem_filter.mp hω₂').2.1
          funext x
          by_cases hx : x ∈ B
          · have := congrFun heq x; simpa [hx] using this
          · rw [ho₁ x hx, ho₂ x hx]
        · intro ω'' hω''
          obtain ⟨hBo, hBc⟩ := (Finset.mem_filter.mp hω'').2
          refine ⟨fun x => if x ∈ B then ω'' x else τ₁ x,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => by simp [hx], ?_⟩, ?_⟩
          · have hbf : B.filter (fun x => (if x ∈ B then ω'' x else τ₁ x) = true) =
                B.filter (fun x => ω'' x = true) :=
              Finset.filter_congr fun x hx => by simp [hx]
            rw [hbf, hBc]
          · funext x; by_cases hx : x ∈ B; simp [hx]; simp [hx, hBo x hx]
        · intro ω' hω'
          have hBo := (Finset.mem_filter.mp hω').2.1
          have hA1 : A.filter (fun x => ω' x = true) = A.filter (fun x => τ₁ x = true) :=
            Finset.filter_congr fun x hx => by rw [hBo x (Finset.disjoint_left.mp hAB hx)]
          have hA2 : A.filter (fun x => (if x ∈ B then ω' x else τ₂ x) = true) =
              A.filter (fun x => τ₂ x = true) :=
            Finset.filter_congr fun x hx => by simp [Finset.disjoint_left.mp hAB hx]
          rw [hA1, hA2, hAc]; congr 1
          refine Finset.sum_congr rfl fun σ _ => ?_
          have hout' : (∀ x, x ∉ A → σ x = ω' x) ↔ (∀ x, x ∉ A → σ x = if x ∈ B then ω' x else τ₂ x) :=
            forall_congr' fun x => imp_congr_right fun hxA => by
              by_cases hxB : x ∈ B
              · simp [hxB]
              · simp [hxB, hBo x hxB, hAo x hxA]
          simp [hout']
      have hωm_A : (A.filter (fun x => ωm x = true)).card = (A.filter (fun x => ω₂ x = true)).card := by
        have hf : A.filter (fun x => ωm x = true) = A.filter (fun x => ω₁ x = true) :=
          Finset.filter_congr fun x hx => by simp [ωm, hx]
        rw [hf, hAcard]
      have hωm_B : (B.filter (fun x => ωm x = true)).card = (B.filter (fun x => ω₂ x = true)).card := by
        have hf : B.filter (fun x => ωm x = true) = B.filter (fun x => ω₂ x = true) :=
          Finset.filter_congr fun x hx => by simp [ωm, Finset.disjoint_right.mp hAB hx]
        rw [hf]
      have h1 : ν ω₁ = ν ωm := hν_B ω₁ ωm (fun x hxB => by
        by_cases hxA : x ∈ A
        · simp [ωm, hxA]
        · simp [ωm, hxA, hout x hxA hxB]) (by rw [hBcard, ← hωm_B])
      have h2 : ν ωm = ν ω₂ := hν_A ωm ω₂ (fun x hxA => by simp [ωm, hxA]) hωm_A
      exact h1.trans h2
    rw [← hM_eq (i + di) (j + dj)]
    have hchA : 0 < Nat.choose A.card (i + di) :=
      Nat.choose_pos (by dsimp only [di]; cases be <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
    have hchB : 0 < Nat.choose B.card (j + dj) :=
      Nat.choose_pos (by dsimp only [dj]; cases bf <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
    have hden_ne : (((Nat.choose A.card (i + di) : ℕ) : ℝ) * ((Nat.choose B.card (j + dj) : ℕ) : ℝ)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hchA.ne') (Nat.cast_ne_zero.mpr hchB.ne')
    rw [eq_div_iff hden_ne]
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
    have hpin_iff : ∀ ω : Fin n → Bool,
        ((ω e = be ∧ ω f = bf) ∧ (∀ x ∈ P_true, ω x = true) ∧ (∀ x ∈ P_false, ω x = false)) ↔
        (A.filter (fun x => ω x = true) = SA ∧ B.filter (fun x => ω x = true) = SB) := fun ω => by
      constructor
      · rintro ⟨⟨he, hf⟩, hT, hF⟩
        constructor
        · ext x; simp only [Finset.mem_filter]
          by_cases hxA : x ∈ A
          · by_cases hxe : x = e
            · subst hxe; simp only [hxA, true_and, SA]; cases be
              · simp [he]; exact fun h => (Finset.mem_erase.mp (hPA_sub h)).1 rfl
              · simp [he]
            · by_cases hxP : x ∈ PA
              · have hωx : ω x = true := hT x (Finset.mem_union_left _ hxP)
                simp only [hxA, true_and, hωx, SA]; cases be <;> simp [hxP]
              · have hxFA : x ∈ FA := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxe, hxA⟩, hxP⟩
                have hωx : ω x = false := hF x (Finset.mem_union_left _ hxFA)
                simp only [hxA, true_and, hωx, SA]; cases be <;> simp [hxe, hxP]
          · simp only [hxA, false_and, false_iff]; exact fun h => hxA (hSA_sub h)
        · ext x; simp only [Finset.mem_filter]
          by_cases hxB : x ∈ B
          · by_cases hxf : x = f
            · subst hxf; simp only [hxB, true_and, SB]; cases bf
              · simp [hf]; exact fun h => (Finset.mem_erase.mp (hPB_sub h)).1 rfl
              · simp [hf]
            · by_cases hxP : x ∈ PB
              · have hωx : ω x = true := hT x (Finset.mem_union_right _ hxP)
                simp only [hxB, true_and, hωx, SB]; cases bf <;> simp [hxP]
              · have hxFB : x ∈ FB := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxf, hxB⟩, hxP⟩
                have hωx : ω x = false := hF x (Finset.mem_union_right _ hxFB)
                simp only [hxB, true_and, hωx, SB]; cases bf <;> simp [hxf, hxP]
          · simp only [hxB, false_and, false_iff]; exact fun h => hxB (hSB_sub h)
      · rintro ⟨hAeq, hBeq⟩
        have hmemA : ∀ x ∈ A, ω x = true ↔ x ∈ SA := fun x hx => by rw [← hAeq]; simp [hx]
        have hmemB : ∀ x ∈ B, ω x = true ↔ x ∈ SB := fun x hx => by rw [← hBeq]; simp [hx]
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
        · intro x hx
          rcases Finset.mem_union.mp hx with hxA | hxB
          · exact (hmemA x (Finset.mem_of_mem_erase (hPA_sub hxA))).mpr (by dsimp only [SA]; cases be <;> simp [hxA])
          · exact (hmemB x (Finset.mem_of_mem_erase (hPB_sub hxB))).mpr (by dsimp only [SB]; cases bf <;> simp [hxB])
        · intro x hx
          rcases Finset.mem_union.mp hx with hxFA | hxFB
          · obtain ⟨hxAe, hxnP⟩ := Finset.mem_sdiff.mp hxFA
            obtain ⟨hxe, hxA⟩ := Finset.mem_erase.mp hxAe
            exact Bool.eq_false_iff.mpr fun ht => by
              have h2 := (hmemA x hxA).mp ht
              dsimp only [SA] at h2; cases be <;> simp [hxe, hxnP] at h2
          · obtain ⟨hxBf, hxnP⟩ := Finset.mem_sdiff.mp hxFB
            obtain ⟨hxf, hxB⟩ := Finset.mem_erase.mp hxBf
            exact Bool.eq_false_iff.mpr fun ht => by
              have h2 := (hmemB x hxB).mp ht
              dsimp only [SB] at h2; cases bf <;> simp [hxf, hxnP] at h2
    let sliceSum (TA TB : Finset (Fin n)) : ℝ :=
      ∑ ω : Fin n → Bool,
        if A.filter (fun x => ω x = true) = TA ∧ B.filter (fun x => ω x = true) = TB then
          allKTilted ν R α ω
        else 0
    have hpin_eq_slice : allKEntry (srPin ν P_true P_false) e f R α be bf = sliceSum SA SB := by
      unfold allKEntry sliceSum allKTilted
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h1 : ω e = be ∧ ω f = bf
      · by_cases h2 : (∀ x ∈ P_true, ω x = true) ∧ (∀ x ∈ P_false, ω x = false)
        · have h3 := (hpin_iff ω).mp ⟨h1, h2⟩
          have hsr : srPin ν P_true P_false ω = ν ω := by
            unfold srPin; exact ite_eq_left_iff.mpr fun hn => absurd h2 hn
          simp only [h1, h3, hsr]
        · have h3 : ¬ (A.filter (fun x => ω x = true) = SA ∧ B.filter (fun x => ω x = true) = SB) :=
            fun hc => h2 ((hpin_iff ω).mpr hc).2
          have hsr : srPin ν P_true P_false ω = 0 := by
            unfold srPin; exact ite_eq_right_iff.mpr fun hc => absurd hc h2
          simp only [h1, h3, hsr, zero_mul, ite_self, ↓reduceIte]
      · have h3 : ¬ (A.filter (fun x => ω x = true) = SA ∧ B.filter (fun x => ω x = true) = SB) :=
          fun hc => h1 ((hpin_iff ω).mpr hc).1
        simp only [h1, h3, ↓reduceIte]
    have hslice_eq : ∀ TA ∈ A.powersetCard (i + di), ∀ TB ∈ B.powersetCard (j + dj),
        sliceSum TA TB = sliceSum SA SB := fun TA hTA TB hTB => by
      obtain ⟨hTAA, hTAc⟩ := Finset.mem_powersetCard.mp hTA
      obtain ⟨hTBB, hTBc⟩ := Finset.mem_powersetCard.mp hTB
      unfold sliceSum allKTilted
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun ω _ => fun x => if x ∈ A then decide (x ∈ SA) else if x ∈ B then decide (x ∈ SB) else ω x) ?_ ?_ ?_ ?_
      · intro ω _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · ext x; simp only [Finset.mem_filter]
          by_cases hxA : x ∈ A
          · simp [hxA]
          · simp only [hxA, false_and, false_iff]; exact fun h => hxA (hSA_sub h)
        · ext x; simp only [Finset.mem_filter]
          by_cases hxB : x ∈ B
          · have hxA : x ∉ A := Finset.disjoint_right.mp hAB hxB
            simp [hxA, hxB]
          · simp only [hxB, false_and, false_iff]; exact fun h => hxB (hSB_sub h)
      · intro ω₁ hω₁ ω₂ hω₂ heq
        obtain ⟨hA₁, hB₁⟩ := (Finset.mem_filter.mp hω₁).2
        obtain ⟨hA₂, hB₂⟩ := (Finset.mem_filter.mp hω₂).2
        funext x
        by_cases hxA : x ∈ A
        · have h1 := Finset.ext_iff.mp (hA₁.trans hA₂.symm) x
          simp only [Finset.mem_filter, hxA, true_and] at h1
          cases hω₁x : ω₁ x <;> cases hω₂x : ω₂ x <;> simp_all
        · by_cases hxB : x ∈ B
          · have h1 := Finset.ext_iff.mp (hB₁.trans hB₂.symm) x
            simp only [Finset.mem_filter, hxB, true_and] at h1
            cases hω₁x : ω₁ x <;> cases hω₂x : ω₂ x <;> simp_all
          · have := congrFun heq x; simpa [hxA, hxB] using this
      · intro ω' hω'
        obtain ⟨hA', hB'⟩ := (Finset.mem_filter.mp hω').2
        refine ⟨fun x => if x ∈ A then decide (x ∈ TA) else if x ∈ B then decide (x ∈ TB) else ω' x,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · ext x; simp only [Finset.mem_filter]
          by_cases hxA : x ∈ A
          · simp [hxA]
          · simp only [hxA, false_and, false_iff]; exact fun h => hxA (hTAA h)
        · ext x; simp only [Finset.mem_filter]
          by_cases hxB : x ∈ B
          · have hxA : x ∉ A := Finset.disjoint_right.mp hAB hxB
            simp [hxA, hxB]
          · simp only [hxB, false_and, false_iff]; exact fun h => hxB (hTBB h)
        · funext x
          by_cases hxA : x ∈ A
          · have h1 := Finset.ext_iff.mp hA' x; simp only [Finset.mem_filter, hxA, true_and] at h1
            simp only [hxA, ↓reduceIte]; cases hω'x : ω' x <;> simp_all
          · by_cases hxB : x ∈ B
            · have h1 := Finset.ext_iff.mp hB' x; simp only [Finset.mem_filter, hxB, true_and] at h1
              simp only [hxA, hxB, ↓reduceIte]; cases hω'x : ω' x <;> simp_all
            · simp [hxA, hxB]
      · intro ω hω
        obtain ⟨hA, hB⟩ := (Finset.mem_filter.mp hω).2
        let ω' : Fin n → Bool := fun x => if x ∈ A then decide (x ∈ SA) else if x ∈ B then decide (x ∈ SB) else ω x
        have hν_eq : ν ω = ν ω' := hν_inv ω ω'
          (fun x hxA hxB => by simp [ω', hxA, hxB])
          (by
            have hA' : A.filter (fun x => ω' x = true) = SA := by
              ext x; simp only [Finset.mem_filter, ω']
              by_cases hxA : x ∈ A
              · simp [hxA]
              · simp only [hxA, false_and, false_iff]; exact fun h => hxA (hSA_sub h)
            rw [hA, hA', hTAc, hSA_card])
          (by
            have hB' : B.filter (fun x => ω' x = true) = SB := by
              ext x; simp only [Finset.mem_filter, ω']
              by_cases hxB : x ∈ B
              · simp [hxB, Finset.disjoint_right.mp hAB hxB]
              · simp only [hxB, false_and, false_iff]; exact fun h => hxB (hSB_sub h)
            rw [hB, hB', hTBc, hSB_card])
        have hprod : (∏ r : Fin k, if ∃ x ∈ R r, ω x = true then (1 : ℝ) else α r) =
            ∏ r : Fin k, if ∃ x ∈ R r, ω' x = true then (1 : ℝ) else α r := by
          refine Finset.prod_congr rfl fun r _ => ?_
          have hR : (∃ x ∈ R r, ω x = true) ↔ (∃ x ∈ R r, ω' x = true) :=
            exists_congr fun x => and_congr_right fun hx => by
              simp [ω', Finset.disjoint_right.mp (hAR r) hx, Finset.disjoint_right.mp (hBR r) hx]
          simp [hR]
        rw [hν_eq, hprod]
    have htot : allKMultiEntry ν A B R α (i + di) (j + dj) =
        ∑ TA ∈ A.powersetCard (i + di), ∑ TB ∈ B.powersetCard (j + dj), sliceSum TA TB := by
      unfold allKMultiEntry sliceSum
      have hswap : (∑ TA ∈ A.powersetCard (i + di), ∑ TB ∈ B.powersetCard (j + dj),
          ∑ ω : Fin n → Bool, if A.filter (fun x => ω x = true) = TA ∧ B.filter (fun x => ω x = true) = TB then
            allKTilted ν R α ω else 0) =
          ∑ ω : Fin n → Bool, ∑ TB ∈ B.powersetCard (j + dj), ∑ TA ∈ A.powersetCard (i + di),
            if A.filter (fun x => ω x = true) = TA ∧ B.filter (fun x => ω x = true) = TB then
              allKTilted ν R α ω else 0 := by
        calc _ = ∑ TA ∈ A.powersetCard (i + di), ∑ ω : Fin n → Bool, ∑ TB ∈ B.powersetCard (j + dj),
              if A.filter (fun x => ω x = true) = TA ∧ B.filter (fun x => ω x = true) = TB then
                allKTilted ν R α ω else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ ω : Fin n → Bool, ∑ TA ∈ A.powersetCard (i + di), ∑ TB ∈ B.powersetCard (j + dj),
              if A.filter (fun x => ω x = true) = TA ∧ B.filter (fun x => ω x = true) = TB then
                allKTilted ν R α ω else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : (A.filter (fun x => ω x = true)).card = i + di ∧ (B.filter (fun x => ω x = true)).card = j + dj
      · simp only [h, and_self, ↓reduceIte]
        rw [Finset.sum_eq_single (B.filter (fun x => ω x = true))]
        · rw [Finset.sum_eq_single (A.filter (fun x => ω x = true))]
          · simp
          · intro TA _ hne; simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, h.1⟩) hm
        · intro TB _ hne
          refine Finset.sum_eq_zero fun TA _ => by simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, h.2⟩) hm
      · simp only [h, ↓reduceIte]
        symm; refine Finset.sum_eq_zero fun TB hTB => Finset.sum_eq_zero fun TA hTA => ?_
        by_cases hc : A.filter (fun x => ω x = true) = TA ∧ B.filter (fun x => ω x = true) = TB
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
  have hL : allKMultiEntry μ A B R α i j /
        (((Nat.choose A.card i : ℕ) : ℝ) * ((Nat.choose B.card j : ℕ) : ℝ)) *
      (allKMultiEntry μ A B R α (i + 1) (j + 1) /
        (((Nat.choose A.card (i + 1) : ℕ) : ℝ) * ((Nat.choose B.card (j + 1) : ℕ) : ℝ))) =
      (allKMultiEntry μ A B R α i j * allKMultiEntry μ A B R α (i + 1) (j + 1)) /
        ((((Nat.choose A.card i : ℕ) : ℝ) * ((Nat.choose B.card j : ℕ) : ℝ)) *
        (((Nat.choose A.card (i + 1) : ℕ) : ℝ) * ((Nat.choose B.card (j + 1) : ℕ) : ℝ))) := by ring
  have hR : allKMultiEntry μ A B R α (i + 1) j /
        (((Nat.choose A.card (i + 1) : ℕ) : ℝ) * ((Nat.choose B.card j : ℕ) : ℝ)) *
      (allKMultiEntry μ A B R α i (j + 1) /
        (((Nat.choose A.card i : ℕ) : ℝ) * ((Nat.choose B.card (j + 1) : ℕ) : ℝ))) =
      (allKMultiEntry μ A B R α (i + 1) j * allKMultiEntry μ A B R α i (j + 1)) /
        ((((Nat.choose A.card i : ℕ) : ℝ) * ((Nat.choose B.card j : ℕ) : ℝ)) *
        (((Nat.choose A.card (i + 1) : ℕ) : ℝ) * ((Nat.choose B.card (j + 1) : ℕ) : ℝ))) := by ring
  rw [hL, hR, div_le_div_iff_of_pos_right hD_pos] at hpin
  exact hpin

private lemma rr2_box_of_pos_adjacent {M : ℕ → ℕ → ℝ} {a b : ℕ}
    (hpos : ∀ i ≤ a, ∀ j ≤ b, 0 < M i j)
    (hadj : ∀ i < a, ∀ j < b, M i j * M (i + 1) (j + 1) ≤ M (i + 1) j * M i (j + 1)) :
    ∀ i₁ i₂ j₁ j₂, i₁ ≤ i₂ → i₂ ≤ a → j₁ ≤ j₂ → j₂ ≤ b →
      M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁ := by
  have hcol : ∀ i₁ i₂ j, i₁ ≤ i₂ → i₂ ≤ a → j < b →
      M i₁ j * M i₂ (j + 1) ≤ M i₁ (j + 1) * M i₂ j := by
    intro i₁ i₂ j hi₁₂ hi₂ hj
    induction i₂ with
    | zero =>
        have : i₁ = 0 := by omega
        subst this; exact le_of_eq (by ring)
    | succ m ih =>
        rcases eq_or_lt_of_le hi₁₂ with rfl | hlt
        · exact le_of_eq (by ring)
        · have hm : i₁ ≤ m := by omega
          have h1 := ih hm (by omega)
          have h2 := hadj m (by omega) j hj
          have hpos_m : 0 < M m j * M m (j + 1) :=
            mul_pos (hpos m (by omega) j (by omega)) (hpos m (by omega) (j + 1) (by omega))
          have hmul : (M i₁ j * M m (j + 1)) * (M m j * M (m + 1) (j + 1)) ≤
              (M i₁ (j + 1) * M m j) * (M (m + 1) j * M m (j + 1)) :=
            mul_le_mul h1 h2
              (mul_nonneg (le_of_lt (hpos m (by omega) j (by omega))) (le_of_lt (hpos (m + 1) (by omega) (j + 1) (by omega))))
              (mul_nonneg (le_of_lt (hpos i₁ (by omega) (j + 1) (by omega))) (le_of_lt (hpos m (by omega) j (by omega))))
          nlinarith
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

/-- **MAIN THEOREM 1 — Multi-Probe All-Minor All-$k$ `PF₂` Cube for All Strongly Rayleigh Measures**:
For EVERY `n k : ℕ`, EVERY Strongly Rayleigh measure `μ : (Fin n → Bool) → ℝ`, EVERY disjoint probe
blocks `A, B : Finset (Fin n)`, EVERY `k` pairwise-disjoint blocks `R : Fin k → Finset (Fin n)`
disjoint from `A ∪ B` (with arbitrary background), and EVERY `α : Fin k → ℝ` with `α r ∈ [0, 1]`,
the `(A, B)` count-marginal table `allKMultiEntry μ A B R α` is `RR2` for all minors
`(i₁, j₁) < (i₂, j₂)`. -/
theorem stronglyRayleigh_all_k_pf2_multiProbe_rr2 {n k : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ)
    {A B : Finset (Fin n)} {R : Fin k → Finset (Fin n)}
    (hAB : Disjoint A B)
    (hAR : ∀ r : Fin k, Disjoint A (R r))
    (hBR : ∀ r : Fin k, Disjoint B (R r))
    (hdisjR : ∀ r s : Fin k, r ≠ s → Disjoint (R r) (R s))
    {α : Fin k → ℝ} (hα : ∀ r : Fin k, 0 ≤ α r ∧ α r ≤ 1) :
    RR2 (allKMultiEntry μ A B R α) := by
  intro i₁ i₂ j₁ j₂ hi₁₂ hj₁₂
  by_cases hgt : A.card < i₂ ∨ B.card < j₂
  · have hzero : allKMultiEntry μ A B R α i₂ j₂ = 0 := by
      unfold allKMultiEntry
      refine Finset.sum_eq_zero fun ω _ => ?_
      by_cases h : (A.filter (fun x => ω x = true)).card = i₂ ∧ (B.filter (fun x => ω x = true)).card = j₂
      · exfalso
        have hA := Finset.card_filter_le A (fun x => ω x = true)
        have hB := Finset.card_filter_le B (fun x => ω x = true)
        omega
      · simp [h]
    rw [hzero, mul_zero]
    have hnn : ∀ p q, 0 ≤ allKMultiEntry μ A B R α p q := fun p q => by
      unfold allKMultiEntry allKTilted
      refine Finset.sum_nonneg fun ω _ => ?_
      by_cases h : (A.filter (fun x => ω x = true)).card = p ∧ (B.filter (fun x => ω x = true)).card = q
      · simp only [h]
        exact mul_nonneg (hSR.1 ω) (Finset.prod_nonneg fun r _ => by split_ifs; exact zero_le_one; exact (hα r).1)
      · simp [h]
    exact mul_nonneg (hnn i₁ j₂) (hnn i₂ j₁)
  · push Not at hgt
    obtain ⟨hi₂, hj₂⟩ := hgt
    let μ_eps (ε : ℝ) : (Fin n → Bool) → ℝ := srFullPos n ε μ
    let α_eps (ε : ℝ) (r : Fin k) : ℝ := (1 - ε) * α r + ε / 2
    let Me (ε : ℝ) (p q : ℕ) : ℝ := allKMultiEntry (μ_eps ε) A B R (α_eps ε) p q
    have hcont_Me : ∀ p q, Continuous (fun ε : ℝ => Me ε p q) := fun p q => by
      unfold Me allKMultiEntry allKTilted
      refine cont_fsum Finset.univ _ fun ω _ => ?_
      by_cases h : (A.filter (fun x => ω x = true)).card = p ∧ (B.filter (fun x => ω x = true)).card = q
      · simp only [h]
        refine (continuous_srFullPos μ ω).mul (cont_fprod Finset.univ _ fun r _ => ?_)
        by_cases hr : ∃ x ∈ R r, ω x = true
        · simp only [hr, ↓reduceIte]; exact continuous_const
        · simp only [hr, ↓reduceIte]; dsimp only [α_eps]; fun_prop
      · simp only [h, ↓reduceIte]; exact continuous_const
    have hMe0 : ∀ p q, Me 0 p q = allKMultiEntry μ A B R α p q := fun p q => by
      unfold Me allKMultiEntry allKTilted μ_eps α_eps
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp [srFullPos_zero]
    have htend : ∀ p q, Tendsto (fun m : ℕ => Me ((1 : ℝ) / ((m : ℝ) + 2)) p q)
        atTop (𝓝 (allKMultiEntry μ A B R α p q)) := fun p q => by
      rw [← hMe0 p q]
      have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
        have heq : (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) =
            (fun m : ℕ => (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)) := funext fun m => by push_cast; ring
        rw [heq]
        exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      exact ((hcont_Me p q).tendsto 0).comp h0
    refine le_of_tendsto_of_tendsto
      ((htend i₁ j₁).mul (htend i₂ j₂))
      ((htend i₁ j₂).mul (htend i₂ j₁))
      (Filter.Eventually.of_forall fun m => ?_)
    set ε : ℝ := (1 : ℝ) / ((m : ℝ) + 2)
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := by
      dsimp only [ε]; rw [div_lt_one (by positivity)]; linarith
    have hαe_pos : ∀ r : Fin k, 0 < α_eps ε r := fun r => by
      dsimp only [α_eps]; have := (hα r).1; nlinarith
    have hαe_le : ∀ r : Fin k, α_eps ε r ≤ 1 := fun r => by
      dsimp only [α_eps]; have := (hα r).2; nlinarith
    obtain ⟨hSR_e, hpos_e⟩ := isStronglyRayleigh_srFullPos hSR hε0
    have hMe_pos : ∀ p ≤ A.card, ∀ q ≤ B.card, 0 < Me ε p q := fun p hp q hq => by
      obtain ⟨SA, hSA_sub, hSA_card⟩ := Finset.exists_subset_card_eq hp
      obtain ⟨SB, hSB_sub, hSB_card⟩ := Finset.exists_subset_card_eq hq
      let ω₀ : Fin n → Bool := fun x => decide (x ∈ SA ∪ SB)
      unfold Me allKMultiEntry allKTilted
      refine Finset.sum_pos' (fun ω _ => by
        by_cases h : (A.filter (fun x => ω x = true)).card = p ∧ (B.filter (fun x => ω x = true)).card = q
        · simp only [h]
          exact mul_nonneg (le_of_lt (hpos_e ω))
            (Finset.prod_nonneg fun r _ => by split_ifs; exact zero_le_one; exact le_of_lt (hαe_pos r))
        · simp [h])
        ⟨ω₀, Finset.mem_univ ω₀, ?_⟩
      have hA0 : A.filter (fun x => ω₀ x = true) = SA := by
        ext x; simp only [Finset.mem_filter, ω₀, decide_eq_true_eq, Finset.mem_union]
        constructor
        · rintro ⟨hxA, hxSA | hxSB⟩
          · exact hxSA
          · exact absurd (hSB_sub hxSB) (Finset.disjoint_left.mp hAB hxA)
        · intro hxSA; exact ⟨hSA_sub hxSA, Or.inl hxSA⟩
      have hB0 : B.filter (fun x => ω₀ x = true) = SB := by
        ext x; simp only [Finset.mem_filter, ω₀, decide_eq_true_eq, Finset.mem_union]
        constructor
        · rintro ⟨hxB, hxSA | hxSB⟩
          · exact absurd (hSA_sub hxSA) (Finset.disjoint_right.mp hAB hxB)
          · exact hxSB
        · intro hxSB; exact ⟨hSB_sub hxSB, Or.inr hxSB⟩
      simp only [hA0, hB0, hSA_card, hSB_card, and_self, ↓reduceIte]
      exact mul_pos (hpos_e ω₀)
        (Finset.prod_pos fun r _ => by split_ifs; exact zero_lt_one; exact hαe_pos r)
    have hadj : ∀ p < A.card, ∀ q < B.card,
        Me ε p q * Me ε (p + 1) (q + 1) ≤ Me ε (p + 1) q * Me ε p (q + 1) := fun p hp q hq =>
      allKMultiEntry_adjacent_of_pos hSR_e hpos_e hAB hAR hBR hdisjR
        (fun r => ⟨le_of_lt (hαe_pos r), hαe_le r⟩) hp hq
    exact rr2_box_of_pos_adjacent hMe_pos hadj i₁ i₂ j₁ j₂ hi₁₂ hi₂ hj₁₂ hj₂

/-- **COROLLARY — All-$k$ Goldman's Conjecture for Multi-Element Probe Blocks and All Higher Minors**:
Conditioning any Strongly Rayleigh measure on `k` simultaneous lower-cutoff events
`∀ r : Fin k, |ω ∩ R r| ≥ 1` makes the `(A, B)` count-marginal table `RR2` for all `(i₁, j₁) < (i₂, j₂)`. -/
theorem stronglyRayleigh_goldman_all_k_multiProbe_rr2 {n k : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ)
    {A B : Finset (Fin n)} {R : Fin k → Finset (Fin n)}
    (hAB : Disjoint A B)
    (hAR : ∀ r : Fin k, Disjoint A (R r))
    (hBR : ∀ r : Fin k, Disjoint B (R r))
    (hdisjR : ∀ r s : Fin k, r ≠ s → Disjoint (R r) (R s)) :
    RR2 (allKMultiEntry μ A B R (fun _ => 0)) :=
  stronglyRayleigh_all_k_pf2_multiProbe_rr2 hSR hAB hAR hBR hdisjR (fun _ => ⟨le_rfl, zero_le_one⟩)

/-! ### Part 3: Unconditional All-$k$ Multi-Probe Monotone Negative Covariance -/

/-- **MAIN THEOREM 2 — Unconditional All-$k$ Multi-Probe `PF₂` Negative Covariance for All SR Measures**:
For EVERY `n k : ℕ`, EVERY Strongly Rayleigh measure `μ : (Fin n → Bool) → ℝ`, EVERY disjoint
probe blocks `A, B : Finset (Fin n)`, EVERY `k` pairwise-disjoint blocks `R : Fin k → Finset (Fin n)`
disjoint from `A ∪ B`, EVERY `α : Fin k → ℝ` with `α r ∈ [0, 1]`, and EVERY pair of monotone
increasing functions `f, g : ℕ → ℝ`,
`E[f(|ω ∩ A|) g(|ω ∩ B|)] * Z ≤ E[f(|ω ∩ A|)] * E[g(|ω ∩ B|)]` under `allKTilted μ R α`. -/
theorem stronglyRayleigh_all_k_pf2_negCov {n k : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ)
    {A B : Finset (Fin n)} {R : Fin k → Finset (Fin n)}
    (hAB : Disjoint A B)
    (hAR : ∀ r : Fin k, Disjoint A (R r))
    (hBR : ∀ r : Fin k, Disjoint B (R r))
    (hdisjR : ∀ r s : Fin k, r ≠ s → Disjoint (R r) (R s))
    {α : Fin k → ℝ} (hα : ∀ r : Fin k, 0 ≤ α r ∧ α r ≤ 1)
    {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g) :
    let μw := allKTilted μ R α
    (∑ ω : Fin n → Bool, μw ω * f (A.filter (fun x => ω x = true)).card *
        g (B.filter (fun x => ω x = true)).card) *
      (∑ ω : Fin n → Bool, μw ω) ≤
    (∑ ω : Fin n → Bool, μw ω * f (A.filter (fun x => ω x = true)).card) *
      (∑ ω : Fin n → Bool, μw ω * g (B.filter (fun x => ω x = true)).card) := by
  intro μw
  let M := allKMultiEntry μ A B R α
  have hRR2 : RR2 M := stronglyRayleigh_all_k_pf2_multiProbe_rr2 hSR hAB hAR hBR hdisjR hα
  have hcov := negCov_of_rr2_table hRR2 A.card B.card hf hg
  have hpart : ∀ (h : ℕ → ℕ → ℝ),
      (∑ i ∈ Finset.range (A.card + 1), ∑ j ∈ Finset.range (B.card + 1), M i j * h i j) =
      ∑ ω : Fin n → Bool, μw ω * h (A.filter (fun x => ω x = true)).card
        (B.filter (fun x => ω x = true)).card := fun h => by
    unfold M allKMultiEntry
    have hpush : ∀ i j,
        (∑ ω : Fin n → Bool,
          if (A.filter (fun x => ω x = true)).card = i ∧ (B.filter (fun x => ω x = true)).card = j then
            allKTilted μ R α ω else 0) * h i j =
        ∑ ω : Fin n → Bool,
          if (A.filter (fun x => ω x = true)).card = i ∧ (B.filter (fun x => ω x = true)).card = j then
            allKTilted μ R α ω * h i j else 0 := fun i j => by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω _ => by
        by_cases hc : (A.filter (fun x => ω x = true)).card = i ∧ (B.filter (fun x => ω x = true)).card = j
        · simp [hc]
        · simp [hc]
    simp_rw [hpush]
    dsimp only [μw]
    calc (∑ i ∈ Finset.range (A.card + 1), ∑ j ∈ Finset.range (B.card + 1), ∑ ω : Fin n → Bool,
            if (A.filter (fun x => ω x = true)).card = i ∧ (B.filter (fun x => ω x = true)).card = j then
              μw ω * h i j else 0)
        = ∑ i ∈ Finset.range (A.card + 1), ∑ ω : Fin n → Bool, ∑ j ∈ Finset.range (B.card + 1),
            if (A.filter (fun x => ω x = true)).card = i ∧ (B.filter (fun x => ω x = true)).card = j then
              μw ω * h i j else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ ω : Fin n → Bool, ∑ i ∈ Finset.range (A.card + 1), ∑ j ∈ Finset.range (B.card + 1),
            if (A.filter (fun x => ω x = true)).card = i ∧ (B.filter (fun x => ω x = true)).card = j then
              μw ω * h i j else 0 := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.sum_eq_single (A.filter (fun x => ω x = true)).card]
          · rw [Finset.sum_eq_single (B.filter (fun x => ω x = true)).card]
            · simp [μw]
            · intro j _ hne; simp [Ne.symm hne]
            · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _))) hm
          · intro i _ hne
            refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _))) hm
  have hfg := hpart (fun i j => f i * g j)
  have h1 := hpart (fun _ _ => 1)
  have hf' := hpart (fun i _ => f i)
  have hg' := hpart (fun _ j => g j)
  simp only [mul_one, ← mul_assoc] at hfg h1 hf' hg'
  rw [← hfg, ← h1, ← hf', ← hg']
  exact hcov

/-- **COROLLARY — All-$k$ Goldman's Conjecture Multi-Probe Negative Association for All SR Measures**:
Conditioning any Strongly Rayleigh measure on `k` simultaneous non-Pólya–Schur events
`∀ r : Fin k, |ω ∩ R r| ≥ 1` preserves negative covariance between `f(|ω ∩ A|)` and `g(|ω ∩ B|)`
for every pair of monotone functions `f, g : ℕ → ℝ`. -/
theorem stronglyRayleigh_goldman_all_k_negCov {n k : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ)
    {A B : Finset (Fin n)} {R : Fin k → Finset (Fin n)}
    (hAB : Disjoint A B)
    (hAR : ∀ r : Fin k, Disjoint A (R r))
    (hBR : ∀ r : Fin k, Disjoint B (R r))
    (hdisjR : ∀ r s : Fin k, r ≠ s → Disjoint (R r) (R s))
    {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g) :
    let μw := allKTilted μ R (fun _ => 0)
    (∑ ω : Fin n → Bool, μw ω * f (A.filter (fun x => ω x = true)).card *
        g (B.filter (fun x => ω x = true)).card) *
      (∑ ω : Fin n → Bool, μw ω) ≤
    (∑ ω : Fin n → Bool, μw ω * f (A.filter (fun x => ω x = true)).card) *
      (∑ ω : Fin n → Bool, μw ω * g (B.filter (fun x => ω x = true)).card) :=
  stronglyRayleigh_all_k_pf2_negCov hSR hAB hAR hBR hdisjR (fun _ => ⟨le_rfl, zero_le_one⟩) hf hg

end IntervalUrns.StronglyRayleighGoldmanAllKMultiProbe
