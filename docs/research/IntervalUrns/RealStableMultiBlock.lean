module

public import research.IntervalUrns.BoldAdvances
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

@[expose] public section

open scoped BigOperators

noncomputable section

namespace IntervalUrns.RealStableMultiBlock

open IntervalUrns IntervalUrns.Conjectures IntervalUrns.CoupConjectures IntervalUrns.BoldAdvances

/-!
# Multi-Block (`n ≥ 4`) Real-Stable Generalization of Chan's Question 7.1

This module advances the Strongly Rayleigh / homogeneous real-stable generalization of
Chan's Question 7.1 to **arbitrary `n ≥ 4` blocks** (zero `sorry`, zero custom axioms):

1. **Multi-block real-stability closure (`realStable_scale`, `realStable_merge`)**:
   Positive variable scaling (`z_j ↦ c_j z_j`, `c_j > 0`) and diagonal specialization
   (merging arbitrary blocks via `f : Fin n → Fin m`) preserve `RealStable` for all `d, n, m`.

2. **All-`n`, all-`d` merged 2-block `RR2` (`realStable_merged_rr2`)**:
   For any `n ≥ 2`, any degree `d`, any positive homogeneous real-stable tensor `T : SymTensor d n`,
   and any positive external fields `c : Fin n → ℝ`, merging all blocks other than `(u, v)` yields
   a globally `RR2` 2-block marginal table on `(u, v)`.

3. **Theorem 1 (`realStable_deg2_tilted_cna`) — All-`n` Degree-2 Homogeneous Real-Stable
   Interval-Report & `Ordered`-Tilt CNA**:
   For **every** `n ≥ 2` (including `n ≥ 4`), every positive degree-2 homogeneous real-stable
   tensor `T : SymTensor 2 n`, and **every** product of nonnegative `Ordered` weights
   `w : Fin n → ℕ → ℝ`, the tilted count law satisfies full negative association (`negCovCounts`)
   and hence full interval-report conditional negative association!

4. **Theorem 2 (`realStable_deg2_ptolemy`) — 4-Block Degree-2 Ptolemy / Plücker Inequality**:
   For every positive degree-2 homogeneous real-stable tensor `T : SymTensor 2 n` and any
   four distinct blocks `u, v, r, s : Fin n`:
   `λ * c_{u,v} * c_{r,s} ≤ (λ * c_{u,r} + c_{u,s}) * (λ * c_{v,r} + c_{v,s})` for all `λ > 0`.

5. **Theorem 3 (`realStable_deg3_upper_cutoff_rr2`) — All-`n` Degree-3 Real-Stable `RR2`
   Beyond Real-Stability Preservers**:
   For every `n ≥ 2`, every positive degree-3 homogeneous real-stable tensor `T : SymTensor 3 n`,
   arbitrary positive external fields `c : Fin n → ℝ`, and arbitrary non-real-stability-preserving
   upper cutoffs `w_r(0) = 1, w_r(1) = c_r, w_r(2) = c_r², w_r(3) = β_r * c_r³` with `β_r ∈ [0, 1]`
   (including the interval cutoff `B_r ≤ 2` whose Borcea–Brändén symbol `1 + 3z + 3z²` has
   complex roots!), the tilted 2-block marginal table on every pair `(u, v)` is globally `RR2`.
-/

/-! ## Part 1: Positive Scaling and Diagonal Specialization (Block Merging) -/

/-- Positive variable scaling of a symmetric `d`-tensor: `(scaleTensor c T)(z) = T(c * z)`. -/
def scaleTensor {d n : ℕ} (c : Fin n → ℝ) (T : SymTensor d n) : SymTensor d n where
  coeff a := T.coeff a * ∏ r : Fin d, c (a r)
  symm a σ := by
    rw [T.symm a σ]
    congr 1
    exact Fintype.prod_equiv σ _ _ (fun _ => rfl)

lemma evalC_scaleTensor {d n : ℕ} (c : Fin n → ℝ) (T : SymTensor d n) (z : Fin n → ℂ) :
    evalC (scaleTensor c T) z = evalC T (fun j => (c j : ℂ) * z j) := by
  unfold evalC scaleTensor
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Complex.ofReal_mul, Complex.ofReal_prod, Finset.prod_mul_distrib]
  ring

lemma realStable_scaleTensor {d n : ℕ} (c : Fin n → ℝ) (hc : ∀ j, 0 < c j)
    (T : SymTensor d n) (hRS : RealStable T) :
    RealStable (scaleTensor c T) := by
  intro z hz
  rw [evalC_scaleTensor]
  refine hRS (fun j => (c j : ℂ) * z j) (fun j => ?_)
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  exact mul_pos (hc j) (hz j)

lemma scaleTensor_pos {d n : ℕ} (c : Fin n → ℝ) (hc : ∀ j, 0 < c j)
    (T : SymTensor d n) (hpos : ∀ a, 0 < T.coeff a) :
    ∀ a, 0 < (scaleTensor c T).coeff a :=
  fun a => mul_pos (hpos a) (Finset.prod_pos fun r _ => hc (a r))

/-- Diagonal specialization / block merging along a map `φ : Fin n → Fin m`:
    `(mergeTensor φ T)(z) = T(z ∘ φ)`. -/
def mergeTensor {d n m : ℕ} (φ : Fin n → Fin m) (T : SymTensor d n) : SymTensor d m where
  coeff b := ∑ a : Fin d → Fin n, if (φ ∘ a) = b then T.coeff a else 0
  symm b σ := by
    let e : (Fin d → Fin n) ≃ (Fin d → Fin n) :=
      { toFun := fun a => a ∘ σ
        invFun := fun a => a ∘ σ.symm
        left_inv := fun a => by funext r; simp
        right_inv := fun a => by funext r; simp }
    refine (Fintype.sum_equiv e _ _ fun a => ?_).symm
    have hiff : φ ∘ (a ∘ σ) = b ∘ σ ↔ φ ∘ a = b := by
      constructor
      · intro h; funext r
        have hr := congrFun h (σ.symm r)
        simpa [Function.comp_apply] using hr
      · intro h; funext r
        simpa [Function.comp_apply] using congrFun h (σ r)
    simp only [e, Equiv.coe_fn_mk, hiff, T.symm]

lemma evalC_mergeTensor {d n m : ℕ} (φ : Fin n → Fin m) (T : SymTensor d n) (z : Fin m → ℂ) :
    evalC (mergeTensor φ T) z = evalC T (z ∘ φ) := by
  unfold evalC mergeTensor
  simp_rw [Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (φ ∘ a)]
  · simp [Function.comp_apply]
  · intro b _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma realStable_mergeTensor {d n m : ℕ} (φ : Fin n → Fin m) (T : SymTensor d n)
    (hRS : RealStable T) : RealStable (mergeTensor φ T) := by
  intro z hz
  rw [evalC_mergeTensor]
  exact hRS (z ∘ φ) (fun j => hz (φ j))

lemma mergeTensor_pos {d n m : ℕ} (φ : Fin n → Fin m) (hsurj : Function.Surjective φ)
    (T : SymTensor d n) (hpos : ∀ a, 0 < T.coeff a) :
    ∀ b, 0 < (mergeTensor φ T).coeff b := by
  intro b
  have hlift : ∃ a : Fin d → Fin n, φ ∘ a = b := by
    choose g hg using hsurj
    exact ⟨fun r => g (b r), funext fun r => hg (b r)⟩
  obtain ⟨a₀, ha₀⟩ := hlift
  unfold mergeTensor
  refine Finset.sum_pos' (fun a _ => by split_ifs; exact le_of_lt (hpos a); exact le_refl 0)
    ⟨a₀, Finset.mem_univ _, by rw [if_pos ha₀]; exact hpos a₀⟩

/-- Merging all blocks except `u, v` into block `2 : Fin 3`. -/
def mergePairMap {n : ℕ} (u v : Fin n) (j : Fin n) : Fin 3 :=
  if j = u then 0 else if j = v then 1 else 2

lemma mergePairMap_surjective {n : ℕ} (u v : Fin n) (huv : u ≠ v) (hn : 3 ≤ n) :
    Function.Surjective (mergePairMap u v) := by
  intro k
  fin_cases k
  · exact ⟨u, by simp [mergePairMap]⟩
  · exact ⟨v, by simp [mergePairMap, Ne.symm huv]⟩
  · have hex : ∃ r : Fin n, r ≠ u ∧ r ≠ v := by
      have hcard : (Finset.univ.erase u |>.erase v).card ≥ 1 := by
        have h1 : (Finset.univ.erase u : Finset (Fin n)).card = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
        have h2 : ((Finset.univ.erase u).erase v).card = n - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩), h1]
          omega
        omega
      obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase u).erase v).card)
      exact ⟨r, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr), Finset.ne_of_mem_erase hr⟩
    obtain ⟨r, hru, hrv⟩ := hex
    exact ⟨r, by simp [mergePairMap, hru, hrv]⟩

/-- Count law of `mergeTensor (mergePairMap u v) T` at `![i, j, d - i - j]` equals the
    2-block marginal sum of `tensorCountLaw T` on `(u, v)`. -/
lemma tensorCountLaw_mergePair {d n : ℕ} (u v : Fin n) (huv : u ≠ v)
    (T : SymTensor d n) (i j : ℕ) :
    (if i + j ≤ d then tensorCountLaw (mergeTensor (mergePairMap u v) T) ![i, j, d - i - j] else 0) =
    ∑ x ∈ validCounts d n, if x u = i ∧ x v = j then tensorCountLaw T x else 0 := by
  have hsum_occ : ∀ {m : ℕ} (a : Fin d → Fin m), ∑ r : Fin m, occupancy a r = d := by
    intro m a; unfold occupancy
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]; simp
  have hocc_merge : ∀ a : Fin d → Fin n,
      occupancy (mergePairMap u v ∘ a) 0 = occupancy a u ∧
      occupancy (mergePairMap u v ∘ a) 1 = occupancy a v := by
    intro a
    constructor
    · unfold occupancy; congr 1; ext r
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Function.comp_apply, mergePairMap]
      by_cases h1 : a r = u <;> by_cases h2 : a r = v <;> simp [h1, h2]
    · unfold occupancy; congr 1; ext r
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Function.comp_apply, mergePairMap]
      by_cases h1 : a r = u <;> by_cases h2 : a r = v <;> simp [h1, h2, huv, huv.symm]
  have hrhs_eq : (∑ x ∈ validCounts d n, if x u = i ∧ x v = j then tensorCountLaw T x else 0) =
      ∑ a : Fin d → Fin n, if occupancy a u = i ∧ occupancy a v = j then T.coeff a else 0 := by
    unfold tensorCountLaw
    have hpush : ∀ x : Counts n,
        (if x u = i ∧ x v = j then ∑ a : Fin d → Fin n, if occupancy a = x then T.coeff a else 0 else 0) =
        ∑ a : Fin d → Fin n, if x u = i ∧ x v = j ∧ occupancy a = x then T.coeff a else 0 := by
      intro x; by_cases h : x u = i ∧ x v = j
      · rw [if_pos h]; refine Finset.sum_congr rfl fun a _ => by simp [h]
      · rw [if_neg h]; symm; exact Finset.sum_eq_zero fun a _ => by
          by_cases ha : occupancy a = x <;> simp [h, ha]
    simp_rw [hpush]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (occupancy a)]
    · by_cases h : occupancy a u = i ∧ occupancy a v = j <;> simp [h]
    · intro x _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (occupancy_mem_validCounts a) h
  rw [hrhs_eq]
  by_cases hij : i + j ≤ d
  · rw [if_pos hij]
    unfold tensorCountLaw mergeTensor
    have hpush : ∀ b : Fin d → Fin 3,
        (if occupancy b = ![i, j, d - i - j] then
          ∑ a : Fin d → Fin n, if mergePairMap u v ∘ a = b then T.coeff a else 0 else 0) =
        ∑ a : Fin d → Fin n, if occupancy b = ![i, j, d - i - j] ∧ mergePairMap u v ∘ a = b then T.coeff a else 0 := by
      intro b; by_cases h : occupancy b = ![i, j, d - i - j]
      · rw [if_pos h]; refine Finset.sum_congr rfl fun a _ => by simp [h]
      · rw [if_neg h]; symm; exact Finset.sum_eq_zero fun a _ => by simp [h]
    simp_rw [hpush]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (mergePairMap u v ∘ a)]
    · have hiff : occupancy (mergePairMap u v ∘ a) = ![i, j, d - i - j] ↔
          occupancy a u = i ∧ occupancy a v = j := by
        have htot : occupancy (mergePairMap u v ∘ a) 0 + occupancy (mergePairMap u v ∘ a) 1 +
            occupancy (mergePairMap u v ∘ a) 2 = d := by
          have h := hsum_occ (mergePairMap u v ∘ a)
          simpa [Fin.sum_univ_three, add_assoc] using h
        constructor
        · intro h
          have h0 : occupancy (mergePairMap u v ∘ a) 0 = i := by simpa using congrFun h 0
          have h1 : occupancy (mergePairMap u v ∘ a) 1 = j := by simpa using congrFun h 1
          exact ⟨(hocc_merge a).1 ▸ h0, (hocc_merge a).2 ▸ h1⟩
        · rintro ⟨hu, hv⟩
          have h0 : occupancy (mergePairMap u v ∘ a) 0 = i := (hocc_merge a).1.trans hu
          have h1 : occupancy (mergePairMap u v ∘ a) 1 = j := (hocc_merge a).2.trans hv
          funext k; fin_cases k
          · exact h0
          · exact h1
          · change occupancy (mergePairMap u v ∘ a) 2 = d - i - j; omega
      simp [hiff]
    · intro b _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hij]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg]
    rintro ⟨hu, hv⟩
    have hle : occupancy a u + occupancy a v ≤ d := by
      have htot := hsum_occ a
      have hsub : ({u, v} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hle' := Finset.sum_le_sum_of_subset (f := fun r => occupancy a r) hsub
      rw [Finset.sum_pair huv, htot] at hle'
      exact hle'
    omega

/-- **All-`n`, All-`d` Merged Real-Stable `RR2` (`realStable_merged_rr2`)**:
For any `n ≥ 3`, any degree `d`, any positive homogeneous real-stable tensor `T : SymTensor d n`,
and any positive external fields `c : Fin n → ℝ`, the 2-block marginal table on any distinct
pair `(u, v)` is globally `RR2`. -/
theorem realStable_merged_rr2 {d n : ℕ} (hn : 3 ≤ n) (T : SymTensor d n)
    (hpos : ∀ a, 0 < T.coeff a) (hRS : RealStable T)
    (c : Fin n → ℝ) (hc : ∀ j, 0 < c j) (u v : Fin n) (huv : u ≠ v) :
    RR2 (fun i j => ∑ x ∈ validCounts d n,
      if x u = i ∧ x v = j then tensorCountLaw (scaleTensor c T) x else 0) := by
  let Ts := scaleTensor c T
  let Tm := mergeTensor (mergePairMap u v) Ts
  have hpos_m : ∀ b, 0 < Tm.coeff b :=
    mergeTensor_pos (mergePairMap u v) (mergePairMap_surjective u v huv hn) Ts
      (scaleTensor_pos c hc T hpos)
  have hRS_m : RealStable Tm :=
    realStable_mergeTensor (mergePairMap u v) Ts (realStable_scaleTensor c hc T hRS)
  have hrr2 := realStable3_global_rr2 Tm hpos_m hRS_m
  intro i₁ i₂ j₁ j₂ hi hj
  dsimp only
  rw [← tensorCountLaw_mergePair u v huv Ts, ← tensorCountLaw_mergePair u v huv Ts,
      ← tensorCountLaw_mergePair u v huv Ts, ← tensorCountLaw_mergePair u v huv Ts]
  exact hrr2 i₁ i₂ j₁ j₂ hi hj

/-- Scaling a tensor multiplies its count law by `∏ j, c j ^ (x j)`. -/
lemma tensorCountLaw_scaleTensor {d n : ℕ} (c : Fin n → ℝ) (T : SymTensor d n) (x : Counts n) :
    tensorCountLaw (scaleTensor c T) x = tensorCountLaw T x * ∏ j : Fin n, (c j) ^ (x j) := by
  unfold tensorCountLaw scaleTensor
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : occupancy a = x
  · rw [if_pos h, if_pos h]
    congr 1
    have hprod : (∏ r : Fin d, c (a r)) = ∏ j : Fin n, (c j) ^ (occupancy a j) := by
      have hpart : (Finset.univ : Finset (Fin d)) =
          Finset.univ.biUnion (fun j : Fin n => Finset.univ.filter (fun r => a r = j)) := by
        ext r; simp
      conv_lhs => rw [hpart]
      rw [Finset.prod_biUnion (fun j₁ _ j₂ _ hne => by
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]; intro r hr1 hr2
        simp only [Finset.mem_filter] at hr1 hr2
        exact hne (hr1.2.symm.trans hr2.2))]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hconst : (∏ r ∈ Finset.univ.filter (fun r : Fin d => a r = j), c (a r)) =
          ∏ _r ∈ Finset.univ.filter (fun r : Fin d => a r = j), c j :=
        Finset.prod_congr rfl fun r hr => by simp only [Finset.mem_filter] at hr; rw [hr.2]
      rw [hconst, Finset.prod_const, occupancy]
    show T.coeff a * ∏ r : Fin d, c (a r) = T.coeff a * ∏ j : Fin n, (c j) ^ (x j)
    rw [hprod, h]
  · simp [h]

/-! ## Part 2: Theorem 1 — All-`n` Degree-2 Homogeneous Real-Stable Interval-Report CNA -/

/-- For a degree-2 count law on `Fin n` with positive real-stable tensor `T`,
    any product of nonnegative `Ordered` weights `w` produces a globally `RR2` 2-block marginal
    table on every pair `u ≠ v`! -/
theorem realStable_deg2_tilted_rr2 {n : ℕ} (T : SymTensor 2 n)
    (hpos : ∀ a, 0 < T.coeff a) (hRS : RealStable T)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hwo : ∀ j, Ordered (w j))
    (u v : Fin n) (huv : u ≠ v) :
    RR2 (fun i j => ∑ x ∈ validCounts 2 n,
      if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0) := by
  let M : ℕ → ℕ → ℝ := fun i j => ∑ x ∈ validCounts 2 n,
    if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0
  have hMnn : ∀ i j, 0 ≤ M i j := by
    intro i j; refine Finset.sum_nonneg fun x _ => ?_
    split_ifs
    · refine mul_nonneg (Finset.sum_nonneg fun a _ => ?_) (Finset.prod_nonneg fun r _ => hw0 r _)
      split_ifs; exact le_of_lt (hpos a); exact le_refl 0
    · exact le_refl 0
  have hMzero : ∀ i j, 2 < i + j → M i j = 0 := by
    intro i j hij
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [if_neg]; rintro ⟨hxu, hxv⟩
    have htot : ∑ r : Fin n, x r = 2 := mem_validCounts.mp hx
    have hle : x u + x v ≤ 2 := by
      have h1 := Finset.sum_le_sum_of_subset (f := x) (Finset.subset_univ ({u, v} : Finset (Fin n)))
      rw [Finset.sum_pair huv, htot] at h1; exact h1
    omega
  intro i₁ i₂ j₁ j₂ hi hj
  change M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁
  by_cases heq : i₁ = i₂ ∨ j₁ = j₂
  · rcases heq with rfl | rfl <;> linarith
  by_cases hgt : 2 < i₂ + j₂
  · rw [hMzero i₂ j₂ hgt, mul_zero]; exact mul_nonneg (hMnn _ _) (hMnn _ _)
  · -- Since i₁ < i₂, j₁ < j₂, and i₂ + j₂ ≤ 2, we MUST have i₁ = 0, j₁ = 0, i₂ = 1, j₂ = 1!
    have h01 : i₁ = 0 ∧ j₁ = 0 ∧ i₂ = 1 ∧ j₂ = 1 := by omega
    rcases h01 with ⟨rfl, rfl, rfl, rfl⟩
    -- Case split: n = 2 vs n ≥ 3
    by_cases hn3 : 3 ≤ n
    · -- Case split: does every r ∉ {u, v} have w r 0 > 0?
      by_cases hall0 : ∀ r : Fin n, r ≠ u → r ≠ v → 0 < w r 0
      · -- Rescale by c_ε(r) = if r = u ∨ r = v then 1 else max ε (w r 1 / w r 0)
        -- For every ε > 0, let P_ε = ∏_{r ∉ {u, v}} w r 0 > 0.
        let rest : Finset (Fin n) := (Finset.univ.erase u).erase v
        have hrest_mem : ∀ r, r ∈ rest ↔ r ≠ u ∧ r ≠ v := by
          intro r; simp [rest, and_comm]
        let P₀ : ℝ := ∏ r ∈ rest, w r 0
        have hP₀_pos : 0 < P₀ := Finset.prod_pos fun r hr => hall0 r ((hrest_mem r).mp hr).1 ((hrest_mem r).mp hr).2
        -- Define the base (ε = 0) ratio c0 r = w r 1 / w r 0 for r ∈ rest
        let c0 : Fin n → ℝ := fun r => if r = u ∨ r = v then 1 else w r 1 / w r 0
        -- Key bound: for every x ∈ validCounts 2 n and every ε > 0, with c_ε(r) = if r ∈ {u, v} then 1 else c0 r + ε:
        -- 1. If x u = 1, x v = 1: all r ∈ rest have x r = 0, so ∏_{r ∈ rest} w r (x r) = P₀ = P₀ * ∏ c_ε(r)^(x r)
        -- 2. If x u = 0, x v = 0: ∑_{r ∈ rest} x r = 2, and w r (x r) / w r 0 ≤ c_ε(r)^(x r) (using Ordered w r!)
        -- 3. If x u + x v = 1: exactly one r ∈ rest has x r = 1, so w r 1 / w r 0 = c0 r ≤ c0 r + ε!
        -- Express M_ε(1, 0) = M(1, 0) + ε * A and M_ε(0, 1) = M(0, 1) + ε * B!
        let M_raw : (Fin n → ℝ) → ℕ → ℕ → ℝ := fun c i j =>
          ∑ x ∈ validCounts 2 n, if x u = i ∧ x v = j then tensorCountLaw (scaleTensor c T) x else 0
        have hstep_eps : ∀ ε : ℝ, 0 < ε →
            let cε : Fin n → ℝ := fun r => if r = u ∨ r = v then 1 else w r 1 / w r 0 + ε
            M 0 0 * M 1 1 ≤ (w u 0 * w u 1 * w v 0 * w v 1 * P₀ ^ 2) * (M_raw cε 1 0 * M_raw cε 0 1) := by
          intro ε hε cε
          have hcε_pos : ∀ r, 0 < cε r := by
            intro r; dsimp [cε]; split_ifs with h
            · norm_num
            · have hr0 : 0 < w r 0 := hall0 r (not_or.mp h).1 (not_or.mp h).2
              have hdiv : 0 ≤ w r 1 / w r 0 := div_nonneg (hw0 r 1) (le_of_lt hr0)
              linarith
          have hrr2_ε := realStable_merged_rr2 hn3 T hpos hRS cε hcε_pos u v huv 0 1 0 1 (by omega) (by omega)
          -- Compare M 0 0 ≤ w u 0 * w v 0 * P₀ * M_raw cε 0 0
          have h00_le : M 0 0 ≤ w u 0 * w v 0 * P₀ * M_raw cε 0 0 := by
            dsimp [M, M_raw]
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun x hx => ?_
            by_cases h00 : x u = 0 ∧ x v = 0
            · rw [if_pos h00, if_pos h00, tensorCountLaw_scaleTensor]
              have hTnn : 0 ≤ tensorCountLaw T x := Finset.sum_nonneg fun a _ => by
                split_ifs; exact le_of_lt (hpos a); exact le_refl 0
              have hprod_x : (∏ r : Fin n, w r (x r)) = w u 0 * w v 0 * ∏ r ∈ rest, w r (x r) := by
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
                    ← Finset.mul_prod_erase (Finset.univ.erase u) _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
                    h00.1, h00.2]; ring
              have hprod_c : (∏ r : Fin n, (cε r) ^ (x r)) = ∏ r ∈ rest, (cε r) ^ (x r) := by
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
                    ← Finset.mul_prod_erase (Finset.univ.erase u) _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
                    h00.1, h00.2, pow_zero, pow_zero, one_mul, one_mul]
              have hrest_le : (∏ r ∈ rest, w r (x r)) ≤ P₀ * ∏ r ∈ rest, (cε r) ^ (x r) := by
                rw [show P₀ * ∏ r ∈ rest, (cε r) ^ (x r) = ∏ r ∈ rest, (w r 0 * (cε r) ^ (x r)) from
                  (Finset.prod_mul_distrib).symm]
                refine Finset.prod_le_prod₀ (fun r _ => hw0 r _) fun r hr => ?_
                have hne : ¬ (r = u ∨ r = v) := by
                  have := (hrest_mem r).mp hr; tauto
                have hr0 : 0 < w r 0 := hall0 r ((hrest_mem r).mp hr).1 ((hrest_mem r).mp hr).2
                have hxle : x r ≤ 2 := by
                  have htot := mem_validCounts.mp hx
                  have := Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
                  omega
                have hcε_r : cε r = w r 1 / w r 0 + ε := by dsimp [cε]; rw [if_neg hne]
                rw [hcε_r]
                have hx012 : x r = 0 ∨ x r = 1 ∨ x r = 2 := by omega
                rcases hx012 with hx0 | hx1 | hx2
                · rw [hx0, pow_zero, mul_one]
                · rw [hx1, pow_one, mul_add, mul_div_cancel₀ _ (ne_of_gt hr0)]
                  nlinarith
                · rw [hx2]
                  have hord := hwo r 0 1 (by omega)
                  have hle1 : w r 2 ≤ w r 0 * (w r 1 / w r 0) ^ 2 := by
                    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hr0)]
                    have : w r 0 * (w r 2 * w r 0) ≤ w r 0 * (w r 1 * w r 1) :=
                      mul_le_mul_of_nonneg_left (by simpa [mul_comm] using hord) (le_of_lt hr0)
                    linarith
                  have hle2 : (w r 1 / w r 0) ^ 2 ≤ (w r 1 / w r 0 + ε) ^ 2 := by
                    have hnn : 0 ≤ w r 1 / w r 0 := div_nonneg (hw0 r 1) (le_of_lt hr0)
                    nlinarith
                  exact le_trans hle1 (mul_le_mul_of_nonneg_left hle2 (le_of_lt hr0))
              rw [hprod_x, hprod_c]
              have hmul_le := mul_le_mul_of_nonneg_left hrest_le (mul_nonneg (hw0 u 0) (hw0 v 0))
              have hmul_T := mul_le_mul_of_nonneg_left hmul_le hTnn
              linarith
            · rw [if_neg h00, if_neg h00, mul_zero]
          -- Compare M 1 1 = w u 1 * w v 1 * P₀ * M_raw cε 1 1
          have h11_eq : M 1 1 = w u 1 * w v 1 * P₀ * M_raw cε 1 1 := by
            dsimp [M, M_raw]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x hx => ?_
            by_cases h11 : x u = 1 ∧ x v = 1
            · rw [if_pos h11, if_pos h11, tensorCountLaw_scaleTensor]
              have hrest0 : ∀ r ∈ rest, x r = 0 := by
                intro r hr
                have htot := mem_validCounts.mp hx
                have hsub : ({u, v, r} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
                have hle := Finset.sum_le_sum_of_subset (f := x) hsub
                have hru := ((hrest_mem r).mp hr).1
                have hrv := ((hrest_mem r).mp hr).2
                have hpair : ∑ j ∈ ({u, v, r} : Finset (Fin n)), x j = x u + x v + x r := by
                  rw [Finset.sum_insert (by simp [huv, Ne.symm hru]),
                      Finset.sum_insert (by simp [Ne.symm hrv]), Finset.sum_singleton]; ring
                rw [hpair, htot, h11.1, h11.2] at hle; omega
              have hprod_x : (∏ r : Fin n, w r (x r)) = w u 1 * w v 1 * P₀ := by
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
                    ← Finset.mul_prod_erase (Finset.univ.erase u) _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
                    h11.1, h11.2]
                have hrest_p : ∏ r ∈ rest, w r (x r) = P₀ :=
                  Finset.prod_congr rfl fun r hr => by rw [hrest0 r hr]
                rw [hrest_p]; ring
              have hprod_c : (∏ r : Fin n, (cε r) ^ (x r)) = 1 := by
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
                    ← Finset.mul_prod_erase (Finset.univ.erase u) _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
                    h11.1, h11.2, pow_one, pow_one]
                have hcu : cε u = 1 := by simp [cε]
                have hcv : cε v = 1 := by simp [cε]
                have hrest_c : ∏ r ∈ rest, (cε r) ^ (x r) = 1 :=
                  Finset.prod_eq_one fun r hr => by rw [hrest0 r hr, pow_zero]
                rw [hcu, hcv, hrest_c]; ring
              rw [hprod_x, hprod_c]; ring
            · rw [if_neg h11, if_neg h11, mul_zero]
          have hM11_nn : 0 ≤ M 1 1 := hMnn 1 1
          have hM00_nn : 0 ≤ M 0 0 := hMnn 0 0
          have hMr00_nn : 0 ≤ M_raw cε 0 0 := Finset.sum_nonneg fun x _ => by
            split_ifs
            · refine Finset.sum_nonneg fun a _ => ?_
              split_ifs; exact le_of_lt (scaleTensor_pos cε hcε_pos T hpos a); exact le_refl 0
            · exact le_refl 0
          have hMr11_nn : 0 ≤ M_raw cε 1 1 := Finset.sum_nonneg fun x _ => by
            split_ifs
            · refine Finset.sum_nonneg fun a _ => ?_
              split_ifs; exact le_of_lt (scaleTensor_pos cε hcε_pos T hpos a); exact le_refl 0
            · exact le_refl 0
          have hcoeff_nn : 0 ≤ w u 0 * w u 1 * w v 0 * w v 1 * P₀ ^ 2 := by
            have := hw0 u 0; have := hw0 u 1; have := hw0 v 0; have := hw0 v 1; positivity
          calc M 0 0 * M 1 1
              ≤ (w u 0 * w v 0 * P₀ * M_raw cε 0 0) * (w u 1 * w v 1 * P₀ * M_raw cε 1 1) := by
                rw [← h11_eq]; exact mul_le_mul_of_nonneg_right h00_le hM11_nn
            _ = (w u 0 * w u 1 * w v 0 * w v 1 * P₀ ^ 2) * (M_raw cε 0 0 * M_raw cε 1 1) := by ring
            _ ≤ (w u 0 * w u 1 * w v 0 * w v 1 * P₀ ^ 2) * (M_raw cε 0 1 * M_raw cε 1 0) :=
                mul_le_mul_of_nonneg_left hrr2_ε hcoeff_nn
            _ = (w u 0 * w u 1 * w v 0 * w v 1 * P₀ ^ 2) * (M_raw cε 1 0 * M_raw cε 0 1) := by ring
        -- Now express w u 1 * w v 0 * P₀ * M_raw cε 1 0 = M 1 0 + ε * A and similarly for (0, 1)
        let A : ℝ := w u 1 * w v 0 * P₀ *
          ∑ x ∈ validCounts 2 n, if x u = 1 ∧ x v = 0 then tensorCountLaw T x else 0
        let B : ℝ := w u 0 * w v 1 * P₀ *
          ∑ x ∈ validCounts 2 n, if x u = 0 ∧ x v = 1 then tensorCountLaw T x else 0
        have h10_eq : ∀ ε : ℝ, 0 < ε →
            let cε : Fin n → ℝ := fun r => if r = u ∨ r = v then 1 else w r 1 / w r 0 + ε
            w u 1 * w v 0 * P₀ * M_raw cε 1 0 = M 1 0 + ε * A := by
          intro ε _ cε
          dsimp [M, M_raw, A]
          have hA_sum : ε * (w u 1 * w v 0 * P₀ * ∑ x ∈ validCounts 2 n, if x u = 1 ∧ x v = 0 then tensorCountLaw T x else 0) =
              ∑ x ∈ validCounts 2 n, if x u = 1 ∧ x v = 0 then ε * (w u 1 * w v 0 * P₀ * tensorCountLaw T x) else 0 := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
          rw [Finset.mul_sum, hA_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          by_cases h10 : x u = 1 ∧ x v = 0
          · rw [if_pos h10, if_pos h10, if_pos h10, tensorCountLaw_scaleTensor]
            -- Since x u = 1, x v = 0, ∑_{r ∈ rest} x r = 1, so unique r₀ ∈ rest has x r₀ = 1 and all others 0
            have hrest_sum : ∑ r ∈ rest, x r = 1 := by
              have htot := mem_validCounts.mp hx
              rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ u),
                  ← Finset.add_sum_erase (Finset.univ.erase u) x (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
                  h10.1, h10.2] at htot
              dsimp [rest]; omega
            have hex1 : ∃ r₀ ∈ rest, x r₀ = 1 ∧ ∀ r ∈ rest, r ≠ r₀ → x r = 0 := by
              have hpos_ex : ∃ r₀ ∈ rest, 0 < x r₀ := by
                by_contra hall; push Not at hall
                have : ∑ r ∈ rest, x r = 0 := Finset.sum_eq_zero fun r hr => by have := hall r hr; omega
                omega
              obtain ⟨r₀, hr₀, hx0⟩ := hpos_ex
              have hrest_split := Finset.add_sum_erase rest x hr₀
              rw [hrest_sum] at hrest_split
              have hx1 : x r₀ = 1 := by omega
              have hothers : ∑ r ∈ rest.erase r₀, x r = 0 := by omega
              refine ⟨r₀, hr₀, hx1, fun r hr hne => ?_⟩
              have hmem : r ∈ rest.erase r₀ := Finset.mem_erase.mpr ⟨hne, hr⟩
              exact (Finset.sum_eq_zero_iff.mp hothers) r hmem
            obtain ⟨r₀, hr₀, hxr₀, hothers⟩ := hex1
            have hr₀_ne : ¬ (r₀ = u ∨ r₀ = v) := by have := (hrest_mem r₀).mp hr₀; tauto
            have hr₀_pos : 0 < w r₀ 0 := hall0 r₀ ((hrest_mem r₀).mp hr₀).1 ((hrest_mem r₀).mp hr₀).2
            have hprod_c : (∏ r : Fin n, (cε r) ^ (x r)) = w r₀ 1 / w r₀ 0 + ε := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
                  ← Finset.mul_prod_erase (Finset.univ.erase u) _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
                  h10.1, h10.2, pow_one, pow_zero, one_mul, show cε u = 1 by simp [cε], one_mul]
              rw [← Finset.mul_prod_erase rest _ hr₀, hxr₀, pow_one]
              have h1 : ∏ r ∈ rest.erase r₀, (cε r) ^ (x r) = 1 :=
                Finset.prod_eq_one fun r hr => by
                  rw [hothers r (Finset.mem_of_mem_erase hr) (Finset.ne_of_mem_erase hr), pow_zero]
              rw [h1, mul_one]; dsimp [cε]; rw [if_neg hr₀_ne]
            have hprod_w : (∏ r : Fin n, w r (x r)) = w u 1 * w v 0 * (P₀ * (w r₀ 1 / w r₀ 0)) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
                  ← Finset.mul_prod_erase (Finset.univ.erase u) _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
                  h10.1, h10.2]
              have hP₀_split : P₀ = w r₀ 0 * ∏ r ∈ rest.erase r₀, w r 0 :=
                (Finset.mul_prod_erase rest (fun r => w r 0) hr₀).symm
              have hrest_w : ∏ r ∈ rest, w r (x r) = w r₀ 1 * ∏ r ∈ rest.erase r₀, w r 0 := by
                rw [← Finset.mul_prod_erase rest _ hr₀, hxr₀]
                congr 1; refine Finset.prod_congr rfl fun r hr => ?_
                rw [hothers r (Finset.mem_of_mem_erase hr) (Finset.ne_of_mem_erase hr)]
              rw [hrest_w, hP₀_split]
              field_simp [ne_of_gt hr₀_pos]
            rw [hprod_c, hprod_w]; ring
          · rw [if_neg h10, if_neg h10, if_neg h10]; ring
        have h01_eq : ∀ ε : ℝ, 0 < ε →
            let cε : Fin n → ℝ := fun r => if r = u ∨ r = v then 1 else w r 1 / w r 0 + ε
            w u 0 * w v 1 * P₀ * M_raw cε 0 1 = M 0 1 + ε * B := by
          intro ε _ cε
          dsimp [M, M_raw, B]
          have hB_sum : ε * (w u 0 * w v 1 * P₀ * ∑ x ∈ validCounts 2 n, if x u = 0 ∧ x v = 1 then tensorCountLaw T x else 0) =
              ∑ x ∈ validCounts 2 n, if x u = 0 ∧ x v = 1 then ε * (w u 0 * w v 1 * P₀ * tensorCountLaw T x) else 0 := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
          rw [Finset.mul_sum, hB_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          by_cases h01 : x u = 0 ∧ x v = 1
          · rw [if_pos h01, if_pos h01, if_pos h01, tensorCountLaw_scaleTensor]
            have hrest_sum : ∑ r ∈ rest, x r = 1 := by
              have htot := mem_validCounts.mp hx
              rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ u),
                  ← Finset.add_sum_erase (Finset.univ.erase u) x (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
                  h01.1, h01.2] at htot
              dsimp [rest]; omega
            have hex1 : ∃ r₀ ∈ rest, x r₀ = 1 ∧ ∀ r ∈ rest, r ≠ r₀ → x r = 0 := by
              have hpos_ex : ∃ r₀ ∈ rest, 0 < x r₀ := by
                by_contra hall; push Not at hall
                have : ∑ r ∈ rest, x r = 0 := Finset.sum_eq_zero fun r hr => by have := hall r hr; omega
                omega
              obtain ⟨r₀, hr₀, hx0⟩ := hpos_ex
              have hrest_split := Finset.add_sum_erase rest x hr₀
              rw [hrest_sum] at hrest_split
              have hx1 : x r₀ = 1 := by omega
              have hothers : ∑ r ∈ rest.erase r₀, x r = 0 := by omega
              refine ⟨r₀, hr₀, hx1, fun r hr hne => ?_⟩
              have hmem : r ∈ rest.erase r₀ := Finset.mem_erase.mpr ⟨hne, hr⟩
              exact (Finset.sum_eq_zero_iff.mp hothers) r hmem
            obtain ⟨r₀, hr₀, hxr₀, hothers⟩ := hex1
            have hr₀_ne : ¬ (r₀ = u ∨ r₀ = v) := by have := (hrest_mem r₀).mp hr₀; tauto
            have hr₀_pos : 0 < w r₀ 0 := hall0 r₀ ((hrest_mem r₀).mp hr₀).1 ((hrest_mem r₀).mp hr₀).2
            have hprod_c : (∏ r : Fin n, (cε r) ^ (x r)) = w r₀ 1 / w r₀ 0 + ε := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
                  ← Finset.mul_prod_erase (Finset.univ.erase u) _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
                  h01.1, h01.2, pow_zero, pow_one, one_mul, show cε v = 1 by simp [cε], one_mul]
              rw [← Finset.mul_prod_erase rest _ hr₀, hxr₀, pow_one]
              have h1 : ∏ r ∈ rest.erase r₀, (cε r) ^ (x r) = 1 :=
                Finset.prod_eq_one fun r hr => by
                  rw [hothers r (Finset.mem_of_mem_erase hr) (Finset.ne_of_mem_erase hr), pow_zero]
              rw [h1, mul_one]; dsimp [cε]; rw [if_neg hr₀_ne]
            have hprod_w : (∏ r : Fin n, w r (x r)) = w u 0 * w v 1 * (P₀ * (w r₀ 1 / w r₀ 0)) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
                  ← Finset.mul_prod_erase (Finset.univ.erase u) _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
                  h01.1, h01.2]
              have hP₀_split : P₀ = w r₀ 0 * ∏ r ∈ rest.erase r₀, w r 0 :=
                (Finset.mul_prod_erase rest (fun r => w r 0) hr₀).symm
              have hrest_w : ∏ r ∈ rest, w r (x r) = w r₀ 1 * ∏ r ∈ rest.erase r₀, w r 0 := by
                rw [← Finset.mul_prod_erase rest _ hr₀, hxr₀]
                congr 1; refine Finset.prod_congr rfl fun r hr => ?_
                rw [hothers r (Finset.mem_of_mem_erase hr) (Finset.ne_of_mem_erase hr)]
              rw [hrest_w, hP₀_split]
              field_simp [ne_of_gt hr₀_pos]
            rw [hprod_c, hprod_w]; ring
          · rw [if_neg h01, if_neg h01, if_neg h01]; ring
        -- Therefore M 0 0 * M 1 1 ≤ (M 1 0 + ε * A) * (M 0 1 + ε * B) for every ε > 0!
        have hall_eps : ∀ ε : ℝ, 0 < ε → M 0 0 * M 1 1 ≤ (M 1 0 + ε * A) * (M 0 1 + ε * B) := by
          intro ε hε
          have h1 := hstep_eps ε hε
          have h2 := h10_eq ε hε
          have h3 := h01_eq ε hε
          have heq : (M 1 0 + ε * A) * (M 0 1 + ε * B) =
              (w u 0 * w u 1 * w v 0 * w v 1 * P₀ ^ 2) *
                (M_raw (fun r => if r = u ∨ r = v then 1 else w r 1 / w r 0 + ε) 1 0 *
                 M_raw (fun r => if r = u ∨ r = v then 1 else w r 1 / w r 0 + ε) 0 1) := by
            rw [← h2, ← h3]; ring
          linarith
        -- Let ε → 0+ (pure arithmetic!)
        by_contra hlt
        push Not at hlt
        let Δ : ℝ := M 0 0 * M 1 1 - M 1 0 * M 0 1
        have hΔ : 0 < Δ := by dsimp [Δ]; linarith
        let K : ℝ := |M 1 0 * B + M 0 1 * A| + |A * B| + 1
        have hK : 0 < K := by positivity
        let ε : ℝ := min 1 (Δ / (2 * K))
        have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hΔ (by positivity))
        have hε_le1 : ε ≤ 1 := min_le_left _ _
        have hε_leK : ε ≤ Δ / (2 * K) := min_le_right _ _
        have h := hall_eps ε hε_pos
        have hε2 : ε ^ 2 ≤ ε := by nlinarith
        have hbound : ε * (M 1 0 * B + M 0 1 * A) + ε ^ 2 * (A * B) ≤ ε * K := by
          have h1 : M 1 0 * B + M 0 1 * A ≤ |M 1 0 * B + M 0 1 * A| := le_abs_self _
          have h2 : A * B ≤ |A * B| := le_abs_self _
          have h3 : ε * (M 1 0 * B + M 0 1 * A) ≤ ε * |M 1 0 * B + M 0 1 * A| :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hε_pos)
          have h4 : ε ^ 2 * (A * B) ≤ ε ^ 2 * |A * B| :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg ε)
          have h5 : ε ^ 2 * |A * B| ≤ ε * |A * B| :=
            mul_le_mul_of_nonneg_right hε2 (abs_nonneg _)
          have h6 : ε * |M 1 0 * B + M 0 1 * A| + ε * |A * B| ≤ ε * K := by
            dsimp [K]; nlinarith
          linarith
        have hstrict : ε * K ≤ Δ / 2 := by
          have := (le_div_iff₀ (show 0 < 2 * K by positivity)).mp hε_leK
          linarith
        have hexpand : (M 1 0 + ε * A) * (M 0 1 + ε * B) =
            M 1 0 * M 0 1 + (ε * (M 1 0 * B + M 0 1 * A) + ε ^ 2 * (A * B)) := by ring
        rw [hexpand] at h
        dsimp [Δ] at hstrict; linarith
      · -- Some r₀ ∉ {u, v} has w r₀ 0 = 0, so M 1 1 = 0!
        push Not at hall0
        obtain ⟨r₀, hr₀u, hr₀v, hr₀_le⟩ := hall0
        have hr₀_eq : w r₀ 0 = 0 := le_antisymm hr₀_le (hw0 r₀ 0)
        have hM11_0 : M 1 1 = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          by_cases h11 : x u = 1 ∧ x v = 1
          · rw [if_pos h11]
            have hxr₀ : x r₀ = 0 := by
              have htot := mem_validCounts.mp hx
              have hsub : ({u, v, r₀} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
              have hle := Finset.sum_le_sum_of_subset (f := x) hsub
              have hpair : ∑ j ∈ ({u, v, r₀} : Finset (Fin n)), x j = x u + x v + x r₀ := by
                rw [Finset.sum_insert (by simp [huv, Ne.symm hr₀u]),
                    Finset.sum_insert (by simp [Ne.symm hr₀v]), Finset.sum_singleton]; ring
              rw [hpair, htot, h11.1, h11.2] at hle; omega
            have hprod0 : (∏ r : Fin n, w r (x r)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ r₀) (by rw [hxr₀, hr₀_eq])
            rw [hprod0, mul_zero]
          · rw [if_neg h11]
        rw [hM11_0, mul_zero]; exact mul_nonneg (hMnn _ _) (hMnn _ _)
    · -- n = 2: x u + x v = 2 for all x ∈ validCounts 2 2, so M 0 0 = 0!
      have hM00_0 : M 0 0 = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [if_neg]; rintro ⟨hxu, hxv⟩
        have htot := mem_validCounts.mp hx
        have huniv : (Finset.univ : Finset (Fin n)) = {u, v} := by
          symm
          apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          rw [Finset.card_pair huv, Finset.card_univ, Fintype.card_fin]
          have : 2 ≤ n := by
            have := Finset.card_le_univ ({u, v} : Finset (Fin n))
            rw [Finset.card_pair huv, Fintype.card_fin] at this; exact this
          omega
        rw [huniv, Finset.sum_pair huv, hxu, hxv] at htot
        omega
      rw [hM00_0, zero_mul]; exact mul_nonneg (hMnn _ _) (hMnn _ _)

/-- **THEOREM 1 (`realStable_deg2_tilted_cna`) — All-`n` Degree-2 Homogeneous Real-Stable
Interval-Report & `Ordered`-Tilt CNA**:
For **every** `n ≥ 2` (including `n ≥ 4`), every positive degree-2 homogeneous real-stable
tensor `T : SymTensor 2 n` (covering every disjoint `n`-block partition of any positive
2-homogeneous Strongly Rayleigh measure), and **every** product of nonnegative `Ordered`
weights `w : Fin n → ℕ → ℝ`, the tilted count law satisfies full negative association
`negCovCounts` — and therefore full interval-report conditional negative association! -/
theorem realStable_deg2_tilted_cna {n : ℕ} (T : SymTensor 2 n)
    (hpos : ∀ a, 0 < T.coeff a) (hRS : RealStable T)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hwo : ∀ j, Ordered (w j))
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts 2 (fun x => tensorCountLaw T x * ∏ j : Fin n, w j (x j)) f g := by
  let C : (Counts n → ℝ) → Prop := fun ν =>
    ∃ w' : Fin n → ℕ → ℝ, (∀ j k, 0 ≤ w' j k) ∧ (∀ j, Ordered (w' j)) ∧
      ν = fun x => tensorCountLaw T x * ∏ j : Fin n, w' j (x j)
  refine count_law_NA_of_rr2 C ?_ ?_ ?_ _ ⟨w, hw0, hwo, rfl⟩ I J hIJ f g hf hg
  · rintro _ ⟨w', hw0', _, rfl⟩ x _
    refine mul_nonneg (Finset.sum_nonneg fun a _ => ?_) (Finset.prod_nonneg fun j _ => hw0' j _)
    split_ifs; exact le_of_lt (hpos a); exact le_refl 0
  · rintro _ ⟨w', hw0', hwo', rfl⟩ j₀ t b
    let mult : ℕ → ℝ := fun k => if decide (t.val < k) = b then 1 else 0
    have hmult0 : ∀ k, 0 ≤ mult k := fun k => by dsimp [mult]; split_ifs <;> norm_num
    have hmulto : Ordered mult := by
      intro i j hij; dsimp [mult]
      cases b <;> by_cases h1 : t.val < i <;> by_cases h2 : t.val < j <;>
        by_cases h3 : t.val < i + 1 <;> by_cases h4 : t.val < j + 1 <;>
        simp [h1, h2, h3, h4] <;> omega
    let w'' : Fin n → ℕ → ℝ := fun j k => if j = j₀ then w' j k * mult k else w' j k
    refine ⟨w'', fun j k => by dsimp [w'']; split_ifs; exact mul_nonneg (hw0' j k) (hmult0 k); exact hw0' j k,
      fun j => by
        dsimp [w'']; split_ifs
        · intro a b hab
          calc (w' j a * mult a) * (w' j (b + 1) * mult (b + 1))
              = (w' j a * w' j (b + 1)) * (mult a * mult (b + 1)) := by ring
            _ ≤ (w' j (a + 1) * w' j b) * (mult (a + 1) * mult b) :=
                mul_le_mul (hwo' j a b hab) (hmulto a b hab)
                  (mul_nonneg (hmult0 _) (hmult0 _)) (mul_nonneg (hw0' _ _) (hw0' _ _))
            _ = (w' j (a + 1) * mult (a + 1)) * (w' j b * mult b) := by ring
        · exact hwo' j, ?_⟩
    funext x
    by_cases h : decide (t.val < x j₀) = b
    · simp only [h, ↓reduceIte, w'', mult]
      congr 1; refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = j₀
      · subst hj; simp [h]
      · simp [hj]
    · simp only [h, ↓reduceIte, w'', mult]
      have hprod0 : (∏ j : Fin n, if j = j₀ then w' j (x j) * (if decide (t.val < x j) = b then 1 else 0) else w' j (x j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [h])
      rw [hprod0, mul_zero]
  · rintro _ ⟨w', hw0', hwo', rfl⟩ u v huv
    exact realStable_deg2_tilted_rr2 T hpos hRS w' hw0' hwo' u v huv

/-! ## Part 3: Theorem 2 — 4-Block Degree-2 Ptolemy / Plücker Inequality -/

/-- **THEOREM 2 (`realStable_deg2_ptolemy`)**:
For any positive degree-2 homogeneous real-stable tensor `T : SymTensor 2 n`, any four
distinct blocks `u, v, r, s : Fin n`, and any `λ > 0`:
`λ * T.coeff ![u, v] * T.coeff ![r, s] ≤ (λ * T.coeff ![u, r] + T.coeff ![u, s]) * (λ * T.coeff ![v, r] + T.coeff ![v, s])`.
In particular, optimizing over `λ > 0` yields the Ptolemy/Plücker bound
`√(c_{u,v} * c_{r,s}) ≤ √(c_{u,r} * c_{v,s}) + √(c_{u,s} * c_{v,r})`. -/
theorem realStable_deg2_ptolemy {n : ℕ} (T : SymTensor 2 n)
    (hpos : ∀ a, 0 < T.coeff a) (hRS : RealStable T)
    (u v r s : Fin n) (huv : u ≠ v) (hur : u ≠ r) (hus : u ≠ s)
    (hvr : v ≠ r) (hvs : v ≠ s) (hrs : r ≠ s)
    (lam : ℝ) (hlam : 0 < lam) :
    lam * T.coeff ![u, v] * T.coeff ![r, s] ≤
      (lam * T.coeff ![u, r] + T.coeff ![u, s]) * (lam * T.coeff ![v, r] + T.coeff ![v, s]) := by
  -- Use `realStable_deg2_tilted_rr2` with w r = (1, lam, 0), w s = (1, 1, 0), w j = (1, 0, 0) for j ∉ {u, v, r, s}!
  let w : Fin n → ℕ → ℝ := fun j k =>
    if j = u ∨ j = v then 1
    else if j = r then (if k = 0 then 1 else if k = 1 then lam else 0)
    else if j = s then (if k = 0 then 1 else if k = 1 then 1 else 0)
    else (if k = 0 then 1 else 0)
  have hw0 : ∀ j k, 0 ≤ w j k := by
    intro j k; dsimp [w]; split_ifs <;> linarith
  have hwo : ∀ j, Ordered (w j) := by
    intro j a b hab; dsimp [w]
    by_cases h1 : j = u ∨ j = v
    · simp [h1]
    · by_cases h2 : j = r
      · subst h2
        simp only [hur.symm, hvr.symm, or_self, ↓reduceIte]
        rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp <;> try omega
        · nlinarith
      · by_cases h3 : j = s
        · subst h3
          simp only [hus.symm, hvs.symm, hrs.symm, or_self, ↓reduceIte]
          rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp <;> try omega
        · simp only [h1, h2, h3, ↓reduceIte]
          rcases a with _ | a <;> rcases b with _ | b <;> simp <;> try omega
  have hrr2 := realStable_deg2_tilted_rr2 T hpos hRS w hw0 hwo u v huv 0 1 0 1 (by omega) (by omega)
  -- Helper: evaluate ∑ x ∈ validCounts 2 n, if x u = i ∧ x v = j then tensorCountLaw T x * ∏ w
  -- as ∑ a : Fin 2 → Fin n, if occupancy a u = i ∧ occupancy a v = j then T.coeff a * ∏ w
  have hsum_a : ∀ i j : ℕ,
      (∑ x ∈ validCounts 2 n, if x u = i ∧ x v = j then tensorCountLaw T x * ∏ q : Fin n, w q (x q) else 0) =
      ∑ a : Fin 2 → Fin n, if occupancy a u = i ∧ occupancy a v = j then T.coeff a * ∏ q : Fin n, w q (occupancy a q) else 0 := by
    intro i j
    unfold tensorCountLaw
    have hpush : ∀ x : Counts n,
        (if x u = i ∧ x v = j then (∑ a : Fin 2 → Fin n, if occupancy a = x then T.coeff a else 0) * ∏ q, w q (x q) else 0) =
        ∑ a : Fin 2 → Fin n, if x u = i ∧ x v = j ∧ occupancy a = x then T.coeff a * ∏ q, w q (x q) else 0 := by
      intro x; by_cases h : x u = i ∧ x v = j
      · rw [if_pos h, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by by_cases ha : occupancy a = x <;> simp [h, ha]
      · rw [if_neg h]; symm; exact Finset.sum_eq_zero fun a _ => by rw [if_neg]; tauto
    simp_rw [hpush]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (occupancy a)]
    · by_cases h : occupancy a u = i ∧ occupancy a v = j <;> simp [h]
    · intro x _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (occupancy_mem_validCounts a) h
  dsimp only at hrr2
  rw [hsum_a, hsum_a, hsum_a, hsum_a] at hrr2
  -- Compute each of the 4 sums explicitly!
  -- Each a : Fin 2 → Fin n is ![a 0, a 1].
  have hpair_prod : ∀ p q : Fin n, p ≠ q →
      (∏ j : Fin n, w j (occupancy ![p, q] j)) = w p 1 * w q 1 := by
    intro p q hpq
    have hocc_p : occupancy ![p, q] p = 1 := by
      unfold occupancy; rw [Finset.card_eq_one]; refine ⟨0, ?_⟩
      ext idx; fin_cases idx <;> simp [hpq.symm]
    have hocc_q : occupancy ![p, q] q = 1 := by
      unfold occupancy; rw [Finset.card_eq_one]; refine ⟨1, ?_⟩
      ext idx; fin_cases idx <;> simp [hpq]
    have hocc_o : ∀ j : Fin n, j ≠ p → j ≠ q → occupancy ![p, q] j = 0 := by
      intro j hjp hjq; unfold occupancy; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro idx _; fin_cases idx <;> simp [Ne.symm hjp, Ne.symm hjq]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
        ← Finset.mul_prod_erase (Finset.univ.erase p) _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
        hocc_p, hocc_q]
    have h1 : ∏ j ∈ (Finset.univ.erase p).erase q, w j (occupancy ![p, q] j) = 1 :=
      Finset.prod_eq_one fun j hj => by
        rw [hocc_o j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)]
        dsimp [w]; split_ifs <;> rfl
    rw [h1, mul_one]
  -- Evaluate the 4 sums via e : Fin n × Fin n ≃ (Fin 2 → Fin n)
  let e : (Fin n × Fin n) ≃ (Fin 2 → Fin n) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun a => (a 0, a 1)
      left_inv := fun p => by ext <;> rfl
      right_inv := fun a => by funext i; fin_cases i <;> rfl }
  have h11 : (∑ a : Fin 2 → Fin n, if occupancy a u = 1 ∧ occupancy a v = 1 then T.coeff a * ∏ q, w q (occupancy a q) else 0) =
      2 * T.coeff ![u, v] := by
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hterm : ∀ p q : Fin n,
        (if occupancy ![p, q] u = 1 ∧ occupancy ![p, q] v = 1 then T.coeff ![p, q] * ∏ j, w j (occupancy ![p, q] j) else 0) =
        if (p = u ∧ q = v) ∨ (p = v ∧ q = u) then T.coeff ![u, v] else 0 := by
      intro p q
      have hiff : (occupancy ![p, q] u = 1 ∧ occupancy ![p, q] v = 1) ↔ (p = u ∧ q = v) ∨ (p = v ∧ q = u) := by
        constructor
        · rintro ⟨hu, hv⟩
          have hu_mem : u = p ∨ u = q := by
            have hpos_u : 0 < occupancy ![p, q] u := by omega
            obtain ⟨idx, hidx⟩ := Finset.card_pos.mp hpos_u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
            fin_cases idx <;> simp at hidx <;> [exact Or.inl hidx.symm; exact Or.inr hidx.symm]
          have hv_mem : v = p ∨ v = q := by
            have hpos_v : 0 < occupancy ![p, q] v := by omega
            obtain ⟨idx, hidx⟩ := Finset.card_pos.mp hpos_v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
            fin_cases idx <;> simp at hidx <;> [exact Or.inl hidx.symm; exact Or.inr hidx.symm]
          rcases hu_mem with rfl | rfl <;> rcases hv_mem with h | h
          · exact absurd h.symm huv
          · exact Or.inl ⟨rfl, h.symm⟩
          · exact Or.inr ⟨h.symm, rfl⟩
          · exact absurd h.symm huv
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · constructor <;> (unfold occupancy; rw [Finset.card_eq_one])
            · exact ⟨0, by ext i; fin_cases i <;> simp [huv.symm]⟩
            · exact ⟨1, by ext i; fin_cases i <;> simp [huv]⟩
          · constructor <;> (unfold occupancy; rw [Finset.card_eq_one])
            · exact ⟨1, by ext i; fin_cases i <;> simp [huv.symm]⟩
            · exact ⟨0, by ext i; fin_cases i <;> simp [huv]⟩
      by_cases h : (p = u ∧ q = v) ∨ (p = v ∧ q = u)
      · rw [if_pos (hiff.mpr h), if_pos h]
        rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩
        · subst p; subst q; rw [hpair_prod u v huv]; simp [w]
        · subst p; subst q; rw [hpair_prod v u huv.symm]; simp [w]
          have hswap : (![v, u] : Fin 2 → Fin n) = ![u, v] ∘ Equiv.swap 0 1 := by
            funext i; fin_cases i <;> rfl
          rw [hswap, T.symm]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    simp_rw [e, Equiv.coe_fn_mk, hterm]
    rw [Finset.sum_eq_add u v huv]
    · simp only [true_and, false_and, or_false, false_or, huv, huv.symm]
      rw [Finset.sum_eq_single v (fun q _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single u (fun q _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]
      simp; ring
    · rintro p _ ⟨hpu, hpv⟩; exact Finset.sum_eq_zero fun q _ => by simp [hpu, hpv]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Similarly compute M(0, 0) ≥ 2 * lam * T.coeff ![r, s], M(1, 0) = 2 * (lam * T ![u,r] + T ![u,s]), M(0, 1) = 2 * (lam * T ![v,r] + T ![v,s])!
  have h00_ge : 2 * lam * T.coeff ![r, s] ≤
      ∑ a : Fin 2 → Fin n, if occupancy a u = 0 ∧ occupancy a v = 0 then T.coeff a * ∏ q, w q (occupancy a q) else 0 := by
    have hnn : ∀ a : Fin 2 → Fin n, 0 ≤ if occupancy a u = 0 ∧ occupancy a v = 0 then T.coeff a * ∏ q, w q (occupancy a q) else 0 := by
      intro a; split_ifs
      · exact mul_nonneg (le_of_lt (hpos a)) (Finset.prod_nonneg fun q _ => hw0 q _)
      · exact le_refl 0
    have hne_rs : (![r, s] : Fin 2 → Fin n) ≠ ![s, r] := fun h => hrs (by simpa using congrFun h 0)
    have hsub : ({![r, s], ![s, r]} : Finset (Fin 2 → Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hnn a)
    rw [Finset.sum_pair hne_rs] at hle
    have hocc_rs : occupancy ![r, s] u = 0 ∧ occupancy ![r, s] v = 0 := by
      constructor <;> (unfold occupancy; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; fin_cases i <;> simp [Ne.symm hur, Ne.symm hus, Ne.symm hvr, Ne.symm hvs])
    have hocc_sr : occupancy ![s, r] u = 0 ∧ occupancy ![s, r] v = 0 := by
      constructor <;> (unfold occupancy; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; fin_cases i <;> simp [Ne.symm hur, Ne.symm hus, Ne.symm hvr, Ne.symm hvs])
    rw [if_pos hocc_rs, if_pos hocc_sr, hpair_prod r s hrs, hpair_prod s r hrs.symm] at hle
    have hswap : (![s, r] : Fin 2 → Fin n) = ![r, s] ∘ Equiv.swap 0 1 := by
      funext i; fin_cases i <;> rfl
    rw [hswap, T.symm] at hle
    have hwr : w r 1 = lam := by simp [w, Ne.symm hur, Ne.symm hvr]
    have hws : w s 1 = 1 := by simp [w, Ne.symm hus, Ne.symm hvs, Ne.symm hrs]
    rw [hwr, hws] at hle
    linarith
  have h10_eq : (∑ a : Fin 2 → Fin n, if occupancy a u = 1 ∧ occupancy a v = 0 then T.coeff a * ∏ q, w q (occupancy a q) else 0) =
      2 * (lam * T.coeff ![u, r] + T.coeff ![u, s]) := by
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hterm : ∀ p q : Fin n,
        (if occupancy ![p, q] u = 1 ∧ occupancy ![p, q] v = 0 then T.coeff ![p, q] * ∏ j, w j (occupancy ![p, q] j) else 0) =
        if (p = u ∧ q = r) ∨ (p = r ∧ q = u) then lam * T.coeff ![u, r]
        else if (p = u ∧ q = s) ∨ (p = s ∧ q = u) then T.coeff ![u, s]
        else 0 := by
      intro p q
      by_cases h1 : (p = u ∧ q = r) ∨ (p = r ∧ q = u)
      · rw [if_pos h1]
        rcases h1 with ⟨hp, hq⟩ | ⟨hp, hq⟩
        · subst p; subst q
          have hocc : occupancy ![u, r] u = 1 ∧ occupancy ![u, r] v = 0 := by
            constructor
            · unfold occupancy; rw [Finset.card_eq_one]; exact ⟨0, by ext i; fin_cases i <;> simp [hur.symm]⟩
            · unfold occupancy; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; fin_cases i <;> simp [huv, Ne.symm hvr]
          rw [if_pos hocc, hpair_prod u r hur]; simp [w, Ne.symm hur, Ne.symm hvr]; ring
        · subst p; subst q
          have hocc : occupancy ![r, u] u = 1 ∧ occupancy ![r, u] v = 0 := by
            constructor
            · unfold occupancy; rw [Finset.card_eq_one]; exact ⟨1, by ext i; fin_cases i <;> simp [hur.symm]⟩
            · unfold occupancy; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; fin_cases i <;> simp [huv, Ne.symm hvr]
          have hswap : (![r, u] : Fin 2 → Fin n) = ![u, r] ∘ Equiv.swap 0 1 := by funext i; fin_cases i <;> rfl
          rw [if_pos hocc, hpair_prod r u hur.symm, hswap, T.symm]; simp [w, Ne.symm hur, Ne.symm hvr]; ring
      · rw [if_neg h1]
        by_cases h2 : (p = u ∧ q = s) ∨ (p = s ∧ q = u)
        · rw [if_pos h2]
          rcases h2 with ⟨hp, hq⟩ | ⟨hp, hq⟩
          · subst p; subst q
            have hocc : occupancy ![u, s] u = 1 ∧ occupancy ![u, s] v = 0 := by
              constructor
              · unfold occupancy; rw [Finset.card_eq_one]; exact ⟨0, by ext i; fin_cases i <;> simp [hus.symm]⟩
              · unfold occupancy; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; fin_cases i <;> simp [huv, Ne.symm hvs]
            rw [if_pos hocc, hpair_prod u s hus]; simp [w, Ne.symm hus, Ne.symm hvs, Ne.symm hrs]
          · subst p; subst q
            have hocc : occupancy ![s, u] u = 1 ∧ occupancy ![s, u] v = 0 := by
              constructor
              · unfold occupancy; rw [Finset.card_eq_one]; exact ⟨1, by ext i; fin_cases i <;> simp [hus.symm]⟩
              · unfold occupancy; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; fin_cases i <;> simp [huv, Ne.symm hvs]
            have hswap : (![s, u] : Fin 2 → Fin n) = ![u, s] ∘ Equiv.swap 0 1 := by funext i; fin_cases i <;> rfl
            rw [if_pos hocc, hpair_prod s u hus.symm, hswap, T.symm]; simp [w, Ne.symm hus, Ne.symm hvs, Ne.symm hrs]
        · rw [if_neg h2]
          by_cases hocc : occupancy ![p, q] u = 1 ∧ occupancy ![p, q] v = 0
          · rw [if_pos hocc]
            -- One of p, q is u and the other is ∉ {u, v, r, s}, so its w · 1 = 0!
            have hu_mem : p = u ∨ q = u := by
              have hpos_u : 0 < occupancy ![p, q] u := by omega
              obtain ⟨idx, hidx⟩ := Finset.card_pos.mp hpos_u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
              fin_cases idx <;> simp at hidx <;> [exact Or.inl hidx; exact Or.inr hidx]
            rcases hu_mem with hp | hq
            · subst p
              have hqu : q ≠ u := by
                intro hq; subst q
                have : occupancy ![u, u] u = 2 := by
                  unfold occupancy; rw [Finset.filter_true_of_mem (fun i _ => by fin_cases i <;> rfl)]; simp
                omega
              have hqv : q ≠ v := by
                intro hq; subst q
                have : 0 < occupancy ![u, v] v := Finset.card_pos.mpr ⟨1, by simp⟩
                omega
              have hqr : q ≠ r := fun h => h1 (Or.inl ⟨rfl, h⟩)
              have hqs : q ≠ s := fun h => h2 (Or.inl ⟨rfl, h⟩)
              rw [hpair_prod u q hqu.symm]; simp [w, hqu, hqv, hqr, hqs]
            · subst q
              have hpu : p ≠ u := by
                intro hp; subst p
                have : occupancy ![u, u] u = 2 := by
                  unfold occupancy; rw [Finset.filter_true_of_mem (fun i _ => by fin_cases i <;> rfl)]; simp
                omega
              have hpv : p ≠ v := by
                intro hp; subst p
                have : 0 < occupancy ![v, u] v := Finset.card_pos.mpr ⟨0, by simp⟩
                omega
              have hpr : p ≠ r := fun h => h1 (Or.inr ⟨h, rfl⟩)
              have hps : p ≠ s := fun h => h2 (Or.inr ⟨h, rfl⟩)
              rw [hpair_prod p u hpu]; simp [w, hpu, hpv, hpr, hps]
          · rw [if_neg hocc]
    simp_rw [e, Equiv.coe_fn_mk, hterm]
    have hsplit : (∑ p : Fin n, ∑ q : Fin n,
          if (p = u ∧ q = r) ∨ (p = r ∧ q = u) then lam * T.coeff ![u, r]
          else if (p = u ∧ q = s) ∨ (p = s ∧ q = u) then T.coeff ![u, s] else 0) =
        (∑ p : Fin n, ∑ q : Fin n, if (p = u ∧ q = r) ∨ (p = r ∧ q = u) then lam * T.coeff ![u, r] else 0) +
        (∑ p : Fin n, ∑ q : Fin n, if (p = u ∧ q = s) ∨ (p = s ∧ q = u) then T.coeff ![u, s] else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h1 : (p = u ∧ q = r) ∨ (p = r ∧ q = u)
      · have h2 : ¬ ((p = u ∧ q = s) ∨ (p = s ∧ q = u)) := by
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hrs, hur, hus, Ne.symm hus]
        simp [h1, h2]
      · by_cases h2 : (p = u ∧ q = s) ∨ (p = s ∧ q = u) <;> simp [h1, h2]
    rw [hsplit]
    have hsum_ur : (∑ p : Fin n, ∑ q : Fin n, if (p = u ∧ q = r) ∨ (p = r ∧ q = u) then lam * T.coeff ![u, r] else 0) =
        2 * (lam * T.coeff ![u, r]) := by
      rw [Finset.sum_eq_add u r hur]
      · simp only [true_and, false_and, or_false, false_or, hur, hur.symm]
        rw [Finset.sum_eq_single r (fun q _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single u (fun q _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]
        simp; ring
      · rintro p _ ⟨hpu, hpr⟩; exact Finset.sum_eq_zero fun q _ => by simp [hpu, hpr]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_us : (∑ p : Fin n, ∑ q : Fin n, if (p = u ∧ q = s) ∨ (p = s ∧ q = u) then T.coeff ![u, s] else 0) =
        2 * T.coeff ![u, s] := by
      rw [Finset.sum_eq_add u s hus]
      · simp only [true_and, false_and, or_false, false_or, hus, hus.symm]
        rw [Finset.sum_eq_single s (fun q _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single u (fun q _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]
        simp; ring
      · rintro p _ ⟨hpu, hps⟩; exact Finset.sum_eq_zero fun q _ => by simp [hpu, hps]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_ur, hsum_us]; ring
  have h01_eq : (∑ a : Fin 2 → Fin n, if occupancy a u = 0 ∧ occupancy a v = 1 then T.coeff a * ∏ q, w q (occupancy a q) else 0) =
      2 * (lam * T.coeff ![v, r] + T.coeff ![v, s]) := by
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hterm : ∀ p q : Fin n,
        (if occupancy ![p, q] u = 0 ∧ occupancy ![p, q] v = 1 then T.coeff ![p, q] * ∏ j, w j (occupancy ![p, q] j) else 0) =
        if (p = v ∧ q = r) ∨ (p = r ∧ q = v) then lam * T.coeff ![v, r]
        else if (p = v ∧ q = s) ∨ (p = s ∧ q = v) then T.coeff ![v, s]
        else 0 := by
      intro p q
      by_cases h1 : (p = v ∧ q = r) ∨ (p = r ∧ q = v)
      · rw [if_pos h1]
        rcases h1 with ⟨hp, hq⟩ | ⟨hp, hq⟩
        · subst p; subst q
          have hocc : occupancy ![v, r] u = 0 ∧ occupancy ![v, r] v = 1 := by
            constructor
            · unfold occupancy; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; fin_cases i <;> simp [huv.symm, Ne.symm hur]
            · unfold occupancy; rw [Finset.card_eq_one]; exact ⟨0, by ext i; fin_cases i <;> simp [hvr.symm]⟩
          rw [if_pos hocc, hpair_prod v r hvr]; simp [w, Ne.symm hur, Ne.symm hvr]; ring
        · subst p; subst q
          have hocc : occupancy ![r, v] u = 0 ∧ occupancy ![r, v] v = 1 := by
            constructor
            · unfold occupancy; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; fin_cases i <;> simp [huv.symm, Ne.symm hur]
            · unfold occupancy; rw [Finset.card_eq_one]; exact ⟨1, by ext i; fin_cases i <;> simp [hvr.symm]⟩
          have hswap : (![r, v] : Fin 2 → Fin n) = ![v, r] ∘ Equiv.swap 0 1 := by funext i; fin_cases i <;> rfl
          rw [if_pos hocc, hpair_prod r v hvr.symm, hswap, T.symm]; simp [w, Ne.symm hur, Ne.symm hvr]; ring
      · rw [if_neg h1]
        by_cases h2 : (p = v ∧ q = s) ∨ (p = s ∧ q = v)
        · rw [if_pos h2]
          rcases h2 with ⟨hp, hq⟩ | ⟨hp, hq⟩
          · subst p; subst q
            have hocc : occupancy ![v, s] u = 0 ∧ occupancy ![v, s] v = 1 := by
              constructor
              · unfold occupancy; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; fin_cases i <;> simp [huv.symm, Ne.symm hus]
              · unfold occupancy; rw [Finset.card_eq_one]; exact ⟨0, by ext i; fin_cases i <;> simp [hvs.symm]⟩
            rw [if_pos hocc, hpair_prod v s hvs]; simp [w, Ne.symm hus, Ne.symm hvs, Ne.symm hrs]
          · subst p; subst q
            have hocc : occupancy ![s, v] u = 0 ∧ occupancy ![s, v] v = 1 := by
              constructor
              · unfold occupancy; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; fin_cases i <;> simp [huv.symm, Ne.symm hus]
              · unfold occupancy; rw [Finset.card_eq_one]; exact ⟨1, by ext i; fin_cases i <;> simp [hvs.symm]⟩
            have hswap : (![s, v] : Fin 2 → Fin n) = ![v, s] ∘ Equiv.swap 0 1 := by funext i; fin_cases i <;> rfl
            rw [if_pos hocc, hpair_prod s v hvs.symm, hswap, T.symm]; simp [w, Ne.symm hus, Ne.symm hvs, Ne.symm hrs]
        · rw [if_neg h2]
          by_cases hocc : occupancy ![p, q] u = 0 ∧ occupancy ![p, q] v = 1
          · rw [if_pos hocc]
            have hv_mem : p = v ∨ q = v := by
              have hpos_v : 0 < occupancy ![p, q] v := by omega
              obtain ⟨idx, hidx⟩ := Finset.card_pos.mp hpos_v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
              fin_cases idx <;> simp at hidx <;> [exact Or.inl hidx; exact Or.inr hidx]
            rcases hv_mem with hp | hq
            · subst p
              have hqv : q ≠ v := by
                intro hq; subst q
                have : occupancy ![v, v] v = 2 := by
                  unfold occupancy; rw [Finset.filter_true_of_mem (fun i _ => by fin_cases i <;> rfl)]; simp
                omega
              have hqu : q ≠ u := by
                intro hq; subst q
                have : 0 < occupancy ![v, u] u := Finset.card_pos.mpr ⟨1, by simp⟩
                omega
              have hqr : q ≠ r := fun h => h1 (Or.inl ⟨rfl, h⟩)
              have hqs : q ≠ s := fun h => h2 (Or.inl ⟨rfl, h⟩)
              rw [hpair_prod v q hqv.symm]; simp [w, hqu, hqv, hqr, hqs]
            · subst q
              have hpv : p ≠ v := by
                intro hp; subst p
                have : occupancy ![v, v] v = 2 := by
                  unfold occupancy; rw [Finset.filter_true_of_mem (fun i _ => by fin_cases i <;> rfl)]; simp
                omega
              have hpu : p ≠ u := by
                intro hp; subst p
                have : 0 < occupancy ![u, v] u := Finset.card_pos.mpr ⟨0, by simp⟩
                omega
              have hpr : p ≠ r := fun h => h1 (Or.inr ⟨h, rfl⟩)
              have hps : p ≠ s := fun h => h2 (Or.inr ⟨h, rfl⟩)
              rw [hpair_prod p v hpv]; simp [w, hpu, hpv, hpr, hps]
          · rw [if_neg hocc]
    simp_rw [e, Equiv.coe_fn_mk, hterm]
    have hsplit : (∑ p : Fin n, ∑ q : Fin n,
          if (p = v ∧ q = r) ∨ (p = r ∧ q = v) then lam * T.coeff ![v, r]
          else if (p = v ∧ q = s) ∨ (p = s ∧ q = v) then T.coeff ![v, s] else 0) =
        (∑ p : Fin n, ∑ q : Fin n, if (p = v ∧ q = r) ∨ (p = r ∧ q = v) then lam * T.coeff ![v, r] else 0) +
        (∑ p : Fin n, ∑ q : Fin n, if (p = v ∧ q = s) ∨ (p = s ∧ q = v) then T.coeff ![v, s] else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h1 : (p = v ∧ q = r) ∨ (p = r ∧ q = v)
      · have h2 : ¬ ((p = v ∧ q = s) ∨ (p = s ∧ q = v)) := by
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hrs, hvr, hvs, Ne.symm hvs]
        simp [h1, h2]
      · by_cases h2 : (p = v ∧ q = s) ∨ (p = s ∧ q = v) <;> simp [h1, h2]
    rw [hsplit]
    have hsum_vr : (∑ p : Fin n, ∑ q : Fin n, if (p = v ∧ q = r) ∨ (p = r ∧ q = v) then lam * T.coeff ![v, r] else 0) =
        2 * (lam * T.coeff ![v, r]) := by
      rw [Finset.sum_eq_add v r hvr]
      · simp only [true_and, false_and, or_false, false_or, hvr, hvr.symm]
        rw [Finset.sum_eq_single r (fun q _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single v (fun q _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]
        simp; ring
      · rintro p _ ⟨hpv, hpr⟩; exact Finset.sum_eq_zero fun q _ => by simp [hpv, hpr]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_vs : (∑ p : Fin n, ∑ q : Fin n, if (p = v ∧ q = s) ∨ (p = s ∧ q = v) then T.coeff ![v, s] else 0) =
        2 * T.coeff ![v, s] := by
      rw [Finset.sum_eq_add v s hvs]
      · simp only [true_and, false_and, or_false, false_or, hvs, hvs.symm]
        rw [Finset.sum_eq_single s (fun q _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single v (fun q _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]
        simp; ring
      · rintro p _ ⟨hpv, hps⟩; exact Finset.sum_eq_zero fun q _ => by simp [hpv, hps]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_vr, hsum_vs]; ring
  rw [h11, h10_eq, h01_eq] at hrr2
  have hpos_uv : 0 < 2 * T.coeff ![u, v] := by linarith [hpos ![u, v]]
  have h1 := mul_le_mul_of_nonneg_right h00_ge (le_of_lt hpos_uv)
  nlinarith

/-! ## Part 4: Theorem 3 — All-`n` Degree-3 Real-Stable `RR2` Beyond Real-Stability Preservers -/

/-- **THEOREM 3 (`realStable_deg3_upper_cutoff_rr2`)**:
For **every** `n ≥ 3`, every positive degree-3 homogeneous real-stable tensor `T : SymTensor 3 n`,
arbitrary positive external fields `c : Fin n → ℝ`, and arbitrary upper-cutoff weights
`β : Fin n → ℝ` with `0 ≤ β r ≤ 1` (so `w_r(k) = c_r^k` for `k ≤ 2` and `w_r(3) = β_r * c_r^3`,
which at `β_r = 0` is the interval cutoff `B_r ≤ 2` whose Borcea–Brändén symbol `1 + 3z + 3z²`
is **not** real-stable!), the tilted 2-block marginal table on every distinct pair `(u, v)`
is **globally `RR2`**! -/
theorem realStable_deg3_upper_cutoff_rr2 {n : ℕ} (hn : 3 ≤ n) (T : SymTensor 3 n)
    (hpos : ∀ a, 0 < T.coeff a) (hRS : RealStable T)
    (c β : Fin n → ℝ) (hc : ∀ j, 0 < c j) (hβ0 : ∀ j, 0 ≤ β j) (hβ1 : ∀ j, β j ≤ 1)
    (u v : Fin n) (huv : u ≠ v) :
    let w : Fin n → ℕ → ℝ := fun r k =>
      if k = 3 ∧ r ≠ u ∧ r ≠ v then β r * (c r) ^ 3 else (c r) ^ k
    RR2 (fun i j => ∑ x ∈ validCounts 3 n,
      if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0) := by
  intro w
  let M : ℕ → ℕ → ℝ := fun i j => ∑ x ∈ validCounts 3 n,
    if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0
  let M_raw : ℕ → ℕ → ℝ := fun i j => ∑ x ∈ validCounts 3 n,
    if x u = i ∧ x v = j then tensorCountLaw (scaleTensor c T) x else 0
  have hrr2_raw := realStable_merged_rr2 hn T hpos hRS c hc u v huv
  -- Key observation: for EVERY (i, j) ≠ (0, 0), no r ∉ {u, v} can have x r = 3 (since x u + x v ≥ 1)!
  -- Hence M i j = M_raw i j for ALL (i, j) ≠ (0, 0), and 0 ≤ M 0 0 ≤ M_raw 0 0!
  have heq_of_pos : ∀ i j, 0 < i + j → M i j = M_raw i j := by
    intro i j hij
    refine Finset.sum_congr rfl fun x hx => ?_
    by_cases h : x u = i ∧ x v = j
    · rw [if_pos h, if_pos h, tensorCountLaw_scaleTensor]
      congr 1
      refine Finset.prod_congr rfl fun r _ => ?_
      dsimp [w]
      rw [if_neg]
      rintro ⟨hxr3, hru, hrv⟩
      have htot := mem_validCounts.mp hx
      have hsub : ({u, v, r} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := x) hsub
      have hpair : ∑ q ∈ ({u, v, r} : Finset (Fin n)), x q = x u + x v + x r := by
        rw [Finset.sum_insert (by simp [huv, Ne.symm hru]),
            Finset.sum_insert (by simp [Ne.symm hrv]), Finset.sum_singleton]; ring
      rw [hpair, htot, h.1, h.2, hxr3] at hle; omega
    · rw [if_neg h, if_neg h]
  have h00_le : M 0 0 ≤ M_raw 0 0 := by
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases h : x u = 0 ∧ x v = 0
    · rw [if_pos h, if_pos h, tensorCountLaw_scaleTensor]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun a _ => by split_ifs; exact le_of_lt (hpos a); exact le_refl 0)
      refine Finset.prod_le_prod₀ (fun r _ => by dsimp [w]; split_ifs; exact mul_nonneg (hβ0 r) (pow_nonneg (le_of_lt (hc r)) _); exact pow_nonneg (le_of_lt (hc r)) _)
        fun r _ => ?_
      dsimp [w]; split_ifs with h3
      · rw [h3.1]; nlinarith [hβ1 r, pow_nonneg (le_of_lt (hc r)) 3]
      · exact le_refl _
    · rw [if_neg h, if_neg h]
  have hMraw_nn : ∀ i j, 0 ≤ M_raw i j := by
    intro i j; refine Finset.sum_nonneg fun x _ => ?_
    split_ifs
    · refine Finset.sum_nonneg fun a _ => ?_
      split_ifs; exact le_of_lt (scaleTensor_pos c hc T hpos a); exact le_refl 0
    · exact le_refl 0
  intro i₁ i₂ j₁ j₂ hi hj
  change M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁
  by_cases heq : i₁ = i₂ ∨ j₁ = j₂
  · rcases heq with rfl | rfl <;> linarith
  rw [heq_of_pos i₂ j₂ (by omega), heq_of_pos i₁ j₂ (by omega), heq_of_pos i₂ j₁ (by omega)]
  by_cases h00 : i₁ + j₁ = 0
  · have hi1 : i₁ = 0 := by omega
    have hj1 : j₁ = 0 := by omega
    subst hi1; subst hj1
    exact le_trans (mul_le_mul_of_nonneg_right h00_le (hMraw_nn i₂ j₂))
      (hrr2_raw 0 i₂ 0 j₂ hi hj)
  · rw [heq_of_pos i₁ j₁ (by omega)]
    exact hrr2_raw i₁ i₂ j₁ j₂ hi hj

end IntervalUrns.RealStableMultiBlock
