import research.IntervalUrns.StronglyRayleighSynthesis
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Exact Counterexamples to Scalar Root-Endpoint Monotonicity for Two-Sided Intervals `[1, 3]`

This module formalizes two exact, small, homogeneous Strongly Rayleigh counterexamples
(constructed from 4-particle Symmetric Exclusion Processes with fair `p = 1/2` swaps via
`sep_isStronglyRayleigh` from `StronglyRayleighSynthesis.lean`) showing that for the
non-stability-preserving two-sided interval `|ω ∩ R₁| ∈ [1, 3]` on a 4-element block `R₁`:

1. **Counterexample 1 (`counterexample_a1_interval_13`)**: On `n = 7` elements with `e = 0`, `f = 1`,
   `R₁ = {2, 3, 4, 5}`, `B = ∅`, `v = 6`, the smaller root `a₁` of the `k = 1` diagonal quadratic
   `F₁(t; S) = p₀₀(S) + (p₁₀(S) + p₀₁(S)) t + p₁₁(S) t²` satisfies
   `a₁(∅) = -2 < -1 - √2 / 2 = a₁({6})`,
   violating `a₁(B ∪ {v}) ≤ a₁(B)` (the root interval nests inward: `[-1.707, -0.293] ⊂ [-2, 0]`).

2. **Counterexample 2 (`counterexample_b1_interval_13`)**: On `n = 8` elements with `e = 0`, `f = 1`,
   `R₁ = {2, 3, 4, 5}`, `B = {6}`, `v = 7`, the larger root `b₁` of `F₁(t; S)` satisfies
   `b₁({6}) = -1 < -4 + √10 = b₁({6, 7})`,
   violating `b₁(B ∪ {v}) ≤ b₁(B)` (the root interval nests outward: `[-3, -1] ⊂ [-7.162, -0.838]`).
-/

open scoped BigOperators
open IntervalUrns.MobiusRayleighContraction
open IntervalUrns.StronglyRayleighGlobalCNA
open IntervalUrns.StronglyRayleighSynthesis

namespace IntervalUrns.IntervalRootMonoCounterexamples

/-! ## Part 1: Self-Adjointness of `sepStep` / `sepChain` -/

private lemma sepStep_map_invol {N : ℕ} (i j : Fin N) (T : Finset (Fin N)) :
    (T.map (Equiv.swap i j).toEmbedding).map (Equiv.swap i j).toEmbedding = T := by
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    simpa [Equiv.swap_apply_self] using hz
  · intro hx
    exact ⟨Equiv.swap i j x, ⟨x, hx, rfl⟩, by simp⟩

private lemma sepStep_sum_mul {N : ℕ} (i j : Fin N) (p : ℝ)
    (μ f : Finset (Fin N) → ℝ) :
    (∑ T : Finset (Fin N), sepStep i j p μ T * f T) =
      ∑ T : Finset (Fin N), μ T * sepStep i j p f T := by
  simp only [sepStep, add_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun T _ => by ring
  · let e : Finset (Fin N) ≃ Finset (Fin N) :=
      { toFun := fun T => T.map (Equiv.swap i j).toEmbedding
        invFun := fun T => T.map (Equiv.swap i j).toEmbedding
        left_inv := sepStep_map_invol i j
        right_inv := sepStep_map_invol i j }
    refine Fintype.sum_equiv e (fun T => p * μ (e T) * f T) (fun T => μ T * (p * f (e T))) fun T => ?_
    have hee : e (e T) = T := sepStep_map_invol i j T
    rw [hee]; ring

private lemma sepChain_sum_mul {N : ℕ} (steps : List (Fin N × Fin N × ℝ))
    (μ f : Finset (Fin N) → ℝ) :
    (∑ T : Finset (Fin N), sepChain steps μ T * f T) =
      ∑ T : Finset (Fin N), μ T * sepChain steps.reverse f T := by
  induction steps generalizing μ f with
  | nil => simp [sepChain]
  | cons s rest ih =>
    have hcons : sepChain (s :: rest) μ = sepChain rest (sepStep s.1 s.2.1 s.2.2 μ) := rfl
    have hrev : sepChain (s :: rest).reverse f =
        sepStep s.1 s.2.1 s.2.2 (sepChain rest.reverse f) := by
      simp [sepChain, List.reverse_cons]
    rw [hcons, hrev, ih, sepStep_sum_mul]

private lemma sepChain_delta_sum_mul {N : ℕ} (steps : List (Fin N × Fin N × ℝ))
    (T₀ : Finset (Fin N)) (f : Finset (Fin N) → ℝ) :
    (∑ T : Finset (Fin N), sepChain steps (fun T => if T = T₀ then 1 else 0) T * f T) =
      sepChain steps.reverse f T₀ := by
  rw [sepChain_sum_mul]
  rw [Finset.sum_eq_single T₀]
  · simp
  · intro T _ hT; simp [hT]
  · intro h; exact absurd (Finset.mem_univ T₀) h

/-! ## Part 2: Weighted `k = 1` Interval-Conditioned Quadratic & Its Roots -/

/-- The `k = 1` quadratic coefficient for `ω e = be`, `ω f = bf`, background `S`, and block `R₁`
conditioned on `L ≤ |ω ∩ R₁| ≤ U` (all other `true` coordinates must lie in `S ∪ R₁`). -/
def intervalCoeff {N : ℕ} (μ : (Fin N → Bool) → ℝ) (e f : Fin N)
    (S R₁ : Finset (Fin N)) (L U : ℕ) (be bf : Bool) : ℝ :=
  ∑ ω : Fin N → Bool,
    if ω e = be ∧ ω f = bf ∧
       (∀ k, k ≠ e → k ≠ f → ω k = true → k ∈ S ∪ R₁) ∧
       L ≤ (R₁.filter fun k => ω k = true).card ∧
       (R₁.filter fun k => ω k = true).card ≤ U
    then μ ω else 0

/-- Smaller root `a₁` of `p₀ + p₁ t + p₂ t²`. -/
noncomputable def quadSmallRoot (p₀ p₁ p₂ : ℝ) : ℝ :=
  (-p₁ - Real.sqrt (p₁ ^ 2 - 4 * p₀ * p₂)) / (2 * p₂)

/-- Larger root `b₁` of `p₀ + p₁ t + p₂ t²`. -/
noncomputable def quadLargeRoot (p₀ p₁ p₂ : ℝ) : ℝ :=
  (-p₁ + Real.sqrt (p₁ ^ 2 - 4 * p₀ * p₂)) / (2 * p₂)

/-! ## Part 3: Pure-`Nat` Computable Mirror on `Fin N → Bool` (Instant Kernel Evaluation) -/

/-- Pure computable swap on `Fin N → Bool`. -/
def swapBool {N : ℕ} (i j : Fin N) (ω : Fin N → Bool) : Fin N → Bool :=
  fun k => if k = i then ω j else if k = j then ω i else ω k

private lemma supportOfBool_swapBool {N : ℕ} (i j : Fin N) (ω : Fin N → Bool) :
    supportOfBool (swapBool i j ω) = (supportOfBool ω).map (Equiv.swap i j).toEmbedding := by
  ext k
  simp only [supportOfBool, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro hk
    refine ⟨Equiv.swap i j k, ?_, by simp⟩
    dsimp only [swapBool] at hk
    by_cases hki : k = i
    · subst hki; simpa [Equiv.swap_apply_left] using hk
    · by_cases hkj : k = j
      · subst hkj; simpa [hki, Equiv.swap_apply_right] using hk
      · simpa [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj] using hk
  · rintro ⟨m, hm, rfl⟩
    dsimp only [swapBool]
    by_cases hmi : m = i
    · subst hmi
      by_cases hij : j = m
      · subst hij; simpa using hm
      · simp [Equiv.swap_apply_left, hij, hm]
    · by_cases hmj : m = j
      · subst hmj; simp [Equiv.swap_apply_right, hm]
      · simp [Equiv.swap_apply_of_ne_of_ne hmi hmj, hmi, hmj, hm]

/-- Pure `Nat` binary-tree evaluator for fair (`p = 1/2`) SEP chains (counts hits out of `2^len`). -/
def sepCountHalf {N : ℕ} : List (Fin N × Fin N) → ((Fin N → Bool) → ℕ) → (Fin N → Bool) → ℕ
  | [], f, ω => f ω
  | (i, j) :: rest, f, ω => sepCountHalf rest f ω + sepCountHalf rest f (swapBool i j ω)

private lemma sepCountHalf_eq_sepChain {N : ℕ} (swaps : List (Fin N × Fin N))
    (fB : (Fin N → Bool) → ℕ) (fS : Finset (Fin N) → ℝ)
    (hcompat : ∀ ω : Fin N → Bool, (fB ω : ℝ) = fS (supportOfBool ω))
    (ω : Fin N → Bool) :
    (sepCountHalf swaps fB ω : ℝ) / (2 : ℝ) ^ swaps.length =
      sepChain (swaps.reverse.map fun s => (s.1, s.2, (1 / 2 : ℝ))) fS (supportOfBool ω) := by
  induction swaps generalizing ω with
  | nil => simp [sepCountHalf, sepChain, hcompat]
  | cons s rest ih =>
    rcases s with ⟨i, j⟩
    have hrev : ((i, j) :: rest).reverse.map (fun s => (s.1, s.2, (1 / 2 : ℝ))) =
        (rest.reverse.map fun s => (s.1, s.2, (1 / 2 : ℝ))) ++ [(i, j, (1 / 2 : ℝ))] := by
      simp [List.reverse_cons]
    have hfold : sepChain ((rest.reverse.map fun s => (s.1, s.2, (1 / 2 : ℝ))) ++ [(i, j, (1 / 2 : ℝ))])
        fS (supportOfBool ω) =
        sepStep i j (1 / 2 : ℝ)
          (sepChain (rest.reverse.map fun s => (s.1, s.2, (1 / 2 : ℝ))) fS) (supportOfBool ω) := by
      simp [sepChain, List.foldl_append]
    rw [hrev, hfold]
    dsimp only [sepStep, sepCountHalf]
    rw [← supportOfBool_swapBool i j ω, ← ih ω, ← ih (swapBool i j ω)]
    simp only [List.length_cons, pow_succ, Nat.cast_add]
    ring

/-- Computable `Nat` indicator for `intervalCoeff` on `Fin N → Bool`. -/
def intervalIndB {N : ℕ} (d : ℕ) (e f : Fin N) (S R₁ : List (Fin N))
    (L U : ℕ) (be bf : Bool) (ω : Fin N → Bool) : ℕ :=
  let cardAll := ((List.finRange N).filter fun k => ω k).length
  let cardR1 := (R₁.filter fun k => ω k).length
  let inSR := (List.finRange N).all fun k =>
    if k == e || k == f || !ω k then true else (S.elem k || R₁.elem k)
  if cardAll == d && (ω e == be) && (ω f == bf) && inSR && (L <= cardR1) && (cardR1 <= U)
  then 1 else 0

private lemma list_finRange_filter_length {N : ℕ} (p : Fin N → Bool) :
    ((List.finRange N).filter p).length = (Finset.univ.filter fun k : Fin N => p k = true).card := by
  have hnodup : ((List.finRange N).filter p).Nodup := (List.nodup_finRange N).filter p
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext k
  simp

private lemma list_filter_length_eq_finset {N : ℕ} {R₁ : List (Fin N)} (hnd : R₁.Nodup)
    (p : Fin N → Bool) :
    (R₁.filter p).length = (R₁.toFinset.filter fun k => p k = true).card := by
  rw [← List.toFinset_card_of_nodup (hnd.filter p)]
  congr 1
  ext k
  simp

private lemma intervalCoeff_sepHalf_eq_count {N d : ℕ} (ω₀ : Fin N → Bool)
    (swaps : List (Fin N × Fin N)) (e f : Fin N)
    (S R₁ : List (Fin N)) (hndR : R₁.Nodup) (L U : ℕ) (be bf : Bool) :
    intervalCoeff
        (toBoolMeasure d (sepChain (swaps.map fun s => (s.1, s.2, (1 / 2 : ℝ)))
          (fun T => if T = supportOfBool ω₀ then 1 else 0)))
        e f S.toFinset R₁.toFinset L U be bf =
      (sepCountHalf swaps (intervalIndB d e f S R₁ L U be bf) ω₀ : ℝ) / (2 : ℝ) ^ swaps.length := by
  let fS : Finset (Fin N) → ℝ := fun T => (intervalIndB d e f S R₁ L U be bf (fun k => decide (k ∈ T)) : ℝ)
  have hcompat : ∀ ω : Fin N → Bool, (intervalIndB d e f S R₁ L U be bf ω : ℝ) = fS (supportOfBool ω) := by
    intro ω
    dsimp only [fS]
    have hfun : (fun k => decide (k ∈ supportOfBool ω)) = ω := by
      funext k; cases h : ω k <;> simp [supportOfBool, h]
    rw [hfun]
  rw [sepCountHalf_eq_sepChain swaps _ fS hcompat ω₀]
  have hrev_map : (swaps.reverse.map fun s => (s.1, s.2, (1 / 2 : ℝ))) =
      (swaps.map fun s => (s.1, s.2, (1 / 2 : ℝ))).reverse := by
    rw [List.map_reverse]
  rw [hrev_map, ← sepChain_delta_sum_mul _ (supportOfBool ω₀) fS]
  unfold intervalCoeff toBoolMeasure
  rw [Fintype.sum_equiv (boolEquivFinset N) _
    (fun T : Finset (Fin N) =>
      sepChain (swaps.map fun s => (s.1, s.2, (1 / 2 : ℝ)))
        (fun T => if T = supportOfBool ω₀ then 1 else 0) T * fS T)]
  intro ω
  have hsup : boolEquivFinset N ω = supportOfBool ω := rfl
  rw [hsup, ← hcompat ω]
  dsimp only [intervalIndB]
  have hcard : ((List.finRange N).filter fun k => ω k).length = (supportOfBool ω).card := by
    rw [list_finRange_filter_length]; rfl
  have hcardR : (R₁.filter fun k => ω k).length = (R₁.toFinset.filter fun k => ω k = true).card :=
    list_filter_length_eq_finset hndR ω
  have hall : ((List.finRange N).all fun k =>
      if k == e || k == f || !ω k then true else (S.elem k || R₁.elem k)) = true ↔
      (∀ k, k ≠ e → k ≠ f → ω k = true → k ∈ S.toFinset ∪ R₁.toFinset) := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies]
    constructor
    · intro h k hke hkf hwk
      have hk := h k
      simp [hke, hkf, hwk] at hk
      simpa [Finset.mem_union] using hk
    · intro h k
      by_cases hke : k = e
      · simp [hke]
      · by_cases hkf : k = f
        · simp [hkf]
        · cases hwk : ω k
          · simp
          · have hmem := h k hke hkf hwk
            simp only [Finset.mem_union, List.mem_toFinset] at hmem
            simp [hke, hkf]
            rcases hmem with hs | hr
            · left; exact hs
            · right; exact hr
  rw [hcard, hcardR]
  have hiff :
      ((supportOfBool ω).card == d && (ω e == be) && (ω f == bf) &&
        ((List.finRange N).all fun k =>
          if k == e || k == f || !ω k then true else (S.elem k || R₁.elem k)) &&
        (L <= (R₁.toFinset.filter fun k => ω k = true).card) &&
        ((R₁.toFinset.filter fun k => ω k = true).card <= U)) = true ↔
      ((supportOfBool ω).card = d ∧ ω e = be ∧ ω f = bf ∧
        (∀ k, k ≠ e → k ≠ f → ω k = true → k ∈ S.toFinset ∪ R₁.toFinset) ∧
        L ≤ (R₁.toFinset.filter fun k => ω k = true).card ∧
        (R₁.toFinset.filter fun k => ω k = true).card ≤ U) := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hall]
    tauto
  by_cases hcond :
      (supportOfBool ω).card = d ∧ ω e = be ∧ ω f = bf ∧
      (∀ k, k ≠ e → k ≠ f → ω k = true → k ∈ S.toFinset ∪ R₁.toFinset) ∧
      L ≤ (R₁.toFinset.filter fun k => ω k = true).card ∧
      (R₁.toFinset.filter fun k => ω k = true).card ≤ U
  · have hb := hiff.mpr hcond
    have hrest : ω e = be ∧ ω f = bf ∧
      (∀ k, k ≠ e → k ≠ f → ω k = true → k ∈ S.toFinset ∪ R₁.toFinset) ∧
      L ≤ (R₁.toFinset.filter fun k => ω k = true).card ∧
      (R₁.toFinset.filter fun k => ω k = true).card ≤ U := hcond.2
    rw [hb]
    simp only [hcond.1, eq_true hrest, ↓reduceIte, Nat.cast_one, mul_one]
  · have hb : ((supportOfBool ω).card == d && (ω e == be) && (ω f == bf) &&
        ((List.finRange N).all fun k =>
          if k == e || k == f || !ω k then true else (S.elem k || R₁.elem k)) &&
        (L <= (R₁.toFinset.filter fun k => ω k = true).card) &&
        ((R₁.toFinset.filter fun k => ω k = true).card <= U)) = false :=
      Bool.eq_false_iff.mpr (fun hh => hcond (hiff.mp hh))
    simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, mul_zero]
    by_cases hc : (supportOfBool ω).card = d
    · have hnr : ¬(ω e = be ∧ ω f = bf ∧
        (∀ k, k ≠ e → k ≠ f → ω k = true → k ∈ S.toFinset ∪ R₁.toFinset) ∧
        L ≤ (R₁.toFinset.filter fun k => ω k = true).card ∧
        (R₁.toFinset.filter fun k => ω k = true).card ≤ U) := fun hr => hcond ⟨hc, hr⟩
      simp only [hnr, ↓reduceIte]
    · simp only [hc, ↓reduceIte, ite_self]

/-! ## Part 4: Counterexample 1 — `a₁(B ∪ {v}) > a₁(B)` for `[1, 3]` (`n = 7`) -/

def ce1InitB : Fin 7 → Bool := fun k => k == 1 || k == 3 || k == 4 || k == 5
def ce1Swaps : List (Fin 7 × Fin 7) := [(6, 0), (1, 2), (6, 4), (0, 3)]
def ce1R1L : List (Fin 7) := [2, 3, 4, 5]

/-- Counterexample 1 measure (4-particle SEP on `Fin 7` with 4 fair swaps). -/
noncomputable def ce1Measure : (Fin 7 → Bool) → ℝ :=
  toBoolMeasure 4 (sepChain (ce1Swaps.map fun s => (s.1, s.2, (1 / 2 : ℝ)))
    (fun T => if T = supportOfBool ce1InitB then 1 else 0))

theorem ce1Measure_isStronglyRayleigh : IsStronglyRayleigh 7 ce1Measure := by
  apply sep_isStronglyRayleigh (supportOfBool ce1InitB) (by decide)
  intro s hs
  simp only [ce1Swaps, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> norm_num

private lemma ce1_coeffs_empty :
    intervalCoeff ce1Measure 0 1 ([] : List (Fin 7)).toFinset ce1R1L.toFinset 1 3 false false = 0 ∧
    intervalCoeff ce1Measure 0 1 ([] : List (Fin 7)).toFinset ce1R1L.toFinset 1 3 true false +
      intervalCoeff ce1Measure 0 1 ([] : List (Fin 7)).toFinset ce1R1L.toFinset 1 3 false true = 1 / 4 ∧
    intervalCoeff ce1Measure 0 1 ([] : List (Fin 7)).toFinset ce1R1L.toFinset 1 3 true true = 1 / 8 := by
  dsimp only [ce1Measure]
  have hnd : ce1R1L.Nodup := by decide
  simp only [intervalCoeff_sepHalf_eq_count _ _ _ _ _ _ hnd]
  have h00 : sepCountHalf ce1Swaps (intervalIndB 4 0 1 [] ce1R1L 1 3 false false) ce1InitB = 0 := by decide
  have h10 : sepCountHalf ce1Swaps (intervalIndB 4 0 1 [] ce1R1L 1 3 true false) ce1InitB = 2 := by decide
  have h01 : sepCountHalf ce1Swaps (intervalIndB 4 0 1 [] ce1R1L 1 3 false true) ce1InitB = 2 := by decide
  have h11 : sepCountHalf ce1Swaps (intervalIndB 4 0 1 [] ce1R1L 1 3 true true) ce1InitB = 2 := by decide
  have hlen : ce1Swaps.length = 4 := rfl
  rw [h00, h10, h01, h11, hlen]
  norm_num

private lemma ce1_coeffs_six :
    intervalCoeff ce1Measure 0 1 ([6] : List (Fin 7)).toFinset ce1R1L.toFinset 1 3 false false = 1 / 8 ∧
    intervalCoeff ce1Measure 0 1 ([6] : List (Fin 7)).toFinset ce1R1L.toFinset 1 3 true false +
      intervalCoeff ce1Measure 0 1 ([6] : List (Fin 7)).toFinset ce1R1L.toFinset 1 3 false true = 1 / 2 ∧
    intervalCoeff ce1Measure 0 1 ([6] : List (Fin 7)).toFinset ce1R1L.toFinset 1 3 true true = 1 / 4 := by
  dsimp only [ce1Measure]
  have hnd : ce1R1L.Nodup := by decide
  simp only [intervalCoeff_sepHalf_eq_count _ _ _ _ _ _ hnd]
  have h00 : sepCountHalf ce1Swaps (intervalIndB 4 0 1 [6] ce1R1L 1 3 false false) ce1InitB = 2 := by decide
  have h101 : sepCountHalf ce1Swaps (intervalIndB 4 0 1 [6] ce1R1L 1 3 true false) ce1InitB +
      sepCountHalf ce1Swaps (intervalIndB 4 0 1 [6] ce1R1L 1 3 false true) ce1InitB = 8 := by decide
  have h11 : sepCountHalf ce1Swaps (intervalIndB 4 0 1 [6] ce1R1L 1 3 true true) ce1InitB = 4 := by decide
  have hlen : ce1Swaps.length = 4 := rfl
  have hsum : (sepCountHalf ce1Swaps (intervalIndB 4 0 1 [6] ce1R1L 1 3 true false) ce1InitB : ℝ) / (2 : ℝ) ^ ce1Swaps.length +
      (sepCountHalf ce1Swaps (intervalIndB 4 0 1 [6] ce1R1L 1 3 false true) ce1InitB : ℝ) / (2 : ℝ) ^ ce1Swaps.length =
      ((sepCountHalf ce1Swaps (intervalIndB 4 0 1 [6] ce1R1L 1 3 true false) ce1InitB +
        sepCountHalf ce1Swaps (intervalIndB 4 0 1 [6] ce1R1L 1 3 false true) ce1InitB : ℕ) : ℝ) / (2 : ℝ) ^ ce1Swaps.length := by
    push_cast; ring
  rw [hsum, h00, h101, h11, hlen]
  norm_num

/-- **Counterexample 1 (`counterexample_a1_interval_13`)**:
For the Strongly Rayleigh measure `ce1Measure` on `Fin 7` and two-sided interval `|ω ∩ R₁| ∈ [1, 3]`,
adding `v = 6` to `B = ∅` moves the smaller root `a₁` strictly RIGHT (`-2 < -1 - √2 / 2`). -/
theorem counterexample_a1_interval_13 :
    IsStronglyRayleigh 7 ce1Measure ∧
    quadSmallRoot
      (intervalCoeff ce1Measure 0 1 ∅ {2, 3, 4, 5} 1 3 false false)
      (intervalCoeff ce1Measure 0 1 ∅ {2, 3, 4, 5} 1 3 true false +
       intervalCoeff ce1Measure 0 1 ∅ {2, 3, 4, 5} 1 3 false true)
      (intervalCoeff ce1Measure 0 1 ∅ {2, 3, 4, 5} 1 3 true true) <
    quadSmallRoot
      (intervalCoeff ce1Measure 0 1 {6} {2, 3, 4, 5} 1 3 false false)
      (intervalCoeff ce1Measure 0 1 {6} {2, 3, 4, 5} 1 3 true false +
       intervalCoeff ce1Measure 0 1 {6} {2, 3, 4, 5} 1 3 false true)
      (intervalCoeff ce1Measure 0 1 {6} {2, 3, 4, 5} 1 3 true true) := by
  refine ⟨ce1Measure_isStronglyRayleigh, ?_⟩
  have hE : (∅ : Finset (Fin 7)) = ([] : List (Fin 7)).toFinset := by decide
  have hS : ({6} : Finset (Fin 7)) = ([6] : List (Fin 7)).toFinset := by decide
  have hR : ({2, 3, 4, 5} : Finset (Fin 7)) = ce1R1L.toFinset := by decide
  rw [hR, hS, hE,
      ce1_coeffs_empty.1, ce1_coeffs_empty.2.1, ce1_coeffs_empty.2.2,
      ce1_coeffs_six.1, ce1_coeffs_six.2.1, ce1_coeffs_six.2.2]
  unfold quadSmallRoot
  have hd1 : (1 / 4 : ℝ) ^ 2 - 4 * 0 * (1 / 8) = (1 / 4 : ℝ) ^ 2 := by norm_num
  have hd2 : (1 / 2 : ℝ) ^ 2 - 4 * (1 / 8) * (1 / 4) = 1 / 8 := by norm_num
  rw [hd1, hd2, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hsq2 : Real.sqrt (1 / 8 : ℝ) < 1 / 2 := by
    calc Real.sqrt (1 / 8 : ℝ) < Real.sqrt ((1 / 2 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
  linarith

/-! ## Part 5: Counterexample 2 — `b₁(B ∪ {v}) > b₁(B)` for `[1, 3]` (`n = 8`) -/

def ce2InitB : Fin 8 → Bool := fun k => k == 2 || k == 3 || k == 4 || k == 6
def ce2Swaps : List (Fin 8 × Fin 8) := [(7, 0), (7, 3), (0, 2), (0, 5), (4, 1)]
def ce2R1L : List (Fin 8) := [2, 3, 4, 5]

/-- Counterexample 2 measure (4-particle SEP on `Fin 8` with 5 fair swaps). -/
noncomputable def ce2Measure : (Fin 8 → Bool) → ℝ :=
  toBoolMeasure 4 (sepChain (ce2Swaps.map fun s => (s.1, s.2, (1 / 2 : ℝ)))
    (fun T => if T = supportOfBool ce2InitB then 1 else 0))

theorem ce2Measure_isStronglyRayleigh : IsStronglyRayleigh 8 ce2Measure := by
  apply sep_isStronglyRayleigh (supportOfBool ce2InitB) (by decide)
  intro s hs
  simp only [ce2Swaps, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma ce2_coeffs_six :
    intervalCoeff ce2Measure 0 1 ([6] : List (Fin 8)).toFinset ce2R1L.toFinset 1 3 false false = 3 / 16 ∧
    intervalCoeff ce2Measure 0 1 ([6] : List (Fin 8)).toFinset ce2R1L.toFinset 1 3 true false +
      intervalCoeff ce2Measure 0 1 ([6] : List (Fin 8)).toFinset ce2R1L.toFinset 1 3 false true = 1 / 4 ∧
    intervalCoeff ce2Measure 0 1 ([6] : List (Fin 8)).toFinset ce2R1L.toFinset 1 3 true true = 1 / 16 := by
  dsimp only [ce2Measure]
  have hnd : ce2R1L.Nodup := by decide
  simp only [intervalCoeff_sepHalf_eq_count _ _ _ _ _ _ hnd]
  have h00 : sepCountHalf ce2Swaps (intervalIndB 4 0 1 [6] ce2R1L 1 3 false false) ce2InitB = 6 := by decide
  have h101 : sepCountHalf ce2Swaps (intervalIndB 4 0 1 [6] ce2R1L 1 3 true false) ce2InitB +
      sepCountHalf ce2Swaps (intervalIndB 4 0 1 [6] ce2R1L 1 3 false true) ce2InitB = 8 := by decide
  have h11 : sepCountHalf ce2Swaps (intervalIndB 4 0 1 [6] ce2R1L 1 3 true true) ce2InitB = 2 := by decide
  have hlen : ce2Swaps.length = 5 := rfl
  have hsum : (sepCountHalf ce2Swaps (intervalIndB 4 0 1 [6] ce2R1L 1 3 true false) ce2InitB : ℝ) / (2 : ℝ) ^ ce2Swaps.length +
      (sepCountHalf ce2Swaps (intervalIndB 4 0 1 [6] ce2R1L 1 3 false true) ce2InitB : ℝ) / (2 : ℝ) ^ ce2Swaps.length =
      ((sepCountHalf ce2Swaps (intervalIndB 4 0 1 [6] ce2R1L 1 3 true false) ce2InitB +
        sepCountHalf ce2Swaps (intervalIndB 4 0 1 [6] ce2R1L 1 3 false true) ce2InitB : ℕ) : ℝ) / (2 : ℝ) ^ ce2Swaps.length := by
    push_cast; ring
  rw [hsum, h00, h101, h11, hlen]
  norm_num

private lemma ce2_coeffs_six_seven :
    intervalCoeff ce2Measure 0 1 ([6, 7] : List (Fin 8)).toFinset ce2R1L.toFinset 1 3 false false = 3 / 8 ∧
    intervalCoeff ce2Measure 0 1 ([6, 7] : List (Fin 8)).toFinset ce2R1L.toFinset 1 3 true false +
      intervalCoeff ce2Measure 0 1 ([6, 7] : List (Fin 8)).toFinset ce2R1L.toFinset 1 3 false true = 1 / 2 ∧
    intervalCoeff ce2Measure 0 1 ([6, 7] : List (Fin 8)).toFinset ce2R1L.toFinset 1 3 true true = 1 / 16 := by
  dsimp only [ce2Measure]
  have hnd : ce2R1L.Nodup := by decide
  simp only [intervalCoeff_sepHalf_eq_count _ _ _ _ _ _ hnd]
  have h00 : sepCountHalf ce2Swaps (intervalIndB 4 0 1 [6, 7] ce2R1L 1 3 false false) ce2InitB = 12 := by decide
  have h101 : sepCountHalf ce2Swaps (intervalIndB 4 0 1 [6, 7] ce2R1L 1 3 true false) ce2InitB +
      sepCountHalf ce2Swaps (intervalIndB 4 0 1 [6, 7] ce2R1L 1 3 false true) ce2InitB = 16 := by decide
  have h11 : sepCountHalf ce2Swaps (intervalIndB 4 0 1 [6, 7] ce2R1L 1 3 true true) ce2InitB = 2 := by decide
  have hlen : ce2Swaps.length = 5 := rfl
  have hsum : (sepCountHalf ce2Swaps (intervalIndB 4 0 1 [6, 7] ce2R1L 1 3 true false) ce2InitB : ℝ) / (2 : ℝ) ^ ce2Swaps.length +
      (sepCountHalf ce2Swaps (intervalIndB 4 0 1 [6, 7] ce2R1L 1 3 false true) ce2InitB : ℝ) / (2 : ℝ) ^ ce2Swaps.length =
      ((sepCountHalf ce2Swaps (intervalIndB 4 0 1 [6, 7] ce2R1L 1 3 true false) ce2InitB +
        sepCountHalf ce2Swaps (intervalIndB 4 0 1 [6, 7] ce2R1L 1 3 false true) ce2InitB : ℕ) : ℝ) / (2 : ℝ) ^ ce2Swaps.length := by
    push_cast; ring
  rw [hsum, h00, h101, h11, hlen]
  norm_num

/-- **Counterexample 2 (`counterexample_b1_interval_13`)**:
For the Strongly Rayleigh measure `ce2Measure` on `Fin 8` and two-sided interval `|ω ∩ R₁| ∈ [1, 3]`,
adding `v = 7` to `B = {6}` moves the larger root `b₁` strictly RIGHT (`-1 < -4 + √10`). -/
theorem counterexample_b1_interval_13 :
    IsStronglyRayleigh 8 ce2Measure ∧
    quadLargeRoot
      (intervalCoeff ce2Measure 0 1 {6} {2, 3, 4, 5} 1 3 false false)
      (intervalCoeff ce2Measure 0 1 {6} {2, 3, 4, 5} 1 3 true false +
       intervalCoeff ce2Measure 0 1 {6} {2, 3, 4, 5} 1 3 false true)
      (intervalCoeff ce2Measure 0 1 {6} {2, 3, 4, 5} 1 3 true true) <
    quadLargeRoot
      (intervalCoeff ce2Measure 0 1 {6, 7} {2, 3, 4, 5} 1 3 false false)
      (intervalCoeff ce2Measure 0 1 {6, 7} {2, 3, 4, 5} 1 3 true false +
       intervalCoeff ce2Measure 0 1 {6, 7} {2, 3, 4, 5} 1 3 false true)
      (intervalCoeff ce2Measure 0 1 {6, 7} {2, 3, 4, 5} 1 3 true true) := by
  refine ⟨ce2Measure_isStronglyRayleigh, ?_⟩
  have hS1 : ({6} : Finset (Fin 8)) = ([6] : List (Fin 8)).toFinset := by decide
  have hS2 : ({6, 7} : Finset (Fin 8)) = ([6, 7] : List (Fin 8)).toFinset := by decide
  have hR : ({2, 3, 4, 5} : Finset (Fin 8)) = ce2R1L.toFinset := by decide
  rw [hR, hS2, hS1,
      ce2_coeffs_six.1, ce2_coeffs_six.2.1, ce2_coeffs_six.2.2,
      ce2_coeffs_six_seven.1, ce2_coeffs_six_seven.2.1, ce2_coeffs_six_seven.2.2]
  unfold quadLargeRoot
  have hd1 : (1 / 4 : ℝ) ^ 2 - 4 * (3 / 16) * (1 / 16) = (1 / 8 : ℝ) ^ 2 := by norm_num
  have hd2 : (1 / 2 : ℝ) ^ 2 - 4 * (3 / 8) * (1 / 16) = 5 / 32 := by norm_num
  rw [hd1, hd2, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  have hsq2 : (3 / 8 : ℝ) < Real.sqrt (5 / 32 : ℝ) := by
    calc (3 / 8 : ℝ) = Real.sqrt ((3 / 8 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (5 / 32 : ℝ) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
  linarith

end IntervalUrns.IntervalRootMonoCounterexamples
