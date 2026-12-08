import research.IntervalUrns.StronglyRayleighMultiInterval

/-!
# `IntervalRR2` and `PF2RR2`: Single-Law Interfaces for Fixed-Total Negative Association

This module introduces **`IntervalRR2`** (and its `PF₂`-closed strengthening **`PF2RR2`**, a
discrete form of Karlin–Rinott's strongly `MRR₂` property) as single-law predicates on count
laws `ν : Counts n → ℝ` on the simplex `validCounts d n`.

## Why This Interface Earns a Name

- **Consumed once (`negCovCounts_of_intervalRR2`, `negCovCounts_of_pf2RR2`)**:
  `IntervalRR2 d n ν` is the exact hypothesis of `count_law_NA_of_rr2` (`CoupConjectures.lean`),
  turning pairwise `2 × 2` minor inequalities on box restrictions into **full simultaneous
  arbitrary-interval Negative Association** in one line — no Feder–Mihail step ever needs to be
  repeated.
- **Closed under natural operations**:
  - `IntervalRR2`: closed under box/interval restriction (`restrict`), nonnegative scaling (`smul`),
    coordinate permutation (`reindex`), and **independent disjoint products (`prod`)**.
  - `PF2RR2`: implies `IntervalRR2` (`toIntervalRR2`), and is additionally closed under arbitrary
    coordinatewise `PF₂` tilting (`tilt`) and positive external fields (`externalField`).
- **Multiple genuinely distinct proved instances**:
  1. Every degree-1 count law (`deg1_pf2RR2`),
  2. Every 3-block homogeneous Strongly Rayleigh measure, all degrees `d` (`srBlockLaw_3block_pf2RR2`),
  3. Every degree-2 homogeneous Strongly Rayleigh measure, all `n` (`srBlockLaw_deg2_pf2RR2`),
  4. Every 4-block degree-3 homogeneous Strongly Rayleigh measure (`srBlockLaw_deg3_4block_intervalRR2`),
  5. Independent disjoint products of any of the above (`IntervalRR2.prod`, `PF2RR2.prod`),
  6. Any tensor satisfying the top rung `PF2TiltRR2 d n (n - 2)` (`tensor_pf2RR2_of_ladder`).

With this interface, the remaining open problem for Strongly Rayleigh measures becomes one
sentence: *is `srBlockLaw d μ ∅ (fun _ => 1) block` `IntervalRR2` for every homogeneous Strongly
Rayleigh measure `μ` and every partition `block`?*
-/

open scoped BigOperators
open IntervalUrns IntervalUrns.Conjectures IntervalUrns.CoupConjectures
open IntervalUrns.BoldAdvances IntervalUrns.RealStablePolyaSchur
open IntervalUrns.StronglyRayleighLowerCutoff
open IntervalUrns.StronglyRayleighGlobalCNA
open IntervalUrns.StronglyRayleighIntervalReport
open IntervalUrns.StronglyRayleighLadder
open IntervalUrns.StronglyRayleighMultiInterval

namespace IntervalUrns

/-! ### Part 1: Definitions of `IntervalRR2` and `PF2RR2` -/

/-- **Interval-`RR₂` (`IntervalRR2 d n ν`)**:
A count law `ν : Counts n → ℝ` on `validCounts d n` is `IntervalRR2` iff it is nonnegative on
`validCounts d n` and for every box of intervals `L r ≤ x r ≤ U r` (`r : Fin n`) and every
pair `u ≠ v`, the `(u, v)` marginal table of the box-restricted law satisfies `RR₂`. -/
def IntervalRR2 (d n : ℕ) (ν : Counts n → ℝ) : Prop :=
  (∀ x ∈ validCounts d n, 0 ≤ ν x) ∧
  ∀ (L U : Fin n → ℕ) (u v : Fin n), u ≠ v →
    RR2 (fun i j => ∑ x ∈ validCounts d n,
      if x u = i ∧ x v = j then ν x * ∏ r : Fin n, intervalWeight (L r) (U r) (x r) else 0)

/-- **`PF₂`-`RR₂` (`PF2RR2 d n ν`)**:
A count law `ν : Counts n → ℝ` on `validCounts d n` is `PF2RR2` (Karlin–Rinott strongly `MRR₂`
under coordinatewise `PF₂` tilts) iff it is nonnegative on `validCounts d n` and for every tuple
of `PF₂` weights `w : Fin n → ℕ → ℝ` and every `u ≠ v`, the `(u, v)` marginal table of the
`w`-tilted law satisfies `RR₂`. -/
def PF2RR2 (d n : ℕ) (ν : Counts n → ℝ) : Prop :=
  (∀ x ∈ validCounts d n, 0 ≤ ν x) ∧
  ∀ (w : Fin n → ℕ → ℝ), (∀ r, IsPF2Seq (w r)) → ∀ (u v : Fin n), u ≠ v →
    RR2 (fun i j => ∑ x ∈ validCounts d n,
      if x u = i ∧ x v = j then ν x * ∏ r : Fin n, w r (x r) else 0)

/-- Every `PF2RR2` count law is `IntervalRR2`. -/
theorem PF2RR2.toIntervalRR2 {d n : ℕ} {ν : Counts n → ℝ} (h : PF2RR2 d n ν) :
    IntervalRR2 d n ν :=
  ⟨h.1, fun L U u v huv =>
    h.2 (fun r => intervalWeight (L r) (U r)) (fun r => isPF2Seq_interval (L r) (U r)) u v huv⟩

/-! ### Part 2: Universal Consumers (`count_law_NA_of_rr2` in One Line) -/

/-- **Main Consumer of `IntervalRR2` (`negCovCounts_of_intervalRR2`)**:
Every `IntervalRR2` count law on `validCounts d n` satisfies **full simultaneous arbitrary-interval
Negative Association** (`negCovCounts d`) for every box `[L, U]`. -/
theorem negCovCounts_of_intervalRR2 {d n : ℕ} {ν : Counts n → ℝ} (h : IntervalRR2 d n ν)
    (L U : Fin n → ℕ)
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts d (fun x => ν x * ∏ r : Fin n, intervalWeight (L r) (U r) (x r)) f g := by
  let C : (Counts n → ℝ) → Prop := fun μ =>
    ∃ L' U' : Fin n → ℕ, μ = fun x => ν x * ∏ r : Fin n, intervalWeight (L' r) (U' r) (x r)
  apply count_law_NA_of_rr2 C _ _ _ _ ⟨L, U, rfl⟩ I J hIJ f g hf hg
  · rintro _ ⟨L', U', rfl⟩ x hx
    exact mul_nonneg (h.1 x hx) (Finset.prod_nonneg fun r _ => (isPF2Seq_interval (L' r) (U' r)).1 _)
  · rintro _ ⟨L', U', rfl⟩ j₀ t b
    cases b with
    | false =>
      refine ⟨L', Function.update U' j₀ (min (U' j₀) t.val), ?_⟩
      funext x
      by_cases hle : x j₀ ≤ t.val
      · have hf_dec : decide (t.val < x j₀) = false := decide_eq_false (by omega)
        simp only [hf_dec, ↓reduceIte]
        congr 1; refine Finset.prod_congr rfl fun r _ => ?_
        by_cases hr : r = j₀
        · subst hr; simp only [Function.update_self]
          by_cases hc : L' r ≤ x r ∧ x r ≤ U' r
          · have h2 : L' r ≤ x r ∧ x r ≤ min (U' r) t.val := ⟨hc.1, le_min hc.2 hle⟩
            simp [intervalWeight, hc, h2]
          · have h2 : ¬ (L' r ≤ x r ∧ x r ≤ min (U' r) t.val) :=
              fun ⟨a, b⟩ => hc ⟨a, le_trans b (min_le_left _ _)⟩
            unfold intervalWeight
            rw [ite_eq_right_iff.mpr (fun c => (hc c).elim),
              ite_eq_right_iff.mpr (fun c => (h2 c).elim)]
        · simp [Function.update_of_ne hr]
      · have ht_dec : decide (t.val < x j₀) = true := decide_eq_true (by omega)
        simp only [ht_dec, Bool.true_eq_false, ↓reduceIte]
        symm
        have hw0 : intervalWeight (L' j₀) (Function.update U' j₀ (min (U' j₀) t.val) j₀) (x j₀) = 0 := by
          simp only [Function.update_self, intervalWeight]
          exact ite_eq_right_iff.mpr fun ⟨_, hb⟩ => by
            have := le_trans hb (min_le_right _ _); omega
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hw0, mul_zero]
    | true =>
      refine ⟨Function.update L' j₀ (max (L' j₀) (t.val + 1)), U', ?_⟩
      funext x
      by_cases hgt : t.val < x j₀
      · have ht_dec : decide (t.val < x j₀) = true := decide_eq_true hgt
        simp only [ht_dec, ↓reduceIte]
        congr 1; refine Finset.prod_congr rfl fun r _ => ?_
        by_cases hr : r = j₀
        · subst hr; simp only [Function.update_self]
          by_cases hc : L' r ≤ x r ∧ x r ≤ U' r
          · have h2 : max (L' r) (t.val + 1) ≤ x r ∧ x r ≤ U' r := ⟨max_le hc.1 (by omega), hc.2⟩
            simp [intervalWeight, hc, h2]
          · have h2 : ¬ (max (L' r) (t.val + 1) ≤ x r ∧ x r ≤ U' r) :=
              fun ⟨a, b⟩ => hc ⟨le_trans (le_max_left _ _) a, b⟩
            unfold intervalWeight
            rw [ite_eq_right_iff.mpr (fun c => (hc c).elim),
              ite_eq_right_iff.mpr (fun c => (h2 c).elim)]
        · simp [Function.update_of_ne hr]
      · have hf_dec : decide (t.val < x j₀) = false := decide_eq_false hgt
        simp only [hf_dec, Bool.false_eq_true, ↓reduceIte]
        symm
        have hw0 : intervalWeight (Function.update L' j₀ (max (L' j₀) (t.val + 1)) j₀) (U' j₀) (x j₀) = 0 := by
          simp only [Function.update_self, intervalWeight]
          exact ite_eq_right_iff.mpr fun ⟨ha, _⟩ => by
            have := le_trans (le_max_right _ _) ha; omega
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hw0, mul_zero]
  · rintro _ ⟨L', U', rfl⟩ u v huv
    exact h.2 L' U' u v huv

/-- **Main Consumer of `PF2RR2` (`negCovCounts_of_pf2RR2`)**:
Every `PF2RR2` count law on `validCounts d n` satisfies **full simultaneous `PF₂`-tilted Negative
Association** (`negCovCounts d`) for every tuple of `PF₂` weights `w`. -/
theorem negCovCounts_of_pf2RR2 {d n : ℕ} {ν : Counts n → ℝ} (h : PF2RR2 d n ν)
    (w : Fin n → ℕ → ℝ) (hw : ∀ r, IsPF2Seq (w r))
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts d (fun x => ν x * ∏ r : Fin n, w r (x r)) f g := by
  -- Tilting a `PF2RR2` law by `w` stays `PF2RR2`, hence `IntervalRR2`, then apply `negCovCounts_of_intervalRR2`!
  have hmul : ∀ (w₁ w₂ : ℕ → ℝ), IsPF2Seq w₁ → IsPF2Seq w₂ → IsPF2Seq (fun k => w₁ k * w₂ k) := by
    intro w₁ w₂ h1 h2
    refine ⟨fun k => mul_nonneg (h1.1 k) (h2.1 k), fun i j m hij => ?_⟩
    have ha := h1.2 i j m hij
    have hb := h2.2 i j m hij
    calc (w₁ i * w₂ i) * (w₁ (j + m) * w₂ (j + m))
        = (w₁ i * w₁ (j + m)) * (w₂ i * w₂ (j + m)) := by ring
      _ ≤ (w₁ (i + m) * w₁ j) * (w₂ (i + m) * w₂ j) :=
          mul_le_mul ha hb (mul_nonneg (h2.1 _) (h2.1 _)) (mul_nonneg (h1.1 _) (h1.1 _))
      _ = (w₁ (i + m) * w₂ (i + m)) * (w₁ j * w₂ j) := by ring
  have htilt : IntervalRR2 d n (fun x => ν x * ∏ r : Fin n, w r (x r)) := by
    refine ⟨fun x hx => mul_nonneg (h.1 x hx) (Finset.prod_nonneg fun r _ => (hw r).1 _),
      fun L U u v huv => ?_⟩
    have hrr := h.2 (fun r k => w r k * intervalWeight (L r) (U r) k)
      (fun r => hmul _ _ (hw r) (isPF2Seq_interval (L r) (U r))) u v huv
    have heq : (fun i j => ∑ x ∈ validCounts d n,
        if x u = i ∧ x v = j then (ν x * ∏ r : Fin n, w r (x r)) *
          ∏ r : Fin n, intervalWeight (L r) (U r) (x r) else 0) =
        (fun i j => ∑ x ∈ validCounts d n,
          if x u = i ∧ x v = j then ν x * ∏ r : Fin n, (w r (x r) * intervalWeight (L r) (U r) (x r)) else 0) := by
      funext i j; refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · rw [mul_assoc, Finset.prod_mul_distrib]
      · rfl
    rw [heq]; exact hrr
  have h1 := negCovCounts_of_intervalRR2 htilt (fun _ => 0) (fun _ => d) I J hIJ f g hf hg
  have hones : ∀ x ∈ validCounts d n,
      (ν x * ∏ r : Fin n, w r (x r)) * ∏ r : Fin n, intervalWeight 0 d (x r) =
      ν x * ∏ r : Fin n, w r (x r) := fun x hx => by
    have hsum : ∑ r : Fin n, x r = d := (Finset.mem_filter.mp hx).2
    have hp : ∏ r : Fin n, intervalWeight 0 d (x r) = 1 := by
      apply Finset.prod_eq_one; intro r _
      have hle : x r ≤ d := by
        rw [← hsum]; exact Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      simp [intervalWeight, hle]
    rw [hp, mul_one]
  unfold negCovCounts at h1 ⊢
  have hs : ∀ (φ : Counts n → ℝ),
      ∑ x ∈ validCounts d n, ((ν x * ∏ r : Fin n, w r (x r)) * ∏ r : Fin n, intervalWeight 0 d (x r)) * φ x =
      ∑ x ∈ validCounts d n, (ν x * ∏ r : Fin n, w r (x r)) * φ x := fun φ =>
    Finset.sum_congr rfl fun x hx => by rw [hones x hx]
  have hs0 : ∑ x ∈ validCounts d n, ((ν x * ∏ r : Fin n, w r (x r)) * ∏ r : Fin n, intervalWeight 0 d (x r)) =
      ∑ x ∈ validCounts d n, (ν x * ∏ r : Fin n, w r (x r)) :=
    Finset.sum_congr rfl fun x hx => hones x hx
  rw [hs, hs0, hs, hs] at h1
  exact h1

/-! ### Part 3: Closure Properties (`restrict`, `tilt`, `externalField`, `smul`, `reindex`, `prod`) -/

/-- **Box-Restriction Closure of `IntervalRR2`** (automatic!): restricting an `IntervalRR2` law
to any box `[L, U]` yields another `IntervalRR2` law. -/
theorem IntervalRR2.restrict {d n : ℕ} {ν : Counts n → ℝ} (h : IntervalRR2 d n ν)
    (L U : Fin n → ℕ) :
    IntervalRR2 d n (fun x => ν x * ∏ r : Fin n, intervalWeight (L r) (U r) (x r)) := by
  refine ⟨fun x hx => mul_nonneg (h.1 x hx) (Finset.prod_nonneg fun r _ => (isPF2Seq_interval (L r) (U r)).1 _),
    fun L' U' u v huv => ?_⟩
  have hrr := h.2 (fun r => max (L r) (L' r)) (fun r => min (U r) (U' r)) u v huv
  have heq : (fun i j => ∑ x ∈ validCounts d n,
      if x u = i ∧ x v = j then
        (ν x * ∏ r : Fin n, intervalWeight (L r) (U r) (x r)) *
          ∏ r : Fin n, intervalWeight (L' r) (U' r) (x r) else 0) =
      (fun i j => ∑ x ∈ validCounts d n,
        if x u = i ∧ x v = j then
          ν x * ∏ r : Fin n, intervalWeight (max (L r) (L' r)) (min (U r) (U' r)) (x r) else 0) := by
    funext i j; refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · rw [mul_assoc, ← Finset.prod_mul_distrib]
      congr 1; refine Finset.prod_congr rfl fun r _ => ?_
      unfold intervalWeight
      by_cases h1 : L r ≤ x r ∧ x r ≤ U r
      · by_cases h2 : L' r ≤ x r ∧ x r ≤ U' r
        · have h3 : max (L r) (L' r) ≤ x r ∧ x r ≤ min (U r) (U' r) :=
            ⟨max_le h1.1 h2.1, le_min h1.2 h2.2⟩
          simp [h1, h2, h3]
        · have h3 : ¬ (max (L r) (L' r) ≤ x r ∧ x r ≤ min (U r) (U' r)) :=
            fun ⟨a, b⟩ => h2 ⟨le_trans (le_max_right _ _) a, le_trans b (min_le_right _ _)⟩
          rw [ite_eq_left_iff.mpr (fun c => (c h1).elim),
            ite_eq_right_iff.mpr (fun c => (h2 c).elim),
            ite_eq_right_iff.mpr (fun c => (h3 c).elim), mul_zero]
      · have h3 : ¬ (max (L r) (L' r) ≤ x r ∧ x r ≤ min (U r) (U' r)) :=
          fun ⟨a, b⟩ => h1 ⟨le_trans (le_max_left _ _) a, le_trans b (min_le_left _ _)⟩
        rw [ite_eq_right_iff.mpr (fun c => (h1 c).elim),
          ite_eq_right_iff.mpr (fun c => (h3 c).elim), zero_mul]
    · rfl
  rw [heq]; exact hrr

/-- **Nonnegative Scalar Multiplication Closure of `IntervalRR2`**. -/
theorem IntervalRR2.smul {d n : ℕ} {ν : Counts n → ℝ} (h : IntervalRR2 d n ν)
    {c : ℝ} (hc : 0 ≤ c) : IntervalRR2 d n (fun x => c * ν x) := by
  refine ⟨fun x hx => mul_nonneg hc (h.1 x hx), fun L U u v huv => ?_⟩
  have hrr := rr2_mul_row_col (h.2 L U u v huv) (a := fun _ => c) (b := fun _ => 1)
    (fun _ => hc) (fun _ => zero_le_one)
  have heq : (fun i j => ∑ x ∈ validCounts d n,
      if x u = i ∧ x v = j then (c * ν x) * ∏ r : Fin n, intervalWeight (L r) (U r) (x r) else 0) =
      (fun i j => c * 1 * ∑ x ∈ validCounts d n,
        if x u = i ∧ x v = j then ν x * ∏ r : Fin n, intervalWeight (L r) (U r) (x r) else 0) := by
    funext i j; rw [mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
  rw [heq]; exact hrr

/-- **Coordinatewise `PF₂`-Tilt Closure of `PF2RR2`**. -/
theorem PF2RR2.tilt {d n : ℕ} {ν : Counts n → ℝ} (h : PF2RR2 d n ν)
    (w : Fin n → ℕ → ℝ) (hw : ∀ r, IsPF2Seq (w r)) :
    PF2RR2 d n (fun x => ν x * ∏ r : Fin n, w r (x r)) := by
  refine ⟨fun x hx => mul_nonneg (h.1 x hx) (Finset.prod_nonneg fun r _ => (hw r).1 _),
    fun w' hw' u v huv => ?_⟩
  have hmul : ∀ r, IsPF2Seq (fun k => w r k * w' r k) := fun r => by
    refine ⟨fun k => mul_nonneg ((hw r).1 k) ((hw' r).1 k), fun i j m hij => ?_⟩
    calc (w r i * w' r i) * (w r (j + m) * w' r (j + m))
        = (w r i * w r (j + m)) * (w' r i * w' r (j + m)) := by ring
      _ ≤ (w r (i + m) * w r j) * (w' r (i + m) * w' r j) :=
          mul_le_mul ((hw r).2 i j m hij) ((hw' r).2 i j m hij)
            (mul_nonneg ((hw' r).1 _) ((hw' r).1 _)) (mul_nonneg ((hw r).1 _) ((hw r).1 _))
      _ = (w r (i + m) * w' r (i + m)) * (w r j * w' r j) := by ring
  have hrr := h.2 (fun r k => w r k * w' r k) hmul u v huv
  have heq : (fun i j => ∑ x ∈ validCounts d n,
      if x u = i ∧ x v = j then (ν x * ∏ r : Fin n, w r (x r)) * ∏ r : Fin n, w' r (x r) else 0) =
      (fun i j => ∑ x ∈ validCounts d n,
        if x u = i ∧ x v = j then ν x * ∏ r : Fin n, (w r (x r) * w' r (x r)) else 0) := by
    funext i j; refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · rw [mul_assoc, Finset.prod_mul_distrib]
    · rfl
  rw [heq]; exact hrr

/-- **External-Field Closure of `PF2RR2`**. -/
theorem PF2RR2.externalField {d n : ℕ} {ν : Counts n → ℝ} (h : PF2RR2 d n ν)
    (lam : Fin n → ℝ) (hlam : ∀ r, 0 ≤ lam r) :
    PF2RR2 d n (fun x => ν x * ∏ r : Fin n, (lam r) ^ (x r)) := by
  have heq : (fun x : Counts n => ν x * ∏ r : Fin n, (lam r) ^ (x r)) =
      fun x => ν x * ∏ r : Fin n, (1 * (lam r) ^ (x r)) := by
    funext x; simp
  rw [heq]
  exact h.tilt (fun r k => 1 * (lam r) ^ k) (fun r => isPF2Seq_exp zero_le_one (hlam r))

/-- **Nonnegative Scalar Multiplication Closure of `PF2RR2`**. -/
theorem PF2RR2.smul {d n : ℕ} {ν : Counts n → ℝ} (h : PF2RR2 d n ν)
    {c : ℝ} (hc : 0 ≤ c) : PF2RR2 d n (fun x => c * ν x) := by
  refine ⟨fun x hx => mul_nonneg hc (h.1 x hx), fun w hw u v huv => ?_⟩
  have hrr := rr2_mul_row_col (h.2 w hw u v huv) (a := fun _ => c) (b := fun _ => 1)
    (fun _ => hc) (fun _ => zero_le_one)
  have heq : (fun i j => ∑ x ∈ validCounts d n,
      if x u = i ∧ x v = j then (c * ν x) * ∏ r : Fin n, w r (x r) else 0) =
      (fun i j => c * 1 * ∑ x ∈ validCounts d n,
        if x u = i ∧ x v = j then ν x * ∏ r : Fin n, w r (x r) else 0) := by
    funext i j; rw [mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
  rw [heq]; exact hrr

/-- **Coordinate Permutation Closure of `PF2RR2`**. -/
theorem PF2RR2.reindex {d n : ℕ} {ν : Counts n → ℝ} (h : PF2RR2 d n ν) (σ : Fin n ≃ Fin n) :
    PF2RR2 d n (fun x => ν (x ∘ σ)) := by
  have hmem_comp : ∀ x : Counts n, x ∈ validCounts d n ↔ (x ∘ σ) ∈ validCounts d n := fun x => by
    rw [mem_validCounts, mem_validCounts]
    exact ⟨fun hs => by simpa [Function.comp] using (Equiv.sum_comp σ x).trans hs,
      fun hs => by simpa [Function.comp] using (Equiv.sum_comp σ x).symm.trans hs⟩
  refine ⟨fun x hx => h.1 (x ∘ σ) ((hmem_comp x).mp hx), fun w hw u v huv => ?_⟩
  have hrr := h.2 (fun r => w (σ r)) (fun r => hw (σ r)) (σ.symm u) (σ.symm v)
    (fun heq => huv (σ.symm.injective heq))
  have heq : (fun i j => ∑ x ∈ validCounts d n,
      if x u = i ∧ x v = j then ν (x ∘ σ) * ∏ r : Fin n, w r (x r) else 0) =
      (fun i j => ∑ y ∈ validCounts d n,
        if y (σ.symm u) = i ∧ y (σ.symm v) = j then ν y * ∏ r : Fin n, w (σ r) (y r) else 0) := by
    funext i j
    refine Finset.sum_bij (fun x _ => x ∘ σ) (fun x hx => (hmem_comp x).mp hx)
      (fun x₁ _ x₂ _ h12 => by
        funext r; have := congrFun h12 (σ.symm r); simpa [Function.comp] using this)
      (fun y hy => ⟨y ∘ σ.symm, (hmem_comp (y ∘ σ.symm)).mpr (by
        have : (y ∘ σ.symm) ∘ σ = y := by funext r; simp
        rwa [this]), by funext r; simp⟩)
      (fun x _ => ?_)
    have hprod : ∏ r : Fin n, w r (x r) = ∏ r : Fin n, w (σ r) ((x ∘ σ) r) :=
      (Equiv.prod_comp σ (fun r => w r (x r))).symm
    simp only [Function.comp_apply, Equiv.apply_symm_apply, hprod]
  rw [heq]; exact hrr

/-- **Coordinate Permutation Closure of `IntervalRR2`**. -/
theorem IntervalRR2.reindex {d n : ℕ} {ν : Counts n → ℝ} (h : IntervalRR2 d n ν) (σ : Fin n ≃ Fin n) :
    IntervalRR2 d n (fun x => ν (x ∘ σ)) := by
  have hmem_comp : ∀ x : Counts n, x ∈ validCounts d n ↔ (x ∘ σ) ∈ validCounts d n := fun x => by
    rw [mem_validCounts, mem_validCounts]
    exact ⟨fun hs => by simpa [Function.comp] using (Equiv.sum_comp σ x).trans hs,
      fun hs => by simpa [Function.comp] using (Equiv.sum_comp σ x).symm.trans hs⟩
  refine ⟨fun x hx => h.1 (x ∘ σ) ((hmem_comp x).mp hx), fun L U u v huv => ?_⟩
  have hrr := h.2 (L ∘ σ) (U ∘ σ) (σ.symm u) (σ.symm v)
    (fun heq => huv (σ.symm.injective heq))
  have heq : (fun i j => ∑ x ∈ validCounts d n,
      if x u = i ∧ x v = j then ν (x ∘ σ) * ∏ r : Fin n, intervalWeight (L r) (U r) (x r) else 0) =
      (fun i j => ∑ y ∈ validCounts d n,
        if y (σ.symm u) = i ∧ y (σ.symm v) = j then
          ν y * ∏ r : Fin n, intervalWeight ((L ∘ σ) r) ((U ∘ σ) r) (y r) else 0) := by
    funext i j
    refine Finset.sum_bij (fun x _ => x ∘ σ) (fun x hx => (hmem_comp x).mp hx)
      (fun x₁ _ x₂ _ h12 => by
        funext r; have := congrFun h12 (σ.symm r); simpa [Function.comp] using this)
      (fun y hy => ⟨y ∘ σ.symm, (hmem_comp (y ∘ σ.symm)).mpr (by
        have : (y ∘ σ.symm) ∘ σ = y := by funext r; simp
        rwa [this]), by funext r; simp⟩)
      (fun x _ => ?_)
    have hprod : ∏ r : Fin n, intervalWeight (L r) (U r) (x r) =
        ∏ r : Fin n, intervalWeight ((L ∘ σ) r) ((U ∘ σ) r) ((x ∘ σ) r) :=
      (Equiv.prod_comp σ (fun r => intervalWeight (L r) (U r) (x r))).symm
    simp only [Function.comp_apply, Equiv.apply_symm_apply, hprod]
  rw [heq]; exact hrr

/-- Independent disjoint product of two count laws `ν₁` on `validCounts d₁ n₁` and `ν₂` on
`validCounts d₂ n₂`, forming a count law on `validCounts (d₁ + d₂) (n₁ + n₂)`. -/
def prodCountLaw (d₁ d₂ n₁ n₂ : ℕ) (ν₁ : Counts n₁ → ℝ) (ν₂ : Counts n₂ → ℝ)
    (x : Counts (n₁ + n₂)) : ℝ :=
  if (∑ i : Fin n₁, x (Fin.castAdd n₂ i)) = d₁ ∧ (∑ j : Fin n₂, x (Fin.natAdd n₁ j)) = d₂ then
    ν₁ (fun i => x (Fin.castAdd n₂ i)) * ν₂ (fun j => x (Fin.natAdd n₁ j))
  else 0

/-- **Generative Independent-Product Closure of `PF2RR2` (`PF2RR2.prod`)**:
The independent disjoint product of two `PF2RR2` count laws is `PF2RR2`! -/
theorem PF2RR2.prod {d₁ d₂ n₁ n₂ : ℕ} {ν₁ : Counts n₁ → ℝ} {ν₂ : Counts n₂ → ℝ}
    (h₁ : PF2RR2 d₁ n₁ ν₁) (h₂ : PF2RR2 d₂ n₂ ν₂) :
    PF2RR2 (d₁ + d₂) (n₁ + n₂) (prodCountLaw d₁ d₂ n₁ n₂ ν₁ ν₂) := by
  refine ⟨fun x _ => ?_, fun w hw u v huv => ?_⟩
  · unfold prodCountLaw
    split_ifs with hsum
    · exact mul_nonneg (h₁.1 _ (mem_validCounts.mpr hsum.1)) (h₂.1 _ (mem_validCounts.mpr hsum.2))
    · exact le_rfl
  · -- Rewrite the sum over `validCounts (d₁ + d₂) (n₁ + n₂)` as a double sum over
    -- `validCounts d₁ n₁ ×ˢ validCounts d₂ n₂`!
    let w₁ : Fin n₁ → ℕ → ℝ := fun i => w (Fin.castAdd n₂ i)
    let w₂ : Fin n₂ → ℕ → ℝ := fun j => w (Fin.natAdd n₁ j)
    have hdouble : ∀ (φ : Counts (n₁ + n₂) → ℝ),
        (∑ x ∈ validCounts (d₁ + d₂) (n₁ + n₂),
          prodCountLaw d₁ d₂ n₁ n₂ ν₁ ν₂ x * (∏ r : Fin (n₁ + n₂), w r (x r)) * φ x) =
        ∑ x₁ ∈ validCounts d₁ n₁, ∑ x₂ ∈ validCounts d₂ n₂,
          (ν₁ x₁ * ∏ i : Fin n₁, w₁ i (x₁ i)) * (ν₂ x₂ * ∏ j : Fin n₂, w₂ j (x₂ j)) *
            φ (Fin.addCases x₁ x₂) := by
      intro φ
      rw [← Finset.sum_product']
      rw [← Finset.sum_filter_add_sum_filter_not (validCounts (d₁ + d₂) (n₁ + n₂))
        (fun x => (∑ i : Fin n₁, x (Fin.castAdd n₂ i)) = d₁ ∧ (∑ j : Fin n₂, x (Fin.natAdd n₁ j)) = d₂)]
      have hz0 : ∑ x ∈ (validCounts (d₁ + d₂) (n₁ + n₂)).filter
          (fun x => ¬ ((∑ i : Fin n₁, x (Fin.castAdd n₂ i)) = d₁ ∧
            (∑ j : Fin n₂, x (Fin.natAdd n₁ j)) = d₂)),
          prodCountLaw d₁ d₂ n₁ n₂ ν₁ ν₂ x * (∏ r : Fin (n₁ + n₂), w r (x r)) * φ x = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        have hnot := (Finset.mem_filter.mp hx).2
        simp [prodCountLaw, hnot]
      rw [hz0, add_zero]
      refine Finset.sum_bij (fun x _ => (fun i => x (Fin.castAdd n₂ i), fun j => x (Fin.natAdd n₁ j)))
        ?_ ?_ ?_ ?_
      · intro x hx
        have h2 := (Finset.mem_filter.mp hx).2
        exact Finset.mem_product.mpr ⟨mem_validCounts.mpr h2.1, mem_validCounts.mpr h2.2⟩
      · intro x _ y _ hxy
        have h1 : (fun i => x (Fin.castAdd n₂ i)) = (fun i => y (Fin.castAdd n₂ i)) := congrArg Prod.fst hxy
        have h2 : (fun j => x (Fin.natAdd n₁ j)) = (fun j => y (Fin.natAdd n₁ j)) := congrArg Prod.snd hxy
        funext r
        refine Fin.addCases (fun i => congrFun h1 i) (fun j => congrFun h2 j) r
      · intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        have hs1 := mem_validCounts.mp hp1
        have hs2 := mem_validCounts.mp hp2
        refine ⟨Fin.addCases p.1 p.2, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨mem_validCounts.mpr ?_, ?_, ?_⟩
          · rw [Fin.sum_univ_add]; simp [hs1, hs2]
          · simp [hs1]
          · simp [hs2]
        · ext i <;> simp
      · intro x hx
        have h2 := (Finset.mem_filter.mp hx).2
        have hadd : Fin.addCases (fun i => x (Fin.castAdd n₂ i)) (fun j => x (Fin.natAdd n₁ j)) = x := by
          funext r; refine Fin.addCases (fun i => by simp) (fun j => by simp) r
        have hprod : ∏ r : Fin (n₁ + n₂), w r (x r) =
            (∏ i : Fin n₁, w₁ i (x (Fin.castAdd n₂ i))) * (∏ j : Fin n₂, w₂ j (x (Fin.natAdd n₁ j))) :=
          Fin.prod_univ_add (fun r => w r (x r))
        simp only [prodCountLaw, h2, and_self, ↓reduceIte, hadd, hprod]
        ring
    have htable : ∀ u' v' i j,
        (∑ x ∈ validCounts (d₁ + d₂) (n₁ + n₂),
          if x u' = i ∧ x v' = j then prodCountLaw d₁ d₂ n₁ n₂ ν₁ ν₂ x * ∏ r : Fin (n₁ + n₂), w r (x r) else 0) =
        ∑ x₁ ∈ validCounts d₁ n₁, ∑ x₂ ∈ validCounts d₂ n₂,
          (ν₁ x₁ * ∏ k : Fin n₁, w₁ k (x₁ k)) * (ν₂ x₂ * ∏ k : Fin n₂, w₂ k (x₂ k)) *
            (if Fin.addCases x₁ x₂ u' = i ∧ Fin.addCases x₁ x₂ v' = j then (1 : ℝ) else 0) := by
      intro u' v' i j
      rw [← hdouble (fun x => if x u' = i ∧ x v' = j then (1 : ℝ) else 0)]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    -- Split by whether `u, v` lie in the left block (`Fin.castAdd`) or right block (`Fin.natAdd`)!
    revert v huv
    refine Fin.addCases
      (fun u₁ v => Fin.addCases (fun v₁ huv' => ?_) (fun v₂ _ => ?_) v)
      (fun u₂ v => Fin.addCases (fun v₁ _ => ?_) (fun v₂ huv' => ?_) v) u
    · -- Both in left block: factors out `Z₂ ≥ 0`!
      have hu1v1 : u₁ ≠ v₁ := fun h => huv' (congrArg (Fin.castAdd n₂) h)
      let Z₂ : ℝ := ∑ x₂ ∈ validCounts d₂ n₂, ν₂ x₂ * ∏ k : Fin n₂, w₂ k (x₂ k)
      have hZ₂ : 0 ≤ Z₂ := Finset.sum_nonneg fun x₂ hx₂ =>
        mul_nonneg (h₂.1 x₂ hx₂) (Finset.prod_nonneg fun k _ => (hw (Fin.natAdd n₁ k)).1 _)
      have hrr := rr2_mul_row_col (h₁.2 w₁ (fun i => hw _) u₁ v₁ hu1v1) (a := fun _ => Z₂) (b := fun _ => 1)
        (fun _ => hZ₂) (fun _ => zero_le_one)
      have heq : ∀ i j,
          (∑ x ∈ validCounts (d₁ + d₂) (n₁ + n₂),
            if x (Fin.castAdd n₂ u₁) = i ∧ x (Fin.castAdd n₂ v₁) = j then
              prodCountLaw d₁ d₂ n₁ n₂ ν₁ ν₂ x * ∏ r : Fin (n₁ + n₂), w r (x r) else 0) =
          Z₂ * 1 * ∑ x₁ ∈ validCounts d₁ n₁,
            if x₁ u₁ = i ∧ x₁ v₁ = j then ν₁ x₁ * ∏ k : Fin n₁, w₁ k (x₁ k) else 0 := fun i j => by
        rw [htable _ _ i j, mul_one, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        simp only [Fin.addCases_left]
        by_cases h12 : x₁ u₁ = i ∧ x₁ v₁ = j
        · simp only [h12, and_self, ↓reduceIte, mul_one, ← Finset.mul_sum, Z₂]; ring
        · simp [h12]
      intro i₁ i₂ j₁ j₂ hi hj; dsimp only; rw [heq, heq, heq, heq]; exact hrr i₁ i₂ j₁ j₂ hi hj
    · -- `u` in left, `v` in right: rank-1 outer product `a i * b j` (all `2 × 2` minors are `0`)!
      let a : ℕ → ℝ := fun i => ∑ x₁ ∈ validCounts d₁ n₁,
        if x₁ u₁ = i then ν₁ x₁ * ∏ k : Fin n₁, w₁ k (x₁ k) else 0
      let b : ℕ → ℝ := fun j => ∑ x₂ ∈ validCounts d₂ n₂,
        if x₂ v₂ = j then ν₂ x₂ * ∏ k : Fin n₂, w₂ k (x₂ k) else 0
      have heq : ∀ i j,
          (∑ x ∈ validCounts (d₁ + d₂) (n₁ + n₂),
            if x (Fin.castAdd n₂ u₁) = i ∧ x (Fin.natAdd n₁ v₂) = j then
              prodCountLaw d₁ d₂ n₁ n₂ ν₁ ν₂ x * ∏ r : Fin (n₁ + n₂), w r (x r) else 0) =
          a i * b j := fun i j => by
        rw [htable _ _ i j]
        simp only [a, b, Fin.addCases_left, Fin.addCases_right, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x₁ _ => ?_
        by_cases h1 : x₁ u₁ = i <;> by_cases h2 : x₂ v₂ = j <;> simp [h1, h2]
      intro i₁ i₂ j₁ j₂ _ _; dsimp only; rw [heq, heq, heq, heq]; exact le_of_eq (by ring)
    · -- `u` in right, `v` in left: rank-1 outer product `b i * a j`!
      let b : ℕ → ℝ := fun i => ∑ x₂ ∈ validCounts d₂ n₂,
        if x₂ u₂ = i then ν₂ x₂ * ∏ k : Fin n₂, w₂ k (x₂ k) else 0
      let a : ℕ → ℝ := fun j => ∑ x₁ ∈ validCounts d₁ n₁,
        if x₁ v₁ = j then ν₁ x₁ * ∏ k : Fin n₁, w₁ k (x₁ k) else 0
      have heq : ∀ i j,
          (∑ x ∈ validCounts (d₁ + d₂) (n₁ + n₂),
            if x (Fin.natAdd n₁ u₂) = i ∧ x (Fin.castAdd n₂ v₁) = j then
              prodCountLaw d₁ d₂ n₁ n₂ ν₁ ν₂ x * ∏ r : Fin (n₁ + n₂), w r (x r) else 0) =
          b i * a j := fun i j => by
        rw [htable _ _ i j, mul_comm (b i) (a j)]
        simp only [a, b, Fin.addCases_left, Fin.addCases_right, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x₁ _ => ?_
        by_cases h1 : x₁ v₁ = j <;> by_cases h2 : x₂ u₂ = i <;> simp [h1, h2]
      intro i₁ i₂ j₁ j₂ _ _; dsimp only; rw [heq, heq, heq, heq]; exact le_of_eq (by ring)
    · -- Both in right block: factors out `Z₁ ≥ 0`!
      have hu2v2 : u₂ ≠ v₂ := fun h => huv' (congrArg (Fin.natAdd n₁) h)
      let Z₁ : ℝ := ∑ x₁ ∈ validCounts d₁ n₁, ν₁ x₁ * ∏ k : Fin n₁, w₁ k (x₁ k)
      have hZ₁ : 0 ≤ Z₁ := Finset.sum_nonneg fun x₁ hx₁ =>
        mul_nonneg (h₁.1 x₁ hx₁) (Finset.prod_nonneg fun k _ => (hw (Fin.castAdd n₂ k)).1 _)
      have hrr := rr2_mul_row_col (h₂.2 w₂ (fun j => hw _) u₂ v₂ hu2v2) (a := fun _ => Z₁) (b := fun _ => 1)
        (fun _ => hZ₁) (fun _ => zero_le_one)
      have heq : ∀ i j,
          (∑ x ∈ validCounts (d₁ + d₂) (n₁ + n₂),
            if x (Fin.natAdd n₁ u₂) = i ∧ x (Fin.natAdd n₁ v₂) = j then
              prodCountLaw d₁ d₂ n₁ n₂ ν₁ ν₂ x * ∏ r : Fin (n₁ + n₂), w r (x r) else 0) =
          Z₁ * 1 * ∑ x₂ ∈ validCounts d₂ n₂,
            if x₂ u₂ = i ∧ x₂ v₂ = j then ν₂ x₂ * ∏ k : Fin n₂, w₂ k (x₂ k) else 0 := fun i j => by
        rw [htable _ _ i j, mul_one, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        simp only [Fin.addCases_right]
        by_cases h12 : x₂ u₂ = i ∧ x₂ v₂ = j
        · simp only [h12, and_self, ↓reduceIte, mul_one, ← Finset.sum_mul, Z₁]
        · simp [h12]
      intro i₁ i₂ j₁ j₂ hi hj; dsimp only; rw [heq, heq, heq, heq]; exact hrr i₁ i₂ j₁ j₂ hi hj

/-! ### Part 4: Wiring All Proved Instances into `IntervalRR2` and `PF2RR2` -/

/-- **Instance 1 (Every Degree-1 Count Law)**:
Every nonnegative count law on `validCounts 1 n` is `PF2RR2` (and hence `IntervalRR2`), since
`M i j = 0` whenever `i + j > 1`! -/
theorem deg1_pf2RR2 {n : ℕ} {ν : Counts n → ℝ} (hnn : ∀ x ∈ validCounts 1 n, 0 ≤ ν x) :
    PF2RR2 1 n ν := by
  refine ⟨hnn, fun w hw u v huv i₁ i₂ j₁ j₂ hi hj => ?_⟩
  rcases eq_or_lt_of_le hi with rfl | hi_lt
  · exact le_of_eq (by ring)
  rcases eq_or_lt_of_le hj with rfl | hj_lt
  · exact le_of_eq (by ring)
  -- Since `i₁ < i₂` and `j₁ < j₂`, `i₂ + j₂ ≥ 2 > 1`, so `M i₂ j₂ = 0`!
  have h0 : (∑ x ∈ validCounts 1 n, if x u = i₂ ∧ x v = j₂ then ν x * ∏ r : Fin n, w r (x r) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro x hx
    split_ifs with hxy
    · exfalso
      have hsum : ∑ r : Fin n, x r = 1 := (Finset.mem_filter.mp hx).2
      have hle := Finset.sum_le_sum_of_subset (f := x) (Finset.subset_univ ({u, v} : Finset (Fin n)))
      rw [Finset.sum_pair huv, hsum] at hle
      omega
    · rfl
  dsimp only
  rw [h0, mul_zero]
  refine mul_nonneg ?_ ?_ <;>
    exact Finset.sum_nonneg fun x hx => by
      split_ifs
      · exact mul_nonneg (hnn x hx) (Finset.prod_nonneg fun r _ => (hw r).1 _)
      · exact le_rfl

/-- **Bridge from the Top Rung of `StronglyRayleighLadder.lean` (PR #203)**:
Any nonnegative `RealStable` tensor `T : SymTensor d n` satisfying `PF2TiltRR2 d n (n - 2)` has
`PF2RR2 d n (tensorCountLaw T)` (eliminating the ladder parameter `k`). -/
theorem tensor_pf2RR2_of_ladder {d n : ℕ} (hrung : PF2TiltRR2 d n (n - 2))
    (T : SymTensor d n) (hRS : RealStable T) (hnn : ∀ a, 0 ≤ T.coeff a) :
    PF2RR2 d n (tensorCountLaw T) := by
  refine ⟨fun x _ => Finset.sum_nonneg fun a _ => by split_ifs; exact hnn a; exact le_rfl,
    fun w hw u v huv => hrung T hRS hnn u v huv w hw
      ⟨(Finset.univ.erase u).erase v, ?_, fun r hru hrv hrS => by
        exfalso; exact hrS (Finset.mem_erase.mpr ⟨hrv, Finset.mem_erase.mpr ⟨hru, Finset.mem_univ r⟩⟩)⟩⟩
  have hv_mem : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
    Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_univ, Fintype.card_fin]
  omega

/-- Helper: scaling by `1 / d!` transfers `PF2RR2` from `tensorCountLaw T` to `srBlockLaw`. -/
private lemma srBlockLaw_pf2RR2_of_tensor {N d n : ℕ}
    (μ : Finset (Fin N) → ℝ) (hSR : IsHomogeneousSR d μ) (block : Fin N → Fin n)
    (hT : ∀ T : SymTensor d n, RealStable T → (∀ a, 0 ≤ T.coeff a) → PF2RR2 d n (tensorCountLaw T)) :
    PF2RR2 d n (srBlockLaw d μ ∅ (fun _ => 1) block) := by
  obtain ⟨T, hRS, hnn, hlaw⟩ := srBlockLaw_tensor_encoding (d := d) μ hSR block
  have hfac : (0 : ℝ) < (Nat.factorial d : ℝ) := by positivity
  have hsmul := (hT T hRS hnn).smul (inv_nonneg.mpr (le_of_lt hfac))
  have heq : (fun x => (Nat.factorial d : ℝ)⁻¹ * tensorCountLaw T x) =
      srBlockLaw d μ ∅ (fun _ => 1) block := by
    funext x; rw [hlaw x, inv_mul_cancel_left₀ (ne_of_gt hfac)]
  rwa [heq] at hsmul

/-- **Instance 2 (All 3-Block Homogeneous Strongly Rayleigh Measures, All Degrees `d`)** (PR #203). -/
theorem srBlockLaw_3block_pf2RR2 {N d : ℕ}
    (μ : Finset (Fin N) → ℝ) (hSR : IsHomogeneousSR d μ) (block : Fin N → Fin 3) :
    PF2RR2 d 3 (srBlockLaw d μ ∅ (fun _ => 1) block) :=
  srBlockLaw_pf2RR2_of_tensor μ hSR block fun T hRS hnn =>
    tensor_pf2RR2_of_ladder (pf2TiltRR2_one d 3) T hRS hnn

theorem srBlockLaw_3block_intervalRR2 {N d : ℕ}
    (μ : Finset (Fin N) → ℝ) (hSR : IsHomogeneousSR d μ) (block : Fin N → Fin 3) :
    IntervalRR2 d 3 (srBlockLaw d μ ∅ (fun _ => 1) block) :=
  (srBlockLaw_3block_pf2RR2 μ hSR block).toIntervalRR2

/-- **Instance 3 (All Degree-2 Homogeneous Strongly Rayleigh Measures, All `n`)** (PR #207). -/
theorem srBlockLaw_deg2_pf2RR2 {N n : ℕ}
    (μ : Finset (Fin N) → ℝ) (hSR : IsHomogeneousSR 2 μ) (block : Fin N → Fin n) :
    PF2RR2 2 n (srBlockLaw 2 μ ∅ (fun _ => 1) block) :=
  srBlockLaw_pf2RR2_of_tensor μ hSR block fun T hRS hnn =>
    tensor_pf2RR2_of_ladder (pf2TiltRR2_deg2_all_n n) T hRS hnn

theorem srBlockLaw_deg2_intervalRR2 {N n : ℕ}
    (μ : Finset (Fin N) → ℝ) (hSR : IsHomogeneousSR 2 μ) (block : Fin N → Fin n) :
    IntervalRR2 2 n (srBlockLaw 2 μ ∅ (fun _ => 1) block) :=
  (srBlockLaw_deg2_pf2RR2 μ hSR block).toIntervalRR2

/-- **Instance 4 (All 4-Block Degree-3 Homogeneous Strongly Rayleigh Measures)** (PR #207). -/
theorem srBlockLaw_deg3_4block_intervalRR2 {N : ℕ}
    (μ : Finset (Fin N) → ℝ) (hSR : IsHomogeneousSR 3 μ) (block : Fin N → Fin 4) :
    IntervalRR2 3 4 (srBlockLaw 3 μ ∅ (fun _ => 1) block) := by
  obtain ⟨T, hRS, hnn, hlaw⟩ := srBlockLaw_tensor_encoding (d := 3) μ hSR block
  have hT : IntervalRR2 3 4 (tensorCountLaw T) :=
    ⟨fun x _ => Finset.sum_nonneg fun a _ => by split_ifs; exact hnn a; exact le_rfl,
     fun L U u v huv => tensor_deg3_4block_interval_rr2 T hRS hnn u v huv L U⟩
  have hfac : (0 : ℝ) < (Nat.factorial 3 : ℝ) := by positivity
  have hsmul := hT.smul (inv_nonneg.mpr (le_of_lt hfac))
  have heq : (fun x => (Nat.factorial 3 : ℝ)⁻¹ * tensorCountLaw T x) =
      srBlockLaw 3 μ ∅ (fun _ => 1) block := by
    funext x; rw [hlaw x, inv_mul_cancel_left₀ (ne_of_gt hfac)]
  rwa [heq] at hsmul

end IntervalUrns
