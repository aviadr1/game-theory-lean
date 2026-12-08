import research.IntervalUrns.StronglyRayleighIntervalReport
import research.IntervalUrns.HomogeneousAssociation
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Full Negative Association on `[N] \ R` under Arbitrary Interval / `PF₂` Conditioning (via BBL Symmetric Homogenization) & Formalized Barrier Theorems

This module resolves **Gap #2** of the Interval Urns / Strongly Rayleigh program — lifting
two-block count covariance (`StronglyRayleighIntervalReport.lean`, PR #196) to **FULL NEGATIVE
ASSOCIATION** for **arbitrary increasing functions on ANY disjoint subsets `I, J ⊆ [N] \ R`**
(including arbitrarily many disjoint blocks `U₁, ..., U_k ⊆ [N] \ R` and upper-orthant negative
dependence!) under **ANY `PF₂` weight `wr(|T ∩ R|)`** (in particular **ANY arbitrary interval
`L ≤ |T ∩ R| ≤ U`**).

## Part 1: Formalized Barrier Theorems (Why Naive Approaches Fail)
1. **`barrier_real_rootedness_fails`**: Truncating `(1 + t)⁴` to `[1, 3]` produces
   `4 t + 6 t² + 4 t³ = 2 t (2 + 3 t + 2 t²)`, whose quadratic factor has discriminant `-7 < 0`
   (no nonzero real roots).
2. **`barrier_in_out_positive_corr`**: On the rank-2 homogeneous Strongly Rayleigh measure
   `(z₀ + z₃)(z₁ + z₂)` on `Fin 4` with `R = {2, 3}`, conditioning on `|T ∩ R| ≥ 1` creates
   **strict positive correlation** `Cov(X₀, X₂) = +1/9 > 0` across the cut `(R, [4] \ R)`.
   This proves why **naive Feder–Mihail on `[N]` fails** — one MUST first marginalize out `R`
   and then apply **Borcea–Brändén–Liggett (BBL) symmetric homogenization** to `[N] \ R`!

## Part 2: `PF₂` Closure, 4-Line ULC Variance Bound, and Newton's ULC Inequality
- `isPF2Seq_of_local`: local log-concavity + no internal zeros implies `IsPF2Seq`.
- `isPF2Seq_mul`, `isPF2Seq_shift`, `isPF2Seq_rev`, `isPF2Seq_choose_ratio`.
- `ulc_variance_bound`: 4-line proof via `(d₁ + d₂)² - (d₀ + 2 d₁ + d₂) d₂ = d₁² - d₀ d₂ ≥ 0`.
- `newton_ulc_of_real_rooted`: every real-rooted polynomial of degree `≤ m` with nonnegative
  coefficients has `IsPF2Seq (fun s => if s ≤ m then p.coeff s / C(m, s) else 0)`.
-/

open scoped BigOperators Polynomial

namespace IntervalUrns.StronglyRayleighIntervalNA

open IntervalUrns IntervalUrns.Conjectures IntervalUrns.CoupConjectures
open IntervalUrns.BoldAdvances IntervalUrns.RealStablePolyaSchur
open IntervalUrns.StronglyRayleighLowerCutoff
open IntervalUrns.StronglyRayleighGlobalCNA
open IntervalUrns.StronglyRayleighIntervalReport
open IntervalUrns.FederMihail

/-! ### Part 1: Formalized Barrier Theorems (Exact Counterexamples) -/

/-- **Barrier 1 (Real-Rootedness Failure under Interval Truncation)**:
Truncating the real-rooted polynomial `(1 + t)⁴ = 1 + 4 t + 6 t² + 4 t³ + t⁴` to `[1, 3]`
gives `4 t + 6 t² + 4 t³ = 2 t (2 + 3 t + 2 t²)`, which has NO nonzero real roots! -/
theorem barrier_real_rootedness_fails :
    let q : Polynomial ℝ := Polynomial.C 4 * Polynomial.X + Polynomial.C 6 * Polynomial.X ^ 2 +
      Polynomial.C 4 * Polynomial.X ^ 3
    (∀ k ∈ Finset.Icc 1 3, q.coeff k = ((1 + Polynomial.X : Polynomial ℝ) ^ 4).coeff k) ∧
    (∀ t : ℝ, t ≠ 0 → q.eval t ≠ 0) := by
  intro q
  constructor
  · intro k hk
    have h4 : (1 + Polynomial.X : Polynomial ℝ) ^ 4 =
        1 + Polynomial.C 4 * Polynomial.X + Polynomial.C 6 * Polynomial.X ^ 2 +
        Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
      simp only [map_ofNat]; ring
    rw [h4]
    have hk' : k = 1 ∨ k = 2 ∨ k = 3 := by simp only [Finset.mem_Icc] at hk; omega
    rcases hk' with rfl | rfl | rfl <;>
      simp [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  · intro t ht h0
    have hev : q.eval t = 2 * t * (2 + 3 * t + 2 * t ^ 2) := by simp [q]; ring
    rw [hev] at h0
    have hpos : 0 < 2 + 3 * t + 2 * t ^ 2 := by nlinarith [sq_nonneg (t + 3 / 4)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ht) (ne_of_gt hpos) h0

/-- **Barrier 2 (`in-out` Positive Correlation Barrier — Why Naive Feder–Mihail on `[N]` Fails)**:
On the rank-2 homogeneous Strongly Rayleigh measure `(z₀ + z₃)(z₁ + z₂)` on `Fin 4` with
`R = {2, 3}`, conditioning on `|T ∩ R| ≥ 1` produces **strict positive correlation** between
`0 ∉ R` and `2 ∈ R`: `Z_tot * Z_02 - Z_0 * Z_2 = 3 * 1 - 1 * 2 = +1 > 0` (`Cov(X₀, X₂) = +1/9`)! -/
theorem barrier_in_out_positive_corr :
    let μ : Finset (Fin 4) → ℝ := fun T =>
      if T = {0, 1} ∨ T = {0, 2} ∨ T = {3, 1} ∨ T = {3, 2} then 1 else 0
    let R : Finset (Fin 4) := {2, 3}
    let cond (T : Finset (Fin 4)) : ℝ := if 1 ≤ (T ∩ R).card then μ T else 0
    let Z_tot : ℝ := ∑ T ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, cond T
    let Z_0 : ℝ := ∑ T ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, if (0 : Fin 4) ∈ T then cond T else 0
    let Z_2 : ℝ := ∑ T ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, if (2 : Fin 4) ∈ T then cond T else 0
    let Z_02 : ℝ := ∑ T ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      if (0 : Fin 4) ∈ T ∧ (2 : Fin 4) ∈ T then cond T else 0
    IsHomogeneousSR 2 μ ∧
    Z_tot = 3 ∧ Z_0 = 1 ∧ Z_2 = 2 ∧ Z_02 = 1 ∧
    Z_0 * Z_2 < Z_tot * Z_02 := by
  intro μ R cond Z_tot Z_0 Z_2 Z_02
  have hpow : ((Finset.univ : Finset (Fin 4)).powersetCard 2) =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
  have hSR : IsHomogeneousSR 2 μ := by
    refine ⟨fun T _ => by dsimp only [μ]; split_ifs <;> norm_num, ?_⟩
    intro z hz
    have hsum' :
        srPoly 2 μ z = (z 0 + z 3) * (z 1 + z 2) := by
      unfold srPoly
      rw [hpow, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
      have h31 : ({1, 3} : Finset (Fin 4)) = {3, 1} := by decide
      have h32 : ({2, 3} : Finset (Fin 4)) = {3, 2} := by decide
      have h03 : ¬(({0, 3} : Finset (Fin 4)) = {0, 1} ∨ ({0, 3} : Finset (Fin 4)) = {0, 2} ∨
          ({0, 3} : Finset (Fin 4)) = {3, 1} ∨ ({0, 3} : Finset (Fin 4)) = {3, 2}) := by decide
      have h12 : ¬(({1, 2} : Finset (Fin 4)) = {0, 1} ∨ ({1, 2} : Finset (Fin 4)) = {0, 2} ∨
          ({1, 2} : Finset (Fin 4)) = {3, 1} ∨ ({1, 2} : Finset (Fin 4)) = {3, 2}) := by decide
      dsimp only [μ]
      simp only [true_or, or_true, ↓reduceIte, h31, h32, h03, h12, Complex.ofReal_one,
        Complex.ofReal_zero, one_mul, zero_mul, add_zero]
      rw [Finset.prod_pair (by decide), Finset.prod_pair (by decide),
          Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
      ring
    rw [hsum']
    have h03 : z 0 + z 3 ≠ 0 := fun h => by
      have := congr_arg Complex.im h; simp at this; linarith [hz 0, hz 3]
    have h12 : z 1 + z 2 ≠ 0 := fun h => by
      have := congr_arg Complex.im h; simp at this; linarith [hz 1, hz 2]
    exact mul_ne_zero h03 h12
  have hc01 : cond {0, 1} = 0 := by simp [cond, R]
  have hc02 : cond {0, 2} = 1 := by simp [cond, μ, R]
  have hc03 : cond {0, 3} = 0 := by
    have : ¬(({0, 3} : Finset (Fin 4)) = {0, 1} ∨ ({0, 3} : Finset (Fin 4)) = {0, 2} ∨
        ({0, 3} : Finset (Fin 4)) = {3, 1} ∨ ({0, 3} : Finset (Fin 4)) = {3, 2}) := by decide
    simp [cond, μ, R, this]
  have hc12 : cond {1, 2} = 0 := by
    have : ¬(({1, 2} : Finset (Fin 4)) = {0, 1} ∨ ({1, 2} : Finset (Fin 4)) = {0, 2} ∨
        ({1, 2} : Finset (Fin 4)) = {3, 1} ∨ ({1, 2} : Finset (Fin 4)) = {3, 2}) := by decide
    simp [cond, μ, R, this]
  have hc13 : cond {1, 3} = 1 := by
    have h1 : ({1, 3} : Finset (Fin 4)) = {3, 1} := by decide
    have h2 : 1 ≤ (({1, 3} : Finset (Fin 4)) ∩ {2, 3}).card := by decide
    simp [cond, μ, R, h1, h2]
  have hc23 : cond {2, 3} = 1 := by
    have h1 : ({2, 3} : Finset (Fin 4)) = {3, 2} := by decide
    have h2 : 1 ≤ (({2, 3} : Finset (Fin 4)) ∩ {2, 3}).card := by decide
    simp [cond, μ, R, h1, h2]
  have htot : Z_tot = 3 := by
    dsimp only [Z_tot]
    rw [hpow, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton,
        hc01, hc02, hc03, hc12, hc13, hc23]; norm_num
  have h0 : Z_0 = 1 := by
    dsimp only [Z_0]
    rw [hpow, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton,
        hc01, hc02, hc03, hc12, hc13, hc23]
    simp [show (0 : Fin 4) ∈ ({0, 2} : Finset (Fin 4)) by decide,
          show (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4)) by decide,
          show (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) by decide]
  have h2 : Z_2 = 2 := by
    dsimp only [Z_2]
    rw [hpow, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton,
        hc01, hc02, hc03, hc12, hc13, hc23]
    simp only [show (2 : Fin 4) ∈ ({0, 2} : Finset (Fin 4)) by decide,
               show (2 : Fin 4) ∉ ({1, 3} : Finset (Fin 4)) by decide,
               show (2 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) by decide,
               ↓reduceIte, ite_self]
    norm_num
  have h02 : Z_02 = 1 := by
    dsimp only [Z_02]
    rw [hpow, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton,
        hc01, hc02, hc03, hc12, hc13, hc23]
    simp [show (0 : Fin 4) ∈ ({0, 2} : Finset (Fin 4)) by decide,
          show (2 : Fin 4) ∈ ({0, 2} : Finset (Fin 4)) by decide,
          show (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4)) by decide,
          show (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) by decide]
  refine ⟨hSR, htot, h0, h2, h02, ?_⟩
  rw [htot, h0, h2, h02]; norm_num

/-! ### Part 2: `PF₂` Closure, ULC Variance Bound, and Newton's ULC Inequality -/

/-- Local log-concavity + no internal zeros implies full `IsPF2Seq`! -/
lemma isPF2Seq_of_local {w : ℕ → ℝ} (hnn : ∀ k, 0 ≤ w k)
    (hloc : ∀ s, w s * w (s + 2) ≤ (w (s + 1)) ^ 2)
    (hng : ∀ i j k, i ≤ j → j ≤ k → 0 < w i → 0 < w k → 0 < w j) :
    IsPF2Seq w := by
  -- Step 1: `m = 1` case (`w i * w (j + 1) ≤ w (i + 1) * w j` for `i ≤ j`)
  have hm1 : ∀ i j, i ≤ j → w i * w (j + 1) ≤ w (i + 1) * w j := by
    intro i j hij
    by_cases hpos : 0 < w i ∧ 0 < w (j + 1)
    · have hall : ∀ s, i ≤ s → s ≤ j + 1 → 0 < w s := fun s hs1 hs2 => hng i s (j + 1) hs1 hs2 hpos.1 hpos.2
      have htele : ∀ k : ℕ, i + k ≤ j → w i * w (i + k + 1) ≤ w (i + 1) * w (i + k) := by
        intro k
        induction k with
        | zero => intro _; simp [mul_comm]
        | succ k ih =>
          intro hk
          have hprev := ih (by omega)
          have hloc' := hloc (i + k)
          have hpk : 0 < w (i + k) := hall (i + k) (by omega) (by omega)
          have hpk1 : 0 < w (i + k + 1) := hall (i + k + 1) (by omega) (by omega)
          have hmul : w i * w (i + k + 1) * (w (i + k) * w (i + k + 2)) ≤
              (w (i + 1) * w (i + k)) * (w (i + k + 1) ^ 2) :=
            mul_le_mul hprev hloc' (mul_nonneg (le_of_lt hpk) (hnn _))
              (mul_nonneg (hnn _) (le_of_lt hpk))
          have hpos_p : 0 < w (i + k) * w (i + k + 1) := mul_pos hpk hpk1
          have hdiff : w (i + k) * w (i + k + 1) * (w (i + 1) * w (i + k + 1) - w i * w (i + k + 2)) =
              (w (i + 1) * w (i + k)) * (w (i + k + 1) ^ 2) - w i * w (i + k + 1) * (w (i + k) * w (i + k + 2)) := by ring
          have hge : 0 ≤ w (i + k) * w (i + k + 1) * (w (i + 1) * w (i + k + 1) - w i * w (i + k + 2)) := by linarith
          have hge' := nonneg_of_mul_nonneg_right hge hpos_p
          have hstep_eq : i + (k + 1) = i + k + 1 := by omega
          have hstep_eq2 : i + k + 1 + 1 = i + k + 2 := by omega
          rw [hstep_eq, hstep_eq2]; linarith
      have hres := htele (j - i) (by omega)
      have hsub : i + (j - i) = j := by omega
      rwa [hsub] at hres
    · rw [not_and_or] at hpos
      rcases hpos with h1 | h2
      · rw [le_antisymm (le_of_not_gt h1) (hnn i), zero_mul]; exact mul_nonneg (hnn _) (hnn _)
      · rw [le_antisymm (le_of_not_gt h2) (hnn (j + 1)), mul_zero]; exact mul_nonneg (hnn _) (hnn _)
  -- Step 2: General `m` by induction on `m`!
  refine ⟨hnn, fun i j m hij => ?_⟩
  induction m with
  | zero => simp [mul_comm]
  | succ m ih =>
    by_cases hpos : 0 < w i ∧ 0 < w (j + (m + 1))
    · have hpm : 0 < w (j + m) := hng i (j + m) (j + (m + 1)) (by omega) (by omega) hpos.1 hpos.2
      have hpim : 0 < w (i + m) := hng i (i + m) (j + (m + 1)) (by omega) (by omega) hpos.1 hpos.2
      have hstep := hm1 (i + m) (j + m) (by omega)
      have hmul : (w i * w (j + m)) * (w (i + m) * w (j + m + 1)) ≤
          (w (i + m) * w j) * (w (i + m + 1) * w (j + m)) :=
        mul_le_mul ih hstep (mul_nonneg (le_of_lt hpim) (hnn _)) (mul_nonneg (le_of_lt hpim) (hnn _))
      have hpos_p : 0 < w (i + m) * w (j + m) := mul_pos hpim hpm
      have hdiff : w (i + m) * w (j + m) * (w (i + (m + 1)) * w j - w i * w (j + (m + 1))) =
          (w (i + m) * w j) * (w (i + m + 1) * w (j + m)) - (w i * w (j + m)) * (w (i + m) * w (j + m + 1)) := by
        simp only [Nat.add_assoc]; ring
      have hge : 0 ≤ w (i + m) * w (j + m) * (w (i + (m + 1)) * w j - w i * w (j + (m + 1))) := by linarith
      have hge' := nonneg_of_mul_nonneg_right hge hpos_p
      linarith
    · rw [not_and_or] at hpos
      rcases hpos with h1 | h2
      · rw [le_antisymm (le_of_not_gt h1) (hnn i), zero_mul]; exact mul_nonneg (hnn _) (hnn _)
      · rw [le_antisymm (le_of_not_gt h2) (hnn _), mul_zero]; exact mul_nonneg (hnn _) (hnn _)

/-- Pointwise product of two `IsPF2Seq` sequences is `IsPF2Seq`. -/
lemma isPF2Seq_mul {w1 w2 : ℕ → ℝ} (h1 : IsPF2Seq w1) (h2 : IsPF2Seq w2) :
    IsPF2Seq (fun k => w1 k * w2 k) := by
  refine ⟨fun k => mul_nonneg (h1.1 k) (h2.1 k), fun i j m hij => ?_⟩
  have ha := h1.2 i j m hij
  have hb := h2.2 i j m hij
  calc (w1 i * w2 i) * (w1 (j + m) * w2 (j + m))
      = (w1 i * w1 (j + m)) * (w2 i * w2 (j + m)) := by ring
    _ ≤ (w1 (i + m) * w1 j) * (w2 (i + m) * w2 j) :=
        mul_le_mul ha hb (mul_nonneg (h2.1 i) (h2.1 (j + m))) (mul_nonneg (h1.1 (i + m)) (h1.1 j))
    _ = (w1 (i + m) * w2 (i + m)) * (w1 j * w2 j) := by ring

/-- Right shift `k ↦ w (k + s)` preserves `IsPF2Seq`. -/
lemma isPF2Seq_shift {w : ℕ → ℝ} (hw : IsPF2Seq w) (s : ℕ) :
    IsPF2Seq (fun k => w (k + s)) := by
  refine ⟨fun k => hw.1 (k + s), fun i j m hij => ?_⟩
  have h := hw.2 (i + s) (j + s) m (by omega)
  have h1 : j + s + m = j + m + s := by omega
  have h2 : i + s + m = i + m + s := by omega
  rwa [h1, h2] at h

/-- Reversal `k ↦ if k ≤ M then w (M - k) else 0` preserves `IsPF2Seq`. -/
lemma isPF2Seq_rev {w : ℕ → ℝ} (hw : IsPF2Seq w) (M : ℕ) :
    IsPF2Seq (fun k => if k ≤ M then w (M - k) else 0) := by
  refine ⟨fun k => by dsimp only; split_ifs; exact hw.1 _; exact le_rfl, fun i j m hij => ?_⟩
  by_cases hjm : j + m ≤ M
  · have hi : i ≤ M := by omega
    have him : i + m ≤ M := by omega
    have hj : j ≤ M := by omega
    simp only [hi, hj, him, hjm, ↓reduceIte]
    have h := hw.2 (M - (j + m)) (M - (i + m)) m (by omega)
    have h1 : M - (j + m) + m = M - j := by omega
    have h2 : M - (i + m) + m = M - i := by omega
    rw [h1, h2] at h
    linarith
  · simp only [hjm, ↓reduceIte, mul_zero]
    exact mul_nonneg (by split_ifs; exact hw.1 _; exact le_rfl)
      (by split_ifs; exact hw.1 _; exact le_rfl)

/-- Binomial-ratio sequence `s ↦ if p ≤ s ∧ s ≤ m then C(r, s - p) / C(m, s) else 0`
is `IsPF2Seq` for any `p + r ≤ m`! -/
lemma isPF2Seq_choose_ratio (m r p : ℕ) (hpr : p + r ≤ m) :
    IsPF2Seq (fun s => if p ≤ s ∧ s ≤ m then (Nat.choose r (s - p) : ℝ) / (Nat.choose m s : ℝ) else 0) := by
  apply isPF2Seq_of_local
  · intro s; split_ifs <;> positivity
  · intro s
    by_cases hvalid : p ≤ s ∧ s + 2 ≤ m ∧ s + 2 - p ≤ r
    · have hs0 : p ≤ s ∧ s ≤ m := ⟨by omega, by omega⟩
      have hs1 : p ≤ s + 1 ∧ s + 1 ≤ m := ⟨by omega, by omega⟩
      have hs2 : p ≤ s + 2 ∧ s + 2 ≤ m := ⟨by omega, by omega⟩
      simp only [hs0, hs1, hs2, and_self, ↓reduceIte]
      have hcm0 : (0 : ℝ) < Nat.choose m s := by exact_mod_cast Nat.choose_pos (by omega)
      have hcm1 : (0 : ℝ) < Nat.choose m (s + 1) := by exact_mod_cast Nat.choose_pos (by omega)
      have hcm2 : (0 : ℝ) < Nat.choose m (s + 2) := by exact_mod_cast Nat.choose_pos (by omega)
      -- Clear denominators in `ℕ`!
      rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (mul_pos hcm0 hcm2) (sq_pos_of_pos hcm1)]
      suffices hnat : Nat.choose r (s - p) * Nat.choose r (s + 2 - p) * Nat.choose m (s + 1) ^ 2 ≤
          Nat.choose r (s + 1 - p) ^ 2 * (Nat.choose m s * Nat.choose m (s + 2)) by
        exact_mod_cast hnat
      -- Multiply by positive `(s + 2 - p) * (s + 2) * (r - (s - p)) * (m - s)` and apply `Nat.choose_succ_right_eq`!
      have hm1 : Nat.choose m (s + 1) * (s + 1) = Nat.choose m s * (m - s) := Nat.choose_succ_right_eq m s
      have hm2 : Nat.choose m (s + 2) * (s + 2) = Nat.choose m (s + 1) * (m - (s + 1)) := Nat.choose_succ_right_eq m (s + 1)
      have hr1 : Nat.choose r (s + 1 - p) * (s + 1 - p) = Nat.choose r (s - p) * (r - (s - p)) := by
        have := Nat.choose_succ_right_eq r (s - p)
        rwa [show s - p + 1 = s + 1 - p by omega] at this
      have hr2 : Nat.choose r (s + 2 - p) * (s + 2 - p) = Nat.choose r (s + 1 - p) * (r - (s + 1 - p)) := by
        have := Nat.choose_succ_right_eq r (s + 1 - p)
        rwa [show s + 1 - p + 1 = s + 2 - p by omega] at this
      have hpos_mul : 0 < (s + 2 - p) * (r - (s - p)) * (m - s) * (s + 2) := by
        have : 0 < s + 2 - p := by omega
        have : 0 < r - (s - p) := by omega
        have : 0 < m - s := by omega
        have : 0 < s + 2 := by omega
        positivity
      apply Nat.le_of_mul_le_mul_left _ hpos_mul
      have hLHS : (s + 2 - p) * (r - (s - p)) * (m - s) * (s + 2) *
          (Nat.choose r (s - p) * Nat.choose r (s + 2 - p) * Nat.choose m (s + 1) ^ 2) =
          (Nat.choose r (s + 1 - p) ^ 2 * Nat.choose m (s + 1) ^ 2) *
          ((s + 1 - p) * (r - (s + 1 - p)) * (m - s) * (s + 2)) := by
        calc (s + 2 - p) * (r - (s - p)) * (m - s) * (s + 2) *
              (Nat.choose r (s - p) * Nat.choose r (s + 2 - p) * Nat.choose m (s + 1) ^ 2)
            = (Nat.choose r (s - p) * (r - (s - p))) * (Nat.choose r (s + 2 - p) * (s + 2 - p)) *
              (Nat.choose m (s + 1) ^ 2 * (m - s) * (s + 2)) := by ring
          _ = (Nat.choose r (s + 1 - p) * (s + 1 - p)) * (Nat.choose r (s + 1 - p) * (r - (s + 1 - p))) *
              (Nat.choose m (s + 1) ^ 2 * (m - s) * (s + 2)) := by rw [hr1, hr2]
          _ = _ := by ring
      have hRHS : (s + 2 - p) * (r - (s - p)) * (m - s) * (s + 2) *
          (Nat.choose r (s + 1 - p) ^ 2 * (Nat.choose m s * Nat.choose m (s + 2))) =
          (Nat.choose r (s + 1 - p) ^ 2 * Nat.choose m (s + 1) ^ 2) *
          ((s + 2 - p) * (r - (s - p)) * (s + 1) * (m - (s + 1))) := by
        calc (s + 2 - p) * (r - (s - p)) * (m - s) * (s + 2) *
              (Nat.choose r (s + 1 - p) ^ 2 * (Nat.choose m s * Nat.choose m (s + 2)))
            = (Nat.choose m s * (m - s)) * (Nat.choose m (s + 2) * (s + 2)) *
              (Nat.choose r (s + 1 - p) ^ 2 * (s + 2 - p) * (r - (s - p))) := by ring
          _ = (Nat.choose m (s + 1) * (s + 1)) * (Nat.choose m (s + 1) * (m - (s + 1))) *
              (Nat.choose r (s + 1 - p) ^ 2 * (s + 2 - p) * (r - (s - p))) := by rw [← hm1, hm2]
          _ = _ := by ring
      rw [hLHS, hRHS]
      refine Nat.mul_le_mul_left _ ?_
      have h1 : (r - (s + 1 - p)) * (m - s) ≤ (r - (s - p)) * (m - (s + 1)) := by
        have : ((r - (s + 1 - p) : ℕ) : ℤ) * ((m - s : ℕ) : ℤ) ≤
            ((r - (s - p) : ℕ) : ℤ) * ((m - (s + 1) : ℕ) : ℤ) := by
          zify [show s + 1 - p ≤ r by omega, show s - p ≤ r by omega,
                show s ≤ m by omega, show s + 1 ≤ m by omega, show p ≤ s by omega, show p ≤ s + 1 by omega]
          have hprZ : (p : ℤ) + (r : ℤ) ≤ (m : ℤ) := by omega
          nlinarith
        exact_mod_cast this
      have h2 : (s + 1 - p) * (s + 2) ≤ (s + 2 - p) * (s + 1) := by
        have : ((s + 1 - p : ℕ) : ℤ) * ((s + 2 : ℕ) : ℤ) ≤
            ((s + 2 - p : ℕ) : ℤ) * ((s + 1 : ℕ) : ℤ) := by
          zify [show p ≤ s + 1 by omega, show p ≤ s + 2 by omega]
          nlinarith
        exact_mod_cast this
      calc (s + 1 - p) * (r - (s + 1 - p)) * (m - s) * (s + 2)
          = ((r - (s + 1 - p)) * (m - s)) * ((s + 1 - p) * (s + 2)) := by ring
        _ ≤ ((r - (s - p)) * (m - (s + 1))) * ((s + 2 - p) * (s + 1)) := Nat.mul_le_mul h1 h2
        _ = (s + 2 - p) * (r - (s - p)) * (s + 1) * (m - (s + 1)) := by ring
    · have hzero : (if p ≤ s ∧ s ≤ m then (Nat.choose r (s - p) : ℝ) / (Nat.choose m s : ℝ) else 0) *
          (if p ≤ s + 2 ∧ s + 2 ≤ m then (Nat.choose r (s + 2 - p) : ℝ) / (Nat.choose m (s + 2) : ℝ) else 0) = 0 := by
        by_cases h1 : p ≤ s
        · by_cases h2 : s + 2 ≤ m
          · have hch : Nat.choose r (s + 2 - p) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            simp [h1, h2, hch]
          · simp [h2]
        · simp [h1]
      rw [hzero]; exact sq_nonneg _
  · intro i j k hij hjk h1 h2
    have hi : p ≤ i ∧ i ≤ m := by by_contra h; simp [h] at h1
    have hk : p ≤ k ∧ k ≤ m := by by_contra h; simp [h] at h2
    have hkr : k - p ≤ r := by
      by_contra hlt; push Not at hlt
      have hch : Nat.choose r (k - p) = 0 := Nat.choose_eq_zero_of_lt hlt
      simp [hk, hch] at h2
    have hj : p ≤ j ∧ j ≤ m := ⟨by omega, by omega⟩
    simp only [hj, ↓reduceIte]
    exact div_pos (by exact_mod_cast Nat.choose_pos (by omega)) (by exact_mod_cast Nat.choose_pos (by omega))

/-- **4-Line ULC Variance Bound**:
If `c : ℕ → ℝ` is `IsPF2Seq` and `q k := c k * (Nat.choose r k : ℝ)` for `r ≥ 2`, then
`r * (∑ k ≤ r, q k) * (∑ k ≤ r, k * (k - 1) * q k) ≤ (r - 1) * (∑ k ≤ r, k * q k)²`! -/
theorem ulc_variance_bound (r : ℕ) (hr : 2 ≤ r) {c : ℕ → ℝ} (hc : IsPF2Seq c) :
    (r : ℝ) * (∑ k ∈ Finset.range (r + 1), c k * (Nat.choose r k : ℝ)) *
      (∑ k ∈ Finset.range (r + 1), (k : ℝ) * ((k : ℝ) - 1) * (c k * (Nat.choose r k : ℝ))) ≤
    ((r : ℝ) - 1) * (∑ k ∈ Finset.range (r + 1), (k : ℝ) * (c k * (Nat.choose r k : ℝ))) ^ 2 := by
  let D : ℕ → ℕ → ℝ := fun m j => ∑ k ∈ Finset.range (m + 1), c (k + j) * (Nat.choose m k : ℝ)
  have hD_step : ∀ m j, D (m + 1) j = D m j + D m (j + 1) := by
    intro m j
    have hL : D (m + 1) j =
        c j * 1 + (∑ k ∈ Finset.range m, c (k + 1 + j) * (Nat.choose (m + 1) (k + 1) : ℝ)) +
        c (m + 1 + j) * 1 := by
      dsimp only [D]
      rw [Finset.sum_range_succ', Finset.sum_range_succ, Nat.choose_zero_right, Nat.choose_self]
      simp only [zero_add, Nat.cast_one]; ring
    have hmid : (∑ k ∈ Finset.range m, c (k + 1 + j) * (Nat.choose (m + 1) (k + 1) : ℝ)) =
        (∑ k ∈ Finset.range m, c (k + 1 + j) * (Nat.choose m k : ℝ)) +
        (∑ k ∈ Finset.range m, c (k + 1 + j) * (Nat.choose m (k + 1) : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ]; push_cast; ring
    have hshift1 : D m j = c j * 1 + ∑ k ∈ Finset.range m, c (k + 1 + j) * (Nat.choose m (k + 1) : ℝ) := by
      dsimp only [D]; rw [Finset.sum_range_succ', Nat.choose_zero_right]; simp [add_comm]
    have hshift2 : D m (j + 1) = (∑ k ∈ Finset.range m, c (k + 1 + j) * (Nat.choose m k : ℝ)) + c (m + 1 + j) * 1 := by
      dsimp only [D]; rw [Finset.sum_range_succ, Nat.choose_self]
      have hcongr : ∀ k, k + (j + 1) = k + 1 + j := fun k => by omega
      simp only [hcongr, Nat.cast_one]
    rw [hL, hmid, hshift1, hshift2]; ring
  have hD_pf2 : ∀ m, IsPF2Seq (D m) := by
    intro m
    induction m with
    | zero => simpa [D] using hc
    | succ m ih =>
      have heq : D (m + 1) = fun j => 1 * D m j + 1 * D m (j + 1) := funext fun j => by
        rw [one_mul, one_mul, hD_step]
      rw [heq]
      exact isPF2Seq_linear_step ih (by norm_num) (by norm_num)
  set m := r - 2
  have hr_eq : r = m + 2 := by omega
  have hS0 : (∑ k ∈ Finset.range (r + 1), c k * (Nat.choose r k : ℝ)) =
      D m 0 + 2 * D m 1 + D m 2 := by
    have : (∑ k ∈ Finset.range (r + 1), c k * (Nat.choose r k : ℝ)) = D r 0 := by simp [D]
    rw [this, hr_eq, hD_step, hD_step, hD_step]; ring
  have hS1 : (∑ k ∈ Finset.range (r + 1), (k : ℝ) * (c k * (Nat.choose r k : ℝ))) =
      (r : ℝ) * (D m 1 + D m 2) := by
    have h1 : (∑ k ∈ Finset.range (r + 1), (k : ℝ) * (c k * (Nat.choose r k : ℝ))) =
        (r : ℝ) * D (m + 1) 1 := by
      rw [hr_eq, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, D, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hch : (k + 1) * Nat.choose (m + 2) (k + 1) = (m + 2) * Nat.choose (m + 1) k := by
        have := Nat.add_one_mul_choose_eq (m + 1) k; linarith
      have hchR : ((k + 1 : ℕ) : ℝ) * (Nat.choose (m + 2) (k + 1) : ℝ) =
          ((m + 2 : ℕ) : ℝ) * (Nat.choose (m + 1) k : ℝ) := by exact_mod_cast hch
      push_cast at hchR ⊢
      linear_combination c (k + 1) * hchR
    rw [h1, hD_step]
  have hS2 : (∑ k ∈ Finset.range (r + 1), (k : ℝ) * ((k : ℝ) - 1) * (c k * (Nat.choose r k : ℝ))) =
      (r : ℝ) * ((r : ℝ) - 1) * D m 2 := by
    rw [hr_eq, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [zero_add, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, sub_self, mul_zero]
    dsimp only [D]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hch1 : (k + 2) * Nat.choose (m + 2) (k + 2) = (m + 2) * Nat.choose (m + 1) (k + 1) := by
      have := Nat.add_one_mul_choose_eq (m + 1) (k + 1); linarith
    have hch2 : (k + 1) * Nat.choose (m + 1) (k + 1) = (m + 1) * Nat.choose m k := by
      have := Nat.add_one_mul_choose_eq m k; linarith
    have hch : (k + 2) * (k + 1) * Nat.choose (m + 2) (k + 2) = (m + 2) * (m + 1) * Nat.choose m k := by
      calc (k + 2) * (k + 1) * Nat.choose (m + 2) (k + 2)
          = (k + 1) * ((k + 2) * Nat.choose (m + 2) (k + 2)) := by ring
        _ = (m + 2) * ((k + 1) * Nat.choose (m + 1) (k + 1)) := by rw [hch1]; ring
        _ = (m + 2) * (m + 1) * Nat.choose m k := by rw [hch2]; ring
    have hchR : (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (Nat.choose (m + 2) (k + 2) : ℝ) =
        (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) * (Nat.choose m k : ℝ) := by exact_mod_cast hch
    push_cast at hchR ⊢
    linear_combination c (k + 2) * hchR
  rw [hS0, hS1, hS2]
  have hlc : D m 0 * D m 2 ≤ (D m 1) ^ 2 := by
    have := (hD_pf2 m).2 0 1 1 (by omega)
    linarith
  have hr1 : 0 ≤ (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hr2 : 0 ≤ (r : ℝ) ^ 2 * ((r : ℝ) - 1) := by positivity
  have hdiff : ((r : ℝ) - 1) * ((r : ℝ) * (D m 1 + D m 2)) ^ 2 -
      (r : ℝ) * (D m 0 + 2 * D m 1 + D m 2) * ((r : ℝ) * ((r : ℝ) - 1) * D m 2) =
      (r : ℝ) ^ 2 * ((r : ℝ) - 1) * ((D m 1) ^ 2 - D m 0 * D m 2) := by ring
  nlinarith

/-- **Newton's ULC Inequality via Rolle / Derivative + Reversal** (for any real-rooted polynomial
`p` of degree `≤ m` with nonnegative coefficients):
`s ↦ if s ≤ m then p.coeff s / C(m, s) else 0` is `IsPF2Seq`! -/
theorem newton_ulc_of_real_rooted {p : Polynomial ℝ} (m : ℕ) (hdeg : p.natDegree ≤ m)
    (hnn : ∀ k, 0 ≤ p.coeff k)
    (hreal : ∀ z : ℂ, 0 < z.im → Polynomial.aeval z p ≠ 0) :
    IsPF2Seq (fun s => if s ≤ m then p.coeff s / (Nat.choose m s : ℝ) else 0) := by
  have hderiv_real : ∀ q : Polynomial ℝ, (∀ z : ℂ, 0 < z.im → Polynomial.aeval z q ≠ 0) →
      q.derivative ≠ 0 → ∀ z : ℂ, 0 < z.im → Polynomial.aeval z q.derivative ≠ 0 := by
    intro q hq hqd z hz h0
    have hqne : q ≠ 0 := fun h => hqd (by simp [h])
    let Q : Polynomial ℂ := q.map (algebraMap ℝ ℂ)
    have hQne : Q ≠ 0 := fun h => hqne (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by rw [Polynomial.map_zero]; exact h))
    have hQ_uhp : ∀ w : ℂ, 0 < w.im → Q.eval w ≠ 0 := fun w hw => by
      simpa [Q, Polynomial.eval_map, ← Polynomial.aeval_def] using hq w hw
    have hroots_im : ∀ r ∈ Q.roots, r.im ≤ 0 := fun r hr => by
      by_contra hlt; push Not at hlt
      exact hQ_uhp r hlt ((Polynomial.mem_roots hQne).mp hr)
    have hsplit := IsAlgClosed.splits Q
    have hfac := hsplit.eq_prod_roots
    have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
    have hzr : ∀ r ∈ Q.roots, z ≠ r := fun r hr heq => by linarith [hroots_im r hr, heq ▸ hz]
    have hQ_roots_ne : Q.roots ≠ 0 := by
      intro hempty
      have hdeg0 : Q.natDegree = 0 := by rw [hsplit.natDegree_eq_card_roots, hempty, Multiset.card_zero]
      have hqdeg0 : q.natDegree = 0 := by
        rwa [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective] at hdeg0
      have hqC := Polynomial.eq_C_of_natDegree_eq_zero hqdeg0
      exact hqd (by rw [hqC, Polynomial.derivative_C])
    have hlog : Q.derivative.eval z / Q.eval z = (Q.roots.map (fun r => (z - r)⁻¹)).sum := by
      have hderiv_prod : ∀ S : Multiset ℂ, (∀ r ∈ S, z ≠ r) →
          (Polynomial.derivative (S.map (fun r => Polynomial.X - Polynomial.C r)).prod).eval z /
            ((S.map (fun r => Polynomial.X - Polynomial.C r)).prod).eval z =
          (S.map (fun r => (z - r)⁻¹)).sum := by
        intro S
        induction S using Multiset.induction_on with
        | empty => intro _; simp
        | @cons a S ih =>
          intro hS
          have hza : z - a ≠ 0 := sub_ne_zero.mpr (hS a (Multiset.mem_cons_self a S))
          have hS' : ∀ r ∈ S, z ≠ r := fun r hr => hS r (Multiset.mem_cons_of_mem hr)
          have hprod_ne : ((S.map (fun r => Polynomial.X - Polynomial.C r)).prod).eval z ≠ 0 := by
            rw [Polynomial.eval_multiset_prod]
            intro h0'; rw [Multiset.prod_eq_zero_iff] at h0'
            obtain ⟨f, hf, hf0⟩ := Multiset.mem_map.mp h0'
            obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hf
            simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hf0
            exact hS' r hr hf0
          simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
            Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
            Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          rw [← ih hS']; field_simp [hza, hprod_ne]
      have h1 := congr_arg Polynomial.derivative hfac
      have h2 : Q.derivative.eval z =
          Q.leadingCoeff * (Polynomial.derivative (Q.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod).eval z := by
        rw [h1, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
      have h3 : Q.eval z =
          Q.leadingCoeff * ((Q.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod).eval z := by
        conv_lhs => rw [hfac]; rw [Polynomial.eval_mul, Polynomial.eval_C]
      rw [h2, h3, mul_div_mul_left _ _ hlc]
      exact hderiv_prod Q.roots hzr
    have hQz0 : Q.derivative.eval z = 0 := by
      simpa [Q, Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def] using h0
    rw [hQz0, zero_div] at hlog
    have him_neg : ((Q.roots.map (fun r => (z - r)⁻¹)).sum).im < 0 := by
      have haux : ∀ S : Multiset ℂ, (∀ r ∈ S, r.im ≤ 0) → S ≠ 0 →
          ((S.map (fun r => (z - r)⁻¹)).sum).im < 0 := by
        intro S
        induction S using Multiset.induction_on with
        | empty => intro _ h; exact absurd rfl h
        | @cons a S ih =>
          intro hS _
          simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
          have ha : ((z - a)⁻¹).im < 0 := by
            have hpos : 0 < (z - a).im := by simp only [Complex.sub_im]; linarith [hS a (Multiset.mem_cons_self a S)]
            have hne : z - a ≠ 0 := fun h => by rw [h, Complex.zero_im] at hpos; linarith
            rw [Complex.inv_im]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) (Complex.normSq_pos.mpr hne)
          by_cases hS0 : S = 0
          · subst hS0; simpa using ha
          · linarith [ih (fun r hr => hS r (Multiset.mem_cons_of_mem hr)) hS0]
      exact haux Q.roots hroots_im hQ_roots_ne
    rw [← hlog, Complex.zero_im] at him_neg
    linarith
  have hrev_real : ∀ (n : ℕ) (q : Polynomial ℝ), q.natDegree ≤ n →
      (∀ z : ℂ, 0 < z.im → Polynomial.aeval z q ≠ 0) →
      let qrev : Polynomial ℝ := ∑ k ∈ Finset.range (n + 1), Polynomial.C (q.coeff (n - k)) * Polynomial.X ^ k
      ∀ z : ℂ, 0 < z.im → Polynomial.aeval z qrev ≠ 0 := by
    intro n q hqn hq qrev z hz
    have hzne : z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz; linarith
    have heval : Polynomial.aeval z qrev = z ^ n * Polynomial.aeval z⁻¹ q := by
      dsimp only [qrev]
      rw [map_sum, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hqn), Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
      · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_range] at hk1 hk2; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        simp only [Finset.mem_range] at hk
        simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap]
        have hpow : z ^ n * (z⁻¹) ^ (n - k) = z ^ k := by
          rw [inv_pow, ← div_eq_mul_inv]
          have h1 : z ^ n = z ^ k * z ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
          rw [h1, mul_div_cancel_right₀ _ (pow_ne_zero _ hzne)]
        calc ((q.coeff (n - k) : ℝ) : ℂ) * z ^ k
            = ((q.coeff (n - k) : ℝ) : ℂ) * (z ^ n * (z⁻¹) ^ (n - k)) := by rw [hpow]
          _ = z ^ n * (((q.coeff (n - k) : ℝ) : ℂ) * (z⁻¹) ^ (n - k)) := by ring
    rw [heval]
    refine mul_ne_zero (pow_ne_zero n hzne) ?_
    intro h0
    have hconj : Polynomial.aeval (starRingEnd ℂ z⁻¹) q = 0 := by
      rw [Polynomial.aeval_conj, h0, map_zero]
    have hconj_im : 0 < (starRingEnd ℂ z⁻¹).im := by
      rw [Complex.conj_im, Complex.inv_im, neg_div, neg_neg]
      exact div_pos hz (Complex.normSq_pos.mpr hzne)
    exact hq (starRingEnd ℂ z⁻¹) hconj_im hconj
  have hquad_disc : ∀ c0 c1 c2 : ℝ,
      (∀ z : ℂ, 0 < z.im → Polynomial.aeval z (Polynomial.C c0 + Polynomial.C (2 * c1) * Polynomial.X +
        Polynomial.C c2 * Polynomial.X ^ 2) ≠ 0) →
      c0 * c2 ≤ c1 ^ 2 := by
    intro c0 c1 c2 hq
    by_contra hlt; push Not at hlt
    have hc2_ne : c2 ≠ 0 := fun h => by rw [h, mul_zero] at hlt; nlinarith [sq_nonneg c1]
    let Δ := c0 * c2 - c1 ^ 2
    have hΔ : 0 < Δ := by dsimp only [Δ]; linarith
    let sgn : ℝ := if 0 < c2 then 1 else -1
    let z : ℂ := ((-c1 / c2 : ℝ) : ℂ) + ((sgn * Real.sqrt Δ / c2 : ℝ) : ℂ) * Complex.I
    have hz_im : 0 < z.im := by
      simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add, sgn]
      split_ifs with hc2p
      · exact div_pos (by simp [Real.sqrt_pos.mpr hΔ]) hc2p
      · have hc2n : c2 < 0 := lt_of_le_of_ne (le_of_not_gt hc2p) hc2_ne
        exact div_pos_of_neg_of_neg (by nlinarith [Real.sqrt_pos.mpr hΔ]) hc2n
    have hroot : Polynomial.aeval z (Polynomial.C c0 + Polynomial.C (2 * c1) * Polynomial.X +
        Polynomial.C c2 * Polynomial.X ^ 2) = 0 := by
      simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap]
      apply Complex.ext
      · simp only [z, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, sq,
          mul_zero, sub_zero, zero_mul, add_zero, zero_add, mul_one]
        have hsgn2 : sgn ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
        have hsqΔ : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt (le_of_lt hΔ)
        ring_nf
        rw [hsgn2, hsqΔ]
        dsimp only [Δ]
        field_simp [hc2_ne]
        ring
      · simp only [z, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.zero_im, sq, mul_zero, zero_mul, add_zero, zero_add, mul_one,
          Complex.add_re, Complex.mul_re, sub_zero]
        field_simp [hc2_ne]; ring
    exact hq z hz_im hroot
  -- Local log-concavity + no internal zeros!
  set c : ℕ → ℝ := fun s => if s ≤ m then p.coeff s / (Nat.choose m s : ℝ) else 0
  have hc_nn : ∀ s, 0 ≤ c s := fun s => by dsimp only [c]; split_ifs; exact div_nonneg (hnn s) (by positivity); exact le_rfl
  apply isPF2Seq_of_local hc_nn
  · intro s
    by_cases hs2 : s + 2 ≤ m
    · have hiter_deriv : ∀ (k : ℕ) (q : Polynomial ℝ),
          (∀ z : ℂ, 0 < z.im → Polynomial.aeval z q ≠ 0) →
          Polynomial.derivative^[k] q ≠ 0 →
          ∀ z : ℂ, 0 < z.im → Polynomial.aeval z (Polynomial.derivative^[k] q) ≠ 0 := by
        intro k
        induction k with
        | zero => intro q hq _; exact hq
        | succ k ih =>
          intro q hq hne
          rw [Function.iterate_succ_apply'] at hne ⊢
          exact hderiv_real _ (ih q hq (fun h => hne (by simp [h]))) hne
      have hiter_deg : ∀ k (q : Polynomial ℝ), (Polynomial.derivative^[k] q).natDegree ≤ q.natDegree - k := by
        intro k
        induction k with
        | zero => intro q; simp
        | succ k ih =>
          intro q
          rw [Function.iterate_succ_apply']
          have h1 : (Polynomial.derivative^[k] q).derivative.natDegree ≤ (Polynomial.derivative^[k] q).natDegree - 1 :=
            Polynomial.natDegree_derivative_le _
          have h2 := ih q
          omega
      let p1 := Polynomial.derivative^[s] p
      by_cases hp1_0 : p1 = 0
      · have h2 := congr_arg (fun q : Polynomial ℝ => q.coeff 2) hp1_0
        rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_zero, nsmul_eq_mul] at h2
        have hfac_ne : ((Nat.descFactorial (2 + s) s : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast (ne_of_gt (Nat.descFactorial_pos.mpr (by omega)))
        have hc2 : p.coeff (s + 2) = 0 := by
          rw [add_comm 2 s] at h2 hfac_ne; exact (mul_eq_zero.mp h2).resolve_left hfac_ne
        simp only [c, hs2, ↓reduceIte, hc2, zero_div, mul_zero]; exact sq_nonneg _
      · have hp1_real := hiter_deriv s p hreal hp1_0
        have hp1_deg : p1.natDegree ≤ m - s := le_trans (hiter_deg s p) (by omega)
        let p2 : Polynomial ℝ := ∑ k ∈ Finset.range (m - s + 1),
          Polynomial.C (p1.coeff (m - s - k)) * Polynomial.X ^ k
        have hp2_real := hrev_real (m - s) p1 hp1_deg hp1_real
        have hp2_coeff : ∀ t, t ≤ m - s → p2.coeff t = p1.coeff (m - s - t) := fun t ht => by
          dsimp only [p2]
          change (Polynomial.lcoeff ℝ t) (∑ k ∈ Finset.range (m - s + 1),
            Polynomial.C (p1.coeff (m - s - k)) * Polynomial.X ^ k) = p1.coeff (m - s - t)
          rw [map_sum, Finset.sum_eq_single t]
          · simp
          · intro k _ hne; simp [Polynomial.coeff_X_pow, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        let p3 := Polynomial.derivative^[m - s - 2] p2
        by_cases hp3_0 : p3 = 0
        · have h0 := congr_arg (fun q : Polynomial ℝ => q.coeff 0) hp3_0
          rw [Polynomial.coeff_iterate_derivative, zero_add, hp2_coeff (m - s - 2) (by omega),
              show m - s - (m - s - 2) = 2 by omega, Polynomial.coeff_iterate_derivative,
              Polynomial.coeff_zero, nsmul_eq_mul, nsmul_eq_mul] at h0
          have hfac1 : ((Nat.descFactorial (m - s - 2) (m - s - 2) : ℕ) : ℝ) ≠ 0 := by
            exact_mod_cast (ne_of_gt (Nat.descFactorial_pos.mpr le_rfl))
          have hfac2 : ((Nat.descFactorial (2 + s) s : ℕ) : ℝ) ≠ 0 := by
            exact_mod_cast (ne_of_gt (Nat.descFactorial_pos.mpr (by omega)))
          have hc2 : p.coeff (s + 2) = 0 := by
            have h1 := (mul_eq_zero.mp h0).resolve_left hfac1
            rw [add_comm 2 s] at h1 hfac2
            exact (mul_eq_zero.mp h1).resolve_left hfac2
          simp only [c, hs2, ↓reduceIte, hc2, zero_div, mul_zero]; exact sq_nonneg _
        · have hp3_real := hiter_deriv (m - s - 2) p2 hp2_real hp3_0
          have hp2_deg : p2.natDegree ≤ m - s := by
            refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun k hk => ?_)
            have hk' : k ≤ m - s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [Polynomial.natDegree_X_pow]; exact hk')
          have hp3_deg : p3.natDegree ≤ 2 := le_trans (hiter_deg (m - s - 2) p2) (by omega)
          have hp3_eq : p3 = Polynomial.C (p3.coeff 0) + Polynomial.C (p3.coeff 1) * Polynomial.X +
              Polynomial.C (p3.coeff 2) * Polynomial.X ^ 2 := by
            ext k
            cases k with
            | zero => simp
            | succ k =>
              cases k with
              | zero => simp
              | succ k =>
                cases k with
                | zero => simp
                | succ k => simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p3.natDegree < k + 3)]
          have hdisc := hquad_disc (p3.coeff 0) (p3.coeff 1 / 2) (p3.coeff 2) (by
            have : Polynomial.C (p3.coeff 0) + Polynomial.C (2 * (p3.coeff 1 / 2)) * Polynomial.X +
                Polynomial.C (p3.coeff 2) * Polynomial.X ^ 2 = p3 := by
              rw [mul_div_cancel₀ _ (by norm_num)]; exact hp3_eq.symm
            rw [this]; exact hp3_real)
          have hp3_coeff : ∀ j : ℕ, j ≤ 2 →
              p3.coeff j = ((Nat.factorial m : ℝ) / 2) * (Nat.choose 2 j : ℝ) * c (s + 2 - j) := by
            intro j hj
            have h1 : p3.coeff j = p2.coeff (j + (m - s - 2)) * ((Nat.descFactorial (j + (m - s - 2)) (m - s - 2) : ℕ) : ℝ) := by
              rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul, mul_comm]
            have h2 : p2.coeff (j + (m - s - 2)) = p1.coeff (2 - j) := by
              rw [hp2_coeff (j + (m - s - 2)) (by omega), show m - s - (j + (m - s - 2)) = 2 - j by omega]
            have h3 : p1.coeff (2 - j) = p.coeff (2 - j + s) * ((Nat.descFactorial (2 - j + s) s : ℕ) : ℝ) := by
              rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul, mul_comm]
            rw [h1, h2, h3, show 2 - j + s = s + 2 - j by omega]
            simp only [c, show s + 2 - j ≤ m by omega, ↓reduceIte]
            have hch_pos : (0 : ℝ) < Nat.choose m (s + 2 - j) := by exact_mod_cast Nat.choose_pos (by omega)
            have hnat : 2 * (Nat.choose m (s + 2 - j) * Nat.descFactorial (s + 2 - j) s *
                Nat.descFactorial (j + (m - s - 2)) (m - s - 2)) =
                Nat.factorial m * Nat.choose 2 j := by
              have hfac_m := Nat.choose_mul_factorial_mul_factorial (show s + 2 - j ≤ m by omega)
              have hd1 : Nat.descFactorial (s + 2 - j) s * Nat.factorial (2 - j) = Nat.factorial (s + 2 - j) := by
                have := Nat.factorial_mul_descFactorial (show s ≤ s + 2 - j by omega)
                rw [show s + 2 - j - s = 2 - j by omega, mul_comm] at this; exact this
              have hd2 : Nat.descFactorial (j + (m - s - 2)) (m - s - 2) * Nat.factorial j =
                  Nat.factorial (m - (s + 2 - j)) := by
                have h := Nat.factorial_mul_descFactorial (show m - s - 2 ≤ j + (m - s - 2) by omega)
                rw [show j + (m - s - 2) - (m - s - 2) = j by omega, mul_comm] at h
                rw [h, show j + (m - s - 2) = m - (s + 2 - j) by omega]
              have h2_eq : 2 = Nat.choose 2 j * (Nat.factorial j * Nat.factorial (2 - j)) := by
                have := Nat.choose_mul_factorial_mul_factorial hj; simp at this; linarith
              have hmul : (Nat.factorial j * Nat.factorial (2 - j)) *
                  (2 * (Nat.choose m (s + 2 - j) * Nat.descFactorial (s + 2 - j) s *
                    Nat.descFactorial (j + (m - s - 2)) (m - s - 2))) =
                  (Nat.factorial j * Nat.factorial (2 - j)) * (Nat.factorial m * Nat.choose 2 j) := by
                calc (Nat.factorial j * Nat.factorial (2 - j)) *
                      (2 * (Nat.choose m (s + 2 - j) * Nat.descFactorial (s + 2 - j) s *
                        Nat.descFactorial (j + (m - s - 2)) (m - s - 2)))
                    = 2 * (Nat.choose m (s + 2 - j) *
                        (Nat.descFactorial (s + 2 - j) s * Nat.factorial (2 - j)) *
                        (Nat.descFactorial (j + (m - s - 2)) (m - s - 2) * Nat.factorial j)) := by ring
                  _ = 2 * Nat.factorial m := by rw [hd1, hd2, hfac_m]
                  _ = (Nat.choose 2 j * (Nat.factorial j * Nat.factorial (2 - j))) * Nat.factorial m := by rw [← h2_eq]
                  _ = (Nat.factorial j * Nat.factorial (2 - j)) * (Nat.factorial m * Nat.choose 2 j) := by ring
              exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (2 - j))) hmul
            have hreal_eq : 2 * ((Nat.choose m (s + 2 - j) : ℝ) *
                ((Nat.descFactorial (s + 2 - j) s : ℕ) : ℝ) *
                ((Nat.descFactorial (j + (m - s - 2)) (m - s - 2) : ℕ) : ℝ)) =
                (Nat.factorial m : ℝ) * (Nat.choose 2 j : ℝ) := by exact_mod_cast hnat
            field_simp [ne_of_gt hch_pos]
            linear_combination p.coeff (s + 2 - j) * hreal_eq
          rw [hp3_coeff 0 (by omega), hp3_coeff 1 (by omega), hp3_coeff 2 (by omega)] at hdisc
          norm_num [Nat.choose] at hdisc
          have hfac_pos : 0 < ((Nat.factorial m : ℝ) / 2) ^ 2 :=
            sq_pos_of_pos (div_pos (by exact_mod_cast Nat.factorial_pos m) (by norm_num))
          have h1 : ((Nat.factorial m : ℝ) / 2) ^ 2 * (c (s + 2) * c s) ≤
              ((Nat.factorial m : ℝ) / 2) ^ 2 * (c (s + 1)) ^ 2 := by nlinarith
          nlinarith
    · simp only [c, hs2, ↓reduceIte, mul_zero]; exact sq_nonneg _
  · -- No internal zeros: real-rooted polynomial with nonnegative coefficients factors as `lc * ∏ (X - r_i)` (`r_i ≤ 0`)!
    intro i j k hij hjk hci hck
    by_contra hcj_le
    have hcj0 : c j = 0 := le_antisymm (le_of_not_gt hcj_le) (hc_nn j)
    have hk_le : k ≤ m := by by_contra h; simp [c, h] at hck
    have hj_le : j ≤ m := by omega
    have hi_le : i ≤ m := by omega
    have hpi_pos : 0 < p.coeff i := by
      simp only [c, hi_le, ↓reduceIte] at hci
      exact (div_pos_iff_of_pos_right (by exact_mod_cast Nat.choose_pos hi_le)).mp hci
    have hpk_pos : 0 < p.coeff k := by
      simp only [c, hk_le, ↓reduceIte] at hck
      exact (div_pos_iff_of_pos_right (by exact_mod_cast Nat.choose_pos hk_le)).mp hck
    have hpj0 : p.coeff j = 0 := by
      simp only [c, hj_le, ↓reduceIte] at hcj0
      exact (div_eq_zero_iff.mp hcj0).resolve_right (ne_of_gt (by exact_mod_cast Nat.choose_pos hj_le))
    have hpne : p ≠ 0 := fun h => by simp [h] at hpi_pos
    let PC : Polynomial ℂ := p.map (algebraMap ℝ ℂ)
    have hPCne : PC ≠ 0 := fun h => hpne (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by rw [Polynomial.map_zero]; exact h))
    have hroots_nonpos : ∀ r ∈ PC.roots, r.im = 0 ∧ r.re ≤ 0 := by
      intro r hr
      have h0 : Polynomial.aeval r p = 0 := by
        simpa [PC, Polynomial.eval_map, ← Polynomial.aeval_def] using (Polynomial.mem_roots hPCne).mp hr
      have him : r.im = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hreal (starRingEnd ℂ r) (by simp; linarith) (by rw [Polynomial.aeval_conj, h0, map_zero])
        · exact hreal r hgt h0
      refine ⟨him, ?_⟩
      by_contra hpos; push Not at hpos
      have hreq : r = (r.re : ℂ) := Complex.ext rfl (by simp [him])
      have h0R : p.eval r.re = 0 := by
        apply Complex.ofReal_injective
        rw [Complex.ofReal_zero, ← Complex.coe_algebraMap]
        change (algebraMap ℝ ℂ) (Polynomial.aeval r.re p) = 0
        rw [← Polynomial.aeval_algebraMap_apply ℂ r.re p, Complex.coe_algebraMap, ← hreq]
        exact h0
      have hpos_ev : 0 < p.eval r.re := by
        rw [Polynomial.eval_eq_sum_range]
        have hmem : i ∈ Finset.range (p.natDegree + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero (ne_of_gt hpi_pos)))
        have hle := Finset.single_le_sum (f := fun t => p.coeff t * r.re ^ t)
          (fun t _ => mul_nonneg (hnn t) (pow_nonneg (le_of_lt hpos) t)) hmem
        have hterm : 0 < p.coeff i * r.re ^ i := mul_pos hpi_pos (pow_pos hpos i)
        linarith
      linarith
    have hprod_no_gap : ∀ (S : Multiset ℂ), (∀ r ∈ S, r.im = 0 ∧ r.re ≤ 0) →
        let Q : Polynomial ℝ := (S.map (fun r => Polynomial.X - Polynomial.C r.re)).prod
        (∀ t, 0 ≤ Q.coeff t) ∧
        (∀ a b d_idx : ℕ, a ≤ b → b ≤ d_idx → 0 < Q.coeff a → 0 < Q.coeff d_idx → 0 < Q.coeff b) := by
      intro S
      induction S using Multiset.induction_on with
      | empty =>
        intro _
        refine ⟨fun t => by simp [Polynomial.coeff_one]; split_ifs <;> norm_num, fun a b d_idx hab hbd ha hd => ?_⟩
        simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one] at ha hd ⊢
        have ha0 : a = 0 := by by_contra h; simp [h] at ha
        have hd0 : d_idx = 0 := by by_contra h; simp [h] at hd
        have hb0 : b = 0 := by omega
        simp [hb0]
      | @cons r S ih =>
        intro hS
        obtain ⟨hQ_nn, hQ_ng⟩ := ih (fun u hu => hS u (Multiset.mem_cons_of_mem hu))
        set Q := (S.map (fun u => Polynomial.X - Polynomial.C u.re)).prod
        have hr_nn : 0 ≤ -r.re := neg_nonneg.mpr (hS r (Multiset.mem_cons_self r S)).2
        have hfac : (Polynomial.X - Polynomial.C r.re) * Q =
            Polynomial.X * Q + Polynomial.C (-r.re) * Q := by simp [sub_eq_add_neg, add_mul]
        have hcoeff_eq : ∀ t : ℕ, ((Polynomial.X - Polynomial.C r.re) * Q).coeff t =
            (if t = 0 then 0 else Q.coeff (t - 1)) + (-r.re) * Q.coeff t := fun t => by
          rw [hfac, Polynomial.coeff_add, Polynomial.coeff_C_mul]
          cases t with
          | zero => simp
          | succ t => simp [Polynomial.coeff_X_mul]
        refine ⟨fun t => ?_, fun a b d_idx hab hbd ha hd => ?_⟩
        · rw [Multiset.map_cons, Multiset.prod_cons]
          change 0 ≤ ((Polynomial.X - Polynomial.C r.re) * Q).coeff t
          rw [hcoeff_eq]
          have h1 : 0 ≤ if t = 0 then 0 else Q.coeff (t - 1) := by split_ifs; exact le_rfl; exact hQ_nn _
          exact add_nonneg h1 (mul_nonneg hr_nn (hQ_nn t))
        · rw [Multiset.map_cons, Multiset.prod_cons] at ha hd ⊢
          change 0 < ((Polynomial.X - Polynomial.C r.re) * Q).coeff a at ha
          change 0 < ((Polynomial.X - Polynomial.C r.re) * Q).coeff d_idx at hd
          change 0 < ((Polynomial.X - Polynomial.C r.re) * Q).coeff b
          rw [hcoeff_eq] at ha hd ⊢
          rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
          · rw [← hr0, zero_mul, add_zero] at ha hd ⊢
            have ha0 : a ≠ 0 := fun h => by simp [h] at ha
            have hd0 : d_idx ≠ 0 := fun h => by simp [h] at hd
            have hb0 : b ≠ 0 := by omega
            simp only [ha0, hd0, hb0, ↓reduceIte] at ha hd ⊢
            exact hQ_ng (a - 1) (b - 1) (d_idx - 1) (by omega) (by omega) ha hd
          · have ha_ex : (a ≠ 0 ∧ 0 < Q.coeff (a - 1)) ∨ 0 < Q.coeff a := by
              by_cases h1 : 0 < Q.coeff a
              · exact Or.inr h1
              · left
                have hQ0 : Q.coeff a = 0 := le_antisymm (le_of_not_gt h1) (hQ_nn a)
                rw [hQ0, mul_zero, add_zero] at ha
                by_cases ha0 : a = 0
                · simp [ha0] at ha
                · exact ⟨ha0, by simpa [ha0] using ha⟩
            have hd_ex : (d_idx ≠ 0 ∧ 0 < Q.coeff (d_idx - 1)) ∨ 0 < Q.coeff d_idx := by
              by_cases h1 : 0 < Q.coeff d_idx
              · exact Or.inr h1
              · left
                have hQ0 : Q.coeff d_idx = 0 := le_antisymm (le_of_not_gt h1) (hQ_nn d_idx)
                rw [hQ0, mul_zero, add_zero] at hd
                by_cases hd0 : d_idx = 0
                · simp [hd0] at hd
                · exact ⟨hd0, by simpa [hd0] using hd⟩
            have h1 : 0 ≤ if b = 0 then 0 else Q.coeff (b - 1) := by split_ifs; exact le_rfl; exact hQ_nn _
            have h2 : 0 ≤ -r.re * Q.coeff b := mul_nonneg (le_of_lt hr_pos) (hQ_nn b)
            rcases ha_ex with ⟨ha0, ha'⟩ | ha' <;> rcases hd_ex with ⟨hd0, hd'⟩ | hd'
            · have hb0 : b ≠ 0 := by omega
              have hpos := hQ_ng (a - 1) (b - 1) (d_idx - 1) (by omega) (by omega) ha' hd'
              simp only [hb0, ↓reduceIte]; linarith
            · by_cases hbe : b = 0
              · exfalso; omega
              · have hpos := hQ_ng (a - 1) (b - 1) d_idx (by omega) (by omega) ha' hd'
                simp only [hbe, ↓reduceIte]; linarith
            · by_cases hbe : b ≤ d_idx - 1
              · have hpos := hQ_ng a b (d_idx - 1) hab hbe ha' hd'
                nlinarith
              · have hbe' : b = d_idx := by omega
                rw [hbe'] at h2 ⊢; simp only [hd0, ↓reduceIte]; linarith
            · have hpos := hQ_ng a b d_idx hab hbd ha' hd'
              nlinarith
    obtain ⟨_, hQ_ng⟩ := hprod_no_gap PC.roots hroots_nonpos
    have hp_eq_Q : p = Polynomial.C p.leadingCoeff *
        (PC.roots.map (fun r => Polynomial.X - Polynomial.C r.re)).prod := by
      apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
      have hfac := (IsAlgClosed.splits PC).eq_prod_roots
      have hlc_eq : PC.leadingCoeff = (p.leadingCoeff : ℂ) := by
        simp [PC, Polynomial.leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℝ ℂ)]
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map,
          Complex.coe_algebraMap]
      have hmap_eq : Multiset.map (Polynomial.map (algebraMap ℝ ℂ) ∘ fun r : ℂ => Polynomial.X - Polynomial.C r.re) PC.roots =
          Multiset.map (fun r : ℂ => Polynomial.X - Polynomial.C r) PC.roots := by
        refine Multiset.map_congr rfl fun r hr => ?_
        have him := (hroots_nonpos r hr).1
        have hreq : (r.re : ℂ) = r := Complex.ext rfl (by simp [him])
        simp [Function.comp_apply, Complex.coe_algebraMap, hreq]
      rw [hmap_eq, ← hlc_eq]; exact hfac
    have hlc_pos : 0 < p.leadingCoeff :=
      lt_of_le_of_ne (hnn p.natDegree) (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr hpne))
    have hp_c : ∀ t, p.coeff t = p.leadingCoeff *
        ((PC.roots.map (fun r : ℂ => Polynomial.X - Polynomial.C r.re)).prod).coeff t := fun t => by
      conv_lhs => rw [hp_eq_Q]; rw [Polynomial.coeff_C_mul]
    rw [hp_c i] at hpi_pos
    rw [hp_c k] at hpk_pos
    rw [hp_c j] at hpj0
    have hQi : 0 < ((PC.roots.map (fun r : ℂ => Polynomial.X - Polynomial.C r.re)).prod).coeff i :=
      pos_of_mul_pos_right hpi_pos (le_of_lt hlc_pos)
    have hQk : 0 < ((PC.roots.map (fun r : ℂ => Polynomial.X - Polynomial.C r.re)).prod).coeff k :=
      pos_of_mul_pos_right hpk_pos (le_of_lt hlc_pos)
    have hQj := hQ_ng i j k hij hjk hQi hQk
    nlinarith

/-! ### Part 3: Pinned Block `RR₂`, Pinned ULC, and BBL Symmetric Homogenization Catapult -/

/-- Left shift with zero padding `k ↦ if s ≤ k then w (k - s) else 0` preserves `IsPF2Seq`. -/
lemma isPF2Seq_left_shift {w : ℕ → ℝ} (hw : IsPF2Seq w) (s : ℕ) :
    IsPF2Seq (fun k => if s ≤ k then w (k - s) else 0) := by
  refine ⟨fun k => by dsimp only; split_ifs; exact hw.1 _; exact le_rfl, fun i j m hij => ?_⟩
  by_cases hi : s ≤ i
  · have hj : s ≤ j := by omega
    have him : s ≤ i + m := by omega
    have hjm : s ≤ j + m := by omega
    simp only [hi, hj, him, hjm, ↓reduceIte]
    have h := hw.2 (i - s) (j - s) m (by omega)
    rw [show j - s + m = j + m - s by omega, show i - s + m = i + m - s by omega] at h
    exact h
  · simp only [hi, ↓reduceIte, zero_mul]
    exact mul_nonneg (by split_ifs; exact hw.1 _; exact le_rfl)
      (by split_ifs; exact hw.1 _; exact le_rfl)

/-- Scaling by a nonnegative constant preserves `IsPF2Seq`. -/
lemma isPF2Seq_const_mul {w : ℕ → ℝ} (hw : IsPF2Seq w) {c : ℝ} (hc : 0 ≤ c) :
    IsPF2Seq (fun k => c * w k) := by
  refine ⟨fun k => mul_nonneg hc (hw.1 k), fun i j m hij => ?_⟩
  calc (c * w i) * (c * w (j + m)) = (c * c) * (w i * w (j + m)) := by ring
    _ ≤ (c * c) * (w (i + m) * w j) := mul_le_mul_of_nonneg_left (hw.2 i j m hij) (mul_nonneg hc hc)
    _ = (c * w (i + m)) * (c * w j) := by ring

/-- Pointwise limit of `IsPF2Seq` sequences is `IsPF2Seq`. -/
lemma isPF2Seq_of_tendsto {w_seq : ℕ → ℕ → ℝ} {w : ℕ → ℝ}
    (hpf2 : ∀ n, IsPF2Seq (w_seq n))
    (htend : ∀ k, Filter.Tendsto (fun n => w_seq n k) Filter.atTop (nhds (w k))) :
    IsPF2Seq w := by
  refine ⟨fun k => ge_of_tendsto (htend k) (Filter.Eventually.of_forall fun n => (hpf2 n).1 k),
    fun i j m hij => ?_⟩
  exact le_of_tendsto_of_tendsto ((htend i).mul (htend (j + m))) ((htend (i + m)).mul (htend j))
    (Filter.Eventually.of_forall fun n => (hpf2 n).2 i j m hij)

/-- **Pinned Global All-Pairs Block-Count `RR₂` under ANY `PF₂` Weight on `R`**:
For any homogeneous Strongly Rayleigh measure `μ` of rank `d` on `Fin N`, any five pairwise
disjoint sets `U, V, R, M_in, M_out`, and any `IsPF2Seq wr`, conditioning on `M_in ⊆ T` and
`Disjoint T M_out` and weighting by `wr (|T ∩ R|)` yields an `RR₂` joint table for
`(|T ∩ U|, |T ∩ V|)`. -/
theorem stronglyRayleigh_pf2_pinned_block_rr2 {N d : ℕ} (μ : Finset (Fin N) → ℝ)
    (hSR : IsHomogeneousSR d μ)
    (U V R M_in M_out : Finset (Fin N))
    (hUV : Disjoint U V) (hUR : Disjoint U R) (hUin : Disjoint U M_in) (hUout : Disjoint U M_out)
    (hVR : Disjoint V R) (hVin : Disjoint V M_in) (hVout : Disjoint V M_out)
    (hRin : Disjoint R M_in) (hRout : Disjoint R M_out) (hinout : Disjoint M_in M_out)
    {wr : ℕ → ℝ} (hwr : IsPF2Seq wr)
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) :
    let M (i j : ℕ) : ℝ := ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      if M_in ⊆ T ∧ Disjoint T M_out ∧ (T ∩ U).card = i ∧ (T ∩ V).card = j
      then μ T * wr (T ∩ R).card else 0
    M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁ := by
  intro M
  by_cases hMin_le : M_in.card ≤ d
  · let blk : Fin N → Fin 6 := fun x =>
      if x ∈ U then 0 else if x ∈ V then 1 else if x ∈ R then 2
      else if x ∈ M_in then 3 else if x ∈ M_out then 4 else 5
    let T_blk : SymTensor d 6 := {
      coeff := fun a =>
        ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
          ∑ σ : Fin d ↪ Fin N,
            if Finset.univ.image σ = T ∧ (fun r => blk (σ r)) = a then μ T else 0
      symm := by
        intro a σp
        refine Finset.sum_congr rfl fun T _ => ?_
        let eqv : (Fin d ↪ Fin N) ≃ (Fin d ↪ Fin N) := {
          toFun := fun τ => σp.symm.toEmbedding.trans τ
          invFun := fun τ => σp.toEmbedding.trans τ
          left_inv := fun τ => Function.Embedding.ext fun r => by simp
          right_inv := fun τ => Function.Embedding.ext fun r => by simp
        }
        refine Fintype.sum_equiv eqv _ _ fun τ => ?_
        have himg : Finset.univ.image (eqv τ) = Finset.univ.image τ := by
          ext x; simp only [eqv, Equiv.coe_fn_mk, Finset.mem_image, Finset.mem_univ, true_and,
            Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
          exact ⟨fun ⟨r, hr⟩ => ⟨σp.symm r, hr⟩, fun ⟨r, hr⟩ => ⟨σp r, by simpa using hr⟩⟩
        have hfun : (fun r => blk ((eqv τ) r)) = a ↔ (fun r => blk (τ r)) = a ∘ σp := by
          simp only [eqv, Equiv.coe_fn_mk, Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
          constructor
          · intro h; funext r; have := congrFun h (σp r); simpa using this
          · intro h; funext r; have := congrFun h (σp.symm r); simpa using this
        simp only [himg, hfun]
    }
    have heval_blk (z : Fin 6 → ℂ) :
        evalC T_blk z = (Nat.factorial d : ℂ) * srPoly d μ (fun x => z (blk x)) := by
      unfold evalC T_blk srPoly
      simp only [Complex.ofReal_sum]; simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hT_card : T.card = d := (Finset.mem_powersetCard.mp hT).2
      rw [Finset.sum_comm]
      have hinner :
          (∑ σ : Fin d ↪ Fin N, ∑ a : Fin d → Fin 6,
            ((if Finset.univ.image σ = T ∧ (fun r => blk (σ r)) = a then μ T else 0 : ℝ) : ℂ) *
              ∏ r : Fin d, z (a r)) =
          ∑ σ : Fin d ↪ Fin N,
            if Finset.univ.image σ = T then (μ T : ℂ) * ∏ x ∈ T, z (blk x) else 0 := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_eq_single (fun r => blk (σ r))]
        · by_cases himg : Finset.univ.image σ = T
          · simp only [himg, and_self, ↓reduceIte]; congr 1
            rw [← himg, Finset.prod_image (fun r₁ _ r₂ _ h => σ.injective h)]
          · simp [himg]
        · intro a _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hinner, ← Finset.sum_filter, Finset.sum_const, card_emb_image_eq_factorial hT_card, nsmul_eq_mul]
    have hT_blk_RS : RealStable T_blk := fun z hz => by
      rw [heval_blk z]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
        (hSR.2 (fun x => z (blk x)) (fun x => hz (blk x)))
    have hT_blk_nn : ∀ a, 0 ≤ T_blk.coeff a := fun a => by
      dsimp only [T_blk]
      exact Finset.sum_nonneg fun T hT => Finset.sum_nonneg fun σ _ => by
        split_ifs; exact hSR.1 T hT; exact le_rfl
    obtain ⟨α3, β3, hα3, hβ3, hfm3⟩ := factorMult_exact_pin (d := d) (c := M_in.card) hMin_le
    obtain ⟨α4, β4, hα4, hβ4, hfm4⟩ := factorMult_exact_pin (d := d) (c := 0) (Nat.zero_le d)
    let αk : Fin 6 → Fin d → ℝ := fun k =>
      if k = 3 then α3 else if k = 4 then α4 else (fun _ => 1)
    let βk : Fin 6 → Fin d → ℝ := fun k =>
      if k = 3 then β3 else if k = 4 then β4 else (fun _ => 1)
    have hαk : ∀ k i, 0 ≤ αk k i := fun k i => by
      dsimp only [αk]; split_ifs; exact hα3 i; exact hα4 i; exact zero_le_one
    have hβk : ∀ k i, 0 ≤ βk k i := fun k i => by
      dsimp only [βk]; split_ifs; exact hβ3 i; exact hβ4 i; exact zero_le_one
    have hfm5 (m : ℕ) (hm : m ≤ d) : factorMult d (αk 5) (βk 5) m = 1 := by
      have hfp : ∀ j : ℕ, factorPoly j (fun _ => (1 : ℝ)) (fun _ => 1) = (1 + Polynomial.X) ^ j := by
        intro j; induction j with
        | zero => simp [factorPoly]
        | succ j ih => rw [factorPoly_succ, ih, pow_succ, mul_comm]; simp
      have h53 : (5 : Fin 6) ≠ 3 := by decide
      have h54 : (5 : Fin 6) ≠ 4 := by decide
      simp only [αk, βk, h53, h54, ↓reduceIte, factorMult, hfp d]
      rw [add_comm, Polynomial.coeff_X_add_one_pow]
      exact div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne')
    have hfm3' (m : ℕ) (hm : m ≤ d) :
        factorMult d (αk 3) (βk 3) m = if m = M_in.card then 1 / (Nat.choose d M_in.card : ℝ) else 0 := by
      simp only [αk, βk, ↓reduceIte, hfm3 m hm]
    have hfm4' (m : ℕ) (hm : m ≤ d) :
        factorMult d (αk 4) (βk 4) m = if m = 0 then 1 else 0 := by
      have h43 : (4 : Fin 6) ≠ 3 := by decide
      simp only [αk, βk, h43, ↓reduceIte, hfm4 m hm, Nat.choose_zero_right, Nat.cast_one, div_one]
    have hrr2_blk := stronglyRayleigh_pf2_global_rr2 T_blk hT_blk_RS hT_blk_nn
      (0 : Fin 6) 1 2 (by decide) (by decide) (by decide) αk βk hαk hβk hwr hi hj
    dsimp only at hrr2_blk
    let w6 : Fin 6 → ℕ → ℝ := fun k m =>
      if k = 0 ∨ k = 1 then 1 else if k = 2 then wr m else factorMult d (αk k) (βk k) m
    let scale : ℝ := (Nat.factorial d : ℝ) / (Nat.choose d M_in.card : ℝ)
    have hscale_pos : 0 < scale := div_pos (by exact_mod_cast Nat.factorial_pos d)
      (by exact_mod_cast Nat.choose_pos hMin_le)
    have hM_eq (i j : ℕ) :
        (∑ c ∈ validCounts d 6, if c 0 = i ∧ c 1 = j then tensorCountLaw T_blk c * ∏ k : Fin 6, w6 k (c k) else 0) =
        scale * M i j := by
      have hstep1 :
          (∑ c ∈ validCounts d 6, if c 0 = i ∧ c 1 = j then tensorCountLaw T_blk c * ∏ k : Fin 6, w6 k (c k) else 0) =
          ∑ a : Fin d → Fin 6,
            if occupancy a 0 = i ∧ occupancy a 1 = j then T_blk.coeff a * ∏ k : Fin 6, w6 k (occupancy a k) else 0 := by
        unfold tensorCountLaw
        have hpush : ∀ c : Counts 6,
            (if c 0 = i ∧ c 1 = j then
              (∑ a : Fin d → Fin 6, if occupancy a = c then T_blk.coeff a else 0) * ∏ k : Fin 6, w6 k (c k)
            else 0) =
            ∑ a : Fin d → Fin 6,
              if occupancy a = c ∧ c 0 = i ∧ c 1 = j then T_blk.coeff a * ∏ k : Fin 6, w6 k (c k) else 0 := by
          intro c
          by_cases hij : c 0 = i ∧ c 1 = j
          · simp only [hij, and_true, ↓reduceIte, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
          · simp [hij]
        simp_rw [hpush]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single (occupancy a)]
        · simp
        · intro c _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (occupancy_mem_validCounts a) h
      rw [hstep1]; simp only [T_blk]
      have hpush2 : ∀ a : Fin d → Fin 6,
          (if occupancy a 0 = i ∧ occupancy a 1 = j then
            (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
              ∑ σ : Fin d ↪ Fin N,
                if Finset.univ.image σ = T ∧ (fun r => blk (σ r)) = a then μ T else 0) *
              ∏ k : Fin 6, w6 k (occupancy a k)
          else 0) =
          ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
            ∑ σ : Fin d ↪ Fin N,
              if Finset.univ.image σ = T ∧ (fun r => blk (σ r)) = a ∧
                 occupancy a 0 = i ∧ occupancy a 1 = j
              then μ T * ∏ k : Fin 6, w6 k (occupancy a k) else 0 := by
        intro a
        by_cases hij : occupancy a 0 = i ∧ occupancy a 1 = j
        · simp only [hij, and_true, ↓reduceIte, Finset.sum_mul]
          refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp
        · simp [hij]
      simp_rw [hpush2]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hT_card : T.card = d := (Finset.mem_powersetCard.mp hT).2
      rw [Finset.sum_comm]
      have hinner :
          (∑ σ : Fin d ↪ Fin N, ∑ a : Fin d → Fin 6,
            if Finset.univ.image σ = T ∧ (fun r => blk (σ r)) = a ∧
               occupancy a 0 = i ∧ occupancy a 1 = j
            then μ T * ∏ k : Fin 6, w6 k (occupancy a k) else 0) =
          ∑ σ : Fin d ↪ Fin N,
            if Finset.univ.image σ = T ∧ M_in ⊆ T ∧ Disjoint T M_out ∧
               (T ∩ U).card = i ∧ (T ∩ V).card = j
            then μ T * wr (T ∩ R).card * (1 / (Nat.choose d M_in.card : ℝ)) else 0 := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_eq_single (fun r => blk (σ r))]
        · by_cases himg : Finset.univ.image σ = T
          · have hocc_k (k : Fin 6) :
                occupancy (fun r => blk (σ r)) k = (T.filter (fun x => blk x = k)).card := by
              unfold occupancy; rw [← himg]
              refine Finset.card_bij (fun r _ => σ r)
                (fun r hr => Finset.mem_filter.mpr
                  ⟨Finset.mem_image_of_mem σ (Finset.mem_univ r), (Finset.mem_filter.mp hr).2⟩)
                (fun r₁ _ r₂ _ h => σ.injective h)
                (fun x hx => by
                  obtain ⟨hx_img, hx_blk⟩ := Finset.mem_filter.mp hx
                  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx_img
                  exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hx_blk⟩, rfl⟩)
            have hfilt0 : T.filter (fun x => blk x = 0) = T ∩ U := by
              ext x; simp only [Finset.mem_filter, Finset.mem_inter, blk]; constructor
              · rintro ⟨hx, h⟩; refine ⟨hx, ?_⟩; by_contra hxU; simp [hxU] at h; split_ifs at h <;> simp at h
              · rintro ⟨hx, hxU⟩; exact ⟨hx, by simp [hxU]⟩
            have hfilt1 : T.filter (fun x => blk x = 1) = T ∩ V := by
              ext x; simp only [Finset.mem_filter, Finset.mem_inter, blk]; constructor
              · rintro ⟨hx, h⟩; refine ⟨hx, ?_⟩
                by_contra hxV; simp only [hxV, ↓reduceIte] at h
                split_ifs at h <;> exact absurd h (by decide)
              · rintro ⟨hx, hxV⟩
                have hxU : x ∉ U := Finset.disjoint_right.mp hUV hxV
                exact ⟨hx, by simp [hxU, hxV]⟩
            have hfilt2 : T.filter (fun x => blk x = 2) = T ∩ R := by
              ext x; simp only [Finset.mem_filter, Finset.mem_inter, blk]; constructor
              · rintro ⟨hx, h⟩; refine ⟨hx, ?_⟩
                by_contra hxR; simp only [hxR, ↓reduceIte] at h
                split_ifs at h <;> exact absurd h (by decide)
              · rintro ⟨hx, hxR⟩
                have hxU : x ∉ U := Finset.disjoint_right.mp hUR hxR
                have hxV : x ∉ V := Finset.disjoint_right.mp hVR hxR
                exact ⟨hx, by simp [hxU, hxV, hxR]⟩
            have hfilt3 : T.filter (fun x => blk x = 3) = T ∩ M_in := by
              ext x; simp only [Finset.mem_filter, Finset.mem_inter, blk]; constructor
              · rintro ⟨hx, h⟩; refine ⟨hx, ?_⟩
                by_contra hxI; simp only [hxI, ↓reduceIte] at h
                split_ifs at h <;> exact absurd h (by decide)
              · rintro ⟨hx, hxI⟩
                have hxU : x ∉ U := Finset.disjoint_right.mp hUin hxI
                have hxV : x ∉ V := Finset.disjoint_right.mp hVin hxI
                have hxR : x ∉ R := Finset.disjoint_right.mp hRin hxI
                exact ⟨hx, by simp [hxU, hxV, hxR, hxI]⟩
            have hfilt4 : T.filter (fun x => blk x = 4) = T ∩ M_out := by
              ext x; simp only [Finset.mem_filter, Finset.mem_inter, blk]; constructor
              · rintro ⟨hx, h⟩; refine ⟨hx, ?_⟩
                by_contra hxO; simp only [hxO, ↓reduceIte] at h
                split_ifs at h <;> exact absurd h (by decide)
              · rintro ⟨hx, hxO⟩
                have hxU : x ∉ U := Finset.disjoint_right.mp hUout hxO
                have hxV : x ∉ V := Finset.disjoint_right.mp hVout hxO
                have hxR : x ∉ R := Finset.disjoint_right.mp hRout hxO
                have hxI : x ∉ M_in := Finset.disjoint_right.mp hinout hxO
                exact ⟨hx, by simp [hxU, hxV, hxR, hxI, hxO]⟩
            have hocc_le (k : Fin 6) : occupancy (fun r => blk (σ r)) k ≤ d := by
              rw [hocc_k k, ← hT_card]; exact Finset.card_filter_le _ _
            have hprod : (∏ k : Fin 6, w6 k (occupancy (fun r => blk (σ r)) k)) =
                if M_in ⊆ T ∧ Disjoint T M_out
                then wr (T ∩ R).card * (1 / (Nat.choose d M_in.card : ℝ)) else 0 := by
              rw [Fin.prod_univ_six]
              simp only [w6, ↓reduceIte, one_mul]
              have h01 : ∀ k : Fin 6, k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 → ¬(k = 0 ∨ k = 1) := by decide
              have h2_ne : ∀ k : Fin 6, k = 3 ∨ k = 4 ∨ k = 5 → k ≠ 2 := by decide
              simp only [h01 2 (by decide), h01 3 (by decide), h01 4 (by decide), h01 5 (by decide),
                h2_ne 3 (by decide), h2_ne 4 (by decide), h2_ne 5 (by decide), ↓reduceIte]
              rw [hfm3' _ (hocc_le 3), hfm4' _ (hocc_le 4), hfm5 _ (hocc_le 5), mul_one,
                  hocc_k 2, hfilt2, hocc_k 3, hfilt3, hocc_k 4, hfilt4]
              have h3_iff : (T ∩ M_in).card = M_in.card ↔ M_in ⊆ T := by
                constructor
                · intro h
                  have heq : T ∩ M_in = M_in := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
                  intro x hx; rw [← heq] at hx; exact (Finset.mem_inter.mp hx).1
                · intro h; rw [Finset.inter_eq_right.mpr h]
              have h4_iff : (T ∩ M_out).card = 0 ↔ Disjoint T M_out := by
                rw [Finset.card_eq_zero, Finset.disjoint_iff_inter_eq_empty]
              simp only [h3_iff, h4_iff]
              by_cases hcond : M_in ⊆ T ∧ Disjoint T M_out
              · simp [hcond.1, hcond.2]
              · rw [not_and_or] at hcond
                rcases hcond with h | h <;> simp [h]
            rw [hocc_k 0, hfilt0, hocc_k 1, hfilt1, hprod]
            by_cases hcond : M_in ⊆ T ∧ Disjoint T M_out ∧ (T ∩ U).card = i ∧ (T ∩ V).card = j
            · simp [himg, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, mul_assoc]
            · simp only [himg, true_and]
              by_cases hij' : (T ∩ U).card = i ∧ (T ∩ V).card = j
              · have hnot : ¬(M_in ⊆ T ∧ Disjoint T M_out) := fun h => hcond ⟨h.1, h.2, hij'.1, hij'.2⟩
                simp [hij'.1, hij'.2, hnot]
              · simp [hij', hcond]
          · simp [himg]
        · intro a _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hinner]
      by_cases hcond : M_in ⊆ T ∧ Disjoint T M_out ∧ (T ∩ U).card = i ∧ (T ∩ V).card = j
      · simp only [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, and_self, and_true, ↓reduceIte]
        rw [← Finset.sum_filter, Finset.sum_const, card_emb_image_eq_factorial hT_card, nsmul_eq_mul]
        dsimp only [scale]; ring
      · have hzero : (∑ σ : Fin d ↪ Fin N,
            if Finset.univ.image σ = T ∧ M_in ⊆ T ∧ Disjoint T M_out ∧
               (T ∩ U).card = i ∧ (T ∩ V).card = j
            then μ T * wr (T ∩ R).card * (1 / (Nat.choose d M_in.card : ℝ)) else 0) = 0 :=
          Finset.sum_eq_zero fun σ _ => by
            have : ¬(Finset.univ.image σ = T ∧ M_in ⊆ T ∧ Disjoint T M_out ∧
                (T ∩ U).card = i ∧ (T ∩ V).card = j) := fun h => hcond h.2
            simp [this]
        rw [hzero, if_neg hcond, mul_zero]
    rw [hM_eq i₁ j₁, hM_eq i₂ j₂, hM_eq i₁ j₂, hM_eq i₂ j₁] at hrr2_blk
    have hsq_pos : 0 < scale * scale := mul_pos hscale_pos hscale_pos
    have hdiff : 0 ≤ (scale * scale) * (M i₁ j₂ * M i₂ j₁ - M i₁ j₁ * M i₂ j₂) := by linarith
    have := nonneg_of_mul_nonneg_right hdiff hsq_pos
    linarith
  · -- `M_in.card > d`: no `T` of size `d` can contain `M_in`, so `M i j = 0`!
    have hM0 (i j : ℕ) : M i j = 0 := Finset.sum_eq_zero fun T hT => by
      have hcard : T.card = d := (Finset.mem_powersetCard.mp hT).2
      have hnot : ¬(M_in ⊆ T) := fun hsub => hMin_le (hcard ▸ Finset.card_le_card hsub)
      simp [hnot]
    rw [hM0 i₁ j₁, hM0 i₂ j₂, hM0 i₁ j₂, hM0 i₂ j₁]

/-- **Pinned Ultra-Log-Concavity (ULC) of the Subset-Size Distribution on `M`** for ANY
Homogeneous Strongly Rayleigh Measure `μ`, proved cleanly via the 1-parameter scaling limit
`L → ∞` + `newton_ulc_of_real_rooted` (zero Hurwitz / zero complex analysis!). -/
theorem stronglyRayleigh_pinned_ulc {N d : ℕ} (μ : Finset (Fin N) → ℝ)
    (hSR : IsHomogeneousSR d μ)
    (M M_in M_out : Finset (Fin N))
    (hMin : M_in ⊆ M) (hMout : M_out ⊆ M) (hdisj : Disjoint M_in M_out) :
    let p_pin (s : ℕ) : ℝ := ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      if M_in ⊆ T ∧ Disjoint T M_out ∧ (T ∩ M).card = s then μ T else 0
    IsPF2Seq (fun s => if s ≤ M.card then p_pin s / (Nat.choose M.card s : ℝ) else 0) := by
  intro p_pin
  let L : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hL_pos : ∀ n : ℕ, 0 < L n := fun n => by dsimp only [L]; positivity
  let aL (n : ℕ) (s : ℕ) : ℝ := ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
    if (T ∩ M).card = s then μ T * (L n) ^ (T ∩ M_in).card * (L n)⁻¹ ^ (T ∩ M_out).card else 0
  let pL (n : ℕ) : Polynomial ℝ := ∑ s ∈ Finset.range (M.card + 1),
    Polynomial.C (aL n s) * Polynomial.X ^ s
  have hpL_coeff : ∀ n s, (pL n).coeff s = if s ≤ M.card then aL n s else 0 := fun n s => by
    dsimp only [pL]
    change (Polynomial.lcoeff ℝ s) (∑ k ∈ Finset.range (M.card + 1), Polynomial.C (aL n k) * Polynomial.X ^ k) = _
    rw [map_sum]
    by_cases hs : s ≤ M.card
    · rw [Finset.sum_eq_single s]
      · simp [hs]
      · intro k _ hne; simp [Polynomial.coeff_X_pow, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · simp only [hs, ↓reduceIte]
      exact Finset.sum_eq_zero fun k hk => by
        have hk' : k ≤ M.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp [Polynomial.coeff_X_pow, show s ≠ k by omega]
  have hpL_deg : ∀ n, (pL n).natDegree ≤ M.card := fun n => by
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun k hk => ?_)
    have hk' : k ≤ M.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [Polynomial.natDegree_X_pow]; exact hk')
  have hpL_nn : ∀ n s, 0 ≤ (pL n).coeff s := fun n s => by
    rw [hpL_coeff]; split_ifs
    · exact Finset.sum_nonneg fun T hT => by
        split_ifs
        · exact mul_nonneg (mul_nonneg (hSR.1 T hT) (pow_nonneg (le_of_lt (hL_pos n)) _))
            (pow_nonneg (inv_nonneg.mpr (le_of_lt (hL_pos n))) _)
        · exact le_rfl
    · exact le_rfl
  have hpL_real : ∀ n, ∀ z : ℂ, 0 < z.im → Polynomial.aeval z (pL n) ≠ 0 := by
    intro n z hz
    -- Connect `aeval z (pL n)` to `srPoly d μ`!
    let zv : Fin N → ℂ := fun e =>
      if e ∈ M_in then ((L n : ℝ) : ℂ) * z
      else if e ∈ M_out then (((L n)⁻¹ : ℝ) : ℂ) * z
      else if e ∈ M then z else 1
    have haeval : Polynomial.aeval z (pL n) = srPoly d μ zv := by
      dsimp only [pL, srPoly]
      rw [map_sum]
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap, aL]
      simp only [Complex.ofReal_sum]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hcard_le : (T ∩ M).card ≤ M.card := Finset.card_le_card Finset.inter_subset_right
      rw [Finset.sum_eq_single (T ∩ M).card]
      · simp only [↓reduceIte, Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]
        congr 1
        -- Factor `∏ e ∈ T, zv e` into `M_in`, `M_out`, `M \ (M_in ∪ M_out)`, and `univ \ M`!
        have hprod : (∏ e ∈ T, zv e) =
            ((L n : ℝ) : ℂ) ^ (T ∩ M_in).card * (((L n)⁻¹ : ℝ) : ℂ) ^ (T ∩ M_out).card *
              z ^ (T ∩ M).card := by
          have hmul_split : ∀ e ∈ T, zv e =
              (if e ∈ M_in then ((L n : ℝ) : ℂ) else 1) *
              (if e ∈ M_out then (((L n)⁻¹ : ℝ) : ℂ) else 1) *
              (if e ∈ M then z else 1) := by
            intro e _
            dsimp only [zv]
            by_cases h1 : e ∈ M_in
            · have h2 : e ∉ M_out := Finset.disjoint_left.mp hdisj h1
              have h3 : e ∈ M := hMin h1
              simp [h1, h2, h3]
            · by_cases h2 : e ∈ M_out
              · have h3 : e ∈ M := hMout h2
                simp [h1, h2, h3]
              · by_cases h3 : e ∈ M <;> simp [h1, h2, h3]
          rw [Finset.prod_congr rfl hmul_split, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          simp only [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
          have h1 : T.filter (· ∈ M_in) = T ∩ M_in := by ext x; simp
          have h2 : T.filter (· ∈ M_out) = T ∩ M_out := by ext x; simp
          have h3 : T.filter (· ∈ M) = T ∩ M := by ext x; simp
          rw [h1, h2, h3]
        rw [mul_assoc] at hprod; exact hprod.symm
      · intro k _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [haeval]
    -- Choose `η = 1 + i δ` with `δ = z.im / (|z.re| + 1) > 0` so ALL coordinates of `η * zv` have `im > 0`!
    let δ : ℝ := z.im / (|z.re| + 1)
    have hδ_pos : 0 < δ := div_pos hz (by positivity)
    let η : ℂ := 1 + (δ : ℂ) * Complex.I
    have hη_im : 0 < η.im := by simp [η, hδ_pos]
    have hη_ne : η ≠ 0 := fun h => by have := congr_arg Complex.im h; simp [η] at this; linarith
    have hηz_im : 0 < (η * z).im := by
      simp only [η, Complex.mul_im, Complex.add_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero,
        add_zero, Complex.add_im, Complex.one_im, mul_one, zero_add, one_mul]
      have h1 : -(δ * |z.re|) ≤ δ * z.re := by
        have := neg_abs_le z.re
        nlinarith
      have h2 : δ * |z.re| < z.im := by
        dsimp only [δ]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg z.re]
      linarith
    have hhom : srPoly d μ (fun e => η * zv e) = η ^ d * srPoly d μ zv := by
      unfold srPoly
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hcard : T.card = d := (Finset.mem_powersetCard.mp hT).2
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]; ring
    have hne_hom : srPoly d μ (fun e => η * zv e) ≠ 0 := by
      refine hSR.2 (fun e => η * zv e) fun e => ?_
      dsimp only [zv]
      split_ifs
      · rw [show η * (((L n : ℝ) : ℂ) * z) = ((L n : ℝ) : ℂ) * (η * z) by ring,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos (hL_pos n) hηz_im
      · rw [show η * ((((L n)⁻¹ : ℝ) : ℂ) * z) = (((L n)⁻¹ : ℝ) : ℂ) * (η * z) by ring,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos (inv_pos.mpr (hL_pos n)) hηz_im
      · exact hηz_im
      · rw [mul_one]; exact hη_im
    intro h0
    rw [h0, mul_zero] at hhom
    exact hne_hom hhom
  -- Apply `newton_ulc_of_real_rooted` to each `pL n` and scale by `(L n)⁻¹ ^ M_in.card`!
  let w_seq (n : ℕ) (s : ℕ) : ℝ :=
    (L n)⁻¹ ^ M_in.card * (if s ≤ M.card then (pL n).coeff s / (Nat.choose M.card s : ℝ) else 0)
  have hpf2_seq : ∀ n, IsPF2Seq (w_seq n) := fun n =>
    isPF2Seq_const_mul (newton_ulc_of_real_rooted M.card (hpL_deg n) (hpL_nn n) (hpL_real n))
      (pow_nonneg (inv_nonneg.mpr (le_of_lt (hL_pos n))) _)
  apply isPF2Seq_of_tendsto hpf2_seq
  intro s
  by_cases hs : s ≤ M.card
  · simp only [w_seq, hs, ↓reduceIte, hpL_coeff]
    have hrew : ∀ n : ℕ, (L n)⁻¹ ^ M_in.card * (aL n s / (Nat.choose M.card s : ℝ)) =
        (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
          if (T ∩ M).card = s then
            μ T * (L n)⁻¹ ^ ((M_in.card - (T ∩ M_in).card) + (T ∩ M_out).card)
          else 0) / (Nat.choose M.card s : ℝ) := by
      intro n
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun T _ => ?_
      split_ifs
      · have hle : (T ∩ M_in).card ≤ M_in.card := Finset.card_le_card Finset.inter_subset_right
        have hLn_ne : L n ≠ 0 := ne_of_gt (hL_pos n)
        have hpow : (L n)⁻¹ ^ M_in.card * (L n) ^ (T ∩ M_in).card =
            (L n)⁻¹ ^ (M_in.card - (T ∩ M_in).card) := by
          have h1 : M_in.card = (M_in.card - (T ∩ M_in).card) + (T ∩ M_in).card := by omega
          conv_lhs => rw [h1, pow_add]
          rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hLn_ne, one_pow, mul_one]
        rw [pow_add]
        calc (L n)⁻¹ ^ M_in.card * (μ T * L n ^ (T ∩ M_in).card * (L n)⁻¹ ^ (T ∩ M_out).card)
            = μ T * ((L n)⁻¹ ^ M_in.card * L n ^ (T ∩ M_in).card) * (L n)⁻¹ ^ (T ∩ M_out).card := by ring
          _ = μ T * ((L n)⁻¹ ^ (M_in.card - (T ∩ M_in).card) * (L n)⁻¹ ^ (T ∩ M_out).card) := by rw [hpow]; ring
      · rw [mul_zero]
    simp_rw [hrew]
    refine Filter.Tendsto.div_const ?_ _
    have htend_sum : ∀ (S : Finset (Finset (Fin N))) (f : Finset (Fin N) → ℕ → ℝ) (g : Finset (Fin N) → ℝ),
        (∀ T ∈ S, Filter.Tendsto (f T) Filter.atTop (nhds (g T))) →
        Filter.Tendsto (fun n => ∑ T ∈ S, f T n) Filter.atTop (nhds (∑ T ∈ S, g T)) := by
      intro S f g
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert a S ha ih =>
        intro h
        simp only [Finset.sum_insert ha]
        exact (h a (Finset.mem_insert_self a S)).add (ih fun T hT => h T (Finset.mem_insert_of_mem hT))
    refine htend_sum _ _ _ fun T _ => ?_
    by_cases hcard : (T ∩ M).card = s
    · simp only [hcard, and_true, ↓reduceIte]
      by_cases hcond : M_in ⊆ T ∧ Disjoint T M_out
      · have h1 : (T ∩ M_in).card = M_in.card := by rw [Finset.inter_eq_right.mpr hcond.1]
        have h2 : (T ∩ M_out).card = 0 := by rw [Finset.disjoint_iff_inter_eq_empty.mp hcond.2]; rfl
        simp only [hcond.1, hcond.2, and_self, ↓reduceIte, h1, h2, Nat.sub_self, add_zero, pow_zero, mul_one]
        exact tendsto_const_nhds
      · simp only [hcond, ↓reduceIte]
        have hexp_pos : 0 < (M_in.card - (T ∩ M_in).card) + (T ∩ M_out).card := by
          rw [not_and_or] at hcond
          rcases hcond with h1 | h2
          · have hlt : (T ∩ M_in).card < M_in.card := by
              refine Finset.card_lt_card ⟨Finset.inter_subset_right, fun hsub => h1 ?_⟩
              exact Finset.Subset.trans hsub Finset.inter_subset_left
            omega
          · have hne : (T ∩ M_out).Nonempty := Finset.nonempty_iff_ne_empty.mpr
              (fun he => h2 (Finset.disjoint_iff_inter_eq_empty.mpr he))
            have hpos := Finset.card_pos.mpr hne
            omega
        have hL_tend : Filter.Tendsto (fun n : ℕ => (L n)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hpow_tend : Filter.Tendsto
            (fun n : ℕ => (L n)⁻¹ ^ ((M_in.card - (T ∩ M_in).card) + (T ∩ M_out).card))
            Filter.atTop (nhds (0 : ℝ)) := by
          simpa [zero_pow (ne_of_gt hexp_pos)] using hL_tend.pow ((M_in.card - (T ∩ M_in).card) + (T ∩ M_out).card)
        simpa [mul_zero] using hpow_tend.const_mul (μ T)
    · simp only [hcard, and_false, ↓reduceIte]; exact tendsto_const_nhds
  · simp only [w_seq, hs, ↓reduceIte, mul_zero]; exact tendsto_const_nhds

/-! ### Part 4: BBL Symmetric Homogenization Catapult & Full Negative Association on `[N] \ R` -/

private lemma below_bit_iff_rr2 {Ω ι : Type*} [Fintype Ω] (X : Ω → ι → Bool) (w : Ω → ℝ)
    (i j : ι) :
    below (pin X w i true) (pin X w i false) (bit X j) ↔
    total (pin X (pin X w i true) j true) * total (pin X (pin X w i false) j false) ≤
    total (pin X (pin X w i true) j false) * total (pin X (pin X w i false) j true) := by
  unfold below
  rw [bit_total, bit_total, split_total X (pin X w i false) j, split_total X (pin X w i true) j]
  constructor <;> intro h <;> linarith

private lemma below_bit_iff_total_mul {Ω ι : Type*} [Fintype Ω] (X : Ω → ι → Bool) (w : Ω → ℝ)
    (i j : ι) :
    below (pin X w i true) (pin X w i false) (bit X j) ↔
    total w * total (pin X (pin X w i true) j true) ≤
    total (pin X w i true) * total (pin X w j true) := by
  unfold below
  rw [bit_total, bit_total, split_total X w i]
  have hj : total (pin X w j true) =
      total (pin X (pin X w i false) j true) + total (pin X (pin X w i true) j true) := by
    rw [split_total X (pin X w j true) i]
    have hcomm (b : Bool) : pin X (pin X w j true) i b = pin X (pin X w i b) j true := by
      funext x; simp only [pin]; split_ifs <;> rfl
    rw [hcomm false, hcomm true]
  rw [hj]
  constructor <;> intro h <;> linarith

private lemma card_filter_subset_disjoint_card {m : ℕ} (A_in A_out : Finset (Fin m))
    (hdisj : Disjoint A_in A_out) (k : ℕ) :
    ((Finset.univ : Finset (Finset (Fin m))).filter
      (fun W => A_in ⊆ W ∧ Disjoint W A_out ∧ W.card = k)).card =
    if A_in.card ≤ k then Nat.choose (Finset.univ \ (A_in ∪ A_out)).card (k - A_in.card) else 0 := by
  by_cases hpk : A_in.card ≤ k
  · simp only [hpk, ↓reduceIte]
    rw [← Finset.card_powersetCard]
    refine Finset.card_bij (fun W _ => W \ A_in) ?_ ?_ ?_
    · intro W hW
      obtain ⟨_, hsub, hdisjW, hcard⟩ := Finset.mem_filter.mp hW
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨hxW, hxnot⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
        intro hxU
        rcases Finset.mem_union.mp hxU with h1 | h2
        · exact hxnot h1
        · exact Finset.disjoint_left.mp hdisjW hxW h2
      · rw [Finset.card_sdiff_of_subset hsub, hcard]
    · intro W₁ hW₁ W₂ hW₂ heq
      have h1 := (Finset.mem_filter.mp hW₁).2.1
      have h2 := (Finset.mem_filter.mp hW₂).2.1
      rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
    · intro W' hW'
      obtain ⟨hsub', hcard'⟩ := Finset.mem_powersetCard.mp hW'
      have hdisj_in : Disjoint A_in W' := Finset.disjoint_right.mpr fun x hx => by
        have := (Finset.mem_sdiff.mp (hsub' hx)).2
        exact fun h => this (Finset.mem_union_left _ h)
      have hdisj_out : Disjoint W' A_out := Finset.disjoint_left.mpr fun x hx => by
        have := (Finset.mem_sdiff.mp (hsub' hx)).2
        exact fun h => this (Finset.mem_union_right _ h)
      refine ⟨A_in ∪ W', Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left,
        Finset.disjoint_union_left.mpr ⟨hdisj, hdisj_out⟩, ?_⟩, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj_in, hcard']; omega
      · ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h2, hn⟩; exact absurd h1 hn; exact h2
        · intro hx; exact ⟨Or.inr hx, fun h => Finset.disjoint_left.mp hdisj_in h hx⟩
  · simp only [hpk, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro W _ ⟨hsub, _, hcard⟩
    exact hpk (hcard ▸ Finset.card_le_card hsub)

private lemma choose_ratio_mono (r : ℕ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    (Nat.choose r (t₁ - 1) : ℝ) * (Nat.choose r t₂ : ℝ) * (if 1 ≤ t₁ then 1 else 0) ≤
    (Nat.choose r (t₂ - 1) : ℝ) * (Nat.choose r t₁ : ℝ) * (if 1 ≤ t₂ then 1 else 0) := by
  by_cases h1 : 1 ≤ t₁
  · have h2 : 1 ≤ t₂ := by omega
    simp only [h1, h2, ↓reduceIte, mul_one]
    by_cases ht2 : t₂ ≤ r
    · suffices hnat : Nat.choose r (t₁ - 1) * Nat.choose r t₂ ≤ Nat.choose r (t₂ - 1) * Nat.choose r t₁ by
        exact_mod_cast hnat
      have hc1 : Nat.choose r t₁ * t₁ = Nat.choose r (t₁ - 1) * (r - (t₁ - 1)) := by
        have := Nat.choose_succ_right_eq r (t₁ - 1)
        rwa [show t₁ - 1 + 1 = t₁ by omega] at this
      have hc2 : Nat.choose r t₂ * t₂ = Nat.choose r (t₂ - 1) * (r - (t₂ - 1)) := by
        have := Nat.choose_succ_right_eq r (t₂ - 1)
        rwa [show t₂ - 1 + 1 = t₂ by omega] at this
      have hmul : (r - (t₁ - 1)) * (r - (t₂ - 1)) * (Nat.choose r (t₁ - 1) * Nat.choose r t₂) ≤
          (r - (t₁ - 1)) * (r - (t₂ - 1)) * (Nat.choose r (t₂ - 1) * Nat.choose r t₁) := by
        have hL : (r - (t₁ - 1)) * (r - (t₂ - 1)) * (Nat.choose r (t₁ - 1) * Nat.choose r t₂) =
            (Nat.choose r t₁ * t₁) * (r - (t₂ - 1)) * Nat.choose r t₂ := by
          rw [hc1]; ring
        have hR : (r - (t₁ - 1)) * (r - (t₂ - 1)) * (Nat.choose r (t₂ - 1) * Nat.choose r t₁) =
            (Nat.choose r t₂ * t₂) * (r - (t₁ - 1)) * Nat.choose r t₁ := by
          rw [hc2]; ring
        rw [hL, hR]
        have hineq : t₁ * (r - (t₂ - 1)) ≤ t₂ * (r - (t₁ - 1)) := by
          have hsub : r - (t₂ - 1) ≤ r - (t₁ - 1) := by omega
          exact Nat.mul_le_mul ht hsub
        calc Nat.choose r t₁ * t₁ * (r - (t₂ - 1)) * Nat.choose r t₂
            = (Nat.choose r t₁ * Nat.choose r t₂) * (t₁ * (r - (t₂ - 1))) := by ring
          _ ≤ (Nat.choose r t₁ * Nat.choose r t₂) * (t₂ * (r - (t₁ - 1))) := Nat.mul_le_mul_left _ hineq
          _ = Nat.choose r t₂ * t₂ * (r - (t₁ - 1)) * Nat.choose r t₁ := by ring
      exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) (by omega))
    · have h0 : Nat.choose r t₂ = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0, Nat.cast_zero, mul_zero]; positivity
  · simp only [h1, ↓reduceIte, mul_zero]; positivity

set_option maxHeartbeats 800000 in
/-- **THE BREAKTHROUGH — FULL NEGATIVE ASSOCIATION ON `[N] \ R` UNDER ANY `PF₂` WEIGHT ON `R`**:
For EVERY homogeneous Strongly Rayleigh measure `μ` of rank `d` on `Fin N`, EVERY subset `R`,
EVERY `PF₂` weight `wr : ℕ → ℝ` on `|T ∩ R|`, EVERY pair of disjoint subsets `I, J ⊆ univ \ R`,
and EVERY pair of increasing functions `f, g : Finset (Fin N) → ℝ` depending only on `I` and `J`
respectively:
`Z * (∑ T, μ(T) wr(|T ∩ R|) f(T ∩ M) g(T ∩ M)) ≤ (∑ T, μ(T) wr(|T ∩ R|) f(T ∩ M)) * (∑ T, μ(T) wr(|T ∩ R|) g(T ∩ M))`
where `M = univ \ R` and `Z = ∑ T, μ(T) wr(|T ∩ R|)`.

Proved by **marginalizing out `R`** (eliminating the Barrier 2 `in-out` positive correlation)
and applying **Borcea–Brändén–Liggett (BBL) symmetric homogenization** on `M = univ \ R` to
instantiate `FederMihail.HomogeneousFamily` and invoke `FederMihail.homogeneous_CNA`! -/
theorem stronglyRayleigh_pf2_full_NA {N d : ℕ} (μ : Finset (Fin N) → ℝ)
    (hSR : IsHomogeneousSR d μ)
    (R : Finset (Fin N))
    {wr : ℕ → ℝ} (hwr : IsPF2Seq wr)
    (I J : Finset (Fin N))
    (hIR : Disjoint I R) (hJR : Disjoint J R) (hIJ : Disjoint I J)
    (f g : Finset (Fin N) → ℝ)
    (hf : ∀ S₁ S₂, S₁ ⊆ Finset.univ \ R → S₂ ⊆ Finset.univ \ R →
      (∀ i ∈ I, i ∈ S₁ → i ∈ S₂) → f S₁ ≤ f S₂)
    (hg : ∀ S₁ S₂, S₁ ⊆ Finset.univ \ R → S₂ ⊆ Finset.univ \ R →
      (∀ j ∈ J, j ∈ S₁ → j ∈ S₂) → g S₁ ≤ g S₂) :
    let M : Finset (Fin N) := Finset.univ \ R
    let wT (T : Finset (Fin N)) : ℝ := μ T * wr (T ∩ R).card
    let Z : ℝ := ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, wT T
    Z * (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, wT T * f (T ∩ M) * g (T ∩ M)) ≤
    (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, wT T * f (T ∩ M)) *
    (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, wT T * g (T ∩ M)) := by
  intro M wT Z
  set m : ℕ := M.card
  let Ω := Finset (Fin N) × Finset (Fin m)
  let ι := Fin N ⊕ Fin m
  let X : Ω → ι → Bool := fun x e =>
    match e with
    | Sum.inl i => decide (i ∈ x.1)
    | Sum.inr j => decide (j ∈ x.2)
  let ν (S : Finset (Fin N)) : ℝ :=
    ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, if T ∩ M = S then wT T else 0
  have hν_nn : ∀ S, 0 ≤ ν S := fun S => Finset.sum_nonneg fun T hT => by
    split_ifs; exact mul_nonneg (hSR.1 T hT) (hwr.1 _); exact le_rfl
  let w_base (x : Ω) : ℝ :=
    if x.1 ⊆ M ∧ x.1.card + x.2.card = m then ν x.1 / (Nat.choose m x.2.card : ℝ) else 0
  have hw_base_nn : ∀ x, 0 ≤ w_base x := fun x => by
    dsimp only [w_base]; split_ifs; exact div_nonneg (hν_nn x.1) (by positivity); exact le_rfl
  let w_pin (M_in M_out : Finset (Fin N)) (A_in A_out : Finset (Fin m)) (x : Ω) : ℝ :=
    if M_in ⊆ x.1 ∧ Disjoint x.1 M_out ∧ A_in ⊆ x.2 ∧ Disjoint x.2 A_out then w_base x else 0
  let activeSet (M_in M_out : Finset (Fin N)) (A_in A_out : Finset (Fin m)) : Finset ι :=
    (M \ (M_in ∪ M_out)).image Sum.inl ∪ (Finset.univ \ (A_in ∪ A_out)).image Sum.inr
  let C : Finset ι → (Ω → ℝ) → Prop := fun A w =>
    ∃ (M_in M_out : Finset (Fin N)) (A_in A_out : Finset (Fin m)),
      M_in ⊆ M ∧ M_out ⊆ M ∧ Disjoint M_in M_out ∧ Disjoint A_in A_out ∧
      A = activeSet M_in M_out A_in A_out ∧ w = w_pin M_in M_out A_in A_out
  -- Helper: `(T ∩ M).card + (T ∩ R).card = d` for `T ∈ univ.powersetCard d`!
  have hcard_MR : ∀ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      (T ∩ M).card + (T ∩ R).card = d := fun T hT => by
    have hcard : T.card = d := (Finset.mem_powersetCard.mp hT).2
    have hdisj : Disjoint (T ∩ M) (T ∩ R) := Finset.disjoint_left.mpr fun x hx1 hx2 => by
      have h1 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx1).2).2
      exact h1 (Finset.mem_inter.mp hx2).2
    have hunion : (T ∩ M) ∪ (T ∩ R) = T := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, M, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hxR : x ∈ R <;> simp [hxR]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard]
  -- Helper: `Φ r p k` (the summing-out-`W` weight on `k = |T ∩ R|`)
  let Φ (r p k : ℕ) : ℝ :=
    if d ≤ m + k ∧ p ≤ m + k - d ∧ m + k - d ≤ m
    then (Nat.choose r (m + k - d - p) : ℝ) / (Nat.choose m (m + k - d) : ℝ) else 0
  have hΦ_pf2 : ∀ r p, p + r ≤ m → IsPF2Seq (Φ r p) := fun r p hpr => by
    let ψ : ℕ → ℝ := fun s => if p ≤ s ∧ s ≤ m then (Nat.choose r (s - p) : ℝ) / (Nat.choose m s : ℝ) else 0
    have hψ : IsPF2Seq ψ := isPF2Seq_choose_ratio m r p hpr
    by_cases hdm : m ≤ d
    · have heq : Φ r p = fun k => if d - m ≤ k then ψ (k - (d - m)) else 0 := by
        funext k; dsimp only [Φ, ψ]
        by_cases hk : d ≤ m + k
        · have hk' : d - m ≤ k := by omega
          have hsub : m + k - d = k - (d - m) := by omega
          simp [hk, hk', hsub]
        · have hk' : ¬(d - m ≤ k) := by omega
          simp [hk, hk']
      rw [heq]; exact isPF2Seq_left_shift hψ (d - m)
    · have heq : Φ r p = fun k => ψ (k + (m - d)) := by
        funext k; dsimp only [Φ, ψ]
        have hk : d ≤ m + k := by omega
        have hsub : m + k - d = k + (m - d) := by omega
        simp [hk, hsub]
      rw [heq]; exact isPF2Seq_shift hψ (m - d)
  -- Master summing-out-`W` identity for `total (w_pin M_in M_out A_in A_out)`!
  have htotal_pin : ∀ (M_in M_out : Finset (Fin N)) (A_in A_out : Finset (Fin m)),
      M_in ⊆ M → M_out ⊆ M → Disjoint A_in A_out →
      total (w_pin M_in M_out A_in A_out) =
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
        if M_in ⊆ T ∧ Disjoint T M_out
        then wT T * Φ (Finset.univ \ (A_in ∪ A_out)).card A_in.card (T ∩ R).card
        else 0 := by
    intro M_in M_out A_in A_out hMin hMout hdisjA
    unfold total
    rw [Fintype.sum_prod_type]
    have hinner : ∀ S : Finset (Fin N),
        (∑ W : Finset (Fin m), w_pin M_in M_out A_in A_out (S, W)) =
        if S ⊆ M ∧ M_in ⊆ S ∧ Disjoint S M_out
        then ν S * (if A_in.card ≤ m - S.card
          then (Nat.choose (Finset.univ \ (A_in ∪ A_out)).card (m - S.card - A_in.card) : ℝ) /
            (Nat.choose m (m - S.card) : ℝ) else 0)
        else 0 := by
      intro S
      by_cases hS : S ⊆ M ∧ M_in ⊆ S ∧ Disjoint S M_out
      · simp only [hS.1, hS.2.1, hS.2.2, and_self, ↓reduceIte]
        have hScard : S.card ≤ m := Finset.card_le_card hS.1
        have hrew : ∀ W : Finset (Fin m), w_pin M_in M_out A_in A_out (S, W) =
            if A_in ⊆ W ∧ Disjoint W A_out ∧ W.card = m - S.card
            then ν S / (Nat.choose m (m - S.card) : ℝ) else 0 := fun W => by
          dsimp only [w_pin, w_base]
          by_cases hW : A_in ⊆ W ∧ Disjoint W A_out ∧ W.card = m - S.card
          · have hsum : S.card + (m - S.card) = m := by omega
            simp only [hS.1, hS.2.1, hS.2.2, hW.1, hW.2.1, hW.2.2, hsum, and_self, ↓reduceIte]
          · by_cases h1 : A_in ⊆ W ∧ Disjoint W A_out
            · have hne : S.card + W.card ≠ m := fun heq => hW ⟨h1.1, h1.2, by omega⟩
              have hcard_ne : W.card ≠ m - S.card := fun hc => hW ⟨h1.1, h1.2, hc⟩
              simp [hS.1, hS.2.1, hS.2.2, h1.1, h1.2, hne, hcard_ne]
            · rw [not_and_or] at h1
              rcases h1 with h | h <;> simp [h]
        simp_rw [hrew]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            card_filter_subset_disjoint_card A_in A_out hdisjA (m - S.card)]
        split_ifs <;> ring
      · simp only [hS, ↓reduceIte]
        refine Finset.sum_eq_zero fun W _ => ?_
        dsimp only [w_pin, w_base]
        by_cases h1 : S ⊆ M
        · have h2 : ¬(M_in ⊆ S ∧ Disjoint S M_out) := fun h => hS ⟨h1, h.1, h.2⟩
          rw [not_and_or] at h2
          rcases h2 with h | h <;> simp [h]
        · simp [h1]
    simp_rw [hinner]
    have hpush : ∀ S : Finset (Fin N),
        (if S ⊆ M ∧ M_in ⊆ S ∧ Disjoint S M_out
         then ν S * (if A_in.card ≤ m - S.card
           then (Nat.choose (Finset.univ \ (A_in ∪ A_out)).card (m - S.card - A_in.card) : ℝ) /
             (Nat.choose m (m - S.card) : ℝ) else 0)
         else 0) =
        ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
          if T ∩ M = S ∧ S ⊆ M ∧ M_in ⊆ S ∧ Disjoint S M_out
          then wT T * (if A_in.card ≤ m - S.card
            then (Nat.choose (Finset.univ \ (A_in ∪ A_out)).card (m - S.card - A_in.card) : ℝ) /
              (Nat.choose m (m - S.card) : ℝ) else 0)
          else 0 := fun S => by
      by_cases hS : S ⊆ M ∧ M_in ⊆ S ∧ Disjoint S M_out
      · simp only [hS.1, hS.2.1, hS.2.2, and_self, and_true, ↓reduceIte, ν, Finset.sum_mul]
        refine Finset.sum_congr rfl fun T _ => by split_ifs <;> simp
      · simp only [hS, ↓reduceIte]
        symm; refine Finset.sum_eq_zero fun T _ => by
          have : ¬(T ∩ M = S ∧ S ⊆ M ∧ M_in ⊆ S ∧ Disjoint S M_out) := fun h => hS h.2
          simp [this]
    simp_rw [hpush]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.sum_eq_single (T ∩ M)]
    · have hsubM : T ∩ M ⊆ M := Finset.inter_subset_right
      have hMin_iff : M_in ⊆ T ∩ M ↔ M_in ⊆ T := by
        constructor
        · exact fun h => Finset.Subset.trans h Finset.inter_subset_left
        · exact fun h => Finset.subset_inter h hMin
      have hMout_iff : Disjoint (T ∩ M) M_out ↔ Disjoint T M_out := by
        constructor
        · intro h; refine Finset.disjoint_left.mpr fun x hxT hxO =>
            Finset.disjoint_left.mp h (Finset.mem_inter.mpr ⟨hxT, hMout hxO⟩) hxO
        · exact fun h => Finset.disjoint_of_subset_left Finset.inter_subset_left h
      have hMR := hcard_MR T hT
      have hTM_le : (T ∩ M).card ≤ m := Finset.card_le_card hsubM
      have hdm_le : d ≤ m + (T ∩ R).card := by omega
      have hsub_eq : m + (T ∩ R).card - d = m - (T ∩ M).card := by omega
      have hle_m : m - (T ∩ M).card ≤ m := Nat.sub_le _ _
      simp only [true_and, hsubM, hMin_iff, hMout_iff, Φ, hdm_le, hsub_eq, hle_m, and_true]
    · intro S _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Prove `FederMihail.HomogeneousFamily X C`!
  have hFam : HomogeneousFamily X C := {
    nonneg := fun A w ⟨M_in, M_out, A_in, A_out, _, _, _, _, _, hw⟩ x => by
      rw [hw]; dsimp only [w_pin]; split_ifs; exact hw_base_nn x; exact le_rfl
    fixedRank := fun A w ⟨M_in, M_out, A_in, A_out, hMin, hMout, hdisjM, hdisjA, hA, hw⟩ => by
      refine ⟨((m - M_in.card - A_in.card : ℕ) : ℝ), fun x hx => ?_⟩
      rw [hw] at hx
      have hcond : M_in ⊆ x.1 ∧ Disjoint x.1 M_out ∧ A_in ⊆ x.2 ∧ Disjoint x.2 A_out := by
        by_contra h; simp [w_pin, h] at hx
      have hbase : x.1 ⊆ M ∧ x.1.card + x.2.card = m := by
        by_contra h; simp [w_pin, w_base, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, h] at hx
      rw [hA]
      have hdisj_img : Disjoint ((M \ (M_in ∪ M_out)).image Sum.inl)
          ((Finset.univ \ (A_in ∪ A_out)).image Sum.inr) := by
        refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp he1
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp he2
        exact Sum.inl_ne_inr h.symm
      rw [Finset.sum_union hdisj_img, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
          Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
      have hsum1 : (∑ i ∈ M \ (M_in ∪ M_out), bit X (Sum.inl i) x) = ((x.1 \ M_in).card : ℝ) := by
        have hrew : ∀ i ∈ M \ (M_in ∪ M_out), bit X (Sum.inl i) x = if i ∈ x.1 then (1 : ℝ) else 0 := fun i _ => by
          simp [bit, X]
        rw [Finset.sum_congr rfl hrew, Finset.sum_boole]
        congr 2
        ext i; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨⟨_, hn⟩, hi⟩; exact ⟨hi, fun h => hn (Or.inl h)⟩
        · rintro ⟨hi, hn⟩; exact ⟨⟨hbase.1 hi, fun h => by
            rcases h with h1 | h2
            · exact hn h1
            · exact Finset.disjoint_left.mp hcond.2.1 hi h2⟩, hi⟩
      have hsum2 : (∑ j ∈ Finset.univ \ (A_in ∪ A_out), bit X (Sum.inr j) x) = ((x.2 \ A_in).card : ℝ) := by
        have hrew : ∀ j ∈ Finset.univ \ (A_in ∪ A_out), bit X (Sum.inr j) x = if j ∈ x.2 then (1 : ℝ) else 0 := fun j _ => by
          simp [bit, X]
        rw [Finset.sum_congr rfl hrew, Finset.sum_boole]
        congr 2
        ext j; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨hn, hj⟩; exact ⟨hj, fun h => hn (Or.inl h)⟩
        · rintro ⟨hj, hn⟩; exact ⟨fun h => by
            rcases h with h1 | h2
            · exact hn h1
            · exact Finset.disjoint_left.mp hcond.2.2.2 hj h2, hj⟩
      rw [hsum1, hsum2, Finset.card_sdiff_of_subset hcond.1, Finset.card_sdiff_of_subset hcond.2.2.1]
      have hle1 : M_in.card ≤ x.1.card := Finset.card_le_card hcond.1
      have hle2 : A_in.card ≤ x.2.card := Finset.card_le_card hcond.2.2.1
      have hnat : (x.1.card - M_in.card) + (x.2.card - A_in.card) = m - M_in.card - A_in.card := by omega
      exact_mod_cast hnat
    condition := fun A w ⟨M_in, M_out, A_in, A_out, hMin, hMout, hdisjM, hdisjA, hA, hw⟩ i hi t => by
      have hmem_inl_img : ∀ (S : Finset (Fin N)) (u : Fin N), (Sum.inl u : ι) ∈ S.image Sum.inl ↔ u ∈ S :=
        fun S u => Finset.mem_image.trans ⟨fun ⟨a, ha, h⟩ => Sum.inl.inj h ▸ ha, fun hu => ⟨u, hu, rfl⟩⟩
      have hmem_inr_img : ∀ (S : Finset (Fin m)) (v : Fin m), (Sum.inr v : ι) ∈ S.image Sum.inr ↔ v ∈ S :=
        fun S v => Finset.mem_image.trans ⟨fun ⟨a, ha, h⟩ => Sum.inr.inj h ▸ ha, fun hv => ⟨v, hv, rfl⟩⟩
      have hmem_inl_inr : ∀ (S : Finset (Fin m)) (u : Fin N), (Sum.inl u : ι) ∉ S.image Sum.inr :=
        fun S u h => by obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h; exact Sum.inr_ne_inl heq
      have hmem_inr_inl : ∀ (S : Finset (Fin N)) (v : Fin m), (Sum.inr v : ι) ∉ S.image Sum.inl :=
        fun S v h => by obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h; exact Sum.inl_ne_inr heq
      rw [hA] at hi ⊢
      cases i with
      | inl e =>
        have he_mem : e ∈ M \ (M_in ∪ M_out) := by
          rcases Finset.mem_union.mp hi with h1 | h2
          · obtain ⟨e', he', heq⟩ := Finset.mem_image.mp h1; exact Sum.inl.inj heq ▸ he'
          · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2; exact absurd heq (Sum.inr_ne_inl)
        obtain ⟨heM, henot⟩ := Finset.mem_sdiff.mp he_mem
        have heMin : e ∉ M_in := fun h => henot (Finset.mem_union_left _ h)
        have heMout : e ∉ M_out := fun h => henot (Finset.mem_union_right _ h)
        cases t with
        | true =>
          refine ⟨insert e M_in, M_out, A_in, A_out, Finset.insert_subset heM hMin, hMout,
            Finset.disjoint_insert_left.mpr ⟨heMout, hdisjM⟩, hdisjA, ?_, ?_⟩
          · ext z; cases z with
            | inl u =>
              simp only [activeSet, Finset.mem_erase, Finset.mem_union, hmem_inl_img, hmem_inl_inr,
                or_false, Finset.mem_sdiff, Finset.mem_insert, ne_eq, ι, Sum.inl.injEq]
              tauto
            | inr v =>
              simp only [activeSet, Finset.mem_erase, Finset.mem_union, hmem_inr_img, hmem_inr_inl,
                false_or, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
          · funext x; rw [hw]; dsimp only [pin, w_pin, X]
            by_cases hx : e ∈ x.1
            · simp [hx, Finset.insert_subset_iff]
            · simp [hx, Finset.insert_subset_iff]
        | false =>
          refine ⟨M_in, insert e M_out, A_in, A_out, hMin, Finset.insert_subset heM hMout,
            Finset.disjoint_insert_right.mpr ⟨heMin, hdisjM⟩, hdisjA, ?_, ?_⟩
          · ext z; cases z with
            | inl u =>
              simp only [activeSet, Finset.mem_erase, Finset.mem_union, hmem_inl_img, hmem_inl_inr,
                or_false, Finset.mem_sdiff, Finset.mem_insert, ne_eq, ι, Sum.inl.injEq]
              tauto
            | inr v =>
              simp only [activeSet, Finset.mem_erase, Finset.mem_union, hmem_inr_img, hmem_inr_inl,
                false_or, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
          · funext x; rw [hw]; dsimp only [pin, w_pin, X]
            by_cases hx : e ∈ x.1
            · simp [hx, Finset.disjoint_insert_right]
            · simp [hx, Finset.disjoint_insert_right]
      | inr b =>
        have hb_mem : b ∈ Finset.univ \ (A_in ∪ A_out) := by
          rcases Finset.mem_union.mp hi with h1 | h2
          · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h1; exact absurd heq (Sum.inl_ne_inr)
          · obtain ⟨b', hb', heq⟩ := Finset.mem_image.mp h2; exact Sum.inr.inj heq ▸ hb'
        obtain ⟨_, hbnot⟩ := Finset.mem_sdiff.mp hb_mem
        have hbAin : b ∉ A_in := fun h => hbnot (Finset.mem_union_left _ h)
        have hbAout : b ∉ A_out := fun h => hbnot (Finset.mem_union_right _ h)
        cases t with
        | true =>
          refine ⟨M_in, M_out, insert b A_in, A_out, hMin, hMout, hdisjM,
            Finset.disjoint_insert_left.mpr ⟨hbAout, hdisjA⟩, ?_, ?_⟩
          · ext z; cases z with
            | inl u =>
              simp only [activeSet, Finset.mem_erase, Finset.mem_union, hmem_inl_img, hmem_inl_inr,
                or_false, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
            | inr v =>
              simp only [activeSet, Finset.mem_erase, Finset.mem_union, hmem_inr_img, hmem_inr_inl,
                false_or, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_univ, true_and, ne_eq, ι, Sum.inr.injEq]
              tauto
          · funext x; rw [hw]; dsimp only [pin, w_pin, X]
            by_cases hx : b ∈ x.2
            · simp [hx, Finset.insert_subset_iff]
            · simp [hx, Finset.insert_subset_iff]
        | false =>
          refine ⟨M_in, M_out, A_in, insert b A_out, hMin, hMout, hdisjM,
            Finset.disjoint_insert_right.mpr ⟨hbAin, hdisjA⟩, ?_, ?_⟩
          · ext z; cases z with
            | inl u =>
              simp only [activeSet, Finset.mem_erase, Finset.mem_union, hmem_inl_img, hmem_inl_inr,
                or_false, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
            | inr v =>
              simp only [activeSet, Finset.mem_erase, Finset.mem_union, hmem_inr_img, hmem_inr_inl,
                false_or, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_univ, true_and, ne_eq, ι, Sum.inr.injEq]
              tauto
          · funext x; rw [hw]; dsimp only [pin, w_pin, X]
            by_cases hx : b ∈ x.2
            · simp [hx, Finset.disjoint_insert_right]
            · simp [hx, Finset.disjoint_insert_right]
    pairwise := fun A w ⟨M_in, M_out, A_in, A_out, hMin, hMout, hdisjM, hdisjA, hA, hw⟩ i hi j hj hij => by
      rw [hA] at hi hj
      -- Helper to unpack `Sum.inl e ∈ activeSet` and `Sum.inr b ∈ activeSet`
      have hmem_inl : ∀ e, Sum.inl e ∈ activeSet M_in M_out A_in A_out →
          e ∈ M ∧ e ∉ M_in ∧ e ∉ M_out := fun e he => by
        rcases Finset.mem_union.mp he with h1 | h2
        · obtain ⟨e', he', heq⟩ := Finset.mem_image.mp h1
          have := Sum.inl.inj heq ▸ he'
          obtain ⟨hM, hn⟩ := Finset.mem_sdiff.mp this
          exact ⟨hM, fun h => hn (Finset.mem_union_left _ h), fun h => hn (Finset.mem_union_right _ h)⟩
        · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2; exact absurd heq Sum.inr_ne_inl
      have hmem_inr : ∀ b, Sum.inr b ∈ activeSet M_in M_out A_in A_out →
          b ∉ A_in ∧ b ∉ A_out := fun b hb => by
        rcases Finset.mem_union.mp hb with h1 | h2
        · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h1; exact absurd heq Sum.inl_ne_inr
        · obtain ⟨b', hb', heq⟩ := Finset.mem_image.mp h2
          have := Sum.inr.inj heq ▸ hb'
          obtain ⟨_, hn⟩ := Finset.mem_sdiff.mp this
          exact ⟨fun h => hn (Finset.mem_union_left _ h), fun h => hn (Finset.mem_union_right _ h)⟩
      -- Helper: `pin` on `w_pin` just inserts into `M_in/M_out/A_in/A_out`!
      have hpin_inl_t (e : Fin N) (M_i M_o : Finset (Fin N)) (A_i A_o : Finset (Fin m)) :
          pin X (w_pin M_i M_o A_i A_o) (Sum.inl e) true = w_pin (insert e M_i) M_o A_i A_o := by
        funext x; dsimp only [pin, w_pin, X]; by_cases hx : e ∈ x.1 <;> simp [hx, Finset.insert_subset_iff]
      have hpin_inl_f (e : Fin N) (M_i M_o : Finset (Fin N)) (A_i A_o : Finset (Fin m)) :
          pin X (w_pin M_i M_o A_i A_o) (Sum.inl e) false = w_pin M_i (insert e M_o) A_i A_o := by
        funext x; dsimp only [pin, w_pin, X]; by_cases hx : e ∈ x.1 <;> simp [hx, Finset.disjoint_insert_right]
      have hpin_inr_t (b : Fin m) (M_i M_o : Finset (Fin N)) (A_i A_o : Finset (Fin m)) :
          pin X (w_pin M_i M_o A_i A_o) (Sum.inr b) true = w_pin M_i M_o (insert b A_i) A_o := by
        funext x; dsimp only [pin, w_pin, X]; by_cases hx : b ∈ x.2 <;> simp [hx, Finset.insert_subset_iff]
      have hpin_inr_f (b : Fin m) (M_i M_o : Finset (Fin N)) (A_i A_o : Finset (Fin m)) :
          pin X (w_pin M_i M_o A_i A_o) (Sum.inr b) false = w_pin M_i M_o A_i (insert b A_o) := by
        funext x; dsimp only [pin, w_pin, X]; by_cases hx : b ∈ x.2 <;> simp [hx, Finset.disjoint_insert_right]
      -- Auxiliary card identities for `Finset.univ \ (A_in ∪ A_out)`
      set r := (Finset.univ \ (A_in ∪ A_out)).card
      set p := A_in.card
      have hpr_le : p + r ≤ m := by
        have h2 : r = m - (A_in ∪ A_out).card := by
          dsimp only [r]
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        have h3 : p ≤ (A_in ∪ A_out).card := Finset.card_le_card Finset.subset_union_left
        have h4 : (A_in ∪ A_out).card ≤ m := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (A_in ∪ A_out)
        omega
      -- Helper for the mixed `(inl e, inr b)` inequality (used for both `(inl, inr)` and `(inr, inl)`!)
      have hmixed : ∀ (e : Fin N) (b : Fin m),
          Sum.inl e ∈ activeSet M_in M_out A_in A_out →
          Sum.inr b ∈ activeSet M_in M_out A_in A_out →
          total (w_pin (insert e M_in) M_out (insert b A_in) A_out) *
            total (w_pin M_in (insert e M_out) A_in (insert b A_out)) ≤
          total (w_pin (insert e M_in) M_out A_in (insert b A_out)) *
            total (w_pin M_in (insert e M_out) (insert b A_in) A_out) := by
        intro e b he hb
        obtain ⟨heM, heMin, heMout⟩ := hmem_inl e he
        obtain ⟨hbAin, hbAout⟩ := hmem_inr b hb
        have heR : e ∉ R := (Finset.mem_sdiff.mp heM).2
        have hcard_b_in : (Finset.univ \ (insert b A_in ∪ A_out)).card = r - 1 := by
          have hmem : b ∈ Finset.univ \ (A_in ∪ A_out) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, by simp [hbAin, hbAout]⟩
          have heq : Finset.univ \ (insert b A_in ∪ A_out) = (Finset.univ \ (A_in ∪ A_out)).erase b := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_insert, Finset.mem_erase]; tauto
          rw [heq, Finset.card_erase_of_mem hmem]
        have hcard_b_out : (Finset.univ \ (A_in ∪ insert b A_out)).card = r - 1 := by
          have hmem : b ∈ Finset.univ \ (A_in ∪ A_out) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, by simp [hbAin, hbAout]⟩
          have heq : Finset.univ \ (A_in ∪ insert b A_out) = (Finset.univ \ (A_in ∪ A_out)).erase b := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_insert, Finset.mem_erase]; tauto
          rw [heq, Finset.card_erase_of_mem hmem]
        let Me (a k : ℕ) : ℝ := ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
          if M_in ⊆ T ∧ Disjoint T M_out ∧ (T ∩ {e}).card = a ∧ (T ∩ R).card = k then μ T else 0
        have hMe_rr2 : ∀ k₁ k₂, k₁ ≤ k₂ → Me 0 k₁ * Me 1 k₂ ≤ Me 0 k₂ * Me 1 k₁ := fun k₁ k₂ hk => by
          have h := stronglyRayleigh_pf2_pinned_block_rr2 μ hSR {e} R ∅ M_in M_out
            (Finset.disjoint_singleton_left.mpr heR) (Finset.disjoint_empty_right _)
            (Finset.disjoint_singleton_left.mpr heMin) (Finset.disjoint_singleton_left.mpr heMout)
            (Finset.disjoint_empty_right _)
            (Finset.disjoint_right.mpr fun x hx => (Finset.mem_sdiff.mp (hMin hx)).2)
            (Finset.disjoint_right.mpr fun x hx => (Finset.mem_sdiff.mp (hMout hx)).2)
            (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) hdisjM
            (wr := fun _ => 1) ⟨fun _ => zero_le_one, fun _ _ _ _ => le_rfl⟩
            (i₁ := 0) (i₂ := 1) (j₁ := k₁) (j₂ := k₂) (by omega) hk
          simpa only [Me, mul_one] using h
        have hexpand (a c : ℕ) (M_i M_o : Finset (Fin N)) (A_i A_o : Finset (Fin m))
            (hMi : M_i ⊆ M) (hMo : M_o ⊆ M) (hdA : Disjoint A_i A_o)
            (hAcard : (Finset.univ \ (A_i ∪ A_o)).card = r - 1) (hpcard : A_i.card = p + c)
            (hiff : ∀ T, M_i ⊆ T ∧ Disjoint T M_o ↔ M_in ⊆ T ∧ Disjoint T M_out ∧ (T ∩ {e}).card = a) :
            total (w_pin M_i M_o A_i A_o) =
            ∑ k ∈ Finset.range (d + 1), Me a k * wr k * Φ (r - 1) (p + c) k := by
          rw [htotal_pin M_i M_o A_i A_o hMi hMo hdA, hAcard, hpcard]
          dsimp only [Me]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun T hT => ?_
          have hTR_le : (T ∩ R).card ≤ d := by have := hcard_MR T hT; omega
          rw [Finset.sum_eq_single (T ∩ R).card]
          · simp only [hiff T, wT, mul_assoc]
            by_cases hc : M_in ⊆ T ∧ Disjoint T M_out ∧ (T ∩ {e}).card = a <;> simp [hc]
          · intro k _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        have ha1 : ∀ T, insert e M_in ⊆ T ∧ Disjoint T M_out ↔
            M_in ⊆ T ∧ Disjoint T M_out ∧ (T ∩ {e}).card = 1 := fun T => by
          rw [Finset.insert_subset_iff]
          by_cases hx : e ∈ T
          · have : T ∩ {e} = {e} := by ext y; simp [hx]
            simp [hx, this]
          · have : T ∩ {e} = ∅ := by ext y; simp [hx]
            simp [hx, this]
        have ha0 : ∀ T, M_in ⊆ T ∧ Disjoint T (insert e M_out) ↔
            M_in ⊆ T ∧ Disjoint T M_out ∧ (T ∩ {e}).card = 0 := fun T => by
          rw [Finset.disjoint_insert_right]
          by_cases hx : e ∈ T
          · have : T ∩ {e} = {e} := by ext y; simp [hx]
            simp [hx, this]
          · have : T ∩ {e} = ∅ := by ext y; simp [hx]
            simp [hx, this]
        have h11 : total (w_pin (insert e M_in) M_out (insert b A_in) A_out) =
            ∑ k ∈ Finset.range (d + 1), Me 1 k * wr k * Φ (r - 1) (p + 1) k :=
          hexpand 1 1 (insert e M_in) M_out (insert b A_in) A_out
            (Finset.insert_subset heM hMin) hMout (Finset.disjoint_insert_left.mpr ⟨hbAout, hdisjA⟩)
            hcard_b_in (Finset.card_insert_of_notMem hbAin) ha1
        have h00 : total (w_pin M_in (insert e M_out) A_in (insert b A_out)) =
            ∑ k ∈ Finset.range (d + 1), Me 0 k * wr k * Φ (r - 1) p k := by
          simpa only [add_zero] using hexpand 0 0 M_in (insert e M_out) A_in (insert b A_out)
            hMin (Finset.insert_subset heM hMout) (Finset.disjoint_insert_right.mpr ⟨hbAin, hdisjA⟩)
            hcard_b_out (by simp [p]) ha0
        have h10 : total (w_pin (insert e M_in) M_out A_in (insert b A_out)) =
            ∑ k ∈ Finset.range (d + 1), Me 1 k * wr k * Φ (r - 1) p k := by
          simpa only [add_zero] using hexpand 1 0 (insert e M_in) M_out A_in (insert b A_out)
            (Finset.insert_subset heM hMin) hMout (Finset.disjoint_insert_right.mpr ⟨hbAin, hdisjA⟩)
            hcard_b_out (by simp [p]) ha1
        have h01 : total (w_pin M_in (insert e M_out) (insert b A_in) A_out) =
            ∑ k ∈ Finset.range (d + 1), Me 0 k * wr k * Φ (r - 1) (p + 1) k :=
          hexpand 0 1 M_in (insert e M_out) (insert b A_in) A_out
            hMin (Finset.insert_subset heM hMout) (Finset.disjoint_insert_left.mpr ⟨hbAout, hdisjA⟩)
            hcard_b_in (Finset.card_insert_of_notMem hbAin) ha0
        rw [h11, h00, h10, h01]
        -- Cauchy–Binet!
        have hΦ_mono : ∀ k₁ k₂, k₁ ≤ k₂ →
            Φ (r - 1) (p + 1) k₁ * Φ (r - 1) p k₂ ≤ Φ (r - 1) (p + 1) k₂ * Φ (r - 1) p k₁ := by
          intro k₁ k₂ hk
          dsimp only [Φ]
          by_cases h1 : d ≤ m + k₁ ∧ p + 1 ≤ m + k₁ - d ∧ m + k₁ - d ≤ m
          · by_cases h2 : d ≤ m + k₂ ∧ p ≤ m + k₂ - d ∧ m + k₂ - d ≤ m
            · have h1' : d ≤ m + k₁ ∧ p ≤ m + k₁ - d ∧ m + k₁ - d ≤ m := ⟨h1.1, by omega, h1.2.2⟩
              have h2' : d ≤ m + k₂ ∧ p + 1 ≤ m + k₂ - d ∧ m + k₂ - d ≤ m := ⟨h2.1, by omega, h2.2.2⟩
              simp only [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, h1'.2.1, h2'.2.1, and_self, ↓reduceIte]
              have hch1 : (0 : ℝ) < Nat.choose m (m + k₁ - d) := by exact_mod_cast Nat.choose_pos h1.2.2
              have hch2 : (0 : ℝ) < Nat.choose m (m + k₂ - d) := by exact_mod_cast Nat.choose_pos h2.2.2
              rw [div_mul_div_comm, div_mul_div_comm, mul_comm (Nat.choose m (m + k₂ - d) : ℝ)]
              refine div_le_div_of_nonneg_right ?_ (le_of_lt (mul_pos hch1 hch2))
              have hcr := choose_ratio_mono (r - 1) (t₁ := m + k₁ - d - p) (t₂ := m + k₂ - d - p) (by omega)
              have ht1 : 1 ≤ m + k₁ - d - p := by omega
              have ht2 : 1 ≤ m + k₂ - d - p := by omega
              simp only [ht1, ht2, ↓reduceIte, mul_one, show m + k₁ - d - p - 1 = m + k₁ - d - (p + 1) by omega,
                show m + k₂ - d - p - 1 = m + k₂ - d - (p + 1) by omega] at hcr
              exact hcr
            · simp only [h2, ↓reduceIte, mul_zero]; positivity
          · simp only [h1, ↓reduceIte, zero_mul]; positivity
        have hcb : 2 * ((∑ k₁ ∈ Finset.range (d + 1), Me 1 k₁ * wr k₁ * Φ (r - 1) p k₁) *
              (∑ k₂ ∈ Finset.range (d + 1), Me 0 k₂ * wr k₂ * Φ (r - 1) (p + 1) k₂) -
              (∑ k₁ ∈ Finset.range (d + 1), Me 1 k₁ * wr k₁ * Φ (r - 1) (p + 1) k₁) *
              (∑ k₂ ∈ Finset.range (d + 1), Me 0 k₂ * wr k₂ * Φ (r - 1) p k₂)) =
            ∑ k₁ ∈ Finset.range (d + 1), ∑ k₂ ∈ Finset.range (d + 1),
              wr k₁ * wr k₂ * (Me 0 k₂ * Me 1 k₁ - Me 0 k₁ * Me 1 k₂) *
              (Φ (r - 1) (p + 1) k₂ * Φ (r - 1) p k₁ - Φ (r - 1) (p + 1) k₁ * Φ (r - 1) p k₂) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [← Finset.sum_sub_distrib]
          have hsym : (∑ k₁ ∈ Finset.range (d + 1), ∑ k₂ ∈ Finset.range (d + 1),
                (Me 1 k₁ * wr k₁ * Φ (r - 1) p k₁ * (Me 0 k₂ * wr k₂ * Φ (r - 1) (p + 1) k₂) -
                 Me 1 k₁ * wr k₁ * Φ (r - 1) (p + 1) k₁ * (Me 0 k₂ * wr k₂ * Φ (r - 1) p k₂))) =
              ∑ k₁ ∈ Finset.range (d + 1), ∑ k₂ ∈ Finset.range (d + 1),
                (Me 1 k₂ * wr k₂ * Φ (r - 1) p k₂ * (Me 0 k₁ * wr k₁ * Φ (r - 1) (p + 1) k₁) -
                 Me 1 k₂ * wr k₂ * Φ (r - 1) (p + 1) k₂ * (Me 0 k₁ * wr k₁ * Φ (r - 1) p k₁)) := by
            rw [Finset.sum_comm]
          have h2 : 2 * (∑ k₁ ∈ Finset.range (d + 1), ∑ k₂ ∈ Finset.range (d + 1),
                (Me 1 k₁ * wr k₁ * Φ (r - 1) p k₁ * (Me 0 k₂ * wr k₂ * Φ (r - 1) (p + 1) k₂) -
                 Me 1 k₁ * wr k₁ * Φ (r - 1) (p + 1) k₁ * (Me 0 k₂ * wr k₂ * Φ (r - 1) p k₂))) =
              (∑ k₁ ∈ Finset.range (d + 1), ∑ k₂ ∈ Finset.range (d + 1),
                (Me 1 k₁ * wr k₁ * Φ (r - 1) p k₁ * (Me 0 k₂ * wr k₂ * Φ (r - 1) (p + 1) k₂) -
                 Me 1 k₁ * wr k₁ * Φ (r - 1) (p + 1) k₁ * (Me 0 k₂ * wr k₂ * Φ (r - 1) p k₂))) +
              (∑ k₁ ∈ Finset.range (d + 1), ∑ k₂ ∈ Finset.range (d + 1),
                (Me 1 k₂ * wr k₂ * Φ (r - 1) p k₂ * (Me 0 k₁ * wr k₁ * Φ (r - 1) (p + 1) k₁) -
                 Me 1 k₂ * wr k₂ * Φ (r - 1) (p + 1) k₂ * (Me 0 k₁ * wr k₁ * Φ (r - 1) p k₁))) := by
            rw [← hsym]; ring
          have hsub_in : ∀ k₁, (∑ k₂ ∈ Finset.range (d + 1),
                Me 1 k₁ * wr k₁ * Φ (r - 1) p k₁ * (Me 0 k₂ * wr k₂ * Φ (r - 1) (p + 1) k₂)) -
              (∑ k₂ ∈ Finset.range (d + 1),
                Me 1 k₁ * wr k₁ * Φ (r - 1) (p + 1) k₁ * (Me 0 k₂ * wr k₂ * Φ (r - 1) p k₂)) =
              ∑ k₂ ∈ Finset.range (d + 1),
                (Me 1 k₁ * wr k₁ * Φ (r - 1) p k₁ * (Me 0 k₂ * wr k₂ * Φ (r - 1) (p + 1) k₂) -
                 Me 1 k₁ * wr k₁ * Φ (r - 1) (p + 1) k₁ * (Me 0 k₂ * wr k₂ * Φ (r - 1) p k₂)) :=
            fun k₁ => (Finset.sum_sub_distrib _ _).symm
          simp_rw [hsub_in]
          rw [h2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k₂ _ => by ring
        have hnn_cb : 0 ≤ ∑ k₁ ∈ Finset.range (d + 1), ∑ k₂ ∈ Finset.range (d + 1),
            wr k₁ * wr k₂ * (Me 0 k₂ * Me 1 k₁ - Me 0 k₁ * Me 1 k₂) *
            (Φ (r - 1) (p + 1) k₂ * Φ (r - 1) p k₁ - Φ (r - 1) (p + 1) k₁ * Φ (r - 1) p k₂) := by
          refine Finset.sum_nonneg fun k₁ _ => Finset.sum_nonneg fun k₂ _ => ?_
          have hwr_nn : 0 ≤ wr k₁ * wr k₂ := mul_nonneg (hwr.1 k₁) (hwr.1 k₂)
          rcases le_total k₁ k₂ with hle | hle
          · have h1 := sub_nonneg.mpr (hMe_rr2 k₁ k₂ hle)
            have h2 := sub_nonneg.mpr (hΦ_mono k₁ k₂ hle)
            exact mul_nonneg (mul_nonneg hwr_nn h1) h2
          · have h1 : Me 0 k₂ * Me 1 k₁ - Me 0 k₁ * Me 1 k₂ ≤ 0 := by linarith [hMe_rr2 k₂ k₁ hle]
            have h2 : Φ (r - 1) (p + 1) k₂ * Φ (r - 1) p k₁ - Φ (r - 1) (p + 1) k₁ * Φ (r - 1) p k₂ ≤ 0 := by
              linarith [hΦ_mono k₂ k₁ hle]
            rw [mul_assoc]
            exact mul_nonneg hwr_nn (mul_nonneg_of_nonpos_of_nonpos h1 h2)
        linarith
      -- Dispatch the 4 `(i, j)` combinations!
      cases i with
      | inl e₁ =>
        cases j with
        | inl e₂ =>
          -- Case 1: `(inl e₁, inl e₂)` via `stronglyRayleigh_pf2_pinned_block_rr2`!
          rw [below_bit_iff_rr2, hw, hpin_inl_t, hpin_inl_f, hpin_inl_t, hpin_inl_f, hpin_inl_t, hpin_inl_f]
          obtain ⟨he1M, he1Min, he1Mout⟩ := hmem_inl e₁ hi
          obtain ⟨he2M, he2Min, he2Mout⟩ := hmem_inl e₂ hj
          have he12 : e₁ ≠ e₂ := fun h => hij (congrArg Sum.inl h)
          have he1R : e₁ ∉ R := (Finset.mem_sdiff.mp he1M).2
          have he2R : e₂ ∉ R := (Finset.mem_sdiff.mp he2M).2
          rw [htotal_pin (insert e₂ (insert e₁ M_in)) M_out A_in A_out
                (Finset.insert_subset he2M (Finset.insert_subset he1M hMin)) hMout hdisjA,
              htotal_pin M_in (insert e₂ (insert e₁ M_out)) A_in A_out
                hMin (Finset.insert_subset he2M (Finset.insert_subset he1M hMout)) hdisjA,
              htotal_pin (insert e₁ M_in) (insert e₂ M_out) A_in A_out
                (Finset.insert_subset he1M hMin) (Finset.insert_subset he2M hMout) hdisjA,
              htotal_pin (insert e₂ M_in) (insert e₁ M_out) A_in A_out
                (Finset.insert_subset he2M hMin) (Finset.insert_subset he1M hMout) hdisjA]
          have hrr2 := stronglyRayleigh_pf2_pinned_block_rr2 μ hSR {e₁} {e₂} R M_in M_out
            (Finset.disjoint_singleton.mpr he12) (Finset.disjoint_singleton_left.mpr he1R)
            (Finset.disjoint_singleton_left.mpr he1Min) (Finset.disjoint_singleton_left.mpr he1Mout)
            (Finset.disjoint_singleton_left.mpr he2R)
            (Finset.disjoint_singleton_left.mpr he2Min) (Finset.disjoint_singleton_left.mpr he2Mout)
            (Finset.disjoint_right.mpr fun x hx => (Finset.mem_sdiff.mp (hMin hx)).2)
            (Finset.disjoint_right.mpr fun x hx => (Finset.mem_sdiff.mp (hMout hx)).2)
            hdisjM (isPF2Seq_mul hwr (hΦ_pf2 r p hpr_le)) (i₁ := 0) (i₂ := 1) (j₁ := 0) (j₂ := 1)
            (by omega) (by omega)
          dsimp only at hrr2
          have hM11 : (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
              if insert e₂ (insert e₁ M_in) ⊆ T ∧ Disjoint T M_out
              then wT T * Φ r p (T ∩ R).card else 0) =
            ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
              if M_in ⊆ T ∧ Disjoint T M_out ∧ (T ∩ {e₁}).card = 1 ∧ (T ∩ {e₂}).card = 1
              then μ T * (wr (T ∩ R).card * Φ r p (T ∩ R).card) else 0 := by
            refine Finset.sum_congr rfl fun T _ => ?_
            have hiff : insert e₂ (insert e₁ M_in) ⊆ T ∧ Disjoint T M_out ↔
                M_in ⊆ T ∧ Disjoint T M_out ∧ (T ∩ {e₁}).card = 1 ∧ (T ∩ {e₂}).card = 1 := by
              rw [Finset.insert_subset_iff, Finset.insert_subset_iff]
              by_cases h1 : e₁ ∈ T <;> by_cases h2 : e₂ ∈ T <;>
                simp [h1, h2, show T ∩ {e₁} = if e₁ ∈ T then {e₁} else ∅ by ext y; simp [h1],
                  show T ∩ {e₂} = if e₂ ∈ T then {e₂} else ∅ by ext y; simp [h2]]
              all_goals tauto
            simp only [hiff, wT, mul_assoc]
          have hM00 : (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
              if M_in ⊆ T ∧ Disjoint T (insert e₂ (insert e₁ M_out))
              then wT T * Φ r p (T ∩ R).card else 0) =
            ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
              if M_in ⊆ T ∧ Disjoint T M_out ∧ (T ∩ {e₁}).card = 0 ∧ (T ∩ {e₂}).card = 0
              then μ T * (wr (T ∩ R).card * Φ r p (T ∩ R).card) else 0 := by
            refine Finset.sum_congr rfl fun T _ => ?_
            have hiff : M_in ⊆ T ∧ Disjoint T (insert e₂ (insert e₁ M_out)) ↔
                M_in ⊆ T ∧ Disjoint T M_out ∧ (T ∩ {e₁}).card = 0 ∧ (T ∩ {e₂}).card = 0 := by
              rw [Finset.disjoint_insert_right, Finset.disjoint_insert_right]
              by_cases h1 : e₁ ∈ T <;> by_cases h2 : e₂ ∈ T <;>
                simp [h1, h2, show T ∩ {e₁} = if e₁ ∈ T then {e₁} else ∅ by ext y; simp [h1],
                  show T ∩ {e₂} = if e₂ ∈ T then {e₂} else ∅ by ext y; simp [h2]]
              all_goals tauto
            simp only [hiff, wT, mul_assoc]
          have hM10 : (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
              if insert e₁ M_in ⊆ T ∧ Disjoint T (insert e₂ M_out)
              then wT T * Φ r p (T ∩ R).card else 0) =
            ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
              if M_in ⊆ T ∧ Disjoint T M_out ∧ (T ∩ {e₁}).card = 1 ∧ (T ∩ {e₂}).card = 0
              then μ T * (wr (T ∩ R).card * Φ r p (T ∩ R).card) else 0 := by
            refine Finset.sum_congr rfl fun T _ => ?_
            have hiff : insert e₁ M_in ⊆ T ∧ Disjoint T (insert e₂ M_out) ↔
                M_in ⊆ T ∧ Disjoint T M_out ∧ (T ∩ {e₁}).card = 1 ∧ (T ∩ {e₂}).card = 0 := by
              rw [Finset.insert_subset_iff, Finset.disjoint_insert_right]
              by_cases h1 : e₁ ∈ T <;> by_cases h2 : e₂ ∈ T <;>
                simp [h1, h2, show T ∩ {e₁} = if e₁ ∈ T then {e₁} else ∅ by ext y; simp [h1],
                  show T ∩ {e₂} = if e₂ ∈ T then {e₂} else ∅ by ext y; simp [h2]]
              all_goals tauto
            simp only [hiff, wT, mul_assoc]
          have hM01 : (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
              if insert e₂ M_in ⊆ T ∧ Disjoint T (insert e₁ M_out)
              then wT T * Φ r p (T ∩ R).card else 0) =
            ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
              if M_in ⊆ T ∧ Disjoint T M_out ∧ (T ∩ {e₁}).card = 0 ∧ (T ∩ {e₂}).card = 1
              then μ T * (wr (T ∩ R).card * Φ r p (T ∩ R).card) else 0 := by
            refine Finset.sum_congr rfl fun T _ => ?_
            have hiff : insert e₂ M_in ⊆ T ∧ Disjoint T (insert e₁ M_out) ↔
                M_in ⊆ T ∧ Disjoint T M_out ∧ (T ∩ {e₁}).card = 0 ∧ (T ∩ {e₂}).card = 1 := by
              rw [Finset.insert_subset_iff, Finset.disjoint_insert_right]
              by_cases h1 : e₁ ∈ T <;> by_cases h2 : e₂ ∈ T <;>
                simp [h1, h2, show T ∩ {e₁} = if e₁ ∈ T then {e₁} else ∅ by ext y; simp [h1],
                  show T ∩ {e₂} = if e₂ ∈ T then {e₂} else ∅ by ext y; simp [h2]]
              all_goals tauto
            simp only [hiff, wT, mul_assoc]
          rw [hM11, hM00, hM10, hM01]
          linarith
        | inr b =>
          -- Case 2a: `(inl e₁, inr b)` via `hmixed`!
          rw [below_bit_iff_rr2, hw, hpin_inl_t, hpin_inl_f, hpin_inr_t, hpin_inr_f, hpin_inr_t, hpin_inr_f]
          exact hmixed e₁ b hi hj
      | inr b =>
        cases j with
        | inl e =>
          -- Case 2b: `(inr b, inl e)` via `hmixed`!
          rw [below_bit_iff_rr2, hw, hpin_inr_t, hpin_inr_f, hpin_inl_t, hpin_inl_f, hpin_inl_t, hpin_inl_f]
          have := hmixed e b hj hi
          linarith
        | inr b₂ =>
          -- Case 3: `(inr b, inr b₂)` via `ulc_variance_bound` + `stronglyRayleigh_pinned_ulc`!
          rw [below_bit_iff_total_mul, hw, hpin_inr_t, hpin_inr_t, hpin_inr_t]
          obtain ⟨hb1Ain, hb1Aout⟩ := hmem_inr b hi
          obtain ⟨hb2Ain, hb2Aout⟩ := hmem_inr b₂ hj
          have hb12 : b ≠ b₂ := fun h => hij (congrArg Sum.inr h)
          have hb1_mem : b ∈ Finset.univ \ (A_in ∪ A_out) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, by simp [hb1Ain, hb1Aout]⟩
          have hb2_mem : b₂ ∈ Finset.univ \ (A_in ∪ A_out) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ b₂, by simp [hb2Ain, hb2Aout]⟩
          have hr2 : 2 ≤ r := by
            have hsub : ({b, b₂} : Finset (Fin m)) ⊆ Finset.univ \ (A_in ∪ A_out) := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | h2
              · exact hb1_mem
              · rw [Finset.mem_singleton.mp h2]; exact hb2_mem
            have := Finset.card_le_card hsub
            rwa [Finset.card_pair hb12] at this
          let p_pin (s : ℕ) : ℝ := ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
            if M_in ⊆ T ∧ Disjoint T M_out ∧ (T ∩ M).card = s then μ T else 0
          let c (t : ℕ) : ℝ :=
            if p + t ≤ m ∧ m - p - t ≤ d
            then wr (d - (m - p - t)) * (p_pin (m - p - t) / (Nat.choose m (m - p - t) : ℝ))
            else 0
          have hc_pf2 : IsPF2Seq c := by
            have hulc := stronglyRayleigh_pinned_ulc μ hSR M M_in M_out hMin hMout hdisjM
            have hrev := isPF2Seq_rev hulc (m - p)
            have hwr_shift : IsPF2Seq (fun t => if m - p ≤ d + t then wr (d + t - (m - p)) else 0) := by
              by_cases hmpd : d ≤ m - p
              · have heq : (fun t => if m - p ≤ d + t then wr (d + t - (m - p)) else 0) =
                    fun t => if (m - p) - d ≤ t then wr (t - ((m - p) - d)) else 0 := by
                  funext t
                  by_cases h : m - p ≤ d + t
                  · have h' : (m - p) - d ≤ t := by omega
                    simp [h, h', show d + t - (m - p) = t - ((m - p) - d) by omega]
                  · have h' : ¬((m - p) - d ≤ t) := by omega
                    simp [h, h']
                rw [heq]; exact isPF2Seq_left_shift hwr ((m - p) - d)
              · have heq : (fun t => if m - p ≤ d + t then wr (d + t - (m - p)) else 0) =
                    fun t => wr (t + (d - (m - p))) := by
                  funext t
                  have h : m - p ≤ d + t := by omega
                  simp [h, show d + t - (m - p) = t + (d - (m - p)) by omega]
                rw [heq]; exact isPF2Seq_shift hwr (d - (m - p))
            have hmul := isPF2Seq_mul hwr_shift hrev
            have hceq : c = fun t =>
                (if m - p ≤ d + t then wr (d + t - (m - p)) else 0) *
                (if t ≤ m - p then (if m - p - t ≤ m then p_pin (m - p - t) / (Nat.choose m (m - p - t) : ℝ) else 0) else 0) := by
              funext t; dsimp only [c]
              by_cases h1 : p + t ≤ m
              · have ht1 : t ≤ m - p := by omega
                have ht2 : m - p - t ≤ m := by omega
                by_cases h2 : m - p - t ≤ d
                · have h2' : m - p ≤ d + t := by omega
                  have hsub : d + t - (m - p) = d - (m - p - t) := by omega
                  simp [h1, h2, ht1, ht2, h2', hsub]
                · have h2' : ¬(m - p ≤ d + t) := by omega
                  simp [h1, h2, h2']
              · have ht1 : ¬(t ≤ m - p) := by omega
                simp [h1, ht1]
            rw [hceq]; exact hmul
          -- Express `total (w_pin M_in M_out A_i A_o)` as `∑ t ∈ range (r + 1), c t * C(r', t - shift)`!
          have htot_c : ∀ (A_i : Finset (Fin m)) (s : ℕ),
              Disjoint A_i A_out →
              A_i.card = p + s →
              (Finset.univ \ (A_i ∪ A_out)).card = r - s →
              s ≤ r →
              total (w_pin M_in M_out A_i A_out) =
              ∑ t ∈ Finset.range (r + 1),
                c t * (if s ≤ t then (Nat.choose (r - s) (t - s) : ℝ) else 0) := by
            intro A_i s hdAi hAic hrc hsr
            rw [htotal_pin M_in M_out A_i A_out hMin hMout hdAi, hAic, hrc]
            -- Group by `t = m - p - (T ∩ M).card`!
            have hsum_t : (∑ t ∈ Finset.range (r + 1),
                c t * (if s ≤ t then (Nat.choose (r - s) (t - s) : ℝ) else 0)) =
                ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
                  if M_in ⊆ T ∧ Disjoint T M_out
                  then wT T * Φ (r - s) (p + s) (T ∩ R).card
                  else 0 := by
              have hpush : ∀ t ∈ Finset.range (r + 1),
                  c t * (if s ≤ t then (Nat.choose (r - s) (t - s) : ℝ) else 0) =
                  ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
                    if M_in ⊆ T ∧ Disjoint T M_out ∧ (T ∩ M).card = m - p - t ∧ p + t ≤ m ∧ m - p - t ≤ d
                    then μ T * wr (d - (m - p - t)) *
                      ((if s ≤ t then (Nat.choose (r - s) (t - s) : ℝ) else 0) / (Nat.choose m (m - p - t) : ℝ))
                    else 0 := fun t _ => by
                dsimp only [c, p_pin]
                by_cases h1 : p + t ≤ m ∧ m - p - t ≤ d
                · simp only [h1.1, h1.2, and_self, and_true, ↓reduceIte]
                  rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
                · simp only [h1, and_false, ↓reduceIte, zero_mul]
                  simp
              rw [Finset.sum_congr rfl hpush, Finset.sum_comm]
              refine Finset.sum_congr rfl fun T hT => ?_
              have hMR := hcard_MR T hT
              have hTM_le : (T ∩ M).card ≤ m := Finset.card_le_card Finset.inter_subset_right
              by_cases hcond : M_in ⊆ T ∧ Disjoint T M_out
              · simp only [hcond.1, hcond.2, true_and, ↓reduceIte]
                by_cases hp_le : p ≤ m - (T ∩ M).card
                · by_cases hr_le : m - (T ∩ M).card - p ≤ r
                  · rw [Finset.sum_eq_single (m - (T ∩ M).card - p)]
                    · have ht_eq : p + (m - (T ∩ M).card - p) ≤ m := by omega
                      have hm_eq : m - p - (m - (T ∩ M).card - p) = (T ∩ M).card := by omega
                      have hd_eq : (T ∩ M).card ≤ d := by omega
                      have hTR_eq : d - (T ∩ M).card = (T ∩ R).card := by omega
                      have hdm : d ≤ m + (T ∩ R).card := by omega
                      have hmk : m + (T ∩ R).card - d = m - (T ∩ M).card := by omega
                      simp only [ht_eq, hm_eq, hd_eq, hTR_eq, and_self, ↓reduceIte, wT, Φ, hdm, hmk]
                      by_cases hps : p + s ≤ m - (T ∩ M).card
                      · have hs_le : s ≤ m - (T ∩ M).card - p := by omega
                        have hsub2 : m - (T ∩ M).card - p - s = m - (T ∩ M).card - (p + s) := by omega
                        have hch_sym : Nat.choose m (T ∩ M).card = Nat.choose m (m - (T ∩ M).card) :=
                          (Nat.choose_symm hTM_le).symm
                        simp only [hps, hs_le, hsub2, hch_sym, Nat.sub_le, and_self, ↓reduceIte]
                      · have hs_not : ¬(s ≤ m - (T ∩ M).card - p) := by omega
                        simp [hps, hs_not]
                    · intro t _ hne
                      have hnot : ¬((T ∩ M).card = m - p - t ∧ p + t ≤ m ∧ m - p - t ≤ d) := by omega
                      simp only [hnot, ↓reduceIte]
                    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
                  · -- `m - (T ∩ M).card - p > r`: both sides are `0`!
                    have hL : (∑ t ∈ Finset.range (r + 1),
                        if (T ∩ M).card = m - p - t ∧ p + t ≤ m ∧ m - p - t ≤ d
                        then μ T * wr (d - (m - p - t)) *
                          ((if s ≤ t then (Nat.choose (r - s) (t - s) : ℝ) else 0) / (Nat.choose m (m - p - t) : ℝ))
                        else 0) = 0 := Finset.sum_eq_zero fun t ht => by
                      have ht' : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
                      have hnot : ¬((T ∩ M).card = m - p - t ∧ p + t ≤ m ∧ m - p - t ≤ d) := by omega
                      simp only [hnot, ↓reduceIte]
                    have hR : Φ (r - s) (p + s) (T ∩ R).card = 0 := by
                      dsimp only [Φ]
                      split_ifs with h
                      · have hlt : r - s < m + (T ∩ R).card - d - (p + s) := by omega
                        rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_div]
                      · rfl
                    rw [hL, hR, mul_zero]
                · -- `m - (T ∩ M).card < p`: both sides are `0`!
                  have hL : (∑ t ∈ Finset.range (r + 1),
                      if (T ∩ M).card = m - p - t ∧ p + t ≤ m ∧ m - p - t ≤ d
                      then μ T * wr (d - (m - p - t)) *
                        ((if s ≤ t then (Nat.choose (r - s) (t - s) : ℝ) else 0) / (Nat.choose m (m - p - t) : ℝ))
                      else 0) = 0 := Finset.sum_eq_zero fun t _ => by
                    have hnot : ¬((T ∩ M).card = m - p - t ∧ p + t ≤ m ∧ m - p - t ≤ d) := by omega
                    simp only [hnot, ↓reduceIte]
                  have hR : Φ (r - s) (p + s) (T ∩ R).card = 0 := by
                    dsimp only [Φ]
                    have hnot : ¬(d ≤ m + (T ∩ R).card ∧ p + s ≤ m + (T ∩ R).card - d ∧ m + (T ∩ R).card - d ≤ m) := by omega
                    simp only [hnot, ↓reduceIte]
                  rw [hL, hR, mul_zero]
              · simp only [hcond, ↓reduceIte]
                refine Finset.sum_eq_zero fun t _ => by
                  have hnot : ¬(M_in ⊆ T ∧ Disjoint T M_out ∧ (T ∩ M).card = m - p - t ∧ p + t ≤ m ∧ m - p - t ≤ d) :=
                    fun h => hcond ⟨h.1, h.2.1⟩
                  simp only [hnot, ↓reduceIte]
            exact hsum_t.symm
          -- Instantiate `htot_c` at `s = 0`, `s = 1` (for `b` and `b₂`), and `s = 2` (for `{b, b₂}`)!
          have hT0 := htot_c A_in 0 hdisjA (by simp [p]) (by simp [r]) (by omega)
          have hT1_b : total (w_pin M_in M_out (insert b A_in) A_out) =
              ∑ t ∈ Finset.range (r + 1), c t * (if 1 ≤ t then (Nat.choose (r - 1) (t - 1) : ℝ) else 0) :=
            htot_c (insert b A_in) 1 (Finset.disjoint_insert_left.mpr ⟨hb1Aout, hdisjA⟩)
              (Finset.card_insert_of_notMem hb1Ain) (by
                have heq : Finset.univ \ (insert b A_in ∪ A_out) = (Finset.univ \ (A_in ∪ A_out)).erase b := by
                  ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
                    Finset.mem_insert, Finset.mem_erase]; tauto
                rw [heq, Finset.card_erase_of_mem hb1_mem]) (by omega)
          have hT1_b2 : total (w_pin M_in M_out (insert b₂ A_in) A_out) =
              ∑ t ∈ Finset.range (r + 1), c t * (if 1 ≤ t then (Nat.choose (r - 1) (t - 1) : ℝ) else 0) :=
            htot_c (insert b₂ A_in) 1 (Finset.disjoint_insert_left.mpr ⟨hb2Aout, hdisjA⟩)
              (Finset.card_insert_of_notMem hb2Ain) (by
                have heq : Finset.univ \ (insert b₂ A_in ∪ A_out) = (Finset.univ \ (A_in ∪ A_out)).erase b₂ := by
                  ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
                    Finset.mem_insert, Finset.mem_erase]; tauto
                rw [heq, Finset.card_erase_of_mem hb2_mem]) (by omega)
          have hT2 : total (w_pin M_in M_out (insert b₂ (insert b A_in)) A_out) =
              ∑ t ∈ Finset.range (r + 1), c t * (if 2 ≤ t then (Nat.choose (r - 2) (t - 2) : ℝ) else 0) :=
            htot_c (insert b₂ (insert b A_in)) 2
              (Finset.disjoint_insert_left.mpr ⟨hb2Aout, Finset.disjoint_insert_left.mpr ⟨hb1Aout, hdisjA⟩⟩)
              (by rw [Finset.card_insert_of_notMem (by simp [hb12.symm, hb2Ain]), Finset.card_insert_of_notMem hb1Ain])
              (by
                have heq : Finset.univ \ (insert b₂ (insert b A_in) ∪ A_out) =
                    ((Finset.univ \ (A_in ∪ A_out)).erase b).erase b₂ := by
                  ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
                    Finset.mem_insert, Finset.mem_erase]; tauto
                rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb12.symm, hb2_mem⟩),
                    Finset.card_erase_of_mem hb1_mem]
                omega) hr2
          -- Convert to `ulc_variance_bound`!
          have hS0 : (∑ t ∈ Finset.range (r + 1), c t * (if 0 ≤ t then (Nat.choose (r - 0) (t - 0) : ℝ) else 0)) =
              ∑ t ∈ Finset.range (r + 1), c t * (Nat.choose r t : ℝ) := by
            refine Finset.sum_congr rfl fun t _ => by simp
          have hS1 : (r : ℝ) * (∑ t ∈ Finset.range (r + 1), c t * (if 1 ≤ t then (Nat.choose (r - 1) (t - 1) : ℝ) else 0)) =
              ∑ t ∈ Finset.range (r + 1), (t : ℝ) * (c t * (Nat.choose r t : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases ht : 1 ≤ t
            · simp only [ht, ↓reduceIte]
              have hch : t * Nat.choose r t = r * Nat.choose (r - 1) (t - 1) := by
                have := Nat.add_one_mul_choose_eq (r - 1) (t - 1)
                rw [show r - 1 + 1 = r by omega, show t - 1 + 1 = t by omega] at this
                linarith
              have hchR : (t : ℝ) * (Nat.choose r t : ℝ) = (r : ℝ) * (Nat.choose (r - 1) (t - 1) : ℝ) := by
                exact_mod_cast hch
              linear_combination -c t * hchR
            · have ht0 : t = 0 := by omega
              simp [ht0]
          have hS2 : (r : ℝ) * ((r : ℝ) - 1) *
                (∑ t ∈ Finset.range (r + 1), c t * (if 2 ≤ t then (Nat.choose (r - 2) (t - 2) : ℝ) else 0)) =
              ∑ t ∈ Finset.range (r + 1), (t : ℝ) * ((t : ℝ) - 1) * (c t * (Nat.choose r t : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases ht : 2 ≤ t
            · simp only [ht, ↓reduceIte]
              have hch1 : t * Nat.choose r t = r * Nat.choose (r - 1) (t - 1) := by
                have := Nat.add_one_mul_choose_eq (r - 1) (t - 1)
                rw [show r - 1 + 1 = r by omega, show t - 1 + 1 = t by omega] at this; linarith
              have hch2 : (t - 1) * Nat.choose (r - 1) (t - 1) = (r - 1) * Nat.choose (r - 2) (t - 2) := by
                have := Nat.add_one_mul_choose_eq (r - 2) (t - 2)
                rw [show r - 2 + 1 = r - 1 by omega, show t - 2 + 1 = t - 1 by omega] at this; linarith
              have hch : t * (t - 1) * Nat.choose r t = r * (r - 1) * Nat.choose (r - 2) (t - 2) := by
                calc t * (t - 1) * Nat.choose r t = (t - 1) * (t * Nat.choose r t) := by ring
                  _ = r * ((t - 1) * Nat.choose (r - 1) (t - 1)) := by rw [hch1]; ring
                  _ = r * (r - 1) * Nat.choose (r - 2) (t - 2) := by rw [hch2]; ring
              have hchR : (t : ℝ) * ((t : ℝ) - 1) * (Nat.choose r t : ℝ) =
                  (r : ℝ) * ((r : ℝ) - 1) * (Nat.choose (r - 2) (t - 2) : ℝ) := by
                have h1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := Nat.cast_sub (by omega)
                have h2 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := Nat.cast_sub (by omega)
                have hcast : ((t * (t - 1) * Nat.choose r t : ℕ) : ℝ) =
                    ((r * (r - 1) * Nat.choose (r - 2) (t - 2) : ℕ) : ℝ) := by exact_mod_cast hch
                push_cast [h1, h2] at hcast
                exact hcast
              linear_combination -c t * hchR
            · have ht01 : t = 0 ∨ t = 1 := by omega
              rcases ht01 with rfl | rfl <;> simp
          have hulc_bd := ulc_variance_bound r hr2 hc_pf2
          rw [hT0, hT1_b, hT1_b2, hT2, hS0]
          have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
          have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
            linarith
          have hfac_pos : 0 < (r : ℝ) ^ 2 * ((r : ℝ) - 1) := by positivity
          have hmul : (r : ℝ) ^ 2 * ((r : ℝ) - 1) *
              ((∑ t ∈ Finset.range (r + 1), c t * (Nat.choose r t : ℝ)) *
                (∑ t ∈ Finset.range (r + 1), c t * (if 2 ≤ t then (Nat.choose (r - 2) (t - 2) : ℝ) else 0))) ≤
              (r : ℝ) ^ 2 * ((r : ℝ) - 1) *
              ((∑ t ∈ Finset.range (r + 1), c t * (if 1 ≤ t then (Nat.choose (r - 1) (t - 1) : ℝ) else 0)) *
                (∑ t ∈ Finset.range (r + 1), c t * (if 1 ≤ t then (Nat.choose (r - 1) (t - 1) : ℝ) else 0))) := by
            have hL : (r : ℝ) ^ 2 * ((r : ℝ) - 1) *
                ((∑ t ∈ Finset.range (r + 1), c t * (Nat.choose r t : ℝ)) *
                  (∑ t ∈ Finset.range (r + 1), c t * (if 2 ≤ t then (Nat.choose (r - 2) (t - 2) : ℝ) else 0))) =
                (r : ℝ) * (∑ t ∈ Finset.range (r + 1), c t * (Nat.choose r t : ℝ)) *
                ((r : ℝ) * ((r : ℝ) - 1) *
                  (∑ t ∈ Finset.range (r + 1), c t * (if 2 ≤ t then (Nat.choose (r - 2) (t - 2) : ℝ) else 0))) := by ring
            have hR : (r : ℝ) ^ 2 * ((r : ℝ) - 1) *
                ((∑ t ∈ Finset.range (r + 1), c t * (if 1 ≤ t then (Nat.choose (r - 1) (t - 1) : ℝ) else 0)) *
                  (∑ t ∈ Finset.range (r + 1), c t * (if 1 ≤ t then (Nat.choose (r - 1) (t - 1) : ℝ) else 0))) =
                ((r : ℝ) - 1) * ((r : ℝ) *
                  (∑ t ∈ Finset.range (r + 1), c t * (if 1 ≤ t then (Nat.choose (r - 1) (t - 1) : ℝ) else 0))) ^ 2 := by ring
            rw [hL, hR, hS1, hS2]
            exact hulc_bd
          exact le_of_mul_le_mul_left hmul hfac_pos
  }
  -- Apply `FederMihail.homogeneous_CNA` to `w_base` with `I' = I.image Sum.inl`, `J' = J.image Sum.inl`!
  have hC_base : C (activeSet ∅ ∅ ∅ ∅) w_base := by
    refine ⟨∅, ∅, ∅, ∅, Finset.empty_subset _, Finset.empty_subset _,
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, rfl, ?_⟩
    funext x; simp [w_pin]
  have hIM : I ⊆ M := fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.disjoint_left.mp hIR hi⟩
  have hJM : J ⊆ M := fun j hj => Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, Finset.disjoint_left.mp hJR hj⟩
  have hI_sub : I.image Sum.inl ⊆ activeSet ∅ ∅ ∅ ∅ := fun e he => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl (by simpa using hIM hi))
  have hJ_sub : J.image Sum.inl ⊆ activeSet ∅ ∅ ∅ ∅ := fun e he => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl (by simpa using hJM hj))
  have hIJ_img : Disjoint (I.image (Sum.inl : Fin N → ι)) (J.image (Sum.inl : Fin N → ι)) :=
    Finset.disjoint_left.mpr fun e he1 he2 => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp he2
      exact Finset.disjoint_left.mp hIJ hi (Sum.inl.inj heq ▸ hj)
  have hf_acr : across X (I.image (Sum.inl : Fin N → ι)) w_base w_base (fun x => f x.1) := by
    intro x y hx hy hle
    have hxM : x.1 ⊆ M := by by_contra h; simp [w_base, h] at hx
    have hyM : y.1 ⊆ M := by by_contra h; simp [w_base, h] at hy
    refine hf x.1 y.1 hxM hyM fun i hi hi1 => ?_
    have hbi := hle (Sum.inl i) (Finset.mem_image_of_mem Sum.inl hi)
    simp only [X, hi1, decide_true] at hbi
    by_contra hi2; simp [hi2] at hbi; exact absurd hbi (by decide)
  have hg_acr : across X (J.image (Sum.inl : Fin N → ι)) w_base w_base (fun x => g x.1) := by
    intro x y hx hy hle
    have hxM : x.1 ⊆ M := by by_contra h; simp [w_base, h] at hx
    have hyM : y.1 ⊆ M := by by_contra h; simp [w_base, h] at hy
    refine hg x.1 y.1 hxM hyM fun j hj hj1 => ?_
    have hbj := hle (Sum.inl j) (Finset.mem_image_of_mem Sum.inl hj)
    simp only [X, hj1, decide_true] at hbj
    by_contra hj2; simp [hj2] at hbj; exact absurd hbj (by decide)
  have hcna := homogeneous_CNA hFam (activeSet ∅ ∅ ∅ ∅) w_base hC_base
    (I.image Sum.inl) (J.image Sum.inl) hI_sub hJ_sub hIJ_img
    (fun x => f x.1) (fun x => g x.1) hf_acr hg_acr
  -- Collapse `w_base` back to `T ∈ univ.powersetCard d` (summing out `W` gives factor `C(m, m - |S|) / C(m, m - |S|) = 1`!)
  have hcollapse (F : Finset (Fin N) → ℝ) :
      (∑ x : Ω, w_base x * F x.1) =
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, wT T * F (T ∩ M) := by
    rw [Fintype.sum_prod_type]
    have hinner (S : Finset (Fin N)) :
        (∑ W : Finset (Fin m), w_base (S, W) * F S) = if S ⊆ M then ν S * F S else 0 := by
      by_cases hS : S ⊆ M
      · simp only [hS, ↓reduceIte]
        have hScard : S.card ≤ m := Finset.card_le_card hS
        have hrew (W : Finset (Fin m)) : w_base (S, W) * F S =
            if W.card = m - S.card then (ν S / (Nat.choose m (m - S.card) : ℝ)) * F S else 0 := by
          dsimp only [w_base]
          by_cases hW : W.card = m - S.card
          · have hsum : S.card + (m - S.card) = m := by omega
            simp only [hS, hW, hsum, and_self, ↓reduceIte]
          · have : S.card + W.card ≠ m := by omega
            simp [hS, hW, this]
        simp_rw [hrew]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcardW : ((Finset.univ : Finset (Finset (Fin m))).filter (fun W => W.card = m - S.card)).card =
            Nat.choose m (m - S.card) := by
          have := card_filter_subset_disjoint_card (m := m) ∅ ∅ (Finset.disjoint_empty_left _) (m - S.card)
          simpa [Fintype.card_fin] using this
        rw [hcardW]
        have hch_ne : (Nat.choose m (m - S.card) : ℝ) ≠ 0 :=
          ne_of_gt (by exact_mod_cast Nat.choose_pos (Nat.sub_le m S.card))
        field_simp [hch_ne]
      · simp only [hS, ↓reduceIte]
        exact Finset.sum_eq_zero fun W _ => by simp [w_base, hS]
    simp_rw [hinner]
    have hpush (S : Finset (Fin N)) :
        (if S ⊆ M then ν S * F S else 0) =
        ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
          if T ∩ M = S ∧ S ⊆ M then wT T * F S else 0 := by
      by_cases hS : S ⊆ M
      · simp only [hS, and_true, ↓reduceIte, ν, Finset.sum_mul]
        refine Finset.sum_congr rfl fun T _ => by split_ifs <;> simp
      · simp only [hS, and_false, ↓reduceIte]; simp
    simp_rw [hpush]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_eq_single (T ∩ M)]
    · simp [Finset.inter_subset_right]
    · intro S _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold negCov at hcna
  have hZ : (∑ x : Ω, w_base x) = Z := by
    have := hcollapse (fun _ => 1); simpa only [mul_one] using this
  have hf_eq := hcollapse f
  have hg_eq := hcollapse g
  have hfg_eq : (∑ x : Ω, w_base x * (f x.1 * g x.1)) =
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, wT T * f (T ∩ M) * g (T ∩ M) := by
    simpa only [mul_assoc] using hcollapse (fun S => f S * g S)
  rw [hZ, hf_eq, hg_eq, hfg_eq] at hcna
  exact hcna

/-- **Corollary 1 (Arbitrary-Interval Full Negative Association on `[N] \ R`)**:
Under ANY arbitrary interval report `L ≤ |T ∩ R| ≤ U` on ANY block `R`, EVERY homogeneous
Strongly Rayleigh measure `μ` of rank `d` satisfies **full Negative Association** on `[N] \ R`
for arbitrary increasing functions `f, g` on ANY disjoint `I, J ⊆ [N] \ R`! -/
theorem stronglyRayleigh_interval_full_NA {N d : ℕ} (μ : Finset (Fin N) → ℝ)
    (hSR : IsHomogeneousSR d μ)
    (R : Finset (Fin N)) (L U : ℕ)
    (I J : Finset (Fin N))
    (hIR : Disjoint I R) (hJR : Disjoint J R) (hIJ : Disjoint I J)
    (f g : Finset (Fin N) → ℝ)
    (hf : ∀ S₁ S₂, S₁ ⊆ Finset.univ \ R → S₂ ⊆ Finset.univ \ R →
      (∀ i ∈ I, i ∈ S₁ → i ∈ S₂) → f S₁ ≤ f S₂)
    (hg : ∀ S₁ S₂, S₁ ⊆ Finset.univ \ R → S₂ ⊆ Finset.univ \ R →
      (∀ j ∈ J, j ∈ S₁ → j ∈ S₂) → g S₁ ≤ g S₂) :
    let M : Finset (Fin N) := Finset.univ \ R
    let wT (T : Finset (Fin N)) : ℝ := if L ≤ (T ∩ R).card ∧ (T ∩ R).card ≤ U then μ T else 0
    let Z : ℝ := ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, wT T
    Z * (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, wT T * f (T ∩ M) * g (T ∩ M)) ≤
    (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, wT T * f (T ∩ M)) *
    (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, wT T * g (T ∩ M)) := by
  have h := stronglyRayleigh_pf2_full_NA μ hSR R (isPF2Seq_interval L U) I J hIR hJR hIJ f g hf hg
  have hrew : ∀ T : Finset (Fin N),
      μ T * (if L ≤ (T ∩ R).card ∧ (T ∩ R).card ≤ U then (1 : ℝ) else 0) =
      if L ≤ (T ∩ R).card ∧ (T ∩ R).card ≤ U then μ T else 0 := fun T => by split_ifs <;> ring
  simpa only [hrew] using h

/-- **Corollary 2 (Multi-Block / Three-Block Negative Association under Arbitrary Interval Conditioning)**:
For ANY three pairwise disjoint blocks `U₁, U₂, U₃ ⊆ [N] \ R`, ANY increasing function
`F : ℕ → ℕ → ℝ` of `(|T ∩ U₁|, |T ∩ U₂|)` and ANY increasing function `G : ℕ → ℝ` of `|T ∩ U₃|`,
`Cov(F(|T ∩ U₁|, |T ∩ U₂|), G(|T ∩ U₃|) | L ≤ |T ∩ R| ≤ U) ≤ 0`! -/
theorem stronglyRayleigh_interval_three_block_NA {N d : ℕ} (μ : Finset (Fin N) → ℝ)
    (hSR : IsHomogeneousSR d μ)
    (R U₁ U₂ U₃ : Finset (Fin N)) (L U : ℕ)
    (h1R : Disjoint U₁ R) (h2R : Disjoint U₂ R) (h3R : Disjoint U₃ R)
    (h13 : Disjoint U₁ U₃) (h23 : Disjoint U₂ U₃)
    (F : ℕ → ℕ → ℝ) (hF : ∀ a₁ a₂ b₁ b₂, a₁ ≤ a₂ → b₁ ≤ b₂ → F a₁ b₁ ≤ F a₂ b₂)
    (G : ℕ → ℝ) (hG : ∀ c₁ c₂, c₁ ≤ c₂ → G c₁ ≤ G c₂) :
    let wT (T : Finset (Fin N)) : ℝ := if L ≤ (T ∩ R).card ∧ (T ∩ R).card ≤ U then μ T else 0
    let Z : ℝ := ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, wT T
    Z * (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
        wT T * F (T ∩ U₁).card (T ∩ U₂).card * G (T ∩ U₃).card) ≤
    (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, wT T * F (T ∩ U₁).card (T ∩ U₂).card) *
    (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, wT T * G (T ∩ U₃).card) := by
  have h := stronglyRayleigh_interval_full_NA μ hSR R L U (U₁ ∪ U₂) U₃
    (Finset.disjoint_union_left.mpr ⟨h1R, h2R⟩) h3R (Finset.disjoint_union_left.mpr ⟨h13, h23⟩)
    (fun S => F (S ∩ U₁).card (S ∩ U₂).card) (fun S => G (S ∩ U₃).card)
    (fun S₁ S₂ _ _ hsub => hF _ _ _ _
      (Finset.card_le_card fun x hx => Finset.mem_inter.mpr
        ⟨hsub x (Finset.mem_union_left _ (Finset.mem_inter.mp hx).2) (Finset.mem_inter.mp hx).1,
         (Finset.mem_inter.mp hx).2⟩)
      (Finset.card_le_card fun x hx => Finset.mem_inter.mpr
        ⟨hsub x (Finset.mem_union_right _ (Finset.mem_inter.mp hx).2) (Finset.mem_inter.mp hx).1,
         (Finset.mem_inter.mp hx).2⟩))
    (fun S₁ S₂ _ _ hsub => hG _ _
      (Finset.card_le_card fun x hx => Finset.mem_inter.mpr
        ⟨hsub x (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩))
  have hU1 (T : Finset (Fin N)) : T ∩ (Finset.univ \ R) ∩ U₁ = T ∩ U₁ := by
    ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Finset.disjoint_left.mp h1R h.2⟩, h.2⟩⟩
  have hU2 (T : Finset (Fin N)) : T ∩ (Finset.univ \ R) ∩ U₂ = T ∩ U₂ := by
    ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Finset.disjoint_left.mp h2R h.2⟩, h.2⟩⟩
  have hU3 (T : Finset (Fin N)) : T ∩ (Finset.univ \ R) ∩ U₃ = T ∩ U₃ := by
    ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Finset.disjoint_left.mp h3R h.2⟩, h.2⟩⟩
  simpa only [hU1, hU2, hU3] using h

/-- **Corollary 3 (Upper-Orthant Negative Dependence on `[N] \ R` under Arbitrary Interval Conditioning)**:
For ANY nonempty subset `A ⊆ [N] \ R` and ANY interval `[L, U]`:
`Z^(|A| - 1) * P(A ⊆ T, L ≤ |T ∩ R| ≤ U) ≤ ∏_{i ∈ A} P(i ∈ T, L ≤ |T ∩ R| ≤ U)`
(exact unnormalized form of `P(A ⊆ T | L ≤ |T ∩ R| ≤ U) ≤ ∏_{i ∈ A} P(i ∈ T | L ≤ |T ∩ R| ≤ U)`!). -/
theorem stronglyRayleigh_interval_upper_orthant {N d : ℕ} (μ : Finset (Fin N) → ℝ)
    (hSR : IsHomogeneousSR d μ)
    (R A : Finset (Fin N)) (L U : ℕ) (hAR : Disjoint A R) (hAne : A.Nonempty) :
    let wT (T : Finset (Fin N)) : ℝ := if L ≤ (T ∩ R).card ∧ (T ∩ R).card ≤ U then μ T else 0
    let Z : ℝ := ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, wT T
    Z ^ (A.card - 1) *
      (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, if A ⊆ T then wT T else 0) ≤
    ∏ i ∈ A, (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, if i ∈ T then wT T else 0) := by
  intro wT Z
  have hwT_nn : ∀ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, 0 ≤ wT T := fun T hT => by
    dsimp only [wT]; split_ifs; exact hSR.1 T hT; exact le_rfl
  have hZ_nn : 0 ≤ Z := Finset.sum_nonneg hwT_nn
  induction A using Finset.induction_on with
  | empty => exact absurd hAne Finset.not_nonempty_empty
  | @insert a S ha ih =>
    have haR : a ∉ R := Finset.disjoint_left.mp hAR (Finset.mem_insert_self a S)
    have hSR_disj : Disjoint S R := Finset.disjoint_of_subset_left (Finset.subset_insert a S) hAR
    by_cases hS : S.Nonempty
    · have hih := ih hSR_disj hS
      have hna := stronglyRayleigh_interval_full_NA μ hSR R L U {a} S
        (Finset.disjoint_singleton_left.mpr haR) hSR_disj (Finset.disjoint_singleton_left.mpr ha)
        (fun B => if a ∈ B then 1 else 0) (fun B => if S ⊆ B then 1 else 0)
        (fun S₁ S₂ _ _ h => by
          by_cases h1 : a ∈ S₁
          · simp [h1, h a (Finset.mem_singleton_self a) h1]
          · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num)
        (fun S₁ S₂ _ _ h => by
          by_cases h1 : S ⊆ S₁
          · have h2 : S ⊆ S₂ := fun x hx => h x hx (h1 hx)
            simp [h1, h2]
          · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num)
      dsimp only at hna
      have h1 (T : Finset (Fin N)) : (a ∈ T ∩ (Finset.univ \ R)) ↔ a ∈ T := by
        simp [haR]
      have h2 (T : Finset (Fin N)) : (S ⊆ T ∩ (Finset.univ \ R)) ↔ S ⊆ T := by
        constructor
        · exact fun h => Finset.Subset.trans h Finset.inter_subset_left
        · exact fun h => Finset.subset_inter h (fun x hx =>
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hSR_disj hx⟩)
      have hL_eq : (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
          wT T * (if a ∈ T ∩ (Finset.univ \ R) then (1 : ℝ) else 0) *
            (if S ⊆ T ∩ (Finset.univ \ R) then (1 : ℝ) else 0)) =
          ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, if insert a S ⊆ T then wT T else 0 := by
        refine Finset.sum_congr rfl fun T _ => ?_
        simp only [h1 T, h2 T, Finset.insert_subset_iff]
        by_cases haT : a ∈ T <;> by_cases hST : S ⊆ T <;> simp [haT, hST]
      have hRa_eq : (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
          wT T * (if a ∈ T ∩ (Finset.univ \ R) then (1 : ℝ) else 0)) =
          ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, if a ∈ T then wT T else 0 :=
        Finset.sum_congr rfl fun T _ => by simp only [h1 T]; split_ifs <;> ring
      have hRS_eq : (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
          wT T * (if S ⊆ T ∩ (Finset.univ \ R) then (1 : ℝ) else 0)) =
          ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, if S ⊆ T then wT T else 0 :=
        Finset.sum_congr rfl fun T _ => by simp only [h2 T]; split_ifs <;> ring
      rw [hL_eq, hRa_eq, hRS_eq] at hna
      have hcard_eq : (insert a S).card - 1 = (S.card - 1) + 1 := by
        rw [Finset.card_insert_of_notMem ha]
        have := Finset.card_pos.mpr hS; omega
      have hPa_nn : 0 ≤ ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, if a ∈ T then wT T else 0 :=
        Finset.sum_nonneg fun T hT => by split_ifs; exact hwT_nn T hT; exact le_rfl
      rw [hcard_eq, pow_succ, Finset.prod_insert ha]
      calc Z ^ (S.card - 1) * Z * (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, if insert a S ⊆ T then wT T else 0)
          = Z ^ (S.card - 1) * (Z * (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, if insert a S ⊆ T then wT T else 0)) := by ring
        _ ≤ Z ^ (S.card - 1) * ((∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, if a ∈ T then wT T else 0) *
              (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, if S ⊆ T then wT T else 0)) :=
            mul_le_mul_of_nonneg_left hna (pow_nonneg hZ_nn _)
        _ = (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, if a ∈ T then wT T else 0) *
              (Z ^ (S.card - 1) * (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, if S ⊆ T then wT T else 0)) := by ring
        _ ≤ (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, if a ∈ T then wT T else 0) *
              ∏ i ∈ S, (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, if i ∈ T then wT T else 0) :=
            mul_le_mul_of_nonneg_left hih hPa_nn
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp

end IntervalUrns.StronglyRayleighIntervalNA
