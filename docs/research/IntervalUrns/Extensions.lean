module

public import MathlibSolutions.CompetingUrns.TiltedCountNA
public import MathlibSolutions.CompetingUrns.IntervalReportsCNA
public import research.IntervalUrns.IntervalTheorem
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace IntervalUrns.Extensions

open IntervalUrns
open scoped BigOperators

/-!
# Extensions, Generalizations, and Corollaries of Interval-Urn CNA

This module builds directly on the merged unconditional proofs of
`MathlibSolutions.CompetingUrns.TiltedCountNA.proof`,
`MathlibSolutions.CompetingUrns.IntervalReportsCNA.proof`, and
`research.IntervalUrns.IntervalTheorem` to establish:

1. **Weight constructors & closure** (constants, external fields, intervals, thresholds,
   reversed truncations, Binomial thinning likelihoods, interval support).
2. **Chan's Question 7.1**, **CNA+ (external fields)**, **soft Bayesian log-concave
   observations**, and **Binomial thinning CNA**.
3. **Antitone and mixed-monotonicity covariance** (`Cov(f, g) ≤ 0` for antitone pairs;
   `Cov(f, g) ≥ 0` for monotone-vs-antitone pairs).
4. **Multi-block product inequalities**, **Negative Upper/Lower Orthant Dependence
   (NUOD / NLOD)**, **MGF product bounds**, and **Chernoff–Markov tail bounds**.
5. **Random / log-concavely weighted total ball count CNA** and **block-sum aggregation CNA**.
6. **Poisson-ULC marginal support convexity** and a **general Monotone Likelihood-Ratio (MLR)
   stochastic monotonicity theorem** (unifying manuscript Corollary 1, upward interval-report
   shifts, external-field increases, and higher Binomial-thinning observations — without
   requiring the compared likelihoods on the perturbed urn to be log-concave).
-/

/-! ## 1. Log-Concave (`Ordered`) Weight Constructors and Support Convexity -/

lemma ordered_const (c : ℝ) : Ordered (fun _ => c) := by
  intro _ _ _; exact le_rfl

lemma ordered_mul {u v : ℕ → ℝ} (hu0 : ∀ k, 0 ≤ u k) (hv0 : ∀ k, 0 ≤ v k)
    (hu : Ordered u) (hv : Ordered v) : Ordered (fun k => u k * v k) := by
  intro i j hij
  calc u i * v i * (u (j + 1) * v (j + 1))
      = (u i * u (j + 1)) * (v i * v (j + 1)) := by ring
    _ ≤ (u (i + 1) * u j) * (v (i + 1) * v j) :=
        mul_le_mul (hu i j hij) (hv i j hij)
          (mul_nonneg (hv0 i) (hv0 (j + 1))) (mul_nonneg (hu0 (i + 1)) (hu0 j))
    _ = u (i + 1) * v (i + 1) * (u j * v j) := by ring

lemma ordered_pow (c : ℝ) : Ordered (fun k => c ^ k) := by
  intro i j _
  rw [← pow_add, ← pow_add, show i + (j + 1) = (i + 1) + j by omega]

lemma ordered_interval (a b : ℕ) :
    Ordered (fun k => if a ≤ k ∧ k ≤ b then (1 : ℝ) else 0) := by
  intro i j hij
  by_cases h1 : a ≤ i ∧ i ≤ b
  · by_cases h2 : a ≤ j + 1 ∧ j + 1 ≤ b
    · have h3 : a ≤ i + 1 ∧ i + 1 ≤ b := ⟨by omega, by omega⟩
      have h4 : a ≤ j ∧ j ≤ b := ⟨by omega, by omega⟩
      simp [h1, h2, h3, h4]
    · simp only [h2, ↓reduceIte, mul_zero]
      split_ifs <;> positivity
  · simp only [h1, ↓reduceIte, zero_mul]
    split_ifs <;> positivity

lemma ordered_lower_threshold (a : ℕ) :
    Ordered (fun k => if a ≤ k then (1 : ℝ) else 0) := by
  intro i j hij
  by_cases h1 : a ≤ i
  · have h2 : a ≤ j + 1 := by omega
    have h3 : a ≤ i + 1 := by omega
    have h4 : a ≤ j := by omega
    simp [h1, h2, h3, h4]
  · simp only [h1, ↓reduceIte, zero_mul]
    split_ifs <;> positivity

lemma ordered_upper_threshold (b : ℕ) :
    Ordered (fun k => if k ≤ b then (1 : ℝ) else 0) := by
  intro i j hij
  by_cases h2 : j + 1 ≤ b
  · have h1 : i ≤ b := by omega
    have h3 : i + 1 ≤ b := by omega
    have h4 : j ≤ b := by omega
    simp [h1, h2, h3, h4]
  · simp only [h2, ↓reduceIte, mul_zero]
    split_ifs <;> positivity

lemma ordered_singleton (c : ℕ) :
    Ordered (fun k => if k = c then (1 : ℝ) else 0) := by
  have heq : (fun k => if k = c then (1 : ℝ) else 0) =
      (fun k => if c ≤ k ∧ k ≤ c then (1 : ℝ) else 0) := by
    funext k; congr 1; exact propext (by omega)
  rw [heq]; exact ordered_interval c c

lemma ordered_restrict_interval {w : ℕ → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hw : Ordered w) (a b : ℕ) :
    Ordered (fun k => if a ≤ k ∧ k ≤ b then w k else 0) := by
  have heq : (fun k => if a ≤ k ∧ k ≤ b then w k else 0) =
      fun k => w k * (if a ≤ k ∧ k ≤ b then (1 : ℝ) else 0) := by
    funext k; split_ifs <;> ring
  rw [heq]
  exact ordered_mul hw0 (fun _ => by split_ifs <;> norm_num) hw (ordered_interval a b)

/-- Reversing and truncating a nonnegative `Ordered` sequence at `m` preserves `Ordered`. -/
lemma ordered_rev_trunc {h : ℕ → ℝ} (hh0 : ∀ k, 0 ≤ h k) (hh : Ordered h) (m : ℕ) :
    Ordered (fun k => if k ≤ m then h (m - k) else 0) := by
  intro i j hij
  by_cases hjm : j + 1 ≤ m
  · have hi : i ≤ m := by omega
    have hi1 : i + 1 ≤ m := by omega
    have hj : j ≤ m := by omega
    simp only [hi, hjm, hi1, hj, ↓reduceIte]
    have hle : m - (j + 1) ≤ m - (i + 1) := by omega
    have hstep := hh (m - (j + 1)) (m - (i + 1)) hle
    have h1 : m - (i + 1) + 1 = m - i := by omega
    have h2 : m - (j + 1) + 1 = m - j := by omega
    rw [h1, h2] at hstep
    linarith
  · simp only [hjm, ↓reduceIte, mul_zero]
    split_ifs <;> first | exact mul_nonneg (hh0 _) (hh0 _) | simp

/-- The Binomial thinning likelihood `k ↦ C(k, y) * r^y * (1 - r)^(k - y)` is `Ordered`
for any observed count `y : ℕ` and retention probability `r ∈ [0, 1]`. -/
lemma ordered_binomial_likelihood (y : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Ordered (fun k => (Nat.choose k y : ℝ) * r ^ y * (1 - r) ^ (k - y)) := by
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  intro i j hij
  by_cases hiy : i < y
  · dsimp only
    rw [Nat.choose_eq_zero_of_lt hiy]
    simp only [Nat.cast_zero, zero_mul]
    positivity
  · have hyi : y ≤ i := Nat.le_of_not_lt hiy
    have hpow : (1 - r) ^ (i - y) * (1 - r) ^ (j + 1 - y) =
        (1 - r) ^ (i + 1 - y) * (1 - r) ^ (j - y) := by
      rw [← pow_add, ← pow_add]
      congr 1; omega
    have hch : (Nat.choose i y : ℝ) * (Nat.choose (j + 1) y : ℝ) ≤
        (Nat.choose (i + 1) y : ℝ) * (Nat.choose j y : ℝ) := by
      have hnat : Nat.choose i y * Nat.choose (j + 1) y ≤
          Nat.choose (i + 1) y * Nat.choose j y := by
        have hrec (k : ℕ) (hk : y ≤ k) :
            (k + 1 - y) * Nat.choose (k + 1) y = (k + 1) * Nat.choose k y := by
          have h1 := Nat.choose_mul_factorial_mul_factorial (le_trans hk (Nat.le_succ k))
          have h2 := Nat.choose_mul_factorial_mul_factorial hk
          have hf1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
          have hf2 : (k + 1 - y).factorial = (k + 1 - y) * (k - y).factorial := by
            have heq : k + 1 - y = (k - y) + 1 := by omega
            conv_lhs => rw [heq, Nat.factorial_succ]; rw [← heq]
          have hpos : 0 < y.factorial * (k - y).factorial :=
            Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
          apply Nat.eq_of_mul_eq_mul_right hpos
          calc (k + 1 - y) * Nat.choose (k + 1) y * (y.factorial * (k - y).factorial)
              = Nat.choose (k + 1) y * y.factorial * ((k + 1 - y) * (k - y).factorial) := by ring
            _ = Nat.choose (k + 1) y * y.factorial * (k + 1 - y).factorial := by rw [← hf2]
            _ = (k + 1).factorial := h1
            _ = (k + 1) * k.factorial := hf1
            _ = (k + 1) * (Nat.choose k y * y.factorial * (k - y).factorial) := by rw [← h2]
            _ = (k + 1) * Nat.choose k y * (y.factorial * (k - y).factorial) := by ring
        have hpos : 0 < (i + 1 - y) * (j + 1 - y) :=
          Nat.mul_pos (by omega) (by omega)
        apply Nat.le_of_mul_le_mul_left _ hpos
        have hL : (i + 1 - y) * (j + 1 - y) * (Nat.choose i y * Nat.choose (j + 1) y) =
            Nat.choose i y * Nat.choose j y * ((i + 1 - y) * (j + 1)) := by
          calc _ = Nat.choose i y * (i + 1 - y) * ((j + 1 - y) * Nat.choose (j + 1) y) := by ring
            _ = Nat.choose i y * (i + 1 - y) * ((j + 1) * Nat.choose j y) := by
                rw [hrec j (by omega)]
            _ = _ := by ring
        have hR : (i + 1 - y) * (j + 1 - y) * (Nat.choose (i + 1) y * Nat.choose j y) =
            Nat.choose i y * Nat.choose j y * ((j + 1 - y) * (i + 1)) := by
          calc _ = Nat.choose j y * (j + 1 - y) * ((i + 1 - y) * Nat.choose (i + 1) y) := by ring
            _ = Nat.choose j y * (j + 1 - y) * ((i + 1) * Nat.choose i y) := by
                rw [hrec i hyi]
            _ = _ := by ring
        rw [hL, hR]
        apply Nat.mul_le_mul_left
        zify [show y ≤ i + 1 by omega, show y ≤ j + 1 by omega]
        nlinarith
      exact_mod_cast hnat
    have hcoeff : 0 ≤ r ^ y * r ^ y * ((1 - r) ^ (i + 1 - y) * (1 - r) ^ (j - y)) := by positivity
    calc ((Nat.choose i y : ℝ) * r ^ y * (1 - r) ^ (i - y)) *
          ((Nat.choose (j + 1) y : ℝ) * r ^ y * (1 - r) ^ (j + 1 - y))
        = ((Nat.choose i y : ℝ) * (Nat.choose (j + 1) y : ℝ)) *
          (r ^ y * r ^ y * ((1 - r) ^ (i - y) * (1 - r) ^ (j + 1 - y))) := by ring
      _ = ((Nat.choose i y : ℝ) * (Nat.choose (j + 1) y : ℝ)) *
          (r ^ y * r ^ y * ((1 - r) ^ (i + 1 - y) * (1 - r) ^ (j - y))) := by rw [hpow]
      _ ≤ ((Nat.choose (i + 1) y : ℝ) * (Nat.choose j y : ℝ)) *
          (r ^ y * r ^ y * ((1 - r) ^ (i + 1 - y) * (1 - r) ^ (j - y))) :=
          mul_le_mul_of_nonneg_right hch hcoeff
      _ = ((Nat.choose (i + 1) y : ℝ) * r ^ y * (1 - r) ^ (i + 1 - y)) *
          ((Nat.choose j y : ℝ) * r ^ y * (1 - r) ^ (j - y)) := by ring

/-- Any nonnegative `Ordered` sequence has contiguous interval support:
if `q k₁ > 0` and `q k₂ > 0`, then `q k > 0` for all `k₁ ≤ k ≤ k₂`. -/
lemma ordered_interval_support {q : ℕ → ℝ} (hq0 : ∀ k, 0 ≤ q k) (hq : Ordered q) :
    ∀ {k₁ k₂ k : ℕ}, 0 < q k₁ → 0 < q k₂ → k₁ ≤ k → k ≤ k₂ → 0 < q k := by
  have haux : ∀ d k₁ k₂ k, k₂ - k₁ = d → 0 < q k₁ → 0 < q k₂ → k₁ ≤ k → k ≤ k₂ → 0 < q k := by
    intro d
    induction d with
    | zero =>
      intro k₁ k₂ k hd h1 _ hle1 hle2
      have hk : k = k₁ := by omega
      rwa [hk]
    | succ d ih =>
      intro k₁ k₂ k hd h1 h2 hle1 hle2
      rcases eq_or_lt_of_le hle1 with rfl | hlt
      · exact h1
      · have hle_step : k₁ ≤ k₂ - 1 := by omega
        have hord := hq k₁ (k₂ - 1) hle_step
        have hk2_eq : k₂ - 1 + 1 = k₂ := by omega
        rw [hk2_eq] at hord
        have hpos_prod : 0 < q (k₁ + 1) * q (k₂ - 1) :=
          lt_of_lt_of_le (mul_pos h1 h2) hord
        have hpos1 : 0 < q (k₁ + 1) := by
          by_contra hle
          have h0 : q (k₁ + 1) = 0 := le_antisymm (le_of_not_gt hle) (hq0 _)
          rw [h0, zero_mul] at hpos_prod
          exact lt_irrefl 0 hpos_prod
        exact ih (k₁ + 1) k₂ k (by omega) hpos1 h2 (by omega) hle2
  intro k₁ k₂ k h1 h2 hle1 hle2
  exact haux (k₂ - k₁) k₁ k₂ k rfl h1 h2 hle1 hle2

/-! ## 2. Chan's Question 7.1, External Fields (CNA+), and Soft / Binomial Conditioning -/

/-- **Chan's Question 7.1** (unweighted generalized competing urns conditioned on monotone
interval reports on a subset `C` of urns). -/
theorem chan_question_7_1 {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (b : Fin n → ℕ → ℕ) (hb : ∀ j, Monotone (b j))
    (C I J : Finset (Fin n)) (v : Counts n) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCov (mass p (restrictBins (fun _ _ => 1) b C v))
      (f ∘ report b ∘ occupancy) (g ∘ report b ∘ occupancy) :=
  MathlibSolutions.CompetingUrns.IntervalReportsCNA.proof
    m n p hp (fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ => ordered_const 1)
    b hb C I J v hIJ f g hf hg

/-- **CNA+ (External Field Invariance)**: multiplying each urn's log-concave weight by
an arbitrary exponential tilt `c_j ^ k` (`c_j ≥ 0`) preserves interval-report CNA. -/
theorem cna_with_external_fields {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (c : Fin n → ℝ) (hc : ∀ j, 0 ≤ c j)
    (b : Fin n → ℕ → ℕ) (hb : ∀ j, Monotone (b j))
    (C I J : Finset (Fin n)) (v : Counts n) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCov (mass p (restrictBins (fun j k => w j k * (c j) ^ k) b C v))
      (f ∘ report b ∘ occupancy) (g ∘ report b ∘ occupancy) :=
  MathlibSolutions.CompetingUrns.IntervalReportsCNA.proof
    m n p hp (fun j k => w j k * (c j) ^ k)
    (fun j k => mul_nonneg (hw0 j k) (pow_nonneg (hc j) k))
    (fun j => ordered_mul (hw0 j) (fun k => pow_nonneg (hc j) k) (hw j) (ordered_pow (c j)))
    b hb C I J v hIJ f g hf hg

/-- **Soft Bayesian Conditioning CNA**: conditioning on arbitrary product `Ordered`
likelihoods `ℓ_j(B_j)` on an observed set `C` preserves negative association of the full
occupancy vector `(B_1, ..., B_n)`. -/
theorem soft_observation_cna {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (C : Finset (Fin n)) (ℓ : Fin n → ℕ → ℝ)
    (hℓ0 : ∀ j ∈ C, ∀ k, 0 ≤ ℓ j k) (hℓ : ∀ j ∈ C, Ordered (ℓ j))
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCov (mass p (fun j k => if j ∈ C then w j k * ℓ j k else w j k))
      (f ∘ occupancy) (g ∘ occupancy) := by
  refine MathlibSolutions.CompetingUrns.TiltedCountNA.proof m n p hp
    (fun j k => if j ∈ C then w j k * ℓ j k else w j k) ?_ ?_ I J hIJ f g hf hg
  · intro j k; split_ifs with hj
    · exact mul_nonneg (hw0 j k) (hℓ0 j hj k)
    · exact hw0 j k
  · intro j
    by_cases hj : j ∈ C
    · simpa only [hj, ↓reduceIte] using ordered_mul (hw0 j) (hℓ0 j hj) (hw j) (hℓ j hj)
    · simpa only [hj, ↓reduceIte] using hw j

/-- **Binomial Thinning CNA**: observing independent thinned counts `Y_j = y_j` where
`Y_j ~ Bin(B_j, r_j)` (`r_j ∈ [0, 1]`) for `j ∈ C` preserves negative association of the
entire occupancy vector `(B_1, ..., B_n)`. -/
theorem binomial_thinning_cna {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (C : Finset (Fin n)) (y : Fin n → ℕ) (r : Fin n → ℝ)
    (hr0 : ∀ j ∈ C, 0 ≤ r j) (hr1 : ∀ j ∈ C, r j ≤ 1)
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCov (mass p (fun j k =>
      if j ∈ C then w j k * ((Nat.choose k (y j) : ℝ) * (r j) ^ (y j) * (1 - r j) ^ (k - y j))
      else w j k))
      (f ∘ occupancy) (g ∘ occupancy) :=
  soft_observation_cna p hp w hw0 hw C
    (fun j k => (Nat.choose k (y j) : ℝ) * (r j) ^ (y j) * (1 - r j) ^ (k - y j))
    (fun j hj k => by
      have h0 := hr0 j hj
      have h1 : 0 ≤ 1 - r j := sub_nonneg.mpr (hr1 j hj)
      positivity)
    (fun j hj => ordered_binomial_likelihood (y j) (r j) (hr0 j hj) (hr1 j hj))
    I J hIJ f g hf hg

/-! ## 3. Antitone and Mixed-Monotonicity Covariance -/

/-- A decreasing (antitone) test depending only on coordinates in `I`. -/
def localAntitone {n : ℕ} (I : Finset (Fin n)) (f : Counts n → ℝ) : Prop :=
  Antitone f ∧ ∀ x y, (∀ j ∈ I, x j = y j) → f x = f y

lemma localTest_neg {n : ℕ} {I : Finset (Fin n)} {f : Counts n → ℝ}
    (hf : localAntitone I f) : localTest I (fun x => -f x) :=
  ⟨fun _ _ h => neg_le_neg (hf.1 h), fun x y h => congrArg Neg.neg (hf.2 x y h)⟩

/-- **Antitone Negative Association**: decreasing tests on disjoint urn sets are
negatively correlated. -/
theorem tiltedCountNA_antitone {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localAntitone I f) (hg : localAntitone J g) :
    negCov (mass p w) (f ∘ occupancy) (g ∘ occupancy) := by
  have h := MathlibSolutions.CompetingUrns.TiltedCountNA.proof m n p hp w hw0 hw
    I J hIJ (fun x => -f x) (fun x => -g x) (localTest_neg hf) (localTest_neg hg)
  unfold negCov at h ⊢
  simp only [Function.comp_apply, mul_neg, neg_mul, neg_neg, Finset.sum_neg_distrib] at h
  exact h

/-- **Mixed-Monotonicity Positive Correlation**: an increasing test on `I` and a decreasing
test on disjoint `J` are positively correlated. -/
theorem tiltedCount_posCov_monotone_antitone {m n : ℕ} (p : Fin m → Fin n → ℝ)
    (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localAntitone J g) :
    (∑ a, mass p w a * f (occupancy a)) * (∑ a, mass p w a * g (occupancy a)) ≤
      (∑ a, mass p w a) * (∑ a, mass p w a * (f (occupancy a) * g (occupancy a))) := by
  have h := MathlibSolutions.CompetingUrns.TiltedCountNA.proof m n p hp w hw0 hw
    I J hIJ f (fun x => -g x) hf (localTest_neg hg)
  unfold negCov at h
  simp only [Function.comp_apply, mul_neg, Finset.sum_neg_distrib] at h
  linarith

/-! ## 4. Multi-Block Product Inequalities, NUOD / NLOD, MGF Bounds & Chernoff Tails -/

lemma mass_nonneg {m n : ℕ} {p : Fin m → Fin n → ℝ} (hp : ∀ u j, 0 ≤ p u j)
    {w : Fin n → ℕ → ℝ} (hw0 : ∀ j k, 0 ≤ w j k) (a : Fin m → Fin n) :
    0 ≤ mass p w a := by
  unfold mass
  exact mul_nonneg (Finset.prod_nonneg fun u _ => hp u _) (Finset.prod_nonneg fun j _ => hw0 j _)

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa (hfg a (Finset.mem_insert_self a s))
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hfs hga

/-- **Multi-Block Product Inequality (Monotone)**: for `r + 1` pairwise disjoint urn blocks
and nonnegative increasing local tests `f_0, ..., f_r`,
`Z^r * ∑ μ * ∏ f_t ≤ ∏ (∑ μ * f_t)`. -/
theorem multi_block_prod_le {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j)) :
    ∀ (r : ℕ) (I : Fin (r + 1) → Finset (Fin n)),
      Pairwise (fun s t => Disjoint (I s) (I t)) →
      ∀ (f : Fin (r + 1) → Counts n → ℝ),
        (∀ t, localTest (I t) (f t)) → (∀ t x, 0 ≤ f t x) →
        (∑ a, mass p w a) ^ r * (∑ a, mass p w a * ∏ t, f t (occupancy a)) ≤
          ∏ t, ∑ a, mass p w a * f t (occupancy a) := by
  intro r
  induction r with
  | zero =>
    intro I _ f _ _
    simp
  | succ r ih =>
    intro I hdisj f hf hf0
    let I' : Fin (r + 1) → Finset (Fin n) := fun t => I t.succ
    let f' : Fin (r + 1) → Counts n → ℝ := fun t => f t.succ
    have hdisj' : Pairwise (fun s t => Disjoint (I' s) (I' t)) := fun s t hst =>
      hdisj (Fin.succ_injective _ |>.ne hst)
    have hih := ih I' hdisj' f' (fun t => hf t.succ) (fun t x => hf0 t.succ x)
    let U : Finset (Fin n) := Finset.univ.biUnion I'
    let g : Counts n → ℝ := fun x => ∏ t : Fin (r + 1), f' t x
    have hdisj0 : Disjoint (I 0) U := by
      rw [Finset.disjoint_biUnion_right]
      intro t _
      exact hdisj (Fin.succ_ne_zero t).symm
    have hg_test : localTest U g := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        dsimp only [g]
        exact prod_le_prod_of_nonneg Finset.univ (fun t _ => hf0 t.succ x) (fun t _ => (hf t.succ).1 hxy)
      · intro x y hxy
        apply Finset.prod_congr rfl; intro t _
        exact (hf t.succ).2 x y fun j hj => hxy j (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hj⟩)
    have hna := MathlibSolutions.CompetingUrns.TiltedCountNA.proof m n p hp w hw0 hw
      (I 0) U hdisj0 (f 0) g (hf 0) hg_test
    unfold negCov at hna
    simp only [Function.comp_apply, g] at hna
    have hZ : 0 ≤ ∑ a, mass p w a := Finset.sum_nonneg fun a _ => mass_nonneg hp hw0 a
    have hF0 : 0 ≤ ∑ a, mass p w a * f 0 (occupancy a) :=
      Finset.sum_nonneg fun a _ => mul_nonneg (mass_nonneg hp hw0 a) (hf0 0 _)
    have hstep1 :
        (∑ a, mass p w a) ^ (r + 1) * (∑ a, mass p w a * ∏ t, f t (occupancy a)) ≤
        (∑ a, mass p w a) ^ r * ((∑ a, mass p w a * f 0 (occupancy a)) *
          (∑ a, mass p w a * ∏ t : Fin (r + 1), f' t (occupancy a))) := by
      have hprod_split : ∀ a : Fin m → Fin n, (∏ t : Fin (r + 2), f t (occupancy a)) =
          f 0 (occupancy a) * ∏ t : Fin (r + 1), f' t (occupancy a) :=
        fun a => Fin.prod_univ_succ (fun t => f t (occupancy a))
      simp_rw [hprod_split]
      calc (∑ a, mass p w a) ^ (r + 1) *
            (∑ a, mass p w a * (f 0 (occupancy a) * ∏ t : Fin (r + 1), f' t (occupancy a)))
          = (∑ a, mass p w a) ^ r *
            ((∑ a, mass p w a) *
              (∑ a, mass p w a * (f 0 (occupancy a) * ∏ t : Fin (r + 1), f' t (occupancy a)))) := by
              rw [pow_succ]; ring
        _ ≤ (∑ a, mass p w a) ^ r *
            ((∑ a, mass p w a * f 0 (occupancy a)) *
              (∑ a, mass p w a * ∏ t : Fin (r + 1), f' t (occupancy a))) :=
              mul_le_mul_of_nonneg_left hna (pow_nonneg hZ r)
    calc (∑ a, mass p w a) ^ (r + 1) * (∑ a, mass p w a * ∏ t, f t (occupancy a))
        ≤ (∑ a, mass p w a) ^ r * ((∑ a, mass p w a * f 0 (occupancy a)) *
            (∑ a, mass p w a * ∏ t : Fin (r + 1), f' t (occupancy a))) := hstep1
      _ = (∑ a, mass p w a * f 0 (occupancy a)) *
            ((∑ a, mass p w a) ^ r * (∑ a, mass p w a * ∏ t : Fin (r + 1), f' t (occupancy a))) := by
            ring
      _ ≤ (∑ a, mass p w a * f 0 (occupancy a)) *
            (∏ t : Fin (r + 1), ∑ a, mass p w a * f' t (occupancy a)) :=
            mul_le_mul_of_nonneg_left hih hF0
      _ = ∏ t : Fin (r + 2), ∑ a, mass p w a * f t (occupancy a) :=
            (Fin.prod_univ_succ (fun t => ∑ a, mass p w a * f t (occupancy a))).symm

/-- **Multi-Block Product Inequality (Antitone)**: for `r + 1` pairwise disjoint urn blocks
and nonnegative decreasing local tests `f_0, ..., f_r`,
`Z^r * ∑ μ * ∏ f_t ≤ ∏ (∑ μ * f_t)`. -/
theorem multi_block_antitone_prod_le {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j)) :
    ∀ (r : ℕ) (I : Fin (r + 1) → Finset (Fin n)),
      Pairwise (fun s t => Disjoint (I s) (I t)) →
      ∀ (f : Fin (r + 1) → Counts n → ℝ),
        (∀ t, localAntitone (I t) (f t)) → (∀ t x, 0 ≤ f t x) →
        (∑ a, mass p w a) ^ r * (∑ a, mass p w a * ∏ t, f t (occupancy a)) ≤
          ∏ t, ∑ a, mass p w a * f t (occupancy a) := by
  intro r
  induction r with
  | zero =>
    intro I _ f _ _
    simp
  | succ r ih =>
    intro I hdisj f hf hf0
    let I' : Fin (r + 1) → Finset (Fin n) := fun t => I t.succ
    let f' : Fin (r + 1) → Counts n → ℝ := fun t => f t.succ
    have hdisj' : Pairwise (fun s t => Disjoint (I' s) (I' t)) := fun s t hst =>
      hdisj (Fin.succ_injective _ |>.ne hst)
    have hih := ih I' hdisj' f' (fun t => hf t.succ) (fun t x => hf0 t.succ x)
    let U : Finset (Fin n) := Finset.univ.biUnion I'
    let g : Counts n → ℝ := fun x => ∏ t : Fin (r + 1), f' t x
    have hdisj0 : Disjoint (I 0) U := by
      rw [Finset.disjoint_biUnion_right]
      intro t _
      exact hdisj (Fin.succ_ne_zero t).symm
    have hg_anti : localAntitone U g := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        dsimp only [g]
        exact prod_le_prod_of_nonneg Finset.univ (fun t _ => hf0 t.succ y) (fun t _ => (hf t.succ).1 hxy)
      · intro x y hxy
        apply Finset.prod_congr rfl; intro t _
        exact (hf t.succ).2 x y fun j hj => hxy j (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hj⟩)
    have hna := tiltedCountNA_antitone p hp w hw0 hw
      (I 0) U hdisj0 (f 0) g (hf 0) hg_anti
    unfold negCov at hna
    simp only [Function.comp_apply, g] at hna
    have hZ : 0 ≤ ∑ a, mass p w a := Finset.sum_nonneg fun a _ => mass_nonneg hp hw0 a
    have hF0 : 0 ≤ ∑ a, mass p w a * f 0 (occupancy a) :=
      Finset.sum_nonneg fun a _ => mul_nonneg (mass_nonneg hp hw0 a) (hf0 0 _)
    have hstep1 :
        (∑ a, mass p w a) ^ (r + 1) * (∑ a, mass p w a * ∏ t, f t (occupancy a)) ≤
        (∑ a, mass p w a) ^ r * ((∑ a, mass p w a * f 0 (occupancy a)) *
          (∑ a, mass p w a * ∏ t : Fin (r + 1), f' t (occupancy a))) := by
      have hprod_split : ∀ a : Fin m → Fin n, (∏ t : Fin (r + 2), f t (occupancy a)) =
          f 0 (occupancy a) * ∏ t : Fin (r + 1), f' t (occupancy a) :=
        fun a => Fin.prod_univ_succ (fun t => f t (occupancy a))
      simp_rw [hprod_split]
      calc (∑ a, mass p w a) ^ (r + 1) *
            (∑ a, mass p w a * (f 0 (occupancy a) * ∏ t : Fin (r + 1), f' t (occupancy a)))
          = (∑ a, mass p w a) ^ r *
            ((∑ a, mass p w a) *
              (∑ a, mass p w a * (f 0 (occupancy a) * ∏ t : Fin (r + 1), f' t (occupancy a)))) := by
              rw [pow_succ]; ring
        _ ≤ (∑ a, mass p w a) ^ r *
            ((∑ a, mass p w a * f 0 (occupancy a)) *
              (∑ a, mass p w a * ∏ t : Fin (r + 1), f' t (occupancy a))) :=
              mul_le_mul_of_nonneg_left hna (pow_nonneg hZ r)
    calc (∑ a, mass p w a) ^ (r + 1) * (∑ a, mass p w a * ∏ t, f t (occupancy a))
        ≤ (∑ a, mass p w a) ^ r * ((∑ a, mass p w a * f 0 (occupancy a)) *
            (∑ a, mass p w a * ∏ t : Fin (r + 1), f' t (occupancy a))) := hstep1
      _ = (∑ a, mass p w a * f 0 (occupancy a)) *
            ((∑ a, mass p w a) ^ r * (∑ a, mass p w a * ∏ t : Fin (r + 1), f' t (occupancy a))) := by
            ring
      _ ≤ (∑ a, mass p w a * f 0 (occupancy a)) *
            (∏ t : Fin (r + 1), ∑ a, mass p w a * f' t (occupancy a)) :=
            mul_le_mul_of_nonneg_left hih hF0
      _ = ∏ t : Fin (r + 2), ∑ a, mass p w a * f t (occupancy a) :=
            (Fin.prod_univ_succ (fun t => ∑ a, mass p w a * f t (occupancy a))).symm

/-- Helper converting a nonempty `Finset (Fin n)` into a `Fin (r + 1)` indexing of singletons. -/
private lemma prod_finset_monotone_le {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (S : Finset (Fin n)) (hS : S.Nonempty)
    (φ : Fin n → ℕ → ℝ) (hφ_mono : ∀ j ∈ S, Monotone (φ j)) (hφ0 : ∀ j ∈ S, ∀ k, 0 ≤ φ j k) :
    (∑ a, mass p w a) ^ (S.card - 1) * (∑ a, mass p w a * ∏ j ∈ S, φ j (occupancy a j)) ≤
      ∏ j ∈ S, ∑ a, mass p w a * φ j (occupancy a j) := by
  classical
  have hcard : 0 < S.card := Finset.card_pos.mpr hS
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hcard)
  let e : Fin (r + 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hr])).symm
  have hsub : S.card - 1 = r := by omega
  rw [hsub]
  have hprod_eq (g : Fin n → ℝ) : (∏ j ∈ S, g j) = ∏ t : Fin (r + 1), g (e t).1 := by
    rw [← Finset.prod_coe_sort S g]
    exact (Equiv.prod_comp e (fun x : S => g x.1)).symm
  simp_rw [hprod_eq]
  refine multi_block_prod_le p hp w hw0 hw r (fun t => {(e t).1}) ?_
    (fun t x => φ (e t).1 (x (e t).1)) ?_ (fun t x => hφ0 (e t).1 (e t).2 _)
  · intro s t hst
    rw [Finset.disjoint_singleton]
    intro h
    exact hst (e.injective (Subtype.ext h))
  · intro t
    refine ⟨fun x y hxy => hφ_mono (e t).1 (e t).2 (hxy (e t).1), ?_⟩
    intro x y hxy
    dsimp only
    rw [hxy (e t).1 (Finset.mem_singleton_self _)]

private lemma prod_finset_antitone_le {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (S : Finset (Fin n)) (hS : S.Nonempty)
    (φ : Fin n → ℕ → ℝ) (hφ_anti : ∀ j ∈ S, Antitone (φ j)) (hφ0 : ∀ j ∈ S, ∀ k, 0 ≤ φ j k) :
    (∑ a, mass p w a) ^ (S.card - 1) * (∑ a, mass p w a * ∏ j ∈ S, φ j (occupancy a j)) ≤
      ∏ j ∈ S, ∑ a, mass p w a * φ j (occupancy a j) := by
  classical
  have hcard : 0 < S.card := Finset.card_pos.mpr hS
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hcard)
  let e : Fin (r + 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hr])).symm
  have hsub : S.card - 1 = r := by omega
  rw [hsub]
  have hprod_eq (g : Fin n → ℝ) : (∏ j ∈ S, g j) = ∏ t : Fin (r + 1), g (e t).1 := by
    rw [← Finset.prod_coe_sort S g]
    exact (Equiv.prod_comp e (fun x : S => g x.1)).symm
  simp_rw [hprod_eq]
  refine multi_block_antitone_prod_le p hp w hw0 hw r (fun t => {(e t).1}) ?_
    (fun t x => φ (e t).1 (x (e t).1)) ?_ (fun t x => hφ0 (e t).1 (e t).2 _)
  · intro s t hst
    rw [Finset.disjoint_singleton]
    intro h
    exact hst (e.injective (Subtype.ext h))
  · intro t
    refine ⟨fun x y hxy => hφ_anti (e t).1 (e t).2 (hxy (e t).1), ?_⟩
    intro x y hxy
    dsimp only
    rw [hxy (e t).1 (Finset.mem_singleton_self _)]

/-- **Negative Upper Orthant Dependence (NUOD)** for any log-concavely tilted competing urns law. -/
theorem upper_orthant_le {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (S : Finset (Fin n)) (hS : S.Nonempty) (t : Fin n → ℕ) :
    (∑ a, mass p w a) ^ (S.card - 1) *
      (∑ a, mass p w a * ∏ j ∈ S, if t j ≤ occupancy a j then (1 : ℝ) else 0) ≤
      ∏ j ∈ S, ∑ a, mass p w a * (if t j ≤ occupancy a j then (1 : ℝ) else 0) :=
  prod_finset_monotone_le p hp w hw0 hw S hS
    (fun j k => if t j ≤ k then (1 : ℝ) else 0)
    (fun j _ k₁ k₂ hk => by dsimp only; split_ifs <;> linarith)
    (fun _ _ _ => by split_ifs <;> norm_num)

/-- **Negative Lower Orthant Dependence (NLOD)** for any log-concavely tilted competing urns law. -/
theorem lower_orthant_le {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (S : Finset (Fin n)) (hS : S.Nonempty) (t : Fin n → ℕ) :
    (∑ a, mass p w a) ^ (S.card - 1) *
      (∑ a, mass p w a * ∏ j ∈ S, if occupancy a j ≤ t j then (1 : ℝ) else 0) ≤
      ∏ j ∈ S, ∑ a, mass p w a * (if occupancy a j ≤ t j then (1 : ℝ) else 0) :=
  prod_finset_antitone_le p hp w hw0 hw S hS
    (fun j k => if k ≤ t j then (1 : ℝ) else 0)
    (fun j _ k₁ k₂ hk => by dsimp only; split_ifs <;> linarith)
    (fun _ _ _ => by split_ifs <;> norm_num)

/-- **MGF Product Bound (Sub-Independence)**: for any nonempty urn subset `S`, any monotone
functions `φ_j`, and ANY real parameter `θ : ℝ` (both positive and negative!),
`Z^(|S|-1) * E[exp(θ ∑_{j ∈ S} φ_j(B_j))] ≤ ∏_{j ∈ S} E[exp(θ φ_j(B_j))]`. -/
theorem mgf_sum_le_prod {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (S : Finset (Fin n)) (hS : S.Nonempty)
    (φ : Fin n → ℕ → ℝ) (hφ : ∀ j ∈ S, Monotone (φ j)) (θ : ℝ) :
    (∑ a, mass p w a) ^ (S.card - 1) *
      (∑ a, mass p w a * Real.exp (θ * ∑ j ∈ S, φ j (occupancy a j))) ≤
      ∏ j ∈ S, ∑ a, mass p w a * Real.exp (θ * φ j (occupancy a j)) := by
  have hexp_eq (a : Fin m → Fin n) :
      Real.exp (θ * ∑ j ∈ S, φ j (occupancy a j)) =
      ∏ j ∈ S, Real.exp (θ * φ j (occupancy a j)) := by
    rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [hexp_eq]
  rcases le_total 0 θ with hθ | hθ
  · exact prod_finset_monotone_le p hp w hw0 hw S hS
      (fun j k => Real.exp (θ * φ j k))
      (fun j hj k₁ k₂ hk => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hφ j hj hk) hθ))
      (fun _ _ _ => (Real.exp_pos _).le)
  · exact prod_finset_antitone_le p hp w hw0 hw S hS
      (fun j k => Real.exp (θ * φ j k))
      (fun j hj k₁ k₂ hk => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hφ j hj hk) hθ))
      (fun _ _ _ => (Real.exp_pos _).le)

/-- **Chernoff–Markov Upper Tail Bound** for any sum of monotone urn statistics under
log-concave tilting (including interval conditioning). -/
theorem chernoff_upper_tail {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (S : Finset (Fin n)) (hS : S.Nonempty)
    (φ : Fin n → ℕ → ℝ) (hφ : ∀ j ∈ S, Monotone (φ j))
    (θ : ℝ) (hθ : 0 ≤ θ) (c : ℝ) :
    Real.exp (θ * c) * (∑ a, mass p w a) ^ (S.card - 1) *
      (∑ a, if c ≤ ∑ j ∈ S, φ j (occupancy a j) then mass p w a else 0) ≤
      ∏ j ∈ S, ∑ a, mass p w a * Real.exp (θ * φ j (occupancy a j)) := by
  have hZ : 0 ≤ ∑ a, mass p w a := Finset.sum_nonneg fun a _ => mass_nonneg hp hw0 a
  have hmarkov :
      Real.exp (θ * c) * (∑ a, if c ≤ ∑ j ∈ S, φ j (occupancy a j) then mass p w a else 0) ≤
      ∑ a, mass p w a * Real.exp (θ * ∑ j ∈ S, φ j (occupancy a j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro a _
    have hm := mass_nonneg hp hw0 a
    split_ifs with hc
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc hθ)) hm
    · rw [mul_zero]
      exact mul_nonneg hm (Real.exp_pos _).le
  calc Real.exp (θ * c) * (∑ a, mass p w a) ^ (S.card - 1) *
        (∑ a, if c ≤ ∑ j ∈ S, φ j (occupancy a j) then mass p w a else 0)
      = (∑ a, mass p w a) ^ (S.card - 1) *
        (Real.exp (θ * c) * (∑ a, if c ≤ ∑ j ∈ S, φ j (occupancy a j) then mass p w a else 0)) := by
        ring
    _ ≤ (∑ a, mass p w a) ^ (S.card - 1) *
        (∑ a, mass p w a * Real.exp (θ * ∑ j ∈ S, φ j (occupancy a j))) :=
        mul_le_mul_of_nonneg_left hmarkov (pow_nonneg hZ _)
    _ ≤ ∏ j ∈ S, ∑ a, mass p w a * Real.exp (θ * φ j (occupancy a j)) :=
        mgf_sum_le_prod p hp w hw0 hw S hS φ hφ θ

/-- **Chernoff–Markov Lower Tail Bound** for any sum of monotone urn statistics (`θ ≤ 0`). -/
theorem chernoff_lower_tail {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (S : Finset (Fin n)) (hS : S.Nonempty)
    (φ : Fin n → ℕ → ℝ) (hφ : ∀ j ∈ S, Monotone (φ j))
    (θ : ℝ) (hθ : θ ≤ 0) (c : ℝ) :
    Real.exp (θ * c) * (∑ a, mass p w a) ^ (S.card - 1) *
      (∑ a, if ∑ j ∈ S, φ j (occupancy a j) ≤ c then mass p w a else 0) ≤
      ∏ j ∈ S, ∑ a, mass p w a * Real.exp (θ * φ j (occupancy a j)) := by
  have hZ : 0 ≤ ∑ a, mass p w a := Finset.sum_nonneg fun a _ => mass_nonneg hp hw0 a
  have hmarkov :
      Real.exp (θ * c) * (∑ a, if ∑ j ∈ S, φ j (occupancy a j) ≤ c then mass p w a else 0) ≤
      ∑ a, mass p w a * Real.exp (θ * ∑ j ∈ S, φ j (occupancy a j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro a _
    have hm := mass_nonneg hp hw0 a
    split_ifs with hc
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hc hθ)) hm
    · rw [mul_zero]
      exact mul_nonneg hm (Real.exp_pos _).le
  calc Real.exp (θ * c) * (∑ a, mass p w a) ^ (S.card - 1) *
        (∑ a, if ∑ j ∈ S, φ j (occupancy a j) ≤ c then mass p w a else 0)
      = (∑ a, mass p w a) ^ (S.card - 1) *
        (Real.exp (θ * c) * (∑ a, if ∑ j ∈ S, φ j (occupancy a j) ≤ c then mass p w a else 0)) := by
        ring
    _ ≤ (∑ a, mass p w a) ^ (S.card - 1) *
        (∑ a, mass p w a * Real.exp (θ * ∑ j ∈ S, φ j (occupancy a j))) :=
        mul_le_mul_of_nonneg_left hmarkov (pow_nonneg hZ _)
    _ ≤ ∏ j ∈ S, ∑ a, mass p w a * Real.exp (θ * φ j (occupancy a j)) :=
        mgf_sum_le_prod p hp w hw0 hw S hS φ hφ θ

/-! ## 5. Structural Generalizations: Random Ball Count & Block-Sum Aggregation -/

/-- Occupancy vector for partial ball assignments `a : Fin m → Option (Fin n)` where
`a u = none` means ball `u` is dropped/absent. -/
def partialOccupancy {m n : ℕ} (a : Fin m → Option (Fin n)) : Counts n :=
  fun j => (Finset.univ.filter fun u => a u = some j).card

/-- Total number of active (placed) balls in a partial assignment `a : Fin m → Option (Fin n)`. -/
def activeBalls {m n : ℕ} (a : Fin m → Option (Fin n)) : ℕ :=
  (Finset.univ.filter fun u => (a u).isSome).card

/-- Mass of a partial assignment where ball `u` is dropped with weight `q u` or placed in
urn `j` with weight `p u j`, urn counts are weighted by `w`, and the total active ball count
`activeBalls a` is weighted by `h`. -/
def randomBallMass {m n : ℕ} (p : Fin m → Fin n → ℝ) (q : Fin m → ℝ)
    (w : Fin n → ℕ → ℝ) (h : ℕ → ℝ) (a : Fin m → Option (Fin n)) : ℝ :=
  (∏ u, match a u with | some j => p u j | none => q u) *
    (∏ j, w j (partialOccupancy a j)) * h (activeBalls a)

/-- **Random / Log-Concave Total Ball Count CNA**: if balls are independently placed or
dropped and the total number of placed balls is weighted by ANY nonnegative `Ordered`
sequence `h` (e.g., conditioning `activeBalls ∈ [L, U]`), the occupancy counts are still
negatively associated under arbitrary product `Ordered` urn tilts! -/
theorem random_ball_count_cna {m n : ℕ}
    (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (q : Fin m → ℝ) (hq : ∀ u, 0 ≤ q u)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (h : ℕ → ℝ) (hh0 : ∀ k, 0 ≤ h k) (hh : Ordered h)
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCov (randomBallMass p q w h) (f ∘ partialOccupancy) (g ∘ partialOccupancy) := by
  classical
  -- Biject `Option (Fin n)` with `Fin (n + 1)` by sending `some j ↦ j.castSucc`, `none ↦ Fin.last n`.
  let eOpt : Option (Fin n) ≃ Fin (n + 1) :=
    { toFun := fun o => match o with | some j => j.castSucc | none => Fin.last n
      invFun := fun k => Fin.lastCases none some k
      left_inv := fun o => by cases o <;> simp
      right_inv := fun k => by refine Fin.lastCases ?_ ?_ k <;> simp }
  let eAssign : (Fin m → Option (Fin n)) ≃ (Fin m → Fin (n + 1)) :=
    Equiv.piCongrRight (fun _ => eOpt)
  let p' : Fin m → Fin (n + 1) → ℝ := fun u k =>
    Fin.lastCases (q u) (fun j => p u j) k
  let w' : Fin (n + 1) → ℕ → ℝ := fun k r =>
    Fin.lastCases (if r ≤ m then h (m - r) else 0) (fun j => w j r) k
  have hp' : ∀ u k, 0 ≤ p' u k := fun u k => by
    refine Fin.lastCases ?_ ?_ k
    · simpa [p'] using hq u
    · intro j; simpa [p'] using hp u j
  have hw'0 : ∀ k r, 0 ≤ w' k r := fun k r => by
    refine Fin.lastCases ?_ ?_ k
    · simp only [w', Fin.lastCases_last]; split_ifs <;> [exact hh0 _; exact le_rfl]
    · intro j; simpa [w'] using hw0 j r
  have hw' : ∀ k, Ordered (w' k) := fun k => by
    refine Fin.lastCases ?_ ?_ k
    · simpa [w'] using ordered_rev_trunc hh0 hh m
    · intro j; simpa [w'] using hw j
  let I' : Finset (Fin (n + 1)) := I.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩
  let J' : Finset (Fin (n + 1)) := J.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩
  have hIJ' : Disjoint I' J' := Finset.disjoint_map _ |>.mpr hIJ
  let proj : Counts (n + 1) → Counts n := fun x j => x j.castSucc
  have hf' : localTest I' (f ∘ proj) := by
    refine ⟨fun x y hxy => hf.1 (fun j => hxy j.castSucc), fun x y hxy => ?_⟩
    exact hf.2 (proj x) (proj y) fun j hj => hxy j.castSucc (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
  have hg' : localTest J' (g ∘ proj) := by
    refine ⟨fun x y hxy => hg.1 (fun j => hxy j.castSucc), fun x y hxy => ?_⟩
    exact hg.2 (proj x) (proj y) fun j hj => hxy j.castSucc (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
  have hna := MathlibSolutions.CompetingUrns.TiltedCountNA.proof m (n + 1) p' hp' w' hw'0 hw'
    I' J' hIJ' (f ∘ proj) (g ∘ proj) hf' hg'
  have hocc_cast (a : Fin m → Option (Fin n)) (j : Fin n) :
      occupancy (eAssign a) j.castSucc = partialOccupancy a j := by
    unfold occupancy partialOccupancy
    congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change eOpt (a u) = j.castSucc ↔ a u = some j
    cases h_au : a u with
    | none =>
      change Fin.last n = j.castSucc ↔ none = some j
      simp [(Fin.castSucc_ne_last j).symm]
    | some j' =>
      change j'.castSucc = j.castSucc ↔ some j' = some j
      simp [Fin.castSucc_inj]
  have hocc_last (a : Fin m → Option (Fin n)) :
      occupancy (eAssign a) (Fin.last n) = m - activeBalls a := by
    have hsplit : (Finset.univ.filter fun u : Fin m => eAssign a u = Fin.last n).card +
        (Finset.univ.filter fun u : Fin m => (a u).isSome).card = m := by
      rw [← Finset.card_union_of_disjoint]
      · have hunion : (Finset.univ.filter fun u : Fin m => eAssign a u = Fin.last n) ∪
            (Finset.univ.filter fun u : Fin m => (a u).isSome) = Finset.univ := by
          ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          change eOpt (a u) = Fin.last n ∨ (a u).isSome = true
          cases a u with
          | none => left; rfl
          | some _ => right; rfl
        rw [hunion, Finset.card_univ, Fintype.card_fin]
      · exact Finset.disjoint_left.mpr fun u h1 h2 => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          change eOpt (a u) = Fin.last n at h1
          cases ha : a u with
          | none => rw [ha] at h2; cases h2
          | some j =>
            rw [ha] at h1
            exact Fin.castSucc_ne_last j h1
    change (Finset.univ.filter fun u : Fin m => eAssign a u = Fin.last n).card = m - activeBalls a
    unfold activeBalls; omega
  have hmass_eq (a : Fin m → Option (Fin n)) :
      mass p' w' (eAssign a) = randomBallMass p q w h a := by
    unfold mass randomBallMass
    have hp_prod : (∏ u, p' u (eAssign a u)) =
        ∏ u, match a u with | some j => p u j | none => q u := by
      apply Finset.prod_congr rfl; intro u _
      change p' u (eOpt (a u)) = _
      cases a u with
      | none => simp [eOpt, p']
      | some j => simp [eOpt, p']
    have hw_prod : (∏ k : Fin (n + 1), w' k (occupancy (eAssign a) k)) =
        (∏ j : Fin n, w j (partialOccupancy a j)) * h (activeBalls a) := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · apply Finset.prod_congr rfl; intro j _
        simp only [w', Fin.lastCases_castSucc, hocc_cast]
      · simp only [w', Fin.lastCases_last, hocc_last]
        have hle : m - activeBalls a ≤ m := Nat.sub_le _ _
        have hact_le : activeBalls a ≤ m := by
          simpa [activeBalls] using Finset.card_le_univ (Finset.univ.filter fun u : Fin m => (a u).isSome)
        have hsub : m - (m - activeBalls a) = activeBalls a := by omega
        simp only [hle, ↓reduceIte, hsub]
    rw [hp_prod, hw_prod]; ring
  have hproj (a : Fin m → Option (Fin n)) : proj (occupancy (eAssign a)) = partialOccupancy a :=
    funext (hocc_cast a)
  unfold negCov at hna ⊢
  rw [← Equiv.sum_comp eAssign, ← Equiv.sum_comp eAssign,
      ← Equiv.sum_comp eAssign, ← Equiv.sum_comp eAssign] at hna
  simpa only [Function.comp_apply, hmass_eq, hproj] using hna

/-- Block-sum aggregation of counts along a partition map `π : Fin n → Fin r`. -/
def blockSums {n r : ℕ} (π : Fin n → Fin r) (x : Counts n) : Counts r :=
  fun t => ∑ j ∈ Finset.univ.filter (fun j => π j = t), x j

/-- **Block-Sum Aggregation CNA**: aggregating disjoint groups of urns into block totals
preserves negative association under any product `Ordered` tilt `w` on the original urns. -/
theorem block_sum_cna {m n r : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (π : Fin n → Fin r) (T₁ T₂ : Finset (Fin r)) (hT : Disjoint T₁ T₂)
    (f g : Counts r → ℝ) (hf : localTest T₁ f) (hg : localTest T₂ g) :
    negCov (mass p w) (f ∘ blockSums π ∘ occupancy) (g ∘ blockSums π ∘ occupancy) := by
  let I : Finset (Fin n) := Finset.univ.filter fun j => π j ∈ T₁
  let J : Finset (Fin n) := Finset.univ.filter fun j => π j ∈ T₂
  have hIJ : Disjoint I J := Finset.disjoint_left.mpr fun j h1 h2 =>
    Finset.disjoint_left.mp hT (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hmono_bs : Monotone (blockSums π) := fun x y hxy t =>
    Finset.sum_le_sum fun j _ => hxy j
  have hf' : localTest I (f ∘ blockSums π) := by
    refine ⟨hf.1.comp hmono_bs, fun x y hxy => hf.2 _ _ fun t ht => ?_⟩
    apply Finset.sum_congr rfl; intro j hj
    exact hxy j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [(Finset.mem_filter.mp hj).2]; exact ht⟩)
  have hg' : localTest J (g ∘ blockSums π) := by
    refine ⟨hg.1.comp hmono_bs, fun x y hxy => hg.2 _ _ fun t ht => ?_⟩
    apply Finset.sum_congr rfl; intro j hj
    exact hxy j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [(Finset.mem_filter.mp hj).2]; exact ht⟩)
  exact MathlibSolutions.CompetingUrns.TiltedCountNA.proof m n p hp w hw0 hw
    I J hIJ (f ∘ blockSums π) (g ∘ blockSums π) hf' hg'

/-! ## 6. Marginal Poisson-ULC, Support Convexity, and General MLR Stochastic Monotonicity -/

/-- Unnormalized marginal occupancy mass `P_w(B_v = k)` at a single urn `v`. -/
def marginalMass {m n : ℕ} (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ) (v : Fin n) (k : ℕ) : ℝ :=
  ∑ a : Fin m → Fin n, if occupancy a v = k then mass p w a else 0

/-- **Marginal Poisson-ULC via the Clone-Urn Trick** (without Lorentzian polynomials):
cloning urn `v` into an `(n + 1)`-st urn with unit weight and applying
`count_minors_of_orientation_bounds` at `(0 < 1, i < j)` proves that
`k ↦ k! * P_w(B_v = k)` is `Ordered` for every urn `v`. -/
theorem marginal_poiss_ulc {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (v : Fin n) :
    Ordered (fun k => (k.factorial : ℝ) * marginalMass p w v k) := by
  classical
  -- First factor out `w v`: let `w₁` replace `w v` with constant `1`
  let w₁ : Fin n → ℕ → ℝ := Function.update w v (fun _ => 1)
  have hw₁0 : ∀ j k, 0 ≤ w₁ j k := by
    intro j k; by_cases hjv : j = v
    · subst hjv; simp [w₁]
    · simp [w₁, hjv, hw0]
  have hw₁ : ∀ j, Ordered (w₁ j) := by
    intro j; by_cases hjv : j = v
    · subst hjv; simp [w₁]; exact ordered_const 1
    · simp [w₁, hjv, hw]
  have hfactor : ∀ k, marginalMass p w v k = w v k * marginalMass p w₁ v k := by
    intro k
    unfold marginalMass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    split_ifs with ha
    · unfold mass
      have hprod : (∏ j : Fin n, w j (occupancy a j)) =
          w v k * ∏ j : Fin n, w₁ j (occupancy a j) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j => w j (occupancy a j)) (Finset.mem_univ v)]
        rw [← Finset.mul_prod_erase Finset.univ (fun j => w₁ j (occupancy a j)) (Finset.mem_univ v)]
        rw [ha]; simp only [w₁, Function.update_self, one_mul]
        congr 1
        apply Finset.prod_congr rfl; intro j hj
        have hne : j ≠ v := (Finset.mem_erase.mp hj).1
        simp [Function.update_of_ne hne]
      rw [hprod]; ring
    · simp
  -- Show `k ↦ k! * marginalMass p w₁ v k` is `Ordered` by cloning urn `v` into `Fin.last n`!
  suffices hunwt : Ordered (fun k => (k.factorial : ℝ) * marginalMass p w₁ v k) by
    have hmul := ordered_mul (fun k => hw0 v k)
      (fun k => mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun a _ => by
        split_ifs
        · unfold mass; exact mul_nonneg (Finset.prod_nonneg fun u _ => hp u _)
            (Finset.prod_nonneg fun j _ => hw₁0 j _)
        · exact le_rfl))
      (hw v) hunwt
    intro i j hij
    have h := hmul i j hij
    dsimp only at h ⊢
    simp only [hfactor]
    calc (↑i.factorial * (w v i * marginalMass p w₁ v i)) *
          (↑(j + 1).factorial * (w v (j + 1) * marginalMass p w₁ v (j + 1)))
        = (w v i * (↑i.factorial * marginalMass p w₁ v i)) *
          (w v (j + 1) * (↑(j + 1).factorial * marginalMass p w₁ v (j + 1))) := by ring
      _ ≤ (w v (i + 1) * (↑(i + 1).factorial * marginalMass p w₁ v (i + 1))) *
          (w v j * (↑j.factorial * marginalMass p w₁ v j)) := h
      _ = (↑(i + 1).factorial * (w v (i + 1) * marginalMass p w₁ v (i + 1))) *
          (↑j.factorial * (w v j * marginalMass p w₁ v j)) := by ring
  -- Construct `(n + 1)`-urn model cloning `v` at `Fin.last n`
  let p' : Fin m → Fin (n + 1) → ℝ := fun u =>
    Fin.lastCases (p u v) (fun j => p u j)
  let w' : Fin (n + 1) → ℕ → ℝ :=
    Fin.lastCases (fun _ => 1) (fun j => w₁ j)
  have hp' : ∀ u j, 0 ≤ p' u j := fun u j => by
    refine Fin.lastCases ?_ ?_ j <;> simp [p', hp]
  have hw'0 : ∀ j k, 0 ≤ w' j k := fun j k => by
    refine Fin.lastCases ?_ ?_ j <;> simp [w', hw₁0]
  have hw' : ∀ j, Ordered (w' j) := fun j => by
    refine Fin.lastCases ?_ ?_ j
    · simp only [w', Fin.lastCases_last]; exact ordered_const 1
    · intro k; simp only [w', Fin.lastCases_castSucc]; exact hw₁ k
  -- Projection `merge : Fin (n + 1) → Fin n` merging `Fin.last n` into `v`
  let merge : Fin (n + 1) → Fin n := Fin.lastCases v id
  have hmass_merge : ∀ a' : Fin m → Fin (n + 1),
      mass p' w' a' = mass p w₁ (merge ∘ a') := by
    intro a'
    unfold mass
    congr 1
    · apply Finset.prod_congr rfl; intro u _
      simp only [Function.comp_apply]
      generalize a' u = y
      refine Fin.lastCases ?_ ?_ y
      · simp [p', merge]
      · intro k; simp [p', merge]
    · rw [Fin.prod_univ_castSucc]
      have hlast : w' (Fin.last n) (occupancy a' (Fin.last n)) = 1 := by simp [w']
      rw [hlast, mul_one]
      apply Finset.prod_congr rfl; intro j _
      have hwj : w' j.castSucc = w₁ j := by simp [w']
      rw [hwj]
      by_cases hjv : j = v
      · subst hjv; simp [w₁]
      · congr 1
        unfold occupancy; congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
        generalize a' u = y
        refine Fin.lastCases ?_ ?_ y
        · simp [merge, Ne.symm hjv, (Fin.castSucc_ne_last j).symm]
        · intro k; simp [merge, Fin.castSucc_inj]
  have hocc_merge_v : ∀ a' : Fin m → Fin (n + 1),
      occupancy (merge ∘ a') v = occupancy a' v.castSucc + occupancy a' (Fin.last n) := by
    intro a'
    unfold occupancy
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Function.comp_apply]
      generalize a' u = y
      refine Fin.lastCases ?_ ?_ y
      · simp [merge, (Fin.castSucc_ne_last v).symm]
      · intro k; simp [merge, Fin.castSucc_inj, Fin.castSucc_ne_last]
    · rw [Finset.disjoint_left]; intro u h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2; exact Fin.castSucc_ne_last v h2
  have hcellMass (c₁ c₂ : ℕ) :
      cellMass p' w' v.castSucc (Fin.last n) c₁ c₂ =
      ∑ x : Fin m → Fin (n + 1),
        if occupancy x v.castSucc = c₁ ∧ occupancy x (Fin.last n) = c₂ then mass p' w' x else 0 := by
    unfold cellMass; apply Finset.sum_congr rfl; intro x _
    by_cases h : occupancy x v.castSucc = c₁ ∧ occupancy x (Fin.last n) = c₂ <;> simp [cell, h]
  -- Key identity 1: `cellMass p' w' v.castSucc (Fin.last n) 0 k = marginalMass p w₁ v k`
  have hJ0 : ∀ k, cellMass p' w' v.castSucc (Fin.last n) 0 k = marginalMass p w₁ v k := by
    intro k
    rw [hcellMass]
    unfold marginalMass
    let lift : (Fin m → Fin n) → (Fin m → Fin (n + 1)) := fun a u =>
      if a u = v then Fin.last n else (a u).castSucc
    have hmerge_lift : ∀ a, merge ∘ lift a = a := by
      intro a; funext u; dsimp [lift, merge]; split_ifs with h <;> simp [h]
    have hocc_lift_v : ∀ a, occupancy (lift a) v.castSucc = 0 := by
      intro a; simp only [occupancy, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _; dsimp [lift]; split_ifs with h
      · exact (Fin.castSucc_ne_last v).symm
      · intro heq; exact h (Fin.castSucc_inj.mp heq)
    have hocc_lift_last : ∀ a, occupancy (lift a) (Fin.last n) = occupancy a v := by
      intro a; unfold occupancy; congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lift]
      split_ifs with h <;> simp [h, Fin.castSucc_ne_last]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun a' _ => merge ∘ a') ?_ ?_ ?_ ?_
    · intro a' ha'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha' ⊢
      rw [hocc_merge_v, ha'.1, ha'.2, zero_add]
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      have hno (a' : Fin m → Fin (n + 1)) (h0 : occupancy a' v.castSucc = 0) (u : Fin m) :
          a' u ≠ v.castSucc := by
        intro hu
        have hmem : u ∈ Finset.univ.filter fun u => a' u = v.castSucc := by simp [hu]
        have := Finset.card_pos.mpr ⟨u, hmem⟩
        unfold occupancy at h0; omega
      funext u
      have hu := congrFun heq u
      simp only [Function.comp_apply] at hu
      have h1 := hno a₁ ha₁.1 u
      have h2 := hno a₂ ha₂.1 u
      have hmerge_inj : ∀ y₁ y₂ : Fin (n + 1),
          merge y₁ = merge y₂ → y₁ ≠ v.castSucc → y₂ ≠ v.castSucc → y₁ = y₂ := by
        intro y₁ y₂
        refine Fin.lastCases ?_ ?_ y₁
        · refine Fin.lastCases ?_ ?_ y₂
          · intros; rfl
          · intro k2 hm _ hk2; simp [merge] at hm; subst hm; exact absurd rfl hk2
        · intro k1
          refine Fin.lastCases ?_ ?_ y₂
          · intro hm hk1 _; simp [merge] at hm; subst hm; exact absurd rfl hk1
          · intro k2 hm _ _; simp [merge] at hm; rw [hm]
      exact hmerge_inj (a₁ u) (a₂ u) hu h1 h2
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨lift a, ?_, hmerge_lift a⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hocc_lift_v a, by rw [hocc_lift_last, ha]⟩
    · intro a' _; exact hmass_merge a'
  -- Key identity 2: `cellMass p' w' v.castSucc (Fin.last n) 1 k = (k + 1) * marginalMass p w₁ v (k + 1)`
  have hJ1 : ∀ k, cellMass p' w' v.castSucc (Fin.last n) 1 k =
      ((k + 1 : ℕ) : ℝ) * marginalMass p w₁ v (k + 1) := by
    intro k
    rw [hcellMass]
    unfold marginalMass
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.mul_sum]
    -- Group `a'` with `occ v.castSucc = 1, occ last = k` by `a = merge ∘ a'` (which has `occ v = k + 1`)
    have hfiber : ∀ a : Fin m → Fin n, occupancy a v = k + 1 →
        (∑ a' ∈ (Finset.univ.filter fun a' : Fin m → Fin (n + 1) =>
            occupancy a' v.castSucc = 1 ∧ occupancy a' (Fin.last n) = k).filter
            (fun a' => merge ∘ a' = a), mass p' w' a') =
        ((k + 1 : ℕ) : ℝ) * mass p w₁ a := by
      intro a ha
      have hconst : ∀ a' ∈ (Finset.univ.filter fun a' : Fin m → Fin (n + 1) =>
            occupancy a' v.castSucc = 1 ∧ occupancy a' (Fin.last n) = k).filter
            (fun a' => merge ∘ a' = a), mass p' w' a' = mass p w₁ a := by
        intro a' ha'
        rw [hmass_merge, (Finset.mem_filter.mp ha').2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1
      norm_cast
      -- Biject the fiber with `{u : Fin m // a u = v}` (card = occupancy a v = k + 1)
      rw [← ha]
      unfold occupancy
      refine Finset.card_bij (fun a' ha' => ?_) ?_ ?_ ?_
      · exact Classical.choose (Finset.card_eq_one.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha').1).2.1)
      · intro a' ha'
        have hmem1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha').1).2.1
        have hmerge := (Finset.mem_filter.mp ha').2
        have hspec := Classical.choose_spec (Finset.card_eq_one.mp hmem1)
        set u₀ := Classical.choose (Finset.card_eq_one.mp hmem1)
        have hu₀_in : u₀ ∈ Finset.univ.filter fun u => a' u = v.castSucc := by rw [hspec]; simp
        have ha'u₀ : a' u₀ = v.castSucc := (Finset.mem_filter.mp hu₀_in).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hmerge]; simp [Function.comp_apply, ha'u₀, merge]
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁).1).2.1
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1).2.1
        have hm1 := (Finset.mem_filter.mp ha₁).2
        have hm2 := (Finset.mem_filter.mp ha₂).2
        have hs1 := Classical.choose_spec (Finset.card_eq_one.mp h1)
        have hs2 := Classical.choose_spec (Finset.card_eq_one.mp h2)
        set u₁ := Classical.choose (Finset.card_eq_one.mp h1)
        set u₂ := Classical.choose (Finset.card_eq_one.mp h2)
        have hu : u₁ = u₂ := heq
        funext u
        by_cases hu1 : u = u₁
        · have hu2 : u = u₂ := hu1.trans hu
          have hmem1 : u ∈ Finset.univ.filter fun u => a₁ u = v.castSucc := by
            rw [hs1, hu1]; exact Finset.mem_singleton_self u₁
          have hmem2 : u ∈ Finset.univ.filter fun u => a₂ u = v.castSucc := by
            rw [hs2, hu2]; exact Finset.mem_singleton_self u₂
          rw [(Finset.mem_filter.mp hmem1).2, (Finset.mem_filter.mp hmem2).2]
        · have hu2 : u ≠ u₂ := fun h => hu1 (h.trans hu.symm)
          have hne1 : a₁ u ≠ v.castSucc := by
            intro hc
            have : u ∈ ({u₁} : Finset (Fin m)) := by rw [← hs1]; simp [hc]
            exact hu1 (Finset.mem_singleton.mp this)
          have hne2 : a₂ u ≠ v.castSucc := by
            intro hc
            have : u ∈ ({u₂} : Finset (Fin m)) := by rw [← hs2]; simp [hc]
            exact hu2 (Finset.mem_singleton.mp this)
          have hmu : merge (a₁ u) = merge (a₂ u) := by
            have := congrFun (hm1.trans hm2.symm) u; simpa using this
          have hmerge_inj : ∀ y₁ y₂ : Fin (n + 1),
              merge y₁ = merge y₂ → y₁ ≠ v.castSucc → y₂ ≠ v.castSucc → y₁ = y₂ := by
            intro y₁ y₂
            refine Fin.lastCases ?_ ?_ y₁
            · refine Fin.lastCases ?_ ?_ y₂
              · intros; rfl
              · intro k2 hm _ hk2; simp [merge] at hm; subst hm; exact absurd rfl hk2
            · intro k1
              refine Fin.lastCases ?_ ?_ y₂
              · intro hm hk1 _; simp [merge] at hm; subst hm; exact absurd rfl hk1
              · intro k2 hm _ _; simp [merge] at hm; rw [hm]
          exact hmerge_inj (a₁ u) (a₂ u) hmu hne1 hne2
      · intro u₀ hu₀
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₀
        let a' : Fin m → Fin (n + 1) := fun u =>
          if u = u₀ then v.castSucc
          else if a u = v then Fin.last n
          else (a u).castSucc
        have hma' : merge ∘ a' = a := by
          funext u; dsimp [a', merge]; split_ifs with h1 h2
          · subst h1; simp [hu₀]
          · simp [h2]
          · simp
        have hfilt1 : (Finset.univ.filter fun u : Fin m => a' u = v.castSucc) = {u₀} := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, a']
          split_ifs with h1 h2
          · simp [h1]
          · simp [h1, (Fin.castSucc_ne_last v).symm]
          · simp [h1, Fin.castSucc_inj, h2]
        have hocc1 : occupancy a' v.castSucc = 1 := by unfold occupancy; rw [hfilt1]; simp
        have hocc2 : occupancy a' (Fin.last n) = k := by
          have := hocc_merge_v a'; rw [hma', ha, hocc1] at this; omega
        have ha'_mem : a' ∈ (Finset.univ.filter fun a' : Fin m → Fin (n + 1) =>
            occupancy a' v.castSucc = 1 ∧ occupancy a' (Fin.last n) = k).filter
            (fun a' => merge ∘ a' = a) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨hocc1, hocc2⟩, hma'⟩
        refine ⟨a', ha'_mem, ?_⟩
        have hspec := Classical.choose_spec (Finset.card_eq_one.mp hocc1)
        have hsing : ({Classical.choose (Finset.card_eq_one.mp hocc1)} : Finset (Fin m)) = {u₀} :=
          hspec.symm.trans hfilt1
        exact Finset.singleton_injective hsing
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun a' => merge ∘ a')
      (t := Finset.univ.filter fun a : Fin m → Fin n => occupancy a v = k + 1)]
    · apply Finset.sum_congr rfl; intro a ha
      exact hfiber a (Finset.mem_filter.mp ha).2
    · intro a' ha'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha' ⊢
      rw [hocc_merge_v, ha'.1, ha'.2]; omega
  -- Apply `cross_urn_minor` to `p', w'` at `v.castSucc ≠ Fin.last n` with `0 < 1` and `i < j`!
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_of_eq (mul_comm _ _)
  · have hmin := count_minors_of_orientation_bounds orientation_bound p' hp' w' hw' hw'0 v.castSucc (Fin.last n) (Fin.castSucc_ne_last v)
      1 j 0 i (by omega) (le_of_lt hlt)
    rw [hJ0 i, hJ1 j, hJ0 j, hJ1 i] at hmin
    have hfac_nonneg : (0 : ℝ) ≤ (i.factorial : ℝ) * (j.factorial : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hmin hfac_nonneg
    have h1 : ((i + 1).factorial : ℝ) = ((i + 1 : ℕ) : ℝ) * (i.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h2 : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    dsimp only
    rw [h1, h2]
    linarith


/-- **Marginal Support Convexity**: the marginal distribution of every urn count `B_v` in a
log-concavely tilted competing urns model has contiguous interval support. -/
theorem marginal_interval_support {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (v : Fin n) {k₁ k₂ k : ℕ}
    (h1 : 0 < marginalMass p w v k₁) (h2 : 0 < marginalMass p w v k₂)
    (hle1 : k₁ ≤ k) (hle2 : k ≤ k₂) :
    0 < marginalMass p w v k := by
  have hq0 : ∀ r, 0 ≤ (r.factorial : ℝ) * marginalMass p w v r := fun r =>
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun a _ => by
      split_ifs; exact mass_nonneg hp hw0 a; exact le_rfl)
  have hpos := ordered_interval_support hq0 (marginal_poiss_ulc p hp w hw0 hw v)
    (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k₁)) h1)
    (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k₂)) h2) hle1 hle2
  exact pos_of_mul_pos_right hpos (Nat.cast_nonneg _)

/-- Fiber sum of `f(occupancy a)` conditioned on `occupancy a q = k`. -/
def fiberSum {m n : ℕ} (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ)
    (q : Fin n) (f : Counts n → ℝ) (k : ℕ) : ℝ :=
  ∑ a : Fin m → Fin n, if occupancy a q = k then mass p w a * f (occupancy a) else 0

/-- **Manuscript Corollary 1 (`exact_count_regression_antitone`)**:
conditioning an observed urn `q ∉ I` on a higher exact count `k₂ ≥ k₁` weakly decreases the
conditional expectation of any monotone local test `f` on `I`!
Proved directly in ~30 lines by applying `TiltedCountNA` to adjacent 2-point intervals
`{k, k + 1}` and chaining via `marginal_interval_support`. -/
theorem exact_count_regression_antitone {m n : ℕ}
    (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (q : Fin n) (I : Finset (Fin n)) (hq : q ∉ I)
    (f : Counts n → ℝ) (hf : localTest I f)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    fiberSum p w q f k₂ * marginalMass p w q k₁ ≤
      fiberSum p w q f k₁ * marginalMass p w q k₂ := by
  classical
  -- Step 1: Adjacent levels `k` and `k + 1` follow from `TiltedCountNA` on the 2-point interval `{k, k + 1}`.
  have hadj (k : ℕ) :
      fiberSum p w q f (k + 1) * marginalMass p w q k ≤
        fiberSum p w q f k * marginalMass p w q (k + 1) := by
    let w' : Fin n → ℕ → ℝ := Function.update w q (fun r => if k ≤ r ∧ r ≤ k + 1 then w q r else 0)
    have hw'0 : ∀ j r, 0 ≤ w' j r := fun j r => by
      by_cases hj : j = q
      · rw [hj]; simp only [w', Function.update_self]; split_ifs <;> [exact hw0 q r; exact le_rfl]
      · simp only [w', Function.update_of_ne hj]; exact hw0 j r
    have hw' : ∀ j, Ordered (w' j) := fun j => by
      by_cases hj : j = q
      · rw [hj]; simp only [w', Function.update_self]
        exact ordered_restrict_interval (hw0 q) (hw q) k (k + 1)
      · simp only [w', Function.update_of_ne hj]; exact hw j
    have hmass' (a : Fin m → Fin n) :
        mass p w' a = if occupancy a q = k ∨ occupancy a q = k + 1 then mass p w a else 0 := by
      unfold mass
      rw [← Finset.mul_prod_erase Finset.univ (fun j => w' j (occupancy a j)) (Finset.mem_univ q)]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => w j (occupancy a j)) (Finset.mem_univ q)]
      have hrest : (∏ j ∈ Finset.univ.erase q, w' j (occupancy a j)) =
          ∏ j ∈ Finset.univ.erase q, w j (occupancy a j) := by
        apply Finset.prod_congr rfl; intro j hj
        simp [w', Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hrest]
      simp only [w', Function.update_self]
      have hiff : (k ≤ occupancy a q ∧ occupancy a q ≤ k + 1) ↔
          (occupancy a q = k ∨ occupancy a q = k + 1) := by omega
      by_cases h : occupancy a q = k ∨ occupancy a q = k + 1
      · simp only [hiff.mpr h, h, and_self, ↓reduceIte]
      · have h' : ¬ (k ≤ occupancy a q ∧ occupancy a q ≤ k + 1) := fun hc => h (hiff.mp hc)
        simp only [h', h, ↓reduceIte]; ring
    let g : Counts n → ℝ := fun x => if k + 1 ≤ x q then 1 else 0
    have hg : localTest {q} g := by
      refine ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩
      · dsimp only [g]; have hq_le : x q ≤ y q := hxy q
        split_ifs <;> linarith
      · dsimp only [g]; rw [hxy q (Finset.mem_singleton_self q)]
    have hdisj : Disjoint I {q} := Finset.disjoint_singleton_right.mpr hq
    have hna := MathlibSolutions.CompetingUrns.TiltedCountNA.proof m n p hp w' hw'0 hw'
      I {q} hdisj f g hf hg
    unfold negCov at hna
    simp only [Function.comp_apply] at hna
    have hZ : (∑ a, mass p w' a) = marginalMass p w q k + marginalMass p w q (k + 1) := by
      unfold marginalMass
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _
      rw [hmass']
      by_cases hk0 : occupancy a q = k
      · simp [hk0]
      · by_cases hk1 : occupancy a q = k + 1
        · simp [hk1]
        · simp [hk0, hk1]
    have hF : (∑ a, mass p w' a * f (occupancy a)) =
        fiberSum p w q f k + fiberSum p w q f (k + 1) := by
      unfold fiberSum
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _
      rw [hmass']
      by_cases hk0 : occupancy a q = k
      · simp [hk0]
      · by_cases hk1 : occupancy a q = k + 1
        · simp [hk1]
        · simp [hk0, hk1]
    have hG : (∑ a, mass p w' a * g (occupancy a)) = marginalMass p w q (k + 1) := by
      unfold marginalMass
      apply Finset.sum_congr rfl; intro a _
      rw [hmass']; dsimp only [g]
      by_cases hk1 : occupancy a q = k + 1
      · simp [hk1]
      · by_cases hk0 : occupancy a q = k
        · simp [hk0]
        · simp [hk0, hk1]
    have hFG : (∑ a, mass p w' a * (f (occupancy a) * g (occupancy a))) =
        fiberSum p w q f (k + 1) := by
      unfold fiberSum
      apply Finset.sum_congr rfl; intro a _
      rw [hmass']; dsimp only [g]
      by_cases hk1 : occupancy a q = k + 1
      · simp [hk1]
      · by_cases hk0 : occupancy a q = k
        · simp [hk0]
        · simp [hk0, hk1]
    rw [hZ, hF, hG, hFG] at hna
    linarith
  -- Step 2: Handle zero-mass endpoints; if both endpoints are positive, chain via interval support.
  have hmarg_nn (k : ℕ) : 0 ≤ marginalMass p w q k :=
    Finset.sum_nonneg fun a _ => by split_ifs; exact mass_nonneg hp hw0 a; exact le_rfl
  have hzero_fiber (k : ℕ) (hz : marginalMass p w q k = 0) : fiberSum p w q f k = 0 := by
    have hall : ∀ a : Fin m → Fin n, occupancy a q = k → mass p w a = 0 := by
      intro a ha
      have hterm : (if occupancy a q = k then mass p w a else 0) = 0 := by
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => by
          split_ifs; exact mass_nonneg hp hw0 b; exact le_rfl)).mp hz a (Finset.mem_univ a)
      simpa only [ha, ↓reduceIte] using hterm
    unfold fiberSum
    apply Finset.sum_eq_zero; intro a _
    split_ifs with ha
    · rw [hall a ha, zero_mul]
    · rfl
  rcases eq_or_lt_of_le (hmarg_nn k₁) with h1z | h1pos
  · rw [← h1z, hzero_fiber k₁ h1z.symm]; ring_nf; exact le_rfl
  · rcases eq_or_lt_of_le (hmarg_nn k₂) with h2z | h2pos
    · rw [← h2z, hzero_fiber k₂ h2z.symm]; ring_nf; exact le_rfl
    · -- Both `marginalMass k₁ > 0` and `marginalMass k₂ > 0`, so every `k ∈ [k₁, k₂]` has positive mass!
      have hchain : ∀ d, ∀ j, k₁ ≤ j → j + d = k₂ →
          fiberSum p w q f k₂ * marginalMass p w q j ≤
            fiberSum p w q f j * marginalMass p w q k₂ := by
        intro d
        induction d with
        | zero =>
          intro j _ hj
          have heq : j = k₂ := by omega
          subst heq; exact le_rfl
        | succ d ih =>
          intro j hj1 hj2
          have hih := ih (j + 1) (by omega) (by omega)
          have hstep := hadj j
          have hpos_j1 : 0 < marginalMass p w q (j + 1) :=
            marginal_interval_support p hp w hw0 hw q h1pos h2pos (by omega) (by omega)
          have hmul :
              marginalMass p w q (j + 1) * (fiberSum p w q f k₂ * marginalMass p w q j) ≤
              marginalMass p w q (j + 1) * (fiberSum p w q f j * marginalMass p w q k₂) := by
            calc marginalMass p w q (j + 1) * (fiberSum p w q f k₂ * marginalMass p w q j)
                = (fiberSum p w q f k₂ * marginalMass p w q (j + 1)) * marginalMass p w q j := by ring
              _ ≤ (fiberSum p w q f (j + 1) * marginalMass p w q k₂) * marginalMass p w q j :=
                  mul_le_mul_of_nonneg_right hih (hmarg_nn j)
              _ = (fiberSum p w q f (j + 1) * marginalMass p w q j) * marginalMass p w q k₂ := by ring
              _ ≤ (fiberSum p w q f j * marginalMass p w q (j + 1)) * marginalMass p w q k₂ :=
                  mul_le_mul_of_nonneg_right hstep (hmarg_nn k₂)
              _ = marginalMass p w q (j + 1) * (fiberSum p w q f j * marginalMass p w q k₂) := by ring
          exact le_of_mul_le_mul_left hmul hpos_j1
      exact hchain (k₂ - k₁) k₁ le_rfl (by omega)

/-- **General Monotone Likelihood-Ratio (MLR) Stochastic Monotonicity**:
Let `u, v : ℕ → ℝ` be ANY two weight multipliers on urn `q ∉ I` (NOT required to be
log-concave or even nonnegative!) satisfying the MLR order `u ⪯_lr v`
(`∀ i ≤ j, u j * v i ≤ u i * v j`).
Replacing urn `q`'s weight from `w q * u` to `w q * v` weakly decreases the conditional
expectation of every increasing local test `f` on `I`! -/
theorem mlr_tilt_regression_antitone {m n : ℕ}
    (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (q : Fin n) (I : Finset (Fin n)) (hq : q ∉ I)
    (f : Counts n → ℝ) (hf : localTest I f)
    (u v : ℕ → ℝ)
    (hmlr : ∀ i j, i ≤ j → u j * v i ≤ u i * v j) :
    let wu := Function.update w q (fun k => w q k * u k)
    let wv := Function.update w q (fun k => w q k * v k)
    (∑ a, mass p wv a * f (occupancy a)) * (∑ a, mass p wu a) ≤
      (∑ a, mass p wu a * f (occupancy a)) * (∑ a, mass p wv a) := by
  classical
  intro wu wv
  have hmass_mult (t : ℕ → ℝ) (a : Fin m → Fin n) :
      mass p (Function.update w q (fun k => w q k * t k)) a =
        mass p w a * t (occupancy a q) := by
    unfold mass
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j => Function.update w q (fun k => w q k * t k) j (occupancy a j)) (Finset.mem_univ q)]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j => w j (occupancy a j)) (Finset.mem_univ q)]
    have hrest :
        (∏ j ∈ Finset.univ.erase q, Function.update w q (fun k => w q k * t k) j (occupancy a j)) =
        ∏ j ∈ Finset.univ.erase q, w j (occupancy a j) := by
      apply Finset.prod_congr rfl; intro j hj
      simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hrest, Function.update_self]; ring
  have hsum_decomp (t : ℕ → ℝ) (H : Counts n → ℝ) :
      (∑ a : Fin m → Fin n, mass p (Function.update w q (fun k => w q k * t k)) a * H (occupancy a)) =
        ∑ k : Fin (m + 1), t k * fiberSum p w q H k := by
    unfold fiberSum
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    have hle : occupancy a q < m + 1 := by
      have : occupancy a q ≤ m := by
        simpa [occupancy] using Finset.card_le_univ (Finset.univ.filter fun r : Fin m => a r = q)
      omega
    rw [Finset.sum_eq_single ⟨occupancy a q, hle⟩]
    · simp only [hmass_mult, ↓reduceIte]; ring
    · intro k _ hne
      have hne' : occupancy a q ≠ (k : ℕ) := fun h => hne (Fin.ext h.symm)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hZ_eq (t : ℕ → ℝ) :
      (∑ a : Fin m → Fin n, mass p (Function.update w q (fun k => w q k * t k)) a) =
        ∑ k : Fin (m + 1), t k * marginalMass p w q k := by
    have h1 := hsum_decomp t (fun _ => 1)
    unfold fiberSum at h1
    unfold marginalMass
    simpa only [mul_one] using h1
  rw [hsum_decomp v f, hsum_decomp u f, hZ_eq u, hZ_eq v]
  let Z : Fin (m + 1) → ℝ := fun k => marginalMass p w q k
  let S : Fin (m + 1) → ℝ := fun k => fiberSum p w q f k
  let D : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j =>
    (u i * S i) * (v j * Z j) - (v i * S i) * (u j * Z j)
  have hpair (i j : Fin (m + 1)) : 0 ≤ D i j + D j i := by
    have heq : D i j + D j i = (u i * v j - u j * v i) * (S i * Z j - S j * Z i) := by
      dsimp only [D]; ring
    rw [heq]
    rcases le_total (i : ℕ) (j : ℕ) with hij | hji
    · exact mul_nonneg (sub_nonneg.mpr (hmlr i j hij))
        (sub_nonneg.mpr (exact_count_regression_antitone p hp w hw0 hw q I hq f hf hij))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmlr j i hji))
        (sub_nonpos.mpr (exact_count_regression_antitone p hp w hw0 hw q I hq f hf hji))
  have hsum_nn : 0 ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (D i j + D j i) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hpair i j
  simp_rw [Finset.sum_add_distrib] at hsum_nn
  rw [Finset.sum_comm (f := fun i j => D j i)] at hsum_nn
  have hD_nn : 0 ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), D i j := by linarith
  have hD_eq : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), D i j) =
      (∑ i : Fin (m + 1), u i * S i) * (∑ j : Fin (m + 1), v j * Z j) -
      (∑ i : Fin (m + 1), v i * S i) * (∑ j : Fin (m + 1), u j * Z j) := by
    dsimp only [D]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  linarith

/-- **Upward Interval-Report Shift Monotonicity**: shifting an observed interval on urn `q ∉ I`
from `[a₁, b₁]` to `[a₂, b₂]` with `a₁ ≤ a₂` and `b₁ ≤ b₂` weakly decreases `E[f(B_I)]`. -/
theorem interval_shift_regression_antitone {m n : ℕ}
    (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (q : Fin n) (I : Finset (Fin n)) (hq : q ∉ I)
    (f : Counts n → ℝ) (hf : localTest I f)
    {a₁ b₁ a₂ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    let w1 := Function.update w q (fun k => w q k * if a₁ ≤ k ∧ k ≤ b₁ then 1 else 0)
    let w2 := Function.update w q (fun k => w q k * if a₂ ≤ k ∧ k ≤ b₂ then 1 else 0)
    (∑ a, mass p w2 a * f (occupancy a)) * (∑ a, mass p w1 a) ≤
      (∑ a, mass p w1 a * f (occupancy a)) * (∑ a, mass p w2 a) := by
  refine mlr_tilt_regression_antitone p hp w hw0 hw q I hq f hf
    (fun k => if a₁ ≤ k ∧ k ≤ b₁ then 1 else 0)
    (fun k => if a₂ ≤ k ∧ k ≤ b₂ then 1 else 0) ?_
  intro i j hij
  split_ifs <;> first | linarith | (exfalso; omega)

/-- **External-Field Shift Monotonicity**: increasing the exponential tilt on urn `q ∉ I`
from `c₁` to `c₂` (`0 ≤ c₁ ≤ c₂`) weakly decreases `E[f(B_I)]`. -/
theorem exponential_tilt_regression_antitone {m n : ℕ}
    (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (q : Fin n) (I : Finset (Fin n)) (hq : q ∉ I)
    (f : Counts n → ℝ) (hf : localTest I f)
    {c₁ c₂ : ℝ} (hc1 : 0 ≤ c₁) (hc : c₁ ≤ c₂) :
    let w1 := Function.update w q (fun k => w q k * c₁ ^ k)
    let w2 := Function.update w q (fun k => w q k * c₂ ^ k)
    (∑ a, mass p w2 a * f (occupancy a)) * (∑ a, mass p w1 a) ≤
      (∑ a, mass p w1 a * f (occupancy a)) * (∑ a, mass p w2 a) := by
  refine mlr_tilt_regression_antitone p hp w hw0 hw q I hq f hf
    (fun k => c₁ ^ k) (fun k => c₂ ^ k) ?_
  intro i j hij
  have h1 : c₁ ^ j = c₁ ^ i * c₁ ^ (j - i) := by rw [← pow_add, Nat.add_sub_of_le hij]
  have h2 : c₂ ^ j = c₂ ^ i * c₂ ^ (j - i) := by rw [← pow_add, Nat.add_sub_of_le hij]
  rw [h1, h2]
  have hpow : c₁ ^ (j - i) ≤ c₂ ^ (j - i) := pow_le_pow_left₀ hc1 hc _
  have hnn : 0 ≤ c₁ ^ i * c₂ ^ i := mul_nonneg (pow_nonneg hc1 i) (pow_nonneg (le_trans hc1 hc) i)
  calc c₁ ^ i * c₁ ^ (j - i) * c₂ ^ i
      = (c₁ ^ i * c₂ ^ i) * c₁ ^ (j - i) := by ring
    _ ≤ (c₁ ^ i * c₂ ^ i) * c₂ ^ (j - i) := mul_le_mul_of_nonneg_left hpow hnn
    _ = c₁ ^ i * (c₂ ^ i * c₂ ^ (j - i)) := by ring

/-- **Binomial-Thinning Observation Monotonicity**: observing a higher Binomial-thinned
count `y₂ ≥ y₁` on urn `q ∉ I` (with retention probability `r ∈ [0, 1]`) weakly decreases
`E[f(B_I)]`. -/
theorem binomial_thinning_regression_antitone {m n : ℕ}
    (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (q : Fin n) (I : Finset (Fin n)) (hq : q ∉ I)
    (f : Counts n → ℝ) (hf : localTest I f)
    {y₁ y₂ : ℕ} (hy : y₁ ≤ y₂) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    let u := fun k => (Nat.choose k y₁ : ℝ) * r ^ y₁ * (1 - r) ^ (k - y₁)
    let v := fun k => (Nat.choose k y₂ : ℝ) * r ^ y₂ * (1 - r) ^ (k - y₂)
    let w1 := Function.update w q (fun k => w q k * u k)
    let w2 := Function.update w q (fun k => w q k * v k)
    (∑ a, mass p w2 a * f (occupancy a)) * (∑ a, mass p w1 a) ≤
      (∑ a, mass p w1 a * f (occupancy a)) * (∑ a, mass p w2 a) := by
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  refine mlr_tilt_regression_antitone p hp w hw0 hw q I hq f hf
    (fun k => (Nat.choose k y₁ : ℝ) * r ^ y₁ * (1 - r) ^ (k - y₁))
    (fun k => (Nat.choose k y₂ : ℝ) * r ^ y₂ * (1 - r) ^ (k - y₂)) ?_
  intro i j hij
  by_cases hi2 : i < y₂
  · rw [Nat.choose_eq_zero_of_lt hi2]
    simp only [Nat.cast_zero, zero_mul, mul_zero]; positivity
  · have hy2i : y₂ ≤ i := Nat.le_of_not_lt hi2
    have hpow : (1 - r) ^ (j - y₁) * (1 - r) ^ (i - y₂) =
        (1 - r) ^ (i - y₁) * (1 - r) ^ (j - y₂) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    -- Show `C(j, y₁) * C(i, y₂) ≤ C(i, y₁) * C(j, y₂)` for `y₁ ≤ y₂ ≤ i ≤ j`
    have hch : (Nat.choose j y₁ : ℝ) * (Nat.choose i y₂ : ℝ) ≤
        (Nat.choose i y₁ : ℝ) * (Nat.choose j y₂ : ℝ) := by
      have hnat : Nat.choose j y₁ * Nat.choose i y₂ ≤ Nat.choose i y₁ * Nat.choose j y₂ := by
        have hpos : 0 < y₁.factorial * y₂.factorial * (j - y₂).factorial * (i - y₁).factorial :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
            (Nat.factorial_pos _)) (Nat.factorial_pos _)
        -- Multiply both sides by `y₁! * y₂! * (j - y₁)! * (i - y₂)!`? Even simpler: use `Nat.choose_mul_factorial_mul_factorial`!
        have hc1 := Nat.choose_mul_factorial_mul_factorial (show y₁ ≤ j by omega)
        have hc2 := Nat.choose_mul_factorial_mul_factorial hy2i
        have hc3 := Nat.choose_mul_factorial_mul_factorial (show y₁ ≤ i by omega)
        have hc4 := Nat.choose_mul_factorial_mul_factorial (show y₂ ≤ j by omega)
        -- Use descending factorial ratio: `(j - y₂)! * (i - y₁)! ≤ (j - y₁)! * (i - y₂)!`
        have hfac_le : (j - y₂).factorial * (i - y₁).factorial ≤
            (j - y₁).factorial * (i - y₂).factorial := by
          have hgen : ∀ d (a b : ℕ), a ≤ b →
              b.factorial * (a + d).factorial ≤ (b + d).factorial * a.factorial := by
            intro d
            induction d with
            | zero => intro a b _; simp [mul_comm]
            | succ d ih =>
              intro a b hab
              have hstep := ih a b hab
              calc b.factorial * (a + (d + 1)).factorial
                  = (a + d + 1) * (b.factorial * (a + d).factorial) := by
                      rw [show a + (d + 1) = (a + d) + 1 by omega, Nat.factorial_succ]; ring
                _ ≤ (b + d + 1) * ((b + d).factorial * a.factorial) :=
                      Nat.mul_le_mul (by omega) hstep
                _ = (b + (d + 1)).factorial * a.factorial := by
                      rw [show b + (d + 1) = (b + d) + 1 by omega, Nat.factorial_succ]; ring
          have hinst := hgen (y₂ - y₁) (i - y₂) (j - y₂) (by omega)
          have h1 : i - y₂ + (y₂ - y₁) = i - y₁ := by omega
          have h2 : j - y₂ + (y₂ - y₁) = j - y₁ := by omega
          rwa [h1, h2] at hinst
        have hpos' : 0 < y₁.factorial * y₂.factorial * (j - y₁).factorial * (i - y₂).factorial *
            ((j - y₂).factorial * (i - y₁).factorial) :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
            (Nat.factorial_pos _)) (Nat.factorial_pos _))
            (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
        apply Nat.le_of_mul_le_mul_right _ hpos'
        have hL : Nat.choose j y₁ * Nat.choose i y₂ *
            (y₁.factorial * y₂.factorial * (j - y₁).factorial * (i - y₂).factorial *
              ((j - y₂).factorial * (i - y₁).factorial)) =
            j.factorial * i.factorial * ((j - y₂).factorial * (i - y₁).factorial) := by
          calc _ = (Nat.choose j y₁ * y₁.factorial * (j - y₁).factorial) *
                (Nat.choose i y₂ * y₂.factorial * (i - y₂).factorial) *
                ((j - y₂).factorial * (i - y₁).factorial) := by ring
            _ = j.factorial * i.factorial * ((j - y₂).factorial * (i - y₁).factorial) := by
                rw [hc1, hc2]
        have hR : Nat.choose i y₁ * Nat.choose j y₂ *
            (y₁.factorial * y₂.factorial * (j - y₁).factorial * (i - y₂).factorial *
              ((j - y₂).factorial * (i - y₁).factorial)) =
            j.factorial * i.factorial * ((j - y₁).factorial * (i - y₂).factorial) := by
          calc _ = (Nat.choose j y₂ * y₂.factorial * (j - y₂).factorial) *
                (Nat.choose i y₁ * y₁.factorial * (i - y₁).factorial) *
                ((j - y₁).factorial * (i - y₂).factorial) := by ring
            _ = j.factorial * i.factorial * ((j - y₁).factorial * (i - y₂).factorial) := by
                rw [hc4, hc3]
        rw [hL, hR]
        exact Nat.mul_le_mul_left _ hfac_le
      exact_mod_cast hnat
    have hcoeff : 0 ≤ r ^ y₁ * r ^ y₂ * ((1 - r) ^ (i - y₁) * (1 - r) ^ (j - y₂)) := by positivity
    calc ((Nat.choose j y₁ : ℝ) * r ^ y₁ * (1 - r) ^ (j - y₁)) *
          ((Nat.choose i y₂ : ℝ) * r ^ y₂ * (1 - r) ^ (i - y₂))
        = ((Nat.choose j y₁ : ℝ) * (Nat.choose i y₂ : ℝ)) *
          (r ^ y₁ * r ^ y₂ * ((1 - r) ^ (j - y₁) * (1 - r) ^ (i - y₂))) := by ring
      _ = ((Nat.choose j y₁ : ℝ) * (Nat.choose i y₂ : ℝ)) *
          (r ^ y₁ * r ^ y₂ * ((1 - r) ^ (i - y₁) * (1 - r) ^ (j - y₂))) := by rw [hpow]
      _ ≤ ((Nat.choose i y₁ : ℝ) * (Nat.choose j y₂ : ℝ)) *
          (r ^ y₁ * r ^ y₂ * ((1 - r) ^ (i - y₁) * (1 - r) ^ (j - y₂))) :=
          mul_le_mul_of_nonneg_right hch hcoeff
      _ = ((Nat.choose i y₁ : ℝ) * r ^ y₁ * (1 - r) ^ (i - y₁)) *
          ((Nat.choose j y₂ : ℝ) * r ^ y₂ * (1 - r) ^ (j - y₂)) := by ring

/-! ## 7. Sharp Boundary Counterexample: Block-Sum Conditioning Breaks CNA for Non-Identical Balls -/

/-- **Sharp Boundary Counterexample (`laminar_nonidentical_counterexample`)**:
While `random_ball_count_cna` proves CNA when conditioning on the total count of ALL urns
(complement size 1), conditioning on a proper block sum `B_0 + B_1 = 1` with `|S| = |S^c| = 2`
DESTROYS negative association for non-identical balls!

Specifically, with `m = 2` balls and `n = 4` urns, where ball 0 chooses uniformly from `{0, 2}`
and ball 1 chooses uniformly from `{1, 3}`, conditioning on `B_0 + B_1 = 1` forces `B_0 = B_3`,
giving strictly positive covariance `Cov(B_0, B_3 | B_0 + B_1 = 1) = +1/4 > 0`
(unnormalized: `Z * ∑ μ B_0 B_3 = 2 > 1 = (∑ μ B_0)(∑ μ B_3)`). -/
theorem laminar_nonidentical_counterexample :
    ∃ (p : Fin 2 → Fin 4 → ℝ), (∀ u j, 0 ≤ p u j) ∧
      let μ : (Fin 2 → Fin 4) → ℝ := fun a =>
        if occupancy a 0 + occupancy a 1 = 1 then ∏ u, p u (a u) else 0
      ¬ negCov μ (fun a => (occupancy a 0 : ℝ)) (fun a => (occupancy a 3 : ℝ)) := by
  let p : Fin 2 → Fin 4 → ℝ := fun u j =>
    if u = 0 then (if j = 0 ∨ j = 2 then 1 else 0)
    else (if j = 1 ∨ j = 3 then 1 else 0)
  refine ⟨p, fun u j => by dsimp only [p]; split_ifs <;> norm_num, ?_⟩
  intro μ hnc
  unfold negCov at hnc
  let e : (Fin 2 → Fin 4) ≃ Fin 4 × Fin 4 :=
    { toFun := fun a => (a 0, a 1)
      invFun := fun xy u => if u = 0 then xy.1 else xy.2
      left_inv := fun a => by funext u; fin_cases u <;> simp
      right_inv := fun ⟨x, y⟩ => by simp }
  have hocc (x y : Fin 4) (j : Fin 4) :
      occupancy (e.symm (x, y)) j = (if x = j then 1 else 0) + (if y = j then 1 else 0) := by
    unfold occupancy
    rw [Finset.card_filter, Fin.sum_univ_two]
    simp [e]
  have hmu (x y : Fin 4) :
      μ (e.symm (x, y)) = if (x = 0 ∧ y = 3) ∨ (x = 2 ∧ y = 1) then 1 else 0 := by
    dsimp only [μ]
    rw [hocc, hocc, Fin.prod_univ_two]
    fin_cases x <;> fin_cases y <;> norm_num [e, p]
  rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm,
      ← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm] at hnc
  simp only [Fintype.sum_prod_type, hmu, hocc, Fin.sum_univ_four] at hnc
  norm_num at hnc

end IntervalUrns.Extensions
