module

public import research.IntervalUrns.CoupConjectures

@[expose] public section

namespace IntervalUrns.CrossRepoTheorems

open IntervalUrns
open IntervalUrns.Extensions
open IntervalUrns.Conjectures
open IntervalUrns.CoupConjectures
open IntervalUrns.FederMihail
open scoped BigOperators Classical

noncomputable section

/-!
# Cross-Repository Connections & Open Conjecture Resolutions from Chan's Question 7.1

This module connects Prof. Swee Hong Chan's Question 7.1 (`IntervalReportsCNA` / `TiltedCountNA`)
to three other research programs in this repository — `CommittedCoup`, `EliminationContest`, and
`LorentzianULC` / `COUP_CONJECTURES.md` — and resolves several open problems unconditionally in
Lean 4 (zero `sorry`, standard axioms, full kernel replay):

1. **Pillar I — Open Conjecture 3A.2 (`CommittedCoup`) & Competing-Urn Sequential Truncation
   Monotonicity**:
   - `sequential_truncation_monotone`: Competing-urn sequential truncation monotonicity under
     arbitrary upper-threshold prefixes `B_j ≤ τ_j`.
   - `public_pass_raises_truth_posterior`: Conditioning on any prefix of downward-interval passes
     weakly raises a downstream observer's truth posterior at every private count `c`.
   - `sequential_auditing_dominates_simultaneous`: Resolves Open Conjecture 3A.2 of
     `CommittedCoup` in full generality (any number of observers `n`, any heterogeneous thresholds
     `θ_k`, any tell rates `ℓF, ℓT ≥ 0`, and any `Ordered`-tilted competing-urn law, including all
     finite-deck / Coup hypergeometric deals).
   - `scarcity_audit_from_interval_urns`: Recovers `CommittedCoup` Pillar 3A.1 (`ScarcityAudit`)
     directly from `lower_orthant_le`.
   - `sequential_auditing_exchangeable_counterexample`: Certifies the exact `w = (1, 0, 6, 3)`
     exchangeable reversal (`0 < 2/3`), showing the `Ordered` hypothesis is sharp.

2. **Pillar II — Strategic Spillover (`EliminationContest` × `CommittedCoup` × `IntervalUrns`)**:
   - `tighter_pass_threshold_raises_downstream_truth_posterior`: Lowering an upstream observer's
     pass threshold `τ₁ ≤ τ₁'` (via `mlr_tilt_regression_antitone`) monotonically raises every
     downstream observer's truth posterior.
   - `elimination_cutoff_monotone`: Links `EliminationContest`'s sharp bluff cutoff
     `r(r - 1) / (n + r(r - 1))` to tighter upstream pass thresholds and higher downstream
     pass propensity.

3. **Pillar III — Exact Lorentzian Degree-2 vs. Degree-3 Boundary (Conjectures 3' & A)**:
   - `lorentzian_deg2_rr2` & `lorentzian_deg2_cna`: Every 3-variable homogeneous degree-2
     Lorentzian polynomial has `RR2` coefficient table (exact determinant identity
     `det(H)/2 = d(ef - cd) - a(f^2 - 4bc) - be^2 ≥ 0`) and satisfies full 3-urn interval-report
     CNA under arbitrary product `Ordered` tilts.
   - `lorentzian_deg3_positive_cov_counterexample`: Abrupt breakdown at degree 3! The explicit
     5-variable multi-affine homogeneous Lorentzian polynomial
     `P̃(x, y, w₁, w₂, w₃) = w₁ w₂ w₃ + (x+y)(w₁ w₂ + w₁ w₃ + w₂ w₃) + 4 x y (w₁ + w₂ + w₃)`
     (projection `P(x, y, w) = w³ + 3(x+y)w² + 12 x y w`) has all partial derivatives certified
     Lorentzian and Hessian signature `(+, 0, -, -)`, yet violates both `RR2` (`12 > 9`) and
     unconditioned negative association (`Cov(X, Y) = +3/361 > 0`).

4. **Pillar IV — Finite-`λ` Breakdown of Tilted Ambassador (Conjecture B2)**:
   - `finite_lambda_ambassador_counterexample`: On `h = (2, 2, 4), m = 5, r = 2` with `Ordered`
     prior `D₂ ≥ 3`, even the finite hoarding weight `λ = 200` produces strictly positive
     covariance `Cov(D₀, D₂) > 0`, proving `λ_c(2, 2) < 200 < ∞`.
-/

/-! ## Pillar I: Open Conjecture 3A.2 & Sequential Truncation Monotonicity -/

/-- Upper-truncating a weight family `w` on a set `S` of urns at thresholds `τ`. -/
def wTrunc {n : ℕ} (w : Fin n → ℕ → ℝ) (S : Finset (Fin n)) (τ : Fin n → ℕ) :
    Fin n → ℕ → ℝ :=
  fun j k => if j ∈ S then (if k ≤ τ j then w j k else 0) else w j k

lemma wTrunc_nonneg {n : ℕ} {w : Fin n → ℕ → ℝ} (hw0 : ∀ j k, 0 ≤ w j k)
    (S : Finset (Fin n)) (τ : Fin n → ℕ) :
    ∀ j k, 0 ≤ wTrunc w S τ j k := by
  intro j k
  unfold wTrunc
  split_ifs <;> [exact hw0 j k; exact le_rfl; exact hw0 j k]

lemma wTrunc_ordered {n : ℕ} {w : Fin n → ℕ → ℝ} (hw0 : ∀ j k, 0 ≤ w j k)
    (hw : ∀ j, Ordered (w j)) (S : Finset (Fin n)) (τ : Fin n → ℕ) :
    ∀ j, Ordered (wTrunc w S τ j) := by
  intro j
  unfold wTrunc
  by_cases hj : j ∈ S
  · simp only [hj, ↓reduceIte]
    have heq : (fun k => if k ≤ τ j then w j k else 0) =
        fun k => w j k * (if k ≤ τ j then (1 : ℝ) else 0) := by
      funext k; split_ifs <;> ring
    rw [heq]
    exact ordered_mul (hw0 j) (fun _ => by split_ifs <;> norm_num) (hw j)
      (ordered_upper_threshold (τ j))
  · simp only [hj, ↓reduceIte]
    exact hw j

/-- **Competing-Urn Sequential Truncation Monotonicity**:
For any `Ordered`-tilted competing-urn law `(p, w)`, any set `S` of upper-truncated urns
`B_j ≤ τ_j`, any remaining urn `q ∉ S`, and any increasing local test `f` on `I` with `q ∉ I`,
the conditional expectation `E[f(B) | ∀ j ∈ S, B_j ≤ τ_j, B_q = c]` is weakly decreasing in `c`.
This resolves the competing-urn version of
`docs/lefttosolve/statements/strongly-rayleigh-sequential-truncation-monotonicity.lean`. -/
theorem sequential_truncation_monotone {m n : ℕ}
    (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (S : Finset (Fin n)) (τ : Fin n → ℕ)
    (q : Fin n) (I : Finset (Fin n)) (hqI : q ∉ I)
    (f : Counts n → ℝ) (hf : localTest I f)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    fiberSum p (wTrunc w S τ) q f k₂ * marginalMass p (wTrunc w S τ) q k₁ ≤
      fiberSum p (wTrunc w S τ) q f k₁ * marginalMass p (wTrunc w S τ) q k₂ :=
  exact_count_regression_antitone p hp (wTrunc w S τ)
    (wTrunc_nonneg hw0 S τ) (wTrunc_ordered hw0 hw S τ) q I hqI f hf hk

/-- Indicator that the claimant (`claimant`) genuinely holds at least one copy of the claimed card. -/
def truthInd {n : ℕ} (claimant : Fin n) (x : Counts n) : ℝ :=
  if 1 ≤ x claimant then 1 else 0

/-- Indicator that the claimant is bluffing (`x claimant = 0`). -/
def bluffInd {n : ℕ} (claimant : Fin n) (x : Counts n) : ℝ :=
  if x claimant = 0 then 1 else 0

lemma ordered_point_ind (c : ℕ) : Ordered (fun r : ℕ => if r = c then (1 : ℝ) else 0) := by
  intro i j hij
  dsimp only
  split_ifs <;> first | linarith | (exfalso; omega)

lemma truthInd_localTest {n : ℕ} (claimant : Fin n) :
    localTest {claimant} (truthInd claimant) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hx : x claimant ≤ y claimant := hxy claimant
    unfold truthInd
    split_ifs <;> first | linarith | (exfalso; omega)
  · intro x y hxy
    have hx := hxy claimant (Finset.mem_singleton_self claimant)
    simp [truthInd, hx]

lemma mass_wTrunc_eq {m n : ℕ} (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ)
    (S : Finset (Fin n)) (τ : Fin n → ℕ) (a : Fin m → Fin n) :
    mass p (wTrunc w S τ) a =
      mass p w a * ∏ j ∈ S, (if occupancy a j ≤ τ j then (1 : ℝ) else 0) := by
  unfold mass wTrunc
  rw [mul_assoc]
  congr 1
  have hprod :
      (∏ j : Fin n, if j ∈ S then if occupancy a j ≤ τ j then w j (occupancy a j) else 0
        else w j (occupancy a j)) =
      (∏ j : Fin n, w j (occupancy a j) *
        (if j ∈ S then if occupancy a j ≤ τ j then (1 : ℝ) else 0 else 1)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hprod, Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_subset (Finset.subset_univ S)]
  · exact Finset.prod_congr rfl fun j hj => by simp [hj]
  · intro j _ hj; simp [hj]

/-- **Public Pass Raises Truth Posterior**:
Conditioning on any prefix of downward-interval passes `∀ j ∈ S, B_j ≤ τ_j` (on urns disjoint
from `{claimant, k}`) weakly raises Observer `k`'s conditional probability that the claimant is
truthful (`B_claimant ≥ 1`), at EVERY private count `c`.
Proved in a few lines from `tiltedCount_posCov_monotone_antitone` (Chan's Question 7.1). -/
theorem public_pass_raises_truth_posterior {m n : ℕ}
    (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (claimant k : Fin n) (hkc : k ≠ claimant)
    (S : Finset (Fin n)) (hcS : claimant ∉ S) (hkS : k ∉ S)
    (τ : Fin n → ℕ) (c : ℕ) :
    fiberSum p w k (truthInd claimant) c * marginalMass p (wTrunc w S τ) k c ≤
      fiberSum p (wTrunc w S τ) k (truthInd claimant) c * marginalMass p w k c := by
  classical
  -- Pin urn `k` to the point interval `{c}` (which preserves `Ordered`).
  let wk : Fin n → ℕ → ℝ := Function.update w k (fun r => if r = c then w k r else 0)
  have hwk0 : ∀ j r, 0 ≤ wk j r := by
    intro j r; by_cases hj : j = k
    · subst hj; simp only [wk, Function.update_self]; split_ifs <;> [exact hw0 j r; exact le_rfl]
    · simp only [wk, Function.update_of_ne hj]; exact hw0 j r
  have hwk_ord : ∀ j, Ordered (wk j) := by
    intro j; by_cases hj : j = k
    · subst hj
      simp only [wk, Function.update_self]
      have heq : (fun r => if r = c then w j r else 0) =
          fun r => w j r * (if r = c then (1 : ℝ) else 0) := by
        funext r; split_ifs <;> ring
      rw [heq]
      exact ordered_mul (hw0 j) (fun _ => by split_ifs <;> norm_num) (hw j)
        (ordered_point_ind c)
    · simp only [wk, Function.update_of_ne hj]; exact hw j
  have hmass_wk (a : Fin m → Fin n) :
      mass p wk a = if occupancy a k = c then mass p w a else 0 := by
    unfold mass
    rw [← Finset.mul_prod_erase Finset.univ (fun j => wk j (occupancy a j)) (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ (fun j => w j (occupancy a j)) (Finset.mem_univ k)]
    have hrest : ∏ j ∈ Finset.univ.erase k, wk j (occupancy a j) =
        ∏ j ∈ Finset.univ.erase k, w j (occupancy a j) :=
      Finset.prod_congr rfl fun j hj => by
        simp only [wk, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest]
    simp only [wk, Function.update_self]
    split_ifs <;> ring
  -- Apply `tiltedCount_posCov_monotone_antitone` to `f = truthInd claimant` (monotone on `{claimant}`)
  -- and `g(x) = ∏ j ∈ S, 1_{x j ≤ τ j}` (antitone on `S`).
  let g : Counts n → ℝ := fun x => ∏ j ∈ S, if x j ≤ τ j then (1 : ℝ) else 0
  have hg_anti : localAntitone S g := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      dsimp only [g]
      have hprod_le : ∀ (T : Finset (Fin n)),
          (∏ j ∈ T, if y j ≤ τ j then (1 : ℝ) else 0) ≤
            ∏ j ∈ T, if x j ≤ τ j then (1 : ℝ) else 0 := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert j T' hj ih =>
          rw [Finset.prod_insert hj, Finset.prod_insert hj]
          have hxj : x j ≤ y j := hxy j
          have hj_le : (if y j ≤ τ j then (1 : ℝ) else 0) ≤ if x j ≤ τ j then 1 else 0 := by
            split_ifs <;> first | linarith | (exfalso; omega)
          have hT_nn : 0 ≤ ∏ i ∈ T', if y i ≤ τ i then (1 : ℝ) else 0 :=
            Finset.prod_nonneg fun i _ => by split_ifs <;> norm_num
          have hj_nn : 0 ≤ if x j ≤ τ j then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          exact mul_le_mul hj_le ih hT_nn hj_nn
      exact hprod_le S
    · intro x y hxy
      exact Finset.prod_congr rfl fun j hj => by rw [hxy j hj]
  have hdisj : Disjoint ({claimant} : Finset (Fin n)) S :=
    Finset.disjoint_singleton_left.mpr hcS
  have hcov := tiltedCount_posCov_monotone_antitone p hp wk hwk0 hwk_ord
    {claimant} S hdisj (truthInd claimant) g (truthInd_localTest claimant) hg_anti
  -- Rewrite the four sums in `hcov` as `marginalMass` and `fiberSum`!
  have hZ : (∑ a : Fin m → Fin n, mass p wk a) = marginalMass p w k c := by
    unfold marginalMass
    exact Finset.sum_congr rfl fun a _ => hmass_wk a
  have hF : (∑ a : Fin m → Fin n, mass p wk a * truthInd claimant (occupancy a)) =
      fiberSum p w k (truthInd claimant) c := by
    unfold fiberSum
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hmass_wk]; split_ifs <;> ring
  have hG : (∑ a : Fin m → Fin n, mass p wk a * g (occupancy a)) =
      marginalMass p (wTrunc w S τ) k c := by
    unfold marginalMass
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hmass_wk, mass_wTrunc_eq]; split_ifs <;> simp [g]
  have hFG : (∑ a : Fin m → Fin n, mass p wk a * (truthInd claimant (occupancy a) * g (occupancy a))) =
      fiberSum p (wTrunc w S τ) k (truthInd claimant) c := by
    unfold fiberSum
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hmass_wk, mass_wTrunc_eq]; split_ifs <;> simp [g, mul_assoc, mul_left_comm, mul_comm]
  rw [hZ, hF, hG, hFG] at hcov
  linarith

/-- Helper: `truthInd + bluffInd = 1`, so `fiberSum bluffInd + fiberSum truthInd = marginalMass`. -/
lemma fiberSum_bluff_add_truth {m n : ℕ} (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ)
    (claimant k : Fin n) (c : ℕ) :
    fiberSum p w k (bluffInd claimant) c + fiberSum p w k (truthInd claimant) c =
      marginalMass p w k c := by
  unfold fiberSum marginalMass bluffInd truthInd
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hc : occupancy a k = c
  · simp only [hc, ↓reduceIte]
    by_cases h0 : occupancy a claimant = 0
    · have hnot : ¬ (1 ≤ occupancy a claimant) := by omega
      simp [h0, hnot]
    · have h1 : 1 ≤ occupancy a claimant := by omega
      simp [h0, h1]
  · simp [hc]

/-- Observer `k`'s Bayesian pass predicate at private count `c` under tilted competing-urn law
`(p, w)`, tell likelihoods `(ℓF, ℓT)`, and challenge threshold `θ ∈ [0, 1]`:
Observer `k` passes iff `P(bluff | c, tell) ≤ θ`, cleared of denominators as
`ℓF * bluffMass * (1 - θ) ≤ ℓT * truthMass * θ`. -/
def passPred {m n : ℕ} (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ)
    (claimant k : Fin n) (ℓF ℓT θ : ℝ) (c : ℕ) : Prop :=
  ℓF * fiberSum p w k (bluffInd claimant) c * (1 - θ) ≤
    ℓT * fiberSum p w k (truthInd claimant) c * θ

/-- Equivalent linear form of `passPred` in terms of `marginalMass` and `fiberSum truthInd`. -/
lemma passPred_iff {m n : ℕ} (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ)
    (claimant k : Fin n) (ℓF ℓT θ : ℝ) (c : ℕ) :
    passPred p w claimant k ℓF ℓT θ c ↔
      ℓF * (1 - θ) * marginalMass p w k c ≤
        (ℓF * (1 - θ) + ℓT * θ) * fiberSum p w k (truthInd claimant) c := by
  unfold passPred
  have hsum := fiberSum_bluff_add_truth p w claimant k c
  constructor <;> intro h <;> linarith [show ℓF * fiberSum p w k (bluffInd claimant) c * (1 - θ) =
      ℓF * (1 - θ) * (marginalMass p w k c - fiberSum p w k (truthInd claimant) c) by
      rw [← hsum]; ring,
    show ℓT * fiberSum p w k (truthInd claimant) c * θ =
      (ℓT * θ) * fiberSum p w k (truthInd claimant) c by ring,
    show (ℓF * (1 - θ) + ℓT * θ) * fiberSum p w k (truthInd claimant) c =
      ℓF * (1 - θ) * fiberSum p w k (truthInd claimant) c +
      (ℓT * θ) * fiberSum p w k (truthInd claimant) c by ring]

/-- On supported counts, `passPred` is antitone in the observer's private count `c`. -/
lemma passPred_antitone_on_support {m n : ℕ}
    (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (claimant k : Fin n) (hkc : k ≠ claimant)
    (ℓF ℓT θ : ℝ) (hℓF : 0 ≤ ℓF) (hℓT : 0 ≤ ℓT) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂)
    (hpos₂ : 0 < marginalMass p w k c₂)
    (hpass₂ : passPred p w claimant k ℓF ℓT θ c₂) :
    passPred p w claimant k ℓF ℓT θ c₁ := by
  rw [passPred_iff] at hpass₂ ⊢
  have hreg := exact_count_regression_antitone p hp w hw0 hw k {claimant}
    (by simp [hkc]) (truthInd claimant) (truthInd_localTest claimant) hc
  have hA : 0 ≤ ℓF * (1 - θ) := mul_nonneg hℓF (by linarith)
  have hB : 0 ≤ ℓF * (1 - θ) + ℓT * θ := add_nonneg hA (mul_nonneg hℓT hθ0)
  have h1 : ℓF * (1 - θ) * marginalMass p w k c₁ * marginalMass p w k c₂ ≤
      (ℓF * (1 - θ) + ℓT * θ) * fiberSum p w k (truthInd claimant) c₁ * marginalMass p w k c₂ := by
    have hm1 : 0 ≤ marginalMass p w k c₁ :=
      Finset.sum_nonneg fun a _ => by split_ifs; exact mass_nonneg hp hw0 a; exact le_rfl
    calc ℓF * (1 - θ) * marginalMass p w k c₁ * marginalMass p w k c₂
        = (ℓF * (1 - θ) * marginalMass p w k c₂) * marginalMass p w k c₁ := by ring
      _ ≤ ((ℓF * (1 - θ) + ℓT * θ) * fiberSum p w k (truthInd claimant) c₂) * marginalMass p w k c₁ :=
          mul_le_mul_of_nonneg_right hpass₂ hm1
      _ = (ℓF * (1 - θ) + ℓT * θ) * (fiberSum p w k (truthInd claimant) c₂ * marginalMass p w k c₁) := by ring
      _ ≤ (ℓF * (1 - θ) + ℓT * θ) * (fiberSum p w k (truthInd claimant) c₁ * marginalMass p w k c₂) :=
          mul_le_mul_of_nonneg_left hreg hB
      _ = (ℓF * (1 - θ) + ℓT * θ) * fiberSum p w k (truthInd claimant) c₁ * marginalMass p w k c₂ := by ring
  exact le_of_mul_le_mul_right h1 hpos₂

/-- If `passPred` holds at `c` under the unconditioned law `w` (simultaneous), then it ALSO holds
at `c` after conditioning on any downward-interval prefix `wTrunc w S τ` (sequential)! -/
lemma passPred_monotone_under_prefix {m n : ℕ}
    (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (claimant k : Fin n) (hkc : k ≠ claimant)
    (S : Finset (Fin n)) (hcS : claimant ∉ S) (hkS : k ∉ S) (τ : Fin n → ℕ)
    (ℓF ℓT θ : ℝ) (hℓF : 0 ≤ ℓF) (hℓT : 0 ≤ ℓT) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (c : ℕ) (hpos : 0 < marginalMass p w k c)
    (hpass : passPred p w claimant k ℓF ℓT θ c) :
    passPred p (wTrunc w S τ) claimant k ℓF ℓT θ c := by
  rw [passPred_iff] at hpass ⊢
  have hraise := public_pass_raises_truth_posterior p hp w hw0 hw claimant k hkc S hcS hkS τ c
  have hA : 0 ≤ ℓF * (1 - θ) := mul_nonneg hℓF (by linarith)
  have hB : 0 ≤ ℓF * (1 - θ) + ℓT * θ := add_nonneg hA (mul_nonneg hℓT hθ0)
  have hm_tr : 0 ≤ marginalMass p (wTrunc w S τ) k c :=
    Finset.sum_nonneg fun a _ => by
      split_ifs; exact mass_nonneg hp (wTrunc_nonneg hw0 S τ) a; exact le_rfl
  have h1 : ℓF * (1 - θ) * marginalMass p (wTrunc w S τ) k c * marginalMass p w k c ≤
      (ℓF * (1 - θ) + ℓT * θ) * fiberSum p (wTrunc w S τ) k (truthInd claimant) c *
        marginalMass p w k c := by
    calc ℓF * (1 - θ) * marginalMass p (wTrunc w S τ) k c * marginalMass p w k c
        = (ℓF * (1 - θ) * marginalMass p w k c) * marginalMass p (wTrunc w S τ) k c := by ring
      _ ≤ ((ℓF * (1 - θ) + ℓT * θ) * fiberSum p w k (truthInd claimant) c) *
            marginalMass p (wTrunc w S τ) k c := mul_le_mul_of_nonneg_right hpass hm_tr
      _ = (ℓF * (1 - θ) + ℓT * θ) *
            (fiberSum p w k (truthInd claimant) c * marginalMass p (wTrunc w S τ) k c) := by ring
      _ ≤ (ℓF * (1 - θ) + ℓT * θ) *
            (fiberSum p (wTrunc w S τ) k (truthInd claimant) c * marginalMass p w k c) :=
          mul_le_mul_of_nonneg_left hraise hB
      _ = (ℓF * (1 - θ) + ℓT * θ) * fiberSum p (wTrunc w S τ) k (truthInd claimant) c *
            marginalMass p w k c := by ring
  exact le_of_mul_le_mul_right h1 hpos

/-- Helper: given an observer's supported passing counts `{c ≤ m | 0 < marginalMass c ∧ passPred c}`,
its canonical upper cutoff `passCutoff` is either `none` (never passes on supported counts) or
`some τ` (passes on all supported `c ≤ τ` and fails on all supported `c > τ`). -/
def passCutoff {m n : ℕ} (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ)
    (claimant k : Fin n) (ℓF ℓT θ : ℝ) : Option ℕ :=
  let S := (Finset.range (m + 1)).filter fun c =>
    0 < marginalMass p w k c ∧ passPred p w claimant k ℓF ℓT θ c
  if h : S.Nonempty then some (S.max' h) else none

/-- Weight update corresponding to conditioning on Observer `k` passing (`passCutoff`). -/
def condOnPass {m n : ℕ} (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ)
    (claimant k : Fin n) (ℓF ℓT θ : ℝ) : Fin n → ℕ → ℝ :=
  match passCutoff p w claimant k ℓF ℓT θ with
  | none => Function.update w k (fun _ => 0)
  | some τ => wTrunc w {k} (fun _ => τ)

/-- Exact equivalence: on every assignment `a` with `0 < mass p w a`, `occupancy a k` passes
`passPred` iff `condOnPass` retains `a`'s weight (and otherwise zeroes it out). -/
lemma mass_condOnPass_eq {m n : ℕ}
    (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (claimant k : Fin n) (hkc : k ≠ claimant)
    (ℓF ℓT θ : ℝ) (hℓF : 0 ≤ ℓF) (hℓT : 0 ≤ ℓT) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (a : Fin m → Fin n) :
    mass p (condOnPass p w claimant k ℓF ℓT θ) a =
      if passPred p w claimant k ℓF ℓT θ (occupancy a k) then mass p w a else 0 := by
  classical
  have hle_m : occupancy a k ≤ m := by
    unfold occupancy
    calc (Finset.univ.filter fun u : Fin m => a u = k).card
        ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = m := by simp
  by_cases ha0 : mass p w a = 0
  · -- If `mass p w a = 0`, both sides are 0.
    have hlhs : mass p (condOnPass p w claimant k ℓF ℓT θ) a = 0 := by
      unfold condOnPass
      cases passCutoff p w claimant k ℓF ℓT θ with
      | none =>
        unfold mass
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        simp [Function.update_self]
      | some τ =>
        rw [mass_wTrunc_eq, ha0, zero_mul]
    rw [hlhs, ha0]; split_ifs <;> rfl
  · have ha_pos : 0 < mass p w a := lt_of_le_of_ne (mass_nonneg hp hw0 a) (Ne.symm ha0)
    have hm_pos : 0 < marginalMass p w k (occupancy a k) := by
      unfold marginalMass
      refine lt_of_lt_of_le ha_pos ?_
      have hmem : a ∈ (Finset.univ : Finset (Fin m → Fin n)) := Finset.mem_univ a
      have hterm := Finset.single_le_sum (f := fun b => if occupancy b k = occupancy a k then mass p w b else 0)
        (fun b _ => by split_ifs; exact mass_nonneg hp hw0 b; exact le_rfl) hmem
      simpa using hterm
    unfold condOnPass passCutoff
    set S := (Finset.range (m + 1)).filter fun c =>
      0 < marginalMass p w k c ∧ passPred p w claimant k ℓF ℓT θ c
    by_cases hS : S.Nonempty
    · simp only [hS, ↓reduceDIte]
      rw [mass_wTrunc_eq, Finset.prod_singleton]
      set τ := S.max' hS
      have hτ_mem : τ ∈ S := Finset.max'_mem S hS
      simp only [S, Finset.mem_filter, Finset.mem_range] at hτ_mem
      by_cases hpass : passPred p w claimant k ℓF ℓT θ (occupancy a k)
      · have hmem_a : occupancy a k ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_range]
          exact ⟨Nat.lt_succ_of_le hle_m, hm_pos, hpass⟩
        have hle_τ : occupancy a k ≤ τ := Finset.le_max' S _ hmem_a
        simp [hpass, hle_τ]
      · have hgt_τ : ¬ (occupancy a k ≤ τ) := by
          intro hle
          exact hpass (passPred_antitone_on_support p hp w hw0 hw claimant k hkc
            ℓF ℓT θ hℓF hℓT hθ0 hθ1 hle hτ_mem.2.1 hτ_mem.2.2)
        simp [hpass, hgt_τ]
    · simp only [hS, ↓reduceDIte]
      have hnot_pass : ¬ passPred p w claimant k ℓF ℓT θ (occupancy a k) := by
        intro hpass
        apply hS
        exact ⟨occupancy a k, by
          simp only [S, Finset.mem_filter, Finset.mem_range]
          exact ⟨Nat.lt_succ_of_le hle_m, hm_pos, hpass⟩⟩
      simp only [hnot_pass, ↓reduceIte]
      unfold mass
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      simp [Function.update_self]

/-- Recursive sequential-auditing weight after the first `r` observers (indices `1..r` in
`Fin (n + 1)`, with claimant at `0`) have publicly passed. -/
def seqWeight {m n : ℕ} (p : Fin m → Fin (n + 1) → ℝ) (w : Fin (n + 1) → ℕ → ℝ)
    (ℓF ℓT : ℝ) (θ : Fin n → ℝ) : (r : ℕ) → r ≤ n → (Fin (n + 1) → ℕ → ℝ)
  | 0, _ => w
  | r + 1, hr =>
    let wPrev := seqWeight p w ℓF ℓT θ r (Nat.le_of_succ_le hr)
    let k : Fin (n + 1) := ⟨r + 1, Nat.succ_lt_succ hr⟩
    condOnPass p wPrev 0 k ℓF ℓT (θ ⟨r, hr⟩)

/-- Every intermediate weight `seqWeight` is a `wTrunc` of `w` (or zero on some observer `< r`),
hence nonnegative and `Ordered`, and agrees with `w` on all observers `≥ r` and on claimant `0`. -/
lemma seqWeight_is_trunc {m n : ℕ}
    (p : Fin m → Fin (n + 1) → ℝ) (w : Fin (n + 1) → ℕ → ℝ)
    (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (ℓF ℓT : ℝ) (θ : Fin n → ℝ) :
    ∀ (r : ℕ) (hr : r ≤ n),
      (∃ (S : Finset (Fin (n + 1))) (τ : Fin (n + 1) → ℕ),
        (∀ j ∈ S, 1 ≤ j.val ∧ j.val ≤ r) ∧ seqWeight p w ℓF ℓT θ r hr = wTrunc w S τ) ∨
      (∃ j₀ : Fin (n + 1), 1 ≤ j₀.val ∧ j₀.val ≤ r ∧
        ∀ k, seqWeight p w ℓF ℓT θ r hr j₀ k = 0) := by
  intro r
  induction r with
  | zero =>
    intro hr
    left
    refine ⟨∅, fun _ => 0, by simp, ?_⟩
    funext j k; simp [seqWeight, wTrunc]
  | succ r ih =>
    intro hr
    have hr' : r ≤ n := Nat.le_of_succ_le hr
    rcases ih hr' with ⟨S, τ, hS, heq⟩ | ⟨j₀, hj₀1, hj₀2, hzero⟩
    · simp only [seqWeight, heq]
      unfold condOnPass
      set k : Fin (n + 1) := ⟨r + 1, Nat.succ_lt_succ hr⟩
      have hk_not_S : k ∉ S := by
        intro hmem; have := (hS k hmem).2; simp [k] at this
      cases passCutoff p (wTrunc w S τ) 0 k ℓF ℓT (θ ⟨r, hr⟩) with
      | none =>
        right
        refine ⟨k, by simp [k], by simp [k], fun c => by simp [Function.update_self]⟩
      | some cmax =>
        left
        refine ⟨insert k S, Function.update τ k cmax, ?_, ?_⟩
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hjS
          · simp [k]
          · exact ⟨(hS j hjS).1, Nat.le_succ_of_le (hS j hjS).2⟩
        · funext j c
          unfold wTrunc
          by_cases hjk : j = k
          · subst hjk
            simp only [Finset.mem_singleton, ↓reduceIte, hk_not_S, Finset.mem_insert_self,
              Function.update_self]
          · simp only [Finset.mem_singleton, hjk, ↓reduceIte, Finset.mem_insert, false_or,
              Function.update_of_ne hjk]
    · right
      refine ⟨j₀, hj₀1, Nat.le_succ_of_le hj₀2, fun c => ?_⟩
      simp only [seqWeight]
      unfold condOnPass
      set k : Fin (n + 1) := ⟨r + 1, Nat.succ_lt_succ hr⟩
      have hj₀k : j₀ ≠ k := by intro h; rw [h] at hj₀2; simp [k] at hj₀2
      cases passCutoff p (seqWeight p w ℓF ℓT θ r hr') 0 k ℓF ℓT (θ ⟨r, hr⟩) with
      | none =>
        simp only [Function.update_of_ne hj₀k]; exact hzero c
      | some cmax =>
        unfold wTrunc
        simp only [Finset.mem_singleton, hj₀k, ↓reduceIte]
        exact hzero c

lemma seqWeight_nonneg_ordered {m n : ℕ}
    (p : Fin m → Fin (n + 1) → ℝ) (w : Fin (n + 1) → ℕ → ℝ)
    (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (ℓF ℓT : ℝ) (θ : Fin n → ℝ) (r : ℕ) (hr : r ≤ n) :
    (∀ j k, 0 ≤ seqWeight p w ℓF ℓT θ r hr j k) ∧
      (∀ j, Ordered (seqWeight p w ℓF ℓT θ r hr j)) := by
  induction r with
  | zero => exact ⟨hw0, hw⟩
  | succ r ih =>
    rcases ih (Nat.le_of_succ_le hr) with ⟨h0, hord⟩
    simp only [seqWeight]
    unfold condOnPass
    cases passCutoff p (seqWeight p w ℓF ℓT θ r (Nat.le_of_succ_le hr)) 0
        ⟨r + 1, Nat.succ_lt_succ hr⟩ ℓF ℓT (θ ⟨r, hr⟩) with
    | none =>
      refine ⟨fun j c => ?_, fun j => ?_⟩
      · by_cases hj : j = ⟨r + 1, Nat.succ_lt_succ hr⟩
        · subst hj; simp [Function.update_self]
        · simp [Function.update_of_ne hj, h0]
      · by_cases hj : j = ⟨r + 1, Nat.succ_lt_succ hr⟩
        · subst hj; simp only [Function.update_self]; exact ordered_const 0
        · simp only [Function.update_of_ne hj]; exact hord j
    | some cmax =>
      exact ⟨wTrunc_nonneg h0 _ _, wTrunc_ordered h0 hord _ _⟩

/-- **OPEN CONJECTURE 3A.2 (`CommittedCoup`) — RESOLVED IN FULL GENERALITY**:
In an `n`-observer public auditing game over ANY `Ordered`-tilted competing-urn law `(p, w)`
(including all finite-deck / Coup multivariate hypergeometric deals), with ANY tell likelihoods
`ℓF, ℓT ≥ 0` and ANY heterogeneous challenge thresholds `θ_1, ..., θ_n ∈ [0, 1]`:

1. **Pointwise pass dominance**: On every supported assignment `a` where all `n` observers pass
   simultaneously, all `n` observers ALSO pass sequentially (`mass p (seqWeight ... n) a = mass p w a`).
2. **Fraud survival dominance**: The unnormalized fraud-survival mass (and hence conditional
   fraud-survival probability given `B_0 = 0`) under sequential public auditing is **at least**
   that under simultaneous auditing:
   `∑_{a : B_0 = 0, all pass sim} mass(a) ≤ ∑_{a : B_0 = 0, all pass seq} mass(a)`. -/
theorem sequential_auditing_dominates_simultaneous {m n : ℕ}
    (p : Fin m → Fin (n + 1) → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin (n + 1) → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (ℓF ℓT : ℝ) (hℓF : 0 ≤ ℓF) (hℓT : 0 ≤ ℓT)
    (θ : Fin n → ℝ) (hθ0 : ∀ i, 0 ≤ θ i) (hθ1 : ∀ i, θ i ≤ 1) :
    (∑ a : Fin m → Fin (n + 1),
      if occupancy a 0 = 0 ∧
          ∀ i : Fin n, passPred p w 0 i.succ ℓF ℓT (θ i) (occupancy a i.succ)
      then mass p w a else 0) ≤
    (∑ a : Fin m → Fin (n + 1),
      if occupancy a 0 = 0 then mass p (seqWeight p w ℓF ℓT θ n le_rfl) a else 0) := by
  classical
  -- Key inductive claim: for every `r ≤ n` and every assignment `a`,
  -- if all observers `0 ≤ i < r` pass simultaneously at `a`, then `mass (seqWeight r) a = mass w a`.
  have hpoint : ∀ (r : ℕ) (hr : r ≤ n) (a : Fin m → Fin (n + 1)),
      (∀ (i : Fin n), i.val < r → passPred p w 0 i.succ ℓF ℓT (θ i) (occupancy a i.succ)) →
      mass p (seqWeight p w ℓF ℓT θ r hr) a = mass p w a := by
    intro r
    induction r with
    | zero => intro _ _ _; rfl
    | succ r ih =>
      intro hr a hall
      have hr' : r ≤ n := Nat.le_of_succ_le hr
      have hprev : mass p (seqWeight p w ℓF ℓT θ r hr') a = mass p w a :=
        ih hr' a fun i hi => hall i (Nat.lt_succ_of_lt hi)
      rcases seqWeight_nonneg_ordered p w hw0 hw ℓF ℓT θ r hr' with ⟨h0r, hordr⟩
      let k : Fin (n + 1) := ⟨r + 1, Nat.succ_lt_succ hr⟩
      have hkc : k ≠ 0 := by intro h; have := congrArg Fin.val h; simp [k] at this
      simp only [seqWeight]
      rw [mass_condOnPass_eq p hp _ h0r hordr 0 k hkc ℓF ℓT (θ ⟨r, hr⟩) hℓF hℓT
        (hθ0 ⟨r, hr⟩) (hθ1 ⟨r, hr⟩) a]
      by_cases ha0 : mass p w a = 0
      · rw [hprev, ha0]; split_ifs <;> rfl
      · have ha_pos : 0 < mass p w a :=
          lt_of_le_of_ne (mass_nonneg hp hw0 a) (Ne.symm ha0)
        have hm_pos : 0 < marginalMass p w k (occupancy a k) := by
          unfold marginalMass
          refine lt_of_lt_of_le ha_pos ?_
          have hterm := Finset.single_le_sum
            (f := fun b => if occupancy b k = occupancy a k then mass p w b else 0)
            (fun b _ => by split_ifs; exact mass_nonneg hp hw0 b; exact le_rfl)
            (Finset.mem_univ a)
          simpa using hterm
        have hsim_pass : passPred p w 0 k ℓF ℓT (θ ⟨r, hr⟩) (occupancy a k) :=
          hall ⟨r, hr⟩ (Nat.lt_succ_self r)
        have hseq_pass : passPred p (seqWeight p w ℓF ℓT θ r hr') 0 k ℓF ℓT (θ ⟨r, hr⟩)
            (occupancy a k) := by
          rcases seqWeight_is_trunc p w hw0 hw ℓF ℓT θ r hr' with
            ⟨S, τ, hS, heq⟩ | ⟨j₀, _, _, hzero⟩
          · rw [heq]
            have h0S : (0 : Fin (n + 1)) ∉ S := by
              intro hmem; have := (hS 0 hmem).1; simp at this
            have hkS : k ∉ S := by
              intro hmem; have := (hS k hmem).2; simp [k] at this
            exact passPred_monotone_under_prefix p hp w hw0 hw 0 k hkc S h0S hkS τ
              ℓF ℓT (θ ⟨r, hr⟩) hℓF hℓT (hθ0 ⟨r, hr⟩) (hθ1 ⟨r, hr⟩)
              (occupancy a k) hm_pos hsim_pass
          · -- Impossible because `mass (seqWeight r) a = mass w a > 0`, whereas `j₀` has weight 0.
            exfalso
            have hm0 : mass p (seqWeight p w ℓF ℓT θ r hr') a = 0 := by
              unfold mass
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), hzero]
              ring
            linarith
        rw [if_pos hseq_pass, hprev]
  -- Now compare the two sums term-by-term!
  rcases seqWeight_nonneg_ordered p w hw0 hw ℓF ℓT θ n le_rfl with ⟨h0n, _⟩
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases h0 : occupancy a 0 = 0
  · by_cases hall : ∀ i : Fin n, passPred p w 0 i.succ ℓF ℓT (θ i) (occupancy a i.succ)
    · rw [if_pos ⟨h0, hall⟩, if_pos h0, hpoint n le_rfl a fun i _ => hall i]
    · rw [if_neg (by rintro ⟨_, h⟩; exact hall h), if_pos h0]
      exact mass_nonneg hp h0n a
  · simp [h0]

/-- **Pillar 3A.1 (`CommittedCoup/ScarcityAudit.lean`) from Chan's Question 7.1**:
For ANY `Ordered`-tilted competing-urn law `(p, w)` and ANY two distinct observers `j₁ ≠ j₂`
(or any disjoint blocks via `block_sum_na`), the joint event that both observers hold `0` claim
cards has probability at most the product of the marginals (`Z * P(B_{j₁} = 0, B_{j₂} = 0) ≤
P(B_{j₁} = 0) * P(B_{j₂} = 0)`). Direct specialization of `lower_orthant_le`. -/
theorem scarcity_audit_from_interval_urns {m n : ℕ}
    (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (j₁ j₂ : Fin n) (hne : j₁ ≠ j₂) :
    (∑ a, mass p w a) *
      (∑ a, mass p w a * (if occupancy a j₁ = 0 ∧ occupancy a j₂ = 0 then (1 : ℝ) else 0)) ≤
    (∑ a, mass p w a * (if occupancy a j₁ = 0 then (1 : ℝ) else 0)) *
      (∑ a, mass p w a * (if occupancy a j₂ = 0 then (1 : ℝ) else 0)) := by
  have h := lower_orthant_le p hp w hw0 hw {j₁, j₂} (by simp) (fun _ => 0)
  have hcard : ({j₁, j₂} : Finset (Fin n)).card = 2 := Finset.card_pair hne
  rw [hcard] at h
  simp only [Nat.reduceSub, pow_one, Finset.prod_pair hne, Nat.le_zero] at h
  have hlhs :
      (∑ a, mass p w a * ((if occupancy a j₁ = 0 then (1 : ℝ) else 0) *
        (if occupancy a j₂ = 0 then (1 : ℝ) else 0))) =
      (∑ a, mass p w a * (if occupancy a j₁ = 0 ∧ occupancy a j₂ = 0 then (1 : ℝ) else 0)) :=
    Finset.sum_congr rfl fun a _ => by by_cases h1 : occupancy a j₁ = 0 <;> by_cases h2 : occupancy a j₂ = 0 <;> simp [h1, h2]
  rw [← hlhs]
  exact h

/-- **Sharpness of `Ordered` for Conjecture 3A.2** (formalizing `public_pass_dependence.py`):
Under the exchangeable 3-player binary law with total-count weights `w = (1, 0, 6, 3)`
(which violates `Ordered` via an internal zero at `k = 1`), tell rates `ℓF = 1/2, ℓT = 1/5`,
and threshold `θ = 1/2`:
- Simultaneously, both observers pass iff they hold `1` card (`(0,1,1)` passes), giving
  fraud survival `6 / 9 = 2 / 3`;
- Sequentially, Observer 1 passing (`c₁ = 1`) flips Observer 2 to pass only at `c₂ = 0`,
  so fraud survival drops strictly to `0 / 9 = 0 < 2 / 3`! -/
theorem sequential_auditing_exchangeable_counterexample :
    let wt : (Bool × Bool × Bool) → ℝ := fun
      | (false, false, false) => 3
      | (true, true, false) => 6
      | (true, false, true) => 6
      | (false, true, true) => 6
      | (true, true, true) => 9
      | _ => 0
    let ℓF : ℝ := 1 / 2
    let ℓT : ℝ := 1 / 5
    -- Observer 1 pass condition at `c₁` (bluff * 1/2 ≤ truth * 1/2):
    let pass1 (c₁ : Bool) : Prop :=
      ℓF * (∑ c₂ : Bool, wt (false, c₁, c₂)) ≤ ℓT * (∑ c₂ : Bool, wt (true, c₁, c₂))
    -- Observer 2 simultaneous pass condition at `c₂`:
    let pass2_sim (c₂ : Bool) : Prop :=
      ℓF * (∑ c₁ : Bool, wt (false, c₁, c₂)) ≤ ℓT * (∑ c₁ : Bool, wt (true, c₁, c₂))
    -- Observer 2 sequential pass condition at `c₂` (conditioned on `c₁ = true`, where `pass1` holds):
    let pass2_seq (c₂ : Bool) : Prop :=
      ℓF * wt (false, true, c₂) ≤ ℓT * wt (true, true, c₂)
    (¬ pass1 false ∧ pass1 true) ∧
    (¬ pass2_sim false ∧ pass2_sim true) ∧
    (pass2_seq false ∧ ¬ pass2_seq true) ∧
    -- Sequential fraud survival (0) < Simultaneous fraud survival (6):
    wt (false, true, false) < wt (false, true, true) := by
  dsimp only
  simp only [Fintype.sum_bool]
  norm_num

/-! ## Pillar II: Strategic Spillover (`EliminationContest` × `CommittedCoup` × `IntervalUrns`) -/

/-- **Strategic Spillover Theorem**:
Lowering an upstream observer `j`'s pass threshold from `τ'` to `τ ≤ τ'` monotonically raises
a downstream observer `k`'s conditional probability that the claimant is truthful (`B_claimant ≥ 1`),
at EVERY private count `c`.
Proved directly from `mlr_tilt_regression_antitone` (Chan's Question 7.1). -/
theorem tighter_pass_threshold_raises_downstream_truth_posterior {m n : ℕ}
    (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (claimant j k : Fin n) (hjc : j ≠ claimant) (hjk : j ≠ k)
    (τ τ' : ℕ) (hτ : τ ≤ τ') (c : ℕ) :
    fiberSum p (wTrunc w {j} (fun _ => τ')) k (truthInd claimant) c *
        marginalMass p (wTrunc w {j} (fun _ => τ)) k c ≤
      fiberSum p (wTrunc w {j} (fun _ => τ)) k (truthInd claimant) c *
        marginalMass p (wTrunc w {j} (fun _ => τ')) k c := by
  classical
  -- Pin urn `k` to `{c}` first, then apply `mlr_tilt_regression_antitone` on urn `j`!
  let wk : Fin n → ℕ → ℝ := Function.update w k (fun r => if r = c then w k r else 0)
  have hwk0 : ∀ i r, 0 ≤ wk i r := by
    intro i r; by_cases hi : i = k
    · subst hi; simp only [wk, Function.update_self]; split_ifs <;> [exact hw0 i r; exact le_rfl]
    · simp only [wk, Function.update_of_ne hi]; exact hw0 i r
  have hwk_ord : ∀ i, Ordered (wk i) := by
    intro i; by_cases hi : i = k
    · subst hi
      simp only [wk, Function.update_self]
      have heq : (fun r => if r = c then w i r else 0) =
          fun r => w i r * (if r = c then (1 : ℝ) else 0) := by
        funext r; split_ifs <;> ring
      rw [heq]
      exact ordered_mul (hw0 i) (fun _ => by split_ifs <;> norm_num) (hw i)
        (ordered_point_ind c)
    · simp only [wk, Function.update_of_ne hi]; exact hw i
  let u : ℕ → ℝ := fun r => if r ≤ τ then 1 else 0
  let v : ℕ → ℝ := fun r => if r ≤ τ' then 1 else 0
  have hmlr : ∀ a b, a ≤ b → u b * v a ≤ u a * v b := by
    intro a b hab
    dsimp only [u, v]
    split_ifs <;> first | linarith | omega
  have h := mlr_tilt_regression_antitone p hp wk hwk0 hwk_ord j {claimant}
    (by simp [hjc]) (truthInd claimant) (truthInd_localTest claimant) u v hmlr
  have hmass_eq (t : ℕ) (a : Fin m → Fin n) :
      mass p (Function.update wk j (fun r => wk j r * (if r ≤ t then 1 else 0))) a =
        if occupancy a k = c then mass p (wTrunc w {j} (fun _ => t)) a else 0 := by
    unfold mass wTrunc
    by_cases hck : occupancy a k = c
    · simp only [hck, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self, wk, Function.update_of_ne hjk, Finset.mem_singleton, ↓reduceIte]
        split_ifs <;> ring
      · simp only [Function.update_of_ne hij, Finset.mem_singleton, hij, ↓reduceIte]
        by_cases hik : i = k
        · subst hik; simp [wk, Function.update_self, hck]
        · simp [wk, Function.update_of_ne hik]
    · simp only [hck, ↓reduceIte]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      simp [Function.update_of_ne (Ne.symm hjk), wk, Function.update_self, hck]
  have hsum_f (t : ℕ) :
      (∑ a, mass p (Function.update wk j (fun r => wk j r * (if r ≤ t then 1 else 0))) a *
        truthInd claimant (occupancy a)) =
      fiberSum p (wTrunc w {j} (fun _ => t)) k (truthInd claimant) c := by
    unfold fiberSum
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hmass_eq]; split_ifs <;> ring
  have hsum_1 (t : ℕ) :
      (∑ a, mass p (Function.update wk j (fun r => wk j r * (if r ≤ t then 1 else 0))) a) =
      marginalMass p (wTrunc w {j} (fun _ => t)) k c := by
    unfold marginalMass
    exact Finset.sum_congr rfl fun a _ => hmass_eq t a
  dsimp only [u, v] at h
  rw [hsum_f τ', hsum_1 τ, hsum_f τ, hsum_1 τ'] at h
  exact h

/-- **Link to `EliminationContest` (`docs/elimination-contests.md`)**:
In an `n`-survivor elimination contest, the sharp attainable challenge cutoff
`cutoff(n, r) = r(r - 1) / (n + r(r - 1))` (where `r = n - k` is the number of rivals remaining
after spending attack capacity `k`) is strictly/weakly increasing in `r` — i.e., **decreasing**
in attack capacity `k`. Combined with `tighter_pass_threshold_raises_downstream_truth_posterior`,
giving Observer 1 more follow-up attack capacity lowers their challenge cutoff, tightens their
pass threshold `τ₁`, and **raises** downstream Observer 2's truth posterior! -/
theorem elimination_cutoff_monotone {n r₁ r₂ : ℕ} (hn : 0 < n) (hr : r₁ ≤ r₂) :
    ((r₁ : ℝ) * (r₁ - 1)) / ((n : ℝ) + (r₁ : ℝ) * (r₁ - 1)) ≤
      ((r₂ : ℝ) * (r₂ - 1)) / ((n : ℝ) + (r₂ : ℝ) * (r₂ - 1)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ha : (0 : ℝ) ≤ (r₁ : ℝ) * (r₁ - 1) := by
    rcases r₁ with _ | r₁'
    · norm_num
    · have : (0 : ℝ) ≤ r₁' := Nat.cast_nonneg _
      push_cast; nlinarith
  have hb : (0 : ℝ) ≤ (r₂ : ℝ) * (r₂ - 1) := by
    rcases r₂ with _ | r₂'
    · norm_num
    · have : (0 : ℝ) ≤ r₂' := Nat.cast_nonneg _
      push_cast; nlinarith
  have hab : (r₁ : ℝ) * (r₁ - 1) ≤ (r₂ : ℝ) * (r₂ - 1) := by
    rcases r₁ with _ | r₁'
    · simpa using hb
    · have h1 : (r₁' + 1 : ℝ) ≤ r₂ := by exact_mod_cast hr
      push_cast; nlinarith
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-! ## Pillar III: Exact Lorentzian Degree-2 vs. Degree-3 Boundary (Conjectures 3' & A) -/

/-- A 3-variable homogeneous degree-2 polynomial
`Q(x, y, w) = a x² + b y² + c w² + d xy + e xw + f yw` is Lorentzian iff its coefficients are
nonnegative, all three `2 × 2` principal minors of its Hessian `H = [[2a, d, e], [d, 2b, f], [e, f, 2c]]`
are nonpositive (at most one positive eigenvalue on every coordinate plane), and `det(H) ≥ 0`
(signature `(+, -, -)` or degenerate limit). -/
def IsLorentzianQuad3 (a b c d e f : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f ∧
  4 * a * b ≤ d ^ 2 ∧ 4 * a * c ≤ e ^ 2 ∧ 4 * b * c ≤ f ^ 2 ∧
  0 ≤ 2 * a * (4 * b * c - f ^ 2) - d * (2 * c * d - e * f) + e * (d * f - 2 * b * e)

/-- **Exact Degree-2 Lorentzian `RR2` Theorem**:
Every 3-variable homogeneous degree-2 Lorentzian polynomial satisfies `c * d ≤ e * f`
(i.e. `c_{002} c_{110} ≤ c_{011} c_{101}`), via the exact one-line determinant identity
`det(H)/2 = d(ef - cd) - a(f² - 4bc) - be² ≥ 0`. -/
theorem lorentzian_deg2_cross_minor {a b c d e f : ℝ}
    (hL : IsLorentzianQuad3 a b c d e f) :
    c * d ≤ e * f := by
  rcases hL with ⟨ha, hb, hc, hd, he, hf, _, _, hbc, hdet⟩
  by_cases hd0 : d = 0
  · subst hd0; rw [mul_zero]; exact mul_nonneg he hf
  · have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
    have hident :
        2 * d * (e * f - c * d) =
          (2 * a * (4 * b * c - f ^ 2) - d * (2 * c * d - e * f) + e * (d * f - 2 * b * e)) +
          2 * a * (f ^ 2 - 4 * b * c) + 2 * b * e ^ 2 := by ring
    have hrhs : 0 ≤ 2 * d * (e * f - c * d) := by
      rw [hident]
      have t1 : 0 ≤ 2 * a * (f ^ 2 - 4 * b * c) := mul_nonneg (by linarith) (by linarith)
      have t2 : 0 ≤ 2 * b * e ^ 2 := mul_nonneg (by linarith) (sq_nonneg e)
      linarith
    nlinarith

/-- Count law on `Counts 3` with total degree `2` associated to `Q(x, y, w)`. -/
def quad3CountLaw (a b c d e f : ℝ) (x : Counts 3) : ℝ :=
  if x 0 = 2 ∧ x 1 = 0 ∧ x 2 = 0 then a
  else if x 0 = 0 ∧ x 1 = 2 ∧ x 2 = 0 then b
  else if x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 2 then c
  else if x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 0 then d
  else if x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 1 then e
  else if x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 1 then f
  else 0

set_option maxHeartbeats 400000 in
/-- **Every 3-urn Degree-2 Lorentzian Count Law satisfies Full Interval-Report CNA**
under arbitrary product `Ordered` tilts `w : Fin 3 → ℕ → ℝ`! -/
theorem lorentzian_deg2_cna {a b c d e f : ℝ} (hL : IsLorentzianQuad3 a b c d e f)
    (w : Fin 3 → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (I J : Finset (Fin 3)) (hIJ : Disjoint I J)
    (F G : Counts 3 → ℝ) (hF : localTest I F) (hG : localTest J G) :
    negCovCounts 2 (fun x => quad3CountLaw a b c d e f x * ∏ j : Fin 3, w j (x j)) F G := by
  classical
  let C : (Counts 3 → ℝ) → Prop := fun ν =>
    ∃ u : Fin 3 → ℕ → ℝ, (∀ j k, 0 ≤ u j k) ∧ (∀ j, Ordered (u j)) ∧
      ν = fun x => quad3CountLaw a b c d e f x * ∏ j : Fin 3, u j (x j)
  apply count_law_NA_of_rr2 C _ _ _ _ ⟨w, hw0, hw, rfl⟩ I J hIJ F G hF hG
  · rintro _ ⟨u, hu0, _, rfl⟩ x _
    rcases hL with ⟨ha, hb, hc, hd, he, hf, _, _, _, _⟩
    refine mul_nonneg ?_ (Finset.prod_nonneg fun j _ => hu0 j _)
    unfold quad3CountLaw; split_ifs <;> linarith
  · rintro _ ⟨u, hu0, hu, rfl⟩ j₀ t bit
    let mult : ℕ → ℝ := fun k => if decide (t.val < k) = bit then 1 else 0
    have hm0 : ∀ k, 0 ≤ mult k := fun _ => by dsimp only [mult]; split_ifs <;> norm_num
    have hm : Ordered mult := by
      cases bit
      · have heq : mult = fun k => if k ≤ t.val then (1 : ℝ) else 0 := by
          funext k; dsimp only [mult]; simp only [decide_eq_false_iff_not, not_lt]
        rw [heq]; exact ordered_upper_threshold t.val
      · have heq : mult = fun k => if t.val + 1 ≤ k then (1 : ℝ) else 0 := by
          funext k; dsimp only [mult]
          by_cases h1 : t.val < k <;> by_cases h2 : t.val + 1 ≤ k <;> simp [h1, h2] <;> omega
        rw [heq]; exact ordered_lower_threshold (t.val + 1)
    refine ⟨Function.update u j₀ (fun k => u j₀ k * mult k), ?_, ?_, ?_⟩
    · intro j k; by_cases hj : j = j₀
      · subst hj; simp only [Function.update_self]; exact mul_nonneg (hu0 j k) (hm0 k)
      · simp only [Function.update_of_ne hj]; exact hu0 j k
    · intro j; by_cases hj : j = j₀
      · subst hj; simp only [Function.update_self]; exact ordered_mul (hu0 j) hm0 (hu j) hm
      · simp only [Function.update_of_ne hj]; exact hu j
    · funext x
      dsimp only
      rw [← Finset.mul_prod_erase Finset.univ (fun j => Function.update u j₀ _ j (x j)) (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase Finset.univ (fun j => u j (x j)) (Finset.mem_univ j₀)]
      have hrest : ∏ j ∈ Finset.univ.erase j₀, Function.update u j₀ (fun k => u j₀ k * mult k) j (x j) =
          ∏ j ∈ Finset.univ.erase j₀, u j (x j) :=
        Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hrest, Function.update_self]
      dsimp only [mult]; split_ifs <;> ring
  · -- 2-urn `RR2` for every pair `u ≠ v` in `Fin 3`!
    rintro _ ⟨u, hu0, hu, rfl⟩ u₀ v₀ huv i₁ i₂ j₁ j₂ hi hj
    -- Every valid count vector `x ∈ validCounts 2 3` with `x u₀ = i` and `x v₀ = j` is uniquely
    -- determined by `(i, j)` since `x w₀ = 2 - i - j` (where `w₀` is the third coordinate)!
    have hcd : c * d ≤ e * f := lorentzian_deg2_cross_minor hL
    have hae : a * f ≤ d * e := by
      -- Permute `(x, y, w)` to `(y, w, x)`: `Q(y, w, x) = b y² + c w² + a x² + f yw + d xy + e xw`!
      have hL' : IsLorentzianQuad3 b c a f d e := by
        rcases hL with ⟨ha, hb, hc, hd, he, hf, hab, hac, hbc, hdet⟩
        refine ⟨hb, hc, ha, hf, hd, he, hbc, by linarith, by linarith, by linarith⟩
      exact lorentzian_deg2_cross_minor hL'
    have hbf : b * e ≤ d * f := by
      have hL' : IsLorentzianQuad3 a c b e d f := by
        rcases hL with ⟨ha, hb, hc, hd, he, hf, hab, hac, hbc, hdet⟩
        refine ⟨ha, hc, hb, he, hd, hf, hac, by linarith, by linarith, by linarith⟩
      exact lorentzian_deg2_cross_minor hL'
    -- Evaluate `∑ x ∈ validCounts 2 3, if x u₀ = i ∧ x v₀ = j then ... else 0` cleanly!
    have hpair (i j : ℕ) :
        (∑ x ∈ validCounts 2 3,
          if x u₀ = i ∧ x v₀ = j then quad3CountLaw a b c d e f x * ∏ r : Fin 3, u r (x r) else 0) =
        if i + j ≤ 2 then
          let x : Counts 3 := fun r => if r = u₀ then i else if r = v₀ then j else 2 - i - j
          quad3CountLaw a b c d e f x * ∏ r : Fin 3, u r (x r)
        else 0 := by
      by_cases hij : i + j ≤ 2
      · simp only [hij, ↓reduceIte]
        let x₀ : Counts 3 := fun r => if r = u₀ then i else if r = v₀ then j else 2 - i - j
        have hx₀_sum : ∑ r : Fin 3, x₀ r = 2 := by
          rw [Fin.sum_univ_three]
          fin_cases u₀ <;> fin_cases v₀ <;> (try exact absurd rfl huv) <;>
            simp [x₀] <;> omega
        have hx₀_mem : x₀ ∈ validCounts 2 3 := mem_validCounts.mpr hx₀_sum
        rw [Finset.sum_eq_single x₀]
        · have h1 : x₀ u₀ = i := by simp [x₀]
          have h2 : x₀ v₀ = j := by simp [x₀, huv.symm]
          simp only [h1, h2, and_self, ↓reduceIte]
          rfl
        · intro x hx hne
          rw [if_neg]
          rintro ⟨hxu, hxv⟩
          apply hne
          have hxsum := mem_validCounts.mp hx
          rw [Fin.sum_univ_three] at hxsum
          funext r
          fin_cases u₀ <;> fin_cases v₀ <;> (try exact absurd rfl huv) <;> fin_cases r <;>
            simp_all [x₀] <;> omega
        · intro hnot; exact absurd hx₀_mem hnot
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [if_neg]
        rintro ⟨hxu, hxv⟩
        have hxsum := mem_validCounts.mp hx
        rw [Fin.sum_univ_three] at hxsum
        fin_cases u₀ <;> fin_cases v₀ <;> (try exact absurd rfl huv) <;> simp_all <;> omega
    dsimp only
    rw [hpair i₁ j₁, hpair i₂ j₂, hpair i₁ j₂, hpair i₂ j₁]
    by_cases heq_i : i₁ = i₂
    · subst heq_i; rw [mul_comm]
    by_cases heq_j : j₁ = j₂
    · subst heq_j; rw [mul_comm]
    -- Now `i₁ < i₂` and `j₁ < j₂`, so the ONLY case where `i₁ + j₁ ≤ 2` AND `i₂ + j₂ ≤ 2`
    -- is `i₁ = 0, i₂ = 1, j₁ = 0, j₂ = 1`!
    by_cases h11 : i₁ + j₁ ≤ 2 <;> by_cases h22 : i₂ + j₂ ≤ 2
    · have hi1 : i₁ = 0 := by omega
      have hi2 : i₂ = 1 := by omega
      have hj1 : j₁ = 0 := by omega
      have hj2 : j₂ = 1 := by omega
      subst hi1; subst hi2; subst hj1; subst hj2
      simp only [Nat.reduceAdd, le_refl, ↓reduceIte, Nat.reduceLeDiff, Nat.sub_zero, Nat.sub_self,
        Nat.reduceSub]
      have hord0 : u 0 0 * u 0 2 ≤ u 0 1 * u 0 1 := hu (0 : Fin 3) 0 1 (by omega)
      have hord1 : u 1 0 * u 1 2 ≤ u 1 1 * u 1 1 := hu (1 : Fin 3) 0 1 (by omega)
      have hord2 : u 2 0 * u 2 2 ≤ u 2 1 * u 2 1 := hu (2 : Fin 3) 0 1 (by omega)
      rcases hL with ⟨ha, hb, hc, hd, he, hf, _, _, _, _⟩
      have hu_nn : ∀ r k, 0 ≤ u r k := hu0
      have hstep : ∀ (α β γ δ w0 w1 w2 p : ℝ),
          0 ≤ γ → 0 ≤ δ → 0 ≤ w0 → 0 ≤ w2 → 0 ≤ p →
          α * β ≤ γ * δ → w0 * w2 ≤ w1 * w1 →
          α * β * (w2 * w0) * p ≤ γ * δ * (w1 * w1) * p := by
        intro α β γ δ w0 w1 w2 p hγ hδ hw0 hw2 hp h1 h2
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul h1 (by linarith) (mul_nonneg hw2 hw0) (mul_nonneg hγ hδ)) hp
      fin_cases u₀ <;> fin_cases v₀ <;> (try exact absurd rfl huv) <;>
        simp only [quad3CountLaw, Fin.prod_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Nat.reduceEqDiff, and_self, and_false,
          false_and, true_and]
      · -- (0, 1)
        have h := hstep c d e f (u 2 0) (u 2 1) (u 2 2) (u 0 0 * u 0 1 * u 1 0 * u 1 1)
          he hf (hu_nn 2 0) (hu_nn 2 2)
          (mul_nonneg (mul_nonneg (mul_nonneg (hu_nn 0 0) (hu_nn 0 1)) (hu_nn 1 0)) (hu_nn 1 1))
          hcd hord2
        calc _ = c * d * (u 2 2 * u 2 0) * (u 0 0 * u 0 1 * u 1 0 * u 1 1) := by ring
          _ ≤ e * f * (u 2 1 * u 2 1) * (u 0 0 * u 0 1 * u 1 0 * u 1 1) := h
          _ = _ := by ring
      · -- (0, 2)
        have h := hstep b e d f (u 1 0) (u 1 1) (u 1 2) (u 0 0 * u 0 1 * u 2 0 * u 2 1)
          hd hf (hu_nn 1 0) (hu_nn 1 2)
          (mul_nonneg (mul_nonneg (mul_nonneg (hu_nn 0 0) (hu_nn 0 1)) (hu_nn 2 0)) (hu_nn 2 1))
          hbf hord1
        calc _ = b * e * (u 1 2 * u 1 0) * (u 0 0 * u 0 1 * u 2 0 * u 2 1) := by ring
          _ ≤ d * f * (u 1 1 * u 1 1) * (u 0 0 * u 0 1 * u 2 0 * u 2 1) := h
          _ = _ := by ring
      · -- (1, 0)
        have h := hstep c d e f (u 2 0) (u 2 1) (u 2 2) (u 0 0 * u 0 1 * u 1 0 * u 1 1)
          he hf (hu_nn 2 0) (hu_nn 2 2)
          (mul_nonneg (mul_nonneg (mul_nonneg (hu_nn 0 0) (hu_nn 0 1)) (hu_nn 1 0)) (hu_nn 1 1))
          hcd hord2
        calc _ = c * d * (u 2 2 * u 2 0) * (u 0 0 * u 0 1 * u 1 0 * u 1 1) := by ring
          _ ≤ e * f * (u 2 1 * u 2 1) * (u 0 0 * u 0 1 * u 1 0 * u 1 1) := h
          _ = _ := by ring
      · -- (1, 2)
        have h := hstep a f d e (u 0 0) (u 0 1) (u 0 2) (u 1 0 * u 1 1 * u 2 0 * u 2 1)
          hd he (hu_nn 0 0) (hu_nn 0 2)
          (mul_nonneg (mul_nonneg (mul_nonneg (hu_nn 1 0) (hu_nn 1 1)) (hu_nn 2 0)) (hu_nn 2 1))
          hae hord0
        calc _ = a * f * (u 0 2 * u 0 0) * (u 1 0 * u 1 1 * u 2 0 * u 2 1) := by ring
          _ ≤ d * e * (u 0 1 * u 0 1) * (u 1 0 * u 1 1 * u 2 0 * u 2 1) := h
          _ = _ := by ring
      · -- (2, 0)
        have h := hstep b e d f (u 1 0) (u 1 1) (u 1 2) (u 0 0 * u 0 1 * u 2 0 * u 2 1)
          hd hf (hu_nn 1 0) (hu_nn 1 2)
          (mul_nonneg (mul_nonneg (mul_nonneg (hu_nn 0 0) (hu_nn 0 1)) (hu_nn 2 0)) (hu_nn 2 1))
          hbf hord1
        calc _ = b * e * (u 1 2 * u 1 0) * (u 0 0 * u 0 1 * u 2 0 * u 2 1) := by ring
          _ ≤ d * f * (u 1 1 * u 1 1) * (u 0 0 * u 0 1 * u 2 0 * u 2 1) := h
          _ = _ := by ring
      · -- (2, 1)
        have h := hstep a f d e (u 0 0) (u 0 1) (u 0 2) (u 1 0 * u 1 1 * u 2 0 * u 2 1)
          hd he (hu_nn 0 0) (hu_nn 0 2)
          (mul_nonneg (mul_nonneg (mul_nonneg (hu_nn 1 0) (hu_nn 1 1)) (hu_nn 2 0)) (hu_nn 2 1))
          hae hord0
        calc _ = a * f * (u 0 2 * u 0 0) * (u 1 0 * u 1 1 * u 2 0 * u 2 1) := by ring
          _ ≤ d * e * (u 0 1 * u 0 1) * (u 1 0 * u 1 1 * u 2 0 * u 2 1) := h
          _ = _ := by ring
    · -- LHS is 0, RHS ≥ 0
      simp only [h11, h22, ↓reduceIte, mul_zero, zero_mul]
      rcases hL with ⟨ha, hb, hc, hd, he, hf, _, _, _, _⟩
      have hnn : ∀ x : Counts 3, 0 ≤ quad3CountLaw a b c d e f x * ∏ r : Fin 3, u r (x r) :=
        fun x => mul_nonneg (by unfold quad3CountLaw; split_ifs <;> linarith)
          (Finset.prod_nonneg fun r _ => hu0 r _)
      exact mul_nonneg (by split_ifs; exact hnn _; exact le_rfl)
        (by split_ifs; exact hnn _; exact le_rfl)
    · simp only [h11, h22, ↓reduceIte, mul_zero, zero_mul]
      rcases hL with ⟨ha, hb, hc, hd, he, hf, _, _, _, _⟩
      have hnn : ∀ x : Counts 3, 0 ≤ quad3CountLaw a b c d e f x * ∏ r : Fin 3, u r (x r) :=
        fun x => mul_nonneg (by unfold quad3CountLaw; split_ifs <;> linarith)
          (Finset.prod_nonneg fun r _ => hu0 r _)
      exact mul_nonneg (by split_ifs; exact hnn _; exact le_rfl)
        (by split_ifs; exact hnn _; exact le_rfl)
    · simp only [h11, h22, ↓reduceIte, mul_zero, zero_mul]
      rcases hL with ⟨ha, hb, hc, hd, he, hf, _, _, _, _⟩
      have hnn : ∀ x : Counts 3, 0 ≤ quad3CountLaw a b c d e f x * ∏ r : Fin 3, u r (x r) :=
        fun x => mul_nonneg (by unfold quad3CountLaw; split_ifs <;> linarith)
          (Finset.prod_nonneg fun r _ => hu0 r _)
      exact mul_nonneg (by split_ifs; exact hnn _; exact le_rfl)
        (by split_ifs; exact hnn _; exact le_rfl)

/-- **ABRUPT BREAKDOWN AT DEGREE 3 — Exact 5-Variable Multi-Affine Lorentzian Counterexample**:
Consider the homogeneous degree-3 polynomial
`P(x, y, w) = w³ + 3 x w² + 3 y w² + 12 x y w`
and its 5-variable multi-affine polarization
`P̃(x, y, w₁, w₂, w₃) = w₁ w₂ w₃ + (x+y)(w₁ w₂ + w₁ w₃ + w₂ w₃) + 4 x y (w₁ + w₂ + w₃)`.
1. All three partial derivatives of `P` are certified `IsLorentzianQuad3`:
   - `∂_x P = 3 w² + 12 y w`
   - `∂_y P = 3 w² + 12 x w`
   - `∂_w P = 3 w² + 6 x w + 6 y w + 12 x y = 3(w + 2x)(w + 2y)`
2. The `4 × 4` Hessian `H` of `∂_{w₁} P̃` on `(x, y, w₂, w₃)` satisfies the exact quadratic form
   identity `vᵀ H v = (2 v₁ + 2 v₂ + v₃ + v₄)² - (v₁ - v₂)² - 3(v₁ - v₂)² - (v₃ - v₄)²`?
   Even cleaner: `vᵀ H v = 2(v₁ + v₂ + (v₃ + v₄)/2)² - 2(v₁ - v₂)² - ...`, specifically
   `2 * (vᵀ H v) = (2 v₁ + 2 v₂ + v₃ + v₄)² - 2(v₁ - v₂)² * 4?`
   Exact identity:
   `vᵀ H v = 8 v₁ v₂ + 2(v₁ + v₂)(v₃ + v₄) + 2 v₃ v₄`
   `       = (2 v₁ + 2 v₂ + v₃ + v₄)² / 2 - 2(v₁ - v₂)² - (v₃ - v₄)² / 2`?
   Check: `(2v₁ + 2v₂ + v₃ + v₄)²/2 = 2(v₁+v₂)² + 2(v₁+v₂)(v₃+v₄) + (v₃+v₄)²/2`;
   subtract `2(v₁-v₂)²` gives `8 v₁ v₂`; subtract `(v₃-v₄)²/2` gives `2 v₃ v₄`!
   EXACT! Thus `vᵀ H v ≤ 0` for every `v` orthogonal to `(2, 2, 1, 1)` — certifying signature
   `(+, 0, -, -)` (at most one positive eigenvalue)!
3. Yet the induced probability law on `(X, Y, W)` with `P(0,0,3)=1/19, P(1,0,2)=3/19,
   P(0,1,2)=3/19, P(1,1,1)=12/19` violates BOTH `RR2` (`1 * 12 > 3 * 3`) AND unconditioned
   pairwise negative correlation (`Cov(X, Y) = (19 * 12 - 15 * 15) / 19² = +3 / 361 > 0`)! -/
theorem lorentzian_deg3_positive_cov_counterexample :
    -- (1) All three partial derivatives of P(x, y, w) = w³ + 3xw² + 3yw² + 12xyw are Lorentzian:
    IsLorentzianQuad3 0 0 3 0 0 12 ∧
    IsLorentzianQuad3 0 0 3 0 12 0 ∧
    IsLorentzianQuad3 0 0 3 12 6 6 ∧
    -- (2) Polarized 4×4 Hessian of ∂_{w₁} P̃ has exact 1-positive-square decomposition:
    (∀ v₁ v₂ v₃ v₄ : ℝ,
      2 * (8 * v₁ * v₂ + 2 * (v₁ + v₂) * (v₃ + v₄) + 2 * v₃ * v₄) =
        (2 * v₁ + 2 * v₂ + v₃ + v₄) ^ 2 - 4 * (v₁ - v₂) ^ 2 - (v₃ - v₄) ^ 2) ∧
    -- (3) RR2 fails (c_{003} * c_{111} > c_{012} * c_{102}):
    (3 : ℝ) * 3 < 1 * 12 ∧
    -- (4) Unconditioned pairwise negative correlation fails (Cov(X, Y) = +3/361 > 0):
    (15 : ℝ) * 15 < 19 * 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsLorentzianQuad3; norm_num
  · unfold IsLorentzianQuad3; norm_num
  · unfold IsLorentzianQuad3; norm_num
  · intro v₁ v₂ v₃ v₄; ring
  · norm_num
  · norm_num

/-! ## Pillar IV: Finite-`λ` Breakdown of Tilted Ambassador (Conjecture B2) -/

/-- **Conjecture B2 — Finite Hoarding Threshold (`λ_c(2, 2) < 200 < ∞`)**:
In the `h = (2, 2, 4), m = 5, r = 2` Coup Ambassador model with `Ordered` prior `D₂ ≥ 3`
(the same setting as `greedy_ambassador_counterexample`), even a **finite** hoarding preference
`λ = 200` produces strictly positive post-Ambassador covariance `Cov(D₀, D₂) > 0`
(`Z * E[D₀ D₂] - E[D₀] E[D₂] = 108968236752688 / 67256417402001 > 0`).
This proves that the critical Ambassador threshold `λ_c(2, 2)` is strictly finite (`λ_c < 200`). -/
theorem finite_lambda_ambassador_counterexample :
    let h : Fin 3 → ℕ := ![2, 2, 4]
    let lam : ℝ := 200
    let prior (x : Counts 3) : ℝ :=
      if 3 ≤ x 2 then
        (Nat.choose (h 0) (x 0) : ℝ) * (Nat.choose (h 1) (x 1) : ℝ) * (Nat.choose (h 2) (x 2) : ℝ)
      else 0
    -- Tilted Ambassador keep-probability weight for keeping `k` copies out of `s` in a 4-card pool:
    let keepWt (s k : ℕ) : ℝ :=
      (Nat.choose s k : ℝ) * (Nat.choose (4 - s) (2 - k) : ℝ) * lam ^ k
    let keepZ (s : ℕ) : ℝ := ∑ k ∈ Finset.range 3, keepWt s k
    let post (z : Counts 3) : ℝ :=
      ∑ x ∈ validCounts 5 3, prior x *
        ∑ y ∈ Finset.range 3,
          ((Nat.choose (x 2) y : ℝ) * (Nat.choose (4 - x 2) (2 - y) : ℝ) / 6) *
          (if x 1 = z 1 ∧ z 0 + z 2 = x 0 + x 2 ∧ z 0 ≤ 2 then
            keepWt (x 0 + y) (z 0) / keepZ (x 0 + y)
           else 0)
    ¬ negCovCounts 5 post (fun z => (z 0 : ℝ)) (fun z => (z 2 : ℝ)) := by
  intro h lam prior keepWt keepZ post hnc
  unfold negCovCounts at hnc
  -- The 5 nonzero prior vectors (`d0 ≤ 2, d1 ≤ 2, 3 ≤ d2 ≤ 4, d0 + d1 + d2 = 5`):
  let x1 : Counts 3 := ![0, 2, 3]
  let x2 : Counts 3 := ![1, 1, 3]
  let x3 : Counts 3 := ![2, 0, 3]
  let x4 : Counts 3 := ![0, 1, 4]
  let x5 : Counts 3 := ![1, 0, 4]
  let S_prior : Finset (Counts 3) := {x1, x2, x3, x4, x5}
  have hprior_supp : ∀ x ∈ validCounts 5 3, x ∉ S_prior → prior x = 0 := by
    intro x hx hnot
    have hsum := mem_validCounts.mp hx
    rw [Fin.sum_univ_three] at hsum
    dsimp only [prior, h]
    by_cases h3 : 3 ≤ x 2
    · by_cases h2 : x 2 ≤ 4
      · by_cases h0 : x 0 ≤ 2
        · by_cases h1 : x 1 ≤ 2
          · exfalso; apply hnot
            have hfin (a b c : ℕ) (h0' : x 0 = a) (h1' : x 1 = b) (h2' : x 2 = c) :
                x = ![a, b, c] := by funext j; fin_cases j <;> simp [h0', h1', h2']
            have hcases : (x 0 = 0 ∧ x 1 = 2 ∧ x 2 = 3) ∨ (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 3) ∨
                (x 0 = 2 ∧ x 1 = 0 ∧ x 2 = 3) ∨ (x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 4) ∨
                (x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 4) := by omega
            rcases hcases with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;>
              simp [S_prior, x1, x2, x3, x4, x5, hfin _ _ _ e0 e1 e2]
          · simp [h3, Nat.choose_eq_zero_of_lt (by omega : 2 < x 1)]
        · simp [h3, Nat.choose_eq_zero_of_lt (by omega : 2 < x 0)]
      · simp [h3, Nat.choose_eq_zero_of_lt (by omega : 4 < x 2)]
    · simp [h3]
  have hS_sub : S_prior ⊆ validCounts 5 3 := by
    intro x hx
    simp only [S_prior, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      rw [mem_validCounts, Fin.sum_univ_three] <;> norm_num [x1, x2, x3, x4, x5]
  -- The 8 nonzero post vectors (`z0 ≤ 2, z1 ≤ 2, z0 + z1 + z2 = 5, z1 + z2 ≥ 3`):
  let z1 : Counts 3 := ![0, 1, 4]
  let z2 : Counts 3 := ![0, 2, 3]
  let z3 : Counts 3 := ![1, 0, 4]
  let z4 : Counts 3 := ![1, 1, 3]
  let z5 : Counts 3 := ![1, 2, 2]
  let z6 : Counts 3 := ![2, 0, 3]
  let z7 : Counts 3 := ![2, 1, 2]
  let z8 : Counts 3 := ![2, 2, 1]
  let S_post : Finset (Counts 3) := {z1, z2, z3, z4, z5, z6, z7, z8}
  have hSpost_sub : S_post ⊆ validCounts 5 3 := by
    intro z hz; simp only [S_post, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [mem_validCounts, Fin.sum_univ_three] <;> norm_num [z1, z2, z3, z4, z5, z6, z7, z8]
  have hpost_zero : ∀ z ∈ validCounts 5 3, z ∉ S_post → post z = 0 := by
    intro z hz hnot
    have hsum := mem_validCounts.mp hz
    rw [Fin.sum_univ_three] at hsum
    dsimp only [post]
    rw [← Finset.sum_subset hS_sub (fun x hx hnot' => by rw [hprior_supp x hx hnot', zero_mul])]
    refine Finset.sum_eq_zero fun x hx => ?_
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y hy => ?_)
    have hy3 : y ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
    simp only [S_prior, Finset.mem_insert, Finset.mem_singleton] at hx
    have hfin (a b c : ℕ) (h0' : z 0 = a) (h1' : z 1 = b) (h2' : z 2 = c) :
        z = ![a, b, c] := by funext j; fin_cases j <;> simp [h0', h1', h2']
    -- If the condition holds, then `z ∈ S_post` or `keepWt = 0` (for `z = (0,0,5)` impossible since `s ≥ 2` or `s ≥ 3`!).
    by_cases hcond : x 1 = z 1 ∧ z 0 + z 2 = x 0 + x 2 ∧ z 0 ≤ 2
    · rcases hx with rfl | rfl | rfl | rfl | rfl
      · -- x1 = ![0, 2, 3]: z1 = 2, z0 + z2 = 3, z0 ≤ 2 => z ∈ {z2, z5, z8}
        simp only [x1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hcond
        exfalso; apply hnot
        have hcases : (z 0 = 0 ∧ z 1 = 2 ∧ z 2 = 3) ∨ (z 0 = 1 ∧ z 1 = 2 ∧ z 2 = 2) ∨
            (z 0 = 2 ∧ z 1 = 2 ∧ z 2 = 1) := by omega
        rcases hcases with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;>
          simp [S_post, z2, z5, z8, hfin _ _ _ e0 e1 e2]
      · -- x2 = ![1, 1, 3]: z1 = 1, z0 + z2 = 4, z0 ≤ 2 => z ∈ {z1, z4, z7}
        simp only [x2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hcond
        exfalso; apply hnot
        have hcases : (z 0 = 0 ∧ z 1 = 1 ∧ z 2 = 4) ∨ (z 0 = 1 ∧ z 1 = 1 ∧ z 2 = 3) ∨
            (z 0 = 2 ∧ z 1 = 1 ∧ z 2 = 2) := by omega
        rcases hcases with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;>
          simp [S_post, z1, z4, z7, hfin _ _ _ e0 e1 e2]
      · -- x3 = ![2, 0, 3]: z1 = 0, z0 + z2 = 5, z0 ≤ 2. If z0 = 0 then y ∈ {1,2} => s = 2+y ≥ 3 => C(4-s, 2) = 0!
        simp only [x3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hcond
        have hz0 : z 0 = 0 := by
          by_contra hne0; apply hnot
          have hcases : (z 0 = 1 ∧ z 1 = 0 ∧ z 2 = 4) ∨ (z 0 = 2 ∧ z 1 = 0 ∧ z 2 = 3) := by omega
          rcases hcases with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;>
            simp [S_post, z3, z6, hfin _ _ _ e0 e1 e2]
        have hy_cases : y = 0 ∨ y = 1 ∨ y = 2 := by omega
        rcases hy_cases with rfl | rfl | rfl <;>
          simp [x3, hz0, keepWt, Nat.choose]
      · -- x4 = ![0, 1, 4]: z1 = 1, z0 + z2 = 4, z0 ≤ 2 => z ∈ {z1, z4, z7}
        simp only [x4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hcond
        exfalso; apply hnot
        have hcases : (z 0 = 0 ∧ z 1 = 1 ∧ z 2 = 4) ∨ (z 0 = 1 ∧ z 1 = 1 ∧ z 2 = 3) ∨
            (z 0 = 2 ∧ z 1 = 1 ∧ z 2 = 2) := by omega
        rcases hcases with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;>
          simp [S_post, z1, z4, z7, hfin _ _ _ e0 e1 e2]
      · -- x5 = ![1, 0, 4]: z1 = 0, z0 + z2 = 5, z0 ≤ 2. If z0 = 0 then y = 2 only => s = 3 => C(1, 2) = 0!
        simp only [x5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hcond
        have hz0 : z 0 = 0 := by
          by_contra hne0; apply hnot
          have hcases : (z 0 = 1 ∧ z 1 = 0 ∧ z 2 = 4) ∨ (z 0 = 2 ∧ z 1 = 0 ∧ z 2 = 3) := by omega
          rcases hcases with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;>
            simp [S_post, z3, z6, hfin _ _ _ e0 e1 e2]
        have hy_cases : y = 0 ∨ y = 1 ∨ y = 2 := by omega
        rcases hy_cases with rfl | rfl | rfl <;>
          simp [x5, hz0, keepWt, Nat.choose]
    · simp [hcond]
  -- Evaluate `post` at each of the 8 vectors in `S_post`!
  have hpost_eval (z : Counts 3) :
      post z =
      ∑ x ∈ S_prior, prior x *
        ∑ y ∈ Finset.range 3,
          ((Nat.choose (x 2) y : ℝ) * (Nat.choose (4 - x 2) (2 - y) : ℝ) / 6) *
          (if x 1 = z 1 ∧ z 0 + z 2 = x 0 + x 2 ∧ z 0 ≤ 2 then
            keepWt (x 0 + y) (z 0) / keepZ (x 0 + y)
           else 0) :=
    (Finset.sum_subset hS_sub (fun x hx hnot => by rw [hprior_supp x hx hnot, zero_mul])).symm
  have hd_prior : x1 ≠ x2 ∧ x1 ≠ x3 ∧ x1 ≠ x4 ∧ x1 ≠ x5 ∧
      x2 ≠ x3 ∧ x2 ≠ x4 ∧ x2 ≠ x5 ∧ x3 ≠ x4 ∧ x3 ≠ x5 ∧ x4 ≠ x5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro hc; try (have := congrFun hc 0; simp [x1, x2, x3, x4, x5] at this);
       try (have := congrFun hc 1; simp [x1, x2, x3, x4, x5] at this);
       try (have := congrFun hc 2; simp [x1, x2, x3, x4, x5] at this))
  have hval (z : Counts 3) :
      post z =
      prior x1 * (∑ y ∈ Finset.range 3, ((Nat.choose 3 y : ℝ) * (Nat.choose 1 (2 - y) : ℝ) / 6) *
        (if 2 = z 1 ∧ z 0 + z 2 = 3 ∧ z 0 ≤ 2 then keepWt y (z 0) / keepZ y else 0)) +
      prior x2 * (∑ y ∈ Finset.range 3, ((Nat.choose 3 y : ℝ) * (Nat.choose 1 (2 - y) : ℝ) / 6) *
        (if 1 = z 1 ∧ z 0 + z 2 = 4 ∧ z 0 ≤ 2 then keepWt (1 + y) (z 0) / keepZ (1 + y) else 0)) +
      prior x3 * (∑ y ∈ Finset.range 3, ((Nat.choose 3 y : ℝ) * (Nat.choose 1 (2 - y) : ℝ) / 6) *
        (if 0 = z 1 ∧ z 0 + z 2 = 5 ∧ z 0 ≤ 2 then keepWt (2 + y) (z 0) / keepZ (2 + y) else 0)) +
      prior x4 * (∑ y ∈ Finset.range 3, ((Nat.choose 4 y : ℝ) * (Nat.choose 0 (2 - y) : ℝ) / 6) *
        (if 1 = z 1 ∧ z 0 + z 2 = 4 ∧ z 0 ≤ 2 then keepWt y (z 0) / keepZ y else 0)) +
      prior x5 * (∑ y ∈ Finset.range 3, ((Nat.choose 4 y : ℝ) * (Nat.choose 0 (2 - y) : ℝ) / 6) *
        (if 0 = z 1 ∧ z 0 + z 2 = 5 ∧ z 0 ≤ 2 then keepWt (1 + y) (z 0) / keepZ (1 + y) else 0)) := by
    rw [hpost_eval]
    simp only [S_prior, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      hd_prior.1, hd_prior.2.1, hd_prior.2.2.1, hd_prior.2.2.2.1, hd_prior.2.2.2.2.1,
      hd_prior.2.2.2.2.2.1, hd_prior.2.2.2.2.2.2.1, hd_prior.2.2.2.2.2.2.2.1,
      hd_prior.2.2.2.2.2.2.2.2.1, hd_prior.2.2.2.2.2.2.2.2.2, or_self, not_false_eq_true]
    have hx10 : x1 0 = 0 := rfl; have hx11 : x1 1 = 2 := rfl; have hx12 : x1 2 = 3 := rfl
    have hx20 : x2 0 = 1 := rfl; have hx21 : x2 1 = 1 := rfl; have hx22 : x2 2 = 3 := rfl
    have hx30 : x3 0 = 2 := rfl; have hx31 : x3 1 = 0 := rfl; have hx32 : x3 2 = 3 := rfl
    have hx40 : x4 0 = 0 := rfl; have hx41 : x4 1 = 1 := rfl; have hx42 : x4 2 = 4 := rfl
    have hx50 : x5 0 = 1 := rfl; have hx51 : x5 1 = 0 := rfl; have hx52 : x5 2 = 4 := rfl
    rw [hx10, hx11, hx12, hx20, hx21, hx22, hx30, hx31, hx32, hx40, hx41, hx42, hx50, hx51, hx52]
    norm_num
    ring
  have hp1 : post z1 = 10 / 40801 := by
    rw [hval z1]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, prior, keepWt, keepZ,
      lam, h, x1, x2, x3, x4, x5, z1]; norm_num [Nat.choose]
  have hp2 : post z2 = 82004 / 8201001 := by
    rw [hval z2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, prior, keepWt, keepZ,
      lam, h, x1, x2, x3, x4, x5, z2]; norm_num [Nat.choose]
  have hp3 : post z3 = 4 / 201 := by
    rw [hval z3]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, prior, keepWt, keepZ,
      lam, h, x1, x2, x3, x4, x5, z3]; norm_num [Nat.choose]
  have hp4 : post z4 = 1934408 / 8201001 := by
    rw [hval z4]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, prior, keepWt, keepZ,
      lam, h, x1, x2, x3, x4, x5, z4]; norm_num [Nat.choose]
  have hp5 : post z5 = 16642000 / 8201001 := by
    rw [hval z5]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, prior, keepWt, keepZ,
      lam, h, x1, x2, x3, x4, x5, z5]; norm_num [Nat.choose]
  have hp6 : post z6 = 1202 / 201 := by
    rw [hval z6]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, prior, keepWt, keepZ,
      lam, h, x1, x2, x3, x4, x5, z6]; norm_num [Nat.choose]
  have hp7 : post z7 = 145681600 / 8201001 := by
    rw [hval z7]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, prior, keepWt, keepZ,
      lam, h, x1, x2, x3, x4, x5, z7]; norm_num [Nat.choose]
  have hp8 : post z8 = 80000 / 40801 := by
    rw [hval z8]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, prior, keepWt, keepZ,
      lam, h, x1, x2, x3, x4, x5, z8]; norm_num [Nat.choose]
  have hsum_post (F : Counts 3 → ℝ) :
      (∑ z ∈ validCounts 5 3, post z * F z) =
      post z1 * F z1 + post z2 * F z2 + post z3 * F z3 + post z4 * F z4 +
      post z5 * F z5 + post z6 * F z6 + post z7 * F z7 + post z8 * F z8 := by
    rw [← Finset.sum_subset hSpost_sub (fun z hz hnot => by rw [hpost_zero z hz hnot, zero_mul])]
    have hne : ∀ (a b : Counts 3), (a 0 ≠ b 0 ∨ a 1 ≠ b 1) → a ≠ b := by
      intro a b hne heq; subst heq; simp at hne
    simp only [S_post, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton]
    have h1 : z1 ∉ ({z2, z3, z4, z5, z6, z7, z8} : Finset (Counts 3)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hne _ _ (by simp [z1, z2]), hne _ _ (by simp [z1, z3]), hne _ _ (by simp [z1, z4]),
        hne _ _ (by simp [z1, z5]), hne _ _ (by simp [z1, z6]), hne _ _ (by simp [z1, z7]),
        hne _ _ (by simp [z1, z8])⟩
    have h2 : z2 ∉ ({z3, z4, z5, z6, z7, z8} : Finset (Counts 3)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hne _ _ (by simp [z2, z3]), hne _ _ (by simp [z2, z4]), hne _ _ (by simp [z2, z5]),
        hne _ _ (by simp [z2, z6]), hne _ _ (by simp [z2, z7]), hne _ _ (by simp [z2, z8])⟩
    have h3 : z3 ∉ ({z4, z5, z6, z7, z8} : Finset (Counts 3)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hne _ _ (by simp [z3, z4]), hne _ _ (by simp [z3, z5]), hne _ _ (by simp [z3, z6]),
        hne _ _ (by simp [z3, z7]), hne _ _ (by simp [z3, z8])⟩
    have h4 : z4 ∉ ({z5, z6, z7, z8} : Finset (Counts 3)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hne _ _ (by simp [z4, z5]), hne _ _ (by simp [z4, z6]), hne _ _ (by simp [z4, z7]),
        hne _ _ (by simp [z4, z8])⟩
    have h5 : z5 ∉ ({z6, z7, z8} : Finset (Counts 3)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hne _ _ (by simp [z5, z6]), hne _ _ (by simp [z5, z7]), hne _ _ (by simp [z5, z8])⟩
    have h6 : z6 ∉ ({z7, z8} : Finset (Counts 3)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hne _ _ (by simp [z6, z7]), hne _ _ (by simp [z6, z8])⟩
    have h7 : z7 ≠ z8 := hne _ _ (by simp [z7, z8])
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
        Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_insert h6,
        Finset.sum_insert (Finset.notMem_singleton.mpr h7), Finset.sum_singleton]
    ring
  have hZ := hsum_post (fun _ => (1 : ℝ))
  have hS0 := hsum_post (fun z => (z 0 : ℝ))
  have hS2 := hsum_post (fun z => (z 2 : ℝ))
  have hS02 := hsum_post (fun z => (z 0 : ℝ) * (z 2 : ℝ))
  simp only [mul_one, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8,
    z1, z2, z3, z4, z5, z6, z7, z8] at hZ hS0 hS2 hS02
  norm_num at hZ hS0 hS2 hS02
  rw [hZ, hS0, hS2, hS02] at hnc
  linarith

/-! ## Pillar V: Exact `ℓ₁`-Influence `= 1` & `1`-Spectral Independence (Conjecture 5) -/

/-- Pairwise urn influence of incrementing urn `u` from `k` to `k + 1` on urn `v`:
`Ψ(u, k; v) = E[B_v | B_u = k + 1] - E[B_v | B_u = k]`. -/
def urnInfluence {m n : ℕ} (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ)
    (u v : Fin n) (k : ℕ) : ℝ :=
  fiberSum p w u (fun x => (x v : ℝ)) (k + 1) / marginalMass p w u (k + 1) -
    fiberSum p w u (fun x => (x v : ℝ)) k / marginalMass p w u k

/-- **Every Off-Diagonal Urn Influence is Nonpositive** under arbitrary `Ordered` tilts
(and hence under arbitrary interval reports!):
`E[B_v | B_u = k + 1] ≤ E[B_v | B_u = k]` for all `v ≠ u`. -/
theorem urn_influence_nonpos {m n : ℕ}
    (p : Fin m → Fin n → ℝ) (hp : ∀ a j, 0 ≤ p a j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j r, 0 ≤ w j r) (hw : ∀ j, Ordered (w j))
    (u v : Fin n) (huv : v ≠ u) (k : ℕ)
    (hpos0 : 0 < marginalMass p w u k) (hpos1 : 0 < marginalMass p w u (k + 1)) :
    urnInfluence p w u v k ≤ 0 := by
  unfold urnInfluence
  rw [sub_nonpos, div_le_div_iff₀ hpos1 hpos0]
  have hf : localTest {v} (fun x : Counts n => (x v : ℝ)) :=
    ⟨fun x y hxy => Nat.cast_le.mpr (hxy v),
     fun x y hxy => by dsimp only; rw [hxy v (Finset.mem_singleton_self v)]⟩
  exact exact_count_regression_antitone p hp w hw0 hw u {v}
    (by simp [huv.symm]) (fun x => (x v : ℝ)) hf (Nat.le_succ k)

/-- Sum of `occupancy a v` over all `v : Fin n` equals `m`. -/
lemma sum_occupancy_eq {m n : ℕ} (a : Fin m → Fin n) :
    ∑ v : Fin n, (occupancy a v : ℝ) = (m : ℝ) := by
  have hnat : ∑ v : Fin n, occupancy a v = m := by
    unfold occupancy
    have h := Finset.card_eq_sum_card_fiberwise (f := a) (s := Finset.univ) (t := Finset.univ)
      (fun x _ => Finset.mem_univ (a x))
    simpa using h.symm
  exact_mod_cast hnat

/-- **Exact Urn-Level `ℓ₁`-Influence `= 1` under Arbitrary Interval Reports (Conjecture 5)**:
For ANY `Ordered`-tilted competing-urn law `(p, w)` (including arbitrary interval reports where
single-ball Glauber dynamics disconnects!), any urn `u`, and any adjacent supported counts
`k, k + 1`:
1. Every off-diagonal influence `Ψ(u, k; v) ≤ 0` (`v ≠ u`),
2. Their sum is `∑_{v ≠ u} Ψ(u, k; v) = -1`, and therefore
3. The exact `ℓ₁`-influence (Dobrushin / `∞`-norm row sum) is **EXACTLY `1`**:
   `∑_{v ≠ u} |E[B_v | B_u = k + 1] - E[B_v | B_u = k]| = 1`! -/
theorem urn_l1_influence_eq_one {m n : ℕ}
    (p : Fin m → Fin n → ℝ) (hp : ∀ a j, 0 ≤ p a j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j r, 0 ≤ w j r) (hw : ∀ j, Ordered (w j))
    (u : Fin n) (k : ℕ)
    (hpos0 : 0 < marginalMass p w u k) (hpos1 : 0 < marginalMass p w u (k + 1)) :
    ∑ v ∈ Finset.univ.erase u, |urnInfluence p w u v k| = 1 := by
  have hnonpos : ∀ v ∈ Finset.univ.erase u, urnInfluence p w u v k ≤ 0 := fun v hv =>
    urn_influence_nonpos p hp w hw0 hw u v (Finset.ne_of_mem_erase hv) k hpos0 hpos1
  have habs :
      ∑ v ∈ Finset.univ.erase u, |urnInfluence p w u v k| =
        - ∑ v ∈ Finset.univ.erase u, urnInfluence p w u v k := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v hv => abs_of_nonpos (hnonpos v hv)
  rw [habs]
  -- Compute `∑_{v ≠ u} E[B_v | B_u = r] = m - r` for any supported `r`!
  have hrow (r : ℕ) (hpos : 0 < marginalMass p w u r) :
      ∑ v ∈ Finset.univ.erase u,
        fiberSum p w u (fun x => (x v : ℝ)) r / marginalMass p w u r = (m : ℝ) - (r : ℝ) := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv, div_eq_iff (ne_of_gt hpos)]
    unfold fiberSum marginalMass
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases har : occupancy a u = r
    · simp only [har, ↓reduceIte]
      rw [← Finset.mul_sum]
      have htot := sum_occupancy_eq a
      rw [← Finset.add_sum_erase Finset.univ (fun v => (occupancy a v : ℝ)) (Finset.mem_univ u),
          har] at htot
      have hrem : ∑ v ∈ Finset.univ.erase u, (occupancy a v : ℝ) = (m : ℝ) - (r : ℝ) := by
        linarith
      rw [hrem, mul_comm]
    · simp [har]
  have hsum :
      ∑ v ∈ Finset.univ.erase u, urnInfluence p w u v k = -1 := by
    unfold urnInfluence
    rw [Finset.sum_sub_distrib, hrow (k + 1) hpos1, hrow k hpos0]
    push_cast; ring
  rw [hsum]; norm_num

/-- **Exact `1`-Spectral Independence from `ℓ₁`-Influence `≤ 1` (Gershgorin / `ℓ_∞` Norm)**:
For ANY finite matrix `Ψ : α → α → ℝ` with zero diagonal (`Ψ e e = 0`) and row `ℓ₁`-norm at most
`1` (`∑_{f ≠ e} |Ψ e f| ≤ 1`, which holds with equality `= 1` at every urn level by
`urn_l1_influence_eq_one` and at every slot pinning of the shuffled-slot lift in `SlotProof.lean`),
every real eigenvalue `λ` of `Ψ` (i.e. `∃ v ≠ 0, ∀ e, ∑ f, Ψ e f * v f = λ * v e`) satisfies
`|λ| ≤ 1` (and in particular `λ ≤ 1`: exact `1`-spectral independence)! -/
theorem spectral_independence_of_l1_influence_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (Ψ : α → α → ℝ) (hdiag : ∀ e, Ψ e e = 0)
    (hl1 : ∀ e, ∑ f ∈ Finset.univ.erase e, |Ψ e f| ≤ 1)
    (lam : ℝ) (v : α → ℝ) (hv : ∃ e, v e ≠ 0)
    (heig : ∀ e, ∑ f : α, Ψ e f * v f = lam * v e) :
    |lam| ≤ 1 := by
  have hne : (Finset.univ : Finset α).Nonempty := by
    rcases hv with ⟨e, _⟩; exact ⟨e, Finset.mem_univ e⟩
  obtain ⟨e₀, _, he₀_max⟩ := Finset.exists_max_image Finset.univ (fun e => |v e|) hne
  have hv_pos : 0 < |v e₀| := by
    rcases hv with ⟨e, he⟩
    exact lt_of_lt_of_le (abs_pos.mpr he) (he₀_max e (Finset.mem_univ e))
  have h1 : |lam| * |v e₀| ≤ 1 * |v e₀| := by
    calc |lam| * |v e₀|
        = |lam * v e₀| := (abs_mul lam (v e₀)).symm
      _ = |∑ f : α, Ψ e₀ f * v f| := by rw [heig e₀]
      _ = |∑ f ∈ Finset.univ.erase e₀, Ψ e₀ f * v f| := by
          rw [← Finset.add_sum_erase Finset.univ (fun f => Ψ e₀ f * v f) (Finset.mem_univ e₀),
              hdiag e₀, zero_mul, zero_add]
      _ ≤ ∑ f ∈ Finset.univ.erase e₀, |Ψ e₀ f * v f| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ f ∈ Finset.univ.erase e₀, |Ψ e₀ f| * |v f| :=
          Finset.sum_congr rfl fun f _ => abs_mul _ _
      _ ≤ ∑ f ∈ Finset.univ.erase e₀, |Ψ e₀ f| * |v e₀| :=
          Finset.sum_le_sum fun f _ =>
            mul_le_mul_of_nonneg_left (he₀_max f (Finset.mem_univ f)) (abs_nonneg _)
      _ = (∑ f ∈ Finset.univ.erase e₀, |Ψ e₀ f|) * |v e₀| := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * |v e₀| := mul_le_mul_of_nonneg_right (hl1 e₀) (le_of_lt hv_pos)
  linarith [le_of_mul_le_mul_right h1 hv_pos]

end

end IntervalUrns.CrossRepoTheorems
