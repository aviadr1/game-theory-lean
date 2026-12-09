import research.IntervalUrns.StronglyRayleighGoldmanTwoBlocks

/-!
# Goldman's Conjecture for ALL `k` Blocks and ALL Strongly Rayleigh Measures

This module proves **Goldman's Conjecture in full generality** — pairwise negative correlation
conditioned on **ANY number `k : ℕ` of simultaneous non-Pólya–Schur lower-cutoff events**
`|ω ∩ R₁| ≥ 1 ∧ ⋯ ∧ |ω ∩ R_k| ≥ 1`, and across the entire `k`-dimensional `PF₂` cube
`(α₁, …, α_k) ∈ [0, 1]^k`, with arbitrary background elements, for **every Strongly Rayleigh
measure** `μ : (Fin n → Bool) → ℝ` (homogeneous or non-homogeneous, determinantal or
non-determinantal).

## Proof Architecture (Single Induction on `k`)

The key insight that closes the induction for all `k` (overcoming the sign-indefiniteness barrier
where specialized polynomials have negative `z_e z_f` coefficients) is to work with **arbitrary
sign-indefinite real-stable multiaffine polynomials** `IsRealStableMA μ` and track the **inverted
diagonal quadratic**
`F_I^*(u) := p₁₁ + (p₁₀ + p₀₁) u + p₀₀ u² = u² F_I(1/u)`
whose leading coefficient `p₀₀ = F_I(0)` is **always strictly positive** regardless of the sign
of `p₁₁`:

1. **Zero-Hurwitz Real Specialization (`ma_spec1_stable`)**:
   Specializing any single variable of a real-stable multiaffine polynomial to any real value
   `r ∈ ℝ` (positive, zero, or negative) preserves `IsRealStableMA` whenever the result is not
   identically zero.
2. **Origin-Fixing Möbius Shear (`ma_shear_stable`)**:
   For any `α ∈ ℝ`, `(1 + α z_e) P(z[e ↦ z_e / (1 + α z_e)])` preserves `IsRealStableMA`, leaves
   `P(z[e ↦ 0])` identically unchanged (hence preserves all positivity hypotheses on `z_e = z_f = 0`),
   leaves `p₀₀ p₁₁ - p₁₀ p₀₁` identically invariant, and sets `p̃₁₀ = p₁₀ + α p₀₀`. Choosing
   `α = (p₀₁ - p₁₀) / p₀₀` equalizes `p̃₁₀ = p̃₀₁` **with no sign assumptions on `p₁₀, p₀₁, p₁₁`**,
   so the diagonal discriminant inequality `4 p̃₀₀ p̃₁₁ ≤ (p̃₁₀ + p̃₀₁)²` immediately implies
   `p₀₀ p₁₁ ≤ p₁₀ p₀₁`.
3. **Base Case `k = 0` (`base_k0_u2_mono`)**:
   For any sign-indefinite `IsRealStableMA μ` with `evalAtSubset μ B > 0` and
   `evalAtSubset μ (insert v B) > 0`, the larger root `u₂(S)` of `Q_S^*(u)` satisfies
   `u₂(B) ≤ u₂(insert v B)` (proved directly by complex perturbation in `ℍ × ℍ`, handling both
   simple and double roots).
4. **All-`k` Inductive Closure (`all_k_sr_induction`)**:
   Simultaneously proves by induction on `k`:
   - `RR₂` for `k` blocks on any `IsRealStableMA μ` satisfying the positivity condition
     `PosCond k μ B R c` (`∀ I ⊆ Fin k, ∀ B ⊆ S ⊆ B ∪ ⋃_{r ∉ I} R r, 0 < F_I(μ; S)`), and
   - Monotonicity of the larger root `u₂^{(k)}(B) ≤ u₂^{(k)}(insert v B)`.
   In the step `k → k + 1`:
   - Telescoping `IH(k).2` over `R_{k+1}` gives `u₂^{(k)}(B) ≤ u₂^{(k)}(B ∪ R_{k+1})`, so
     `F_{k+1}^*(u₂^{(k)}(B ∪ R_{k+1}); B) ≤ 0`, yielding `disc ≥ 0`, `u₂^{(k+1)}(B) ≥ u₂^{(k)}(B ∪ R_{k+1})`,
     and (via `ma_shear_stable`) `RR₂` at level `k + 1`.
   - For root monotonicity `u₂^{(k+1)}(B) ≤ u₂^{(k+1)}(insert v B)`: if
     `u₂^{(k+1)}(B) ≤ u₂^{(k)}(insert v (B ∪ R_{k+1}))`, we are done immediately; otherwise at
     `u > u_* := u₂^{(k+1)}(B)` (`u ≠ 0`), `P_u(z) := u² P(z[e ↦ 1/u, f ↦ 1/u])` is real-stable
     and satisfies `PosCond k` on every intermediate `S`, so `IH(k).1` telescopes over `R_{k+1}`
     and letting `u → u_*⁺` gives `F_{k+1}^*(u_*; insert v B) ≤ 0`, hence
     `u_* ≤ u₂^{(k+1)}(insert v B)`.
5. **Regularization & Main Theorems (`stronglyRayleigh_all_k_soft_lower_cutoff_rr2`,
   `stronglyRayleigh_goldman_conjecture_all_k`)**:
   Applying the shift + all-variable Möbius shear regularization (`ε → 0⁺`) to any Strongly
   Rayleigh measure `μ ≥ 0` makes every coefficient strictly positive, discharges `PosCond k`
   for all `k`, and yields the all-`k` soft lower-cutoff `RR₂` cube (`α ∈ [0, 1]^k`) and
   Goldman's Conjecture for all `k : ℕ` and all Strongly Rayleigh measures.
   (Note: `α i ∈ [0, 1]` weights `|ω ∩ R i| = 0` by `α i` and `|ω ∩ R i| ≥ 1` by `1` — i.e. the
   2-level soft lower-cutoff weight, not an arbitrary log-concave / `PF₂` weight sequence.)
-/

namespace IntervalUrns.StronglyRayleighGoldmanAllK

open scoped BigOperators
open IntervalUrns.MobiusRayleighContraction
open IntervalUrns.StronglyRayleighGoldmanTwoBlocks

/-! ## Part 1: Sign-Indefinite Real-Stable Multiaffine Polynomials, Real Specialization, and Möbius Shear -/

/-- A multiaffine real polynomial (represented by its coefficient function `μ : (Fin n → Bool) → ℝ`,
with **arbitrary signs**) is real-stable if `srEvalC μ z ≠ 0` on the open upper half-plane `ℍ^n`. -/
def IsRealStableMA {n : ℕ} (μ : (Fin n → Bool) → ℝ) : Prop :=
  ∀ z : Fin n → ℂ, (∀ i, 0 < (z i).im) → srEvalC μ z ≠ 0

lemma isRealStableMA_of_isStronglyRayleigh {n : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ) : IsRealStableMA μ :=
  fun z hz => hSR.2 z (fun i => Or.inl (hz i))

/-- Indicator vector `1_S : Fin n → ℝ` (`1` on `S`, `0` outside `S`). -/
def indVec {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝ :=
  fun i => if i ∈ S then 1 else 0

/-- Evaluation of `μ` at `1_S` (`z_i = 1` for `i ∈ S`, `z_i = 0` for `i ∉ S`). -/
def evalAtSubset {n : ℕ} (μ : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  srEvalR μ (indVec S)

lemma evalAtSubset_eq_sum {n : ℕ} (μ : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    evalAtSubset μ S = ∑ ω : Fin n → Bool, if (∀ i, ω i = true → i ∈ S) then μ ω else 0 := by
  dsimp only [evalAtSubset, srEvalR, indVec]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : ∀ i, ω i = true → i ∈ S
  · rw [if_pos h]
    have hprod : (∏ i : Fin n, if ω i = true then (if i ∈ S then (1 : ℝ) else 0) else 1) = 1 :=
      Finset.prod_eq_one fun i _ => by
        cases hω : ω i
        · simp
        · simp [h i hω]
    rw [hprod, mul_one]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i₀, hωi₀, hi₀S⟩ := h
    have hprod : (∏ i : Fin n, if ω i = true then (if i ∈ S then (1 : ℝ) else 0) else 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hωi₀, hi₀S])
    rw [hprod, mul_zero]

/-- Multiaffine decomposition of `srEvalC` in a single coordinate `i`. -/
lemma srEvalC_decomp1 {n : ℕ} (μ : (Fin n → Bool) → ℝ) (i : Fin n) (z : Fin n → ℂ) (w : ℂ) :
    srEvalC μ (Function.update z i w) =
      (∑ ω : Fin n → Bool, if ω i = false then
        (μ ω : ℂ) * ∏ k ∈ Finset.univ.erase i, if ω k then z k else 1 else 0) +
      w * (∑ ω : Fin n → Bool, if ω i = true then
        (μ ω : ℂ) * ∏ k ∈ Finset.univ.erase i, if ω k then z k else 1 else 0) := by
  dsimp only [srEvalC]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : (∏ k ∈ Finset.univ.erase i, if ω k = true then Function.update z i w k else 1) =
      ∏ k ∈ Finset.univ.erase i, if ω k = true then z k else 1 :=
    Finset.prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hrest, Function.update_self]
  cases hω : ω i <;> simp [mul_comm, mul_left_comm]

/-- Single-variable real specialization `z_i ↦ r` of a multiaffine polynomial `μ`.
The resulting polynomial has degree `0` in variable `i` (all coefficients with `ω i = true` are `0`). -/
def spec1MA {n : ℕ} (μ : (Fin n → Bool) → ℝ) (i : Fin n) (r : ℝ) : (Fin n → Bool) → ℝ :=
  fun ω => if ω i = false then μ ω + r * μ (Function.update ω i true) else 0

lemma srEvalC_spec1MA {n : ℕ} (μ : (Fin n → Bool) → ℝ) (i : Fin n) (r : ℝ) (z : Fin n → ℂ) :
    srEvalC (spec1MA μ i r) z = srEvalC μ (Function.update z i (r : ℂ)) := by
  rw [srEvalC_decomp1]
  dsimp only [srEvalC, spec1MA]
  have hsplit :
      (∑ ω : Fin n → Bool,
        ((if ω i = false then μ ω + r * μ (Function.update ω i true) else 0 : ℝ) : ℂ) *
          ∏ k : Fin n, if ω k = true then z k else 1) =
      (∑ ω : Fin n → Bool, if ω i = false then
        (μ ω : ℂ) * ∏ k ∈ Finset.univ.erase i, if ω k = true then z k else 1 else 0) +
      (r : ℂ) * (∑ ω : Fin n → Bool, if ω i = false then
        (μ (Function.update ω i true) : ℂ) *
          ∏ k ∈ Finset.univ.erase i, if ω k = true then z k else 1 else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    cases hω : ω i
    · simp only [↓reduceIte, Bool.false_eq_true, one_mul, Complex.ofReal_add, Complex.ofReal_mul]
      ring
    · simp
  rw [hsplit]
  congr 2
  -- Bijection `ω ↦ Function.update ω i true` between `{ω | ω i = false}` and `{ω | ω i = true}`:
  refine Finset.sum_bij (fun ω _ => Function.update ω i (!ω i))
    (fun ω _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro ω₁ _ ω₂ _ h
    ext k
    by_cases hk : k = i
    · subst hk
      have := congr_fun h k
      simp only [Function.update_self] at this
      cases h1 : ω₁ k <;> cases h2 : ω₂ k <;> simp_all
    · have := congr_fun h k
      simpa [Function.update_of_ne hk] using this
  · intro τ _
    refine ⟨Function.update τ i (!τ i), Finset.mem_univ _, ?_⟩
    ext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  · intro ω _
    cases hω : ω i
    · simp only [↓reduceIte, Bool.not_false, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun k hk => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    · simp [hω]

lemma srEvalR_spec1MA {n : ℕ} (μ : (Fin n → Bool) → ℝ) (i : Fin n) (r : ℝ) (x : Fin n → ℝ) :
    srEvalR (spec1MA μ i r) x = srEvalR μ (Function.update x i r) := by
  have hc := srEvalC_spec1MA μ i r (fun k => (x k : ℂ))
  have hupd : Function.update (fun k => (x k : ℂ)) i (r : ℂ) = fun k => (Function.update x i r k : ℂ) := by
    ext k; by_cases hk : k = i <;> simp [hk]
  rw [hupd, srEvalC_ofReal, srEvalC_ofReal] at hc
  exact Complex.ofReal_injective hc

set_option maxHeartbeats 400000 in
/-- Helper: a non-zero complex polynomial `p : Polynomial ℂ` with `p.eval 0 = 0` takes values with
arbitrarily small positive `Im` (in fact any argument `θ`) near `0`! More precisely, for any
`c : ℂ` (`c ≠ 0`), any `p : Polynomial ℂ` with `p ≠ 0`, `p.eval 0 = 0`, and any `δ > 0`,
there exists `t : ℂ` with `‖t‖ < δ` such that `0 < (p.eval t / c).im`? Even cleaner:
for any `p, q : Polynomial ℂ` with `p ≠ 0`, `p.eval 0 = 0`, `q.eval 0 ≠ 0`, and any `δ > 0`,
there exists `t : ℂ` with `‖t‖ < δ`, `q.eval t ≠ 0`, and `0 < (-(p.eval t) / q.eval t).im`. -/
lemma poly_ratio_pos_im_near_zero {p q : Polynomial ℂ} (hp : p ≠ 0) (hp0 : p.eval 0 = 0)
    (hq0 : q.eval 0 ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℂ, ‖t‖ < δ ∧ q.eval t ≠ 0 ∧ 0 < (-(p.eval t) / q.eval t).im := by
  -- Factor `p = X^m * p₁` with `m = p.rootMultiplicity 0 ≥ 1` and `p₁.eval 0 ≠ 0`:
  set m := p.rootMultiplicity 0
  have hm_pos : 0 < m := (Polynomial.rootMultiplicity_pos hp).mpr hp0
  obtain ⟨p₁, hp_eq, hp₁0⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  have hp₁_ne : p₁.eval 0 ≠ 0 := by
    intro h0; exact hp₁0 (Polynomial.dvd_iff_isRoot.mpr h0)
  have hXsub : Polynomial.X - Polynomial.C (0 : ℂ) = Polynomial.X := by simp
  rw [hXsub] at hp_eq
  -- Set `c := -(p₁.eval 0) / (q.eval 0) ≠ 0`, and pick `u : ℂ` with `‖u‖ = 1` and `(u^m * c).im = ‖c‖ > 0`!
  set c := -(p₁.eval 0) / q.eval 0
  have hc_ne : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hp₁_ne) hq0
  have hc_norm : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  -- Choose angle `θ = (π/2 - Complex.arg c) / m`, `u = exp (I * θ)`: then `u^m * c = I * ‖c‖`!
  set θ := (Real.pi / 2 - Complex.arg c) / (m : ℝ)
  set u := Complex.exp (Complex.I * (θ : ℂ))
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  have hum_mul : u ^ m * c = Complex.I * (‖c‖ : ℂ) := by
    have hpow : u ^ m = Complex.exp (Complex.I * ((Real.pi / 2 - Complex.arg c : ℝ) : ℂ)) := by
      dsimp only [u]
      rw [← Complex.exp_nat_mul]
      congr 1
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
      dsimp only [θ]; push_cast; field_simp [hm_ne]
    have hc_polar : c = (‖c‖ : ℂ) * Complex.exp ((Complex.arg c : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I c).symm
    have hexp : Complex.exp (Complex.I * ((Real.pi / 2 - Complex.arg c : ℝ) : ℂ)) *
        Complex.exp ((Complex.arg c : ℂ) * Complex.I) = Complex.I := by
      rw [← Complex.exp_add]
      have harg : Complex.I * ((Real.pi / 2 - Complex.arg c : ℝ) : ℂ) +
          (Complex.arg c : ℂ) * Complex.I = (Real.pi / 2 : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_pi_div_two_mul_I]
    calc u ^ m * c
        = Complex.exp (Complex.I * ((Real.pi / 2 - Complex.arg c : ℝ) : ℂ)) *
            ((‖c‖ : ℂ) * Complex.exp ((Complex.arg c : ℂ) * Complex.I)) := by
          rw [hpow]; conv_lhs => arg 2; rw [hc_polar]
      _ = (‖c‖ : ℂ) * (Complex.exp (Complex.I * ((Real.pi / 2 - Complex.arg c : ℝ) : ℂ)) *
            Complex.exp ((Complex.arg c : ℂ) * Complex.I)) := by ring
      _ = Complex.I * (‖c‖ : ℂ) := by rw [hexp, mul_comm]
  -- As `r → 0⁺`, `g(r) := -(p₁.eval (r * u)) / (q.eval (r * u)) * u^m → c * u^m = I * ‖c‖`!
  let g (r : ℝ) : ℂ := -(p₁.eval ((r : ℂ) * u)) / q.eval ((r : ℂ) * u) * u ^ m
  have hg_cont : ContinuousAt g 0 := by
    have hru : Continuous (fun r : ℝ => (r : ℂ) * u) := Complex.continuous_ofReal.mul continuous_const
    have hp1c : Continuous (fun r : ℝ => -(p₁.eval ((r : ℂ) * u))) :=
      (p₁.continuous.comp hru).neg
    have hqc : Continuous (fun r : ℝ => q.eval ((r : ℂ) * u)) := q.continuous.comp hru
    have hq0' : q.eval ((0 : ℝ) * u) ≠ 0 := by simpa using hq0
    exact (hp1c.continuousAt.div hqc.continuousAt hq0').mul continuousAt_const
  have hg0 : g 0 = Complex.I * (‖c‖ : ℂ) := by
    dsimp only [g]
    simp only [Complex.ofReal_zero, zero_mul]
    rw [mul_comm, ← hum_mul]
  have hq_cont : ContinuousAt (fun r : ℝ => q.eval ((r : ℂ) * u)) 0 :=
    (q.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  have him_cont : ContinuousAt (fun r : ℝ => (g r).im) 0 := Complex.continuous_im.continuousAt.comp hg_cont
  have him0 : 0 < (g 0).im := by rw [hg0]; simp [hc_norm]
  have hev_im : ∀ᶠ r : ℝ in nhds 0, 0 < (g r).im :=
    him_cont.eventually (lt_mem_nhds him0)
  have hev_q : ∀ᶠ r : ℝ in nhds 0, q.eval ((r : ℂ) * u) ≠ 0 :=
    hq_cont.eventually (isOpen_ne.mem_nhds (by simpa using hq0))
  have hev_ball : ∀ᶠ r : ℝ in nhds 0, |r| < δ :=
    Metric.ball_mem_nhds 0 hδ |> Filter.mem_of_superset <| fun r hr => by simpa [Real.dist_eq] using hr
  have hev_all : ∀ᶠ r : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < r ∧ |r| < δ ∧ q.eval ((r : ℂ) * u) ≠ 0 ∧ 0 < (g r).im := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev_ball,
      nhdsWithin_le_nhds hev_q, nhdsWithin_le_nhds hev_im] with r hr1 hr2 hr3 hr4
    exact ⟨hr1, hr2, hr3, hr4⟩
  have hnebot : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioi]; exact show (0 : ℝ) ≤ 0 from le_rfl
  obtain ⟨r, hr_pos, hr_lt, hq_ne, him_pos⟩ := hev_all.exists
  refine ⟨(r : ℂ) * u, ?_, hq_ne, ?_⟩
  · rw [norm_mul, Complex.norm_real, hu_norm, mul_one]; exact hr_lt
  · have hpeval : -(p.eval ((r : ℂ) * u)) / q.eval ((r : ℂ) * u) = ((r ^ m : ℝ) : ℂ) * g r := by
      rw [hp_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_pow]
      dsimp only [g]; push_cast; ring
    rw [hpeval, Complex.im_ofReal_mul]
    exact mul_pos (pow_pos hr_pos m) him_pos

/-- **Zero-Hurwitz 1-variable real specialization**: specializing variable `i` of a real-stable
multiaffine polynomial `μ` to ANY real number `r ∈ ℝ` preserves `IsRealStableMA` whenever the
specialized polynomial is not identically zero. -/
theorem ma_spec1_stable {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hRS : IsRealStableMA μ)
    (i : Fin n) (r : ℝ) (hne : ∃ z₀ : Fin n → ℂ, srEvalC (spec1MA μ i r) z₀ ≠ 0) :
    IsRealStableMA (spec1MA μ i r) := by
  intro z hz hzero
  obtain ⟨z₀, hz₀⟩ := hne
  -- Write `srEvalC μ (update z i w) = A(z) + w * B(z)`:
  let A (y : Fin n → ℂ) : ℂ :=
    ∑ ω : Fin n → Bool, if ω i = false then
      (μ ω : ℂ) * ∏ k ∈ Finset.univ.erase i, if ω k then y k else 1 else 0
  let B (y : Fin n → ℂ) : ℂ :=
    ∑ ω : Fin n → Bool, if ω i = true then
      (μ ω : ℂ) * ∏ k ∈ Finset.univ.erase i, if ω k then y k else 1 else 0
  have hdecomp : ∀ (y : Fin n → ℂ) (w : ℂ), srEvalC μ (Function.update y i w) = A y + w * B y :=
    fun y w => srEvalC_decomp1 μ i y w
  have hspec_eq : ∀ y : Fin n → ℂ, srEvalC (spec1MA μ i r) y = A y + (r : ℂ) * B y := fun y => by
    rw [srEvalC_spec1MA, hdecomp]
  -- If `B z = 0`, then `A z = 0` as well, so `srEvalC μ (update z i (r + I)) = 0`, contradiction!
  by_cases hBz : B z = 0
  · have hAz : A z = 0 := by rw [hspec_eq] at hzero; rw [hBz, mul_zero, add_zero] at hzero; exact hzero
    have hcontra := hRS (Function.update z i ((r : ℂ) + Complex.I)) (fun k => by
      by_cases hk : k = i
      · subst hk; simp
      · rw [Function.update_of_ne hk]; exact hz k)
    rw [hdecomp, hAz, hBz, mul_zero, add_zero] at hcontra
    exact hcontra rfl
  · -- `B z ≠ 0`: interpolate along the complex line `y(t) = z + t • (z₀ - z)`!
    let d : Fin n → ℂ := fun k => z₀ k - z k
    let polyLine (f : (Fin n → Bool) → ℂ) : Polynomial ℂ :=
      ∑ ω : Fin n → Bool, Polynomial.C (f ω) *
        ∏ k ∈ Finset.univ.erase i,
          if ω k = true then Polynomial.C (z k) + Polynomial.C (d k) * Polynomial.X else 1
    have hpolyLine_eval : ∀ (f : (Fin n → Bool) → ℂ) (t : ℂ),
        (polyLine f).eval t =
          ∑ ω : Fin n → Bool, f ω *
            ∏ k ∈ Finset.univ.erase i, if ω k = true then z k + t * d k else 1 := fun f t => by
      dsimp only [polyLine]
      change (Polynomial.evalRingHom t) (∑ ω : Fin n → Bool, _) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      congr 1; refine Finset.prod_congr rfl fun k _ => ?_
      split_ifs
      · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_comm]
      · simp only [Polynomial.eval_one]
    let pA : Polynomial ℂ := polyLine (fun ω => if ω i = false then (μ ω : ℂ) else 0)
    let pB : Polynomial ℂ := polyLine (fun ω => if ω i = true then (μ ω : ℂ) else 0)
    have hpA : ∀ t : ℂ, pA.eval t = A (fun k => z k + t * d k) := fun t => by
      rw [hpolyLine_eval]; dsimp only [A]
      refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
    have hpB : ∀ t : ℂ, pB.eval t = B (fun k => z k + t * d k) := fun t => by
      rw [hpolyLine_eval]; dsimp only [B]
      refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
    let pG : Polynomial ℂ := pA + Polynomial.C (r : ℂ) * pB
    have hpG_eval : ∀ t : ℂ, pG.eval t = srEvalC (spec1MA μ i r) (fun k => z k + t * d k) := fun t => by
      dsimp only [pG]; rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hpA, hpB, hspec_eq]
    have hpG0 : pG.eval 0 = 0 := by rw [hpG_eval]; simpa using hzero
    have hpG1 : pG.eval 1 ≠ 0 := by
      rw [hpG_eval]
      have h1 : (fun k => z k + 1 * d k) = z₀ := by ext k; dsimp only [d]; ring
      rwa [h1]
    have hpG_ne : pG ≠ 0 := fun h0 => hpG1 (by rw [h0, Polynomial.eval_zero])
    have hpB0 : pB.eval 0 ≠ 0 := by rw [hpB]; simpa using hBz
    -- Pick `δ > 0` small enough that `‖t‖ < δ ⟹ ∀ k, 0 < (z k + t * d k).im`:
    let M : ℝ := 1 + ∑ k : Fin n, ‖d k‖
    have hM_pos : 0 < M := by
      have : 0 ≤ ∑ k : Fin n, ‖d k‖ := Finset.sum_nonneg fun k _ => norm_nonneg _
      linarith
    have hex_min : ∃ η : ℝ, 0 < η ∧ ∀ k : Fin n, η ≤ (z k).im := by
      by_cases hn : n = 0
      · subst hn; exact ⟨1, one_pos, fun k => Fin.elim0 k⟩
      · have hne_u : (Finset.univ : Finset (Fin n)).Nonempty :=
          ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
        obtain ⟨k₀, _, hk₀⟩ := Finset.exists_min_image Finset.univ (fun k => (z k).im) hne_u
        exact ⟨(z k₀).im, hz k₀, fun k => hk₀ k (Finset.mem_univ k)⟩
    obtain ⟨η, hη_pos, hη_le⟩ := hex_min
    obtain ⟨t, ht_lt, hpB_ne, him_pos⟩ :=
      poly_ratio_pos_im_near_zero hpG_ne hpG0 hpB0 (div_pos hη_pos hM_pos)
    let yt : Fin n → ℂ := fun k => z k + t * d k
    let wt : ℂ := (r : ℂ) - pG.eval t / pB.eval t
    have hyt_im : ∀ k : Fin n, 0 < (yt k).im := fun k => by
      dsimp only [yt]
      rw [Complex.add_im]
      have hbd : |(t * d k).im| ≤ ‖t‖ * ‖d k‖ := by
        calc |(t * d k).im| ≤ ‖t * d k‖ := Complex.abs_im_le_norm _
          _ = ‖t‖ * ‖d k‖ := norm_mul _ _
      have hdk_le : ‖d k‖ < M := by
        have h1 : ‖d k‖ ≤ ∑ j : Fin n, ‖d j‖ :=
          Finset.single_le_sum (fun j _ => norm_nonneg (d j)) (Finset.mem_univ k)
        dsimp only [M]; linarith
      have hprod : ‖t‖ * ‖d k‖ < η := by
        have h1 : ‖t‖ * M < η := (lt_div_iff₀ hM_pos).mp ht_lt
        have h2 : ‖t‖ * ‖d k‖ ≤ ‖t‖ * M := mul_le_mul_of_nonneg_left (le_of_lt hdk_le) (norm_nonneg t)
        linarith
      have habs := (abs_le.mp hbd).1
      have hzk := hη_le k
      linarith
    have hwt_im : 0 < wt.im := by
      dsimp only [wt]
      have heq : ((r : ℂ) - pG.eval t / pB.eval t) = (r : ℂ) + (-(pG.eval t) / pB.eval t) := by ring
      rw [heq, Complex.add_im, Complex.ofReal_im, zero_add]
      exact him_pos
    have hcontra := hRS (Function.update yt i wt) (fun k => by
      by_cases hk : k = i
      · subst hk; rwa [Function.update_self]
      · rw [Function.update_of_ne hk]; exact hyt_im k)
    apply hcontra
    rw [hdecomp]
    have hAeq : A yt = pA.eval t := (hpA t).symm
    have hBeq : B yt = pB.eval t := (hpB t).symm
    rw [hAeq, hBeq]
    dsimp only [wt, pG]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    field_simp [hpB_ne]
    ring

/-- Origin-fixing Möbius shear in one variable `e` with parameter `α : ℝ`:
`P̃(z) = (1 + α z_e) P(z[e ↦ z_e / (1 + α z_e)])`. -/
def shearMA {n : ℕ} (μ : (Fin n → Bool) → ℝ) (e : Fin n) (α : ℝ) : (Fin n → Bool) → ℝ :=
  fun ω => if ω e = true then μ ω + α * μ (Function.update ω e false) else μ ω

lemma srEvalC_shearMA {n : ℕ} (μ : (Fin n → Bool) → ℝ) (e : Fin n) (α : ℝ) (z : Fin n → ℂ)
    (hden : 1 + (α : ℂ) * z e ≠ 0) :
    srEvalC (shearMA μ e α) z =
      (1 + (α : ℂ) * z e) * srEvalC μ (Function.update z e (z e / (1 + (α : ℂ) * z e))) := by
  conv_lhs => rw [← Function.update_eq_self e z]
  rw [srEvalC_decomp1 (shearMA μ e α) e z (z e)]
  rw [srEvalC_decomp1 μ e z (z e / (1 + (α : ℂ) * z e))]
  have hA : (∑ ω : Fin n → Bool, if ω e = false then
      (shearMA μ e α ω : ℂ) * ∏ k ∈ Finset.univ.erase e, if ω k then z k else 1 else 0) =
      ∑ ω : Fin n → Bool, if ω e = false then
        (μ ω : ℂ) * ∏ k ∈ Finset.univ.erase e, if ω k then z k else 1 else 0 :=
    Finset.sum_congr rfl fun ω _ => by
      cases hω : ω e <;> simp [shearMA, hω]
  have hB : (∑ ω : Fin n → Bool, if ω e = true then
      (shearMA μ e α ω : ℂ) * ∏ k ∈ Finset.univ.erase e, if ω k then z k else 1 else 0) =
      (∑ ω : Fin n → Bool, if ω e = true then
        (μ ω : ℂ) * ∏ k ∈ Finset.univ.erase e, if ω k then z k else 1 else 0) +
      (α : ℂ) * (∑ ω : Fin n → Bool, if ω e = false then
        (μ ω : ℂ) * ∏ k ∈ Finset.univ.erase e, if ω k then z k else 1 else 0) := by
    have h1 : (∑ ω : Fin n → Bool, if ω e = true then
        (shearMA μ e α ω : ℂ) * ∏ k ∈ Finset.univ.erase e, if ω k then z k else 1 else 0) =
        (∑ ω : Fin n → Bool, if ω e = true then
          (μ ω : ℂ) * ∏ k ∈ Finset.univ.erase e, if ω k then z k else 1 else 0) +
        (α : ℂ) * (∑ ω : Fin n → Bool, if ω e = true then
          (μ (Function.update ω e false) : ℂ) *
            ∏ k ∈ Finset.univ.erase e, if ω k then z k else 1 else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      cases hω : ω e
      · simp [hω]
      · simp only [↓reduceIte, shearMA, hω, Complex.ofReal_add, Complex.ofReal_mul]; ring
    rw [h1]; congr 2
    refine Finset.sum_bij (fun ω _ => Function.update ω e (!ω e))
      (fun ω _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro ω₁ _ ω₂ _ h
      ext k; by_cases hk : k = e
      · subst hk; have := congr_fun h k; simp only [Function.update_self] at this
        cases h1 : ω₁ k <;> cases h2 : ω₂ k <;> simp_all
      · have := congr_fun h k; simpa [Function.update_of_ne hk] using this
    · intro τ _
      refine ⟨Function.update τ e (!τ e), Finset.mem_univ _, ?_⟩
      ext k; by_cases hk : k = e
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    · intro ω _
      cases hω : ω e
      · simp [hω]
      · simp only [↓reduceIte, Bool.not_true, Function.update_self]
        congr 1; refine Finset.prod_congr rfl fun k hk => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hA, hB]
  set A' := ∑ ω : Fin n → Bool, if ω e = false then
    (μ ω : ℂ) * ∏ k ∈ Finset.univ.erase e, if ω k then z k else 1 else 0
  set B' := ∑ ω : Fin n → Bool, if ω e = true then
    (μ ω : ℂ) * ∏ k ∈ Finset.univ.erase e, if ω k then z k else 1 else 0
  have h1 : (1 + (α : ℂ) * z e) * (A' + z e / (1 + (α : ℂ) * z e) * B') =
      (1 + (α : ℂ) * z e) * A' + ((1 + (α : ℂ) * z e) * (z e / (1 + (α : ℂ) * z e))) * B' := by ring
  rw [h1, mul_div_cancel₀ _ hden]; ring

/-- `shearMA` preserves `IsRealStableMA` for EVERY real `α : ℝ`! -/
theorem ma_shear_stable {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hRS : IsRealStableMA μ)
    (e : Fin n) (α : ℝ) : IsRealStableMA (shearMA μ e α) := by
  intro z hz
  obtain ⟨hden, him⟩ := im_mobius_pos α (hz e)
  rw [srEvalC_shearMA μ e α z hden]
  refine mul_ne_zero hden (hRS _ fun k => ?_)
  by_cases hk : k = e
  · subst hk; rwa [Function.update_self]
  · rw [Function.update_of_ne hk]; exact hz k

/-- `shearMA μ e α` leaves `evalAtSubset μ S` UNCHANGED whenever `e ∉ S`! -/
lemma evalAtSubset_shearMA_of_not_mem {n : ℕ} (μ : (Fin n → Bool) → ℝ) {e : Fin n} (α : ℝ)
    {S : Finset (Fin n)} (heS : e ∉ S) :
    evalAtSubset (shearMA μ e α) S = evalAtSubset μ S := by
  rw [evalAtSubset_eq_sum, evalAtSubset_eq_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : ∀ i, ω i = true → i ∈ S
  · rw [if_pos h, if_pos h]
    have hωe : ω e = false := by
      cases h' : ω e
      · rfl
      · exact absurd (h e h') heS
    simp [shearMA, hωe]
  · rw [if_neg h, if_neg h]

/-- `evalAtSubset (shearMA μ e α) (insert e S) = evalAtSubset μ (insert e S) + α * evalAtSubset μ S`
whenever `e ∉ S`! -/
lemma evalAtSubset_shearMA_insert {n : ℕ} (μ : (Fin n → Bool) → ℝ) {e : Fin n} (α : ℝ)
    {S : Finset (Fin n)} (heS : e ∉ S) :
    evalAtSubset (shearMA μ e α) (insert e S) = evalAtSubset μ (insert e S) + α * evalAtSubset μ S := by
  rw [evalAtSubset_eq_sum, evalAtSubset_eq_sum, evalAtSubset_eq_sum, Finset.mul_sum]
  have h1 : (∑ ω : Fin n → Bool, if (∀ i, ω i = true → i ∈ insert e S) then shearMA μ e α ω else 0) =
      (∑ ω : Fin n → Bool, if (∀ i, ω i = true → i ∈ insert e S) then μ ω else 0) +
      ∑ ω : Fin n → Bool, if (∀ i, ω i = true → i ∈ insert e S) ∧ ω e = true then
        α * μ (Function.update ω e false) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    cases hωe : ω e <;> split_ifs <;> simp_all [shearMA]
  rw [h1]; congr 1
  refine Finset.sum_bij (fun ω _ => Function.update ω e (!ω e))
    (fun ω _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro ω₁ _ ω₂ _ h
    ext k; by_cases hk : k = e
    · subst hk; have := congr_fun h k; simp only [Function.update_self] at this
      cases h1 : ω₁ k <;> cases h2 : ω₂ k <;> simp_all
    · have := congr_fun h k; simpa [Function.update_of_ne hk] using this
  · intro τ _
    refine ⟨Function.update τ e (!τ e), Finset.mem_univ _, ?_⟩
    ext k; by_cases hk : k = e
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  · intro ω _
    cases hωe : ω e
    · simp only [Bool.false_eq_true, and_false, ↓reduceIte, Bool.not_false]
      have hnot : ¬(∀ i, Function.update ω e true i = true → i ∈ S) := fun hall =>
        heS (hall e (by simp))
      split_ifs <;> simp_all
    · simp only [and_true, Bool.not_true]
      have hiff : (∀ i, ω i = true → i ∈ insert e S) ↔
          (∀ i, Function.update ω e false i = true → i ∈ S) := by
        constructor
        · intro hall i hi
          by_cases hie : i = e
          · rw [hie, Function.update_self] at hi; cases hi
          · rw [Function.update_of_ne hie] at hi
            exact (Finset.mem_insert.mp (hall i hi)).resolve_left hie
        · intro hall i hi
          by_cases hie : i = e
          · rw [hie]; exact Finset.mem_insert_self e S
          · exact Finset.mem_insert_of_mem (hall i (by rwa [Function.update_of_ne hie]))
      split_ifs <;> simp_all

/-- Scaled 2-variable diagonal specialization `P_u(z) := u² P(z[e ↦ 1/u, f ↦ 1/u])` for `u ≠ 0`. -/
noncomputable def spec2DiagMA {n : ℕ} (μ : (Fin n → Bool) → ℝ) (e f : Fin n) (u : ℝ) : (Fin n → Bool) → ℝ :=
  fun ω => u ^ 2 * spec1MA (spec1MA μ e u⁻¹) f u⁻¹ ω

lemma srEvalC_spec2DiagMA {n : ℕ} (μ : (Fin n → Bool) → ℝ) {e f : Fin n} (hef : e ≠ f)
    (u : ℝ) (z : Fin n → ℂ) :
    srEvalC (spec2DiagMA μ e f u) z =
      ((u : ℂ) ^ 2) * srEvalC μ (Function.update (Function.update z f (u⁻¹ : ℂ)) e (u⁻¹ : ℂ)) := by
  have hscale : srEvalC (spec2DiagMA μ e f u) z =
      ((u : ℂ) ^ 2) * srEvalC (spec1MA (spec1MA μ e u⁻¹) f u⁻¹) z := by
    dsimp only [srEvalC, spec2DiagMA]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => by push_cast; ring
  rw [hscale, srEvalC_spec1MA, srEvalC_spec1MA]
  congr 2; ext k
  by_cases hke : k = e
  · subst hke; simp
  · by_cases hkf : k = f
    · subst hkf; simp [hef.symm]
    · simp [hke, hkf]

lemma srEvalR_spec2DiagMA {n : ℕ} (μ : (Fin n → Bool) → ℝ) {e f : Fin n} (hef : e ≠ f)
    (u : ℝ) (x : Fin n → ℝ) :
    srEvalR (spec2DiagMA μ e f u) x =
      u ^ 2 * srEvalR μ (Function.update (Function.update x f u⁻¹) e u⁻¹) := by
  have hc := srEvalC_spec2DiagMA μ hef u (fun k => (x k : ℂ))
  have hupd : Function.update (Function.update (fun k => (x k : ℂ)) f (u⁻¹ : ℂ)) e (u⁻¹ : ℂ) =
      fun k => (Function.update (Function.update x f u⁻¹) e u⁻¹ k : ℂ) := by
    ext k; by_cases hke : k = e
    · subst hke; simp
    · by_cases hkf : k = f
      · subst hkf; simp [hef.symm]
      · simp [hke, hkf]
  rw [hupd, srEvalC_ofReal, srEvalC_ofReal] at hc
  have hcast : ((u : ℂ) ^ 2) * (srEvalR μ (Function.update (Function.update x f u⁻¹) e u⁻¹) : ℂ) =
      ((u ^ 2 * srEvalR μ (Function.update (Function.update x f u⁻¹) e u⁻¹) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast] at hc
  exact Complex.ofReal_injective hc

lemma ma_spec2Diag_stable {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hRS : IsRealStableMA μ)
    {e f : Fin n} (hef : e ≠ f) {u : ℝ} (hu : u ≠ 0)
    (hne : ∃ z₀ : Fin n → ℂ, srEvalC (spec2DiagMA μ e f u) z₀ ≠ 0) :
    IsRealStableMA (spec2DiagMA μ e f u) := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hne12 : ∃ z₁ : Fin n → ℂ, srEvalC (spec1MA (spec1MA μ e u⁻¹) f u⁻¹) z₁ ≠ 0 := by
    refine ⟨z₀, fun h0 => hz₀ ?_⟩
    dsimp only [srEvalC, spec2DiagMA] at h0 ⊢
    have : (∑ ω : Fin n → Bool, ((u ^ 2 * spec1MA (spec1MA μ e u⁻¹) f u⁻¹ ω : ℝ) : ℂ) *
        ∏ k : Fin n, if ω k = true then z₀ k else 1) =
        ((u : ℂ) ^ 2) * ∑ ω : Fin n → Bool, ((spec1MA (spec1MA μ e u⁻¹) f u⁻¹ ω : ℝ) : ℂ) *
          ∏ k : Fin n, if ω k = true then z₀ k else 1 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by push_cast; ring
    rw [this, h0, mul_zero]
  have hne1 : ∃ z₁ : Fin n → ℂ, srEvalC (spec1MA μ e u⁻¹) z₁ ≠ 0 := by
    obtain ⟨z₁, hz₁⟩ := hne12
    exact ⟨Function.update z₁ f ((u⁻¹ : ℝ) : ℂ), by rwa [← srEvalC_spec1MA]⟩
  have hRS1 : IsRealStableMA (spec1MA μ e u⁻¹) := ma_spec1_stable hRS e u⁻¹ hne1
  have hRS2 : IsRealStableMA (spec1MA (spec1MA μ e u⁻¹) f u⁻¹) := ma_spec1_stable hRS1 f u⁻¹ hne12
  intro z hz
  have hscale : srEvalC (spec2DiagMA μ e f u) z =
      ((u : ℂ) ^ 2) * srEvalC (spec1MA (spec1MA μ e u⁻¹) f u⁻¹) z := by
    dsimp only [srEvalC, spec2DiagMA]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by push_cast; ring
  rw [hscale]
  exact mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hu)) (hRS2 z hz)

/-! ## Part 2: Inverted Diagonal Quadratics `Q_S^*`, Base Case `k = 0` (`RR₂` & Root Monotonicity) -/

/-- Probe table `(p₀₀, p₁₀, p₀₁, p₁₁)` of `μ` at background `S` (with `e, f ∉ S`):
`p₀₀ = eval(S)`, `p₁₀ = eval(S ∪ {e}) - eval(S)`, `p₀₁ = eval(S ∪ {f}) - eval(S)`,
`p₁₁ = eval(S ∪ {e, f}) - eval(S ∪ {e}) - eval(S ∪ {f}) + eval(S)`. -/
def probeP00 {n : ℕ} (μ : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  evalAtSubset μ S

def probeP10 {n : ℕ} (μ : (Fin n → Bool) → ℝ) (e : Fin n) (S : Finset (Fin n)) : ℝ :=
  evalAtSubset μ (insert e S) - evalAtSubset μ S

def probeP01 {n : ℕ} (μ : (Fin n → Bool) → ℝ) (f : Fin n) (S : Finset (Fin n)) : ℝ :=
  evalAtSubset μ (insert f S) - evalAtSubset μ S

def probeP11 {n : ℕ} (μ : (Fin n → Bool) → ℝ) (e f : Fin n) (S : Finset (Fin n)) : ℝ :=
  evalAtSubset μ (insert e (insert f S)) - evalAtSubset μ (insert e S) -
    evalAtSubset μ (insert f S) + evalAtSubset μ S

/-- Inverted diagonal quadratic `Q_S^*(u) = p₁₁ + (p₁₀ + p₀₁) u + p₀₀ u²`. -/
def diagQStar {n : ℕ} (μ : (Fin n → Bool) → ℝ) (e f : Fin n) (S : Finset (Fin n)) (u : ℝ) : ℝ :=
  probeP11 μ e f S + (probeP10 μ e S + probeP01 μ f S) * u + probeP00 μ S * u ^ 2

/-- Identity: for `u ≠ 0` and `e, f ∉ S`, `evalAtSubset (spec2DiagMA μ e f u) S = diagQStar μ e f S u`! -/
lemma evalAtSubset_spec2DiagMA {n : ℕ} (μ : (Fin n → Bool) → ℝ) {e f : Fin n} (hef : e ≠ f)
    {S : Finset (Fin n)} (heS : e ∉ S) (hfS : f ∉ S) {u : ℝ} (hu : u ≠ 0) :
    evalAtSubset (spec2DiagMA μ e f u) S = diagQStar μ e f S u := by
  dsimp only [evalAtSubset]
  rw [srEvalR_spec2DiagMA μ hef u (indVec S)]
  -- Decompose `srEvalR μ (update (update (indVec S) f u⁻¹) e u⁻¹)` by `(ω e, ω f)`:
  have hdecomp : srEvalR μ (Function.update (Function.update (indVec S) f u⁻¹) e u⁻¹) =
      probeP00 μ S + u⁻¹ * (probeP10 μ e S + probeP01 μ f S) + (u⁻¹) ^ 2 * probeP11 μ e f S := by
    have h00 : probeP00 μ S = ∑ ω : Fin n → Bool,
        if (∀ i, ω i = true → i ∈ S) ∧ ω e = false ∧ ω f = false then μ ω else 0 := by
      dsimp only [probeP00]; rw [evalAtSubset_eq_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : ∀ i, ω i = true → i ∈ S
      · have hwe : ω e = false := by cases h' : ω e; rfl; exact absurd (h e h') heS
        have hwf : ω f = false := by cases h' : ω f; rfl; exact absurd (h f h') hfS
        simp [h, hwe, hwf]
      · simp [h]
    have h10 : probeP10 μ e S = ∑ ω : Fin n → Bool,
        if (∀ i, ω i = true → i ∈ insert e S) ∧ ω e = true ∧ ω f = false then μ ω else 0 := by
      dsimp only [probeP10]; rw [evalAtSubset_eq_sum, evalAtSubset_eq_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      cases hwe : ω e <;> cases hwf : ω f
      · have hiff : (∀ i, ω i = true → i ∈ insert e S) ↔ (∀ i, ω i = true → i ∈ S) := by
          constructor
          · intro hall i hi; exact (Finset.mem_insert.mp (hall i hi)).resolve_left (by rintro rfl; simp [hwe] at hi)
          · intro hall i hi; exact Finset.mem_insert_of_mem (hall i hi)
        split_ifs <;> simp_all
      · have h1 : ¬(∀ i, ω i = true → i ∈ insert e S) := fun hall =>
          hfS ((Finset.mem_insert.mp (hall f hwf)).resolve_left hef.symm)
        have h2 : ¬(∀ i, ω i = true → i ∈ S) := fun hall => hfS (hall f hwf)
        split_ifs <;> simp_all
      · have h2 : ¬(∀ i, ω i = true → i ∈ S) := fun hall => heS (hall e hwe)
        split_ifs <;> simp_all
      · have h1 : ¬(∀ i, ω i = true → i ∈ insert e S) := fun hall =>
          hfS ((Finset.mem_insert.mp (hall f hwf)).resolve_left hef.symm)
        have h2 : ¬(∀ i, ω i = true → i ∈ S) := fun hall => hfS (hall f hwf)
        split_ifs <;> simp_all
    have h01 : probeP01 μ f S = ∑ ω : Fin n → Bool,
        if (∀ i, ω i = true → i ∈ insert f S) ∧ ω e = false ∧ ω f = true then μ ω else 0 := by
      dsimp only [probeP01]; rw [evalAtSubset_eq_sum, evalAtSubset_eq_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      cases hwe : ω e <;> cases hwf : ω f
      · have hiff : (∀ i, ω i = true → i ∈ insert f S) ↔ (∀ i, ω i = true → i ∈ S) := by
          constructor
          · intro hall i hi; exact (Finset.mem_insert.mp (hall i hi)).resolve_left (by rintro rfl; simp [hwf] at hi)
          · intro hall i hi; exact Finset.mem_insert_of_mem (hall i hi)
        split_ifs <;> simp_all
      · have h2 : ¬(∀ i, ω i = true → i ∈ S) := fun hall => hfS (hall f hwf)
        split_ifs <;> simp_all
      · have h1 : ¬(∀ i, ω i = true → i ∈ insert f S) := fun hall =>
          heS ((Finset.mem_insert.mp (hall e hwe)).resolve_left hef)
        have h2 : ¬(∀ i, ω i = true → i ∈ S) := fun hall => heS (hall e hwe)
        split_ifs <;> simp_all
      · have h1 : ¬(∀ i, ω i = true → i ∈ insert f S) := fun hall =>
          heS ((Finset.mem_insert.mp (hall e hwe)).resolve_left hef)
        have h2 : ¬(∀ i, ω i = true → i ∈ S) := fun hall => heS (hall e hwe)
        split_ifs <;> simp_all
    have h11 : probeP11 μ e f S = ∑ ω : Fin n → Bool,
        if (∀ i, ω i = true → i ∈ insert e (insert f S)) ∧ ω e = true ∧ ω f = true then μ ω else 0 := by
      dsimp only [probeP11]
      rw [evalAtSubset_eq_sum, evalAtSubset_eq_sum, evalAtSubset_eq_sum, evalAtSubset_eq_sum]
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      cases hwe : ω e <;> cases hwf : ω f
      · have h1 : (∀ i, ω i = true → i ∈ insert e (insert f S)) ↔ (∀ i, ω i = true → i ∈ S) := by
          constructor
          · intro hall i hi
            have h' := (Finset.mem_insert.mp (hall i hi)).resolve_left (by rintro rfl; simp [hwe] at hi)
            exact (Finset.mem_insert.mp h').resolve_left (by rintro rfl; simp [hwf] at hi)
          · intro hall i hi; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hall i hi))
        have h2 : (∀ i, ω i = true → i ∈ insert e S) ↔ (∀ i, ω i = true → i ∈ S) := by
          constructor
          · intro hall i hi; exact (Finset.mem_insert.mp (hall i hi)).resolve_left (by rintro rfl; simp [hwe] at hi)
          · intro hall i hi; exact Finset.mem_insert_of_mem (hall i hi)
        have h3 : (∀ i, ω i = true → i ∈ insert f S) ↔ (∀ i, ω i = true → i ∈ S) := by
          constructor
          · intro hall i hi; exact (Finset.mem_insert.mp (hall i hi)).resolve_left (by rintro rfl; simp [hwf] at hi)
          · intro hall i hi; exact Finset.mem_insert_of_mem (hall i hi)
        split_ifs <;> simp_all <;> ring
      · have h1 : (∀ i, ω i = true → i ∈ insert e (insert f S)) ↔ (∀ i, ω i = true → i ∈ insert f S) := by
          constructor
          · intro hall i hi; exact (Finset.mem_insert.mp (hall i hi)).resolve_left (by rintro rfl; simp [hwe] at hi)
          · intro hall i hi; exact Finset.mem_insert_of_mem (hall i hi)
        have h2 : ¬(∀ i, ω i = true → i ∈ insert e S) := fun hall =>
          hfS ((Finset.mem_insert.mp (hall f hwf)).resolve_left hef.symm)
        have h3 : ¬(∀ i, ω i = true → i ∈ S) := fun hall => hfS (hall f hwf)
        split_ifs <;> simp_all <;> ring
      · have h1 : (∀ i, ω i = true → i ∈ insert e (insert f S)) ↔ (∀ i, ω i = true → i ∈ insert e S) := by
          constructor
          · intro hall i hi
            by_cases hie : i = e
            · rw [hie]; exact Finset.mem_insert_self e S
            · exact Finset.mem_insert_of_mem (((Finset.mem_insert.mp (hall i hi)).resolve_left hie |>
                Finset.mem_insert.mp).resolve_left (by rintro rfl; simp [hwf] at hi))
          · intro hall i hi
            by_cases hie : i = e
            · rw [hie]; exact Finset.mem_insert_self e _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                ((Finset.mem_insert.mp (hall i hi)).resolve_left hie))
        have h2 : ¬(∀ i, ω i = true → i ∈ insert f S) := fun hall =>
          heS ((Finset.mem_insert.mp (hall e hwe)).resolve_left hef)
        have h3 : ¬(∀ i, ω i = true → i ∈ S) := fun hall => heS (hall e hwe)
        split_ifs <;> simp_all <;> ring
      · have h2 : ¬(∀ i, ω i = true → i ∈ insert e S) := fun hall =>
          hfS ((Finset.mem_insert.mp (hall f hwf)).resolve_left hef.symm)
        have h3 : ¬(∀ i, ω i = true → i ∈ insert f S) := fun hall =>
          heS ((Finset.mem_insert.mp (hall e hwe)).resolve_left hef)
        have h4 : ¬(∀ i, ω i = true → i ∈ S) := fun hall => heS (hall e hwe)
        split_ifs <;> simp_all
    rw [h00, h10, h01, h11]
    dsimp only [srEvalR]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hprod_rest : ∀ b : Bool,
        (∏ i : Fin n, if ω i = true then Function.update (Function.update (indVec S) f u⁻¹) e u⁻¹ i else 1) =
        (if ω e = true then u⁻¹ else 1) * (if ω f = true then u⁻¹ else 1) *
          ∏ i ∈ (Finset.univ.erase e).erase f, if ω i = true then indVec S i else 1 := fun _ => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e),
          ← Finset.mul_prod_erase (Finset.univ.erase e) _ (Finset.mem_erase.mpr ⟨hef.symm, Finset.mem_univ f⟩)]
      have h1 : Function.update (Function.update (indVec S) f u⁻¹) e u⁻¹ e = u⁻¹ := by simp
      have h2 : Function.update (Function.update (indVec S) f u⁻¹) e u⁻¹ f = u⁻¹ := by
        rw [Function.update_of_ne hef.symm, Function.update_self]
      rw [h1, h2, ← mul_assoc]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hif : i ≠ f := (Finset.mem_erase.mp hi).1
      have hie : i ≠ e := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [Function.update_of_ne hie, Function.update_of_ne hif]
    rw [hprod_rest true]
    have hrest_val : (∏ i ∈ (Finset.univ.erase e).erase f, if ω i = true then indVec S i else 1) =
        if (∀ i, i ≠ e → i ≠ f → ω i = true → i ∈ S) then 1 else 0 := by
      split_ifs with h
      · exact Finset.prod_eq_one fun i hi => by
          have hif : i ≠ f := (Finset.mem_erase.mp hi).1
          have hie : i ≠ e := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          cases hωi : ω i
          · simp
          · simp [indVec, h i hie hif hωi]
      · push Not at h
        obtain ⟨i₀, hi₀e, hi₀f, hωi₀, hi₀S⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi₀f, Finset.mem_erase.mpr ⟨hi₀e, Finset.mem_univ i₀⟩⟩)
          (by simp [indVec, hωi₀, hi₀S])
    rw [hrest_val]
    cases hwe : ω e <;> cases hwf : ω f
    · by_cases h : ∀ i, i ≠ e → i ≠ f → ω i = true → i ∈ S
      · have hS : ∀ i, ω i = true → i ∈ S := fun i hi =>
          h i (by rintro rfl; simp [hwe] at hi) (by rintro rfl; simp [hwf] at hi) hi
        simp only [eq_true h, eq_true hS, hwe, hwf, Bool.false_eq_true, and_true, and_false,
          true_and, false_and, ↓reduceIte, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
      · have hS : ¬(∀ i, ω i = true → i ∈ S) := fun hall => h (fun i _ _ hi => hall i hi)
        simp only [eq_false h, eq_false hS, hwe, hwf, Bool.false_eq_true, and_true, and_false,
          true_and, false_and, ↓reduceIte, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
    · by_cases h : ∀ i, i ≠ e → i ≠ f → ω i = true → i ∈ S
      · have hSf : ∀ i, ω i = true → i ∈ insert f S := fun i hi => by
          by_cases hif : i = f
          · rw [hif]; exact Finset.mem_insert_self f S
          · exact Finset.mem_insert_of_mem (h i (by rintro rfl; simp [hwe] at hi) hif hi)
        simp only [eq_true h, eq_true hSf, hwe, hwf, Bool.false_eq_true, Bool.true_eq_false,
          and_true, and_false, true_and, false_and, ↓reduceIte, mul_one, one_mul, mul_zero,
          zero_mul, add_zero, zero_add]; ring
      · have hSf : ¬(∀ i, ω i = true → i ∈ insert f S) := fun hall => h (fun i _ hif hi =>
          (Finset.mem_insert.mp (hall i hi)).resolve_left hif)
        simp only [eq_false h, eq_false hSf, hwe, hwf, Bool.false_eq_true, Bool.true_eq_false,
          and_true, and_false, true_and, false_and, ↓reduceIte, mul_one, one_mul, mul_zero,
          zero_mul, add_zero, zero_add]
    · by_cases h : ∀ i, i ≠ e → i ≠ f → ω i = true → i ∈ S
      · have hSe : ∀ i, ω i = true → i ∈ insert e S := fun i hi => by
          by_cases hie : i = e
          · rw [hie]; exact Finset.mem_insert_self e S
          · exact Finset.mem_insert_of_mem (h i hie (by rintro rfl; simp [hwf] at hi) hi)
        simp only [eq_true h, eq_true hSe, hwe, hwf, Bool.false_eq_true, Bool.true_eq_false,
          and_true, and_false, true_and, false_and, ↓reduceIte, mul_one, one_mul, mul_zero,
          zero_mul, add_zero, zero_add]; ring
      · have hSe : ¬(∀ i, ω i = true → i ∈ insert e S) := fun hall => h (fun i hie _ hi =>
          (Finset.mem_insert.mp (hall i hi)).resolve_left hie)
        simp only [eq_false h, eq_false hSe, hwe, hwf, Bool.false_eq_true, Bool.true_eq_false,
          and_true, and_false, true_and, false_and, ↓reduceIte, mul_one, one_mul, mul_zero,
          zero_mul, add_zero, zero_add]
    · by_cases h : ∀ i, i ≠ e → i ≠ f → ω i = true → i ∈ S
      · have hSef : ∀ i, ω i = true → i ∈ insert e (insert f S) := fun i hi => by
          by_cases hie : i = e
          · rw [hie]; exact Finset.mem_insert_self e _
          · by_cases hif : i = f
            · rw [hif]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self f S)
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h i hie hif hi))
        simp only [eq_true h, eq_true hSef, hwe, hwf, Bool.false_eq_true, Bool.true_eq_false,
          and_true, and_false, true_and, false_and, ↓reduceIte, mul_one, one_mul, mul_zero,
          zero_mul, add_zero, zero_add]; ring
      · have hSef : ¬(∀ i, ω i = true → i ∈ insert e (insert f S)) := fun hall => h (fun i hie hif hi =>
          (Finset.mem_insert.mp ((Finset.mem_insert.mp (hall i hi)).resolve_left hie)).resolve_left hif)
        simp only [eq_false h, eq_false hSef, hwe, hwf, Bool.false_eq_true, Bool.true_eq_false,
          and_true, and_false, true_and, false_and, ↓reduceIte, mul_one, one_mul, mul_zero,
          zero_mul, add_zero, zero_add]
  rw [hdecomp]
  dsimp only [diagQStar]
  field_simp [hu]
  ring

/-- Helper: specializing all variables outside a subset `U` to `indVec S` preserves `IsRealStableMA`
whenever the result is not identically zero. -/
lemma ma_spec_outside_stable {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hRS : IsRealStableMA μ)
    (T : Finset (Fin n)) (x : Fin n → ℝ)
    (hne : ∃ z₀ : Fin n → ℂ, srEvalC μ (fun i => if i ∈ T then (x i : ℂ) else z₀ i) ≠ 0) :
    ∀ z : Fin n → ℂ, (∀ i ∉ T, 0 < (z i).im) →
      srEvalC μ (fun i => if i ∈ T then (x i : ℂ) else z i) ≠ 0 := by
  classical
  induction T using Finset.induction generalizing μ with
  | empty =>
    intro z hz
    simpa using hRS z (fun i => hz i (Finset.notMem_empty i))
  | @insert a T' ha ih =>
    intro z hz
    have hne1 : ∃ z₀ : Fin n → ℂ, srEvalC (spec1MA μ a (x a)) z₀ ≠ 0 := by
      obtain ⟨z₀, hz₀⟩ := hne
      refine ⟨fun i => if i ∈ T' then (x i : ℂ) else z₀ i, ?_⟩
      rw [srEvalC_spec1MA]
      have heq : Function.update (fun i => if i ∈ T' then (x i : ℂ) else z₀ i) a (x a : ℂ) =
          fun i => if i ∈ insert a T' then (x i : ℂ) else z₀ i := by
        ext i; by_cases hi : i = a
        · subst hi; simp
        · simp [hi]
      rwa [heq]
    have hRS1 : IsRealStableMA (spec1MA μ a (x a)) := ma_spec1_stable hRS a (x a) hne1
    have hne' : ∃ z₀ : Fin n → ℂ, srEvalC (spec1MA μ a (x a)) (fun i => if i ∈ T' then (x i : ℂ) else z₀ i) ≠ 0 := by
      obtain ⟨z₀, hz₀⟩ := hne
      refine ⟨z₀, ?_⟩
      rw [srEvalC_spec1MA]
      have heq : Function.update (fun i => if i ∈ T' then (x i : ℂ) else z₀ i) a (x a : ℂ) =
          fun i => if i ∈ insert a T' then (x i : ℂ) else z₀ i := by
        ext i; by_cases hi : i = a
        · subst hi; simp
        · simp [hi]
      rwa [heq]
    have hres := ih hRS1 hne' (Function.update z a Complex.I) (fun i hi => by
      by_cases hia : i = a
      · subst hia; simp
      · rw [Function.update_of_ne hia]; exact hz i (by simp [hia, hi]))
    rw [srEvalC_spec1MA] at hres
    have heq : Function.update (fun i => if i ∈ T' then (x i : ℂ) else Function.update z a Complex.I i) a (x a : ℂ) =
        fun i => if i ∈ insert a T' then (x i : ℂ) else z i := by
      ext i; by_cases hia : i = a
      · subst hia; simp
      · simp [hia]
    rwa [heq] at hres

/-- Complex evaluation of the 2-variable specialization on `{e, f}` at `(z_e, z_f) = (w, w)`
and outside `{e, f}` at `indVec S`. -/
lemma srEvalC_diag_eq {n : ℕ} (μ : (Fin n → Bool) → ℝ) {e f : Fin n} (hef : e ≠ f)
    {S : Finset (Fin n)} (heS : e ∉ S) (hfS : f ∉ S) (w : ℂ) :
    srEvalC μ (fun i => if i ∈ (Finset.univ.erase e).erase f then (indVec S i : ℂ) else w) =
      (probeP00 μ S : ℂ) + (probeP10 μ e S + probeP01 μ f S : ℂ) * w + (probeP11 μ e f S : ℂ) * w ^ 2 := by
  -- Both sides are polynomials of degree ≤ 2 in `w` that agree on all nonzero real `w = u⁻¹`!
  let lhsP : Polynomial ℂ :=
    ∑ ω : Fin n → Bool, Polynomial.C (μ ω : ℂ) *
      ∏ i : Fin n, if ω i = true then
        if i ∈ (Finset.univ.erase e).erase f then Polynomial.C (indVec S i : ℂ) else Polynomial.X
      else 1
  let rhsP : Polynomial ℂ :=
    Polynomial.C (probeP00 μ S : ℂ) +
    Polynomial.C (probeP10 μ e S + probeP01 μ f S : ℂ) * Polynomial.X +
    Polynomial.C (probeP11 μ e f S : ℂ) * Polynomial.X ^ 2
  have hlhs : ∀ z : ℂ, lhsP.eval z =
      srEvalC μ (fun i => if i ∈ (Finset.univ.erase e).erase f then (indVec S i : ℂ) else z) := fun z => by
    dsimp only [lhsP, srEvalC]
    change (Polynomial.evalRingHom z) (∑ ω : Fin n → Bool, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    congr 1; refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hrhs : ∀ z : ℂ, rhsP.eval z =
      (probeP00 μ S : ℂ) + (probeP10 μ e S + probeP01 μ f S : ℂ) * z + (probeP11 μ e f S : ℂ) * z ^ 2 := fun z => by
    dsimp only [rhsP]; simp
  rw [← hlhs w, ← hrhs w]
  suffices hp : lhsP = rhsP by rw [hp]
  apply Polynomial.funext
  -- Show `lhsP.eval z = rhsP.eval z` on infinitely many points (all `n + 1 : ℂ`), hence `lhsP = rhsP`!
  have heq_inf : ∀ k : ℕ, lhsP.eval (((k + 1 : ℝ)⁻¹ : ℝ) : ℂ) = rhsP.eval (((k + 1 : ℝ)⁻¹ : ℝ) : ℂ) := by
    intro k
    set u : ℝ := (k : ℝ) + 1
    have hu : u ≠ 0 := by positivity
    rw [hlhs, hrhs]
    have hspec := evalAtSubset_spec2DiagMA μ hef heS hfS hu
    dsimp only [evalAtSubset, diagQStar] at hspec
    rw [srEvalR_spec2DiagMA μ hef u (indVec S)] at hspec
    have hvec : (fun i => if i ∈ (Finset.univ.erase e).erase f then (indVec S i : ℂ) else ((u⁻¹ : ℝ) : ℂ)) =
        fun i => (Function.update (Function.update (indVec S) f u⁻¹) e u⁻¹ i : ℂ) := by
      ext i
      by_cases hie : i = e
      · subst hie; simp
      · by_cases hif : i = f
        · subst hif; simp [hef.symm]
        · simp [hie, hif]
    rw [hvec, srEvalC_ofReal]
    have hreal : srEvalR μ (Function.update (Function.update (indVec S) f u⁻¹) e u⁻¹) =
        probeP00 μ S + (probeP10 μ e S + probeP01 μ f S) * u⁻¹ + probeP11 μ e f S * (u⁻¹) ^ 2 := by
      have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
      apply mul_left_cancel₀ hu2
      rw [hspec]; field_simp [hu]; ring
    rw [hreal]; push_cast; ring
  have hsub0 : lhsP - rhsP = 0 := by
    by_contra hne
    have hfin : (lhsP - rhsP).roots.toFinset.card ≥ 0 := Nat.zero_le _
    set N := (lhsP - rhsP).roots.toFinset.card + 1
    have hinj : Function.Injective (fun k : Fin N => (((k.val + 1 : ℝ)⁻¹ : ℝ) : ℂ)) := by
      intro a b hab
      have hr : ((a.val + 1 : ℝ)⁻¹) = ((b.val + 1 : ℝ)⁻¹) := Complex.ofReal_injective hab
      have h1 : (a.val : ℝ) + 1 = (b.val : ℝ) + 1 := inv_injective hr
      exact Fin.ext (by exact_mod_cast (by linarith : (a.val : ℝ) = (b.val : ℝ)))
    have hsub_roots : Finset.image (fun k : Fin N => (((k.val + 1 : ℝ)⁻¹ : ℝ) : ℂ)) Finset.univ ⊆
        (lhsP - rhsP).roots.toFinset := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_sub,
          heq_inf k.val, sub_self]
    have hcard := Finset.card_le_card hsub_roots
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hcard
    omega
  intro z; have := congr_arg (Polynomial.eval z) hsub0; exact sub_eq_zero.mp (by simpa using this)

/-- **Base Case `k = 0`, Part 1 (Diagonal Discriminant)**:
For ANY sign-indefinite `IsRealStableMA μ` with `probeP00 μ S > 0`,
`4 * probeP00 μ S * probeP11 μ e f S ≤ (probeP10 μ e S + probeP01 μ f S)²`. -/
lemma base_k0_disc {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hRS : IsRealStableMA μ)
    {e f : Fin n} (hef : e ≠ f) {S : Finset (Fin n)} (heS : e ∉ S) (hfS : f ∉ S)
    (hp00 : 0 < probeP00 μ S) :
    4 * probeP00 μ S * probeP11 μ e f S ≤ (probeP10 μ e S + probeP01 μ f S) ^ 2 := by
  by_contra hlt; push Not at hlt
  set a := probeP00 μ S
  set b := probeP10 μ e S + probeP01 μ f S
  set c := probeP11 μ e f S
  -- Since `4 a c > b²` and `a > 0`, we have `c > 0`, and `w₀ = (-b + I * √(4 a c - b²)) / (2 c) ∈ ℍ` is a root!
  have hc_pos : 0 < c := by nlinarith [sq_nonneg b]
  set s := Real.sqrt (4 * a * c - b ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 4 * a * c - b ^ 2 := Real.sq_sqrt (by linarith)
  let w₀ : ℂ := ((-b / (2 * c) : ℝ) : ℂ) + ((s / (2 * c) : ℝ) : ℂ) * Complex.I
  have hw₀_im : 0 < w₀.im := by
    dsimp only [w₀]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    exact div_pos hs_pos (by linarith)
  have hroot : (a : ℂ) + (b : ℂ) * w₀ + (c : ℂ) * w₀ ^ 2 = 0 := by
    have hw₀_re : w₀.re = -b / (2 * c) := by
      dsimp only [w₀]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    have hw₀_im' : w₀.im = s / (2 * c) := by
      dsimp only [w₀]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, mul_zero, add_zero, zero_add, mul_one]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, sq,
        mul_zero, sub_zero, Complex.zero_re, hw₀_re, hw₀_im']
      field_simp [ne_of_gt hc_pos]; linear_combination -hs_sq
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, sq,
        mul_zero, add_zero, zero_add, Complex.zero_im, hw₀_re, hw₀_im']
      field_simp [ne_of_gt hc_pos]; ring
  -- Specialize outside `{e, f}` to `indVec S` (not identically zero since at `0` it equals `a > 0`!):
  have hne : ∃ z₀ : Fin n → ℂ,
      srEvalC μ (fun i => if i ∈ (Finset.univ.erase e).erase f then (indVec S i : ℂ) else z₀ i) ≠ 0 := by
    refine ⟨fun _ => 0, ?_⟩
    rw [srEvalC_diag_eq μ hef heS hfS 0]
    simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hp00)
  have hcontra := ma_spec_outside_stable hRS ((Finset.univ.erase e).erase f) (indVec S) hne
    (fun _ => w₀) (fun _ _ => hw₀_im)
  rw [srEvalC_diag_eq μ hef heS hfS w₀] at hcontra
  dsimp only [a, b, c] at hroot
  push_cast at hroot
  exact hcontra hroot

/-- **Base Case `k = 0`, Part 1b (Exact `RR₂` via Origin-Fixing Möbius Shear)**:
For ANY sign-indefinite `IsRealStableMA μ` with `probeP00 μ S > 0`,
`probeP00 μ S * probeP11 μ e f S ≤ probeP10 μ e S * probeP01 μ f S`! -/
lemma base_k0_rr2 {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hRS : IsRealStableMA μ)
    {e f : Fin n} (hef : e ≠ f) {S : Finset (Fin n)} (heS : e ∉ S) (hfS : f ∉ S)
    (hp00 : 0 < probeP00 μ S) :
    probeP00 μ S * probeP11 μ e f S ≤ probeP10 μ e S * probeP01 μ f S := by
  set α := (probeP01 μ f S - probeP10 μ e S) / probeP00 μ S
  have hRS' : IsRealStableMA (shearMA μ e α) := ma_shear_stable hRS e α
  have h00 : probeP00 (shearMA μ e α) S = probeP00 μ S :=
    evalAtSubset_shearMA_of_not_mem μ α heS
  have h10 : probeP10 (shearMA μ e α) e S = probeP10 μ e S + α * probeP00 μ S := by
    dsimp only [probeP10, probeP00]
    rw [evalAtSubset_shearMA_insert μ α heS, evalAtSubset_shearMA_of_not_mem μ α heS]; ring
  have h01 : probeP01 (shearMA μ e α) f S = probeP01 μ f S := by
    dsimp only [probeP01]
    have he_fS : e ∉ insert f S := by simp [hef, heS]
    rw [evalAtSubset_shearMA_of_not_mem μ α he_fS, evalAtSubset_shearMA_of_not_mem μ α heS]
  have h11 : probeP11 (shearMA μ e α) e f S = probeP11 μ e f S + α * probeP01 μ f S := by
    dsimp only [probeP11, probeP01]
    have he_fS : e ∉ insert f S := by simp [hef, heS]
    rw [evalAtSubset_shearMA_insert μ α he_fS, evalAtSubset_shearMA_insert μ α heS,
        evalAtSubset_shearMA_of_not_mem μ α he_fS, evalAtSubset_shearMA_of_not_mem μ α heS]
    ring
  have hdisc := base_k0_disc hRS' hef heS hfS (h00.symm ▸ hp00)
  rw [h00, h10, h01, h11] at hdisc
  have hα : α * probeP00 μ S = probeP01 μ f S - probeP10 μ e S :=
    div_mul_cancel₀ _ (ne_of_gt hp00)
  have hlin : probeP10 μ e S + α * probeP00 μ S = probeP01 μ f S := by linarith
  have hinv : probeP00 μ S * (probeP11 μ e f S + α * probeP01 μ f S) -
      (probeP10 μ e S + α * probeP00 μ S) * probeP01 μ f S =
      probeP00 μ S * probeP11 μ e f S - probeP10 μ e S * probeP01 μ f S := by ring
  nlinarith only [hdisc, hlin, hinv]

/-- Larger root `u₂(S)` of the inverted diagonal quadratic `diagQStar μ e f S u = p₁₁ + (p₁₀ + p₀₁) u + p₀₀ u²`. -/
noncomputable def u2Root0 {n : ℕ} (μ : (Fin n → Bool) → ℝ) (e f : Fin n) (S : Finset (Fin n)) : ℝ :=
  let a := probeP00 μ S
  let b := probeP10 μ e S + probeP01 μ f S
  let c := probeP11 μ e f S
  (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)

/-- Pure complex-analytic helper for `base_k0_u2_mono`: if `a₀ > 0`, `4 a₀ c₀ ≤ b₀²`, and
`c₁ + b₁ u* + a₁ u*² > 0` at `u* = (-b₀ + √(b₀² - 4 a₀ c₀)) / (2 a₀)`, then there exist
`w, zv ∈ ℍ` solving `(c₀ - b₀ w + a₀ w²) + zv * (c₁ - b₁ w + a₁ w²) = 0`. -/
private lemma quad_complex_perturb_exists {a₀ b₀ c₀ a₁ b₁ c₁ : ℝ}
    (ha₀ : 0 < a₀) (hdisc0 : 0 ≤ b₀ ^ 2 - 4 * a₀ * c₀)
    (hq1_pos : 0 < c₁ + b₁ * ((-b₀ + Real.sqrt (b₀ ^ 2 - 4 * a₀ * c₀)) / (2 * a₀)) +
      a₁ * ((-b₀ + Real.sqrt (b₀ ^ 2 - 4 * a₀ * c₀)) / (2 * a₀)) ^ 2) :
    ∃ w zv : ℂ, 0 < w.im ∧ 0 < zv.im ∧
      ((c₀ : ℂ) - (b₀ : ℂ) * w + (a₀ : ℂ) * w ^ 2) +
        zv * ((c₁ : ℂ) - (b₁ : ℂ) * w + (a₁ : ℂ) * w ^ 2) = 0 := by
  let s0 := Real.sqrt (b₀ ^ 2 - 4 * a₀ * c₀)
  let ustar := (-b₀ + s0) / (2 * a₀)
  let q₀ (w : ℂ) : ℂ := (c₀ : ℂ) - (b₀ : ℂ) * w + (a₀ : ℂ) * w ^ 2
  let q₁ (w : ℂ) : ℂ := (c₁ : ℂ) - (b₁ : ℂ) * w + (a₁ : ℂ) * w ^ 2
  let r₁ := c₁ + b₁ * ustar + a₁ * ustar ^ 2
  have hs0_nn : 0 ≤ s0 := Real.sqrt_nonneg _
  have hs0_sq : s0 ^ 2 = b₀ ^ 2 - 4 * a₀ * c₀ := Real.sq_sqrt hdisc0
  have hreal0 : c₀ + b₀ * ustar + a₀ * ustar ^ 2 = 0 := by
    dsimp only [ustar]; field_simp [ne_of_gt ha₀]; linear_combination hs0_sq
  have hq0_root : q₀ ((-ustar : ℝ) : ℂ) = 0 := by
    dsimp only [q₀]
    have h1 : (c₀ : ℂ) - (b₀ : ℂ) * ((-ustar : ℝ) : ℂ) + (a₀ : ℂ) * ((-ustar : ℝ) : ℂ) ^ 2 =
        ((c₀ + b₀ * ustar + a₀ * ustar ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, hreal0, Complex.ofReal_zero]
  have hq1_val : q₁ ((-ustar : ℝ) : ℂ) = (r₁ : ℂ) := by
    dsimp only [q₁, r₁]; push_cast; ring
  have hr1_pos : 0 < r₁ := hq1_pos
  have hs0_eq : (-b₀ - 2 * a₀ * ustar : ℝ) = -s0 := by
    dsimp only [ustar]; field_simp [ne_of_gt ha₀]; ring
  have hq0_shift : ∀ ζ : ℂ, q₀ (((-ustar : ℝ) : ℂ) + ζ) = -(s0 : ℂ) * ζ + (a₀ : ℂ) * ζ ^ 2 := by
    intro ζ
    have hq0' : q₀ (((-ustar : ℝ) : ℂ) + ζ) - q₀ ((-ustar : ℝ) : ℂ) =
        ((-b₀ - 2 * a₀ * ustar : ℝ) : ℂ) * ζ + (a₀ : ℂ) * ζ ^ 2 := by
      dsimp only [q₀]; push_cast; ring
    rw [hq0_root, sub_zero, hs0_eq] at hq0'
    simpa using hq0'
  by_cases hs0 : s0 = 0
  · let ζ (ε : ℝ) : ℂ := (ε : ℂ) * (-1 + Complex.I)
    let q1f (ε : ℝ) : ℂ := q₁ (((-ustar : ℝ) : ℂ) + ζ ε)
    have hq1c : Continuous q1f := by
      have hζ : Continuous ζ := Complex.continuous_ofReal.mul continuous_const
      have harg : Continuous (fun ε : ℝ => ((-ustar : ℝ) : ℂ) + ζ ε) := continuous_const.add hζ
      exact (continuous_const.sub (continuous_const.mul harg)).add (continuous_const.mul (harg.pow 2))
    have hq1f0 : q1f 0 = (r₁ : ℂ) := by
      dsimp only [q1f, ζ]; simp only [Complex.ofReal_zero, zero_mul, add_zero, hq1_val]
    have hq1f0_ne : q1f 0 ≠ 0 := by rw [hq1f0]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt hr1_pos)
    have hg_cont : ContinuousAt (fun ε : ℝ => ((2 * a₀ : ℝ) : ℂ) * Complex.I / q1f ε) 0 :=
      ContinuousAt.div (f := fun _ : ℝ => ((2 * a₀ : ℝ) : ℂ) * Complex.I) (g := q1f)
        continuousAt_const hq1c.continuousAt hq1f0_ne
    have hg0_im : 0 < (((2 * a₀ : ℝ) : ℂ) * Complex.I / q1f 0).im := by
      rw [hq1f0]
      have : ((2 * a₀ : ℝ) : ℂ) * Complex.I / (r₁ : ℂ) = ((2 * a₀ / r₁ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this]; simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      exact div_pos (by linarith) hr1_pos
    have hev_im : ∀ᶠ ε : ℝ in nhds 0, 0 < (((2 * a₀ : ℝ) : ℂ) * Complex.I / q1f ε).im :=
      (Complex.continuous_im.continuousAt.comp hg_cont).eventually (lt_mem_nhds hg0_im)
    have hev_q1 : ∀ᶠ ε : ℝ in nhds 0, q1f ε ≠ 0 :=
      hq1c.continuousAt.eventually (isOpen_ne.mem_nhds hq1f0_ne)
    have hev_all : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        0 < ε ∧ q1f ε ≠ 0 ∧ 0 < (((2 * a₀ : ℝ) : ℂ) * Complex.I / q1f ε).im := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev_q1, nhdsWithin_le_nhds hev_im] with ε h1 h2 h3
      exact ⟨h1, h2, h3⟩
    have hnebot : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioi]; exact show (0 : ℝ) ≤ 0 from le_rfl
    obtain ⟨ε, hε_pos, hq1_ne, him_pos⟩ := hev_all.exists
    refine ⟨((-ustar : ℝ) : ℂ) + ζ ε, -q₀ (((-ustar : ℝ) : ℂ) + ζ ε) / q1f ε, ?_, ?_, ?_⟩
    · dsimp only [ζ]; simp [hε_pos]
    · have hzv_eq : -q₀ (((-ustar : ℝ) : ℂ) + ζ ε) / q1f ε =
          ((ε ^ 2 : ℝ) : ℂ) * (((2 * a₀ : ℝ) : ℂ) * Complex.I / q1f ε) := by
        rw [hq0_shift, hs0, Complex.ofReal_zero, neg_zero, zero_mul, zero_add]
        dsimp only [ζ]
        have hsq : (-1 + Complex.I) ^ 2 = -2 * Complex.I := by
          rw [sq]; apply Complex.ext <;> simp <;> ring
        rw [mul_pow, hsq]; push_cast; ring
      rw [hzv_eq, Complex.im_ofReal_mul]; exact mul_pos (sq_pos_of_pos hε_pos) him_pos
    · dsimp only [q1f] at hq1_ne ⊢; field_simp [hq1_ne]; ring
  · have hs0_pos : 0 < s0 := lt_of_le_of_ne hs0_nn (Ne.symm hs0)
    let ζ (ε : ℝ) : ℂ := (ε : ℂ) * Complex.I
    let q1f (ε : ℝ) : ℂ := q₁ (((-ustar : ℝ) : ℂ) + ζ ε)
    have hq1c : Continuous q1f := by
      have hζ : Continuous ζ := Complex.continuous_ofReal.mul continuous_const
      have harg : Continuous (fun ε : ℝ => ((-ustar : ℝ) : ℂ) + ζ ε) := continuous_const.add hζ
      exact (continuous_const.sub (continuous_const.mul harg)).add (continuous_const.mul (harg.pow 2))
    have hq1f0 : q1f 0 = (r₁ : ℂ) := by
      dsimp only [q1f, ζ]; simp only [Complex.ofReal_zero, zero_mul, add_zero, hq1_val]
    have hq1f0_ne : q1f 0 ≠ 0 := by rw [hq1f0]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt hr1_pos)
    have hnum : Continuous (fun ε : ℝ => (s0 : ℂ) * Complex.I + (a₀ : ℂ) * (ε : ℂ)) :=
      continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
    have hg_cont : ContinuousAt (fun ε : ℝ => ((s0 : ℂ) * Complex.I + (a₀ : ℂ) * (ε : ℂ)) / q1f ε) 0 :=
      ContinuousAt.div (f := fun ε : ℝ => (s0 : ℂ) * Complex.I + (a₀ : ℂ) * (ε : ℂ)) (g := q1f)
        hnum.continuousAt hq1c.continuousAt hq1f0_ne
    have hg0_im : 0 < (((s0 : ℂ) * Complex.I + (a₀ : ℂ) * ((0 : ℝ) : ℂ)) / q1f 0).im := by
      rw [hq1f0]; simp only [Complex.ofReal_zero, mul_zero, add_zero]
      have : (s0 : ℂ) * Complex.I / (r₁ : ℂ) = ((s0 / r₁ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this]; simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      exact div_pos hs0_pos hr1_pos
    have hev_im : ∀ᶠ ε : ℝ in nhds 0,
        0 < (((s0 : ℂ) * Complex.I + (a₀ : ℂ) * (ε : ℂ)) / q1f ε).im :=
      (Complex.continuous_im.continuousAt.comp hg_cont).eventually (lt_mem_nhds hg0_im)
    have hev_q1 : ∀ᶠ ε : ℝ in nhds 0, q1f ε ≠ 0 :=
      hq1c.continuousAt.eventually (isOpen_ne.mem_nhds hq1f0_ne)
    have hev_all : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        0 < ε ∧ q1f ε ≠ 0 ∧ 0 < (((s0 : ℂ) * Complex.I + (a₀ : ℂ) * (ε : ℂ)) / q1f ε).im := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev_q1, nhdsWithin_le_nhds hev_im] with ε h1 h2 h3
      exact ⟨h1, h2, h3⟩
    have hnebot : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioi]; exact show (0 : ℝ) ≤ 0 from le_rfl
    obtain ⟨ε, hε_pos, hq1_ne, him_pos⟩ := hev_all.exists
    refine ⟨((-ustar : ℝ) : ℂ) + ζ ε, -q₀ (((-ustar : ℝ) : ℂ) + ζ ε) / q1f ε, ?_, ?_, ?_⟩
    · dsimp only [ζ]; simp [hε_pos]
    · have hzv_eq : -q₀ (((-ustar : ℝ) : ℂ) + ζ ε) / q1f ε =
          (ε : ℂ) * (((s0 : ℂ) * Complex.I + (a₀ : ℂ) * (ε : ℂ)) / q1f ε) := by
        rw [hq0_shift]; dsimp only [ζ]; rw [mul_pow, Complex.I_sq]; ring
      rw [hzv_eq, Complex.im_ofReal_mul]; exact mul_pos hε_pos him_pos
    · dsimp only [q1f] at hq1_ne ⊢; field_simp [hq1_ne]; ring

/-- **Base Case `k = 0`, Part 2 (Root Monotonicity for Sign-Indefinite Real-Stable Polynomials)**:
For ANY sign-indefinite `IsRealStableMA μ`, `e ≠ f`, `v ∉ {e, f}`, `S` disjoint from `{e, f, v}`,
if `0 < probeP00 μ S` and `0 < probeP00 μ (insert v S)`, then
`u2Root0 μ e f S ≤ u2Root0 μ e f (insert v S)`! -/
theorem base_k0_u2_mono {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hRS : IsRealStableMA μ)
    {e f v : Fin n} (hef : e ≠ f) (hev : e ≠ v) (hfv : f ≠ v)
    {S : Finset (Fin n)} (heS : e ∉ S) (hfS : f ∉ S) (hvS : v ∉ S)
    (h0 : 0 < probeP00 μ S) (h1 : 0 < probeP00 μ (insert v S)) :
    u2Root0 μ e f S ≤ u2Root0 μ e f (insert v S) := by
  have hevS : e ∉ insert v S := by simp [hev, heS]
  have hfvS : f ∉ insert v S := by simp [hfv, hfS]
  set a₀ := probeP00 μ S
  set b₀ := probeP10 μ e S + probeP01 μ f S
  set c₀ := probeP11 μ e f S
  set a₁ := probeP00 μ (insert v S) - a₀
  set b₁ := (probeP10 μ e (insert v S) + probeP01 μ f (insert v S)) - b₀
  set c₁ := probeP11 μ e f (insert v S) - c₀
  have hdisc0 : 0 ≤ b₀ ^ 2 - 4 * a₀ * c₀ := by
    have := base_k0_disc hRS hef heS hfS h0; linarith
  have hdisc1 : 0 ≤ (b₀ + b₁) ^ 2 - 4 * (a₀ + a₁) * (c₀ + c₁) := by
    have := base_k0_disc hRS hef hevS hfvS h1
    dsimp only [a₁, b₁, c₁] at this ⊢; linarith
  set ustar := u2Root0 μ e f S
  -- Suffices to show `diagQStar μ e f (insert v S) ustar ≤ 0`!
  suffices hval_le : diagQStar μ e f (insert v S) ustar ≤ 0 by
    set s1 := Real.sqrt ((b₀ + b₁) ^ 2 - 4 * (a₀ + a₁) * (c₀ + c₁))
    have hs1_sq : s1 ^ 2 = (b₀ + b₁) ^ 2 - 4 * (a₀ + a₁) * (c₀ + c₁) := Real.sq_sqrt hdisc1
    have hs1_nn : 0 ≤ s1 := Real.sqrt_nonneg _
    have hval' : (c₀ + c₁) + (b₀ + b₁) * ustar + (a₀ + a₁) * ustar ^ 2 ≤ 0 := by
      dsimp only [diagQStar, a₁, b₁, c₁] at hval_le ⊢; linarith
    have hid : (2 * (a₀ + a₁) * ustar + (b₀ + b₁)) ^ 2 - s1 ^ 2 =
        4 * (a₀ + a₁) * ((c₀ + c₁) + (b₀ + b₁) * ustar + (a₀ + a₁) * ustar ^ 2) := by
      rw [hs1_sq]; ring
    have ha1_pos : 0 < a₀ + a₁ := by dsimp only [a₁]; linarith
    have hsq_le : (2 * (a₀ + a₁) * ustar + (b₀ + b₁)) ^ 2 ≤ s1 ^ 2 := by nlinarith only [hid, ha1_pos, hval']
    have hbd : 2 * (a₀ + a₁) * ustar + (b₀ + b₁) ≤ s1 := by nlinarith only [hsq_le, hs1_nn]
    change ustar ≤ (-(probeP10 μ e (insert v S) + probeP01 μ f (insert v S)) +
      Real.sqrt ((probeP10 μ e (insert v S) + probeP01 μ f (insert v S)) ^ 2 -
        4 * probeP00 μ (insert v S) * probeP11 μ e f (insert v S))) / (2 * probeP00 μ (insert v S))
    have heq_s1 : Real.sqrt ((probeP10 μ e (insert v S) + probeP01 μ f (insert v S)) ^ 2 -
        4 * probeP00 μ (insert v S) * probeP11 μ e f (insert v S)) = s1 := by
      congr 1; dsimp only [a₁, b₁, c₁]; ring
    rw [heq_s1, le_div_iff₀ (by linarith : 0 < 2 * probeP00 μ (insert v S))]
    have haeq : probeP00 μ (insert v S) = a₀ + a₁ := by dsimp only [a₁]; ring
    have hbeq : probeP10 μ e (insert v S) + probeP01 μ f (insert v S) = b₀ + b₁ := by dsimp only [b₁]; ring
    rw [haeq, hbeq]; linarith
  -- Prove `diagQStar μ e f (insert v S) ustar ≤ 0` by contradiction using complex perturbation in `ℍ × ℍ`!
  by_contra hgt; push Not at hgt
  -- Specialize outside `{e, f, v}` to `indVec S`, and evaluate at `(z_e, z_f, z_v) = (-1/w, -1/w, z_v)`!
  set T := ((Finset.univ.erase e).erase f).erase v
  have hne : ∃ z₀ : Fin n → ℂ, srEvalC μ (fun i => if i ∈ T then (indVec S i : ℂ) else z₀ i) ≠ 0 := by
    refine ⟨fun _ => 0, ?_⟩
    have heq : (fun i => if i ∈ T then (indVec S i : ℂ) else (0 : ℂ)) = fun i => (indVec S i : ℂ) := by
      ext i
      by_cases hi : i ∈ T
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        have : i = v ∨ i = f ∨ i = e := by
          dsimp only [T] at hi
          by_contra hnot; push Not at hnot
          exact hi (Finset.mem_erase.mpr ⟨hnot.1, Finset.mem_erase.mpr ⟨hnot.2.1,
            Finset.mem_erase.mpr ⟨hnot.2.2, Finset.mem_univ i⟩⟩⟩)
        rcases this with rfl | rfl | rfl <;> simp [indVec, hvS, hfS, heS]
    rw [heq, srEvalC_ofReal]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt h0)
  have hstable3 := ma_spec_outside_stable hRS T (indVec S) hne
  -- For any `w ∈ ℍ` and `zv ∈ ℍ`, `(-1/w) ∈ ℍ`, so `srEvalC μ` at `(-1/w, -1/w, zv)` is nonzero!
  -- Express `w² * srEvalC μ (z_e = -1/w, z_f = -1/w, z_v = zv, T = indVec S) = q₀(w) + zv * q₁(w)`!
  let q₀ (w : ℂ) : ℂ := (c₀ : ℂ) - (b₀ : ℂ) * w + (a₀ : ℂ) * w ^ 2
  let q₁ (w : ℂ) : ℂ := (c₁ : ℂ) - (b₁ : ℂ) * w + (a₁ : ℂ) * w ^ 2
  have hno_zero : ∀ w zv : ℂ, 0 < w.im → 0 < zv.im → q₀ w + zv * q₁ w ≠ 0 := by
    intro w zv hw hzv
    have hw_ne : w ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at hw; exact lt_irrefl 0 hw
    have hinv_im : 0 < (-w⁻¹).im := by
      rw [Complex.neg_im, Complex.inv_im]
      have hns : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw_ne
      exact neg_pos.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hw) hns)
    let z : Fin n → ℂ := fun i => if i = v then zv else -w⁻¹
    have hspec := hstable3 z (fun i _ => by dsimp only [z]; split_ifs <;> assumption)
    -- Show `w² * srEvalC μ (if i ∈ T then indVec S i else z i) = q₀ w + zv * q₁ w`:
    have heval_eq : w ^ 2 * srEvalC μ (fun i => if i ∈ T then (indVec S i : ℂ) else z i) =
        q₀ w + zv * q₁ w := by
      -- Linear in `zv`: agrees at `zv = 0` (where it's `srEvalC_diag_eq` on `S`) and at `zv = 1` (on `insert v S`)!
      have hlin : ∀ y : ℂ,
          srEvalC μ (fun i => if i ∈ T then (indVec S i : ℂ) else if i = v then y else -w⁻¹) =
          (1 - y) * srEvalC μ (fun i => if i ∈ (Finset.univ.erase e).erase f then (indVec S i : ℂ) else -w⁻¹) +
          y * srEvalC μ (fun i => if i ∈ (Finset.univ.erase e).erase f then (indVec (insert v S) i : ℂ) else -w⁻¹) := by
        intro y
        let base : Fin n → ℂ := fun i => if i ∈ (Finset.univ.erase e).erase f then (indVec S i : ℂ) else -w⁻¹
        have hupd : (fun i => if i ∈ T then (indVec S i : ℂ) else if i = v then y else -w⁻¹) =
            Function.update base v y := by
          ext i
          by_cases hiv : i = v
          · subst hiv; simp [T]
          · rw [Function.update_of_ne hiv]
            have hmem : i ∈ T ↔ i ∈ (Finset.univ.erase e).erase f := by dsimp only [T]; simp [hiv]
            simp [base, hmem, hiv]
        have hupd0 : (fun i => if i ∈ (Finset.univ.erase e).erase f then (indVec S i : ℂ) else -w⁻¹) =
            Function.update base v 0 := by
          ext i; by_cases hiv : i = v
          · subst hiv; simp [hev.symm, hfv.symm, indVec, hvS]
          · rw [Function.update_of_ne hiv]
        have hupd1 : (fun i => if i ∈ (Finset.univ.erase e).erase f then (indVec (insert v S) i : ℂ) else -w⁻¹) =
            Function.update base v 1 := by
          ext i; by_cases hiv : i = v
          · subst hiv; simp [hev.symm, hfv.symm, indVec]
          · rw [Function.update_of_ne hiv]
            by_cases hmem : i ∈ (Finset.univ.erase e).erase f <;>
              simp only [base, hmem, ↓reduceIte, indVec, Finset.mem_insert, hiv, false_or]
        rw [hupd, hupd1, hupd0, srEvalC_decomp1, srEvalC_decomp1, srEvalC_decomp1]
        ring
      have hlin' := hlin zv
      rw [srEvalC_diag_eq μ hef heS hfS (-w⁻¹), srEvalC_diag_eq μ hef hevS hfvS (-w⁻¹)] at hlin'
      change w ^ 2 * srEvalC μ (fun i => if i ∈ T then (indVec S i : ℂ) else if i = v then zv else -w⁻¹) =
        q₀ w + zv * q₁ w
      rw [hlin']
      dsimp only [q₀, q₁, a₁, b₁, c₁, a₀, b₀, c₀]
      push_cast
      field_simp [hw_ne]
      ring
    intro h0
    rw [h0] at heval_eq
    exact hspec ((mul_eq_zero.mp heval_eq).resolve_left (pow_ne_zero 2 hw_ne))
  -- Apply `quad_complex_perturb_exists` to get `w, zv ∈ ℍ` with `q₀ w + zv * q₁ w = 0`, contradicting `hno_zero`!
  have hq1_pos : 0 < c₁ + b₁ * ((-b₀ + Real.sqrt (b₀ ^ 2 - 4 * a₀ * c₀)) / (2 * a₀)) +
      a₁ * ((-b₀ + Real.sqrt (b₀ ^ 2 - 4 * a₀ * c₀)) / (2 * a₀)) ^ 2 := by
    have hreal0 : c₀ + b₀ * ustar + a₀ * ustar ^ 2 = 0 := by
      set s0 := Real.sqrt (b₀ ^ 2 - 4 * a₀ * c₀)
      have hs0_sq : s0 ^ 2 = b₀ ^ 2 - 4 * a₀ * c₀ := Real.sq_sqrt hdisc0
      change c₀ + b₀ * ((-b₀ + s0) / (2 * a₀)) + a₀ * ((-b₀ + s0) / (2 * a₀)) ^ 2 = 0
      field_simp [ne_of_gt h0]; linear_combination hs0_sq
    change 0 < c₁ + b₁ * ustar + a₁ * ustar ^ 2
    dsimp only [diagQStar, a₁, b₁, c₁] at hgt ⊢
    linarith
  obtain ⟨w, zv, hw_im, hzv_im, hzero⟩ := quad_complex_perturb_exists h0 hdisc0 hq1_pos
  exact hno_zero w zv hw_im hzv_im hzero

/-! ## Part 3: All-`k` Inductive Closure (`all_k_sr_induction`) -/

/-- Alternating inclusion-exclusion evaluation over a subset of blocks `I : Finset (Fin k)`:
`altEval μ R c I S := ∑ J ∈ I.powerset, (∏ i ∈ I \ J, (-c i)) * evalAtSubset μ (S ∪ J.biUnion R)`. -/
def altEval {n k : ℕ} (μ : (Fin n → Bool) → ℝ) (R : Fin k → Finset (Fin n)) (c : Fin k → ℝ)
    (I : Finset (Fin k)) (S : Finset (Fin n)) : ℝ :=
  ∑ J ∈ I.powerset, (∏ i ∈ I \ J, (-c i)) * evalAtSubset μ (S ∪ J.biUnion R)

lemma altEval_empty {n k : ℕ} (μ : (Fin n → Bool) → ℝ) (R : Fin k → Finset (Fin n)) (c : Fin k → ℝ)
    (S : Finset (Fin n)) : altEval μ R c ∅ S = evalAtSubset μ S := by
  simp [altEval]

/-- Key recurrence: inserting a block index `a ∉ I` into `altEval` gives
`altEval μ R c (insert a I) S = altEval μ R c I (S ∪ R a) - c a * altEval μ R c I S`. -/
lemma altEval_insert {n k : ℕ} (μ : (Fin n → Bool) → ℝ) (R : Fin k → Finset (Fin n)) (c : Fin k → ℝ)
    {a : Fin k} {I : Finset (Fin k)} (ha : a ∉ I) (S : Finset (Fin n)) :
    altEval μ R c (insert a I) S = altEval μ R c I (S ∪ R a) - c a * altEval μ R c I S := by
  classical
  dsimp only [altEval]
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    · rw [Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun J hJ => ?_
        have haJ : a ∉ J := fun h => ha (Finset.mem_powerset.mp hJ h)
        have hsdiff : insert a I \ insert a J = I \ J := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxI, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact ⟨hxI, fun hxJ => hnot (Or.inr hxJ)⟩
          · rintro ⟨hxI, hxJ⟩
            refine ⟨Or.inr hxI, fun h => ?_⟩
            rcases h with rfl | h'
            · exact ha hxI
            · exact hxJ h'
        rw [hsdiff, Finset.biUnion_insert, Finset.union_left_comm, Finset.union_assoc]
        congr 2; ext x; simp [or_comm, or_left_comm, or_assoc]
      · refine Finset.sum_congr rfl fun J hJ => ?_
        have haJ : a ∉ J := fun h => ha (Finset.mem_powerset.mp hJ h)
        have hsdiff : insert a I \ J = insert a (I \ J) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxI, hxJ⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxI, hxJ⟩
          · rintro (rfl | ⟨hxI, hxJ⟩)
            · exact ⟨Or.inl rfl, haJ⟩
            · exact ⟨Or.inr hxI, hxJ⟩
        have haIJ : a ∉ I \ J := fun h => ha (Finset.mem_sdiff.mp h).1
        rw [hsdiff, Finset.prod_insert haIJ]; ring
    · intro J₁ hJ₁ J₂ hJ₂ heq
      have ha1 : a ∉ J₁ := fun h => ha (Finset.mem_powerset.mp hJ₁ h)
      have ha2 : a ∉ J₂ := fun h => ha (Finset.mem_powerset.mp hJ₂ h)
      ext x
      have hx := Finset.ext_iff.mp heq x
      simp only [Finset.mem_insert] at hx
      by_cases hxa : x = a
      · subst hxa; simp [ha1, ha2]
      · simpa [hxa] using hx
  · rw [Finset.disjoint_left]
    intro J hJ hJimg
    obtain ⟨J', _, rfl⟩ := Finset.mem_image.mp hJimg
    exact ha (Finset.mem_powerset.mp hJ (Finset.mem_insert_self a J'))

/-- Probe table `(p₀₀, p₁₀, p₀₁, p₁₁)` of `altEval` at `(e, f)` and background `S`. -/
def altP00 {n k : ℕ} (μ : (Fin n → Bool) → ℝ) (R : Fin k → Finset (Fin n)) (c : Fin k → ℝ)
    (I : Finset (Fin k)) (S : Finset (Fin n)) : ℝ :=
  altEval μ R c I S

def altP10 {n k : ℕ} (μ : (Fin n → Bool) → ℝ) (e : Fin n) (R : Fin k → Finset (Fin n)) (c : Fin k → ℝ)
    (I : Finset (Fin k)) (S : Finset (Fin n)) : ℝ :=
  altEval μ R c I (insert e S) - altEval μ R c I S

def altP01 {n k : ℕ} (μ : (Fin n → Bool) → ℝ) (f : Fin n) (R : Fin k → Finset (Fin n)) (c : Fin k → ℝ)
    (I : Finset (Fin k)) (S : Finset (Fin n)) : ℝ :=
  altEval μ R c I (insert f S) - altEval μ R c I S

def altP11 {n k : ℕ} (μ : (Fin n → Bool) → ℝ) (e f : Fin n) (R : Fin k → Finset (Fin n)) (c : Fin k → ℝ)
    (I : Finset (Fin k)) (S : Finset (Fin n)) : ℝ :=
  altEval μ R c I (insert e (insert f S)) - altEval μ R c I (insert e S) -
    altEval μ R c I (insert f S) + altEval μ R c I S

/-- Inverted diagonal quadratic `F_I^*(u) := p₁₁ + (p₁₀ + p₀₁) u + p₀₀ u²`. -/
def altQStar {n k : ℕ} (μ : (Fin n → Bool) → ℝ) (e f : Fin n) (R : Fin k → Finset (Fin n)) (c : Fin k → ℝ)
    (I : Finset (Fin k)) (S : Finset (Fin n)) (u : ℝ) : ℝ :=
  altP11 μ e f R c I S + (altP10 μ e R c I S + altP01 μ f R c I S) * u + altP00 μ R c I S * u ^ 2

/-- Larger root `u₂^{(I)}(S)` of `altQStar μ e f R c I S u = 0`. -/
noncomputable def altU2Root {n k : ℕ} (μ : (Fin n → Bool) → ℝ) (e f : Fin n)
    (R : Fin k → Finset (Fin n)) (c : Fin k → ℝ) (I : Finset (Fin k)) (S : Finset (Fin n)) : ℝ :=
  let a := altP00 μ R c I S
  let b := altP10 μ e R c I S + altP01 μ f R c I S
  let d := altP11 μ e f R c I S
  (-b + Real.sqrt (b ^ 2 - 4 * a * d)) / (2 * a)

lemma altQStar_insert {n k : ℕ} (μ : (Fin n → Bool) → ℝ) (e f : Fin n)
    (R : Fin k → Finset (Fin n)) (c : Fin k → ℝ)
    {a : Fin k} {I : Finset (Fin k)} (ha : a ∉ I) (S : Finset (Fin n)) (u : ℝ) :
    altQStar μ e f R c (insert a I) S u =
      altQStar μ e f R c I (S ∪ R a) u - c a * altQStar μ e f R c I S u := by
  dsimp only [altQStar, altP00, altP10, altP01, altP11]
  rw [altEval_insert μ R c ha (insert e (insert f S)),
      altEval_insert μ R c ha (insert e S),
      altEval_insert μ R c ha (insert f S),
      altEval_insert μ R c ha S]
  have h1 : insert e (insert f S) ∪ R a = insert e (insert f (S ∪ R a)) := by
    ext x; simp [or_assoc]
  have h2 : insert e S ∪ R a = insert e (S ∪ R a) := by ext x; simp [or_assoc]
  have h3 : insert f S ∪ R a = insert f (S ∪ R a) := by ext x; simp [or_assoc]
  rw [h1, h2, h3]; ring

lemma altEval_spec2DiagMA {n k : ℕ} (μ : (Fin n → Bool) → ℝ) {e f : Fin n} (hef : e ≠ f)
    (R : Fin k → Finset (Fin n)) (c : Fin k → ℝ) (I : Finset (Fin k)) (S : Finset (Fin n))
    (heS : e ∉ S) (hfS : f ∉ S) (heR : ∀ i ∈ I, e ∉ R i) (hfR : ∀ i ∈ I, f ∉ R i)
    {u : ℝ} (hu : u ≠ 0) :
    altEval (spec2DiagMA μ e f u) R c I S = altQStar μ e f R c I S u := by
  dsimp only [altEval, altQStar, altP00, altP10, altP01, altP11]
  have hterm : ∀ J ∈ I.powerset,
      evalAtSubset (spec2DiagMA μ e f u) (S ∪ J.biUnion R) =
        diagQStar μ e f (S ∪ J.biUnion R) u := by
    intro J hJ
    have heJ : e ∉ S ∪ J.biUnion R := by
      simp only [Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and]
      exact ⟨heS, fun i hi => heR i (Finset.mem_powerset.mp hJ hi)⟩
    have hfJ : f ∉ S ∪ J.biUnion R := by
      simp only [Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and]
      exact ⟨hfS, fun i hi => hfR i (Finset.mem_powerset.mp hJ hi)⟩
    exact evalAtSubset_spec2DiagMA μ hef heJ hfJ hu
  rw [Finset.sum_congr rfl fun J hJ => by rw [hterm J hJ]]
  dsimp only [diagQStar, probeP00, probeP10, probeP01, probeP11]
  have h1 : ∀ J : Finset (Fin k), insert e (insert f S) ∪ J.biUnion R = insert e (insert f (S ∪ J.biUnion R)) := by
    intro J; ext x; simp [or_assoc]
  have h2 : ∀ J : Finset (Fin k), insert e S ∪ J.biUnion R = insert e (S ∪ J.biUnion R) := by
    intro J; ext x; simp [or_assoc]
  have h3 : ∀ J : Finset (Fin k), insert f S ∪ J.biUnion R = insert f (S ∪ J.biUnion R) := by
    intro J; ext x; simp [or_assoc]
  simp only [h1, h2, h3, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ => by ring

lemma altEval_shearMA_of_not_mem {n k : ℕ} (μ : (Fin n → Bool) → ℝ) {e : Fin n} (α : ℝ)
    (R : Fin k → Finset (Fin n)) (c : Fin k → ℝ) (I : Finset (Fin k)) (S : Finset (Fin n))
    (heS : e ∉ S) (heR : ∀ i ∈ I, e ∉ R i) :
    altEval (shearMA μ e α) R c I S = altEval μ R c I S := by
  dsimp only [altEval]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have heJ : e ∉ S ∪ J.biUnion R := by
    simp only [Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and]
    exact ⟨heS, fun i hi => heR i (Finset.mem_powerset.mp hJ hi)⟩
  rw [evalAtSubset_shearMA_of_not_mem μ α heJ]

lemma altEval_shearMA_insert {n k : ℕ} (μ : (Fin n → Bool) → ℝ) {e : Fin n} (α : ℝ)
    (R : Fin k → Finset (Fin n)) (c : Fin k → ℝ) (I : Finset (Fin k)) (S : Finset (Fin n))
    (heS : e ∉ S) (heR : ∀ i ∈ I, e ∉ R i) :
    altEval (shearMA μ e α) R c I (insert e S) =
      altEval μ R c I (insert e S) + α * altEval μ R c I S := by
  dsimp only [altEval]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have heJ : e ∉ S ∪ J.biUnion R := by
    simp only [Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and]
    exact ⟨heS, fun i hi => heR i (Finset.mem_powerset.mp hJ hi)⟩
  have hins : insert e S ∪ J.biUnion R = insert e (S ∪ J.biUnion R) := by ext x; simp [or_assoc]
  rw [hins, evalAtSubset_shearMA_insert μ α heJ]; ring

/-- Self-reproducing positivity condition `PosCond μ R c I B`:
every sub-alternating evaluation `altEval μ R c J S` (`J ⊆ I`, `B ⊆ S ⊆ B ∪ (I \ J).biUnion R`)
is strictly positive! -/
def PosCond {n k : ℕ} (μ : (Fin n → Bool) → ℝ) (R : Fin k → Finset (Fin n)) (c : Fin k → ℝ)
    (I : Finset (Fin k)) (B : Finset (Fin n)) : Prop :=
  ∀ J : Finset (Fin k), J ⊆ I → ∀ S : Finset (Fin n),
    B ⊆ S → S ⊆ B ∪ (I \ J).biUnion R → 0 < altEval μ R c J S

lemma posCond_sub {n k : ℕ} {μ : (Fin n → Bool) → ℝ} {R : Fin k → Finset (Fin n)} {c : Fin k → ℝ}
    {I I' : Finset (Fin k)} {B S : Finset (Fin n)}
    (hP : PosCond μ R c I B) (hI' : I' ⊆ I) (hBS : B ⊆ S) (hS : S ⊆ B ∪ (I \ I').biUnion R) :
    PosCond μ R c I' S := by
  intro J hJ T hST hT
  refine hP J (Finset.Subset.trans hJ hI') T (Finset.Subset.trans hBS hST) ?_
  intro x hx
  rcases Finset.mem_union.mp (hT hx) with hxS | hxU
  · rcases Finset.mem_union.mp (hS hxS) with hxB | hxU'
    · exact Finset.mem_union_left _ hxB
    · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hxU'
      have hiI : i ∈ I := (Finset.mem_sdiff.mp hi).1
      have hiJ : i ∉ J := fun h => (Finset.mem_sdiff.mp hi).2 (hJ h)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hiI, hiJ⟩, hxi⟩)
  · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hxU
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_sdiff.mpr ⟨hI' (Finset.mem_sdiff.mp hi).1, (Finset.mem_sdiff.mp hi).2⟩, hxi⟩)

lemma posCond_shearMA {n k : ℕ} {μ : (Fin n → Bool) → ℝ} {e : Fin n} (α : ℝ)
    {R : Fin k → Finset (Fin n)} {c : Fin k → ℝ} {I : Finset (Fin k)} {B : Finset (Fin n)}
    (heB : e ∉ B) (heR : ∀ i ∈ I, e ∉ R i) (hP : PosCond μ R c I B) :
    PosCond (shearMA μ e α) R c I B := by
  intro J hJ S hBS hS
  have heS : e ∉ S := fun h => by
    rcases Finset.mem_union.mp (hS h) with hB | hU
    · exact heB hB
    · obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp hU
      exact heR i (Finset.mem_sdiff.mp hi).1 hei
  rw [altEval_shearMA_of_not_mem μ α R c J S heS (fun i hi => heR i (hJ hi))]
  exact hP J hJ S hBS hS

/-- Elementary quadratic algebra: if `a > 0` and `d + b u₀ + a u₀² ≤ 0`, then
`4 a d ≤ b²`, `u₀ ≤ (-b + √(b² - 4 a d)) / (2 a)`, and for all `u > (-b + √(b² - 4 a d)) / (2 a)`,
`0 < d + b u + a u²`. -/
lemma quad_pos_lead_props {a b d u₀ : ℝ} (ha : 0 < a) (hval : d + b * u₀ + a * u₀ ^ 2 ≤ 0) :
    4 * a * d ≤ b ^ 2 ∧
    u₀ ≤ (-b + Real.sqrt (b ^ 2 - 4 * a * d)) / (2 * a) := by
  have hsq : (2 * a * u₀ + b) ^ 2 - (b ^ 2 - 4 * a * d) = 4 * a * (d + b * u₀ + a * u₀ ^ 2) := by ring
  have hdisc : 4 * a * d ≤ b ^ 2 := by nlinarith only [sq_nonneg (2 * a * u₀ + b), hsq, ha, hval]
  refine ⟨hdisc, ?_⟩
  set s := Real.sqrt (b ^ 2 - 4 * a * d)
  have hs_sq : s ^ 2 = b ^ 2 - 4 * a * d := Real.sq_sqrt (by linarith)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hle2 : (2 * a * u₀ + b) ^ 2 ≤ s ^ 2 := by nlinarith only [hsq, hs_sq, ha, hval]
  have hbd : 2 * a * u₀ + b ≤ s := by nlinarith only [hle2, hs_nn]
  rw [le_div_iff₀ (by linarith : 0 < 2 * a)]; linarith

lemma quad_pos_lead_eval_root {a b d : ℝ} (ha : 0 < a) (hdisc : 4 * a * d ≤ b ^ 2) :
    let u₂ := (-b + Real.sqrt (b ^ 2 - 4 * a * d)) / (2 * a)
    d + b * u₂ + a * u₂ ^ 2 = 0 ∧
    (∀ u : ℝ, u₂ ≤ u → 0 ≤ d + b * u + a * u ^ 2) ∧
    (∀ u : ℝ, u₂ < u → 0 < d + b * u + a * u ^ 2) := by
  intro u₂
  set s := Real.sqrt (b ^ 2 - 4 * a * d)
  have hs_sq : s ^ 2 = b ^ 2 - 4 * a * d := Real.sq_sqrt (by linarith)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · change d + b * ((-b + s) / (2 * a)) + a * ((-b + s) / (2 * a)) ^ 2 = 0
    field_simp [ne_of_gt ha]; linear_combination hs_sq
  · intro u hu
    have h1 : s ≤ 2 * a * u + b := by
      dsimp only [u₂] at hu; rw [div_le_iff₀ (by linarith : 0 < 2 * a)] at hu; linarith
    have h2 : s ^ 2 ≤ (2 * a * u + b) ^ 2 := by nlinarith only [h1, hs_nn]
    have h3 : (2 * a * u + b) ^ 2 - s ^ 2 = 4 * a * (d + b * u + a * u ^ 2) := by rw [hs_sq]; ring
    nlinarith only [h2, h3, ha]
  · intro u hu
    have h1 : s < 2 * a * u + b := by
      dsimp only [u₂] at hu; rw [div_lt_iff₀ (by linarith : 0 < 2 * a)] at hu; linarith
    have h2 : s ^ 2 < (2 * a * u + b) ^ 2 := by nlinarith only [h1, hs_nn]
    have h3 : (2 * a * u + b) ^ 2 - s ^ 2 = 4 * a * (d + b * u + a * u ^ 2) := by rw [hs_sq]; ring
    nlinarith only [h2, h3, ha]

set_option maxHeartbeats 800000 in
/-- **MASTER ALL-`k` INDUCTIVE THEOREM (Arbitrary Sign-Indefinite Real-Stable Multiaffine Polynomials)**:
For EVERY `m : ℕ`, EVERY `I : Finset (Fin k)` with `I.card = m`, EVERY `IsRealStableMA μ`,
EVERY `e ≠ f`, EVERY blocks `R : Fin k → Finset (Fin n)` disjoint from `{e, f}` and pairwise disjoint
on `I`, EVERY `c : Fin k → ℝ` with `∀ i ∈ I, 0 < c i`, and EVERY `B` disjoint from `{e, f}` and
`I.biUnion R`:
1. If `PosCond μ R c I B`:
   - `4 * altP00 * altP11 ≤ (altP10 + altP01)²`,
   - `altP00 * altP11 ≤ altP10 * altP01` (`RR₂` at level `I`!),
   - For every `J ⊆ I` and `S` with `B ⊆ S ⊆ B ∪ (I \ J).biUnion R`, `altU2Root J S ≤ altU2Root I B`.
2. For any `v ∉ B ∪ {e, f} ∪ I.biUnion R`, if `PosCond μ R c I B` AND `PosCond μ R c I (insert v B)`:
   - `altU2Root μ e f R c I B ≤ altU2Root μ e f R c I (insert v B)`! -/
theorem all_k_sr_induction {n k : ℕ} (m : ℕ) :
    ∀ {μ : (Fin n → Bool) → ℝ}, IsRealStableMA μ →
    ∀ {e f : Fin n}, e ≠ f →
    ∀ {R : Fin k → Finset (Fin n)} {c : Fin k → ℝ} {I : Finset (Fin k)},
    I.card = m →
    (∀ i ∈ I, e ∉ R i ∧ f ∉ R i) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (R i) (R j)) →
    (∀ i ∈ I, 0 < c i) →
    ∀ {B : Finset (Fin n)}, e ∉ B → f ∉ B → (∀ i ∈ I, Disjoint B (R i)) →
    (PosCond μ R c I B →
      4 * altP00 μ R c I B * altP11 μ e f R c I B ≤ (altP10 μ e R c I B + altP01 μ f R c I B) ^ 2 ∧
      altP00 μ R c I B * altP11 μ e f R c I B ≤ altP10 μ e R c I B * altP01 μ f R c I B ∧
      (∀ J : Finset (Fin k), J ⊆ I → ∀ S : Finset (Fin n),
        B ⊆ S → S ⊆ B ∪ (I \ J).biUnion R →
        altU2Root μ e f R c J S ≤ altU2Root μ e f R c I B)) ∧
    (∀ v : Fin n, e ≠ v → f ≠ v → v ∉ B → (∀ i ∈ I, v ∉ R i) →
      PosCond μ R c I B → PosCond μ R c I (insert v B) →
      altU2Root μ e f R c I B ≤ altU2Root μ e f R c I (insert v B)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih_all =>
  cases m with
  | zero =>
    intro μ hRS e f hef R c I hcard _ _ _ B heB hfB _
    have hI : I = ∅ := Finset.card_eq_zero.mp hcard
    subst hI
    have hP00 : ∀ S, altP00 μ R c ∅ S = probeP00 μ S := fun S => by simp [altP00, probeP00, altEval]
    have hP10 : ∀ S, altP10 μ e R c ∅ S = probeP10 μ e S := fun S => by simp [altP10, probeP10, altEval]
    have hP01 : ∀ S, altP01 μ f R c ∅ S = probeP01 μ f S := fun S => by simp [altP01, probeP01, altEval]
    have hP11 : ∀ S, altP11 μ e f R c ∅ S = probeP11 μ e f S := fun S => by simp [altP11, probeP11, altEval]
    have hU2 : ∀ S, altU2Root μ e f R c ∅ S = u2Root0 μ e f S := fun S => by
      simp [altU2Root, u2Root0, hP00, hP10, hP01, hP11]
    refine ⟨fun hPos => ?_, fun v hev hfv hvB _ hPos0 hPos1 => ?_⟩
    · have hp00 : 0 < probeP00 μ B := by
        have := hPos ∅ (Finset.Subset.refl _) B (Finset.Subset.refl _) (by simp)
        simpa [altEval, probeP00] using this
      refine ⟨by rw [hP00, hP10, hP01, hP11]; exact base_k0_disc hRS hef heB hfB hp00,
              by rw [hP00, hP10, hP01, hP11]; exact base_k0_rr2 hRS hef heB hfB hp00, ?_⟩
      intro J hJ S hBS hS
      have hJe : J = ∅ := Finset.subset_empty.mp hJ
      subst hJe
      have hSe : S = B := Finset.Subset.antisymm (by simpa using hS) hBS
      subst hSe; exact le_rfl
    · have hp0 : 0 < probeP00 μ B := by
        have := hPos0 ∅ (Finset.Subset.refl _) B (Finset.Subset.refl _) (by simp)
        simpa [altEval, probeP00] using this
      have hp1 : 0 < probeP00 μ (insert v B) := by
        have := hPos1 ∅ (Finset.Subset.refl _) (insert v B) (Finset.Subset.refl _) (by simp)
        simpa [altEval, probeP00] using this
      rw [hU2, hU2]
      exact base_k0_u2_mono hRS hef hev hfv heB hfB hvB hp0 hp1
  | succ m =>
    have ih := fun {μ} => ih_all m (Nat.lt_succ_self m) (μ := μ)
    intro μ hRS e f hef R c I hcard hefR hdisjR hcPos B heB hfB hdisjB
    -- Helper: telescoping `ih.2` over any finite set `D` disjoint from `{e, f} ∪ B ∪ I'.biUnion R`!
    have htelescope_u2 : ∀ {μ' : (Fin n → Bool) → ℝ}, IsRealStableMA μ' →
        ∀ {I' : Finset (Fin k)}, I'.card = m →
        (∀ i ∈ I', e ∉ R i ∧ f ∉ R i) →
        (∀ i ∈ I', ∀ j ∈ I', i ≠ j → Disjoint (R i) (R j)) →
        (∀ i ∈ I', 0 < c i) →
        ∀ {B' D : Finset (Fin n)}, e ∉ B' → f ∉ B' → e ∉ D → f ∉ D →
        (∀ i ∈ I', Disjoint B' (R i)) → (∀ i ∈ I', Disjoint D (R i)) →
        (∀ T : Finset (Fin n), T ⊆ D → PosCond μ' R c I' (B' ∪ T)) →
        altU2Root μ' e f R c I' B' ≤ altU2Root μ' e f R c I' (B' ∪ D) := by
      intro μ' hRS' I' hcard' hefR' hdisjR' hcPos' B' D heB' hfB' heD hfD hdisjB' hdisjD hPosD
      classical
      induction D using Finset.induction with
      | empty => simp
      | @insert x D' hxD' ihD =>
        have hxSub : D' ⊆ insert x D' := Finset.subset_insert x D'
        have hstep1 : altU2Root μ' e f R c I' B' ≤ altU2Root μ' e f R c I' (B' ∪ D') :=
          ihD (fun h => heD (hxSub h)) (fun h => hfD (hxSub h))
            (fun i hi => Finset.disjoint_of_subset_left hxSub (hdisjD i hi))
            (fun T hT => hPosD T (Finset.Subset.trans hT hxSub))
        by_cases hxB' : x ∈ B'
        · have heq : B' ∪ insert x D' = B' ∪ D' := by
            ext y; simp only [Finset.mem_union, Finset.mem_insert]
            exact ⟨fun h => by rcases h with h1 | rfl | h2; exact Or.inl h1; exact Or.inl hxB'; exact Or.inr h2,
                   fun h => by rcases h with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2)⟩
          rwa [heq]
        · have hstep2 : altU2Root μ' e f R c I' (B' ∪ D') ≤ altU2Root μ' e f R c I' (insert x (B' ∪ D')) :=
            (ih hRS' hef hcard' hefR' hdisjR' hcPos'
              (B := B' ∪ D')
              (Finset.notMem_union.mpr ⟨heB', fun h => heD (hxSub h)⟩)
              (Finset.notMem_union.mpr ⟨hfB', fun h => hfD (hxSub h)⟩)
              (fun i hi => Finset.disjoint_union_left.mpr
                ⟨hdisjB' i hi, Finset.disjoint_of_subset_left hxSub (hdisjD i hi)⟩)).2
              x (fun h => heD (h ▸ Finset.mem_insert_self x D'))
                (fun h => hfD (h ▸ Finset.mem_insert_self x D'))
                (by simp [hxB', hxD'])
                (fun i hi => Finset.disjoint_left.mp (hdisjD i hi) (Finset.mem_insert_self x D'))
                (hPosD D' hxSub)
                (by rw [show insert x (B' ∪ D') = B' ∪ insert x D' by
                      ext y; simp only [Finset.mem_insert, Finset.mem_union]; tauto]
                    exact hPosD (insert x D') (Finset.Subset.refl _))
          have heq : insert x (B' ∪ D') = B' ∪ insert x D' := by
            ext y; simp only [Finset.mem_insert, Finset.mem_union]; tauto
          rw [heq] at hstep2
          exact le_trans hstep1 hstep2
    -- Helper for Step 1 (works for any `μ'`, `B'`): proves disc ≥ 0, `altU2Root J S ≤ altU2Root I B'`, AND `RR₂`!
    have hStep1_disc_and_u2 : ∀ {μ' : (Fin n → Bool) → ℝ}, IsRealStableMA μ' →
        ∀ {B' : Finset (Fin n)}, e ∉ B' → f ∉ B' → (∀ i ∈ I, Disjoint B' (R i)) →
        PosCond μ' R c I B' →
        4 * altP00 μ' R c I B' * altP11 μ' e f R c I B' ≤
          (altP10 μ' e R c I B' + altP01 μ' f R c I B') ^ 2 ∧
        (∀ J : Finset (Fin k), J ⊆ I → ∀ S : Finset (Fin n),
          B' ⊆ S → S ⊆ B' ∪ (I \ J).biUnion R →
          altU2Root μ' e f R c J S ≤ altU2Root μ' e f R c I B') := by
      intro μ' hRS' B' heB' hfB' hdisjB' hPos'
      -- First show for EVERY `a ∈ I` (`I' = I.erase a`):
      -- `4 * p00 * p11 ≤ (p10 + p01)²` AND `altU2Root I' (B' ∪ R a) ≤ altU2Root I B'`!
      have hfor_a : ∀ a ∈ I,
          4 * altP00 μ' R c I B' * altP11 μ' e f R c I B' ≤
            (altP10 μ' e R c I B' + altP01 μ' f R c I B') ^ 2 ∧
          altU2Root μ' e f R c (I.erase a) (B' ∪ R a) ≤ altU2Root μ' e f R c I B' := by
        intro a ha
        set I' := I.erase a
        have haI' : a ∉ I' := Finset.notMem_erase a I
        have hins : insert a I' = I := Finset.insert_erase ha
        have hcard' : I'.card = m := by rw [Finset.card_erase_of_mem ha, hcard]; omega
        have hefR' : ∀ i ∈ I', e ∉ R i ∧ f ∉ R i := fun i hi => hefR i (Finset.mem_of_mem_erase hi)
        have hdisjR' : ∀ i ∈ I', ∀ j ∈ I', i ≠ j → Disjoint (R i) (R j) :=
          fun i hi j hj hij => hdisjR i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij
        have hcPos' : ∀ i ∈ I', 0 < c i := fun i hi => hcPos i (Finset.mem_of_mem_erase hi)
        have hdisjB'' : ∀ i ∈ I', Disjoint B' (R i) := fun i hi => hdisjB' i (Finset.mem_of_mem_erase hi)
        have hdisjRa : ∀ i ∈ I', Disjoint (R a) (R i) := fun i hi =>
          hdisjR a ha i (Finset.mem_of_mem_erase hi) (Ne.symm (Finset.ne_of_mem_erase hi))
        have hPosT : ∀ T : Finset (Fin n), T ⊆ R a → PosCond μ' R c I' (B' ∪ T) := by
          intro T hT
          refine posCond_sub hPos' (Finset.erase_subset a I) Finset.subset_union_left ?_
          intro x hx
          rcases Finset.mem_union.mp hx with hxB | hxT
          · exact Finset.mem_union_left _ hxB
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨a, Finset.mem_sdiff.mpr ⟨ha, haI'⟩, hT hxT⟩)
        have hmono_a : altU2Root μ' e f R c I' B' ≤ altU2Root μ' e f R c I' (B' ∪ R a) :=
          htelescope_u2 hRS' hcard' hefR' hdisjR' hcPos' heB' hfB' (hefR a ha).1 (hefR a ha).2
            hdisjB'' hdisjRa hPosT
        set u₀ := altU2Root μ' e f R c I' (B' ∪ R a)
        have hdisc_top := (ih hRS' hef hcard' hefR' hdisjR' hcPos'
          (B := B' ∪ R a)
          (by simp [heB', (hefR a ha).1]) (by simp [hfB', (hefR a ha).2])
          (fun i hi => Finset.disjoint_union_left.mpr ⟨hdisjB'' i hi, hdisjRa i hi⟩)).1
          (hPosT (R a) (Finset.Subset.refl _))
        have hPos_bot : PosCond μ' R c I' B' := by
          simpa only [Finset.union_empty] using hPosT ∅ (Finset.empty_subset _)
        have hdisc_bot := (ih hRS' hef hcard' hefR' hdisjR' hcPos' heB' hfB' hdisjB'').1 hPos_bot
        have hp00_top : 0 < altP00 μ' R c I' (B' ∪ R a) :=
          hPosT (R a) (Finset.Subset.refl _) I' (Finset.Subset.refl _) (B' ∪ R a)
            (Finset.Subset.refl _) (by simp)
        have hp00_bot : 0 < altP00 μ' R c I' B' :=
          hPos_bot I' (Finset.Subset.refl _) B' (Finset.Subset.refl _) (by simp)
        have hq_top0 : altQStar μ' e f R c I' (B' ∪ R a) u₀ = 0 :=
          (quad_pos_lead_eval_root hp00_top hdisc_top.1).1
        have hq_bot_nn : 0 ≤ altQStar μ' e f R c I' B' u₀ :=
          (quad_pos_lead_eval_root hp00_bot hdisc_bot.1).2.1 u₀ hmono_a
        have hq_le : altQStar μ' e f R c I B' u₀ ≤ 0 := by
          rw [← hins, altQStar_insert μ' e f R c haI' B' u₀, hq_top0]
          have hca : 0 < c a := hcPos a ha
          nlinarith
        have hp00_I : 0 < altP00 μ' R c I B' :=
          hPos' I (Finset.Subset.refl _) B' (Finset.Subset.refl _) (by simp)
        exact quad_pos_lead_props hp00_I hq_le
      have hneI : I.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a₀, ha₀⟩ := hneI
      refine ⟨(hfor_a a₀ ha₀).1, fun J hJ S hBS hS => ?_⟩
      by_cases hJI : J = I
      · subst hJI
        have hSB : S = B' := Finset.Subset.antisymm (by simpa using hS) hBS
        subst hSB; exact le_rfl
      · -- Since `J ⊂ I`, pick `a ∈ I \ J`!
        have hex : ∃ a ∈ I, a ∉ J := by
          by_contra hall; push Not at hall
          exact hJI (Finset.Subset.antisymm hJ hall)
        obtain ⟨a, haI, haJ⟩ := hex
        set I' := I.erase a
        have hJI' : J ⊆ I' := Finset.subset_erase.mpr ⟨hJ, haJ⟩
        have hcard' : I'.card = m := by rw [Finset.card_erase_of_mem haI, hcard]; omega
        have hefR' : ∀ i ∈ I', e ∉ R i ∧ f ∉ R i := fun i hi => hefR i (Finset.mem_of_mem_erase hi)
        have hdisjR' : ∀ i ∈ I', ∀ j ∈ I', i ≠ j → Disjoint (R i) (R j) :=
          fun i hi j hj hij => hdisjR i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij
        have hcPos' : ∀ i ∈ I', 0 < c i := fun i hi => hcPos i (Finset.mem_of_mem_erase hi)
        have hdisjB'' : ∀ i ∈ I', Disjoint B' (R i) := fun i hi => hdisjB' i (Finset.mem_of_mem_erase hi)
        have hdisjRa : ∀ i ∈ I', Disjoint (R a) (R i) := fun i hi =>
          hdisjR a haI i (Finset.mem_of_mem_erase hi) (Ne.symm (Finset.ne_of_mem_erase hi))
        -- Split `S ⊆ (B' ∪ R a) ∪ (I' \ J).biUnion R`, so `S ∪ R a` satisfies `B' ∪ R a ⊆ S ∪ R a ⊆ (B' ∪ R a) ∪ (I' \ J).biUnion R`!
        -- Wait: first lift `S` to `S ∪ R a` via `altU2Root J S ≤ altU2Root J (S ∪ R a)`?
        -- Even simpler: `S ⊆ B' ∪ (I \ J).biUnion R`, write `S = (S \ R a) ∪ (S ∩ R a)`, or telescope `J` from `S` to `S ∪ R a`!
        have hS_sub : S ⊆ B' ∪ R a ∪ (I' \ J).biUnion R := by
          intro x hx
          rcases Finset.mem_union.mp (hS hx) with hxB | hxU
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxB)
          · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hxU
            have hiI := (Finset.mem_sdiff.mp hi).1
            have hiJ := (Finset.mem_sdiff.mp hi).2
            by_cases hia : i = a
            · subst hia; exact Finset.mem_union_left _ (Finset.mem_union_right _ hxi)
            · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hia, hiI⟩, hiJ⟩, hxi⟩)
        have hPos_Ra : PosCond μ' R c I' (B' ∪ R a) := by
          refine posCond_sub hPos' (Finset.erase_subset a I) Finset.subset_union_left ?_
          intro x hx
          rcases Finset.mem_union.mp hx with hxB | hxRa
          · exact Finset.mem_union_left _ hxB
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨a, Finset.mem_sdiff.mpr ⟨haI, Finset.notMem_erase a I⟩, hxRa⟩)
        -- First: `altU2Root J (S ∪ R a) ≤ altU2Root I' (B' ∪ R a)` by `ih.1` on `(I', B' ∪ R a)`!
        have h1 : altU2Root μ' e f R c J (S ∪ R a) ≤ altU2Root μ' e f R c I' (B' ∪ R a) := by
          refine ((ih hRS' hef hcard' hefR' hdisjR' hcPos'
            (B := B' ∪ R a)
            (by simp [heB', (hefR a haI).1]) (by simp [hfB', (hefR a haI).2])
            (fun i hi => Finset.disjoint_union_left.mpr ⟨hdisjB'' i hi, hdisjRa i hi⟩)).1 hPos_Ra).2.2
            J hJI' (S ∪ R a) (Finset.union_subset_union_left hBS) ?_
          intro x hx
          rcases Finset.mem_union.mp hx with hxS | hxRa
          · exact hS_sub hxS
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxRa)
        -- Second: `altU2Root J S ≤ altU2Root J (S ∪ R a)`!
        -- Since `J ⊆ I'`, `J.card ≤ m`, wait: we only have `ih` at `I'.card = m`, NOT `J.card`!
        -- Look how clean: apply `ih.1` at `(I', B' ∪ (S ∩ R a))` to get `altU2Root J S ≤ altU2Root I' (B' ∪ (S ∩ R a))`,
        -- AND telescope `ih.2` at `I'` from `B' ∪ (S ∩ R a)` to `B' ∪ R a`!!
        -- OH!! THAT USES `ih` ONLY AT CARDINALITY `m`!!
        have hPos_T : ∀ T : Finset (Fin n), T ⊆ R a → PosCond μ' R c I' (B' ∪ T) := by
          intro T hT
          refine posCond_sub hPos' (Finset.erase_subset a I) Finset.subset_union_left ?_
          intro x hx
          rcases Finset.mem_union.mp hx with hxB | hxT
          · exact Finset.mem_union_left _ hxB
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨a, Finset.mem_sdiff.mpr ⟨haI, Finset.notMem_erase a I⟩, hT hxT⟩)
        have hS_step1 : altU2Root μ' e f R c J S ≤ altU2Root μ' e f R c I' (B' ∪ (S ∩ R a)) := by
          refine ((ih hRS' hef hcard' hefR' hdisjR' hcPos'
            (B := B' ∪ (S ∩ R a))
            (Finset.notMem_union.mpr ⟨heB', fun h => (hefR a haI).1 (Finset.mem_inter.mp h).2⟩)
            (Finset.notMem_union.mpr ⟨hfB', fun h => (hefR a haI).2 (Finset.mem_inter.mp h).2⟩)
            (fun i hi => Finset.disjoint_union_left.mpr
              ⟨hdisjB'' i hi, Finset.disjoint_of_subset_left Finset.inter_subset_right (hdisjRa i hi)⟩)).1
            (hPos_T (S ∩ R a) Finset.inter_subset_right)).2.2 J hJI' S
            (Finset.union_subset hBS Finset.inter_subset_left) ?_
          intro x hx
          rcases Finset.mem_union.mp (hS hx) with hxB | hxU
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxB)
          · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hxU
            have hiI := (Finset.mem_sdiff.mp hi).1
            have hiJ := (Finset.mem_sdiff.mp hi).2
            by_cases hia : i = a
            · subst hia; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hxi⟩))
            · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hia, hiI⟩, hiJ⟩, hxi⟩)
        have hS_step2 : altU2Root μ' e f R c I' (B' ∪ (S ∩ R a)) ≤ altU2Root μ' e f R c I' (B' ∪ R a) := by
          have heq : (B' ∪ (S ∩ R a)) ∪ (R a \ S) = B' ∪ R a := by
            ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
          rw [← heq]
          exact htelescope_u2 hRS' hcard' hefR' hdisjR' hcPos'
            (B' := B' ∪ (S ∩ R a)) (D := R a \ S)
            (Finset.notMem_union.mpr ⟨heB', fun h => (hefR a haI).1 (Finset.mem_inter.mp h).2⟩)
            (Finset.notMem_union.mpr ⟨hfB', fun h => (hefR a haI).2 (Finset.mem_inter.mp h).2⟩)
            (fun h => (hefR a haI).1 (Finset.mem_sdiff.mp h).1)
            (fun h => (hefR a haI).2 (Finset.mem_sdiff.mp h).1)
            (fun i hi => Finset.disjoint_union_left.mpr
              ⟨hdisjB'' i hi, Finset.disjoint_of_subset_left Finset.inter_subset_right (hdisjRa i hi)⟩)
            (fun i hi => Finset.disjoint_of_subset_left Finset.sdiff_subset (hdisjRa i hi))
            (fun T hT => by
              have hsub : (S ∩ R a) ∪ T ⊆ R a :=
                Finset.union_subset Finset.inter_subset_right (Finset.Subset.trans hT Finset.sdiff_subset)
              rw [Finset.union_assoc]
              exact hPos_T ((S ∩ R a) ∪ T) hsub)
        exact le_trans (le_trans hS_step1 hS_step2) (hfor_a a haI).2
    -- Now prove the two conclusions of `m + 1`!
    refine ⟨fun hPos => ?_, fun v hev hfv hvB hvR hPos0 hPos1 => ?_⟩
    · -- Part 1: disc ≥ 0, `RR₂` via `shearMA`, and `altU2Root J S ≤ altU2Root I B`!
      have hS1 := hStep1_disc_and_u2 hRS heB hfB hdisjB hPos
      refine ⟨hS1.1, ?_, hS1.2⟩
      have hp00 : 0 < altP00 μ R c I B := hPos I (Finset.Subset.refl _) B (Finset.Subset.refl _) (by simp)
      set α := (altP01 μ f R c I B - altP10 μ e R c I B) / altP00 μ R c I B
      have hRS' : IsRealStableMA (shearMA μ e α) := ma_shear_stable hRS e α
      have hPos' : PosCond (shearMA μ e α) R c I B :=
        posCond_shearMA α heB (fun i hi => (hefR i hi).1) hPos
      have hdisc' := (hStep1_disc_and_u2 hRS' heB hfB hdisjB hPos').1
      have h00 : altP00 (shearMA μ e α) R c I B = altP00 μ R c I B :=
        altEval_shearMA_of_not_mem μ α R c I B heB (fun i hi => (hefR i hi).1)
      have h10 : altP10 (shearMA μ e α) e R c I B = altP10 μ e R c I B + α * altP00 μ R c I B := by
        dsimp only [altP10, altP00]
        rw [altEval_shearMA_insert μ α R c I B heB (fun i hi => (hefR i hi).1),
            altEval_shearMA_of_not_mem μ α R c I B heB (fun i hi => (hefR i hi).1)]; ring
      have h01 : altP01 (shearMA μ e α) f R c I B = altP01 μ f R c I B := by
        dsimp only [altP01]
        rw [altEval_shearMA_of_not_mem μ α R c I (insert f B) (by simp [hef, heB]) (fun i hi => (hefR i hi).1),
            altEval_shearMA_of_not_mem μ α R c I B heB (fun i hi => (hefR i hi).1)]
      have h11 : altP11 (shearMA μ e α) e f R c I B = altP11 μ e f R c I B + α * altP01 μ f R c I B := by
        dsimp only [altP11, altP01]
        have he_fB : e ∉ insert f B := by simp [hef, heB]
        rw [altEval_shearMA_insert μ α R c I (insert f B) he_fB (fun i hi => (hefR i hi).1),
            altEval_shearMA_insert μ α R c I B heB (fun i hi => (hefR i hi).1),
            altEval_shearMA_of_not_mem μ α R c I (insert f B) he_fB (fun i hi => (hefR i hi).1),
            altEval_shearMA_of_not_mem μ α R c I B heB (fun i hi => (hefR i hi).1)]; ring
      rw [h00, h10, h01, h11] at hdisc'
      have hα : α * altP00 μ R c I B = altP01 μ f R c I B - altP10 μ e R c I B :=
        div_mul_cancel₀ _ (ne_of_gt hp00)
      have hlin : altP10 μ e R c I B + α * altP00 μ R c I B = altP01 μ f R c I B := by linarith
      have hinv : altP00 μ R c I B * (altP11 μ e f R c I B + α * altP01 μ f R c I B) -
          (altP10 μ e R c I B + α * altP00 μ R c I B) * altP01 μ f R c I B =
          altP00 μ R c I B * altP11 μ e f R c I B - altP10 μ e R c I B * altP01 μ f R c I B := by ring
      nlinarith only [hdisc', hlin, hinv]
    · -- Part 2: Root monotonicity `altU2Root I B ≤ altU2Root I (insert v B)`!
      have hneI : I.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, ha⟩ := hneI
      set I' := I.erase a
      have haI' : a ∉ I' := Finset.notMem_erase a I
      have hins : insert a I' = I := Finset.insert_erase ha
      have hcard' : I'.card = m := by rw [Finset.card_erase_of_mem ha, hcard]; omega
      have hefR' : ∀ i ∈ I', e ∉ R i ∧ f ∉ R i := fun i hi => hefR i (Finset.mem_of_mem_erase hi)
      have hdisjR' : ∀ i ∈ I', ∀ j ∈ I', i ≠ j → Disjoint (R i) (R j) :=
        fun i hi j hj hij => hdisjR i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij
      have hcPos' : ∀ i ∈ I', 0 < c i := fun i hi => hcPos i (Finset.mem_of_mem_erase hi)
      have hdisjB' : ∀ i ∈ I', Disjoint B (R i) := fun i hi => hdisjB i (Finset.mem_of_mem_erase hi)
      have hdisjRa : ∀ i ∈ I', Disjoint (R a) (R i) := fun i hi =>
        hdisjR a ha i (Finset.mem_of_mem_erase hi) (Ne.symm (Finset.ne_of_mem_erase hi))
      have he_vB : e ∉ insert v B := by simp [hev, heB]
      have hf_vB : f ∉ insert v B := by simp [hfv, hfB]
      have hdisj_vB : ∀ i ∈ I, Disjoint (insert v B) (R i) := fun i hi =>
        Finset.disjoint_insert_left.mpr ⟨hvR i hi, hdisjB i hi⟩
      -- Case split on `altU2Root I B ≤ altU2Root I' (insert v B ∪ R a)`!
      by_cases hcase : altU2Root μ e f R c I B ≤ altU2Root μ e f R c I' (insert v B ∪ R a)
      · -- Case 1: immediate from Step 1 on `insert v B`!
        have hstep1 := (hStep1_disc_and_u2 hRS he_vB hf_vB hdisj_vB hPos1).2
          I' (Finset.erase_subset a I) (insert v B ∪ R a) Finset.subset_union_left (by
            intro x hx
            rcases Finset.mem_union.mp hx with hx1 | hx2
            · exact Finset.mem_union_left _ hx1
            · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨a, Finset.mem_sdiff.mpr ⟨ha, haI'⟩, hx2⟩))
        exact le_trans hcase hstep1
      · -- Case 2: `ustar := altU2Root I B > altU2Root I' (insert v B ∪ R a)`!
        push Not at hcase
        set ustar := altU2Root μ e f R c I B
        -- Show `altQStar I (insert v B) ustar ≤ 0`!
        suffices hval_le : altQStar μ e f R c I (insert v B) ustar ≤ 0 by
          have hp00_vB : 0 < altP00 μ R c I (insert v B) :=
            hPos1 I (Finset.Subset.refl _) (insert v B) (Finset.Subset.refl _) (by simp)
          exact (quad_pos_lead_props hp00_vB hval_le).2
        -- For every `u > ustar` (`u ≠ 0`), apply `ih.1` to `spec2DiagMA μ e f u` and telescope over `R a`!
        have hPos_vB_Ra : PosCond μ R c I' (insert v B ∪ R a) := by
          refine posCond_sub hPos1 (Finset.erase_subset a I) Finset.subset_union_left ?_
          intro x hx
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · exact Finset.mem_union_left _ hx1
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_sdiff.mpr ⟨ha, haI'⟩, hx2⟩)
        have hPos_B_Ra : PosCond μ R c I' (B ∪ R a) := by
          refine posCond_sub hPos0 (Finset.erase_subset a I) Finset.subset_union_left ?_
          intro x hx
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · exact Finset.mem_union_left _ hx1
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_sdiff.mpr ⟨ha, haI'⟩, hx2⟩)
        -- Key bound: for EVERY `J ⊆ I'` and EVERY `S` with `B ⊆ S ⊆ insert v B ∪ R a ∪ (I' \ J).biUnion R`,
        -- `altU2Root J S ≤ altU2Root I' (insert v B ∪ R a) < ustar`, hence `0 < altQStar J S u` for all `u ≥ ustar`!
        have hu2_all_lt : ∀ J : Finset (Fin k), J ⊆ I' → ∀ S : Finset (Fin n),
            B ⊆ S → S ⊆ insert v B ∪ R a ∪ (I' \ J).biUnion R →
            0 < altQStar μ e f R c J S ustar ∧
            ∀ u : ℝ, ustar ≤ u → 0 < altQStar μ e f R c J S u := by
          intro J hJ S hBS hS
          -- Split on whether `v ∈ S`:
          by_cases hvS : v ∈ S
          · -- `insert v B ⊆ S`: use Step 1 on `(I, insert v B)`!
            have hvBS : insert v B ⊆ S := Finset.insert_subset_iff.mpr ⟨hvS, hBS⟩
            have hS' : S ⊆ insert v B ∪ (I \ J).biUnion R := by
              intro x hx
              rcases Finset.mem_union.mp (hS hx) with hx1 | hx2
              · rcases Finset.mem_union.mp hx1 with hx1a | hx1b
                · exact Finset.mem_union_left _ hx1a
                · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                    ⟨a, Finset.mem_sdiff.mpr ⟨ha, fun h => haI' (hJ h)⟩, hx1b⟩)
              · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx2
                exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                  ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hi).1,
                    (Finset.mem_sdiff.mp hi).2⟩, hxi⟩)
            have hp00_JS : 0 < altP00 μ R c J S :=
              hPos1 J (Finset.Subset.trans hJ (Finset.erase_subset a I)) S hvBS hS'
            -- Bound `altU2Root J S ≤ altU2Root I' (insert v B ∪ R a) < ustar`:
            have hS_cap : altU2Root μ e f R c J S ≤ altU2Root μ e f R c I' (insert v B ∪ (S ∩ R a)) := by
              have hPos_T : PosCond μ R c I' (insert v B ∪ (S ∩ R a)) := by
                refine posCond_sub hPos1 (Finset.erase_subset a I) Finset.subset_union_left ?_
                intro x hx
                rcases Finset.mem_union.mp hx with hx1 | hx2
                · exact Finset.mem_union_left _ hx1
                · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                    ⟨a, Finset.mem_sdiff.mpr ⟨ha, haI'⟩, (Finset.mem_inter.mp hx2).2⟩)
              refine ((ih hRS hef hcard' hefR' hdisjR' hcPos'
                (B := insert v B ∪ (S ∩ R a))
                (Finset.notMem_union.mpr ⟨he_vB, fun h => (hefR a ha).1 (Finset.mem_inter.mp h).2⟩)
                (Finset.notMem_union.mpr ⟨hf_vB, fun h => (hefR a ha).2 (Finset.mem_inter.mp h).2⟩)
                (fun i hi => Finset.disjoint_union_left.mpr
                  ⟨hdisj_vB i (Finset.mem_of_mem_erase hi),
                    Finset.disjoint_of_subset_left Finset.inter_subset_right (hdisjRa i hi)⟩)).1
                hPos_T).2.2 J hJ S (Finset.union_subset hvBS Finset.inter_subset_left) ?_
              intro x hx
              rcases Finset.mem_union.mp (hS hx) with hx1 | hx2
              · rcases Finset.mem_union.mp hx1 with hx1a | hx1b
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx1a)
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hx1b⟩))
              · exact Finset.mem_union_right _ hx2
            have hS_top : altU2Root μ e f R c I' (insert v B ∪ (S ∩ R a)) ≤
                altU2Root μ e f R c I' (insert v B ∪ R a) := by
              have heq : (insert v B ∪ (S ∩ R a)) ∪ (R a \ S) = insert v B ∪ R a := by
                ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
              rw [← heq]
              exact htelescope_u2 hRS hcard' hefR' hdisjR' hcPos'
                (B' := insert v B ∪ (S ∩ R a)) (D := R a \ S)
                (Finset.notMem_union.mpr ⟨he_vB, fun h => (hefR a ha).1 (Finset.mem_inter.mp h).2⟩)
                (Finset.notMem_union.mpr ⟨hf_vB, fun h => (hefR a ha).2 (Finset.mem_inter.mp h).2⟩)
                (fun h => (hefR a ha).1 (Finset.mem_sdiff.mp h).1)
                (fun h => (hefR a ha).2 (Finset.mem_sdiff.mp h).1)
                (fun i hi => Finset.disjoint_union_left.mpr
                  ⟨hdisj_vB i (Finset.mem_of_mem_erase hi),
                    Finset.disjoint_of_subset_left Finset.inter_subset_right (hdisjRa i hi)⟩)
                (fun i hi => Finset.disjoint_of_subset_left Finset.sdiff_subset (hdisjRa i hi))
                (fun T hT => by
                  rw [Finset.union_assoc]
                  refine posCond_sub hPos1 (Finset.erase_subset a I) Finset.subset_union_left ?_
                  intro x hx
                  rcases Finset.mem_union.mp hx with hx1 | hx2
                  · exact Finset.mem_union_left _ hx1
                  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                      ⟨a, Finset.mem_sdiff.mpr ⟨ha, haI'⟩,
                        (Finset.union_subset Finset.inter_subset_right (Finset.Subset.trans hT Finset.sdiff_subset)) hx2⟩))
            have hlt : altU2Root μ e f R c J S < ustar := lt_of_le_of_lt (le_trans hS_cap hS_top) hcase
            have hJ_lt : J.card < m + 1 := by have := Finset.card_le_card hJ; omega
            have heS : e ∉ S := fun h => by
              rcases Finset.mem_union.mp (hS' h) with h1 | h2
              · exact he_vB h1
              · obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp h2
                exact (hefR i (Finset.mem_sdiff.mp hi).1).1 hei
            have hfS : f ∉ S := fun h => by
              rcases Finset.mem_union.mp (hS' h) with h1 | h2
              · exact hf_vB h1
              · obtain ⟨i, hi, hfi⟩ := Finset.mem_biUnion.mp h2
                exact (hefR i (Finset.mem_sdiff.mp hi).1).2 hfi
            have hdisjS : ∀ i ∈ J, Disjoint S (R i) := fun i hi => by
              rw [Finset.disjoint_left]
              intro x hxS hxRi
              rcases Finset.mem_union.mp (hS' hxS) with hx1 | hx2
              · exact Finset.disjoint_left.mp (hdisj_vB i (Finset.mem_of_mem_erase (hJ hi))) hx1 hxRi
              · obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx2
                have hjne : j ≠ i := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
                exact Finset.disjoint_left.mp
                  (hdisjR j (Finset.mem_sdiff.mp hj).1 i (Finset.mem_of_mem_erase (hJ hi)) hjne) hxj hxRi
            have hPos_JS : PosCond μ R c J S :=
              posCond_sub hPos1 (Finset.Subset.trans hJ (Finset.erase_subset a I)) hvBS hS'
            have hdisc_JS : 4 * altP00 μ R c J S * altP11 μ e f R c J S ≤
                (altP10 μ e R c J S + altP01 μ f R c J S) ^ 2 :=
              ((ih_all J.card hJ_lt hRS hef rfl
                (fun i hi => hefR' i (hJ hi))
                (fun i hi j hj hij => hdisjR' i (hJ hi) j (hJ hj) hij)
                (fun i hi => hcPos' i (hJ hi))
                heS hfS hdisjS).1 hPos_JS).1
            exact ⟨(quad_pos_lead_eval_root hp00_JS hdisc_JS).2.2 ustar hlt,
                   fun u hu => (quad_pos_lead_eval_root hp00_JS hdisc_JS).2.2 u (lt_of_lt_of_le hlt hu)⟩
          · -- `v ∉ S`: `B ⊆ S ⊆ B ∪ R a ∪ (I' \ J).biUnion R`, and `altU2Root J S ≤ altU2Root I' (B ∪ R a) ≤ altU2Root I' (insert v B ∪ R a) < ustar`!
            have hS_no_v : S ⊆ B ∪ R a ∪ (I' \ J).biUnion R := by
              intro x hx
              rcases Finset.mem_union.mp (hS hx) with hx1 | hx2
              · rcases Finset.mem_union.mp hx1 with hx1a | hx1b
                · rcases Finset.mem_insert.mp hx1a with rfl | hxB
                  · exact absurd hx hvS
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxB)
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ hx1b)
              · exact Finset.mem_union_right _ hx2
            have hS' : S ⊆ B ∪ (I \ J).biUnion R := by
              intro x hx
              rcases Finset.mem_union.mp (hS_no_v hx) with hx1 | hx2
              · rcases Finset.mem_union.mp hx1 with hx1a | hx1b
                · exact Finset.mem_union_left _ hx1a
                · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                    ⟨a, Finset.mem_sdiff.mpr ⟨ha, fun h => haI' (hJ h)⟩, hx1b⟩)
              · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx2
                exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                  ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hi).1,
                    (Finset.mem_sdiff.mp hi).2⟩, hxi⟩)
            have hp00_JS : 0 < altP00 μ R c J S :=
              hPos0 J (Finset.Subset.trans hJ (Finset.erase_subset a I)) S hBS hS'
            have hS_cap : altU2Root μ e f R c J S ≤ altU2Root μ e f R c I' (B ∪ (S ∩ R a)) := by
              have hPos_T : PosCond μ R c I' (B ∪ (S ∩ R a)) := by
                refine posCond_sub hPos0 (Finset.erase_subset a I) Finset.subset_union_left ?_
                intro x hx
                rcases Finset.mem_union.mp hx with hx1 | hx2
                · exact Finset.mem_union_left _ hx1
                · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                    ⟨a, Finset.mem_sdiff.mpr ⟨ha, haI'⟩, (Finset.mem_inter.mp hx2).2⟩)
              refine ((ih hRS hef hcard' hefR' hdisjR' hcPos'
                (B := B ∪ (S ∩ R a))
                (Finset.notMem_union.mpr ⟨heB, fun h => (hefR a ha).1 (Finset.mem_inter.mp h).2⟩)
                (Finset.notMem_union.mpr ⟨hfB, fun h => (hefR a ha).2 (Finset.mem_inter.mp h).2⟩)
                (fun i hi => Finset.disjoint_union_left.mpr
                  ⟨hdisjB' i hi,
                    Finset.disjoint_of_subset_left Finset.inter_subset_right (hdisjRa i hi)⟩)).1
                hPos_T).2.2 J hJ S (Finset.union_subset hBS Finset.inter_subset_left) ?_
              intro x hx
              rcases Finset.mem_union.mp (hS_no_v hx) with hx1 | hx2
              · rcases Finset.mem_union.mp hx1 with hx1a | hx1b
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx1a)
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hx1b⟩))
              · exact Finset.mem_union_right _ hx2
            have hS_top : altU2Root μ e f R c I' (B ∪ (S ∩ R a)) ≤
                altU2Root μ e f R c I' (B ∪ R a) := by
              have heq : (B ∪ (S ∩ R a)) ∪ (R a \ S) = B ∪ R a := by
                ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
              rw [← heq]
              exact htelescope_u2 hRS hcard' hefR' hdisjR' hcPos'
                (B' := B ∪ (S ∩ R a)) (D := R a \ S)
                (Finset.notMem_union.mpr ⟨heB, fun h => (hefR a ha).1 (Finset.mem_inter.mp h).2⟩)
                (Finset.notMem_union.mpr ⟨hfB, fun h => (hefR a ha).2 (Finset.mem_inter.mp h).2⟩)
                (fun h => (hefR a ha).1 (Finset.mem_sdiff.mp h).1)
                (fun h => (hefR a ha).2 (Finset.mem_sdiff.mp h).1)
                (fun i hi => Finset.disjoint_union_left.mpr
                  ⟨hdisjB' i hi,
                    Finset.disjoint_of_subset_left Finset.inter_subset_right (hdisjRa i hi)⟩)
                (fun i hi => Finset.disjoint_of_subset_left Finset.sdiff_subset (hdisjRa i hi))
                (fun T hT => by
                  rw [Finset.union_assoc]
                  refine posCond_sub hPos0 (Finset.erase_subset a I) Finset.subset_union_left ?_
                  intro x hx
                  rcases Finset.mem_union.mp hx with hx1 | hx2
                  · exact Finset.mem_union_left _ hx1
                  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                      ⟨a, Finset.mem_sdiff.mpr ⟨ha, haI'⟩,
                        (Finset.union_subset Finset.inter_subset_right (Finset.Subset.trans hT Finset.sdiff_subset)) hx2⟩))
            have hBRa_vBRa : altU2Root μ e f R c I' (B ∪ R a) ≤
                altU2Root μ e f R c I' (insert v B ∪ R a) := by
              have heq : insert v (B ∪ R a) = insert v B ∪ R a := by
                ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
              rw [← heq]
              exact (ih hRS hef hcard' hefR' hdisjR' hcPos'
                (B := B ∪ R a)
                (by simp [heB, (hefR a ha).1]) (by simp [hfB, (hefR a ha).2])
                (fun i hi => Finset.disjoint_union_left.mpr ⟨hdisjB' i hi, hdisjRa i hi⟩)).2
                v hev hfv (by simp [hvB, hvR a ha])
                (fun i hi => hvR i (Finset.mem_of_mem_erase hi))
                hPos_B_Ra (by rwa [heq])
            have hlt : altU2Root μ e f R c J S < ustar :=
              lt_of_le_of_lt (le_trans (le_trans hS_cap hS_top) hBRa_vBRa) hcase
            have hJ_lt : J.card < m + 1 := by have := Finset.card_le_card hJ; omega
            have heS : e ∉ S := fun h => by
              rcases Finset.mem_union.mp (hS' h) with h1 | h2
              · exact heB h1
              · obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp h2
                exact (hefR i (Finset.mem_sdiff.mp hi).1).1 hei
            have hfS : f ∉ S := fun h => by
              rcases Finset.mem_union.mp (hS' h) with h1 | h2
              · exact hfB h1
              · obtain ⟨i, hi, hfi⟩ := Finset.mem_biUnion.mp h2
                exact (hefR i (Finset.mem_sdiff.mp hi).1).2 hfi
            have hdisjS : ∀ i ∈ J, Disjoint S (R i) := fun i hi => by
              rw [Finset.disjoint_left]
              intro x hxS hxRi
              rcases Finset.mem_union.mp (hS' hxS) with hx1 | hx2
              · exact Finset.disjoint_left.mp (hdisjB i (Finset.mem_of_mem_erase (hJ hi))) hx1 hxRi
              · obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx2
                have hjne : j ≠ i := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
                exact Finset.disjoint_left.mp
                  (hdisjR j (Finset.mem_sdiff.mp hj).1 i (Finset.mem_of_mem_erase (hJ hi)) hjne) hxj hxRi
            have hPos_JS : PosCond μ R c J S :=
              posCond_sub hPos0 (Finset.Subset.trans hJ (Finset.erase_subset a I)) hBS hS'
            have hdisc_JS : 4 * altP00 μ R c J S * altP11 μ e f R c J S ≤
                (altP10 μ e R c J S + altP01 μ f R c J S) ^ 2 :=
              ((ih_all J.card hJ_lt hRS hef rfl
                (fun i hi => hefR' i (hJ hi))
                (fun i hi j hj hij => hdisjR' i (hJ hi) j (hJ hj) hij)
                (fun i hi => hcPos' i (hJ hi))
                heS hfS hdisjS).1 hPos_JS).1
            exact ⟨(quad_pos_lead_eval_root hp00_JS hdisc_JS).2.2 ustar hlt,
                   fun u hu => (quad_pos_lead_eval_root hp00_JS hdisc_JS).2.2 u (lt_of_lt_of_le hlt hu)⟩
        -- Now for every `u > ustar` with `u ≠ 0`:
        -- `spec2DiagMA μ e f u` is `IsRealStableMA` and satisfies `PosCond` on `I'` for every `T ⊆ R a`!
        have hratio_u : ∀ u : ℝ, ustar < u → u ≠ 0 →
            altQStar μ e f R c I' (insert v B ∪ R a) u * altQStar μ e f R c I' B u ≤
              altQStar μ e f R c I' (B ∪ R a) u * altQStar μ e f R c I' (insert v B) u := by
          intro u hu_gt hu_ne
          have hne_u : ∃ z₀ : Fin n → ℂ, srEvalC (spec2DiagMA μ e f u) z₀ ≠ 0 := by
            refine ⟨fun i => (indVec B i : ℂ), ?_⟩
            rw [srEvalC_ofReal]
            have hpos := (hu2_all_lt ∅ (Finset.empty_subset _) B (Finset.Subset.refl _)
              (Finset.Subset.trans (Finset.subset_insert v B)
                (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left))).2 u (le_of_lt hu_gt)
            have heq : evalAtSubset (spec2DiagMA μ e f u) B = altQStar μ e f R c ∅ B u := by
              rw [← altEval_empty (spec2DiagMA μ e f u) R c B]
              exact altEval_spec2DiagMA μ hef R c ∅ B heB hfB (by simp) (by simp) hu_ne
            dsimp only [evalAtSubset] at heq
            rw [heq]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
          have hRSu : IsRealStableMA (spec2DiagMA μ e f u) := ma_spec2Diag_stable hRS hef hu_ne hne_u
          -- Telescope `ih.1` (RR₂ for `I'`) on `spec2DiagMA μ e f u` over `D ⊆ R a`!
          suffices htel : ∀ D : Finset (Fin n), D ⊆ R a →
              altQStar μ e f R c I' (insert v B ∪ D) u * altQStar μ e f R c I' B u ≤
                altQStar μ e f R c I' (B ∪ D) u * altQStar μ e f R c I' (insert v B) u by
            exact htel (R a) (Finset.Subset.refl _)
          intro D hD
          classical
          induction D using Finset.induction with
          | empty => simp [mul_comm]
          | @insert j D' hjD' ihD =>
            have hjRa : j ∈ R a := hD (Finset.mem_insert_self j D')
            have hD'Ra : D' ⊆ R a := Finset.Subset.trans (Finset.subset_insert j D') hD
            have hj_ne_v : j ≠ v := fun h => hvR a ha (h ▸ hjRa)
            have hj_not_B : j ∉ B := Finset.disjoint_right.mp (hdisjB a ha) hjRa
            have hj_not_BD' : j ∉ B ∪ D' := by simp [hj_not_B, hjD']
            have hv_not_BD' : v ∉ B ∪ D' := by
              simp only [Finset.mem_union, not_or]
              exact ⟨hvB, fun h => hvR a ha (hD'Ra h)⟩
            have hj_not_R' : ∀ i ∈ I', j ∉ R i := fun i hi => Finset.disjoint_left.mp (hdisjRa i hi) hjRa
            have hv_not_R' : ∀ i ∈ I', v ∉ R i := fun i hi => hvR i (Finset.mem_of_mem_erase hi)
            have hPos_u : PosCond (spec2DiagMA μ e f u) R c I' (B ∪ D') := by
              intro J hJ S hBS hS
              have heS : e ∉ S := fun h => by
                rcases Finset.mem_union.mp (hS h) with h1 | h2
                · rcases Finset.mem_union.mp h1 with hB | hD'
                  · exact heB hB
                  · exact (hefR a ha).1 (hD'Ra hD')
                · obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp h2
                  exact (hefR' i (Finset.mem_sdiff.mp hi).1).1 hei
              have hfS : f ∉ S := fun h => by
                rcases Finset.mem_union.mp (hS h) with h1 | h2
                · rcases Finset.mem_union.mp h1 with hB | hD'
                  · exact hfB hB
                  · exact (hefR a ha).2 (hD'Ra hD')
                · obtain ⟨i, hi, hfi⟩ := Finset.mem_biUnion.mp h2
                  exact (hefR' i (Finset.mem_sdiff.mp hi).1).2 hfi
              rw [altEval_spec2DiagMA μ hef R c J S heS hfS
                (fun i hi => (hefR' i (hJ hi)).1) (fun i hi => (hefR' i (hJ hi)).2) hu_ne]
              refine (hu2_all_lt J hJ S (Finset.Subset.trans Finset.subset_union_left hBS) ?_).2 u (le_of_lt hu_gt)
              intro x hx
              rcases Finset.mem_union.mp (hS hx) with hx1 | hx2
              · rcases Finset.mem_union.mp hx1 with hxB | hxD'
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem hxB))
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hD'Ra hxD'))
              · exact Finset.mem_union_right _ hx2
            -- Apply `ih.1` to `(spec2DiagMA μ e f u, j, v, I', B ∪ D')`!
            have hrr2_jv := ((ih hRSu hj_ne_v hcard'
              (fun i hi => ⟨hj_not_R' i hi, hv_not_R' i hi⟩) hdisjR' hcPos'
              (B := B ∪ D') hj_not_BD' hv_not_BD'
              (fun i hi => Finset.disjoint_union_left.mpr
                ⟨hdisjB' i hi, Finset.disjoint_of_subset_left hD'Ra (hdisjRa i hi)⟩)).1 hPos_u).2.1
            -- Convert `p00 * p11 ≤ p10 * p01` to `F(jv) * F(0) ≤ F(j) * F(v)`!
            have hrr2_eq : altEval (spec2DiagMA μ e f u) R c I' (insert j (insert v (B ∪ D'))) *
                altEval (spec2DiagMA μ e f u) R c I' (B ∪ D') ≤
                altEval (spec2DiagMA μ e f u) R c I' (insert j (B ∪ D')) *
                altEval (spec2DiagMA μ e f u) R c I' (insert v (B ∪ D')) := by
              dsimp only [altP00, altP10, altP01, altP11] at hrr2_jv; linarith
            -- Rewrite `altEval (spec2DiagMA ...)` back to `altQStar`:
            have he_BD' : e ∉ B ∪ D' := Finset.notMem_union.mpr ⟨heB, fun h => (hefR a ha).1 (hD'Ra h)⟩
            have hf_BD' : f ∉ B ∪ D' := Finset.notMem_union.mpr ⟨hfB, fun h => (hefR a ha).2 (hD'Ra h)⟩
            have he_j : e ≠ j := fun h => (hefR a ha).1 (h ▸ hjRa)
            have hf_j : f ≠ j := fun h => (hefR a ha).2 (h ▸ hjRa)
            rw [altEval_spec2DiagMA μ hef R c I' _ (by simp [he_j, hev, he_BD']) (by simp [hf_j, hfv, hf_BD'])
                  (fun i hi => (hefR' i hi).1) (fun i hi => (hefR' i hi).2) hu_ne,
                altEval_spec2DiagMA μ hef R c I' _ he_BD' hf_BD'
                  (fun i hi => (hefR' i hi).1) (fun i hi => (hefR' i hi).2) hu_ne,
                altEval_spec2DiagMA μ hef R c I' _ (by simp [he_j, he_BD']) (by simp [hf_j, hf_BD'])
                  (fun i hi => (hefR' i hi).1) (fun i hi => (hefR' i hi).2) hu_ne,
                altEval_spec2DiagMA μ hef R c I' _ (by simp [hev, he_BD']) (by simp [hfv, hf_BD'])
                  (fun i hi => (hefR' i hi).1) (fun i hi => (hefR' i hi).2) hu_ne] at hrr2_eq
            have hset1 : insert j (insert v (B ∪ D')) = insert v B ∪ insert j D' := by
              ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
            have hset2 : insert j (B ∪ D') = B ∪ insert j D' := by
              ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
            have hset3 : insert v (B ∪ D') = insert v B ∪ D' := by
              ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
            rw [hset1, hset2, hset3] at hrr2_eq
            -- Combine `hrr2_eq` with `ihD hD'Ra` using positivity of `altQStar I' (B ∪ D') u`, `altQStar I' B u`, and `altQStar I' (B ∪ insert j D') u`!
            have hpos_BD' : 0 < altQStar μ e f R c I' (B ∪ D') u :=
              (hu2_all_lt I' (Finset.Subset.refl _) (B ∪ D') Finset.subset_union_left (by
                intro x hx; rcases Finset.mem_union.mp hx with hxB | hxD'
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem hxB))
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hD'Ra hxD')))).2 u (le_of_lt hu_gt)
            have hpos_B_u : 0 < altQStar μ e f R c I' B u :=
              (hu2_all_lt I' (Finset.Subset.refl _) B (Finset.Subset.refl _)
                (Finset.Subset.trans (Finset.subset_insert v B)
                  (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left))).2 u (le_of_lt hu_gt)
            have hpos_BjD' : 0 < altQStar μ e f R c I' (B ∪ insert j D') u :=
              (hu2_all_lt I' (Finset.Subset.refl _) (B ∪ insert j D') Finset.subset_union_left (by
                intro x hx; rcases Finset.mem_union.mp hx with hxB | hxD'
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem hxB))
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hD hxD')))).2 u (le_of_lt hu_gt)
            have hih := ihD hD'Ra
            have hm1 := mul_le_mul_of_nonneg_right hrr2_eq (le_of_lt hpos_B_u)
            have hm2 := mul_le_mul_of_nonneg_left hih (le_of_lt hpos_BjD')
            nlinarith only [hm1, hm2, hpos_BD']
        -- Take limit `u → ustar⁺` (avoiding `0`) by continuity of quadratic polynomials!
        have hratio_ustar :
            altQStar μ e f R c I' (insert v B ∪ R a) ustar * altQStar μ e f R c I' B ustar ≤
              altQStar μ e f R c I' (B ∪ R a) ustar * altQStar μ e f R c I' (insert v B) ustar := by
          have hcont_q : ∀ S : Finset (Fin n), Continuous (fun u : ℝ => altQStar μ e f R c I' S u) := fun S => by
            dsimp only [altQStar]
            exact (continuous_const.add (continuous_const.mul continuous_id)).add
              (continuous_const.mul (continuous_id.pow 2))
          have hL : Filter.Tendsto (fun u => altQStar μ e f R c I' (insert v B ∪ R a) u * altQStar μ e f R c I' B u)
              (nhdsWithin ustar (Set.Ioi ustar))
              (nhds (altQStar μ e f R c I' (insert v B ∪ R a) ustar * altQStar μ e f R c I' B ustar)) :=
            ((hcont_q _).mul (hcont_q _)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hR : Filter.Tendsto (fun u => altQStar μ e f R c I' (B ∪ R a) u * altQStar μ e f R c I' (insert v B) u)
              (nhdsWithin ustar (Set.Ioi ustar))
              (nhds (altQStar μ e f R c I' (B ∪ R a) ustar * altQStar μ e f R c I' (insert v B) ustar)) :=
            ((hcont_q _).mul (hcont_q _)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hev : ∀ᶠ u : ℝ in nhdsWithin ustar (Set.Ioi ustar),
              altQStar μ e f R c I' (insert v B ∪ R a) u * altQStar μ e f R c I' B u ≤
                altQStar μ e f R c I' (B ∪ R a) u * altQStar μ e f R c I' (insert v B) u := by
            have hne0 : ∀ᶠ u : ℝ in nhdsWithin ustar (Set.Ioi ustar), u ≠ 0 := by
              by_cases hu0 : ustar = 0
              · filter_upwards [self_mem_nhdsWithin] with u hu
                rw [hu0] at hu; exact ne_of_gt hu
              · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hu0)
            filter_upwards [self_mem_nhdsWithin, hne0] with u hu1 hu2
            exact hratio_u u hu1 hu2
          have : Filter.NeBot (nhdsWithin ustar (Set.Ioi ustar)) := by
            rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioi]; exact show ustar ≤ ustar from le_rfl
          exact le_of_tendsto_of_tendsto hL hR hev
        -- At `ustar`: `altQStar I B ustar = 0`, so `altQStar I' (B ∪ R a) ustar = c a * altQStar I' B ustar`!
        have hqI_zero : altQStar μ e f R c I B ustar = 0 := by
          have hp00_I : 0 < altP00 μ R c I B := hPos0 I (Finset.Subset.refl _) B (Finset.Subset.refl _) (by simp)
          exact (quad_pos_lead_eval_root hp00_I (hStep1_disc_and_u2 hRS heB hfB hdisjB hPos0).1).1
        rw [← hins, altQStar_insert μ e f R c haI' B ustar] at hqI_zero
        have hpos_B : 0 < altQStar μ e f R c I' B ustar :=
          (hu2_all_lt I' (Finset.Subset.refl _) B (Finset.Subset.refl _)
            (Finset.Subset.trans (Finset.subset_insert v B)
              (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left))).1
        rw [← hins, altQStar_insert μ e f R c haI' (insert v B) ustar]
        have hsub : altQStar μ e f R c I' (B ∪ R a) ustar = c a * altQStar μ e f R c I' B ustar := by linarith
        rw [hsub] at hratio_ustar
        nlinarith only [hratio_ustar, hpos_B]

/-! ## Part 4: Strict-Positivity Regularization & Main Theorems (All `k`, All Strongly Rayleigh) -/

/-- Single-variable positive shift `z_i ↦ z_i + ε` on multiaffine coefficients:
`shift1MA μ i ε ω = if ω i then μ ω else μ ω + ε * μ (update ω i true)`. -/
def shift1MA {n : ℕ} (μ : (Fin n → Bool) → ℝ) (i : Fin n) (ε : ℝ) : (Fin n → Bool) → ℝ :=
  fun ω => if ω i = true then μ ω else μ ω + ε * μ (Function.update ω i true)

lemma srEvalC_shift1MA {n : ℕ} (μ : (Fin n → Bool) → ℝ) (i : Fin n) (ε : ℝ) (z : Fin n → ℂ) :
    srEvalC (shift1MA μ i ε) z = srEvalC μ (Function.update z i (z i + (ε : ℂ))) := by
  have h1 := srEvalC_decomp1 (shift1MA μ i ε) i z (z i)
  rw [Function.update_eq_self] at h1
  have h2 := srEvalC_decomp1 μ i z (z i + (ε : ℂ))
  rw [h1, h2]
  have h_true : (∑ ω : Fin n → Bool, if ω i = true then
      ((shift1MA μ i ε ω : ℝ) : ℂ) * ∏ j ∈ Finset.univ.erase i, if ω j = true then z j else 1 else 0) =
      (∑ ω : Fin n → Bool, if ω i = true then
      (μ ω : ℂ) * ∏ j ∈ Finset.univ.erase i, if ω j = true then z j else 1 else 0) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs with h
    · simp [shift1MA, h]
    · rfl
  have h_false : (∑ ω : Fin n → Bool, if ω i = false then
      ((shift1MA μ i ε ω : ℝ) : ℂ) * ∏ j ∈ Finset.univ.erase i, if ω j = true then z j else 1 else 0) =
      (∑ ω : Fin n → Bool, if ω i = false then
        (μ ω : ℂ) * ∏ j ∈ Finset.univ.erase i, if ω j = true then z j else 1 else 0) +
      (ε : ℂ) * (∑ ω : Fin n → Bool, if ω i = true then
        (μ ω : ℂ) * ∏ j ∈ Finset.univ.erase i, if ω j = true then z j else 1 else 0) := by
    have hbij : (∑ ω : Fin n → Bool, if ω i = false then
        ((ε : ℂ) * (μ (Function.update ω i true) : ℂ)) *
          ∏ j ∈ Finset.univ.erase i, if ω j = true then z j else 1 else 0) =
        (ε : ℂ) * (∑ ω : Fin n → Bool, if ω i = true then
          (μ ω : ℂ) * ∏ j ∈ Finset.univ.erase i, if ω j = true then z j else 1 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun ω _ => Function.update ω i (!ω i))
        (fun _ _ => Finset.mem_univ _)
        (fun ω₁ _ ω₂ _ h => by
          ext j; by_cases hj : j = i
          · subst hj; have := congr_fun h j; simp at this; exact this
          · have := congr_fun h j; simpa [hj] using this)
        (fun τ _ => ⟨Function.update τ i (!τ i), Finset.mem_univ _, by
          ext j; by_cases hj : j = i
          · subst hj; simp
          · simp [hj]⟩)
        (fun ω _ => ?_)
      cases hωi : ω i
      · simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self, Bool.not_false]
        have hupd : Function.update ω i true = Function.update ω i true := rfl
        have hprod : (∏ j ∈ Finset.univ.erase i, if ω j = true then z j else 1) =
            ∏ j ∈ Finset.univ.erase i, if Function.update ω i true j = true then z j else 1 := by
          refine Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hprod]; ring
      · simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, Function.update_self, Bool.not_true, mul_zero]
    rw [← hbij, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    cases hωi : ω i
    · simp only [shift1MA, hωi, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_add, Complex.ofReal_mul]
      ring
    · simp only [Bool.true_eq_false, ↓reduceIte, add_zero]
  rw [h_true, h_false]; ring

lemma ma_shift1_stable {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hRS : IsRealStableMA μ)
    (i : Fin n) (ε : ℝ) : IsRealStableMA (shift1MA μ i ε) := by
  intro z hz
  rw [srEvalC_shift1MA]
  apply hRS
  intro j
  by_cases hj : j = i
  · subst hj; simp [hz j]
  · rw [Function.update_of_ne hj]; exact hz j

/-- Apply `shift1MA · i ε` sequentially for `i ∈ L`. -/
def srShiftList {n : ℕ} (μ : (Fin n → Bool) → ℝ) (L : List (Fin n)) (ε : ℝ) :
    (Fin n → Bool) → ℝ :=
  match L with
  | [] => μ
  | i :: L' => srShiftList (shift1MA μ i ε) L' ε

/-- Apply `shearMA · i ε` sequentially for `i ∈ L`. -/
def srShearList {n : ℕ} (μ : (Fin n → Bool) → ℝ) (L : List (Fin n)) (ε : ℝ) :
    (Fin n → Bool) → ℝ :=
  match L with
  | [] => μ
  | i :: L' => srShearList (shearMA μ i ε) L' ε

lemma srShiftList_stable {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hRS : IsRealStableMA μ)
    (L : List (Fin n)) (ε : ℝ) : IsRealStableMA (srShiftList μ L ε) := by
  induction L generalizing μ with
  | nil => exact hRS
  | cons i L ih => exact ih (ma_shift1_stable hRS i ε)

lemma srShearList_stable {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hRS : IsRealStableMA μ)
    (L : List (Fin n)) (ε : ℝ) : IsRealStableMA (srShearList μ L ε) := by
  induction L generalizing μ with
  | nil => exact hRS
  | cons i L ih => exact ih (ma_shear_stable hRS i ε)

lemma srShiftList_nonneg {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hnn : ∀ ω, 0 ≤ μ ω)
    (L : List (Fin n)) {ε : ℝ} (hε : 0 ≤ ε) : ∀ ω, 0 ≤ srShiftList μ L ε ω := by
  induction L generalizing μ with
  | nil => exact hnn
  | cons i L ih =>
    apply ih
    intro ω; dsimp only [shift1MA]
    split_ifs
    · exact hnn ω
    · exact add_nonneg (hnn ω) (mul_nonneg hε (hnn _))

lemma srShiftList_false_pos {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hnn : ∀ ω, 0 ≤ μ ω)
    (L : List (Fin n)) {ε : ℝ} (hε : 0 < ε)
    (hex : ∃ ω₀ : Fin n → Bool, 0 < μ ω₀ ∧ ∀ j, j ∉ L → ω₀ j = false) :
    0 < srShiftList μ L ε (fun _ => false) := by
  induction L generalizing μ with
  | nil =>
    obtain ⟨ω₀, hpos, hfalse⟩ := hex
    have hω : ω₀ = fun _ => false := by ext j; exact hfalse j (by simp)
    rwa [← hω]
  | cons i L ih =>
    apply ih (fun ω => by
      dsimp only [shift1MA]; split_ifs
      · exact hnn ω
      · exact add_nonneg (hnn ω) (mul_nonneg (le_of_lt hε) (hnn _)))
    obtain ⟨ω₀, hpos, hfalse⟩ := hex
    refine ⟨Function.update ω₀ i false, ?_, fun j hj => ?_⟩
    · dsimp only [shift1MA]
      simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte, Function.update_idem]
      cases hωi : ω₀ i
      · have h1 : Function.update ω₀ i false = ω₀ := by
          ext j; by_cases hj : j = i <;> simp [hj, hωi]
        rw [h1]
        have := mul_nonneg (le_of_lt hε) (hnn (Function.update ω₀ i true))
        linarith
      · have h2 : Function.update ω₀ i true = ω₀ := by
          ext j; by_cases hj : j = i <;> simp [hj, hωi]
        rw [h2]
        have := hnn (Function.update ω₀ i false)
        have := mul_pos hε hpos
        linarith
    · by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]
        exact hfalse j (by simp [hji, hj])

lemma srShearList_pos {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hnn : ∀ ω, 0 ≤ μ ω)
    (L : List (Fin n)) {ε : ℝ} (hε : 0 < ε)
    (hpos : ∀ ω : Fin n → Bool, (∀ j ∈ L, ω j = false) → 0 < μ ω) :
    ∀ ω : Fin n → Bool, 0 < srShearList μ L ε ω := by
  induction L generalizing μ with
  | nil => intro ω; exact hpos ω (by simp)
  | cons i L ih =>
    apply ih (fun ω => by
      dsimp only [shearMA]; split_ifs
      · exact add_nonneg (hnn ω) (mul_nonneg (le_of_lt hε) (hnn _))
      · exact hnn ω)
    intro ω hωL
    dsimp only [shearMA]
    cases hωi : ω i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hpos ω (fun j hj => by
        rcases List.mem_cons.mp hj with rfl | hjL
        · exact hωi
        · exact hωL j hjL)
    · simp only [↓reduceIte]
      have hpos' : 0 < μ (Function.update ω i false) := hpos _ (fun j hj => by
        rcases List.mem_cons.mp hj with rfl | hjL
        · simp
        · by_cases hji : j = i
          · subst hji; simp
          · rw [Function.update_of_ne hji]; exact hωL j hjL)
      have := hnn ω
      have := mul_pos hε hpos'
      linarith

lemma srShiftList_zero {n : ℕ} (μ : (Fin n → Bool) → ℝ) (L : List (Fin n)) :
    srShiftList μ L 0 = μ := by
  induction L generalizing μ with
  | nil => rfl
  | cons i L ih =>
    have h0 : shift1MA μ i 0 = μ := by
      ext ω; dsimp only [shift1MA]; split_ifs <;> simp
    dsimp only [srShiftList]; rw [h0]; exact ih μ

lemma srShearList_zero {n : ℕ} (μ : (Fin n → Bool) → ℝ) (L : List (Fin n)) :
    srShearList μ L 0 = μ := by
  induction L generalizing μ with
  | nil => rfl
  | cons i L ih =>
    have h0 : shearMA μ i 0 = μ := by
      ext ω; dsimp only [shearMA]; split_ifs <;> simp
    dsimp only [srShearList]; rw [h0]; exact ih μ

lemma srShiftList_continuous {n : ℕ} (L : List (Fin n)) (μf : ℝ → (Fin n → Bool) → ℝ)
    (hcont : ∀ ω, Continuous (fun ε => μf ε ω)) :
    ∀ ω, Continuous (fun ε => srShiftList (μf ε) L ε ω) := by
  induction L generalizing μf with
  | nil => exact hcont
  | cons i L ih =>
    apply ih (fun ε => shift1MA (μf ε) i ε)
    intro ω; dsimp only [shift1MA]
    split_ifs
    · exact hcont ω
    · exact (hcont ω).add (continuous_id.mul (hcont _))

lemma srShearList_continuous {n : ℕ} (L : List (Fin n)) (μf : ℝ → (Fin n → Bool) → ℝ)
    (hcont : ∀ ω, Continuous (fun ε => μf ε ω)) :
    ∀ ω, Continuous (fun ε => srShearList (μf ε) L ε ω) := by
  induction L generalizing μf with
  | nil => exact hcont
  | cons i L ih =>
    apply ih (fun ε => shearMA (μf ε) i ε)
    intro ω; dsimp only [shearMA]
    split_ifs
    · exact (hcont ω).add (continuous_id.mul (hcont _))
    · exact hcont ω

/-- The 4 entries `(be, bf) ∈ {false, true}²` of the `k`-block `PF₂` / lower-cutoff weighted
table for a measure `μ` on `{0, 1}^n`, probe pair `(e, f)`, blocks `R : Fin k → Finset (Fin n)`,
and lower-cutoff weights `α : Fin k → ℝ` (`α i = 0` is the hard event `|ω ∩ R i| ≥ 1`,
`α i = 1` is unconditioned). -/
def allKEntry {n k : ℕ} (μ : (Fin n → Bool) → ℝ) (e f : Fin n)
    (R : Fin k → Finset (Fin n)) (α : Fin k → ℝ) (be bf : Bool) : ℝ :=
  ∑ ω : Fin n → Bool,
    if ω e = be ∧ ω f = bf then
      μ ω * ∏ i : Fin k, (if ∃ x ∈ R i, ω x = true then 1 else α i)
    else 0

/-- Alternating inclusion-exclusion evaluation `altEval` equals the weighted product sum over
configurations supported in `S ∪ J.biUnion R`. -/
lemma altEval_eq_weighted_sum {n k : ℕ} (μ : (Fin n → Bool) → ℝ)
    (R : Fin k → Finset (Fin n)) (α : Fin k → ℝ)
    (J : Finset (Fin k))
    (hdisjR : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (R i) (R j))
    (S : Finset (Fin n)) (hdisjS : ∀ i ∈ J, Disjoint S (R i)) :
    altEval μ R (fun i => 1 - α i) J S =
      ∑ ω : Fin n → Bool,
        if ∀ x, ω x = true → x ∈ S ∪ J.biUnion R then
          μ ω * ∏ i ∈ J, (if ∃ x ∈ R i, ω x = true then 1 else α i)
        else 0 := by
  classical
  induction J using Finset.induction generalizing S with
  | empty =>
    rw [altEval_empty, evalAtSubset_eq_sum]
    refine Finset.sum_congr rfl fun ω _ => by simp
  | @insert a J' haJ' ih =>
    have hdisjR' : ∀ i ∈ J', ∀ j ∈ J', i ≠ j → Disjoint (R i) (R j) :=
      fun i hi j hj hij => hdisjR i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hdisjS' : ∀ i ∈ J', Disjoint S (R i) := fun i hi => hdisjS i (Finset.mem_insert_of_mem hi)
    have hdisjRa : ∀ i ∈ J', Disjoint (R a) (R i) := fun i hi =>
      hdisjR a (Finset.mem_insert_self a J') i (Finset.mem_insert_of_mem hi) (fun h => haJ' (h ▸ hi))
    have hdisjSRa : ∀ i ∈ J', Disjoint (S ∪ R a) (R i) := fun i hi =>
      Finset.disjoint_union_left.mpr ⟨hdisjS' i hi, hdisjRa i hi⟩
    rw [altEval_insert μ R (fun i => 1 - α i) haJ' S,
        ih hdisjR' (S ∪ R a) hdisjSRa, ih hdisjR' S hdisjS',
        Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hunion : (S ∪ R a) ∪ J'.biUnion R = S ∪ (insert a J').biUnion R := by
      ext x; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert]
      constructor
      · rintro ((hxS | hxRa) | ⟨i, hi, hxi⟩)
        · exact Or.inl hxS
        · exact Or.inr ⟨a, Or.inl rfl, hxRa⟩
        · exact Or.inr ⟨i, Or.inr hi, hxi⟩
      · rintro (hxS | ⟨i, rfl | hi, hxi⟩)
        · exact Or.inl (Or.inl hxS)
        · exact Or.inl (Or.inr hxi)
        · exact Or.inr ⟨i, hi, hxi⟩
    rw [hunion]
    by_cases hsupp : ∀ x, ω x = true → x ∈ S ∪ (insert a J').biUnion R
    · rw [if_pos hsupp, if_pos hsupp, Finset.prod_insert haJ']
      by_cases hhit : ∃ x ∈ R a, ω x = true
      · have hnot : ¬(∀ x, ω x = true → x ∈ S ∪ J'.biUnion R) := by
          intro hall
          obtain ⟨x, hxRa, hωx⟩ := hhit
          rcases Finset.mem_union.mp (hall x hωx) with hxS | hxU
          · exact Finset.disjoint_left.mp (hdisjS a (Finset.mem_insert_self a J')) hxS hxRa
          · obtain ⟨j, hjJ', hxj⟩ := Finset.mem_biUnion.mp hxU
            exact Finset.disjoint_left.mp (hdisjRa j hjJ') hxRa hxj
        rw [if_neg hnot, if_pos hhit]; ring
      · have hsub : ∀ x, ω x = true → x ∈ S ∪ J'.biUnion R := by
          intro x hωx
          rcases Finset.mem_union.mp (hsupp x hωx) with hxS | hxU
          · exact Finset.mem_union_left _ hxS
          · obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxU
            rcases Finset.mem_insert.mp hj with rfl | hjJ'
            · exact absurd ⟨x, hxj, hωx⟩ hhit
            · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hjJ', hxj⟩)
        rw [if_pos hsub, if_neg hhit]; ring
    · have hnot : ¬(∀ x, ω x = true → x ∈ S ∪ J'.biUnion R) := fun hall =>
        hsupp (fun x hωx => by
          rcases Finset.mem_union.mp (hall x hωx) with hxS | hxU
          · exact Finset.mem_union_left _ hxS
          · obtain ⟨j, hjJ', hxj⟩ := Finset.mem_biUnion.mp hxU
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_insert_of_mem hjJ', hxj⟩))
      rw [if_neg hsupp, if_neg hsupp, if_neg hnot]; ring

private lemma continuous_finset_sum' {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod' {α β ι : Type*} [TopologicalSpace α] [CommMonoid β]
    [TopologicalSpace β] [ContinuousMul β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∏ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **MAIN THEOREM — All-`k` Soft Lower-Cutoff `RR₂` Cube for ALL Strongly Rayleigh Measures**:
For EVERY `n k : ℕ`, EVERY Strongly Rayleigh measure `μ : (Fin n → Bool) → ℝ` (homogeneous or
non-homogeneous, determinantal or non-determinantal), EVERY distinct probe pair `e ≠ f`, EVERY
family of `k` pairwise-disjoint blocks `R : Fin k → Finset (Fin n)` disjoint from `{e, f}`, and
EVERY soft lower-cutoff parameter vector `α : Fin k → ℝ` in `[0, 1]^k` (weighting `|ω ∩ R i| = 0`
by `α i` and `|ω ∩ R i| ≥ 1` by `1`, i.e., a 2-level soft lower-cutoff weight rather than an
arbitrary log-concave weight sequence on `|ω ∩ R i|`):
`allKEntry μ e f R α false false * allKEntry μ e f R α true true ≤ allKEntry μ e f R α true false * allKEntry μ e f R α false true`. -/
theorem stronglyRayleigh_all_k_soft_lower_cutoff_rr2 {n k : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ) {e f : Fin n} (hef : e ≠ f)
    {R : Fin k → Finset (Fin n)}
    (hdisjR : ∀ i j : Fin k, i ≠ j → Disjoint (R i) (R j))
    (hefR : ∀ i : Fin k, e ∉ R i ∧ f ∉ R i)
    {α : Fin k → ℝ} (hα : ∀ i : Fin k, 0 ≤ α i ∧ α i ≤ 1) :
    allKEntry μ e f R α false false * allKEntry μ e f R α true true ≤
      allKEntry μ e f R α true false * allKEntry μ e f R α false true := by
  classical
  -- Regularize `μ` to strictly positive real-stable `μ_ε` and `α` to interior `α_ε ∈ (0, 1)^k`!
  let L : List (Fin n) := List.finRange n
  let μ_eps (ε : ℝ) : (Fin n → Bool) → ℝ := srShearList (srShiftList μ L ε) L ε
  let α_eps (ε : ℝ) (i : Fin k) : ℝ := (1 - ε) * α i + ε / 2
  have hRS0 : IsRealStableMA μ := isRealStableMA_of_isStronglyRayleigh hSR
  -- For every `ε ∈ (0, 1)`, prove the inequality for `(μ_eps ε, α_eps ε)` via `all_k_sr_induction k`!
  have h_eps : ∀ ε : ℝ, 0 < ε → ε < 1 →
      allKEntry (μ_eps ε) e f R (α_eps ε) false false *
        allKEntry (μ_eps ε) e f R (α_eps ε) true true ≤
      allKEntry (μ_eps ε) e f R (α_eps ε) true false *
        allKEntry (μ_eps ε) e f R (α_eps ε) false true := by
    intro ε hε0 hε1
    have hRS_ε : IsRealStableMA (μ_eps ε) :=
      srShearList_stable (srShiftList_stable hRS0 L ε) L ε
    have hpos_ε : ∀ ω : Fin n → Bool, 0 < μ_eps ε ω := by
      have hnn1 : ∀ ω, 0 ≤ srShiftList μ L ε ω := srShiftList_nonneg hSR.1 L (le_of_lt hε0)
      have hfalse_pos : 0 < srShiftList μ L ε (fun _ => false) := by
        have hex : ∃ ω₀ : Fin n → Bool, 0 < μ ω₀ := by
          by_contra hall; push Not at hall
          have h0 : ∀ ω, μ ω = 0 := fun ω => le_antisymm (hall ω) (hSR.1 ω)
          have hne := hSR.2 (fun _ => 1) (fun _ => Or.inr ⟨by simp, by simp⟩)
          exact hne (by simp [h0])
        obtain ⟨ω₀, hω₀⟩ := hex
        exact srShiftList_false_pos hSR.1 L hε0 ⟨ω₀, hω₀, fun j hj => absurd (List.mem_finRange j) hj⟩
      exact srShearList_pos hnn1 L hε0 fun ω hωL => by
        have hω : ω = fun _ => false := by ext j; exact hωL j (List.mem_finRange j)
        rwa [hω]
    have hα_int : ∀ i : Fin k, 0 < α_eps ε i ∧ α_eps ε i < 1 := fun i => by
      dsimp only [α_eps]; have := (hα i).1; have := (hα i).2; constructor <;> nlinarith
    set c : Fin k → ℝ := fun i => 1 - α_eps ε i
    have hc_pos : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 < c i := fun i _ => by
      dsimp only [c]; linarith [(hα_int i).2]
    set B : Finset (Fin n) := Finset.univ \ ({e, f} ∪ (Finset.univ : Finset (Fin k)).biUnion R)
    have heB : e ∉ B := by simp [B]
    have hfB : f ∉ B := by simp [B]
    have hdisjB : ∀ i ∈ (Finset.univ : Finset (Fin k)), Disjoint B (R i) := fun i _ => by
      rw [Finset.disjoint_left]
      intro x hxB hxRi
      have hnot := (Finset.mem_sdiff.mp hxB).2
      exact hnot (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxRi⟩))
    have hPos : PosCond (μ_eps ε) R c Finset.univ B := by
      intro J _ S _ hS
      have hdisjS : ∀ i ∈ J, Disjoint S (R i) := fun i hi => by
        rw [Finset.disjoint_left]
        intro x hxS hxRi
        rcases Finset.mem_union.mp (hS hxS) with hxB | hxU
        · exact Finset.disjoint_left.mp (hdisjB i (Finset.mem_univ i)) hxB hxRi
        · obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxU
          have hji : j ≠ i := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
          exact Finset.disjoint_left.mp (hdisjR j i hji) hxj hxRi
      rw [altEval_eq_weighted_sum (μ_eps ε) R (α_eps ε) J (fun i _ j _ hij => hdisjR i j hij) S hdisjS]
      refine Finset.sum_pos' (fun ω _ => ?_) ⟨fun _ => false, Finset.mem_univ _, ?_⟩
      · split_ifs
        · exact mul_nonneg (le_of_lt (hpos_ε ω)) (Finset.prod_nonneg fun i _ => by
            split_ifs
            · exact zero_le_one
            · exact le_of_lt (hα_int i).1)
        · exact le_rfl
      · rw [if_pos (fun x hx => by simp at hx)]
        exact mul_pos (hpos_ε _) (Finset.prod_pos fun i _ => by
          simp only [Bool.false_eq_true, and_false, exists_false, ↓reduceIte]
          exact (hα_int i).1)
    have hrr2 := ((all_k_sr_induction k hRS_ε hef (R := R) (c := c) (I := Finset.univ)
      (by simp) (fun i _ => hefR i) (fun i _ j _ hij => hdisjR i j hij) hc_pos
      heB hfB hdisjB).1 hPos).2.1
    -- Identify `altP00, altP10, altP01, altP11` with `allKEntry`!
    have hB_union : B ∪ (Finset.univ : Finset (Fin k)).biUnion R = Finset.univ \ {e, f} := by
      ext x; simp only [B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion]
      constructor
      · rintro (h | ⟨i, hxi⟩)
        · exact fun h' => h (Or.inl h')
        · rintro (rfl | rfl)
          · exact (hefR i).1 hxi
          · exact (hefR i).2 hxi
      · intro hnot
        by_cases hU : ∃ i, x ∈ R i
        · exact Or.inr hU
        · exact Or.inl (not_or.mpr ⟨hnot, hU⟩)
    have hdisj_eB : ∀ i ∈ (Finset.univ : Finset (Fin k)), Disjoint (insert e B) (R i) := fun i hi =>
      Finset.disjoint_insert_left.mpr ⟨(hefR i).1, hdisjB i hi⟩
    have hdisj_fB : ∀ i ∈ (Finset.univ : Finset (Fin k)), Disjoint (insert f B) (R i) := fun i hi =>
      Finset.disjoint_insert_left.mpr ⟨(hefR i).2, hdisjB i hi⟩
    have hdisj_efB : ∀ i ∈ (Finset.univ : Finset (Fin k)), Disjoint (insert e (insert f B)) (R i) :=
      fun i hi => Finset.disjoint_insert_left.mpr ⟨(hefR i).1, hdisj_fB i hi⟩
    have hval_00 : altP00 (μ_eps ε) R c Finset.univ B =
        allKEntry (μ_eps ε) e f R (α_eps ε) false false := by
      dsimp only [altP00, allKEntry]
      rw [altEval_eq_weighted_sum (μ_eps ε) R (α_eps ε) Finset.univ
        (fun i _ j _ hij => hdisjR i j hij) B hdisjB, hB_union]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hiff : (∀ x, ω x = true → x ∈ (Finset.univ : Finset (Fin n)) \ {e, f}) ↔
          (ω e = false ∧ ω f = false) := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        constructor
        · intro h; constructor
          · cases hwe : ω e <;> [rfl; exact absurd rfl (h e hwe).1]
          · cases hwf : ω f <;> [rfl; exact absurd rfl (h f hwf).2]
        · rintro ⟨hwe, hwf⟩ x hωx
          exact ⟨fun h => by subst h; simp [hwe] at hωx, fun h => by subst h; simp [hwf] at hωx⟩
      simp only [hiff]
    have hval_10 : altP10 (μ_eps ε) e R c Finset.univ B =
        allKEntry (μ_eps ε) e f R (α_eps ε) true false := by
      dsimp only [altP10, allKEntry]
      rw [altEval_eq_weighted_sum (μ_eps ε) R (α_eps ε) Finset.univ
            (fun i _ j _ hij => hdisjR i j hij) (insert e B) hdisj_eB,
          altEval_eq_weighted_sum (μ_eps ε) R (α_eps ε) Finset.univ
            (fun i _ j _ hij => hdisjR i j hij) B hdisjB,
          Finset.insert_union, hB_union, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hiff1 : (∀ x, ω x = true → x ∈ insert e ((Finset.univ : Finset (Fin n)) \ {e, f})) ↔
          ω f = false := by
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_singleton, not_or]
        constructor
        · intro h; cases hwf : ω f
          · rfl
          · rcases h f hwf with hfe | ⟨_, hff⟩
            · exact absurd hfe.symm hef
            · exact absurd rfl hff
        · intro hwf x hωx
          by_cases hxe : x = e
          · exact Or.inl hxe
          · exact Or.inr ⟨hxe, fun hxf => by subst hxf; simp [hwf] at hωx⟩
      have hiff0 : (∀ x, ω x = true → x ∈ (Finset.univ : Finset (Fin n)) \ {e, f}) ↔
          (ω e = false ∧ ω f = false) := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        constructor
        · intro h; constructor
          · cases hwe : ω e <;> [rfl; exact absurd rfl (h e hwe).1]
          · cases hwf : ω f <;> [rfl; exact absurd rfl (h f hwf).2]
        · rintro ⟨hwe, hwf⟩ x hωx
          exact ⟨fun h => by subst h; simp [hwe] at hωx, fun h => by subst h; simp [hwf] at hωx⟩
      simp only [hiff1, hiff0]
      cases ω e <;> cases ω f <;> simp
    have hval_01 : altP01 (μ_eps ε) f R c Finset.univ B =
        allKEntry (μ_eps ε) e f R (α_eps ε) false true := by
      dsimp only [altP01, allKEntry]
      rw [altEval_eq_weighted_sum (μ_eps ε) R (α_eps ε) Finset.univ
            (fun i _ j _ hij => hdisjR i j hij) (insert f B) hdisj_fB,
          altEval_eq_weighted_sum (μ_eps ε) R (α_eps ε) Finset.univ
            (fun i _ j _ hij => hdisjR i j hij) B hdisjB,
          Finset.insert_union, hB_union, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hiff1 : (∀ x, ω x = true → x ∈ insert f ((Finset.univ : Finset (Fin n)) \ {e, f})) ↔
          ω e = false := by
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_singleton, not_or]
        constructor
        · intro h; cases hwe : ω e
          · rfl
          · rcases h e hwe with hef' | ⟨hee, _⟩
            · exact absurd hef' hef
            · exact absurd rfl hee
        · intro hwe x hωx
          by_cases hxf : x = f
          · exact Or.inl hxf
          · exact Or.inr ⟨fun hxe => by subst hxe; simp [hwe] at hωx, hxf⟩
      have hiff0 : (∀ x, ω x = true → x ∈ (Finset.univ : Finset (Fin n)) \ {e, f}) ↔
          (ω e = false ∧ ω f = false) := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        constructor
        · intro h; constructor
          · cases hwe : ω e <;> [rfl; exact absurd rfl (h e hwe).1]
          · cases hwf : ω f <;> [rfl; exact absurd rfl (h f hwf).2]
        · rintro ⟨hwe, hwf⟩ x hωx
          exact ⟨fun h => by subst h; simp [hwe] at hωx, fun h => by subst h; simp [hwf] at hωx⟩
      simp only [hiff1, hiff0]
      cases ω e <;> cases ω f <;> simp
    have hval_11 : altP11 (μ_eps ε) e f R c Finset.univ B =
        allKEntry (μ_eps ε) e f R (α_eps ε) true true := by
      dsimp only [altP11, allKEntry]
      rw [altEval_eq_weighted_sum (μ_eps ε) R (α_eps ε) Finset.univ
            (fun i _ j _ hij => hdisjR i j hij) (insert e (insert f B)) hdisj_efB,
          altEval_eq_weighted_sum (μ_eps ε) R (α_eps ε) Finset.univ
            (fun i _ j _ hij => hdisjR i j hij) (insert e B) hdisj_eB,
          altEval_eq_weighted_sum (μ_eps ε) R (α_eps ε) Finset.univ
            (fun i _ j _ hij => hdisjR i j hij) (insert f B) hdisj_fB,
          altEval_eq_weighted_sum (μ_eps ε) R (α_eps ε) Finset.univ
            (fun i _ j _ hij => hdisjR i j hij) B hdisjB,
          Finset.insert_union, Finset.insert_union, Finset.insert_union, hB_union,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hall_ef : insert e (insert f ((Finset.univ : Finset (Fin n)) \ {e, f})) = Finset.univ := by
        ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_singleton, not_or]; tauto
      rw [hall_ef]
      have hiff_e : (∀ x, ω x = true → x ∈ insert e ((Finset.univ : Finset (Fin n)) \ {e, f})) ↔
          ω f = false := by
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_singleton, not_or]
        constructor
        · intro h; cases hwf : ω f
          · rfl
          · rcases h f hwf with hfe | ⟨_, hff⟩
            · exact absurd hfe.symm hef
            · exact absurd rfl hff
        · intro hwf x hωx
          by_cases hxe : x = e
          · exact Or.inl hxe
          · exact Or.inr ⟨hxe, fun hxf => by subst hxf; simp [hwf] at hωx⟩
      have hiff_f : (∀ x, ω x = true → x ∈ insert f ((Finset.univ : Finset (Fin n)) \ {e, f})) ↔
          ω e = false := by
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_singleton, not_or]
        constructor
        · intro h; cases hwe : ω e
          · rfl
          · rcases h e hwe with hef' | ⟨hee, _⟩
            · exact absurd hef' hef
            · exact absurd rfl hee
        · intro hwe x hωx
          by_cases hxf : x = f
          · exact Or.inl hxf
          · exact Or.inr ⟨fun hxe => by subst hxe; simp [hwe] at hωx, hxf⟩
      have hiff_0 : (∀ x, ω x = true → x ∈ (Finset.univ : Finset (Fin n)) \ {e, f}) ↔
          (ω e = false ∧ ω f = false) := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        constructor
        · intro h; constructor
          · cases hwe : ω e <;> [rfl; exact absurd rfl (h e hwe).1]
          · cases hwf : ω f <;> [rfl; exact absurd rfl (h f hwf).2]
        · rintro ⟨hwe, hwf⟩ x hωx
          exact ⟨fun h => by subst h; simp [hwe] at hωx, fun h => by subst h; simp [hwf] at hωx⟩
      simp only [Finset.mem_univ, implies_true, ↓reduceIte, hiff_e, hiff_f, hiff_0]
      cases ω e <;> cases ω f <;> simp
    rw [hval_00, hval_10, hval_01, hval_11] at hrr2
    exact hrr2
  -- Take the limit `ε → 0⁺` by continuity!
  have hcont_μ : ∀ ω, Continuous (fun ε => μ_eps ε ω) :=
    srShearList_continuous L (fun ε => srShiftList μ L ε)
      (srShiftList_continuous L (fun _ => μ) (fun _ => continuous_const))
  have hcont_entry : ∀ be bf : Bool, Continuous (fun ε => allKEntry (μ_eps ε) e f R (α_eps ε) be bf) := by
    intro be bf
    dsimp only [allKEntry]
    refine continuous_finset_sum' (Finset.univ : Finset (Fin n → Bool)) _ fun ω _ => ?_
    split_ifs
    · refine (hcont_μ ω).mul (continuous_finset_prod' (Finset.univ : Finset (Fin k)) _ fun i _ => ?_)
      split_ifs
      · exact continuous_const
      · dsimp only [α_eps]
        exact ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.div_const 2)
    · exact continuous_const
  have hnebot : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, zero_le_one⟩
  have hev : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioo 0 1),
      allKEntry (μ_eps ε) e f R (α_eps ε) false false *
        allKEntry (μ_eps ε) e f R (α_eps ε) true true ≤
      allKEntry (μ_eps ε) e f R (α_eps ε) true false *
        allKEntry (μ_eps ε) e f R (α_eps ε) false true := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact h_eps ε hε.1 hε.2
  have hlim := le_of_tendsto_of_tendsto
    (((hcont_entry false false).mul (hcont_entry true true)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (((hcont_entry true false).mul (hcont_entry false true)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    hev
  have hμ0 : μ_eps 0 = μ := by
    dsimp only [μ_eps]; rw [srShiftList_zero, srShearList_zero]
  have hα0 : α_eps 0 = α := by
    ext i; dsimp only [α_eps]; ring
  dsimp only [Pi.mul_apply] at hlim
  rw [hμ0, hα0] at hlim
  exact hlim

/-- **COROLLARY — GOLDMAN'S CONJECTURE FOR ALL `k` BLOCKS AND ALL STRONGLY RAYLEIGH MEASURES**:
For EVERY `n k : ℕ`, EVERY Strongly Rayleigh measure `μ : (Fin n → Bool) → ℝ` (homogeneous or
non-homogeneous, determinantal or non-determinantal), EVERY distinct `e ≠ f`, and EVERY `k`
pairwise-disjoint blocks `R : Fin k → Finset (Fin n)` disjoint from `{e, f}` (with arbitrary
unconstrained background elements outside `{e, f} ∪ ⋃ i, R i`), conditioning on the `k`
simultaneous non-Pólya–Schur lower-cutoff events `∀ i : Fin k, |ω ∩ R i| ≥ 1` preserves negative
correlation between `e` and `f`.

(Taking complements `ω ↦ !ω`, which preserves the Strongly Rayleigh property, this is identically
Goldman's Conjecture for any `k` upper-cutoff events `∀ i, ¬(R i ⊆ ω)` — proved here for ALL
Strongly Rayleigh measures, strictly generalizing Goldman's conjecture for determinantal point
processes.) -/
theorem stronglyRayleigh_goldman_conjecture_all_k {n k : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ) {e f : Fin n} (hef : e ≠ f)
    {R : Fin k → Finset (Fin n)}
    (hdisjR : ∀ i j : Fin k, i ≠ j → Disjoint (R i) (R j))
    (hefR : ∀ i : Fin k, e ∉ R i ∧ f ∉ R i) :
    allKEntry μ e f R (fun _ => 0) false false * allKEntry μ e f R (fun _ => 0) true true ≤
      allKEntry μ e f R (fun _ => 0) true false * allKEntry μ e f R (fun _ => 0) false true :=
  stronglyRayleigh_all_k_soft_lower_cutoff_rr2 hSR hef hdisjR hefR (fun _ => ⟨le_rfl, zero_le_one⟩)

end IntervalUrns.StronglyRayleighGoldmanAllK
