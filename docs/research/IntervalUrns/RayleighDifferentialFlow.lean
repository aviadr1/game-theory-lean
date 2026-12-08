import research.IntervalUrns.RayleighLoewnerFunctor

/-!
# The Differential Rayleigh-Variance Contraction Law, Infinitesimal Loewner Flow, and Sharp Third-Cumulant Inequality

This module establishes the **infinitesimal (differential) form** of the Rayleigh-variance
contraction inequality (`MobiusRayleighContraction.lean`, PR #188) and derives a **brand-new,
sharp, $S_3$-symmetric third-cumulant inequality** valid for **EVERY Strongly Rayleigh
probability measure** on `{0, 1}^n` (zero determinantal or matroidal assumptions!).

## Main Results

1. **Differential Rayleigh-Variance Contraction (`stronglyRayleigh_differential_contraction`)**:
   For every 3-variable real-stable multiaffine polynomial
   `M(x, y, t) = a(t) + x u(t) + y v(t) + x y w(t)` and every `t₀ ∈ ℝ` with `a(t₀) > 0`:
   `(r'(t₀))² ≤ 4 · r(t₀) · μ_x'(t₀) · μ_y'(t₀)`, with `μ_x'(t₀) ≤ 0` and `μ_y'(t₀) ≤ 0`,
   where `μ_x = u/a`, `μ_y = v/a`, `r = μ_x μ_y - w/a ≥ 0`.
   This holds **unconditionally** for both `r(t₀) > 0` and `r(t₀) = 0`!
2. **Infinitesimal Loewner-Antitone Flow (`rayleighMat_deriv_neg_isPSD2`)**:
   Whenever `a(t₀) > 0` and `r(t₀) > 0`, the negative tangent matrix `-ℛ'_M(t₀)` lies in
   the `2 × 2` PSD cone `IsPSD2`.
3. **Differential Covariance-Sensitivity Law (`stronglyRayleigh_cov_sensitivity_bound`)**:
   Applying `shift_one_realStable3`, for every `t₀` with `Z(t₀) = (a + u + v + w)(t₀) > 0`:
   `(c'(t₀))² ≤ 4 · (-c(t₀)) · (-p_x'(t₀)) · (-p_y'(t₀))`,
   where `p_x(t) = ℙ_t(e)`, `p_y(t) = ℙ_t(f)`, and `c(t) = Cov_t(X_e, X_f) ≤ 0`.
4. **Sharp Third-Cumulant Inequality for ALL Strongly Rayleigh Distributions**
   (`stronglyRayleigh_third_cumulant_bound`, `stronglyRayleigh_three_point_cumulant_bound`,
    `stronglyRayleigh_block_count_cumulant_bound`):
   For EVERY Strongly Rayleigh probability measure `μ` on `{0, 1}^n`, EVERY distinct `e, f`,
   and EVERY nonnegative linear statistic `L(T) = ∑_{i ∉ {e, f}} c_i X_i` (`c_i ≥ 0`):
   `κ₃(X_e, X_f, L)² ≤ 4 · (-Cov(X_e, X_f)) · (-Cov(X_e, L)) · (-Cov(X_f, L))`.
   In particular, for ANY three pairwise distinct elements `e, f, g ∈ [n]`:
   `κ₃(X_e, X_f, X_g)² ≤ 4 · (-Cov(X_e, X_f)) · (-Cov(X_e, X_g)) · (-Cov(X_f, X_g))`!
5. **Exact Sharpness of the Constant `4`** (`uniform_1_of_3_third_cumulant_sharp`):
   On the uniform 1-out-of-3 distribution (rank-1 DPP / spanning tree of `K₃`),
   `κ₃ = 2/27`, `Cov = -1/9`, and `κ₃² = 4/729 = 4 · (-Cov)³` — exact equality!
-/

open scoped BigOperators Topology

namespace IntervalUrns.RayleighDifferentialFlow

open IntervalUrns.MobiusRayleighContraction
open IntervalUrns.StronglyRayleighApplications
open IntervalUrns.RayleighLoewnerFunctor

/-! ### 1. Differential Rayleigh-Variance Contraction & Infinitesimal Loewner Flow -/

/-- Helper: if `f` has derivative `d` at `t₀` and `f t ≤ f t₀` for all `t ∈ (t₀, t₀ + δ]`,
then `d ≤ 0`. -/
private lemma hasDerivAt_nonpos_of_le_on_Ioc {f : ℝ → ℝ} {t₀ d δ : ℝ} (hδ : 0 < δ)
    (hf : HasDerivAt f d t₀) (hle : ∀ t ∈ Set.Ioc t₀ (t₀ + δ), f t ≤ f t₀) :
    d ≤ 0 := by
  have htend : Filter.Tendsto (fun t => (f t - f t₀) / (t - t₀)) (nhdsWithin t₀ (Set.Ioi t₀)) (nhds d) := by
    have h1 := hf.tendsto_slope_zero_right
    have h2 : Filter.Tendsto (fun t : ℝ => t - t₀) (nhdsWithin t₀ (Set.Ioi t₀)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using ((continuous_sub_right t₀).tendsto t₀).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Set.mem_Ioi.mpr (sub_pos.mpr (Set.mem_Ioi.mp ht))
    have hcomp := h1.comp h2
    refine hcomp.congr fun t => ?_
    simp only [Function.comp_apply, smul_eq_mul, add_sub_cancel, div_eq_inv_mul]
  have hev : ∀ᶠ t in nhdsWithin t₀ (Set.Ioi t₀), (f t - f t₀) / (t - t₀) ≤ 0 := by
    have hmem : Set.Ioo t₀ (t₀ + δ) ∈ nhdsWithin t₀ (Set.Ioi t₀) :=
      Ioo_mem_nhdsGT (by linarith)
    filter_upwards [hmem] with t ⟨ht1, ht2⟩
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle t ⟨ht1, le_of_lt ht2⟩))
      (sub_nonneg.mpr (le_of_lt ht1))
  exact le_of_tendsto htend hev

/-- Helper: `HasDerivAt` for `t ↦ (p.eval t) / (q.eval t)` when `q.eval t₀ ≠ 0`. -/
private lemma hasDerivAt_poly_div (p q : Polynomial ℝ) {t₀ : ℝ} (hq : q.eval t₀ ≠ 0) :
    HasDerivAt (fun t => p.eval t / q.eval t)
      ((p.derivative.eval t₀ * q.eval t₀ - p.eval t₀ * q.derivative.eval t₀) / (q.eval t₀) ^ 2) t₀ :=
  (p.hasDerivAt t₀).div (q.hasDerivAt t₀) hq

/-- **Differential Rayleigh-Variance Contraction Inequality**:
For EVERY 3-variable real-stable multiaffine polynomial `M(x, y, t) = a(t) + x u(t) + y v(t) + x y w(t)`
and EVERY `t₀ : ℝ` with `a(t₀) > 0`, letting `μ_x = u/a`, `μ_y = v/a`, `r = μ_x μ_y - w/a`:
- `0 ≤ r(t₀)`,
- `deriv μ_x t₀ ≤ 0` and `deriv μ_y t₀ ≤ 0`,
- `(deriv r t₀)² ≤ 4 · r(t₀) · (deriv μ_x t₀) · (deriv μ_y t₀)`.

This holds unconditionally, including on the boundary `r(t₀) = 0`! -/
theorem stronglyRayleigh_differential_contraction {a u v w : Polynomial ℝ}
    (hRS : IsRealStable3Multiaffine a u v w) {t₀ : ℝ} (ha0 : 0 < a.eval t₀) :
    let μx : ℝ → ℝ := fun t => u.eval t / a.eval t
    let μy : ℝ → ℝ := fun t => v.eval t / a.eval t
    let r : ℝ → ℝ := fun t => μx t * μy t - w.eval t / a.eval t
    0 ≤ r t₀ ∧ deriv μx t₀ ≤ 0 ∧ deriv μy t₀ ≤ 0 ∧
    (deriv r t₀) ^ 2 ≤ 4 * r t₀ * deriv μx t₀ * deriv μy t₀ := by
  intro μx μy r
  -- Continuity of `a.eval` gives a neighborhood `(t₀ - δ, t₀ + δ)` where `a > 0`
  have hcont_a : Continuous (fun t => a.eval t) := a.continuous
  have hev_pos : ∀ᶠ t in nhds t₀, 0 < a.eval t :=
    hcont_a.continuousAt.eventually (Ioi_mem_nhds ha0)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev_pos
  have ha_nbhd : ∀ t ∈ Set.Icc (t₀ - δ / 2) (t₀ + δ / 2), 0 < a.eval t := by
    intro t ⟨ht1, ht2⟩
    apply hball
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  -- Derivatives of `μx`, `μy`, `w/a`, and `r` at `t₀`
  have hμx_d : HasDerivAt μx (deriv μx t₀) t₀ := by
    have h := hasDerivAt_poly_div u a (ne_of_gt ha0)
    rwa [h.deriv]
  have hμy_d : HasDerivAt μy (deriv μy t₀) t₀ := by
    have h := hasDerivAt_poly_div v a (ne_of_gt ha0)
    rwa [h.deriv]
  have hwa_d : HasDerivAt (fun t => w.eval t / a.eval t)
      (deriv (fun t => w.eval t / a.eval t) t₀) t₀ := by
    have h := hasDerivAt_poly_div w a (ne_of_gt ha0)
    rwa [h.deriv]
  have hr_d : HasDerivAt r (deriv r t₀) t₀ := by
    have h : HasDerivAt r _ t₀ := (hμx_d.mul hμy_d).sub hwa_d
    rwa [h.deriv]
  -- Contraction on `[t₀, t]` for all `t ∈ (t₀, t₀ + δ/2]`
  have hcon_right : ∀ t ∈ Set.Ioc t₀ (t₀ + δ / 2),
      μx t ≤ μx t₀ ∧ μy t ≤ μy t₀ ∧ 0 ≤ r t₀ ∧ 0 ≤ r t ∧
      (Real.sqrt (r t₀) - Real.sqrt (r t)) ^ 2 ≤ (μx t₀ - μx t) * (μy t₀ - μy t) := by
    intro t ⟨ht1, ht2⟩
    have h := stronglyRayleigh_contraction_on_interval hRS ht1 (fun s ⟨hs1, hs2⟩ =>
      ha_nbhd s ⟨by linarith, by linarith⟩)
    exact h
  have hr0_nn : 0 ≤ r t₀ := (hcon_right (t₀ + δ / 2) ⟨by linarith, le_rfl⟩).2.2.1
  have hdμx_le : deriv μx t₀ ≤ 0 :=
    hasDerivAt_nonpos_of_le_on_Ioc (half_pos hδ_pos) hμx_d
      (fun t ht => (hcon_right t ht).1)
  have hdμy_le : deriv μy t₀ ≤ 0 :=
    hasDerivAt_nonpos_of_le_on_Ioc (half_pos hδ_pos) hμy_d
      (fun t ht => (hcon_right t ht).2.1)
  refine ⟨hr0_nn, hdμx_le, hdμy_le, ?_⟩
  -- Case split on `r t₀ = 0` vs `0 < r t₀`
  rcases eq_or_lt_of_le hr0_nn with hr0_eq | hr0_pos
  · -- When `r t₀ = 0`, `r ≥ 0` on `[t₀ - δ/2, t₀ + δ/2]` so `t₀` is a local minimum, hence `r'(t₀) = 0`!
    have hr_nn_nbhd : ∀ t ∈ Set.Ioo (t₀ - δ / 2) (t₀ + δ / 2), 0 ≤ r t := by
      intro t ⟨ht1, ht2⟩
      by_cases hlt : t < t₀
      · have h := stronglyRayleigh_contraction_on_interval hRS hlt (fun s ⟨hs1, hs2⟩ =>
          ha_nbhd s ⟨by linarith, by linarith⟩)
        exact h.2.2.1
      · push Not at hlt
        rcases eq_or_lt_of_le hlt with rfl | hgt
        · exact hr0_nn
        · exact (hcon_right t ⟨hgt, le_of_lt ht2⟩).2.2.2.1
    have hmin : IsLocalMin r t₀ := by
      have hmem : Set.Ioo (t₀ - δ / 2) (t₀ + δ / 2) ∈ nhds t₀ :=
        Ioo_mem_nhds (by linarith) (by linarith)
      filter_upwards [hmem] with t ht
      rw [← hr0_eq]
      exact hr_nn_nbhd t ht
    have hdr0 : deriv r t₀ = 0 := hmin.hasDerivAt_eq_zero hr_d
    rw [hdr0, ← hr0_eq]; norm_num
  · -- When `0 < r t₀`, divide `(√r(t) - √r(t₀))² ≤ (μx(t) - μx(t₀))(μy(t) - μy(t₀))` by `(t - t₀)²`
    -- and take the right-hand limit as `t → t₀⁺`!
    have hsqrt_d : HasDerivAt (fun t => Real.sqrt (r t))
        (deriv r t₀ / (2 * Real.sqrt (r t₀))) t₀ := by
      have h := hr_d.sqrt (ne_of_gt hr0_pos)
      exact h
    -- Helper: right-hand slope limit for any `HasDerivAt g dg t₀`
    have hslope : ∀ (g : ℝ → ℝ) (dg : ℝ), HasDerivAt g dg t₀ →
        Filter.Tendsto (fun t => (g t - g t₀) / (t - t₀)) (nhdsWithin t₀ (Set.Ioi t₀)) (nhds dg) := by
      intro g dg hg
      have h1 := hg.tendsto_slope_zero_right
      have h2 : Filter.Tendsto (fun t : ℝ => t - t₀) (nhdsWithin t₀ (Set.Ioi t₀)) (nhdsWithin 0 (Set.Ioi 0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using ((continuous_sub_right t₀).tendsto t₀).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact Set.mem_Ioi.mpr (sub_pos.mpr (Set.mem_Ioi.mp ht))
      exact (h1.comp h2).congr fun t => by
        simp only [Function.comp_apply, smul_eq_mul, add_sub_cancel, div_eq_inv_mul]
    have hL : Filter.Tendsto (fun t => ((Real.sqrt (r t) - Real.sqrt (r t₀)) / (t - t₀)) ^ 2)
        (nhdsWithin t₀ (Set.Ioi t₀)) (nhds ((deriv r t₀ / (2 * Real.sqrt (r t₀))) ^ 2)) :=
      (hslope _ _ hsqrt_d).pow 2
    have hR : Filter.Tendsto (fun t => ((μx t - μx t₀) / (t - t₀)) * ((μy t - μy t₀) / (t - t₀)))
        (nhdsWithin t₀ (Set.Ioi t₀)) (nhds (deriv μx t₀ * deriv μy t₀)) :=
      (hslope _ _ hμx_d).mul (hslope _ _ hμy_d)
    have hle_ev : ∀ᶠ t in nhdsWithin t₀ (Set.Ioi t₀),
        ((Real.sqrt (r t) - Real.sqrt (r t₀)) / (t - t₀)) ^ 2 ≤
        ((μx t - μx t₀) / (t - t₀)) * ((μy t - μy t₀) / (t - t₀)) := by
      have hmem : Set.Ioo t₀ (t₀ + δ / 2) ∈ nhdsWithin t₀ (Set.Ioi t₀) :=
        Ioo_mem_nhdsGT (by linarith)
      filter_upwards [hmem] with t ⟨ht1, ht2⟩
      have hpos_dt : 0 < (t - t₀) ^ 2 := sq_pos_of_pos (sub_pos.mpr ht1)
      have hcon := (hcon_right t ⟨ht1, le_of_lt ht2⟩).2.2.2.2
      rw [div_pow, div_mul_div_comm, ← sq]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos_dt)
    have hlim_le : (deriv r t₀ / (2 * Real.sqrt (r t₀))) ^ 2 ≤ deriv μx t₀ * deriv μy t₀ :=
      le_of_tendsto_of_tendsto hL hR hle_ev
    have h4r : 0 < 4 * r t₀ := by positivity
    have hsq_eq : (2 * Real.sqrt (r t₀)) ^ 2 = 4 * r t₀ := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hr0_pos)]; ring
    rw [div_pow, hsq_eq, div_le_iff₀ h4r] at hlim_le
    linarith

/-- **Infinitesimal Loewner-Antitone Flow**:
For every 3-variable real-stable multiaffine polynomial `M(x, y, t)` with `a(t₀) > 0` and
`r(t₀) > 0`, the negative tangent matrix `-ℛ'_M(t₀)` lies in the `2 × 2` PSD cone `IsPSD2`! -/
theorem rayleighMat_deriv_neg_isPSD2 {a u v w : Polynomial ℝ}
    (hRS : IsRealStable3Multiaffine a u v w) {t₀ : ℝ} (ha0 : 0 < a.eval t₀)
    (hr0 : 0 < (u.eval t₀ / a.eval t₀) * (v.eval t₀ / a.eval t₀) - w.eval t₀ / a.eval t₀) :
    let μx : ℝ → ℝ := fun t => u.eval t / a.eval t
    let μy : ℝ → ℝ := fun t => v.eval t / a.eval t
    let r : ℝ → ℝ := fun t => μx t * μy t - w.eval t / a.eval t
    let T : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![-deriv μx t₀, -(deriv r t₀) / (2 * Real.sqrt (r t₀))],
                  ![-(deriv r t₀) / (2 * Real.sqrt (r t₀)), -deriv μy t₀]]
    IsPSD2 T := by
  intro μx μy r T
  obtain ⟨_, hdx, hdy, hdiff⟩ := stronglyRayleigh_differential_contraction hRS ha0
  refine ⟨rfl, by simp [T]; linarith, by simp [T]; linarith, ?_⟩
  rw [Matrix.det_fin_two]
  simp only [T, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have h4r : 0 < 4 * r t₀ := by positivity
  have hsq_eq : (2 * Real.sqrt (r t₀)) ^ 2 = 4 * r t₀ := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hr0)]; ring
  have hdiv : (-(deriv r t₀) / (2 * Real.sqrt (r t₀))) * (-(deriv r t₀) / (2 * Real.sqrt (r t₀))) =
      (deriv r t₀) ^ 2 / (4 * r t₀) := by
    rw [← sq, neg_div, neg_sq, div_pow, hsq_eq]
  rw [hdiv, neg_mul_neg, sub_nonneg, div_le_iff₀ h4r]
  linarith

/-! ### 2. Differential Covariance-Sensitivity Law -/

/-- **Differential Covariance-Sensitivity Law**:
For EVERY 3-variable real-stable multiaffine polynomial `M(x, y, t) = a(t) + x u(t) + y v(t) + x y w(t)`
and EVERY `t₀ : ℝ` with `Z(t₀) = (a + u + v + w)(t₀) > 0`:
letting `p_x(t) = (u + w)(t) / Z(t)`, `p_y(t) = (v + w)(t) / Z(t)`, and
`c(t) = w(t) / Z(t) - p_x(t) * p_y(t)` (the covariance `Cov_t(X_e, X_f)`):
- `c(t₀) ≤ 0`,
- `p_x'(t₀) ≤ 0` and `p_y'(t₀) ≤ 0`,
- `(c'(t₀))² ≤ 4 · (-c(t₀)) · (-p_x'(t₀)) · (-p_y'(t₀))`! -/
theorem stronglyRayleigh_cov_sensitivity_bound {a u v w : Polynomial ℝ}
    (hRS : IsRealStable3Multiaffine a u v w) {t₀ : ℝ}
    (hZ0 : 0 < (a + u + v + w).eval t₀) :
    let Z : ℝ → ℝ := fun t => (a + u + v + w).eval t
    let px : ℝ → ℝ := fun t => (u + w).eval t / Z t
    let py : ℝ → ℝ := fun t => (v + w).eval t / Z t
    let c : ℝ → ℝ := fun t => w.eval t / Z t - px t * py t
    c t₀ ≤ 0 ∧ deriv px t₀ ≤ 0 ∧ deriv py t₀ ≤ 0 ∧
    (deriv c t₀) ^ 2 ≤ 4 * (-c t₀) * (-deriv px t₀) * (-deriv py t₀) := by
  intro Z px py c
  have hRS1 : IsRealStable3Multiaffine (a + u + v + w) (u + w) (v + w) w :=
    shift_one_realStable3 hRS
  obtain ⟨hr0, hdx, hdy, hdiff⟩ := stronglyRayleigh_differential_contraction hRS1 hZ0
  have hneg : ∀ t, (px t * py t - w.eval t / Z t) = -c t := fun t => by dsimp only [c]; ring
  have hr_eq : (fun t => (u + w).eval t / (a + u + v + w).eval t *
      ((v + w).eval t / (a + u + v + w).eval t) - w.eval t / (a + u + v + w).eval t) =
      fun t => -c t := funext hneg
  rw [hr_eq] at hr0 hdiff
  have hderiv_neg : deriv (fun t => -c t) t₀ = -deriv c t₀ := deriv.neg
  rw [hderiv_neg, neg_sq] at hdiff
  exact ⟨by linarith, hdx, hdy, by nlinarith⟩

/-! ### 3. Sharp Third-Cumulant Inequality for ALL Strongly Rayleigh Measures -/

/-- **Sharp Third-Cumulant Inequality for ALL Strongly Rayleigh Probability Measures**:
For EVERY `n : ℕ`, EVERY Strongly Rayleigh probability measure `μ` on `{0, 1}^n` (`∑ ω, μ ω = 1`),
EVERY distinct `e, f : Fin n`, and EVERY nonnegative weight vector `c : Fin n → ℝ`
(`∀ i, i ≠ e → i ≠ f → 0 ≤ c i`), let `L(ω) = ∑_{i ∉ {e, f}} c_i · 1_{ω_i = true}` be the
associated nonnegative linear statistic. Then:
1. `Cov(X_e, X_f) ≤ 0`, `Cov(X_e, L) ≤ 0`, `Cov(X_f, L) ≤ 0`;
2. `κ₃(X_e, X_f, L)² ≤ 4 · (-Cov(X_e, X_f)) · (-Cov(X_e, L)) · (-Cov(X_f, L))`,
where `κ₃(X_e, X_f, L) = 𝔼[(X_e - 𝔼X_e)(X_f - 𝔼X_f)(L - 𝔼L)]` is the exact third joint cumulant! -/
theorem stronglyRayleigh_third_cumulant_bound {n : ℕ}
    {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    (hprob : ∑ ω : Fin n → Bool, μ ω = 1)
    (e f : Fin n) (hef : e ≠ f)
    (c : Fin n → ℝ) (hc : ∀ i, i ≠ e → i ≠ f → 0 ≤ c i) :
    let L (ω : Fin n → Bool) : ℝ :=
      ∑ i ∈ (Finset.univ.erase e).erase f, if ω i then c i else 0
    let pe : ℝ := ∑ ω : Fin n → Bool, if ω e then μ ω else 0
    let pf : ℝ := ∑ ω : Fin n → Bool, if ω f then μ ω else 0
    let mL : ℝ := ∑ ω : Fin n → Bool, μ ω * L ω
    let cov_ef : ℝ := (∑ ω : Fin n → Bool, if ω e ∧ ω f then μ ω else 0) - pe * pf
    let cov_eL : ℝ := (∑ ω : Fin n → Bool, if ω e then μ ω * L ω else 0) - pe * mL
    let cov_fL : ℝ := (∑ ω : Fin n → Bool, if ω f then μ ω * L ω else 0) - pf * mL
    let κ3 : ℝ := ∑ ω : Fin n → Bool,
      μ ω * ((if ω e then (1 : ℝ) else 0) - pe) * ((if ω f then (1 : ℝ) else 0) - pf) * (L ω - mL)
    cov_ef ≤ 0 ∧ cov_eL ≤ 0 ∧ cov_fL ≤ 0 ∧
    κ3 ^ 2 ≤ 4 * (-cov_ef) * (-cov_eL) * (-cov_fL) := by
  intro L pe pf mL cov_ef cov_eL cov_fL κ3
  classical
  -- Linear external field `t ↦ 1 + c_i (t - 1) = (1 - c_i) + c_i t` for `i ∉ {e, f}`
  let lin (i : Fin n) : Polynomial ℝ :=
    Polynomial.C (1 - c i) + Polynomial.C (c i) * Polynomial.X
  let prodPoly (ω : Fin n → Bool) : Polynomial ℝ :=
    ∏ i ∈ (Finset.univ.erase e).erase f, if ω i then lin i else 1
  let polyOf (be bf : Bool) : Polynomial ℝ :=
    ∑ ω : Fin n → Bool,
      if ω e = be ∧ ω f = bf then Polynomial.C (μ ω) * prodPoly ω else 0
  let a := polyOf false false
  let u := polyOf true false
  let v := polyOf false true
  let w := polyOf true true
  -- Step 1: Verify `IsRealStable3Multiaffine a u v w`
  have hRS : IsRealStable3Multiaffine a u v w := by
    intro x y s hx hy hs
    let z : Fin n → ℂ := fun i =>
      if i = e then x else if i = f then y else Polynomial.aeval s (lin i)
    have hz : ∀ i, 0 < (z i).im ∨ ((z i).im = 0 ∧ 0 < (z i).re) := by
      intro i
      by_cases hie : i = e
      · left; simp [z, hie, hx]
      · by_cases hif : i = f
        · left; simp [z, hif, hef.symm, hy]
        · have hlin : z i = ((1 - c i : ℝ) : ℂ) + ((c i : ℝ) : ℂ) * s := by
            simp [z, hie, hif, lin, Complex.coe_algebraMap]
          rcases eq_or_lt_of_le (hc i hie hif) with hc0 | hcpos
          · right
            rw [hlin, ← hc0]
            simp
          · left
            rw [hlin]
            simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
              zero_mul, add_zero, zero_add]
            exact mul_pos hcpos hs
    have hprod_eq : ∀ ω : Fin n → Bool,
        (∏ i : Fin n, if ω i then z i else 1) =
        (if ω e then x else 1) * (if ω f then y else 1) * Polynomial.aeval s (prodPoly ω) := by
      intro ω
      have h1 : (∏ i : Fin n, if ω i then z i else 1) =
          (if ω e then z e else 1) * ∏ i ∈ Finset.univ.erase e, if ω i then z i else 1 :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)).symm
      have hf_mem : f ∈ Finset.univ.erase e := Finset.mem_erase.mpr ⟨hef.symm, Finset.mem_univ f⟩
      have h2 : (∏ i ∈ Finset.univ.erase e, if ω i then z i else 1) =
          (if ω f then z f else 1) *
            ∏ i ∈ (Finset.univ.erase e).erase f, if ω i then z i else 1 :=
        (Finset.mul_prod_erase (Finset.univ.erase e) _ hf_mem).symm
      have h3 : (∏ i ∈ (Finset.univ.erase e).erase f, if ω i then z i else 1) =
          Polynomial.aeval s (prodPoly ω) := by
        simp only [prodPoly, map_prod]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hif : i ≠ f := (Finset.mem_erase.mp hi).1
        have hie : i ≠ e := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        split_ifs <;> simp [z, hie, hif]
      have hze : z e = x := by simp [z]
      have hzf : z f = y := by simp [z, hef.symm]
      rw [h1, h2, h3, hze, hzf, mul_assoc]
    have hsum_eq :
        (∑ ω : Fin n → Bool, (μ ω : ℂ) * ∏ i : Fin n, if ω i then z i else 1) =
        Polynomial.aeval s a + x * Polynomial.aeval s u +
          y * Polynomial.aeval s v + x * y * Polynomial.aeval s w := by
      have haeval_polyOf : ∀ be bf,
          Polynomial.aeval s (polyOf be bf) =
          ∑ ω : Fin n → Bool,
            if ω e = be ∧ ω f = bf then (μ ω : ℂ) * Polynomial.aeval s (prodPoly ω) else 0 := by
        intro be bf
        simp only [polyOf, map_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        split_ifs <;> simp [Complex.coe_algebraMap]
      rw [haeval_polyOf false false, haeval_polyOf true false,
          haeval_polyOf false true, haeval_polyOf true true,
          Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [hprod_eq ω]
      cases hbe : ω e <;> cases hbf : ω f <;> simp <;> ring
    rw [← hsum_eq]
    exact hSR.2 z hz
  -- Step 2: Evaluate `prodPoly ω` and its derivative at `t = 1`
  have hprod_eval1 : ∀ ω : Fin n → Bool, (prodPoly ω).eval 1 = 1 := by
    intro ω
    change Polynomial.evalRingHom 1 (prodPoly ω) = 1
    simp only [prodPoly, map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    split_ifs <;> simp [lin]
  have hprod_hasDeriv1 : ∀ ω : Fin n → Bool,
      HasDerivAt (fun t => (prodPoly ω).eval t) (L ω) 1 := by
    intro ω
    have hfun : (fun t => (prodPoly ω).eval t) =
        fun t => ∏ i ∈ (Finset.univ.erase e).erase f,
          (if ω i then lin i else 1).eval t := by
      ext t
      change Polynomial.evalRingHom t (prodPoly ω) = _
      simp only [prodPoly, map_prod, Polynomial.coe_evalRingHom]
    rw [hfun]
    have hgen : ∀ (S : Finset (Fin n)),
        HasDerivAt (fun t => ∏ i ∈ S, (if ω i then lin i else 1).eval t)
          (∑ i ∈ S, if ω i then c i else 0) 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using hasDerivAt_const (1 : ℝ) (1 : ℝ)
      | @insert j S hj ih =>
        have hfun' : (fun t => ∏ i ∈ insert j S, (if ω i then lin i else 1).eval t) =
            fun t => (if ω j then lin j else 1).eval t *
              ∏ i ∈ S, (if ω i then lin i else 1).eval t := by
          ext t; exact Finset.prod_insert hj
        rw [hfun', Finset.sum_insert hj]
        have hj_d : HasDerivAt (fun t => (if ω j then lin j else 1).eval t)
            (if ω j then c j else 0) 1 := by
          split_ifs
          · have hlin_f : (fun t => (lin j).eval t) = fun t => (1 - c j) + c j * t := by
              ext t; simp [lin]
            rw [hlin_f]
            simpa using (hasDerivAt_const (1 : ℝ) (1 - c j)).fun_add
              ((hasDerivAt_id (1 : ℝ)).const_mul (c j))
          · simpa using hasDerivAt_const (1 : ℝ) (1 : ℝ)
        have hj_val : (if ω j then lin j else 1).eval 1 = 1 := by
          split_ifs <;> simp [lin]
        have hS_val : (∏ i ∈ S, (if ω i then lin i else 1).eval 1) = 1 :=
          Finset.prod_eq_one fun i _ => by split_ifs <;> simp [lin]
        have hmul := hj_d.mul ih
        rw [hj_val, hS_val, mul_one, one_mul] at hmul
        exact hmul
    exact hgen _
  -- Step 3: Values and derivatives of `Z`, `u+w`, `v+w`, `w` at `t = 1`
  have hpoly_val1 : ∀ be bf, (polyOf be bf).eval 1 =
      ∑ ω : Fin n → Bool, if ω e = be ∧ ω f = bf then μ ω else 0 := by
    intro be bf
    change Polynomial.evalRingHom 1 (polyOf be bf) = _
    simp only [polyOf, map_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs
    · simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, hprod_eval1, mul_one]
    · simp
  have hpoly_deriv1 : ∀ be bf,
      HasDerivAt (fun t => (polyOf be bf).eval t)
        (∑ ω : Fin n → Bool, if ω e = be ∧ ω f = bf then μ ω * L ω else 0) 1 := by
    intro be bf
    have hfun : (fun t => (polyOf be bf).eval t) =
        fun t => ∑ ω : Fin n → Bool,
          if ω e = be ∧ ω f = bf then μ ω * (prodPoly ω).eval t else 0 := by
      ext t
      change Polynomial.evalRingHom t (polyOf be bf) = _
      simp only [polyOf, map_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs <;> simp
    rw [hfun]
    refine HasDerivAt.fun_sum fun ω _ => ?_
    split_ifs
    · exact (hprod_hasDeriv1 ω).const_mul (μ ω)
    · exact hasDerivAt_const 1 0
  -- Combine into `Z = a + u + v + w`, `u + w`, `v + w`, `w`
  have hZ_val1 : (a + u + v + w).eval 1 = 1 := by
    simp only [Polynomial.eval_add, a, u, v, w, hpoly_val1, ← Finset.sum_add_distrib]
    rw [← hprob]
    refine Finset.sum_congr rfl fun ω _ => ?_
    cases ω e <;> cases ω f <;> simp
  have hZ_d1 : HasDerivAt (fun t => (a + u + v + w).eval t) mL 1 := by
    have h := (((hpoly_deriv1 false false).add (hpoly_deriv1 true false)).add
      (hpoly_deriv1 false true)).add (hpoly_deriv1 true true)
    have hfun : (fun t => (a + u + v + w).eval t) =
        fun t => a.eval t + u.eval t + v.eval t + w.eval t := by
      ext t; simp [Polynomial.eval_add]
    rw [hfun]
    have hsum : (∑ ω : Fin n → Bool, if ω e = false ∧ ω f = false then μ ω * L ω else 0) +
        (∑ ω : Fin n → Bool, if ω e = true ∧ ω f = false then μ ω * L ω else 0) +
        (∑ ω : Fin n → Bool, if ω e = false ∧ ω f = true then μ ω * L ω else 0) +
        (∑ ω : Fin n → Bool, if ω e = true ∧ ω f = true then μ ω * L ω else 0) = mL := by
      simp only [← Finset.sum_add_distrib, mL]
      refine Finset.sum_congr rfl fun ω _ => ?_
      cases ω e <;> cases ω f <;> simp
    rwa [hsum] at h
  have huw_val1 : (u + w).eval 1 = pe := by
    simp only [Polynomial.eval_add, u, w, hpoly_val1, ← Finset.sum_add_distrib, pe]
    refine Finset.sum_congr rfl fun ω _ => ?_
    cases ω e <;> cases ω f <;> simp
  have hvw_val1 : (v + w).eval 1 = pf := by
    simp only [Polynomial.eval_add, v, w, hpoly_val1, ← Finset.sum_add_distrib, pf]
    refine Finset.sum_congr rfl fun ω _ => ?_
    cases ω e <;> cases ω f <;> simp
  have hw_val1 : w.eval 1 = ∑ ω : Fin n → Bool, if ω e ∧ ω f then μ ω else 0 := by
    simp only [w, hpoly_val1]
  have huw_d1 : HasDerivAt (fun t => (u + w).eval t)
      (∑ ω : Fin n → Bool, if ω e then μ ω * L ω else 0) 1 := by
    have h := (hpoly_deriv1 true false).add (hpoly_deriv1 true true)
    have hfun : (fun t => (u + w).eval t) = fun t => u.eval t + w.eval t := by
      ext t; simp [Polynomial.eval_add]
    rw [hfun]
    have hsum : (∑ ω : Fin n → Bool, if ω e = true ∧ ω f = false then μ ω * L ω else 0) +
        (∑ ω : Fin n → Bool, if ω e = true ∧ ω f = true then μ ω * L ω else 0) =
        ∑ ω : Fin n → Bool, if ω e then μ ω * L ω else 0 := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      cases ω e <;> cases ω f <;> simp
    rwa [hsum] at h
  have hvw_d1 : HasDerivAt (fun t => (v + w).eval t)
      (∑ ω : Fin n → Bool, if ω f then μ ω * L ω else 0) 1 := by
    have h := (hpoly_deriv1 false true).add (hpoly_deriv1 true true)
    have hfun : (fun t => (v + w).eval t) = fun t => v.eval t + w.eval t := by
      ext t; simp [Polynomial.eval_add]
    rw [hfun]
    have hsum : (∑ ω : Fin n → Bool, if ω e = false ∧ ω f = true then μ ω * L ω else 0) +
        (∑ ω : Fin n → Bool, if ω e = true ∧ ω f = true then μ ω * L ω else 0) =
        ∑ ω : Fin n → Bool, if ω f then μ ω * L ω else 0 := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      cases ω e <;> cases ω f <;> simp
    rwa [hsum] at h
  have hw_d1 : HasDerivAt (fun t => w.eval t)
      (∑ ω : Fin n → Bool, if ω e ∧ ω f then μ ω * L ω else 0) 1 :=
    hpoly_deriv1 true true
  -- Step 4: Apply `stronglyRayleigh_cov_sensitivity_bound` at `t₀ = 1`!
  have hZ0 : 0 < (a + u + v + w).eval 1 := by rw [hZ_val1]; norm_num
  have hcov := stronglyRayleigh_cov_sensitivity_bound hRS hZ0
  dsimp only at hcov
  -- Identify `px'(1) = cov_eL`, `py'(1) = cov_fL`, `c(1) = cov_ef`, and `c'(1) = κ3`!
  have hpx_d1 : HasDerivAt (fun t => (u + w).eval t / (a + u + v + w).eval t) cov_eL 1 := by
    have h := huw_d1.div hZ_d1 (by rw [hZ_val1]; norm_num)
    rw [hZ_val1, huw_val1, mul_one, one_pow, div_one] at h
    exact h
  have hpy_d1 : HasDerivAt (fun t => (v + w).eval t / (a + u + v + w).eval t) cov_fL 1 := by
    have h := hvw_d1.div hZ_d1 (by rw [hZ_val1]; norm_num)
    rw [hZ_val1, hvw_val1, mul_one, one_pow, div_one] at h
    exact h
  have hwZ_d1 : HasDerivAt (fun t => w.eval t / (a + u + v + w).eval t)
      ((∑ ω : Fin n → Bool, if ω e ∧ ω f then μ ω * L ω else 0) -
       (∑ ω : Fin n → Bool, if ω e ∧ ω f then μ ω else 0) * mL) 1 := by
    have h := hw_d1.div hZ_d1 (by rw [hZ_val1]; norm_num)
    rw [hZ_val1, hw_val1, mul_one, one_pow, div_one] at h
    exact h
  have hc_d1 : HasDerivAt
      (fun t => w.eval t / (a + u + v + w).eval t -
        ((u + w).eval t / (a + u + v + w).eval t) *
        ((v + w).eval t / (a + u + v + w).eval t)) κ3 1 := by
    have h := hwZ_d1.sub (hpx_d1.mul hpy_d1)
    rw [hZ_val1, huw_val1, hvw_val1, div_one, div_one] at h
    -- Algebraically identify the derivative with the exact third joint cumulant `κ3`!
    have hκ3_eq :
        ((∑ ω : Fin n → Bool, if ω e ∧ ω f then μ ω * L ω else 0) -
          (∑ ω : Fin n → Bool, if ω e ∧ ω f then μ ω else 0) * mL) -
        (cov_eL * pf + pe * cov_fL) = κ3 := by
      -- Expand `κ3` termwise
      have hexp : κ3 =
          (∑ ω : Fin n → Bool, if ω e ∧ ω f then μ ω * L ω else 0) -
          (∑ ω : Fin n → Bool, if ω e ∧ ω f then μ ω else 0) * mL -
          (∑ ω : Fin n → Bool, if ω e then μ ω * L ω else 0) * pf +
          pe * pf * mL -
          pe * (∑ ω : Fin n → Bool, if ω f then μ ω * L ω else 0) +
          pe * pf * mL +
          pe * pf * mL -
          pe * pf * mL * (∑ ω : Fin n → Bool, μ ω) := by
        have hstep : ∀ (f1 f2 f3 f4 f5 f6 f7 f8 : (Fin n → Bool) → ℝ),
            (∑ ω, f1 ω) - (∑ ω, f2 ω) - (∑ ω, f3 ω) + (∑ ω, f4 ω) - (∑ ω, f5 ω) +
              (∑ ω, f6 ω) + (∑ ω, f7 ω) - (∑ ω, f8 ω) =
            ∑ ω, (f1 ω - f2 ω - f3 ω + f4 ω - f5 ω + f6 ω + f7 ω - f8 ω) := by
          intro f1 f2 f3 f4 f5 f6 f7 f8
          simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        -- Better: rewrite RHS directly into one sum over `ω`!
        have h1 : (∑ ω : Fin n → Bool, if ω e ∧ ω f then μ ω * L ω else 0) =
            ∑ ω, μ ω * (if ω e then (1 : ℝ) else 0) * (if ω f then (1 : ℝ) else 0) * L ω := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          cases ω e <;> cases ω f <;> simp
        have h2 : (∑ ω : Fin n → Bool, if ω e ∧ ω f then μ ω else 0) * mL =
            ∑ ω, μ ω * (if ω e then (1 : ℝ) else 0) * (if ω f then (1 : ℝ) else 0) * mL := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ω _ => ?_
          cases ω e <;> cases ω f <;> simp
        have h3 : (∑ ω : Fin n → Bool, if ω e then μ ω * L ω else 0) * pf =
            ∑ ω, μ ω * (if ω e then (1 : ℝ) else 0) * pf * L ω := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ω _ => ?_
          cases ω e <;> simp <;> ring
        have h4 : pe * pf * mL =
            ∑ ω, μ ω * (if ω e then (1 : ℝ) else 0) * pf * mL := by
          have : pe * (pf * mL) = ∑ ω, (if ω e then μ ω else 0) * (pf * mL) := by
            rw [Finset.sum_mul]
          rw [mul_assoc, this]
          refine Finset.sum_congr rfl fun ω _ => ?_
          cases ω e <;> simp <;> ring
        have h5 : pe * (∑ ω : Fin n → Bool, if ω f then μ ω * L ω else 0) =
            ∑ ω, μ ω * pe * (if ω f then (1 : ℝ) else 0) * L ω := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => ?_
          cases ω f <;> simp <;> ring
        have h6 : pe * pf * mL =
            ∑ ω, μ ω * pe * (if ω f then (1 : ℝ) else 0) * mL := by
          have : pf * (pe * mL) = ∑ ω, (if ω f then μ ω else 0) * (pe * mL) := by
            rw [Finset.sum_mul]
          have hcomm : pe * pf * mL = pf * (pe * mL) := by ring
          rw [hcomm, this]
          refine Finset.sum_congr rfl fun ω _ => ?_
          cases ω f <;> simp <;> ring
        have h7 : pe * pf * mL = ∑ ω, μ ω * pe * pf * L ω := by
          have : pe * pf * mL = ∑ ω, (pe * pf) * (μ ω * L ω) := by
            rw [Finset.mul_sum]
          rw [this]
          refine Finset.sum_congr rfl fun ω _ => by ring
        have h8 : pe * pf * mL * (∑ ω : Fin n → Bool, μ ω) = ∑ ω, μ ω * pe * pf * mL := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => by ring
        conv_rhs =>
          rw [h1, h2, h3, h5, h8]
        -- Rewrite the three `pe * pf * mL` terms cleanly via `h4, h6, h7`
        have hsum_eq :
            (∑ ω, μ ω * (if ω e then (1 : ℝ) else 0) * (if ω f then (1 : ℝ) else 0) * L ω) -
            (∑ ω, μ ω * (if ω e then (1 : ℝ) else 0) * (if ω f then (1 : ℝ) else 0) * mL) -
            (∑ ω, μ ω * (if ω e then (1 : ℝ) else 0) * pf * L ω) +
            (∑ ω, μ ω * (if ω e then (1 : ℝ) else 0) * pf * mL) -
            (∑ ω, μ ω * pe * (if ω f then (1 : ℝ) else 0) * L ω) +
            (∑ ω, μ ω * pe * (if ω f then (1 : ℝ) else 0) * mL) +
            (∑ ω, μ ω * pe * pf * L ω) -
            (∑ ω, μ ω * pe * pf * mL) =
            ∑ ω, μ ω * ((if ω e then (1 : ℝ) else 0) - pe) *
              ((if ω f then (1 : ℝ) else 0) - pf) * (L ω - mL) := by
          rw [hstep]
          refine Finset.sum_congr rfl fun ω _ => by ring
        rw [← h4, ← h6, ← h7] at hsum_eq
        exact hsum_eq.symm
      rw [hexp, hprob, mul_one]
      dsimp only [cov_eL, cov_fL]
      ring
    rwa [hκ3_eq] at h
  rw [hZ_val1, huw_val1, hvw_val1, hw_val1, div_one, div_one, div_one,
      hpx_d1.deriv, hpy_d1.deriv, hc_d1.deriv] at hcov
  exact hcov

/-- **Sharp $S_3$-Symmetric Three-Point Cumulant Inequality for ALL Strongly Rayleigh Measures**:
For EVERY Strongly Rayleigh probability measure `μ` on `{0, 1}^n` and ANY three pairwise distinct
elements `e, f, g ∈ [n]`:
`κ₃(X_e, X_f, X_g)² ≤ 4 · (-Cov(X_e, X_f)) · (-Cov(X_e, X_g)) · (-Cov(X_f, X_g))`! -/
theorem stronglyRayleigh_three_point_cumulant_bound {n : ℕ}
    {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    (hprob : ∑ ω : Fin n → Bool, μ ω = 1)
    (e f g : Fin n) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) :
    let pe : ℝ := ∑ ω : Fin n → Bool, if ω e then μ ω else 0
    let pf : ℝ := ∑ ω : Fin n → Bool, if ω f then μ ω else 0
    let pg : ℝ := ∑ ω : Fin n → Bool, if ω g then μ ω else 0
    let cov_ef : ℝ := (∑ ω : Fin n → Bool, if ω e ∧ ω f then μ ω else 0) - pe * pf
    let cov_eg : ℝ := (∑ ω : Fin n → Bool, if ω e ∧ ω g then μ ω else 0) - pe * pg
    let cov_fg : ℝ := (∑ ω : Fin n → Bool, if ω f ∧ ω g then μ ω else 0) - pf * pg
    let κ3 : ℝ := ∑ ω : Fin n → Bool,
      μ ω * ((if ω e then (1 : ℝ) else 0) - pe) *
            ((if ω f then (1 : ℝ) else 0) - pf) *
            ((if ω g then (1 : ℝ) else 0) - pg)
    cov_ef ≤ 0 ∧ cov_eg ≤ 0 ∧ cov_fg ≤ 0 ∧
    κ3 ^ 2 ≤ 4 * (-cov_ef) * (-cov_eg) * (-cov_fg) := by
  intro pe pf pg cov_ef cov_eg cov_fg κ3
  classical
  let c : Fin n → ℝ := fun i => if i = g then 1 else 0
  have hc : ∀ i, i ≠ e → i ≠ f → 0 ≤ c i := fun i _ _ => by dsimp only [c]; split_ifs <;> norm_num
  have h := stronglyRayleigh_third_cumulant_bound hSR hprob e f hef c hc
  dsimp only at h
  have hL : ∀ ω : Fin n → Bool,
      (∑ i ∈ (Finset.univ.erase e).erase f, if ω i then c i else 0) =
      if ω g then (1 : ℝ) else 0 := by
    intro ω
    have hg_mem : g ∈ (Finset.univ.erase e).erase f :=
      Finset.mem_erase.mpr ⟨hfg.symm, Finset.mem_erase.mpr ⟨heg.symm, Finset.mem_univ g⟩⟩
    rw [Finset.sum_eq_single g]
    · simp [c]
    · intro i _ hig; simp [c, hig]
    · intro hnot; exact absurd hg_mem hnot
  have hmL : (∑ ω : Fin n → Bool, μ ω * (if ω g then (1 : ℝ) else 0)) = pg := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    cases ω g <;> simp
  have hmeL : (∑ ω : Fin n → Bool, if ω e then μ ω * (if ω g then (1 : ℝ) else 0) else 0) =
      ∑ ω : Fin n → Bool, if ω e ∧ ω g then μ ω else 0 := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    cases ω e <;> cases ω g <;> simp
  have hmfL : (∑ ω : Fin n → Bool, if ω f then μ ω * (if ω g then (1 : ℝ) else 0) else 0) =
      ∑ ω : Fin n → Bool, if ω f ∧ ω g then μ ω else 0 := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    cases ω f <;> cases ω g <;> simp
  simp only [hL, hmL, hmeL, hmfL] at h
  exact h

/-- **Sharp Block-Count Third-Cumulant Inequality for ALL Strongly Rayleigh Measures**:
For EVERY Strongly Rayleigh probability measure `μ` on `{0, 1}^n`, EVERY distinct `e, f`, and
EVERY block `R ⊆ [n] \ {e, f}`:
`κ₃(X_e, X_f, |T ∩ R|)² ≤ 4 · (-Cov(X_e, X_f)) · (-Cov(X_e, |T ∩ R|)) · (-Cov(X_f, |T ∩ R|))`! -/
theorem stronglyRayleigh_block_count_cumulant_bound {n : ℕ}
    {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    (hprob : ∑ ω : Fin n → Bool, μ ω = 1)
    (R : Finset (Fin n)) (e f : Fin n) (heR : e ∉ R) (hfR : f ∉ R) (hef : e ≠ f) :
    let N (ω : Fin n → Bool) : ℝ := ((R.filter (fun r => ω r = true)).card : ℝ)
    let pe : ℝ := ∑ ω : Fin n → Bool, if ω e then μ ω else 0
    let pf : ℝ := ∑ ω : Fin n → Bool, if ω f then μ ω else 0
    let mN : ℝ := ∑ ω : Fin n → Bool, μ ω * N ω
    let cov_ef : ℝ := (∑ ω : Fin n → Bool, if ω e ∧ ω f then μ ω else 0) - pe * pf
    let cov_eN : ℝ := (∑ ω : Fin n → Bool, if ω e then μ ω * N ω else 0) - pe * mN
    let cov_fN : ℝ := (∑ ω : Fin n → Bool, if ω f then μ ω * N ω else 0) - pf * mN
    let κ3 : ℝ := ∑ ω : Fin n → Bool,
      μ ω * ((if ω e then (1 : ℝ) else 0) - pe) * ((if ω f then (1 : ℝ) else 0) - pf) * (N ω - mN)
    cov_ef ≤ 0 ∧ cov_eN ≤ 0 ∧ cov_fN ≤ 0 ∧
    κ3 ^ 2 ≤ 4 * (-cov_ef) * (-cov_eN) * (-cov_fN) := by
  intro N pe pf mN cov_ef cov_eN cov_fN κ3
  classical
  let c : Fin n → ℝ := fun i => if i ∈ R then 1 else 0
  have hc : ∀ i, i ≠ e → i ≠ f → 0 ≤ c i := fun i _ _ => by dsimp only [c]; split_ifs <;> norm_num
  have h := stronglyRayleigh_third_cumulant_bound hSR hprob e f hef c hc
  dsimp only at h
  have hRsub : R ⊆ (Finset.univ.erase e).erase f := fun r hr =>
    Finset.mem_erase.mpr ⟨fun h => hfR (h ▸ hr),
      Finset.mem_erase.mpr ⟨fun h => heR (h ▸ hr), Finset.mem_univ r⟩⟩
  have hL : ∀ ω : Fin n → Bool,
      (∑ i ∈ (Finset.univ.erase e).erase f, if ω i then c i else 0) = N ω := by
    intro ω
    rw [← Finset.sum_subset hRsub]
    · simp only [N, c]
      rw [← Finset.sum_filter]
      simp [Finset.sum_const]
    · intro i _ hiR
      simp [c, hiR]
  simp only [hL] at h
  exact h

/-! ### 4. Exact Sharpness Witness: Uniform 1-out-of-3 (Rank-1 DPP / Spanning Tree of `K₃`) -/

/-- **Exact Sharpness of the Constant `4`**:
For the uniform 1-out-of-3 distribution on `{0, 1}³` (the uniform spanning tree of `K₃` / rank-1
DPP), `p_0 = p_1 = p_2 = 1/3`, `Cov = -1/9`, `κ₃ = 2/27`, and
`κ₃² = 4/729 = 4 · (-Cov(X₀, X₁)) · (-Cov(X₀, X₂)) · (-Cov(X₁, X₂))` — **exact equality**! -/
theorem uniform_1_of_3_third_cumulant_sharp :
    let μ : (Fin 3 → Bool) → ℝ := fun ω =>
      if (Finset.univ.filter (fun i => ω i = true)).card = 1 then (1 : ℝ) / 3 else 0
    let pe : ℝ := ∑ ω : Fin 3 → Bool, if ω 0 then μ ω else 0
    let pf : ℝ := ∑ ω : Fin 3 → Bool, if ω 1 then μ ω else 0
    let pg : ℝ := ∑ ω : Fin 3 → Bool, if ω 2 then μ ω else 0
    let cov_ef : ℝ := (∑ ω : Fin 3 → Bool, if ω 0 ∧ ω 1 then μ ω else 0) - pe * pf
    let cov_eg : ℝ := (∑ ω : Fin 3 → Bool, if ω 0 ∧ ω 2 then μ ω else 0) - pe * pg
    let cov_fg : ℝ := (∑ ω : Fin 3 → Bool, if ω 1 ∧ ω 2 then μ ω else 0) - pf * pg
    let κ3 : ℝ := ∑ ω : Fin 3 → Bool,
      μ ω * ((if ω 0 then (1 : ℝ) else 0) - pe) *
            ((if ω 1 then (1 : ℝ) else 0) - pf) *
            ((if ω 2 then (1 : ℝ) else 0) - pg)
    pe = 1 / 3 ∧ pf = 1 / 3 ∧ pg = 1 / 3 ∧
    cov_ef = -1 / 9 ∧ cov_eg = -1 / 9 ∧ cov_fg = -1 / 9 ∧
    κ3 = 2 / 27 ∧
    κ3 ^ 2 = 4 * (-cov_ef) * (-cov_eg) * (-cov_fg) := by
  intro μ pe pf pg cov_ef cov_eg cov_fg κ3
  have hμ_eval : ∀ (b0 b1 b2 : Bool),
      μ ![b0, b1, b2] = if (b0.toNat + b1.toNat + b2.toNat = 1) then (1 : ℝ) / 3 else 0 := by
    intro b0 b1 b2
    cases b0 <;> cases b1 <;> cases b2 <;> simp [μ] <;> decide
  have hsum_fin3 : ∀ (f : (Fin 3 → Bool) → ℝ),
      (∑ ω : Fin 3 → Bool, f ω) =
        f ![false, false, false] + f ![false, false, true] +
        f ![false, true, false] + f ![false, true, true] +
        f ![true, false, false] + f ![true, false, true] +
        f ![true, true, false] + f ![true, true, true] := by
    intro f
    let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
      { toFun := fun ω => (ω 0, ω 1, ω 2)
        invFun := fun ⟨b0, b1, b2⟩ => ![b0, b1, b2]
        left_inv := fun ω => by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨b0, b1, b2⟩ => rfl }
    rw [← Equiv.sum_comp e.symm]
    simp [Fintype.sum_prod_type, e]
    ring
  have hpe : pe = 1 / 3 := by
    dsimp only [pe]; rw [hsum_fin3]; simp [hμ_eval]
  have hpf : pf = 1 / 3 := by
    dsimp only [pf]; rw [hsum_fin3]; simp [hμ_eval]
  have hpg : pg = 1 / 3 := by
    dsimp only [pg]; rw [hsum_fin3]; simp [hμ_eval]
  have hcef : cov_ef = -1 / 9 := by
    dsimp only [cov_ef]; rw [hpe, hpf, hsum_fin3]; simp [hμ_eval]; norm_num
  have hceg : cov_eg = -1 / 9 := by
    dsimp only [cov_eg]; rw [hpe, hpg, hsum_fin3]; simp [hμ_eval]; norm_num
  have hcfg : cov_fg = -1 / 9 := by
    dsimp only [cov_fg]; rw [hpf, hpg, hsum_fin3]; simp [hμ_eval]; norm_num
  have hκ3 : κ3 = 2 / 27 := by
    dsimp only [κ3]; rw [hpe, hpf, hpg, hsum_fin3]; simp [hμ_eval]; norm_num
  refine ⟨hpe, hpf, hpg, hcef, hceg, hcfg, hκ3, ?_⟩
  rw [hκ3, hcef, hceg, hcfg]; norm_num

end IntervalUrns.RayleighDifferentialFlow
