import research.IntervalUrns.StronglyRayleighGoldmanTwoBlocks
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Goldman's Conjecture for Three Blocks (All Strongly Rayleigh Measures)

This file proves the full three-block `[0, 1]³` `PF₂` / `RR₂` inequality and
**Goldman's Conjecture for `k = 3` blocks** for **all** Strongly Rayleigh measures
(homogeneous or non-homogeneous, determinantal or non-determinantal, all degrees,
all block sizes, with arbitrary background elements).

## Architecture

1. **Zero-Hurwitz Multiaffine Real Specialization (`srEvalC_real_spec_ne_zero`)**:
   Specializing any subset `U ⊆ Fin n` of variables of a Strongly Rayleigh generating
   polynomial `g_μ` to arbitrary real values `x₀ : Fin n → ℝ` (positive, zero, or negative!)
   preserves nonvanishing on `ℍ^{Uᶜ}` whenever the specialized polynomial is not identically zero.
2. **Half-Line `F₁` Rayleigh Inequality (`srF1_rayleigh_of_lt_root`)**:
   For `t < diagRoot μ e f (B ∪ R₁)`, the constant term `P₀₀(w) = g_μ(t, t, z_{R₁} = w, z_B = 1, 0)`
   is strictly positive on `[0, 1]` as a binomial convex combination of `diagQuad μ e f (B ∪ T) t > 0`.
   Combining `srEvalC_real_spec_ne_zero` with `stronglyRayleigh_lower_cutoff_rr2` (PR #188) yields
   the exact Rayleigh inequality for `srF1 μ e f B R₁ c₁ t` for all `c₁ ≥ 0` and all `t < r(B ∪ R₁)`.
3. **Telescoped `F₁` Rayleigh Ratio & Root Monotonicity of `F₂` (`srA2Root_mono_insert`, `srA2Root_mono_union`)**:
   Iterates the root-monotonicity engine of `StronglyRayleighGoldmanTwoBlocks.lean` (PR #217)
   from `F₁` to `F₂`, proving `a₂(B ∪ R₃) ≤ a₂(B)` for all `c₁, c₂ ∈ [0, 1]`.
4. **Three-Block `[0, 1]³` `PF₂` / `RR₂` & Goldman's Conjecture for `k = 3`**:
   Concludes `F3_disc_nonneg_sr`, `stronglyRayleigh_three_blocks_pf2_rr2`, and
   `stronglyRayleigh_goldman_conjecture_k3` via the external-field lift and Möbius perturbation.
-/

namespace IntervalUrns.StronglyRayleighGoldmanThreeBlocks

open scoped BigOperators
open IntervalUrns.MobiusRayleighContraction
open IntervalUrns.StronglyRayleighGoldmanTwoBlocks
open Polynomial

/-! ## Part 1: Zero-Hurwitz Multiaffine Real Specialization & Half-Line `F₁` Rayleigh -/

/-- **Zero-Hurwitz Multiaffine Real Specialization**:
If `μ` is Strongly Rayleigh, `U ⊆ Fin n`, and specializing `z_k = x₀ k ∈ ℝ` for `k ∈ U`
produces a polynomial that is not identically zero on `ℂ^{Uᶜ}`, then it has no zero
with `Im(z_k) > 0` for all `k ∉ U`. -/
lemma srEvalC_real_spec_ne_zero {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    (U : Finset (Fin n)) (x₀ : Fin n → ℝ)
    (hne : ∃ y : Fin n → ℂ, srEvalC μ (fun k => if k ∈ U then (x₀ k : ℂ) else y k) ≠ 0) :
    ∀ z : Fin n → ℂ, (∀ k, k ∉ U → 0 < (z k).im) →
      srEvalC μ (fun k => if k ∈ U then (x₀ k : ℂ) else z k) ≠ 0 := by
  classical
  induction U using Finset.induction with
  | empty =>
    intro z hz
    have hEq : (fun k => if k ∈ (∅ : Finset (Fin n)) then (x₀ k : ℂ) else z k) = z := by
      ext k; simp
    rw [hEq]
    exact hSR.2 z fun k => Or.inl (hz k (Finset.notMem_empty k))
  | insert u U' huU' ih =>
    rcases hne with ⟨y, hy⟩
    have hne' : ∃ y' : Fin n → ℂ, srEvalC μ (fun k => if k ∈ U' then (x₀ k : ℂ) else y' k) ≠ 0 := by
      refine ⟨Function.update y u (x₀ u : ℂ), ?_⟩
      convert hy using 2
      ext k
      by_cases hkU' : k ∈ U'
      · simp [hkU']
      · by_cases hku : k = u
        · subst hku; simp [hkU']
        · simp [hkU', hku]
    have hIH := ih hne'
    intro z hz hzero
    -- Line `zLine s` interpolating `z` and `y` outside `insert u U'`, fixed at `x₀` on `insert u U'`.
    let zLine : ℂ → Fin n → ℂ := fun s k =>
      if k ∈ U' then (x₀ k : ℂ)
      else if k = u then (x₀ u : ℂ)
      else z k + s * (y k - z k)
    let p : ℂ[X] :=
      ∑ ω : Fin n → Bool,
        C (μ ω : ℂ) * ∏ k : Fin n,
          if ω k then
            if k ∈ U' then C (x₀ k : ℂ)
            else if k = u then C (x₀ u : ℂ)
            else C (z k) + X * C (y k - z k)
          else 1
    let q : ℂ[X] :=
      ∑ ω : Fin n → Bool,
        if ω u = true then
          C (μ ω : ℂ) * ∏ k ∈ Finset.univ.erase u,
            if ω k then
              if k ∈ U' then C (x₀ k : ℂ)
              else C (z k) + X * C (y k - z k)
            else 1
        else 0
    have hp_eval : ∀ s : ℂ, p.eval s = srEvalC μ (zLine s) := by
      intro s
      dsimp only [p, srEvalC]
      rw [← coe_evalRingHom, map_sum]; simp only [coe_evalRingHom]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [eval_mul, eval_C]
      congr 1
      rw [← coe_evalRingHom, map_prod]; simp only [coe_evalRingHom]
      refine Finset.prod_congr rfl fun k _ => ?_
      dsimp only [zLine]
      split_ifs <;> simp
    have hdecomp : ∀ s zm : ℂ,
        srEvalC μ (Function.update (zLine s) u zm) = p.eval s + (zm - (x₀ u : ℂ)) * q.eval s := by
      intro s zm
      rw [hp_eval s]
      dsimp only [srEvalC, q]
      rw [← coe_evalRingHom, map_sum]; simp only [coe_evalRingHom]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hprod_eval :
          (∏ k ∈ Finset.univ.erase u,
            if ω k then (if k ∈ U' then C (x₀ k : ℂ) else C (z k) + X * C (y k - z k)) else 1).eval s =
          ∏ k ∈ Finset.univ.erase u, if ω k then zLine s k else 1 := by
        rw [← coe_evalRingHom, map_prod]; simp only [coe_evalRingHom]
        refine Finset.prod_congr rfl fun k hk => ?_
        have hku : k ≠ u := (Finset.mem_erase.mp hk).1
        dsimp only [zLine]
        split_ifs <;> simp
      have hprod_upd :
          (∏ k : Fin n, if ω k then Function.update (zLine s) u zm k else 1) =
          (if ω u then zm else 1) * ∏ k ∈ Finset.univ.erase u, if ω k then zLine s k else 1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
        congr 1
        · simp
        · refine Finset.prod_congr rfl fun k hk => ?_
          have hku : k ≠ u := (Finset.mem_erase.mp hk).1
          simp [hku]
      have hprod_base :
          (∏ k : Fin n, if ω k then zLine s k else 1) =
          (if ω u then (x₀ u : ℂ) else 1) * ∏ k ∈ Finset.univ.erase u, if ω k then zLine s k else 1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
        congr 1
        · simp [zLine, huU']
      rw [hprod_upd, hprod_base]
      cases hωu : ω u
      · simp
      · simp only [↓reduceIte, eval_mul, eval_C, hprod_eval]
        ring
    have hp0_val : p.eval 0 = 0 := by
      rw [hp_eval 0]
      convert hzero using 2
      ext k; dsimp only [zLine]
      by_cases hkU' : k ∈ U'
      · simp [hkU']
      · by_cases hku : k = u
        · subst hku; simp [hkU']
        · simp [hkU', hku]
    have hp1_val : p.eval 1 ≠ 0 := by
      rw [hp_eval 1]
      convert hy using 2
      ext k; dsimp only [zLine]
      by_cases hkU' : k ∈ U'
      · simp [hkU']
      · by_cases hku : k = u
        · subst hku; simp [hkU']
        · simp [hkU', hku]
    have hp_ne : p ≠ 0 := fun h0 => hp1_val (by rw [h0, eval_zero])
    have hq0_ne : q.eval 0 ≠ 0 := by
      intro hq0
      have h0 := hdecomp 0 Complex.I
      rw [hp0_val, hq0, mul_zero, add_zero] at h0
      refine hIH (fun k => if k = u then Complex.I else z k) (fun k hkU' => ?_) ?_
      · by_cases hku : k = u
        · simp [hku]
        · simp [hku, hz k (by simp [hku, hkU'])]
      · convert h0 using 2
        ext k; dsimp only [zLine]
        by_cases hkU' : k ∈ U'
        · have hku : k ≠ u := fun h => huU' (h ▸ hkU')
          simp [hkU', hku]
        · by_cases hku : k = u
          · subst hku; simp [hkU']
          · simp [hkU', hku]
    -- Factor `p = X ^ m * p₁` with `m ≥ 1` and `p₁.eval 0 ≠ 0`.
    obtain ⟨p₁, hp_fac, hp₁_ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp_ne 0
    set m := p.rootMultiplicity 0
    have hm_pos : 0 < m := (Polynomial.rootMultiplicity_pos hp_ne).mpr hp0_val
    have hp₁0_ne : p₁.eval 0 ≠ 0 := fun h0 => hp₁_ndvd (Polynomial.dvd_iff_isRoot.mpr h0)
    have hp_fac' : p = X ^ m * p₁ := by simpa only [map_zero, sub_zero] using hp_fac
    -- Choose `ζ : ℂ` with `ζ ^ m = I / (-(p₁.eval 0) / q.eval 0)`.
    set c : ℂ := -(p₁.eval 0) / q.eval 0
    have hc_ne : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hp₁0_ne) hq0_ne
    have hdeg_pos : (X ^ m - C (Complex.I / c)).degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C hm_pos (Complex.I / c)]
      exact_mod_cast ne_of_gt hm_pos
    obtain ⟨ζ, hζ_root⟩ := IsAlgClosed.exists_root (X ^ m - C (Complex.I / c)) hdeg_pos
    have hζ_pow : ζ ^ m = Complex.I / c := by
      have h0 : ζ ^ m - Complex.I / c = 0 := by simpa [Polynomial.IsRoot] using hζ_root
      exact sub_eq_zero.mp h0
    -- Define `g(δ : ℝ) := -(p₁.eval (δ * ζ)) / q.eval (δ * ζ) * ζ ^ m`; `g 0 = I` has `Im = 1 > 0`.
    let g : ℝ → ℂ := fun δ => -(p₁.eval ((δ : ℂ) * ζ)) / q.eval ((δ : ℂ) * ζ) * ζ ^ m
    have hg_cont : ContinuousAt g 0 := by
      have h1 : Continuous (fun δ : ℝ => (δ : ℂ) * ζ) := Complex.continuous_ofReal.mul continuous_const
      have hp1c : ContinuousAt (fun δ : ℝ => -(p₁.eval ((δ : ℂ) * ζ))) 0 :=
        (p₁.continuous.comp h1).neg.continuousAt
      have hqc : ContinuousAt (fun δ : ℝ => q.eval ((δ : ℂ) * ζ)) 0 :=
        (q.continuous.comp h1).continuousAt
      have hq0' : q.eval (((0 : ℝ) : ℂ) * ζ) ≠ 0 := by simpa using hq0_ne
      exact (hp1c.div hqc hq0').mul continuousAt_const
    have hg0 : (g 0).im = 1 := by
      have : g 0 = Complex.I := by
        dsimp only [g]; simp only [Complex.ofReal_zero, zero_mul]
        change c * ζ ^ m = Complex.I
        rw [hζ_pow, mul_div_cancel₀ _ hc_ne]
      rw [this, Complex.I_im]
    -- Find `δ > 0` keeping `g δ ∈ ℍ`, `q(δ ζ) ≠ 0`, and `z k + δ ζ (y k - z k) ∈ ℍ` for all `k ∉ insert u U'`.
    have h_ev_g : ∀ᶠ δ : ℝ in nhds 0, 0 < (g δ).im :=
      (Complex.continuous_im.continuousAt.comp hg_cont).eventually (lt_mem_nhds (by change 0 < (g 0).im; linarith [hg0]))
    have h_ev_q : ∀ᶠ δ : ℝ in nhds 0, q.eval ((δ : ℂ) * ζ) ≠ 0 := by
      have h1 : Continuous (fun δ : ℝ => (δ : ℂ) * ζ) := Complex.continuous_ofReal.mul continuous_const
      exact (q.continuous.comp h1).continuousAt.eventually_ne (by simpa using hq0_ne)
    have h_ev_z : ∀ᶠ δ : ℝ in nhds 0, ∀ k : Fin n, k ∉ insert u U' →
        0 < (z k + ((δ : ℂ) * ζ) * (y k - z k)).im := by
      rw [Filter.eventually_all]
      intro k
      by_cases hk : k ∈ insert u U'
      · exact Filter.Eventually.of_forall fun _ h => False.elim (h hk)
      · have hcont : Continuous (fun δ : ℝ => (z k + ((δ : ℂ) * ζ) * (y k - z k)).im) :=
          Complex.continuous_im.comp
            (continuous_const.add ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const))
        have h0 : 0 < (z k + (((0 : ℝ) : ℂ) * ζ) * (y k - z k)).im := by
          simpa using hz k hk
        exact (hcont.continuousAt.eventually (lt_mem_nhds h0)).mono fun _ h _ => h
    have h_all := (h_ev_g.and h_ev_q).and h_ev_z
    rw [Metric.eventually_nhds_iff] at h_all
    rcases h_all with ⟨ε, hε_pos, hε⟩
    set δ : ℝ := ε / 2
    have hδ_pos : 0 < δ := by positivity
    have hδ_dist : dist δ 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; dsimp only [δ]; linarith
    obtain ⟨⟨hgδ_im, hqδ_ne⟩, hzδ_im⟩ := hε hδ_dist
    set s : ℂ := (δ : ℂ) * ζ
    set zm : ℂ := (x₀ u : ℂ) - p.eval s / q.eval s
    have hzm_sub : zm - (x₀ u : ℂ) = (δ : ℂ) ^ m * g δ := by
      dsimp only [zm, g, s]
      rw [hp_fac', eval_mul, eval_pow, eval_X, mul_pow]
      ring
    have hzm_im : 0 < zm.im := by
      have him : zm.im = (zm - (x₀ u : ℂ)).im := by simp
      rw [him, hzm_sub]
      have hcast : ((δ : ℂ) ^ m) = ((δ ^ m : ℝ) : ℂ) := (Complex.ofReal_pow δ m).symm
      rw [hcast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos (pow_pos hδ_pos m) hgδ_im
    have hzero' : srEvalC μ (Function.update (zLine s) u zm) = 0 := by
      rw [hdecomp s zm]
      have : zm - (x₀ u : ℂ) = -p.eval s / q.eval s := by dsimp only [zm]; ring
      rw [this, div_mul_cancel₀ _ hqδ_ne]; ring
    refine hIH (fun k => if k = u then zm else z k + s * (y k - z k)) (fun k hkU' => ?_) ?_
    · by_cases hku : k = u
      · simp [hku, hzm_im]
      · simp only [hku, ↓reduceIte]
        exact hzδ_im k (by simp [hku, hkU'])
    · convert hzero' using 2
      ext k; dsimp only [zLine]
      by_cases hkU' : k ∈ U'
      · have hku : k ≠ u := fun h => huU' (h ▸ hkU')
        simp [hkU', hku]
      · by_cases hku : k = u
        · subst hku; simp [hkU']
        · simp [hkU', hku]

/-- Univariate polynomial in `w` for a pair of distinct variables `j ≠ v` outside `R₁`. -/
noncomputable def blockPoly2 {n : ℕ} (μ : (Fin n → Bool) → ℝ) (x : Fin n → ℝ)
    (R₁ : Finset (Fin n)) (j v : Fin n) (bj bv : Bool) : ℝ[X] :=
  ∑ ω : Fin n → Bool,
    if ω j = bj ∧ ω v = bv then
      C (μ ω * ∏ k ∈ ((Finset.univ \ R₁).erase j).erase v, if ω k then x k else 1) *
        X ^ (R₁.filter fun r => ω r = true).card
    else 0

private lemma prod_filter_const {n : ℕ} (R₁ : Finset (Fin n)) (ω : Fin n → Bool) (w : ℝ) :
    (∏ r ∈ R₁, if ω r = true then w else (1 : ℝ)) = w ^ (R₁.filter fun r => ω r = true).card := by
  classical
  induction R₁ using Finset.induction with
  | empty => simp
  | insert r R' hr ih =>
    rw [Finset.prod_insert hr, Finset.filter_insert]
    by_cases hω : ω r = true
    · have hnot : r ∉ R'.filter (fun r => ω r = true) := by simp [hr]
      simp [hω, Finset.card_insert_of_notMem hnot, pow_succ', ih]
    · simp [hω, ih]

private lemma prod_filter_const_C {n : ℕ} (R₁ : Finset (Fin n)) (ω : Fin n → Bool) (w : ℂ) :
    (∏ r ∈ R₁, if ω r = true then w else (1 : ℂ)) = w ^ (R₁.filter fun r => ω r = true).card := by
  classical
  induction R₁ using Finset.induction with
  | empty => simp
  | insert r R' hr ih =>
    rw [Finset.prod_insert hr, Finset.filter_insert]
    by_cases hω : ω r = true
    · have hnot : r ∉ R'.filter (fun r => ω r = true) := by simp [hr]
      simp [hω, Finset.card_insert_of_notMem hnot, pow_succ', ih]
    · simp [hω, ih]

private lemma blockPoly2_eval {n : ℕ} (μ : (Fin n → Bool) → ℝ) (x : Fin n → ℝ)
    {R₁ : Finset (Fin n)} {j v : Fin n} (hjR : j ∉ R₁) (hvR : v ∉ R₁) (bj bv : Bool) (w : ℝ) :
    (blockPoly2 μ x R₁ j v bj bv).eval w =
      ∑ ω : Fin n → Bool,
        if ω j = bj ∧ ω v = bv then
          μ ω * ∏ k ∈ (Finset.univ.erase j).erase v, if ω k then (if k ∈ R₁ then w else x k) else 1
        else 0 := by
  dsimp only [blockPoly2]
  rw [← coe_evalRingHom, map_sum]; simp only [coe_evalRingHom]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs with hω
  · simp only [eval_mul, eval_C, eval_pow, eval_X, ← prod_filter_const, mul_assoc]
    congr 1
    have hdisj : Disjoint (((Finset.univ \ R₁).erase j).erase v) R₁ :=
      Finset.disjoint_left.mpr fun k hk hkR =>
        (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).2 hkR
    have hunion : (((Finset.univ \ R₁).erase j).erase v) ∪ R₁ = (Finset.univ.erase j).erase v := by
      ext k; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and, and_true]
      constructor
      · rintro (⟨hkv, hkj, _⟩ | hkR)
        · exact ⟨hkv, hkj⟩
        · exact ⟨fun h => hvR (h ▸ hkR), fun h => hjR (h ▸ hkR)⟩
      · rintro ⟨hkv, hkj⟩
        by_cases hkR : k ∈ R₁
        · exact Or.inr hkR
        · exact Or.inl ⟨hkv, hkj, hkR⟩
    rw [← hunion, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun k hk => ?_
      have hkR : k ∉ R₁ := (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).2
      simp [hkR]
    · refine Finset.prod_congr rfl fun k hk => ?_
      simp [hk]
  · simp

private lemma blockPoly2_aeval_decomp {n : ℕ} (μ : (Fin n → Bool) → ℝ) (x₀ : Fin n → ℝ)
    {R₁ : Finset (Fin n)} {j v : Fin n} (hjv : j ≠ v) (hjR : j ∉ R₁) (hvR : v ∉ R₁)
    (x y w : ℂ) :
    Polynomial.aeval w (blockPoly2 μ x₀ R₁ j v false false) +
      x * Polynomial.aeval w (blockPoly2 μ x₀ R₁ j v true false) +
      y * Polynomial.aeval w (blockPoly2 μ x₀ R₁ j v false true) +
      x * y * Polynomial.aeval w (blockPoly2 μ x₀ R₁ j v true true) =
    srEvalC μ (fun k => if k ∈ R₁ then w else if k = j then x else if k = v then y else (x₀ k : ℂ)) := by
  have haev : ∀ bj bv : Bool,
      Polynomial.aeval w (blockPoly2 μ x₀ R₁ j v bj bv) =
        ∑ ω : Fin n → Bool,
          if ω j = bj ∧ ω v = bv then
            (μ ω : ℂ) * ∏ k ∈ (Finset.univ.erase j).erase v,
              if ω k then (if k ∈ R₁ then w else (x₀ k : ℂ)) else 1
          else 0 := by
    intro bj bv
    dsimp only [blockPoly2]
    rw [map_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs with hω
    · simp only [map_mul, Polynomial.aeval_C, Complex.coe_algebraMap, map_pow, Polynomial.aeval_X,
        Complex.ofReal_prod, ← prod_filter_const_C, mul_assoc]
      congr 1
      have hdisj : Disjoint (((Finset.univ \ R₁).erase j).erase v) R₁ :=
        Finset.disjoint_left.mpr fun k hk hkR =>
          (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).2 hkR
      have hunion : (((Finset.univ \ R₁).erase j).erase v) ∪ R₁ = (Finset.univ.erase j).erase v := by
        ext k; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and, and_true]
        constructor
        · rintro (⟨hkv, hkj, _⟩ | hkR)
          · exact ⟨hkv, hkj⟩
          · exact ⟨fun h => hvR (h ▸ hkR), fun h => hjR (h ▸ hkR)⟩
        · rintro ⟨hkv, hkj⟩
          by_cases hkR : k ∈ R₁
          · exact Or.inr hkR
          · exact Or.inl ⟨hkv, hkj, hkR⟩
      rw [← hunion, Finset.prod_union hdisj]
      congr 1
      · refine Finset.prod_congr rfl fun k hk => ?_
        have hkR : k ∉ R₁ := (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).2
        cases ω k <;> simp [hkR]
      · refine Finset.prod_congr rfl fun k hk => ?_
        simp [hk]
    · simp
  rw [haev false false, haev true false, haev false true, haev true true]
  dsimp only [srEvalC]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hjmem : j ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ j
  have hvmem : v ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjv.symm, Finset.mem_univ v⟩
  have hprod :
      (∏ k : Fin n, if ω k then (if k ∈ R₁ then w else if k = j then x else if k = v then y else (x₀ k : ℂ)) else 1) =
      (if ω j then x else 1) * (if ω v then y else 1) *
        ∏ k ∈ (Finset.univ.erase j).erase v, if ω k then (if k ∈ R₁ then w else (x₀ k : ℂ)) else 1 := by
    rw [← Finset.mul_prod_erase Finset.univ _ hjmem, ← Finset.mul_prod_erase (Finset.univ.erase j) _ hvmem,
        ← mul_assoc]
    congr 1
    · congr 1
      · simp [hjR]
      · simp [hvR, hjv.symm]
    · refine Finset.prod_congr rfl fun k hk => ?_
      have hkv : k ≠ v := (Finset.mem_erase.mp hk).1
      have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hkv, hkj]
  rw [hprod]
  cases hωj : ω j <;> cases hωv : ω v <;> simp <;> ring

private lemma pow_card_eq_sum_powerset {n : ℕ} (R₁ A : Finset (Fin n)) (hAR : A ⊆ R₁) (w : ℝ) :
    w ^ A.card =
      ∑ T ∈ R₁.powerset, if A ⊆ T then w ^ T.card * (1 - w) ^ (R₁ \ T).card else 0 := by
  classical
  have hbin : ∀ U : Finset (Fin n),
      (∑ S ∈ U.powerset, w ^ S.card * (1 - w) ^ (U \ S).card) = 1 := by
    intro U
    induction U using Finset.induction with
    | empty => simp
    | insert a U' ha ih =>
      have hdisj : Disjoint U'.powerset (U'.powerset.image (insert a)) :=
        Finset.disjoint_left.mpr fun S hS1 hS2 => by
          rcases Finset.mem_image.mp hS2 with ⟨S', _, rfl⟩
          exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a S'))
      rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image]
      · have h1 : (∑ S ∈ U'.powerset, w ^ S.card * (1 - w) ^ (insert a U' \ S).card) =
            (1 - w) * ∑ S ∈ U'.powerset, w ^ S.card * (1 - w) ^ (U' \ S).card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
          have hsdiff : insert a U' \ S = insert a (U' \ S) := by
            ext k; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hk, hkS⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hk, hkS⟩
            · rintro (rfl | ⟨hk, hkS⟩)
              · exact ⟨Or.inl rfl, haS⟩
              · exact ⟨Or.inr hk, hkS⟩
          have ha_not : a ∉ U' \ S := fun h => ha (Finset.mem_sdiff.mp h).1
          rw [hsdiff, Finset.card_insert_of_notMem ha_not, pow_succ']; ring
        have h2 : (∑ S ∈ U'.powerset, w ^ (insert a S).card * (1 - w) ^ (insert a U' \ insert a S).card) =
            w * ∑ S ∈ U'.powerset, w ^ S.card * (1 - w) ^ (U' \ S).card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
          have hsdiff : insert a U' \ insert a S = U' \ S := by
            ext k; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hk, hnot⟩
              · exact False.elim (hnot (Or.inl rfl))
              · exact ⟨hk, fun h => hnot (Or.inr h)⟩
            · rintro ⟨hk, hkS⟩
              refine ⟨Or.inr hk, ?_⟩
              rintro (rfl | h)
              · exact ha hk
              · exact hkS h
          rw [Finset.card_insert_of_notMem haS, hsdiff, pow_succ']; ring
        rw [h1, h2, ih]; ring
      · intro S₁ hS₁ S₂ hS₂ hEq
        have ha1 : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
        have ha2 : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
        have := congr_arg (fun s => Finset.erase s a) hEq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
  rw [← Finset.sum_filter]
  calc w ^ A.card = w ^ A.card * ∑ S ∈ (R₁ \ A).powerset, w ^ S.card * (1 - w) ^ ((R₁ \ A) \ S).card := by
        rw [hbin (R₁ \ A), mul_one]
    _ = ∑ S ∈ (R₁ \ A).powerset, w ^ A.card * (w ^ S.card * (1 - w) ^ ((R₁ \ A) \ S).card) := Finset.mul_sum _ _ _
    _ = ∑ T ∈ R₁.powerset.filter (fun T => A ⊆ T), w ^ T.card * (1 - w) ^ (R₁ \ T).card := by
        refine Finset.sum_bij (fun S _ => A ∪ S) ?_ ?_ ?_ ?_
        · intro S hS
          have hS' : S ⊆ R₁ \ A := Finset.mem_powerset.mp hS
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.union_subset hAR (hS'.trans Finset.sdiff_subset)), Finset.subset_union_left⟩
        · intro S₁ hS₁ S₂ hS₂ hEq
          have hd1 : Disjoint A S₁ := Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hS₁) disjoint_sdiff_self_right
          have hd2 : Disjoint A S₂ := Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hS₂) disjoint_sdiff_self_right
          have := congr_arg (fun T => T \ A) hEq
          simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using this
        · intro T hT
          have hTR : T ⊆ R₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
          have hAT : A ⊆ T := (Finset.mem_filter.mp hT).2
          exact ⟨T \ A, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hTR (Finset.Subset.refl A)),
            Finset.union_sdiff_of_subset hAT⟩
        · intro S hS
          have hS' : S ⊆ R₁ \ A := Finset.mem_powerset.mp hS
          have hd : Disjoint A S := Finset.disjoint_of_subset_right hS' disjoint_sdiff_self_right
          have hsdiff : (R₁ \ A) \ S = R₁ \ (A ∪ S) := by
            ext k; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
          rw [Finset.card_union_of_disjoint hd, pow_add, hsdiff]
          ring

/-- For `t < diagRoot μ e f (B ∪ R₁)`, `P₀₀(w) > 0` on ALL of `w ∈ [0, 1]`. -/
private lemma blockPoly2_00_pos_Icc {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    {e f j v : Fin n} (hef : e ≠ f) (hje : j ≠ e) (hjf : j ≠ f) (hve : v ≠ e) (hvf : v ≠ f)
    {B R₁ : Finset (Fin n)} (hBR₁ : Disjoint B R₁)
    (heU : e ∉ B ∪ R₁) (hfU : f ∉ B ∪ R₁) (hjU : j ∉ B ∪ R₁) (hvU : v ∉ B ∪ R₁)
    (hp2B : 0 < coeffEF μ e f B true true) {t : ℝ} (ht : t < diagRoot μ e f (B ∪ R₁))
    {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    0 < (blockPoly2 μ (diagVec e f t B) R₁ j v false false).eval w := by
  have hjR : j ∉ R₁ := fun h => hjU (Finset.mem_union_right B h)
  have hvR : v ∉ R₁ := fun h => hvU (Finset.mem_union_right B h)
  have hjB : j ∉ B := fun h => hjU (Finset.mem_union_left R₁ h)
  have hvB : v ∉ B := fun h => hvU (Finset.mem_union_left R₁ h)
  have hconv : (blockPoly2 μ (diagVec e f t B) R₁ j v false false).eval w =
      ∑ T ∈ R₁.powerset, w ^ T.card * (1 - w) ^ (R₁ \ T).card * diagQuad μ e f (B ∪ T) t := by
    dsimp only [blockPoly2, diagQuad, srEvalR]
    rw [← coe_evalRingHom, map_sum]; simp only [coe_evalRingHom]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hcond : ω j = false ∧ ω v = false ∧ ∀ k, k ∉ B ∪ R₁ → k ≠ e → k ≠ f → ω k = false
    · rcases hcond with ⟨hωj, hωv, hout⟩
      simp only [hωj, hωv, and_self, ↓reduceIte, eval_mul, eval_C, eval_pow, eval_X]
      set A := R₁.filter fun r => ω r = true
      rw [pow_card_eq_sum_powerset R₁ A (Finset.filter_subset _ R₁) w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hTR : T ⊆ R₁ := Finset.mem_powerset.mp hT
      by_cases hAT : A ⊆ T
      · simp only [hAT, ↓reduceIte]
        have hprod_eq : (∏ k ∈ ((Finset.univ \ R₁).erase j).erase v, if ω k then diagVec e f t B k else 1) =
            ∏ k : Fin n, if ω k then diagVec e f t (B ∪ T) k else 1 := by
          symm
          have hsub : (((Finset.univ \ R₁).erase j).erase v) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.prod_subset hsub]
          · refine Finset.prod_congr rfl fun k hk => ?_
            have hkR : k ∉ R₁ := (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).2
            have hkT : k ∉ T := fun h => hkR (hTR h)
            simp [diagVec, hkT]
          · intro k _ hk_not
            by_cases hkv : k = v
            · subst hkv; simp [hωv]
            · by_cases hkj : k = j
              · subst hkj; simp [hωj]
              · have hkR : k ∈ R₁ := by
                  by_contra hkR
                  exact hk_not (Finset.mem_erase.mpr ⟨hkv, Finset.mem_erase.mpr ⟨hkj,
                    Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkR⟩⟩⟩)
                by_cases hωk : ω k = true
                · have hkT : k ∈ T := hAT (Finset.mem_filter.mpr ⟨hkR, hωk⟩)
                  have hke : k ≠ e := fun h => heU (Finset.mem_union_right B (h ▸ hkR))
                  have hkf : k ≠ f := fun h => hfU (Finset.mem_union_right B (h ▸ hkR))
                  simp [hωk, diagVec, hke, hkf, hkT]
                · simp [hωk]
        rw [hprod_eq]; ring
      · simp only [hAT, ↓reduceIte, mul_zero]
        obtain ⟨r, hrA, hrT⟩ := Finset.not_subset.mp hAT
        have hrR : r ∈ R₁ := (Finset.mem_filter.mp hrA).1
        have hωr : ω r = true := (Finset.mem_filter.mp hrA).2
        have hre : r ≠ e := fun h => heU (Finset.mem_union_right B (h ▸ hrR))
        have hrf : r ≠ f := fun h => hfU (Finset.mem_union_right B (h ▸ hrR))
        have hrB : r ∉ B := Finset.disjoint_right.mp hBR₁ hrR
        have hprod0 : (∏ k : Fin n, if ω k then diagVec e f t (B ∪ T) k else 1) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hωr, diagVec, hre, hrf, hrB, hrT])
        rw [hprod0, mul_zero, mul_zero]
    · have hL : (if ω j = false ∧ ω v = false then
          C (μ ω * ∏ k ∈ ((Finset.univ \ R₁).erase j).erase v, if ω k then diagVec e f t B k else 1) *
            X ^ (R₁.filter fun r => ω r = true).card else 0).eval w = 0 := by
        by_cases hωjv : ω j = false ∧ ω v = false
        · simp only [hωjv, and_self, ↓reduceIte, eval_mul, eval_C, eval_pow, eval_X]
          have hex : ∃ k, k ∉ B ∪ R₁ ∧ k ≠ e ∧ k ≠ f ∧ ω k = true := by
            by_contra hall; push Not at hall
            exact hcond ⟨hωjv.1, hωjv.2, fun k hk hke hkf => by
              cases h : ω k with
              | false => rfl
              | true => exact False.elim (hall k hk hke hkf h)⟩
          rcases hex with ⟨k, hkU, hke, hkf, hωk⟩
          have hkj : k ≠ j := fun h => by rw [h, hωjv.1] at hωk; exact Bool.false_ne_true hωk
          have hkv : k ≠ v := fun h => by rw [h, hωjv.2] at hωk; exact Bool.false_ne_true hωk
          have hkR : k ∉ R₁ := fun h => hkU (Finset.mem_union_right B h)
          have hkB : k ∉ B := fun h => hkU (Finset.mem_union_left R₁ h)
          have hk_mem : k ∈ ((Finset.univ \ R₁).erase j).erase v :=
            Finset.mem_erase.mpr ⟨hkv, Finset.mem_erase.mpr ⟨hkj, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkR⟩⟩⟩
          have hprod0 : (∏ m ∈ ((Finset.univ \ R₁).erase j).erase v, if ω m then diagVec e f t B m else 1) = 0 :=
            Finset.prod_eq_zero hk_mem (by simp [hωk, diagVec, hke, hkf, hkB])
          rw [hprod0, mul_zero, zero_mul]
        · simp [hωjv]
      have hR : (∑ T ∈ R₁.powerset,
          w ^ T.card * (1 - w) ^ (R₁ \ T).card * (μ ω * ∏ k : Fin n, if ω k then diagVec e f t (B ∪ T) k else 1)) = 0 := by
        refine Finset.sum_eq_zero fun T hT => ?_
        have hTR : T ⊆ R₁ := Finset.mem_powerset.mp hT
        have hjT : j ∉ T := fun h => hjR (hTR h)
        have hvT : v ∉ T := fun h => hvR (hTR h)
        have hprod0 : (∏ k : Fin n, if ω k then diagVec e f t (B ∪ T) k else 1) = 0 := by
          by_cases hωj : ω j = true
          · exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hωj, diagVec, hje, hjf, hjB, hjT])
          · by_cases hωv : ω v = true
            · exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hωv, diagVec, hve, hvf, hvB, hvT])
            · have hωj' : ω j = false := by cases h : ω j <;> simp_all
              have hωv' : ω v = false := by cases h : ω v <;> simp_all
              have hex : ∃ k, k ∉ B ∪ R₁ ∧ k ≠ e ∧ k ≠ f ∧ ω k = true := by
                by_contra hall; push Not at hall
                exact hcond ⟨hωj', hωv', fun k hk hke hkf => by
                  cases h : ω k with
                  | false => rfl
                  | true => exact False.elim (hall k hk hke hkf h)⟩
              rcases hex with ⟨k, hkU, hke, hkf, hωk⟩
              have hkB : k ∉ B := fun h => hkU (Finset.mem_union_left R₁ h)
              have hkT : k ∉ T := fun h => hkU (Finset.mem_union_right B (hTR h))
              exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hωk, diagVec, hke, hkf, hkB, hkT])
        rw [hprod0, mul_zero, mul_zero]
      rw [hL, hR]
  rw [hconv]
  have hQpos : ∀ T ∈ R₁.powerset, 0 < diagQuad μ e f (B ∪ T) t := by
    intro T hT
    have hTR : T ⊆ R₁ := Finset.mem_powerset.mp hT
    have hsub : B ∪ T ⊆ B ∪ R₁ := Finset.union_subset_union_right hTR
    have hp2T : 0 < coeffEF μ e f (B ∪ T) true true :=
      lt_of_lt_of_le hp2B (coeffEF_mono hSR.1 Finset.subset_union_left true true)
    have htT : t < diagRoot μ e f (B ∪ T) :=
      lt_of_lt_of_le ht (diagRoot_mono_subset hSR hef hsub heU hfU hp2T)
    exact diagQuad_pos_of_lt_root hSR hef (B ∪ T) hp2T htT
  have hw0 : 0 ≤ w := hw.1
  have hw1 : 0 ≤ 1 - w := sub_nonneg.mpr hw.2
  have hsum_w : (∑ T ∈ R₁.powerset, w ^ T.card * (1 - w) ^ (R₁ \ T).card) = 1 := by
    have h := pow_card_eq_sum_powerset R₁ ∅ (Finset.empty_subset R₁) w
    simp at h; exact h.symm
  have hterms_nn : ∀ T ∈ R₁.powerset, 0 ≤ w ^ T.card * (1 - w) ^ (R₁ \ T).card * diagQuad μ e f (B ∪ T) t :=
    fun T hT => mul_nonneg (mul_nonneg (pow_nonneg hw0 _) (pow_nonneg hw1 _)) (le_of_lt (hQpos T hT))
  have hex_pos : ∃ T ∈ R₁.powerset, 0 < w ^ T.card * (1 - w) ^ (R₁ \ T).card := by
    by_contra hall; push Not at hall
    have hle : (∑ T ∈ R₁.powerset, w ^ T.card * (1 - w) ^ (R₁ \ T).card) ≤ 0 :=
      Finset.sum_nonpos fun T hT => hall T hT
    linarith
  rcases hex_pos with ⟨T₀, hT₀, hpos₀⟩
  exact Finset.sum_pos' hterms_nn ⟨T₀, hT₀, mul_pos hpos₀ (hQpos T₀ hT₀)⟩

/-- **Half-Line `F₁` Rayleigh Inequality (`srF1_rayleigh_of_lt_root`)**:
For ANY Strongly Rayleigh measure `μ`, `t < diagRoot μ e f (B ∪ R₁)`, and `c₁ ≥ 0`:
`srF1 μ e f (insert v (insert j B)) R₁ c₁ t * srF1 μ e f B R₁ c₁ t ≤
 srF1 μ e f (insert j B) R₁ c₁ t * srF1 μ e f (insert v B) R₁ c₁ t`.
Proved directly from `stronglyRayleigh_lower_cutoff_rr2` (PR #188) + `srEvalC_real_spec_ne_zero`! -/
theorem srF1_rayleigh_of_lt_root {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    {e f j v : Fin n} (hef : e ≠ f) (hjv : j ≠ v)
    (hje : j ≠ e) (hjf : j ≠ f) (hve : v ≠ e) (hvf : v ≠ f)
    {B R₁ : Finset (Fin n)} (hBR₁ : Disjoint B R₁)
    (heU : e ∉ B ∪ R₁) (hfU : f ∉ B ∪ R₁) (hjU : j ∉ B ∪ R₁) (hvU : v ∉ B ∪ R₁)
    (hp2B : 0 < coeffEF μ e f B true true) {c₁ : ℝ} (hc₁0 : 0 ≤ c₁)
    {t : ℝ} (ht : t < diagRoot μ e f (B ∪ R₁)) :
    srF1 μ e f (insert v (insert j B)) R₁ c₁ t * srF1 μ e f B R₁ c₁ t ≤
      srF1 μ e f (insert j B) R₁ c₁ t * srF1 μ e f (insert v B) R₁ c₁ t := by
  have hjR : j ∉ R₁ := fun h => hjU (Finset.mem_union_right B h)
  have hvR : v ∉ R₁ := fun h => hvU (Finset.mem_union_right B h)
  have hjB : j ∉ B := fun h => hjU (Finset.mem_union_left R₁ h)
  have hvB : v ∉ B := fun h => hvU (Finset.mem_union_left R₁ h)
  let x₀ : Fin n → ℝ := diagVec e f t B
  let P₀₀ : ℝ[X] := blockPoly2 μ x₀ R₁ j v false false
  let P₁₀ : ℝ[X] := blockPoly2 μ x₀ R₁ j v true false
  let P₀₁ : ℝ[X] := blockPoly2 μ x₀ R₁ j v false true
  let P₁₁ : ℝ[X] := blockPoly2 μ x₀ R₁ j v true true
  have hP00_pos : ∀ w ∈ Set.Icc (0 : ℝ) 1, 0 < P₀₀.eval w :=
    fun w hw => blockPoly2_00_pos_Icc hSR hef hje hjf hve hvf hBR₁ heU hfU hjU hvU hp2B ht hw
  have haev_R : ∀ (P : ℝ[X]) (r : ℝ), Polynomial.aeval (r : ℂ) P = ((P.eval r : ℝ) : ℂ) := by
    intro P r
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial m a => simp [Polynomial.aeval_monomial, Complex.coe_algebraMap]
  -- Verify `IsRealStable3Multiaffine P₀₀ P₁₀ P₀₁ P₁₁` via `srEvalC_real_spec_ne_zero`!
  have hRS : IsRealStable3Multiaffine P₀₀ P₁₀ P₀₁ P₁₁ := by
    intro x y w hx hy hw
    rw [blockPoly2_aeval_decomp μ x₀ hjv hjR hvR x y w]
    let U : Finset (Fin n) := Finset.univ \ (insert v (insert j R₁))
    have hne_wit : ∃ y₀ : Fin n → ℂ, srEvalC μ (fun k => if k ∈ U then (x₀ k : ℂ) else y₀ k) ≠ 0 := by
      refine ⟨fun _ => 0, ?_⟩
      have h0 : srEvalC μ (fun k => if k ∈ U then (x₀ k : ℂ) else (0 : ℂ)) = ((P₀₀.eval 0 : ℝ) : ℂ) := by
        have hdecomp0 := blockPoly2_aeval_decomp μ x₀ hjv hjR hvR 0 0 0
        have h00 : Polynomial.aeval ((0 : ℝ) : ℂ) P₀₀ = ((P₀₀.eval 0 : ℝ) : ℂ) := haev_R P₀₀ 0
        simp only [Complex.ofReal_zero] at h00
        simp only [zero_mul, add_zero] at hdecomp0
        rw [h00] at hdecomp0
        convert hdecomp0.symm using 2
        ext k; dsimp only [U]
        by_cases hkR : k ∈ R₁
        · simp [hkR]
        · by_cases hkj : k = j
          · simp [hkj]
          · by_cases hkv : k = v
            · simp [hkv]
            · simp [hkv, hkj, hkR]
      rw [h0]
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (hP00_pos 0 ⟨le_rfl, zero_le_one⟩))
    have hspec := srEvalC_real_spec_ne_zero hSR U x₀ hne_wit
      (fun k => if k ∈ R₁ then w else if k = j then x else if k = v then y else 0)
      (fun k hkU => by
        have hk : k ∈ insert v (insert j R₁) := by
          by_contra hnot
          exact hkU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hnot⟩)
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · simp [hvR, hjv.symm, hy]
        · rcases Finset.mem_insert.mp hk' with rfl | hkR
          · simp [hjR, hx]
          · simp [hkR, hw])
    convert hspec using 2
    ext k; dsimp only [U]
    by_cases hkR : k ∈ R₁
    · simp [hkR]
    · by_cases hkj : k = j
      · simp [hkj]
      · by_cases hkv : k = v
        · simp [hkv]
        · simp [hkv, hkj, hkR]
  -- Apply `stronglyRayleigh_lower_cutoff_rr2` (PR #188) with `α = 1 - c₁ ≤ 1` (`c = 1 - α = c₁`)!
  have hrr2 := stronglyRayleigh_lower_cutoff_rr2 hRS hP00_pos (α := 1 - c₁) (by linarith)
  simp only [sub_sub_cancel] at hrr2
  -- Identify `P₀₀(1) - c₁ P₀₀(0)`, etc., with `srF1`!
  have hQ_eval : ∀ (bj bv : Bool) (w : ℝ) (S : Finset (Fin n)),
      (S = if w = 1 then B ∪ R₁ else B) →
      (w = 0 ∨ w = 1) →
      diagQuad μ e f (if bj then (if bv then insert v (insert j S) else insert j S)
                      else (if bv then insert v S else S)) t =
      (P₀₀.eval w) + (if bj then P₁₀.eval w else 0) + (if bv then P₀₁.eval w else 0) +
        (if bj ∧ bv then P₁₁.eval w else 0) := by
    intro bj bv w S hS hw01
    have hdecomp := blockPoly2_aeval_decomp μ x₀ hjv hjR hvR
      (if bj then (1 : ℂ) else 0) (if bv then (1 : ℂ) else 0) (w : ℂ)
    have hL : (diagQuad μ e f (if bj then (if bv then insert v (insert j S) else insert j S)
                else (if bv then insert v S else S)) t : ℂ) =
        srEvalC μ (fun k => if k ∈ R₁ then (w : ℂ)
          else if k = j then (if bj then 1 else 0)
          else if k = v then (if bv then 1 else 0)
          else (x₀ k : ℂ)) := by
      dsimp only [diagQuad]
      rw [← srEvalC_ofReal]
      congr 1; ext k
      by_cases hkR : k ∈ R₁
      · have hke : k ≠ e := fun h => heU (Finset.mem_union_right B (h ▸ hkR))
        have hkf : k ≠ f := fun h => hfU (Finset.mem_union_right B (h ▸ hkR))
        have hkj : k ≠ j := fun h => hjR (h ▸ hkR)
        have hkv : k ≠ v := fun h => hvR (h ▸ hkR)
        have hkB : k ∉ B := Finset.disjoint_right.mp hBR₁ hkR
        rcases hw01 with rfl | rfl <;> subst hS <;> cases bj <;> cases bv <;>
          simp [diagVec, hke, hkf, hkj, hkv, hkB, hkR]
      · by_cases hkj : k = j
        · subst hkj
          rcases hw01 with rfl | rfl <;> subst hS <;> cases bj <;> cases bv <;>
            simp [diagVec, hje, hjf, hjR, hjB, hjv]
        · by_cases hkv : k = v
          · subst hkv
            rcases hw01 with rfl | rfl <;> subst hS <;> cases bj <;> cases bv <;>
              simp [diagVec, hve, hvf, hvR, hvB, hjv.symm]
          · rcases hw01 with rfl | rfl <;> subst hS <;> cases bj <;> cases bv <;>
              simp [diagVec, x₀, hkR, hkj, hkv]
    have hR : (P₀₀.eval w + (if bj then P₁₀.eval w else 0) + (if bv then P₀₁.eval w else 0) +
          (if bj ∧ bv then P₁₁.eval w else 0) : ℝ) =
        (Polynomial.aeval (w : ℂ) P₀₀ + (if bj then (1 : ℂ) else 0) * Polynomial.aeval (w : ℂ) P₁₀ +
          (if bv then (1 : ℂ) else 0) * Polynomial.aeval (w : ℂ) P₀₁ +
          (if bj then (1 : ℂ) else 0) * (if bv then (1 : ℂ) else 0) * Polynomial.aeval (w : ℂ) P₁₁).re := by
      rw [haev_R P₀₀ w, haev_R P₁₀ w, haev_R P₀₁ w, haev_R P₁₁ w]
      cases bj <;> cases bv <;> simp
    have hL' := congr_arg Complex.re hL
    rw [Complex.ofReal_re, ← hdecomp] at hL'
    rw [hL', ← hR]
  have hF00 : srF1 μ e f B R₁ c₁ t = P₀₀.eval 1 - c₁ * P₀₀.eval 0 := by
    dsimp only [srF1]
    have h1 := hQ_eval false false 1 (B ∪ R₁) (by simp) (Or.inr rfl)
    have h0 := hQ_eval false false 0 B (by simp) (Or.inl rfl)
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, false_and] at h1 h0
    rw [h1, h0]
  have hF10 : srF1 μ e f (insert j B) R₁ c₁ t =
      (P₀₀.eval 1 - c₁ * P₀₀.eval 0) + (P₁₀.eval 1 - c₁ * P₁₀.eval 0) := by
    dsimp only [srF1]
    have hU : insert j B ∪ R₁ = insert j (B ∪ R₁) := by ext k; simp [Finset.mem_union, Finset.mem_insert]
    rw [hU]
    have h1 := hQ_eval true false 1 (B ∪ R₁) (by simp) (Or.inr rfl)
    have h0 := hQ_eval true false 0 B (by simp) (Or.inl rfl)
    simp only [↓reduceIte, Bool.false_eq_true, add_zero, and_false] at h1 h0
    rw [h1, h0]; ring
  have hF01 : srF1 μ e f (insert v B) R₁ c₁ t =
      (P₀₀.eval 1 - c₁ * P₀₀.eval 0) + (P₀₁.eval 1 - c₁ * P₀₁.eval 0) := by
    dsimp only [srF1]
    have hU : insert v B ∪ R₁ = insert v (B ∪ R₁) := by ext k; simp [Finset.mem_union, Finset.mem_insert]
    rw [hU]
    have h1 := hQ_eval false true 1 (B ∪ R₁) (by simp) (Or.inr rfl)
    have h0 := hQ_eval false true 0 B (by simp) (Or.inl rfl)
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, false_and] at h1 h0
    rw [h1, h0]; ring
  have hF11 : srF1 μ e f (insert v (insert j B)) R₁ c₁ t =
      (P₀₀.eval 1 - c₁ * P₀₀.eval 0) + (P₁₀.eval 1 - c₁ * P₁₀.eval 0) +
      (P₀₁.eval 1 - c₁ * P₀₁.eval 0) + (P₁₁.eval 1 - c₁ * P₁₁.eval 0) := by
    dsimp only [srF1]
    have hU : insert v (insert j B) ∪ R₁ = insert v (insert j (B ∪ R₁)) := by
      ext k; simp [Finset.mem_union, Finset.mem_insert]
    rw [hU]
    have h1 := hQ_eval true true 1 (B ∪ R₁) (by simp) (Or.inr rfl)
    have h0 := hQ_eval true true 0 B (by simp) (Or.inl rfl)
    simp only [↓reduceIte, and_self] at h1 h0
    rw [h1, h0]; ring
  rw [hF00, hF10, hF01, hF11]
  linarith

/-! ## Part 2: Telescoped `F₁` Rayleigh Ratio & Root Monotonicity of `F₂` -/

/-- Helper: `srF1 μ e f (insert v B) R₁ c₁ (srA1Root μ e f B R₁ c₁) ≤ 0`. -/
private lemma srF1_insert_le_zero_at_root {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    {e f v : Fin n} (hef : e ≠ f) (hve : v ≠ e) (hvf : v ≠ f)
    {B R₁ : Finset (Fin n)} (hBR₁ : Disjoint B R₁)
    (heU : e ∉ B ∪ R₁) (hfU : f ∉ B ∪ R₁) (hvU : v ∉ B ∪ R₁)
    {c₁ : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1)
    (hp2B : 0 < coeffEF μ e f B true true) :
    srF1 μ e f (insert v B) R₁ c₁ (srA1Root μ e f B R₁ c₁) ≤ 0 := by
  have hvB : v ∉ B := fun h => hvU (Finset.mem_union_left R₁ h)
  have hprops := srF1_root_props hSR hef heU hfU hc₁0 hc₁1 hp2B
  set a₁ := srA1Root μ e f B R₁ c₁
  set r₁ := diagRoot μ e f (B ∪ R₁)
  have hp2U : 0 < coeffEF μ e f (B ∪ R₁) true true :=
    lt_of_lt_of_le hp2B (coeffEF_mono hSR.1 Finset.subset_union_left true true)
  have hins_U : insert v B ∪ R₁ = insert v (B ∪ R₁) := Finset.insert_union v B R₁
  by_cases hQB_pos : 0 < diagQuad μ e f B a₁
  · have hcross : ∀ t : ℝ, t < a₁ →
        (diagQuad μ e f (insert v (B ∪ R₁)) t - diagQuad μ e f (B ∪ R₁) t) * diagQuad μ e f B t ≤
        (diagQuad μ e f (insert v B) t - diagQuad μ e f B t) * diagQuad μ e f (B ∪ R₁) t := by
      intro t ht
      have htr : t < r₁ := lt_of_lt_of_le ht hprops.2.1
      have hrat := rayleigh_ratio_antitone hSR hef hve hvf hBR₁ heU hfU hvU hp2B htr
      have hQU : 0 < diagQuad μ e f (B ∪ R₁) t := diagQuad_pos_of_lt_root hSR hef (B ∪ R₁) hp2U htr
      have hQB : 0 < diagQuad μ e f B t :=
        diagQuad_pos_of_lt_root hSR hef B hp2B
          (lt_of_lt_of_le htr (diagRoot_mono_subset hSR hef Finset.subset_union_left heU hfU hp2B))
      exact (div_le_div_iff₀ hQU hQB).mp hrat
    have hcontL : Continuous (fun t =>
        (diagQuad μ e f (insert v (B ∪ R₁)) t - diagQuad μ e f (B ∪ R₁) t) * diagQuad μ e f B t) := by
      simp_rw [diagQuad_eq_quad μ hef (insert v (B ∪ R₁)),
        diagQuad_eq_quad μ hef (B ∪ R₁), diagQuad_eq_quad μ hef B]; fun_prop
    have hcontR : Continuous (fun t =>
        (diagQuad μ e f (insert v B) t - diagQuad μ e f B t) * diagQuad μ e f (B ∪ R₁) t) := by
      simp_rw [diagQuad_eq_quad μ hef (insert v B),
        diagQuad_eq_quad μ hef B, diagQuad_eq_quad μ hef (B ∪ R₁)]; fun_prop
    have : Filter.NeBot (nhdsWithin a₁ (Set.Iio a₁)) := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio]; exact Set.mem_Iic.mpr le_rfl
    have hlim := le_of_tendsto_of_tendsto
      ((hcontL.tendsto a₁).mono_left (nhdsWithin_le_nhds (s := Set.Iio a₁)))
      ((hcontR.tendsto a₁).mono_left (nhdsWithin_le_nhds (s := Set.Iio a₁)))
      (by filter_upwards [self_mem_nhdsWithin] with t ht; exact hcross t (Set.mem_Iio.mp ht))
    have hQU_eq : diagQuad μ e f (B ∪ R₁) a₁ = c₁ * diagQuad μ e f B a₁ := by
      have h0 := hprops.1; dsimp only [srF1] at h0; linarith
    dsimp only [srF1]; rw [hins_U]
    rw [hQU_eq] at hlim
    nlinarith only [hlim, hQB_pos, hQU_eq]
  · have hQB_zero : diagQuad μ e f B a₁ = 0 := by
      have hnn : 0 ≤ diagQuad μ e f B a₁ := by
        have hcont : Continuous (fun t => diagQuad μ e f B t) := by
          simp_rw [diagQuad_eq_quad μ hef B]; fun_prop
        have hr_le := le_trans hprops.2.1 (diagRoot_mono_subset hSR hef Finset.subset_union_left heU hfU hp2B)
        have : Filter.NeBot (nhdsWithin a₁ (Set.Iio a₁)) := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio]; exact Set.mem_Iic.mpr le_rfl
        exact ge_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (by filter_upwards [self_mem_nhdsWithin] with t ht
              exact le_of_lt (diagQuad_pos_of_lt_root hSR hef B hp2B (lt_of_lt_of_le (Set.mem_Iio.mp ht) hr_le)))
      linarith
    have hQU_zero : diagQuad μ e f (B ∪ R₁) a₁ = 0 := by
      have h0 := hprops.1; dsimp only [srF1] at h0; rw [hQB_zero] at h0; linarith
    have ha₁_eq_rB : a₁ = diagRoot μ e f B := by
      have hle := le_trans hprops.2.1 (diagRoot_mono_subset hSR hef Finset.subset_union_left heU hfU hp2B)
      by_contra hne
      linarith [diagQuad_pos_of_lt_root hSR hef B hp2B (lt_of_le_of_ne hle hne)]
    have ha₁_eq_r1 : a₁ = r₁ := by
      by_contra hne
      linarith [diagQuad_pos_of_lt_root hSR hef (B ∪ R₁) hp2U (lt_of_le_of_ne hprops.2.1 hne)]
    have hGB_le : diagQuad μ e f (insert v B) a₁ ≤ 0 := by
      rw [ha₁_eq_rB]; exact (diagQuad_insert_le_zero_at_root hSR hef hve hvf hvB hp2B).2
    by_cases hGB_neg : diagQuad μ e f (insert v B) a₁ < 0
    · have hcontGB : Continuous (fun t => diagQuad μ e f (insert v B) t - diagQuad μ e f B t) := by
        simp_rw [diagQuad_eq_quad μ hef (insert v B), diagQuad_eq_quad μ hef B]; fun_prop
      have hcontGU : Continuous (fun t => diagQuad μ e f (insert v (B ∪ R₁)) t - diagQuad μ e f (B ∪ R₁) t) := by
        simp_rw [diagQuad_eq_quad μ hef (insert v (B ∪ R₁)), diagQuad_eq_quad μ hef (B ∪ R₁)]; fun_prop
      have hev_neg : ∀ᶠ t in nhdsWithin a₁ (Set.Iio a₁),
          diagQuad μ e f (insert v B) t - diagQuad μ e f B t < 0 :=
        nhdsWithin_le_nhds (hcontGB.continuousAt.eventually
          (isOpen_Iio.mem_nhds (by dsimp only; rw [hQB_zero, sub_zero]; exact hGB_neg)))
      have hev_le : ∀ᶠ t in nhdsWithin a₁ (Set.Iio a₁),
          diagQuad μ e f (insert v (B ∪ R₁)) t - diagQuad μ e f (B ∪ R₁) t ≤
            c₁ * (diagQuad μ e f (insert v B) t - diagQuad μ e f B t) := by
        filter_upwards [self_mem_nhdsWithin, hev_neg] with t ht hgb
        have ht' : t < a₁ := Set.mem_Iio.mp ht
        have htr : t < r₁ := lt_of_lt_of_le ht' hprops.2.1
        have hrat := rayleigh_ratio_antitone hSR hef hve hvf hBR₁ heU hfU hvU hp2B htr
        have hQU : 0 < diagQuad μ e f (B ∪ R₁) t := diagQuad_pos_of_lt_root hSR hef (B ∪ R₁) hp2U htr
        have hQB : 0 < diagQuad μ e f B t :=
          diagQuad_pos_of_lt_root hSR hef B hp2B
            (lt_of_lt_of_le htr (diagRoot_mono_subset hSR hef Finset.subset_union_left heU hfU hp2B))
        have hF1pos : 0 < srF1 μ e f B R₁ c₁ t := hprops.2.2.2 t ht'
        have hgt : c₁ < diagQuad μ e f (B ∪ R₁) t / diagQuad μ e f B t := by
          rw [lt_div_iff₀ hQB]; dsimp only [srF1] at hF1pos; linarith
        have h1 : diagQuad μ e f (insert v (B ∪ R₁)) t - diagQuad μ e f (B ∪ R₁) t ≤
            (diagQuad μ e f (B ∪ R₁) t / diagQuad μ e f B t) *
              (diagQuad μ e f (insert v B) t - diagQuad μ e f B t) := by
          have := (div_le_iff₀ hQU).mp hrat
          rw [div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div] at this
          exact this
        nlinarith only [h1, hgt, hgb]
      have : Filter.NeBot (nhdsWithin a₁ (Set.Iio a₁)) := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio]; exact Set.mem_Iic.mpr le_rfl
      have hlim := le_of_tendsto_of_tendsto
        (hcontGU.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        ((continuous_const.mul hcontGB).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        hev_le
      dsimp only [Pi.mul_apply] at hlim
      rw [hQU_zero, hQB_zero, sub_zero, sub_zero] at hlim
      dsimp only [srF1]; rw [hins_U]
      linarith
    · have hGB_zero : diagQuad μ e f (insert v B) a₁ = 0 := by linarith
      have hGU_le : diagQuad μ e f (insert v (B ∪ R₁)) a₁ ≤ 0 := by
        rw [ha₁_eq_r1]; exact (diagQuad_insert_le_zero_at_root hSR hef hve hvf hvU hp2U).2
      dsimp only [srF1]; rw [hins_U, hGB_zero, mul_zero, sub_zero]; exact hGU_le

/-- **Telescoped `F₁` Rayleigh Ratio (`srF1_rayleigh_ratio_antitone`)**:
For `t < srA1Root μ e f (B ∪ R₂) R₁ c₁`,
`(F₁(insert v (B ∪ R₂)) - F₁(B ∪ R₂)) / F₁(B ∪ R₂) ≤ (F₁(insert v B) - F₁(B)) / F₁(B)`. -/
lemma srF1_rayleigh_ratio_antitone {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    {e f v : Fin n} (hef : e ≠ f) (hve : v ≠ e) (hvf : v ≠ f)
    {B R₁ R₂ : Finset (Fin n)} (hBR₁ : Disjoint B R₁) (hBR₂ : Disjoint B R₂) (hR₁R₂ : Disjoint R₁ R₂)
    (heAll : e ∉ B ∪ R₁ ∪ R₂) (hfAll : f ∉ B ∪ R₁ ∪ R₂) (hvAll : v ∉ B ∪ R₁ ∪ R₂)
    {c₁ : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1)
    (hp2B : 0 < coeffEF μ e f B true true) {t : ℝ} (ht : t < srA1Root μ e f (B ∪ R₂) R₁ c₁) :
    (srF1 μ e f (insert v (B ∪ R₂)) R₁ c₁ t - srF1 μ e f (B ∪ R₂) R₁ c₁ t) /
        srF1 μ e f (B ∪ R₂) R₁ c₁ t ≤
      (srF1 μ e f (insert v B) R₁ c₁ t - srF1 μ e f B R₁ c₁ t) /
        srF1 μ e f B R₁ c₁ t := by
  classical
  induction R₂ using Finset.induction with
  | empty => simp
  | insert j R' hjR' ih =>
    have hUeq : B ∪ insert j R' = insert j (B ∪ R') := by
      ext k; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have hjB : j ∉ B := fun h => Finset.disjoint_left.mp hBR₂ h (Finset.mem_insert_self j R')
    have hjR₁ : j ∉ R₁ := fun h => Finset.disjoint_left.mp hR₁R₂ h (Finset.mem_insert_self j R')
    have hBR' : Disjoint B R' := Finset.disjoint_of_subset_right (Finset.subset_insert j R') hBR₂
    have hR₁R' : Disjoint R₁ R' := Finset.disjoint_of_subset_right (Finset.subset_insert j R') hR₁R₂
    have he' : e ∉ B ∪ R₁ ∪ R' := fun h => heAll (by
      simp only [Finset.mem_union, Finset.mem_insert] at h ⊢; tauto)
    have hf' : f ∉ B ∪ R₁ ∪ R' := fun h => hfAll (by
      simp only [Finset.mem_union, Finset.mem_insert] at h ⊢; tauto)
    have hv' : v ∉ B ∪ R₁ ∪ R' := fun h => hvAll (by
      simp only [Finset.mem_union, Finset.mem_insert] at h ⊢; tauto)
    have hje : j ≠ e := fun h => heAll (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self j R'))
    have hjf : j ≠ f := fun h => hfAll (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self j R'))
    have hjv : j ≠ v := fun h => hvAll (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self j R'))
    set S := B ∪ R'
    have hSR₁ : Disjoint S R₁ := Finset.disjoint_union_left.mpr ⟨hBR₁, hR₁R'.symm⟩
    have heSU : e ∉ S ∪ R₁ := fun h => he' (by simp only [S, Finset.mem_union] at h ⊢; tauto)
    have hfSU : f ∉ S ∪ R₁ := fun h => hf' (by simp only [S, Finset.mem_union] at h ⊢; tauto)
    have hjSU : j ∉ S ∪ R₁ := by simp [S, hjB, hjR', hjR₁]
    have hvSU : v ∉ S ∪ R₁ := by
      intro h
      rcases Finset.mem_union.mp h with hS | h1
      · rcases Finset.mem_union.mp hS with hB | hR'
        · exact hv' (Finset.mem_union_left _ (Finset.mem_union_left _ hB))
        · exact hv' (Finset.mem_union_right _ hR')
      · exact hv' (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
    have hp2S : 0 < coeffEF μ e f S true true :=
      lt_of_lt_of_le hp2B (coeffEF_mono hSR.1 Finset.subset_union_left true true)
    have hp2jS : 0 < coeffEF μ e f (insert j S) true true :=
      lt_of_lt_of_le hp2S (coeffEF_mono hSR.1 (Finset.subset_insert j S) true true)
    have ht_jS : t < srA1Root μ e f (insert j S) R₁ c₁ := hUeq ▸ ht
    have ht_S : t < srA1Root μ e f S R₁ c₁ :=
      lt_of_lt_of_le ht_jS (srA1Root_mono_insert hSR hef hje hjf hSR₁ heSU hfSU hjSU hc₁0 hc₁1 hp2S)
    have hpropsS := srF1_root_props hSR hef heSU hfSU hc₁0 hc₁1 hp2S
    have hpropsjS := srF1_root_props hSR hef
      (show e ∉ insert j S ∪ R₁ by simp [Finset.mem_insert, hje.symm, heSU])
      (show f ∉ insert j S ∪ R₁ by simp [Finset.mem_insert, hjf.symm, hfSU])
      hc₁0 hc₁1 hp2jS
    have hF0_pos : 0 < srF1 μ e f S R₁ c₁ t := hpropsS.2.2.2 t ht_S
    have hF1_pos : 0 < srF1 μ e f (insert j S) R₁ c₁ t := hpropsjS.2.2.2 t ht_jS
    have ht_r : t < diagRoot μ e f (S ∪ R₁) := lt_of_lt_of_le ht_S hpropsS.2.1
    have hRay := srF1_rayleigh_of_lt_root hSR hef hjv hje hjf hve hvf hSR₁ heSU hfSU hjSU hvSU
      hp2S (le_of_lt hc₁0) ht_r
    have hstep :
        (srF1 μ e f (insert v (insert j S)) R₁ c₁ t - srF1 μ e f (insert j S) R₁ c₁ t) /
          srF1 μ e f (insert j S) R₁ c₁ t ≤
        (srF1 μ e f (insert v S) R₁ c₁ t - srF1 μ e f S R₁ c₁ t) /
          srF1 μ e f S R₁ c₁ t := by
      rw [div_le_div_iff₀ hF1_pos hF0_pos]
      nlinarith only [hRay]
    rw [hUeq]
    exact le_trans hstep (ih hBR' hR₁R' he' hf' hv' ht_S)

/-- The `k = 2` quadratic `srF2 μ e f B R₁ R₂ c₁ c₂ t := srF1(B ∪ R₂) - c₂ srF1(B)`. -/
def srF2 {n : ℕ} (μ : (Fin n → Bool) → ℝ) (e f : Fin n) (B R₁ R₂ : Finset (Fin n))
    (c₁ c₂ t : ℝ) : ℝ :=
  srF1 μ e f (B ∪ R₂) R₁ c₁ t - c₂ * srF1 μ e f B R₁ c₁ t

/-- Leading (`t^2`), linear (`t`), and constant coefficients of `srF2`. -/
def srF2Coeff {n : ℕ} (μ : (Fin n → Bool) → ℝ) (e f : Fin n) (B R₁ R₂ : Finset (Fin n))
    (c₁ c₂ : ℝ) (be bf : Bool) : ℝ :=
  (coeffEF μ e f ((B ∪ R₂) ∪ R₁) be bf - c₁ * coeffEF μ e f (B ∪ R₂) be bf) -
  c₂ * (coeffEF μ e f (B ∪ R₁) be bf - c₁ * coeffEF μ e f B be bf)

/-- The smaller root of `srF2 μ e f B R₁ R₂ c₁ c₂`. -/
noncomputable def srA2Root {n : ℕ} (μ : (Fin n → Bool) → ℝ) (e f : Fin n)
    (B R₁ R₂ : Finset (Fin n)) (c₁ c₂ : ℝ) : ℝ :=
  let p₀ := srF2Coeff μ e f B R₁ R₂ c₁ c₂ false false
  let p₁ := srF2Coeff μ e f B R₁ R₂ c₁ c₂ true false + srF2Coeff μ e f B R₁ R₂ c₁ c₂ false true
  let p₂ := srF2Coeff μ e f B R₁ R₂ c₁ c₂ true true
  (-p₁ - Real.sqrt (p₁ ^ 2 - 4 * p₀ * p₂)) / (2 * p₂)

private lemma srF2_eq_quad {n : ℕ} (μ : (Fin n → Bool) → ℝ) {e f : Fin n} (hef : e ≠ f)
    (B R₁ R₂ : Finset (Fin n)) (c₁ c₂ t : ℝ) :
    srF2 μ e f B R₁ R₂ c₁ c₂ t =
      srF2Coeff μ e f B R₁ R₂ c₁ c₂ false false +
      (srF2Coeff μ e f B R₁ R₂ c₁ c₂ true false + srF2Coeff μ e f B R₁ R₂ c₁ c₂ false true) * t +
      srF2Coeff μ e f B R₁ R₂ c₁ c₂ true true * t ^ 2 := by
  dsimp only [srF2, srF1, srF2Coeff]
  rw [diagQuad_eq_quad μ hef ((B ∪ R₂) ∪ R₁) t, diagQuad_eq_quad μ hef (B ∪ R₂) t,
      diagQuad_eq_quad μ hef (B ∪ R₁) t, diagQuad_eq_quad μ hef B t]
  ring

private lemma srF2Coeff_pos {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    {e f : Fin n} {B R₁ R₂ : Finset (Fin n)} (hBR₁ : Disjoint B R₁) (hBR₂ : Disjoint B R₂)
    (hR₁R₂ : Disjoint R₁ R₂) (heAll : e ∉ B ∪ R₁ ∪ R₂) (hfAll : f ∉ B ∪ R₁ ∪ R₂)
    {c₁ c₂ : ℝ} (hc₁0 : 0 ≤ c₁) (hc₁1 : c₁ < 1) (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1)
    (hp2B : 0 < coeffEF μ e f B true true) :
    0 < srF2Coeff μ e f B R₁ R₂ c₁ c₂ true true := by
  have heR₁ : e ∉ R₁ := fun h => heAll (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hfR₁ : f ∉ R₁ := fun h => hfAll (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have heR₂ : e ∉ R₂ := fun h => heAll (Finset.mem_union_right _ h)
  have hfR₂ : f ∉ R₂ := fun h => hfAll (Finset.mem_union_right _ h)
  have hid : srF2Coeff μ e f B R₁ R₂ c₁ c₂ true true =
      ∑ ω : Fin n → Bool,
        if ω e = true ∧ ω f = true ∧ (∀ k, k ≠ e → k ≠ f → ω k = true → k ∈ (B ∪ R₂) ∪ R₁) then
          μ ω * (if ∃ i ∈ R₁, ω i = true then 1 else 1 - c₁) *
                (if ∃ j ∈ R₂, ω j = true then 1 else 1 - c₂)
        else 0 := by
    dsimp only [srF2Coeff, coeffEF]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hU : ω e = true ∧ ω f = true ∧ (∀ k, k ≠ e → k ≠ f → ω k = true → k ∈ (B ∪ R₂) ∪ R₁)
    · rcases hU with ⟨hωe, hωf, hsub⟩
      have hno1 : (∀ k, k ≠ e → k ≠ f → ω k = true → k ∈ B ∪ R₂) ↔ ¬∃ i ∈ R₁, ω i = true := by
        push Not; constructor
        · intro h i hi hwi
          have hie : i ≠ e := fun h' => heR₁ (h' ▸ hi)
          have hif : i ≠ f := fun h' => hfR₁ (h' ▸ hi)
          rcases Finset.mem_union.mp (h i hie hif hwi) with hiB | hi2
          · exact Finset.disjoint_left.mp hBR₁ hiB hi
          · exact Finset.disjoint_left.mp hR₁R₂ hi hi2
        · intro h k hke hkf hwk
          rcases Finset.mem_union.mp (hsub k hke hkf hwk) with hk1 | hkR1
          · exact hk1
          · exact False.elim (h k hkR1 hwk)
      have hno2 : (∀ k, k ≠ e → k ≠ f → ω k = true → k ∈ B ∪ R₁) ↔ ¬∃ j ∈ R₂, ω j = true := by
        push Not; constructor
        · intro h j hj hwj
          have hje : j ≠ e := fun h' => heR₂ (h' ▸ hj)
          have hjf : j ≠ f := fun h' => hfR₂ (h' ▸ hj)
          rcases Finset.mem_union.mp (h j hje hjf hwj) with hjB | hj1
          · exact Finset.disjoint_left.mp hBR₂ hjB hj
          · exact Finset.disjoint_left.mp hR₁R₂ hj1 hj
        · intro h k hke hkf hwk
          rcases Finset.mem_union.mp (hsub k hke hkf hwk) with hkBR2 | hkR1
          · rcases Finset.mem_union.mp hkBR2 with hkB | hkR2
            · exact Finset.mem_union_left _ hkB
            · exact False.elim (h k hkR2 hwk)
          · exact Finset.mem_union_right _ hkR1
      have hno12 : (∀ k, k ≠ e → k ≠ f → ω k = true → k ∈ B) ↔
          (¬∃ i ∈ R₁, ω i = true) ∧ (¬∃ j ∈ R₂, ω j = true) := by
        rw [← hno1, ← hno2]; constructor
        · intro h; exact ⟨fun k hke hkf hwk => Finset.mem_union_left _ (h k hke hkf hwk),
                          fun k hke hkf hwk => Finset.mem_union_left _ (h k hke hkf hwk)⟩
        · intro ⟨h1, h2⟩ k hke hkf hwk
          rcases Finset.mem_union.mp (h1 k hke hkf hwk) with hkB | hkR2
          · exact hkB
          · rcases Finset.mem_union.mp (h2 k hke hkf hwk) with hkB | hkR1
            · exact hkB
            · exact False.elim (Finset.disjoint_left.mp hR₁R₂ hkR1 hkR2)
      simp only [hωe, hωf, true_and, eq_true hsub, ↓reduceIte]
      by_cases p1 : ∃ i ∈ R₁, ω i = true <;> by_cases p2 : ∃ j ∈ R₂, ω j = true <;>
        simp only [p1, p2, hno1, hno2, hno12, ↓reduceIte, not_true_eq_false, not_false_eq_true,
          false_and, and_false, and_self] <;> ring
    · have hnot : ∀ S : Finset (Fin n), S ⊆ (B ∪ R₂) ∪ R₁ →
          ¬(ω e = true ∧ ω f = true ∧ ∀ k, k ≠ e → k ≠ f → ω k = true → k ∈ S) := by
        intro S hS ⟨h1, h2, h3⟩
        exact hU ⟨h1, h2, fun k hke hkf hwk => hS (h3 k hke hkf hwk)⟩
      have h1 := hnot (B ∪ R₂) Finset.subset_union_left
      have h2 := hnot (B ∪ R₁) (Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right)
      have h3 := hnot B (Finset.subset_union_left.trans Finset.subset_union_left)
      simp only [eq_false hU, eq_false h1, eq_false h2, eq_false h3, ↓reduceIte, mul_zero, sub_self]
  rw [hid]
  have hlow : (1 - c₁) * (1 - c₂) * coeffEF μ e f B true true ≤
      ∑ ω : Fin n → Bool,
        if ω e = true ∧ ω f = true ∧ (∀ k, k ≠ e → k ≠ f → ω k = true → k ∈ (B ∪ R₂) ∪ R₁) then
          μ ω * (if ∃ i ∈ R₁, ω i = true then 1 else 1 - c₁) *
                (if ∃ j ∈ R₂, ω j = true then 1 else 1 - c₂)
        else 0 := by
    dsimp only [coeffEF]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hB : ω e = true ∧ ω f = true ∧ (∀ k, k ≠ e → k ≠ f → ω k = true → k ∈ B)
    · have hU : ω e = true ∧ ω f = true ∧ (∀ k, k ≠ e → k ≠ f → ω k = true → k ∈ (B ∪ R₂) ∪ R₁) :=
        ⟨hB.1, hB.2.1, fun k hke hkf hwk => Finset.mem_union_left _ (Finset.mem_union_left _ (hB.2.2 k hke hkf hwk))⟩
      simp only [eq_true hB, eq_true hU, ↓reduceIte]
      have h1 : 1 - c₁ ≤ if ∃ i ∈ R₁, ω i = true then 1 else 1 - c₁ := by split_ifs <;> linarith
      have h2 : 1 - c₂ ≤ if ∃ j ∈ R₂, ω j = true then 1 else 1 - c₂ := by split_ifs <;> linarith
      have h1nn : 0 ≤ 1 - c₁ := by linarith
      have h2nn : 0 ≤ 1 - c₂ := by linarith
      have hmul : (1 - c₁) * (1 - c₂) ≤
          (if ∃ i ∈ R₁, ω i = true then 1 else 1 - c₁) * (if ∃ j ∈ R₂, ω j = true then 1 else 1 - c₂) :=
        mul_le_mul h1 h2 h2nn (le_trans h1nn h1)
      have := mul_le_mul_of_nonneg_left hmul (hμ ω)
      linarith
    · simp only [eq_false hB, ↓reduceIte, mul_zero]
      by_cases hU : ω e = true ∧ ω f = true ∧ (∀ k, k ≠ e → k ≠ f → ω k = true → k ∈ (B ∪ R₂) ∪ R₁)
      · simp only [eq_true hU, ↓reduceIte]
        exact mul_nonneg (mul_nonneg (hμ ω) (by split_ifs <;> linarith)) (by split_ifs <;> linarith)
      · simp only [eq_false hU, ↓reduceIte, le_rfl]
  exact lt_of_lt_of_le (mul_pos (mul_pos (by linarith) (by linarith)) hp2B) hlow

/-- Basic root properties of `srF2`: `srF2(a₂) = 0`, `a₂ ≤ a₁(B ∪ R₂)`, `0 ≤ srF2` on `(-∞, a₂]`,
and `0 < srF2` on `(-∞, a₂)`. -/
lemma srF2_root_props {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    {e f : Fin n} (hef : e ≠ f)
    {B R₁ R₂ : Finset (Fin n)} (hBR₁ : Disjoint B R₁) (hBR₂ : Disjoint B R₂) (hR₁R₂ : Disjoint R₁ R₂)
    (heAll : e ∉ B ∪ R₁ ∪ R₂) (hfAll : f ∉ B ∪ R₁ ∪ R₂)
    {c₁ c₂ : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1) (hc₂0 : 0 < c₂) (hc₂1 : c₂ < 1)
    (hp2B : 0 < coeffEF μ e f B true true) :
    srF2 μ e f B R₁ R₂ c₁ c₂ (srA2Root μ e f B R₁ R₂ c₁ c₂) = 0 ∧
    srA2Root μ e f B R₁ R₂ c₁ c₂ ≤ srA1Root μ e f (B ∪ R₂) R₁ c₁ ∧
    (∀ t : ℝ, t ≤ srA2Root μ e f B R₁ R₂ c₁ c₂ → 0 ≤ srF2 μ e f B R₁ R₂ c₁ c₂ t) ∧
    (∀ t : ℝ, t < srA2Root μ e f B R₁ R₂ c₁ c₂ → 0 < srF2 μ e f B R₁ R₂ c₁ c₂ t) := by
  set p₀ := srF2Coeff μ e f B R₁ R₂ c₁ c₂ false false
  set p₁ := srF2Coeff μ e f B R₁ R₂ c₁ c₂ true false + srF2Coeff μ e f B R₁ R₂ c₁ c₂ false true
  set p₂ := srF2Coeff μ e f B R₁ R₂ c₁ c₂ true true
  have hp2_pos : 0 < p₂ := srF2Coeff_pos hSR.1 hBR₁ hBR₂ hR₁R₂ heAll hfAll (le_of_lt hc₁0) hc₁1 (le_of_lt hc₂0) hc₂1 hp2B
  have hF2_eq : ∀ t : ℝ, srF2 μ e f B R₁ R₂ c₁ c₂ t = p₀ + p₁ * t + p₂ * t ^ 2 :=
    fun t => srF2_eq_quad μ hef B R₁ R₂ c₁ c₂ t
  set a₁_top := srA1Root μ e f (B ∪ R₂) R₁ c₁
  have htop := srF1_root_props hSR hef
    (show e ∉ (B ∪ R₂) ∪ R₁ by intro h; apply heAll; simp only [Finset.mem_union] at h ⊢; tauto)
    (show f ∉ (B ∪ R₂) ∪ R₁ by intro h; apply hfAll; simp only [Finset.mem_union] at h ⊢; tauto)
    hc₁0 hc₁1 (lt_of_lt_of_le hp2B (coeffEF_mono hSR.1 Finset.subset_union_left true true))
  have hbot := srF1_root_props hSR hef
    (show e ∉ B ∪ R₁ by intro h; apply heAll; exact Finset.mem_union_left _ h)
    (show f ∉ B ∪ R₁ by intro h; apply hfAll; exact Finset.mem_union_left _ h)
    hc₁0 hc₁1 hp2B
  have hmono := srA1Root_mono_union hSR hef hBR₁ hBR₂ hR₁R₂ heAll hfAll hc₁0 hc₁1 hp2B
  have hF2_le : srF2 μ e f B R₁ R₂ c₁ c₂ a₁_top ≤ 0 := by
    dsimp only [srF2]
    have h0 : srF1 μ e f (B ∪ R₂) R₁ c₁ a₁_top = 0 := htop.1
    have hnn : 0 ≤ srF1 μ e f B R₁ c₁ a₁_top := hbot.2.2.1 a₁_top hmono
    nlinarith only [h0, hnn, hc₂0]
  have hdisc_nn : 0 ≤ p₁ ^ 2 - 4 * p₀ * p₂ := by
    have hfr : p₀ + p₁ * a₁_top + p₂ * a₁_top ^ 2 ≤ 0 := (hF2_eq a₁_top) ▸ hF2_le
    have hsq : (2 * p₂ * a₁_top + p₁) ^ 2 - (p₁ ^ 2 - 4 * p₀ * p₂) =
        4 * p₂ * (p₀ + p₁ * a₁_top + p₂ * a₁_top ^ 2) := by ring
    nlinarith only [sq_nonneg (2 * p₂ * a₁_top + p₁), hsq, hp2_pos, hfr]
  set a₂ := srA2Root μ e f B R₁ R₂ c₁ c₂
  set sp := Real.sqrt (p₁ ^ 2 - 4 * p₀ * p₂)
  have hsp_sq : sp ^ 2 = p₁ ^ 2 - 4 * p₀ * p₂ := Real.sq_sqrt hdisc_nn
  have hsp_nn : 0 ≤ sp := Real.sqrt_nonneg _
  have hp2_ne : p₂ ≠ 0 := ne_of_gt hp2_pos
  have ha₂_def : a₂ = (-p₁ - sp) / (2 * p₂) := rfl
  have ha₂_root : srF2 μ e f B R₁ R₂ c₁ c₂ a₂ = 0 := by
    rw [hF2_eq]
    have hmul : (2 * p₂) ^ 2 * (p₀ + p₁ * a₂ + p₂ * a₂ ^ 2) =
        p₂ * (sp ^ 2 - (p₁ ^ 2 - 4 * p₀ * p₂)) := by
      rw [ha₂_def]; field_simp [hp2_ne]; ring
    rw [hsp_sq, sub_self, mul_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 (by linarith))
  have hF2_nn : ∀ t : ℝ, t ≤ a₂ → 0 ≤ srF2 μ e f B R₁ R₂ c₁ c₂ t := by
    intro t ht; rw [hF2_eq]
    have hfac : 4 * p₂ * (p₀ + p₁ * t + p₂ * t ^ 2) =
        (2 * p₂ * t + p₁) ^ 2 - (p₁ ^ 2 - 4 * p₀ * p₂) := by ring
    have h1 : 2 * p₂ * a₂ = -p₁ - sp := by rw [ha₂_def]; field_simp [hp2_ne]
    have hle : 2 * p₂ * t + p₁ ≤ -sp := by nlinarith only [h1, ht, hp2_pos]
    have hsq : sp ^ 2 ≤ (2 * p₂ * t + p₁) ^ 2 := by nlinarith only [hle, hsp_nn]
    nlinarith only [hfac, hsq, hsp_sq, hp2_pos]
  have hF2_pos : ∀ t : ℝ, t < a₂ → 0 < srF2 μ e f B R₁ R₂ c₁ c₂ t := by
    intro t ht; rw [hF2_eq]
    have hfac : 4 * p₂ * (p₀ + p₁ * t + p₂ * t ^ 2) =
        (2 * p₂ * t + p₁) ^ 2 - (p₁ ^ 2 - 4 * p₀ * p₂) := by ring
    have h1 : 2 * p₂ * a₂ = -p₁ - sp := by rw [ha₂_def]; field_simp [hp2_ne]
    have hlt : 2 * p₂ * t + p₁ < -sp := by nlinarith only [h1, ht, hp2_pos]
    have hsq : sp ^ 2 < (2 * p₂ * t + p₁) ^ 2 := by nlinarith only [hlt, hsp_nn]
    nlinarith only [hfac, hsq, hsp_sq, hp2_pos]
  have ha₂_le : a₂ ≤ a₁_top := by
    by_contra hlt; push Not at hlt
    linarith [hF2_pos a₁_top hlt, hF2_le]
  exact ⟨ha₂_root, ha₂_le, hF2_nn, hF2_pos⟩

/-- **Core Root-Monotonicity Theorem for `F₂` (`srA2Root_mono_insert`)**:
For ANY `IsStronglyRayleigh n μ`, `c₁, c₂ ∈ (0, 1)`, `0 < coeffEF μ e f B true true`, and
`v ∉ B ∪ R₁ ∪ R₂ ∪ {e, f}`,
`srA2Root μ e f (insert v B) R₁ R₂ c₁ c₂ ≤ srA2Root μ e f B R₁ R₂ c₁ c₂`. -/
theorem srA2Root_mono_insert {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    {e f v : Fin n} (hef : e ≠ f) (hve : v ≠ e) (hvf : v ≠ f)
    {B R₁ R₂ : Finset (Fin n)} (hBR₁ : Disjoint B R₁) (hBR₂ : Disjoint B R₂) (hR₁R₂ : Disjoint R₁ R₂)
    (heAll : e ∉ B ∪ R₁ ∪ R₂) (hfAll : f ∉ B ∪ R₁ ∪ R₂) (hvAll : v ∉ B ∪ R₁ ∪ R₂)
    {c₁ c₂ : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1) (hc₂0 : 0 < c₂) (hc₂1 : c₂ < 1)
    (hp2B : 0 < coeffEF μ e f B true true) :
    srA2Root μ e f (insert v B) R₁ R₂ c₁ c₂ ≤ srA2Root μ e f B R₁ R₂ c₁ c₂ := by
  have hprops := srF2_root_props hSR hef hBR₁ hBR₂ hR₁R₂ heAll hfAll hc₁0 hc₁1 hc₂0 hc₂1 hp2B
  set a₂ := srA2Root μ e f B R₁ R₂ c₁ c₂
  set a₁_top := srA1Root μ e f (B ∪ R₂) R₁ c₁
  have hp2_BR₂ : 0 < coeffEF μ e f (B ∪ R₂) true true :=
    lt_of_lt_of_le hp2B (coeffEF_mono hSR.1 Finset.subset_union_left true true)
  have heBR₁ : e ∉ B ∪ R₁ := fun h => heAll (Finset.mem_union_left _ h)
  have hfBR₁ : f ∉ B ∪ R₁ := fun h => hfAll (Finset.mem_union_left _ h)
  have hvBR₁ : v ∉ B ∪ R₁ := fun h => hvAll (Finset.mem_union_left _ h)
  have heTop : e ∉ (B ∪ R₂) ∪ R₁ := fun h => heAll (by simp only [Finset.mem_union] at h ⊢; tauto)
  have hfTop : f ∉ (B ∪ R₂) ∪ R₁ := fun h => hfAll (by simp only [Finset.mem_union] at h ⊢; tauto)
  have hvTop : v ∉ (B ∪ R₂) ∪ R₁ := fun h => hvAll (by simp only [Finset.mem_union] at h ⊢; tauto)
  have hBR₂_R₁ : Disjoint (B ∪ R₂) R₁ := Finset.disjoint_union_left.mpr ⟨hBR₁, hR₁R₂.symm⟩
  have htop := srF1_root_props hSR hef heTop hfTop hc₁0 hc₁1 hp2_BR₂
  have hbot := srF1_root_props hSR hef heBR₁ hfBR₁ hc₁0 hc₁1 hp2B
  have hmono1 := srA1Root_mono_union hSR hef hBR₁ hBR₂ hR₁R₂ heAll hfAll hc₁0 hc₁1 hp2B
  have hG2_le : srF2 μ e f (insert v B) R₁ R₂ c₁ c₂ a₂ ≤ 0 := by
    have hins_U : insert v B ∪ R₂ = insert v (B ∪ R₂) := Finset.insert_union v B R₂
    by_cases hFB_pos : 0 < srF1 μ e f B R₁ c₁ a₂
    · have hcross : ∀ t : ℝ, t < a₂ →
          (srF1 μ e f (insert v (B ∪ R₂)) R₁ c₁ t - srF1 μ e f (B ∪ R₂) R₁ c₁ t) *
            srF1 μ e f B R₁ c₁ t ≤
          (srF1 μ e f (insert v B) R₁ c₁ t - srF1 μ e f B R₁ c₁ t) *
            srF1 μ e f (B ∪ R₂) R₁ c₁ t := by
        intro t ht
        have hta : t < a₁_top := lt_of_lt_of_le ht hprops.2.1
        have hrat := srF1_rayleigh_ratio_antitone hSR hef hve hvf hBR₁ hBR₂ hR₁R₂ heAll hfAll hvAll
          hc₁0 hc₁1 hp2B hta
        have hFU : 0 < srF1 μ e f (B ∪ R₂) R₁ c₁ t := htop.2.2.2 t hta
        have hFB : 0 < srF1 μ e f B R₁ c₁ t := hbot.2.2.2 t (lt_of_lt_of_le hta hmono1)
        exact (div_le_div_iff₀ hFU hFB).mp hrat
      have hcontF1 : ∀ S : Finset (Fin n), Continuous (fun t => srF1 μ e f S R₁ c₁ t) := by
        intro S; dsimp only [srF1]
        simp_rw [diagQuad_eq_quad μ hef (S ∪ R₁), diagQuad_eq_quad μ hef S]; fun_prop
      have hcontL : Continuous (fun t =>
          (srF1 μ e f (insert v (B ∪ R₂)) R₁ c₁ t - srF1 μ e f (B ∪ R₂) R₁ c₁ t) *
            srF1 μ e f B R₁ c₁ t) :=
        ((hcontF1 (insert v (B ∪ R₂))).sub (hcontF1 (B ∪ R₂))).mul (hcontF1 B)
      have hcontR : Continuous (fun t =>
          (srF1 μ e f (insert v B) R₁ c₁ t - srF1 μ e f B R₁ c₁ t) *
            srF1 μ e f (B ∪ R₂) R₁ c₁ t) :=
        ((hcontF1 (insert v B)).sub (hcontF1 B)).mul (hcontF1 (B ∪ R₂))
      have : Filter.NeBot (nhdsWithin a₂ (Set.Iio a₂)) := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio]; exact Set.mem_Iic.mpr le_rfl
      have hlim := le_of_tendsto_of_tendsto
        ((hcontL.tendsto a₂).mono_left (nhdsWithin_le_nhds (s := Set.Iio a₂)))
        ((hcontR.tendsto a₂).mono_left (nhdsWithin_le_nhds (s := Set.Iio a₂)))
        (by filter_upwards [self_mem_nhdsWithin] with t ht; exact hcross t (Set.mem_Iio.mp ht))
      have hFU_eq : srF1 μ e f (B ∪ R₂) R₁ c₁ a₂ = c₂ * srF1 μ e f B R₁ c₁ a₂ := by
        have h0 := hprops.1; dsimp only [srF2] at h0; linarith
      dsimp only [srF2]; rw [hins_U]
      rw [hFU_eq] at hlim
      nlinarith only [hlim, hFB_pos, hFU_eq]
    · have hFB_zero : srF1 μ e f B R₁ c₁ a₂ = 0 := by
        have hnn : 0 ≤ srF1 μ e f B R₁ c₁ a₂ := hbot.2.2.1 a₂ (le_trans hprops.2.1 hmono1)
        linarith
      have hFU_zero : srF1 μ e f (B ∪ R₂) R₁ c₁ a₂ = 0 := by
        have h0 := hprops.1; dsimp only [srF2] at h0; rw [hFB_zero] at h0; linarith
      have ha₂_eq_a1B : a₂ = srA1Root μ e f B R₁ c₁ := by
        have hle := le_trans hprops.2.1 hmono1
        by_contra hne
        linarith [hbot.2.2.2 a₂ (lt_of_le_of_ne hle hne)]
      have ha₂_eq_a1T : a₂ = a₁_top := by
        by_contra hne
        linarith [htop.2.2.2 a₂ (lt_of_le_of_ne hprops.2.1 hne)]
      have hGB_le : srF1 μ e f (insert v B) R₁ c₁ a₂ ≤ 0 := by
        rw [ha₂_eq_a1B]
        exact srF1_insert_le_zero_at_root hSR hef hve hvf hBR₁ heBR₁ hfBR₁ hvBR₁ hc₁0 hc₁1 hp2B
      by_cases hGB_neg : srF1 μ e f (insert v B) R₁ c₁ a₂ < 0
      · have hcontF1 : ∀ S : Finset (Fin n), Continuous (fun t => srF1 μ e f S R₁ c₁ t) := by
          intro S; dsimp only [srF1]
          simp_rw [diagQuad_eq_quad μ hef (S ∪ R₁), diagQuad_eq_quad μ hef S]; fun_prop
        have hcontGB : Continuous (fun t => srF1 μ e f (insert v B) R₁ c₁ t - srF1 μ e f B R₁ c₁ t) :=
          (hcontF1 (insert v B)).sub (hcontF1 B)
        have hcontGU : Continuous (fun t => srF1 μ e f (insert v (B ∪ R₂)) R₁ c₁ t - srF1 μ e f (B ∪ R₂) R₁ c₁ t) :=
          (hcontF1 (insert v (B ∪ R₂))).sub (hcontF1 (B ∪ R₂))
        have hev_neg : ∀ᶠ t in nhdsWithin a₂ (Set.Iio a₂),
            srF1 μ e f (insert v B) R₁ c₁ t - srF1 μ e f B R₁ c₁ t < 0 :=
          nhdsWithin_le_nhds (hcontGB.continuousAt.eventually
            (isOpen_Iio.mem_nhds (by dsimp only; rw [hFB_zero, sub_zero]; exact hGB_neg)))
        have hev_le : ∀ᶠ t in nhdsWithin a₂ (Set.Iio a₂),
            srF1 μ e f (insert v (B ∪ R₂)) R₁ c₁ t - srF1 μ e f (B ∪ R₂) R₁ c₁ t ≤
              c₂ * (srF1 μ e f (insert v B) R₁ c₁ t - srF1 μ e f B R₁ c₁ t) := by
          filter_upwards [self_mem_nhdsWithin, hev_neg] with t ht hgb
          have ht' : t < a₂ := Set.mem_Iio.mp ht
          have hta : t < a₁_top := lt_of_lt_of_le ht' hprops.2.1
          have hrat := srF1_rayleigh_ratio_antitone hSR hef hve hvf hBR₁ hBR₂ hR₁R₂ heAll hfAll hvAll
            hc₁0 hc₁1 hp2B hta
          have hFU : 0 < srF1 μ e f (B ∪ R₂) R₁ c₁ t := htop.2.2.2 t hta
          have hFB : 0 < srF1 μ e f B R₁ c₁ t := hbot.2.2.2 t (lt_of_lt_of_le hta hmono1)
          have hF2pos : 0 < srF2 μ e f B R₁ R₂ c₁ c₂ t := hprops.2.2.2 t ht'
          have hgt : c₂ < srF1 μ e f (B ∪ R₂) R₁ c₁ t / srF1 μ e f B R₁ c₁ t := by
            rw [lt_div_iff₀ hFB]; dsimp only [srF2] at hF2pos; linarith
          have h1 : srF1 μ e f (insert v (B ∪ R₂)) R₁ c₁ t - srF1 μ e f (B ∪ R₂) R₁ c₁ t ≤
              (srF1 μ e f (B ∪ R₂) R₁ c₁ t / srF1 μ e f B R₁ c₁ t) *
                (srF1 μ e f (insert v B) R₁ c₁ t - srF1 μ e f B R₁ c₁ t) := by
            have := (div_le_iff₀ hFU).mp hrat
            rw [div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div] at this
            exact this
          nlinarith only [h1, hgt, hgb]
        have : Filter.NeBot (nhdsWithin a₂ (Set.Iio a₂)) := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio]; exact Set.mem_Iic.mpr le_rfl
        have hlim := le_of_tendsto_of_tendsto
          (hcontGU.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          ((continuous_const.mul hcontGB).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          hev_le
        dsimp only [Pi.mul_apply] at hlim
        rw [hFU_zero, hFB_zero, sub_zero, sub_zero] at hlim
        dsimp only [srF2]; rw [hins_U]
        linarith
      · have hGB_zero : srF1 μ e f (insert v B) R₁ c₁ a₂ = 0 := by linarith
        have hGU_le : srF1 μ e f (insert v (B ∪ R₂)) R₁ c₁ a₂ ≤ 0 := by
          rw [ha₂_eq_a1T]
          exact srF1_insert_le_zero_at_root hSR hef hve hvf hBR₂_R₁ heTop hfTop hvTop hc₁0 hc₁1 hp2_BR₂
        dsimp only [srF2]; rw [hins_U, hGB_zero, mul_zero, sub_zero]; exact hGU_le
  set B' := insert v B
  set q₀ := srF2Coeff μ e f B' R₁ R₂ c₁ c₂ false false
  set q₁ := srF2Coeff μ e f B' R₁ R₂ c₁ c₂ true false + srF2Coeff μ e f B' R₁ R₂ c₁ c₂ false true
  set q₂ := srF2Coeff μ e f B' R₁ R₂ c₁ c₂ true true
  have hvR₁ : v ∉ R₁ := fun h => hvAll (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hvR₂ : v ∉ R₂ := fun h => hvAll (Finset.mem_union_right _ h)
  have hB'R₁ : Disjoint B' R₁ := Finset.disjoint_insert_left.mpr ⟨hvR₁, hBR₁⟩
  have hB'R₂ : Disjoint B' R₂ := Finset.disjoint_insert_left.mpr ⟨hvR₂, hBR₂⟩
  have heB' : e ∉ B' ∪ R₁ ∪ R₂ := by
    intro h; simp only [B', Finset.mem_union, Finset.mem_insert] at h
    rcases h with ((rfl | hB) | h1) | h2
    · exact hve rfl
    · exact heAll (Finset.mem_union_left _ (Finset.mem_union_left _ hB))
    · exact heAll (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
    · exact heAll (Finset.mem_union_right _ h2)
  have hfB' : f ∉ B' ∪ R₁ ∪ R₂ := by
    intro h; simp only [B', Finset.mem_union, Finset.mem_insert] at h
    rcases h with ((rfl | hB) | h1) | h2
    · exact hvf rfl
    · exact hfAll (Finset.mem_union_left _ (Finset.mem_union_left _ hB))
    · exact hfAll (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
    · exact hfAll (Finset.mem_union_right _ h2)
  have hp2B' : 0 < coeffEF μ e f B' true true :=
    lt_of_lt_of_le hp2B (coeffEF_mono hSR.1 (Finset.subset_insert v B) true true)
  have hq₂_pos : 0 < q₂ := srF2Coeff_pos hSR.1 hB'R₁ hB'R₂ hR₁R₂ heB' hfB' (le_of_lt hc₁0) hc₁1 (le_of_lt hc₂0) hc₂1 hp2B'
  have hF2'_le : q₀ + q₁ * a₂ + q₂ * a₂ ^ 2 ≤ 0 := by
    have heq := srF2_eq_quad μ hef B' R₁ R₂ c₁ c₂ a₂
    linarith [hG2_le]
  have hdisc'_nn : 0 ≤ q₁ ^ 2 - 4 * q₀ * q₂ := by
    have hsq : (2 * q₂ * a₂ + q₁) ^ 2 - (q₁ ^ 2 - 4 * q₀ * q₂) =
        4 * q₂ * (q₀ + q₁ * a₂ + q₂ * a₂ ^ 2) := by ring
    nlinarith only [sq_nonneg (2 * q₂ * a₂ + q₁), hsq, hq₂_pos, hF2'_le]
  set sq := Real.sqrt (q₁ ^ 2 - 4 * q₀ * q₂)
  have hsq_q : sq ^ 2 = q₁ ^ 2 - 4 * q₀ * q₂ := Real.sq_sqrt hdisc'_nn
  have hsq_nn : 0 ≤ sq := Real.sqrt_nonneg _
  have hbound : -sq ≤ 2 * q₂ * a₂ + q₁ := by
    have hsq2 : (2 * q₂ * a₂ + q₁) ^ 2 ≤ sq ^ 2 := by
      have h1 : (2 * q₂ * a₂ + q₁) ^ 2 - (q₁ ^ 2 - 4 * q₀ * q₂) =
          4 * q₂ * (q₀ + q₁ * a₂ + q₂ * a₂ ^ 2) := by ring
      nlinarith only [h1, hsq_q, hq₂_pos, hF2'_le]
    nlinarith only [hsq2, hsq_nn]
  change (-q₁ - sq) / (2 * q₂) ≤ a₂
  rw [div_le_iff₀ (by linarith only [hq₂_pos])]
  linarith only [hbound]

/-- Multi-element root monotonicity for `F₂`:
`srA2Root μ e f (B ∪ R₃) R₁ R₂ c₁ c₂ ≤ srA2Root μ e f B R₁ R₂ c₁ c₂`. -/
lemma srA2Root_mono_union {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    {e f : Fin n} (hef : e ≠ f)
    {B R₁ R₂ R₃ : Finset (Fin n)}
    (hBR₁ : Disjoint B R₁) (hBR₂ : Disjoint B R₂) (hBR₃ : Disjoint B R₃)
    (hR₁R₂ : Disjoint R₁ R₂) (hR₁R₃ : Disjoint R₁ R₃) (hR₂R₃ : Disjoint R₂ R₃)
    (heAll : e ∉ B ∪ R₁ ∪ R₂ ∪ R₃) (hfAll : f ∉ B ∪ R₁ ∪ R₂ ∪ R₃)
    {c₁ c₂ : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1) (hc₂0 : 0 < c₂) (hc₂1 : c₂ < 1)
    (hp2B : 0 < coeffEF μ e f B true true) :
    srA2Root μ e f (B ∪ R₃) R₁ R₂ c₁ c₂ ≤ srA2Root μ e f B R₁ R₂ c₁ c₂ := by
  classical
  induction R₃ using Finset.induction with
  | empty => simp
  | insert v R' hvR' ih =>
    have hBR' : Disjoint B R' := Finset.disjoint_of_subset_right (Finset.subset_insert v R') hBR₃
    have hR₁R' : Disjoint R₁ R' := Finset.disjoint_of_subset_right (Finset.subset_insert v R') hR₁R₃
    have hR₂R' : Disjoint R₂ R' := Finset.disjoint_of_subset_right (Finset.subset_insert v R') hR₂R₃
    have he' : e ∉ B ∪ R₁ ∪ R₂ ∪ R' := fun h => heAll (by
      simp only [Finset.mem_union, Finset.mem_insert] at h ⊢; tauto)
    have hf' : f ∉ B ∪ R₁ ∪ R₂ ∪ R' := fun h => hfAll (by
      simp only [Finset.mem_union, Finset.mem_insert] at h ⊢; tauto)
    have hve : v ≠ e := fun h => heAll (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self v R'))
    have hvf : v ≠ f := fun h => hfAll (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self v R'))
    have hvB : v ∉ B := fun h => Finset.disjoint_left.mp hBR₃ h (Finset.mem_insert_self v R')
    have hvR₁ : v ∉ R₁ := fun h => Finset.disjoint_left.mp hR₁R₃ h (Finset.mem_insert_self v R')
    have hvR₂ : v ∉ R₂ := fun h => Finset.disjoint_left.mp hR₂R₃ h (Finset.mem_insert_self v R')
    have hdisj1 : Disjoint (B ∪ R') R₁ := Finset.disjoint_union_left.mpr ⟨hBR₁, hR₁R'.symm⟩
    have hdisj2 : Disjoint (B ∪ R') R₂ := Finset.disjoint_union_left.mpr ⟨hBR₂, hR₂R'.symm⟩
    have heU' : e ∉ (B ∪ R') ∪ R₁ ∪ R₂ := fun h => he' (by simp only [Finset.mem_union] at h ⊢; tauto)
    have hfU' : f ∉ (B ∪ R') ∪ R₁ ∪ R₂ := fun h => hf' (by simp only [Finset.mem_union] at h ⊢; tauto)
    have hvU' : v ∉ (B ∪ R') ∪ R₁ ∪ R₂ := by simp [hvB, hvR', hvR₁, hvR₂]
    have hp2' : 0 < coeffEF μ e f (B ∪ R') true true :=
      lt_of_lt_of_le hp2B (coeffEF_mono hSR.1 Finset.subset_union_left true true)
    have hUeq : B ∪ insert v R' = insert v (B ∪ R') := by
      rw [Finset.union_comm, Finset.insert_union, Finset.union_comm]
    rw [hUeq]
    exact le_trans (srA2Root_mono_insert hSR hef hve hvf hdisj1 hdisj2 hR₁R₂ heU' hfU' hvU'
      hc₁0 hc₁1 hc₂0 hc₂1 hp2') (ih hBR' hR₁R' hR₂R' he' hf')

/-! ## Part 3: Three-Block `[0, 1]³` `PF₂` / `RR₂` & Goldman's Conjecture for `k = 3` -/

/-- Weighted three-block joint table entry `threeBlockEntry μ e f R₁ R₂ R₃ α₁ α₂ α₃ be bf`:
sum of `μ ω * ∏_{r=1}^3 (if ω ∩ R_r ≠ ∅ then 1 else α_r)` over all `ω` with
`ω e = be` and `ω f = bf`. -/
def threeBlockEntry {n : ℕ} (μ : (Fin n → Bool) → ℝ) (e f : Fin n)
    (R₁ R₂ R₃ : Finset (Fin n)) (α₁ α₂ α₃ : ℝ) (be bf : Bool) : ℝ :=
  ∑ ω : Fin n → Bool,
    if ω e = be ∧ ω f = bf then
      μ ω * (if ∃ i ∈ R₁, ω i = true then 1 else α₁) *
            (if ∃ j ∈ R₂, ω j = true then 1 else α₂) *
            (if ∃ l ∈ R₃, ω l = true then 1 else α₃)
    else 0

/-- Inclusion–exclusion identity linking `threeBlockEntry` to `srF2Coeff` with
`B := ((Finset.univ.erase e).erase f) \ (R₁ ∪ R₂ ∪ R₃)`. -/
lemma threeBlockEntry_eq_ie {n : ℕ} (μ : (Fin n → Bool) → ℝ) {e f : Fin n}
    {R₁ R₂ R₃ : Finset (Fin n)}
    (hR₁R₂ : Disjoint R₁ R₂) (hR₁R₃ : Disjoint R₁ R₃) (hR₂R₃ : Disjoint R₂ R₃)
    (heR₁ : e ∉ R₁) (hfR₁ : f ∉ R₁) (heR₂ : e ∉ R₂) (hfR₂ : f ∉ R₂)
    (heR₃ : e ∉ R₃) (hfR₃ : f ∉ R₃)
    (α₁ α₂ α₃ : ℝ) (be bf : Bool) :
    let B := ((Finset.univ.erase e).erase f) \ (R₁ ∪ R₂ ∪ R₃)
    let c₁ := 1 - α₁; let c₂ := 1 - α₂; let c₃ := 1 - α₃
    threeBlockEntry μ e f R₁ R₂ R₃ α₁ α₂ α₃ be bf =
      srF2Coeff μ e f (B ∪ R₃) R₁ R₂ c₁ c₂ be bf -
      c₃ * srF2Coeff μ e f B R₁ R₂ c₁ c₂ be bf := by
  intro B c₁ c₂ c₃
  have hmem_all : ∀ k : Fin n, k ≠ e → k ≠ f → k ∈ ((B ∪ R₃) ∪ R₂) ∪ R₁ := by
    intro k hke hkf
    by_cases h1 : k ∈ R₁
    · exact Finset.mem_union_right _ h1
    · by_cases h2 : k ∈ R₂
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
      · by_cases h3 : k ∈ R₃
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h3))
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hkf, Finset.mem_erase.mpr ⟨hke, Finset.mem_univ k⟩⟩,
            by simp [h1, h2, h3]⟩
  have hmem_B : ∀ k : Fin n, k ≠ e → k ≠ f → (k ∈ B ↔ k ∉ R₁ ∧ k ∉ R₂ ∧ k ∉ R₃) := by
    intro k hke hkf; simp [B, hke, hkf]
  dsimp only [threeBlockEntry, srF2Coeff, coeffEF]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hefω : ω e = be ∧ ω f = bf
  · have hsub_char : ∀ (b1 b2 b3 : Bool),
        (∀ k, k ≠ e → k ≠ f → ω k = true →
          k ∈ (if b3 then B ∪ R₃ else B) ∪ (if b2 then R₂ else ∅) ∪ (if b1 then R₁ else ∅)) ↔
        ((b1 = false → ¬∃ i ∈ R₁, ω i = true) ∧
         (b2 = false → ¬∃ j ∈ R₂, ω j = true) ∧
         (b3 = false → ¬∃ l ∈ R₃, ω l = true)) := by
      intro b1 b2 b3
      constructor
      · intro h
        refine ⟨?_, ?_, ?_⟩
        · rintro rfl ⟨i, hi, hwi⟩
          have hie : i ≠ e := fun h' => heR₁ (h' ▸ hi)
          have hif : i ≠ f := fun h' => hfR₁ (h' ▸ hi)
          have hmem := h i hie hif hwi
          simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty] at hmem
          rcases Finset.mem_union.mp hmem with hB3 | h2
          · by_cases hb3 : b3 = true
            · simp only [hb3] at hB3
              rcases Finset.mem_union.mp hB3 with hB | h3
              · exact ((hmem_B i hie hif).mp hB).1 hi
              · exact Finset.disjoint_left.mp hR₁R₃ hi h3
            · simp only [hb3] at hB3
              exact ((hmem_B i hie hif).mp hB3).1 hi
          · by_cases hb2 : b2 = true
            · simp only [hb2] at h2
              exact Finset.disjoint_left.mp hR₁R₂ hi h2
            · simp only [hb2] at h2
              exact Finset.notMem_empty i h2
        · rintro rfl ⟨j, hj, hwj⟩
          have hje : j ≠ e := fun h' => heR₂ (h' ▸ hj)
          have hjf : j ≠ f := fun h' => hfR₂ (h' ▸ hj)
          have hmem := h j hje hjf hwj
          simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty] at hmem
          rcases Finset.mem_union.mp hmem with hB3 | h1
          · by_cases hb3 : b3 = true
            · simp only [hb3] at hB3
              rcases Finset.mem_union.mp hB3 with hB | h3
              · exact ((hmem_B j hje hjf).mp hB).2.1 hj
              · exact Finset.disjoint_left.mp hR₂R₃ hj h3
            · simp only [hb3] at hB3
              exact ((hmem_B j hje hjf).mp hB3).2.1 hj
          · by_cases hb1 : b1 = true
            · simp only [hb1] at h1
              exact Finset.disjoint_left.mp hR₁R₂ h1 hj
            · simp only [hb1] at h1
              exact Finset.notMem_empty j h1
        · rintro rfl ⟨l, hl, hwl⟩
          have hle : l ≠ e := fun h' => heR₃ (h' ▸ hl)
          have hlf : l ≠ f := fun h' => hfR₃ (h' ▸ hl)
          have hmem := h l hle hlf hwl
          simp only [Bool.false_eq_true, ↓reduceIte] at hmem
          rcases Finset.mem_union.mp hmem with hB2 | h1
          · rcases Finset.mem_union.mp hB2 with hB | h2
            · exact ((hmem_B l hle hlf).mp hB).2.2 hl
            · by_cases hb2 : b2 = true
              · simp only [hb2] at h2
                exact Finset.disjoint_left.mp hR₂R₃ h2 hl
              · simp only [hb2] at h2
                exact Finset.notMem_empty l h2
          · by_cases hb1 : b1 = true
            · simp only [hb1] at h1
              exact Finset.disjoint_left.mp hR₁R₃ h1 hl
            · simp only [hb1] at h1
              exact Finset.notMem_empty l h1
      · rintro ⟨h1, h2, h3⟩ k hke hkf hwk
        by_cases hk1 : k ∈ R₁
        · cases b1
          · exact False.elim (h1 rfl ⟨k, hk1, hwk⟩)
          · exact Finset.mem_union_right _ (by simp [hk1])
        · by_cases hk2 : k ∈ R₂
          · cases b2
            · exact False.elim (h2 rfl ⟨k, hk2, hwk⟩)
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hk2]))
          · by_cases hk3 : k ∈ R₃
            · cases b3
              · exact False.elim (h3 rfl ⟨k, hk3, hwk⟩)
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [hk3]))
            · have hkB : k ∈ B := (hmem_B k hke hkf).mpr ⟨hk1, hk2, hk3⟩
              refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
              cases b3 <;> simp [hkB]
    have h111 : ∀ k, k ≠ e → k ≠ f → ω k = true → k ∈ (B ∪ R₃) ∪ R₂ ∪ R₁ :=
      fun k hke hkf _ => hmem_all k hke hkf
    have h011 := hsub_char false true true
    have h101 := hsub_char true false true
    have h001 := hsub_char false false true
    have h110 := hsub_char true true false
    have h010 := hsub_char false true false
    have h100 := hsub_char true false false
    have h000 := hsub_char false false false
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Finset.union_empty,
      true_imp_iff, false_imp_iff, true_and, and_true] at h011 h101 h001 h110 h010 h100 h000
    simp only [hefω.1, hefω.2, true_and, eq_true h111, h011, h101, h001, h110, h010, h100, h000, ↓reduceIte]
    by_cases p1 : ∃ i ∈ R₁, ω i = true <;> by_cases p2 : ∃ j ∈ R₂, ω j = true <;>
      by_cases p3 : ∃ l ∈ R₃, ω l = true <;>
      (simp only [p1, p2, p3, ↓reduceIte, not_true_eq_false, not_false_eq_true,
        and_false, and_self, and_true];
        dsimp only [c₁, c₂, c₃]; ring)
  · have hne : ∀ P : Prop, ¬(ω e = be ∧ ω f = bf ∧ P) := fun _ h => hefω ⟨h.1, h.2.1⟩
    simp [hefω, hne]

/-- **Univariate ULC (`4 * p₀₀ * p₁₁ ≤ (p₁₀ + p₀₁)²`)** for three blocks on any
`IsStronglyRayleigh n μ` with `0 < coeffEF μ e f B true true` and `α₁, α₂ ∈ (0, 1), α₃ ∈ [0, 1]`. -/
lemma F3_disc_nonneg_sr {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    {e f : Fin n} (hef : e ≠ f)
    {R₁ R₂ R₃ : Finset (Fin n)}
    (hR₁R₂ : Disjoint R₁ R₂) (hR₁R₃ : Disjoint R₁ R₃) (hR₂R₃ : Disjoint R₂ R₃)
    (heR₁ : e ∉ R₁) (hfR₁ : f ∉ R₁) (heR₂ : e ∉ R₂) (hfR₂ : f ∉ R₂)
    (heR₃ : e ∉ R₃) (hfR₃ : f ∉ R₃)
    {α₁ α₂ α₃ : ℝ} (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1)
    (hα₃0 : 0 ≤ α₃) (hα₃1 : α₃ ≤ 1)
    (hp2B : 0 < coeffEF μ e f (((Finset.univ.erase e).erase f) \ (R₁ ∪ R₂ ∪ R₃)) true true) :
    4 * threeBlockEntry μ e f R₁ R₂ R₃ α₁ α₂ α₃ false false *
        threeBlockEntry μ e f R₁ R₂ R₃ α₁ α₂ α₃ true true ≤
      (threeBlockEntry μ e f R₁ R₂ R₃ α₁ α₂ α₃ true false +
       threeBlockEntry μ e f R₁ R₂ R₃ α₁ α₂ α₃ false true) ^ 2 := by
  let B := ((Finset.univ.erase e).erase f) \ (R₁ ∪ R₂ ∪ R₃)
  set c₁ := 1 - α₁; set c₂ := 1 - α₂; set c₃ := 1 - α₃
  have hc₁0 : 0 < c₁ := by linarith
  have hc₁1 : c₁ < 1 := by linarith
  have hc₂0 : 0 < c₂ := by linarith
  have hc₂1 : c₂ < 1 := by linarith
  have hc₃0 : 0 ≤ c₃ := by linarith
  have hBR₁ : Disjoint B R₁ := Finset.disjoint_left.mpr fun k hk h1 =>
    (Finset.mem_sdiff.mp hk).2 (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
  have hBR₂ : Disjoint B R₂ := Finset.disjoint_left.mpr fun k hk h2 =>
    (Finset.mem_sdiff.mp hk).2 (Finset.mem_union_left _ (Finset.mem_union_right _ h2))
  have hBR₃ : Disjoint B R₃ := Finset.disjoint_left.mpr fun k hk h3 =>
    (Finset.mem_sdiff.mp hk).2 (Finset.mem_union_right _ h3)
  have heB : e ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).2).1 rfl
  have hfB : f ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  have heAll : e ∉ B ∪ R₁ ∪ R₂ ∪ R₃ := by simp [heB, heR₁, heR₂, heR₃]
  have hfAll : f ∉ B ∪ R₁ ∪ R₂ ∪ R₃ := by simp [hfB, hfR₁, hfR₂, hfR₃]
  set p₀₀ := threeBlockEntry μ e f R₁ R₂ R₃ α₁ α₂ α₃ false false
  set p₁₀ := threeBlockEntry μ e f R₁ R₂ R₃ α₁ α₂ α₃ true false
  set p₀₁ := threeBlockEntry μ e f R₁ R₂ R₃ α₁ α₂ α₃ false true
  set p₁₁ := threeBlockEntry μ e f R₁ R₂ R₃ α₁ α₂ α₃ true true
  have hp₀₀_nn : 0 ≤ p₀₀ := Finset.sum_nonneg fun ω _ => by
    by_cases h : ω e = false ∧ ω f = false
    · simp only [h, and_self, ↓reduceIte]
      exact mul_nonneg (mul_nonneg (mul_nonneg (hSR.1 ω) (by split_ifs <;> linarith))
        (by split_ifs <;> linarith)) (by split_ifs <;> linarith)
    · simp [h]
  by_cases hp₁₁ : p₁₁ ≤ 0
  · nlinarith only [hp₀₀_nn, hp₁₁, sq_nonneg (p₁₀ + p₀₁)]
  · push Not at hp₁₁
    set t₀ := srA2Root μ e f (B ∪ R₃) R₁ R₂ c₁ c₂
    have hmono := srA2Root_mono_union hSR hef hBR₁ hBR₂ hBR₃ hR₁R₂ hR₁R₃ hR₂R₃ heAll hfAll
      hc₁0 hc₁1 hc₂0 hc₂1 hp2B
    have htop := srF2_root_props hSR hef
      (Finset.disjoint_union_left.mpr ⟨hBR₁, hR₁R₃.symm⟩)
      (Finset.disjoint_union_left.mpr ⟨hBR₂, hR₂R₃.symm⟩) hR₁R₂
      (show e ∉ (B ∪ R₃) ∪ R₁ ∪ R₂ by simp [heB, heR₁, heR₂, heR₃])
      (show f ∉ (B ∪ R₃) ∪ R₁ ∪ R₂ by simp [hfB, hfR₁, hfR₂, hfR₃])
      hc₁0 hc₁1 hc₂0 hc₂1 (lt_of_lt_of_le hp2B (coeffEF_mono hSR.1 Finset.subset_union_left true true))
    have hbot := srF2_root_props hSR hef hBR₁ hBR₂ hR₁R₂
      (show e ∉ B ∪ R₁ ∪ R₂ by simp [heB, heR₁, heR₂])
      (show f ∉ B ∪ R₁ ∪ R₂ by simp [hfB, hfR₁, hfR₂])
      hc₁0 hc₁1 hc₂0 hc₂1 hp2B
    have hF3_le : srF2 μ e f (B ∪ R₃) R₁ R₂ c₁ c₂ t₀ - c₃ * srF2 μ e f B R₁ R₂ c₁ c₂ t₀ ≤ 0 := by
      have h0 : srF2 μ e f (B ∪ R₃) R₁ R₂ c₁ c₂ t₀ = 0 := htop.1
      have hnn : 0 ≤ srF2 μ e f B R₁ R₂ c₁ c₂ t₀ := hbot.2.2.1 t₀ hmono
      nlinarith only [h0, hnn, hc₃0]
    have hF3_eq : srF2 μ e f (B ∪ R₃) R₁ R₂ c₁ c₂ t₀ - c₃ * srF2 μ e f B R₁ R₂ c₁ c₂ t₀ =
        p₀₀ + (p₁₀ + p₀₁) * t₀ + p₁₁ * t₀ ^ 2 := by
      rw [srF2_eq_quad μ hef (B ∪ R₃) R₁ R₂ c₁ c₂ t₀, srF2_eq_quad μ hef B R₁ R₂ c₁ c₂ t₀]
      dsimp only [p₀₀, p₁₀, p₀₁, p₁₁]
      rw [threeBlockEntry_eq_ie μ hR₁R₂ hR₁R₃ hR₂R₃ heR₁ hfR₁ heR₂ hfR₂ heR₃ hfR₃ α₁ α₂ α₃ false false,
          threeBlockEntry_eq_ie μ hR₁R₂ hR₁R₃ hR₂R₃ heR₁ hfR₁ heR₂ hfR₂ heR₃ hfR₃ α₁ α₂ α₃ true false,
          threeBlockEntry_eq_ie μ hR₁R₂ hR₁R₃ hR₂R₃ heR₁ hfR₁ heR₂ hfR₂ heR₃ hfR₃ α₁ α₂ α₃ false true,
          threeBlockEntry_eq_ie μ hR₁R₂ hR₁R₃ hR₂R₃ heR₁ hfR₁ heR₂ hfR₂ heR₃ hfR₃ α₁ α₂ α₃ true true]
      ring
    rw [hF3_eq] at hF3_le
    have hsq : (2 * p₁₁ * t₀ + (p₁₀ + p₀₁)) ^ 2 - ((p₁₀ + p₀₁) ^ 2 - 4 * p₀₀ * p₁₁) =
        4 * p₁₁ * (p₀₀ + (p₁₀ + p₀₁) * t₀ + p₁₁ * t₀ ^ 2) := by ring
    nlinarith only [sq_nonneg (2 * p₁₁ * t₀ + (p₁₀ + p₀₁)), hsq, hp₁₁, hF3_le]

/-- **MAIN THEOREM — Full Three-Block `PF₂` Cube `[0, 1]³` for ALL Strongly Rayleigh Measures**:
For EVERY (homogeneous or non-homogeneous) Strongly Rayleigh measure `μ : (Fin n → Bool) → ℝ`,
EVERY distinct `e ≠ f`, EVERY pairwise disjoint `R₁, R₂, R₃ : Finset (Fin n)` (disjoint from `{e, f}`),
and EVERY triple of weights `α₁, α₂, α₃ ∈ [0, 1]`,
`p₀₀(α₁, α₂, α₃) * p₁₁(α₁, α₂, α₃) ≤ p₁₀(α₁, α₂, α₃) * p₀₁(α₁, α₂, α₃)`. -/
theorem stronglyRayleigh_three_blocks_pf2_rr2 {n : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ) {e f : Fin n} (hef : e ≠ f)
    {R₁ R₂ R₃ : Finset (Fin n)}
    (hR₁R₂ : Disjoint R₁ R₂) (hR₁R₃ : Disjoint R₁ R₃) (hR₂R₃ : Disjoint R₂ R₃)
    (heR₁ : e ∉ R₁) (hfR₁ : f ∉ R₁) (heR₂ : e ∉ R₂) (hfR₂ : f ∉ R₂)
    (heR₃ : e ∉ R₃) (hfR₃ : f ∉ R₃)
    {α₁ α₂ α₃ : ℝ} (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1)
    (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hα₃0 : 0 ≤ α₃) (hα₃1 : α₃ ≤ 1) :
    threeBlockEntry μ e f R₁ R₂ R₃ α₁ α₂ α₃ false false *
        threeBlockEntry μ e f R₁ R₂ R₃ α₁ α₂ α₃ true true ≤
      threeBlockEntry μ e f R₁ R₂ R₃ α₁ α₂ α₃ true false *
        threeBlockEntry μ e f R₁ R₂ R₃ α₁ α₂ α₃ false true := by
  let μ_eps (ε : ℝ) : (Fin n → Bool) → ℝ := srMobiusEF ε e f (srShift n ε μ)
  let a1e (ε : ℝ) : ℝ := (1 - ε) * α₁ + ε / 2
  let a2e (ε : ℝ) : ℝ := (1 - ε) * α₂ + ε / 2
  let a3e (ε : ℝ) : ℝ := (1 - ε) * α₃ + ε / 2
  have hcont_sum : ∀ (s : Finset (Fin n → Bool)) (g : (Fin n → Bool) → ℝ → ℝ),
      (∀ i ∈ s, Continuous (g i)) → Continuous (fun x => ∑ i ∈ s, g i x) := by
    intro s g hg
    classical
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert a s' ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a s')).add
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
  have hcont_shift : ∀ ω : Fin n → Bool, Continuous (fun ε : ℝ => srShift n ε μ ω) := by
    intro ω; dsimp only [srShift]
    refine hcont_sum _ _ fun τ _ => ?_
    split_ifs
    · exact continuous_const.mul (continuous_pow _)
    · exact continuous_const
  have hcont_μ : ∀ ω : Fin n → Bool, Continuous (fun ε : ℝ => μ_eps ε ω) := by
    intro ω; dsimp only [μ_eps, srMobiusEF]
    refine (((hcont_shift ω).add ?_).add ?_).add ?_
    · split_ifs; exact continuous_id.mul (hcont_shift _); exact continuous_const
    · split_ifs; exact continuous_id.mul (hcont_shift _); exact continuous_const
    · split_ifs; exact (continuous_pow 2).mul (hcont_shift _); exact continuous_const
  have hcont_a1 : Continuous a1e := by dsimp only [a1e]; fun_prop
  have hcont_a2 : Continuous a2e := by dsimp only [a2e]; fun_prop
  have hcont_a3 : Continuous a3e := by dsimp only [a3e]; fun_prop
  have hcont_entry (be bf : Bool) :
      Continuous (fun ε : ℝ => threeBlockEntry (μ_eps ε) e f R₁ R₂ R₃ (a1e ε) (a2e ε) (a3e ε) be bf) := by
    dsimp only [threeBlockEntry]
    refine hcont_sum _ _ fun ω _ => ?_
    by_cases h : ω e = be ∧ ω f = bf
    · simp only [h, and_self, ↓reduceIte]
      refine (((hcont_μ ω).mul ?_).mul ?_).mul ?_
      · by_cases p1 : ∃ i ∈ R₁, ω i = true
        · simp only [p1, ↓reduceIte]; exact continuous_const
        · simp only [p1, ↓reduceIte]; exact hcont_a1
      · by_cases p2 : ∃ j ∈ R₂, ω j = true
        · simp only [p2, ↓reduceIte]; exact continuous_const
        · simp only [p2, ↓reduceIte]; exact hcont_a2
      · by_cases p3 : ∃ l ∈ R₃, ω l = true
        · simp only [p3, ↓reduceIte]; exact continuous_const
        · simp only [p3, ↓reduceIte]; exact hcont_a3
    · simp only [h, ↓reduceIte]; exact continuous_const
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioo 0 1),
      threeBlockEntry (μ_eps ε) e f R₁ R₂ R₃ (a1e ε) (a2e ε) (a3e ε) false false *
        threeBlockEntry (μ_eps ε) e f R₁ R₂ R₃ (a1e ε) (a2e ε) (a3e ε) true true ≤
      threeBlockEntry (μ_eps ε) e f R₁ R₂ R₃ (a1e ε) (a2e ε) (a3e ε) true false *
        threeBlockEntry (μ_eps ε) e f R₁ R₂ R₃ (a1e ε) (a2e ε) (a3e ε) false true := by
    filter_upwards [self_mem_nhdsWithin] with ε ⟨hε0, hε1⟩
    have hsh := isStronglyRayleigh_shift hSR hε0
    have hSRε : IsStronglyRayleigh n (μ_eps ε) := isStronglyRayleigh_mobiusEF hsh.1 hef hε0
    have ha1_0 : 0 < a1e ε := by dsimp only [a1e]; nlinarith
    have ha1_1 : a1e ε < 1 := by dsimp only [a1e]; nlinarith
    have ha2_0 : 0 < a2e ε := by dsimp only [a2e]; nlinarith
    have ha2_1 : a2e ε < 1 := by dsimp only [a2e]; nlinarith
    have ha3_0 : 0 ≤ a3e ε := by dsimp only [a3e]; nlinarith
    have ha3_1 : a3e ε ≤ 1 := by dsimp only [a3e]; nlinarith
    let ω_ef : Fin n → Bool := fun k => decide (k = e ∨ k = f)
    have hω_ef_pos : 0 < μ_eps ε ω_ef := by
      dsimp only [μ_eps, srMobiusEF]
      have h1 : 0 ≤ srShift n ε μ ω_ef := hsh.1.1 ω_ef
      have h2 : 0 ≤ (if ω_ef e = true then ε * srShift n ε μ (Function.update ω_ef e false) else 0) := by
        split_ifs; exact mul_nonneg (le_of_lt hε0) (hsh.1.1 _); exact le_rfl
      have h3 : 0 ≤ (if ω_ef f = true then ε * srShift n ε μ (Function.update ω_ef f false) else 0) := by
        split_ifs; exact mul_nonneg (le_of_lt hε0) (hsh.1.1 _); exact le_rfl
      have hupd0 : Function.update (Function.update ω_ef e false) f false = fun _ => false := by
        ext k; by_cases hkf : k = f; subst hkf; simp
        by_cases hke : k = e; subst hke; simp [hkf]; simp [ω_ef, hkf, hke]
      have h4 : 0 < (if ω_ef e = true ∧ ω_ef f = true then
          ε ^ 2 * srShift n ε μ (Function.update (Function.update ω_ef e false) f false) else 0) := by
        simp only [ω_ef, true_or, or_true, decide_true, and_self, ↓reduceIte]
        rw [hupd0]; exact mul_pos (pow_pos hε0 2) hsh.2
      linarith
    have hp2B : 0 < coeffEF (μ_eps ε) e f (((Finset.univ.erase e).erase f) \ (R₁ ∪ R₂ ∪ R₃)) true true := by
      dsimp only [coeffEF]
      refine Finset.sum_pos' (fun ω _ => ?_) ⟨ω_ef, Finset.mem_univ _, ?_⟩
      · split_ifs
        · exact hSRε.1 ω
        · exact le_rfl
      have hcond : ω_ef e = true ∧ ω_ef f = true ∧
          ∀ k, k ≠ e → k ≠ f → ω_ef k = true → k ∈ ((Finset.univ.erase e).erase f) \ (R₁ ∪ R₂ ∪ R₃) :=
        ⟨by simp [ω_ef], by simp [ω_ef], fun k hke hkf hwk => by simp [ω_ef, hke, hkf] at hwk⟩
      simp only [eq_true hcond, ↓reduceIte]; exact hω_ef_pos
    set p₀₀ := threeBlockEntry (μ_eps ε) e f R₁ R₂ R₃ (a1e ε) (a2e ε) (a3e ε) false false
    set p₁₀ := threeBlockEntry (μ_eps ε) e f R₁ R₂ R₃ (a1e ε) (a2e ε) (a3e ε) true false
    set p₀₁ := threeBlockEntry (μ_eps ε) e f R₁ R₂ R₃ (a1e ε) (a2e ε) (a3e ε) false true
    set p₁₁ := threeBlockEntry (μ_eps ε) e f R₁ R₂ R₃ (a1e ε) (a2e ε) (a3e ε) true true
    have hlam_bound : ∀ lam : ℝ, 0 < lam → 4 * p₀₀ * p₁₁ ≤ (lam * p₁₀ + lam⁻¹ * p₀₁) ^ 2 := by
      intro lam hlam
      have hSRl := isStronglyRayleigh_extFieldEF hSRε hef hlam
      have hp2Bl : 0 < coeffEF (srExtFieldEF (μ_eps ε) e f lam) e f
          (((Finset.univ.erase e).erase f) \ (R₁ ∪ R₂ ∪ R₃)) true true := by
        have hEq : coeffEF (srExtFieldEF (μ_eps ε) e f lam) e f
            (((Finset.univ.erase e).erase f) \ (R₁ ∪ R₂ ∪ R₃)) true true =
            coeffEF (μ_eps ε) e f (((Finset.univ.erase e).erase f) \ (R₁ ∪ R₂ ∪ R₃)) true true := by
          dsimp only [coeffEF, srExtFieldEF]
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases h : ω e = true ∧ ω f = true ∧
              ∀ k, k ≠ e → k ≠ f → ω k = true → k ∈ ((Finset.univ.erase e).erase f) \ (R₁ ∪ R₂ ∪ R₃)
          · simp only [↓reduceIte, h.1, h.2.1, eq_true h.2.2, and_self, mul_assoc, mul_inv_cancel₀ (ne_of_gt hlam), mul_one]
          · simp only [eq_false h, ↓reduceIte]
        rw [hEq]; exact hp2B
      have hdisc := F3_disc_nonneg_sr hSRl hef hR₁R₂ hR₁R₃ hR₂R₃ heR₁ hfR₁ heR₂ hfR₂ heR₃ hfR₃
        ha1_0 ha1_1 ha2_0 ha2_1 ha3_0 ha3_1 hp2Bl
      have h00 : threeBlockEntry (srExtFieldEF (μ_eps ε) e f lam) e f R₁ R₂ R₃ (a1e ε) (a2e ε) (a3e ε) false false = p₀₀ := by
        dsimp only [p₀₀, threeBlockEntry, srExtFieldEF]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : ω e = false ∧ ω f = false
        · simp only [h, and_self, ↓reduceIte, Bool.false_eq_true, mul_one]
        · simp only [h, ↓reduceIte]
      have h11 : threeBlockEntry (srExtFieldEF (μ_eps ε) e f lam) e f R₁ R₂ R₃ (a1e ε) (a2e ε) (a3e ε) true true = p₁₁ := by
        dsimp only [p₁₁, threeBlockEntry, srExtFieldEF]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : ω e = true ∧ ω f = true
        · simp only [h, and_self, ↓reduceIte, mul_assoc, mul_inv_cancel₀ (ne_of_gt hlam), mul_one]
        · simp only [h, ↓reduceIte]
      have h10 : threeBlockEntry (srExtFieldEF (μ_eps ε) e f lam) e f R₁ R₂ R₃ (a1e ε) (a2e ε) (a3e ε) true false = lam * p₁₀ := by
        dsimp only [p₁₀, threeBlockEntry, srExtFieldEF]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : ω e = true ∧ ω f = false
        · simp only [h, and_self, ↓reduceIte, Bool.false_eq_true, mul_one]; ring
        · simp only [h, ↓reduceIte, mul_zero]
      have h01 : threeBlockEntry (srExtFieldEF (μ_eps ε) e f lam) e f R₁ R₂ R₃ (a1e ε) (a2e ε) (a3e ε) false true = lam⁻¹ * p₀₁ := by
        dsimp only [p₀₁, threeBlockEntry, srExtFieldEF]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : ω e = false ∧ ω f = true
        · simp only [h, and_self, ↓reduceIte, Bool.false_eq_true, mul_one]; ring
        · simp only [h, ↓reduceIte, mul_zero]
      rw [h00, h11, h10, h01] at hdisc
      exact hdisc
    have hp₁₀_nn : 0 ≤ p₁₀ := Finset.sum_nonneg fun ω _ => by
      by_cases h : ω e = true ∧ ω f = false
      · simp only [h, and_self, ↓reduceIte]
        exact mul_nonneg (mul_nonneg (mul_nonneg (hSRε.1 ω) (by split_ifs <;> linarith))
          (by split_ifs <;> linarith)) (by split_ifs <;> linarith)
      · simp [h]
    have hp₀₁_nn : 0 ≤ p₀₁ := Finset.sum_nonneg fun ω _ => by
      by_cases h : ω e = false ∧ ω f = true
      · simp only [h, and_self, ↓reduceIte]
        exact mul_nonneg (mul_nonneg (mul_nonneg (hSRε.1 ω) (by split_ifs <;> linarith))
          (by split_ifs <;> linarith)) (by split_ifs <;> linarith)
      · simp [h]
    by_cases h10 : p₁₀ = 0
    · rw [h10, zero_mul]
      by_contra hgt; push Not at hgt
      let lam := p₀₁ + 1 + (p₀₁ + 1) / Real.sqrt (p₀₀ * p₁₁)
      have hlam_pos : 0 < lam := by positivity
      have hb := hlam_bound lam hlam_pos
      rw [h10, mul_zero, zero_add] at hb
      have h1 : lam⁻¹ * p₀₁ ≤ Real.sqrt (p₀₀ * p₁₁) := by
        rw [inv_mul_eq_div, div_le_iff₀ hlam_pos]
        have hsr : 0 < Real.sqrt (p₀₀ * p₁₁) := Real.sqrt_pos.mpr hgt
        have hmul : (p₀₁ + 1) / Real.sqrt (p₀₀ * p₁₁) * Real.sqrt (p₀₀ * p₁₁) = p₀₁ + 1 :=
          div_mul_cancel₀ _ (ne_of_gt hsr)
        dsimp only [lam]; nlinarith only [hmul, hsr, hp₀₁_nn]
      have h2 : (lam⁻¹ * p₀₁) ^ 2 ≤ p₀₀ * p₁₁ := by
        have hnn : 0 ≤ lam⁻¹ * p₀₁ := mul_nonneg (inv_nonneg.mpr (le_of_lt hlam_pos)) hp₀₁_nn
        nlinarith only [h1, hnn, Real.sq_sqrt (le_of_lt hgt)]
      linarith
    · by_cases h01 : p₀₁ = 0
      · rw [h01, mul_zero]
        by_contra hgt; push Not at hgt
        let lam := Real.sqrt (p₀₀ * p₁₁) / (p₁₀ + 1)
        have hlam_pos : 0 < lam := div_pos (Real.sqrt_pos.mpr hgt) (by linarith)
        have hb := hlam_bound lam hlam_pos
        rw [h01, mul_zero, add_zero] at hb
        have h1 : lam * p₁₀ ≤ Real.sqrt (p₀₀ * p₁₁) := by
          dsimp only [lam]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < p₁₀ + 1)]
          nlinarith only [Real.sqrt_pos.mpr hgt, hp₁₀_nn]
        have h2 : (lam * p₁₀) ^ 2 ≤ p₀₀ * p₁₁ := by
          have hnn : 0 ≤ lam * p₁₀ := mul_nonneg (le_of_lt hlam_pos) hp₁₀_nn
          nlinarith only [h1, hnn, Real.sq_sqrt (le_of_lt hgt)]
        linarith
      · have hp10_pos : 0 < p₁₀ := lt_of_le_of_ne hp₁₀_nn (Ne.symm h10)
        have hp01_pos : 0 < p₀₁ := lt_of_le_of_ne hp₀₁_nn (Ne.symm h01)
        let lam := Real.sqrt (p₀₁ / p₁₀)
        have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos hp01_pos hp10_pos)
        have hb := hlam_bound lam hlam_pos
        have hsq : lam ^ 2 = p₀₁ / p₁₀ := Real.sq_sqrt (le_of_lt (div_pos hp01_pos hp10_pos))
        have hval : (lam * p₁₀ + lam⁻¹ * p₀₁) ^ 2 = 4 * p₁₀ * p₀₁ := by
          have h1 : lam * p₁₀ = lam⁻¹ * p₀₁ := by
            have hne : lam ≠ 0 := ne_of_gt hlam_pos
            field_simp [hne, ne_of_gt hp10_pos]
            have : lam ^ 2 * p₁₀ = p₀₁ := by rw [hsq]; exact div_mul_cancel₀ _ (ne_of_gt hp10_pos)
            linarith
          have h2 : (lam * p₁₀) * (lam⁻¹ * p₀₁) = p₁₀ * p₀₁ := by
            field_simp [ne_of_gt hlam_pos]
          nlinarith only [h1, h2]
        rw [hval] at hb
        linarith
  have : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, zero_le_one⟩
  have hlim := le_of_tendsto_of_tendsto
    (((hcont_entry false false).mul (hcont_entry true true)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (((hcont_entry true false).mul (hcont_entry false true)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    hev
  have hμ0 : μ_eps 0 = μ := by
    ext ω; dsimp only [μ_eps, srMobiusEF, srShift]
    simp only [zero_mul, ite_self, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [Finset.sum_eq_single ω]
    · simp
    · intro τ _ hτω
      split_ifs with hle
      · have hne : (Finset.univ.filter fun i : Fin n => τ i = true ∧ ω i = false).card ≠ 0 := by
          intro h0
          have hemp := Finset.card_eq_zero.mp h0
          apply hτω; ext i
          cases hτi : τ i <;> cases hωi : ω i
          · rfl
          · exfalso; have := hle i hωi; rw [hτi] at this; cases this
          · exfalso; have hmem : i ∈ Finset.univ.filter (fun i : Fin n => τ i = true ∧ ω i = false) := by
              simp [hτi, hωi]
            rw [hemp] at hmem; exact Finset.notMem_empty i hmem
          · rfl
        simp [zero_pow hne]
      · rfl
    · simp
  have ha10 : a1e 0 = α₁ := by simp [a1e]
  have ha20 : a2e 0 = α₂ := by simp [a2e]
  have ha30 : a3e 0 = α₃ := by simp [a3e]
  dsimp only [Pi.mul_apply] at hlim
  rw [hμ0, ha10, ha20, ha30] at hlim
  exact hlim

/-- **COROLLARY — Goldman's Conjecture for `k = 3` Blocks (ALL Strongly Rayleigh Measures)**:
For EVERY Strongly Rayleigh measure `μ` on `{0, 1}^n` (homogeneous or non-homogeneous, determinantal
or non-determinantal), EVERY distinct `e ≠ f`, and EVERY pairwise disjoint `R₁, R₂, R₃ : Finset (Fin n)`
(disjoint from `{e, f}`), conditioning on the three simultaneous non-Pólya–Schur events
`|ω ∩ R₁| ≥ 1 ∧ |ω ∩ R₂| ≥ 1 ∧ |ω ∩ R₃| ≥ 1` preserves negative correlation between `e` and `f`. -/
theorem stronglyRayleigh_goldman_conjecture_k3 {n : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ) {e f : Fin n} (hef : e ≠ f)
    {R₁ R₂ R₃ : Finset (Fin n)}
    (hR₁R₂ : Disjoint R₁ R₂) (hR₁R₃ : Disjoint R₁ R₃) (hR₂R₃ : Disjoint R₂ R₃)
    (heR₁ : e ∉ R₁) (hfR₁ : f ∉ R₁) (heR₂ : e ∉ R₂) (hfR₂ : f ∉ R₂)
    (heR₃ : e ∉ R₃) (hfR₃ : f ∉ R₃) :
    threeBlockEntry μ e f R₁ R₂ R₃ 0 0 0 false false *
        threeBlockEntry μ e f R₁ R₂ R₃ 0 0 0 true true ≤
      threeBlockEntry μ e f R₁ R₂ R₃ 0 0 0 true false *
        threeBlockEntry μ e f R₁ R₂ R₃ 0 0 0 false true :=
  stronglyRayleigh_three_blocks_pf2_rr2 hSR hef hR₁R₂ hR₁R₃ hR₂R₃
    heR₁ hfR₁ heR₂ hfR₂ heR₃ hfR₃ le_rfl zero_le_one le_rfl zero_le_one le_rfl zero_le_one

end IntervalUrns.StronglyRayleighGoldmanThreeBlocks
