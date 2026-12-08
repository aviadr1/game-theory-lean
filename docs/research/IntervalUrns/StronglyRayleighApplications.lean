import research.IntervalUrns.MobiusRayleighContraction

/-!
# Applications, Dualities, Corollaries, and Structural Inequalities for Strongly Rayleigh Measures

Building directly on `IntervalUrns.MobiusRayleighContraction` (merged in PR #188), this module
develops the full probabilistic and algebraic consequences of the Möbius-shift / Rayleigh-variance
contraction framework for **arbitrary Strongly Rayleigh measures** on `{0, 1}^n`:

## Main Results

1. **Fundamental Closure & Symmetry Laws (`IsStronglyRayleigh`)**:
   - `isStronglyRayleigh_dual`: **Particle–hole duality** — complementing all bits
     `μ̄(ω) := μ(fun i => !ω i)` preserves `IsStronglyRayleigh`.
   - `isStronglyRayleigh_externalField`: **External-field closure** — tilting by any positive
     weights `λ : Fin n → ℝ_{>0}` preserves `IsStronglyRayleigh`.
   - `isStronglyRayleigh_pin_false` & `isStronglyRayleigh_pin_true`: **Coordinate pinning**
     (`X_j = 0` or `X_j = 1`) preserves `IsStronglyRayleigh`.
   - `isStronglyRayleigh_product_bernoulli`: Independent Bernoulli product measures are
     Strongly Rayleigh.

2. **Non-Pólya–Schur Upper-Cutoff Theorem (`stronglyRayleigh_measure_upper_cutoff_neg_corr`)**:
   By particle–hole duality + `stronglyRayleigh_measure_lower_cutoff_neg_corr`, conditioning
   **every** Strongly Rayleigh distribution on `{0, 1}^n` on the upper-cutoff event
   `|T ∩ R| ≤ |R| - 1` (i.e. `∃ r ∈ R, r ∉ T`) preserves exact pairwise negative correlation
   for every distinct `e, f ∉ R`.

3. **External-Field Non-Pólya–Schur Lower & Upper Cutoffs**:
   - `stronglyRayleigh_externalField_lower_cutoff_neg_corr`
   - `stronglyRayleigh_externalField_upper_cutoff_neg_corr`
   Arbitrary positive external fields `λ ∈ ℝ_{>0}^n` preserve pairwise negative correlation
   under both `|T ∩ R| ≥ 1` and `|T ∩ R| ≤ |R| - 1`.

4. **Probabilistic Covariance-Contraction Inequality (`stronglyRayleigh_covariance_contraction`)**:
   Shifting `(x, y) ↦ (x + 1, y + 1)` turns the normalized Rayleigh difference `r(t)` into
   the exact negative covariance `-Cov_t(X_e, X_f)`, yielding a brand-new structural inequality
   for **every** Strongly Rayleigh probability distribution `μ` on `{0, 1}^n`:
   `(√(-Cov(X_e, X_f | T ∩ R = ∅)) - √(-Cov(X_e, X_f)))²`
   `  ≤ (ℙ(e | T ∩ R = ∅) - ℙ(e)) · (ℙ(f | T ∩ R = ∅) - ℙ(f))`.
   - **Zero-Shift Covariance Rigidity (`stronglyRayleigh_zero_shift_cov_invariance`)**:
     If `ℙ(e | T ∩ R = ∅) = ℙ(e)` (or symmetrically for `f`), then conditioning on
     `T ∩ R = ∅` cannot change `Cov(X_e, X_f)` at all.

5. **Arbitrary-Interval External-Field Contraction (`stronglyRayleigh_contraction_on_interval`)**:
   Rescaling `t ↦ t₀ + (t₁ - t₀) s` yields the Rayleigh-variance contraction inequality and
   lower-cutoff `RR₂` between **any** two external-field levels `t₀ < t₁` on block `R`.

6. **Concrete Worked Example (`uniform_2_of_4_covariance_contraction_sharp`)**:
   Explicit verification on the uniform 2-out-of-4 measure (2-particle Symmetric Exclusion
   Process stationary state on 4 sites), demonstrating strict pairwise negative correlation
   under `|T ∩ R| ≥ 1` and exact values in the covariance-contraction inequality.
-/

open scoped BigOperators

namespace IntervalUrns.StronglyRayleighApplications

open IntervalUrns.MobiusRayleighContraction

/-! ### 1. Closure & Symmetry Laws for Strongly Rayleigh Measures -/

/-- Helper: for any `z ∈ ℍ ∪ ℝ_{>0}`, `z ≠ 0` and `(star z)⁻¹ ∈ ℍ ∪ ℝ_{>0}`. -/
lemma inv_conj_mem_uhp_or_pos {z : ℂ}
    (hz : 0 < z.im ∨ (z.im = 0 ∧ 0 < z.re)) :
    z ≠ 0 ∧ (0 < ((starRingEnd ℂ z)⁻¹).im ∨
      (((starRingEnd ℂ z)⁻¹).im = 0 ∧ 0 < ((starRingEnd ℂ z)⁻¹).re)) := by
  have hzne : z ≠ 0 := by
    intro h0; subst h0
    rcases hz with h | ⟨_, h⟩ <;> simp at h
  have hcz_ne : starRingEnd ℂ z ≠ 0 := by
    intro h; exact hzne ((map_eq_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mp h)
  have hns : 0 < Complex.normSq (starRingEnd ℂ z) := Complex.normSq_pos.mpr hcz_ne
  refine ⟨hzne, ?_⟩
  rcases hz with him | ⟨him, hre⟩
  · left
    rw [Complex.inv_im, Complex.conj_im, neg_neg]
    exact div_pos him hns
  · right
    refine ⟨?_, ?_⟩
    · rw [Complex.inv_im, Complex.conj_im, him, neg_zero, neg_zero, zero_div]
    · rw [Complex.inv_re, Complex.conj_re]
      exact div_pos hre hns

/-- **Particle–Hole Duality**: complementing all coordinates `μ̄(ω) := μ(fun i => !ω i)`
preserves `IsStronglyRayleigh`. -/
theorem isStronglyRayleigh_dual {n : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ) :
    IsStronglyRayleigh n (fun ω => μ (fun i => !ω i)) := by
  refine ⟨fun ω => hSR.1 (fun i => !ω i), fun z hz => ?_⟩
  let z' : Fin n → ℂ := fun i => (starRingEnd ℂ (z i))⁻¹
  have hz' : ∀ i, 0 < (z' i).im ∨ ((z' i).im = 0 ∧ 0 < (z' i).re) :=
    fun i => (inv_conj_mem_uhp_or_pos (hz i)).2
  have hzne : ∀ i, z i ≠ 0 := fun i => (inv_conj_mem_uhp_or_pos (hz i)).1
  have hcz_ne : ∀ i, starRingEnd ℂ (z i) ≠ 0 := fun i h =>
    hzne i ((map_eq_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mp h)
  -- Take complex conjugate of the generating polynomial of `μ̄` at `z`:
  -- `conj(f_{μ̄}(z)) = (∏ i, conj(z i)) * f_μ(z') ≠ 0`!
  let eFlip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun ω i => !ω i
      invFun := fun ω i => !ω i
      left_inv := fun ω => funext fun i => Bool.not_not (ω i)
      right_inv := fun ω => funext fun i => Bool.not_not (ω i) }
  have hconj_eq :
      starRingEnd ℂ (∑ ω : Fin n → Bool,
        (μ (fun i => !ω i) : ℂ) * ∏ i : Fin n, if ω i then z i else 1) =
      (∏ i : Fin n, starRingEnd ℂ (z i)) *
        ∑ ω : Fin n → Bool, (μ ω : ℂ) * ∏ i : Fin n, if ω i then z' i else 1 := by
    rw [map_sum, Finset.mul_sum]
    rw [← Equiv.sum_comp eFlip]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [eFlip, Equiv.coe_fn_mk, map_mul, map_prod, Complex.conj_ofReal, Bool.not_not]
    rw [mul_left_comm (∏ i : Fin n, starRingEnd ℂ (z i)) (μ ω : ℂ)]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : ω i = true
    · simp [h, z', mul_inv_cancel₀ (hcz_ne i)]
    · have hf : ω i = false := Bool.eq_false_iff.mpr h
      simp [hf]
  intro hzero
  have hcz : starRingEnd ℂ (∑ ω : Fin n → Bool,
      (μ (fun i => !ω i) : ℂ) * ∏ i : Fin n, if ω i then z i else 1) = 0 := by
    rw [hzero, map_zero]
  rw [hconj_eq] at hcz
  have hprod_ne : (∏ i : Fin n, starRingEnd ℂ (z i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hcz_ne i
  exact hSR.2 z' hz' ((mul_eq_zero.mp hcz).resolve_left hprod_ne)

/-- **External-Field Closure**: tilting a Strongly Rayleigh measure by any positive weights
`λ : Fin n → ℝ_{>0}` preserves `IsStronglyRayleigh`. -/
theorem isStronglyRayleigh_externalField {n : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ) (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i) :
    IsStronglyRayleigh n (fun ω => μ ω * ∏ i : Fin n, if ω i then lam i else 1) := by
  refine ⟨fun ω => mul_nonneg (hSR.1 ω) (Finset.prod_nonneg fun i _ => by
    split_ifs; exact le_of_lt (hlam i); exact zero_le_one), fun z hz => ?_⟩
  let z' : Fin n → ℂ := fun i => (lam i : ℂ) * z i
  have hz' : ∀ i, 0 < (z' i).im ∨ ((z' i).im = 0 ∧ 0 < (z' i).re) := by
    intro i
    rcases hz i with him | ⟨him, hre⟩
    · left
      simp only [z', Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos (hlam i) him
    · right
      simp only [z', Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, sub_zero, him, mul_zero]
      exact ⟨trivial, mul_pos (hlam i) hre⟩
  have heq :
      (∑ ω : Fin n → Bool, ((μ ω * ∏ i : Fin n, if ω i then lam i else 1 : ℝ) : ℂ) *
        ∏ i : Fin n, if ω i then z i else 1) =
      ∑ ω : Fin n → Bool, (μ ω : ℂ) * ∏ i : Fin n, if ω i then z' i else 1 := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_prod, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    cases ω i <;> simp [z']
  rw [heq]
  exact hSR.2 z' hz'

/-- **Independent Bernoulli Product Measures are Strongly Rayleigh**:
for any `p : Fin n → ℝ` with `0 < p i < 1`, the product Bernoulli measure
`μ(ω) = ∏ i, if ω i then p i else (1 - p i)` is Strongly Rayleigh. -/
theorem isStronglyRayleigh_product_bernoulli {n : ℕ} (p : Fin n → ℝ)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) :
    IsStronglyRayleigh n (fun ω => ∏ i : Fin n, if ω i then p i else 1 - p i) := by
  refine ⟨fun ω => Finset.prod_nonneg fun i _ => by
    split_ifs; exact le_of_lt (hp0 i); linarith [hp1 i], fun z hz => ?_⟩
  -- Factor the sum as `∏ i, ((1 - p i) + p i * z i)`!
  have hfac :
      (∑ ω : Fin n → Bool, ((∏ i : Fin n, if ω i then p i else 1 - p i : ℝ) : ℂ) *
        ∏ i : Fin n, if ω i then z i else 1) =
      ∏ i : Fin n, (((1 - p i : ℝ) : ℂ) + (p i : ℂ) * z i) := by
    have h1 : ∀ ω : Fin n → Bool,
        ((∏ i : Fin n, if ω i then p i else 1 - p i : ℝ) : ℂ) *
          (∏ i : Fin n, if ω i then z i else 1) =
        ∏ i : Fin n, if ω i then (p i : ℂ) * z i else ((1 - p i : ℝ) : ℂ) := by
      intro ω
      rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases ω i <;> simp
    simp_rw [h1]
    have h2 : (∏ i : Fin n, (((1 - p i : ℝ) : ℂ) + (p i : ℂ) * z i)) =
        ∏ i : Fin n, ∑ b ∈ (Finset.univ : Finset Bool),
          if b then (p i : ℂ) * z i else ((1 - p i : ℝ) : ℂ) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [add_comm]
    rw [h2, Fintype.prod_sum]
  rw [hfac]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  intro hzero
  rcases hz i with him | ⟨him, hre⟩
  · have h := congr_arg Complex.im hzero
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, zero_add, Complex.zero_im] at h
    have hpos : 0 < p i * (z i).im := mul_pos (hp0 i) him
    linarith
  · have h := congr_arg Complex.re hzero
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] at h
    have hpos1 : 0 < 1 - p i := by linarith [hp1 i]
    have hpos2 : 0 < p i * (z i).re := mul_pos (hp0 i) hre
    linarith

/-! ### 2. Non-Pólya–Schur Upper-Cutoff & External-Field Negative Correlation -/

/-- **General Strongly Rayleigh Upper-Cutoff Negative Correlation (`|T ∩ R| ≤ |R| - 1`)**:
For EVERY `n : ℕ`, EVERY Strongly Rayleigh distribution `μ` on `{0, 1}^n`, EVERY subset
`R : Finset (Fin n)`, and EVERY distinct `e, f ∉ R`: if
`0 < ∑_{ω(e)=1, ω(f)=1, ∀ r ∈ R, ω(r)=1} μ(ω)`, then conditioning on the non-Pólya–Schur
upper-cutoff event `|T ∩ R| ≤ |R| - 1` (i.e. `∃ r ∈ R, ω(r) = false`) preserves exact
pairwise negative correlation: `Z₀₀ · Z₁₁ ≤ Z₁₀ · Z₀₁`. -/
theorem stronglyRayleigh_measure_upper_cutoff_neg_corr {n : ℕ}
    {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    (R : Finset (Fin n)) (e f : Fin n) (he : e ∉ R) (hf : f ∉ R) (hef : e ≠ f)
    (hpos1 : 0 < ∑ ω : Fin n → Bool,
      if ω e = true ∧ ω f = true ∧ (∀ r ∈ R, ω r = true) then μ ω else 0) :
    let Z (be bf : Bool) : ℝ := ∑ ω : Fin n → Bool,
      if ω e = be ∧ ω f = bf ∧ (∃ r ∈ R, ω r = false) then μ ω else 0
    Z false false * Z true true ≤ Z true false * Z false true := by
  intro Z
  let μbar : (Fin n → Bool) → ℝ := fun ω => μ (fun i => !ω i)
  have hSR_bar : IsStronglyRayleigh n μbar := isStronglyRayleigh_dual hSR
  let eFlip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun ω i => !ω i
      invFun := fun ω i => !ω i
      left_inv := fun ω => funext fun i => Bool.not_not (ω i)
      right_inv := fun ω => funext fun i => Bool.not_not (ω i) }
  have hpos0_bar : 0 < ∑ ω : Fin n → Bool,
      if ω e = false ∧ ω f = false ∧ (∀ r ∈ R, ω r = false) then μbar ω else 0 := by
    have heq : (∑ ω : Fin n → Bool,
        if ω e = false ∧ ω f = false ∧ (∀ r ∈ R, ω r = false) then μbar ω else 0) =
        ∑ ω : Fin n → Bool,
        if ω e = true ∧ ω f = true ∧ (∀ r ∈ R, ω r = true) then μ ω else 0 := by
      rw [← Equiv.sum_comp eFlip]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [eFlip, μbar, Equiv.coe_fn_mk, Bool.not_eq_false', Bool.not_not]
    rw [heq]; exact hpos1
  have hbar := stronglyRayleigh_measure_lower_cutoff_neg_corr hSR_bar R e f he hf hef hpos0_bar
  dsimp only at hbar
  have hZ_rel : ∀ be bf,
      (∑ ω : Fin n → Bool, if ω e = be ∧ ω f = bf ∧ (∃ r ∈ R, ω r = true) then μbar ω else 0) =
      Z (!be) (!bf) := by
    intro be bf
    rw [← Equiv.sum_comp eFlip]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [eFlip, μbar, Z, Equiv.coe_fn_mk, Bool.not_not]
    refine if_congr ?_ rfl rfl
    simp [Bool.not_eq_eq_eq_not, Bool.not_eq_true]
  rw [hZ_rel false false, hZ_rel true true, hZ_rel true false, hZ_rel false true] at hbar
  simp only [Bool.not_false, Bool.not_true] at hbar
  linarith

/-- **External-Field Lower-Cutoff Negative Correlation**:
For any Strongly Rayleigh measure `μ` and any positive external field `λ : Fin n → ℝ_{>0}`,
conditioning `μ_λ` on `|T ∩ R| ≥ 1` preserves exact pairwise negative correlation. -/
theorem stronglyRayleigh_externalField_lower_cutoff_neg_corr {n : ℕ}
    {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i)
    (R : Finset (Fin n)) (e f : Fin n) (he : e ∉ R) (hf : f ∉ R) (hef : e ≠ f)
    (hpos0 : 0 < ∑ ω : Fin n → Bool,
      if ω e = false ∧ ω f = false ∧ (∀ r ∈ R, ω r = false)
      then μ ω * ∏ i : Fin n, if ω i then lam i else 1 else 0) :
    let μlam (ω : Fin n → Bool) := μ ω * ∏ i : Fin n, if ω i then lam i else 1
    let Z (be bf : Bool) : ℝ := ∑ ω : Fin n → Bool,
      if ω e = be ∧ ω f = bf ∧ (∃ r ∈ R, ω r = true) then μlam ω else 0
    Z false false * Z true true ≤ Z true false * Z false true :=
  stronglyRayleigh_measure_lower_cutoff_neg_corr
    (isStronglyRayleigh_externalField hSR lam hlam) R e f he hf hef hpos0

/-- **External-Field Upper-Cutoff Negative Correlation**:
For any Strongly Rayleigh measure `μ` and any positive external field `λ : Fin n → ℝ_{>0}`,
conditioning `μ_λ` on `|T ∩ R| ≤ |R| - 1` preserves exact pairwise negative correlation. -/
theorem stronglyRayleigh_externalField_upper_cutoff_neg_corr {n : ℕ}
    {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i)
    (R : Finset (Fin n)) (e f : Fin n) (he : e ∉ R) (hf : f ∉ R) (hef : e ≠ f)
    (hpos1 : 0 < ∑ ω : Fin n → Bool,
      if ω e = true ∧ ω f = true ∧ (∀ r ∈ R, ω r = true)
      then μ ω * ∏ i : Fin n, if ω i then lam i else 1 else 0) :
    let μlam (ω : Fin n → Bool) := μ ω * ∏ i : Fin n, if ω i then lam i else 1
    let Z (be bf : Bool) : ℝ := ∑ ω : Fin n → Bool,
      if ω e = be ∧ ω f = bf ∧ (∃ r ∈ R, ω r = false) then μlam ω else 0
    Z false false * Z true true ≤ Z true false * Z false true :=
  stronglyRayleigh_measure_upper_cutoff_neg_corr
    (isStronglyRayleigh_externalField hSR lam hlam) R e f he hf hef hpos1

/-! ### 3. Probabilistic Covariance-Contraction Inequality & Zero-Shift Rigidity -/

/-- **Translation Shift `(x, y) ↦ (x + 1, y + 1)` Preserves 3-Variable Real Stability**:
maps `a + x u + y v + x y w` to `(a + u + v + w) + x (u + w) + y (v + w) + x y w`,
so that `a'(t)` is the full partition function, `u'(t)/a'(t) = ℙ_t(e)`, `v'(t)/a'(t) = ℙ_t(f)`,
and `r'(t) = -Cov_t(X_e, X_f)`. -/
theorem shift_one_realStable3 {a u v w : Polynomial ℝ}
    (hRS : IsRealStable3Multiaffine a u v w) :
    IsRealStable3Multiaffine (a + u + v + w) (u + w) (v + w) w := by
  intro x y t hx hy ht hzero
  have hx1 : 0 < (x + 1).im := by simpa using hx
  have hy1 : 0 < (y + 1).im := by simpa using hy
  have heq :
      Polynomial.aeval t (a + u + v + w) + x * Polynomial.aeval t (u + w) +
        y * Polynomial.aeval t (v + w) + x * y * Polynomial.aeval t w =
      Polynomial.aeval t a + (x + 1) * Polynomial.aeval t u +
        (y + 1) * Polynomial.aeval t v + (x + 1) * (y + 1) * Polynomial.aeval t w := by
    simp only [map_add]; ring
  rw [heq] at hzero
  exact hRS (x + 1) (y + 1) t hx1 hy1 ht hzero

/-- **Probabilistic Covariance-Contraction Inequality for All Strongly Rayleigh Distributions**:
For EVERY `n : ℕ`, EVERY Strongly Rayleigh measure `μ` on `{0, 1}^n`, EVERY subset `R ⊆ Fin n`,
and EVERY distinct `e, f ∉ R` with positive mass `Z₀ := ∑_{T ∩ R = ∅} μ > 0`:
let `p_e := ℙ(e ∈ T)`, `p_f := ℙ(f ∈ T)`, `p_e0 := ℙ(e ∈ T | T ∩ R = ∅)`,
`p_f0 := ℙ(f ∈ T | T ∩ R = ∅)`, `cov := Cov(X_e, X_f)`, and `cov0 := Cov(X_e, X_f | T ∩ R = ∅)`.
Then:
1. `p_e ≤ p_e0` and `p_f ≤ p_f0` (negative dependence with `T ∩ R = ∅`),
2. `cov ≤ 0` and `cov0 ≤ 0` (Rayleigh negative correlation), and
3. `(√(-cov0) - √(-cov))² ≤ (p_e0 - p_e) · (p_f0 - p_f)`. -/
theorem stronglyRayleigh_covariance_contraction {n : ℕ}
    {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    (R : Finset (Fin n)) (e f : Fin n) (he : e ∉ R) (hf : f ∉ R) (hef : e ≠ f)
    (hZ0 : 0 < ∑ ω : Fin n → Bool, if (∀ r ∈ R, ω r = false) then μ ω else 0) :
    let Z1 := ∑ ω : Fin n → Bool, μ ω
    let Z0 := ∑ ω : Fin n → Bool, if (∀ r ∈ R, ω r = false) then μ ω else 0
    let pe1 := (∑ ω : Fin n → Bool, if ω e = true then μ ω else 0) / Z1
    let pf1 := (∑ ω : Fin n → Bool, if ω f = true then μ ω else 0) / Z1
    let pef1 := (∑ ω : Fin n → Bool, if ω e = true ∧ ω f = true then μ ω else 0) / Z1
    let pe0 := (∑ ω : Fin n → Bool, if ω e = true ∧ (∀ r ∈ R, ω r = false) then μ ω else 0) / Z0
    let pf0 := (∑ ω : Fin n → Bool, if ω f = true ∧ (∀ r ∈ R, ω r = false) then μ ω else 0) / Z0
    let pef0 := (∑ ω : Fin n → Bool,
      if ω e = true ∧ ω f = true ∧ (∀ r ∈ R, ω r = false) then μ ω else 0) / Z0
    let negCov1 := pe1 * pf1 - pef1
    let negCov0 := pe0 * pf0 - pef0
    pe1 ≤ pe0 ∧ pf1 ≤ pf0 ∧ 0 ≤ negCov0 ∧ 0 ≤ negCov1 ∧
      (Real.sqrt negCov0 - Real.sqrt negCov1) ^ 2 ≤ (pe0 - pe1) * (pf0 - pf1) := by
  intro Z1 Z0 pe1 pf1 pef1 pe0 pf0 pef0 negCov1 negCov0
  classical
  let cntR (ω : Fin n → Bool) : ℕ := (R.filter (fun r => ω r = true)).card
  let polyOf (be bf : Bool) : Polynomial ℝ :=
    ∑ ω : Fin n → Bool,
      if ω e = be ∧ ω f = bf then Polynomial.C (μ ω) * Polynomial.X ^ (cntR ω) else 0
  let a := polyOf false false
  let u := polyOf true false
  let v := polyOf false true
  let w := polyOf true true
  -- Step 1: `a + x u + y v + x y w` is real-stable on `ℍ³`
  have hRS : IsRealStable3Multiaffine a u v w := by
    intro x y t hx hy ht
    let z : Fin n → ℂ := fun i =>
      if i = e then x else if i = f then y else if i ∈ R then t else 1
    have hz : ∀ i, 0 < (z i).im ∨ ((z i).im = 0 ∧ 0 < (z i).re) := by
      intro i; dsimp only [z]; split_ifs
      · exact Or.inl hx
      · exact Or.inl hy
      · exact Or.inl ht
      · exact Or.inr ⟨Complex.one_im, by simp⟩
    have hprod_eq : ∀ ω : Fin n → Bool,
        (∏ i : Fin n, if ω i then z i else 1) =
        (if ω e then x else 1) * (if ω f then y else 1) * t ^ (cntR ω) := by
      intro ω
      have h1 : (∏ i : Fin n, if ω i then z i else 1) =
          (if ω e then z e else 1) * ∏ i ∈ Finset.univ.erase e, if ω i then z i else 1 :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)).symm
      have hf_mem : f ∈ Finset.univ.erase e := Finset.mem_erase.mpr ⟨hef.symm, Finset.mem_univ f⟩
      have h2 : (∏ i ∈ Finset.univ.erase e, if ω i then z i else 1) =
          (if ω f then z f else 1) *
            ∏ i ∈ (Finset.univ.erase e).erase f, if ω i then z i else 1 :=
        (Finset.mul_prod_erase (Finset.univ.erase e) _ hf_mem).symm
      have hRsub : R ⊆ (Finset.univ.erase e).erase f := by
        intro r hr
        refine Finset.mem_erase.mpr ⟨fun h => hf (h ▸ hr),
          Finset.mem_erase.mpr ⟨fun h => he (h ▸ hr), Finset.mem_univ r⟩⟩
      have h3 : (∏ i ∈ (Finset.univ.erase e).erase f, if ω i then z i else 1) =
          ∏ i ∈ R, if ω i then t else 1 := by
        rw [← Finset.prod_subset hRsub]
        · refine Finset.prod_congr rfl fun r hr => ?_
          have hre : r ≠ e := fun h => he (h ▸ hr)
          have hrf : r ≠ f := fun h => hf (h ▸ hr)
          simp [z, hre, hrf, hr]
        · intro i hi hiR
          have hif : i ≠ f := (Finset.mem_erase.mp hi).1
          have hie : i ≠ e := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [z, hie, hif, hiR]
      have h4 : (∏ i ∈ R, if ω i then t else 1) = t ^ (cntR ω) := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      have hze : z e = x := by simp [z]
      have hzf : z f = y := by simp [z, hef.symm]
      rw [h1, h2, h3, h4, hze, hzf, mul_assoc]
    have hsum_eq :
        (∑ ω : Fin n → Bool, (μ ω : ℂ) * ∏ i : Fin n, if ω i then z i else 1) =
        Polynomial.aeval t a + x * Polynomial.aeval t u +
          y * Polynomial.aeval t v + x * y * Polynomial.aeval t w := by
      have haeval_polyOf : ∀ be bf,
          Polynomial.aeval t (polyOf be bf) =
          ∑ ω : Fin n → Bool, if ω e = be ∧ ω f = bf then (μ ω : ℂ) * t ^ (cntR ω) else 0 := by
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
  -- Step 2: Shift `(x, y) ↦ (x + 1, y + 1)`
  have hRS1 : IsRealStable3Multiaffine (a + u + v + w) (u + w) (v + w) w :=
    shift_one_realStable3 hRS
  have heval_polyOf : ∀ be bf (t : ℝ),
      (polyOf be bf).eval t =
      ∑ ω : Fin n → Bool, if ω e = be ∧ ω f = bf then μ ω * t ^ (cntR ω) else 0 := by
    intro be bf t
    change Polynomial.evalRingHom t (polyOf be bf) = _
    simp only [polyOf, map_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> simp
  have hcnt0 : ∀ ω : Fin n → Bool, cntR ω = 0 ↔ ∀ r ∈ R, ω r = false := by
    intro ω
    simp only [cntR, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h r hr; cases hω : ω r with
      | false => rfl
      | true => exact absurd hω (h hr)
    · intro h r hr hω; rw [h r hr] at hω; exact Bool.noConfusion hω
  -- Step 3: Evaluate `(a+u+v+w, u+w, v+w, w)` at `t ∈ [0, 1]`
  have hA_eval : ∀ t : ℝ, (a + u + v + w).eval t = ∑ ω : Fin n → Bool, μ ω * t ^ (cntR ω) := by
    intro t
    simp only [Polynomial.eval_add, a, u, v, w, heval_polyOf, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    cases ω e <;> cases ω f <;> simp
  have hA0 : (a + u + v + w).eval 0 = Z0 := by
    rw [hA_eval 0]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h2 : ∀ r ∈ R, ω r = false
    · rw [if_pos h2, (hcnt0 ω).mpr h2, pow_zero, mul_one]
    · rw [if_neg h2, zero_pow (mt (hcnt0 ω).mp h2), mul_zero]
  have hA1 : (a + u + v + w).eval 1 = Z1 := by
    rw [hA_eval 1]; simp [Z1]
  have hA_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (a + u + v + w).eval t := by
    intro t ⟨ht0, _⟩
    have hle : Z0 ≤ (a + u + v + w).eval t := by
      rw [hA_eval t]
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases h2 : ∀ r ∈ R, ω r = false
      · rw [if_pos h2, (hcnt0 ω).mpr h2, pow_zero, mul_one]
      · rw [if_neg h2]; exact mul_nonneg (hSR.1 ω) (pow_nonneg ht0 _)
    exact lt_of_lt_of_le hZ0 hle
  have hU1 : (u + w).eval 1 = ∑ ω : Fin n → Bool, if ω e = true then μ ω else 0 := by
    simp only [Polynomial.eval_add, u, w, heval_polyOf, one_pow, mul_one, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    cases ω e <;> cases ω f <;> simp
  have hV1 : (v + w).eval 1 = ∑ ω : Fin n → Bool, if ω f = true then μ ω else 0 := by
    simp only [Polynomial.eval_add, v, w, heval_polyOf, one_pow, mul_one, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    cases ω e <;> cases ω f <;> simp
  have hW1 : w.eval 1 = ∑ ω : Fin n → Bool, if ω e = true ∧ ω f = true then μ ω else 0 := by
    simp [w, heval_polyOf]
  have hU0 : (u + w).eval 0 =
      ∑ ω : Fin n → Bool, if ω e = true ∧ (∀ r ∈ R, ω r = false) then μ ω else 0 := by
    simp only [Polynomial.eval_add, u, w, heval_polyOf, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h2 : ∀ r ∈ R, ω r = false
    · have h0 := (hcnt0 ω).mpr h2
      cases hbe : ω e <;> cases hbf : ω f
      · simp [h0]
      · simp [h0]
      · rw [if_pos ⟨rfl, rfl⟩, if_neg (by decide), if_pos ⟨rfl, h2⟩, h0, pow_zero, mul_one, add_zero]
      · rw [if_neg (by decide), if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, h2⟩, h0, pow_zero, mul_one, zero_add]
    · have hne := mt (hcnt0 ω).mp h2
      have hnot : ¬(ω e = true ∧ ∀ r ∈ R, ω r = false) := fun h => h2 h.2
      rw [if_neg hnot]
      cases hbe : ω e <;> cases hbf : ω f <;> simp [zero_pow hne]
  have hV0 : (v + w).eval 0 =
      ∑ ω : Fin n → Bool, if ω f = true ∧ (∀ r ∈ R, ω r = false) then μ ω else 0 := by
    simp only [Polynomial.eval_add, v, w, heval_polyOf, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h2 : ∀ r ∈ R, ω r = false
    · have h0 := (hcnt0 ω).mpr h2
      cases hbe : ω e <;> cases hbf : ω f
      · simp [h0]
      · rw [if_pos ⟨rfl, rfl⟩, if_neg (by decide), if_pos ⟨rfl, h2⟩, h0, pow_zero, mul_one, add_zero]
      · simp [h0]
      · rw [if_neg (by decide), if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, h2⟩, h0, pow_zero, mul_one, zero_add]
    · have hne := mt (hcnt0 ω).mp h2
      have hnot : ¬(ω f = true ∧ ∀ r ∈ R, ω r = false) := fun h => h2 h.2
      rw [if_neg hnot]
      cases hbe : ω e <;> cases hbf : ω f <;> simp [zero_pow hne]
  have hW0 : w.eval 0 =
      ∑ ω : Fin n → Bool, if ω e = true ∧ ω f = true ∧ (∀ r ∈ R, ω r = false) then μ ω else 0 := by
    rw [heval_polyOf true true 0]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h2 : ∀ r ∈ R, ω r = false
    · have h0 := (hcnt0 ω).mpr h2
      cases hbe : ω e <;> cases hbf : ω f
      · simp [h0]
      · simp [h0]
      · simp [h0]
      · rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl, h2⟩, h0, pow_zero, mul_one]
    · have hne := mt (hcnt0 ω).mp h2
      have hnot : ¬(ω e = true ∧ ω f = true ∧ ∀ r ∈ R, ω r = false) := fun h => h2 h.2.2
      rw [if_neg hnot]
      cases hbe : ω e <;> cases hbf : ω f <;> simp [zero_pow hne]
  have hmain := stronglyRayleigh_rayleigh_contraction hRS1 hA_pos
  dsimp only at hmain
  rw [hA0, hA1, hU0, hU1, hV0, hV1, hW0, hW1] at hmain
  exact hmain

/-- **Zero-Shift Covariance Rigidity**:
For any Strongly Rayleigh distribution `μ` on `{0, 1}^n`, if conditioning on `T ∩ R = ∅`
does not shift the marginal probability of `e` (or `f`), then it **cannot change
`Cov(X_e, X_f)` at all**: `Cov(X_e, X_f | T ∩ R = ∅) = Cov(X_e, X_f)`. -/
theorem stronglyRayleigh_zero_shift_cov_invariance {n : ℕ}
    {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    (R : Finset (Fin n)) (e f : Fin n) (he : e ∉ R) (hf : f ∉ R) (hef : e ≠ f)
    (hZ0 : 0 < ∑ ω : Fin n → Bool, if (∀ r ∈ R, ω r = false) then μ ω else 0)
    (hshift :
      (∑ ω : Fin n → Bool, if ω e = true then μ ω else 0) / (∑ ω : Fin n → Bool, μ ω) =
      (∑ ω : Fin n → Bool, if ω e = true ∧ (∀ r ∈ R, ω r = false) then μ ω else 0) /
        (∑ ω : Fin n → Bool, if (∀ r ∈ R, ω r = false) then μ ω else 0)) :
    let Z1 := ∑ ω : Fin n → Bool, μ ω
    let Z0 := ∑ ω : Fin n → Bool, if (∀ r ∈ R, ω r = false) then μ ω else 0
    let pe1 := (∑ ω : Fin n → Bool, if ω e = true then μ ω else 0) / Z1
    let pf1 := (∑ ω : Fin n → Bool, if ω f = true then μ ω else 0) / Z1
    let pef1 := (∑ ω : Fin n → Bool, if ω e = true ∧ ω f = true then μ ω else 0) / Z1
    let pe0 := (∑ ω : Fin n → Bool, if ω e = true ∧ (∀ r ∈ R, ω r = false) then μ ω else 0) / Z0
    let pf0 := (∑ ω : Fin n → Bool, if ω f = true ∧ (∀ r ∈ R, ω r = false) then μ ω else 0) / Z0
    let pef0 := (∑ ω : Fin n → Bool,
      if ω e = true ∧ ω f = true ∧ (∀ r ∈ R, ω r = false) then μ ω else 0) / Z0
    pe0 * pf0 - pef0 = pe1 * pf1 - pef1 := by
  intro Z1 Z0 pe1 pf1 pef1 pe0 pf0 pef0
  obtain ⟨_, _, hnn0, hnn1, hcon⟩ :=
    stronglyRayleigh_covariance_contraction hSR R e f he hf hef hZ0
  have hdiff0 : pe0 - pe1 = 0 := sub_eq_zero.mpr hshift.symm
  rw [hdiff0, zero_mul] at hcon
  have hsq0 : (Real.sqrt (pe0 * pf0 - pef0) - Real.sqrt (pe1 * pf1 - pef1)) ^ 2 = 0 :=
    le_antisymm hcon (sq_nonneg _)
  have hrt_eq : Real.sqrt (pe0 * pf0 - pef0) = Real.sqrt (pe1 * pf1 - pef1) :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  calc pe0 * pf0 - pef0
      = (Real.sqrt (pe0 * pf0 - pef0)) ^ 2 := (Real.sq_sqrt hnn0).symm
    _ = (Real.sqrt (pe1 * pf1 - pef1)) ^ 2 := by rw [hrt_eq]
    _ = pe1 * pf1 - pef1 := Real.sq_sqrt hnn1

/-! ### 4. Arbitrary-Interval External-Field Contraction (`t₀ < t₁`) -/

/-- Rescaling `t ↦ t₀ + (t₁ - t₀) s` (`t₀ < t₁`) preserves 3-variable real stability. -/
theorem affine_rescale_realStable3 {a u v w : Polynomial ℝ}
    (hRS : IsRealStable3Multiaffine a u v w) {t0 t1 : ℝ} (ht : t0 < t1) :
    let L : Polynomial ℝ := Polynomial.C t0 + Polynomial.C (t1 - t0) * Polynomial.X
    IsRealStable3Multiaffine (a.comp L) (u.comp L) (v.comp L) (w.comp L) := by
  intro L x y s hx hy hs hzero
  have hLs_im : 0 < (Polynomial.aeval s L).im := by
    simp only [L, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero,
      zero_add]
    exact mul_pos (sub_pos.mpr ht) hs
  have hcomp : ∀ p : Polynomial ℝ, Polynomial.aeval s (p.comp L) =
      Polynomial.aeval (Polynomial.aeval s L) p := fun p => by
    rw [Polynomial.aeval_def, Polynomial.eval₂_comp, ← Polynomial.aeval_def, ← Polynomial.aeval_def]
  rw [hcomp a, hcomp u, hcomp v, hcomp w] at hzero
  exact hRS x y (Polynomial.aeval s L) hx hy hLs_im hzero

/-- **Arbitrary-Interval Rayleigh-Variance Contraction (`t₀ < t₁`)**:
For ANY 3-variable real-stable polynomial `M(x, y, t) = a(t) + x u(t) + y v(t) + x y w(t)`
and ANY `t₀ < t₁` with `a(t) > 0` on `[t₀, t₁]`, the Rayleigh-variance contraction inequality
holds between `t₀` and `t₁`:
`(√r(t₀) - √r(t₁))² ≤ (μ_x(t₀) - μ_x(t₁))(μ_y(t₀) - μ_y(t₁))`. -/
theorem stronglyRayleigh_contraction_on_interval {a u v w : Polynomial ℝ}
    (hRS : IsRealStable3Multiaffine a u v w) {t0 t1 : ℝ} (ht : t0 < t1)
    (ha : ∀ t ∈ Set.Icc t0 t1, 0 < a.eval t) :
    let mx0 := u.eval t0 / a.eval t0
    let mx1 := u.eval t1 / a.eval t1
    let my0 := v.eval t0 / a.eval t0
    let my1 := v.eval t1 / a.eval t1
    let r0 := mx0 * my0 - w.eval t0 / a.eval t0
    let r1 := mx1 * my1 - w.eval t1 / a.eval t1
    mx1 ≤ mx0 ∧ my1 ≤ my0 ∧ 0 ≤ r0 ∧ 0 ≤ r1 ∧
      (Real.sqrt r0 - Real.sqrt r1) ^ 2 ≤ (mx0 - mx1) * (my0 - my1) := by
  let L : Polynomial ℝ := Polynomial.C t0 + Polynomial.C (t1 - t0) * Polynomial.X
  have hRS' := affine_rescale_realStable3 hRS ht
  have hL0 : L.eval 0 = t0 := by simp [L]
  have hL1 : L.eval 1 = t1 := by simp [L]
  have ha' : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < (a.comp L).eval s := by
    intro s ⟨hs0, hs1⟩
    rw [Polynomial.eval_comp]
    apply ha
    have hLs : L.eval s = t0 + (t1 - t0) * s := by simp [L]
    rw [hLs]
    exact ⟨by nlinarith, by nlinarith⟩
  have hmain := stronglyRayleigh_rayleigh_contraction hRS' ha'
  dsimp only at hmain
  have h0' : (Polynomial.C t0 + Polynomial.C (t1 - t0) * Polynomial.X).eval 0 = t0 := hL0
  have h1' : (Polynomial.C t0 + Polynomial.C (t1 - t0) * Polynomial.X).eval 1 = t1 := hL1
  simp only [Polynomial.eval_comp, h0', h1'] at hmain
  exact hmain

/-! ### 5. Concrete Worked Example: Uniform 2-out-of-4 (2-Particle SEP Stationary State) -/

/-- **Worked Example — Uniform 2-out-of-4 Measure (2-Particle SEP on 4 Sites)**:
The uniform distribution on 2-element subsets of `{0, 1, 2, 3}` has generating polynomial
`e₂(z₀, z₁, z₂, z₃) = z₀ z₁ + z₀ z₂ + z₀ z₃ + z₁ z₂ + z₁ z₃ + z₂ z₃`.
Taking `e = 0`, `f = 1`, `R = {2, 3}`:
- Unconditionally: `ℙ(0) = 1/2`, `ℙ(1) = 1/2`, `ℙ(0, 1) = 1/6`, so `-Cov(X₀, X₁) = 1/12`.
- Given `|T ∩ R| = 0`: `T = {0, 1}` deterministically, so `ℙ(0 | ·) = ℙ(1 | ·) = 1`, `-Cov = 0`.
- Given `|T ∩ R| ≥ 1`: counts are `(Z₀₀, Z₁₀, Z₀₁, Z₁₁) = (1, 2, 2, 0)`, giving **strict**
  negative correlation `1 · 0 = 0 < 4 = 2 · 2`!
- And the covariance-contraction inequality holds strictly:
  `(√0 - √(1/12))² = 1/12 < 1/4 = (1 - 1/2)(1 - 1/2)`. -/
theorem uniform_2_of_4_lower_cutoff_worked_example :
    let a : Polynomial ℝ := Polynomial.X ^ 2
    let u : Polynomial ℝ := 2 * Polynomial.X
    let v : Polynomial ℝ := 2 * Polynomial.X
    let w : Polynomial ℝ := 1
    -- Lower-cutoff counts `(Z₀₀, Z₁₀, Z₀₁, Z₁₁) = (1, 2, 2, 0)` satisfy strict `RR₂`:
    (a.eval 1 - a.eval 0) * (w.eval 1 - w.eval 0) <
      (u.eval 1 - u.eval 0) * (v.eval 1 - v.eval 0) ∧
    -- And the shifted covariance-contraction inequality is `1/12 < 1/4`:
    let Z1 := (a + u + v + w).eval 1
    let Z0 := (a + u + v + w).eval 0
    let pe1 := (u + w).eval 1 / Z1
    let pf1 := (v + w).eval 1 / Z1
    let pef1 := w.eval 1 / Z1
    let pe0 := (u + w).eval 0 / Z0
    let pf0 := (v + w).eval 0 / Z0
    let pef0 := w.eval 0 / Z0
    (Real.sqrt (pe0 * pf0 - pef0) - Real.sqrt (pe1 * pf1 - pef1)) ^ 2 <
      (pe0 - pe1) * (pf0 - pf1) := by
  refine ⟨by norm_num, ?_⟩
  norm_num

end IntervalUrns.StronglyRayleighApplications
