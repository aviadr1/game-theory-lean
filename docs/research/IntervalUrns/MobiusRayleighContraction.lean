import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# General Strongly Rayleigh Lower-Cutoff Theorem via Möbius Shift & Rayleigh-Variance Contraction

This module proves the **full, unconditional Strongly Rayleigh non-Pólya–Schur lower-cutoff
theorem** for **arbitrary** 3-variable real-stable polynomials multiaffine in `(x, y)` and
**arbitrary** Strongly Rayleigh probability distributions on `{0, 1}^n` — with:
- **ZERO determinantal or matroidal assumptions**,
- **ZERO distinct-roots or degree-bound assumptions** (works for arbitrary repeated roots of `a(t)`),
- **ZERO external stability theorems** (completely self-contained from the upper-half-plane
  nonvanishing definition `M(x, y, t) ≠ 0` on `ℍ³`).

## Proof Architecture

Given any 3-variable real-stable polynomial `M(x, y, t) = a(t) + x u(t) + y v(t) + x y w(t)`
with `a(t) > 0` on `[0, 1]` and `a(0) ≤ a(1)`, define `μ_x(t) = u(t)/a(t)`, `μ_y(t) = v(t)/a(t)`,
and `r(t) = μ_x(t) μ_y(t) - w(t)/a(t)`.

1. **Möbius shift invariance (`mobius_shift_realStable3`)**:
   `x ↦ x / (1 + s₁ x)` preserves `ℍ`, shifts `(μ_x, μ_y) ↦ (μ_x + s₁, μ_y + s₂)`, and
   leaves `r(t)` invariant.
2. **Diagonal specialization (`diag_spec_realStable2Quad`)**:
   Setting `s₁ = -μ_x(0)`, `s₂ = -μ_y(0)` and `x = -α/ζ`, `y = -β/ζ` (`α, β > 0`) yields a
   2-variable real-stable quadratic `G(ζ, t) = a(t) ζ² - b(t) ζ + d(t)` in `(ζ, t)`.
3. **Real-stable quadratic root monotonicity (`realStable2Quad_roots_antitone`)**:
   Both real root branches `ζ₊(t), ζ₋(t)` are antitone on `[0, 1]` (proved directly via
   vertical-line derivatives along `t₀ + iε` and finite-exceptional-set MVT).
4. **Rayleigh-variance contraction inequality (`stronglyRayleigh_rayleigh_contraction`)**:
   Choosing `α = μ_y(0) - μ_y(1)`, `β = μ_x(0) - μ_x(1)` (with `ε → 0⁺` in boundary cases)
   proves `(√r(0) - √r(1))² ≤ (μ_x(0) - μ_x(1))(μ_y(0) - μ_y(1))`.
5. **Exact perfect-square reduction (`stronglyRayleigh_lower_cutoff_rr2`)**:
   For every `α ≤ 1` (`c = 1 - α ≥ 0`) and `s = a(1)/a(0) ≥ 1`:
   `Φ(c) / (a(1) a(0)) ≥ (s - c) r(1) - c (1 - c/s) r(0) + c (√r(0) - √r(1))²`
   `                   = (s √r(1) - c √r(0))² / s ≥ 0`.
6. **Strongly Rayleigh probability corollary (`stronglyRayleigh_measure_lower_cutoff_neg_corr`)**:
   For every Strongly Rayleigh distribution `μ` on `{0, 1}^n`, every `R ⊆ Fin n`, and every
   distinct `e, f ∉ R` with `ℙ(e = 0, f = 0, T ∩ R = ∅) > 0`:
   `ℙ(e ∈ T, f ∈ T | |T ∩ R| ≥ 1) ≤ ℙ(e ∈ T | |T ∩ R| ≥ 1) · ℙ(f ∈ T | |T ∩ R| ≥ 1)`.
-/

open scoped BigOperators

namespace IntervalUrns.MobiusRayleighContraction

/-! ### 1. Definitions -/

/-- A 3-variable polynomial `a(t) + x u(t) + y v(t) + x y w(t)` (multiaffine in `x, y`)
is real-stable if it has no zero in `ℍ³ = {(x, y, t) ∈ ℂ³ : Im x > 0, Im y > 0, Im t > 0}`. -/
def IsRealStable3Multiaffine (a u v w : Polynomial ℝ) : Prop :=
  ∀ x y t : ℂ, 0 < x.im → 0 < y.im → 0 < t.im →
    Polynomial.aeval t a + x * Polynomial.aeval t u +
      y * Polynomial.aeval t v + x * y * Polynomial.aeval t w ≠ 0

/-- A 2-variable polynomial `a(t) ζ² - b(t) ζ + d(t)` is real-stable in `(ζ, t)` if it has
no zero in `ℍ²`. -/
def IsRealStable2Quad (a b d : Polynomial ℝ) : Prop :=
  ∀ ζ t : ℂ, 0 < ζ.im → 0 < t.im →
    Polynomial.aeval t a * ζ ^ 2 - Polynomial.aeval t b * ζ + Polynomial.aeval t d ≠ 0

/-- A nonnegative measure `μ` on `{0, 1}^n` (`Fin n → Bool`) is **Strongly Rayleigh**
(Borcea–Brändén–Liggett 2009) if its multiaffine generating polynomial
`f_μ(z₁, …, zₙ) = ∑_ω μ(ω) ∏_{ω(i) = true} z_i` is nonvanishing on `(ℍ ∪ ℝ_{>0})ⁿ`. -/
def IsStronglyRayleigh (n : ℕ) (μ : (Fin n → Bool) → ℝ) : Prop :=
  (∀ ω, 0 ≤ μ ω) ∧
  ∀ z : Fin n → ℂ, (∀ i, 0 < (z i).im ∨ ((z i).im = 0 ∧ 0 < (z i).re)) →
    (∑ ω : Fin n → Bool, (μ ω : ℂ) * ∏ i : Fin n, if ω i then z i else 1) ≠ 0

/-! ### 2. Complex Upper Half-Plane Helpers & Explicit Right-Half-Plane Square Root -/

lemma im_mobius_pos (s : ℝ) {x : ℂ} (hx : 0 < x.im) :
    1 + (s : ℂ) * x ≠ 0 ∧ 0 < (x / (1 + (s : ℂ) * x)).im := by
  have hden_ne : 1 + (s : ℂ) * x ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    have him := congr_arg Complex.im h
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re, Complex.add_im, Complex.one_im, Complex.mul_im,
      zero_add, add_zero, Complex.zero_im] at hre him
    have hs0 : s = 0 := (mul_eq_zero.mp him).resolve_right (ne_of_gt hx)
    rw [hs0, zero_mul] at hre
    linarith
  refine ⟨hden_ne, ?_⟩
  rw [Complex.div_im, ← sub_div]
  have hnum : x.im * (1 + (s : ℂ) * x).re - x.re * (1 + (s : ℂ) * x).im = x.im := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im, zero_add, add_zero]
    ring
  rw [hnum]
  exact div_pos hx (Complex.normSq_pos.mpr hden_ne)

lemma im_neg_div_pos {α : ℝ} (hα : 0 < α) {ζ : ℂ} (hζ : 0 < ζ.im) :
    ζ ≠ 0 ∧ 0 < (-(α : ℂ) / ζ).im := by
  have hζ_ne : ζ ≠ 0 := by
    intro h; rw [h, Complex.zero_im] at hζ; exact lt_irrefl 0 hζ
  refine ⟨hζ_ne, ?_⟩
  rw [Complex.div_im, ← sub_div]
  simp only [Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, Complex.neg_re,
    Complex.ofReal_re, zero_sub, neg_mul, neg_neg]
  exact div_pos (mul_pos hα hζ) (Complex.normSq_pos.mpr hζ_ne)

/-- Explicit principal square root on `{z : ℂ | 0 < z.re}` using only `Real.sqrt`. -/
noncomputable def csqrtRHP (z : ℂ) : ℂ :=
  let r := Real.sqrt (z.re ^ 2 + z.im ^ 2)
  let u := Real.sqrt ((r + z.re) / 2)
  ⟨u, z.im / (2 * u)⟩

lemma csqrtRHP_sq {z : ℂ} (hz : 0 < z.re) : (csqrtRHP z) ^ 2 = z := by
  set r := Real.sqrt (z.re ^ 2 + z.im ^ 2)
  have hr_ge : z.re ≤ r := by
    have h1 : z.re ^ 2 ≤ z.re ^ 2 + z.im ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    calc z.re = Real.sqrt (z.re ^ 2) := (Real.sqrt_sq (le_of_lt hz)).symm
      _ ≤ Real.sqrt (z.re ^ 2 + z.im ^ 2) := Real.sqrt_le_sqrt h1
  have hr_sq : r ^ 2 = z.re ^ 2 + z.im ^ 2 := Real.sq_sqrt (by positivity)
  have hu_arg_pos : 0 < (r + z.re) / 2 := by linarith
  set u := Real.sqrt ((r + z.re) / 2)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hu_arg_pos
  have hu_sq : u ^ 2 = (r + z.re) / 2 := Real.sq_sqrt (le_of_lt hu_arg_pos)
  have hv_sq : (z.im / (2 * u)) ^ 2 = (r - z.re) / 2 := by
    have hne : (2 * u) ^ 2 ≠ 0 := by positivity
    rw [div_pow, div_eq_div_iff hne (by norm_num : (2 : ℝ) ≠ 0)]
    have h4u2 : (2 * u) ^ 2 = 2 * (r + z.re) := by nlinarith [hu_sq]
    rw [h4u2]
    nlinarith [hr_sq]
  apply Complex.ext
  · dsimp only [csqrtRHP]
    rw [sq, Complex.mul_re]
    change u * u - z.im / (2 * u) * (z.im / (2 * u)) = z.re
    have h1 : u * u = u ^ 2 := (sq u).symm
    have h2 : z.im / (2 * u) * (z.im / (2 * u)) = (z.im / (2 * u)) ^ 2 := (sq _).symm
    rw [h1, h2, hu_sq, hv_sq]; ring
  · dsimp only [csqrtRHP]
    rw [sq, Complex.mul_im]
    change u * (z.im / (2 * u)) + z.im / (2 * u) * u = z.im
    field_simp [ne_of_gt hu_pos]; ring

lemma poly_aeval_ofReal (p : Polynomial ℝ) (t : ℝ) :
    Polynomial.aeval (⟨t, 0⟩ : ℂ) p = Complex.ofReal (p.eval t) := by
  have h0 : (⟨t, 0⟩ : ℂ) = Complex.ofReal t := by apply Complex.ext <;> simp
  rw [h0, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
  simp [Complex.coe_algebraMap]

lemma hasDerivAt_complex_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => (f t).re) f'.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf

lemma hasDerivAt_complex_im {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => (f t).im) f'.im x :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf

/-- Derivative of a real polynomial evaluated along `ε ↦ t₀ + i ε` at `ε = 0`. -/
lemma poly_aeval_vert_hasDerivAt (p : Polynomial ℝ) (t0 : ℝ) :
    HasDerivAt (fun ε : ℝ => Polynomial.aeval (⟨t0, ε⟩ : ℂ) p)
      (Complex.I * Complex.ofReal (p.derivative.eval t0)) 0 := by
  have hline : HasDerivAt (fun ε : ℝ => (⟨t0, ε⟩ : ℂ)) Complex.I 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) (t0 : ℂ)).add
      ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I)
    have hfun : (fun ε : ℝ => (⟨t0, ε⟩ : ℂ)) =
        (fun _ : ℝ => (t0 : ℂ)) + fun y : ℝ => Complex.ofRealCLM y * Complex.I := by
      funext ε; apply Complex.ext <;> simp
    have hder : (0 : ℂ) + Complex.ofRealCLM 1 * Complex.I = Complex.I := by simp
    rw [hder] at h1
    rw [hfun]
    exact h1
  have hp : HasDerivAt (fun z : ℂ => Polynomial.aeval z p)
      (Polynomial.aeval (⟨t0, 0⟩ : ℂ) p.derivative) (⟨t0, 0⟩ : ℂ) :=
    Polynomial.hasDerivAt_aeval p (⟨t0, 0⟩ : ℂ)
  have hcomp := hp.scomp (0 : ℝ) hline
  rw [poly_aeval_ofReal, smul_eq_mul] at hcomp
  exact hcomp

lemma poly_aeval_vert_re_hasDerivAt (p : Polynomial ℝ) (t0 : ℝ) :
    HasDerivAt (fun ε : ℝ => (Polynomial.aeval (⟨t0, ε⟩ : ℂ) p).re) 0 0 := by
  simpa using hasDerivAt_complex_re (poly_aeval_vert_hasDerivAt p t0)

lemma poly_aeval_vert_im_hasDerivAt (p : Polynomial ℝ) (t0 : ℝ) :
    HasDerivAt (fun ε : ℝ => (Polynomial.aeval (⟨t0, ε⟩ : ℂ) p).im) (p.derivative.eval t0) 0 := by
  simpa using hasDerivAt_complex_im (poly_aeval_vert_hasDerivAt p t0)

lemma continuous_vert_line (t : ℝ) : Continuous (fun ε : ℝ => (⟨t, ε⟩ : ℂ)) := by
  have : (fun ε : ℝ => (⟨t, ε⟩ : ℂ)) = fun ε : ℝ => (t : ℂ) + (ε : ℂ) * Complex.I := by
    funext ε; apply Complex.ext <;> simp
  rw [this]
  exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

/-! ### 3. Finite-Exceptional-Set Mean Value Monotonicity -/

/-- If `f : ℝ → ℝ` is continuous on `[a, b]` and has derivative `≤ 0` on `(a, b) \ F`
for a finite set `F`, then `f b ≤ f a`. -/
lemma antitone_endpoints_of_hasDerivAt_nonpos_compl_finite
    {f : ℝ → ℝ} {F : Set ℝ} (hF : F.Finite)
    {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, t ∉ F → ∃ d : ℝ, HasDerivAt f d t ∧ d ≤ 0) :
    f b ≤ f a := by
  classical
  let S (a b : ℝ) : Finset ℝ := hF.toFinset.filter (fun x => a < x ∧ x < b)
  suffices hmain : ∀ n : ℕ, ∀ a b : ℝ, a ≤ b → (S a b).card ≤ n →
      ContinuousOn f (Set.Icc a b) →
      (∀ t ∈ Set.Ioo a b, t ∉ F → ∃ d : ℝ, HasDerivAt f d t ∧ d ≤ 0) →
      f b ≤ f a by
    exact hmain (S a b).card a b hab le_rfl hcont hderiv
  intro n
  induction n with
  | zero =>
    intro a b hab hcard hcont hderiv
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hnoF : ∀ t ∈ Set.Ioo a b, t ∉ F := by
        intro t ht htF
        have hmem : t ∈ S a b :=
          Finset.mem_filter.mpr ⟨hF.mem_toFinset.mpr htF, ht.1, ht.2⟩
        have hpos : 0 < (S a b).card := Finset.card_pos.mpr ⟨t, hmem⟩
        omega
      have hderiv' : ∀ t ∈ Set.Ioo a b, HasDerivAt f (deriv f t) t ∧ deriv f t ≤ 0 := by
        intro t ht
        obtain ⟨d, hd, hdle⟩ := hderiv t ht (hnoF t ht)
        rw [hd.deriv]
        exact ⟨hd, hdle⟩
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt hcont
        (fun t ht => (hderiv' t ht).1)
      have hle : (f b - f a) / (b - a) ≤ 0 := hslope ▸ (hderiv' c hc).2
      have hsub : 0 < b - a := sub_pos.mpr hlt
      have hfb : f b - f a ≤ 0 := (div_nonpos_iff.mp hle).elim
        (fun h => by linarith) (fun h => h.1)
      linarith
  | succ n ih =>
    intro a b hab hcard hcont hderiv
    by_cases hempty : (S a b).Nonempty
    · let m := (S a b).min' hempty
      have hm_mem : m ∈ S a b := Finset.min'_mem (S a b) hempty
      have hm_in : a < m ∧ m < b := (Finset.mem_filter.mp hm_mem).2
      have hleft_card : (S a m).card ≤ 0 := by
        rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hx' := Finset.mem_filter.mp hx
        have hxS : x ∈ S a b :=
          Finset.mem_filter.mpr ⟨hx'.1, hx'.2.1, lt_trans hx'.2.2 hm_in.2⟩
        have hmle : m ≤ x := Finset.min'_le (S a b) x hxS
        linarith [hx'.2.2]
      have hleft : f m ≤ f a := ih a m (le_of_lt hm_in.1) (by omega)
        (hcont.mono (Set.Icc_subset_Icc_right (le_of_lt hm_in.2)))
        (fun t ht => hderiv t ⟨ht.1, lt_trans ht.2 hm_in.2⟩)
      have hright_sub : S m b ⊂ S a b := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun heq => ?_⟩
        · have hx' := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hx'.1, lt_trans hm_in.1 hx'.2.1, hx'.2.2⟩
        · have : m ∈ S m b := heq.symm ▸ hm_mem
          exact lt_irrefl m (Finset.mem_filter.mp this).2.1
      have hright_card : (S m b).card ≤ n := by
        have := Finset.card_lt_card hright_sub
        omega
      have hright : f b ≤ f m := ih m b (le_of_lt hm_in.2) hright_card
        (hcont.mono (Set.Icc_subset_Icc_left (le_of_lt hm_in.1)))
        (fun t ht => hderiv t ⟨lt_trans hm_in.1 ht.1, ht.2⟩)
      exact le_trans hright hleft
    · rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact ih a b hab (by rw [hempty]; simp) hcont hderiv

/-! ### 4. Real-Stable Quadratic Discriminant & Root Monotonicity -/

/-- For a real-stable quadratic `a(t) ζ² - b(t) ζ + d(t)` with `a(t) > 0` on `[0, 1]`,
the discriminant `Δ(t) = b(t)² - 4 a(t) d(t)` is nonnegative on `[0, 1]`. -/
theorem realStable2Quad_disc_nonneg {a b d : Polynomial ℝ} (hRS : IsRealStable2Quad a b d)
    (ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < a.eval t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (b.eval t) ^ 2 - 4 * a.eval t * d.eval t := by
  intro t ht
  by_contra hneg
  push Not at hneg
  have hat : 0 < a.eval t := ha t ht
  let D : Polynomial ℝ := 4 * a * d - b ^ 2
  have hDt : 0 < D.eval t := by
    simp only [D, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_ofNat]
    linarith
  have hD_cont : Continuous (fun ε : ℝ => Polynomial.aeval (⟨t, ε⟩ : ℂ) D) :=
    (Polynomial.continuous_aeval D).comp (continuous_vert_line t)
  have ha_cont : Continuous (fun ε : ℝ => Polynomial.aeval (⟨t, ε⟩ : ℂ) a) :=
    (Polynomial.continuous_aeval a).comp (continuous_vert_line t)
  have hb_cont : Continuous (fun ε : ℝ => Polynomial.aeval (⟨t, ε⟩ : ℂ) b) :=
    (Polynomial.continuous_aeval b).comp (continuous_vert_line t)
  let w : ℝ → ℂ := fun ε => csqrtRHP (Polynomial.aeval (⟨t, ε⟩ : ℂ) D)
  let ζ : ℝ → ℂ := fun ε =>
    (Polynomial.aeval (⟨t, ε⟩ : ℂ) b + Complex.I * w ε) / (2 * Polynomial.aeval (⟨t, ε⟩ : ℂ) a)
  have hw_cont : ContinuousAt w 0 := by
    have hDre0 : 0 < (Polynomial.aeval (⟨t, 0⟩ : ℂ) D).re := by
      rw [poly_aeval_ofReal, Complex.ofReal_re]; exact hDt
    have hu_cont : ContinuousAt (fun ε => Real.sqrt ((Real.sqrt ((Polynomial.aeval (⟨t, ε⟩ : ℂ) D).re ^ 2 +
        (Polynomial.aeval (⟨t, ε⟩ : ℂ) D).im ^ 2) + (Polynomial.aeval (⟨t, ε⟩ : ℂ) D).re) / 2)) 0 :=
      (((Complex.continuous_re.comp hD_cont).pow 2 |>.add
        ((Complex.continuous_im.comp hD_cont).pow 2) |>.sqrt |>.add
        (Complex.continuous_re.comp hD_cont)).div_const 2).sqrt.continuousAt
    have hu0_pos : 0 < Real.sqrt ((Real.sqrt ((Polynomial.aeval (⟨t, 0⟩ : ℂ) D).re ^ 2 +
        (Polynomial.aeval (⟨t, 0⟩ : ℂ) D).im ^ 2) + (Polynomial.aeval (⟨t, 0⟩ : ℂ) D).re) / 2) := by
      apply Real.sqrt_pos.mpr
      have : 0 ≤ Real.sqrt ((Polynomial.aeval (⟨t, 0⟩ : ℂ) D).re ^ 2 +
          (Polynomial.aeval (⟨t, 0⟩ : ℂ) D).im ^ 2) := Real.sqrt_nonneg _
      linarith
    have hv_cont : ContinuousAt (fun ε => (Polynomial.aeval (⟨t, ε⟩ : ℂ) D).im /
        (2 * Real.sqrt ((Real.sqrt ((Polynomial.aeval (⟨t, ε⟩ : ℂ) D).re ^ 2 +
        (Polynomial.aeval (⟨t, ε⟩ : ℂ) D).im ^ 2) + (Polynomial.aeval (⟨t, ε⟩ : ℂ) D).re) / 2))) 0 :=
      (Complex.continuous_im.comp hD_cont).continuousAt.div (continuousAt_const.mul hu_cont)
        (ne_of_gt (mul_pos (by norm_num) hu0_pos))
    have heq : w = fun ε => ((Real.sqrt ((Real.sqrt ((Polynomial.aeval (⟨t, ε⟩ : ℂ) D).re ^ 2 +
        (Polynomial.aeval (⟨t, ε⟩ : ℂ) D).im ^ 2) + (Polynomial.aeval (⟨t, ε⟩ : ℂ) D).re) / 2) : ℝ) : ℂ) +
        (((Polynomial.aeval (⟨t, ε⟩ : ℂ) D).im /
        (2 * Real.sqrt ((Real.sqrt ((Polynomial.aeval (⟨t, ε⟩ : ℂ) D).re ^ 2 +
        (Polynomial.aeval (⟨t, ε⟩ : ℂ) D).im ^ 2) + (Polynomial.aeval (⟨t, ε⟩ : ℂ) D).re) / 2)) : ℝ) : ℂ) *
        Complex.I := by
      funext ε; dsimp only [w, csqrtRHP]; apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero, zero_add]
    rw [heq]
    exact (Complex.continuous_ofReal.continuousAt.comp hu_cont).add
      ((Complex.continuous_ofReal.continuousAt.comp hv_cont).mul continuousAt_const)
  have hζ_cont : ContinuousAt ζ 0 := by
    refine ((hb_cont.continuousAt.add (continuousAt_const.mul hw_cont)).div
      (continuousAt_const.mul ha_cont.continuousAt) ?_)
    rw [poly_aeval_ofReal]
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hat))
  have hζ0_im : 0 < (ζ 0).im := by
    have hw0 : w 0 = Complex.ofReal (Real.sqrt (D.eval t)) := by
      dsimp only [w, csqrtRHP]
      rw [poly_aeval_ofReal, Complex.ofReal_re, Complex.ofReal_im]
      apply Complex.ext
      · simp [Real.sqrt_sq (le_of_lt hDt)]
      · simp
    dsimp only [ζ]
    rw [hw0, poly_aeval_ofReal, poly_aeval_ofReal]
    have h2a_ne : (2 : ℂ) * Complex.ofReal (a.eval t) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hat))
    have : (Complex.ofReal (b.eval t) + Complex.I * Complex.ofReal (Real.sqrt (D.eval t))) /
        (2 * Complex.ofReal (a.eval t)) =
        ⟨b.eval t / (2 * a.eval t), Real.sqrt (D.eval t) / (2 * a.eval t)⟩ := by
      rw [div_eq_iff h2a_ne]
      apply Complex.ext <;> simp <;> field_simp [ne_of_gt hat] <;> ring
    rw [this]
    exact div_pos (Real.sqrt_pos.mpr hDt) (by linarith)
  have hev_im : ∀ᶠ ε in nhds (0 : ℝ), 0 < (ζ ε).im :=
    (Complex.continuous_im.continuousAt.comp hζ_cont).eventually (Ioi_mem_nhds hζ0_im)
  have hev_D : ∀ᶠ ε in nhds (0 : ℝ), 0 < (Polynomial.aeval (⟨t, ε⟩ : ℂ) D).re := by
    have h0 : 0 < (Polynomial.aeval (⟨t, 0⟩ : ℂ) D).re := by
      rw [poly_aeval_ofReal, Complex.ofReal_re]; exact hDt
    exact (Complex.continuous_re.comp hD_cont).continuousAt.eventually (Ioi_mem_nhds h0)
  have hev_a : ∀ᶠ ε in nhds (0 : ℝ), Polynomial.aeval (⟨t, ε⟩ : ℂ) a ≠ 0 := by
    have h0 : Polynomial.aeval (⟨t, 0⟩ : ℂ) a ≠ 0 := by
      rw [poly_aeval_ofReal]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt hat)
    exact ha_cont.continuousAt.eventually_ne h0
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < (ζ ε).im ∧ 0 < (Polynomial.aeval (⟨t, ε⟩ : ℂ) D).re ∧
      Polynomial.aeval (⟨t, ε⟩ : ℂ) a ≠ 0 ∧ 0 < ε := by
    filter_upwards [hev_im.filter_mono nhdsWithin_le_nhds, hev_D.filter_mono nhdsWithin_le_nhds,
      hev_a.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨ε, hζim, hDre, haε, hεpos⟩ := hev.exists
  have hwsq : (w ε) ^ 2 = Polynomial.aeval (⟨t, ε⟩ : ℂ) D := csqrtRHP_sq hDre
  have hroot : Polynomial.aeval (⟨t, ε⟩ : ℂ) a * (ζ ε) ^ 2 -
      Polynomial.aeval (⟨t, ε⟩ : ℂ) b * ζ ε + Polynomial.aeval (⟨t, ε⟩ : ℂ) d = 0 := by
    dsimp only [ζ]
    have h2a : (2 : ℂ) * Polynomial.aeval (⟨t, ε⟩ : ℂ) a ≠ 0 := mul_ne_zero two_ne_zero haε
    have hDeval : Polynomial.aeval (⟨t, ε⟩ : ℂ) D =
        4 * Polynomial.aeval (⟨t, ε⟩ : ℂ) a * Polynomial.aeval (⟨t, ε⟩ : ℂ) d -
        Polynomial.aeval (⟨t, ε⟩ : ℂ) b ^ 2 := by
      simp [D, map_ofNat]
    have hsq : (w ε) ^ 2 = 4 * Polynomial.aeval (⟨t, ε⟩ : ℂ) a * Polynomial.aeval (⟨t, ε⟩ : ℂ) d -
        Polynomial.aeval (⟨t, ε⟩ : ℂ) b ^ 2 := hwsq.trans hDeval
    field_simp [h2a]
    linear_combination -hsq + (w ε) ^ 2 * Complex.I_sq
  exact hRS (ζ ε) ⟨t, ε⟩ hζim hεpos hroot

/-- **Real-Stable Quadratic Root Monotonicity**:
For any real-stable quadratic `a(t) ζ² - b(t) ζ + d(t)` with `a(t) > 0` on `[0, 1]`,
BOTH root branches `ζ₊(t)` and `ζ₋(t)` are antitone on `[0, 1]`. -/
theorem realStable2Quad_roots_antitone {a b d : Polynomial ℝ} (hRS : IsRealStable2Quad a b d)
    (ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < a.eval t) :
    let Δ (t : ℝ) := (b.eval t) ^ 2 - 4 * a.eval t * d.eval t
    (b.eval 1 + Real.sqrt (Δ 1)) / (2 * a.eval 1) ≤
      (b.eval 0 + Real.sqrt (Δ 0)) / (2 * a.eval 0) ∧
    (b.eval 1 - Real.sqrt (Δ 1)) / (2 * a.eval 1) ≤
      (b.eval 0 - Real.sqrt (Δ 0)) / (2 * a.eval 0) := by
  intro Δ
  let Δpoly : Polynomial ℝ := b ^ 2 - 4 * a * d
  have hΔ_eq : ∀ t : ℝ, Δpoly.eval t = Δ t := fun t => by simp [Δpoly, Δ]
  have hΔ_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Δ t := realStable2Quad_disc_nonneg hRS ha
  by_cases hΔ0 : Δpoly = 0
  · have hΔeval0 : ∀ t : ℝ, Δ t = 0 := fun t => by rw [← hΔ_eq t, hΔ0, Polynomial.eval_zero]
    let f : ℝ → ℝ := fun t => b.eval t / (2 * a.eval t)
    have hcont : ContinuousOn f (Set.Icc 0 1) :=
      b.continuous.continuousOn.div (continuous_const.mul a.continuous).continuousOn
        (fun t ht => mul_ne_zero two_ne_zero (ne_of_gt (ha t ht)))
    have hle : f 1 ≤ f 0 := by
      refine antitone_endpoints_of_hasDerivAt_nonpos_compl_finite (F := ∅) Set.finite_empty
        (by norm_num) hcont (fun t ht _ => ?_)
      have hat : 0 < a.eval t := ha t (Set.Ioo_subset_Icc_self ht)
      have hda := Polynomial.hasDerivAt a t
      have hdb := Polynomial.hasDerivAt b t
      set f' : ℝ := (b.derivative.eval t * (2 * a.eval t) -
          b.eval t * (2 * a.derivative.eval t)) / (2 * a.eval t) ^ 2
      have hdf : HasDerivAt f f' t :=
        hdb.div (hda.const_mul 2) (mul_ne_zero two_ne_zero (ne_of_gt hat))
      refine ⟨f', hdf, ?_⟩
      by_contra hpos
      push Not at hpos
      let ζ : ℝ → ℂ := fun ε => Polynomial.aeval (⟨t, ε⟩ : ℂ) b / (2 * Polynomial.aeval (⟨t, ε⟩ : ℂ) a)
      have hζ0 : (ζ 0).im = 0 := by
        dsimp only [ζ]; rw [poly_aeval_ofReal, poly_aeval_ofReal]
        have : Complex.ofReal (b.eval t) / (2 * Complex.ofReal (a.eval t)) =
            Complex.ofReal (b.eval t / (2 * a.eval t)) := by
          push_cast; ring
        rw [this, Complex.ofReal_im]
      have hζ_deriv : HasDerivAt (fun ε : ℝ => (ζ ε).im) f' 0 := by
        have hden0 : 2 * Polynomial.aeval (⟨t, 0⟩ : ℂ) a ≠ 0 := by
          rw [poly_aeval_ofReal]
          exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hat))
        have hdiv := (poly_aeval_vert_hasDerivAt b t).div
          ((poly_aeval_vert_hasDerivAt a t).const_mul (2 : ℂ)) hden0
        have him := hasDerivAt_complex_im hdiv
        have hval : ((Complex.I * Complex.ofReal (b.derivative.eval t) * (2 * Polynomial.aeval (⟨t, 0⟩ : ℂ) a) -
            Polynomial.aeval (⟨t, 0⟩ : ℂ) b * (2 * (Complex.I * Complex.ofReal (a.derivative.eval t)))) /
            (2 * Polynomial.aeval (⟨t, 0⟩ : ℂ) a) ^ 2).im = f' := by
          rw [poly_aeval_ofReal, poly_aeval_ofReal]
          have hnum : Complex.I * Complex.ofReal (b.derivative.eval t) * (2 * Complex.ofReal (a.eval t)) -
              Complex.ofReal (b.eval t) * (2 * (Complex.I * Complex.ofReal (a.derivative.eval t))) =
              Complex.I * Complex.ofReal (b.derivative.eval t * (2 * a.eval t) -
                b.eval t * (2 * a.derivative.eval t)) := by
            push_cast; ring
          have hden : (2 * Complex.ofReal (a.eval t)) ^ 2 = Complex.ofReal ((2 * a.eval t) ^ 2) := by
            push_cast; ring
          rw [hnum, hden, mul_div_assoc, ← Complex.ofReal_div]
          simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, one_mul, zero_add]
          rfl
        simpa [ζ, hval] using him
      have hev_a : ∀ᶠ ε in nhds (0 : ℝ), Polynomial.aeval (⟨t, ε⟩ : ℂ) a ≠ 0 := by
        have hc : Continuous (fun ε : ℝ => Polynomial.aeval (⟨t, ε⟩ : ℂ) a) :=
          (Polynomial.continuous_aeval a).comp (continuous_vert_line t)
        exact hc.continuousAt.eventually_ne
          (by rw [poly_aeval_ofReal]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt hat))
      have hev_im : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < (ζ ε).im := by
        have h1 := hζ_deriv
        rw [hasDerivAt_iff_tendsto_slope_zero] at h1
        have h2 := h1.eventually (Ioi_mem_nhds hpos)
        have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun x hx h0 => ne_of_gt hx h0
        have h3 := h2.filter_mono (nhdsWithin_mono (0 : ℝ) hsub)
        filter_upwards [h3, self_mem_nhdsWithin] with ε hε hεpos
        rw [zero_add, hζ0, sub_zero, smul_eq_mul] at hε
        exact pos_of_mul_pos_right hε (le_of_lt (inv_pos.mpr hεpos))
      have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          Polynomial.aeval (⟨t, ε⟩ : ℂ) a ≠ 0 ∧ 0 < (ζ ε).im ∧ 0 < ε := by
        filter_upwards [hev_a.filter_mono nhdsWithin_le_nhds, hev_im, self_mem_nhdsWithin]
          with ε h1 h2 h3
        exact ⟨h1, h2, h3⟩
      obtain ⟨ε, haε, hζim, hεpos⟩ := hev.exists
      have hD0 : Polynomial.aeval (⟨t, ε⟩ : ℂ) b ^ 2 -
          4 * Polynomial.aeval (⟨t, ε⟩ : ℂ) a * Polynomial.aeval (⟨t, ε⟩ : ℂ) d = 0 := by
        have := congr_arg (Polynomial.aeval (⟨t, ε⟩ : ℂ)) hΔ0
        simpa [Δpoly, map_ofNat] using this
      have hroot : Polynomial.aeval (⟨t, ε⟩ : ℂ) a * (ζ ε) ^ 2 -
          Polynomial.aeval (⟨t, ε⟩ : ℂ) b * ζ ε + Polynomial.aeval (⟨t, ε⟩ : ℂ) d = 0 := by
        dsimp only [ζ]
        have h2a : (2 : ℂ) * Polynomial.aeval (⟨t, ε⟩ : ℂ) a ≠ 0 := mul_ne_zero two_ne_zero haε
        field_simp [h2a]
        linear_combination -hD0
      exact hRS (ζ ε) ⟨t, ε⟩ hζim hεpos hroot
    rw [hΔeval0 1, hΔeval0 0, Real.sqrt_zero, add_zero, add_zero, sub_zero, sub_zero]
    exact ⟨hle, hle⟩
  · have hF : {t : ℝ | Δpoly.IsRoot t}.Finite := Polynomial.finite_setOfPred_isRoot hΔ0
    have hbranch : ∀ σ : ℝ, σ ^ 2 = 1 →
        (b.eval 1 + σ * Real.sqrt (Δ 1)) / (2 * a.eval 1) ≤
        (b.eval 0 + σ * Real.sqrt (Δ 0)) / (2 * a.eval 0) := by
      intro σ hσ
      let f : ℝ → ℝ := fun t => (b.eval t + σ * Real.sqrt (Δ t)) / (2 * a.eval t)
      have hcont : ContinuousOn f (Set.Icc 0 1) := by
        have hΔcont : Continuous Δ := by
          have : Δ = fun t => Δpoly.eval t := funext fun t => (hΔ_eq t).symm
          rw [this]; exact Δpoly.continuous
        exact ((b.continuous.add (continuous_const.mul hΔcont.sqrt)).continuousOn).div
          ((continuous_const.mul a.continuous).continuousOn)
          (fun t ht => mul_ne_zero two_ne_zero (ne_of_gt (ha t ht)))
      refine antitone_endpoints_of_hasDerivAt_nonpos_compl_finite hF (by norm_num) hcont ?_
      intro t ht htF
      have hat : 0 < a.eval t := ha t (Set.Ioo_subset_Icc_self ht)
      have hΔpos : 0 < Δ t := by
        have hnn := hΔ_nn t (Set.Ioo_subset_Icc_self ht)
        have hne : Δ t ≠ 0 := by
          intro h0; exact htF (show Δpoly.eval t = 0 by rw [hΔ_eq t]; exact h0)
        exact lt_of_le_of_ne hnn (Ne.symm hne)
      have hda : HasDerivAt (fun s => a.eval s) (a.derivative.eval t) t := Polynomial.hasDerivAt a t
      have hdb : HasDerivAt (fun s => b.eval s) (b.derivative.eval t) t := Polynomial.hasDerivAt b t
      have hdΔ : HasDerivAt Δ (Δpoly.derivative.eval t) t := by
        have : Δ = fun s => Δpoly.eval s := funext fun s => (hΔ_eq s).symm
        rw [this]; exact Polynomial.hasDerivAt Δpoly t
      have hdsqrt : HasDerivAt (fun s => Real.sqrt (Δ s))
          (Δpoly.derivative.eval t / (2 * Real.sqrt (Δ t))) t := by
        have h := (Real.hasDerivAt_sqrt (ne_of_gt hΔpos)).comp t hdΔ
        have heq : 1 / (2 * Real.sqrt (Δ t)) * Δpoly.derivative.eval t =
            Δpoly.derivative.eval t / (2 * Real.sqrt (Δ t)) := by ring
        rw [heq] at h
        exact h
      set N' : ℝ := b.derivative.eval t + σ * (Δpoly.derivative.eval t / (2 * Real.sqrt (Δ t)))
      set N0 : ℝ := b.eval t + σ * Real.sqrt (Δ t)
      set f' : ℝ := (N' * (2 * a.eval t) - N0 * (2 * a.derivative.eval t)) / (2 * a.eval t) ^ 2
      have hdf : HasDerivAt f f' t :=
        (hdb.add (hdsqrt.const_mul σ)).div (hda.const_mul 2)
          (mul_ne_zero two_ne_zero (ne_of_gt hat))
      refine ⟨f', hdf, ?_⟩
      by_contra hpos
      push Not at hpos
      let w : ℝ → ℂ := fun ε => csqrtRHP (Polynomial.aeval (⟨t, ε⟩ : ℂ) Δpoly)
      let ζ : ℝ → ℂ := fun ε =>
        (Polynomial.aeval (⟨t, ε⟩ : ℂ) b + (σ : ℂ) * w ε) / (2 * Polynomial.aeval (⟨t, ε⟩ : ℂ) a)
      have hw0 : w 0 = Complex.ofReal (Real.sqrt (Δ t)) := by
        dsimp only [w, csqrtRHP]
        rw [poly_aeval_ofReal, hΔ_eq t, Complex.ofReal_re, Complex.ofReal_im]
        apply Complex.ext
        · simp [Real.sqrt_sq (le_of_lt hΔpos)]
        · simp
      have hζ0 : (ζ 0).im = 0 := by
        dsimp only [ζ]
        rw [hw0, poly_aeval_ofReal, poly_aeval_ofReal]
        have : (Complex.ofReal (b.eval t) + (σ : ℂ) * Complex.ofReal (Real.sqrt (Δ t))) /
            (2 * Complex.ofReal (a.eval t)) =
            Complex.ofReal ((b.eval t + σ * Real.sqrt (Δ t)) / (2 * a.eval t)) := by
          push_cast; ring
        rw [this, Complex.ofReal_im]
      have hDre_deriv := poly_aeval_vert_re_hasDerivAt Δpoly t
      have hDim_deriv := poly_aeval_vert_im_hasDerivAt Δpoly t
      have hDre0 : (Polynomial.aeval (⟨t, 0⟩ : ℂ) Δpoly).re = Δ t := by
        rw [poly_aeval_ofReal, hΔ_eq t, Complex.ofReal_re]
      have hDim0 : (Polynomial.aeval (⟨t, 0⟩ : ℂ) Δpoly).im = 0 := by
        rw [poly_aeval_ofReal, Complex.ofReal_im]
      let rfun : ℝ → ℝ := fun ε =>
        Real.sqrt ((Polynomial.aeval (⟨t, ε⟩ : ℂ) Δpoly).re ^ 2 +
          (Polynomial.aeval (⟨t, ε⟩ : ℂ) Δpoly).im ^ 2)
      have hr_deriv : HasDerivAt rfun 0 0 := by
        have hsq1 : HasDerivAt (fun ε => (Polynomial.aeval (⟨t, ε⟩ : ℂ) Δpoly).re ^ 2) 0 0 := by
          convert hDre_deriv.pow 2 using 1; ring
        have hsq2 : HasDerivAt (fun ε => (Polynomial.aeval (⟨t, ε⟩ : ℂ) Δpoly).im ^ 2) 0 0 := by
          convert hDim_deriv.pow 2 using 1; rw [hDim0]; ring
        have hsum : HasDerivAt (fun ε => (Polynomial.aeval (⟨t, ε⟩ : ℂ) Δpoly).re ^ 2 +
            (Polynomial.aeval (⟨t, ε⟩ : ℂ) Δpoly).im ^ 2) 0 0 := by
          convert hsq1.add hsq2 using 1; ring
        have harg0 : (Polynomial.aeval (⟨t, 0⟩ : ℂ) Δpoly).re ^ 2 +
            (Polynomial.aeval (⟨t, 0⟩ : ℂ) Δpoly).im ^ 2 = (Δ t) ^ 2 := by
          rw [hDre0, hDim0]; ring
        have h := (Real.hasDerivAt_sqrt (by rw [harg0]; positivity)).comp (0 : ℝ) hsum
        rw [mul_zero] at h
        exact h
      let ufun : ℝ → ℝ := fun ε => Real.sqrt ((rfun ε + (Polynomial.aeval (⟨t, ε⟩ : ℂ) Δpoly).re) / 2)
      have hu0 : ufun 0 = Real.sqrt (Δ t) := by
        dsimp only [ufun, rfun]
        rw [hDre0, hDim0]
        simp [Real.sqrt_sq (le_of_lt hΔpos)]
      have hu_deriv : HasDerivAt ufun 0 0 := by
        have harg : HasDerivAt (fun ε => (rfun ε + (Polynomial.aeval (⟨t, ε⟩ : ℂ) Δpoly).re) / 2) 0 0 := by
          convert (hr_deriv.add hDre_deriv).div_const 2 using 1; ring
        have harg0 : (rfun 0 + (Polynomial.aeval (⟨t, 0⟩ : ℂ) Δpoly).re) / 2 = Δ t := by
          dsimp only [rfun]; rw [hDre0, hDim0]
          simp [Real.sqrt_sq (le_of_lt hΔpos)]
        have h := (Real.hasDerivAt_sqrt (by rw [harg0]; exact ne_of_gt hΔpos)).comp (0 : ℝ) harg
        rw [mul_zero] at h
        exact h
      have hv_deriv : HasDerivAt (fun ε => (w ε).im)
          (Δpoly.derivative.eval t / (2 * Real.sqrt (Δ t))) 0 := by
        have h := hDim_deriv.div (hu_deriv.const_mul 2)
          (by rw [hu0]; exact mul_ne_zero two_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hΔpos)))
        have hval : (Δpoly.derivative.eval t * (2 * ufun 0) -
            (Polynomial.aeval (⟨t, 0⟩ : ℂ) Δpoly).im * (2 * 0)) / (2 * ufun 0) ^ 2 =
            Δpoly.derivative.eval t / (2 * Real.sqrt (Δ t)) := by
          rw [hu0, hDim0]
          have hne : Real.sqrt (Δ t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hΔpos)
          field_simp [hne]; ring
        rw [hval] at h
        exact h
      have hw_deriv : HasDerivAt w
          (Complex.I * Complex.ofReal (Δpoly.derivative.eval t / (2 * Real.sqrt (Δ t)))) 0 := by
        have hre : HasDerivAt (fun ε => (w ε).re) 0 0 := hu_deriv
        have h1 : HasDerivAt (fun ε => ((w ε).re : ℂ)) (Complex.ofRealCLM 0) 0 :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hre
        have h2 : HasDerivAt (fun ε => ((w ε).im : ℂ) * Complex.I)
            (Complex.ofRealCLM (Δpoly.derivative.eval t / (2 * Real.sqrt (Δ t))) * Complex.I) 0 :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hv_deriv).mul_const Complex.I
        have h3 := h1.add h2
        have heq_w : w = fun ε => ((w ε).re : ℂ) + ((w ε).im : ℂ) * Complex.I := by
          funext ε; apply Complex.ext <;> simp
        rw [heq_w]
        convert h3 using 1
        simp [mul_comm]
      have hζ_deriv : HasDerivAt (fun ε => (ζ ε).im) f' 0 := by
        have hnum_d := (poly_aeval_vert_hasDerivAt b t).add (hw_deriv.const_mul (σ : ℂ))
        have hden_d := (poly_aeval_vert_hasDerivAt a t).const_mul (2 : ℂ)
        have hden0 : 2 * Polynomial.aeval (⟨t, 0⟩ : ℂ) a ≠ 0 := by
          rw [poly_aeval_ofReal]
          exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hat))
        have hdiv := hnum_d.div hden_d hden0
        have him := hasDerivAt_complex_im hdiv
        have hval : (((Complex.I * Complex.ofReal (b.derivative.eval t) +
            (σ : ℂ) * (Complex.I * Complex.ofReal (Δpoly.derivative.eval t / (2 * Real.sqrt (Δ t))))) *
            (2 * Polynomial.aeval (⟨t, 0⟩ : ℂ) a) -
            (Polynomial.aeval (⟨t, 0⟩ : ℂ) b + (σ : ℂ) * w 0) *
            (2 * (Complex.I * Complex.ofReal (a.derivative.eval t)))) /
            (2 * Polynomial.aeval (⟨t, 0⟩ : ℂ) a) ^ 2).im = f' := by
          rw [hw0, poly_aeval_ofReal, poly_aeval_ofReal]
          have hnum_eq :
              (Complex.I * Complex.ofReal (b.derivative.eval t) +
                (σ : ℂ) * (Complex.I * Complex.ofReal (Δpoly.derivative.eval t / (2 * Real.sqrt (Δ t))))) *
                (2 * Complex.ofReal (a.eval t)) -
              (Complex.ofReal (b.eval t) + (σ : ℂ) * Complex.ofReal (Real.sqrt (Δ t))) *
                (2 * (Complex.I * Complex.ofReal (a.derivative.eval t))) =
              Complex.I * Complex.ofReal (N' * (2 * a.eval t) - N0 * (2 * a.derivative.eval t)) := by
            dsimp only [N', N0]; push_cast; ring
          have hden_eq : (2 * Complex.ofReal (a.eval t)) ^ 2 = Complex.ofReal ((2 * a.eval t) ^ 2) := by
            push_cast; ring
          rw [hnum_eq, hden_eq, mul_div_assoc, ← Complex.ofReal_div]
          simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, one_mul, zero_add]
          rfl
        have hhim : HasDerivAt (fun ε => (ζ ε).im)
            (((Complex.I * Complex.ofReal (b.derivative.eval t) +
              (σ : ℂ) * (Complex.I * Complex.ofReal (Δpoly.derivative.eval t / (2 * Real.sqrt (Δ t))))) *
              (2 * Polynomial.aeval (⟨t, 0⟩ : ℂ) a) -
              (Polynomial.aeval (⟨t, 0⟩ : ℂ) b + (σ : ℂ) * w 0) *
              (2 * (Complex.I * Complex.ofReal (a.derivative.eval t)))) /
              (2 * Polynomial.aeval (⟨t, 0⟩ : ℂ) a) ^ 2).im 0 := him
        rwa [hval] at hhim
      have hev_im : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < (ζ ε).im := by
        have h1 := hζ_deriv
        rw [hasDerivAt_iff_tendsto_slope_zero] at h1
        have h2 := h1.eventually (Ioi_mem_nhds hpos)
        have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun x hx h0 => ne_of_gt hx h0
        have h3 := h2.filter_mono (nhdsWithin_mono (0 : ℝ) hsub)
        filter_upwards [h3, self_mem_nhdsWithin] with ε hε hεpos
        rw [zero_add, hζ0, sub_zero, smul_eq_mul] at hε
        exact pos_of_mul_pos_right hε (le_of_lt (inv_pos.mpr hεpos))
      have hev_Δ : ∀ᶠ ε in nhds (0 : ℝ), 0 < (Polynomial.aeval (⟨t, ε⟩ : ℂ) Δpoly).re := by
        have hc : Continuous (fun ε : ℝ => (Polynomial.aeval (⟨t, ε⟩ : ℂ) Δpoly).re) :=
          Complex.continuous_re.comp ((Polynomial.continuous_aeval Δpoly).comp (continuous_vert_line t))
        exact hc.continuousAt.eventually (Ioi_mem_nhds (by change (Polynomial.aeval (⟨t, 0⟩ : ℂ) Δpoly).re > 0; rw [hDre0]; exact hΔpos))
      have hev_a : ∀ᶠ ε in nhds (0 : ℝ), Polynomial.aeval (⟨t, ε⟩ : ℂ) a ≠ 0 := by
        have hc : Continuous (fun ε : ℝ => Polynomial.aeval (⟨t, ε⟩ : ℂ) a) :=
          (Polynomial.continuous_aeval a).comp (continuous_vert_line t)
        exact hc.continuousAt.eventually_ne
          (by rw [poly_aeval_ofReal]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt hat))
      have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          0 < (ζ ε).im ∧ 0 < (Polynomial.aeval (⟨t, ε⟩ : ℂ) Δpoly).re ∧
          Polynomial.aeval (⟨t, ε⟩ : ℂ) a ≠ 0 ∧ 0 < ε := by
        filter_upwards [hev_im, hev_Δ.filter_mono nhdsWithin_le_nhds,
          hev_a.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε h1 h2 h3 h4
        exact ⟨h1, h2, h3, h4⟩
      obtain ⟨ε, hζim, hΔre, haε, hεpos⟩ := hev.exists
      have hwsq : (w ε) ^ 2 = Polynomial.aeval (⟨t, ε⟩ : ℂ) Δpoly := csqrtRHP_sq hΔre
      have hroot : Polynomial.aeval (⟨t, ε⟩ : ℂ) a * (ζ ε) ^ 2 -
          Polynomial.aeval (⟨t, ε⟩ : ℂ) b * ζ ε + Polynomial.aeval (⟨t, ε⟩ : ℂ) d = 0 := by
        dsimp only [ζ]
        have h2a : (2 : ℂ) * Polynomial.aeval (⟨t, ε⟩ : ℂ) a ≠ 0 := mul_ne_zero two_ne_zero haε
        have hΔeval : Polynomial.aeval (⟨t, ε⟩ : ℂ) Δpoly =
            Polynomial.aeval (⟨t, ε⟩ : ℂ) b ^ 2 -
            4 * Polynomial.aeval (⟨t, ε⟩ : ℂ) a * Polynomial.aeval (⟨t, ε⟩ : ℂ) d := by
          simp [Δpoly, map_ofNat]
        have hσC : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
        have hsq : (w ε) ^ 2 = Polynomial.aeval (⟨t, ε⟩ : ℂ) b ^ 2 -
            4 * Polynomial.aeval (⟨t, ε⟩ : ℂ) a * Polynomial.aeval (⟨t, ε⟩ : ℂ) d := hwsq.trans hΔeval
        field_simp [h2a]
        linear_combination (σ : ℂ) ^ 2 * hsq +
          (Polynomial.aeval (⟨t, ε⟩ : ℂ) b ^ 2 -
            4 * Polynomial.aeval (⟨t, ε⟩ : ℂ) a * Polynomial.aeval (⟨t, ε⟩ : ℂ) d) * (hσC - 1)
      exact hRS (ζ ε) ⟨t, ε⟩ hζim hεpos hroot
    refine ⟨?_, ?_⟩
    · simpa using hbranch 1 (by norm_num)
    · simpa [sub_eq_add_neg] using hbranch (-1) (by norm_num)

/-! ### 5. Möbius Shift, Diagonal Specialization & Rayleigh-Variance Contraction -/

/-- Möbius shift `x ↦ x / (1 + s₁ x)`, `y ↦ y / (1 + s₂ y)` preserves 3-variable real stability. -/
theorem mobius_shift_realStable3 {a u v w : Polynomial ℝ}
    (hRS : IsRealStable3Multiaffine a u v w) (s1 s2 : ℝ) :
    IsRealStable3Multiaffine a
      (u + Polynomial.C s1 * a)
      (v + Polynomial.C s2 * a)
      (w + Polynomial.C s2 * u + Polynomial.C s1 * v + Polynomial.C (s1 * s2) * a) := by
  intro x y t hx hy ht hzero
  obtain ⟨h1ne, hx'⟩ := im_mobius_pos s1 hx
  obtain ⟨h2ne, hy'⟩ := im_mobius_pos s2 hy
  have hfac :
      Polynomial.aeval t a + x * Polynomial.aeval t (u + Polynomial.C s1 * a) +
        y * Polynomial.aeval t (v + Polynomial.C s2 * a) +
        x * y * Polynomial.aeval t
          (w + Polynomial.C s2 * u + Polynomial.C s1 * v + Polynomial.C (s1 * s2) * a) =
      (1 + (s1 : ℂ) * x) * (1 + (s2 : ℂ) * y) *
        (Polynomial.aeval t a + (x / (1 + (s1 : ℂ) * x)) * Polynomial.aeval t u +
          (y / (1 + (s2 : ℂ) * y)) * Polynomial.aeval t v +
          (x / (1 + (s1 : ℂ) * x)) * (y / (1 + (s2 : ℂ) * y)) * Polynomial.aeval t w) := by
    simp only [map_add, map_mul, Polynomial.aeval_C, Complex.coe_algebraMap]
    have hmul_ne : (1 + (s1 : ℂ) * x) * (1 + (s2 : ℂ) * y) ≠ 0 := mul_ne_zero h1ne h2ne
    have h1 : (1 + (s1 : ℂ) * x) * (x / (1 + (s1 : ℂ) * x)) = x := mul_div_cancel₀ x h1ne
    have h2 : (1 + (s2 : ℂ) * y) * (y / (1 + (s2 : ℂ) * y)) = y := mul_div_cancel₀ y h2ne
    linear_combination -Polynomial.aeval t u * (1 + (s2 : ℂ) * y) * h1 -
      Polynomial.aeval t v * (1 + (s1 : ℂ) * x) * h2 -
      Polynomial.aeval t w * (x / (1 + (s1 : ℂ) * x)) * (1 + (s1 : ℂ) * x) * h2 -
      Polynomial.aeval t w * y * h1
  rw [hfac] at hzero
  have hprod_ne : (1 + (s1 : ℂ) * x) * (1 + (s2 : ℂ) * y) ≠ 0 := mul_ne_zero h1ne h2ne
  exact hRS (x / (1 + (s1 : ℂ) * x)) (y / (1 + (s2 : ℂ) * y)) t hx' hy' ht
    ((mul_eq_zero.mp hzero).resolve_left hprod_ne)

/-- Diagonal specialization `x = -α/ζ`, `y = -β/ζ` (`α, β > 0`) turns a 3-variable real-stable
multiaffine polynomial into a 2-variable real-stable quadratic `a(t) ζ² - (α u + β v) ζ + α β w`. -/
theorem diag_spec_realStable2Quad {a u v w : Polynomial ℝ}
    (hRS : IsRealStable3Multiaffine a u v w) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsRealStable2Quad a (Polynomial.C α * u + Polynomial.C β * v) (Polynomial.C (α * β) * w) := by
  intro ζ t hζ ht hzero
  obtain ⟨hζ_ne, hx'⟩ := im_neg_div_pos hα hζ
  obtain ⟨_, hy'⟩ := im_neg_div_pos hβ hζ
  have hfac :
      Polynomial.aeval t a * ζ ^ 2 -
        Polynomial.aeval t (Polynomial.C α * u + Polynomial.C β * v) * ζ +
        Polynomial.aeval t (Polynomial.C (α * β) * w) =
      ζ ^ 2 * (Polynomial.aeval t a + (-(α : ℂ) / ζ) * Polynomial.aeval t u +
        (-(β : ℂ) / ζ) * Polynomial.aeval t v +
        (-(α : ℂ) / ζ) * (-(β : ℂ) / ζ) * Polynomial.aeval t w) := by
    simp only [map_add, map_mul, Polynomial.aeval_C, Complex.coe_algebraMap]
    field_simp [hζ_ne]
    ring
  rw [hfac] at hzero
  exact hRS (-(α : ℂ) / ζ) (-(β : ℂ) / ζ) t hx' hy' ht
    ((mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 hζ_ne))

/-- Pure real-algebra helper: extract `0 ≤ p`, `0 ≤ q`, and `(√r0 - √r1)² ≤ p * q`
from the family of quadratic root bounds over all `α, β > 0`. -/
private lemma contraction_from_quad_bounds {p q r0 r1 : ℝ}
    (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1)
    (hquad : ∀ α β : ℝ, 0 < α → 0 < β →
      (-(α * p + β * q) + Real.sqrt ((α * p - β * q) ^ 2 + 4 * α * β * r1)) / 2 ≤
        Real.sqrt (α * β * r0) ∧
      (-(α * p + β * q) - Real.sqrt ((α * p - β * q) ^ 2 + 4 * α * β * r1)) / 2 ≤
        -Real.sqrt (α * β * r0)) :
    0 ≤ p ∧ 0 ≤ q ∧ (Real.sqrt r0 - Real.sqrt r1) ^ 2 ≤ p * q := by
  have hpq_sum : ∀ α β : ℝ, 0 < α → 0 < β → 0 ≤ α * p + β * q := by
    intro α β hα hβ
    obtain ⟨hplus, hminus⟩ := hquad α β hα hβ
    linarith
  have hp_nn : 0 ≤ p := by
    by_contra hp_neg; push Not at hp_neg
    have habs_p : 0 < |p| := abs_pos.mpr (ne_of_lt hp_neg)
    have hβ_pos : 0 < |p| / (|q| + 1) / 2 := by positivity
    have h := hpq_sum 1 (|p| / (|q| + 1) / 2) one_pos hβ_pos
    have h1 : |p| / (|q| + 1) / 2 * q ≤ |p| / 2 := by
      have hqle : q ≤ |q| := le_abs_self q
      have hq1 : |q| / (|q| + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      calc |p| / (|q| + 1) / 2 * q
          ≤ |p| / (|q| + 1) / 2 * |q| := mul_le_mul_of_nonneg_left hqle (le_of_lt hβ_pos)
        _ = (|p| / 2) * (|q| / (|q| + 1)) := by ring
        _ ≤ (|p| / 2) * 1 := mul_le_mul_of_nonneg_left hq1 (by linarith)
        _ = |p| / 2 := mul_one _
    rw [abs_of_neg hp_neg] at h h1
    linarith
  have hq_nn : 0 ≤ q := by
    by_contra hq_neg; push Not at hq_neg
    have habs_q : 0 < |q| := abs_pos.mpr (ne_of_lt hq_neg)
    have hα_pos : 0 < |q| / (|p| + 1) / 2 := by positivity
    have h := hpq_sum (|q| / (|p| + 1) / 2) 1 hα_pos one_pos
    have h1 : |q| / (|p| + 1) / 2 * p ≤ |q| / 2 := by
      have hple : p ≤ |p| := le_abs_self p
      have hp1 : |p| / (|p| + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      calc |q| / (|p| + 1) / 2 * p
          ≤ |q| / (|p| + 1) / 2 * |p| := mul_le_mul_of_nonneg_left hple (le_of_lt hα_pos)
        _ = (|q| / 2) * (|p| / (|p| + 1)) := by ring
        _ ≤ (|q| / 2) * 1 := mul_le_mul_of_nonneg_left hp1 (by linarith)
        _ = |q| / 2 := mul_one _
    rw [abs_of_neg hq_neg] at h h1
    linarith
  -- Helper for boundary case `p = 0, q > 0` (also handles `p > 0, q = 0` by symmetry!)
  have hzero_case : ∀ (a : ℝ), 0 < a →
      (∀ ε : ℝ, 0 < ε →
        (-(ε * a) + Real.sqrt ((ε * a) ^ 2 + 4 * ε * r1)) / 2 ≤ Real.sqrt (ε * r0) ∧
        (-(ε * a) - Real.sqrt ((ε * a) ^ 2 + 4 * ε * r1)) / 2 ≤ -Real.sqrt (ε * r0)) →
      Real.sqrt r0 = Real.sqrt r1 := by
    intro a ha hbd
    have hle1 : Real.sqrt r1 ≤ Real.sqrt r0 := by
      by_contra hlt; push Not at hlt
      set δ := Real.sqrt r1 - Real.sqrt r0
      have hδ : 0 < δ := by linarith
      let ε : ℝ := (δ / (a + 1)) ^ 2
      have hε : 0 < ε := by positivity
      obtain ⟨hplus, _⟩ := hbd ε hε
      have hsq : Real.sqrt (ε * r0) = Real.sqrt ε * Real.sqrt r0 := Real.sqrt_mul (le_of_lt hε) r0
      have hsq1 : 2 * Real.sqrt ε * Real.sqrt r1 ≤ Real.sqrt ((ε * a) ^ 2 + 4 * ε * r1) := by
        have h1 : (2 * Real.sqrt ε * Real.sqrt r1) ^ 2 ≤ (ε * a) ^ 2 + 4 * ε * r1 := by
          have : (2 * Real.sqrt ε * Real.sqrt r1) ^ 2 = 4 * ε * r1 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hε), Real.sq_sqrt hr1]; ring
          rw [this]; nlinarith [sq_nonneg (ε * a)]
        calc 2 * Real.sqrt ε * Real.sqrt r1
            = Real.sqrt ((2 * Real.sqrt ε * Real.sqrt r1) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt ((ε * a) ^ 2 + 4 * ε * r1) := Real.sqrt_le_sqrt h1
      have hstep : Real.sqrt ε * δ ≤ ε * a / 2 := by rw [hsq] at hplus; dsimp only [δ]; linarith
      have hsqrtε : Real.sqrt ε = δ / (a + 1) := Real.sqrt_sq (by positivity)
      have hε_eq : ε = Real.sqrt ε * (δ / (a + 1)) := by rw [hsqrtε]; dsimp only [ε]; ring
      have hdiv : δ ≤ δ / (a + 1) * a / 2 := by
        have hpos := Real.sqrt_pos.mpr hε
        rw [hε_eq] at hstep; nlinarith
      have halt : a / (a + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      nlinarith [show δ / (a + 1) * a = δ * (a / (a + 1)) by ring]
    have hle2 : Real.sqrt r0 ≤ Real.sqrt r1 := by
      by_contra hlt; push Not at hlt
      set δ := Real.sqrt r0 - Real.sqrt r1
      have hδ : 0 < δ := by linarith
      let ε : ℝ := (δ / (2 * a + 1)) ^ 2
      have hε : 0 < ε := by positivity
      obtain ⟨_, hminus⟩ := hbd ε hε
      have hsq : Real.sqrt (ε * r0) = Real.sqrt ε * Real.sqrt r0 := Real.sqrt_mul (le_of_lt hε) r0
      have hsq1 : Real.sqrt ((ε * a) ^ 2 + 4 * ε * r1) ≤ ε * a + 2 * Real.sqrt ε * Real.sqrt r1 := by
        have h1 : (ε * a) ^ 2 + 4 * ε * r1 ≤ (ε * a + 2 * Real.sqrt ε * Real.sqrt r1) ^ 2 := by
          have h2 : (2 * Real.sqrt ε * Real.sqrt r1) ^ 2 = 4 * ε * r1 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hε), Real.sq_sqrt hr1]; ring
          have hnn : 0 ≤ 4 * ε * a * Real.sqrt ε * Real.sqrt r1 := by positivity
          nlinarith [h2]
        calc Real.sqrt ((ε * a) ^ 2 + 4 * ε * r1)
            ≤ Real.sqrt ((ε * a + 2 * Real.sqrt ε * Real.sqrt r1) ^ 2) := Real.sqrt_le_sqrt h1
          _ = ε * a + 2 * Real.sqrt ε * Real.sqrt r1 := Real.sqrt_sq (by positivity)
      have hstep : Real.sqrt ε * δ ≤ ε * a := by rw [hsq] at hminus; dsimp only [δ]; linarith
      have hsqrtε : Real.sqrt ε = δ / (2 * a + 1) := Real.sqrt_sq (by positivity)
      have hε_eq : ε = Real.sqrt ε * (δ / (2 * a + 1)) := by rw [hsqrtε]; dsimp only [ε]; ring
      have hdiv : δ ≤ δ / (2 * a + 1) * a := by
        have hpos := Real.sqrt_pos.mpr hε
        rw [hε_eq] at hstep; nlinarith
      have halt : a / (2 * a + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      nlinarith [show δ / (2 * a + 1) * a = δ * (a / (2 * a + 1)) by ring]
    exact le_antisymm hle2 hle1
  refine ⟨hp_nn, hq_nn, ?_⟩
  rcases eq_or_lt_of_le hp_nn with hp0 | hp_pos
  · rcases eq_or_lt_of_le hq_nn with hq0 | hq_pos
    · obtain ⟨hplus, hminus⟩ := hquad 1 1 one_pos one_pos
      rw [← hp0, ← hq0] at hplus hminus ⊢
      have h4 : Real.sqrt (4 * r1) = 2 * Real.sqrt r1 := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      simp only [mul_zero, add_zero, sub_zero, zero_pow two_ne_zero, zero_add, one_mul,
        neg_zero, mul_one, h4] at hplus hminus
      have heq : Real.sqrt r0 = Real.sqrt r1 := by linarith
      rw [heq, sub_self, zero_pow two_ne_zero]; norm_num
    · have heq := hzero_case q hq_pos fun ε hε => by
        obtain ⟨hplus, hminus⟩ := hquad 1 ε one_pos hε
        rw [← hp0] at hplus hminus
        have h1 : (1 * 0 - ε * q) ^ 2 = (ε * q) ^ 2 := by ring
        simpa [h1] using And.intro hplus hminus
      rw [heq, sub_self, zero_pow two_ne_zero, ← hp0, zero_mul]
  · rcases eq_or_lt_of_le hq_nn with hq0 | hq_pos
    · have heq := hzero_case p hp_pos fun ε hε => by
        obtain ⟨hplus, hminus⟩ := hquad ε 1 hε one_pos
        rw [← hq0] at hplus hminus
        have h1 : (ε * p - 1 * 0) ^ 2 = (ε * p) ^ 2 := by ring
        simpa [h1] using And.intro hplus hminus
      rw [heq, sub_self, zero_pow two_ne_zero, ← hq0, mul_zero]
    · obtain ⟨hplus, hminus⟩ := hquad q p hq_pos hp_pos
      have hzero : q * p - p * q = 0 := by ring
      have hsq0 : Real.sqrt (q * p * r0) = Real.sqrt (p * q) * Real.sqrt r0 := by
        rw [mul_comm q p, Real.sqrt_mul (by positivity)]
      have hsq1 : Real.sqrt ((q * p - p * q) ^ 2 + 4 * q * p * r1) =
          2 * Real.sqrt (p * q) * Real.sqrt r1 := by
        rw [hzero, zero_pow two_ne_zero, zero_add,
          show 4 * q * p * r1 = 4 * (p * q) * r1 by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq0, hsq1] at hplus hminus
      have h1 : Real.sqrt (p * q) * (Real.sqrt r1 - Real.sqrt r0) ≤ p * q := by linarith
      have h2 : Real.sqrt (p * q) * (Real.sqrt r0 - Real.sqrt r1) ≤ p * q := by linarith
      have hspq : 0 < Real.sqrt (p * q) := Real.sqrt_pos.mpr (mul_pos hp_pos hq_pos)
      have hspq_sq : Real.sqrt (p * q) * Real.sqrt (p * q) = p * q :=
        Real.mul_self_sqrt (le_of_lt (mul_pos hp_pos hq_pos))
      have hb1 : Real.sqrt r1 - Real.sqrt r0 ≤ Real.sqrt (p * q) := by nlinarith [h1, hspq_sq]
      have hb2 : Real.sqrt r0 - Real.sqrt r1 ≤ Real.sqrt (p * q) := by nlinarith [h2, hspq_sq]
      have habs : |Real.sqrt r0 - Real.sqrt r1| ≤ Real.sqrt (p * q) :=
        abs_le.mpr ⟨by linarith, hb2⟩
      calc (Real.sqrt r0 - Real.sqrt r1) ^ 2
          = |Real.sqrt r0 - Real.sqrt r1| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.sqrt (p * q)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = p * q := Real.sq_sqrt (le_of_lt (mul_pos hp_pos hq_pos))

/-- **Rayleigh-Variance Contraction Inequality** (General Strongly Rayleigh, All Degrees, All `n`):
For ANY 3-variable real-stable polynomial `M(x, y, t) = a(t) + x u(t) + y v(t) + x y w(t)`
with `a(t) > 0` on `[0, 1]`:
`(√r(0) - √r(1))² ≤ (μ_x(0) - μ_x(1))(μ_y(0) - μ_y(1))`. -/
theorem stronglyRayleigh_rayleigh_contraction {a u v w : Polynomial ℝ}
    (hRS : IsRealStable3Multiaffine a u v w)
    (ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < a.eval t) :
    let mx0 := u.eval 0 / a.eval 0
    let mx1 := u.eval 1 / a.eval 1
    let my0 := v.eval 0 / a.eval 0
    let my1 := v.eval 1 / a.eval 1
    let r0 := mx0 * my0 - w.eval 0 / a.eval 0
    let r1 := mx1 * my1 - w.eval 1 / a.eval 1
    mx1 ≤ mx0 ∧ my1 ≤ my0 ∧ 0 ≤ r0 ∧ 0 ≤ r1 ∧
      (Real.sqrt r0 - Real.sqrt r1) ^ 2 ≤ (mx0 - mx1) * (my0 - my1) := by
  intro mx0 mx1 my0 my1 r0 r1
  have ha0 : 0 < a.eval 0 := ha 0 ⟨le_rfl, by norm_num⟩
  have ha1 : 0 < a.eval 1 := ha 1 ⟨by norm_num, le_rfl⟩
  have hshift := mobius_shift_realStable3 hRS (-mx0) (-my0)
  set u' : Polynomial ℝ := u + Polynomial.C (-mx0) * a
  set v' : Polynomial ℝ := v + Polynomial.C (-my0) * a
  set w' : Polynomial ℝ := w + Polynomial.C (-my0) * u + Polynomial.C (-mx0) * v +
    Polynomial.C ((-mx0) * (-my0)) * a
  have hu'0 : u'.eval 0 = 0 := by
    simp only [u', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    dsimp only [mx0]; field_simp [ne_of_gt ha0]; ring
  have hv'0 : v'.eval 0 = 0 := by
    simp only [v', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    dsimp only [my0]; field_simp [ne_of_gt ha0]; ring
  have hw'0 : w'.eval 0 / a.eval 0 = -r0 := by
    simp only [w', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    dsimp only [r0, mx0, my0]; field_simp [ne_of_gt ha0]; ring
  have hu'1 : u'.eval 1 / a.eval 1 = mx1 - mx0 := by
    simp only [u', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    dsimp only [mx1]; field_simp [ne_of_gt ha1]; ring
  have hv'1 : v'.eval 1 / a.eval 1 = my1 - my0 := by
    simp only [v', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    dsimp only [my1]; field_simp [ne_of_gt ha1]; ring
  have hw'1 : w'.eval 1 / a.eval 1 = (mx1 - mx0) * (my1 - my0) - r1 := by
    simp only [w', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    dsimp only [r1, mx1, my1]; field_simp [ne_of_gt ha1]; ring
  set p := mx0 - mx1
  set q := my0 - my1
  have hquad_full : ∀ α β : ℝ, 0 < α → 0 < β →
      0 ≤ r0 ∧
      (-(α * p + β * q) + Real.sqrt ((α * p - β * q) ^ 2 + 4 * α * β * r1)) / 2 ≤
        Real.sqrt (α * β * r0) ∧
      (-(α * p + β * q) - Real.sqrt ((α * p - β * q) ^ 2 + 4 * α * β * r1)) / 2 ≤
        -Real.sqrt (α * β * r0) := by
    intro α β hα hβ
    have hQ := diag_spec_realStable2Quad hshift hα hβ
    have hdisc0 := realStable2Quad_disc_nonneg hQ ha 0 ⟨le_rfl, by norm_num⟩
    have hanti := realStable2Quad_roots_antitone hQ ha
    have hb0 : (Polynomial.C α * u' + Polynomial.C β * v').eval 0 = 0 := by
      simp [hu'0, hv'0]
    have hd0 : (Polynomial.C (α * β) * w').eval 0 = -(α * β * r0 * a.eval 0) := by
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      have : w'.eval 0 = -r0 * a.eval 0 := by rw [← hw'0, div_mul_cancel₀ _ (ne_of_gt ha0)]
      rw [this]; ring
    have hb1 : (Polynomial.C α * u' + Polynomial.C β * v').eval 1 =
        -(α * p + β * q) * a.eval 1 := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      have hu1 : u'.eval 1 = -p * a.eval 1 := by
        have := hu'1; dsimp only [p]; field_simp [ne_of_gt ha1] at this ⊢; linarith
      have hv1 : v'.eval 1 = -q * a.eval 1 := by
        have := hv'1; dsimp only [q]; field_simp [ne_of_gt ha1] at this ⊢; linarith
      rw [hu1, hv1]; ring
    have hd1 : (Polynomial.C (α * β) * w').eval 1 =
        α * β * (p * q - r1) * a.eval 1 := by
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      have hw1 : w'.eval 1 = (p * q - r1) * a.eval 1 := by
        have := hw'1; dsimp only [p, q]; field_simp [ne_of_gt ha1] at this ⊢; linarith
      rw [hw1]; ring
    have hD0_eq : ((Polynomial.C α * u' + Polynomial.C β * v').eval 0) ^ 2 -
        4 * a.eval 0 * (Polynomial.C (α * β) * w').eval 0 =
        (2 * a.eval 0) ^ 2 * (α * β * r0) := by rw [hb0, hd0]; ring
    have hD1_eq : ((Polynomial.C α * u' + Polynomial.C β * v').eval 1) ^ 2 -
        4 * a.eval 1 * (Polynomial.C (α * β) * w').eval 1 =
        (a.eval 1) ^ 2 * ((α * p - β * q) ^ 2 + 4 * α * β * r1) := by rw [hb1, hd1]; ring
    rw [hD0_eq] at hdisc0
    have hr0_nn : 0 ≤ r0 := by
      have hpos : 0 < (2 * a.eval 0) ^ 2 * (α * β) := by positivity
      exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (2 * a.eval 0) ^ 2 * (α * β) * r0) hpos
    have hR0 : Real.sqrt ((2 * a.eval 0) ^ 2 * (α * β * r0)) / (2 * a.eval 0) =
        Real.sqrt (α * β * r0) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
      field_simp [ne_of_gt ha0]
    have hsqrt1 : Real.sqrt ((a.eval 1) ^ 2 * ((α * p - β * q) ^ 2 + 4 * α * β * r1)) =
        a.eval 1 * Real.sqrt ((α * p - β * q) ^ 2 + 4 * α * β * r1) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt ha1)]
    rcases hanti with ⟨hplus, hminus⟩
    dsimp only at hplus hminus
    rw [hD0_eq, hD1_eq, hb0, hb1, zero_add, hsqrt1] at hplus
    rw [hD0_eq, hD1_eq, hb0, hb1, zero_sub, hsqrt1] at hminus
    have hL1 : (-(α * p + β * q) * a.eval 1 +
        a.eval 1 * Real.sqrt ((α * p - β * q) ^ 2 + 4 * α * β * r1)) / (2 * a.eval 1) =
        (-(α * p + β * q) + Real.sqrt ((α * p - β * q) ^ 2 + 4 * α * β * r1)) / 2 := by
      field_simp [ne_of_gt ha1]
    have hL2 : (-(α * p + β * q) * a.eval 1 -
        a.eval 1 * Real.sqrt ((α * p - β * q) ^ 2 + 4 * α * β * r1)) / (2 * a.eval 1) =
        (-(α * p + β * q) - Real.sqrt ((α * p - β * q) ^ 2 + 4 * α * β * r1)) / 2 := by
      field_simp [ne_of_gt ha1]
    have hR0' : -Real.sqrt ((2 * a.eval 0) ^ 2 * (α * β * r0)) / (2 * a.eval 0) =
        -Real.sqrt (α * β * r0) := by rw [neg_div, hR0]
    rw [hL1, hR0] at hplus
    rw [hL2, hR0'] at hminus
    exact ⟨hr0_nn, hplus, hminus⟩
  have hr0_nn : 0 ≤ r0 := (hquad_full 1 1 one_pos one_pos).1
  have hr1_nn : 0 ≤ r1 := by
    have hshift1 := mobius_shift_realStable3 hRS (-mx1) (-my1)
    have hQ1 := diag_spec_realStable2Quad hshift1 one_pos one_pos
    have hdisc1 := realStable2Quad_disc_nonneg hQ1 ha 1 ⟨by norm_num, le_rfl⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hdisc1
    have hcalc : (1 * (u.eval 1 + -mx1 * a.eval 1) + 1 * (v.eval 1 + -my1 * a.eval 1)) ^ 2 -
        4 * a.eval 1 * (1 * 1 * (w.eval 1 + -my1 * u.eval 1 + -mx1 * v.eval 1 +
          -mx1 * -my1 * a.eval 1)) = 4 * (a.eval 1) ^ 2 * r1 := by
      dsimp only [r1, mx1, my1]; field_simp [ne_of_gt ha1]; ring
    rw [hcalc] at hdisc1
    exact nonneg_of_mul_nonneg_right hdisc1 (by positivity)
  obtain ⟨hp_nn, hq_nn, hcontract⟩ :=
    contraction_from_quad_bounds hr0_nn hr1_nn (fun α β hα hβ => (hquad_full α β hα hβ).2)
  exact ⟨by linarith, by linarith, hr0_nn, hr1_nn, hcontract⟩

/-! ### 6. MAIN THEOREM: General Strongly Rayleigh Non-Pólya–Schur Lower-Cutoff `RR₂` -/

/-- **MAIN THEOREM — General Strongly Rayleigh Non-Pólya–Schur Lower-Cutoff `RR₂`
(All Degrees, All `n`, Zero Determinantal or Distinct-Roots Assumptions)**:
For ANY 3-variable real-stable polynomial `M(x, y, t) = a(t) + x u(t) + y v(t) + x y w(t)`
with `a(t) > 0` on `[0, 1]` and `a(0) ≤ a(1)`, and for EVERY `α ≤ 1` (`c = 1 - α ≥ 0`):
`(u(1) - c u(0)) (v(1) - c v(0)) - (a(1) - c a(0)) (w(1) - c w(0)) ≥ 0`. -/
theorem stronglyRayleigh_lower_cutoff_rr2 {a u v w : Polynomial ℝ}
    (hRS : IsRealStable3Multiaffine a u v w)
    (ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < a.eval t)
    {α : ℝ} (hα : α ≤ 1) :
    let c := 1 - α
    0 ≤ (u.eval 1 - c * u.eval 0) * (v.eval 1 - c * v.eval 0) -
        (a.eval 1 - c * a.eval 0) * (w.eval 1 - c * w.eval 0) := by
  intro c
  have hc : 0 ≤ c := sub_nonneg.mpr hα
  have ha0 : 0 < a.eval 0 := ha 0 ⟨le_rfl, by norm_num⟩
  have ha1 : 0 < a.eval 1 := ha 1 ⟨by norm_num, le_rfl⟩
  obtain ⟨_, _, hr0, hr1, hcontract⟩ := stronglyRayleigh_rayleigh_contraction hRS ha
  set mx0 := u.eval 0 / a.eval 0
  set mx1 := u.eval 1 / a.eval 1
  set my0 := v.eval 0 / a.eval 0
  set my1 := v.eval 1 / a.eval 1
  set r0 := mx0 * my0 - w.eval 0 / a.eval 0
  set r1 := mx1 * my1 - w.eval 1 / a.eval 1
  set s := a.eval 1 / a.eval 0
  have hs_pos : 0 < s := div_pos ha1 ha0
  have hdecomp :
      ((u.eval 1 - c * u.eval 0) * (v.eval 1 - c * v.eval 0) -
        (a.eval 1 - c * a.eval 0) * (w.eval 1 - c * w.eval 0)) / (a.eval 1 * a.eval 0) =
      (s - c) * r1 - c * (1 - c / s) * r0 + c * ((mx0 - mx1) * (my0 - my1)) := by
    dsimp only [s, r0, r1, mx0, mx1, my0, my1]
    field_simp [ne_of_gt ha0, ne_of_gt ha1]
    ring
  have hsq_id :
      (s - c) * r1 - c * (1 - c / s) * r0 + c * (Real.sqrt r0 - Real.sqrt r1) ^ 2 =
      (s * Real.sqrt r1 - c * Real.sqrt r0) ^ 2 / s := by
    set R0 := Real.sqrt r0
    set R1 := Real.sqrt r1
    have h0 : r0 = R0 ^ 2 := (Real.sq_sqrt hr0).symm
    have h1 : r1 = R1 ^ 2 := (Real.sq_sqrt hr1).symm
    rw [h0, h1]
    field_simp [ne_of_gt hs_pos]
    ring
  have hdiv_nn : 0 ≤
      ((u.eval 1 - c * u.eval 0) * (v.eval 1 - c * v.eval 0) -
        (a.eval 1 - c * a.eval 0) * (w.eval 1 - c * w.eval 0)) / (a.eval 1 * a.eval 0) := by
    rw [hdecomp]
    calc (s - c) * r1 - c * (1 - c / s) * r0 + c * ((mx0 - mx1) * (my0 - my1))
        ≥ (s - c) * r1 - c * (1 - c / s) * r0 + c * (Real.sqrt r0 - Real.sqrt r1) ^ 2 := by
          gcongr
      _ = (s * Real.sqrt r1 - c * Real.sqrt r0) ^ 2 / s := hsq_id
      _ ≥ 0 := div_nonneg (sq_nonneg _) (le_of_lt hs_pos)
  have hprod_pos : 0 < a.eval 1 * a.eval 0 := mul_pos ha1 ha0
  have := mul_nonneg hdiv_nn (le_of_lt hprod_pos)
  rwa [div_mul_cancel₀ _ (ne_of_gt hprod_pos)] at this

/-! ### 7. Probability Corollary: All Strongly Rayleigh Distributions on `{0, 1}^n` -/

/-- **General Strongly Rayleigh Measure Pairwise Negative Correlation under `|T ∩ R| ≥ 1`**:
For EVERY `n : ℕ`, EVERY Strongly Rayleigh distribution `μ` on `{0, 1}^n` (zero determinantal,
matroidal, or distinct-roots assumptions), EVERY subset `R : Finset (Fin n)`, and EVERY
distinct `e, f ∉ R`: if `0 < ∑_{ω(e)=0, ω(f)=0, ω|_R=0} μ(ω)`, then conditioning on the
non-Pólya–Schur event `|T ∩ R| ≥ 1` preserves exact pairwise negative correlation:
`Z₀₀ · Z₁₁ ≤ Z₁₀ · Z₀₁`. -/
theorem stronglyRayleigh_measure_lower_cutoff_neg_corr {n : ℕ}
    {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    (R : Finset (Fin n)) (e f : Fin n) (he : e ∉ R) (hf : f ∉ R) (hef : e ≠ f)
    (hpos0 : 0 < ∑ ω : Fin n → Bool,
      if ω e = false ∧ ω f = false ∧ (∀ r ∈ R, ω r = false) then μ ω else 0) :
    let Z (be bf : Bool) : ℝ := ∑ ω : Fin n → Bool,
      if ω e = be ∧ ω f = bf ∧ (∃ r ∈ R, ω r = true) then μ ω else 0
    Z false false * Z true true ≤ Z true false * Z false true := by
  intro Z
  classical
  let cntR (ω : Fin n → Bool) : ℕ := (R.filter (fun r => ω r = true)).card
  let polyOf (be bf : Bool) : Polynomial ℝ :=
    ∑ ω : Fin n → Bool,
      if ω e = be ∧ ω f = bf then Polynomial.C (μ ω) * Polynomial.X ^ (cntR ω) else 0
  let a := polyOf false false
  let u := polyOf true false
  let v := polyOf false true
  let w := polyOf true true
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
  have ha0_eq : a.eval 0 = ∑ ω : Fin n → Bool,
      if ω e = false ∧ ω f = false ∧ (∀ r ∈ R, ω r = false) then μ ω else 0 := by
    rw [heval_polyOf false false 0]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h1 : ω e = false ∧ ω f = false
    · by_cases h2 : ∀ r ∈ R, ω r = false
      · have h0 : cntR ω = 0 := (hcnt0 ω).mpr h2
        rw [if_pos h1, if_pos ⟨h1.1, h1.2, h2⟩, h0, pow_zero, mul_one]
      · have hne : cntR ω ≠ 0 := mt (hcnt0 ω).mp h2
        simp only [h1.1, h1.2, h2, zero_pow hne, mul_zero, and_false, ↓reduceIte, and_self]
    · have hnot : ¬(ω e = false ∧ ω f = false ∧ ∀ r ∈ R, ω r = false) := fun h => h1 ⟨h.1, h.2.1⟩
      simp only [h1, hnot, ↓reduceIte]
  have ha_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, a.eval 0 ≤ a.eval t := by
    intro t ⟨ht0, _⟩
    rw [ha0_eq, heval_polyOf false false t]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h1 : ω e = false ∧ ω f = false
    · by_cases h2 : ∀ r ∈ R, ω r = false
      · have h0 : cntR ω = 0 := (hcnt0 ω).mpr h2
        rw [if_pos h1, if_pos ⟨h1.1, h1.2, h2⟩, h0, pow_zero, mul_one]
      · simp only [h1.1, h1.2, h2, and_false, ↓reduceIte, and_self]
        exact mul_nonneg (hSR.1 ω) (pow_nonneg ht0 _)
    · have hnot : ¬(ω e = false ∧ ω f = false ∧ ∀ r ∈ R, ω r = false) := fun h => h1 ⟨h.1, h.2.1⟩
      simp only [h1, hnot, ↓reduceIte, le_rfl]
  have ha_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < a.eval t := fun t ht =>
    lt_of_lt_of_le (ha0_eq ▸ hpos0) (ha_ge t ht)
  have hZ_eq : ∀ be bf, (polyOf be bf).eval 1 - (polyOf be bf).eval 0 = Z be bf := by
    intro be bf
    rw [heval_polyOf be bf 1, heval_polyOf be bf 0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h1 : ω e = be ∧ ω f = bf
    · by_cases h2 : ∃ r ∈ R, ω r = true
      · have hne : cntR ω ≠ 0 := by
          intro h0; obtain ⟨r, hr, hrt⟩ := h2
          have := (hcnt0 ω).mp h0 r hr; rw [hrt] at this; exact Bool.noConfusion this
        simp only [h1.1, h1.2, h2, zero_pow hne, one_pow, mul_one, mul_zero, sub_zero,
          and_self, ↓reduceIte]
      · have hall : ∀ r ∈ R, ω r = false := by
          intro r hr; cases hω : ω r with
          | false => rfl
          | true => exact absurd ⟨r, hr, hω⟩ h2
        have h0 : cntR ω = 0 := (hcnt0 ω).mpr hall
        simp only [h1.1, h1.2, h2, h0, pow_zero, one_pow, mul_one, sub_self,
          and_false, ↓reduceIte, and_self]
    · have hnot : ¬(ω e = be ∧ ω f = bf ∧ ∃ r ∈ R, ω r = true) := fun h => h1 ⟨h.1, h.2.1⟩
      simp only [h1, hnot, ↓reduceIte, sub_self]
  have hmain := stronglyRayleigh_lower_cutoff_rr2 hRS ha_pos (α := 0) (by norm_num)
  dsimp only at hmain
  rw [sub_zero, one_mul, one_mul, one_mul, one_mul,
      hZ_eq true false, hZ_eq false true, hZ_eq false false, hZ_eq true true] at hmain
  linarith

/-! ### 8. Shift Lemma (`g(z + ε)`) & Unconditional Lower-Cutoff Negative Correlation -/

/-- **Additive Shift of a Measure on `{0, 1}^n` (`srShift n ε μ`)**:
The measure whose generating polynomial is `g_μ(z₁ + ε, …, zₙ + ε)`:
`(srShift n ε μ) ω = ∑_{τ ≥ ω} μ τ * ε ^ |{i : τ i = true ∧ ω i = false}|`. -/
def srShift (n : ℕ) (ε : ℝ) (μ : (Fin n → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun ω => ∑ τ : Fin n → Bool,
    if ∀ i, ω i = true → τ i = true
    then μ τ * ε ^ (Finset.univ.filter (fun i : Fin n => τ i = true ∧ ω i = false)).card
    else 0

/-- Generating polynomial identity: `f_{srShift n ε μ}(z) = f_μ(z + ε)`. -/
lemma srShift_genPoly {n : ℕ} (ε : ℝ) (μ : (Fin n → Bool) → ℝ) (z : Fin n → ℂ) :
    (∑ ω : Fin n → Bool, (srShift n ε μ ω : ℂ) * ∏ i : Fin n, if ω i then z i else 1) =
    ∑ τ : Fin n → Bool, (μ τ : ℂ) * ∏ i : Fin n, if τ i then z i + (ε : ℂ) else 1 := by
  unfold srShift
  simp only [Complex.ofReal_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hprod : (∏ i : Fin n, if τ i then z i + (ε : ℂ) else 1) =
      ∑ ω : Fin n → Bool,
        if ∀ i, ω i = true → τ i = true
        then ((ε : ℂ) ^ (Finset.univ.filter (fun i : Fin n => τ i = true ∧ ω i = false)).card) *
          ∏ i : Fin n, if ω i then z i else 1
        else 0 := by
    let S : Finset (Fin n) := Finset.univ.filter (fun i => τ i = true)
    have hL : (∏ i : Fin n, if τ i then z i + (ε : ℂ) else 1) = ∏ i ∈ S, (z i + (ε : ℂ)) := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    rw [hL, Finset.prod_add, ← Finset.sum_filter]
    refine Finset.sum_bij (fun A _ => fun i => decide (i ∈ A)) ?_ ?_ ?_ ?_
    · intro A hA
      have hAS : A ⊆ S := Finset.mem_powerset.mp hA
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
      exact (Finset.mem_filter.mp (hAS (of_decide_eq_true hi))).2
    · intro A₁ _ A₂ _ heq
      ext i
      have hi := congrFun heq i
      simp only [decide_eq_decide] at hi
      exact hi
    · intro ω hω
      have hle := (Finset.mem_filter.mp hω).2
      let A : Finset (Fin n) := Finset.univ.filter (fun i => ω i = true)
      have hAS : A ⊆ S := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle i (Finset.mem_filter.mp hi).2⟩
      refine ⟨A, Finset.mem_powerset.mpr hAS, ?_⟩
      funext i; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; cases ω i <;> rfl
    · intro A hA
      have hAS : A ⊆ S := Finset.mem_powerset.mp hA
      have h1 : (∏ i ∈ A, z i) = ∏ i : Fin n, if decide (i ∈ A) then z i else 1 := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        congr 1; ext i; simp
      have h2 : (∏ i ∈ S \ A, (ε : ℂ)) =
          (ε : ℂ) ^ (Finset.univ.filter (fun i : Fin n => τ i = true ∧ decide (i ∈ A) = false)).card := by
        rw [Finset.prod_const]
        congr 2; ext i
        simp only [Finset.mem_sdiff, S, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not]
      rw [h1, h2, mul_comm]
  rw [hprod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hle : ∀ i, ω i = true → τ i = true
  · rw [if_pos hle, if_pos hle]; push_cast; ring
  · rw [if_neg hle, if_neg hle, Complex.ofReal_zero, zero_mul, mul_zero]

/-- **Shift Preservation Lemma (`isStronglyRayleigh_shift`)**:
For any Strongly Rayleigh measure `μ` on `{0, 1}^n` and any `ε > 0`, the shifted measure
`srShift n ε μ` (with generating polynomial `g_μ(z + ε)`) is again Strongly Rayleigh,
and assigns **strictly positive** weight to the empty configuration `fun _ => false`! -/
theorem isStronglyRayleigh_shift {n : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ) {ε : ℝ} (hε : 0 < ε) :
    IsStronglyRayleigh n (srShift n ε μ) ∧ 0 < srShift n ε μ (fun _ => false) := by
  refine ⟨⟨fun ω => Finset.sum_nonneg fun τ _ => by
      split_ifs
      · exact mul_nonneg (hSR.1 τ) (pow_nonneg (le_of_lt hε) _)
      · exact le_rfl,
    fun z hz => ?_⟩, ?_⟩
  · rw [srShift_genPoly]
    refine hSR.2 (fun i => z i + (ε : ℂ)) fun i => ?_
    rcases hz i with him | ⟨him0, hre⟩
    · left; simpa using him
    · right; refine ⟨by simpa using him0, by simp; linarith⟩
  · -- Strict positivity at `fun _ => false`: `μ` is not identically zero (evaluating `f_μ` at `1`)!
    have hne : ∃ τ₀ : Fin n → Bool, 0 < μ τ₀ := by
      by_contra hall; push Not at hall
      have h0 : ∀ τ, μ τ = 0 := fun τ => le_antisymm (hall τ) (hSR.1 τ)
      have hzero := hSR.2 (fun _ => (1 : ℂ)) (fun _ => Or.inr ⟨by simp, by norm_num⟩)
      exact hzero (Finset.sum_eq_zero fun τ _ => by simp [h0 τ])
    obtain ⟨τ₀, hτ₀⟩ := hne
    unfold srShift
    refine Finset.sum_pos' (fun τ _ => by
      simp only [Bool.false_eq_true, false_implies, implies_true, ↓reduceIte]
      exact mul_nonneg (hSR.1 τ) (pow_nonneg (le_of_lt hε) _))
      ⟨τ₀, Finset.mem_univ τ₀, by
        simp only [Bool.false_eq_true, false_implies, implies_true, ↓reduceIte]
        exact mul_pos hτ₀ (pow_pos hε _)⟩

/-- Pointwise limit: as `ε → 0`, `srShift n ε μ ω → μ ω`. -/
lemma tendsto_srShift {n : ℕ} (μ : (Fin n → Bool) → ℝ) (ω : Fin n → Bool) :
    Filter.Tendsto (fun ε : ℝ => srShift n ε μ ω) (nhds 0) (nhds (μ ω)) := by
  unfold srShift
  have hsum_eq : μ ω = ∑ τ : Fin n → Bool, if τ = ω then μ τ else 0 := by
    rw [Finset.sum_eq_single ω]
    · simp
    · intro τ _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_eq]
  have htend_sum : ∀ (S : Finset (Fin n → Bool)) (f : (Fin n → Bool) → ℝ → ℝ) (g : (Fin n → Bool) → ℝ),
      (∀ τ ∈ S, Filter.Tendsto (f τ) (nhds 0) (nhds (g τ))) →
      Filter.Tendsto (fun ε => ∑ τ ∈ S, f τ ε) (nhds 0) (nhds (∑ τ ∈ S, g τ)) := by
    intro S f g
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert a S ha ih =>
      intro h; simp only [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a S)).add (ih fun τ hτ => h τ (Finset.mem_insert_of_mem hτ))
  refine htend_sum _ _ _ fun τ _ => ?_
  by_cases hle : ∀ i, ω i = true → τ i = true
  · simp_rw [if_pos hle]
    by_cases heq : τ = ω
    · subst heq
      have hcard0 : (Finset.univ.filter (fun i : Fin n => τ i = true ∧ τ i = false)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ ⟨h1, h2⟩; rw [h1] at h2; exact Bool.noConfusion h2
      simp only [hcard0, pow_zero, mul_one, ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [heq, ↓reduceIte]
      have hcard_pos : 0 < (Finset.univ.filter (fun i : Fin n => τ i = true ∧ ω i = false)).card := by
        refine Finset.card_pos.mpr ?_
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
        apply heq; funext i
        cases hω : ω i with
        | true => exact hle i hω
        | false =>
          cases hτ : τ i with
          | false => rfl
          | true => exact absurd ⟨hτ, hω⟩ (hempty (Finset.mem_univ i))
      have hpow : Filter.Tendsto
          (fun ε : ℝ => ε ^ (Finset.univ.filter (fun i : Fin n => τ i = true ∧ ω i = false)).card)
          (nhds 0) (nhds 0) := by
        simpa [zero_pow (ne_of_gt hcard_pos)] using
          (continuous_pow (Finset.univ.filter (fun i : Fin n => τ i = true ∧ ω i = false)).card).tendsto (0 : ℝ)
      simpa [mul_zero] using hpow.const_mul (μ τ)
  · have hne : τ ≠ ω := fun h => hle (fun i hi => h ▸ hi)
    simp_rw [if_neg hle, if_neg hne]; exact tendsto_const_nhds

/-- **UNCONDITIONAL Lower-Cutoff Negative Correlation for ALL Strongly Rayleigh Measures**
(removes the `hpos0` positivity hypothesis from `stronglyRayleigh_measure_lower_cutoff_neg_corr`
via the shift lemma `srShift n ε μ` as `ε → 0⁺`!):
For ANY Strongly Rayleigh measure `μ` on `{0, 1}^n`, ANY block `R`, and ANY `e ≠ f` outside `R`,
conditioning on `|T ∩ R| ≥ 1` preserves exact pairwise negative correlation `Z 0 0 * Z 1 1 ≤ Z 1 0 * Z 0 1`! -/
theorem stronglyRayleigh_measure_lower_cutoff_neg_corr_uncond {n : ℕ}
    {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    (R : Finset (Fin n)) (e f : Fin n) (hef : e ≠ f) (heR : e ∉ R) (hfR : f ∉ R) :
    let Z (be bf : Bool) : ℝ :=
      ∑ ω : Fin n → Bool, if ω e = be ∧ ω f = bf ∧ (∃ r ∈ R, ω r = true) then μ ω else 0
    Z false false * Z true true ≤ Z true false * Z false true := by
  intro Z
  let Zε (ε : ℝ) (be bf : Bool) : ℝ :=
    ∑ ω : Fin n → Bool, if ω e = be ∧ ω f = bf ∧ (∃ r ∈ R, ω r = true) then srShift n ε μ ω else 0
  have hZε_tend : ∀ be bf, Filter.Tendsto (fun ε : ℝ => Zε ε be bf) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Z be bf)) := by
    intro be bf
    have htend_sum : ∀ (S : Finset (Fin n → Bool)) (F : (Fin n → Bool) → ℝ → ℝ) (G : (Fin n → Bool) → ℝ),
        (∀ ω ∈ S, Filter.Tendsto (F ω) (nhdsWithin 0 (Set.Ioi 0)) (nhds (G ω))) →
        Filter.Tendsto (fun ε => ∑ ω ∈ S, F ω ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ ω ∈ S, G ω)) := by
      intro S F G
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert a S ha ih =>
        intro h; simp only [Finset.sum_insert ha]
        exact (h a (Finset.mem_insert_self a S)).add (ih fun ω hω => h ω (Finset.mem_insert_of_mem hω))
    refine htend_sum _ _ _ fun ω _ => ?_
    split_ifs
    · exact (tendsto_srShift μ ω).mono_left nhdsWithin_le_nhds
    · exact tendsto_const_nhds
  have hle_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      Zε ε false false * Zε ε true true ≤ Zε ε true false * Zε ε false true := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨hSRε, hpos_empty⟩ := isStronglyRayleigh_shift hSR hε
    have hpos0 : 0 < ∑ ω : Fin n → Bool,
        if ω e = false ∧ ω f = false ∧ (∀ r ∈ R, ω r = false) then srShift n ε μ ω else 0 := by
      refine Finset.sum_pos' (fun ω _ => by split_ifs; exact hSRε.1 ω; exact le_rfl)
        ⟨fun _ => false, Finset.mem_univ _, by simpa using hpos_empty⟩
    exact stronglyRayleigh_measure_lower_cutoff_neg_corr hSRε R e f heR hfR hef hpos0
  exact le_of_tendsto_of_tendsto ((hZε_tend false false).mul (hZε_tend true true))
    ((hZε_tend true false).mul (hZε_tend false true)) hle_ev

end IntervalUrns.MobiusRayleighContraction
