import research.IntervalUrns.StronglyRayleighGlobalCNA
import research.IntervalUrns.HomogeneousAssociation
import research.IntervalUrns.QuotientFederMihail

/-!
# Strongly Rayleigh Conditioning, Truncation Stability, and Fiber Domination

This module proves the foundational polynomial-stability and stochastic-dominance engines for
homogeneous Strongly Rayleigh measures (`IsHomogeneousSR d μ`), completely elementary and
without Hurwitz's theorem or Rouché's theorem:

1. **Gauss–Lucas on the Upper Half-Plane (`deriv_uhp_no_zero`, `iterate_deriv_uhp_no_zero`)**:
   If a nonzero complex polynomial `f` has `natDegree ≥ 1` and no roots in `ℍ`, then `f'` has
   no roots in `ℍ`.
2. **Elementary Constant-Term Stability Theorem (`poly_family_eval_zero_ne_zero`)**:
   A purely algebraic, zero-Hurwitz proof (using only Gauss–Lucas, Vieta's formulas for
   `∑ 1/ρ` and `∑ 1/ρ²`, and `IsAlgClosed.exists_root`) that in any polynomial family
   `p_t(u)` with no roots in `ℍ` for small `t`, if `p_0 ≠ 0` and `p_t(0)` is not identically
   zero in `t`, then `p_0(0) ≠ 0`.
3. **Elementary Conditioning Closure (`isHomogeneousSR_condZero`, `isHomogeneousSR_condOne`)**:
   Pinning any coordinate `e` to `0` or `1` preserves `IsHomogeneousSR` (whenever the conditioned
   total mass is positive).
4. **Classical Feder–Mihail for Homogeneous SR (`homogeneousSR_full_na`, `homogeneousSR_cna1`)**:
   Instantiates `FederMihail.HomogeneousFamily` (from `HomogeneousAssociation.lean`) for
   `IsHomogeneousSR`, yielding full multivariate Negative Association and 1-vs-all stochastic
   domination (`HasCNA1`).
5. **Borcea–Brändén–Liggett Truncation Stability (`truncationPair_isHomogeneousSR`)**:
   A 6-line Gauss–Lucas + UHP-inversion (`y ↦ -1/u`) proof that for any block `B` and `k < d`,
   the 2-slice polynomial `(d - k) P_k(z_B) h + (k + 1) P_{k+1}(z_B)` is `IsHomogeneousSR (k + 1)`.
6. **Pure SR Truncation Monotonicity, Single-Slice Stability, and Contravariant Fiber Domination**:
   - `homogeneousSR_truncation_mono`: `(μ | |T ∩ B| = k) ⪯_st (μ | |T ∩ B| = k + 1)` on `B`.
   - `homogeneousSR_slice_isHomogeneousSR`: `(μ | |T ∩ B| = k)` is `IsHomogeneousSR k`.
   - `homogeneousSR_fiber_dom`: `(μ | |T ∩ R| = r + 1) ⪯_st (μ | |T ∩ R| = r)` on `Rᶜ`.
-/

open scoped BigOperators
open IntervalUrns.RealStablePolyaSchur IntervalUrns.QuotientFederMihail IntervalUrns.CoupConjectures

namespace IntervalUrns.StronglyRayleighTruncation

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (x : ℂ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-! ## Part 1: Gauss–Lucas on the Upper Half-Plane `ℍ` -/

private lemma multiset_eval_prod (s : Multiset ℂ) (w : ℂ) :
    (s.map fun r => Polynomial.X - Polynomial.C r).prod.eval w =
      (s.map fun r => w - r).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma multiset_eval_sum (s : Multiset (Polynomial ℂ)) (w : ℂ) :
    s.sum.eval w = (s.map fun p => p.eval w).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma multiset_sum_mul (s : Multiset ℂ) (c : ℂ) :
    s.sum * c = (s.map fun x => x * c).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [add_mul, ih]

private lemma multiset_im_sum (s : Multiset ℂ) :
    s.sum.im = (s.map Complex.im).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma multiset_sum_nonpos (s : Multiset ℝ) (hs : ∀ x ∈ s, x ≤ 0) : s.sum ≤ 0 := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    have ha : a ≤ 0 := hs a (Multiset.mem_cons_self a s)
    have hr : s.sum ≤ 0 := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    linarith

private lemma neg_sum_zero_sub_inv (s : Multiset ℂ) :
    -(s.map fun r => (0 - r)⁻¹).sum = (s.map fun r => r⁻¹).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, neg_add, ih, Multiset.map_cons, Multiset.sum_cons]
    simp

/-- Logarithmic derivative identity for any nonzero complex polynomial `f` at any non-root `w`:
`f'(w) / f(w) = ∑ r ∈ f.roots, (w - r)⁻¹`. -/
lemma logDeriv_eq_sum_roots (f : Polynomial ℂ) (hne : f ≠ 0) (w : ℂ) (hfw : f.eval w ≠ 0) :
    (Polynomial.derivative f).eval w / f.eval w = (f.roots.map fun r => (w - r)⁻¹).sum := by
  have hsplits : f.Splits := IsAlgClosed.splits f
  have hcard : f.roots.card = f.natDegree := hsplits.natDegree_eq_card_roots.symm
  have hfac : Polynomial.C f.leadingCoeff *
      (f.roots.map fun r => Polynomial.X - Polynomial.C r).prod = f :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hfw_eq : f.eval w = f.leadingCoeff * (f.roots.map fun r => w - r).prod := by
    conv_lhs => rw [← hfac]
    simp [Polynomial.eval_mul, Polynomial.eval_C, multiset_eval_prod]
  have hprod_ne : (f.roots.map fun r => w - r).prod ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hfw_eq; exact hfw hfw_eq
  have hderiv_eq : (Polynomial.derivative f).eval w =
      f.leadingCoeff *
        (f.roots.map fun r => ((f.roots.erase r).map fun s => w - s).prod).sum := by
    conv_lhs => rw [← hfac]
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_prod, Polynomial.eval_mul, Polynomial.eval_C, multiset_eval_sum]
    congr 2
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun r _ => ?_
    simp only [Function.comp_apply, Polynomial.derivative_X_sub_C, mul_one, multiset_eval_prod]
  have hmul : (f.roots.map fun r => (w - r)⁻¹).sum * (f.roots.map fun r => w - r).prod =
      (f.roots.map fun r => ((f.roots.erase r).map fun s => w - s).prod).sum := by
    rw [multiset_sum_mul, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun r hr => ?_)
    have hwr : w - r ≠ 0 := by
      intro h0
      have hwr_eq : w = r := sub_eq_zero.mp h0
      have hr0 : f.eval r = 0 := (Polynomial.mem_roots hne).mp hr
      exact hfw (hwr_eq ▸ hr0)
    have herase : (f.roots.map fun s => w - s).prod =
        (w - r) * ((f.roots.erase r).map fun s => w - s).prod := by
      conv_lhs => rw [← Multiset.cons_erase hr]
      simp
    simp only [Function.comp_apply, herase]
    field_simp [hwr]
  rw [hderiv_eq, hfw_eq, ← hmul]
  field_simp [hlc, hprod_ne]

/-- **Gauss–Lucas Theorem on `ℍ`**: If `f : Polynomial ℂ` is nonzero, has `1 ≤ f.natDegree`,
and has no roots in `ℍ`, then `f'` has no roots in `ℍ`. -/
theorem deriv_uhp_no_zero (f : Polynomial ℂ) (hne : f ≠ 0) (hdeg : 1 ≤ f.natDegree)
    (hno : ∀ w : ℂ, 0 < w.im → f.eval w ≠ 0) :
    ∀ w : ℂ, 0 < w.im → (Polynomial.derivative f).eval w ≠ 0 := by
  intro w hw hdw
  have hfw : f.eval w ≠ 0 := hno w hw
  have hlog := logDeriv_eq_sum_roots f hne w hfw
  rw [hdw, zero_div] at hlog
  have hsplits : f.Splits := IsAlgClosed.splits f
  have hcard : f.roots.card = f.natDegree := hsplits.natDegree_eq_card_roots.symm
  have hne_roots : f.roots ≠ 0 := by
    intro h0; rw [h0, Multiset.card_zero] at hcard; omega
  obtain ⟨r₀, hr₀⟩ := Multiset.exists_mem_of_ne_zero hne_roots
  have hterm_neg : ∀ r ∈ f.roots, ((w - r)⁻¹).im < 0 := by
    intro r hr
    have hr_im : r.im ≤ 0 := by
      by_contra hpos
      push Not at hpos
      exact hno r hpos ((Polynomial.mem_roots hne).mp hr)
    have hdiff_im : 0 < (w - r).im := by simp only [Complex.sub_im]; linarith
    have hdiff_ne : w - r ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at hdiff_im; linarith
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hdiff_im) (Complex.normSq_pos.mpr hdiff_ne)
  have hsum_neg : ((f.roots.map fun r => (w - r)⁻¹).sum).im < 0 := by
    rw [multiset_im_sum, Multiset.map_map]
    have hcons : f.roots = r₀ ::ₘ f.roots.erase r₀ := (Multiset.cons_erase hr₀).symm
    rw [hcons, Multiset.map_cons, Multiset.sum_cons]
    have h0 : ((w - r₀)⁻¹).im < 0 := hterm_neg r₀ hr₀
    have hrest : ((f.roots.erase r₀).map (Complex.im ∘ fun r => (w - r)⁻¹)).sum ≤ 0 := by
      apply multiset_sum_nonpos
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      exact le_of_lt (hterm_neg r (Multiset.mem_of_mem_erase hr))
    simp only [Function.comp_apply] at hrest ⊢
    linarith
  rw [← hlog, Complex.zero_im] at hsum_neg
  linarith

/-- Iterated Gauss–Lucas on `ℍ`: for `m ≤ f.natDegree`, `f^{(m)}` is nonzero and has no roots
in `ℍ`. -/
theorem iterate_deriv_uhp_no_zero :
    ∀ (m : ℕ) (f : Polynomial ℂ), f ≠ 0 → m ≤ f.natDegree →
      (∀ w : ℂ, 0 < w.im → f.eval w ≠ 0) →
      (Polynomial.derivative^[m] f ≠ 0) ∧
      (∀ w : ℂ, 0 < w.im → (Polynomial.derivative^[m] f).eval w ≠ 0)
  | 0, f, hne, _, hno => ⟨hne, hno⟩
  | m + 1, f, hne, hm, hno => by
    have hdeg1 : 1 ≤ f.natDegree := by omega
    have hdf_no : ∀ w : ℂ, 0 < w.im → (Polynomial.derivative f).eval w ≠ 0 :=
      deriv_uhp_no_zero f hne hdeg1 hno
    have hdf_ne : Polynomial.derivative f ≠ 0 := by
      intro h0
      have := hdf_no Complex.I (by simp)
      rw [h0, Polynomial.eval_zero] at this
      exact this rfl
    have hdf_deg : m ≤ (Polynomial.derivative f).natDegree := by
      have hge : f.natDegree - 1 ≤ (Polynomial.derivative f).natDegree := by
        apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_derivative, show f.natDegree - 1 + 1 = f.natDegree by omega]
        have hlc : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
        have hnat : ((f.natDegree - 1 : ℕ) : ℂ) + 1 ≠ 0 := by
          have : ((f.natDegree - 1 : ℕ) : ℂ) + 1 = (f.natDegree : ℂ) := by
            norm_cast; omega
          rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
        exact mul_ne_zero hlc hnat
      omega
    rw [Function.iterate_succ_apply]
    exact iterate_deriv_uhp_no_zero m (Polynomial.derivative f) hdf_ne hdf_deg hdf_no

/-! ## Part 2: Elementary Constant-Term Stability Theorem (Zero-Hurwitz!) -/

/-- For any nonzero `a : ℂ` and `k ≥ 1`, there exists a unit-norm `u : ℂ` with `(a * u ^ k).im < 0`. -/
lemma exists_unit_mul_pow_im_neg (a : ℂ) (ha : a ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (a * u ^ k).im < 0 := by
  let p : Polynomial ℂ := Polynomial.X ^ k - Polynomial.C (-Complex.I / a)
  have hp_deg : p.degree ≠ 0 := by
    have hX : (Polynomial.X ^ k : Polynomial ℂ).degree = (k : WithBot ℕ) :=
      Polynomial.degree_X_pow k
    have hC : (Polynomial.C (-Complex.I / a)).degree ≤ 0 := Polynomial.degree_C_le
    have hlt : (Polynomial.C (-Complex.I / a)).degree < (Polynomial.X ^ k : Polynomial ℂ).degree := by
      rw [hX]
      exact lt_of_le_of_lt hC (WithBot.coe_lt_coe.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk))
    rw [show p = Polynomial.X ^ k - Polynomial.C (-Complex.I / a) from rfl,
      Polynomial.degree_sub_eq_left_of_degree_lt hlt, hX]
    intro h0
    have hk0 : k = 0 := WithBot.coe_eq_coe.mp h0
    omega
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_root p hp_deg
  have hvk : v ^ k = -Complex.I / a := by
    have h0 : p.eval v = 0 := hv
    simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at h0
    exact sub_eq_zero.mp h0
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hvk
    have hne : -Complex.I / a ≠ 0 := div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ha
    exact hne hvk.symm
  have hnv_pos : (0 : ℝ) < ‖v‖ := norm_pos_iff.mpr hv_ne
  refine ⟨v / (‖v‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hnv_pos),
      div_self (ne_of_gt hnv_pos)]
  · have hpow : a * (v / (‖v‖ : ℂ)) ^ k = -Complex.I / ((‖v‖ : ℂ) ^ k) := by
      rw [div_pow, mul_div_assoc', hvk]
      field_simp [ha]
    rw [hpow, show ((‖v‖ : ℂ) ^ k) = ((‖v‖ ^ k : ℝ) : ℂ) by push_cast; rfl]
    have hpos : (0 : ℝ) < ‖v‖ ^ k := pow_pos hnv_pos k
    simp only [div_eq_mul_inv, Complex.mul_im, Complex.neg_re, Complex.I_re, neg_zero,
      Complex.neg_im, Complex.I_im, ← Complex.ofReal_inv, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add]
    exact mul_neg_of_neg_of_pos (by norm_num) (inv_pos.mpr hpos)

/-- If `f, g : Polynomial ℂ` have `f ≠ 0`, `f.eval 0 = 0`, `g.eval 0 ≠ 0`, then for every `δ > 0`,
there exists `t : ℂ` with `‖t‖ < δ`, `f.eval t ≠ 0`, `g.eval t ≠ 0`, and `(g.eval t / f.eval t).im < 0`. -/
lemma exists_small_ratio_im_neg (f g : Polynomial ℂ) (hf : f ≠ 0) (hf0 : f.eval 0 = 0)
    (hg0 : g.eval 0 ≠ 0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ t : ℂ, ‖t‖ < δ ∧ f.eval t ≠ 0 ∧ g.eval t ≠ 0 ∧ (g.eval t / f.eval t).im < 0 := by
  -- Factor `f = X ^ k * h` with `k = rootMultiplicity 0 f ≥ 1` and `h.eval 0 ≠ 0`.
  let k : ℕ := f.rootMultiplicity 0
  have hk : 1 ≤ k := by
    have hpos : 0 < f.rootMultiplicity 0 := (Polynomial.rootMultiplicity_pos hf).mpr hf0
    exact hpos
  have hdvd : (Polynomial.X - Polynomial.C (0 : ℂ)) ^ k ∣ f :=
    Polynomial.pow_rootMultiplicity_dvd f 0
  simp only [map_zero, sub_zero] at hdvd
  obtain ⟨h, hfh⟩ := hdvd
  have hh0 : h.eval 0 ≠ 0 := by
    intro h0
    have hdvd1 : Polynomial.X - Polynomial.C (0 : ℂ) ∣ h := Polynomial.dvd_iff_isRoot.mpr h0
    rw [map_zero, sub_zero] at hdvd1
    obtain ⟨q, rfl⟩ := hdvd1
    have hdvd2 : (Polynomial.X - Polynomial.C (0 : ℂ)) ^ (k + 1) ∣ f := by
      rw [map_zero, sub_zero]
      exact ⟨q, by rw [hfh, pow_succ]; ring⟩
    have hle : k + 1 ≤ f.rootMultiplicity 0 := (Polynomial.le_rootMultiplicity_iff hf).mpr hdvd2
    omega
  -- Choose `u` with `‖u‖ = 1` and `((g.eval 0 / h.eval 0) * (u⁻¹) ^ k).im < 0`
  -- Equivalently choose `v` with `‖v‖ = 1` and `((g.eval 0 / h.eval 0) * v ^ k).im < 0`, then `u = v⁻¹`.
  let a : ℂ := g.eval 0 / h.eval 0
  have ha : a ≠ 0 := div_ne_zero hg0 hh0
  obtain ⟨v, hv_norm, hv_im⟩ := exists_unit_mul_pow_im_neg a ha k hk
  have hv_ne : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv_norm; norm_num at hv_norm
  let u : ℂ := v⁻¹
  have hu_norm : ‖u‖ = 1 := by simp [u, hv_norm]
  -- Look at the continuous function `φ(r : ℝ) = (g.eval (r * u) / h.eval (r * u)) * v ^ k`.
  -- At `r = 0`, `φ(0) = a * v ^ k` has `im < 0`, `h.eval 0 ≠ 0`, `g.eval 0 ≠ 0`.
  -- Use `ContinuousAt` at `r = 0` for `h.eval (r * u)`, `g.eval (r * u)`, and `im((g/h) * v^k)`.
  have hcont_h : ContinuousAt (fun r : ℝ => h.eval ((r : ℂ) * u)) 0 :=
    (h.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  have hcont_g : ContinuousAt (fun r : ℝ => g.eval ((r : ℂ) * u)) 0 :=
    (g.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  have h0_h : h.eval (((0 : ℝ) : ℂ) * u) ≠ 0 := by simpa using hh0
  have h0_g : g.eval (((0 : ℝ) : ℂ) * u) ≠ 0 := by simpa using hg0
  have hcont_im : ContinuousAt
      (fun r : ℝ => ((g.eval ((r : ℂ) * u) / h.eval ((r : ℂ) * u)) * v ^ k).im) 0 :=
    Complex.continuous_im.continuousAt.comp
      ((hcont_g.div hcont_h h0_h).mul continuousAt_const)
  have h0_im : ((g.eval (((0 : ℝ) : ℂ) * u) / h.eval (((0 : ℝ) : ℂ) * u)) * v ^ k).im < 0 := by
    simpa [a] using hv_im
  -- By continuity at `0`, there exist `δ₁, δ₂, δ₃ > 0` keeping `h ≠ 0`, `g ≠ 0`, and `im < 0`.
  obtain ⟨δ₁, hδ₁, hne_h⟩ := Metric.continuousAt_iff.mp hcont_h (‖h.eval 0‖) (norm_pos_iff.mpr hh0)
  obtain ⟨δ₂, hδ₂, hne_g⟩ := Metric.continuousAt_iff.mp hcont_g (‖g.eval 0‖) (norm_pos_iff.mpr hg0)
  obtain ⟨δ₃, hδ₃, him_neg⟩ := Metric.continuousAt_iff.mp hcont_im
    (-((g.eval 0 / h.eval 0) * v ^ k).im) (neg_pos.mpr hv_im)
  let r : ℝ := min δ (min δ₁ (min δ₂ δ₃)) / 2
  have hr_pos : 0 < r := by
    dsimp only [r]
    have : 0 < min δ (min δ₁ (min δ₂ δ₃)) := lt_min hδ (lt_min hδ₁ (lt_min hδ₂ hδ₃))
    linarith
  have hr_lt_δ : r < δ := by
    dsimp only [r]
    have : min δ (min δ₁ (min δ₂ δ₃)) ≤ δ := min_le_left _ _
    linarith
  have hr_lt_δ₁ : dist r 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    dsimp only [r]
    have : min δ (min δ₁ (min δ₂ δ₃)) ≤ δ₁ := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hr_lt_δ₂ : dist r 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    dsimp only [r]
    have : min δ (min δ₁ (min δ₂ δ₃)) ≤ δ₂ :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    linarith
  have hr_lt_δ₃ : dist r 0 < δ₃ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    dsimp only [r]
    have : min δ (min δ₁ (min δ₂ δ₃)) ≤ δ₃ :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    linarith
  let t : ℂ := (r : ℂ) * u
  have ht_norm : ‖t‖ < δ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos), hu_norm, mul_one]
    exact hr_lt_δ
  have hht_ne : h.eval t ≠ 0 := by
    intro h0
    have hdist := hne_h hr_lt_δ₁
    have h0' : h.eval ((r : ℂ) * u) = 0 := h0
    simp only [Complex.ofReal_zero, zero_mul, dist_eq_norm, h0', zero_sub, norm_neg] at hdist
    exact lt_irrefl _ hdist
  have hgt_ne : g.eval t ≠ 0 := by
    intro h0
    have hdist := hne_g hr_lt_δ₂
    have h0' : g.eval ((r : ℂ) * u) = 0 := h0
    simp only [Complex.ofReal_zero, zero_mul, dist_eq_norm, h0', zero_sub, norm_neg] at hdist
    exact lt_irrefl _ hdist
  have hft_ne : f.eval t ≠ 0 := by
    rw [hfh, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
    have hu_ne : u ≠ 0 := inv_ne_zero hv_ne
    exact mul_ne_zero (pow_ne_zero k (mul_ne_zero hr_c hu_ne)) hht_ne
  have him_t : ((g.eval t / h.eval t) * v ^ k).im < 0 := by
    have hdist := him_neg hr_lt_δ₃
    simp only [Complex.ofReal_zero, zero_mul, Real.dist_eq] at hdist
    have habs := abs_lt.mp hdist
    linarith
  refine ⟨t, ht_norm, hft_ne, hgt_ne, ?_⟩
  have hratio : g.eval t / f.eval t =
      (((r ^ k)⁻¹ : ℝ) : ℂ) * ((g.eval t / h.eval t) * v ^ k) := by
    rw [hfh, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
    have htu : t ^ k = (r : ℂ) ^ k * (v ^ k)⁻¹ := by
      simp only [t, u, mul_pow, inv_pow]
    rw [htu, Complex.ofReal_inv, Complex.ofReal_pow]
    field_simp [hr_c, hv_ne, hht_ne]
  rw [hratio, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (pow_pos hr_pos k)) him_t

/-- Second Vieta identity for reciprocal roots: if `f : Polynomial ℂ` has `f ≠ 0`, `f.eval 0 ≠ 0`,
and `f.coeff 1 = 0`, then `(f.roots.map fun r => (r ^ 2)⁻¹).sum = -2 * f.coeff 2 / f.eval 0`. -/
lemma sum_inv_sq_roots_of_coeff_one_zero (f : Polynomial ℂ) (hne : f ≠ 0) (hf0 : f.eval 0 ≠ 0)
    (hc1 : f.coeff 1 = 0) :
    (f.roots.map fun r => (r ^ 2)⁻¹).sum = -2 * f.coeff 2 / f.eval 0 := by
  have hsplits : f.Splits := IsAlgClosed.splits f
  have hcard : f.roots.card = f.natDegree := hsplits.natDegree_eq_card_roots.symm
  have hfac : Polynomial.C f.leadingCoeff *
      (f.roots.map fun r => Polynomial.X - Polynomial.C r).prod = f :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  -- Differentiate `f' / f = ∑ 1 / (X - r)` algebraically:
  -- For any `p = ∏ (X - r)`, `p''(0) / p(0) = (p'(0)/p(0))^2 - ∑ (1/r)^2`.
  -- We prove directly by induction on a multiset `s` of nonzero complex numbers that:
  -- `p_s''(0) * p_s(0) - (p_s'(0))^2 = - (p_s(0))^2 * ∑_{r ∈ s} (r^2)⁻¹`.
  have key : ∀ s : Multiset ℂ, (∀ r ∈ s, r ≠ 0) →
      let p : Polynomial ℂ := (s.map fun r => Polynomial.X - Polynomial.C r).prod
      (Polynomial.derivative^[2] p).eval 0 * p.eval 0 - ((Polynomial.derivative p).eval 0) ^ 2 =
        -(p.eval 0) ^ 2 * (s.map fun r => (r ^ 2)⁻¹).sum := by
    intro s
    induction s using Multiset.induction with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
      have hs' : ∀ r ∈ s, r ≠ 0 := fun r hr => hs r (Multiset.mem_cons_of_mem hr)
      have hih := ih hs'
      set q : Polynomial ℂ := (s.map fun r => Polynomial.X - Polynomial.C r).prod
      have hd1 : Polynomial.derivative ((Polynomial.X - Polynomial.C a) * q) =
          q + (Polynomial.X - Polynomial.C a) * Polynomial.derivative q := by
        simp [Polynomial.derivative_mul]
      have hd2 : Polynomial.derivative^[2] ((Polynomial.X - Polynomial.C a) * q) =
          2 * Polynomial.derivative q +
            (Polynomial.X - Polynomial.C a) * (Polynomial.derivative^[2] q) := by
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
        rw [hd1, Polynomial.derivative_add, Polynomial.derivative_mul]
        simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
          sub_zero, one_mul]
        ring
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      rw [hd2, hd1]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_ofNat, zero_sub]
      have halg : (2 * (Polynomial.derivative q).eval 0 + -a * (Polynomial.derivative^[2] q).eval 0) *
            (-a * q.eval 0) -
          (q.eval 0 + -a * (Polynomial.derivative q).eval 0) ^ 2 =
        a ^ 2 * ((Polynomial.derivative^[2] q).eval 0 * q.eval 0 -
          ((Polynomial.derivative q).eval 0) ^ 2) - (q.eval 0) ^ 2 := by ring
      rw [halg, hih]
      have ha2_inv : a ^ 2 * (a ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 ha)
      linear_combination (q.eval 0) ^ 2 * ha2_inv
  have hroots_ne : ∀ r ∈ f.roots, r ≠ 0 := by
    intro r hr h0
    rw [h0] at hr
    exact hf0 ((Polynomial.mem_roots hne).mp hr)
  have hkey := key f.roots hroots_ne
  set p : Polynomial ℂ := (f.roots.map fun r => Polynomial.X - Polynomial.C r).prod
  have hf_eq : f = Polynomial.C f.leadingCoeff * p := hfac.symm
  have hp0 : p.eval 0 ≠ 0 := by
    intro h0; rw [hf_eq, Polynomial.eval_mul, h0, mul_zero] at hf0; exact hf0 rfl
  have hf0_eq : f.eval 0 = f.leadingCoeff * p.eval 0 := by
    conv_lhs => rw [hf_eq]
    rw [Polynomial.eval_mul, Polynomial.eval_C]
  have hf1_eq : (Polynomial.derivative f).eval 0 = f.leadingCoeff * (Polynomial.derivative p).eval 0 := by
    conv_lhs => rw [hf_eq]
    rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  have hf2_eq : (Polynomial.derivative^[2] f).eval 0 =
      f.leadingCoeff * (Polynomial.derivative^[2] p).eval 0 := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    conv_lhs => rw [hf_eq]
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_C_mul,
      Polynomial.eval_mul, Polynomial.eval_C]
  have hdp0 : (Polynomial.derivative p).eval 0 = 0 := by
    have h1 : (Polynomial.derivative f).eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
      simpa using hc1
    rw [h1] at hf1_eq
    exact (mul_eq_zero.mp hf1_eq.symm).resolve_left hlc
  have hdd_f : (Polynomial.derivative^[2] f).eval 0 = 2 * f.coeff 2 := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
      Polynomial.coeff_derivative]
    norm_num; ring
  dsimp only at hkey
  change (Polynomial.derivative^[2] p).eval 0 * p.eval 0 - ((Polynomial.derivative p).eval 0) ^ 2 =
      -(p.eval 0) ^ 2 * (f.roots.map fun r => (r ^ 2)⁻¹).sum at hkey
  rw [hdp0, sq, mul_zero, sub_zero] at hkey
  have hfinal : 2 * f.coeff 2 * f.eval 0 =
      -(f.eval 0) ^ 2 * (f.roots.map fun r => (r ^ 2)⁻¹).sum := by
    rw [← hdd_f, hf2_eq, hf0_eq]
    linear_combination f.leadingCoeff ^ 2 * hkey
  rw [eq_div_iff hf0]
  apply mul_right_cancel₀ hf0
  linear_combination hfinal

/-- **Elementary Constant-Term Stability Theorem (Zero-Hurwitz!)**:
Let `p : ℂ → Polynomial ℂ` be a family of polynomials `p t = ∑ i ∈ range (M + 1), C (a i |>.eval t) * X^i`
such that for all `t` with `‖t‖ < δ`, `p t` has no roots in `ℍ`. If `p 0 ≠ 0` and `a 0 ≠ 0`
(as a polynomial in `t`), then `(a 0).eval 0 ≠ 0`. -/
theorem poly_family_eval_zero_ne_zero {M : ℕ} (a : ℕ → Polynomial ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hno : ∀ t : ℂ, ‖t‖ < δ → ∀ u : ℂ, 0 < u.im →
      (∑ i ∈ Finset.range (M + 1), Polynomial.C ((a i).eval t) * Polynomial.X ^ i).eval u ≠ 0)
    (hp0_ne : (∑ i ∈ Finset.range (M + 1), Polynomial.C ((a i).eval 0) * Polynomial.X ^ i) ≠ 0)
    (ha0_ne : a 0 ≠ 0) :
    (a 0).eval 0 ≠ 0 := by
  let P : ℂ → Polynomial ℂ := fun t =>
    ∑ i ∈ Finset.range (M + 1), Polynomial.C ((a i).eval t) * Polynomial.X ^ i
  have hcoeff_P : ∀ t i, (P t).coeff i = if i < M + 1 then (a i).eval t else 0 := by
    intro t i
    change (Polynomial.lcoeff ℂ i) (∑ k ∈ Finset.range (M + 1),
      Polynomial.C ((a k).eval t) * Polynomial.X ^ k) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range]
  by_contra ha0_zero
  -- Let `m₀` be the least index `≤ M` with `(a m₀).eval 0 ≠ 0`.
  have hex_m : ∃ m, m < M + 1 ∧ (a m).eval 0 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hp0_ne
    ext i
    rw [hcoeff_P, Polynomial.coeff_zero]
    split_ifs with hi
    · exact hall i hi
    · rfl
  let m₀ : ℕ := Nat.find hex_m
  have hm₀_lt : m₀ < M + 1 := (Nat.find_spec hex_m).1
  have hm₀_ne : (a m₀).eval 0 ≠ 0 := (Nat.find_spec hex_m).2
  have hm₀_min : ∀ i < m₀, (a i).eval 0 = 0 := by
    intro i hi
    by_contra hne
    have hi_lt : i < M + 1 := lt_trans hi hm₀_lt
    exact Nat.find_min hex_m hi ⟨hi_lt, hne⟩
  have hm₀_pos : 1 ≤ m₀ := by
    rcases Nat.eq_zero_or_pos m₀ with h0 | hpos
    · exfalso; exact hm₀_ne (h0 ▸ ha0_zero)
    · exact hpos
  -- Let `j` be the largest index `< m₀` with `a j ≠ 0` as a polynomial.
  let S_nz : Finset ℕ := (Finset.range m₀).filter (fun i => a i ≠ 0)
  have hS_ne : S_nz.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm₀_pos, ha0_ne⟩⟩
  let j : ℕ := S_nz.max' hS_ne
  have hj_mem : j ∈ S_nz := Finset.max'_mem S_nz hS_ne
  have hj_lt : j < m₀ := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
  have haj_ne : a j ≠ 0 := (Finset.mem_filter.mp hj_mem).2
  have haj_zero : (a j).eval 0 = 0 := hm₀_min j hj_lt
  have hbetween : ∀ i, j < i → i < m₀ → a i = 0 := by
    intro i hji him
    by_contra hne
    have hi_mem : i ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr him, hne⟩
    have hle := Finset.le_max' S_nz i hi_mem
    omega
  -- For any `t` with `‖t‖ < δ` and `(a m₀).eval t ≠ 0`:
  -- `R t := derivative^[j] (P t)` has `R t ≠ 0` and no roots in `ℍ` (by iterated Gauss–Lucas).
  have hR_no : ∀ t : ℂ, ‖t‖ < δ → (a m₀).eval t ≠ 0 →
      (Polynomial.derivative^[j] (P t) ≠ 0) ∧
      (∀ u : ℂ, 0 < u.im → (Polynomial.derivative^[j] (P t)).eval u ≠ 0) := by
    intro t ht ham
    have hPt_ne : P t ≠ 0 := by
      intro h0
      have := congrArg (fun q : Polynomial ℂ => q.coeff m₀) h0
      rw [hcoeff_P, if_pos hm₀_lt, Polynomial.coeff_zero] at this
      exact ham this
    have hPt_deg : m₀ ≤ (P t).natDegree := by
      apply Polynomial.le_natDegree_of_ne_zero
      rw [hcoeff_P, if_pos hm₀_lt]; exact ham
    exact iterate_deriv_uhp_no_zero j (P t) hPt_ne (le_of_lt (lt_of_lt_of_le hj_lt hPt_deg))
      (hno t ht)
  -- Formula for coefficients of `derivative^[j] (P t)`:
  have hR_coeff : ∀ t k, (Polynomial.derivative^[j] (P t)).coeff k =
      ((Nat.descFactorial (k + j) j : ℕ) : ℂ) * (P t).coeff (k + j) := by
    intro t k
    rw [Polynomial.coeff_iterate_derivative]
    ring
  -- Split into 3 cases: `m₀ = j + 1`, `m₀ = j + 2`, or `m₀ ≥ j + 3`.
  by_cases hc1 : m₀ = j + 1
  · -- Case 1: `m₀ = j + 1`. Use `exists_small_ratio_im_neg` on `f = a j` and `g = -(m₀ : ℂ) * a m₀`.
    -- Actually `R'(0) / R(0) = - ∑ 1/ρ`, so `(-R'(0) / R(0)).im = ∑ (1/ρ).im ≥ 0`.
    -- Here `R'(0) = (j + 1)! * (a m₀).eval t` and `R(0) = j! * (a j).eval t`,
    -- so `-R'(0) / R(0) = -(m₀ : ℂ) * (a m₀).eval t / (a j).eval t`!
    let g_poly : Polynomial ℂ := Polynomial.C (-(m₀ : ℂ)) * a m₀
    have hg0 : g_poly.eval 0 ≠ 0 := by
      simp only [g_poly, Polynomial.eval_mul, Polynomial.eval_C]
      exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))) hm₀_ne
    obtain ⟨t, ht_norm, haj_t, hg_t, him_neg⟩ :=
      exists_small_ratio_im_neg (a j) g_poly haj_ne haj_zero hg0 δ hδ
    have ham_t : (a m₀).eval t ≠ 0 := by
      intro h0
      simp only [g_poly, Polynomial.eval_mul, Polynomial.eval_C, h0, mul_zero] at hg_t
      exact hg_t rfl
    obtain ⟨hRt_ne, hRt_no⟩ := hR_no t ht_norm ham_t
    set Rt := Polynomial.derivative^[j] (P t)
    have hRt0 : Rt.eval 0 = (Nat.factorial j : ℂ) * (a j).eval t := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, hR_coeff, zero_add, Nat.descFactorial_self,
        hcoeff_P, if_pos (lt_trans hj_lt hm₀_lt)]
    have hRt0_ne : Rt.eval 0 ≠ 0 := by
      rw [hRt0]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)) haj_t
    have hRt1 : (Polynomial.derivative Rt).eval 0 = (Nat.factorial m₀ : ℂ) * (a m₀).eval t := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, zero_add,
        Nat.cast_zero, zero_add, mul_one, hR_coeff,
        show 1 + j = m₀ by omega, hcoeff_P, if_pos hm₀_lt]
      have hfac_eq : (Nat.descFactorial m₀ j : ℕ) = Nat.factorial m₀ := by
        rw [hc1]
        have := Nat.descFactorial_eq_factorial_mul_choose (j + 1) j
        rw [Nat.choose_succ_self_right] at this
        have h1 : Nat.descFactorial (j + 1) j = (j + 1) * Nat.factorial j := by
          rw [this]; ring
        rw [h1, Nat.factorial_succ]
      rw [hfac_eq]
    have hlog := logDeriv_eq_sum_roots Rt hRt_ne 0 hRt0_ne
    -- `-(Rt'(0) / Rt(0)) = ∑ r ∈ Rt.roots, r⁻¹` has `im ≥ 0` since every `r.im ≤ 0`!
    have him_nonneg : 0 ≤ (-(Polynomial.derivative Rt).eval 0 / Rt.eval 0).im := by
      have hneg : -(Polynomial.derivative Rt).eval 0 / Rt.eval 0 =
          (Rt.roots.map fun r => r⁻¹).sum := by
        rw [neg_div, hlog, neg_sum_zero_sub_inv]
      rw [hneg, multiset_im_sum, Multiset.map_map]
      apply Multiset.sum_nonneg
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      have hr_im : r.im ≤ 0 := by
        by_contra hpos; push Not at hpos
        exact hRt_no r hpos ((Polynomial.mem_roots hRt_ne).mp hr)
      simp only [Function.comp_apply, Complex.inv_im]
      exact div_nonneg (neg_nonneg.mpr hr_im) (Complex.normSq_nonneg r)
    have heq_ratio : -(Polynomial.derivative Rt).eval 0 / Rt.eval 0 =
        g_poly.eval t / (a j).eval t := by
      rw [hRt1, hRt0]
      simp only [g_poly, Polynomial.eval_mul, Polynomial.eval_C]
      have hfac_m : (Nat.factorial m₀ : ℂ) = (m₀ : ℂ) * (Nat.factorial j : ℂ) := by
        rw [hc1, Nat.factorial_succ]; push_cast; ring
      have hfj : (Nat.factorial j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      rw [hfac_m]
      field_simp [hfj, haj_t]
    rw [heq_ratio] at him_nonneg
    linarith
  · -- Case 2: `m₀ ≥ j + 2`, so `a (j + 1) = 0` identically!
    have hj1_lt : j + 1 < m₀ := by omega
    have haj1_zero : a (j + 1) = 0 := hbetween (j + 1) (by omega) hj1_lt
    by_cases hc2 : m₀ = j + 2
    · -- Subcase 2a: `m₀ = j + 2`. Use `exists_small_ratio_im_neg` on `a j` and
      -- `g = -((j+2)*(j+1)) * a m₀`, contradicting that `∑ (1/r)^2` must be REAL (`im = 0`)!
      let g_poly : Polynomial ℂ := Polynomial.C (-(((j + 2) * (j + 1) : ℕ) : ℂ)) * a m₀
      have hg0 : g_poly.eval 0 ≠ 0 := by
        simp only [g_poly, Polynomial.eval_mul, Polynomial.eval_C]
        exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by positivity))) hm₀_ne
      obtain ⟨t, ht_norm, haj_t, hg_t, him_neg⟩ :=
        exists_small_ratio_im_neg (a j) g_poly haj_ne haj_zero hg0 δ hδ
      have ham_t : (a m₀).eval t ≠ 0 := by
        intro h0
        simp only [g_poly, Polynomial.eval_mul, Polynomial.eval_C, h0, mul_zero] at hg_t
        exact hg_t rfl
      obtain ⟨hRt_ne, hRt_no⟩ := hR_no t ht_norm ham_t
      set Rt := Polynomial.derivative^[j] (P t)
      have hRt0 : Rt.eval 0 = (Nat.factorial j : ℂ) * (a j).eval t := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, hR_coeff, zero_add, Nat.descFactorial_self,
          hcoeff_P, if_pos (lt_trans hj_lt hm₀_lt)]
      have hRt0_ne : Rt.eval 0 ≠ 0 := by
        rw [hRt0]
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)) haj_t
      have hRtc1 : Rt.coeff 1 = 0 := by
        rw [hR_coeff, hcoeff_P, show 1 + j = j + 1 by omega,
          if_pos (lt_trans hj1_lt hm₀_lt), haj1_zero, Polynomial.eval_zero, mul_zero]
      -- Since `Rt.coeff 1 = 0`, `∑ r⁻¹ = 0`, so every root `r` of `Rt` has `r.im = 0`!
      have hsum_inv : (Rt.roots.map fun r => r⁻¹).sum = 0 := by
        have hlog := logDeriv_eq_sum_roots Rt hRt_ne 0 hRt0_ne
        have hd0 : (Polynomial.derivative Rt).eval 0 = 0 := by
          rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simpa using hRtc1
        rw [hd0, zero_div] at hlog
        rw [← neg_sum_zero_sub_inv, ← hlog, neg_zero]
      have hall_real : ∀ r ∈ Rt.roots, r.im = 0 := by
        intro r hr
        have hle : r.im ≤ 0 := by
          by_contra hpos; push Not at hpos
          exact hRt_no r hpos ((Polynomial.mem_roots hRt_ne).mp hr)
        by_contra hne0
        have hlt : r.im < 0 := lt_of_le_of_ne hle hne0
        have hr_ne : r ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at hlt; linarith
        have hpos_r : 0 < (r⁻¹).im := by
          rw [Complex.inv_im]
          exact div_pos (neg_pos.mpr hlt) (Complex.normSq_pos.mpr hr_ne)
        have hsum_pos : 0 < ((Rt.roots.map fun x => x⁻¹).sum).im := by
          rw [multiset_im_sum, Multiset.map_map]
          have hcons : Rt.roots = r ::ₘ Rt.roots.erase r := (Multiset.cons_erase hr).symm
          rw [hcons, Multiset.map_cons, Multiset.sum_cons]
          have hrest : 0 ≤ ((Rt.roots.erase r).map (Complex.im ∘ fun x => x⁻¹)).sum := by
            apply Multiset.sum_nonneg
            intro y hy
            obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hy
            have hs_im : s.im ≤ 0 := by
              by_contra hpos; push Not at hpos
              exact hRt_no s hpos ((Polynomial.mem_roots hRt_ne).mp (Multiset.mem_of_mem_erase hs))
            simp only [Function.comp_apply, Complex.inv_im]
            exact div_nonneg (neg_nonneg.mpr hs_im) (Complex.normSq_nonneg s)
          simp only [Function.comp_apply] at hrest ⊢
          linarith
        rw [hsum_inv, Complex.zero_im] at hsum_pos
        linarith
      -- Therefore `(Rt.roots.map fun r => (r^2)⁻¹).sum` has `im = 0`!
      have hsq_im_zero : ((Rt.roots.map fun r => (r ^ 2)⁻¹).sum).im = 0 := by
        rw [multiset_im_sum, Multiset.map_map]
        have : (Rt.roots.map (Complex.im ∘ fun r => (r ^ 2)⁻¹)) =
            Rt.roots.map (fun _ => (0 : ℝ)) := by
          refine Multiset.map_congr rfl fun r hr => ?_
          have hrim := hall_real r hr
          simp only [Function.comp_apply, Complex.inv_im, sq, Complex.mul_im, hrim,
            mul_zero, zero_mul, add_zero, neg_zero, zero_div]
        rw [this, Multiset.map_const', Multiset.sum_replicate, smul_zero]
      have hvieta := sum_inv_sq_roots_of_coeff_one_zero Rt hRt_ne hRt0_ne hRtc1
      -- Compute `-2 * Rt.coeff 2 / Rt.eval 0 = g_poly.eval t / (a j).eval t`!
      have hRtc2 : Rt.coeff 2 = ((Nat.descFactorial (j + 2) j : ℕ) : ℂ) * (a m₀).eval t := by
        rw [hR_coeff, show 2 + j = j + 2 by omega, hcoeff_P, show j + 2 = m₀ by omega,
          if_pos hm₀_lt]
      have hdesc : 2 * Nat.descFactorial (j + 2) j = (j + 2) * (j + 1) * Nat.factorial j := by
        have h1 := Nat.descFactorial_eq_factorial_mul_choose (j + 2) j
        have h2 : Nat.choose (j + 2) j = Nat.choose (j + 2) 2 := by
          rw [← Nat.choose_symm (by omega : j ≤ j + 2), show j + 2 - j = 2 by omega]
        rw [h2, Nat.choose_two_right] at h1
        have h3 : (j + 2) * (j + 1) / 2 * 2 = (j + 2) * (j + 1) := by
          have heven : Even ((j + 2) * (j + 1)) := by
            rw [mul_comm]
            exact Nat.even_mul_succ_self (j + 1)
          obtain ⟨m, hm⟩ := heven
          omega
        have hsub2 : j + 2 - 1 = j + 1 := by omega
        rw [hsub2] at h1
        calc 2 * Nat.descFactorial (j + 2) j
            = 2 * (Nat.factorial j * ((j + 2) * (j + 1) / 2)) := by rw [h1]
          _ = Nat.factorial j * ((j + 2) * (j + 1) / 2 * 2) := by ring
          _ = Nat.factorial j * ((j + 2) * (j + 1)) := by rw [h3]
          _ = (j + 2) * (j + 1) * Nat.factorial j := by ring
      have heq_ratio : -2 * Rt.coeff 2 / Rt.eval 0 = g_poly.eval t / (a j).eval t := by
        rw [hRtc2, hRt0]
        simp only [g_poly, Polynomial.eval_mul, Polynomial.eval_C]
        have hfj : (Nat.factorial j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        have hdesc_c : (2 : ℂ) * ((Nat.descFactorial (j + 2) j : ℕ) : ℂ) =
            (((j + 2) * (j + 1) : ℕ) : ℂ) * (Nat.factorial j : ℂ) := by
          exact_mod_cast hdesc
        rw [div_eq_div_iff (mul_ne_zero hfj haj_t) haj_t]
        linear_combination -(a m₀).eval t * (a j).eval t * hdesc_c
      rw [hvieta, heq_ratio] at hsq_im_zero
      linarith
    · -- Subcase 2b: `m₀ ≥ j + 3`, so `a (j + 1) = 0` AND `a (j + 2) = 0` identically!
      -- Pick ANY small `t` with `(a j).eval t ≠ 0` and `(a m₀).eval t ≠ 0`; then `∑ (1/r)^2 = 0`
      -- while all roots are real and there is at least one root, contradiction!
      have hj2_lt : j + 2 < m₀ := by omega
      have haj2_zero : a (j + 2) = 0 := hbetween (j + 2) (by omega) hj2_lt
      obtain ⟨t, ht_norm, haj_t, ham_t, _⟩ :=
        exists_small_ratio_im_neg (a j) (a m₀) haj_ne haj_zero hm₀_ne δ hδ
      obtain ⟨hRt_ne, hRt_no⟩ := hR_no t ht_norm ham_t
      set Rt := Polynomial.derivative^[j] (P t)
      have hRt0 : Rt.eval 0 = (Nat.factorial j : ℂ) * (a j).eval t := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, hR_coeff, zero_add, Nat.descFactorial_self,
          hcoeff_P, if_pos (lt_trans hj_lt hm₀_lt)]
      have hRt0_ne : Rt.eval 0 ≠ 0 := by
        rw [hRt0]
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)) haj_t
      have hRtc1 : Rt.coeff 1 = 0 := by
        rw [hR_coeff, hcoeff_P, show 1 + j = j + 1 by omega,
          if_pos (lt_trans hj1_lt hm₀_lt), haj1_zero, Polynomial.eval_zero, mul_zero]
      have hRtc2 : Rt.coeff 2 = 0 := by
        rw [hR_coeff, hcoeff_P, show 2 + j = j + 2 by omega,
          if_pos (lt_trans hj2_lt hm₀_lt), haj2_zero, Polynomial.eval_zero, mul_zero]
      have hsum_inv : (Rt.roots.map fun r => r⁻¹).sum = 0 := by
        have hlog := logDeriv_eq_sum_roots Rt hRt_ne 0 hRt0_ne
        have hd0 : (Polynomial.derivative Rt).eval 0 = 0 := by
          rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simpa using hRtc1
        rw [hd0, zero_div] at hlog
        rw [← neg_sum_zero_sub_inv, ← hlog, neg_zero]
      have hall_real : ∀ r ∈ Rt.roots, r.im = 0 := by
        intro r hr
        have hle : r.im ≤ 0 := by
          by_contra hpos; push Not at hpos
          exact hRt_no r hpos ((Polynomial.mem_roots hRt_ne).mp hr)
        by_contra hne0
        have hlt : r.im < 0 := lt_of_le_of_ne hle hne0
        have hr_ne : r ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at hlt; linarith
        have hpos_r : 0 < (r⁻¹).im := by
          rw [Complex.inv_im]
          exact div_pos (neg_pos.mpr hlt) (Complex.normSq_pos.mpr hr_ne)
        have hsum_pos : 0 < ((Rt.roots.map fun x => x⁻¹).sum).im := by
          rw [multiset_im_sum, Multiset.map_map]
          have hcons : Rt.roots = r ::ₘ Rt.roots.erase r := (Multiset.cons_erase hr).symm
          rw [hcons, Multiset.map_cons, Multiset.sum_cons]
          have hrest : 0 ≤ ((Rt.roots.erase r).map (Complex.im ∘ fun x => x⁻¹)).sum := by
            apply Multiset.sum_nonneg
            intro y hy
            obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hy
            have hs_im : s.im ≤ 0 := by
              by_contra hpos; push Not at hpos
              exact hRt_no s hpos ((Polynomial.mem_roots hRt_ne).mp (Multiset.mem_of_mem_erase hs))
            simp only [Function.comp_apply, Complex.inv_im]
            exact div_nonneg (neg_nonneg.mpr hs_im) (Complex.normSq_nonneg s)
          simp only [Function.comp_apply] at hrest ⊢
          linarith
        rw [hsum_inv, Complex.zero_im] at hsum_pos
        linarith
      -- `Rt` has degree `≥ m₀ - j ≥ 3`, so `Rt.roots` is nonempty!
      have hRt_deg : m₀ - j ≤ Rt.natDegree := by
        apply Polynomial.le_natDegree_of_ne_zero
        rw [hR_coeff, show m₀ - j + j = m₀ by omega, hcoeff_P, if_pos hm₀_lt]
        have hdesc_pos : 0 < Nat.descFactorial m₀ j :=
          Nat.descFactorial_pos.mpr (by omega)
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (ne_of_gt hdesc_pos)) ham_t
      have hsplits : Rt.Splits := IsAlgClosed.splits Rt
      have hcard : Rt.roots.card = Rt.natDegree := hsplits.natDegree_eq_card_roots.symm
      have hne_roots : Rt.roots ≠ 0 := by
        intro h0; rw [h0, Multiset.card_zero] at hcard; omega
      obtain ⟨r₀, hr₀⟩ := Multiset.exists_mem_of_ne_zero hne_roots
      -- Since all roots are nonzero reals, `Re(∑ (r^2)⁻¹) > 0`, contradicting `= 0`!
      have hvieta := sum_inv_sq_roots_of_coeff_one_zero Rt hRt_ne hRt0_ne hRtc1
      rw [hRtc2, mul_zero, zero_div] at hvieta
      have hre_sum : ∀ s : Multiset ℂ, s.sum.re = (s.map Complex.re).sum := by
        intro s; induction s using Multiset.induction with
        | empty => simp
        | cons x s ih => simp [ih]
      have hterm_pos : ∀ r ∈ Rt.roots, 0 < ((r ^ 2)⁻¹).re := by
        intro r hr
        have hrim := hall_real r hr
        have hr_ne : r ≠ 0 := fun h0 =>
          hRt0_ne (by simpa [h0] using (Polynomial.mem_roots hRt_ne).mp hr)
        have hrre_ne : r.re ≠ 0 := fun h0 => hr_ne (Complex.ext h0 hrim)
        have hsq : r ^ 2 = ((r.re ^ 2 : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [sq, hrim]
        rw [hsq, ← Complex.ofReal_inv, Complex.ofReal_re]
        exact inv_pos.mpr (sq_pos_of_ne_zero hrre_ne)
      have hre_pos : 0 < ((Rt.roots.map fun r => (r ^ 2)⁻¹).sum).re := by
        rw [hre_sum, Multiset.map_map]
        have hcons : Rt.roots = r₀ ::ₘ Rt.roots.erase r₀ := (Multiset.cons_erase hr₀).symm
        rw [hcons, Multiset.map_cons, Multiset.sum_cons]
        have h0 : 0 < ((r₀ ^ 2)⁻¹).re := hterm_pos r₀ hr₀
        have hrest : 0 ≤ ((Rt.roots.erase r₀).map (Complex.re ∘ fun r => (r ^ 2)⁻¹)).sum := by
          apply Multiset.sum_nonneg
          intro y hy
          obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hy
          exact le_of_lt (hterm_pos s (Multiset.mem_of_mem_erase hs))
        simp only [Function.comp_apply] at hrest ⊢
        linarith
      rw [hvieta, Complex.zero_re] at hre_pos
      linarith

/-! ## Part 3: Elementary Conditioning Closure for `IsHomogeneousSR` -/

/-- Helper: `srPoly d μ (fun i => z i + t)` as a polynomial in `t : ℂ`, whose `d`-th coefficient
is `∑ S ∈ univ.powersetCard d, μ S`. -/
noncomputable def srShiftPoly {N : ℕ} (d : ℕ) (μ : Finset (Fin N) → ℝ) (z : Fin N → ℂ) :
    Polynomial ℂ :=
  ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
    Polynomial.C (μ S : ℂ) * ∏ i ∈ S, (Polynomial.C (z i) + Polynomial.X)

lemma srShiftPoly_eval {N : ℕ} (d : ℕ) (μ : Finset (Fin N) → ℝ) (z : Fin N → ℂ) (t : ℂ) :
    (srShiftPoly d μ z).eval t = srPoly d μ (fun i => z i + t) := by
  simp only [srShiftPoly, srPoly, eval_finset_sum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]

lemma srShiftPoly_coeff_top {N : ℕ} (d : ℕ) (μ : Finset (Fin N) → ℝ) (z : Fin N → ℂ) :
    (srShiftPoly d μ z).coeff d =
      ((∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d, μ S : ℝ) : ℂ) := by
  have hprod_deg : ∀ (S : Finset (Fin N)),
      (∏ i ∈ S, (Polynomial.C (z i) + Polynomial.X)).coeff S.card = 1 ∧
      (∏ i ∈ S, (Polynomial.C (z i) + Polynomial.X)).natDegree ≤ S.card := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      set q := ∏ i ∈ s, (Polynomial.C (z i) + Polynomial.X)
      have hlin : (Polynomial.C (z a) + Polynomial.X).natDegree ≤ 1 := by
        exact le_trans (Polynomial.natDegree_add_le _ _) (by simp)
      refine ⟨?_, ?_⟩
      · rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
        have hgt : q.coeff (s.card + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le ih.2)
        rw [hgt, mul_zero, zero_add, ih.1]
      · exact le_trans (Polynomial.natDegree_mul_le) (by omega)
  change (Polynomial.lcoeff ℂ d) (srShiftPoly d μ z) = _
  simp only [srShiftPoly, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSc : S.card = d := (Finset.mem_powersetCard.mp hS).2
  rw [← hSc, (hprod_deg S).1, mul_one]

lemma srShiftPoly_ne_zero_of_sum_pos {N : ℕ} (d : ℕ) (μ : Finset (Fin N) → ℝ) (z : Fin N → ℂ)
    (hpos : 0 < ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d, μ S) :
    srShiftPoly d μ z ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff d) h0
  rw [srShiftPoly_coeff_top, Polynomial.coeff_zero] at hc
  exact ne_of_gt hpos (Complex.ofReal_eq_zero.mp hc)

/-- Condition `μ` on `e ∉ S` (zeroing out subsets containing `e`). -/
def condZero {N : ℕ} (μ : Finset (Fin N) → ℝ) (e : Fin N) (S : Finset (Fin N)) : ℝ :=
  if e ∈ S then 0 else μ S

/-- Condition `μ` on `e ∈ S`, shifting to degree `d` subsets not containing `e`. -/
def condOne {N : ℕ} (μ : Finset (Fin N) → ℝ) (e : Fin N) (S : Finset (Fin N)) : ℝ :=
  if e ∈ S then 0 else μ (insert e S)

lemma srPoly_split_coord {N : ℕ} (d : ℕ) (μ : Finset (Fin N) → ℝ) (e : Fin N) (z : Fin N → ℂ) :
    srPoly (d + 1) μ z =
      srPoly (d + 1) (condZero μ e) z + z e * srPoly d (condOne μ e) z := by
  classical
  unfold srPoly condZero condOne
  -- Split `powersetCard (d + 1) univ` into `e ∉ S` and `e ∈ S`.
  have hsplit := (Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset (Fin N)).powersetCard (d + 1)) (fun S : Finset (Fin N) => e ∉ S)
    (fun S => (μ S : ℂ) * ∏ i ∈ S, z i)).symm
  rw [hsplit]
  congr 1
  · refine (Finset.sum_congr rfl fun S hS => ?_).trans
      (Finset.sum_subset (Finset.filter_subset (fun S : Finset (Fin N) => e ∉ S) _) ?_)
    · have he : e ∉ S := (Finset.mem_filter.mp hS).2
      simp [he]
    · intro S hS hnot
      have he : e ∈ S := by
        by_contra h
        exact hnot (Finset.mem_filter.mpr ⟨hS, h⟩)
      simp [he]
  · rw [Finset.mul_sum]
    have hbij : ∑ S ∈ ((Finset.univ : Finset (Fin N)).powersetCard (d + 1)).filter (fun S => ¬ e ∉ S),
          (μ S : ℂ) * ∏ i ∈ S, z i =
        ∑ S ∈ ((Finset.univ : Finset (Fin N)).powersetCard d).filter (fun S => e ∉ S),
          z e * ((μ (insert e S) : ℂ) * ∏ i ∈ S, z i) := by
      refine Finset.sum_bij (fun S _ => S.erase e) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          not_not] at hS ⊢
        exact ⟨by rw [Finset.card_erase_of_mem hS.2, hS.1]; omega, Finset.notMem_erase e S⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 : e ∈ S₁ := by simpa using (Finset.mem_filter.mp hS₁).2
        have h2 : e ∈ S₂ := by simpa using (Finset.mem_filter.mp hS₂).2
        rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
        refine ⟨insert e S, ?_, Finset.erase_insert hS.2⟩
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          not_not]
        exact ⟨by rw [Finset.card_insert_of_notMem hS.2, hS.1], Finset.mem_insert_self e S⟩
      · intro S hS
        have he : e ∈ S := by simpa using (Finset.mem_filter.mp hS).2
        rw [Finset.insert_erase he]
        have hprod : ∏ i ∈ S, z i = z e * ∏ i ∈ S.erase e, z i := by
          conv_lhs => rw [← Finset.insert_erase he]
          rw [Finset.prod_insert (Finset.notMem_erase e S)]
        rw [hprod]; ring
    rw [hbij]
    refine (Finset.sum_congr rfl fun S hS => ?_).trans
      (Finset.sum_subset (Finset.filter_subset (fun S : Finset (Fin N) => e ∉ S) _) ?_)
    · have he : e ∉ S := (Finset.mem_filter.mp hS).2
      simp [he]
    · intro S hS hnot
      have he : e ∈ S := by
        by_contra h
        exact hnot (Finset.mem_filter.mpr ⟨hS, h⟩)
      simp [he]

lemma srPoly_condZero_update {N : ℕ} (d : ℕ) (μ : Finset (Fin N) → ℝ) (e : Fin N)
    (z : Fin N → ℂ) (w : ℂ) :
    srPoly d (condZero μ e) (Function.update z e w) = srPoly d (condZero μ e) z := by
  unfold srPoly condZero
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases he : e ∈ S
  · simp [he]
  · simp only [he, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ e := fun h => he (h ▸ hi)
    exact Function.update_of_ne hne w z

lemma srPoly_condOne_update {N : ℕ} (d : ℕ) (μ : Finset (Fin N) → ℝ) (e : Fin N)
    (z : Fin N → ℂ) (w : ℂ) :
    srPoly d (condOne μ e) (Function.update z e w) = srPoly d (condOne μ e) z := by
  unfold srPoly condOne
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases he : e ∈ S
  · simp [he]
  · simp only [he, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ e := fun h => he (h ▸ hi)
    exact Function.update_of_ne hne w z

/-- Minimum imaginary part of a vector in `ℍ^N` (for `N ≥ 1`, or `1` when `N = 0`). -/
lemma exists_pos_delta_uhp {N : ℕ} (z : Fin N → ℂ) (hz : ∀ i, 0 < (z i).im) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℂ, ‖t‖ < δ → ∀ i : Fin N, 0 < (z i + t).im := by
  by_cases hN : (Finset.univ : Finset (Fin N)).Nonempty
  · let δ : ℝ := (Finset.univ.image fun i => (z i).im).min' (hN.image _)
    have hδ_pos : 0 < δ := by
      have hmem := Finset.min'_mem (Finset.univ.image fun i => (z i).im) (hN.image _)
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      dsimp only [δ]
      rw [← hi]; exact hz i
    refine ⟨δ, hδ_pos, fun t ht i => ?_⟩
    have hle : δ ≤ (z i).im := Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have htim : |t.im| ≤ ‖t‖ := Complex.abs_im_le_norm t
    have hlt : -t.im < (z i).im := by
      have : -t.im ≤ |t.im| := neg_le_abs t.im
      linarith
    simp only [Complex.add_im]
    linarith
  · refine ⟨1, zero_lt_one, fun _ _ i => (hN ⟨i, Finset.mem_univ i⟩).elim⟩

/-- **Elementary Zero-Hurwitz Conditioning on `X_e = 0`**:
Pinning coordinate `e` to `0` preserves `IsHomogeneousSR d`. -/
theorem isHomogeneousSR_condZero {N d : ℕ} {μ : Finset (Fin N) → ℝ}
    (hSR : IsHomogeneousSR d μ) (e : Fin N)
    (hpos : 0 < ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d, condZero μ e S) :
    IsHomogeneousSR d (condZero μ e) := by
  refine ⟨fun S hS => by unfold condZero; split_ifs; exact le_rfl; exact hSR.1 S hS, ?_⟩
  intro z hz
  cases d with
  | zero =>
    have hsum : srPoly 0 (condZero μ e) z =
        ((∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard 0, condZero μ e S : ℝ) : ℂ) := by
      simp [srPoly]
    rw [hsum]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  | succ d =>
    obtain ⟨δ, hδ, hδ_uhp⟩ := exists_pos_delta_uhp z hz
    let a : ℕ → Polynomial ℂ := fun i =>
      if i = 0 then srShiftPoly (d + 1) (condZero μ e) z
      else if i = 1 then srShiftPoly d (condOne μ e) z
      else 0
    have ha0_eval : (a 0).eval 0 = srPoly (d + 1) (condZero μ e) z := by
      simp [a, srShiftPoly_eval]
    rw [← ha0_eval]
    apply poly_family_eval_zero_ne_zero (M := 1) a δ hδ
    · intro t ht u hu
      have heval : (∑ i ∈ Finset.range 2, Polynomial.C ((a i).eval t) * Polynomial.X ^ i).eval u =
          srPoly (d + 1) μ (Function.update (fun j => z j + t) e u) := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [a, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, pow_zero, mul_one, pow_one,
          ↓reduceIte, one_ne_zero, srShiftPoly_eval]
        rw [srPoly_split_coord d μ e, Function.update_self, srPoly_condZero_update,
          srPoly_condOne_update]
        ring
      rw [heval]
      apply hSR.2
      intro j
      by_cases hj : j = e
      · rw [hj, Function.update_self]; exact hu
      · rw [Function.update_of_ne hj]; exact hδ_uhp t ht j
    · intro h0
      have hI := congrArg (fun p : Polynomial ℂ => p.eval Complex.I) h0
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hI
      simp only [a, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, pow_zero, mul_one, pow_one,
        ↓reduceIte, one_ne_zero, srShiftPoly_eval, add_zero, Polynomial.eval_zero] at hI
      have hsp := srPoly_split_coord d μ e (Function.update z e Complex.I)
      rw [Function.update_self, srPoly_condZero_update, srPoly_condOne_update] at hsp
      have hne := hSR.2 (Function.update z e Complex.I) (fun j => by
        by_cases hj : j = e
        · rw [hj, Function.update_self]; simp
        · rw [Function.update_of_ne hj]; exact hz j)
      rw [hsp] at hne
      exact hne (by linear_combination hI)
    · simp only [a, ↓reduceIte]
      exact srShiftPoly_ne_zero_of_sum_pos (d + 1) (condZero μ e) z hpos

/-- **Elementary Zero-Hurwitz Conditioning on `X_e = 1`**:
Pinning coordinate `e` to `1` preserves `IsHomogeneousSR` (lowering degree from `d + 1` to `d`). -/
theorem isHomogeneousSR_condOne {N d : ℕ} {μ : Finset (Fin N) → ℝ}
    (hSR : IsHomogeneousSR (d + 1) μ) (e : Fin N)
    (hpos : 0 < ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d, condOne μ e S) :
    IsHomogeneousSR d (condOne μ e) := by
  refine ⟨fun S hS => ?_, ?_⟩
  · unfold condOne
    split_ifs with he
    · exact le_rfl
    · apply hSR.1
      rw [Finset.mem_powersetCard] at hS ⊢
      exact ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem he, hS.2]⟩
  · intro z hz
    obtain ⟨δ, hδ, hδ_uhp⟩ := exists_pos_delta_uhp z hz
    -- Invert `u = -1/w`: `u * P₀ + (-P₁)` has no roots in `ℍ` because `w = -1/u ∈ ℍ`!
    let a : ℕ → Polynomial ℂ := fun i =>
      if i = 0 then -srShiftPoly d (condOne μ e) z
      else if i = 1 then srShiftPoly (d + 1) (condZero μ e) z
      else 0
    have ha0_eval : (a 0).eval 0 = -srPoly d (condOne μ e) z := by
      simp [a, srShiftPoly_eval]
    have hne_neg : (a 0).eval 0 ≠ 0 := by
      apply poly_family_eval_zero_ne_zero (M := 1) a δ hδ
      · intro t ht u hu
        have hu_ne : u ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at hu; linarith
        have hwinv_im : 0 < (-u⁻¹).im := by
          rw [Complex.neg_im, Complex.inv_im]
          simp only [neg_div, neg_neg]
          exact div_pos hu (Complex.normSq_pos.mpr hu_ne)
        have heval : (∑ i ∈ Finset.range 2, Polynomial.C ((a i).eval t) * Polynomial.X ^ i).eval u =
            u * srPoly (d + 1) μ (Function.update (fun j => z j + t) e (-u⁻¹)) := by
          rw [Finset.sum_range_succ, Finset.sum_range_one]
          simp only [a, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, Polynomial.eval_neg, pow_zero, mul_one,
            pow_one, ↓reduceIte, one_ne_zero, srShiftPoly_eval]
          rw [srPoly_split_coord d μ e, Function.update_self, srPoly_condZero_update,
            srPoly_condOne_update]
          field_simp [hu_ne]
          ring
        rw [heval]
        refine mul_ne_zero hu_ne (hSR.2 _ fun j => ?_)
        by_cases hj : j = e
        · rw [hj, Function.update_self]; exact hwinv_im
        · rw [Function.update_of_ne hj]; exact hδ_uhp t ht j
      · intro h0
        have hI := congrArg (fun p : Polynomial ℂ => p.eval Complex.I) h0
        rw [Finset.sum_range_succ, Finset.sum_range_one] at hI
        simp only [a, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_neg, pow_zero, mul_one,
          pow_one, ↓reduceIte, one_ne_zero, srShiftPoly_eval, add_zero, Polynomial.eval_zero] at hI
        have hsp := srPoly_split_coord d μ e (Function.update z e Complex.I)
        rw [Function.update_self, srPoly_condZero_update, srPoly_condOne_update] at hsp
        have hne := hSR.2 (Function.update z e Complex.I) (fun j => by
          by_cases hj : j = e
          · rw [hj, Function.update_self]; simp
          · rw [Function.update_of_ne hj]; exact hz j)
        rw [hsp] at hne
        -- `I * (P₀ + I * P₁) = I * P₀ - P₁ = hI = 0`!
        have hmul : Complex.I * (srPoly (d + 1) (condZero μ e) z +
            Complex.I * srPoly d (condOne μ e) z) = 0 := by
          calc Complex.I * (srPoly (d + 1) (condZero μ e) z +
                  Complex.I * srPoly d (condOne μ e) z)
              = -srPoly d (condOne μ e) z + srPoly (d + 1) (condZero μ e) z * Complex.I := by
                  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
                  linear_combination srPoly d (condOne μ e) z * hI2
            _ = 0 := hI
        exact hne ((mul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero)
      · simp only [a, ↓reduceIte, neg_ne_zero]
        exact srShiftPoly_ne_zero_of_sum_pos d (condOne μ e) z hpos
    rw [ha0_eval, neg_ne_zero] at hne_neg
    exact hne_neg

/-! ## Part 4: Borcea–Brändén–Liggett 6-Line Truncation Stability -/

/-- Marginal mass of `μ` on a block `B : Finset (Fin N)` at a subset `T_B ⊆ B`. -/
def sliceMass {N : ℕ} (d : ℕ) (μ : Finset (Fin N) → ℝ) (B : Finset (Fin N))
    (T_B : Finset (Fin N)) : ℝ :=
  ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, if T ∩ B = T_B then μ T else 0

/-- The homogeneous degree-`j` slice polynomial `P_j(z)` on block `B`. -/
def slicePoly {N : ℕ} (d : ℕ) (μ : Finset (Fin N) → ℝ) (B : Finset (Fin N)) (j : ℕ)
    (z : Fin N → ℂ) : ℂ :=
  ∑ T_B ∈ B.powersetCard j, (sliceMass d μ B T_B : ℂ) * ∏ i ∈ T_B, z i

/-- The `B`-restriction of a subset `T' : Finset (Fin (N + 1))`. -/
def baseSubset {N : ℕ} (T' : Finset (Fin (N + 1))) : Finset (Fin N) :=
  Finset.univ.filter fun i => Fin.castSucc i ∈ T'

/-- The Borcea–Brändén–Liggett 2-slice homogeneous measure on `Fin (N + 1)` coupling
`|T ∩ B| = k` (with auxiliary bit `Fin.last N = 1`, weight `d - k`) and
`|T ∩ B| = k + 1` (with auxiliary bit `Fin.last N = 0`, weight `k + 1`). -/
def truncPairMeasure {N : ℕ} (d : ℕ) (μ : Finset (Fin N) → ℝ) (B : Finset (Fin N)) (k : ℕ)
    (T' : Finset (Fin (N + 1))) : ℝ :=
  let T_B := baseSubset T'
  if T_B ⊆ B then
    if Fin.last N ∈ T' then
      if T_B.card = k then ((d - k : ℕ) : ℝ) * sliceMass d μ B T_B else 0
    else
      if T_B.card = k + 1 then ((k + 1 : ℕ) : ℝ) * sliceMass d μ B T_B else 0
  else 0

lemma sliceMass_nonneg {N d : ℕ} {μ : Finset (Fin N) → ℝ} (hSR : IsHomogeneousSR d μ)
    (B T_B : Finset (Fin N)) : 0 ≤ sliceMass d μ B T_B := by
  unfold sliceMass
  apply Finset.sum_nonneg
  intro T hT
  split_ifs
  · exact hSR.1 T hT
  · exact le_rfl

lemma srPoly_block_expand {N : ℕ} (d : ℕ) (μ : Finset (Fin N) → ℝ) (B : Finset (Fin N))
    (z : Fin N → ℂ) (y : ℂ) :
    srPoly d μ (fun i => if i ∈ B then z i else y) =
      ∑ m ∈ Finset.range (d + 1), slicePoly d μ B (d - m) z * y ^ m := by
  unfold srPoly slicePoly sliceMass
  -- Rewrite each `∏ i ∈ T, (if i ∈ B then z i else y)` as `(∏ i ∈ T ∩ B, z i) * y ^ (d - (T ∩ B).card)`.
  have hprod : ∀ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      (∏ i ∈ T, (if i ∈ B then z i else y)) =
        (∏ i ∈ T ∩ B, z i) * y ^ (d - (T ∩ B).card) := by
    intro T hT
    have hTc : T.card = d := (Finset.mem_powersetCard.mp hT).2
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun i => i ∈ B)]
    have h1 : T.filter (fun i => i ∈ B) = T ∩ B := by ext i; simp
    have h2 : (T.filter (fun i => i ∉ B)).card = d - (T ∩ B).card := by
      have hunion : T.filter (fun i => i ∈ B) ∪ T.filter (fun i => i ∉ B) = T := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hsum : (T.filter (fun i => i ∈ B)).card + (T.filter (fun i => i ∉ B)).card = T.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not T T (fun i => i ∈ B)),
          hunion]
      rw [h1, hTc] at hsum
      omega
    rw [h1]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp [(Finset.mem_inter.mp hi).2]
    · calc ∏ i ∈ T.filter (fun i => i ∉ B), (if i ∈ B then z i else y)
          = ∏ _i ∈ T.filter (fun i => i ∉ B), y := by
              refine Finset.prod_congr rfl fun i hi => ?_
              simp [(Finset.mem_filter.mp hi).2]
        _ = y ^ (T.filter (fun i => i ∉ B)).card := Finset.prod_const y
        _ = y ^ (d - (T ∩ B).card) := by rw [h2]
  calc ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
          (μ T : ℂ) * ∏ i ∈ T, (if i ∈ B then z i else y)
      = ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
          (μ T : ℂ) * ((∏ i ∈ T ∩ B, z i) * y ^ (d - (T ∩ B).card)) := by
            refine Finset.sum_congr rfl fun T hT => by rw [hprod T hT]
    _ = ∑ m ∈ Finset.range (d + 1),
          ∑ T_B ∈ B.powersetCard (d - m),
            (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
              if T ∩ B = T_B then (μ T : ℂ) * ((∏ i ∈ T_B, z i) * y ^ m) else 0) := by
            -- Partition `T` by `(m, T_B) = (d - (T ∩ B).card, T ∩ B)`.
            trans ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
              ∑ m ∈ Finset.range (d + 1),
                ∑ T_B ∈ B.powersetCard (d - m),
                  if T ∩ B = T_B then (μ T : ℂ) * ((∏ i ∈ T_B, z i) * y ^ m) else 0
            · refine Finset.sum_congr rfl fun T hT => ?_
              have hTc : T.card = d := (Finset.mem_powersetCard.mp hT).2
              have hle : (T ∩ B).card ≤ d := hTc ▸ Finset.card_le_card Finset.inter_subset_left
              have hm_mem : d - (T ∩ B).card ∈ Finset.range (d + 1) :=
                Finset.mem_range.mpr (by omega)
              rw [Finset.sum_eq_single (d - (T ∩ B).card)]
              · have hTB_mem : T ∩ B ∈ B.powersetCard (d - (d - (T ∩ B).card)) := by
                  rw [Finset.mem_powersetCard]
                  exact ⟨Finset.inter_subset_right, by omega⟩
                rw [Finset.sum_eq_single (T ∩ B)]
                · simp
                · intro T_B _ hne; simp [Ne.symm hne]
                · intro hnot; exact (hnot hTB_mem).elim
              · intro m hm hne
                apply Finset.sum_eq_zero
                intro T_B hTB
                have hTBc : T_B.card = d - m := (Finset.mem_powersetCard.mp hTB).2
                have hne_TB : T ∩ B ≠ T_B := by
                  intro heq
                  have : (T ∩ B).card = d - m := heq ▸ hTBc
                  have hm_le : m ≤ d := by have := Finset.mem_range.mp hm; omega
                  omega
                simp [hne_TB]
              · intro hnot; exact (hnot hm_mem).elim
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.sum_comm]
    _ = ∑ m ∈ Finset.range (d + 1),
          (∑ T_B ∈ B.powersetCard (d - m),
            ((∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
              if T ∩ B = T_B then μ T else 0 : ℝ) : ℂ) * ∏ i ∈ T_B, z i) * y ^ m := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun T_B _ => ?_
            simp only [Complex.ofReal_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun T _ => ?_
            split_ifs <;> simp [mul_assoc]

lemma srPoly_truncPairMeasure {N : ℕ} (d : ℕ) (μ : Finset (Fin N) → ℝ) (B : Finset (Fin N))
    (k : ℕ) (z' : Fin (N + 1) → ℂ) :
    srPoly (k + 1) (truncPairMeasure d μ B k) z' =
      ((d - k : ℕ) : ℂ) * slicePoly d μ B k (fun i => z' (Fin.castSucc i)) * z' (Fin.last N) +
        ((k + 1 : ℕ) : ℂ) * slicePoly d μ B (k + 1) (fun i => z' (Fin.castSucc i)) := by
  unfold srPoly truncPairMeasure slicePoly
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset (Fin (N + 1))).powersetCard (k + 1))
    (fun T' => Fin.last N ∈ T')]
  congr 1
  · -- Part 1: `Fin.last N ∈ T'` corresponds to `T_B ∈ B.powersetCard k`.
    rw [Finset.mul_sum, Finset.sum_mul]
    have hsub : ∑ T' ∈ ((Finset.univ : Finset (Fin (N + 1))).powersetCard (k + 1)).filter
            (fun T' => Fin.last N ∈ T'),
          ((if baseSubset T' ⊆ B then
              if Fin.last N ∈ T' then
                if (baseSubset T').card = k then ((d - k : ℕ) : ℝ) * sliceMass d μ B (baseSubset T') else 0
              else
                if (baseSubset T').card = k + 1 then ((k + 1 : ℕ) : ℝ) * sliceMass d μ B (baseSubset T') else 0
            else 0 : ℝ) : ℂ) * ∏ i ∈ T', z' i =
        ∑ T' ∈ (((Finset.univ : Finset (Fin (N + 1))).powersetCard (k + 1)).filter
            (fun T' => Fin.last N ∈ T')).filter (fun T' => baseSubset T' ⊆ B),
          (((d - k : ℕ) : ℂ) * (sliceMass d μ B (baseSubset T') : ℂ) * ∏ i ∈ T', z' i) := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun T' => baseSubset T' ⊆ B)]
      have hz0 : ∑ T' ∈ (((Finset.univ : Finset (Fin (N + 1))).powersetCard (k + 1)).filter
              (fun T' => Fin.last N ∈ T')).filter (fun T' => ¬ baseSubset T' ⊆ B),
            ((if baseSubset T' ⊆ B then
                if Fin.last N ∈ T' then
                  if (baseSubset T').card = k then ((d - k : ℕ) : ℝ) * sliceMass d μ B (baseSubset T') else 0
                else
                  if (baseSubset T').card = k + 1 then ((k + 1 : ℕ) : ℝ) * sliceMass d μ B (baseSubset T') else 0
              else 0 : ℝ) : ℂ) * ∏ i ∈ T', z' i = 0 := by
        apply Finset.sum_eq_zero
        intro T' hT'
        have hnot : ¬ baseSubset T' ⊆ B := (Finset.mem_filter.mp hT').2
        simp [hnot]
      rw [hz0, add_zero]
      refine Finset.sum_congr rfl fun T' hT' => ?_
      have hsubB : baseSubset T' ⊆ B := (Finset.mem_filter.mp hT').2
      have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hT').1
      have hlast : Fin.last N ∈ T' := h1.2
      have hcard : T'.card = k + 1 := (Finset.mem_powersetCard.mp h1.1).2
      have hbc : (baseSubset T').card = k := by
        have himg : (baseSubset T').image Fin.castSucc = T'.erase (Fin.last N) := by
          ext x
          refine Fin.lastCases ?_ ?_ x
          · simp [Fin.castSucc_ne_last]
          · intro i
            simp [baseSubset, Fin.castSucc_inj, Fin.castSucc_ne_last]
        have h1' : ((baseSubset T').image Fin.castSucc).card = (baseSubset T').card :=
          Finset.card_image_of_injective _ (Fin.castSucc_injective N)
        rw [← h1', himg, Finset.card_erase_of_mem hlast, hcard]
        omega
      simp only [hsubB, hlast, hbc, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
    rw [hsub]
    refine Finset.sum_bij (fun T' _ => baseSubset T') ?_ ?_ ?_ ?_
    · intro T' hT'
      have hsubB : baseSubset T' ⊆ B := (Finset.mem_filter.mp hT').2
      have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hT').1
      have hlast : Fin.last N ∈ T' := h1.2
      have hcard : T'.card = k + 1 := (Finset.mem_powersetCard.mp h1.1).2
      rw [Finset.mem_powersetCard]
      refine ⟨hsubB, ?_⟩
      have himg : (baseSubset T').image Fin.castSucc = T'.erase (Fin.last N) := by
        ext x; refine Fin.lastCases ?_ ?_ x
        · simp [Fin.castSucc_ne_last]
        · intro i; simp [baseSubset, Fin.castSucc_inj, Fin.castSucc_ne_last]
      have h1' : ((baseSubset T').image Fin.castSucc).card = (baseSubset T').card :=
        Finset.card_image_of_injective _ (Fin.castSucc_injective N)
      rw [← h1', himg, Finset.card_erase_of_mem hlast, hcard]; omega
    · intro T₁ hT₁ T₂ hT₂ heq
      have hlast₁ : Fin.last N ∈ T₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hT₁).1).2
      have hlast₂ : Fin.last N ∈ T₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hT₂).1).2
      ext x
      refine Fin.lastCases ?_ ?_ x
      · simp [hlast₁, hlast₂]
      · intro i
        have := Finset.ext_iff.mp heq i
        simpa [baseSubset] using this
    · intro T_B hTB
      rw [Finset.mem_powersetCard] at hTB
      refine ⟨insert (Fin.last N) (T_B.image Fin.castSucc), ?_, ?_⟩
      · have hnot : Fin.last N ∉ T_B.image Fin.castSucc := by
          simp [Fin.castSucc_ne_last]
        have hbase : baseSubset (insert (Fin.last N) (T_B.image Fin.castSucc)) = T_B := by
          ext i; simp [baseSubset, Fin.castSucc_ne_last, Fin.castSucc_inj]
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_insert_self, hbase, hTB.1, and_true]
        rw [Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ (Fin.castSucc_injective N), hTB.2]
      · ext i; simp [baseSubset, Fin.castSucc_ne_last, Fin.castSucc_inj]
    · intro T' hT'
      have hlast : Fin.last N ∈ T' := (Finset.mem_filter.mp (Finset.mem_filter.mp hT').1).2
      have hprod : ∏ i ∈ T', z' i = z' (Fin.last N) * ∏ i ∈ baseSubset T', z' (Fin.castSucc i) := by
        conv_lhs => rw [← Finset.insert_erase hlast]
        rw [Finset.prod_insert (Finset.notMem_erase _ _)]
        congr 1
        have himg : (baseSubset T').image Fin.castSucc = T'.erase (Fin.last N) := by
          ext x; refine Fin.lastCases ?_ ?_ x
          · simp [Fin.castSucc_ne_last]
          · intro i; simp [baseSubset, Fin.castSucc_inj, Fin.castSucc_ne_last]
        rw [← himg, Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_injective N h)]
      rw [hprod]; ring
  · -- Part 2: `Fin.last N ∉ T'` corresponds to `T_B ∈ B.powersetCard (k + 1)`.
    rw [Finset.mul_sum]
    have hsub : ∑ T' ∈ ((Finset.univ : Finset (Fin (N + 1))).powersetCard (k + 1)).filter
            (fun T' => Fin.last N ∉ T'),
          ((if baseSubset T' ⊆ B then
              if Fin.last N ∈ T' then
                if (baseSubset T').card = k then ((d - k : ℕ) : ℝ) * sliceMass d μ B (baseSubset T') else 0
              else
                if (baseSubset T').card = k + 1 then ((k + 1 : ℕ) : ℝ) * sliceMass d μ B (baseSubset T') else 0
            else 0 : ℝ) : ℂ) * ∏ i ∈ T', z' i =
        ∑ T' ∈ (((Finset.univ : Finset (Fin (N + 1))).powersetCard (k + 1)).filter
            (fun T' => Fin.last N ∉ T')).filter (fun T' => baseSubset T' ⊆ B),
          (((k + 1 : ℕ) : ℂ) * (sliceMass d μ B (baseSubset T') : ℂ) * ∏ i ∈ T', z' i) := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun T' => baseSubset T' ⊆ B)]
      have hz0 : ∑ T' ∈ (((Finset.univ : Finset (Fin (N + 1))).powersetCard (k + 1)).filter
              (fun T' => Fin.last N ∉ T')).filter (fun T' => ¬ baseSubset T' ⊆ B),
            ((if baseSubset T' ⊆ B then
                if Fin.last N ∈ T' then
                  if (baseSubset T').card = k then ((d - k : ℕ) : ℝ) * sliceMass d μ B (baseSubset T') else 0
                else
                  if (baseSubset T').card = k + 1 then ((k + 1 : ℕ) : ℝ) * sliceMass d μ B (baseSubset T') else 0
              else 0 : ℝ) : ℂ) * ∏ i ∈ T', z' i = 0 := by
        apply Finset.sum_eq_zero
        intro T' hT'
        have hnot : ¬ baseSubset T' ⊆ B := (Finset.mem_filter.mp hT').2
        simp [hnot]
      rw [hz0, add_zero]
      refine Finset.sum_congr rfl fun T' hT' => ?_
      have hsubB : baseSubset T' ⊆ B := (Finset.mem_filter.mp hT').2
      have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hT').1
      have hlast : Fin.last N ∉ T' := h1.2
      have hcard : T'.card = k + 1 := (Finset.mem_powersetCard.mp h1.1).2
      have hbc : (baseSubset T').card = k + 1 := by
        have himg : (baseSubset T').image Fin.castSucc = T' := by
          ext x; refine Fin.lastCases ?_ ?_ x
          · simp [Fin.castSucc_ne_last, hlast]
          · intro i; simp [baseSubset, Fin.castSucc_inj]
        have h1' : ((baseSubset T').image Fin.castSucc).card = (baseSubset T').card :=
          Finset.card_image_of_injective _ (Fin.castSucc_injective N)
        rw [← h1', himg, hcard]
      simp only [hsubB, hlast, hbc, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_natCast,
        mul_assoc]
    rw [hsub]
    refine Finset.sum_bij (fun T' _ => baseSubset T') ?_ ?_ ?_ ?_
    · intro T' hT'
      have hsubB : baseSubset T' ⊆ B := (Finset.mem_filter.mp hT').2
      have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hT').1
      have hlast : Fin.last N ∉ T' := h1.2
      have hcard : T'.card = k + 1 := (Finset.mem_powersetCard.mp h1.1).2
      rw [Finset.mem_powersetCard]
      refine ⟨hsubB, ?_⟩
      have himg : (baseSubset T').image Fin.castSucc = T' := by
        ext x; refine Fin.lastCases ?_ ?_ x
        · simp [Fin.castSucc_ne_last, hlast]
        · intro i; simp [baseSubset, Fin.castSucc_inj]
      have h1' : ((baseSubset T').image Fin.castSucc).card = (baseSubset T').card :=
        Finset.card_image_of_injective _ (Fin.castSucc_injective N)
      rw [← h1', himg, hcard]
    · intro T₁ hT₁ T₂ hT₂ heq
      have hlast₁ : Fin.last N ∉ T₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hT₁).1).2
      have hlast₂ : Fin.last N ∉ T₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hT₂).1).2
      ext x; refine Fin.lastCases ?_ ?_ x
      · simp [hlast₁, hlast₂]
      · intro i; simpa [baseSubset] using Finset.ext_iff.mp heq i
    · intro T_B hTB
      rw [Finset.mem_powersetCard] at hTB
      refine ⟨T_B.image Fin.castSucc, ?_, ?_⟩
      · have hnot : Fin.last N ∉ T_B.image Fin.castSucc := by simp [Fin.castSucc_ne_last]
        have hbase : baseSubset (T_B.image Fin.castSucc) = T_B := by
          ext i; simp [baseSubset, Fin.castSucc_inj]
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          hnot, not_false_eq_true, hbase, hTB.1, and_true]
        rw [Finset.card_image_of_injective _ (Fin.castSucc_injective N), hTB.2]
      · ext i; simp [baseSubset, Fin.castSucc_inj]
    · intro T' hT'
      have hlast : Fin.last N ∉ T' := (Finset.mem_filter.mp (Finset.mem_filter.mp hT').1).2
      have himg : (baseSubset T').image Fin.castSucc = T' := by
        ext x; refine Fin.lastCases ?_ ?_ x
        · simp [Fin.castSucc_ne_last, hlast]
        · intro i; simp [baseSubset, Fin.castSucc_inj]
      have hprod : ∏ i ∈ T', z' i = ∏ i ∈ baseSubset T', z' (Fin.castSucc i) := by
        conv_lhs => rw [← himg]
        rw [Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_injective N h)]
      rw [hprod]
      ring

/-- Shift polynomial `t ↦ slicePoly d μ B j (fun i => z i + t)`. -/
noncomputable def sliceShiftPoly {N : ℕ} (d : ℕ) (μ : Finset (Fin N) → ℝ) (B : Finset (Fin N))
    (j : ℕ) (z : Fin N → ℂ) : Polynomial ℂ :=
  ∑ T_B ∈ B.powersetCard j,
    Polynomial.C (sliceMass d μ B T_B : ℂ) * ∏ i ∈ T_B, (Polynomial.C (z i) + Polynomial.X)

lemma sliceShiftPoly_eval {N : ℕ} (d : ℕ) (μ : Finset (Fin N) → ℝ) (B : Finset (Fin N))
    (j : ℕ) (z : Fin N → ℂ) (t : ℂ) :
    (sliceShiftPoly d μ B j z).eval t = slicePoly d μ B j (fun i => z i + t) := by
  simp only [sliceShiftPoly, slicePoly, eval_finset_sum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]

lemma sliceShiftPoly_ne_zero_of_sum_pos {N : ℕ} (d : ℕ) (μ : Finset (Fin N) → ℝ)
    (B : Finset (Fin N)) (j : ℕ) (z : Fin N → ℂ)
    (hpos : 0 < ∑ T_B ∈ B.powersetCard j, sliceMass d μ B T_B) :
    sliceShiftPoly d μ B j z ≠ 0 := by
  have hprod_deg : ∀ (S : Finset (Fin N)),
      (∏ i ∈ S, (Polynomial.C (z i) + Polynomial.X)).coeff S.card = 1 ∧
      (∏ i ∈ S, (Polynomial.C (z i) + Polynomial.X)).natDegree ≤ S.card := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      set q := ∏ i ∈ s, (Polynomial.C (z i) + Polynomial.X)
      have hlin : (Polynomial.C (z a) + Polynomial.X).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_add_le _ _) (by simp)
      refine ⟨?_, le_trans (Polynomial.natDegree_mul_le) (by omega)⟩
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      have hgt : q.coeff (s.card + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le ih.2)
      rw [hgt, mul_zero, zero_add, ih.1]
  intro h0
  have hc := congrArg (fun p : Polynomial ℂ => (Polynomial.lcoeff ℂ j) p) h0
  simp only [sliceShiftPoly, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
    map_zero] at hc
  have hsum : (∑ T_B ∈ B.powersetCard j,
      (sliceMass d μ B T_B : ℂ) * (∏ i ∈ T_B, (Polynomial.C (z i) + Polynomial.X)).coeff j) =
      ((∑ T_B ∈ B.powersetCard j, sliceMass d μ B T_B : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun T_B hTB => ?_
    have hTc : T_B.card = j := (Finset.mem_powersetCard.mp hTB).2
    rw [← hTc, (hprod_deg T_B).1, mul_one]
  rw [hsum] at hc
  exact ne_of_gt hpos (Complex.ofReal_eq_zero.mp hc)

/-- **Borcea–Brändén–Liggett 6-Line Truncation Stability (`truncationPair_isHomogeneousSR`)**:
For any homogeneous Strongly Rayleigh measure `μ` of degree `d`, any block `B`, and any `k < d`
such that the `k`-slice and `(k + 1)`-slice do not both have zero mass, the 2-slice coupling
measure `truncPairMeasure d μ B k` is `IsHomogeneousSR (k + 1)` on `Fin (N + 1)`! -/
theorem truncationPair_isHomogeneousSR {N d : ℕ} {μ : Finset (Fin N) → ℝ}
    (hSR : IsHomogeneousSR d μ) (B : Finset (Fin N)) (k : ℕ) (hk : k < d)
    (hpos : 0 < (∑ T_B ∈ B.powersetCard k, sliceMass d μ B T_B) +
        (∑ T_B ∈ B.powersetCard (k + 1), sliceMass d μ B T_B)) :
    IsHomogeneousSR (k + 1) (truncPairMeasure d μ B k) := by
  refine ⟨fun T' _ => ?_, ?_⟩
  · unfold truncPairMeasure
    dsimp only
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (sliceMass_nonneg hSR B _)
    · exact le_rfl
    · exact mul_nonneg (Nat.cast_nonneg _) (sliceMass_nonneg hSR B _)
    · exact le_rfl
    · exact le_rfl
  · intro z' hz'
    rw [srPoly_truncPairMeasure]
    let z : Fin N → ℂ := fun i => z' (Fin.castSucc i)
    let h : ℂ := z' (Fin.last N)
    have hz : ∀ i, 0 < (z i).im := fun i => hz' (Fin.castSucc i)
    have hh : 0 < h.im := hz' (Fin.last N)
    let r : ℕ := d - k - 1
    have hr1 : r + 1 = d - k := by omega
    have hdr : d - r = k + 1 := by omega
    -- Step 1: Let `M` be the maximum `m ≤ d` with `∑ sliceMass (d - m) > 0`. Note `r ≤ M ≤ d`.
    let S_mass : Finset ℕ := (Finset.range (d + 1)).filter
      (fun m => 0 < ∑ T_B ∈ B.powersetCard (d - m), sliceMass d μ B T_B)
    have hS_ne : S_mass.Nonempty := by
      have h0k : 0 ≤ ∑ T_B ∈ B.powersetCard k, sliceMass d μ B T_B :=
        Finset.sum_nonneg fun T_B _ => sliceMass_nonneg hSR B T_B
      have h0k1 : 0 ≤ ∑ T_B ∈ B.powersetCard (k + 1), sliceMass d μ B T_B :=
        Finset.sum_nonneg fun T_B _ => sliceMass_nonneg hSR B T_B
      by_cases h1 : 0 < ∑ T_B ∈ B.powersetCard (k + 1), sliceMass d μ B T_B
      · exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rwa [hdr]⟩⟩
      · have h2 : 0 < ∑ T_B ∈ B.powersetCard k, sliceMass d μ B T_B := by linarith
        exact ⟨r + 1, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by rwa [show d - (r + 1) = k by omega]⟩⟩
    let M : ℕ := S_mass.max' hS_ne
    have hM_mem : M ∈ S_mass := Finset.max'_mem S_mass hS_ne
    have hM_le : M ≤ d := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hM_mem).1; omega
    have hM_pos : 0 < ∑ T_B ∈ B.powersetCard (d - M), sliceMass d μ B T_B :=
      (Finset.mem_filter.mp hM_mem).2
    have hM_ge_r : r ≤ M := by
      have h0k : 0 ≤ ∑ T_B ∈ B.powersetCard k, sliceMass d μ B T_B :=
        Finset.sum_nonneg fun T_B _ => sliceMass_nonneg hSR B T_B
      by_cases h1 : 0 < ∑ T_B ∈ B.powersetCard (k + 1), sliceMass d μ B T_B
      · exact Finset.le_max' S_mass r
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rwa [hdr]⟩)
      · have h2 : 0 < ∑ T_B ∈ B.powersetCard k, sliceMass d μ B T_B := by linarith
        have hle := Finset.le_max' S_mass (r + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            by rwa [show d - (r + 1) = k by omega]⟩)
        omega
    have habove_zero : ∀ m, M < m → m ≤ d →
        ∀ w : Fin N → ℂ, slicePoly d μ B (d - m) w = 0 := by
      intro m hMm hmd w
      have hnot : m ∉ S_mass := fun hm => absurd (Finset.le_max' S_mass m hm) (by omega)
      have hsum0 : ∑ T_B ∈ B.powersetCard (d - m), sliceMass d μ B T_B = 0 := by
        have hge : 0 ≤ ∑ T_B ∈ B.powersetCard (d - m), sliceMass d μ B T_B :=
          Finset.sum_nonneg fun T_B _ => sliceMass_nonneg hSR B T_B
        have hle : ¬ 0 < ∑ T_B ∈ B.powersetCard (d - m), sliceMass d μ B T_B := by
          intro hp; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)
        linarith
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun T_B _ => sliceMass_nonneg hSR B T_B)).mp hsum0
      unfold slicePoly
      apply Finset.sum_eq_zero
      intro T_B hTB
      rw [hall0 T_B hTB, Complex.ofReal_zero, zero_mul]
    -- Step 2: Prove `slicePoly d μ B (d - M) w ≠ 0` for ALL `w ∈ ℍ^N` via `poly_family_eval_zero_ne_zero`!
    have hlead_ne : ∀ w : Fin N → ℂ, (∀ i, 0 < (w i).im) → slicePoly d μ B (d - M) w ≠ 0 := by
      intro w hw
      obtain ⟨δ, hδ, hδ_uhp⟩ := exists_pos_delta_uhp w hw
      let a : ℕ → Polynomial ℂ := fun i =>
        if i ≤ M then Polynomial.C ((-1 : ℂ) ^ (M - i)) * sliceShiftPoly d μ B (d - (M - i)) w
        else 0
      have ha0_eval : (a 0).eval 0 = (-1 : ℂ) ^ M * slicePoly d μ B (d - M) w := by
        simp [a, sliceShiftPoly_eval]
      have ha0_ne0 : (a 0).eval 0 ≠ 0 := by
        apply poly_family_eval_zero_ne_zero (M := M) a δ hδ
        · intro t ht u hu
          have hu_ne : u ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at hu; linarith
          have hwinv_im : 0 < (-u⁻¹).im := by
            rw [Complex.neg_im, Complex.inv_im]
            simp only [neg_div, neg_neg]
            exact div_pos hu (Complex.normSq_pos.mpr hu_ne)
          have heval : (∑ i ∈ Finset.range (M + 1), Polynomial.C ((a i).eval t) * Polynomial.X ^ i).eval u =
              u ^ M * srPoly d μ (fun j => if j ∈ B then w j + t else -u⁻¹) := by
            rw [srPoly_block_expand, Finset.mul_sum]
            -- Truncate `range (d + 1)` to `range (M + 1)` since terms `m > M` vanish.
            have htrunc : ∑ m ∈ Finset.range (d + 1),
                  u ^ M * (slicePoly d μ B (d - m) (fun j => w j + t) * (-u⁻¹) ^ m) =
                ∑ m ∈ Finset.range (M + 1),
                  u ^ M * (slicePoly d μ B (d - m) (fun j => w j + t) * (-u⁻¹) ^ m) := by
              symm
              refine Finset.sum_subset (Finset.range_mono (by omega)) fun m hm hnot => ?_
              have hm_le : m ≤ d := by have := Finset.mem_range.mp hm; omega
              have hMm : M < m := by simp only [Finset.mem_range] at hnot; omega
              rw [habove_zero m hMm hm_le, zero_mul, mul_zero]
            rw [htrunc, eval_finset_sum]
            -- Reindex `i ↦ M - i`.
            refine Finset.sum_bij (fun i _ => M - i) ?_ ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
            · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_range] at hi₁ hi₂; omega
            · intro m hm; simp only [Finset.mem_range] at hm
              exact ⟨M - m, Finset.mem_range.mpr (by omega), by omega⟩
            · intro i hi
              have hiM : i ≤ M := by simp only [Finset.mem_range] at hi; omega
              simp only [a, hiM, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_pow, Polynomial.eval_X, sliceShiftPoly_eval]
              have hpow : (-u⁻¹) ^ (M - i) = (-1 : ℂ) ^ (M - i) * (u ^ (M - i))⁻¹ := by
                rw [neg_eq_neg_one_mul, mul_pow, inv_pow]
              rw [hpow]
              have hu_pow : u ^ M = u ^ i * u ^ (M - i) := by
                rw [← pow_add, Nat.add_sub_of_le hiM]
              rw [hu_pow]
              have hne_p : u ^ (M - i) ≠ 0 := pow_ne_zero _ hu_ne
              field_simp [hne_p]
          rw [heval]
          refine mul_ne_zero (pow_ne_zero M hu_ne) (hSR.2 _ fun j => ?_)
          split_ifs
          · exact hδ_uhp t ht j
          · exact hwinv_im
        · intro h0
          have hI := congrArg (fun p : Polynomial ℂ => p.eval Complex.I) h0
          rw [Polynomial.eval_zero] at hI
          have heval : (∑ i ∈ Finset.range (M + 1), Polynomial.C ((a i).eval 0) * Polynomial.X ^ i).eval Complex.I =
              Complex.I ^ M * srPoly d μ (fun j => if j ∈ B then w j else Complex.I) := by
            rw [srPoly_block_expand, Finset.mul_sum]
            have htrunc : ∑ m ∈ Finset.range (d + 1),
                  Complex.I ^ M * (slicePoly d μ B (d - m) w * Complex.I ^ m) =
                ∑ m ∈ Finset.range (M + 1),
                  Complex.I ^ M * (slicePoly d μ B (d - m) w * Complex.I ^ m) := by
              symm
              refine Finset.sum_subset (Finset.range_mono (by omega)) fun m hm hnot => ?_
              have hm_le : m ≤ d := by have := Finset.mem_range.mp hm; omega
              have hMm : M < m := by simp only [Finset.mem_range] at hnot; omega
              rw [habove_zero m hMm hm_le, zero_mul, mul_zero]
            rw [htrunc, eval_finset_sum]
            refine Finset.sum_bij (fun i _ => M - i) ?_ ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
            · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_range] at hi₁ hi₂; omega
            · intro m hm; simp only [Finset.mem_range] at hm
              exact ⟨M - m, Finset.mem_range.mpr (by omega), by omega⟩
            · intro i hi
              have hiM : i ≤ M := by simp only [Finset.mem_range] at hi; omega
              simp only [a, hiM, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_pow, Polynomial.eval_X, sliceShiftPoly_eval, add_zero]
              have hinvI : -Complex.I⁻¹ = Complex.I := by
                have h1 : Complex.I⁻¹ = -Complex.I := Complex.inv_I
                rw [h1, neg_neg]
              have hpow : Complex.I ^ (M - i) = (-1 : ℂ) ^ (M - i) * (Complex.I ^ (M - i))⁻¹ := by
                conv_lhs => rw [← hinvI]
                rw [neg_eq_neg_one_mul, mul_pow, inv_pow]
              rw [hpow]
              have hu_pow : Complex.I ^ M = Complex.I ^ i * Complex.I ^ (M - i) := by
                rw [← pow_add, Nat.add_sub_of_le hiM]
              rw [hu_pow]
              have hne_p : Complex.I ^ (M - i) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
              field_simp [hne_p]
          rw [heval] at hI
          have hne := mul_ne_zero (pow_ne_zero M Complex.I_ne_zero)
            (hSR.2 (fun j => if j ∈ B then w j else Complex.I) fun j => by
              split_ifs; exact hw j; simp)
          exact hne hI
        · simp only [a, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
          refine mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero M (by norm_num))) ?_
          exact sliceShiftPoly_ne_zero_of_sum_pos d μ B (d - M) w hM_pos
      rw [ha0_eval] at ha0_ne0
      exact (mul_ne_zero_iff.mp ha0_ne0).2
    -- Step 3: For any `w ∈ ℍ^N`, define `F w (y) := ∑ m ∈ range (M + 1), C (slicePoly (d - m) w) * X^m`.
    -- `F w` has `natDegree = M ≥ r` and no roots in `ℍ`, so `G₁ w := derivative^[r] (F w)` has no roots in `ℍ`!
    let F : (Fin N → ℂ) → Polynomial ℂ := fun w =>
      ∑ m ∈ Finset.range (M + 1), Polynomial.C (slicePoly d μ B (d - m) w) * Polynomial.X ^ m
    have hF_eval : ∀ w y, (F w).eval y = srPoly d μ (fun j => if j ∈ B then w j else y) := by
      intro w y
      rw [eval_finset_sum, srPoly_block_expand]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hM_le)) fun m hm hnot => ?_
      have hm_le : m ≤ d := by have := Finset.mem_range.mp hm; omega
      have hMm : M < m := by simp only [Finset.mem_range] at hnot; omega
      rw [habove_zero m hMm hm_le, zero_mul]
    have hF_coeff : ∀ w m, (F w).coeff m = if m ≤ M then slicePoly d μ B (d - m) w else 0 := by
      intro w m
      change (Polynomial.lcoeff ℂ m) (F w) = _
      simp only [F, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_range, Nat.lt_succ_iff]
    have hF_deg : ∀ w, (∀ i, 0 < (w i).im) → (F w) ≠ 0 ∧ M ≤ (F w).natDegree := by
      intro w hw
      have hcM : (F w).coeff M ≠ 0 := by rw [hF_coeff, if_pos le_rfl]; exact hlead_ne w hw
      exact ⟨fun h0 => hcM (by rw [h0, Polynomial.coeff_zero]), Polynomial.le_natDegree_of_ne_zero hcM⟩
    have hG1_no : ∀ w, (∀ i, 0 < (w i).im) →
        (Polynomial.derivative^[r] (F w) ≠ 0) ∧
        (∀ y : ℂ, 0 < y.im → (Polynomial.derivative^[r] (F w)).eval y ≠ 0) := by
      intro w hw
      obtain ⟨hFne, hFdeg⟩ := hF_deg w hw
      exact iterate_deriv_uhp_no_zero r (F w) hFne (le_trans hM_ge_r hFdeg) fun y hy => by
        rw [hF_eval]; exact hSR.2 _ fun j => by split_ifs; exact hw j; exact hy
    -- Step 4: Show `slicePoly (k + 1) z ≠ 0 ∨ slicePoly k z ≠ 0` (using `poly_family_eval_zero_ne_zero` on `G₁` or `G₂`)!
    have hnot_both_zero : slicePoly d μ B (k + 1) z ≠ 0 ∨ slicePoly d μ B k z ≠ 0 := by
      have h0k : 0 ≤ ∑ T_B ∈ B.powersetCard k, sliceMass d μ B T_B :=
        Finset.sum_nonneg fun T_B _ => sliceMass_nonneg hSR B T_B
      by_cases hk1_pos : 0 < ∑ T_B ∈ B.powersetCard (k + 1), sliceMass d μ B T_B
      · left
        obtain ⟨δ, hδ, hδ_uhp⟩ := exists_pos_delta_uhp z hz
        let b : ℕ → Polynomial ℂ := fun s =>
          if s ≤ M - r then
            Polynomial.C ((Nat.descFactorial (s + r) r : ℕ) : ℂ) *
              sliceShiftPoly d μ B (d - (s + r)) z
          else 0
        have hb0 : (b 0).eval 0 = (Nat.factorial r : ℂ) * slicePoly d μ B (k + 1) z := by
          simp [b, sliceShiftPoly_eval, hdr, Nat.descFactorial_self]
        have hb0_ne : (b 0).eval 0 ≠ 0 := by
          apply poly_family_eval_zero_ne_zero (M := M - r) b δ hδ
          · intro t ht y hy
            have heval : (∑ s ∈ Finset.range (M - r + 1), Polynomial.C ((b s).eval t) * Polynomial.X ^ s).eval y =
                (Polynomial.derivative^[r] (F (fun j => z j + t))).eval y := by
              symm
              rw [Polynomial.eval_eq_sum_range' (n := M - r + 1)]
              · rw [eval_finset_sum]
                refine Finset.sum_congr rfl fun s hs => ?_
                have hsle : s ≤ M - r := by simp only [Finset.mem_range] at hs; omega
                rw [Polynomial.coeff_iterate_derivative, hF_coeff]
                have hsr : s + r ≤ M := by omega
                simp only [hsr, ↓reduceIte, b, hsle, Polynomial.eval_mul, Polynomial.eval_C,
                  Polynomial.eval_pow, Polynomial.eval_X, sliceShiftPoly_eval]
                ring
              · have hdegG : (Polynomial.derivative^[r] (F (fun j => z j + t))).natDegree ≤ M - r :=
                  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun s hs => by
                    rw [Polynomial.coeff_iterate_derivative, hF_coeff]
                    have hgt : ¬ s + r ≤ M := by omega
                    simp [hgt]
                omega
            rw [heval]
            exact (hG1_no (fun j => z j + t) (hδ_uhp t ht)).2 y hy
          · intro h0
            have hI := congrArg (fun p : Polynomial ℂ => p.eval Complex.I) h0
            rw [Polynomial.eval_zero] at hI
            have heval : (∑ s ∈ Finset.range (M - r + 1), Polynomial.C ((b s).eval 0) * Polynomial.X ^ s).eval Complex.I =
                (Polynomial.derivative^[r] (F z)).eval Complex.I := by
              symm
              rw [Polynomial.eval_eq_sum_range' (n := M - r + 1)]
              · rw [eval_finset_sum]
                refine Finset.sum_congr rfl fun s hs => ?_
                have hsle : s ≤ M - r := by simp only [Finset.mem_range] at hs; omega
                rw [Polynomial.coeff_iterate_derivative, hF_coeff]
                have hsr : s + r ≤ M := by omega
                simp only [hsr, ↓reduceIte, b, hsle, Polynomial.eval_mul, Polynomial.eval_C,
                  Polynomial.eval_pow, Polynomial.eval_X, sliceShiftPoly_eval, add_zero]
                ring
              · have hdegG : (Polynomial.derivative^[r] (F z)).natDegree ≤ M - r :=
                  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun s hs => by
                    rw [Polynomial.coeff_iterate_derivative, hF_coeff]
                    have hgt : ¬ s + r ≤ M := by omega
                    simp [hgt]
                omega
            rw [heval] at hI
            exact (hG1_no z hz).2 Complex.I (by simp) hI
          · simp only [b, Nat.zero_le, ↓reduceIte, zero_add, Nat.descFactorial_self, hdr]
            exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)))
              (sliceShiftPoly_ne_zero_of_sum_pos d μ B (k + 1) z hk1_pos)
        rw [hb0] at hb0_ne
        exact (mul_ne_zero_iff.mp hb0_ne).2
      · right
        have hk_pos : 0 < ∑ T_B ∈ B.powersetCard k, sliceMass d μ B T_B := by linarith
        have hM_ge_r1 : r + 1 ≤ M := Finset.le_max' S_mass (r + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            by rwa [show d - (r + 1) = k by omega]⟩)
        have hG2_no : ∀ w, (∀ i, 0 < (w i).im) →
            (Polynomial.derivative^[r + 1] (F w) ≠ 0) ∧
            (∀ y : ℂ, 0 < y.im → (Polynomial.derivative^[r + 1] (F w)).eval y ≠ 0) := by
          intro w hw
          obtain ⟨hFne, hFdeg⟩ := hF_deg w hw
          exact iterate_deriv_uhp_no_zero (r + 1) (F w) hFne (le_trans hM_ge_r1 hFdeg) fun y hy => by
            rw [hF_eval]; exact hSR.2 _ fun j => by split_ifs; exact hw j; exact hy
        obtain ⟨δ, hδ, hδ_uhp⟩ := exists_pos_delta_uhp z hz
        let b : ℕ → Polynomial ℂ := fun s =>
          if s ≤ M - (r + 1) then
            Polynomial.C ((Nat.descFactorial (s + (r + 1)) (r + 1) : ℕ) : ℂ) *
              sliceShiftPoly d μ B (d - (s + (r + 1))) z
          else 0
        have hb0 : (b 0).eval 0 = (Nat.factorial (r + 1) : ℂ) * slicePoly d μ B k z := by
          dsimp only [b]
          rw [ite_eq_left_iff.mpr (fun h => (h (Nat.zero_le _)).elim), zero_add,
            Nat.descFactorial_self, show d - (r + 1) = k by omega]
          simp [sliceShiftPoly_eval]
        have hb0_ne : (b 0).eval 0 ≠ 0 := by
          apply poly_family_eval_zero_ne_zero (M := M - (r + 1)) b δ hδ
          · intro t ht y hy
            have heval : (∑ s ∈ Finset.range (M - (r + 1) + 1), Polynomial.C ((b s).eval t) * Polynomial.X ^ s).eval y =
                (Polynomial.derivative^[r + 1] (F (fun j => z j + t))).eval y := by
              symm
              rw [Polynomial.eval_eq_sum_range' (n := M - (r + 1) + 1)]
              · rw [eval_finset_sum]
                refine Finset.sum_congr rfl fun s hs => ?_
                have hsle : s ≤ M - (r + 1) := by simp only [Finset.mem_range] at hs; omega
                rw [Polynomial.coeff_iterate_derivative, hF_coeff]
                have hsr : s + (r + 1) ≤ M := by omega
                simp only [hsr, ↓reduceIte, b, hsle, Polynomial.eval_mul, Polynomial.eval_C,
                  Polynomial.eval_pow, Polynomial.eval_X, sliceShiftPoly_eval]
                ring
              · have hdegG : (Polynomial.derivative^[r + 1] (F (fun j => z j + t))).natDegree ≤ M - (r + 1) :=
                  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun s hs => by
                    rw [Polynomial.coeff_iterate_derivative, hF_coeff]
                    have hgt : ¬ s + (r + 1) ≤ M := by omega
                    simp [hgt]
                omega
            rw [heval]
            exact (hG2_no (fun j => z j + t) (hδ_uhp t ht)).2 y hy
          · intro h0
            have hI := congrArg (fun p : Polynomial ℂ => p.eval Complex.I) h0
            rw [Polynomial.eval_zero] at hI
            have heval : (∑ s ∈ Finset.range (M - (r + 1) + 1), Polynomial.C ((b s).eval 0) * Polynomial.X ^ s).eval Complex.I =
                (Polynomial.derivative^[r + 1] (F z)).eval Complex.I := by
              symm
              rw [Polynomial.eval_eq_sum_range' (n := M - (r + 1) + 1)]
              · rw [eval_finset_sum]
                refine Finset.sum_congr rfl fun s hs => ?_
                have hsle : s ≤ M - (r + 1) := by simp only [Finset.mem_range] at hs; omega
                rw [Polynomial.coeff_iterate_derivative, hF_coeff]
                have hsr : s + (r + 1) ≤ M := by omega
                simp only [hsr, ↓reduceIte, b, hsle, Polynomial.eval_mul, Polynomial.eval_C,
                  Polynomial.eval_pow, Polynomial.eval_X, sliceShiftPoly_eval, add_zero]
                ring
              · have hdegG : (Polynomial.derivative^[r + 1] (F z)).natDegree ≤ M - (r + 1) :=
                  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun s hs => by
                    rw [Polynomial.coeff_iterate_derivative, hF_coeff]
                    have hgt : ¬ s + (r + 1) ≤ M := by omega
                    simp [hgt]
                omega
            rw [heval] at hI
            exact (hG2_no z hz).2 Complex.I (by simp) hI
          · simp only [b, Nat.zero_le, ↓reduceIte, zero_add, Nat.descFactorial_self,
              show d - (r + 1) = k by omega]
            exact mul_ne_zero
              (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r + 1))))
              (sliceShiftPoly_ne_zero_of_sum_pos d μ B k z hk_pos)
        rw [hb0] at hb0_ne
        exact (mul_ne_zero_iff.mp hb0_ne).2
    -- Step 5: Invert `G₁(y)` via `y = -1/u`: `H(u) = u^{k + 1} * G₁(-1/u)` has no roots in `ℍ`
    -- and `k ≤ H.natDegree`!
    let H : Polynomial ℂ :=
      ∑ s ∈ Finset.range (M - r + 1),
        Polynomial.C ((-1 : ℂ) ^ s * ((Nat.descFactorial (s + r) r : ℕ) : ℂ) *
          slicePoly d μ B (k + 1 - s) z) * Polynomial.X ^ (k + 1 - s)
    have hH_eval : ∀ u : ℂ, u ≠ 0 → H.eval u = u ^ (k + 1) * (Polynomial.derivative^[r] (F z)).eval (-u⁻¹) := by
      intro u hu
      have hdegG : (Polynomial.derivative^[r] (F z)).natDegree ≤ M - r :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun s hs => by
          rw [Polynomial.coeff_iterate_derivative, hF_coeff]
          have hgt : ¬ s + r ≤ M := by omega
          simp [hgt]
      rw [Polynomial.eval_eq_sum_range' (p := Polynomial.derivative^[r] (F z)) (n := M - r + 1) (by omega)]
      rw [Finset.mul_sum, eval_finset_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsle : s ≤ M - r := by simp only [Finset.mem_range] at hs; omega
      have hsk : s ≤ k + 1 := by omega
      rw [Polynomial.coeff_iterate_derivative, hF_coeff]
      have hsr : s + r ≤ M := by omega
      simp only [hsr, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, show d - (s + r) = k + 1 - s by omega]
      have hpow : (-u⁻¹) ^ s = (-1 : ℂ) ^ s * (u ^ s)⁻¹ := by
        rw [neg_eq_neg_one_mul, mul_pow, inv_pow]
      rw [hpow]
      have hu_pow : u ^ (k + 1) = u ^ (k + 1 - s) * u ^ s := by
        rw [← pow_add, Nat.sub_add_cancel hsk]
      rw [hu_pow]
      have hne_p : u ^ s ≠ 0 := pow_ne_zero s hu
      rw [nsmul_eq_mul]
      field_simp [hne_p]
    have hH_no : ∀ u : ℂ, 0 < u.im → H.eval u ≠ 0 := by
      intro u hu
      have hu_ne : u ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at hu; linarith
      rw [hH_eval u hu_ne]
      have hwinv_im : 0 < (-u⁻¹).im := by
        rw [Complex.neg_im, Complex.inv_im]
        simp only [neg_div, neg_neg]
        exact div_pos hu (Complex.normSq_pos.mpr hu_ne)
      exact mul_ne_zero (pow_ne_zero (k + 1) hu_ne) ((hG1_no z hz).2 (-u⁻¹) hwinv_im)
    have hH_coeff : ∀ m, H.coeff m =
        if k + 1 - (M - r) ≤ m ∧ m ≤ k + 1 then
          (-1 : ℂ) ^ (k + 1 - m) * ((Nat.descFactorial (k + 1 - m + r) r : ℕ) : ℂ) *
            slicePoly d μ B m z
        else 0 := by
      intro m
      change (Polynomial.lcoeff ℂ m) H = _
      simp only [H, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      by_cases hm : k + 1 - (M - r) ≤ m ∧ m ≤ k + 1
      · rw [if_pos hm]
        rw [Finset.sum_eq_single (k + 1 - m)]
        · have hsub : k + 1 - (k + 1 - m) = m := by omega
          simp [hsub]
        · intro s hs hne
          have hsle : s ≤ M - r := by simp only [Finset.mem_range] at hs; omega
          have hne' : m ≠ k + 1 - s := by omega
          simp [hne']
        · intro hnot
          exfalso; apply hnot
          exact Finset.mem_range.mpr (by omega)
      · rw [if_neg hm]
        apply Finset.sum_eq_zero
        intro s hs
        have hsle : s ≤ M - r := by simp only [Finset.mem_range] at hs; omega
        have hne' : m ≠ k + 1 - s := by omega
        simp [hne']
    have hH_deg : H ≠ 0 ∧ k ≤ H.natDegree := by
      rcases hnot_both_zero with hk1 | hk0
      · have hc : H.coeff (k + 1) ≠ 0 := by
          rw [hH_coeff, if_pos ⟨by omega, le_rfl⟩, Nat.sub_self, pow_zero, one_mul, zero_add,
            Nat.descFactorial_self]
          exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)) hk1
        exact ⟨fun h0 => hc (by rw [h0, Polynomial.coeff_zero]),
          le_trans (Nat.le_succ k) (Polynomial.le_natDegree_of_ne_zero hc)⟩
      · have hMr1 : 1 ≤ M - r := by
          have hk_pos : 0 < ∑ T_B ∈ B.powersetCard k, sliceMass d μ B T_B := by
            by_contra hle; push Not at hle
            have h0k : 0 ≤ ∑ T_B ∈ B.powersetCard k, sliceMass d μ B T_B :=
              Finset.sum_nonneg fun T_B _ => sliceMass_nonneg hSR B T_B
            have hsum0 : ∑ T_B ∈ B.powersetCard k, sliceMass d μ B T_B = 0 := le_antisymm hle h0k
            have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun T_B _ => sliceMass_nonneg hSR B T_B)).mp hsum0
            apply hk0; unfold slicePoly; apply Finset.sum_eq_zero
            intro T_B hTB; rw [hall0 T_B hTB, Complex.ofReal_zero, zero_mul]
          have hle := Finset.le_max' S_mass (r + 1)
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
              by rwa [show d - (r + 1) = k by omega]⟩)
          omega
        have hc : H.coeff k ≠ 0 := by
          rw [hH_coeff, if_pos ⟨by omega, Nat.le_succ k⟩, show k + 1 - k = 1 by omega, pow_one]
          have hdp : 0 < Nat.descFactorial (1 + r) r := Nat.descFactorial_pos.mpr (by omega)
          exact mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (ne_of_gt hdp))) hk0
        exact ⟨fun h0 => hc (by rw [h0, Polynomial.coeff_zero]),
          Polynomial.le_natDegree_of_ne_zero hc⟩
    -- Step 6: Differentiate `H` `k` times and evaluate at `u = -1/h ∈ ℍ`!
    have hHk_no := (iterate_deriv_uhp_no_zero k H hH_deg.1 hH_deg.2 hH_no).2
    have hh_ne : h ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at hh; linarith
    have hu_im : 0 < (-h⁻¹).im := by
      rw [Complex.neg_im, Complex.inv_im]
      simp only [neg_div, neg_neg]
      exact div_pos hh (Complex.normSq_pos.mpr hh_ne)
    have hne_eval := hHk_no (-h⁻¹) hu_im
    -- Compute `(derivative^[k] H).eval (-h⁻¹)` explicitly:
    have hHk_deg : (Polynomial.derivative^[k] H).natDegree ≤ 1 := by
      have hH_le : H.natDegree ≤ k + 1 :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
          rw [hH_coeff, if_neg (by omega)]
      have := Polynomial.natDegree_iterate_derivative H k
      omega
    have hHk_eval : (Polynomial.derivative^[k] H).eval (-h⁻¹) =
        -(((Nat.factorial k : ℂ) * (Nat.factorial r : ℂ)) * h⁻¹) *
          (((d - k : ℕ) : ℂ) * slicePoly d μ B k z * h +
            ((k + 1 : ℕ) : ℂ) * slicePoly d μ B (k + 1) z) := by
      rw [Polynomial.eval_eq_sum_range' (n := 2) (by omega), Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, mul_one, pow_one, Polynomial.coeff_iterate_derivative, zero_add,
        Nat.descFactorial_self, hH_coeff]
      have hc_k1 : (k + 1 - (M - r) ≤ 1 + k ∧ 1 + k ≤ k + 1) := ⟨by omega, by omega⟩
      rw [if_pos hc_k1, show k + 1 - (1 + k) = 0 by omega, pow_zero, one_mul, zero_add,
        Nat.descFactorial_self, show 1 + k = k + 1 by omega]
      have hdesc_k1 : (Nat.descFactorial (k + 1) k : ℕ) = (k + 1) * Nat.factorial k := by
        have := Nat.descFactorial_eq_factorial_mul_choose (k + 1) k
        rw [Nat.choose_succ_self_right] at this
        rw [this]; ring
      rw [hdesc_k1]
      by_cases hMr1 : 1 ≤ M - r
      · have hc_k : (k + 1 - (M - r) ≤ k ∧ k ≤ k + 1) := ⟨by omega, Nat.le_succ k⟩
        rw [if_pos hc_k, show k + 1 - k = 1 by omega, pow_one]
        have hdesc_r1 : (Nat.descFactorial (1 + r) r : ℕ) = (d - k) * Nat.factorial r := by
          have := Nat.descFactorial_eq_factorial_mul_choose (r + 1) r
          rw [Nat.choose_succ_self_right] at this
          rw [show 1 + r = r + 1 by omega, this, hr1]; ring
        rw [hdesc_r1]
        push_cast
        field_simp [hh_ne]
        ring
      · -- `M = r`, so `slicePoly k z = 0`!
        have hMr0 : M = r := by omega
        have hpk0 : slicePoly d μ B k z = 0 := by
          have := habove_zero (r + 1) (by omega) (by omega) z
          simpa [show d - (r + 1) = k by omega] using this
        have hc_k_false : ¬ (k + 1 - (M - r) ≤ k ∧ k ≤ k + 1) := by omega
        rw [if_neg hc_k_false, hpk0]
        push_cast
        field_simp [hh_ne]
        ring
    rw [hHk_eval] at hne_eval
    exact (mul_ne_zero_iff.mp hne_eval).2

/-! ## Part 5: Pure SR `HasCNA1`, Truncation Monotonicity, Single-Slice Stability, & Fiber Domination -/

/-- Convert a subset measure `μ : Finset (Fin N) → ℝ` of degree `d` to a Boolean measure on
`Fin N → Bool`. -/
def subsetToBool {N : ℕ} (d : ℕ) (μ : Finset (Fin N) → ℝ) (ω : Fin N → Bool) : ℝ :=
  let S := Finset.univ.filter fun i => ω i = true
  if S.card = d then μ S else 0

lemma subsetToBool_nonneg {N d : ℕ} {μ : Finset (Fin N) → ℝ} (hSR : IsHomogeneousSR d μ)
    (ω : Fin N → Bool) : 0 ≤ subsetToBool d μ ω := by
  unfold subsetToBool
  dsimp only
  split_ifs with h
  · exact hSR.1 _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h⟩)
  · exact le_rfl

/-- **Classical Feder–Mihail (`HasCNA1`) for ALL Homogeneous Strongly Rayleigh Measures**:
Direct 15-line wrapper around `stronglyRayleigh_cna` (already proved in `RealStablePolyaSchur.lean`). -/
theorem homogeneousSR_cna1 {N d : ℕ} {μ : Finset (Fin N) → ℝ} (hSR : IsHomogeneousSR d μ) :
    HasCNA1 (subsetToBool d μ) := by
  intro e g hg_inc hg_dep
  -- Lift `g` and `ind e` to `Counts N → ℝ` via `x ↦ (fun i => decide (0 < x i))`.
  let toBool : Counts N → (Fin N → Bool) := fun x i => decide (0 < x i)
  let f_c : Counts N → ℝ := fun x => if 0 < x e then 1 else 0
  let g_c : Counts N → ℝ := fun x => g (toBool x)
  have hf_loc : localTest ({e} : Finset (Fin N)) f_c := by
    refine ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩
    · have h : x e ≤ y e := hxy e
      simp only [f_c]; split_ifs with h1 h2
      · exact le_rfl
      · exfalso; omega
      · norm_num
      · exact le_rfl
    · have h := hxy e (Finset.mem_singleton_self e)
      simp only [f_c, h]
  have hg_loc : localTest (Finset.univ.erase e) g_c := by
    refine ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩
    · apply hg_inc
      intro i
      have hle : x i ≤ y i := hxy i
      simp only [toBool]
      cases h1 : decide (0 < x i) <;> cases h2 : decide (0 < y i) <;> simp_all
    · apply hg_dep
      intro i hi
      simp only [toBool, hxy i hi]
  have hcna := stronglyRayleigh_cna d μ hSR ∅ (fun _ => 1) (fun _ => zero_le_one)
    {e} (Finset.univ.erase e) (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase e _))
    f_c g_c hf_loc hg_loc
  have hsum_eq : ∀ (φ : (Fin N → Bool) → ℝ),
      ∑ x ∈ validCounts d N, srCountLaw d μ ∅ (fun _ => 1) x * φ (toBool x) =
        ∑ ω : Fin N → Bool, subsetToBool d μ ω * φ ω := by
    intro φ
    unfold srCountLaw subsetToBool
    simp only [Finset.empty_subset, true_and, Finset.prod_const_one, mul_one]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hlhs : ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
          ∑ x ∈ validCounts d N, (if setInd S = x then μ S else 0) * φ (toBool x) =
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
          μ S * φ (fun i => decide (i ∈ S)) := by
      refine Finset.sum_congr rfl fun S hS => ?_
      have hSc : S.card = d := (Finset.mem_powersetCard.mp hS).2
      have hmem : setInd S ∈ validCounts d N := by
        rw [mem_validCounts]
        unfold setInd
        simp [hSc]
      rw [Finset.sum_eq_single (setInd S)]
      · simp only [↓reduceIte]
        congr 2
        funext i
        by_cases hi : i ∈ S <;> simp [toBool, setInd, hi]
      · intro x _ hne; simp [Ne.symm hne]
      · intro hnot; exact (hnot hmem).elim
    rw [hlhs]
    -- RHS: filter `ω` to `(univ.filter (fun i => ω i = true)).card = d`, biject with `powersetCard d univ`.
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ω : Fin N → Bool => (Finset.univ.filter fun i => ω i = true).card = d)]
    have hz : ∑ ω ∈ Finset.univ.filter
          (fun ω : Fin N → Bool => ¬ (Finset.univ.filter fun i => ω i = true).card = d),
        (if (Finset.univ.filter fun i => ω i = true).card = d then μ (Finset.univ.filter fun i => ω i = true) else 0) *
          φ ω = 0 := by
      apply Finset.sum_eq_zero
      intro ω hω
      have hne := (Finset.mem_filter.mp hω).2
      simp [hne]
    rw [hz, add_zero]
    symm
    refine Finset.sum_bij (fun ω _ => Finset.univ.filter fun i => ω i = true) ?_ ?_ ?_ ?_
    · intro ω hω
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hω).2⟩
    · intro ω₁ _ ω₂ _ heq
      funext i
      have h := Finset.ext_iff.mp heq i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      cases h1 : ω₁ i <;> cases h2 : ω₂ i <;> simp_all
    · intro S hS
      refine ⟨fun i => decide (i ∈ S), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        have hfilt : Finset.univ.filter (fun i => i ∈ S) = S := by ext i; simp
        rw [hfilt]
        exact (Finset.mem_powersetCard.mp hS).2
      · ext i; simp
    · intro ω hω
      have hcard : (Finset.univ.filter fun i => ω i = true).card = d := (Finset.mem_filter.mp hω).2
      simp only [hcard, ↓reduceIte]
      congr 2
      funext i
      simp
  -- Translate `hcna : negCovCounts d ... f_c g_c` into `covB (subsetToBool d μ) (ind e) g ≤ 0`!
  unfold negCovCounts at hcna
  unfold covB totalMass
  have h1 := hsum_eq (fun _ => 1)
  have h2 := hsum_eq (fun ω => (if ω e = true then (1 : ℝ) else 0) * g ω)
  have h3 := hsum_eq (fun ω => if ω e = true then (1 : ℝ) else 0)
  have h4 := hsum_eq g
  simp only [mul_one] at h1
  have hf_eq : ∀ x, f_c x = if toBool x e = true then (1 : ℝ) else 0 := by
    intro x; simp [f_c, toBool]
  simp only [hf_eq, g_c] at hcna
  rw [h1, h2, h3, h4] at hcna
  have hind : ∀ ω : Fin N → Bool, (if ω e = true then (1 : ℝ) else 0) = ind e ω := by
    intro ω; simp [ind]
  simp only [hind, ← mul_assoc] at hcna
  linarith

/-- **Pure SR Truncation Monotonicity (`homogeneousSR_truncation_mono`)**:
For EVERY homogeneous Strongly Rayleigh measure `μ` of degree `d`, every block `B`, every `k < d`,
and every increasing function `g` supported on `B`:
`total(slice (k + 1)) * moment(slice k, g) ≤ total(slice k) * moment(slice (k + 1), g)`. -/
theorem homogeneousSR_truncation_mono {N d : ℕ} {μ : Finset (Fin N) → ℝ}
    (hSR : IsHomogeneousSR d μ) (B : Finset (Fin N)) (k : ℕ) (hk : k < d)
    (g : (Fin N → Bool) → ℝ)
    (hg_inc : ∀ ω₁ ω₂, (∀ i, ω₁ i ≤ ω₂ i) → g ω₁ ≤ g ω₂)
    (hg_dep : ∀ ω₁ ω₂, (∀ i ∈ B, ω₁ i = ω₂ i) → g ω₁ = g ω₂) :
    (∑ T_B ∈ B.powersetCard (k + 1), sliceMass d μ B T_B) *
      (∑ T_B ∈ B.powersetCard k, sliceMass d μ B T_B * g (fun i => decide (i ∈ T_B))) ≤
    (∑ T_B ∈ B.powersetCard k, sliceMass d μ B T_B) *
      (∑ T_B ∈ B.powersetCard (k + 1), sliceMass d μ B T_B * g (fun i => decide (i ∈ T_B))) := by
  have h0k : 0 ≤ ∑ T_B ∈ B.powersetCard k, sliceMass d μ B T_B :=
    Finset.sum_nonneg fun T_B _ => sliceMass_nonneg hSR B T_B
  have h0k1 : 0 ≤ ∑ T_B ∈ B.powersetCard (k + 1), sliceMass d μ B T_B :=
    Finset.sum_nonneg fun T_B _ => sliceMass_nonneg hSR B T_B
  by_cases hpos : 0 < (∑ T_B ∈ B.powersetCard k, sliceMass d μ B T_B) +
      (∑ T_B ∈ B.powersetCard (k + 1), sliceMass d μ B T_B)
  · have hSR' := truncationPair_isHomogeneousSR hSR B k hk hpos
    have hcna1 := homogeneousSR_cna1 hSR' (Fin.last N)
      (fun ω' => g (fun i => ω' (Fin.castSucc i)))
      (fun ω₁ ω₂ hle => hg_inc _ _ fun i => hle (Fin.castSucc i))
      (fun ω₁ ω₂ heq => hg_dep _ _ fun i _ =>
        heq (Fin.castSucc i) (Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, Finset.mem_univ _⟩))
    -- Expand `covB (subsetToBool (k + 1) (truncPairMeasure d μ B k)) (ind (Fin.last N)) g' ≤ 0`!
    set ν := subsetToBool (k + 1) (truncPairMeasure d μ B k)
    set g' : (Fin (N + 1) → Bool) → ℝ := fun ω' => g (fun i => ω' (Fin.castSucc i))
    have hsum_split : ∀ (φ : (Fin (N + 1) → Bool) → ℝ),
        (∑ ω', ν ω' * φ ω') =
          ((d - k : ℕ) : ℝ) * (∑ T_B ∈ B.powersetCard k, sliceMass d μ B T_B *
            φ (Fin.snoc (fun i => decide (i ∈ T_B)) true)) +
          ((k + 1 : ℕ) : ℝ) * (∑ T_B ∈ B.powersetCard (k + 1), sliceMass d μ B T_B *
            φ (Fin.snoc (fun i => decide (i ∈ T_B)) false)) := by
      intro φ
      -- Split `ω'` by `ω' (Fin.last N) = true` vs `false`.
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun ω' : Fin (N + 1) → Bool => ω' (Fin.last N) = true)]
      congr 1
      · -- `ω' (Fin.last N) = true`
        rw [Finset.mul_sum]
        have hzero : ∀ ω' ∈ Finset.univ.filter (fun ω' : Fin (N + 1) → Bool => ω' (Fin.last N) = true),
            ¬ (baseSubset (Finset.univ.filter fun i => ω' i = true) ⊆ B ∧
              (baseSubset (Finset.univ.filter fun i => ω' i = true)).card = k) →
            ν ω' * φ ω' = 0 := by
          intro ω' hω' hnot
          have hlast : Fin.last N ∈ Finset.univ.filter fun i => ω' i = true := by
            simp [(Finset.mem_filter.mp hω').2]
          simp only [ν, subsetToBool, truncPairMeasure, hlast, ↓reduceIte]
          split_ifs with h1 h2 h3
          · exfalso; exact hnot ⟨h2, h3⟩
          · simp
          · simp
          · simp
        rw [← Finset.sum_filter_add_sum_filter_not _ (fun ω' =>
          baseSubset (Finset.univ.filter fun i => ω' i = true) ⊆ B ∧
          (baseSubset (Finset.univ.filter fun i => ω' i = true)).card = k)]
        rw [Finset.sum_eq_zero (fun ω' hω' => hzero ω' (Finset.mem_filter.mp hω').1
          (Finset.mem_filter.mp hω').2), add_zero]
        refine Finset.sum_bij (fun ω' _ => baseSubset (Finset.univ.filter fun i => ω' i = true))
          ?_ ?_ ?_ ?_
        · intro ω' hω'
          have h2 := (Finset.mem_filter.mp hω').2
          exact Finset.mem_powersetCard.mpr h2
        · intro ω₁ hω₁ ω₂ hω₂ heq
          have hlast₁ : ω₁ (Fin.last N) = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hω₁).1).2
          have hlast₂ : ω₂ (Fin.last N) = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hω₂).1).2
          funext x
          refine Fin.lastCases ?_ ?_ x
          · rw [hlast₁, hlast₂]
          · intro i
            have h := Finset.ext_iff.mp heq i
            simp only [baseSubset, Finset.mem_filter, Finset.mem_univ, true_and] at h
            cases h1 : ω₁ (Fin.castSucc i) <;> cases h2 : ω₂ (Fin.castSucc i) <;> simp_all
        · intro T_B hTB
          rw [Finset.mem_powersetCard] at hTB
          refine ⟨Fin.snoc (α := fun _ => Bool) (fun i => decide (i ∈ T_B)) true, ?_, ?_⟩
          · have hbase : baseSubset (Finset.univ.filter fun x =>
                Fin.snoc (α := fun _ => Bool) (fun i => decide (i ∈ T_B)) true x = true) = T_B := by
              ext i; simp [baseSubset]
            simp [hbase, hTB.1, hTB.2]
          · ext i; simp [baseSubset]
        · intro ω' hω'
          have hlast : ω' (Fin.last N) = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hω').1).2
          have h2 := (Finset.mem_filter.mp hω').2
          have hlast_mem : Fin.last N ∈ Finset.univ.filter fun i => ω' i = true := by simp [hlast]
          have hcard : (Finset.univ.filter fun i => ω' i = true).card = k + 1 := by
            have himg : (baseSubset (Finset.univ.filter fun i => ω' i = true)).image Fin.castSucc =
                (Finset.univ.filter fun i => ω' i = true).erase (Fin.last N) := by
              ext x; refine Fin.lastCases ?_ ?_ x
              · simp [Fin.castSucc_ne_last]
              · intro i; simp [baseSubset, Fin.castSucc_inj, Fin.castSucc_ne_last]
            have h1' := Finset.card_image_of_injective
              (baseSubset (Finset.univ.filter fun i => ω' i = true)) (Fin.castSucc_injective N)
            rw [himg, Finset.card_erase_of_mem hlast_mem] at h1'
            have hpos_c : 1 ≤ (Finset.univ.filter fun i => ω' i = true).card :=
              Finset.card_pos.mpr ⟨Fin.last N, hlast_mem⟩
            omega
          have hsnoc : Fin.snoc (fun i => decide (i ∈ baseSubset (Finset.univ.filter fun x => ω' x = true))) true = ω' := by
            funext x; refine Fin.lastCases ?_ ?_ x
            · simp [hlast]
            · intro i; simp [baseSubset]
          simp only [ν, subsetToBool, truncPairMeasure, hcard, h2.1, h2.2, hlast_mem, ↓reduceIte,
            hsnoc]
          ring
      · -- `ω' (Fin.last N) = false`
        rw [Finset.mul_sum]
        have hzero : ∀ ω' ∈ Finset.univ.filter (fun ω' : Fin (N + 1) → Bool => ¬ ω' (Fin.last N) = true),
            ¬ (baseSubset (Finset.univ.filter fun i => ω' i = true) ⊆ B ∧
              (baseSubset (Finset.univ.filter fun i => ω' i = true)).card = k + 1) →
            ν ω' * φ ω' = 0 := by
          intro ω' hω' hnot
          have hlast : Fin.last N ∉ Finset.univ.filter fun i => ω' i = true := by
            simp [(Finset.mem_filter.mp hω').2]
          simp only [ν, subsetToBool, truncPairMeasure, hlast, ↓reduceIte]
          split_ifs with h1 h2 h3
          · exfalso; exact hnot ⟨h2, h3⟩
          · simp
          · simp
          · simp
        rw [← Finset.sum_filter_add_sum_filter_not _ (fun ω' =>
          baseSubset (Finset.univ.filter fun i => ω' i = true) ⊆ B ∧
          (baseSubset (Finset.univ.filter fun i => ω' i = true)).card = k + 1)]
        rw [Finset.sum_eq_zero (fun ω' hω' => hzero ω' (Finset.mem_filter.mp hω').1
          (Finset.mem_filter.mp hω').2), add_zero]
        refine Finset.sum_bij (fun ω' _ => baseSubset (Finset.univ.filter fun i => ω' i = true))
          ?_ ?_ ?_ ?_
        · intro ω' hω'
          exact Finset.mem_powersetCard.mpr (Finset.mem_filter.mp hω').2
        · intro ω₁ hω₁ ω₂ hω₂ heq
          have hlast₁ : ω₁ (Fin.last N) = false := by
            have := (Finset.mem_filter.mp (Finset.mem_filter.mp hω₁).1).2
            cases h : ω₁ (Fin.last N) <;> simp_all
          have hlast₂ : ω₂ (Fin.last N) = false := by
            have := (Finset.mem_filter.mp (Finset.mem_filter.mp hω₂).1).2
            cases h : ω₂ (Fin.last N) <;> simp_all
          funext x; refine Fin.lastCases ?_ ?_ x
          · rw [hlast₁, hlast₂]
          · intro i
            have h := Finset.ext_iff.mp heq i
            simp only [baseSubset, Finset.mem_filter, Finset.mem_univ, true_and] at h
            cases h1 : ω₁ (Fin.castSucc i) <;> cases h2 : ω₂ (Fin.castSucc i) <;> simp_all
        · intro T_B hTB
          rw [Finset.mem_powersetCard] at hTB
          refine ⟨Fin.snoc (α := fun _ => Bool) (fun i => decide (i ∈ T_B)) false, ?_, ?_⟩
          · have hbase : baseSubset (Finset.univ.filter fun x =>
                Fin.snoc (α := fun _ => Bool) (fun i => decide (i ∈ T_B)) false x = true) = T_B := by
              ext i; simp [baseSubset]
            simp [hbase, hTB.1, hTB.2]
          · ext i; simp [baseSubset]
        · intro ω' hω'
          have hlast : ω' (Fin.last N) = false := by
            have := (Finset.mem_filter.mp (Finset.mem_filter.mp hω').1).2
            cases h : ω' (Fin.last N) <;> simp_all
          have h2 := (Finset.mem_filter.mp hω').2
          have hlast_mem : Fin.last N ∉ Finset.univ.filter fun i => ω' i = true := by simp [hlast]
          have hcard : (Finset.univ.filter fun i => ω' i = true).card = k + 1 := by
            have himg : (baseSubset (Finset.univ.filter fun i => ω' i = true)).image Fin.castSucc =
                Finset.univ.filter fun i => ω' i = true := by
              ext x; refine Fin.lastCases ?_ ?_ x
              · simp [Fin.castSucc_ne_last, hlast]
              · intro i; simp [baseSubset, Fin.castSucc_inj]
            have h1' := Finset.card_image_of_injective
              (baseSubset (Finset.univ.filter fun i => ω' i = true)) (Fin.castSucc_injective N)
            rw [himg] at h1'; rw [h1', h2.2]
          have hsnoc : Fin.snoc (fun i => decide (i ∈ baseSubset (Finset.univ.filter fun x => ω' x = true))) false = ω' := by
            funext x; refine Fin.lastCases ?_ ?_ x
            · simp [hlast]
            · intro i; simp [baseSubset]
          simp only [ν, subsetToBool, truncPairMeasure, hcard, h2.1, h2.2, hlast_mem, ↓reduceIte,
            hsnoc]
          ring
    -- Plug `hsum_split` into `hcna1 : covB ν (ind (Fin.last N)) g' ≤ 0`!
    unfold covB totalMass at hcna1
    have s1 := hsum_split (fun _ => 1)
    have s2 := hsum_split (fun ω' => ind (Fin.last N) ω' * g' ω')
    have s3 := hsum_split (ind (Fin.last N))
    have s4 := hsum_split g'
    simp only [mul_one, ind, Fin.snoc_last, ↓reduceIte, Bool.false_eq_true, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, one_mul, g', Fin.snoc_castSucc] at s1 s2 s3 s4
    simp only [ind, g', mul_assoc] at hcna1
    rw [s1, s2, s3, s4] at hcna1
    have hc_pos : (0 : ℝ) < ((d - k : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      have hdk : 0 < d - k := by omega
      positivity
    have hfactor :
        (((d - k : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
          ((∑ T_B ∈ B.powersetCard (k + 1), sliceMass d μ B T_B) *
            (∑ T_B ∈ B.powersetCard k, sliceMass d μ B T_B * g (fun i => decide (i ∈ T_B))) -
          (∑ T_B ∈ B.powersetCard k, sliceMass d μ B T_B) *
            (∑ T_B ∈ B.powersetCard (k + 1), sliceMass d μ B T_B * g (fun i => decide (i ∈ T_B)))) ≤ 0 := by
      linarith
    have hnonpos := nonpos_of_mul_nonpos_right hfactor hc_pos
    linarith
  · -- Both slices have zero total mass!
    have hzk : ∑ T_B ∈ B.powersetCard k, sliceMass d μ B T_B = 0 := by linarith
    have hzk1 : ∑ T_B ∈ B.powersetCard (k + 1), sliceMass d μ B T_B = 0 := by linarith
    rw [hzk, hzk1, zero_mul, zero_mul]

/-- **Single-Slice Stability (`homogeneousSR_slice_isHomogeneousSR`)**:
For any homogeneous Strongly Rayleigh measure `μ` of degree `d`, any block `B`, and any `k ≤ d`
with positive `k`-slice mass, the `k`-slice measure `T_B ↦ if T_B ⊆ B then sliceMass d μ B T_B else 0`
is `IsHomogeneousSR k` on `Fin N`! -/
theorem homogeneousSR_slice_isHomogeneousSR {N d : ℕ} {μ : Finset (Fin N) → ℝ}
    (hSR : IsHomogeneousSR d μ) (B : Finset (Fin N)) (k : ℕ) (hk : k ≤ d)
    (hpos : 0 < ∑ T_B ∈ B.powersetCard k, sliceMass d μ B T_B) :
    IsHomogeneousSR k (fun T_B => if T_B ⊆ B then sliceMass d μ B T_B else 0) := by
  refine ⟨fun T_B _ => by dsimp only; split_ifs; exact sliceMass_nonneg hSR B T_B; exact le_rfl, ?_⟩
  intro z hz
  -- Notice `srPoly k (fun T_B => if T_B ⊆ B then sliceMass d μ B T_B else 0) z = slicePoly d μ B k z`!
  have heq_poly : srPoly k (fun T_B => if T_B ⊆ B then sliceMass d μ B T_B else 0) z =
      slicePoly d μ B k z := by
    unfold srPoly slicePoly
    rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset (Fin N)).powersetCard k)
      (fun T_B => T_B ⊆ B)]
    have hz0 : ∑ T_B ∈ ((Finset.univ : Finset (Fin N)).powersetCard k).filter (fun T_B => ¬ T_B ⊆ B),
        ((if T_B ⊆ B then sliceMass d μ B T_B else 0 : ℝ) : ℂ) * ∏ i ∈ T_B, z i = 0 := by
      apply Finset.sum_eq_zero
      intro T_B hTB
      have hnot := (Finset.mem_filter.mp hTB).2
      simp [hnot]
    rw [hz0, add_zero]
    have hfilt : ((Finset.univ : Finset (Fin N)).powersetCard k).filter (fun T_B => T_B ⊆ B) =
        B.powersetCard k := by
      ext T_B; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      tauto
    rw [hfilt]
    refine Finset.sum_congr rfl fun T_B hTB => ?_
    have hsub : T_B ⊆ B := (Finset.mem_powersetCard.mp hTB).1
    simp [hsub]
  rw [heq_poly]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · -- `k = 0`: `slicePoly d μ B 0 z = sliceMass d μ B ∅ > 0`!
    have h0 : slicePoly d μ B 0 z = ((∑ T_B ∈ B.powersetCard 0, sliceMass d μ B T_B : ℝ) : ℂ) := by
      simp [slicePoly]
    rw [h0]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  · -- `k = j + 1 ≥ 1`: apply `isHomogeneousSR_condZero` to `truncationPair_isHomogeneousSR` on `Fin.last N`!
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hk_pos)
    have h0j : 0 ≤ ∑ T_B ∈ B.powersetCard j, sliceMass d μ B T_B :=
      Finset.sum_nonneg fun T_B _ => sliceMass_nonneg hSR B T_B
    have hpair := truncationPair_isHomogeneousSR hSR B j (by omega) (by linarith)
    have hpos_cz : 0 < ∑ T' ∈ (Finset.univ : Finset (Fin (N + 1))).powersetCard (j + 1),
        condZero (truncPairMeasure d μ B j) (Fin.last N) T' := by
      have hval := srPoly_truncPairMeasure d μ B j (fun x => Fin.lastCases 0 (fun _ => 1) x)
      -- Simpler: use `srPoly` at `z' = Fin.snoc (fun _ => 1) 1` minus `condOne`, or direct sum!
      have hcz_eq : (∑ T' ∈ (Finset.univ : Finset (Fin (N + 1))).powersetCard (j + 1),
          condZero (truncPairMeasure d μ B j) (Fin.last N) T') =
          ((j + 1 : ℕ) : ℝ) * ∑ T_B ∈ B.powersetCard (j + 1), sliceMass d μ B T_B := by
        have h1 := srPoly_split_coord j (truncPairMeasure d μ B j) (Fin.last N)
          (Fin.snoc (α := fun _ => ℂ) (fun _ => 1) 0)
        have h2 := srPoly_truncPairMeasure d μ B j (Fin.snoc (α := fun _ => ℂ) (fun _ => 1) 0)
        simp only [Fin.snoc_last, zero_mul, add_zero, Fin.snoc_castSucc, mul_zero, zero_add] at h1 h2
        have h3 := h1.symm.trans h2
        have hcz_one : srPoly (j + 1) (condZero (truncPairMeasure d μ B j) (Fin.last N))
              (Fin.snoc (α := fun _ => ℂ) (fun _ => 1) 0) =
            ((∑ T' ∈ (Finset.univ : Finset (Fin (N + 1))).powersetCard (j + 1),
              condZero (truncPairMeasure d μ B j) (Fin.last N) T' : ℝ) : ℂ) := by
          unfold srPoly
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun T' _ => ?_
          by_cases hlast : Fin.last N ∈ T'
          · simp [condZero, hlast]
          · have hprod1 : ∏ i ∈ T', Fin.snoc (α := fun _ => ℂ) (fun _ => 1) 0 i = 1 := by
              apply Finset.prod_eq_one
              intro x hx
              refine Fin.lastCases (fun hx => (hlast hx).elim) (fun i _ => by simp) x hx
            rw [hprod1, mul_one]
        rw [hcz_one] at h3
        simp only [slicePoly, Finset.prod_const_one, mul_one, ← Complex.ofReal_sum] at h3
        have h4 : ((j + 1 : ℕ) : ℂ) *
            ((∑ T_B ∈ B.powersetCard (j + 1), sliceMass d μ B T_B : ℝ) : ℂ) =
            ((((j + 1 : ℕ) : ℝ) * ∑ T_B ∈ B.powersetCard (j + 1), sliceMass d μ B T_B : ℝ) : ℂ) := by
          push_cast; ring
        rw [h4] at h3
        exact Complex.ofReal_injective h3
      rw [hcz_eq]
      positivity
    have hcz := isHomogeneousSR_condZero hpair (Fin.last N) hpos_cz
    have hne := hcz.2 (Fin.snoc (α := fun _ => ℂ) z Complex.I) (fun x => by
      refine Fin.lastCases ?_ ?_ x
      · simp
      · intro i; simpa using hz i)
    have h1 := srPoly_split_coord j (truncPairMeasure d μ B j) (Fin.last N)
      (Fin.snoc (α := fun _ => ℂ) z 0)
    have h2 := srPoly_truncPairMeasure d μ B j (Fin.snoc (α := fun _ => ℂ) z 0)
    simp only [Fin.snoc_last, zero_mul, add_zero, Fin.snoc_castSucc, mul_zero, zero_add] at h1 h2
    have hupd : srPoly (j + 1) (condZero (truncPairMeasure d μ B j) (Fin.last N))
          (Fin.snoc (α := fun _ => ℂ) z Complex.I) =
        srPoly (j + 1) (condZero (truncPairMeasure d μ B j) (Fin.last N))
          (Fin.snoc (α := fun _ => ℂ) z 0) := by
      have hfu : Function.update (Fin.snoc (α := fun _ => ℂ) z 0) (Fin.last N) Complex.I =
          Fin.snoc (α := fun _ => ℂ) z Complex.I := by
        funext x; refine Fin.lastCases ?_ ?_ x
        · simp
        · intro i; simp
      rw [← hfu, srPoly_condZero_update]
    rw [hupd, ← h1, h2] at hne
    exact (mul_ne_zero_iff.mp hne).2

/-- **Contravariant Fiber Domination (`homogeneousSR_fiber_dom`)**:
For every homogeneous Strongly Rayleigh measure `μ` of degree `d`, every report block `R`,
every `r < d`, and every increasing function `f` supported on `Rᶜ`:
`(μ | |T ∩ R| = r + 1) ⪯_st (μ | |T ∩ R| = r)` on `Rᶜ`!
Immediate 1-line corollary of `homogeneousSR_truncation_mono` on `B = Rᶜ` with `k = d - r - 1`. -/
theorem homogeneousSR_fiber_dom {N d : ℕ} {μ : Finset (Fin N) → ℝ}
    (hSR : IsHomogeneousSR d μ) (R : Finset (Fin N)) (r : ℕ) (hr : r < d)
    (f : (Fin N → Bool) → ℝ)
    (hf_inc : ∀ ω₁ ω₂, (∀ i, ω₁ i ≤ ω₂ i) → f ω₁ ≤ f ω₂)
    (hf_dep : ∀ ω₁ ω₂, (∀ i ∈ Rᶜ, ω₁ i = ω₂ i) → f ω₁ = f ω₂) :
    (∑ T_M ∈ Rᶜ.powersetCard (d - r), sliceMass d μ Rᶜ T_M) *
      (∑ T_M ∈ Rᶜ.powersetCard (d - r - 1), sliceMass d μ Rᶜ T_M * f (fun i => decide (i ∈ T_M))) ≤
    (∑ T_M ∈ Rᶜ.powersetCard (d - r - 1), sliceMass d μ Rᶜ T_M) *
      (∑ T_M ∈ Rᶜ.powersetCard (d - r), sliceMass d μ Rᶜ T_M * f (fun i => decide (i ∈ T_M))) := by
  have hk : d - r - 1 < d := by omega
  have hsucc : d - r - 1 + 1 = d - r := by omega
  simpa only [hsucc] using homogeneousSR_truncation_mono hSR Rᶜ (d - r - 1) hk f hf_inc hf_dep

end IntervalUrns.StronglyRayleighTruncation
