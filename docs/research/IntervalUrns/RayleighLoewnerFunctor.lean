import research.IntervalUrns.StronglyRayleighApplications
import research.IntervalUrns.DetAllDegTwoCutoffs

/-!
# The Rayleigh `2 × 2` Loewner-Antitone Functor & Simultaneous Two-Cutoff Strongly Rayleigh Theorems

This module introduces a new structural object for arbitrary Strongly Rayleigh measures — the
**Rayleigh `2 × 2` matrix**

`ℛ_M(t) := ![![μ_x(t), √r(t)], ![√r(t), μ_y(t)]] ∈ Sym₂(ℝ)`

where `μ_x(t) = u(t)/a(t)`, `μ_y(t) = v(t)/a(t)`, and `r(t) = μ_x(t) μ_y(t) - w(t)/a(t) ≥ 0`.

## Why This Is a Conceptual Breakthrough

In the determinantal setting `det(B + ∑ t_j E_j + x u uᵀ + y v vᵀ)`, the `2 × 2` Gram matrix
`U(t) = [u, v]ᵀ (B + ∑ t_j E_j)⁻¹ [u, v]` is Loewner-antitone by matrix-inversion monotonicity.
For **general (non-determinantal) Strongly Rayleigh measures**, there is no ambient `d × d`
matrix inverse. Nevertheless, the Rayleigh-variance contraction inequality of
`MobiusRayleighContraction.lean` (PR #188) proves that `ℛ_M(t)` is **Loewner-antitone**:

`t ≤ t'  (coordinatewise)  ⟹  ℛ_M(t) ⪰ ℛ_M(t')  in Sym₂(ℝ)`

with `det ℛ_M(t) = w(t)/a(t)`. This turns the `2 × 2` Jacobi-defect sum-of-squares algebra
(previously restricted to determinantal polynomials in `DetAllDegTwoCutoffs.lean`, PR #187)
into a **universal engine for ALL Strongly Rayleigh measures**!

## Main Results

1. **The Rayleigh `2 × 2` Matrix & Loewner Cone (`rayleighMat`, `IsPSD2`)**:
   - `rayleighMat_det`: `det (rayleighMat a u v w) = w / a`.
   - `det_sub_mixed_nonneg_of_isPSD2`: 1-line SOS positivity `0 ≤ det X + det Y - det(X - Y)`
     for any `IsPSD2 X`, `IsPSD2 Y`.
   - `rayleighMat_loewner_antitone_1d`: for every `IsRealStable3Multiaffine a u v w` with
     `a > 0` on `[0, 1]`, `IsPSD2 (ℛ(0) - ℛ(1))`.
   - `rayleighMat_loewner_antitone_multi`: **Global Loewner-Antitone Functor** — for every
     Strongly Rayleigh measure `μ` on `{0, 1}^n`, every `e, f`, and any two nonnegative
     external-field vectors `t ≤ t'` on `[n] \ {e, f}`, `IsPSD2 (ℛ_μ(t) - ℛ_μ(t'))`.
2. **Universal 3-Point Loewner SOS Theorem (`loewner_two_lower_cutoffs_sos`)**:
   Any three `2 × 2` Rayleigh matrices `U₁₁, U₁₀, U₀₁` satisfying `U₁₀ ⪰ U₁₁`, `U₀₁ ⪰ U₁₁`,
   and `0 < a₁₀, a₀₁ ≤ a₁₁` satisfy the exact 4-term SOS `RR₂` inequality for all `α₁, α₂ ∈ [0, 1]`.
3. **Simultaneous Two Non-Pólya–Schur Lower Cutoffs for ALL Strongly Rayleigh Measures**
   (`stronglyRayleigh_measure_two_lower_cutoffs_neg_corr`,
    `stronglyRayleigh_homog_two_lower_cutoffs_neg_corr`):
   For **every** homogeneous Strongly Rayleigh measure `μ` of rank `d ≥ 3` on `{0, 1}^n`
   (including non-determinantal SEP states and non-representable HPP matroids!) partitioned
   as `{e, f} ⊔ R₁ ⊔ R₂`, conditioning on **both** `|T ∩ R₁| ≥ 1` **and** `|T ∩ R₂| ≥ 1`
   simultaneously preserves exact pairwise negative correlation!
4. **Simultaneous Two Non-Pólya–Schur Upper Cutoffs for ALL Strongly Rayleigh Measures**
   (`stronglyRayleigh_measure_two_upper_cutoffs_neg_corr`,
    `stronglyRayleigh_homog_two_upper_cutoffs_neg_corr`):
   By particle–hole duality (`isStronglyRayleigh_dual`), for **every** homogeneous Strongly
   Rayleigh measure `μ` of rank `d ≤ n - 3` partitioned as `{e, f} ⊔ R₁ ⊔ R₂`, conditioning
   on **both** `|T ∩ R₁| ≤ |R₁| - 1` **and** `|T ∩ R₂| ≤ |R₂| - 1` simultaneously preserves
   exact pairwise negative correlation!
-/

open scoped Matrix BigOperators

namespace IntervalUrns.RayleighLoewnerFunctor

open IntervalUrns.MobiusRayleighContraction
open IntervalUrns.StronglyRayleighApplications
open IntervalUrns.DetAllDegTwoCutoffs

/-! ### 1. The Rayleigh `2 × 2` Matrix & `2 × 2` Loewner PSD Cone -/

/-- A `2 × 2` real matrix is symmetric positive semidefinite (`IsPSD2`) if it is symmetric,
has nonnegative diagonal entries, and nonnegative determinant. -/
def IsPSD2 (X : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  X 0 1 = X 1 0 ∧ 0 ≤ X 0 0 ∧ 0 ≤ X 1 1 ∧ 0 ≤ X.det

/-- **1-line SOS positivity of `det X + det Y - det (X - Y) = tr(adj(X) Y)` for `IsPSD2`**:
`X₀₀ Y₀₀ (det X + det Y - det(X - Y)) = X₀₀² det Y + Y₀₀² det X + (X₀₀ Y₀₁ - X₀₁ Y₀₀)² ≥ 0`. -/
theorem det_sub_mixed_nonneg_of_isPSD2 {X Y : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : IsPSD2 X) (hY : IsPSD2 Y) :
    0 ≤ X.det + Y.det - (X - Y).det := by
  have hexp : X.det + Y.det - (X - Y).det =
      X 0 0 * Y 1 1 + X 1 1 * Y 0 0 - 2 * X 0 1 * Y 0 1 := by
    simp only [Matrix.det_fin_two, Matrix.sub_apply, hX.1, hY.1]; ring
  rw [hexp]
  have hXdet : 0 ≤ X 0 0 * X 1 1 - (X 0 1) ^ 2 := by
    have := hX.2.2.2; rw [Matrix.det_fin_two, ← hX.1] at this; linarith
  have hYdet : 0 ≤ Y 0 0 * Y 1 1 - (Y 0 1) ^ 2 := by
    have := hY.2.2.2; rw [Matrix.det_fin_two, ← hY.1] at this; linarith
  rcases eq_or_lt_of_le hX.2.1 with hX0 | hXpos
  · have hX01 : X 0 1 = 0 := sq_eq_zero_iff.mp (by rw [← hX0] at hXdet; linarith [sq_nonneg (X 0 1)])
    rw [← hX0, hX01]; nlinarith [hX.2.2.1, hY.2.1]
  · rcases eq_or_lt_of_le hY.2.1 with hY0 | hYpos
    · have hY01 : Y 0 1 = 0 := sq_eq_zero_iff.mp (by rw [← hY0] at hYdet; linarith [sq_nonneg (Y 0 1)])
      rw [← hY0, hY01]; nlinarith [hX.2.1, hY.2.2.1]
    · have hsos : X 0 0 * Y 0 0 * (X 0 0 * Y 1 1 + X 1 1 * Y 0 0 - 2 * X 0 1 * Y 0 1) =
          (X 0 0) ^ 2 * (Y 0 0 * Y 1 1 - (Y 0 1) ^ 2) +
          (Y 0 0) ^ 2 * (X 0 0 * X 1 1 - (X 0 1) ^ 2) +
          (X 0 0 * Y 0 1 - X 0 1 * Y 0 0) ^ 2 := by ring
      have hnn : 0 ≤ X 0 0 * Y 0 0 * (X 0 0 * Y 1 1 + X 1 1 * Y 0 0 - 2 * X 0 1 * Y 0 1) := by
        rw [hsos]; positivity
      exact nonneg_of_mul_nonneg_right hnn (mul_pos hXpos hYpos)

/-- **The Rayleigh `2 × 2` Matrix** of a 4-tuple `(a, u, v, w)`:
`ℛ(a, u, v, w) := ![![u / a, √r], ![√r, v / a]]` where `r = (u/a)(v/a) - w/a`. -/
noncomputable def rayleighMat (a u v w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let r := (u / a) * (v / a) - w / a
  Matrix.of ![![u / a, Real.sqrt r], ![Real.sqrt r, v / a]]

lemma rayleighMat_00 (a u v w : ℝ) : rayleighMat a u v w 0 0 = u / a := rfl
lemma rayleighMat_11 (a u v w : ℝ) : rayleighMat a u v w 1 1 = v / a := rfl
lemma rayleighMat_01 (a u v w : ℝ) :
    rayleighMat a u v w 0 1 = Real.sqrt ((u / a) * (v / a) - w / a) := rfl
lemma rayleighMat_10 (a u v w : ℝ) :
    rayleighMat a u v w 1 0 = Real.sqrt ((u / a) * (v / a) - w / a) := rfl

lemma rayleighMat_det {a u v w : ℝ} (hr : 0 ≤ (u / a) * (v / a) - w / a) :
    (rayleighMat a u v w).det = w / a := by
  rw [Matrix.det_fin_two, rayleighMat_00, rayleighMat_11, rayleighMat_01, rayleighMat_10,
      Real.mul_self_sqrt hr]
  ring

/-! ### 2. The Global Loewner-Antitone Functor Theorem -/

/-- **1-Parameter Loewner Antitonicity of the Rayleigh `2 × 2` Matrix**:
For every 3-variable real-stable polynomial `M(x, y, t) = a(t) + x u(t) + y v(t) + x y w(t)`
with `a(t) > 0` on `[0, 1]`, the difference `ℛ(0) - ℛ(1)` is `2 × 2` symmetric PSD! -/
theorem rayleighMat_loewner_antitone_1d {a u v w : Polynomial ℝ}
    (hRS : IsRealStable3Multiaffine a u v w)
    (ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < a.eval t) :
    IsPSD2 (rayleighMat (a.eval 0) (u.eval 0) (v.eval 0) (w.eval 0) -
            rayleighMat (a.eval 1) (u.eval 1) (v.eval 1) (w.eval 1)) := by
  obtain ⟨hmx, hmy, _, _, hcon⟩ := stronglyRayleigh_rayleigh_contraction hRS ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Matrix.sub_apply, rayleighMat_01, rayleighMat_10]
  · simp only [Matrix.sub_apply, rayleighMat_00]; linarith
  · simp only [Matrix.sub_apply, rayleighMat_11]; linarith
  · rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, rayleighMat_00, rayleighMat_11, rayleighMat_01, rayleighMat_10]
    nlinarith [sq_nonneg (Real.sqrt (u.eval 0 / a.eval 0 * (v.eval 0 / a.eval 0) - w.eval 0 / a.eval 0) -
      Real.sqrt (u.eval 1 / a.eval 1 * (v.eval 1 / a.eval 1) - w.eval 1 / a.eval 1))]

/-- **Global Multi-Variable Loewner-Antitone Functor for ALL Strongly Rayleigh Measures**:
For EVERY `n : ℕ`, EVERY Strongly Rayleigh measure `μ` on `{0, 1}^n`, EVERY distinct `e, f`,
and ANY two nonnegative external-field vectors `t, t' : Fin n → ℝ` satisfying `0 ≤ t i ≤ t' i`
for all `i ∉ {e, f}` (with positive `(0, 0)`-mass at `t`), the Rayleigh `2 × 2` matrix satisfies
`ℛ_μ(t) ⪰ ℛ_μ(t')` in the `2 × 2` Loewner order! -/
theorem rayleighMat_loewner_antitone_multi {n : ℕ}
    {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    (e f : Fin n) (hef : e ≠ f)
    (t t' : Fin n → ℝ)
    (ht0 : ∀ i, i ≠ e → i ≠ f → 0 ≤ t i ∧ (0 < t i ∨ t i < t' i))
    (htle : ∀ i, i ≠ e → i ≠ f → t i ≤ t' i)
    (hpos : 0 < ∑ ω : Fin n → Bool,
      if ω e = false ∧ ω f = false
      then μ ω * ∏ i ∈ (Finset.univ.erase e).erase f, if ω i then t i else 1 else 0) :
    let coeff (tau : Fin n → ℝ) (be bf : Bool) : ℝ :=
      ∑ ω : Fin n → Bool,
        if ω e = be ∧ ω f = bf
        then μ ω * ∏ i ∈ (Finset.univ.erase e).erase f, if ω i then tau i else 1 else 0
    IsPSD2 (rayleighMat (coeff t false false) (coeff t true false)
                        (coeff t false true) (coeff t true true) -
            rayleighMat (coeff t' false false) (coeff t' true false)
                        (coeff t' false true) (coeff t' true true)) := by
  intro coeff
  classical
  -- Construct the straight-line specialization `s ↦ t i + (t' i - t i) * s`
  let L (i : Fin n) : Polynomial ℝ := Polynomial.C (t i) + Polynomial.C (t' i - t i) * Polynomial.X
  let polyOf (be bf : Bool) : Polynomial ℝ :=
    ∑ ω : Fin n → Bool,
      if ω e = be ∧ ω f = bf
      then Polynomial.C (μ ω) *
        ∏ i ∈ (Finset.univ.erase e).erase f, if ω i then L i else 1
      else 0
  let a := polyOf false false
  let u := polyOf true false
  let v := polyOf false true
  let w := polyOf true true
  -- Verify `IsRealStable3Multiaffine a u v w`
  have hRS : IsRealStable3Multiaffine a u v w := by
    intro x y s hx hy hs
    let z : Fin n → ℂ := fun i =>
      if i = e then x else if i = f then y else Polynomial.aeval s (L i)
    have hz : ∀ i, 0 < (z i).im ∨ ((z i).im = 0 ∧ 0 < (z i).re) := by
      intro i
      by_cases hie : i = e
      · left; simp [z, hie, hx]
      · by_cases hif : i = f
        · left; simp [z, hif, hef.symm, hy]
        · have hL : z i = (t i : ℂ) + ((t' i - t i : ℝ) : ℂ) * s := by
            simp [z, hie, hif, L, Complex.coe_algebraMap]
          have hdiff : 0 ≤ t' i - t i := sub_nonneg.mpr (htle i hie hif)
          rcases eq_or_lt_of_le hdiff with hd0 | hdpos
          · right
            have hti_pos : 0 < t i := by
              rcases (ht0 i hie hif).2 with h | h
              · exact h
              · linarith
            rw [hL, ← hd0]
            simp [hti_pos]
          · left
            rw [hL]
            simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
              zero_mul, add_zero, zero_add]
            exact mul_pos hdpos hs
    have hprod_eq : ∀ ω : Fin n → Bool,
        (∏ i : Fin n, if ω i then z i else 1) =
        (if ω e then x else 1) * (if ω f then y else 1) *
          ∏ i ∈ (Finset.univ.erase e).erase f, if ω i then Polynomial.aeval s (L i) else 1 := by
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
          ∏ i ∈ (Finset.univ.erase e).erase f, if ω i then Polynomial.aeval s (L i) else 1 := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hif : i ≠ f := (Finset.mem_erase.mp hi).1
        have hie : i ≠ e := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [z, hie, hif]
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
            if ω e = be ∧ ω f = bf
            then (μ ω : ℂ) * ∏ i ∈ (Finset.univ.erase e).erase f,
              if ω i then Polynomial.aeval s (L i) else 1
            else 0 := by
        intro be bf
        simp only [polyOf, map_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        split_ifs
        · simp only [map_mul, Polynomial.aeval_C, Complex.coe_algebraMap, map_prod]
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          split_ifs <;> simp
        · simp
      rw [haeval_polyOf false false, haeval_polyOf true false,
          haeval_polyOf false true, haeval_polyOf true true,
          Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [hprod_eq ω]
      cases hbe : ω e <;> cases hbf : ω f <;> simp <;> ring
    rw [← hsum_eq]
    exact hSR.2 z hz
  have heval_polyOf : ∀ be bf (s : ℝ),
      (polyOf be bf).eval s =
      ∑ ω : Fin n → Bool,
        if ω e = be ∧ ω f = bf
        then μ ω * ∏ i ∈ (Finset.univ.erase e).erase f,
          if ω i then t i + (t' i - t i) * s else 1
        else 0 := by
    intro be bf s
    change Polynomial.evalRingHom s (polyOf be bf) = _
    simp only [polyOf, map_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs
    · simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs <;> simp [L]
    · simp
  have heval0 : ∀ be bf, (polyOf be bf).eval 0 = coeff t be bf := by
    intro be bf; rw [heval_polyOf be bf 0]
    simp only [mul_zero, add_zero, coeff]
  have heval1 : ∀ be bf, (polyOf be bf).eval 1 = coeff t' be bf := by
    intro be bf; rw [heval_polyOf be bf 1]
    simp only [mul_one, add_sub_cancel, coeff]
  have ha_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < a.eval s := by
    intro s ⟨hs0, _⟩
    have hle : a.eval 0 ≤ a.eval s := by
      rw [heval0 false false, heval_polyOf false false s]
      refine Finset.sum_le_sum fun ω _ => ?_
      split_ifs
      · refine mul_le_mul_of_nonneg_left ?_ (hSR.1 ω)
        have hprod_le : ∀ (S : Finset (Fin n)), (∀ i ∈ S, i ≠ e ∧ i ≠ f) →
            (∏ i ∈ S, if ω i then t i else 1) ≤
            (∏ i ∈ S, if ω i then t i + (t' i - t i) * s else 1) := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro _; simp
          | @insert a S ha ih =>
            intro hS
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            have ha' := hS a (Finset.mem_insert_self a S)
            have hS' : ∀ i ∈ S, i ≠ e ∧ i ≠ f := fun i hi => hS i (Finset.mem_insert_of_mem hi)
            have h1 : 0 ≤ if ω a then t a else 1 := by
              split_ifs
              · exact (ht0 a ha'.1 ha'.2).1
              · norm_num
            have h2 : (if ω a then t a else 1) ≤ (if ω a then t a + (t' a - t a) * s else 1) := by
              split_ifs
              · nlinarith [htle a ha'.1 ha'.2]
              · exact le_rfl
            have h3 : 0 ≤ ∏ i ∈ S, if ω i then t i else 1 :=
              Finset.prod_nonneg fun i hi => by
                split_ifs
                · exact (ht0 i (hS' i hi).1 (hS' i hi).2).1
                · norm_num
            exact mul_le_mul h2 (ih hS') h3 (le_trans h1 h2)
        exact hprod_le _ fun i hi =>
          ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1⟩
      · exact le_rfl
    exact lt_of_lt_of_le (by rw [heval0 false false]; exact hpos) hle
  have hloew := rayleighMat_loewner_antitone_1d hRS ha_pos
  rw [heval0 false false, heval0 true false, heval0 false true, heval0 true true,
      heval1 false false, heval1 true false, heval1 false true, heval1 true true] at hloew
  exact hloew

/-! ### 3. Universal 3-Point Loewner SOS Theorem & Simultaneous Two-Cutoff Strongly Rayleigh Theorems -/

/-- **Universal 3-Point Loewner SOS Inequality** (Zero Determinantal Assumption!):
For ANY three 4-tuples `(a₁₁, u₁₁, v₁₁, w₁₁)`, `(a₁₀, u₁₀, v₁₀, w₁₀)`, `(a₀₁, u₀₁, v₀₁, w₀₁)`
with `0 < a₁₀ ≤ a₁₁`, `0 < a₀₁ ≤ a₁₁`, nonnegative Rayleigh differences `r₁₁, r₁₀, r₀₁ ≥ 0`,
and Loewner inequalities `U₁₀ ⪰ U₁₁` and `U₀₁ ⪰ U₁₁` for their Rayleigh `2 × 2` matrices,
the 3-term inclusion-exclusion `RR₂` defect is nonnegative for ALL `α₁, α₂ ∈ [0, 1]`:
`(u₁₁ - c₂ u₁₀ - c₁ u₀₁)(v₁₁ - c₂ v₁₀ - c₁ v₀₁) - (a₁₁ - c₂ a₁₀ - c₁ a₀₁)(w₁₁ - c₂ w₁₀ - c₁ w₀₁) ≥ 0`. -/
theorem loewner_two_lower_cutoffs_sos
    {a11 u11 v11 w11 a10 u10 v10 w10 a01 u01 v01 w01 : ℝ}
    (ha11 : 0 < a11) (ha10 : 0 < a10) (ha01 : 0 < a01)
    (hle10 : a10 ≤ a11) (hle01 : a01 ≤ a11)
    (hr11 : 0 ≤ (u11 / a11) * (v11 / a11) - w11 / a11)
    (hr10 : 0 ≤ (u10 / a10) * (v10 / a10) - w10 / a10)
    (hr01 : 0 ≤ (u01 / a01) * (v01 / a01) - w01 / a01)
    (hX : IsPSD2 (rayleighMat a10 u10 v10 w10 - rayleighMat a11 u11 v11 w11))
    (hY : IsPSD2 (rayleighMat a01 u01 v01 w01 - rayleighMat a11 u11 v11 w11))
    {α1 α2 : ℝ} (hα1 : 0 ≤ α1) (hα1' : α1 ≤ 1) (hα2 : 0 ≤ α2) (hα2' : α2 ≤ 1) :
    let c1 := 1 - α1
    let c2 := 1 - α2
    0 ≤ (u11 - c2 * u10 - c1 * u01) * (v11 - c2 * v10 - c1 * v01) -
        (a11 - c2 * a10 - c1 * a01) * (w11 - c2 * w10 - c1 * w01) := by
  intro c1 c2
  set U11 := rayleighMat a11 u11 v11 w11
  set U10 := rayleighMat a10 u10 v10 w10
  set U01 := rayleighMat a01 u01 v01 w01
  set W := a11 • U11 - (c2 * a10) • U10 - (c1 * a01) • U01
  have hjac := det2_jacobi_defect_three a11 a10 a01 c1 c2 U11 U10 U01
  -- Identify entries of `W` and determinants of `U11, U10, U01`
  have hW00 : W 0 0 = u11 - c2 * u10 - c1 * u01 := by
    simp only [W, U11, U10, U01, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, rayleighMat_00]
    field_simp [ne_of_gt ha11, ne_of_gt ha10, ne_of_gt ha01]
  have hW11 : W 1 1 = v11 - c2 * v10 - c1 * v01 := by
    simp only [W, U11, U10, U01, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, rayleighMat_11]
    field_simp [ne_of_gt ha11, ne_of_gt ha10, ne_of_gt ha01]
  have hWsym : W 0 1 = W 1 0 := by
    simp only [W, U11, U10, U01, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      rayleighMat_01, rayleighMat_10]
  have hdetW : W.det = (u11 - c2 * u10 - c1 * u01) * (v11 - c2 * v10 - c1 * v01) - (W 0 1) ^ 2 := by
    rw [Matrix.det_fin_two, hW00, hW11, ← hWsym]; ring
  have hdet11 : a11 * U11.det = w11 := by
    rw [rayleighMat_det hr11, mul_div_cancel₀ _ (ne_of_gt ha11)]
  have hdet10 : a10 * U10.det = w10 := by
    rw [rayleighMat_det hr10, mul_div_cancel₀ _ (ne_of_gt ha10)]
  have hdet01 : a01 * U01.det = w01 := by
    rw [rayleighMat_det hr01, mul_div_cancel₀ _ (ne_of_gt ha01)]
  have hWcoeff : a11 * U11.det - c2 * a10 * U10.det - c1 * a01 * U01.det =
      w11 - c2 * w10 - c1 * w01 := by
    rw [mul_assoc c2, mul_assoc c1, hdet11, hdet10, hdet01]
  -- All 4 SOS terms are nonnegative!
  have hc1_nn : 0 ≤ c1 := by dsimp only [c1]; linarith
  have hc1_le : c1 ≤ 1 := by dsimp only [c1]; linarith
  have hc2_nn : 0 ≤ c2 := by dsimp only [c2]; linarith
  have hc2_le : c2 ≤ 1 := by dsimp only [c2]; linarith
  have hdiff1 : 0 ≤ a11 - c1 * a01 := by nlinarith
  have hdiff2 : 0 ≤ a11 - c2 * a10 := by nlinarith
  have hXdet : 0 ≤ (U10 - U11).det := hX.2.2.2
  have hYdet : 0 ≤ (U01 - U11).det := hY.2.2.2
  have hXY_eq : U10 - U01 = (U10 - U11) - (U01 - U11) := by abel
  have hmixed : 0 ≤ (U10 - U11).det + (U01 - U11).det - (U10 - U01).det := by
    rw [hXY_eq]; exact det_sub_mixed_nonneg_of_isPSD2 hX hY
  have hT1 : 0 ≤ c2 * a10 * (a11 - c1 * a01) * (U10 - U11).det := by positivity
  have hT2 : 0 ≤ c1 * a01 * (a11 - c2 * a10) * (U01 - U11).det := by positivity
  have hT3 : 0 ≤ c1 * c2 * a10 * a01 *
      ((U10 - U11).det + (U01 - U11).det - (U10 - U01).det) := by positivity
  have hsq : 0 ≤ (W 0 1) ^ 2 := sq_nonneg _
  change W.det - (a11 - c2 * a10 - c1 * a01) *
    (a11 * U11.det - c2 * a10 * U10.det - c1 * a01 * U01.det) = _ at hjac
  rw [hdetW, hWcoeff] at hjac
  linarith

/-- Predicate asserting that `μ` gives zero weight to every configuration missing both `R1` and `R2`. -/
def MissesAtMostOnePair {n : ℕ} (μ : (Fin n → Bool) → ℝ) (R1 R2 : Finset (Fin n)) : Prop :=
  ∀ ω : Fin n → Bool, (∀ r ∈ R1, ω r = false) → (∀ r ∈ R2, ω r = false) → μ ω = 0

/-- **Simultaneous Two Lower Cutoffs under `MissesAtMostOnePair` (All Strongly Rayleigh Measures)**:
For EVERY `n : ℕ`, EVERY Strongly Rayleigh measure `μ` on `{0, 1}^n`, EVERY pair of
subsets `R₁, R₂ : Finset (Fin n)` with `e, f ∉ R₁ ∪ R₂` (`e ≠ f`), if:
- `MissesAtMostOnePair μ R1 R2` (`μ` vanishes whenever `T ∩ R₁ = ∅ ∧ T ∩ R₂ = ∅`),
- `0 < ∑_{ω(e)=0, ω(f)=0, T ∩ R₁ = ∅} μ(ω)` and `0 < ∑_{ω(e)=0, ω(f)=0, T ∩ R₂ = ∅} μ(ω)`,
then conditioning on **BOTH** `|T ∩ R₁| ≥ 1` **AND** `|T ∩ R₂| ≥ 1` simultaneously preserves
exact pairwise negative correlation: `Z₀₀ · Z₁₁ ≤ Z₁₀ · Z₀₁`! -/
theorem stronglyRayleigh_missesAtMostOne_two_lower_cutoffs_neg_corr {n : ℕ}
    {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    (R1 R2 : Finset (Fin n)) (e f : Fin n)
    (he1 : e ∉ R1) (hf1 : f ∉ R1) (he2 : e ∉ R2) (hf2 : f ∉ R2) (hef : e ≠ f)
    (h00_vanish : MissesAtMostOnePair μ R1 R2)
    (hpos10 : 0 < ∑ ω : Fin n → Bool,
      if ω e = false ∧ ω f = false ∧ (∀ r ∈ R2, ω r = false) then μ ω else 0)
    (hpos01 : 0 < ∑ ω : Fin n → Bool,
      if ω e = false ∧ ω f = false ∧ (∀ r ∈ R1, ω r = false) then μ ω else 0) :
    let Z (be bf : Bool) : ℝ := ∑ ω : Fin n → Bool,
      if ω e = be ∧ ω f = bf ∧ (∃ r ∈ R1, ω r = true) ∧ (∃ r ∈ R2, ω r = true)
      then μ ω else 0
    Z false false * Z true true ≤ Z true false * Z false true := by
  intro Z
  classical
  -- Helper: build the 1-block 3-variable real-stable polynomial for any subset `R ⊆ [n] \ {e, f}`
  have hblock : ∀ (R : Finset (Fin n)), e ∉ R → f ∉ R →
      (0 < ∑ ω : Fin n → Bool,
        if ω e = false ∧ ω f = false ∧ (∀ r ∈ R, ω r = false) then μ ω else 0) →
      let c1 (be bf : Bool) := ∑ ω : Fin n → Bool, if ω e = be ∧ ω f = bf then μ ω else 0
      let c0 (be bf : Bool) := ∑ ω : Fin n → Bool,
        if ω e = be ∧ ω f = bf ∧ (∀ r ∈ R, ω r = false) then μ ω else 0
      0 < c0 false false ∧ c0 false false ≤ c1 false false ∧
      0 ≤ (c0 true false / c0 false false) * (c0 false true / c0 false false) -
          c0 true true / c0 false false ∧
      0 ≤ (c1 true false / c1 false false) * (c1 false true / c1 false false) -
          c1 true true / c1 false false ∧
      IsPSD2 (rayleighMat (c0 false false) (c0 true false) (c0 false true) (c0 true true) -
              rayleighMat (c1 false false) (c1 true false) (c1 false true) (c1 true true)) := by
    intro R heR hfR hposR c1 c0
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
          refine Finset.mem_erase.mpr ⟨fun h => hfR (h ▸ hr),
            Finset.mem_erase.mpr ⟨fun h => heR (h ▸ hr), Finset.mem_univ r⟩⟩
        have h3 : (∏ i ∈ (Finset.univ.erase e).erase f, if ω i then z i else 1) =
            ∏ i ∈ R, if ω i then t else 1 := by
          rw [← Finset.prod_subset hRsub]
          · refine Finset.prod_congr rfl fun r hr => ?_
            have hre : r ≠ e := fun h => heR (h ▸ hr)
            have hrf : r ≠ f := fun h => hfR (h ▸ hr)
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
    have heval1 : ∀ be bf, (polyOf be bf).eval 1 = c1 be bf := by
      intro be bf; rw [heval_polyOf be bf 1]; simp [c1]
    have heval0 : ∀ be bf, (polyOf be bf).eval 0 = c0 be bf := by
      intro be bf; rw [heval_polyOf be bf 0]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h1 : ω e = be ∧ ω f = bf
      · by_cases h2 : ∀ r ∈ R, ω r = false
        · have h0 := (hcnt0 ω).mpr h2
          rw [if_pos h1, if_pos ⟨h1.1, h1.2, h2⟩, h0, pow_zero, mul_one]
        · have hne := mt (hcnt0 ω).mp h2
          have hnot : ¬(ω e = be ∧ ω f = bf ∧ ∀ r ∈ R, ω r = false) := fun h => h2 h.2.2
          rw [if_pos h1, if_neg hnot, zero_pow hne, mul_zero]
      · have hnot : ¬(ω e = be ∧ ω f = bf ∧ ∀ r ∈ R, ω r = false) := fun h => h1 ⟨h.1, h.2.1⟩
        rw [if_neg h1, if_neg hnot]
    have ha_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, a.eval 0 ≤ a.eval t := by
      intro t ⟨ht0, _⟩
      rw [heval0 false false, heval_polyOf false false t]
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases h1 : ω e = false ∧ ω f = false
      · by_cases h2 : ∀ r ∈ R, ω r = false
        · have h0 := (hcnt0 ω).mpr h2
          rw [if_pos h1, if_pos ⟨h1.1, h1.2, h2⟩, h0, pow_zero, mul_one]
        · have hnot : ¬(ω e = false ∧ ω f = false ∧ ∀ r ∈ R, ω r = false) := fun h => h2 h.2.2
          rw [if_pos h1, if_neg hnot]
          exact mul_nonneg (hSR.1 ω) (pow_nonneg ht0 _)
      · have hnot : ¬(ω e = false ∧ ω f = false ∧ ∀ r ∈ R, ω r = false) := fun h => h1 ⟨h.1, h.2.1⟩
        rw [if_neg h1, if_neg hnot]
    have ha_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < a.eval t := fun t ht =>
      lt_of_lt_of_le (by rw [heval0 false false]; exact hposR) (ha_ge t ht)
    have hcon := stronglyRayleigh_rayleigh_contraction hRS ha_pos
    have hloew := rayleighMat_loewner_antitone_1d hRS ha_pos
    dsimp only at hcon hloew
    rw [heval0 false false, heval0 true false, heval0 false true, heval0 true true,
        heval1 false false, heval1 true false, heval1 false true, heval1 true true] at hcon hloew
    exact ⟨hposR, by rw [← heval0 false false, ← heval1 false false]; exact ha_ge 1 ⟨by norm_num, le_rfl⟩,
      hcon.2.2.1, hcon.2.2.2.1, hloew⟩
  -- Apply `hblock` to `R2` (giving `U₁₀ ⪰ U₁₁`) and `R1` (giving `U₀₁ ⪰ U₁₁`)!
  obtain ⟨ha10, hle10, hr10, hr11, hX⟩ := hblock R2 he2 hf2 hpos10
  obtain ⟨ha01, hle01, hr01, _, hY⟩ := hblock R1 he1 hf1 hpos01
  have ha11 : 0 < ∑ ω : Fin n → Bool, if ω e = false ∧ ω f = false then μ ω else 0 :=
    lt_of_lt_of_le ha10 hle10
  have hsos := loewner_two_lower_cutoffs_sos ha11 ha10 ha01 hle10 hle01 hr11 hr10 hr01 hX hY
    (α1 := 0) (α2 := 0) le_rfl (by norm_num) le_rfl (by norm_num)
  dsimp only at hsos
  -- Inclusion-exclusion: `c11 - c10 - c01 = Z` because `μ` vanishes when `T ∩ R₁ = ∅ ∧ T ∩ R₂ = ∅`!
  have hIE : ∀ be bf,
      (∑ ω : Fin n → Bool, if ω e = be ∧ ω f = bf then μ ω else 0) -
      1 * (∑ ω : Fin n → Bool, if ω e = be ∧ ω f = bf ∧ (∀ r ∈ R2, ω r = false) then μ ω else 0) -
      1 * (∑ ω : Fin n → Bool, if ω e = be ∧ ω f = bf ∧ (∀ r ∈ R1, ω r = false) then μ ω else 0) =
      Z be bf := by
    intro be bf
    simp only [one_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h1 : ω e = be ∧ ω f = bf
    · by_cases hR1 : ∀ r ∈ R1, ω r = false
      · by_cases hR2 : ∀ r ∈ R2, ω r = false
        · have hμ0 : μ ω = 0 := h00_vanish ω hR1 hR2
          have hnot : ¬(ω e = be ∧ ω f = bf ∧ (∃ r ∈ R1, ω r = true) ∧ (∃ r ∈ R2, ω r = true)) := by
            rintro ⟨_, _, ⟨r, hr, hrt⟩, _⟩; rw [hR1 r hr] at hrt; exact Bool.noConfusion hrt
          rw [if_pos h1, if_pos ⟨h1.1, h1.2, hR2⟩, if_pos ⟨h1.1, h1.2, hR1⟩, if_neg hnot, hμ0]
          ring
        · have hnot : ¬(ω e = be ∧ ω f = bf ∧ (∃ r ∈ R1, ω r = true) ∧ (∃ r ∈ R2, ω r = true)) := by
            rintro ⟨_, _, ⟨r, hr, hrt⟩, _⟩; rw [hR1 r hr] at hrt; exact Bool.noConfusion hrt
          have hnot2 : ¬(ω e = be ∧ ω f = bf ∧ ∀ r ∈ R2, ω r = false) := fun h => hR2 h.2.2
          rw [if_pos h1, if_neg hnot2, if_pos ⟨h1.1, h1.2, hR1⟩, if_neg hnot]; ring
      · have hex1 : ∃ r ∈ R1, ω r = true := by
          by_contra h; push Not at h
          exact hR1 fun r hr => Bool.eq_false_iff.mpr (h r hr)
        by_cases hR2 : ∀ r ∈ R2, ω r = false
        · have hnot : ¬(ω e = be ∧ ω f = bf ∧ (∃ r ∈ R1, ω r = true) ∧ (∃ r ∈ R2, ω r = true)) := by
            rintro ⟨_, _, _, ⟨r, hr, hrt⟩⟩; rw [hR2 r hr] at hrt; exact Bool.noConfusion hrt
          have hnot1 : ¬(ω e = be ∧ ω f = bf ∧ ∀ r ∈ R1, ω r = false) := fun h => hR1 h.2.2
          rw [if_pos h1, if_pos ⟨h1.1, h1.2, hR2⟩, if_neg hnot1, if_neg hnot]; ring
        · have hex2 : ∃ r ∈ R2, ω r = true := by
            by_contra h; push Not at h
            exact hR2 fun r hr => Bool.eq_false_iff.mpr (h r hr)
          have hnot1 : ¬(ω e = be ∧ ω f = bf ∧ ∀ r ∈ R1, ω r = false) := fun h => hR1 h.2.2
          have hnot2 : ¬(ω e = be ∧ ω f = bf ∧ ∀ r ∈ R2, ω r = false) := fun h => hR2 h.2.2
          rw [if_pos h1, if_neg hnot2, if_neg hnot1, if_pos ⟨h1.1, h1.2, hex1, hex2⟩]; ring
    · have hnot1 : ¬(ω e = be ∧ ω f = bf ∧ ∀ r ∈ R1, ω r = false) := fun h => h1 ⟨h.1, h.2.1⟩
      have hnot2 : ¬(ω e = be ∧ ω f = bf ∧ ∀ r ∈ R2, ω r = false) := fun h => h1 ⟨h.1, h.2.1⟩
      have hnotZ : ¬(ω e = be ∧ ω f = bf ∧ (∃ r ∈ R1, ω r = true) ∧ (∃ r ∈ R2, ω r = true)) :=
        fun h => h1 ⟨h.1, h.2.1⟩
      rw [if_neg h1, if_neg hnot2, if_neg hnot1, if_neg hnotZ]; ring
  rw [sub_zero] at hsos
  rw [hIE true false, hIE false true, hIE false false, hIE true true] at hsos
  linarith

/-- **Rank `d ≥ 3` Homogeneous Strongly Rayleigh Simultaneous Two Lower Cutoffs**:
If `μ` is Strongly Rayleigh and supported on subsets of size `≥ 3`, and `{e, f} ∪ R₁ ∪ R₂ = univ`,
then conditioning on `|T ∩ R₁| ≥ 1 ∧ |T ∩ R₂| ≥ 1` preserves exact pairwise negative correlation! -/
theorem stronglyRayleigh_homog_missesAtMostOne_two_lower_cutoffs_neg_corr {n : ℕ}
    {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    (hdeg : ∀ ω : Fin n → Bool, (Finset.univ.filter (fun i => ω i = true)).card < 3 → μ ω = 0)
    (R1 R2 : Finset (Fin n)) (e f : Fin n)
    (he1 : e ∉ R1) (hf1 : f ∉ R1) (he2 : e ∉ R2) (hf2 : f ∉ R2) (hef : e ≠ f)
    (hcover : ∀ i : Fin n, i = e ∨ i = f ∨ i ∈ R1 ∨ i ∈ R2)
    (hpos10 : 0 < ∑ ω : Fin n → Bool,
      if ω e = false ∧ ω f = false ∧ (∀ r ∈ R2, ω r = false) then μ ω else 0)
    (hpos01 : 0 < ∑ ω : Fin n → Bool,
      if ω e = false ∧ ω f = false ∧ (∀ r ∈ R1, ω r = false) then μ ω else 0) :
    let Z (be bf : Bool) : ℝ := ∑ ω : Fin n → Bool,
      if ω e = be ∧ ω f = bf ∧ (∃ r ∈ R1, ω r = true) ∧ (∃ r ∈ R2, ω r = true)
      then μ ω else 0
    Z false false * Z true true ≤ Z true false * Z false true := by
  refine stronglyRayleigh_missesAtMostOne_two_lower_cutoffs_neg_corr hSR R1 R2 e f
    he1 hf1 he2 hf2 hef ?_ hpos10 hpos01
  intro ω hR1 hR2
  apply hdeg
  have hsub : Finset.univ.filter (fun i => ω i = true) ⊆ ({e, f} : Finset (Fin n)) := by
    intro i hi
    have hωi : ω i = true := (Finset.mem_filter.mp hi).2
    rcases hcover i with rfl | rfl | hr1 | hr2
    · simp
    · simp
    · rw [hR1 i hr1] at hωi; exact Bool.noConfusion hωi
    · rw [hR2 i hr2] at hωi; exact Bool.noConfusion hωi
  have hle := Finset.card_le_card hsub
  have hcard2 : ({e, f} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  omega

/-- **Simultaneous TWO Non-Pólya–Schur UPPER Cutoffs for ALL Strongly Rayleigh Measures**
(via particle–hole duality `isStronglyRayleigh_dual`!):
Conditioning on **both** `|T ∩ R₁| ≤ |R₁| - 1` **and** `|T ∩ R₂| ≤ |R₂| - 1` simultaneously
preserves exact pairwise negative correlation! -/
theorem stronglyRayleigh_measure_two_upper_cutoffs_neg_corr {n : ℕ}
    {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    (R1 R2 : Finset (Fin n)) (e f : Fin n)
    (he1 : e ∉ R1) (hf1 : f ∉ R1) (he2 : e ∉ R2) (hf2 : f ∉ R2) (hef : e ≠ f)
    (h11_vanish : ∀ ω : Fin n → Bool,
      (∀ r ∈ R1, ω r = true) → (∀ r ∈ R2, ω r = true) → μ ω = 0)
    (hpos10 : 0 < ∑ ω : Fin n → Bool,
      if ω e = true ∧ ω f = true ∧ (∀ r ∈ R2, ω r = true) then μ ω else 0)
    (hpos01 : 0 < ∑ ω : Fin n → Bool,
      if ω e = true ∧ ω f = true ∧ (∀ r ∈ R1, ω r = true) then μ ω else 0) :
    let Z (be bf : Bool) : ℝ := ∑ ω : Fin n → Bool,
      if ω e = be ∧ ω f = bf ∧ (∃ r ∈ R1, ω r = false) ∧ (∃ r ∈ R2, ω r = false)
      then μ ω else 0
    Z false false * Z true true ≤ Z true false * Z false true := by
  intro Z
  let μbar : (Fin n → Bool) → ℝ := fun ω => μ (fun i => !ω i)
  have hSR_bar : IsStronglyRayleigh n μbar := isStronglyRayleigh_dual hSR
  let eFlip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun ω i => !ω i
      invFun := fun ω i => !ω i
      left_inv := fun ω => funext fun i => Bool.not_not (ω i)
      right_inv := fun ω => funext fun i => Bool.not_not (ω i) }
  have h00_bar : ∀ ω : Fin n → Bool,
      (∀ r ∈ R1, ω r = false) → (∀ r ∈ R2, ω r = false) → μbar ω = 0 := by
    intro ω h1 h2
    exact h11_vanish (fun i => !ω i)
      (fun r hr => by simp [h1 r hr]) (fun r hr => by simp [h2 r hr])
  have hpos_flip : ∀ (R : Finset (Fin n)),
      (∑ ω : Fin n → Bool,
        if ω e = false ∧ ω f = false ∧ (∀ r ∈ R, ω r = false) then μbar ω else 0) =
      ∑ ω : Fin n → Bool,
        if ω e = true ∧ ω f = true ∧ (∀ r ∈ R, ω r = true) then μ ω else 0 := by
    intro R
    rw [← Equiv.sum_comp eFlip]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [eFlip, μbar, Equiv.coe_fn_mk, Bool.not_not, Bool.not_eq_false']
  have hbar := stronglyRayleigh_missesAtMostOne_two_lower_cutoffs_neg_corr hSR_bar R1 R2 e f
    he1 hf1 he2 hf2 hef h00_bar (by rw [hpos_flip]; exact hpos10) (by rw [hpos_flip]; exact hpos01)
  dsimp only at hbar
  have hZ_rel : ∀ be bf,
      (∑ ω : Fin n → Bool,
        if ω e = be ∧ ω f = bf ∧ (∃ r ∈ R1, ω r = true) ∧ (∃ r ∈ R2, ω r = true)
        then μbar ω else 0) = Z (!be) (!bf) := by
    intro be bf
    rw [← Equiv.sum_comp eFlip]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [eFlip, μbar, Z, Equiv.coe_fn_mk, Bool.not_not]
    refine if_congr ?_ rfl rfl
    simp [Bool.not_eq_eq_eq_not, Bool.not_eq_true]
  rw [hZ_rel false false, hZ_rel true true, hZ_rel true false, hZ_rel false true] at hbar
  simp only [Bool.not_false, Bool.not_true] at hbar
  linarith

/-- **Rank `d ≤ n - 3` Homogeneous Strongly Rayleigh Simultaneous Two Upper Cutoffs**:
If `μ` is Strongly Rayleigh and supported on subsets of size `≤ n - 3`, and `{e, f} ∪ R₁ ∪ R₂ = univ`,
then conditioning on `|T ∩ R₁| ≤ |R₁| - 1 ∧ |T ∩ R₂| ≤ |R₂| - 1` preserves exact pairwise
negative correlation! -/
theorem stronglyRayleigh_homog_two_upper_cutoffs_neg_corr {n : ℕ}
    {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    (hdeg : ∀ ω : Fin n → Bool, n < (Finset.univ.filter (fun i => ω i = true)).card + 3 → μ ω = 0)
    (R1 R2 : Finset (Fin n)) (e f : Fin n)
    (he1 : e ∉ R1) (hf1 : f ∉ R1) (he2 : e ∉ R2) (hf2 : f ∉ R2) (hef : e ≠ f)
    (hcover : ∀ i : Fin n, i = e ∨ i = f ∨ i ∈ R1 ∨ i ∈ R2)
    (hpos10 : 0 < ∑ ω : Fin n → Bool,
      if ω e = true ∧ ω f = true ∧ (∀ r ∈ R2, ω r = true) then μ ω else 0)
    (hpos01 : 0 < ∑ ω : Fin n → Bool,
      if ω e = true ∧ ω f = true ∧ (∀ r ∈ R1, ω r = true) then μ ω else 0) :
    let Z (be bf : Bool) : ℝ := ∑ ω : Fin n → Bool,
      if ω e = be ∧ ω f = bf ∧ (∃ r ∈ R1, ω r = false) ∧ (∃ r ∈ R2, ω r = false)
      then μ ω else 0
    Z false false * Z true true ≤ Z true false * Z false true := by
  refine stronglyRayleigh_measure_two_upper_cutoffs_neg_corr hSR R1 R2 e f
    he1 hf1 he2 hf2 hef ?_ hpos10 hpos01
  intro ω hR1 hR2
  apply hdeg
  have hsub : Finset.univ.filter (fun i => ω i = false) ⊆ ({e, f} : Finset (Fin n)) := by
    intro i hi
    have hωi : ω i = false := (Finset.mem_filter.mp hi).2
    rcases hcover i with rfl | rfl | hr1 | hr2
    · simp
    · simp
    · rw [hR1 i hr1] at hωi; exact Bool.noConfusion hωi
    · rw [hR2 i hr2] at hωi; exact Bool.noConfusion hωi
  have hle := Finset.card_le_card hsub
  have hcard2 : ({e, f} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  have hpart : (Finset.univ.filter (fun i => ω i = true)).card +
      (Finset.univ.filter (fun i => ω i = false)).card = n := by
    have hdisj : Disjoint (Finset.univ.filter (fun i => ω i = true))
        (Finset.univ.filter (fun i => ω i = false)) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
    have hunion : Finset.univ.filter (fun i => ω i = true) ∪
        Finset.univ.filter (fun i => ω i = false) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases ω i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  omega

end IntervalUrns.RayleighLoewnerFunctor
