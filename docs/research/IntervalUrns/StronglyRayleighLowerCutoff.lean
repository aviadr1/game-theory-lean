import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import research.IntervalUrns.RealStablePolyaSchur

/-!
# All-Degree, All-`n` Non-Pólya–Schur Lower-Cutoff `RR₂` for All Homogeneous Strongly Rayleigh Measures

This module breaks through the determinantal barrier of `DetAllDegJacobiDefect.lean` (PR #185),
`DetAllDegLowerCutoff.lean` (PR #186), and `DetAllDegHermitian.lean` (PR #187) — as well as
André Goldman's Theorem 1 (arXiv:2005.12824, 2020/2023), whose CS-decomposition proof applies only
to determinantal point processes — to prove the **full all-degree (`d ≥ 1`), all-block (`n ≥ 3`)
non-Pólya–Schur lower-cutoff `RR₂` theorem for EVERY homogeneous Strongly Rayleigh / real-stable
polynomial**, including non-determinantal Strongly Rayleigh measures (symmetric exclusion processes,
weighted elementary symmetric polynomials `e_d`, products of Lorentz-cone quadratics, and
non-representable half-plane-property matroids).

## Proof Architecture (100% Elementary, Zero Helton–Vinnikov / Buckley–Košir)

1. **Part 1 (`diag_complex_lower_cutoff_sos_id`, `diag_complex_lower_cutoff_rr2`)**:
   Division-free complex diagonal Jacobi-defect SOS identity: for any `b, e : Fin d → ℝ`,
   `u, v : Fin d → ℂ`, and `c = 1 - α`,
   `M₁₀ M₀₁ - M₀₀ M₁₁ = ‖∑ i, w_i ū_i v_i‖² + (c / 2) ∑_{i ≠ j} e_i e_j A_{ij} B_{ij} ‖u_i v_j - u_j v_i‖²`.
2. **Part 2 (`nonneg_poly_eq_normSq_eval`)**:
   Every univariate real polynomial `Δ ∈ ℝ[t]` satisfying `∀ t ∈ ℝ, 0 ≤ Δ(t)` admits a complex
   polynomial `p ∈ ℂ[t]` with `2 * deg p ≤ deg Δ` and `Δ(t) = ‖p(t)‖²` for all `t ∈ ℝ`.
3. **Part 3 (`realStable_bivar_simple_rr2`)**:
   Every 4-tuple `(a, b, c, d)` of univariate real polynomials where `a(t) = ∏ (b_i + e_i t)` has
   `d` distinct negative roots, `b, c` have nonnegative partial-fraction residues at the roots of
   `a`, and `b(t) c(t) - a(t) d(t) ≥ 0` on `ℝ` admits an **exact diagonal complex Hermitian
   determinantal representation** `a(t) + b(t) x + c(t) y + d(t) x y = det(diag(b_i + e_i t) + x u u* + y v v*)`,
   yielding lower-cutoff `RR₂` for all `α ≤ 1` via Part 1.
4. **Part 4 (`realStable_bivar_lower_cutoff_rr2`)**:
   Nuij's stability-preserving root-separation operator `p ↦ p + ε p'` removes the simple-root
   hypothesis for any real-stable `(x, y)`-multiaffine polynomial `a(t) + b(t) x + c(t) y + d(t) x y`.
5. **Part 5 (`stronglyRayleigh_tensor_lower_cutoff_rr2`, `stronglyRayleigh_lower_cutoff_neg_corr`)**:
   Specializing any homogeneous real-stable tensor `T : SymTensor d n` (or any homogeneous Strongly
   Rayleigh measure `μ` on `{0, 1}^N`) to `(x, y, t, 1)` and truncating `(x, y)` to degree `≤ 1`
   via Borcea–Brändén's Pólya–Schur truncation operator gives all-degree, all-`n` lower-cutoff `RR₂`
   and pairwise negative correlation `ℙ(e, f ∈ T | |T ∩ R| ≥ 1) ≤ ℙ(e ∈ T | ·) ℙ(f ∈ T | ·)`.
-/

namespace IntervalUrns.StronglyRayleighLowerCutoff

open scoped BigOperators
open IntervalUrns IntervalUrns.Conjectures IntervalUrns.CoupConjectures
open IntervalUrns.BoldAdvances IntervalUrns.RealStablePolyaSchur

private lemma poly_eval_finset_sum {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma poly_eval_finset_prod {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∏ i ∈ s, f i).eval x = ∏ i ∈ s, (f i).eval x :=
  map_prod (Polynomial.evalRingHom x) f s

private lemma poly_eval_map_ofReal (P : Polynomial ℝ) (t : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (t : ℂ) = ((P.eval t : ℝ) : ℂ) := by
  change (P.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ t) = algebraMap ℝ ℂ (P.eval t)
  exact Polynomial.eval_map_apply (algebraMap ℝ ℂ) t

/-! ## Part 1: Division-Free Complex Diagonal Lower-Cutoff SOS Identity -/

/-- Complex Lagrange / Cauchy–Binet identity:
`(∑ i, w_i ‖u_i‖²) (∑ j, w_j ‖v_j‖²) - ‖∑ i, w_i ū_i v_i‖²`
`= (1/2) ∑ i, ∑ j ∈ univ.erase i, w_i w_j ‖u_i v_j - u_j v_i‖²`. -/
lemma complex_weighted_lagrange_id {d : ℕ} (w : Fin d → ℝ) (u v : Fin d → ℂ) :
    (∑ i : Fin d, w i * Complex.normSq (u i)) * (∑ j : Fin d, w j * Complex.normSq (v j)) -
      Complex.normSq (∑ i : Fin d, (w i : ℂ) * star (u i) * v i) =
    (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
      w i * w j * Complex.normSq (u i * v j - u j * v i) := by
  have hnorm_sum : ∀ z : Fin d → ℂ,
      Complex.normSq (∑ i : Fin d, z i) =
        ∑ i : Fin d, ∑ j : Fin d, (z i * star (z j)).re := by
    intro z
    rw [Complex.normSq_apply, Complex.re_sum, Complex.im_sum, Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.mul_re]
  rw [hnorm_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  have hinner_sub :
      (∑ i : Fin d, (∑ j : Fin d, w i * Complex.normSq (u i) * (w j * Complex.normSq (v j)) -
        ∑ j : Fin d, ((w i : ℂ) * star (u i) * v i * star ((w j : ℂ) * star (u j) * v j)).re)) =
      ∑ i : Fin d, ∑ j : Fin d,
        w i * w j * (Complex.normSq (u i) * Complex.normSq (v j) -
          (star (u i) * v i * u j * star (v j)).re) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hstar : (w i : ℂ) * star (u i) * v i * star ((w j : ℂ) * star (u j) * v j) =
        ((w i * w j : ℝ) : ℂ) * (star (u i) * v i * u j * star (v j)) := by
      simp only [Complex.star_def, map_mul, Complex.conj_ofReal, starRingEnd_self_apply,
        Complex.ofReal_mul]
      ring
    rw [hstar, Complex.re_ofReal_mul]
    ring
  rw [hinner_sub]
  -- Symmetrize the double sum over `(i, j)` and compare with `normSq (u i * v j - u j * v i)`.
  have hterm : ∀ i j : Fin d,
      Complex.normSq (u i * v j - u j * v i) =
        Complex.normSq (u i) * Complex.normSq (v j) +
        Complex.normSq (u j) * Complex.normSq (v i) -
        2 * (star (u i) * v i * u j * star (v j)).re := by
    intro i j
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hdiag : ∀ i : Fin d,
      w i * w i * (Complex.normSq (u i) * Complex.normSq (v i) -
        (star (u i) * v i * u i * star (v i)).re) = 0 := by
    intro i
    have h1 : (star (u i) * v i * u i * star (v i)).re =
        Complex.normSq (u i) * Complex.normSq (v i) := by
      simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [h1, sub_self, mul_zero]
  have hsum_erase :
      (∑ i : Fin d, ∑ j : Fin d,
        w i * w j * (Complex.normSq (u i) * Complex.normSq (v j) -
          (star (u i) * v i * u j * star (v j)).re)) =
      ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        w i * w j * (Complex.normSq (u i) * Complex.normSq (v j) -
          (star (u i) * v i * u j * star (v j)).re) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i, zero_add]
  rw [hsum_erase]
  have hsym :
      (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        w i * w j * (Complex.normSq (u i) * Complex.normSq (v j) -
          (star (u i) * v i * u j * star (v j)).re)) =
      ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        w i * w j * (Complex.normSq (u j) * Complex.normSq (v i) -
          (star (u i) * v i * u j * star (v j)).re) := by
    have hswap : ∀ f : Fin d → Fin d → ℝ,
        (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, f i j) =
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, f j i := by
      intro f
      have h1 : ∀ i : Fin d, ∑ j ∈ Finset.univ.erase i, f i j =
          ∑ j : Fin d, if j ≠ i then f i j else 0 := fun i => by
        rw [← Finset.sum_filter]; congr 1; ext j; simp [Finset.mem_erase]
      have h2 : ∀ i : Fin d, ∑ j ∈ Finset.univ.erase i, f j i =
          ∑ j : Fin d, if j ≠ i then f j i else 0 := fun i => by
        rw [← Finset.sum_filter]; congr 1; ext j; simp [Finset.mem_erase]
      simp_rw [h1, h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [hswap]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hconj : (star (u j) * v j * u i * star (v i)).re =
        (star (u i) * v i * u j * star (v j)).re := by
      have h : star (u j) * v j * u i * star (v i) =
          star (star (u i) * v i * u j * star (v j)) := by
        simp only [star_mul, star_star]; ring
      rw [h, Complex.star_def, Complex.conj_re]
    rw [hconj]; ring
  have hadd :
      2 * (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        w i * w j * (Complex.normSq (u i) * Complex.normSq (v j) -
          (star (u i) * v i * u j * star (v j)).re)) =
      ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        w i * w j * Complex.normSq (u i * v j - u j * v i) := by
    calc 2 * (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
            w i * w j * (Complex.normSq (u i) * Complex.normSq (v j) -
              (star (u i) * v i * u j * star (v j)).re))
        = (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
            w i * w j * (Complex.normSq (u i) * Complex.normSq (v j) -
              (star (u i) * v i * u j * star (v j)).re)) +
          (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
            w i * w j * (Complex.normSq (u j) * Complex.normSq (v i) -
              (star (u i) * v i * u j * star (v j)).re)) := by
          conv_lhs => rw [two_mul]; congr; rfl; rw [hsym]
      _ = ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
            w i * w j * Complex.normSq (u i * v j - u j * v i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hterm i j]; ring
  have hhalf :
      (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        w i * w j * (Complex.normSq (u i) * Complex.normSq (v j) -
          (star (u i) * v i * u j * star (v j)).re)) =
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        w i * w j * Complex.normSq (u i * v j - u j * v i) := by
    rw [← hadd]; ring
  rw [hhalf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _

/-- **Universal Division-Free Complex Diagonal Lower-Cutoff SOS Identity**:
For ANY dimension `d`, ANY `b, e : Fin d → ℝ`, ANY `u, v : Fin d → ℂ`, and ANY scalar `c : ℝ`
(with `A_i = b_i + e_i`), the lower-cutoff `RR₂` defect `M₁₀ M₀₁ - M₀₀ M₁₁` equals
`‖∑ i, w_i ū_i v_i‖² + (c / 2) ∑_{i ≠ j} e_i e_j (∏_{k ≠ i,j} A_k)(∏_{k ≠ i,j} b_k) ‖u_i v_j - u_j v_i‖²`.
Works with ZERO division (even when `b_i = 0` or `e_i = 0`)! -/
theorem diag_complex_lower_cutoff_sos_id {d : ℕ} (b e : Fin d → ℝ) (u v : Fin d → ℂ) (c : ℝ) :
    let A : Fin d → ℝ := fun i => b i + e i
    let PA : ℝ := ∏ i : Fin d, A i
    let PB : ℝ := ∏ i : Fin d, b i
    let PA1 (i : Fin d) : ℝ := ∏ j ∈ Finset.univ.erase i, A j
    let PB1 (i : Fin d) : ℝ := ∏ j ∈ Finset.univ.erase i, b j
    let PA2 (i j : Fin d) : ℝ := ∏ k ∈ (Finset.univ.erase i).erase j, A k
    let PB2 (i j : Fin d) : ℝ := ∏ k ∈ (Finset.univ.erase i).erase j, b k
    let w (i : Fin d) : ℝ := PA1 i - c * PB1 i
    let M00 : ℝ := PA - c * PB
    let M10 : ℝ := ∑ i : Fin d, w i * Complex.normSq (u i)
    let M01 : ℝ := ∑ i : Fin d, w i * Complex.normSq (v i)
    let M11 : ℝ := (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
      (PA2 i j - c * PB2 i j) * Complex.normSq (u i * v j - u j * v i)
    M10 * M01 - M00 * M11 =
      Complex.normSq (∑ i : Fin d, (w i : ℂ) * star (u i) * v i) +
      (1 / 2 : ℝ) * c * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        e i * e j * PA2 i j * PB2 i j * Complex.normSq (u i * v j - u j * v i) := by
  intro A PA PB PA1 PB1 PA2 PB2 w M00 M10 M01 M11
  have hlag := complex_weighted_lagrange_id w u v
  have hscalar : ∀ (i : Fin d) (j : Fin d), j ∈ Finset.univ.erase i →
      w i * w j - M00 * (PA2 i j - c * PB2 i j) = c * e i * e j * PA2 i j * PB2 i j := by
    intro i j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hPA1i : PA1 i = A j * PA2 i j :=
      (Finset.mul_prod_erase (Finset.univ.erase i) A hj).symm
    have hPB1i : PB1 i = b j * PB2 i j :=
      (Finset.mul_prod_erase (Finset.univ.erase i) b hj).symm
    have hset_eq : (Finset.univ.erase j).erase i = (Finset.univ.erase i).erase j := by
      ext k; simp only [Finset.mem_erase]; tauto
    have hPA1j : PA1 j = A i * PA2 i j := by
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
      have h := (Finset.mul_prod_erase (Finset.univ.erase j) A hi_mem).symm
      simpa [PA1, PA2, hset_eq] using h
    have hPB1j : PB1 j = b i * PB2 i j := by
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
      have h := (Finset.mul_prod_erase (Finset.univ.erase j) b hi_mem).symm
      simpa [PB1, PB2, hset_eq] using h
    have hPA : PA = A i * A j * PA2 i j := by
      have h := (Finset.mul_prod_erase Finset.univ A (Finset.mem_univ i)).symm
      change PA = A i * PA1 i at h
      rw [h, hPA1i]; ring
    have hPB : PB = b i * b j * PB2 i j := by
      have h := (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i)).symm
      change PB = b i * PB1 i at h
      rw [h, hPB1i]; ring
    dsimp only [w, M00]
    rw [hPA1i, hPB1i, hPA1j, hPB1j, hPA, hPB]
    dsimp only [A]
    ring
  have hdiff :
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        w i * w j * Complex.normSq (u i * v j - u j * v i) -
      M00 * M11 =
      (1 / 2 : ℝ) * c * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        e i * e j * PA2 i j * PB2 i j * Complex.normSq (u i * v j - u j * v i) := by
    dsimp only [M11]
    have hpull : M00 * ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
          (PA2 i j - c * PB2 i j) * Complex.normSq (u i * v j - u j * v i)) =
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
          M00 * (PA2 i j - c * PB2 i j) * Complex.normSq (u i * v j - u j * v i) := by
      rw [mul_left_comm M00 (1 / 2 : ℝ), Finset.mul_sum (s := Finset.univ) (a := M00)]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull, ← mul_sub, ← Finset.sum_sub_distrib, mul_assoc (1 / 2 : ℝ) c,
        Finset.mul_sum (s := Finset.univ) (a := c)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hs := hscalar i j hj
    have hsub : w i * w j * Complex.normSq (u i * v j - u j * v i) -
        M00 * (PA2 i j - c * PB2 i j) * Complex.normSq (u i * v j - u j * v i) =
        (w i * w j - M00 * (PA2 i j - c * PB2 i j)) * Complex.normSq (u i * v j - u j * v i) := by ring
    rw [hsub, hs]; ring
  calc M10 * M01 - M00 * M11
      = (M10 * M01 - Complex.normSq (∑ i : Fin d, (w i : ℂ) * star (u i) * v i) - M00 * M11) +
        Complex.normSq (∑ i : Fin d, (w i : ℂ) * star (u i) * v i) := by ring
    _ = ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
          w i * w j * Complex.normSq (u i * v j - u j * v i) - M00 * M11) +
        Complex.normSq (∑ i : Fin d, (w i : ℂ) * star (u i) * v i) := by rw [hlag]
    _ = Complex.normSq (∑ i : Fin d, (w i : ℂ) * star (u i) * v i) +
        (1 / 2 : ℝ) * c * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
          e i * e j * PA2 i j * PB2 i j * Complex.normSq (u i * v j - u j * v i) := by
        rw [hdiff]; ring

/-- **Complex Diagonal Lower-Cutoff `RR₂` Inequality (`α ≤ 1`)**:
Immediate corollary of `diag_complex_lower_cutoff_sos_id`: when `0 ≤ b_i`, `0 ≤ e_i`, and `α ≤ 1`,
`M₀₀ * M₁₁ ≤ M₁₀ * M₀₁`. -/
theorem diag_complex_lower_cutoff_rr2 {d : ℕ} (b e : Fin d → ℝ)
    (hb : ∀ i, 0 ≤ b i) (he : ∀ i, 0 ≤ e i) (u v : Fin d → ℂ) {α : ℝ} (hα : α ≤ 1) :
    let A : Fin d → ℝ := fun i => b i + e i
    let PA : ℝ := ∏ i : Fin d, A i
    let PB : ℝ := ∏ i : Fin d, b i
    let PA1 (i : Fin d) : ℝ := ∏ j ∈ Finset.univ.erase i, A j
    let PB1 (i : Fin d) : ℝ := ∏ j ∈ Finset.univ.erase i, b j
    let PA2 (i j : Fin d) : ℝ := ∏ k ∈ (Finset.univ.erase i).erase j, A k
    let PB2 (i j : Fin d) : ℝ := ∏ k ∈ (Finset.univ.erase i).erase j, b k
    let c : ℝ := 1 - α
    let w (i : Fin d) : ℝ := PA1 i - c * PB1 i
    let M00 : ℝ := PA - c * PB
    let M10 : ℝ := ∑ i : Fin d, w i * Complex.normSq (u i)
    let M01 : ℝ := ∑ i : Fin d, w i * Complex.normSq (v i)
    let M11 : ℝ := (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
      (PA2 i j - c * PB2 i j) * Complex.normSq (u i * v j - u j * v i)
    M00 * M11 ≤ M10 * M01 := by
  intro A PA PB PA1 PB1 PA2 PB2 c w M00 M10 M01 M11
  have hid := diag_complex_lower_cutoff_sos_id b e u v c
  dsimp only at hid
  have h1 : 0 ≤ Complex.normSq (∑ i : Fin d, (w i : ℂ) * star (u i) * v i) :=
    Complex.normSq_nonneg _
  have hc : 0 ≤ c := by dsimp only [c]; linarith
  have h2 : 0 ≤ (1 / 2 : ℝ) * c * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
      e i * e j * PA2 i j * PB2 i j * Complex.normSq (u i * v j - u j * v i) := by
    apply mul_nonneg (mul_nonneg (by norm_num) hc)
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have hPA2 : 0 ≤ PA2 i j := Finset.prod_nonneg fun k _ => add_nonneg (hb k) (he k)
    have hPB2 : 0 ≤ PB2 i j := Finset.prod_nonneg fun k _ => hb k
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (he i) (he j)) hPA2) hPB2)
      (Complex.normSq_nonneg _)
  have hge : 0 ≤ M10 * M01 - M00 * M11 := by
    rw [hid]
    exact add_nonneg h1 h2
  linarith

/-! ## Part 2: Every Nonnegative Real Univariate Polynomial is `‖p(t)‖²` -/

/-- Real quadratic `(X - C z.re)² + C (z.im²)` divides `Δ : Polynomial ℝ` whenever `z : ℂ` is a
non-real root of `Δ.map ofReal`. -/
private lemma real_quad_dvd_of_nonreal_root (Δ : Polynomial ℝ) (z : ℂ)
    (hz : (Δ.map (algebraMap ℝ ℂ)).eval z = 0) (him : z.im ≠ 0) :
    ((Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (z.im ^ 2)) ∣ Δ := by
  let q : Polynomial ℝ := (Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (z.im ^ 2)
  have hq_deg : q.natDegree = 2 := by
    have hdeg1 : (Polynomial.X - Polynomial.C z.re : Polynomial ℝ).Monic := Polynomial.monic_X_sub_C _
    have hlt : (Polynomial.C (z.im ^ 2) : Polynomial ℝ).natDegree <
        ((Polynomial.X - Polynomial.C z.re) ^ 2 : Polynomial ℝ).natDegree := by
      rw [Polynomial.natDegree_C, hdeg1.natDegree_pow, Polynomial.natDegree_X_sub_C]; norm_num
    rw [show q = (Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (z.im ^ 2) from rfl,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hdeg1.natDegree_pow,
        Polynomial.natDegree_X_sub_C]
  have hq_ne : q ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hq_deg; omega
  let r : Polynomial ℝ := Δ % q
  have hdiv : q * (Δ / q) + r = Δ := EuclideanDomain.div_add_mod Δ q
  have hr_deg : r.natDegree < 2 := by
    have hlt : r.degree < q.degree := Polynomial.degree_mod_lt Δ hq_ne
    by_cases hr0 : r = 0
    · simp [hr0]
    · rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hq_ne] at hlt
      have : r.natDegree < q.natDegree := WithBot.coe_lt_coe.mp hlt
      omega
  have hqz : (q.map (algebraMap ℝ ℂ)).eval z = 0 := by
    simp only [q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    apply Complex.ext
    · simp [sq]
    · simp [sq]
  have hrz : (r.map (algebraMap ℝ ℂ)).eval z = 0 := by
    have hmap := congrArg (fun P => (P.map (algebraMap ℝ ℂ)).eval z) hdiv
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
      hqz, zero_mul, zero_add] at hmap
    exact hmap.trans hz
  have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simp
    · have hk : r.natDegree < k + 2 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
  rw [hr_eq] at hrz
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hrz
  change ((r.coeff 0 : ℝ) : ℂ) + ((r.coeff 1 : ℝ) : ℂ) * z = 0 at hrz
  have him_eq := congrArg Complex.im hrz
  have hre_eq := congrArg Complex.re hrz
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_im, zero_mul, add_zero, zero_add,
    Complex.add_re, Complex.mul_re, Complex.zero_re, sub_zero] at him_eq hre_eq
  have hc1 : r.coeff 1 = 0 := (mul_eq_zero.mp him_eq).resolve_right him
  have hc0 : r.coeff 0 = 0 := by rw [hc1, zero_mul, add_zero] at hre_eq; exact hre_eq
  have hr0 : r = 0 := by rw [hr_eq, hc0, hc1]; simp
  rw [hr0, add_zero] at hdiv
  exact ⟨Δ / q, hdiv.symm⟩

/-- **Nonnegative Univariate Real Polynomial Factorization (`Δ(t) ≥ 0 ⟹ Δ(t) = ‖p(t)‖²`)**:
For every real polynomial `Δ : Polynomial ℝ` satisfying `∀ t : ℝ, 0 ≤ Δ.eval t`,
there exists a complex polynomial `p : Polynomial ℂ` with `2 * p.natDegree ≤ Δ.natDegree`
such that `∀ t : ℝ, Δ.eval t = Complex.normSq (p.eval (t : ℂ))`. -/
theorem nonneg_poly_eq_normSq_eval (Δ : Polynomial ℝ) (hΔ : ∀ t : ℝ, 0 ≤ Δ.eval t) :
    ∃ p : Polynomial ℂ, 2 * p.natDegree ≤ Δ.natDegree ∧
      ∀ t : ℝ, Δ.eval t = Complex.normSq (p.eval (t : ℂ)) := by
  -- Strong induction on `n = Δ.natDegree`.
  suffices h : ∀ n : ℕ, ∀ Δ : Polynomial ℝ, Δ.natDegree ≤ n → (∀ t : ℝ, 0 ≤ Δ.eval t) →
      ∃ p : Polynomial ℂ, 2 * p.natDegree ≤ Δ.natDegree ∧
        ∀ t : ℝ, Δ.eval t = Complex.normSq (p.eval (t : ℂ)) from
    h Δ.natDegree Δ le_rfl hΔ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Δ hdeg hnn
    by_cases hΔ0 : Δ = 0
    · refine ⟨0, by simp [hΔ0], fun t => by simp [hΔ0]⟩
    by_cases hd0 : Δ.natDegree = 0
    · have hC := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hc_nn : 0 ≤ Δ.coeff 0 := by
        have := hnn 0; rw [hC, Polynomial.eval_C] at this; exact this
      refine ⟨Polynomial.C ((Real.sqrt (Δ.coeff 0) : ℝ) : ℂ), by simp [hd0], fun t => ?_⟩
      conv_lhs => rw [hC]
      rw [Polynomial.eval_C, Polynomial.eval_C, Complex.normSq_ofReal,
          Real.mul_self_sqrt hc_nn]
    · -- `Δ.natDegree ≥ 1`, so `Δ.map ofReal` has a complex root `z : ℂ`.
      have hmap_deg : (Δ.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
        rw [Polynomial.degree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ))]
        intro h0
        exact hd0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0))
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Δ.map (algebraMap ℝ ℂ)) hmap_deg
      rw [Polynomial.IsRoot.def] at hz
      by_cases him : z.im ≠ 0
      · -- Non-real root: divide by `q(t) = (t - z.re)² + z.im² > 0`.
        let q : Polynomial ℝ := (Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (z.im ^ 2)
        obtain ⟨Δ₁, hΔ_eq⟩ := real_quad_dvd_of_nonreal_root Δ z hz him
        have hq_eval (t : ℝ) : q.eval t = Complex.normSq ((t : ℂ) - z) := by
          simp only [q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, Complex.normSq_apply, Complex.sub_re,
            Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub, neg_mul_neg]
          ring
        have hq_pos (t : ℝ) : 0 < q.eval t := by
          rw [hq_eval, Complex.normSq_pos]
          intro h0
          have := congrArg Complex.im h0
          simp at this
          exact him this
        have hΔ₁_nn (t : ℝ) : 0 ≤ Δ₁.eval t := by
          have ht := hnn t
          rw [hΔ_eq, Polynomial.eval_mul] at ht
          exact nonneg_of_mul_nonneg_right ht (hq_pos t)
        have hq_ne : q ≠ 0 := fun h0 => by have := hq_pos 0; simp [h0] at this
        have hΔ₁_ne : Δ₁ ≠ 0 := fun h0 => hΔ0 (by rw [hΔ_eq, h0, mul_zero])
        have hq_deg : q.natDegree = 2 := by
          have hdeg1 : (Polynomial.X - Polynomial.C z.re : Polynomial ℝ).Monic := Polynomial.monic_X_sub_C _
          have hlt : (Polynomial.C (z.im ^ 2) : Polynomial ℝ).natDegree <
              ((Polynomial.X - Polynomial.C z.re) ^ 2 : Polynomial ℝ).natDegree := by
            rw [Polynomial.natDegree_C, hdeg1.natDegree_pow, Polynomial.natDegree_X_sub_C]; norm_num
          rw [show q = (Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (z.im ^ 2) from rfl,
              Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hdeg1.natDegree_pow,
              Polynomial.natDegree_X_sub_C]
        have hdeg_add : Δ.natDegree = 2 + Δ₁.natDegree := by
          rw [hΔ_eq, Polynomial.natDegree_mul hq_ne hΔ₁_ne, hq_deg]
        obtain ⟨p₁, hp₁_deg, hp₁_eq⟩ := ih Δ₁.natDegree (by omega) Δ₁ le_rfl hΔ₁_nn
        refine ⟨(Polynomial.X - Polynomial.C z) * p₁, ?_, fun t => ?_⟩
        · have h1 : ((Polynomial.X - Polynomial.C z) * p₁).natDegree ≤ 1 + p₁.natDegree := by
            calc ((Polynomial.X - Polynomial.C z) * p₁).natDegree
                ≤ (Polynomial.X - Polynomial.C z).natDegree + p₁.natDegree := Polynomial.natDegree_mul_le
              _ = 1 + p₁.natDegree := by rw [Polynomial.natDegree_X_sub_C]
          omega
        · rw [hΔ_eq, Polynomial.eval_mul, hq_eval, hp₁_eq, Polynomial.eval_mul,
              Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, map_mul]
      · -- Real root `r = z.re`: since `Δ ≥ 0` on `ℝ`, `(X - C r)² ∣ Δ`.
        push Not at him
        let r : ℝ := z.re
        have hz_eq : z = (r : ℂ) := Complex.ext rfl (by simp [him])
        have hΔr : Δ.eval r = 0 := by
          rw [hz_eq, poly_eval_map_ofReal] at hz
          exact Complex.ofReal_eq_zero.mp hz
        obtain ⟨Δ₀, hΔ₀_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hΔr
        have hΔ₀r : Δ₀.eval r = 0 := by
          by_contra hne
          have hcont : Continuous (fun t : ℝ => Δ₀.eval t) := Δ₀.continuous
          rcases lt_or_gt_of_ne hne with hneg | hpos
          · have hopen : IsOpen {t : ℝ | Δ₀.eval t < 0} := isOpen_lt hcont continuous_const
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen r hneg
            have hmem : r + δ / 2 ∈ Metric.ball r δ := by
              rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ)]; linarith
            have h1 : Δ₀.eval (r + δ / 2) < 0 := hball hmem
            have h2 := hnn (r + δ / 2)
            rw [hΔ₀_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                Polynomial.eval_C, add_sub_cancel_left] at h2
            nlinarith
          · have hopen : IsOpen {t : ℝ | 0 < Δ₀.eval t} := isOpen_lt continuous_const hcont
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen r hpos
            have hmem : r - δ / 2 ∈ Metric.ball r δ := by
              rw [Metric.mem_ball, Real.dist_eq]
              have : r - δ / 2 - r = -(δ / 2) := by ring
              rw [this, abs_neg, abs_of_pos (half_pos hδ)]; linarith
            have h1 : 0 < Δ₀.eval (r - δ / 2) := hball hmem
            have h2 := hnn (r - δ / 2)
            rw [hΔ₀_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                Polynomial.eval_C] at h2
            have hsub : r - δ / 2 - r = -(δ / 2) := by ring
            rw [hsub] at h2
            nlinarith
        obtain ⟨Δ₁, hΔ₁_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hΔ₀r
        have hΔ_eq : Δ = (Polynomial.X - Polynomial.C r) ^ 2 * Δ₁ := by
          rw [hΔ₀_eq, hΔ₁_eq]; ring
        have hΔ₁_nn (t : ℝ) : 0 ≤ Δ₁.eval t := by
          by_cases htr : t = r
          · subst htr
            -- By continuity of `Δ₁.eval` at `r`, since `Δ₁.eval (r + ε) ≥ 0` for all `ε > 0`.
            have hlim : Filter.Tendsto (fun ε : ℝ => Δ₁.eval (r + ε))
                (nhdsWithin 0 (Set.Ioi 0)) (nhds (Δ₁.eval (r + 0))) :=
              (Δ₁.continuous.comp (continuous_const.add continuous_id)).continuousAt.tendsto.mono_left
                nhdsWithin_le_nhds
            have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 ≤ Δ₁.eval (r + ε) := by
              filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
              have h := hnn (r + ε)
              rw [hΔ_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                  Polynomial.eval_X, Polynomial.eval_C, add_sub_cancel_left] at h
              exact nonneg_of_mul_nonneg_right h (sq_pos_of_pos hε)
            simpa only [add_zero] using ge_of_tendsto hlim hev
          · have h := hnn t
            rw [hΔ_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                Polynomial.eval_X, Polynomial.eval_C] at h
            exact nonneg_of_mul_nonneg_right h (sq_pos_of_ne_zero (sub_ne_zero.mpr htr))
        have hq_ne : (Polynomial.X - Polynomial.C r : Polynomial ℝ) ^ 2 ≠ 0 :=
          ((Polynomial.monic_X_sub_C r).pow 2).ne_zero
        have hΔ₁_ne : Δ₁ ≠ 0 := fun h0 => hΔ0 (by rw [hΔ_eq, h0, mul_zero])
        have hdeg_add : Δ.natDegree = 2 + Δ₁.natDegree := by
          rw [hΔ_eq, Polynomial.natDegree_mul hq_ne hΔ₁_ne,
              (Polynomial.monic_X_sub_C r).natDegree_pow, Polynomial.natDegree_X_sub_C]
        obtain ⟨p₁, hp₁_deg, hp₁_eq⟩ := ih Δ₁.natDegree (by omega) Δ₁ le_rfl hΔ₁_nn
        refine ⟨(Polynomial.X - Polynomial.C (r : ℂ)) * p₁, ?_, fun t => ?_⟩
        · have h1 : ((Polynomial.X - Polynomial.C (r : ℂ)) * p₁).natDegree ≤ 1 + p₁.natDegree := by
            calc ((Polynomial.X - Polynomial.C (r : ℂ)) * p₁).natDegree
                ≤ (Polynomial.X - Polynomial.C (r : ℂ)).natDegree + p₁.natDegree := Polynomial.natDegree_mul_le
              _ = 1 + p₁.natDegree := by rw [Polynomial.natDegree_X_sub_C]
          omega
        · rw [hΔ_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C, hp₁_eq, Polynomial.eval_mul,
              Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, map_mul,
              ← Complex.ofReal_sub, Complex.normSq_ofReal, sq]

/-! ## Part 3: Simple-Root Real-Stable 4-Tuple Theorem -/

/-- Derivative of a finite product of linear factors `∏ i, (b_i + e_i X)` evaluated at a root
`r_i = -b_i / e_i` equals `e_i * ∏_{j ≠ i} (b_j + e_j r_i)`. -/
lemma prod_linear_deriv_eval {d : ℕ} (bv ev : Fin d → ℝ) (he : ∀ i, ev i ≠ 0) (i : Fin d) :
    (∏ j : Fin d, (Polynomial.C (bv j) + Polynomial.C (ev j) * Polynomial.X)).derivative.eval
        (-bv i / ev i) =
      ev i * ∏ j ∈ Finset.univ.erase i, (bv j + ev j * (-bv i / ev i)) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Polynomial.derivative_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul]
  have hroot : (Polynomial.C (bv i) + Polynomial.C (ev i) * Polynomial.X).eval (-bv i / ev i) = 0 := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [he i]; ring
  have hderiv : (Polynomial.C (bv i) + Polynomial.C (ev i) * Polynomial.X).derivative =
      Polynomial.C (ev i) := by
    simp [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_mul,
      Polynomial.derivative_X]
  rw [hroot, zero_mul, add_zero, hderiv, Polynomial.eval_C, poly_eval_finset_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => by simp

/-- Lagrange interpolation at the `d` distinct roots `r_i = -b_i / e_i` of
`a(t) = ∏ i, (b_i + e_i t)` over `ℂ`: any `f : Polynomial ℂ` of degree `< d` satisfies
`f = ∑ i, C (f(r_i) * e_i / a'(r_i)) * ∏_{j ≠ i} (b_j + e_j X)`. -/
lemma lagrange_interp_linear_factors {d : ℕ} (bv ev : Fin d → ℝ)
    (he : ∀ i, ev i ≠ 0)
    (hinj : Function.Injective (fun i : Fin d => -bv i / ev i))
    (f : Polynomial ℂ) (hf : f = 0 ∨ f.natDegree < d) :
    let a : Polynomial ℝ := ∏ j : Fin d, (Polynomial.C (bv j) + Polynomial.C (ev j) * Polynomial.X)
    f = ∑ i : Fin d,
      Polynomial.C (f.eval ((-bv i / ev i : ℝ) : ℂ) * (ev i : ℂ) /
        ((a.derivative.eval (-bv i / ev i) : ℝ) : ℂ)) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.C (bv j : ℂ) + Polynomial.C (ev j : ℂ) * Polynomial.X) := by
  intro a
  let R : Polynomial ℂ := ∑ i : Fin d,
    Polynomial.C (f.eval ((-bv i / ev i : ℝ) : ℂ) * (ev i : ℂ) /
      ((a.derivative.eval (-bv i / ev i) : ℝ) : ℂ)) *
    ∏ j ∈ Finset.univ.erase i, (Polynomial.C (bv j : ℂ) + Polynomial.C (ev j : ℂ) * Polynomial.X)
  -- Check that `f` and `R` agree at all `d` distinct points `r_i = -bv i / ev i`!
  have hagree : ∀ k : Fin d, f.eval ((-bv k / ev k : ℝ) : ℂ) = R.eval ((-bv k / ev k : ℝ) : ℂ) := by
    intro k
    dsimp only [R]
    rw [poly_eval_finset_sum, Finset.sum_eq_single k]
    · rw [Polynomial.eval_mul, Polynomial.eval_C, poly_eval_finset_prod]
      have hprod_eq :
          (∏ j ∈ Finset.univ.erase k,
            (Polynomial.C (bv j : ℂ) + Polynomial.C (ev j : ℂ) * Polynomial.X).eval
              ((-bv k / ev k : ℝ) : ℂ)) =
          ((∏ j ∈ Finset.univ.erase k, (bv j + ev j * (-bv k / ev k)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun j _ => by simp
      rw [hprod_eq, prod_linear_deriv_eval bv ev he k, Complex.ofReal_mul]
      have hprod_ne : (∏ j ∈ Finset.univ.erase k, (bv j + ev j * (-bv k / ev k))) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro j hj h0
        have hjk : j ≠ k := Finset.ne_of_mem_erase hj
        have hreq : -bv j / ev j = -bv k / ev k := by
          have hej := he j
          have h1 : bv j = -(ev j * (-bv k / ev k)) := by linarith
          rw [h1]; field_simp [hej]
        exact hjk (hinj hreq)
      have hekC : (ev k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (he k)
      have hpC : ((∏ j ∈ Finset.univ.erase k, (bv j + ev j * (-bv k / ev k)) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hprod_ne
      have hcancel : ∀ x y z : ℂ, y ≠ 0 → z ≠ 0 → x = x * y / (y * z) * z := by
        intro x y z hy hz; field_simp [hy, hz]
      exact hcancel _ _ _ hekC hpC
    · intro i _ hik
      rw [Polynomial.eval_mul, poly_eval_finset_prod]
      have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
      have h0 : (Polynomial.C (bv k : ℂ) + Polynomial.C (ev k : ℂ) * Polynomial.X).eval
          ((-bv k / ev k : ℝ) : ℂ) = 0 := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          ← Complex.ofReal_mul, ← Complex.ofReal_add]
        have : bv k + ev k * (-bv k / ev k) = 0 := by field_simp [he k]; ring
        rw [this, Complex.ofReal_zero]
      rw [Finset.prod_eq_zero hk_mem h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  -- Both `f` and `R` have degree `< d` (or `d = 0`, in which case both are `0`).
  by_cases hd0 : d = 0
  · subst hd0
    have hf0 : f = 0 := by rcases hf with h | h; exact h; omega
    simp [hf0]
  have hR_deg : R.natDegree < d := by
    have hterm_deg : ∀ i : Fin d,
        (Polynomial.C (f.eval ((-bv i / ev i : ℝ) : ℂ) * (ev i : ℂ) /
          ((a.derivative.eval (-bv i / ev i) : ℝ) : ℂ)) *
        ∏ j ∈ Finset.univ.erase i, (Polynomial.C (bv j : ℂ) + Polynomial.C (ev j : ℂ) * Polynomial.X)).natDegree ≤ d - 1 := by
      intro i
      let P_i : Polynomial ℂ :=
        ∏ j ∈ Finset.univ.erase i, (Polynomial.C (bv j : ℂ) + Polynomial.C (ev j : ℂ) * Polynomial.X)
      have h1 : P_i.natDegree ≤ d - 1 := by
        calc P_i.natDegree
            ≤ ∑ j ∈ Finset.univ.erase i,
                (Polynomial.C (bv j : ℂ) + Polynomial.C (ev j : ℂ) * Polynomial.X).natDegree :=
              Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
              refine Finset.sum_le_sum fun j _ => ?_
              exact (Polynomial.natDegree_add_le _ _).trans (by
                rw [Polynomial.natDegree_C]
                have : (Polynomial.C (ev j : ℂ) * Polynomial.X).natDegree ≤ 1 := by
                  calc (Polynomial.C (ev j : ℂ) * Polynomial.X).natDegree
                      ≤ (Polynomial.C (ev j : ℂ)).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
                    _ = 1 := by simp
                omega)
          _ = d - 1 := by simp [Finset.card_erase_of_mem]
      change (Polynomial.C _ * P_i).natDegree ≤ d - 1
      calc (Polynomial.C _ * P_i).natDegree
          ≤ (Polynomial.C _).natDegree + P_i.natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + (d - 1) := by rw [Polynomial.natDegree_C]; omega
        _ = d - 1 := by omega
    have hle : R.natDegree ≤ d - 1 :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => hterm_deg i
    omega
  -- `f - R` vanishes at `d` distinct points and has `natDegree < d`, so `f - R = 0`!
  by_contra hne
  have hsub_ne : f - R ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg : (f - R).natDegree < d := by
    have hf_deg : f.natDegree < d := by
      rcases hf with h0 | hlt
      · rw [h0, Polynomial.natDegree_zero]; omega
      · exact hlt
    exact (Polynomial.natDegree_sub_le f R).trans_lt (max_lt hf_deg hR_deg)
  let roots_set : Finset ℂ := Finset.univ.image (fun i : Fin d => ((-bv i / ev i : ℝ) : ℂ))
  have hcard : roots_set.card = d := by
    dsimp only [roots_set]
    rw [Finset.card_image_of_injective _ (fun i j h => hinj (Complex.ofReal_injective h)),
        Finset.card_fin]
  have hsub_roots : roots_set.val ≤ (f - R).roots := by
    rw [Multiset.le_iff_subset roots_set.nodup]
    intro z hz
    rw [Finset.mem_val, Finset.mem_image] at hz
    obtain ⟨k, _, rfl⟩ := hz
    rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def, Polynomial.eval_sub, hagree k, sub_self]
  have hle_deg : Multiset.card roots_set.val ≤ (f - R).natDegree :=
    (Multiset.card_le_card hsub_roots).trans (Polynomial.card_roots' (f - R))
  have hval_card : Multiset.card roots_set.val = d := hcard
  omega

/-- Helper lemma factoring out `dd.eval t` from the Lagrange identity without unfolding `u, v`. -/
private lemma eval_dd_of_lagrange {d : ℕ} (bv ev : Fin d → ℝ) (u v : Fin d → ℂ)
    (t : ℝ) (a_t b_t c_t dd_t : ℝ) (p_t : ℂ)
    (ha : a_t = ∏ i : Fin d, (bv i + ev i * t))
    (ha_pos : 0 < a_t)
    (hb : b_t = ∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, (bv j + ev j * t)) * Complex.normSq (u i))
    (hc : c_t = ∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, (bv j + ev j * t)) * Complex.normSq (v i))
    (hp : p_t = ∑ i : Fin d, (((∏ j ∈ Finset.univ.erase i, (bv j + ev j * t) : ℝ) : ℂ) * star (u i) * v i))
    (hΔ : b_t * c_t - a_t * dd_t = Complex.normSq p_t) :
    dd_t = (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
      (∏ k ∈ (Finset.univ.erase i).erase j, (bv k + ev k * t)) *
        Complex.normSq (u i * v j - u j * v i) := by
  let wt (i : Fin d) : ℝ := ∏ j ∈ Finset.univ.erase i, (bv j + ev j * t)
  have hlag := complex_weighted_lagrange_id wt u v
  change (∑ i : Fin d, wt i * Complex.normSq (u i)) * (∑ j : Fin d, wt j * Complex.normSq (v j)) -
      Complex.normSq (∑ i : Fin d, (wt i : ℂ) * star (u i) * v i) = _ at hlag
  rw [← hb, ← hc, ← hp, ← hΔ] at hlag
  have hprod_pair : ∀ (i : Fin d) (j : Fin d), j ∈ Finset.univ.erase i →
      wt i * wt j = a_t * ∏ k ∈ (Finset.univ.erase i).erase j, (bv k + ev k * t) := by
    intro i j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hset : (Finset.univ.erase j).erase i = (Finset.univ.erase i).erase j := by
      ext k; simp only [Finset.mem_erase]; tauto
    have h1 : wt i = (bv j + ev j * t) * ∏ k ∈ (Finset.univ.erase i).erase j, (bv k + ev k * t) :=
      (Finset.mul_prod_erase (Finset.univ.erase i) _ hj).symm
    have h2 : wt j = (bv i + ev i * t) * ∏ k ∈ (Finset.univ.erase i).erase j, (bv k + ev k * t) := by
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
      have := (Finset.mul_prod_erase (Finset.univ.erase j) (fun k => bv k + ev k * t) hi_mem).symm
      simpa [wt, hset] using this
    have h3 : a_t = (bv i + ev i * t) * (bv j + ev j * t) *
        ∏ k ∈ (Finset.univ.erase i).erase j, (bv k + ev k * t) := by
      rw [ha, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      change (bv i + ev i * t) * wt i = _
      rw [h1]; ring
    rw [h1, h2, h3]; ring
  have hrhs_eq :
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        wt i * wt j * Complex.normSq (u i * v j - u j * v i) =
      a_t * ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        (∏ k ∈ (Finset.univ.erase i).erase j, (bv k + ev k * t)) *
          Complex.normSq (u i * v j - u j * v i)) := by
    rw [mul_left_comm a_t (1 / 2 : ℝ), Finset.mul_sum (s := Finset.univ) (a := a_t)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hprod_pair i j hj]; ring
  have ha_mul : a_t * dd_t =
      a_t * ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        (∏ k ∈ (Finset.univ.erase i).erase j, (bv k + ev k * t)) *
          Complex.normSq (u i * v j - u j * v i)) := by
    linarith [hlag, hrhs_eq]
  exact mul_left_cancel₀ (ne_of_gt ha_pos) ha_mul

/-- **Simple-Root Real-Stable 4-Tuple Lower-Cutoff `RR₂` Theorem**:
Given `a(t) = ∏ i, (b_i + e_i t)` with `0 < b_i, 0 < e_i` and distinct roots `r_i = -b_i / e_i`,
and `b, c, dd : Polynomial ℝ` with `deg b, deg c < d`, positive partial-fraction residues at `r_i`,
and the Rayleigh inequality `0 ≤ b(t) c(t) - a(t) dd(t)` for all `t ∈ ℝ`,
the non-Pólya–Schur lower-cutoff `RR₂` inequality holds for **all `α ≤ 1`**:
`(a(1) - (1 - α) a(0)) * (dd(1) - (1 - α) dd(0)) ≤ (b(1) - (1 - α) b(0)) * (c(1) - (1 - α) c(0))`! -/
theorem realStable_bivar_simple_rr2 {d : ℕ} (bv ev : Fin d → ℝ)
    (hb : ∀ i, 0 < bv i) (he : ∀ i, 0 < ev i)
    (hinj : Function.Injective (fun i : Fin d => -bv i / ev i))
    (b c dd : Polynomial ℝ)
    (hb_deg : b = 0 ∨ b.natDegree < d)
    (hc_deg : c = 0 ∨ c.natDegree < d)
    (hdd_deg : dd = 0 ∨ dd.natDegree + 2 ≤ d)
    (hres_b : ∀ i : Fin d,
      0 ≤ ev i * b.eval (-bv i / ev i) /
        (∏ j : Fin d, (Polynomial.C (bv j) + Polynomial.C (ev j) * Polynomial.X)).derivative.eval
          (-bv i / ev i))
    (hres_c : ∀ i : Fin d,
      0 ≤ ev i * c.eval (-bv i / ev i) /
        (∏ j : Fin d, (Polynomial.C (bv j) + Polynomial.C (ev j) * Polynomial.X)).derivative.eval
          (-bv i / ev i))
    (hrayleigh : ∀ t : ℝ,
      0 ≤ b.eval t * c.eval t -
        (∏ j : Fin d, (Polynomial.C (bv j) + Polynomial.C (ev j) * Polynomial.X)).eval t * dd.eval t)
    {α : ℝ} (hα : α ≤ 1) :
    let a : Polynomial ℝ := ∏ j : Fin d, (Polynomial.C (bv j) + Polynomial.C (ev j) * Polynomial.X)
    (a.eval 1 - (1 - α) * a.eval 0) * (dd.eval 1 - (1 - α) * dd.eval 0) ≤
      (b.eval 1 - (1 - α) * b.eval 0) * (c.eval 1 - (1 - α) * c.eval 0) := by
  intro a
  have he_ne : ∀ i, ev i ≠ 0 := fun i => ne_of_gt (he i)
  -- Handle `d = 0` separately (all of `b, c, dd` are `0`).
  by_cases hd0 : d = 0
  · subst hd0
    have hb0 : b = 0 := by rcases hb_deg with h | h; exact h; omega
    have hc0 : c = 0 := by rcases hc_deg with h | h; exact h; omega
    have hdd0 : dd = 0 := by rcases hdd_deg with h | h; exact h; omega
    simp [hb0, hc0, hdd0]
  -- Step 1: Factor `Δ = b * c - a * dd` as `Δ(t) = ‖p(t)‖²` with `p.natDegree < d`.
  let Δ : Polynomial ℝ := b * c - a * dd
  have hΔ_nn : ∀ t : ℝ, 0 ≤ Δ.eval t := fun t => by
    simp only [Δ, Polynomial.eval_sub, Polynomial.eval_mul]; exact hrayleigh t
  obtain ⟨p, hp_deg_le, hp_eq⟩ := nonneg_poly_eq_normSq_eval Δ hΔ_nn
  have ha_deg : a.natDegree ≤ d := by
    calc a.natDegree
        ≤ ∑ j : Fin d, (Polynomial.C (bv j) + Polynomial.C (ev j) * Polynomial.X).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _j : Fin d, 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact (Polynomial.natDegree_add_le _ _).trans (by
            rw [Polynomial.natDegree_C]
            have : (Polynomial.C (ev j) * Polynomial.X).natDegree ≤ 1 := by
              calc (Polynomial.C (ev j) * Polynomial.X).natDegree
                  ≤ (Polynomial.C (ev j)).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
                _ = 1 := by simp
            omega)
      _ = d := by simp
  have hΔ_deg : Δ.natDegree ≤ 2 * (d - 1) := by
    have hbc_deg : (b * c).natDegree ≤ 2 * (d - 1) := by
      rcases hb_deg with rfl | hb_lt
      · simp
      · rcases hc_deg with rfl | hc_lt
        · simp
        · exact (Polynomial.natDegree_mul_le).trans (by omega)
    have hadd_deg : (a * dd).natDegree ≤ 2 * (d - 1) := by
      rcases hdd_deg with rfl | hdd_le
      · simp
      · exact (Polynomial.natDegree_mul_le).trans (by omega)
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hbc_deg hadd_deg)
  have hp_deg : p = 0 ∨ p.natDegree < d := Or.inr (by omega)
  -- Step 2: Define residues `β_i, γ_i ≥ 0` and complex vectors `u, v : Fin d → ℂ`.
  let r (i : Fin d) : ℝ := -bv i / ev i
  let β (i : Fin d) : ℝ := ev i * b.eval (r i) / a.derivative.eval (r i)
  let γ (i : Fin d) : ℝ := ev i * c.eval (r i) / a.derivative.eval (r i)
  let pq (i : Fin d) : ℂ :=
    p.eval (r i : ℂ) * (ev i : ℂ) / ((a.derivative.eval (r i) : ℝ) : ℂ)
  have hpq_normSq (i : Fin d) : Complex.normSq (pq i) = β i * γ i := by
    have ha_root : a.eval (r i) = 0 := by
      dsimp only [a, r]
      rw [poly_eval_finset_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      field_simp [he_ne i]; ring
    have hΔi : Complex.normSq (p.eval (r i : ℂ)) = b.eval (r i) * c.eval (r i) := by
      rw [← hp_eq (r i)]
      simp [Δ, ha_root]
    have ha'_ne : a.derivative.eval (r i) ≠ 0 := by
      dsimp only [a, r]
      rw [prod_linear_deriv_eval bv ev he_ne i]
      apply mul_ne_zero (he_ne i)
      rw [Finset.prod_ne_zero_iff]
      intro j hj h0
      have hjk : j ≠ i := Finset.ne_of_mem_erase hj
      have hreq : -bv j / ev j = -bv i / ev i := by
        have h1 : bv j = -(ev j * (-bv i / ev i)) := by linarith
        rw [h1]; field_simp [he_ne j]
      exact hjk (hinj hreq)
    dsimp only [pq, β, γ]
    rw [map_div₀, map_mul, hΔi, Complex.normSq_ofReal, Complex.normSq_ofReal]
    field_simp [ha'_ne]
  let u (i : Fin d) : ℂ := ((Real.sqrt (β i) : ℝ) : ℂ)
  let v (i : Fin d) : ℂ :=
    if β i = 0 then ((Real.sqrt (γ i) : ℝ) : ℂ) else pq i / ((Real.sqrt (β i) : ℝ) : ℂ)
  have hu_normSq (i : Fin d) : Complex.normSq (u i) = β i := by
    dsimp only [u]; rw [Complex.normSq_ofReal, Real.mul_self_sqrt (hres_b i)]
  have hv_normSq (i : Fin d) : Complex.normSq (v i) = γ i := by
    dsimp only [v]; split_ifs with hβ0
    · rw [Complex.normSq_ofReal, Real.mul_self_sqrt (hres_c i)]
    · rw [map_div₀, hpq_normSq i, Complex.normSq_ofReal, Real.mul_self_sqrt (hres_b i),
          mul_div_cancel_left₀ (γ i) hβ0]
  have huv_prod (i : Fin d) : star (u i) * v i = pq i := by
    dsimp only [u, v]; split_ifs with hβ0
    · have hpq0 : pq i = 0 := by
        rw [← Complex.normSq_eq_zero, hpq_normSq i, hβ0, zero_mul]
      simp [hβ0, hpq0]
    · have hsqrt_ne : ((Real.sqrt (β i) : ℝ) : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero (hres_b i)]; exact hβ0
      simp only [Complex.star_def, Complex.conj_ofReal]
      field_simp [hsqrt_ne]
  -- Step 3: Evaluate `a, b, c, dd` at `t = 0` and `t = 1` via Lagrange interpolation!
  have hb_eval_formula (t : ℝ) :
      b.eval t = ∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, (bv j + ev j * t)) * Complex.normSq (u i) := by
    have hlag := lagrange_interp_linear_factors bv ev he_ne hinj (b.map (algebraMap ℝ ℂ))
      (by rcases hb_deg with rfl | hlt
          · exact Or.inl (by simp)
          · exact Or.inr (by rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ))]; exact hlt))
    have heval := congrArg (fun P : Polynomial ℂ => P.eval (t : ℂ)) hlag
    rw [poly_eval_map_ofReal, poly_eval_finset_sum] at heval
    have hre := congrArg Complex.re heval
    simp only [Complex.ofReal_re] at hre
    rw [hre, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, poly_eval_finset_prod]
    have hbi : (b.map (algebraMap ℝ ℂ)).eval (r i : ℂ) = ((b.eval (r i) : ℝ) : ℂ) :=
      poly_eval_map_ofReal b (r i)
    have hprod : (∏ j ∈ Finset.univ.erase i,
        (Polynomial.C (bv j : ℂ) + Polynomial.C (ev j : ℂ) * Polynomial.X).eval (t : ℂ)) =
        ((∏ j ∈ Finset.univ.erase i, (bv j + ev j * t) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j _ => by simp
    change ((b.map (algebraMap ℝ ℂ)).eval (r i : ℂ) * (ev i : ℂ) /
        ((a.derivative.eval (r i) : ℝ) : ℂ) *
      ∏ j ∈ Finset.univ.erase i,
        (Polynomial.C (bv j : ℂ) + Polynomial.C (ev j : ℂ) * Polynomial.X).eval (t : ℂ)).re = _
    rw [hbi, hprod, ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_mul,
        Complex.ofReal_re, hu_normSq i]
    dsimp only [β]; ring
  have hc_eval_formula (t : ℝ) :
      c.eval t = ∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, (bv j + ev j * t)) * Complex.normSq (v i) := by
    have hlag := lagrange_interp_linear_factors bv ev he_ne hinj (c.map (algebraMap ℝ ℂ))
      (by rcases hc_deg with rfl | hlt
          · exact Or.inl (by simp)
          · exact Or.inr (by rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ))]; exact hlt))
    have heval := congrArg (fun P : Polynomial ℂ => P.eval (t : ℂ)) hlag
    rw [poly_eval_map_ofReal, poly_eval_finset_sum] at heval
    have hre := congrArg Complex.re heval
    simp only [Complex.ofReal_re] at hre
    rw [hre, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, poly_eval_finset_prod]
    have hci : (c.map (algebraMap ℝ ℂ)).eval (r i : ℂ) = ((c.eval (r i) : ℝ) : ℂ) :=
      poly_eval_map_ofReal c (r i)
    have hprod : (∏ j ∈ Finset.univ.erase i,
        (Polynomial.C (bv j : ℂ) + Polynomial.C (ev j : ℂ) * Polynomial.X).eval (t : ℂ)) =
        ((∏ j ∈ Finset.univ.erase i, (bv j + ev j * t) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j _ => by simp
    change ((c.map (algebraMap ℝ ℂ)).eval (r i : ℂ) * (ev i : ℂ) /
        ((a.derivative.eval (r i) : ℝ) : ℂ) *
      ∏ j ∈ Finset.univ.erase i,
        (Polynomial.C (bv j : ℂ) + Polynomial.C (ev j : ℂ) * Polynomial.X).eval (t : ℂ)).re = _
    rw [hci, hprod, ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_mul,
        Complex.ofReal_re, hv_normSq i]
    dsimp only [γ]; ring
  have hp_eval_formula (t : ℝ) :
      p.eval (t : ℂ) = ∑ i : Fin d,
        (((∏ j ∈ Finset.univ.erase i, (bv j + ev j * t) : ℝ) : ℂ) * star (u i) * v i) := by
    have hlag := lagrange_interp_linear_factors bv ev he_ne hinj p hp_deg
    have heval := congrArg (fun P : Polynomial ℂ => P.eval (t : ℂ)) hlag
    rw [poly_eval_finset_sum] at heval
    rw [heval]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, poly_eval_finset_prod]
    have hprod : (∏ j ∈ Finset.univ.erase i,
        (Polynomial.C (bv j : ℂ) + Polynomial.C (ev j : ℂ) * Polynomial.X).eval (t : ℂ)) =
        ((∏ j ∈ Finset.univ.erase i, (bv j + ev j * t) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j _ => by simp
    change pq i * ∏ j ∈ Finset.univ.erase i, _ = _
    rw [hprod, ← huv_prod i]; ring
  have ha_eval_formula (t : ℝ) : a.eval t = ∏ i : Fin d, (bv i + ev i * t) := by
    dsimp only [a]; rw [poly_eval_finset_prod]
    refine Finset.prod_congr rfl fun i _ => by simp
  have hdd_eval_formula (t : ℝ) (ht : 0 ≤ t) :
      dd.eval t = (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        (∏ k ∈ (Finset.univ.erase i).erase j, (bv k + ev k * t)) *
          Complex.normSq (u i * v j - u j * v i) := by
    have hat_pos : 0 < a.eval t := by
      rw [ha_eval_formula t]
      exact Finset.prod_pos fun i _ => by linarith [hb i, mul_nonneg (le_of_lt (he i)) ht]
    exact eval_dd_of_lagrange bv ev u v t (a.eval t) (b.eval t) (c.eval t) (dd.eval t) (p.eval (t : ℂ))
      (ha_eval_formula t) hat_pos (hb_eval_formula t) (hc_eval_formula t) (hp_eval_formula t)
      (by simpa [Δ] using hp_eq t)
  -- Step 4: Apply `diag_complex_lower_cutoff_rr2`!
  have hrr2 := diag_complex_lower_cutoff_rr2 bv ev (fun i => le_of_lt (hb i))
    (fun i => le_of_lt (he i)) u v hα
  dsimp only at hrr2
  have hM00 : a.eval 1 - (1 - α) * a.eval 0 =
      (∏ i : Fin d, (bv i + ev i)) - (1 - α) * (∏ i : Fin d, bv i) := by
    rw [ha_eval_formula 1, ha_eval_formula 0]; simp
  have hM10 : b.eval 1 - (1 - α) * b.eval 0 =
      ∑ i : Fin d, ((∏ j ∈ Finset.univ.erase i, (bv j + ev j)) -
        (1 - α) * (∏ j ∈ Finset.univ.erase i, bv j)) * Complex.normSq (u i) := by
    rw [hb_eval_formula 1, hb_eval_formula 0, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by simp; ring
  have hM01 : c.eval 1 - (1 - α) * c.eval 0 =
      ∑ i : Fin d, ((∏ j ∈ Finset.univ.erase i, (bv j + ev j)) -
        (1 - α) * (∏ j ∈ Finset.univ.erase i, bv j)) * Complex.normSq (v i) := by
    rw [hc_eval_formula 1, hc_eval_formula 0, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by simp; ring
  have hM11 : dd.eval 1 - (1 - α) * dd.eval 0 =
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        ((∏ k ∈ (Finset.univ.erase i).erase j, (bv k + ev k)) -
          (1 - α) * (∏ k ∈ (Finset.univ.erase i).erase j, bv k)) *
          Complex.normSq (u i * v j - u j * v i) := by
    rw [hdd_eval_formula 1 (by norm_num), hdd_eval_formula 0 (by norm_num)]
    rw [show (1 - α) * ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
          (∏ k ∈ (Finset.univ.erase i).erase j, (bv k + ev k * 0)) *
            Complex.normSq (u i * v j - u j * v i)) =
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
          (1 - α) * (∏ k ∈ (Finset.univ.erase i).erase j, bv k) *
            Complex.normSq (u i * v j - u j * v i) by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp; ring]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by simp; ring
  rw [hM00, hM10, hM01, hM11]
  exact hrr2

/-! ## Part 4: Nuij Perturbation & General Real-Stable 4-Tuple Theorem -/

/-- Real stability of an `(x, y)`-multiaffine 3-variable polynomial
`f(x, y, t) = a(t) + b(t) x + c(t) y + dd(t) x y`. -/
def IsBivarRealStable (a b c dd : Polynomial ℝ) : Prop :=
  ∀ x y t : ℂ, 0 < x.im → 0 < y.im → 0 < t.im →
    (a.map (algebraMap ℝ ℂ)).eval t +
    (b.map (algebraMap ℝ ℂ)).eval t * x +
    (c.map (algebraMap ℝ ℂ)).eval t * y +
    (dd.map (algebraMap ℝ ℂ)).eval t * x * y ≠ 0

lemma isBivarRealStable_swap {a b c dd : Polynomial ℝ} (h : IsBivarRealStable a b c dd) :
    IsBivarRealStable a c b dd := by
  intro x y t hx hy ht h0
  apply h y x t hy hx ht
  linear_combination h0

/-- **5-Line Proof of the Rayleigh Inequality `b(t) c(t) - a(t) dd(t) ≥ 0` on `ℝ`**:
If `b(t) c(t) < a(t) dd(t)` at some `t ∈ ℝ`, then setting `x = I` and solving for `y(ε)` at
`t + i ε` yields `y(0).im = (a(t) dd(t) - b(t) c(t)) / (c(t)² + dd(t)²) > 0`, contradicting
`IsBivarRealStable` for small `ε > 0`. -/
theorem rayleigh_of_isBivarRealStable {a b c dd : Polynomial ℝ}
    (hRS : IsBivarRealStable a b c dd) (t : ℝ) :
    0 ≤ b.eval t * c.eval t - a.eval t * dd.eval t := by
  by_contra hlt
  push Not at hlt
  have hcd_pos : 0 < c.eval t ^ 2 + dd.eval t ^ 2 := by
    by_contra hle
    push Not at hle
    have hc0 : c.eval t = 0 := by nlinarith [sq_nonneg (c.eval t), sq_nonneg (dd.eval t)]
    have hd0 : dd.eval t = 0 := by nlinarith [sq_nonneg (c.eval t), sq_nonneg (dd.eval t)]
    rw [hc0, hd0] at hlt; linarith
  let num (ε : ℝ) : ℂ :=
    -((a.map (algebraMap ℝ ℂ)).eval ((t : ℂ) + (ε : ℂ) * Complex.I) +
      (b.map (algebraMap ℝ ℂ)).eval ((t : ℂ) + (ε : ℂ) * Complex.I) * Complex.I)
  let den (ε : ℝ) : ℂ :=
    (c.map (algebraMap ℝ ℂ)).eval ((t : ℂ) + (ε : ℂ) * Complex.I) +
    (dd.map (algebraMap ℝ ℂ)).eval ((t : ℂ) + (ε : ℂ) * Complex.I) * Complex.I
  have hden0 : den 0 = ((c.eval t : ℝ) : ℂ) + ((dd.eval t : ℝ) : ℂ) * Complex.I := by
    simp only [den, Complex.ofReal_zero, zero_mul, add_zero, poly_eval_map_ofReal]
  have hnum0 : num 0 = -(((a.eval t : ℝ) : ℂ) + ((b.eval t : ℝ) : ℂ) * Complex.I) := by
    simp only [num, Complex.ofReal_zero, zero_mul, add_zero, poly_eval_map_ofReal]
  have hden0_ne : den 0 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re (hden0.symm.trans h0)
    have him := congrArg Complex.im (hden0.symm.trans h0)
    simp at hre him
    rw [hre, him] at hcd_pos; norm_num at hcd_pos
  have hy0_im : 0 < (num 0 / den 0).im := by
    rw [hnum0, hden0, Complex.div_im]
    have hns : Complex.normSq (((c.eval t : ℝ) : ℂ) + ((dd.eval t : ℝ) : ℂ) * Complex.I) =
        c.eval t ^ 2 + dd.eval t ^ 2 := by
      simp [Complex.normSq_apply, sq]
    rw [hns]
    have htop : (-(((a.eval t : ℝ) : ℂ) + ((b.eval t : ℝ) : ℂ) * Complex.I)).im *
        (((c.eval t : ℝ) : ℂ) + ((dd.eval t : ℝ) : ℂ) * Complex.I).re -
        (-(((a.eval t : ℝ) : ℂ) + ((b.eval t : ℝ) : ℂ) * Complex.I)).re *
        (((c.eval t : ℝ) : ℂ) + ((dd.eval t : ℝ) : ℂ) * Complex.I).im =
        a.eval t * dd.eval t - b.eval t * c.eval t := by
      simp; ring
    rw [show (-(((a.eval t : ℝ) : ℂ) + ((b.eval t : ℝ) : ℂ) * Complex.I)).im *
          (((c.eval t : ℝ) : ℂ) + ((dd.eval t : ℝ) : ℂ) * Complex.I).re / (c.eval t ^ 2 + dd.eval t ^ 2) -
        (-(((a.eval t : ℝ) : ℂ) + ((b.eval t : ℝ) : ℂ) * Complex.I)).re *
          (((c.eval t : ℝ) : ℂ) + ((dd.eval t : ℝ) : ℂ) * Complex.I).im / (c.eval t ^ 2 + dd.eval t ^ 2) =
        (a.eval t * dd.eval t - b.eval t * c.eval t) / (c.eval t ^ 2 + dd.eval t ^ 2) by
      rw [← sub_div, htop]]
    exact div_pos (by linarith) hcd_pos
  have hcont_t : Continuous (fun ε : ℝ => (t : ℂ) + (ε : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcont_num : Continuous num :=
    (((a.map (algebraMap ℝ ℂ)).continuous.comp hcont_t).add
      (((b.map (algebraMap ℝ ℂ)).continuous.comp hcont_t).mul continuous_const)).neg
  have hcont_den : Continuous den :=
    ((c.map (algebraMap ℝ ℂ)).continuous.comp hcont_t).add
      (((dd.map (algebraMap ℝ ℂ)).continuous.comp hcont_t).mul continuous_const)
  have hcont_im : ContinuousAt (fun ε : ℝ => (num ε / den ε).im) 0 :=
    Complex.continuous_im.continuousAt.comp (hcont_num.continuousAt.div hcont_den.continuousAt hden0_ne)
  have hcont_den_ne : ContinuousAt den 0 := hcont_den.continuousAt
  have hev1 : ∀ᶠ ε : ℝ in nhds 0, 0 < (num ε / den ε).im :=
    hcont_im.eventually (isOpen_Ioi.mem_nhds hy0_im)
  have hev2 : ∀ᶠ ε : ℝ in nhds 0, den ε ≠ 0 :=
    hcont_den_ne.eventually (isOpen_ne.mem_nhds hden0_ne)
  have hmem : {ε : ℝ | 0 < (num ε / den ε).im ∧ den ε ≠ 0} ∈ nhds 0 :=
    Filter.inter_mem hev1 hev2
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hmem
  let ε := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hε_mem : ε ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]; dsimp only [ε]; linarith
  obtain ⟨hy_im, hden_ne⟩ := hball hε_mem
  have ht_im : 0 < ((t : ℂ) + (ε : ℂ) * Complex.I).im := by simp [hε_pos]
  apply hRS Complex.I (num ε / den ε) ((t : ℂ) + (ε : ℂ) * Complex.I) (by simp) hy_im ht_im
  have hgoal :
      (a.map (algebraMap ℝ ℂ)).eval ((t : ℂ) + (ε : ℂ) * Complex.I) +
      (b.map (algebraMap ℝ ℂ)).eval ((t : ℂ) + (ε : ℂ) * Complex.I) * Complex.I +
      (c.map (algebraMap ℝ ℂ)).eval ((t : ℂ) + (ε : ℂ) * Complex.I) * (num ε / den ε) +
      (dd.map (algebraMap ℝ ℂ)).eval ((t : ℂ) + (ε : ℂ) * Complex.I) * Complex.I * (num ε / den ε) =
      -num ε + den ε * (num ε / den ε) := by
    dsimp only [num, den]; ring
  rw [hgoal, mul_div_cancel₀ _ hden_ne, neg_add_cancel]

/-- **5-Line Proof of Nonnegative Partial-Fraction Residues**:
If `IsBivarRealStable a b c dd`, `a.eval r = 0`, `a.derivative.eval r ≠ 0`, and `0 < e`,
then `0 ≤ e * b.eval r / a.derivative.eval r`. -/
theorem residue_nonneg_of_isBivarRealStable {a b c dd : Polynomial ℝ}
    (hRS : IsBivarRealStable a b c dd) {r e : ℝ} (hr : a.eval r = 0)
    (_ha' : a.derivative.eval r ≠ 0) (he : 0 < e) :
    0 ≤ e * b.eval r / a.derivative.eval r := by
  by_contra hlt
  push Not at hlt
  have hba_neg : b.eval r / a.derivative.eval r < 0 := by
    have : e * (b.eval r / a.derivative.eval r) < 0 := by rwa [← mul_div_assoc]
    exact neg_of_mul_neg_right this (le_of_lt he)
  have hb_ne : b.eval r ≠ 0 := by
    intro h0; rw [h0, zero_div] at hba_neg; exact lt_irrefl 0 hba_neg
  have hneg_pos : 0 < -(a.derivative.eval r / b.eval r) := by
    have : a.derivative.eval r / b.eval r < 0 := by
      have h1 : (b.eval r / a.derivative.eval r)⁻¹ < 0 := inv_lt_zero.mpr hba_neg
      simpa [inv_div] using h1
    linarith
  obtain ⟨q, ha_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  have hqr : q.eval r = a.derivative.eval r := by
    have hderiv := congrArg Polynomial.derivative ha_eq
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul] at hderiv
    have hev := congrArg (fun P => P.eval r) hderiv
    simp at hev
    exact hev.symm
  let t (ε : ℝ) : ℂ := (r : ℂ) + (ε : ℂ) * Complex.I
  let num0 (ε : ℝ) : ℂ := -Complex.I * (q.map (algebraMap ℝ ℂ)).eval (t ε)
  let den0 (ε : ℝ) : ℂ := (b.map (algebraMap ℝ ℂ)).eval (t ε)
  have hden0_0 : den0 0 ≠ 0 := by
    dsimp only [den0, t]
    rw [Complex.ofReal_zero, zero_mul, add_zero, poly_eval_map_ofReal]
    exact Complex.ofReal_ne_zero.mpr hb_ne
  have hratio_im : 0 < (num0 0 / den0 0).im := by
    simp only [num0, den0, t, Complex.ofReal_zero, zero_mul, add_zero, poly_eval_map_ofReal, hqr]
    rw [show -Complex.I * ((a.derivative.eval r : ℝ) : ℂ) / ((b.eval r : ℝ) : ℂ) =
        ((-(a.derivative.eval r / b.eval r) : ℝ) : ℂ) * Complex.I by
      simp [Complex.ofReal_neg, Complex.ofReal_div]; ring]
    simp [hneg_pos]
  have hcont_t : Continuous t :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcont_num0 : Continuous num0 :=
    continuous_const.mul ((q.map (algebraMap ℝ ℂ)).continuous.comp hcont_t)
  have hcont_den0 : Continuous den0 := (b.map (algebraMap ℝ ℂ)).continuous.comp hcont_t
  have hcont_im0 : ContinuousAt (fun ε : ℝ => (num0 ε / den0 ε).im) 0 :=
    Complex.continuous_im.continuousAt.comp (hcont_num0.continuousAt.div hcont_den0.continuousAt hden0_0)
  have hmem0 : {ε : ℝ | 0 < (num0 ε / den0 ε).im ∧ den0 ε ≠ 0} ∈ nhds 0 :=
    Filter.inter_mem (hcont_im0.eventually (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hratio_im)))
      (hcont_den0.continuousAt.eventually (isOpen_ne.mem_nhds hden0_0))
  obtain ⟨δ₀, hδ₀_pos, hball0⟩ := Metric.mem_nhds_iff.mp hmem0
  let ε := δ₀ / 2
  have hε_pos : 0 < ε := half_pos hδ₀_pos
  obtain ⟨him_ratio, hden_ε_ne⟩ := hball0 (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]; dsimp only [ε]; linarith)
  -- Fix `ε > 0`; now perturb `y = δ * I` with tiny `δ > 0`!
  let xδ (δ : ℝ) : ℂ :=
    -((a.map (algebraMap ℝ ℂ)).eval (t ε) +
      (c.map (algebraMap ℝ ℂ)).eval (t ε) * ((δ : ℂ) * Complex.I)) /
    ((b.map (algebraMap ℝ ℂ)).eval (t ε) +
      (dd.map (algebraMap ℝ ℂ)).eval (t ε) * ((δ : ℂ) * Complex.I))
  have hx0 : xδ 0 = (ε : ℂ) * (num0 ε / den0 ε) := by
    have ha_t : (a.map (algebraMap ℝ ℂ)).eval (t ε) =
        (ε : ℂ) * Complex.I * (q.map (algebraMap ℝ ℂ)).eval (t ε) := by
      rw [ha_eq, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
          Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      change ((r : ℂ) + (ε : ℂ) * Complex.I - (r : ℂ)) * _ = _
      ring
    simp only [xδ, Complex.ofReal_zero, zero_mul, mul_zero, add_zero, ha_t, num0, den0]
    ring
  have hx0_im : 0 < (xδ 0).im := by
    rw [hx0, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos hε_pos him_ratio
  let denδ (δ : ℝ) : ℂ :=
    (b.map (algebraMap ℝ ℂ)).eval (t ε) +
    (dd.map (algebraMap ℝ ℂ)).eval (t ε) * ((δ : ℂ) * Complex.I)
  have hdenδ0 : denδ 0 ≠ 0 := by simpa [denδ, den0] using hden_ε_ne
  have hcont_denδ : Continuous denδ :=
    continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.mul continuous_const))
  have hcont_numδ : Continuous (fun δ : ℝ =>
      -((a.map (algebraMap ℝ ℂ)).eval (t ε) +
        (c.map (algebraMap ℝ ℂ)).eval (t ε) * ((δ : ℂ) * Complex.I))) :=
    (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.mul continuous_const))).neg
  have hcont_xδ_im : ContinuousAt (fun δ : ℝ => (xδ δ).im) 0 :=
    Complex.continuous_im.continuousAt.comp (hcont_numδ.continuousAt.div hcont_denδ.continuousAt hdenδ0)
  have hmem1 : {δ : ℝ | 0 < (xδ δ).im ∧ denδ δ ≠ 0} ∈ nhds 0 :=
    Filter.inter_mem (hcont_xδ_im.eventually (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx0_im)))
      (hcont_denδ.continuousAt.eventually (isOpen_ne.mem_nhds hdenδ0))
  obtain ⟨δ₁, hδ₁_pos, hball1⟩ := Metric.mem_nhds_iff.mp hmem1
  let δ := δ₁ / 2
  have hδ_pos : 0 < δ := half_pos hδ₁_pos
  obtain ⟨hx_im, hden_δ_ne⟩ := hball1 (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; dsimp only [δ]; linarith)
  apply hRS (xδ δ) ((δ : ℂ) * Complex.I) (t ε) hx_im (by simp [hδ_pos]) (by simp [t, hε_pos])
  have hgoal :
      (a.map (algebraMap ℝ ℂ)).eval (t ε) +
      (b.map (algebraMap ℝ ℂ)).eval (t ε) * xδ δ +
      (c.map (algebraMap ℝ ℂ)).eval (t ε) * ((δ : ℂ) * Complex.I) +
      (dd.map (algebraMap ℝ ℂ)).eval (t ε) * xδ δ * ((δ : ℂ) * Complex.I) =
      ((a.map (algebraMap ℝ ℂ)).eval (t ε) +
        (c.map (algebraMap ℝ ℂ)).eval (t ε) * ((δ : ℂ) * Complex.I)) +
      denδ δ * xδ δ := by
    dsimp only [denδ]; ring
  rw [hgoal]
  have hmul_x : denδ δ * xδ δ =
      -((a.map (algebraMap ℝ ℂ)).eval (t ε) +
        (c.map (algebraMap ℝ ℂ)).eval (t ε) * ((δ : ℂ) * Complex.I)) := by
    dsimp only [xδ, denδ]
    exact mul_div_cancel₀ _ hden_δ_ne
  rw [hmul_x, add_neg_cancel]

/-- **Nuij's Operator `g ↦ g + ε g'` Preserves Upper-Half-Plane Non-Vanishing**:
For any `g : Polynomial ℂ` with no root in `ℍ` (`∀ t, 0 < t.im → g.eval t ≠ 0`) and any `ε > 0`,
`g + ε g'` also has no root in `ℍ`. -/
theorem nuij_step_uhp (g : Polynomial ℂ) (hg : ∀ t : ℂ, 0 < t.im → g.eval t ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (t : ℂ) (ht : 0 < t.im) :
    (g + Polynomial.C (ε : ℂ) * g.derivative).eval t ≠ 0 := by
  have hg_ne : g ≠ 0 := fun h0 => hg t ht (by simp [h0])
  have hgt_ne : g.eval t ≠ 0 := hg t ht
  -- Factor `g` over `ℂ` into linear factors via `IsAlgClosed.splits`.
  have hsplit : g = Polynomial.C g.leadingCoeff * (g.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits g)).symm).symm
  -- Logarithmic derivative identity: `g'(t) / g(t) = ∑ r ∈ g.roots, (t - r)⁻¹`.
  have hlogderiv : ∀ s : Multiset ℂ, (∀ r ∈ s, t - r ≠ 0) →
      (s.map (fun r => Polynomial.X - Polynomial.C r)).prod.derivative.eval t /
        (s.map (fun r => Polynomial.X - Polynomial.C r)).prod.eval t =
      (s.map (fun r => (t - r)⁻¹)).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp [Polynomial.eval_one]
    | cons a s ih =>
      intro hne
      have hta : t - a ≠ 0 := hne a (Multiset.mem_cons_self a s)
      have hs_ne : ∀ r ∈ s, t - r ≠ 0 := fun r hr => hne r (Multiset.mem_cons_of_mem hr)
      have hprod_ne : (s.map (fun r => Polynomial.X - Polynomial.C r)).prod.eval t ≠ 0 := by
        rw [Polynomial.eval_multiset_prod]
        intro h0
        have hmem0 := Multiset.prod_eq_zero_iff.mp h0
        rw [Multiset.mem_map] at hmem0
        obtain ⟨P, hP, hP0⟩ := hmem0
        rw [Multiset.mem_map] at hP
        obtain ⟨r, hr, rfl⟩ := hP
        exact hs_ne r hr (by simpa using hP0)
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.derivative_mul,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
        one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Multiset.sum_cons]
      have halg : ∀ p p' u : ℂ, u ≠ 0 → p ≠ 0 → (p + u * p') / (u * p) = u⁻¹ + p' / p := by
        intro p p' u hu hp; field_simp [hu, hp]
      rw [halg _ _ _ hta hprod_ne, ih hs_ne]
  have hroots_im : ∀ r ∈ g.roots, r.im ≤ 0 := by
    intro r hr
    by_contra hpos
    push Not at hpos
    exact hg r hpos ((Polynomial.mem_roots hg_ne).mp hr)
  have hroots_ne : ∀ r ∈ g.roots, t - r ≠ 0 := by
    intro r hr h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.zero_im] at him
    linarith [hroots_im r hr]
  have hgt_deriv : g.derivative.eval t / g.eval t = (g.roots.map (fun r => (t - r)⁻¹)).sum := by
    have hlead : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
    conv_lhs => rw [hsplit]
    rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_C, mul_div_mul_left _ _ hlead]
    exact hlogderiv g.roots hroots_ne
  intro h0
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at h0
  have hquot : g.derivative.eval t / g.eval t = -(ε : ℂ)⁻¹ := by
    have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hε)
    field_simp [hgt_ne, hεC]
    linear_combination h0
  have him_rhs : (-(ε : ℂ)⁻¹).im = 0 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_neg, Complex.ofReal_im]
  by_cases hremp : g.roots = 0
  · rw [hremp, Multiset.map_zero, Multiset.sum_zero] at hgt_deriv
    rw [hgt_deriv] at hquot
    have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hε)
    exact inv_ne_zero hεC (neg_eq_zero.mp hquot.symm)
  · obtain ⟨r₀, hr₀⟩ := Multiset.exists_mem_of_ne_zero hremp
    have hterm_neg : ∀ r ∈ g.roots, ((t - r)⁻¹).im < 0 := by
      intro r hr
      rw [Complex.inv_im]
      have hpos_im : 0 < (t - r).im := by simp only [Complex.sub_im]; linarith [hroots_im r hr]
      have hpos_ns : 0 < Complex.normSq (t - r) := Complex.normSq_pos.mpr (hroots_ne r hr)
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos_im) hpos_ns
    have hsum_neg : ((g.roots.map (fun r => (t - r)⁻¹)).sum).im < 0 := by
      have him_sum : ∀ s : Multiset ℂ, (∀ z ∈ s, z.im < 0) → s ≠ 0 → s.sum.im < 0 := by
        intro s
        induction s using Multiset.induction_on with
        | empty => intro _ hne; exact absurd rfl hne
        | cons z s ih =>
          intro hneg _
          rw [Multiset.sum_cons, Complex.add_im]
          have hz := hneg z (Multiset.mem_cons_self z s)
          by_cases hs0 : s = 0
          · subst hs0; simp [hz]
          · linarith [ih (fun w hw => hneg w (Multiset.mem_cons_of_mem hw)) hs0]
      apply him_sum
      · intro z hz; rw [Multiset.mem_map] at hz; obtain ⟨r, hr, rfl⟩ := hz; exact hterm_neg r hr
      · simp [hremp]
    rw [← hgt_deriv, hquot, him_rhs] at hsum_neg
    exact lt_irrefl 0 hsum_neg

/-- **Nuij's Operator Preserves `IsBivarRealStable`**:
For any `ε > 0`, `a + ε a', b + ε b', c + ε c', dd + ε dd'` is still `IsBivarRealStable`. -/
theorem nuij_step_isBivarRealStable {a b c dd : Polynomial ℝ}
    (hRS : IsBivarRealStable a b c dd) {ε : ℝ} (hε : 0 < ε) :
    IsBivarRealStable (a + Polynomial.C ε * a.derivative)
      (b + Polynomial.C ε * b.derivative)
      (c + Polynomial.C ε * c.derivative)
      (dd + Polynomial.C ε * dd.derivative) := by
  intro x y t hx hy ht
  let g : Polynomial ℂ :=
    a.map (algebraMap ℝ ℂ) +
    Polynomial.C x * b.map (algebraMap ℝ ℂ) +
    Polynomial.C y * c.map (algebraMap ℝ ℂ) +
    Polynomial.C (x * y) * dd.map (algebraMap ℝ ℂ)
  have hg : ∀ s : ℂ, 0 < s.im → g.eval s ≠ 0 := by
    intro s hs
    have h := hRS x y s hx hy hs
    simp only [g, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    intro h0; apply h; linear_combination h0
  have hstep := nuij_step_uhp g hg hε t ht
  have heq : (g + Polynomial.C (ε : ℂ) * g.derivative).eval t =
      ((a + Polynomial.C ε * a.derivative).map (algebraMap ℝ ℂ)).eval t +
      ((b + Polynomial.C ε * b.derivative).map (algebraMap ℝ ℂ)).eval t * x +
      ((c + Polynomial.C ε * c.derivative).map (algebraMap ℝ ℂ)).eval t * y +
      ((dd + Polynomial.C ε * dd.derivative).map (algebraMap ℝ ℂ)).eval t * x * y := by
    have hmap_nuij (p : Polynomial ℝ) :
        ((p + Polynomial.C ε * p.derivative).map (algebraMap ℝ ℂ)).eval t =
        (p.map (algebraMap ℝ ℂ)).eval t + (ε : ℂ) * (p.map (algebraMap ℝ ℂ)).derivative.eval t := by
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.derivative_map,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      rfl
    rw [hmap_nuij a, hmap_nuij b, hmap_nuij c, hmap_nuij dd]
    simp only [g, Polynomial.derivative_add, Polynomial.derivative_C_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  rw [← heq]
  exact hstep

/-- One step of Nuij's operator `p ↦ p + ε p'`. -/
noncomputable def nuijStep (ε : ℝ) (p : Polynomial ℝ) : Polynomial ℝ :=
  p + Polynomial.C ε * p.derivative

/-- `k` iterations of Nuij's operator `p ↦ p + ε p'`. -/
noncomputable def nuijIter (ε : ℝ) : ℕ → Polynomial ℝ → Polynomial ℝ
  | 0, p => p
  | k + 1, p => nuijStep ε (nuijIter ε k p)

lemma nuijIter_zero_eps (k : ℕ) (p : Polynomial ℝ) : nuijIter 0 k p = p := by
  induction k with
  | zero => rfl
  | succ k ih => simp [nuijIter, nuijStep, ih]

lemma nuijIter_zero_poly (ε : ℝ) (k : ℕ) : nuijIter ε k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [nuijIter, nuijStep, ih]

lemma nuijStep_natDegree_eq {a : Polynomial ℝ} (_ha : a ≠ 0) (ε : ℝ) :
    (nuijStep ε a).natDegree = a.natDegree := by
  by_cases h0 : a.natDegree = 0
  · have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hderiv0 : a.derivative = 0 := by
      conv_lhs => rw [hC]
      exact Polynomial.derivative_C
    simp [nuijStep, hderiv0]
  · have hlt : (Polynomial.C ε * a.derivative).natDegree < a.natDegree := by
      calc (Polynomial.C ε * a.derivative).natDegree
          ≤ (Polynomial.C ε).natDegree + a.derivative.natDegree := Polynomial.natDegree_mul_le
        _ = a.derivative.natDegree := by rw [Polynomial.natDegree_C, zero_add]
        _ ≤ a.natDegree - 1 := Polynomial.natDegree_derivative_le a
        _ < a.natDegree := by omega
    exact Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt

lemma nuijStep_leadingCoeff_eq {a : Polynomial ℝ} (ha : a ≠ 0) (ε : ℝ) :
    (nuijStep ε a).leadingCoeff = a.leadingCoeff := by
  by_cases h0 : a.natDegree = 0
  · have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hderiv0 : a.derivative = 0 := by
      conv_lhs => rw [hC]
      exact Polynomial.derivative_C
    simp [nuijStep, hderiv0]
  · have hlt : (Polynomial.C ε * a.derivative).natDegree < a.natDegree := by
      calc (Polynomial.C ε * a.derivative).natDegree
          ≤ (Polynomial.C ε).natDegree + a.derivative.natDegree := Polynomial.natDegree_mul_le
        _ = a.derivative.natDegree := by rw [Polynomial.natDegree_C, zero_add]
        _ ≤ a.natDegree - 1 := Polynomial.natDegree_derivative_le a
        _ < a.natDegree := by omega
    have hdeg_lt : (Polynomial.C ε * a.derivative).degree < a.degree := by
      by_cases h1 : Polynomial.C ε * a.derivative = 0
      · rw [h1, Polynomial.degree_zero, Polynomial.degree_eq_natDegree ha]; exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree h1, Polynomial.degree_eq_natDegree ha]
        exact WithBot.coe_lt_coe.mpr hlt
    rw [nuijStep, add_comm]
    exact Polynomial.leadingCoeff_add_of_degree_lt hdeg_lt

lemma nuijStep_natDegree_le (p : Polynomial ℝ) (ε : ℝ) :
    (nuijStep ε p).natDegree ≤ p.natDegree := by
  by_cases hp : p = 0
  · simp [nuijStep, hp]
  · exact le_of_eq (nuijStep_natDegree_eq hp ε)

lemma nuijStep_coeff_nonneg {a : Polynomial ℝ} (hnn : ∀ k, 0 ≤ a.coeff k) {ε : ℝ} (hε : 0 ≤ ε)
    (k : ℕ) : 0 ≤ (nuijStep ε a).coeff k := by
  simp only [nuijStep, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
  exact add_nonneg (hnn k) (mul_nonneg hε (mul_nonneg (hnn (k + 1)) (by positivity)))

lemma nuijStep_eval_zero_pos {a : Polynomial ℝ} (hnn : ∀ k, 0 ≤ a.coeff k) (h0 : 0 < a.eval 0)
    {ε : ℝ} (hε : 0 ≤ ε) : 0 < (nuijStep ε a).eval 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero] at h0 ⊢
  simp only [nuijStep, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
  have h1 : 0 ≤ ε * (a.coeff 1 * ((0 : ℕ) + 1 : ℝ)) :=
    mul_nonneg hε (mul_nonneg (hnn 1) (by positivity))
  linarith

/-- Any real polynomial `a ≠ 0` with no roots in `ℍ` splits completely over `ℝ`. -/
lemma splits_real_of_uhp {a : Polynomial ℝ} (ha : a ≠ 0)
    (huhp : ∀ t : ℂ, 0 < t.im → (a.map (algebraMap ℝ ℂ)).eval t ≠ 0) :
    a.Splits := by
  rw [Polynomial.splits_iff_card_roots]
  have hcardC : (a.map (algebraMap ℝ ℂ)).roots.card = a.natDegree := by
    have h1 := Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits (a.map (algebraMap ℝ ℂ)))
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ))] at h1
    exact h1.symm
  -- Every root `z ∈ ℂ` of `a.map ofReal` is real (`z.im = 0`)!
  have hall_real : ∀ z ∈ (a.map (algebraMap ℝ ℂ)).roots, z.im = 0 := by
    intro z hz
    have hne : a.map (algebraMap ℝ ℂ) ≠ 0 :=
      Polynomial.map_ne_zero ha
    have hz0 : (a.map (algebraMap ℝ ℂ)).eval z = 0 := (Polynomial.mem_roots hne).mp hz
    by_contra him
    rcases lt_or_gt_of_ne him with hneg | hpos
    · have hconj : (a.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) = 0 := by
        have hcomm : (a.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) =
            starRingEnd ℂ ((a.map (algebraMap ℝ ℂ)).eval z) := by
          rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, map_pow, Polynomial.coeff_map]
          change ((a.coeff k : ℝ) : ℂ) * _ = starRingEnd ℂ ((a.coeff k : ℝ) : ℂ) * _
          rw [Complex.conj_ofReal]
        rw [hcomm, hz0, map_zero]
      exact huhp (starRingEnd ℂ z) (by simp [hneg]) hconj
    · exact huhp z hpos hz0
  -- Compare `a.roots.map ofReal` and `(a.map ofReal).roots` via `Polynomial.roots_map_of_injective`!
  -- Actually even simpler: induction on `a.natDegree` using `hall_real`!
  suffices h : ∀ n : ℕ, ∀ p : Polynomial ℝ, p ≠ 0 → p.natDegree ≤ n →
      (∀ z : ℂ, z.im ≠ 0 → (p.map (algebraMap ℝ ℂ)).eval z ≠ 0) → p.roots.card = p.natDegree from
    h a.natDegree a ha le_rfl (fun z hzim h0 =>
      absurd (hall_real z ((Polynomial.mem_roots (Polynomial.map_ne_zero ha)).mpr h0)) hzim)
  intro n
  induction n with
  | zero =>
    intro p hp hdeg _
    have hd0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    have hle := Polynomial.card_roots' p
    omega
  | succ n ih =>
    intro p hp hdeg hno_nonreal
    by_cases hd0 : p.natDegree = 0
    · have hle := Polynomial.card_roots' p; omega
    · have hmap_deg : (p.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
        rw [Polynomial.degree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ))]
        intro h0
        exact hd0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0))
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p.map (algebraMap ℝ ℂ)) hmap_deg
      rw [Polynomial.IsRoot.def] at hz
      have hzim : z.im = 0 := by
        by_contra hne; exact hno_nonreal z hne hz
      let r : ℝ := z.re
      have hz_eq : z = (r : ℂ) := Complex.ext rfl (by simp [hzim])
      have hpr : p.eval r = 0 := by
        rw [hz_eq, poly_eval_map_ofReal] at hz
        exact Complex.ofReal_eq_zero.mp hz
      obtain ⟨q, hpq⟩ := Polynomial.dvd_iff_isRoot.mpr hpr
      have hq_ne : q ≠ 0 := fun h0 => hp (by rw [hpq, h0, mul_zero])
      have hq_deg : p.natDegree = 1 + q.natDegree := by
        rw [hpq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq_ne,
            Polynomial.natDegree_X_sub_C]
      have hq_no : ∀ w : ℂ, w.im ≠ 0 → (q.map (algebraMap ℝ ℂ)).eval w ≠ 0 := by
        intro w hw h0
        apply hno_nonreal w hw
        rw [hpq, Polynomial.map_mul, Polynomial.eval_mul, h0, mul_zero]
      have hq_card := ih q hq_ne (by omega) hq_no
      rw [hpq, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero r) hq_ne),
          Multiset.card_add, Polynomial.roots_X_sub_C, Multiset.card_singleton, hq_card]
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq_ne,
          Polynomial.natDegree_X_sub_C]

/-- **Laguerre's Inequality for Real-Rooted Polynomials**:
If `a : Polynomial ℝ` splits over `ℝ` (`a ≠ 0`) and `a.eval r ≠ 0`, then
`a.eval r * a.derivative.derivative.eval r ≤ (a.derivative.eval r) ^ 2`, and strictly `<`
when `a.natDegree ≥ 1`. -/
lemma laguerre_strict_of_splits {a : Polynomial ℝ} (ha : a ≠ 0) (hsp : a.Splits)
    (hdeg : 1 ≤ a.natDegree) {r : ℝ} (har : a.eval r ≠ 0) :
    a.eval r * a.derivative.derivative.eval r < (a.derivative.eval r) ^ 2 := by
  have hsplit : a = Polynomial.C a.leadingCoeff *
      (a.roots.map (fun ρ => Polynomial.X - Polynomial.C ρ)).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hsp.natDegree_eq_card_roots.symm).symm
  -- Prove by induction on `s : Multiset ℝ` that for `P = ∏ (X - C ρ)`,
  -- `(P'(r))² - P(r) P''(r) = P(r)² * ∑ ρ ∈ s, (r - ρ)⁻²`!
  have hind : ∀ s : Multiset ℝ, (∀ ρ ∈ s, r - ρ ≠ 0) →
      let P : Polynomial ℝ := (s.map (fun ρ => Polynomial.X - Polynomial.C ρ)).prod
      (P.derivative.eval r) ^ 2 - P.eval r * P.derivative.derivative.eval r =
        (P.eval r) ^ 2 * (s.map (fun ρ => ((r - ρ) ^ 2)⁻¹)).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons ρ s ih =>
      intro hne
      have hrρ : r - ρ ≠ 0 := hne ρ (Multiset.mem_cons_self ρ s)
      have hs_ne : ∀ x ∈ s, r - x ≠ 0 := fun x hx => hne x (Multiset.mem_cons_of_mem hx)
      have hih := ih hs_ne
      dsimp only at hih ⊢
      let Q : Polynomial ℝ := (s.map (fun x => Polynomial.X - Polynomial.C x)).prod
      have hP : ((ρ ::ₘ s).map (fun x => Polynomial.X - Polynomial.C x)).prod =
          (Polynomial.X - Polynomial.C ρ) * Q := by simp [Q]
      rw [hP]
      have hP' : ((Polynomial.X - Polynomial.C ρ) * Q).derivative =
          Q + (Polynomial.X - Polynomial.C ρ) * Q.derivative := by
        simp [Polynomial.derivative_mul]
      have hP'' : ((Polynomial.X - Polynomial.C ρ) * Q).derivative.derivative =
          2 * Q.derivative + (Polynomial.X - Polynomial.C ρ) * Q.derivative.derivative := by
        rw [hP', Polynomial.derivative_add, Polynomial.derivative_mul]
        simp; ring
      rw [hP'', hP', Multiset.map_cons, Multiset.sum_cons]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_ofNat]
      have hcalc : (Q.eval r + (r - ρ) * Q.derivative.eval r) ^ 2 -
          (r - ρ) * Q.eval r * (2 * Q.derivative.eval r + (r - ρ) * Q.derivative.derivative.eval r) =
          (Q.eval r) ^ 2 + (r - ρ) ^ 2 * ((Q.derivative.eval r) ^ 2 - Q.eval r * Q.derivative.derivative.eval r) := by
        ring
      rw [hcalc, hih]
      change Q.eval r ^ 2 + (r - ρ) ^ 2 * (Q.eval r ^ 2 * (s.map (fun ρ => ((r - ρ) ^ 2)⁻¹)).sum) =
        ((r - ρ) * Q.eval r) ^ 2 * (((r - ρ) ^ 2)⁻¹ + (s.map (fun ρ => ((r - ρ) ^ 2)⁻¹)).sum)
      field_simp [hrρ]
  have hroots_ne : ∀ ρ ∈ a.roots, r - ρ ≠ 0 := by
    intro ρ hρ h0
    have hreq : r = ρ := sub_eq_zero.mp h0
    rw [hreq] at har
    exact har ((Polynomial.mem_roots ha).mp hρ)
  have hlead : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha
  let P : Polynomial ℝ := (a.roots.map (fun ρ => Polynomial.X - Polynomial.C ρ)).prod
  have hP_eval : a.eval r = a.leadingCoeff * P.eval r := by
    conv_lhs => rw [hsplit]; simp [P]
  have hP_ne : P.eval r ≠ 0 := fun h0 => har (by rw [hP_eval, h0, mul_zero])
  have hP' : a.derivative.eval r = a.leadingCoeff * P.derivative.eval r := by
    conv_lhs => rw [hsplit]; simp [P, Polynomial.derivative_C_mul]
  have hP'' : a.derivative.derivative.eval r = a.leadingCoeff * P.derivative.derivative.eval r := by
    conv_lhs => rw [hsplit]; simp [P, Polynomial.derivative_C_mul]
  have hid := hind a.roots hroots_ne
  dsimp only at hid
  have hremp : a.roots ≠ 0 := by
    intro h0
    have hcard := hsp.natDegree_eq_card_roots
    rw [h0, Multiset.card_zero] at hcard
    omega
  obtain ⟨ρ₀, hρ₀⟩ := Multiset.exists_mem_of_ne_zero hremp
  have hsum_pos : 0 < (a.roots.map (fun ρ => ((r - ρ) ^ 2)⁻¹)).sum := by
    have hpos_all : ∀ x ∈ a.roots.map (fun ρ => ((r - ρ) ^ 2)⁻¹), (0 : ℝ) < x := by
      intro x hx
      rw [Multiset.mem_map] at hx
      obtain ⟨ρ, hρ, rfl⟩ := hx
      exact inv_pos.mpr (sq_pos_of_ne_zero (hroots_ne ρ hρ))
    have hpos_sum : ∀ s : Multiset ℝ, (∀ x ∈ s, 0 < x) → s ≠ 0 → 0 < s.sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _ hne; exact absurd rfl hne
      | cons x s ih =>
        intro hp _
        rw [Multiset.sum_cons]
        by_cases hs0 : s = 0
        · subst hs0; simp [hp x (Multiset.mem_cons_self x _)]
        · linarith [hp x (Multiset.mem_cons_self x s), ih (fun y hy => hp y (Multiset.mem_cons_of_mem hy)) hs0]
    exact hpos_sum _ hpos_all (by simp [hremp])
  have hP_pos : 0 < (P.derivative.eval r) ^ 2 - P.eval r * P.derivative.derivative.eval r := by
    rw [hid]
    exact mul_pos (sq_pos_of_ne_zero hP_ne) hsum_pos
  have ha_diff : (a.derivative.eval r) ^ 2 - a.eval r * a.derivative.derivative.eval r =
      a.leadingCoeff ^ 2 * ((P.derivative.eval r) ^ 2 - P.eval r * P.derivative.derivative.eval r) := by
    rw [hP_eval, hP', hP'']; ring
  have hpos := mul_pos (sq_pos_of_ne_zero hlead) hP_pos
  linarith

/-- **Nuij Root-Multiplicity Drop**:
If `a : Polynomial ℝ` splits over `ℝ` (`a ≠ 0`) and `0 < ε`, then for EVERY `r : ℝ`,
`(nuijStep ε a).rootMultiplicity r ≤ max 1 (a.rootMultiplicity r - 1)`. -/
theorem nuijStep_rootMultiplicity_le {a : Polynomial ℝ} (ha : a ≠ 0) (hsp : a.Splits)
    {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    (nuijStep ε a).rootMultiplicity r ≤ max 1 (a.rootMultiplicity r - 1) := by
  have ha1_ne : nuijStep ε a ≠ 0 := by
    intro h0
    have hl := nuijStep_leadingCoeff_eq ha ε
    rw [h0, Polynomial.leadingCoeff_zero] at hl
    exact Polynomial.leadingCoeff_ne_zero.mpr ha hl.symm
  by_cases har : a.eval r = 0
  · -- `r` is a root of `a` of multiplicity `m ≥ 1`: then `nuijStep ε a` has multiplicity `m - 1` at `r`!
    set m := a.rootMultiplicity r
    have hm_pos : 1 ≤ m := by
      have : 0 < a.rootMultiplicity r := (Polynomial.rootMultiplicity_pos ha).mpr har
      omega
    obtain ⟨q, ha_eq, hqr_ne⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd a ha r
    have hqr : q.eval r ≠ 0 := fun h0 => hqr_ne (Polynomial.dvd_iff_isRoot.mpr h0)
    have hstep_eq : nuijStep ε a = (Polynomial.X - Polynomial.C r) ^ (m - 1) *
        ((Polynomial.X - Polynomial.C r) * q +
          Polynomial.C ε * (Polynomial.C (m : ℝ) * q + (Polynomial.X - Polynomial.C r) * q.derivative)) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      have hderiv : a.derivative = (Polynomial.X - Polynomial.C r) ^ (m - 1) *
          (Polynomial.C (m : ℝ) * q + (Polynomial.X - Polynomial.C r) * q.derivative) := by
        rw [ha_eq, Polynomial.derivative_mul, Polynomial.derivative_pow,
            Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
            sub_zero, mul_one]
        conv_rhs => rw [mul_add]
        have h1 : (Polynomial.X - Polynomial.C r) ^ m * q.derivative =
            (Polynomial.X - Polynomial.C r) ^ (m - 1) * ((Polynomial.X - Polynomial.C r) * q.derivative) := by
          conv_lhs => rw [hm_eq, pow_succ]
          ring
        rw [h1]; ring
      dsimp only [nuijStep]
      rw [hderiv]
      conv_lhs => rw [ha_eq]
      have h2 : (Polynomial.X - Polynomial.C r) ^ m * q =
          (Polynomial.X - Polynomial.C r) ^ (m - 1) * ((Polynomial.X - Polynomial.C r) * q) := by
        conv_lhs => rw [hm_eq, pow_succ]
        ring
      rw [h2]; ring
    let g := (Polynomial.X - Polynomial.C r) * q +
      Polynomial.C ε * (Polynomial.C (m : ℝ) * q + (Polynomial.X - Polynomial.C r) * q.derivative)
    have hgr : g.eval r ≠ 0 := by
      simp only [g, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_mul, zero_add, add_zero]
      exact mul_ne_zero (ne_of_gt hε) (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hqr)
    have hg_ne : g ≠ 0 := fun h0 => hgr (by simp [h0])
    have hmult : (nuijStep ε a).rootMultiplicity r = m - 1 := by
      rw [hstep_eq, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero r)) hg_ne),
          Polynomial.rootMultiplicity_X_sub_C_pow,
          Polynomial.rootMultiplicity_eq_zero hgr, add_zero]
    rw [hmult]; omega
  · -- `a.eval r ≠ 0`: by Laguerre's strict inequality, `r` cannot be a multiple root of `nuijStep ε a`!
    by_cases ha1r : (nuijStep ε a).eval r = 0
    · have hdeg : 1 ≤ a.natDegree := by
        by_contra h0
        have hd0 : a.natDegree = 0 := by omega
        have hC := Polynomial.eq_C_of_natDegree_eq_zero hd0
        have hderiv0 : a.derivative = 0 := by
          conv_lhs => rw [hC]
          exact Polynomial.derivative_C
        have h1 : (nuijStep ε a).eval r = a.eval r := by simp [nuijStep, hderiv0]
        exact har (h1.symm.trans ha1r)
      have hlag := laguerre_strict_of_splits ha hsp hdeg har
      have ha1'_ne : (nuijStep ε a).derivative.eval r ≠ 0 := by
        intro h0
        simp only [nuijStep, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at ha1r
        have hderiv1 : (nuijStep ε a).derivative.eval r =
            a.derivative.eval r + ε * a.derivative.derivative.eval r := by
          simp [nuijStep, Polynomial.derivative_add]
        rw [hderiv1] at h0
        have hcalc : ε * ((a.derivative.eval r) ^ 2 - a.eval r * a.derivative.derivative.eval r) = 0 := by
          have h1 : a.eval r = -(ε * a.derivative.eval r) := by linarith
          have h2 : ε * a.derivative.derivative.eval r = -a.derivative.eval r := by linarith
          calc ε * ((a.derivative.eval r) ^ 2 - a.eval r * a.derivative.derivative.eval r)
              = ε * (a.derivative.eval r) ^ 2 - a.eval r * (ε * a.derivative.derivative.eval r) := by ring
            _ = ε * (a.derivative.eval r) ^ 2 - (-(ε * a.derivative.eval r)) * (-a.derivative.eval r) := by
                rw [h1, h2]
            _ = 0 := by ring
        have hpos : 0 < ε * ((a.derivative.eval r) ^ 2 - a.eval r * a.derivative.derivative.eval r) :=
          mul_pos hε (by linarith)
        linarith
      -- Since `(nuijStep ε a).eval r = 0` and `(nuijStep ε a).derivative.eval r ≠ 0`, multiplicity is `1`!
      obtain ⟨q, hq_eq⟩ := Polynomial.dvd_iff_isRoot.mpr ha1r
      have hqr : q.eval r ≠ 0 := by
        intro h0
        apply ha1'_ne
        rw [hq_eq, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
            Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
        exact h0
      have hq_ne : q ≠ 0 := fun h0 => hqr (by simp [h0])
      have hmult : (nuijStep ε a).rootMultiplicity r = 1 := by
        rw [hq_eq, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero r) hq_ne),
            Polynomial.rootMultiplicity_X_sub_C,
            Polynomial.rootMultiplicity_eq_zero hqr, add_zero]
        simp
      rw [hmult]; omega
    · rw [Polynomial.rootMultiplicity_eq_zero ha1r]; omega

/-- **Iterated Nuij Separation**: after `d` steps of `nuijStep ε`, every root of `nuijIter ε d a`
is simple (`rootMultiplicity ≤ 1`), real, and strictly negative! -/
theorem nuijIter_simple_neg_roots {a : Polynomial ℝ} (ha : a ≠ 0)
    (hnn : ∀ k, 0 ≤ a.coeff k) (h0 : 0 < a.eval 0)
    (huhp : ∀ t : ℂ, 0 < t.im → (a.map (algebraMap ℝ ℂ)).eval t ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    let a' := nuijIter ε a.natDegree a
    a'.natDegree = a.natDegree ∧
    0 < a'.leadingCoeff ∧
    a'.Splits ∧
    (∀ r ∈ a'.roots, r < 0) ∧
    a'.roots.Nodup := by
  have hind : ∀ k : ℕ,
      let ak := nuijIter ε k a
      ak ≠ 0 ∧ ak.natDegree = a.natDegree ∧ ak.leadingCoeff = a.leadingCoeff ∧
      (∀ m, 0 ≤ ak.coeff m) ∧ 0 < ak.eval 0 ∧
      (∀ t : ℂ, 0 < t.im → (ak.map (algebraMap ℝ ℂ)).eval t ≠ 0) ∧
      ak.Splits ∧
      (∀ r : ℝ, ak.rootMultiplicity r ≤ max 1 (a.rootMultiplicity r - k)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨ha, rfl, rfl, hnn, h0, huhp, splits_real_of_uhp ha huhp, fun r => by
        simp [nuijIter]⟩
    | succ k ih =>
      obtain ⟨hak_ne, hdeg, hlead, hknn, hk0, hkuhp, hksp, hkmult⟩ := ih
      have hne' : nuijStep ε (nuijIter ε k a) ≠ 0 := by
        intro hzero
        have hl := nuijStep_leadingCoeff_eq hak_ne ε
        rw [hzero, Polynomial.leadingCoeff_zero] at hl
        exact Polynomial.leadingCoeff_ne_zero.mpr hak_ne hl.symm
      have huhp' : ∀ t : ℂ, 0 < t.im →
          ((nuijStep ε (nuijIter ε k a)).map (algebraMap ℝ ℂ)).eval t ≠ 0 := by
        intro t ht
        have hstep := nuij_step_uhp ((nuijIter ε k a).map (algebraMap ℝ ℂ)) hkuhp hε t ht
        have heq : ((nuijStep ε (nuijIter ε k a)).map (algebraMap ℝ ℂ)).eval t =
            ((nuijIter ε k a).map (algebraMap ℝ ℂ) +
              Polynomial.C (ε : ℂ) * ((nuijIter ε k a).map (algebraMap ℝ ℂ)).derivative).eval t := by
          simp only [nuijStep, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.derivative_map]
          rfl
        rw [heq]; exact hstep
      refine ⟨hne', (nuijStep_natDegree_eq hak_ne ε).trans hdeg,
        (nuijStep_leadingCoeff_eq hak_ne ε).trans hlead,
        nuijStep_coeff_nonneg hknn (le_of_lt hε),
        nuijStep_eval_zero_pos hknn hk0 (le_of_lt hε),
        huhp', splits_real_of_uhp hne' huhp', fun r => ?_⟩
      change (nuijStep ε (nuijIter ε k a)).rootMultiplicity r ≤ max 1 (a.rootMultiplicity r - (k + 1))
      have hdrop := nuijStep_rootMultiplicity_le hak_ne hksp hε r
      have hprev := hkmult r
      omega
  obtain ⟨ha'_ne, hdeg', hlead', hnn', h0', huhp', hsp', hmult'⟩ := hind a.natDegree
  have hlead_pos : 0 < a.leadingCoeff := by
    have := hnn a.natDegree
    have hne : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha
    exact lt_of_le_of_ne this (Ne.symm hne)
  refine ⟨hdeg', hlead'.symm ▸ hlead_pos, hsp', ?_, ?_⟩
  · intro r hr
    have hr0 : (nuijIter ε a.natDegree a).eval r = 0 := (Polynomial.mem_roots ha'_ne).mp hr
    by_contra hge
    push Not at hge
    have hpos : 0 < (nuijIter ε a.natDegree a).eval r := by
      rw [Polynomial.eval_eq_sum_range]
      have hmem0 : 0 ∈ Finset.range ((nuijIter ε a.natDegree a).natDegree + 1) :=
        Finset.mem_range.mpr (Nat.zero_lt_succ _)
      have hpos0 : 0 < (nuijIter ε a.natDegree a).coeff 0 * r ^ 0 := by
        rw [pow_zero, mul_one, Polynomial.coeff_zero_eq_eval_zero]; exact h0'
      exact Finset.sum_pos' (fun k _ => mul_nonneg (hnn' k) (pow_nonneg hge k)) ⟨0, hmem0, hpos0⟩
    linarith
  · rw [Multiset.nodup_iff_count_le_one]
    intro r
    have hcnt : Multiset.count r (nuijIter ε a.natDegree a).roots =
        (nuijIter ε a.natDegree a).rootMultiplicity r := Polynomial.count_roots _
    have hle_deg : a.rootMultiplicity r ≤ a.natDegree := by
      calc a.rootMultiplicity r = Multiset.count r a.roots := (Polynomial.count_roots a).symm
        _ ≤ a.roots.card := Multiset.count_le_card r a.roots
        _ ≤ a.natDegree := Polynomial.card_roots' a
    have hm := hmult' r
    omega

private lemma continuous_nuijIter_eval (p : Polynomial ℝ) (k : ℕ) (t : ℝ) :
    Continuous (fun ε : ℝ => (nuijIter ε k p).eval t) := by
  induction k generalizing p with
  | zero => exact continuous_const (y := p.eval t)
  | succ k ih =>
    have hstep (ε : ℝ) : (nuijIter ε (k + 1) p).eval t =
        (nuijIter ε k p).eval t + ε * (nuijIter ε k p).derivative.eval t := by
      simp [nuijIter, nuijStep]
    -- Show `nuijIter ε k p` commutes with `derivative`: `(nuijIter ε k p).derivative = nuijIter ε k p.derivative`!
    have hcomm : ∀ (m : ℕ) (q : Polynomial ℝ) (ε : ℝ),
        (nuijIter ε m q).derivative = nuijIter ε m q.derivative := by
      intro m
      induction m with
      | zero => intro q ε; rfl
      | succ m ihm =>
        intro q ε
        simp only [nuijIter, nuijStep, Polynomial.derivative_add, Polynomial.derivative_C_mul]
        rw [ihm q ε]
    have hfun : (fun ε : ℝ => (nuijIter ε (k + 1) p).eval t) =
        fun ε => (nuijIter ε k p).eval t + ε * (nuijIter ε k p.derivative).eval t := by
      funext ε; rw [hstep, hcomm]
    rw [hfun]
    exact (ih p).add (continuous_id.mul (ih p.derivative))

/-- **GENERAL REAL-STABLE 4-TUPLE LOWER-CUTOFF `RR₂` THEOREM (ALL DEGREES, ALL `α ≤ 1`)**:
For ANY `d : ℕ`, ANY `a b c dd : Polynomial ℝ` such that `a(t) + b(t) x + c(t) y + dd(t) x y`
is real-stable (`IsBivarRealStable`), `a` has nonnegative coefficients with `a.natDegree = d`,
`0 < a.eval 0`, and no roots in `ℍ`, `deg b, deg c < d`, `deg dd + 2 ≤ d`, and ANY `α ≤ 1`,
`(a(1) - (1 - α) a(0)) * (dd(1) - (1 - α) dd(0)) ≤ (b(1) - (1 - α) b(0)) * (c(1) - (1 - α) c(0))`! -/
theorem realStable_bivar_lower_cutoff_rr2 {d : ℕ} (a b c dd : Polynomial ℝ)
    (hRS : IsBivarRealStable a b c dd)
    (ha_uhp : ∀ t : ℂ, 0 < t.im → (a.map (algebraMap ℝ ℂ)).eval t ≠ 0)
    (ha_nn : ∀ k, 0 ≤ a.coeff k) (ha_deg : a.natDegree = d) (ha0 : 0 < a.eval 0)
    (hb_deg : b = 0 ∨ b.natDegree < d) (hc_deg : c = 0 ∨ c.natDegree < d)
    (hdd_deg : dd = 0 ∨ dd.natDegree + 2 ≤ d)
    {α : ℝ} (hα : α ≤ 1) :
    (a.eval 1 - (1 - α) * a.eval 0) * (dd.eval 1 - (1 - α) * dd.eval 0) ≤
      (b.eval 1 - (1 - α) * b.eval 0) * (c.eval 1 - (1 - α) * c.eval 0) := by
  by_cases hd0 : d = 0
  · subst hd0
    have hb0 : b = 0 := by rcases hb_deg with h | h; exact h; omega
    have hc0 : c = 0 := by rcases hc_deg with h | h; exact h; omega
    have hdd0 : dd = 0 := by rcases hdd_deg with h | h; exact h; omega
    simp [hb0, hc0, hdd0]
  have ha_ne : a ≠ 0 := fun h0 => by rw [h0, Polynomial.eval_zero] at ha0; exact lt_irrefl 0 ha0
  -- For every `ε > 0`, `d` steps of Nuij's operator separate all roots of `a` into `d` distinct
  -- strictly negative roots while preserving `IsBivarRealStable` and degree bounds!
  have hpos_eps : ∀ ε : ℝ, 0 < ε →
      let a' := nuijIter ε d a
      let b' := nuijIter ε d b
      let c' := nuijIter ε d c
      let dd' := nuijIter ε d dd
      (a'.eval 1 - (1 - α) * a'.eval 0) * (dd'.eval 1 - (1 - α) * dd'.eval 0) ≤
        (b'.eval 1 - (1 - α) * b'.eval 0) * (c'.eval 1 - (1 - α) * c'.eval 0) := by
    intro ε hε a' b' c' dd'
    have hRS' : IsBivarRealStable a' b' c' dd' := by
      have hind : ∀ k : ℕ, IsBivarRealStable (nuijIter ε k a) (nuijIter ε k b)
          (nuijIter ε k c) (nuijIter ε k dd) := by
        intro k
        induction k with
        | zero => exact hRS
        | succ k ih => exact nuij_step_isBivarRealStable ih hε
      exact hind d
    have hsep := nuijIter_simple_neg_roots ha_ne ha_nn ha0 ha_uhp hε
    rw [ha_deg] at hsep
    obtain ⟨hdeg', hlead', hsp', hneg', hnodup'⟩ := hsep
    -- Enumerate the `d` distinct negative roots of `a'` as `r : Fin d → ℝ`!
    have hcard_roots : a'.roots.card = d := by
      dsimp only [a']
      have := hsp'.natDegree_eq_card_roots
      omega
    let L : List ℝ := a'.roots.toList
    have hL_len : L.length = d := by simp [L, hcard_roots]
    have hL_nodup : L.Nodup := by
      dsimp only [L, a']
      exact Multiset.coe_nodup.mp (by rw [Multiset.coe_toList]; exact hnodup')
    let r : Fin d → ℝ := fun i => L[i.val]'(by omega)
    have hr_inj : Function.Injective r := by
      intro i j hij
      have hget := List.Nodup.getElem_inj_iff hL_nodup |>.mp hij
      exact Fin.ext hget
    have hr_mem (i : Fin d) : r i ∈ a'.roots := by
      rw [← Multiset.mem_toList]
      exact List.getElem_mem _
    have hr_neg (i : Fin d) : r i < 0 := hneg' (r i) (hr_mem i)
    -- Write `a' = ∏ i : Fin d, (C (bv i) + C (ev i) * X)` with `ev i = (a'.leadingCoeff)^(1/d) > 0`
    -- and `bv i = -r i * ev i > 0`!
    let ev0 : ℝ := a'.leadingCoeff ^ ((1 : ℝ) / (d : ℝ))
    have hev0_pos : 0 < ev0 := Real.rpow_pos_of_pos hlead' _
    have hev0_pow : ev0 ^ d = a'.leadingCoeff := by
      dsimp only [ev0]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hlead')]
      have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
      rw [one_div_mul_cancel hdR, Real.rpow_one]
    let ev : Fin d → ℝ := fun _ => ev0
    let bv : Fin d → ℝ := fun i => -(r i) * ev0
    have hbv_pos (i : Fin d) : 0 < bv i := mul_pos (neg_pos.mpr (hr_neg i)) hev0_pos
    have hev_pos (i : Fin d) : 0 < ev i := hev0_pos
    have hroot_eq (i : Fin d) : -bv i / ev i = r i := by
      dsimp only [bv, ev]; field_simp [ne_of_gt hev0_pos]
    have hinj' : Function.Injective (fun i : Fin d => -bv i / ev i) := by
      simpa only [hroot_eq] using hr_inj
    have ha'_prod : a' = ∏ j : Fin d, (Polynomial.C (bv j) + Polynomial.C (ev j) * Polynomial.X) := by
      have hsp_eq : a' = Polynomial.C a'.leadingCoeff *
          (a'.roots.map (fun ρ => Polynomial.X - Polynomial.C ρ)).prod :=
        (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hsp'.natDegree_eq_card_roots.symm).symm
      have hlist_prod : (a'.roots.map (fun ρ => Polynomial.X - Polynomial.C ρ)).prod =
          ∏ j : Fin d, (Polynomial.X - Polynomial.C (r j)) := by
        have hcoe : (L : Multiset ℝ) = a'.roots := Multiset.coe_toList _
        rw [← hcoe, Multiset.map_coe, Multiset.prod_coe]
        rw [← List.prod_ofFn]
        congr 1
        refine List.ext_getElem (by simp [hL_len]) fun i hi1 hi2 => ?_
        simp [r]
      rw [hsp_eq, hlist_prod, ← hev0_pow]
      have hCpow : Polynomial.C (ev0 ^ d) = ∏ _j : Fin d, Polynomial.C ev0 := by
        rw [Finset.prod_const, Finset.card_fin, ← map_pow]
      rw [hCpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [bv, ev]
      rw [mul_sub, ← Polynomial.C_mul]
      have hneg_c : Polynomial.C (-(r j) * ev0) = -(Polynomial.C (ev0 * r j)) := by
        rw [← map_neg]; congr 1; ring
      rw [hneg_c, sub_eq_add_neg, add_comm]
    -- Degree bounds are preserved by `nuijIter`!
    have hdeg_iter : ∀ (k : ℕ) (p : Polynomial ℝ), (nuijIter ε k p).natDegree ≤ p.natDegree := by
      intro k
      induction k with
      | zero => intro p; exact le_rfl
      | succ k ih => intro p; exact (nuijStep_natDegree_le _ ε).trans (ih p)
    have hb'_deg : b' = 0 ∨ b'.natDegree < d := by
      rcases hb_deg with rfl | hlt
      · exact Or.inl (nuijIter_zero_poly ε d)
      · exact Or.inr ((hdeg_iter d b).trans_lt hlt)
    have hc'_deg : c' = 0 ∨ c'.natDegree < d := by
      rcases hc_deg with rfl | hlt
      · exact Or.inl (nuijIter_zero_poly ε d)
      · exact Or.inr ((hdeg_iter d c).trans_lt hlt)
    have hdd'_deg : dd' = 0 ∨ dd'.natDegree + 2 ≤ d := by
      rcases hdd_deg with rfl | hle
      · exact Or.inl (nuijIter_zero_poly ε d)
      · have h1 : dd'.natDegree ≤ dd.natDegree := hdeg_iter d dd
        exact Or.inr (by omega)
    -- Residues `≥ 0` and Rayleigh `≥ 0` from `hRS'`!
    have ha'_root (i : Fin d) : a'.eval (-bv i / ev i) = 0 := by
      rw [ha'_prod, poly_eval_finset_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      field_simp [ne_of_gt (hev_pos i)]; ring
    have ha'_deriv_ne (i : Fin d) : a'.derivative.eval (-bv i / ev i) ≠ 0 := by
      rw [ha'_prod, prod_linear_deriv_eval bv ev (fun j => ne_of_gt (hev_pos j)) i]
      apply mul_ne_zero (ne_of_gt (hev_pos i))
      rw [Finset.prod_ne_zero_iff]
      intro j hj h0
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hreq : -bv j / ev j = -bv i / ev i := by
        have h1 : bv j = -(ev j * (-bv i / ev i)) := by linarith
        rw [h1]; field_simp [ne_of_gt (hev_pos j)]
      exact hji (hinj' hreq)
    have hres_b' : ∀ i : Fin d,
        0 ≤ ev i * b'.eval (-bv i / ev i) /
          (∏ j : Fin d, (Polynomial.C (bv j) + Polynomial.C (ev j) * Polynomial.X)).derivative.eval
            (-bv i / ev i) := fun i => by
      rw [← ha'_prod]
      exact residue_nonneg_of_isBivarRealStable hRS' (ha'_root i) (ha'_deriv_ne i) (hev_pos i)
    have hres_c' : ∀ i : Fin d,
        0 ≤ ev i * c'.eval (-bv i / ev i) /
          (∏ j : Fin d, (Polynomial.C (bv j) + Polynomial.C (ev j) * Polynomial.X)).derivative.eval
            (-bv i / ev i) := fun i => by
      rw [← ha'_prod]
      exact residue_nonneg_of_isBivarRealStable (isBivarRealStable_swap hRS')
        (ha'_root i) (ha'_deriv_ne i) (hev_pos i)
    have hray' : ∀ t : ℝ,
        0 ≤ b'.eval t * c'.eval t -
          (∏ j : Fin d, (Polynomial.C (bv j) + Polynomial.C (ev j) * Polynomial.X)).eval t * dd'.eval t :=
      fun t => by rw [← ha'_prod]; exact rayleigh_of_isBivarRealStable hRS' t
    have hsimple := realStable_bivar_simple_rr2 bv ev hbv_pos hev_pos hinj' b' c' dd'
      hb'_deg hc'_deg hdd'_deg hres_b' hres_c' hray' hα
    dsimp only at hsimple
    rwa [← ha'_prod] at hsimple
  -- Take the limit `ε → 0⁺` using continuity of `nuijIter ε d p`!
  have hcont_diff (p : Polynomial ℝ) :
      Continuous (fun ε : ℝ => (nuijIter ε d p).eval 1 - (1 - α) * (nuijIter ε d p).eval 0) :=
    (continuous_nuijIter_eval p d 1).sub (continuous_const.mul (continuous_nuijIter_eval p d 0))
  have hnuij0 (p : Polynomial ℝ) : nuijIter 0 d p = p := nuijIter_zero_eps d p
  have hL : Filter.Tendsto
      (fun ε : ℝ => ((nuijIter ε d a).eval 1 - (1 - α) * (nuijIter ε d a).eval 0) *
        ((nuijIter ε d dd).eval 1 - (1 - α) * (nuijIter ε d dd).eval 0))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((a.eval 1 - (1 - α) * a.eval 0) * (dd.eval 1 - (1 - α) * dd.eval 0))) := by
    have h := (((hcont_diff a).continuousAt (x := 0) |>.tendsto).mul
      ((hcont_diff dd).continuousAt (x := 0) |>.tendsto)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [hnuij0] using h
  have hR : Filter.Tendsto
      (fun ε : ℝ => ((nuijIter ε d b).eval 1 - (1 - α) * (nuijIter ε d b).eval 0) *
        ((nuijIter ε d c).eval 1 - (1 - α) * (nuijIter ε d c).eval 0))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((b.eval 1 - (1 - α) * b.eval 0) * (c.eval 1 - (1 - α) * c.eval 0))) := by
    have h := (((hcont_diff b).continuousAt (x := 0) |>.tendsto).mul
      ((hcont_diff c).continuousAt (x := 0) |>.tendsto)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [hnuij0] using h
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ((nuijIter ε d a).eval 1 - (1 - α) * (nuijIter ε d a).eval 0) *
        ((nuijIter ε d dd).eval 1 - (1 - α) * (nuijIter ε d dd).eval 0) ≤
      ((nuijIter ε d b).eval 1 - (1 - α) * (nuijIter ε d b).eval 0) *
        ((nuijIter ε d c).eval 1 - (1 - α) * (nuijIter ε d c).eval 0) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact hpos_eps ε hε
  exact le_of_tendsto_of_tendsto hL hR hev

/-! ## Part 5: Main Frontier Theorems for All Homogeneous Strongly Rayleigh Measures -/

/-- Helper: express `evalC T z` in terms of `tensorCountLaw T` and `validCounts d n`. -/
private lemma evalC_eq_sum_validCounts {d n : ℕ} (T : SymTensor d n) (z : Fin n → ℂ) :
    evalC T z = ∑ c ∈ validCounts d n, (tensorCountLaw T c : ℂ) * ∏ k : Fin n, (z k) ^ (c k) := by
  unfold evalC tensorCountLaw
  have hpush : ∀ c : Counts n,
      ((∑ a : Fin d → Fin n, if occupancy a = c then T.coeff a else 0 : ℝ) : ℂ) * ∏ k : Fin n, (z k) ^ (c k) =
      ∑ a : Fin d → Fin n, if occupancy a = c then (T.coeff a : ℂ) * ∏ k : Fin n, (z k) ^ (c k) else 0 := by
    intro c; rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  simp_rw [hpush]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (occupancy a)]
  · simp only [↓reduceIte]; congr 1
    have hpart : (Finset.univ : Finset (Fin d)) =
        Finset.univ.biUnion (fun k : Fin n => Finset.univ.filter (fun r => a r = k)) := by
      ext r; simp
    conv_lhs => rw [hpart]
    rw [Finset.prod_biUnion (fun k₁ _ k₂ _ hne => by
      dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro r hr1 hr2
      simp only [Finset.mem_filter] at hr1 hr2; exact hne (hr1.2.symm.trans hr2.2))]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hconst : (∏ r ∈ Finset.univ.filter (fun r : Fin d => a r = k), z (a r)) =
        ∏ _r ∈ Finset.univ.filter (fun r : Fin d => a r = k), z k :=
      Finset.prod_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
    rw [hconst, Finset.prod_const]; rfl
  · intro c _ hne; simp [Ne.symm hne]
  · intro hmem; exfalso; exact hmem (occupancy_mem_validCounts a)

/-- Helper: `tensorCountLaw` is nonnegative when `T.coeff` is nonnegative. -/
private lemma tensorCountLaw_nonneg {d n : ℕ} {T : SymTensor d n} (hnn : ∀ a, 0 ≤ T.coeff a)
    (c : Counts n) : 0 ≤ tensorCountLaw T c :=
  Finset.sum_nonneg fun a _ => by split_ifs; exact hnn a; exact le_rfl

/-- **Elementary Closure of Homogeneous Real Stability under Nonnegative Pólya–Schur Multipliers**:
If `T` is `RealStable` with nonnegative coefficients, `α, β ≥ 0`, and the tilted tensor
`T' = tiltVars (fun j => factorMult d (α j) (β j)) T` has at least one strictly positive coefficient,
then `T'` is `RealStable`!
Proof (Hurwitz-free!): for any `z : Fin n → ℂ` with `∀ k, 0 < (z k).im`, let `ε₀ = min_k (z k).im > 0`
and `P_η(w) = evalC T_η (fun k => z k + w)` where `T_η` shifts `α, β` by `η > 0`.
Then `P_η` is a degree-`d` polynomial with leading coefficient `∑ a, T_η.coeff a > 0`, and every
complex root `r` of `P_η` has `r.im ≤ -ε₀`, hence `‖r‖ ≥ ε₀`. Factoring `P_η` over `ℂ` gives
`‖evalC T_η z‖ = ‖P_η.eval 0‖ ≥ (∑ a, T_η.coeff a) * ε₀^d`. Letting `η → 0⁺` yields
`‖evalC T' z‖ ≥ (∑ a, T'.coeff a) * ε₀^d > 0`. -/
private lemma realStable_tiltVars_factorMult_nonneg {d n : ℕ} (hn : 0 < n) (T : SymTensor d n)
    (hRS : RealStable T) (hnn : ∀ a, 0 ≤ T.coeff a)
    (α β : Fin n → Fin d → ℝ) (hα : ∀ j i, 0 ≤ α j i) (hβ : ∀ j i, 0 ≤ β j i)
    (hne : ∃ a, 0 < (tiltVars (fun j => factorMult d (α j) (β j)) T).coeff a) :
    RealStable (tiltVars (fun j => factorMult d (α j) (β j)) T) := by
  let T' := tiltVars (fun j => factorMult d (α j) (β j)) T
  have hT'_nn : ∀ a, 0 ≤ T'.coeff a := fun a => by
    dsimp only [T', tiltVars]
    refine mul_nonneg (Finset.prod_nonneg fun j _ => ?_) (hnn a)
    have hfp : ∀ m, 0 ≤ (factorPoly d (α j) (β j)).coeff m := by
      have hmul : ∀ (P Q : Polynomial ℝ), (∀ m, 0 ≤ P.coeff m) → (∀ m, 0 ≤ Q.coeff m) →
          ∀ m, 0 ≤ (P * Q).coeff m := fun P Q hP hQ m => by
        rw [Polynomial.coeff_mul]
        exact Finset.sum_nonneg fun x _ => mul_nonneg (hP x.1) (hQ x.2)
      have hrec : ∀ (k : ℕ) (a0 b0 : Fin k → ℝ), (∀ i, 0 ≤ a0 i) → (∀ i, 0 ≤ b0 i) →
          ∀ m, 0 ≤ (factorPoly k a0 b0).coeff m := by
        intro k
        induction k with
        | zero =>
          intro _ _ _ _ m; simp only [factorPoly, Finset.univ_eq_empty, Finset.prod_empty,
            Polynomial.coeff_one]; split_ifs <;> norm_num
        | succ k ih =>
          intro a0 b0 ha0 hb0 m
          rw [factorPoly_succ]
          refine hmul _ _ (fun r => ?_) (ih _ _ (fun i => ha0 i.succ) (fun i => hb0 i.succ)) m
          rcases r with _ | _ | r <;> simp [ha0 0, hb0 0]
      exact hrec d (α j) (β j) (hα j) (hβ j)
    exact div_nonneg (hfp _) (Nat.cast_nonneg _)
  have hsum_T'_pos : 0 < ∑ a : Fin d → Fin n, T'.coeff a := by
    obtain ⟨a₀, ha₀⟩ := hne
    exact Finset.sum_pos' (fun a _ => hT'_nn a) ⟨a₀, Finset.mem_univ a₀, ha₀⟩
  let Tη (η : ℝ) : SymTensor d n :=
    tiltVars (fun j => factorMult d (fun i => α j i + η) (fun i => β j i + η)) T
  have hcont_coeff (a : Fin d → Fin n) : Continuous (fun η : ℝ => (Tη η).coeff a) := by
    change Continuous (fun η : ℝ =>
      (∏ j : Fin n, factorMult d (fun i => α j i + η) (fun i => β j i + η) (occupancy a j)) * T.coeff a)
    have hcp : ∀ (s : Finset (Fin n)) (f : Fin n → ℝ → ℝ),
        (∀ j ∈ s, Continuous (f j)) → Continuous (fun η => ∏ j ∈ s, f j η) := by
      intro s f hf
      induction s using Finset.induction with
      | empty => simp only [Finset.prod_empty]; exact continuous_const
      | insert j s hj ih =>
        have heq : (fun η => ∏ x ∈ insert j s, f x η) = fun η => f j η * ∏ x ∈ s, f x η := by
          funext η; exact Finset.prod_insert hj
        rw [heq]
        exact (hf j (Finset.mem_insert_self j s)).mul (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
    exact (hcp Finset.univ _ fun j _ =>
      continuous_factorMult d (α j) (β j) (occupancy a j)).mul continuous_const
  intro z hz
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let ε₀ : ℝ := Finset.univ.inf' hne_univ (fun k => (z k).im)
  have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff hne_univ).mpr (fun k _ => hz k)
  have hε₀_le : ∀ k : Fin n, ε₀ ≤ (z k).im := fun k => Finset.inf'_le _ (Finset.mem_univ k)
  -- For every `η > 0` with `∑ a, (Tη η).coeff a > 0`, show `‖evalC (Tη η) z‖ ≥ (∑ a, (Tη η).coeff a) * ε₀^d`!
  have hbound (η : ℝ) (hη : 0 < η) (hsum_pos : 0 < ∑ a : Fin d → Fin n, (Tη η).coeff a) :
      (∑ a : Fin d → Fin n, (Tη η).coeff a) * ε₀ ^ d ≤ ‖evalC (Tη η) z‖ := by
    have hRSη : RealStable (Tη η) :=
      realStable_tiltVars_factorMult T hRS (fun j i => α j i + η) (fun j i => β j i + η)
        (fun j i => by linarith [hα j i]) (fun j i => by linarith [hβ j i])
    let P : Polynomial ℂ :=
      ∑ a : Fin d → Fin n, Polynomial.C (((Tη η).coeff a : ℝ) : ℂ) *
        ∏ r : Fin d, (Polynomial.C (z (a r)) + Polynomial.X)
    have hP_eval (w : ℂ) : P.eval w = evalC (Tη η) (fun k => z k + w) := by
      dsimp only [P, evalC]
      rw [poly_eval_finset_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, poly_eval_finset_prod]
      congr 1
      refine Finset.prod_congr rfl fun r _ => by simp
    have hprod_monic (a : Fin d → Fin n) :
        (∏ r : Fin d, (Polynomial.C (z (a r)) + Polynomial.X)).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun r _ => by
        rw [add_comm]; exact Polynomial.monic_X_add_C _
    have hprod_deg (a : Fin d → Fin n) :
        (∏ r : Fin d, (Polynomial.C (z (a r)) + Polynomial.X)).natDegree = d := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ => by
        rw [add_comm]; exact Polynomial.monic_X_add_C _)]
      have h1 : ∀ r : Fin d, (Polynomial.C (z (a r)) + Polynomial.X).natDegree = 1 := fun r => by
        rw [add_comm]; exact Polynomial.natDegree_X_add_C _
      simp [h1]
    have hP_deg_le : P.natDegree ≤ d := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
      calc (Polynomial.C (((Tη η).coeff a : ℝ) : ℂ) *
              ∏ r : Fin d, (Polynomial.C (z (a r)) + Polynomial.X)).natDegree
          ≤ (Polynomial.C (((Tη η).coeff a : ℝ) : ℂ)).natDegree +
              (∏ r : Fin d, (Polynomial.C (z (a r)) + Polynomial.X)).natDegree :=
            Polynomial.natDegree_mul_le
        _ = d := by rw [Polynomial.natDegree_C, zero_add, hprod_deg a]
    have hP_coeff_d : P.coeff d = ((∑ a : Fin d → Fin n, (Tη η).coeff a : ℝ) : ℂ) := by
      have hsc : ∀ (s : Finset (Fin d → Fin n)) (f : (Fin d → Fin n) → Polynomial ℂ),
          (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
        intro s f
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
      dsimp only [P]
      rw [hsc, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hlead1 : (∏ r : Fin d, (Polynomial.C (z (a r)) + Polynomial.X)).coeff d = 1 := by
        have h1 := (hprod_monic a).leadingCoeff
        rw [Polynomial.leadingCoeff, hprod_deg a] at h1
        exact h1
      rw [Polynomial.coeff_C_mul, hlead1, mul_one]
    have hP_coeff_ne : P.coeff d ≠ 0 := by
      rw [hP_coeff_d]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt hsum_pos)
    have hP_deg : P.natDegree = d :=
      le_antisymm hP_deg_le (Polynomial.le_natDegree_of_ne_zero hP_coeff_ne)
    have hP_lead : P.leadingCoeff = ((∑ a : Fin d → Fin n, (Tη η).coeff a : ℝ) : ℂ) := by
      rw [Polynomial.leadingCoeff, hP_deg, hP_coeff_d]
    have hP_ne : P ≠ 0 := fun h0 => hP_coeff_ne (by simp [h0])
    have hsp : P.Splits := IsAlgClosed.splits P
    have hP_fac : P = Polynomial.C P.leadingCoeff *
        (P.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod :=
      (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hsp.natDegree_eq_card_roots.symm).symm
    have hP0 : evalC (Tη η) z = P.eval 0 := by
      rw [hP_eval 0]; congr 1; funext k; simp
    rw [hP0, hP_fac, Polynomial.eval_mul, Polynomial.eval_C, norm_mul, hP_lead,
        Complex.norm_real, Real.norm_of_nonneg (le_of_lt hsum_pos)]
    have hroots_card : P.roots.card = d := by rw [← hP_deg]; exact hsp.natDegree_eq_card_roots.symm
    have hroot_norm : ∀ r ∈ P.roots, ε₀ ≤ ‖(0 : ℂ) - r‖ := by
      intro r hr
      have hr0 : P.eval r = 0 := (Polynomial.mem_roots hP_ne).mp hr
      rw [hP_eval r] at hr0
      have hnot_all : ¬(∀ k : Fin n, 0 < (z k + r).im) := fun hall => hRSη _ hall hr0
      push Not at hnot_all
      obtain ⟨k, hk⟩ := hnot_all
      have hrim : ε₀ ≤ -r.im := by
        simp only [Complex.add_im] at hk
        linarith [hε₀_le k]
      calc ε₀ ≤ -r.im := hrim
        _ ≤ |r.im| := neg_le_abs r.im
        _ = |(-r).im| := by simp
        _ ≤ ‖-r‖ := Complex.abs_im_le_norm (-r)
        _ = ‖(0 : ℂ) - r‖ := by simp
    have hprod_ge : ε₀ ^ P.roots.card ≤
        ‖(P.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod.eval 0‖ := by
      suffices hgen : ∀ s : Multiset ℂ, (∀ r ∈ s, ε₀ ≤ ‖(0 : ℂ) - r‖) →
          ε₀ ^ s.card ≤ ‖(s.map (fun r => Polynomial.X - Polynomial.C r)).prod.eval 0‖ from
        hgen P.roots hroot_norm
      intro s
      induction s using Multiset.induction with
      | empty => intro _; simp
      | cons r s ih =>
        intro hs
        rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, norm_mul, Multiset.card_cons, pow_succ']
        exact mul_le_mul (hs r (Multiset.mem_cons_self r s))
          (ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx)))
          (pow_nonneg (le_of_lt hε₀_pos) _) (norm_nonneg _)
    rw [hroots_card] at hprod_ge
    exact mul_le_mul_of_nonneg_left hprod_ge (le_of_lt hsum_pos)
  -- Pass `η → 0⁺`!
  have hcont_sum : Continuous (fun η : ℝ => ∑ a : Fin d → Fin n, (Tη η).coeff a) := by
    have hcs : ∀ (s : Finset (Fin d → Fin n)) (f : (Fin d → Fin n) → ℝ → ℝ),
        (∀ a ∈ s, Continuous (f a)) → Continuous (fun η => ∑ a ∈ s, f a η) := by
      intro s f hf
      induction s using Finset.induction with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert a s ha ih =>
        have heq : (fun η => ∑ x ∈ insert a s, f x η) = fun η => f a η + ∑ x ∈ s, f x η := by
          funext η; exact Finset.sum_insert ha
        rw [heq]
        exact (hf a (Finset.mem_insert_self a s)).add (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
    exact hcs Finset.univ _ fun a _ => hcont_coeff a
  have hcont_norm : Continuous (fun η : ℝ => ‖evalC (Tη η) z‖) := by
    have hev : Continuous (fun η : ℝ => evalC (Tη η) z) := by
      unfold evalC
      have hcs : ∀ (s : Finset (Fin d → Fin n)) (f : (Fin d → Fin n) → ℝ → ℂ),
          (∀ a ∈ s, Continuous (f a)) → Continuous (fun η => ∑ a ∈ s, f a η) := by
        intro s f hf
        induction s using Finset.induction with
        | empty => simp only [Finset.sum_empty]; exact continuous_const
        | insert a s ha ih =>
          have heq : (fun η => ∑ x ∈ insert a s, f x η) = fun η => f a η + ∑ x ∈ s, f x η := by
            funext η; exact Finset.sum_insert ha
          rw [heq]
          exact (hf a (Finset.mem_insert_self a s)).add (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
      exact hcs Finset.univ _ fun a _ =>
        (Complex.continuous_ofReal.comp (hcont_coeff a)).mul continuous_const
    exact hev.norm
  have hTη0 : Tη 0 = T' := by ext a; simp [Tη, T', tiltVars]
  have hL : Filter.Tendsto (fun η : ℝ => (∑ a : Fin d → Fin n, (Tη η).coeff a) * ε₀ ^ d)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((∑ a : Fin d → Fin n, T'.coeff a) * ε₀ ^ d)) := by
    have h := ((hcont_sum.continuousAt (x := 0) |>.tendsto).mul
      (tendsto_const_nhds (x := ε₀ ^ d))).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [hTη0] using h
  have hR : Filter.Tendsto (fun η : ℝ => ‖evalC (Tη η) z‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖evalC T' z‖) := by
    have h := hcont_norm.continuousAt (x := 0) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [hTη0] using h
  have hev_pos : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ∑ a : Fin d → Fin n, (Tη η).coeff a := by
    have h := hcont_sum.continuousAt (x := 0) |>.eventually
      (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by simpa only [hTη0] using hsum_T'_pos)))
    exact h.filter_mono nhdsWithin_le_nhds
  have hev_le : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (∑ a : Fin d → Fin n, (Tη η).coeff a) * ε₀ ^ d ≤ ‖evalC (Tη η) z‖ := by
    filter_upwards [self_mem_nhdsWithin, hev_pos] with η (hη : 0 < η) hsp
    exact hbound η hη hsp
  have hlim := le_of_tendsto_of_tendsto hL hR hev_le
  have hpos_rhs : 0 < ‖evalC T' z‖ := lt_of_lt_of_le (mul_pos hsum_T'_pos (pow_pos hε₀_pos d)) hlim
  exact norm_pos_iff.mp hpos_rhs

/-- Helper: the number of embeddings `σ : Fin d ↪ Fin N` with image `T` (of size `d`) is `d!`. -/
private lemma card_emb_image_eq_factorial {N d : ℕ} {T : Finset (Fin N)} (hT_card : T.card = d) :
    (Finset.univ.filter (fun σ : Fin d ↪ Fin N => Finset.univ.image σ = T)).card =
      Nat.factorial d := by
  have hbij : (Finset.univ.filter (fun σ : Fin d ↪ Fin N => Finset.univ.image σ = T)).card =
      Fintype.card (Fin d ≃ T) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun σ hσ =>
      Equiv.ofBijective (fun r => ⟨σ r, by
        rw [← (Finset.mem_filter.mp hσ).2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)
        ⟨fun r₁ r₂ h => σ.injective (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
          rw [← (Finset.mem_filter.mp hσ).2, Finset.mem_image] at hx
          obtain ⟨r, _, rfl⟩ := hx; exact ⟨r, rfl⟩⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun σ₁ _ σ₂ _ h =>
        Function.Embedding.ext fun r =>
          congrArg (fun e : Fin d ≃ T => (e r).val) h)
      (fun e _ => ⟨Function.Embedding.mk (fun r => (e r).val)
          (fun r₁ r₂ h => e.injective (Subtype.ext h)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨r, hr⟩ => hr ▸ (e r).2,
            fun hx => ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩⟩⟩,
        Equiv.ext fun r => Subtype.ext rfl⟩)
  rw [hbij]
  have heq_fin : T ≃ Fin d := Fintype.equivFinOfCardEq (by simp [hT_card])
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin d)) heq_fin),
      Fintype.card_perm, Fintype.card_fin]

/-- **MAIN FRONTIER THEOREM — All-Degree (`d ≥ 1`), All-Block (`n ≥ 3`) Non-Pólya–Schur
Lower-Cutoff `RR₂` for EVERY Homogeneous Real-Stable / Strongly Rayleigh Polynomial**:

For ANY degree `d`, ANY number of blocks `n`, ANY homogeneous `RealStable` tensor
`T : SymTensor d n` with nonnegative coefficients (NOT assumed determinantal!), ANY distinct
blocks `u, v, r₀ : Fin n`, ANY background subset `S : Finset (Fin n)` disjoint from `{u, v, r₀}`,
and ANY lower-cutoff weight `α ≤ 1` on `B_{r₀} = 0` (including the non-Pólya–Schur lower cutoff
`B_{r₀} ≥ 1` at `α = 0`), the conditioned `(u, v)`-marginals `M_α(i, j)` satisfy
`M_α(0, 0) * M_α(1, 1) ≤ M_α(1, 0) * M_α(0, 1)`! -/
theorem stronglyRayleigh_tensor_lower_cutoff_rr2 {d n : ℕ}
    (T : SymTensor d n) (hRS : RealStable T) (hnn : ∀ a, 0 ≤ T.coeff a)
    (u v r₀ : Fin n) (huv : u ≠ v) (hru : r₀ ≠ u) (hrv : r₀ ≠ v)
    (S : Finset (Fin n)) (huS : u ∉ S) (hvS : v ∉ S) (hrS : r₀ ∉ S)
    {α : ℝ} (hα : α ≤ 1) :
    let w : Fin n → ℕ → ℝ := fun k m =>
      if k = u ∨ k = v then 1
      else if k = r₀ then (if m = 0 then α else 1)
      else if k ∈ S then 1
      else (if m = 0 then 1 else 0)
    let M (i j : ℕ) : ℝ := ∑ c ∈ validCounts d n,
      if c u = i ∧ c v = j then tensorCountLaw T c * ∏ k : Fin n, w k (c k) else 0
    M 0 0 * M 1 1 ≤ M 1 0 * M 0 1 := by
  intro w M
  -- Handle `d < 2` directly: `M 1 1 = 0`, and `M 1 0, M 0 1` have the same sign (`α * ≥ 0`)!
  by_cases hd2 : d < 2
  · have hM11 : M 1 1 = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      split_ifs with hij
      · exfalso
        have hsum : ∑ k : Fin n, c k = d := (Finset.mem_filter.mp hc).2
        have h2 : c u + c v ≤ ∑ k : Fin n, c k := by
          have hsub : ({u, v} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          calc c u + c v = ∑ k ∈ ({u, v} : Finset (Fin n)), c k := by
                rw [Finset.sum_pair huv]
            _ ≤ ∑ k : Fin n, c k := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
        omega
      · rfl
    have hprod_ge : 0 ≤ M 1 0 * M 0 1 := by
      have hfactor (a₀ b₀ : ℕ) (hab : a₀ + b₀ = 1) :
          M a₀ b₀ = α * ∑ c ∈ validCounts d n,
            if c u = a₀ ∧ c v = b₀ ∧ (∀ k, k ≠ u → k ≠ v → k ≠ r₀ → k ∉ S → c k = 0)
            then tensorCountLaw T c else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c hc => ?_
        have hsum : ∑ k : Fin n, c k = d := (Finset.mem_filter.mp hc).2
        by_cases hij : c u = a₀ ∧ c v = b₀
        · have hcr0 : c r₀ = 0 := by
            have h3 : c u + c v + c r₀ ≤ ∑ k : Fin n, c k := by
              have hsub : ({u, v, r₀} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
              calc c u + c v + c r₀ = ∑ k ∈ ({u, v, r₀} : Finset (Fin n)), c k := by
                    rw [Finset.sum_insert (by simp [huv, hru.symm]),
                        Finset.sum_insert (by simp [hrv.symm]), Finset.sum_singleton]; omega
                _ ≤ ∑ k : Fin n, c k := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
            omega
          by_cases hsupp : ∀ k, k ≠ u → k ≠ v → k ≠ r₀ → k ∉ S → c k = 0
          · have hcond : c u = a₀ ∧ c v = b₀ ∧
                (∀ k, k ≠ u → k ≠ v → k ≠ r₀ → k ∉ S → c k = 0) := ⟨hij.1, hij.2, hsupp⟩
            rw [show (if c u = a₀ ∧ c v = b₀ then tensorCountLaw T c * ∏ k : Fin n, w k (c k) else 0) =
                tensorCountLaw T c * ∏ k : Fin n, w k (c k) by split_ifs; rfl]
            rw [show (if c u = a₀ ∧ c v = b₀ ∧ ∀ k, k ≠ u → k ≠ v → k ≠ r₀ → k ∉ S → c k = 0 then
                tensorCountLaw T c else 0) = tensorCountLaw T c by split_ifs; rfl]
            have hpw : ∏ k : Fin n, w k (c k) = α := by
              rw [Finset.prod_eq_single r₀]
              · simp [w, hru, hrv, hcr0]
              · intro k _ hkr
                by_cases hku : k = u
                · simp [w, hku]
                · by_cases hkv : k = v
                  · simp [w, hkv]
                  · by_cases hkS : k ∈ S
                    · simp [w, hku, hkv, hkr, hkS]
                    · simp [w, hku, hkv, hkr, hkS, hsupp k hku hkv hkr hkS]
              · intro h; exact absurd (Finset.mem_univ r₀) h
            rw [hpw]; ring
          · simp only [hij.1, hij.2, hsupp, and_false, ↓reduceIte, mul_zero]
            push Not at hsupp
            obtain ⟨k₀, hku, hkv, hkr, hkS, hck0⟩ := hsupp
            have hpw : ∏ k : Fin n, w k (c k) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [w, hku, hkv, hkr, hkS, hck0])
            simp [hpw]
        · have hij' : ¬(c u = a₀ ∧ c v = b₀ ∧ ∀ k, k ≠ u → k ≠ v → k ≠ r₀ → k ∉ S → c k = 0) :=
            fun h => hij ⟨h.1, h.2.1⟩
          simp [hij, hij']
      rw [hfactor 1 0 rfl, hfactor 0 1 rfl]
      have h1 : 0 ≤ ∑ c ∈ validCounts d n,
          if c u = 1 ∧ c v = 0 ∧ (∀ k, k ≠ u → k ≠ v → k ≠ r₀ → k ∉ S → c k = 0)
          then tensorCountLaw T c else 0 :=
        Finset.sum_nonneg fun c _ => by split_ifs; exact tensorCountLaw_nonneg hnn c; exact le_rfl
      have h2 : 0 ≤ ∑ c ∈ validCounts d n,
          if c u = 0 ∧ c v = 1 ∧ (∀ k, k ≠ u → k ≠ v → k ≠ r₀ → k ∉ S → c k = 0)
          then tensorCountLaw T c else 0 :=
        Finset.sum_nonneg fun c _ => by split_ifs; exact tensorCountLaw_nonneg hnn c; exact le_rfl
      nlinarith [sq_nonneg α, mul_nonneg h1 h2]
    rw [hM11, mul_zero]; exact hprod_ge
  push Not at hd2
  -- Step 1: Truncate `T` to degree `≤ 1` in `u` and `v`, and `= 0` outside `{u, v, r₀} ∪ S`,
  -- using `RealStablePolyaSchur.realStable_tiltVars_factorMult`!
  let wt : Fin n → ℕ → ℝ := fun k m =>
    if k = u ∨ k = v then (if m ≤ 1 then 1 else 0)
    else if k = r₀ ∨ k ∈ S then 1
    else (if m = 0 then 1 else 0)
  have hwt_factor : ∀ k : Fin n, ∃ (αk βk : Fin d → ℝ),
      (∀ i, 0 ≤ αk i) ∧ (∀ i, 0 ≤ βk i) ∧
      (∀ m ≤ d, wt k m = factorMult d αk βk m) := by
    intro k
    by_cases hkuv : k = u ∨ k = v
    · obtain ⟨αk, βk, hαk, hβk, hfm⟩ := factorMult_len2_interval (d := d) (c := 0) (by omega) 1 1
        zero_le_one zero_le_one
      refine ⟨αk, βk, hαk, hβk, fun m hm => ?_⟩
      rw [hfm m hm]
      simp only [wt, hkuv, ↓reduceIte]
      rcases m with _ | _ | m <;> simp
    · by_cases hkrS : k = r₀ ∨ k ∈ S
      · -- Constant weight `1`: `αk = 1, βk = 1` gives `factorPoly = (1 + X)^d`, `factorMult = 1`!
        refine ⟨fun _ => 1, fun _ => 1, fun _ => zero_le_one, fun _ => zero_le_one, fun m hm => ?_⟩
        simp only [wt, hkuv, hkrS, ↓reduceIte]
        have hfp : ∀ k : ℕ, factorPoly k (fun _ => (1 : ℝ)) (fun _ => 1) = (1 + Polynomial.X) ^ k := by
          intro k
          induction k with
          | zero => simp [factorPoly]
          | succ k ih =>
            rw [factorPoly_succ, ih, pow_succ, mul_comm]
            simp
        unfold factorMult
        rw [hfp d]
        have hcoeff : ((1 + Polynomial.X : Polynomial ℝ) ^ d).coeff m = (Nat.choose d m : ℝ) := by
          rw [add_comm, Polynomial.coeff_X_add_one_pow]
        rw [hcoeff]
        have hch : (Nat.choose d m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'
        exact (div_self hch).symm
      · obtain ⟨αk, βk, hαk, hβk, hfm⟩ := factorMult_exact_pin (d := d) (c := 0) (Nat.zero_le d)
        refine ⟨αk, βk, hαk, hβk, fun m hm => ?_⟩
        rw [hfm m hm]
        simp only [wt, hkuv, hkrS, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, div_one]
  choose αf βf hαf hβf hfm_eq using hwt_factor
  let T' : SymTensor d n := tiltVars wt T
  have hT'_eq : T' = tiltVars (fun k => factorMult d (αf k) (βf k)) T := by
    ext a
    simp only [T', tiltVars]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    exact hfm_eq k (occupancy a k) (by
      calc occupancy a k ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
        _ = d := Fintype.card_fin d)
  have hT'_nn : ∀ a, 0 ≤ T'.coeff a := fun a => by
    simp only [T', tiltVars]
    refine mul_nonneg (Finset.prod_nonneg fun k _ => ?_) (hnn a)
    simp only [wt]; split_ifs <;> norm_num
  have hT'_law (c : Counts n) :
      tensorCountLaw T' c = tensorCountLaw T c * ∏ k : Fin n, wt k (c k) := by
    simp only [tensorCountLaw, T', tiltVars, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · rw [h]; ring
    · simp
  -- Handle the trivial case where `T'` is identically zero on `validCounts d n`.
  by_cases hzero : ∀ c ∈ validCounts d n, tensorCountLaw T' c = 0
  · have hM_zero (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) : M i j = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      split_ifs with hij
      · have h0 := hzero c hc
        rw [hT'_law c] at h0
        by_cases hsupp : ∀ k, k ≠ u → k ≠ v → k ≠ r₀ → k ∉ S → c k = 0
        · have hwt1 : ∏ k : Fin n, wt k (c k) = 1 := by
            refine Finset.prod_eq_one fun k _ => ?_
            by_cases hku : k = u
            · subst hku; simp [wt, hij.1, hi]
            · by_cases hkv : k = v
              · subst hkv; simp [wt, hij.2, hj]
              · by_cases hkr : k = r₀
                · simp [wt, hkr, hru, hrv]
                · by_cases hkS : k ∈ S
                  · simp [wt, hku, hkv, hkS]
                  · simp [wt, hku, hkv, hkr, hkS, hsupp k hku hkv hkr hkS]
          rw [hwt1, mul_one] at h0
          rw [h0, zero_mul]
        · push Not at hsupp
          obtain ⟨k₀, hku, hkv, hkr, hkS, hck0⟩ := hsupp
          have hpw : ∏ k : Fin n, w k (c k) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [w, hku, hkv, hkr, hkS, hck0])
          rw [hpw, mul_zero]
      · rfl
    rw [hM_zero 0 0 (by omega) (by omega), hM_zero 1 1 le_rfl le_rfl,
        hM_zero 1 0 le_rfl (by omega), hM_zero 0 1 (by omega) le_rfl]
  push Not at hzero
  obtain ⟨c₀, hc₀_mem, hc₀_ne⟩ := hzero
  have hc₀_pos : 0 < tensorCountLaw T' c₀ :=
    lt_of_le_of_ne (tensorCountLaw_nonneg hT'_nn c₀) (Ne.symm hc₀_ne)
  have hT'_pos_exists : ∃ a, 0 < T'.coeff a := by
    by_contra hall
    push Not at hall
    have h0 : tensorCountLaw T' c₀ = 0 :=
      Finset.sum_eq_zero fun a _ => by
        split_ifs
        · exact le_antisymm (hall a) (hT'_nn a)
        · rfl
    linarith
  have hT'_RS : RealStable T' := by
    rw [hT'_eq]
    exact realStable_tiltVars_factorMult_nonneg (Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ u)))
      T hRS hnn αf βf hαf hβf (by rwa [← hT'_eq])
  -- Step 2: For any `δ > 0`, apply the stability-preserving shift
  -- `z_u = x + δ(1 + t), z_v = y + δ(1 + t), z_{r₀} = t + δ, z_k = 1 + δ t (k ∈ S)`!
  -- Build the 4 shifted univariate polynomials `a_δ, b_δ, c_δ, dd_δ : Polynomial ℝ` directly!
  let L_u (δ : ℝ) : Polynomial ℝ := Polynomial.C δ * (1 + Polynomial.X)
  let L_r (δ : ℝ) : Polynomial ℝ := Polynomial.C δ + Polynomial.X
  let L_S (δ : ℝ) : Polynomial ℝ := 1 + Polynomial.C δ * Polynomial.X
  let basePoly (δ : ℝ) (c : Counts n) : Polynomial ℝ :=
    L_r δ ^ (c r₀) * L_S δ ^ (∑ k ∈ S, c k)
  let aδ (δ : ℝ) : Polynomial ℝ :=
    ∑ c ∈ validCounts d n, Polynomial.C (tensorCountLaw T' c) *
      L_u δ ^ (c u + c v) * basePoly δ c
  let bδ (δ : ℝ) : Polynomial ℝ :=
    ∑ c ∈ validCounts d n,
      if c u = 1 then Polynomial.C (tensorCountLaw T' c) * L_u δ ^ (c v) * basePoly δ c else 0
  let cδ (δ : ℝ) : Polynomial ℝ :=
    ∑ c ∈ validCounts d n,
      if c v = 1 then Polynomial.C (tensorCountLaw T' c) * L_u δ ^ (c u) * basePoly δ c else 0
  let ddδ (δ : ℝ) : Polynomial ℝ :=
    ∑ c ∈ validCounts d n,
      if c u = 1 ∧ c v = 1 then Polynomial.C (tensorCountLaw T' c) * basePoly δ c else 0
  -- Key support property of `T'`: any `c` with `tensorCountLaw T' c ≠ 0` has `c u ≤ 1, c v ≤ 1`,
  -- and `c k = 0` outside `{u, v, r₀} ∪ S`.
  have hT'_supp (c : Counts n) (hc : tensorCountLaw T' c ≠ 0) :
      c u ≤ 1 ∧ c v ≤ 1 ∧ (∀ k, k ≠ u → k ≠ v → k ≠ r₀ → k ∉ S → c k = 0) := by
    rw [hT'_law c] at hc
    have hprod_ne : ∏ k : Fin n, wt k (c k) ≠ 0 := right_ne_zero_of_mul hc
    refine ⟨?_, ?_, ?_⟩
    · by_contra hgt; push Not at hgt
      exact hprod_ne (Finset.prod_eq_zero (Finset.mem_univ u) (by simp [wt, Nat.not_le.mpr hgt]))
    · by_contra hgt; push Not at hgt
      exact hprod_ne (Finset.prod_eq_zero (Finset.mem_univ v) (by simp [wt, Nat.not_le.mpr hgt]))
    · intro k hku hkv hkr hkS
      by_contra hck0
      exact hprod_ne (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [wt, hku, hkv, hkr, hkS, hck0]))
  -- Key evaluation identity: `aδ(t) + bδ(t) x + cδ(t) y + ddδ(t) x y = evalC T' z`!
  have heval_shift (δ : ℝ) (x y t : ℂ) :
      ((aδ δ).map (algebraMap ℝ ℂ)).eval t +
      ((bδ δ).map (algebraMap ℝ ℂ)).eval t * x +
      ((cδ δ).map (algebraMap ℝ ℂ)).eval t * y +
      ((ddδ δ).map (algebraMap ℝ ℂ)).eval t * x * y =
      evalC T' (fun k =>
        if k = u then x + (δ : ℂ) * (1 + t)
        else if k = v then y + (δ : ℂ) * (1 + t)
        else if k = r₀ then (δ : ℂ) + t
        else if k ∈ S then 1 + (δ : ℂ) * t
        else Complex.I) := by
    let z : Fin n → ℂ := fun k =>
      if k = u then x + (δ : ℂ) * (1 + t)
      else if k = v then y + (δ : ℂ) * (1 + t)
      else if k = r₀ then (δ : ℂ) + t
      else if k ∈ S then 1 + (δ : ℂ) * t
      else Complex.I
    rw [evalC_eq_sum_validCounts T' z]
    simp only [aδ, bδ, cδ, ddδ, Polynomial.map_sum, poly_eval_finset_sum]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h0 : tensorCountLaw T' c = 0
    · simp [h0]
    obtain ⟨hcu, hcv, hsupp⟩ := hT'_supp c h0
    have hprod_z : ∏ k : Fin n, (z k) ^ (c k) =
        (x + (δ : ℂ) * (1 + t)) ^ (c u) * (y + (δ : ℂ) * (1 + t)) ^ (c v) *
        ((δ : ℂ) + t) ^ (c r₀) * (1 + (δ : ℂ) * t) ^ (∑ k ∈ S, c k) := by
      have hsub : ({u, v, r₀} ∪ S : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_subset hsub (fun k _ hk => by
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [hsupp k hk.1.1 hk.1.2.1 hk.1.2.2 hk.2, pow_zero])]
      have hdisj : Disjoint ({u, v, r₀} : Finset (Fin n)) S := by
        rw [Finset.disjoint_left]; intro k hk hkS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl <;> contradiction
      rw [Finset.prod_union hdisj,
          Finset.prod_insert (by simp [huv, hru.symm]),
          Finset.prod_insert (by simp [hrv.symm]),
          Finset.prod_singleton]
      have hzu : z u = x + (δ : ℂ) * (1 + t) := by simp [z]
      have hzv : z v = y + (δ : ℂ) * (1 + t) := by simp [z, huv.symm]
      have hzr : z r₀ = (δ : ℂ) + t := by simp [z, hru, hrv]
      have hzS : ∀ k ∈ S, z k = 1 + (δ : ℂ) * t := fun k hk => by
        have hku : k ≠ u := fun h => huS (h ▸ hk)
        have hkv : k ≠ v := fun h => hvS (h ▸ hk)
        have hkr : k ≠ r₀ := fun h => hrS (h ▸ hk)
        simp [z, hku, hkv, hkr, hk]
      rw [hzu, hzv, hzr]
      have hSprod : ∏ k ∈ S, (z k) ^ (c k) = (1 + (δ : ℂ) * t) ^ (∑ k ∈ S, c k) := by
        calc ∏ k ∈ S, (z k) ^ (c k) = ∏ k ∈ S, (1 + (δ : ℂ) * t) ^ (c k) :=
              Finset.prod_congr rfl fun k hk => by rw [hzS k hk]
          _ = (1 + (δ : ℂ) * t) ^ (∑ k ∈ S, c k) := by rw [Finset.prod_pow_eq_pow_sum]
      rw [hSprod]; ring
    rw [hprod_z]
    have hbase : ((basePoly δ c).map (algebraMap ℝ ℂ)).eval t =
        ((δ : ℂ) + t) ^ (c r₀) * (1 + (δ : ℂ) * t) ^ (∑ k ∈ S, c k) := by
      simp [basePoly, L_r, L_S]
    have hLu : ((L_u δ).map (algebraMap ℝ ℂ)).eval t = (δ : ℂ) * (1 + t) := by
      simp [L_u]
    -- Case split on `c u ∈ {0, 1}` and `c v ∈ {0, 1}`!
    have hcu_cases : c u = 0 ∨ c u = 1 := by omega
    have hcv_cases : c v = 0 ∨ c v = 1 := by omega
    rcases hcu_cases with hcu | hcu <;> rcases hcv_cases with hcv | hcv <;>
      simp [hcu, hcv, hbase, hLu] <;> ring
  -- Step 3: For every `δ > 0`, `(aδ δ, bδ δ, cδ δ, ddδ δ)` satisfies all hypotheses of
  -- `realStable_bivar_lower_cutoff_rr2`!
  have hpos_delta (δ : ℝ) (hδ : 0 < δ) :
      ((aδ δ).eval 1 - (1 - α) * (aδ δ).eval 0) * ((ddδ δ).eval 1 - (1 - α) * (ddδ δ).eval 0) ≤
        ((bδ δ).eval 1 - (1 - α) * (bδ δ).eval 0) * ((cδ δ).eval 1 - (1 - α) * (cδ δ).eval 0) := by
    have hRSδ : IsBivarRealStable (aδ δ) (bδ δ) (cδ δ) (ddδ δ) := by
      intro x y t hx hy ht
      rw [heval_shift δ x y t]
      apply hT'_RS
      intro k
      split_ifs
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_im, zero_add, zero_mul, add_zero]
        linarith [mul_pos hδ ht]
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_im, zero_add, zero_mul, add_zero]
        linarith [mul_pos hδ ht]
      · simp [ht]
      · simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos hδ ht
      · simp
    have ha_uhp : ∀ t : ℂ, 0 < t.im → ((aδ δ).map (algebraMap ℝ ℂ)).eval t ≠ 0 := by
      intro t ht
      have hev0 := heval_shift δ 0 0 t
      simp only [mul_zero, add_zero, zero_add] at hev0
      rw [hev0]
      apply hT'_RS
      intro k
      split_ifs
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_im, Complex.one_im, zero_add, zero_mul, add_zero]
        exact mul_pos hδ ht
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_im, Complex.one_im, zero_add, zero_mul, add_zero]
        exact mul_pos hδ ht
      · simp [ht]
      · simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos hδ ht
      · simp
    -- Helper: nonnegative coefficients & degree of products of positive linear factors!
    have hcoeff_nn_lin (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (m : ℕ) :
        0 ≤ (Polynomial.C p + Polynomial.C q * Polynomial.X).coeff m := by
      rcases m with _ | _ | m <;> simp [hp, hq]
    have hcoeff_nn_mul (P Q : Polynomial ℝ) (hP : ∀ m, 0 ≤ P.coeff m) (hQ : ∀ m, 0 ≤ Q.coeff m)
        (m : ℕ) : 0 ≤ (P * Q).coeff m := by
      rw [Polynomial.coeff_mul]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (hP x.1) (hQ x.2)
    have hcoeff_nn_pow (P : Polynomial ℝ) (hP : ∀ m, 0 ≤ P.coeff m) (k m : ℕ) :
        0 ≤ (P ^ k).coeff m := by
      induction k generalizing m with
      | zero => rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> norm_num
      | succ k ih => rw [pow_succ]; exact hcoeff_nn_mul _ _ ih hP m
    have hLu_nn (m : ℕ) : 0 ≤ (L_u δ).coeff m := by
      have : L_u δ = Polynomial.C δ + Polynomial.C δ * Polynomial.X := by
        simp [L_u, mul_add]
      rw [this]; exact hcoeff_nn_lin δ δ (le_of_lt hδ) (le_of_lt hδ) m
    have hLr_nn (m : ℕ) : 0 ≤ (L_r δ).coeff m := by
      have : L_r δ = Polynomial.C δ + Polynomial.C 1 * Polynomial.X := by simp [L_r]
      rw [this]; exact hcoeff_nn_lin δ 1 (le_of_lt hδ) zero_le_one m
    have hLS_nn (m : ℕ) : 0 ≤ (L_S δ).coeff m := by
      have : L_S δ = Polynomial.C 1 + Polynomial.C δ * Polynomial.X := by simp [L_S]
      rw [this]; exact hcoeff_nn_lin 1 δ zero_le_one (le_of_lt hδ) m
    have hbase_nn (c : Counts n) (m : ℕ) : 0 ≤ (basePoly δ c).coeff m :=
      hcoeff_nn_mul _ _ (hcoeff_nn_pow _ hLr_nn _) (hcoeff_nn_pow _ hLS_nn _) m
    have hsum_coeff (s : Finset (Counts n)) (f : Counts n → Polynomial ℝ) (m : ℕ) :
        (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
    have ha_nn (m : ℕ) : 0 ≤ (aδ δ).coeff m := by
      dsimp only [aδ]
      rw [hsum_coeff]
      refine Finset.sum_nonneg fun c _ => ?_
      exact hcoeff_nn_mul _ _ (hcoeff_nn_mul _ _ (fun k => by
        rcases k with _ | k <;> simp [tensorCountLaw_nonneg hT'_nn c]) (hcoeff_nn_pow _ hLu_nn _))
        (hbase_nn c) m
    -- Degree bounds for `L_u δ, L_r δ, L_S δ`!
    have hnatDeg_lin (p q : ℝ) (hq : q ≠ 0) :
        (Polynomial.C p + Polynomial.C q * Polynomial.X).natDegree = 1 := by
      refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by simp [hq]))
      calc (Polynomial.C p + Polynomial.C q * Polynomial.X).natDegree
          ≤ max (Polynomial.C p).natDegree (Polynomial.C q * Polynomial.X).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max 0 ((Polynomial.C q).natDegree + Polynomial.X.natDegree) := by
            rw [Polynomial.natDegree_C]
            exact max_le_max_left _ Polynomial.natDegree_mul_le
        _ = 1 := by simp
    have hLu_deg : (L_u δ).natDegree = 1 := by
      have : L_u δ = Polynomial.C δ + Polynomial.C δ * Polynomial.X := by simp [L_u, mul_add]
      rw [this]; exact hnatDeg_lin δ δ (ne_of_gt hδ)
    have hLr_deg : (L_r δ).natDegree = 1 := by
      have : L_r δ = Polynomial.C δ + Polynomial.C 1 * Polynomial.X := by simp [L_r]
      rw [this]; exact hnatDeg_lin δ 1 one_ne_zero
    have hLS_deg : (L_S δ).natDegree = 1 := by
      have : L_S δ = Polynomial.C 1 + Polynomial.C δ * Polynomial.X := by simp [L_S]
      rw [this]; exact hnatDeg_lin 1 δ (ne_of_gt hδ)
    have hLu_lead : (L_u δ).leadingCoeff = δ := by
      rw [Polynomial.leadingCoeff, hLu_deg]; simp [L_u, mul_add]
    have hLr_lead : (L_r δ).leadingCoeff = 1 := by
      rw [Polynomial.leadingCoeff, hLr_deg]; simp [L_r]
    have hLS_lead : (L_S δ).leadingCoeff = δ := by
      rw [Polynomial.leadingCoeff, hLS_deg]; simp [L_S, Polynomial.coeff_one]
    have hcount_sum (c : Counts n) (hc_mem : c ∈ validCounts d n) (hc_ne : tensorCountLaw T' c ≠ 0) :
        c u + c v + c r₀ + ∑ k ∈ S, c k = d := by
      obtain ⟨_, _, hsupp⟩ := hT'_supp c hc_ne
      have hsum : ∑ k : Fin n, c k = d := (Finset.mem_filter.mp hc_mem).2
      have hsub : ({u, v, r₀} ∪ S : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← hsum, ← Finset.sum_subset hsub (fun k _ hk => by
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact hsupp k hk.1.1 hk.1.2.1 hk.1.2.2 hk.2)]
      have hdisj : Disjoint ({u, v, r₀} : Finset (Fin n)) S := by
        rw [Finset.disjoint_left]; intro k hk hkS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl <;> contradiction
      rw [Finset.sum_union hdisj,
          Finset.sum_insert (by simp [huv, hru.symm]),
          Finset.sum_insert (by simp [hrv.symm]),
          Finset.sum_singleton]
      omega
    have hterm_deg_le (c : Counts n) (hc_mem : c ∈ validCounts d n) :
        (Polynomial.C (tensorCountLaw T' c) * L_u δ ^ (c u + c v) * basePoly δ c).natDegree ≤ d := by
      by_cases h0 : tensorCountLaw T' c = 0
      · simp [h0]
      have htot := hcount_sum c hc_mem h0
      calc (Polynomial.C (tensorCountLaw T' c) * L_u δ ^ (c u + c v) * basePoly δ c).natDegree
          ≤ (Polynomial.C (tensorCountLaw T' c) * L_u δ ^ (c u + c v)).natDegree +
              (basePoly δ c).natDegree := Polynomial.natDegree_mul_le
        _ ≤ ((Polynomial.C (tensorCountLaw T' c)).natDegree + (L_u δ ^ (c u + c v)).natDegree) +
              ((L_r δ ^ (c r₀)).natDegree + (L_S δ ^ (∑ k ∈ S, c k)).natDegree) :=
            Nat.add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_mul_le
        _ ≤ (0 + (c u + c v) * (L_u δ).natDegree) +
              (c r₀ * (L_r δ).natDegree + (∑ k ∈ S, c k) * (L_S δ).natDegree) := by
            rw [Polynomial.natDegree_C]
            exact Nat.add_le_add (Nat.add_le_add le_rfl Polynomial.natDegree_pow_le)
              (Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le)
        _ = d := by rw [hLu_deg, hLr_deg, hLS_deg]; omega
    have ha_deg_le : (aδ δ).natDegree ≤ d :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun c hc => hterm_deg_le c hc
    -- Check `(aδ δ).coeff d > 0` (from `c₀`) so `(aδ δ).natDegree = d`!
    have ha_coeff_d_pos : 0 < (aδ δ).coeff d := by
      dsimp only [aδ]
      rw [hsum_coeff]
      refine Finset.sum_pos' (fun c _ => hcoeff_nn_mul _ _ (hcoeff_nn_mul _ _ (fun k => by
        rcases k with _ | k <;> simp [tensorCountLaw_nonneg hT'_nn c]) (hcoeff_nn_pow _ hLu_nn _))
        (hbase_nn c) d) ⟨c₀, hc₀_mem, ?_⟩
      have htot := hcount_sum c₀ hc₀_mem hc₀_ne
      let P0 := Polynomial.C (tensorCountLaw T' c₀) * L_u δ ^ (c₀ u + c₀ v) * basePoly δ c₀
      have hP0_deg : P0.natDegree = d := by
        have h1 : (L_u δ ^ (c₀ u + c₀ v)).natDegree = c₀ u + c₀ v := by
          rw [Polynomial.natDegree_pow, hLu_deg, mul_one]
        have h2 : (L_r δ ^ (c₀ r₀)).natDegree = c₀ r₀ := by
          rw [Polynomial.natDegree_pow, hLr_deg, mul_one]
        have h3 : (L_S δ ^ (∑ k ∈ S, c₀ k)).natDegree = ∑ k ∈ S, c₀ k := by
          rw [Polynomial.natDegree_pow, hLS_deg, mul_one]
        have hLu_ne : L_u δ ≠ 0 := by
          intro h; rw [h, Polynomial.leadingCoeff_zero] at hLu_lead; linarith
        have hLr_ne : L_r δ ≠ 0 := by
          intro h; rw [h, Polynomial.leadingCoeff_zero] at hLr_lead; linarith
        have hLS_ne : L_S δ ≠ 0 := by
          intro h; rw [h, Polynomial.leadingCoeff_zero] at hLS_lead; linarith
        dsimp only [P0, basePoly]
        rw [Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hc₀_ne) (pow_ne_zero _ hLu_ne))
              (mul_ne_zero (pow_ne_zero _ hLr_ne) (pow_ne_zero _ hLS_ne)),
            Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hc₀_ne) (pow_ne_zero _ hLu_ne),
            Polynomial.natDegree_mul (pow_ne_zero _ hLr_ne) (pow_ne_zero _ hLS_ne),
            Polynomial.natDegree_C, h1, h2, h3]
        omega
      have hP0_lead : 0 < P0.leadingCoeff := by
        dsimp only [P0, basePoly]
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
            Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_pow,
            Polynomial.leadingCoeff_pow, hLu_lead, hLr_lead, hLS_lead]
        positivity
      change 0 < P0.coeff d
      rw [← hP0_deg]
      exact hP0_lead
    have ha_deg : (aδ δ).natDegree = d :=
      le_antisymm ha_deg_le (Polynomial.le_natDegree_of_ne_zero (ne_of_gt ha_coeff_d_pos))
    have ha0 : 0 < (aδ δ).eval 0 := by
      dsimp only [aδ]
      rw [poly_eval_finset_sum]
      refine Finset.sum_pos' (fun c _ => ?_) ⟨c₀, hc₀_mem, ?_⟩
      · simp only [basePoly, L_u, L_r, L_S, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
          add_zero, mul_one, mul_zero, one_pow]
        exact mul_nonneg (mul_nonneg (tensorCountLaw_nonneg hT'_nn c) (pow_nonneg (le_of_lt hδ) _))
          (pow_nonneg (le_of_lt hδ) _)
      · simp only [basePoly, L_u, L_r, L_S, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
          add_zero, mul_one, mul_zero, one_pow]
        positivity
    have hb_deg : bδ δ = 0 ∨ (bδ δ).natDegree < d := by
      right
      have hle : (bδ δ).natDegree ≤ d - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun c hc => ?_
        split_ifs with hcu1
        · by_cases h0 : tensorCountLaw T' c = 0
          · simp [h0]
          have htot := hcount_sum c hc h0
          calc (Polynomial.C (tensorCountLaw T' c) * L_u δ ^ (c v) * basePoly δ c).natDegree
              ≤ ((Polynomial.C (tensorCountLaw T' c)).natDegree + (L_u δ ^ (c v)).natDegree) +
                  ((L_r δ ^ (c r₀)).natDegree + (L_S δ ^ (∑ k ∈ S, c k)).natDegree) :=
                Polynomial.natDegree_mul_le.trans
                  (Nat.add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_mul_le)
            _ ≤ (0 + c v * (L_u δ).natDegree) +
                  (c r₀ * (L_r δ).natDegree + (∑ k ∈ S, c k) * (L_S δ).natDegree) := by
                rw [Polynomial.natDegree_C]
                exact Nat.add_le_add (Nat.add_le_add le_rfl Polynomial.natDegree_pow_le)
                  (Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le)
            _ = d - 1 := by rw [hLu_deg, hLr_deg, hLS_deg]; omega
        · simp
      omega
    have hc_deg : cδ δ = 0 ∨ (cδ δ).natDegree < d := by
      right
      have hle : (cδ δ).natDegree ≤ d - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun c hc => ?_
        split_ifs with hcv1
        · by_cases h0 : tensorCountLaw T' c = 0
          · simp [h0]
          have htot := hcount_sum c hc h0
          calc (Polynomial.C (tensorCountLaw T' c) * L_u δ ^ (c u) * basePoly δ c).natDegree
              ≤ ((Polynomial.C (tensorCountLaw T' c)).natDegree + (L_u δ ^ (c u)).natDegree) +
                  ((L_r δ ^ (c r₀)).natDegree + (L_S δ ^ (∑ k ∈ S, c k)).natDegree) :=
                Polynomial.natDegree_mul_le.trans
                  (Nat.add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_mul_le)
            _ ≤ (0 + c u * (L_u δ).natDegree) +
                  (c r₀ * (L_r δ).natDegree + (∑ k ∈ S, c k) * (L_S δ).natDegree) := by
                rw [Polynomial.natDegree_C]
                exact Nat.add_le_add (Nat.add_le_add le_rfl Polynomial.natDegree_pow_le)
                  (Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le)
            _ = d - 1 := by rw [hLu_deg, hLr_deg, hLS_deg]; omega
        · simp
      omega
    have hdd_deg : ddδ δ = 0 ∨ (ddδ δ).natDegree + 2 ≤ d := by
      right
      have hle : (ddδ δ).natDegree ≤ d - 2 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun c hc => ?_
        split_ifs with hcuv1
        · by_cases h0 : tensorCountLaw T' c = 0
          · simp [h0]
          have htot := hcount_sum c hc h0
          calc (Polynomial.C (tensorCountLaw T' c) * basePoly δ c).natDegree
              ≤ (Polynomial.C (tensorCountLaw T' c)).natDegree +
                  ((L_r δ ^ (c r₀)).natDegree + (L_S δ ^ (∑ k ∈ S, c k)).natDegree) :=
                Polynomial.natDegree_mul_le.trans (Nat.add_le_add le_rfl Polynomial.natDegree_mul_le)
            _ ≤ 0 + (c r₀ * (L_r δ).natDegree + (∑ k ∈ S, c k) * (L_S δ).natDegree) := by
                rw [Polynomial.natDegree_C]
                exact Nat.add_le_add le_rfl (Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le)
            _ = d - 2 := by rw [hLr_deg, hLS_deg]; omega
        · simp
      omega
    exact realStable_bivar_lower_cutoff_rr2 (aδ δ) (bδ δ) (cδ δ) (ddδ δ)
      hRSδ ha_uhp ha_nn ha_deg ha0 hb_deg hc_deg hdd_deg hα
  -- Step 4: Take `δ → 0⁺` and identify `(aδ 0, bδ 0, cδ 0, ddδ 0)` with `M 0 0, M 1 0, M 0 1, M 1 1`!
  have hcont_eval_a (t : ℝ) : Continuous (fun δ : ℝ => (aδ δ).eval t) := by
    have : (fun δ : ℝ => (aδ δ).eval t) = fun δ =>
        ∑ c ∈ validCounts d n, tensorCountLaw T' c * (δ * (1 + t)) ^ (c u + c v) *
          ((δ + t) ^ (c r₀) * (1 + δ * t) ^ (∑ k ∈ S, c k)) := by
      funext δ; simp [aδ, basePoly, L_u, L_r, L_S, poly_eval_finset_sum]
    rw [this]; fun_prop
  have hcont_eval_b (t : ℝ) : Continuous (fun δ : ℝ => (bδ δ).eval t) := by
    have : (fun δ : ℝ => (bδ δ).eval t) = fun δ =>
        ∑ c ∈ (validCounts d n).filter (fun c => c u = 1),
          tensorCountLaw T' c * (δ * (1 + t)) ^ (c v) *
          ((δ + t) ^ (c r₀) * (1 + δ * t) ^ (∑ k ∈ S, c k)) := by
      funext δ
      simp only [bδ, poly_eval_finset_sum]
      simp_rw [apply_ite (Polynomial.eval t), Polynomial.eval_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ => by simp [basePoly, L_u, L_r, L_S]
    rw [this]; fun_prop
  have hcont_eval_c (t : ℝ) : Continuous (fun δ : ℝ => (cδ δ).eval t) := by
    have : (fun δ : ℝ => (cδ δ).eval t) = fun δ =>
        ∑ c ∈ (validCounts d n).filter (fun c => c v = 1),
          tensorCountLaw T' c * (δ * (1 + t)) ^ (c u) *
          ((δ + t) ^ (c r₀) * (1 + δ * t) ^ (∑ k ∈ S, c k)) := by
      funext δ
      simp only [cδ, poly_eval_finset_sum]
      simp_rw [apply_ite (Polynomial.eval t), Polynomial.eval_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ => by simp [basePoly, L_u, L_r, L_S]
    rw [this]; fun_prop
  have hcont_eval_dd (t : ℝ) : Continuous (fun δ : ℝ => (ddδ δ).eval t) := by
    have : (fun δ : ℝ => (ddδ δ).eval t) = fun δ =>
        ∑ c ∈ (validCounts d n).filter (fun c => c u = 1 ∧ c v = 1),
          tensorCountLaw T' c * ((δ + t) ^ (c r₀) * (1 + δ * t) ^ (∑ k ∈ S, c k)) := by
      funext δ
      simp only [ddδ, poly_eval_finset_sum]
      simp_rw [apply_ite (Polynomial.eval t), Polynomial.eval_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ => by simp [basePoly, L_r, L_S]
    rw [this]; fun_prop
  have hlim :
      ((aδ 0).eval 1 - (1 - α) * (aδ 0).eval 0) * ((ddδ 0).eval 1 - (1 - α) * (ddδ 0).eval 0) ≤
        ((bδ 0).eval 1 - (1 - α) * (bδ 0).eval 0) * ((cδ 0).eval 1 - (1 - α) * (cδ 0).eval 0) := by
    have hcont_L : Continuous (fun δ : ℝ =>
        ((aδ δ).eval 1 - (1 - α) * (aδ δ).eval 0) * ((ddδ δ).eval 1 - (1 - α) * (ddδ δ).eval 0)) :=
      ((hcont_eval_a 1).sub (continuous_const.mul (hcont_eval_a 0))).mul
        ((hcont_eval_dd 1).sub (continuous_const.mul (hcont_eval_dd 0)))
    have hcont_R : Continuous (fun δ : ℝ =>
        ((bδ δ).eval 1 - (1 - α) * (bδ δ).eval 0) * ((cδ δ).eval 1 - (1 - α) * (cδ δ).eval 0)) :=
      ((hcont_eval_b 1).sub (continuous_const.mul (hcont_eval_b 0))).mul
        ((hcont_eval_c 1).sub (continuous_const.mul (hcont_eval_c 0)))
    have hL := hcont_L.continuousAt (x := 0) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hR := hcont_R.continuousAt (x := 0) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hev : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ((aδ δ).eval 1 - (1 - α) * (aδ δ).eval 0) * ((ddδ δ).eval 1 - (1 - α) * (ddδ δ).eval 0) ≤
        ((bδ δ).eval 1 - (1 - α) * (bδ δ).eval 0) * ((cδ δ).eval 1 - (1 - α) * (cδ δ).eval 0) := by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      exact hpos_delta δ hδ
    exact le_of_tendsto_of_tendsto hL hR hev
  -- Match `aδ 0, bδ 0, cδ 0, ddδ 0` at `t = 1` and `t = 0` with `M 0 0, M 1 0, M 0 1, M 1 1`!
  have hwt_to_w (c : Counts n) (hcu : c u ≤ 1) (hcv : c v ≤ 1) :
      tensorCountLaw T' c * (1 - (1 - α) * (0 : ℝ) ^ (c r₀)) =
        tensorCountLaw T c * ∏ k : Fin n, w k (c k) := by
    rw [hT'_law c]
    by_cases hsupp : ∀ k, k ≠ u → k ≠ v → k ≠ r₀ → k ∉ S → c k = 0
    · have hwt1 : ∏ k : Fin n, wt k (c k) = 1 := by
        refine Finset.prod_eq_one fun k _ => ?_
        by_cases hku : k = u
        · subst hku; simp [wt, hcu]
        · by_cases hkv : k = v
          · subst hkv; simp [wt, hcv]
          · by_cases hkr : k = r₀
            · simp [wt, hkr, hru, hrv]
            · by_cases hkS : k ∈ S
              · simp [wt, hku, hkv, hkS]
              · simp [wt, hku, hkv, hkr, hkS, hsupp k hku hkv hkr hkS]
      have hw_val : ∏ k : Fin n, w k (c k) = if c r₀ = 0 then α else 1 := by
        rw [Finset.prod_eq_single r₀]
        · simp [w, hru, hrv]
        · intro k _ hkr
          by_cases hku : k = u
          · simp [w, hku]
          · by_cases hkv : k = v
            · simp [w, hkv]
            · by_cases hkS : k ∈ S
              · simp [w, hku, hkv, hkr, hkS]
              · simp [w, hku, hkv, hkr, hkS, hsupp k hku hkv hkr hkS]
        · intro h; exact absurd (Finset.mem_univ r₀) h
      rw [hwt1, mul_one, hw_val]
      by_cases hcr : c r₀ = 0
      · simp [hcr]
      · simp [hcr, zero_pow hcr]
    · push Not at hsupp
      obtain ⟨k₀, hku, hkv, hkr, hkS, hck0⟩ := hsupp
      have hwt0 : ∏ k : Fin n, wt k (c k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [wt, hku, hkv, hkr, hkS, hck0])
      have hw0 : ∏ k : Fin n, w k (c k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [w, hku, hkv, hkr, hkS, hck0])
      simp [hwt0, hw0]
  have hM00 : (aδ 0).eval 1 - (1 - α) * (aδ 0).eval 0 = M 0 0 := by
    simp only [aδ, basePoly, L_u, L_r, L_S, poly_eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_X, zero_mul, zero_add, add_zero, one_pow, mul_one, Finset.mul_sum,
      ← Finset.sum_sub_distrib, M]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hij : c u = 0 ∧ c v = 0
    · simp only [hij, add_zero, pow_zero, mul_one, and_self, ↓reduceIte]
      rw [← hwt_to_w c (by omega) (by omega)]; ring
    · have hpos_uv : c u + c v ≠ 0 := by omega
      simp [hij, zero_pow hpos_uv]
  have hM10 : (bδ 0).eval 1 - (1 - α) * (bδ 0).eval 0 = M 1 0 := by
    simp only [bδ, poly_eval_finset_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, M]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hcu1 : c u = 1
    · by_cases hcv0 : c v = 0
      · simp only [hcu1, hcv0, and_self, ↓reduceIte, basePoly, L_u, L_r, L_S, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
          Polynomial.eval_X, zero_mul, zero_add, add_zero, pow_zero, one_pow, mul_one]
        rw [← hwt_to_w c (by omega) (by omega)]; ring
      · simp only [hcu1, hcv0, and_false, ↓reduceIte, basePoly, L_u, L_r, L_S, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
          Polynomial.eval_X, zero_mul, zero_add, add_zero, zero_pow hcv0, mul_zero, sub_self]
    · simp [hcu1]
  have hM01 : (cδ 0).eval 1 - (1 - α) * (cδ 0).eval 0 = M 0 1 := by
    simp only [cδ, poly_eval_finset_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, M]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hcv1 : c v = 1
    · by_cases hcu0 : c u = 0
      · simp only [hcu0, hcv1, and_self, ↓reduceIte, basePoly, L_u, L_r, L_S, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
          Polynomial.eval_X, zero_mul, zero_add, add_zero, pow_zero, one_pow, mul_one]
        rw [← hwt_to_w c (by omega) (by omega)]; ring
      · simp only [hcu0, hcv1, false_and, ↓reduceIte, basePoly, L_u, L_r, L_S, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
          Polynomial.eval_X, zero_mul, zero_add, add_zero, zero_pow hcu0, mul_zero, sub_self]
    · simp [hcv1]
  have hM11 : (ddδ 0).eval 1 - (1 - α) * (ddδ 0).eval 0 = M 1 1 := by
    simp only [ddδ, poly_eval_finset_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, M]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hij : c u = 1 ∧ c v = 1
    · simp only [hij, and_self, ↓reduceIte, basePoly, L_r, L_S, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
        Polynomial.eval_X, zero_mul, zero_add, add_zero, one_pow, mul_one]
      rw [← hwt_to_w c (by omega) (by omega)]; ring
    · simp [hij]
  rw [hM00, hM10, hM01, hM11] at hlim
  exact hlim

/-- **MAIN COROLLARY — Non-Pólya–Schur Lower-Cutoff Pairwise Negative Correlation for ALL
Homogeneous Strongly Rayleigh Measures (Generalizing Goldman's Theorem 1 Beyond Determinantal)**:

For ANY homogeneous degree-`d` Strongly Rayleigh measure `μ` on `{0, 1}^N` (`IsHomogeneousSR d μ` —
NOT assumed determinantal! Includes symmetric exclusion processes, weighted `e_d`, products of
Lorentz cones, and non-representable half-plane-property matroids), ANY two distinct elements
`e, f : Fin N`, ANY conditioning subset `R : Finset (Fin N)` disjoint from `{e, f}`, ANY
background subset `S` disjoint from `{e, f} ∪ R` (typically `univ \ ({e, f} ∪ R)`), and ANY
`α ≤ 1` (in particular `α = 0`, which conditions a random `d`-subset `T ~ μ` on the
**non-Pólya–Schur event `|T ∩ R| ≥ 1`**):
1. `p₀₀ * p₁₁ ≤ p₁₀ * p₀₁` (`RR₂`), and
2. `p₁₁ * (p₀₀ + p₁₀ + p₀₁ + p₁₁) ≤ (p₁₀ + p₁₁) * (p₀₁ + p₁₁)`, i.e.,
   `ℙ(e ∈ T, f ∈ T | |T ∩ R| ≥ 1) ≤ ℙ(e ∈ T | |T ∩ R| ≥ 1) · ℙ(f ∈ T | |T ∩ R| ≥ 1)`! -/
theorem stronglyRayleigh_lower_cutoff_neg_corr {N d : ℕ}
    (μ : Finset (Fin N) → ℝ) (hSR : IsHomogeneousSR d μ)
    (e f : Fin N) (hef : e ≠ f)
    (R S : Finset (Fin N)) (heR : e ∉ R) (hfR : f ∉ R)
    (heS : e ∉ S) (hfS : f ∉ S) (hRS_disj : Disjoint R S)
    {α : ℝ} (hα : α ≤ 1) :
    let wS (T : Finset (Fin N)) : ℝ :=
      if T ⊆ {e, f} ∪ R ∪ S then (if Disjoint T R then α else 1) else 0
    let p00 := ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      if e ∉ T ∧ f ∉ T then μ T * wS T else 0
    let p10 := ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      if e ∈ T ∧ f ∉ T then μ T * wS T else 0
    let p01 := ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      if e ∉ T ∧ f ∈ T then μ T * wS T else 0
    let p11 := ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      if e ∈ T ∧ f ∈ T then μ T * wS T else 0
    p00 * p11 ≤ p10 * p01 ∧ p11 * (p00 + p10 + p01 + p11) ≤ (p10 + p11) * (p01 + p11) := by
  intro wS p00 p10 p01 p11
  -- Encode `μ` into a 4-block symmetric tensor `T_blk : SymTensor d 4` with blocks:
  -- `0 = {e}`, `1 = {f}`, `2 = R`, `3 = S` (and elements outside `{e, f} ∪ R ∪ S` dropped?
  -- Better: 5 blocks `0 = {e}`, `1 = {f}`, `2 = R`, `3 = S`, `4 = rest`, so `evalC T_blk z = d! * srPoly d μ (z ∘ blk)`!)
  let blk : Fin N → Fin 5 := fun i =>
    if i = e then 0 else if i = f then 1 else if i ∈ R then 2 else if i ∈ S then 3 else 4
  let T_blk : SymTensor d 5 := {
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
  -- Check `evalC T_blk z = (d! : ℂ) * srPoly d μ (fun i => z (blk i))`!
  have heval_blk (z : Fin 5 → ℂ) :
      evalC T_blk z = (Nat.factorial d : ℂ) * srPoly d μ (fun i => z (blk i)) := by
    unfold evalC T_blk srPoly
    simp only [Complex.ofReal_sum]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hT_card : T.card = d := (Finset.mem_powersetCard.mp hT).2
    rw [Finset.sum_comm]
    have hinner :
        (∑ σ : Fin d ↪ Fin N, ∑ a : Fin d → Fin 5,
          ((if Finset.univ.image σ = T ∧ (fun r => blk (σ r)) = a then μ T else 0 : ℝ) : ℂ) *
            ∏ r : Fin d, z (a r)) =
        ∑ σ : Fin d ↪ Fin N,
          if Finset.univ.image σ = T then (μ T : ℂ) * ∏ i ∈ T, z (blk i) else 0 := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_eq_single (fun r => blk (σ r))]
      · by_cases himg : Finset.univ.image σ = T
        · simp only [himg, and_self, ↓reduceIte]
          congr 1
          rw [← himg, Finset.prod_image (fun r₁ _ r₂ _ h => σ.injective h)]
        · simp [himg]
      · intro a _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hinner]
    rw [← Finset.sum_filter, Finset.sum_const, card_emb_image_eq_factorial hT_card, nsmul_eq_mul]
  have hT_blk_RS : RealStable T_blk := by
    intro z hz
    rw [heval_blk z]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
      (hSR.2 (fun i => z (blk i)) (fun i => hz (blk i)))
  have hT_blk_nn : ∀ a, 0 ≤ T_blk.coeff a := fun a => by
    dsimp only [T_blk]
    exact Finset.sum_nonneg fun T hT => Finset.sum_nonneg fun σ _ => by
      split_ifs; exact hSR.1 T hT; exact le_rfl
  -- Apply `stronglyRayleigh_tensor_lower_cutoff_rr2` to `T_blk` with `u = 0, v = 1, r₀ = 2, S = {3}`!
  have hrr2_blk := stronglyRayleigh_tensor_lower_cutoff_rr2 T_blk hT_blk_RS hT_blk_nn
    (0 : Fin 5) 1 2 (by decide) (by decide) (by decide) ({3} : Finset (Fin 5))
    (by decide) (by decide) (by decide) hα
  dsimp only at hrr2_blk
  -- Show each marginal `M_blk i j` equals `(d! : ℝ) * p_ij`!
  have hM_eq (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) :
      (∑ c ∈ validCounts d 5,
        if c 0 = i ∧ c 1 = j then tensorCountLaw T_blk c * ∏ k : Fin 5,
          (if k = 0 ∨ k = 1 then (1 : ℝ)
           else if k = 2 then (if c k = 0 then α else 1)
           else if k ∈ ({3} : Finset (Fin 5)) then 1
           else (if c k = 0 then 1 else 0)) else 0) =
      (Nat.factorial d : ℝ) * ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
        if (if e ∈ T then 1 else 0) = i ∧ (if f ∈ T then 1 else 0) = j then μ T * wS T else 0 := by
    -- Expand `tensorCountLaw T_blk c` via `occupancy` and swap sums to sum over `T` and `σ`!
    let w5 : Fin 5 → ℕ → ℝ := fun k m =>
      if k = 0 ∨ k = 1 then 1
      else if k = 2 then (if m = 0 then α else 1)
      else if k ∈ ({3} : Finset (Fin 5)) then 1
      else (if m = 0 then 1 else 0)
    have hstep1 :
        (∑ c ∈ validCounts d 5,
          if c 0 = i ∧ c 1 = j then tensorCountLaw T_blk c * ∏ k : Fin 5, w5 k (c k) else 0) =
        ∑ a : Fin d → Fin 5,
          if occupancy a 0 = i ∧ occupancy a 1 = j
          then T_blk.coeff a * ∏ k : Fin 5, w5 k (occupancy a k) else 0 := by
      unfold tensorCountLaw
      have hpush : ∀ c : Counts 5,
          (if c 0 = i ∧ c 1 = j then
            (∑ a : Fin d → Fin 5, if occupancy a = c then T_blk.coeff a else 0) * ∏ k : Fin 5, w5 k (c k)
          else 0) =
          ∑ a : Fin d → Fin 5,
            if occupancy a = c ∧ c 0 = i ∧ c 1 = j then T_blk.coeff a * ∏ k : Fin 5, w5 k (c k) else 0 := by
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
    rw [hstep1]
    simp only [T_blk]
    have hpush2 : ∀ a : Fin d → Fin 5,
        (if occupancy a 0 = i ∧ occupancy a 1 = j then
          (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
            ∑ σ : Fin d ↪ Fin N,
              if Finset.univ.image σ = T ∧ (fun r => blk (σ r)) = a then μ T else 0) *
            ∏ k : Fin 5, w5 k (occupancy a k)
        else 0) =
        ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
          ∑ σ : Fin d ↪ Fin N,
            if Finset.univ.image σ = T ∧ (fun r => blk (σ r)) = a ∧
               occupancy a 0 = i ∧ occupancy a 1 = j
            then μ T * ∏ k : Fin 5, w5 k (occupancy a k) else 0 := by
      intro a
      by_cases hij : occupancy a 0 = i ∧ occupancy a 1 = j
      · simp only [hij, and_true, ↓reduceIte, Finset.sum_mul]
        refine Finset.sum_congr rfl fun T _ => ?_
        refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp
      · simp [hij]
    simp_rw [hpush2]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hT_card : T.card = d := (Finset.mem_powersetCard.mp hT).2
    rw [Finset.sum_comm]
    -- Collapse the inner sum over `a` to `a = fun r => blk (σ r)`!
    have hinner :
        (∑ σ : Fin d ↪ Fin N, ∑ a : Fin d → Fin 5,
          if Finset.univ.image σ = T ∧ (fun r => blk (σ r)) = a ∧
             occupancy a 0 = i ∧ occupancy a 1 = j
          then μ T * ∏ k : Fin 5, w5 k (occupancy a k) else 0) =
        ∑ σ : Fin d ↪ Fin N,
          if Finset.univ.image σ = T ∧
             (if e ∈ T then 1 else 0) = i ∧ (if f ∈ T then 1 else 0) = j
          then μ T * wS T else 0 := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_eq_single (fun r => blk (σ r))]
      · by_cases himg : Finset.univ.image σ = T
        · -- Compute `occupancy (fun r => blk (σ r)) k` in terms of `T`!
          have hocc_k (k : Fin 5) :
              occupancy (fun r => blk (σ r)) k = (T.filter (fun x => blk x = k)).card := by
            unfold occupancy
            rw [← himg]
            refine Finset.card_bij (fun r _ => σ r)
              (fun r hr => Finset.mem_filter.mpr
                ⟨Finset.mem_image_of_mem _ (Finset.mem_univ r), (Finset.mem_filter.mp hr).2⟩)
              (fun r₁ _ r₂ _ h => σ.injective h)
              (fun x hx => by
                obtain ⟨hxm, hxk⟩ := Finset.mem_filter.mp hx
                obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hxm
                exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hxk⟩, rfl⟩)
          have hocc0 : occupancy (fun r => blk (σ r)) 0 = if e ∈ T then 1 else 0 := by
            rw [hocc_k 0]
            have hfilt : T.filter (fun x => blk x = 0) = if e ∈ T then {e} else ∅ := by
              split_ifs with heT <;> ext x
              · simp only [Finset.mem_filter, Finset.mem_singleton]
                exact ⟨fun ⟨_, h⟩ => by by_contra hne; simp [blk, hne] at h; split_ifs at h <;> simp at h,
                  fun h => ⟨h ▸ heT, by simp [blk, h]⟩⟩
              · simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                intro hxT h0
                have hxe : x = e := by by_contra hne; simp [blk, hne] at h0; split_ifs at h0 <;> simp at h0
                exact heT (hxe ▸ hxT)
            rw [hfilt]; split_ifs <;> simp
          have hocc1 : occupancy (fun r => blk (σ r)) 1 = if f ∈ T then 1 else 0 := by
            rw [hocc_k 1]
            have hfilt : T.filter (fun x => blk x = 1) = if f ∈ T then {f} else ∅ := by
              split_ifs with hfT <;> ext x
              · simp only [Finset.mem_filter, Finset.mem_singleton]
                exact ⟨fun ⟨_, h⟩ => by
                    by_contra hne; simp [blk, hne] at h
                    split_ifs at h with hxe <;> simp at h,
                  fun h => ⟨h ▸ hfT, by simp [blk, h, hef.symm]⟩⟩
              · simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                intro hxT h1
                have hxf : x = f := by
                  by_contra hne; simp [blk, hne] at h1
                  split_ifs at h1 with hxe <;> simp at h1
                exact hfT (hxf ▸ hxT)
            rw [hfilt]; split_ifs <;> simp
          have hocc2 : occupancy (fun r => blk (σ r)) 2 = 0 ↔ Disjoint T R := by
            rw [hocc_k 2, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.disjoint_left]
            constructor
            · intro h x hxT hxR
              have hne : x ≠ e := fun he => heR (he ▸ hxR)
              have hnf : x ≠ f := fun hf => hfR (hf ▸ hxR)
              exact h hxT (by simp [blk, hne, hnf, hxR])
            · intro h x hxT h2
              have hxR : x ∈ R := by
                by_contra hnR
                simp only [blk, hnR, ↓reduceIte] at h2
                split_ifs at h2 <;> simp at h2
              exact h hxT hxR
          have hocc4 : occupancy (fun r => blk (σ r)) 4 = 0 ↔ T ⊆ {e, f} ∪ R ∪ S := by
            rw [hocc_k 4, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            constructor
            · intro h x hxT
              by_contra hnot
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              exact h hxT (by simp [blk, hnot.1.1.1, hnot.1.1.2, hnot.1.2, hnot.2])
            · intro h x hxT h4
              have hmem := h hxT
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with ((rfl | rfl) | hxR) | hxS
              · simp [blk] at h4
              · simp [blk, hef.symm] at h4
              · have hne : x ≠ e := fun he => heR (he ▸ hxR)
                have hnf : x ≠ f := fun hf => hfR (hf ▸ hxR)
                simp [blk, hne, hnf, hxR] at h4
              · have hne : x ≠ e := fun he => heS (he ▸ hxS)
                have hnf : x ≠ f := fun hf => hfS (hf ▸ hxS)
                have hnR : x ∉ R := fun hR => Finset.disjoint_left.mp hRS_disj hR hxS
                simp [blk, hne, hnf, hnR, hxS] at h4
          have hw_eq : ∏ k : Fin 5, w5 k (occupancy (fun r => blk (σ r)) k) = wS T := by
            rw [Fin.prod_univ_five]
            simp only [w5, wS, Finset.mem_singleton]
            simp only [Fin.isValue, Fin.reduceEq, true_or, false_or, or_self, ↓reduceIte, mul_one, one_mul]
            by_cases hsub : T ⊆ {e, f} ∪ R ∪ S
            · have h40 : occupancy (fun r => blk (σ r)) 4 = 0 := hocc4.mpr hsub
              simp only [hsub, h40, ↓reduceIte, mul_one]
              by_cases hdisj : Disjoint T R
              · simp [hdisj, hocc2.mpr hdisj]
              · have h2ne : occupancy (fun r => blk (σ r)) 2 ≠ 0 := fun h => hdisj (hocc2.mp h)
                simp [hdisj, h2ne]
            · have h4ne : occupancy (fun r => blk (σ r)) 4 ≠ 0 := fun h => hsub (hocc4.mp h)
              simp only [hsub, h4ne, ↓reduceIte, mul_zero]
          simp only [himg, true_and, hocc0, hocc1, hw_eq]
        · simp [himg]
      · intro a _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hinner]
    by_cases hijT : (if e ∈ T then 1 else 0) = i ∧ (if f ∈ T then 1 else 0) = j
    · simp only [hijT, and_true, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, card_emb_image_eq_factorial hT_card, nsmul_eq_mul]
    · simp [hijT]
  rw [hM_eq 0 0 (by omega) (by omega), hM_eq 1 1 le_rfl le_rfl,
      hM_eq 1 0 le_rfl (by omega), hM_eq 0 1 (by omega) le_rfl] at hrr2_blk
  have hp00_eq : (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      if (if e ∈ T then 1 else 0) = 0 ∧ (if f ∈ T then 1 else 0) = 0 then μ T * wS T else 0) = p00 :=
    Finset.sum_congr rfl fun T _ => by by_cases heT : e ∈ T <;> by_cases hfT : f ∈ T <;> simp [heT, hfT]
  have hp10_eq : (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      if (if e ∈ T then 1 else 0) = 1 ∧ (if f ∈ T then 1 else 0) = 0 then μ T * wS T else 0) = p10 :=
    Finset.sum_congr rfl fun T _ => by by_cases heT : e ∈ T <;> by_cases hfT : f ∈ T <;> simp [heT, hfT]
  have hp01_eq : (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      if (if e ∈ T then 1 else 0) = 0 ∧ (if f ∈ T then 1 else 0) = 1 then μ T * wS T else 0) = p01 :=
    Finset.sum_congr rfl fun T _ => by by_cases heT : e ∈ T <;> by_cases hfT : f ∈ T <;> simp [heT, hfT]
  have hp11_eq : (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      if (if e ∈ T then 1 else 0) = 1 ∧ (if f ∈ T then 1 else 0) = 1 then μ T * wS T else 0) = p11 :=
    Finset.sum_congr rfl fun T _ => by by_cases heT : e ∈ T <;> by_cases hfT : f ∈ T <;> simp [heT, hfT]
  rw [hp00_eq, hp10_eq, hp01_eq, hp11_eq] at hrr2_blk
  have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) ^ 2 := by positivity
  have hrr2 : p00 * p11 ≤ p10 * p01 := by nlinarith
  exact ⟨hrr2, by linarith⟩

end IntervalUrns.StronglyRayleighLowerCutoff
