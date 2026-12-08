import research.IntervalUrns.DetDeg3IntervalCNA
import research.IntervalUrns.RealStableMultiBlock
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

noncomputable section

namespace IntervalUrns.DetAllDegLowerCutoff

open IntervalUrns IntervalUrns.Conjectures IntervalUrns.CoupConjectures
open IntervalUrns.BoldAdvances IntervalUrns.RealStableMultiBlock
open IntervalUrns.DetDeg3IntervalCNA

/-!
# All-Degree ($d \ge 2$), All-Block ($n \ge 3$) Non-Pólya–Schur Lower-Cutoff $\mathrm{RR}_2$ for PSD Determinantal Polynomials

This module lifts the degree-3 determinantal lower-cutoff theorem of `DetDeg3IntervalCNA.lean`
to **arbitrary degree `d ≥ 2`** and **arbitrary block count `n ≥ 3`**:

1. **Part 1 (`detTensor`, `detTensor_coeff_nonneg`, `evalC_detTensor`, `realStable_detTensor`)**:
   Defines the general-degree `d × d` PSD determinantal symmetric tensor
   `detTensor d X : SymTensor d n` via general-`d` Cauchy–Binet, proves
   `evalC (detTensor d X) z = (∑ j, z j • ((X j)ᵀ * X j).map Complex.ofReal).det`,
   and proves `RealStable (detTensor d X)` whenever at least one `X j₀` is nonsingular.

2. **Part 2 (`detTensor_mul_right`, `det_diag_coeffs_00_10_01_11`)**:
   Proves right-congruence scaling `(detTensor d (fun j => X j * Q)).coeff a = Q.det^2 * (detTensor d X).coeff a`
   and extracts the exact `(0,0), (1,0), (0,1), (1,1)` bivariate coefficients of
   `det(x • A + y • B + diagonal g)` for arbitrary `d`.

3. **Part 3 (`det_all_deg_lower_cutoff_rr2`)**:
   Uses Mathlib's real Spectral Theorem (`Matrix.IsHermitian.conjStarAlgAut_star_eigenvectorUnitary`)
   to simultaneously congruence-diagonalize `X r₀ᵀ * X r₀ ↦ I_d` and `∑_{k ∈ S} X kᵀ * X k ↦ diag(dvec)`
   with `dvec k ≥ 0`, connects the marginals to `det_all_deg_lower_cutoff_sos`, and handles singular
   `X r₀` by perturbation `X r₀ + ε • 1` as `ε → 0⁺`.

   **Main Theorem (`det_all_deg_lower_cutoff_rr2`)**: For **every** degree `d ≥ 2`, **every** `n ≥ 3`,
   **every** `X : Fin n → Matrix (Fin d) (Fin d) ℝ`, **every** distinct `u, v, r₀ : Fin n`,
   **every** background subset `S ⊆ Finset.univ` disjoint from `{u, v, r₀}`, and **every**
   lower-cutoff weight `α ∈ [0, 1]` on `B_{r₀} = 0` (in particular, the non-Pólya–Schur length-`d`
   interval `B_{r₀} ≥ 1` at `α = 0`),
   `M_α(0, 0) * M_α(1, 1) ≤ M_α(1, 0) * M_α(0, 1)`.
-/

/-! ## Part 1: General-Degree `d × d` Determinantal Symmetric Tensor and Real Stability -/

/-- The symmetric `d`-tensor of the `d × d` PSD determinantal polynomial
    `det(∑ j, z_j • (X j)ᵀ * (X j))`, defined via general-`d` Cauchy–Binet. -/
def detTensor (d : ℕ) {n : ℕ} (X : Fin n → Matrix (Fin d) (Fin d) ℝ) : SymTensor d n where
  coeff a := (1 / (Nat.factorial d : ℝ)) *
    ∑ p : Fin d → Fin d, (Matrix.of fun i j => X (a i) (p i) j).det ^ 2
  symm a σ := by
    congr 1
    let e : (Fin d → Fin d) ≃ (Fin d → Fin d) :=
      { toFun := fun p => p ∘ σ.symm
        invFun := fun p => p ∘ σ
        left_inv := fun p => by funext i; simp
        right_inv := fun p => by funext i; simp }
    refine Fintype.sum_equiv e _ _ fun p => ?_
    have hmat : (Matrix.of fun i j => X ((a ∘ σ) i) (p i) j) =
        (Matrix.of fun i j => X (a i) (e p i) j).submatrix σ id := by
      ext i j; simp [e]
    rw [hmat, Matrix.det_permute, mul_pow]
    have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ) ^ 2 = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul]

lemma detTensor_coeff_nonneg (d : ℕ) {n : ℕ} (X : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (a : Fin d → Fin n) : 0 ≤ (detTensor d X).coeff a := by
  unfold detTensor; dsimp only
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Exact complex determinant evaluation for arbitrary degree `d`:
    `evalC (detTensor d X) z = (∑ j, z j • ((X j)ᵀ * X j).map Complex.ofReal).det`. -/
lemma evalC_detTensor (d : ℕ) {n : ℕ} (X : Fin n → Matrix (Fin d) (Fin d) ℝ) (z : Fin n → ℂ) :
    evalC (detTensor d X) z =
      (∑ j : Fin n, z j • (((X j).transpose * X j).map (Complex.ofReal : ℝ → ℂ))).det := by
  let M : Matrix (Fin d) (Fin d) ℂ :=
    ∑ j : Fin n, z j • (((X j).transpose * X j).map (Complex.ofReal : ℝ → ℂ))
  have hM (i k : Fin d) : M i k = ∑ j : Fin n, ∑ p : Fin d, z j * (X j p i : ℂ) * (X j p k : ℂ) := by
    simp only [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => by ring
  -- Expand M.det via Leibniz formula and Fintype.prod_sum over (a : Fin d → Fin n, p : Fin d → Fin d)!
  have hMdet : M.det = ∑ a : Fin d → Fin n, (∏ i : Fin d, z (a i)) *
      ∑ p : Fin d → Fin d, (∏ i : Fin d, (X (a i) (p i) i : ℂ)) *
        ((Matrix.of fun i j => X (a i) (p i) j).det : ℂ) := by
    rw [Matrix.det_apply]
    have hprod_expand (τ : Equiv.Perm (Fin d)) :
        (∏ i : Fin d, M (τ i) i) =
        ∑ a : Fin d → Fin n, ∑ p : Fin d → Fin d,
          (∏ i : Fin d, z (a i)) * (∏ i : Fin d, (X (a i) (p i) i : ℂ)) *
            (∏ i : Fin d, (X (a i) (p i) (τ i) : ℂ)) := by
      have hpair : ∀ i : Fin d, M (τ i) i =
          ∑ ap : Fin n × Fin d, z ap.1 * (X ap.1 ap.2 (τ i) : ℂ) * (X ap.1 ap.2 i : ℂ) := by
        intro i; rw [hM, Fintype.sum_prod_type]
      simp_rw [hpair]
      rw [Fintype.prod_sum]
      let eProd : ((Fin d → Fin n) × (Fin d → Fin d)) ≃ (Fin d → Fin n × Fin d) :=
        { toFun := fun q i => (q.1 i, q.2 i)
          invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.sum_equiv eProd _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => ?_
      simp only [eProd, Equiv.coe_fn_mk, Finset.prod_mul_distrib]
      ring
    simp_rw [hprod_expand, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Matrix.det_transpose, Matrix.det_apply, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.ofReal_prod, Matrix.transpose_apply, Matrix.of_apply]
    ring
  -- Average M.det over all σ : Equiv.Perm (Fin d)!
  have hfac_ne : ((Nat.factorial d : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero d
  have havg : ((Nat.factorial d : ℕ) : ℂ) * M.det =
      ∑ a : Fin d → Fin n, (∏ i : Fin d, z (a i)) *
        ∑ p : Fin d → Fin d, ((Matrix.of fun i j => X (a i) (p i) j).det : ℂ) ^ 2 := by
    have hcard : ((Nat.factorial d : ℕ) : ℂ) = (Fintype.card (Equiv.Perm (Fin d)) : ℂ) := by
      rw [Fintype.card_perm, Fintype.card_fin]
    rw [hcard, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    have hperm_step (σ : Equiv.Perm (Fin d)) :
        M.det = ∑ a : Fin d → Fin n, (∏ i : Fin d, z (a i)) *
          ∑ p : Fin d → Fin d,
            (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin d, (X (a i) (p i) (σ i) : ℂ))) *
              ((Matrix.of fun i j => X (a i) (p i) j).det : ℂ) := by
      rw [hMdet]
      refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin n))) _ _ fun a => ?_
      have hprod_z : (∏ i : Fin d, z (a (σ i))) = ∏ i : Fin d, z (a i) :=
        Fintype.prod_equiv σ _ _ (fun _ => rfl)
      simp only [Equiv.arrowCongr, Equiv.coe_fn_mk, Equiv.refl_apply, Function.comp_apply, Equiv.symm_symm]
      rw [hprod_z]; congr 1
      refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin d))) _ _ fun p => ?_
      simp only [Equiv.arrowCongr, Equiv.coe_fn_mk, Equiv.refl_apply, Function.comp_apply, Equiv.symm_symm]
      have hprod_x : (∏ i : Fin d, (X (a (σ i)) (p (σ i)) (σ i) : ℂ)) =
          ∏ i : Fin d, (X (a i) (p i) i : ℂ) :=
        Fintype.prod_equiv σ _ _ (fun _ => rfl)
      have hmat : (Matrix.of fun i j => X (a (σ i)) (p (σ i)) j) =
          (Matrix.of fun i j => X (a i) (p i) j).submatrix σ id := by
        ext i j; rfl
      rw [hprod_x, hmat, Matrix.det_permute, Complex.ofReal_mul, Complex.ofReal_intCast]
      have hsign2 : (((Equiv.Perm.sign σ : ℤ) : ℂ)) ^ 2 = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      linear_combination (∏ i : Fin d, (X (a i) (p i) i : ℂ)) * ((Matrix.of fun i j => X (a i) (p i) j).det : ℂ) * (-hsign2)
    calc ∑ σ : Equiv.Perm (Fin d), M.det
        = ∑ σ : Equiv.Perm (Fin d), ∑ a : Fin d → Fin n, (∏ i : Fin d, z (a i)) *
            ∑ p : Fin d → Fin d,
              (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin d, (X (a i) (p i) (σ i) : ℂ))) *
                ((Matrix.of fun i j => X (a i) (p i) j).det : ℂ) :=
          Finset.sum_congr rfl fun σ _ => hperm_step σ
      _ = ∑ a : Fin d → Fin n, (∏ i : Fin d, z (a i)) *
            ∑ p : Fin d → Fin d,
              (∑ σ : Equiv.Perm (Fin d),
                ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin d, (X (a i) (p i) (σ i) : ℂ))) *
                ((Matrix.of fun i j => X (a i) (p i) j).det : ℂ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ a : Fin d → Fin n, (∏ i : Fin d, z (a i)) *
            ∑ p : Fin d → Fin d, ((Matrix.of fun i j => X (a i) (p i) j).det : ℂ) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 1; refine Finset.sum_congr rfl fun p _ => ?_
          have hdet_eq : (∑ σ : Equiv.Perm (Fin d),
              ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin d, (X (a i) (p i) (σ i) : ℂ))) =
              ((Matrix.of fun i j => X (a i) (p i) j).det : ℂ) := by
            rw [← Matrix.det_transpose, Matrix.det_apply, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            simp only [Units.smul_def, zsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_intCast,
              Complex.ofReal_prod, Matrix.transpose_apply, Matrix.of_apply]
          rw [hdet_eq, sq]
  -- Divide by d!
  apply mul_left_cancel₀ hfac_ne
  rw [havg]
  unfold evalC detTensor; dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
    Complex.ofReal_sum, Complex.ofReal_pow]
  field_simp [hfac_ne]

/-- Every `d × d` PSD determinantal tensor with at least one nonsingular `X j₀` is `RealStable`. -/
theorem realStable_detTensor (d : ℕ) {n : ℕ} (X : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (j₀ : Fin n) (hdet : (X j₀).det ≠ 0) : RealStable (detTensor d X) := by
  intro z hz heval
  rw [evalC_detTensor] at heval
  let M : Matrix (Fin d) (Fin d) ℂ :=
    ∑ j : Fin n, z j • (((X j).transpose * X j).map (Complex.ofReal : ℝ → ℂ))
  obtain ⟨v, hv_ne, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr heval
  -- Compute Im(∑ i, conj(v i) * (M *ᵥ v) i) = ∑ j, (z j).im * ∑ p, ‖(X j *ᵥ v) p‖² = 0!
  have hquad0 : (∑ i : Fin d, star (v i) * (M.mulVec v) i) = 0 := by
    simp [M, hMv]
  have hquad_eq : (∑ i : Fin d, star (v i) * (M.mulVec v) i) =
      ∑ j : Fin n, z j * ∑ p : Fin d,
        Complex.normSq (∑ k : Fin d, (X j p k : ℂ) * v k) := by
    have hM_mul : ∀ i : Fin d, (M.mulVec v) i =
        ∑ j : Fin n, z j * ∑ p : Fin d, (X j p i : ℂ) * (∑ k : Fin d, (X j p k : ℂ) * v k) := by
      intro i
      simp only [M, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum,
        Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hM_mul]
    have hpush_i : ∀ i : Fin d, star (v i) * (∑ j : Fin n, z j * ∑ p : Fin d, (X j p i : ℂ) * ∑ k : Fin d, (X j p k : ℂ) * v k) =
        ∑ j : Fin n, ∑ p : Fin d, z j * (star (v i) * (X j p i : ℂ) * ∑ k : Fin d, (X j p k : ℂ) * v k) := by
      intro i; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    simp_rw [hpush_i]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    congr 1
    have hns : (Complex.normSq (∑ k : Fin d, (X j p k : ℂ) * v k) : ℂ) =
        star (∑ k : Fin d, (X j p k : ℂ) * v k) * (∑ k : Fin d, (X j p k : ℂ) * v k) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rw [hns, star_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  rw [hquad_eq] at hquad0
  have him0 : (∑ j : Fin n, (z j).im * ∑ p : Fin d, Complex.normSq (∑ k : Fin d, (X j p k : ℂ) * v k)) = 0 := by
    have h := congrArg Complex.im hquad0
    have hsum_im : (∑ j : Fin n, z j * ((∑ p : Fin d, Complex.normSq (∑ k : Fin d, (X j p k : ℂ) * v k) : ℝ) : ℂ)).im =
        ∑ j : Fin n, (z j * ((∑ p : Fin d, Complex.normSq (∑ k : Fin d, (X j p k : ℂ) * v k) : ℝ) : ℂ)).im :=
      map_sum Complex.imAddGroupHom _ _
    rw [hsum_im, Complex.zero_im] at h
    convert h using 2 with j _
    rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
  have hterm_nn : ∀ j : Fin n, 0 ≤ (z j).im * ∑ p : Fin d, Complex.normSq (∑ k : Fin d, (X j p k : ℂ) * v k) :=
    fun j => mul_nonneg (le_of_lt (hz j)) (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  have hj₀_zero : (z j₀).im * ∑ p : Fin d, Complex.normSq (∑ k : Fin d, (X j₀ p k : ℂ) * v k) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm_nn j).mp him0 j₀ (Finset.mem_univ j₀)
  have hsum_zero : (∑ p : Fin d, Complex.normSq (∑ k : Fin d, (X j₀ p k : ℂ) * v k)) = 0 :=
    (mul_eq_zero.mp hj₀_zero).resolve_left (ne_of_gt (hz j₀))
  have hXv0 : ((X j₀).map (Complex.ofReal : ℝ → ℂ)).mulVec v = 0 := by
    funext p
    have hp0 : Complex.normSq (∑ k : Fin d, (X j₀ p k : ℂ) * v k) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp hsum_zero p (Finset.mem_univ p)
    exact Complex.normSq_eq_zero.mp hp0
  have hdetC : ((X j₀).map (Complex.ofReal : ℝ → ℂ)).det ≠ 0 := by
    have hmap : ((X j₀).map (Complex.ofReal : ℝ → ℂ)).det = ((X j₀).det : ℂ) :=
      (RingHom.map_det Complex.ofRealHom (X j₀)).symm
    rw [hmap]
    exact Complex.ofReal_ne_zero.mpr hdet
  exact hdetC (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hXv0⟩)

/-! ## Part 2: Right Congruence and Exact `(0,0), (1,0), (0,1), (1,1)` Coefficients of `det(x A + y B + diag g)` -/

/-- Right multiplication by `Q` scales every coefficient of `detTensor d X` by `Q.det ^ 2`. -/
lemma detTensor_mul_right (d : ℕ) {n : ℕ} (X : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (a : Fin d → Fin n) :
    (detTensor d (fun j => X j * Q)).coeff a = Q.det ^ 2 * (detTensor d X).coeff a := by
  unfold detTensor; dsimp only
  rw [mul_left_comm]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hmat : (Matrix.of fun i j => (X (a i) * Q) (p i) j) =
      (Matrix.of fun i j => X (a i) (p i) j) * Q := by
    ext i j; simp [Matrix.mul_apply]
  rw [hmat, Matrix.det_mul, mul_pow, mul_comm]

/-- Bivariate polynomial uniqueness on `ℝ²`: if `∑_{i ≤ d} ∑_{j ≤ d} c i j * x^i * y^j = ∑_{i ≤ d} ∑_{j ≤ d} c' i j * x^i * y^j`
    for all `x, y : ℝ`, then `c i j = c' i j` for all `i ≤ d, j ≤ d`. -/
private lemma bivar_coeff_eq {d : ℕ} (c c' : ℕ → ℕ → ℝ)
    (heq : ∀ x y : ℝ,
      (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), c i j * x ^ i * y ^ j) =
      (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), c' i j * x ^ i * y ^ j)) :
    ∀ i ∈ Finset.range (d + 1), ∀ j ∈ Finset.range (d + 1), c i j = c' i j := by
  -- For each fixed y, compare polynomials in x; then for each fixed i, compare polynomials in y!
  have hfixed_y : ∀ y : ℝ, ∀ i ∈ Finset.range (d + 1),
      (∑ j ∈ Finset.range (d + 1), c i j * y ^ j) = ∑ j ∈ Finset.range (d + 1), c' i j * y ^ j := by
    intro y
    let P : Polynomial ℝ := ∑ i ∈ Finset.range (d + 1),
      Polynomial.C (∑ j ∈ Finset.range (d + 1), c i j * y ^ j) * Polynomial.X ^ i
    let Q : Polynomial ℝ := ∑ i ∈ Finset.range (d + 1),
      Polynomial.C (∑ j ∈ Finset.range (d + 1), c' i j * y ^ j) * Polynomial.X ^ i
    have hPQ : P = Q := Polynomial.funext fun x => by
      have hP : P.eval x = ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), c i j * x ^ i * y ^ j := by
        have hs : P.eval x = ∑ i ∈ Finset.range (d + 1),
            (Polynomial.C (∑ j ∈ Finset.range (d + 1), c i j * y ^ j) * Polynomial.X ^ i).eval x :=
          map_sum (Polynomial.evalRingHom x) _ _
        rw [hs]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hQ : Q.eval x = ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), c' i j * x ^ i * y ^ j := by
        have hs : Q.eval x = ∑ i ∈ Finset.range (d + 1),
            (Polynomial.C (∑ j ∈ Finset.range (d + 1), c' i j * y ^ j) * Polynomial.X ^ i).eval x :=
          map_sum (Polynomial.evalRingHom x) _ _
        rw [hs]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hP, hQ, heq x y]
    intro i hi
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff i) hPQ
    have hcoeff (f : ℕ → ℝ) :
        (∑ k ∈ Finset.range (d + 1), Polynomial.C (f k) * Polynomial.X ^ k).coeff i = f i := by
      have hsum : (∑ k ∈ Finset.range (d + 1), Polynomial.C (f k) * Polynomial.X ^ k).coeff i =
          ∑ k ∈ Finset.range (d + 1), (Polynomial.C (f k) * Polynomial.X ^ k).coeff i :=
        map_sum (Polynomial.lcoeff ℝ i) _ _
      rw [hsum, Finset.sum_eq_single i]
      · simp
      · intro k _ hne; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hne]
      · intro h; exact absurd hi h
    simpa only [P, Q, hcoeff] using hc
  intro i hi j hj
  let P : Polynomial ℝ := ∑ k ∈ Finset.range (d + 1), Polynomial.C (c i k) * Polynomial.X ^ k
  let Q : Polynomial ℝ := ∑ k ∈ Finset.range (d + 1), Polynomial.C (c' i k) * Polynomial.X ^ k
  have hPQ : P = Q := Polynomial.funext fun y => by
    have hP : P.eval y = ∑ k ∈ Finset.range (d + 1), c i k * y ^ k := by
      have hs : P.eval y = ∑ k ∈ Finset.range (d + 1), (Polynomial.C (c i k) * Polynomial.X ^ k).eval y :=
        map_sum (Polynomial.evalRingHom y) _ _
      rw [hs]; simp
    have hQ : Q.eval y = ∑ k ∈ Finset.range (d + 1), c' i k * y ^ k := by
      have hs : Q.eval y = ∑ k ∈ Finset.range (d + 1), (Polynomial.C (c' i k) * Polynomial.X ^ k).eval y :=
        map_sum (Polynomial.evalRingHom y) _ _
      rw [hs]; simp
    rw [hP, hQ]; exact hfixed_y y i hi
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff j) hPQ
  have hcoeff (f : ℕ → ℝ) :
      (∑ k ∈ Finset.range (d + 1), Polynomial.C (f k) * Polynomial.X ^ k).coeff j = f j := by
    have hsum : (∑ k ∈ Finset.range (d + 1), Polynomial.C (f k) * Polynomial.X ^ k).coeff j =
        ∑ k ∈ Finset.range (d + 1), (Polynomial.C (f k) * Polynomial.X ^ k).coeff j :=
      map_sum (Polynomial.lcoeff ℝ j) _ _
    rw [hsum, Finset.sum_eq_single j]
    · simp
    · intro k _ hne; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hne]
    · intro h; exact absurd hj h
  simpa only [P, Q, hcoeff] using hc

/-- Exact `(0,0), (1,0), (0,1), (1,1)` expansion of `det(x • A + y • B + diagonal g)` for arbitrary `d`. -/
lemma det_diag_bivar_expansion {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ) :
    ∃ C : ℕ → ℕ → ℝ,
      (∀ x y : ℝ, (x • A + y • B + Matrix.diagonal g).det =
        ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), C i j * x ^ i * y ^ j) ∧
      C 0 0 = ∏ k : Fin d, g k ∧
      C 1 0 = ∑ i : Fin d, A i i * ∏ k ∈ Finset.univ.erase i, g k ∧
      C 0 1 = ∑ j : Fin d, B j j * ∏ k ∈ Finset.univ.erase j, g k ∧
      C 1 1 = ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then (A i i * B j j - A j i * B i j) * ∏ k ∈ (Finset.univ.erase i).erase j, g k else 0 := by
  -- Define C i j directly from the Leibniz expansion grouped by (f : Fin d → Fin 3)!
  let entry (σ : Equiv.Perm (Fin d)) (i : Fin d) (c : Fin 3) : ℝ :=
    if c = 0 then A (σ i) i
    else if c = 1 then B (σ i) i
    else if σ i = i then g i else 0
  let C (i j : ℕ) : ℝ :=
    ∑ f : Fin d → Fin 3,
      if (Finset.univ.filter fun k => f k = 0).card = i ∧
         (Finset.univ.filter fun k => f k = 1).card = j then
        ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin d, entry σ k (f k)
      else 0
  refine ⟨C, ?_, ?_, ?_, ?_, ?_⟩
  · -- Bivariate identity for all x, y
    intro x y
    rw [Matrix.det_apply]
    have hmat_entry (σ : Equiv.Perm (Fin d)) (k : Fin d) :
        (x • A + y • B + Matrix.diagonal g) (σ k) k =
        ∑ c : Fin 3, entry σ k c * (if c = 0 then x else if c = 1 then y else 1) := by
      rw [Fin.sum_univ_three]
      simp [entry, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply]
      split_ifs with h
      · rw [h]; ring
      · ring
    simp_rw [hmat_entry, Fintype.prod_sum, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    -- Group each f : Fin d → Fin 3 by its (card0, card1) pair!
    have hprod_xy (σ : Equiv.Perm (Fin d)) (f : Fin d → Fin 3) :
        (∏ k : Fin d, entry σ k (f k) * (if f k = 0 then x else if f k = 1 then y else 1)) =
        (∏ k : Fin d, entry σ k (f k)) *
          x ^ (Finset.univ.filter fun k => f k = 0).card *
          y ^ (Finset.univ.filter fun k => f k = 1).card := by
      rw [Finset.prod_mul_distrib, mul_assoc]; congr 1
      have hpart : (Finset.univ : Finset (Fin d)) =
          (Finset.univ.filter fun k => f k = 0) ∪
          ((Finset.univ.filter fun k => f k = 1) ∪ (Finset.univ.filter fun k => f k = 2)) := by
        ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        generalize f k = c; fin_cases c <;> simp
      have hd1 : Disjoint (Finset.univ.filter fun k => f k = 0)
          ((Finset.univ.filter fun k => f k = 1) ∪ (Finset.univ.filter fun k => f k = 2)) := by
        rw [Finset.disjoint_left]; intro k h0 h12
        simp only [Finset.mem_filter, Finset.mem_union] at h0 h12
        rcases h12 with h1 | h2
        · exact absurd (h0.2.symm.trans h1.2) (by decide)
        · exact absurd (h0.2.symm.trans h2.2) (by decide)
      have hd2 : Disjoint (Finset.univ.filter fun k => f k = 1)
          (Finset.univ.filter fun k => f k = 2) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact absurd (h1.2.symm.trans h2.2) (by decide)
      conv_lhs => rw [hpart]
      rw [Finset.prod_union hd1, Finset.prod_union hd2]
      have hp0 : (∏ k ∈ Finset.univ.filter (fun k => f k = 0),
          if f k = 0 then x else if f k = 1 then y else 1) = x ^ (Finset.univ.filter fun k => f k = 0).card := by
        rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun k hk => by
          simp only [Finset.mem_filter] at hk; rw [hk.2]; simp
      have hp1 : (∏ k ∈ Finset.univ.filter (fun k => f k = 1),
          if f k = 0 then x else if f k = 1 then y else 1) = y ^ (Finset.univ.filter fun k => f k = 1).card := by
        rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun k hk => by
          simp only [Finset.mem_filter] at hk; rw [hk.2]; simp
      have hp2 : (∏ k ∈ Finset.univ.filter (fun k => f k = 2),
          if f k = 0 then x else if f k = 1 then y else 1) = 1 := by
        refine Finset.prod_eq_one fun k hk => by
          simp only [Finset.mem_filter] at hk; rw [hk.2]; simp
      rw [hp0, hp1, hp2, mul_one]
    have hfactor : ∀ f : Fin d → Fin 3,
        (∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ k : Fin d, entry σ k (f k) * (if f k = 0 then x else if f k = 1 then y else 1)) =
        (∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin d, entry σ k (f k)) *
          x ^ (Finset.univ.filter fun k => f k = 0).card *
          y ^ (Finset.univ.filter fun k => f k = 1).card := by
      intro f
      simp_rw [hprod_xy, ← mul_assoc, ← Finset.sum_mul]
    simp_rw [hfactor]
    -- Now partition ∑ f by (card0, card1) ∈ range (d + 1) × range (d + 1)
    symm
    have hrhs_push : (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), C i j * x ^ i * y ^ j) =
        ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), ∑ f : Fin d → Fin 3,
          if (Finset.univ.filter fun k => f k = 0).card = i ∧ (Finset.univ.filter fun k => f k = 1).card = j then
            (∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin d, entry σ k (f k)) * x ^ i * y ^ j
          else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [C]; rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
    rw [hrhs_push]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hc0 : (Finset.univ.filter fun k => f k = 0).card ∈ Finset.range (d + 1) := by
      rw [Finset.mem_range]
      calc (Finset.univ.filter fun k => f k = 0).card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
        _ = d := Fintype.card_fin d
        _ < d + 1 := Nat.lt_succ_self d
    have hc1 : (Finset.univ.filter fun k => f k = 1).card ∈ Finset.range (d + 1) := by
      rw [Finset.mem_range]
      calc (Finset.univ.filter fun k => f k = 1).card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
        _ = d := Fintype.card_fin d
        _ < d + 1 := Nat.lt_succ_self d
    rw [Finset.sum_eq_single (Finset.univ.filter fun k => f k = 0).card]
    · rw [Finset.sum_eq_single (Finset.univ.filter fun k => f k = 1).card]
      · simp
      · intro j _ hne; simp [Ne.symm hne]
      · intro h; exact absurd hc1 h
    · intro i _ hne
      exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hne]
    · intro h; exact absurd hc0 h
  · -- C 0 0 = ∏ k, g k
    dsimp only [C]
    rw [Finset.sum_eq_single (fun _ : Fin d => (2 : Fin 3))]
    · simp only [Finset.filter_eq_empty_iff.mpr (fun _ _ => by decide : ∀ k ∈ Finset.univ, (2 : Fin 3) ≠ 0),
        Finset.filter_eq_empty_iff.mpr (fun _ _ => by decide : ∀ k ∈ Finset.univ, (2 : Fin 3) ≠ 1),
        Finset.card_empty, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single 1]
      · simp [entry]
      · intro σ _ hne
        have hex : ∃ k : Fin d, σ k ≠ k := by
          by_contra hall; push Not at hall
          exact hne (Equiv.ext hall)
        obtain ⟨k₀, hk₀⟩ := hex
        have h0 : ∏ k : Fin d, entry σ k 2 = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [entry, hk₀])
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ 1) h
    · intro f _ hne
      rw [if_neg]; rintro ⟨h0, h1⟩
      apply hne; funext k
      have hk0 : f k ≠ 0 := Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp h0) (Finset.mem_univ k)
      have hk1 : f k ≠ 1 := Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp h1) (Finset.mem_univ k)
      generalize f k = c at hk0 hk1 ⊢; fin_cases c <;> simp_all
    · intro h; exact absurd (Finset.mem_univ _) h
  · -- C 1 0 = ∑ i, A i i * ∏ k ∈ erase i, g k
    dsimp only [C]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun i _ => fun k : Fin d => if k = i then (0 : Fin 3) else 2) ?_ ?_ ?_ ?_
    · intro i _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rw [Finset.card_eq_one]; exact ⟨i, by ext k; simp⟩
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro k _; split_ifs <;> decide
    · intro i₁ _ i₂ _ h
      have h1 := congrFun h i₁; simp at h1; exact h1
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hf.1
      have h1 := Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hf.2)
      refine ⟨i, Finset.mem_univ i, ?_⟩
      funext k
      by_cases hki : k = i
      · subst hki
        have : k ∈ Finset.univ.filter (fun m => f m = 0) := by rw [hi]; simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        simp [this]
      · have hk0 : f k ≠ 0 := by
          intro h0
          have : k ∈ Finset.univ.filter (fun m => f m = 0) := by simp [h0]
          rw [hi, Finset.mem_singleton] at this; exact hki this
        have hk1 : f k ≠ 1 := h1 (Finset.mem_univ k)
        simp only [if_neg hki]
        generalize f k = c at hk0 hk1 ⊢; fin_cases c <;> simp_all
    · intro i _
      rw [Finset.sum_eq_single 1]
      · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [entry, Equiv.Perm.one_apply, ↓reduceIte]
        congr 1; refine Finset.prod_congr rfl fun k hk => ?_
        simp [Finset.ne_of_mem_erase hk]
      · intro σ _ hne
        have hex : ∃ k : Fin d, k ≠ i ∧ σ k ≠ k := by
          by_contra hall; push Not at hall
          apply hne; refine Equiv.ext fun k => ?_
          by_cases hki : k = i
          · subst hki
            by_contra hσi
            have hmem : σ k ≠ k := hσi
            have := hall (σ k) hmem
            exact hσi (σ.injective this)
          · exact hall k hki
        obtain ⟨k₀, hk₀i, hk₀σ⟩ := hex
        have h0 : ∏ k : Fin d, entry σ k (if k = i then 0 else 2) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [entry, hk₀i, hk₀σ])
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ 1) h
  · -- C 0 1 = ∑ j, B j j * ∏ k ∈ erase j, g k
    dsimp only [C]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun j _ => fun k : Fin d => if k = j then (1 : Fin 3) else 2) ?_ ?_ ?_ ?_
    · intro j _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro k _; split_ifs <;> decide
      · rw [Finset.card_eq_one]; exact ⟨j, by ext k; simp⟩
    · intro j₁ _ j₂ _ h
      have h1 := congrFun h j₁; simp at h1; exact h1
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hf.2
      have h0 := Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hf.1)
      refine ⟨j, Finset.mem_univ j, ?_⟩
      funext k
      by_cases hkj : k = j
      · subst hkj
        have : k ∈ Finset.univ.filter (fun m => f m = 1) := by rw [hj]; simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        simp [this]
      · have hk1 : f k ≠ 1 := by
          intro h1
          have : k ∈ Finset.univ.filter (fun m => f m = 1) := by simp [h1]
          rw [hj, Finset.mem_singleton] at this; exact hkj this
        have hk0 : f k ≠ 0 := h0 (Finset.mem_univ k)
        simp only [if_neg hkj]
        generalize f k = c at hk0 hk1 ⊢; fin_cases c <;> simp_all
    · intro j _
      rw [Finset.sum_eq_single 1]
      · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [entry, Equiv.Perm.one_apply, ↓reduceIte, one_ne_zero]
        congr 1; refine Finset.prod_congr rfl fun k hk => ?_
        simp [Finset.ne_of_mem_erase hk]
      · intro σ _ hne
        have hex : ∃ k : Fin d, k ≠ j ∧ σ k ≠ k := by
          by_contra hall; push Not at hall
          apply hne; refine Equiv.ext fun k => ?_
          by_cases hkj : k = j
          · subst hkj
            by_contra hσj
            exact hσj (σ.injective (hall (σ k) hσj))
          · exact hall k hkj
        obtain ⟨k₀, hk₀j, hk₀σ⟩ := hex
        have h0 : ∏ k : Fin d, entry σ k (if k = j then 1 else 2) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [entry, hk₀j, hk₀σ])
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ 1) h
  · -- C 1 1 = ∑ i, ∑ j, if i ≠ j then (A i i * B j j - A j i * B i j) * ∏ k ∈ (univ.erase i).erase j, g k else 0
    dsimp only [C]
    rw [← Finset.sum_filter]
    have hrhs_prod : (∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then (A i i * B j j - A j i * B i j) * ∏ k ∈ (Finset.univ.erase i).erase j, g k else 0) =
        ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 ≠ p.2),
          (A p.1 p.1 * B p.2 p.2 - A p.2 p.1 * B p.1 p.2) * ∏ k ∈ (Finset.univ.erase p.1).erase p.2, g k := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [hrhs_prod]; symm
    refine Finset.sum_bij
      (fun p _ => fun k : Fin d => if k = p.1 then (0 : Fin 3) else if k = p.2 then 1 else 2)
      ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      constructor
      · rw [Finset.card_eq_one]; exact ⟨i, by ext k; simp; by_cases h : k = i <;> by_cases h2 : k = j <;> simp [h, h2]⟩
      · rw [Finset.card_eq_one]; exact ⟨j, by ext k; simp; by_cases h : k = i <;> by_cases h2 : k = j <;> simp [h, h2, hp, hp.symm]⟩
    · intro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hi : i₁ = i₂ := by
        have h1 := congrFun h i₁; simp only [↓reduceIte] at h1
        by_contra hne; rw [if_neg hne] at h1; split_ifs at h1 <;> exact absurd h1 (by decide)
      have hj : j₁ = j₂ := by
        have h2 := congrFun h j₁; simp only [if_neg hp₁.symm, ↓reduceIte] at h2
        by_contra hne
        by_cases hji2 : j₁ = i₂
        · rw [if_pos hji2] at h2; exact absurd h2 (by decide)
        · rw [if_neg hji2, if_neg hne] at h2; exact absurd h2 (by decide)
      exact Prod.ext hi hj
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hf.1
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hf.2
      have hfi : f i = 0 := by
        have : i ∈ Finset.univ.filter (fun k => f k = 0) := by rw [hi]; simp
        simpa using this
      have hfj : f j = 1 := by
        have : j ∈ Finset.univ.filter (fun k => f k = 1) := by rw [hj]; simp
        simpa using this
      have hij : i ≠ j := fun h => by subst h; rw [hfi] at hfj; exact absurd hfj (by decide)
      refine ⟨(i, j), by simp [hij], ?_⟩
      funext k
      by_cases hki : k = i
      · subst hki; simp [hfi]
      · by_cases hkj : k = j
        · subst hkj; simp [hki, hfj]
        · have hk0 : f k ≠ 0 := by
            intro h0; have : k ∈ Finset.univ.filter (fun m => f m = 0) := by simp [h0]
            rw [hi, Finset.mem_singleton] at this; exact hki this
          have hk1 : f k ≠ 1 := by
            intro h1; have : k ∈ Finset.univ.filter (fun m => f m = 1) := by simp [h1]
            rw [hj, Finset.mem_singleton] at this; exact hkj this
          simp only [if_neg hki, if_neg hkj]
          generalize f k = c at hk0 hk1 ⊢; fin_cases c <;> simp_all
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hswap_ne : (1 : Equiv.Perm (Fin d)) ≠ Equiv.swap i j := by
        intro h; have := congrArg (fun σ : Equiv.Perm (Fin d) => σ i) h
        simp [hp] at this
      rw [Finset.sum_eq_add (1 : Equiv.Perm (Fin d)) (Equiv.swap i j) hswap_ne]
      · -- Term for σ = 1 and σ = swap i j
        have hprod1 : (∏ k : Fin d, entry 1 k (if k = i then 0 else if k = j then 1 else 2)) =
            A i i * B j j * ∏ k ∈ (Finset.univ.erase i).erase j, g k := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hp.symm, Finset.mem_univ j⟩)]
          simp only [entry, Equiv.Perm.one_apply, ↓reduceIte, if_neg hp.symm, one_ne_zero]
          rw [mul_assoc]; congr 2
          refine Finset.prod_congr rfl fun k hk => ?_
          have hkj := Finset.ne_of_mem_erase hk
          have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
          simp [hki, hkj]
        have hprod2 : (∏ k : Fin d, entry (Equiv.swap i j) k (if k = i then 0 else if k = j then 1 else 2)) =
            A j i * B i j * ∏ k ∈ (Finset.univ.erase i).erase j, g k := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hp.symm, Finset.mem_univ j⟩)]
          simp only [entry, Equiv.swap_apply_left, Equiv.swap_apply_right, ↓reduceIte, if_neg hp.symm, one_ne_zero]
          rw [mul_assoc]; congr 2
          refine Finset.prod_congr rfl fun k hk => ?_
          have hkj := Finset.ne_of_mem_erase hk
          have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
          simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
        rw [hprod1, hprod2, Equiv.Perm.sign_one, Equiv.Perm.sign_swap hp]
        simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg]
        ring
      · rintro σ _ ⟨hσ1, hσswap⟩
        have hex : ∃ k : Fin d, k ≠ i ∧ k ≠ j ∧ σ k ≠ k := by
          by_contra hall; push Not at hall
          -- Every k ∉ {i, j} is fixed by σ, so σ maps {i, j} into {i, j}, forcing σ = 1 or σ = swap i j!
          have hσi : σ i = i ∨ σ i = j := by
            by_contra h; push Not at h
            have hfix := hall (σ i) h.1 h.2
            exact h.1 (σ.injective hfix)
          rcases hσi with hi_fix | hi_j
          · apply hσ1; refine Equiv.ext fun k => ?_
            by_cases hki : k = i
            · subst hki; exact hi_fix
            · by_cases hkj : k = j
              · subst hkj
                by_contra hσj
                have hσj_ne_i : σ k ≠ i := fun h => hki (σ.injective (h.trans hi_fix.symm))
                exact hσj (σ.injective (hall (σ k) hσj_ne_i hσj))
              · exact hall k hki hkj
          · apply hσswap; refine Equiv.ext fun k => ?_
            by_cases hki : k = i
            · subst hki; simp [hi_j]
            · by_cases hkj : k = j
              · subst hkj
                simp only [Equiv.swap_apply_right]
                by_contra hσj
                have hσj_ne_j : σ k ≠ k := fun h => hp (σ.injective (hi_j.trans h.symm))
                exact hσj_ne_j (σ.injective (hall (σ k) hσj hσj_ne_j))
              · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]; exact hall k hki hkj
        obtain ⟨k₀, hk₀i, hk₀j, hk₀σ⟩ := hex
        have h0 : ∏ k : Fin d, entry σ k (if k = i then 0 else if k = j then 1 else 2) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [entry, hk₀i, hk₀j, hk₀σ])
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Part 3: All-Degree ($d \ge 2$), All-Block ($n \ge 3$) Non-Pólya–Schur Lower-Cutoff $\mathrm{RR}_2$ -/

/-- Bivariate generating polynomial identity connecting `tensorCountLaw (detTensor d X)` on
    a background subset `S` (with weight `t` on `r₀` and `1` on `S`, `0` elsewhere) to
    `det(x • X_uᵀ X_u + y • X_vᵀ X_v + t • X_{r₀}ᵀ X_{r₀} + ∑_{k ∈ S} X_kᵀ X_k)`. -/
private lemma detTensor_bivar_eval {d n : ℕ} (X : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (u v r₀ : Fin n) (huv : u ≠ v) (hru : r₀ ≠ u) (hrv : r₀ ≠ v)
    (S : Finset (Fin n)) (huS : u ∉ S) (hvS : v ∉ S) (hrS : r₀ ∉ S)
    (t x y : ℝ) :
    (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
      (∑ c ∈ validCounts d n,
        if c u = i ∧ c v = j ∧ (∀ k, k ≠ u → k ≠ v → k ≠ r₀ → k ∉ S → c k = 0)
        then tensorCountLaw (detTensor d X) c * t ^ (c r₀) else 0) * x ^ i * y ^ j) =
    (x • ((X u).transpose * X u) + y • ((X v).transpose * X v) +
      t • ((X r₀).transpose * X r₀) + ∑ k ∈ S, ((X k).transpose * X k)).det := by
  let z : Fin n → ℂ := fun k =>
    if k = u then (x : ℂ) else if k = v then (y : ℂ) else if k = r₀ then (t : ℂ) else if k ∈ S then 1 else 0
  have heval := evalC_detTensor d X z
  -- Right-hand side of heval equals Complex.ofReal of the real determinant!
  have hdetC : (∑ j : Fin n, z j • (((X j).transpose * X j).map (Complex.ofReal : ℝ → ℂ))).det =
      ((x • ((X u).transpose * X u) + y • ((X v).transpose * X v) +
        t • ((X r₀).transpose * X r₀) + ∑ k ∈ S, ((X k).transpose * X k)).det : ℂ) := by
    change _ = Complex.ofRealHom _
    rw [RingHom.map_det Complex.ofRealHom]
    congr 1
    ext p q
    simp only [RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, map_add, map_mul, map_sum,
      Complex.ofRealHom_eq_coe]
    have hsplit : (∑ j : Fin n, z j * (((X j).transpose * X j) p q : ℂ)) =
        (x : ℂ) * (((X u).transpose * X u) p q : ℂ) +
        (y : ℂ) * (((X v).transpose * X v) p q : ℂ) +
        (t : ℂ) * (((X r₀).transpose * X r₀) p q : ℂ) +
        ∑ k ∈ S, (((X k).transpose * X k) p q : ℂ) := by
      have hsub : ({u, v, r₀} ∪ S : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun k _ hk => by
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [z, hk.1.1, hk.1.2.1, hk.1.2.2, hk.2])]
      have hdisj : Disjoint ({u, v, r₀} : Finset (Fin n)) S := by
        rw [Finset.disjoint_left]; intro k hk hkS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl <;> contradiction
      rw [Finset.sum_union hdisj,
          Finset.sum_insert (by simp [huv, hru.symm]),
          Finset.sum_insert (by simp [hrv.symm]),
          Finset.sum_singleton]
      have hzu : z u = (x : ℂ) := by simp [z]
      have hzv : z v = (y : ℂ) := by simp [z, huv.symm]
      have hzr : z r₀ = (t : ℂ) := by simp [z, hru, hrv]
      have hzS : ∀ k ∈ S, z k = 1 := fun k hk => by
        have hku : k ≠ u := fun h => huS (h ▸ hk)
        have hkv : k ≠ v := fun h => hvS (h ▸ hk)
        have hkr : k ≠ r₀ := fun h => hrS (h ▸ hk)
        simp [z, hku, hkv, hkr, hk]
      rw [hzu, hzv, hzr]
      have hS_eq : (∑ k ∈ S, z k * (((X k).transpose * X k) p q : ℂ)) =
          ∑ k ∈ S, (((X k).transpose * X k) p q : ℂ) :=
        Finset.sum_congr rfl fun k hk => by rw [hzS k hk, one_mul]
      rw [hS_eq]; ring
    simpa only [Matrix.mul_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_sum,
      Complex.ofReal_mul] using hsplit
  -- Left-hand side of heval equals Complex.ofReal of the bivariate sum!
  have hlhsC : evalC (detTensor d X) z =
      ((∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
        (∑ c ∈ validCounts d n,
          if c u = i ∧ c v = j ∧ (∀ k, k ≠ u → k ≠ v → k ≠ r₀ → k ∉ S → c k = 0)
          then tensorCountLaw (detTensor d X) c * t ^ (c r₀) else 0) * x ^ i * y ^ j : ℝ) : ℂ) := by
    -- Express evalC in terms of validCounts d n via occupancy
    have heval_counts : evalC (detTensor d X) z =
        ∑ c ∈ validCounts d n, (tensorCountLaw (detTensor d X) c : ℂ) * ∏ k : Fin n, (z k) ^ (c k) := by
      unfold evalC tensorCountLaw
      have hpush : ∀ c : Counts n,
          ((∑ a : Fin d → Fin n, if occupancy a = c then (detTensor d X).coeff a else 0 : ℝ) : ℂ) * ∏ k : Fin n, (z k) ^ (c k) =
          ∑ a : Fin d → Fin n, if occupancy a = c then ((detTensor d X).coeff a : ℂ) * ∏ k : Fin n, (z k) ^ (c k) else 0 := by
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
          Finset.prod_congr rfl fun r hr => by simp only [Finset.mem_filter] at hr; rw [hr.2]
        rw [hconst, Finset.prod_const, occupancy]
      · intro c _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (occupancy_mem_validCounts a) h
    rw [heval_counts]
    -- Evaluate ∏ k, (z k)^(c k)
    have hprod_z (c : Counts n) :
        (∏ k : Fin n, (z k) ^ (c k)) =
        if ∀ k, k ≠ u → k ≠ v → k ≠ r₀ → k ∉ S → c k = 0 then
          ((t ^ (c r₀) * x ^ (c u) * y ^ (c v) : ℝ) : ℂ)
        else 0 := by
      by_cases hsupp : ∀ k, k ≠ u → k ≠ v → k ≠ r₀ → k ∉ S → c k = 0
      · rw [if_pos hsupp]
        have hsub : ({u, v, r₀} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.prod_subset hsub (fun k _ hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          by_cases hkS : k ∈ S
          · have : z k = 1 := by simp [z, hk.1, hk.2.1, hk.2.2, hkS]
            rw [this, one_pow]
          · rw [hsupp k hk.1 hk.2.1 hk.2.2 hkS, pow_zero])]
        rw [Finset.prod_insert (by simp [huv, hru.symm]),
            Finset.prod_insert (by simp [hrv.symm]),
            Finset.prod_singleton]
        have hzu : z u = (x : ℂ) := by simp [z]
        have hzv : z v = (y : ℂ) := by simp [z, huv.symm]
        have hzr : z r₀ = (t : ℂ) := by simp [z, hru, hrv]
        rw [hzu, hzv, hzr]
        simp only [Complex.ofReal_mul, Complex.ofReal_pow]; ring
      · rw [if_neg hsupp]
        push Not at hsupp
        obtain ⟨k₀, hku, hkv, hkr, hkS, hck⟩ := hsupp
        exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [z, hku, hkv, hkr, hkS, zero_pow hck])
    simp_rw [hprod_z]
    -- Group validCounts d n by (c u, c v) ∈ range (d + 1) × range (d + 1)
    symm
    have hpush2 : ((∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
          (∑ c ∈ validCounts d n,
            if c u = i ∧ c v = j ∧ (∀ k, k ≠ u → k ≠ v → k ≠ r₀ → k ∉ S → c k = 0)
            then tensorCountLaw (detTensor d X) c * t ^ (c r₀) else 0) * x ^ i * y ^ j : ℝ) : ℂ) =
        ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), ∑ c ∈ validCounts d n,
          if c u = i ∧ c v = j ∧ (∀ k, k ≠ u → k ≠ v → k ≠ r₀ → k ∉ S → c k = 0) then
            (tensorCountLaw (detTensor d X) c : ℂ) * ((t ^ (c r₀) * x ^ i * y ^ j : ℝ) : ℂ)
          else 0 := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> simp [Complex.ofReal_mul, Complex.ofReal_pow] <;> ring
    rw [hpush2]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcu : c u ∈ Finset.range (d + 1) := by
      rw [Finset.mem_range]
      have htot := mem_validCounts.mp hc
      have := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
      omega
    have hcv : c v ∈ Finset.range (d + 1) := by
      rw [Finset.mem_range]
      have htot := mem_validCounts.mp hc
      have := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      omega
    rw [Finset.sum_eq_single (c u)]
    · rw [Finset.sum_eq_single (c v)]
      · by_cases hsupp : ∀ k, k ≠ u → k ≠ v → k ≠ r₀ → k ∉ S → c k = 0 <;> simp [hsupp]
      · intro j _ hne; simp [Ne.symm hne]
      · intro h; exact absurd hcv h
    · intro i _ hne
      exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hne]
    · intro h; exact absurd hcu h
  exact Complex.ofReal_injective (by rw [← hlhsC, heval, hdetC])

/-- **MAIN THEOREM (`det_all_deg_lower_cutoff_rr2`) — All-Degree ($d \ge 2$), All-Block ($n \ge 3$)
Non-Pólya–Schur Lower-Cutoff $\mathrm{RR}_2$ for PSD Determinantal Polynomials**:
For **every** degree `d ≥ 2`, **every** `n ≥ 3`, **every** `X : Fin n → Matrix (Fin d) (Fin d) ℝ`,
**every** distinct `u, v, r₀ : Fin n`, **every** background subset `S` disjoint from `{u, v, r₀}`,
and **every** lower-cutoff weight `α ∈ [0, 1]` on `B_{r₀} = 0` (including the non-Pólya–Schur
length-`d` interval `B_{r₀} ≥ 1` at `α = 0`),
`M_α(0, 0) * M_α(1, 1) ≤ M_α(1, 0) * M_α(0, 1)`. -/
theorem det_all_deg_lower_cutoff_rr2 {d n : ℕ} (hd : 2 ≤ d)
    (X : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (u v r₀ : Fin n) (huv : u ≠ v) (hru : r₀ ≠ u) (hrv : r₀ ≠ v)
    (S : Finset (Fin n)) (huS : u ∉ S) (hvS : v ∉ S) (hrS : r₀ ∉ S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let w : Fin n → ℕ → ℝ := fun k m =>
      if k = u ∨ k = v then 1
      else if k = r₀ then (if m = 0 then α else 1)
      else if k ∈ S then 1
      else (if m = 0 then 1 else 0)
    let M : ℕ → ℕ → ℝ := fun i j => ∑ c ∈ validCounts d n,
      if c u = i ∧ c v = j then tensorCountLaw (detTensor d X) c * ∏ k : Fin n, w k (c k) else 0
    M 0 0 * M 1 1 ≤ M 1 0 * M 0 1 := by
  intro w M
  -- Core proof for nonsingular X r₀, generalized over any Y : Fin n → Matrix (Fin d) (Fin d) ℝ!
  have hnonsing : ∀ Y : Fin n → Matrix (Fin d) (Fin d) ℝ, (Y r₀).det ≠ 0 →
      let MY : ℕ → ℕ → ℝ := fun i j => ∑ c ∈ validCounts d n,
        if c u = i ∧ c v = j then tensorCountLaw (detTensor d Y) c * ∏ k : Fin n, w k (c k) else 0
      MY 0 0 * MY 1 1 ≤ MY 1 0 * MY 0 1 := by
    intro Y hYdet MY
    -- Step 1: Congruence by Q₁ = (Y r₀)⁻¹ so Z r₀ = 1!
    let Z : Fin n → Matrix (Fin d) (Fin d) ℝ := fun k => Y k * (Y r₀)⁻¹
    have hZr₀ : Z r₀ = 1 := Matrix.mul_nonsing_inv (Y r₀) (isUnit_iff_ne_zero.mpr hYdet)
    -- Step 2: Spectral diagonalization of D = ∑_{k ∈ S} (Z k)ᵀ * Z k!
    let D : Matrix (Fin d) (Fin d) ℝ := ∑ k ∈ S, (Z k).transpose * Z k
    have hDherm : D.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp only [D, Matrix.transpose_sum, Matrix.transpose_mul, Matrix.transpose_transpose]
    let U : Matrix (Fin d) (Fin d) ℝ := (hDherm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
    let dvec : Fin d → ℝ := hDherm.eigenvalues
    have hU_orth : U.transpose * U = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp hDherm.eigenvectorUnitary.2
      simpa only [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hU_det_sq : U.det ^ 2 = 1 := by
      have := congrArg Matrix.det hU_orth
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at this
      exact this
    have hD_diag : U.transpose * D * U = Matrix.diagonal dvec := by
      have h := hDherm.conjStarAlgAut_star_eigenvectorUnitary
      simpa only [U, dvec, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose, RCLike.ofReal_real_eq_id, Function.id_comp] using h
    have hdvec_nn : ∀ k : Fin d, 0 ≤ dvec k := by
      intro k
      have heig := hDherm.eigenvalues_eq k
      simp only [RCLike.re_to_real, star_trivial] at heig
      dsimp only [dvec]; rw [heig]
      let ek : Fin d → ℝ := ⇑(hDherm.eigenvectorBasis k)
      have hdot : dotProduct ek (D.mulVec ek) = ∑ s ∈ S, ∑ p : Fin d, ((Z s).mulVec ek p) ^ 2 := by
        simp only [D, Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp only [dotProduct, sq]
      rw [hdot]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    -- Step 3: Set W k = Z k * U = Y k * ((Y r₀)⁻¹ * U)!
    let Q : Matrix (Fin d) (Fin d) ℝ := (Y r₀)⁻¹ * U
    let W : Fin n → Matrix (Fin d) (Fin d) ℝ := fun k => Y k * Q
    have hQdet_sq : 0 < Q.det ^ 2 := by
      rw [Matrix.det_mul, mul_pow, hU_det_sq, mul_one, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', inv_pow]
      exact inv_pos.mpr (sq_pos_of_ne_zero hYdet)
    have hW_eq_ZU : ∀ k, W k = Z k * U := fun k => by simp [W, Z, Q, Matrix.mul_assoc]
    have hWr₀ : (W r₀).transpose * W r₀ = 1 := by
      rw [hW_eq_ZU, hZr₀, Matrix.one_mul, hU_orth]
    have hWS : (∑ k ∈ S, (W k).transpose * W k) = Matrix.diagonal dvec := by
      have h1 : (∑ k ∈ S, (W k).transpose * W k) = U.transpose * D * U := by
        simp only [D, hW_eq_ZU, Matrix.transpose_mul, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by simp only [Matrix.mul_assoc]
      rw [h1, hD_diag]
    -- Step 4: Relate MY i j to MW_t i j (at t = 1 and t = 0)!
    -- For any c ∈ validCounts d n:
    --   ∏ k, w k (c k) = if (∀ k ∉ {u,v,r₀} ∪ S, c k = 0) then (1 - (1 - α) * 0^(c r₀)) else 0
    --                  = if supp then 1^(c r₀) - (1 - α) * 0^(c r₀) else 0!
    let MW_t (t : ℝ) (i j : ℕ) : ℝ := ∑ c ∈ validCounts d n,
      if c u = i ∧ c v = j ∧ (∀ k, k ≠ u → k ≠ v → k ≠ r₀ → k ∉ S → c k = 0)
      then tensorCountLaw (detTensor d W) c * t ^ (c r₀) else 0
    have hMY_rel (i j : ℕ) : Q.det ^ 2 * MY i j = MW_t 1 i j - (1 - α) * MW_t 0 i j := by
      dsimp only [MY, MW_t]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hlaw : tensorCountLaw (detTensor d W) c = Q.det ^ 2 * tensorCountLaw (detTensor d Y) c := by
        unfold tensorCountLaw
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by
          split_ifs; exact detTensor_mul_right d Y Q a; rw [mul_zero]
      by_cases hij : c u = i ∧ c v = j
      · by_cases hsupp : ∀ k, k ≠ u → k ≠ v → k ≠ r₀ → k ∉ S → c k = 0
        · have hprod_w : (∏ k : Fin n, w k (c k)) = (if c r₀ = 0 then α else 1) := by
            rw [Finset.prod_eq_single r₀]
            · simp [w, hru, hrv]
            · intro k _ hkr
              by_cases h1 : k = u ∨ k = v
              · simp [w, h1]
              · push Not at h1
                by_cases hkS : k ∈ S
                · simp [w, h1.1, h1.2, hkr, hkS]
                · simp [w, h1.1, h1.2, hkr, hkS, hsupp k h1.1 h1.2 hkr hkS]
            · intro h; exact absurd (Finset.mem_univ r₀) h
          rw [if_pos hij, if_pos ⟨hij.1, hij.2, hsupp⟩, if_pos ⟨hij.1, hij.2, hsupp⟩, hlaw, hprod_w]
          by_cases hc : c r₀ = 0
          · rw [if_pos hc, hc]; simp; ring
          · rw [if_neg hc, zero_pow hc]; simp
        · have hprod0 : (∏ k : Fin n, w k (c k)) = 0 := by
            push Not at hsupp
            obtain ⟨k₀, hku, hkv, hkr, hkS, hck⟩ := hsupp
            exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [w, hku, hkv, hkr, hkS, hck])
          rw [if_pos hij, if_neg (by tauto), if_neg (by tauto), hprod0]; ring
      · rw [if_neg hij, if_neg (by tauto), if_neg (by tauto)]; ring
    -- Step 5: Compute MW_t t i j for (i, j) ∈ {(0,0), (1,0), (0,1), (1,1)} using `det_diag_bivar_expansion`!
    have hMW_t_eval (t : ℝ) :
        MW_t t 0 0 = (∏ k : Fin d, (t + dvec k)) ∧
        MW_t t 1 0 = (∑ p : Fin d, ∑ i : Fin d, (∏ k ∈ Finset.univ.erase i, (t + dvec k)) * (W u p i) ^ 2) ∧
        MW_t t 0 1 = (∑ q : Fin d, ∑ j : Fin d, (∏ k ∈ Finset.univ.erase j, (t + dvec k)) * (W v q j) ^ 2) ∧
        MW_t t 1 1 = (∑ p : Fin d, ∑ q : Fin d, (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then (∏ k ∈ (Finset.univ.erase i).erase j, (t + dvec k)) *
            (W u p i * W v q j - W u p j * W v q i) ^ 2 else 0) := by
      let A := (W u).transpose * W u
      let B := (W v).transpose * W v
      let g : Fin d → ℝ := fun k => t + dvec k
      obtain ⟨C, hC_eval, hC00, hC10, hC01, hC11⟩ := det_diag_bivar_expansion A B g
      have hdiag_eq : t • ((W r₀).transpose * W r₀) + ∑ k ∈ S, ((W k).transpose * W k) = Matrix.diagonal g := by
        rw [hWr₀, hWS]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
          Matrix.diagonal_apply, g]
        split_ifs <;> ring
      have heq_xy : ∀ x y : ℝ,
          (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), MW_t t i j * x ^ i * y ^ j) =
          (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), C i j * x ^ i * y ^ j) := by
        intro x y
        rw [← hC_eval x y, ← hdiag_eq, ← add_assoc]
        exact detTensor_bivar_eval W u v r₀ huv hru hrv S huS hvS hrS t x y
      have h00_eq : MW_t t 0 0 = C 0 0 := bivar_coeff_eq (MW_t t) C heq_xy 0 (by simp) 0 (by simp)
      have h10_eq : MW_t t 1 0 = C 1 0 := bivar_coeff_eq (MW_t t) C heq_xy 1 (by simp; omega) 0 (by simp)
      have h01_eq : MW_t t 0 1 = C 0 1 := bivar_coeff_eq (MW_t t) C heq_xy 0 (by simp) 1 (by simp; omega)
      have h11_eq : MW_t t 1 1 = C 1 1 := bivar_coeff_eq (MW_t t) C heq_xy 1 (by simp; omega) 1 (by simp; omega)
      refine ⟨h00_eq.trans hC00, ?_, ?_, ?_⟩
      · rw [h10_eq, hC10]
        simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => by ring
      · rw [h01_eq, hC01]
        simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ => by ring
      · rw [h11_eq, hC11]
        -- Expand A i i * B j j - A j i * B i j = ∑ p q, (W u p i)^2 (W v q j)^2 - (W u p j)(W u p i)(W v q i)(W v q j)
        -- and symmetrize over (i, j) ↔ (j, i)!
        have hstep : (∑ i : Fin d, ∑ j : Fin d,
              if i ≠ j then (A i i * B j j - A j i * B i j) * ∏ k ∈ (Finset.univ.erase i).erase j, g k else 0) =
            ∑ p : Fin d, ∑ q : Fin d, ∑ i : Fin d, ∑ j : Fin d,
              if i ≠ j then (W u p i * W u p i * (W v q j * W v q j) -
                W u p j * W u p i * (W v q i * W v q j)) * ∏ k ∈ (Finset.univ.erase i).erase j, g k else 0 := by
          have hterm (i j : Fin d) :
              (if i ≠ j then (A i i * B j j - A j i * B i j) * ∏ k ∈ (Finset.univ.erase i).erase j, g k else 0) =
              ∑ p : Fin d, ∑ q : Fin d,
                if i ≠ j then (W u p i * W u p i * (W v q j * W v q j) -
                  W u p j * W u p i * (W v q i * W v q j)) * ∏ k ∈ (Finset.univ.erase i).erase j, g k else 0 := by
            by_cases hij : i ≠ j
            · rw [if_pos hij]
              simp only [if_pos hij, A, B, Matrix.mul_apply, Matrix.transpose_apply]
              rw [Finset.sum_mul, Finset.sum_mul, sub_mul]
              simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
            · rw [if_neg hij]; symm; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [if_neg hij]
          simp_rw [hterm]
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        rw [hstep]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        -- Symmetrize over (i, j) ↔ (j, i) using erase_right_comm!
        have hsym : (∑ i : Fin d, ∑ j : Fin d,
              if i ≠ j then (W u p i * W u p i * (W v q j * W v q j) -
                W u p j * W u p i * (W v q i * W v q j)) * ∏ k ∈ (Finset.univ.erase i).erase j, g k else 0) =
            ∑ i : Fin d, ∑ j : Fin d,
              if i ≠ j then (W u p j * W u p j * (W v q i * W v q i) -
                W u p i * W u p j * (W v q j * W v q i)) * ∏ k ∈ (Finset.univ.erase i).erase j, g k else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i ≠ j
          · rw [if_pos hij, if_pos hij.symm, Finset.erase_right_comm]
          · rw [if_neg hij, if_neg (fun h => hij h.symm)]
        have hadd : 2 * (∑ i : Fin d, ∑ j : Fin d,
              if i ≠ j then (W u p i * W u p i * (W v q j * W v q j) -
                W u p j * W u p i * (W v q i * W v q j)) * ∏ k ∈ (Finset.univ.erase i).erase j, g k else 0) =
            ∑ i : Fin d, ∑ j : Fin d,
              if i ≠ j then (∏ k ∈ (Finset.univ.erase i).erase j, g k) *
                (W u p i * W v q j - W u p j * W v q i) ^ 2 else 0 := by
          rw [two_mul]
          conv_lhs => arg 2; rw [hsym]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i ≠ j
          · rw [if_pos hij, if_pos hij, if_pos hij]; ring
          · rw [if_neg hij, if_neg hij, if_neg hij, add_zero]
        linarith
    -- Step 6: Invoke `det_all_deg_lower_cutoff_sos`!
    have hsos := det_all_deg_lower_cutoff_sos dvec hdvec_nn α hα0 hα1 (W u) (W v)
    dsimp only at hsos
    have h1 := hMW_t_eval 1
    have h0 := hMW_t_eval 0
    have h00_match : Q.det ^ 2 * MY 0 0 = (∏ k : Fin d, (1 + dvec k)) - (1 - α) * (∏ k : Fin d, dvec k) := by
      rw [hMY_rel 0 0, h1.1, h0.1]; simp only [zero_add]
    have h10_match : Q.det ^ 2 * MY 1 0 = ∑ p : Fin d, ∑ i : Fin d,
        ((∏ k ∈ Finset.univ.erase i, (1 + dvec k)) - (1 - α) * (∏ k ∈ Finset.univ.erase i, dvec k)) * (W u p i) ^ 2 := by
      rw [hMY_rel 1 0, h1.2.1, h0.2.1, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp only [zero_add]; ring
    have h01_match : Q.det ^ 2 * MY 0 1 = ∑ q : Fin d, ∑ j : Fin d,
        ((∏ k ∈ Finset.univ.erase j, (1 + dvec k)) - (1 - α) * (∏ k ∈ Finset.univ.erase j, dvec k)) * (W v q j) ^ 2 := by
      rw [hMY_rel 0 1, h1.2.2.1, h0.2.2.1, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by simp only [zero_add]; ring
    have h11_match : Q.det ^ 2 * MY 1 1 = ∑ p : Fin d, ∑ q : Fin d, (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then ((∏ k ∈ (Finset.univ.erase i).erase j, (1 + dvec k)) -
          (1 - α) * (∏ k ∈ (Finset.univ.erase i).erase j, dvec k)) *
          (W u p i * W v q j - W u p j * W v q i) ^ 2 else 0 := by
      rw [hMY_rel 1 1, h1.2.2.2, h0.2.2.2, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← mul_assoc, mul_comm (1 - α) (1 / 2 : ℝ), mul_assoc, ← mul_sub]
      congr 1; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by
        by_cases hij : i ≠ j
        · rw [if_pos hij, if_pos hij, if_pos hij]; simp only [zero_add]; ring
        · rw [if_neg hij, if_neg hij, if_neg hij]; ring
    rw [← h00_match, ← h10_match, ← h01_match, ← h11_match] at hsos
    have hpos_q4 : 0 < (Q.det ^ 2) ^ 2 := sq_pos_of_pos hQdet_sq
    nlinarith
  -- Step 7: Handle singular X r₀ by perturbation X_ε r₀ := X r₀ + ε • 1 as ε → 0⁺!
  by_cases hdet : (X r₀).det ≠ 0
  · exact hnonsing X hdet
  · -- Define continuous function F(ε) = M_{X_ε}(1,0) * M_{X_ε}(0,1) - M_{X_ε}(0,0) * M_{X_ε}(1,1).
    -- Since p(ε) = (X r₀ + ε • 1).det is a polynomial with p(ε) = det(ε • 1 - (-X r₀)) = (-X r₀).charpoly.eval ε,
    -- it has only finitely many roots, so ∃ δ > 0 such that ∀ ε ∈ (0, δ), (X r₀ + ε • 1).det ≠ 0!
    let Xε (ε : ℝ) : Fin n → Matrix (Fin d) (Fin d) ℝ :=
      fun k => if k = r₀ then X r₀ + ε • (1 : Matrix (Fin d) (Fin d) ℝ) else X k
    let Mε (ε : ℝ) (i j : ℕ) : ℝ := ∑ c ∈ validCounts d n,
      if c u = i ∧ c v = j then tensorCountLaw (detTensor d (Xε ε)) c * ∏ k : Fin n, w k (c k) else 0
    have hXε0 : Xε 0 = X := by funext k; dsimp only [Xε]; split_ifs with h; rw [h, zero_smul, add_zero]; rfl
    have hMε0 (i j : ℕ) : Mε 0 i j = M i j := by simp only [Mε, M, hXε0]
    have hcont_M (i j : ℕ) : Continuous (fun ε : ℝ => Mε ε i j) := by
      have hdet_cont (a : Fin d → Fin n) (p : Fin d → Fin d) :
          Continuous (fun ε : ℝ => (Matrix.of fun r s => Xε ε (a r) (p r) s).det) := by
        rw [show (fun ε : ℝ => (Matrix.of fun r s => Xε ε (a r) (p r) s).det) =
            fun ε => ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              ∏ r : Fin d, Xε ε (a (σ r)) (p (σ r)) r by
          funext ε; rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ => by
            simp [Units.smul_def, zsmul_eq_mul]]
        have hXε_cont (k : Fin n) (r s : Fin d) : Continuous (fun ε : ℝ => Xε ε k r s) := by
          dsimp only [Xε]; split_ifs
          · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
          · exact continuous_const
        fun_prop
      have hMε_filt : (fun ε : ℝ => Mε ε i j) = fun ε =>
          ∑ c ∈ (validCounts d n).filter (fun c => c u = i ∧ c v = j),
            (∑ a ∈ Finset.univ.filter (fun a : Fin d → Fin n => occupancy a = c),
              (1 / (Nat.factorial d : ℝ)) * ∑ p : Fin d → Fin d,
                (Matrix.of fun r s => Xε ε (a r) (p r) s).det ^ 2) * ∏ k : Fin n, w k (c k) := by
        funext ε; dsimp only [Mε, tensorCountLaw, detTensor]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.sum_filter]
      rw [hMε_filt]
      fun_prop
    let F : ℝ → ℝ := fun ε => Mε ε 1 0 * Mε ε 0 1 - Mε ε 0 0 * Mε ε 1 1
    have hcont_F : Continuous F :=
      ((hcont_M 1 0).mul (hcont_M 0 1)).sub ((hcont_M 0 0).mul (hcont_M 1 1))
    -- Characteristic polynomial p(ε) = (-X r₀).charpoly.eval ε = (ε • 1 + X r₀).det has finitely many roots!
    have hpoly_det (ε : ℝ) : (X r₀ + ε • (1 : Matrix (Fin d) (Fin d) ℝ)).det =
        (-X r₀).charpoly.eval ε := by
      rw [Matrix.charpoly, Matrix.charmatrix]
      change (X r₀ + ε • (1 : Matrix (Fin d) (Fin d) ℝ)).det =
        (Polynomial.evalRingHom ε) (Matrix.charmatrix (-X r₀)).det
      rw [RingHom.map_det]
      congr 1; ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix, Matrix.sub_apply,
        Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.neg_apply,
        Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_C]
      split_ifs <;> simp <;> ring
    have hchar_ne0 : (-X r₀).charpoly ≠ 0 := (Matrix.charpoly_monic (-X r₀)).ne_zero
    have hroots_fin : Set.Finite {ε : ℝ | (X r₀ + ε • (1 : Matrix (Fin d) (Fin d) ℝ)).det = 0} := by
      have hsub : {ε : ℝ | (X r₀ + ε • (1 : Matrix (Fin d) (Fin d) ℝ)).det = 0} ⊆
          ((-X r₀).charpoly.roots.toFinset : Set ℝ) := by
        intro ε hε
        simp only [Set.mem_setOf_eq, hpoly_det] at hε
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hchar_ne0]
        exact hε
      exact (Finset.finite_toSet _).subset hsub
    -- Therefore 0 is in the closure of {ε | F ε ≥ 0}!
    have hF0_ge : 0 ≤ F 0 := by
      by_contra hlt
      push Not at hlt
      have hopen : IsOpen {ε : ℝ | F ε < 0} := isOpen_lt hcont_F continuous_const
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 hlt
      -- The open interval (0, δ) is infinite, so it contains some ε with (X r₀ + ε • 1).det ≠ 0!
      have hinf : (Set.Ioo (0 : ℝ) δ).Infinite := Set.Ioo_infinite hδ_pos
      obtain ⟨ε, hε_mem, hε_det⟩ := (hinf.diff hroots_fin).nonempty
      have hε_ball : ε ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_mem.1]
        exact hε_mem.2
      have hFε_lt : F ε < 0 := hball hε_ball
      have hFε_ge : 0 ≤ F ε := by
        have h := hnonsing (Xε ε) (by simpa [Xε] using hε_det)
        dsimp only [F, Mε] at *; linarith
      linarith
    dsimp only [F] at hF0_ge
    rw [hMε0 1 0, hMε0 0 1, hMε0 0 0, hMε0 1 1] at hF0_ge
    linarith

end IntervalUrns.DetAllDegLowerCutoff
