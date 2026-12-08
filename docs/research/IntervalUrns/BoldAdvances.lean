module

public import research.IntervalUrns.CoupConjectures
public import research.IntervalUrns.LorentzianULC
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

@[expose] public section

open scoped BigOperators

noncomputable section

namespace IntervalUrns.BoldAdvances

open IntervalUrns IntervalUrns.Conjectures IntervalUrns.CoupConjectures

/-!
# Bold Advances on Chan's Question 7.1, Strongly Rayleigh Block-Sums, Lorentzian Separation, and Ambassador Phase Transitions

This module proves four main results with zero `sorry` and zero custom axioms:

1. **Theorem A (`realStable3_tilted_cna`)**: Every 3-variable homogeneous real-stable
   polynomial with positive coefficients (in particular, every 3-block disjoint partition
   of a positive homogeneous Strongly Rayleigh measure) has a globally `RR2` count law
   and satisfies full `Ordered`-tilted negative association (`negCovCounts`) — hence full
   interval-report conditional negative association (resolving Conjecture 3' for `n = 3`).

2. **Theorem B (`lorentzian_not_rr2_and_pos_cov`)**: Sharp separation between Real-Stable
   and Lorentzian polynomials! The degree-3 homogeneous tensor for
   `H(x, y, z) = 6xyz + 3xz² + 3yz² + 2z³` is genuinely Lorentzian (every degree-2 partial
   derivative has `AtMostOnePosEig`), yet its count law violates both `RR2` (`2 * 6 > 3 * 3`)
   and unconditioned negative association (`Cov = +3/196 > 0`).

3. **Theorem C (`ambassador_exact_threshold_one` & `ambassador_hypergeom_pos_cov_of_ne_one`)**:
   Complete resolution of Conjecture B2 Part 2: the critical Ambassador hoarding threshold
   is **`λ_c = 1` exactly**. For every `λ > 0` with `λ ≠ 1`, the 2-card Ambassador minor is
   `(λ - 1)² / (1 + λ)² > 0`, and there exists an unconditioned hypergeometric Coup deal
   where a single Ambassador move creates strictly positive covariance `Cov(D_0, D_d) > 0`.

4. **Theorem D (`fullDeckAmbWeight_ordered` & `full_deck_uniform_ambassador_cna`)**:
   For all `h_p, r` and all product `Ordered` pre- and post-conditioning, full-deck Uniform
   Ambassador (`λ = 1, h_d = r`) has an `Ordered` pooled weight (proved via
   `tilted_marginal_ulc`) and preserves 2-urn `RR2` and full negative association
   (`negCovCounts`) across arbitrary other players.
-/

/-! ## Part 1: Symmetric Tensors, Real Stability, and Lorentzianity -/

@[ext]
structure SymTensor (d n : ℕ) where
  coeff : (Fin d → Fin n) → ℝ
  symm : ∀ (a : Fin d → Fin n) (σ : Equiv.Perm (Fin d)), coeff (a ∘ σ) = coeff a

def evalC {d n : ℕ} (T : SymTensor d n) (z : Fin n → ℂ) : ℂ :=
  ∑ a : Fin d → Fin n, (T.coeff a : ℂ) * ∏ r : Fin d, z (a r)

def RealStable {d n : ℕ} (T : SymTensor d n) : Prop :=
  ∀ z : Fin n → ℂ, (∀ j, 0 < (z j).im) → evalC T z ≠ 0

def permCons {d : ℕ} (σ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d + 1)) where
  toFun := Fin.cases 0 (fun r => (σ r).succ)
  invFun := Fin.cases 0 (fun r => (σ.symm r).succ)
  left_inv i := by refine Fin.cases ?_ ?_ i <;> simp
  right_inv i := by refine Fin.cases ?_ ?_ i <;> simp

lemma fin_cons_comp_perm {d n : ℕ} (k : Fin n) (a : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) :
    Fin.cons (α := fun _ => Fin n) k (a ∘ σ) = (Fin.cons (α := fun _ => Fin n) k a) ∘ permCons σ := by
  funext i
  refine Fin.cases ?_ ?_ i <;> simp [permCons]

def deriv {d n : ℕ} (k : Fin n) (T : SymTensor (d + 1) n) : SymTensor d n where
  coeff a := T.coeff (Fin.cons k a)
  symm a σ := by rw [fin_cons_comp_perm, T.symm]

def hessian {n : ℕ} (T : SymTensor 2 n) : Fin n → Fin n → ℝ :=
  fun i j => T.coeff ![i, j]

def qf {n : ℕ} (H : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, x i * H i j * x j

def AtMostOnePosEig {n : ℕ} (H : Fin n → Fin n → ℝ) : Prop :=
  ∃ w : Fin n → ℝ, ∀ x : Fin n → ℝ, (∑ i : Fin n, w i * x i = 0) → qf H x ≤ 0

/-- The count law of a homogeneous symmetric tensor: monomial coefficient of `∏_j z_j^{x_j}`. -/
def tensorCountLaw {d n : ℕ} (T : SymTensor d n) (x : Counts n) : ℝ :=
  ∑ a : Fin d → Fin n, if occupancy a = x then T.coeff a else 0

/-- Permuting variables of a symmetric tensor. -/
def permVars {d n : ℕ} (π : Equiv.Perm (Fin n)) (T : SymTensor d n) : SymTensor d n where
  coeff a := T.coeff (π ∘ a)
  symm a σ := T.symm (π ∘ a) σ

lemma evalC_permVars {d n : ℕ} (π : Equiv.Perm (Fin n)) (T : SymTensor d n) (z : Fin n → ℂ) :
    evalC (permVars π T) z = evalC T (z ∘ π.symm) := by
  unfold evalC permVars
  let e : (Fin d → Fin n) ≃ (Fin d → Fin n) :=
    { toFun := fun a => π ∘ a
      invFun := fun a => π.symm ∘ a
      left_inv := fun a => by funext r; simp
      right_inv := fun a => by funext r; simp }
  refine Fintype.sum_equiv e _ _ fun a => ?_
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  simp [e]

lemma realStable_permVars {d n : ℕ} (π : Equiv.Perm (Fin n)) (T : SymTensor d n)
    (hRS : RealStable T) : RealStable (permVars π T) := by
  intro z hz
  rw [evalC_permVars]
  exact hRS (z ∘ π.symm) (fun j => hz (π.symm j))

private lemma sum_occupancy_eq {d n : ℕ} (a : Fin d → Fin n) :
    ∑ j : Fin n, occupancy a j = d := by
  unfold occupancy
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

/-! ## Part 2: Gauss–Lucas and Real-Stability Derivative Preservation -/

private lemma eval_finset_sum {ι : Type*} (w : ℂ) (s : Finset ι) (g : ι → Polynomial ℂ) :
    (∑ i ∈ s, g i).eval w = ∑ i ∈ s, (g i).eval w := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma coeff_finset_sum {ι : Type*} (k : ℕ) (s : Finset ι) (g : ι → Polynomial ℂ) :
    (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

lemma gauss_lucas_uhp (f : Polynomial ℂ) (hdeg : 0 < f.natDegree)
    (hno : ∀ w : ℂ, 0 < w.im → f.eval w ≠ 0) :
    ∀ w : ℂ, 0 < w.im → (Polynomial.derivative f).eval w ≠ 0 := by
  intro w hw hderiv0
  have hsplits : f.Splits := IsAlgClosed.splits f
  have hcard : f.roots.card = f.natDegree := hsplits.natDegree_eq_card_roots.symm
  have hfac : Polynomial.C f.leadingCoeff *
      (f.roots.map fun r => Polynomial.X - Polynomial.C r).prod = f :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hne0 : f ≠ 0 := by intro hf; rw [hf] at hdeg; simp at hdeg
  have hfw : f.eval w ≠ 0 := hno w hw
  have hprod_eval : ∀ s : Multiset ℂ,
      (s.map fun r => Polynomial.X - Polynomial.C r).prod.eval w =
      (s.map fun r => w - r).prod := by
    intro s; induction s using Multiset.induction with
    | empty => simp
    | cons a s ih => simp [ih]
  have hfw_eq : f.eval w = f.leadingCoeff * (f.roots.map fun r => w - r).prod := by
    conv_lhs => rw [← hfac]
    simp [Polynomial.eval_mul, Polynomial.eval_C, hprod_eval]
  have hwr_ne : ∀ r ∈ f.roots, w - r ≠ 0 := by
    intro r hr h0
    have hrew : w = r := sub_eq_zero.mp h0
    have : f.eval r = 0 := (Polynomial.mem_roots hne0).mp hr
    exact hfw (hrew ▸ this)
  have hlog : ∀ s : Multiset ℂ, (∀ r ∈ s, w - r ≠ 0) →
      (Polynomial.derivative (s.map fun r => Polynomial.X - Polynomial.C r).prod).eval w =
      (s.map fun r => (w - r)⁻¹).sum * (s.map fun r => w - r).prod := by
    intro s
    induction s using Multiset.induction with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      have ha : w - a ≠ 0 := hs a (Multiset.mem_cons_self a s)
      have hs' : ∀ r ∈ s, w - r ≠ 0 := fun r hr => hs r (Multiset.mem_cons_of_mem hr)
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.derivative_mul,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
        one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, hprod_eval, ih hs', Multiset.sum_cons]
      have h1 : (w - a) * ((s.map fun r => (w - r)⁻¹).sum * (s.map fun r => w - r).prod) =
          (s.map fun r => (w - r)⁻¹).sum * ((w - a) * (s.map fun r => w - r).prod) := by ring
      have h2 : (w - a)⁻¹ * ((w - a) * (s.map fun r => w - r).prod) =
          (s.map fun r => w - r).prod := by
        rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      calc (s.map fun r => w - r).prod + (w - a) * ((s.map fun r => (w - r)⁻¹).sum * (s.map fun r => w - r).prod)
          = (w - a)⁻¹ * ((w - a) * (s.map fun r => w - r).prod) +
            (s.map fun r => (w - r)⁻¹).sum * ((w - a) * (s.map fun r => w - r).prod) := by rw [h1, h2]
        _ = ((w - a)⁻¹ + (s.map fun r => (w - r)⁻¹).sum) * ((w - a) * (s.map fun r => w - r).prod) := by ring
  have hderiv_eq : (Polynomial.derivative f).eval w =
      (f.roots.map fun r => (w - r)⁻¹).sum * f.eval w := by
    conv_lhs => rw [← hfac]
    rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      hlog f.roots hwr_ne, hfw_eq]
    ring
  have hsum0 : (f.roots.map fun r => (w - r)⁻¹).sum = 0 := by
    have hmul : (f.roots.map fun r => (w - r)⁻¹).sum * f.eval w = 0 := hderiv_eq ▸ hderiv0
    exact (mul_eq_zero.mp hmul).resolve_right hfw
  have him_neg : ∀ r ∈ f.roots, ((w - r)⁻¹).im < 0 := by
    intro r hr
    have hrim : r.im ≤ 0 := by
      by_contra h
      push Not at h
      exact hno r h ((Polynomial.mem_roots hne0).mp hr)
    have hpos_im : 0 < (w - r).im := by simp only [Complex.sub_im]; linarith
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos_im) (Complex.normSq_pos.mpr (hwr_ne r hr))
  have hsum_im : ((f.roots.map fun r => (w - r)⁻¹).sum).im < 0 := by
    have hne_roots : f.roots ≠ 0 := by
      intro h0; rw [h0, Multiset.card_zero] at hcard; omega
    have him_sum : ∀ s : Multiset ℂ, (∀ z ∈ s, z.im < 0) → s ≠ 0 → s.sum.im < 0 := by
      intro s
      induction s using Multiset.induction with
      | empty => intro _ h; exact absurd rfl h
      | cons a s ih =>
        intro hs _
        simp only [Multiset.sum_cons, Complex.add_im]
        have ha : a.im < 0 := hs a (Multiset.mem_cons_self a s)
        by_cases hs0 : s = 0
        · subst hs0; simp [ha]
        · have := ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz)) hs0
          linarith
    refine him_sum (f.roots.map fun r => (w - r)⁻¹) ?_ ?_
    · intro z hz
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hz
      exact him_neg r hr
    · simp [hne_roots]
  rw [hsum0] at hsum_im
  simp at hsum_im

lemma gauss_lucas_uhp_iter (k : ℕ) (f : Polynomial ℂ) (hdeg : k ≤ f.natDegree)
    (hno : ∀ w : ℂ, 0 < w.im → f.eval w ≠ 0) :
    ∀ w : ℂ, 0 < w.im → (Polynomial.derivative^[k] f).eval w ≠ 0 := by
  induction k generalizing f with
  | zero => exact hno
  | succ k ih =>
    have hdeg0 : 0 < f.natDegree := by omega
    have h1 := gauss_lucas_uhp f hdeg0 hno
    have hdeg1 : k ≤ (Polynomial.derivative f).natDegree := by
      have hne0 : f ≠ 0 := by intro h; rw [h] at hdeg0; simp at hdeg0
      have hcoeff : (Polynomial.derivative f).coeff (f.natDegree - 1) ≠ 0 := by
        rw [Polynomial.coeff_derivative, show f.natDegree - 1 + 1 = f.natDegree by omega]
        refine mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hne0) ?_
        norm_cast
      have hge := Polynomial.le_natDegree_of_ne_zero hcoeff
      omega
    simpa only [Function.iterate_succ_apply] using ih (Polynomial.derivative f) hdeg1 h1

lemma realStable_deriv {d n : ℕ} (k : Fin n) (T : SymTensor (d + 1) n)
    (hpos : ∀ a, 0 < T.coeff a) (hRS : RealStable T) :
    RealStable (deriv k T) := by
  intro z hz
  let f : Polynomial ℂ :=
    ∑ a : Fin (d + 1) → Fin n,
      Polynomial.C ((T.coeff a : ℂ) * ∏ r ∈ Finset.univ.filter (fun r => a r ≠ k), z (a r)) *
        Polynomial.X ^ (occupancy a k)
  have hf_eval : ∀ w : ℂ, f.eval w = evalC T (Function.update z k w) := by
    intro w
    rw [eval_finset_sum]
    unfold evalC
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      mul_assoc]
    congr 1
    symm
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r => a r = k), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun r hr => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [Function.update_of_ne hr]
    · have h1 : (∏ r ∈ Finset.univ.filter (fun r => a r = k), Function.update z k w (a r)) =
          ∏ _r ∈ Finset.univ.filter (fun r => a r = k), w := by
        refine Finset.prod_congr rfl fun r hr => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rw [hr, Function.update_self]
      rw [h1, Finset.prod_const, occupancy]
  have hf_deriv : (Polynomial.derivative f).eval (z k) = ((d + 1 : ℕ) : ℂ) * evalC (deriv k T) z := by
    have hderiv_f : Polynomial.derivative f =
        ∑ a : Fin (d + 1) → Fin n,
          Polynomial.C ((T.coeff a : ℂ) * ∏ r ∈ Finset.univ.filter (fun r => a r ≠ k), z (a r)) *
            (Polynomial.C ((occupancy a k : ℕ) : ℂ) * Polynomial.X ^ (occupancy a k - 1)) := by
      simp only [f, map_sum, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
        zero_add, Polynomial.derivative_X_pow]
    rw [hderiv_f, eval_finset_sum]
    have hterm : ∀ a : Fin (d + 1) → Fin n,
        (Polynomial.C ((T.coeff a : ℂ) * ∏ r ∈ Finset.univ.filter (fun r => a r ≠ k), z (a r)) *
          (Polynomial.C ((occupancy a k : ℕ) : ℂ) * Polynomial.X ^ (occupancy a k - 1))).eval (z k) =
        ∑ r : Fin (d + 1), if a r = k then
          (T.coeff a : ℂ) * ∏ s ∈ Finset.univ.erase r, z (a s)
        else 0 := by
      intro a
      simp only [Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      by_cases h0 : occupancy a k = 0
      · rw [h0]; simp only [Nat.cast_zero, zero_mul, mul_zero]
        symm
        apply Finset.sum_eq_zero
        intro r _
        have hne : a r ≠ k := by
          intro h; have : 0 < occupancy a k := Finset.card_pos.mpr ⟨r, by simp [h]⟩; omega
        simp [hne]
      · have hsum_eq : (∑ r : Fin (d + 1), if a r = k then
              (T.coeff a : ℂ) * ∏ s ∈ Finset.univ.erase r, z (a s) else 0) =
            ∑ _r ∈ Finset.univ.filter (fun r => a r = k),
              (T.coeff a : ℂ) * ((∏ s ∈ Finset.univ.filter (fun s => a s ≠ k), z (a s)) *
                (z k) ^ (occupancy a k - 1)) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr rfl fun r hr => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          congr 1
          rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase r) (fun s => a s = k), mul_comm]
          congr 1
          · refine Finset.prod_congr ?_ (fun _ _ => rfl)
            ext s; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
            exact ⟨fun h => h.2, fun h => ⟨fun hsr => h (hsr ▸ hr), h⟩⟩
          · have h2 : (∏ s ∈ (Finset.univ.erase r).filter (fun s => a s = k), z (a s)) =
                ∏ _s ∈ (Finset.univ.filter (fun s => a s = k)).erase r, z k := by
              refine Finset.prod_congr ?_ (fun s hs => by
                simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and] at hs
                rw [hs.2])
              ext s; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]; tauto
            rw [h2, Finset.prod_const, Finset.card_erase_of_mem (by simp [hr])]
            rfl
        rw [hsum_eq, Finset.sum_const, nsmul_eq_mul, occupancy]
        ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hinner : ∀ r : Fin (d + 1),
        (∑ a : Fin (d + 1) → Fin n, if a r = k then
          (T.coeff a : ℂ) * ∏ s ∈ Finset.univ.erase r, z (a s) else 0) =
        evalC (deriv k T) z := by
      intro r
      unfold evalC deriv
      rw [← Finset.sum_filter]
      let e : (Fin d → Fin n) ≃ {a : Fin (d + 1) → Fin n // a r = k} :=
        { toFun := fun b => ⟨Fin.cons k b ∘ Equiv.swap 0 r, by simp⟩
          invFun := fun a => fun i => a.1 ((Equiv.swap 0 r) i.succ)
          left_inv := fun b => by funext i; simp
          right_inv := fun a => by
            apply Subtype.ext; funext s
            by_cases hs : s = r
            · subst hs; simp [a.2]
            · have hne0 : (Equiv.swap (0 : Fin (d + 1)) r) s ≠ 0 := by
                intro h
                have hsr : s = r := (Equiv.swap (0 : Fin (d + 1)) r).injective (by simpa [Equiv.swap_apply_right] using h)
                exact hs hsr
              obtain ⟨i, hi⟩ := Fin.eq_succ_of_ne_zero hne0
              change Fin.cons (α := fun _ => Fin n) k (fun j => a.1 ((Equiv.swap 0 r) j.succ)) ((Equiv.swap 0 r) s) = a.1 s
              rw [hi, Fin.cons_succ, ← hi, Equiv.swap_apply_self] }
      let e2 : (Fin d → Fin n) ≃ {a : Fin (d + 1) → Fin n // a ∈ Finset.univ.filter (fun a => a r = k)} :=
        e.trans (Equiv.subtypeEquivRight (fun a => by simp))
      rw [← Finset.sum_coe_sort (Finset.univ.filter (fun a : Fin (d + 1) → Fin n => a r = k))]
      refine (Fintype.sum_equiv e2 _ _ fun b => ?_).symm
      congr 1
      · exact congrArg (fun v : ℝ => (v : ℂ)) (T.symm (Fin.cons k b) (Equiv.swap 0 r)).symm
      · let g : Fin d → Fin (d + 1) := fun i => (Equiv.swap 0 r) i.succ
        have hg_inj : Function.Injective g := fun i j h =>
          Fin.succ_injective _ ((Equiv.swap 0 r).injective h)
        have hg_img : Finset.univ.image g = Finset.univ.erase r := by
          ext s
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true, g]
          constructor
          · rintro ⟨i, rfl⟩ h
            have hi0 : i.succ = 0 := (Equiv.swap (0 : Fin (d + 1)) r).injective (by simpa [Equiv.swap_apply_left] using h)
            exact Fin.succ_ne_zero i hi0
          · intro hsr
            have hne0 : (Equiv.swap (0 : Fin (d + 1)) r) s ≠ 0 := by
              intro h
              exact hsr ((Equiv.swap (0 : Fin (d + 1)) r).injective (by simpa [Equiv.swap_apply_right] using h))
            obtain ⟨i, hi⟩ := Fin.eq_succ_of_ne_zero hne0
            exact ⟨i, by rw [← hi]; simp⟩
        rw [← hg_img, Finset.prod_image (fun i _ j _ h => hg_inj h)]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [e2, e, g]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdeg : f.natDegree = d + 1 := by
    apply le_antisymm
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
      exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by
        unfold occupancy
        calc (Finset.univ.filter (fun r : Fin (d + 1) => a r = k)).card
            ≤ (Finset.univ : Finset (Fin (d + 1))).card := Finset.card_filter_le _ _
          _ = d + 1 := by simp)
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [coeff_finset_sum]
      have hsingle : ∀ a : Fin (d + 1) → Fin n,
          (Polynomial.C ((T.coeff a : ℂ) * ∏ r ∈ Finset.univ.filter (fun r => a r ≠ k), z (a r)) *
            Polynomial.X ^ occupancy a k).coeff (d + 1) =
          if a = (fun _ => k) then (T.coeff (fun _ => k) : ℂ) else 0 := by
        intro a
        rw [Polynomial.coeff_C_mul_X_pow]
        by_cases ha : a = (fun _ => k)
        · subst ha
          have hocc : occupancy (fun _ : Fin (d + 1) => k) k = d + 1 := by
            unfold occupancy; simp
          have hfilt : (Finset.univ.filter (fun r : Fin (d + 1) => k ≠ k)) = ∅ := by simp
          simp [hocc, hfilt]
        · have hlt : occupancy a k < d + 1 := by
            have hex : ∃ r, a r ≠ k := by
              by_contra hall; push Not at hall; exact ha (funext hall)
            obtain ⟨r₀, hr₀⟩ := hex
            have hss : Finset.univ.filter (fun r : Fin (d + 1) => a r = k) ⊂ Finset.univ := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.subset_univ _, fun heq => ?_⟩
              have : r₀ ∈ Finset.univ.filter (fun r => a r = k) := by rw [heq]; exact Finset.mem_univ r₀
              simp only [Finset.mem_filter] at this; exact hr₀ this.2
            simpa [occupancy] using Finset.card_lt_card hss
          simp [ha, ne_of_gt hlt]
      simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (hpos _))
  have hno : ∀ w : ℂ, 0 < w.im → f.eval w ≠ 0 := by
    intro w hw
    rw [hf_eval]
    refine hRS (Function.update z k w) (fun j => ?_)
    by_cases hj : j = k
    · subst hj; simpa using hw
    · rw [Function.update_of_ne hj]; exact hz j
  have hne := gauss_lucas_uhp f (by omega) hno (z k) (hz k)
  rw [hf_deriv] at hne
  exact right_ne_zero_of_mul hne

/-! ## Part 3: Theorem A — 3-Block Homogeneous Real-Stable Interval-Report CNA -/

lemma realStable3_base_adj_rr2 {k : ℕ} (S : SymTensor (k + 2) 3)
    (hpos : ∀ a, 0 < S.coeff a) (hRS : RealStable S) :
    tensorCountLaw S ![0, 0, k + 2] * tensorCountLaw S ![1, 1, k] ≤
      tensorCountLaw S ![1, 0, k + 1] * tensorCountLaw S ![0, 1, k + 1] := by
  let c : ℕ → ℕ → ℝ := fun u v => tensorCountLaw S ![u, v, k + 2 - u - v]
  let P : ℕ → Polynomial ℂ := fun u =>
    ∑ v ∈ Finset.range (k + 3 - u), Polynomial.C (c u v : ℂ) * Polynomial.X ^ v
  have heval_xy : ∀ x y : ℂ,
      evalC S ![x, y, 1] = ∑ u ∈ Finset.range (k + 3), (P u).eval y * x ^ u := by
    intro x y
    unfold evalC
    have hsum_occ : (∑ a : Fin (k + 2) → Fin 3, (S.coeff a : ℂ) * ∏ r, (![x, y, 1] : Fin 3 → ℂ) (a r)) =
        ∑ u ∈ Finset.range (k + 3), ∑ v ∈ Finset.range (k + 3 - u),
          (c u v : ℂ) * y ^ v * x ^ u := by
      have hterm : ∀ a : Fin (k + 2) → Fin 3,
          (∏ r : Fin (k + 2), (![x, y, 1] : Fin 3 → ℂ) (a r)) =
            y ^ (occupancy a 1) * x ^ (occupancy a 0) := by
        intro a
        have h012 : (Finset.univ : Finset (Fin (k + 2))) =
            Finset.univ.filter (fun r => a r = 0) ∪
            (Finset.univ.filter (fun r => a r = 1) ∪ Finset.univ.filter (fun r => a r = 2)) := by
          ext r; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
          generalize a r = v; fin_cases v <;> simp
        have hd1 : Disjoint (Finset.univ.filter (fun r : Fin (k + 2) => a r = 0))
            (Finset.univ.filter (fun r => a r = 1) ∪ Finset.univ.filter (fun r => a r = 2)) := by
          rw [Finset.disjoint_left]; intro r hr1 hr2
          simp only [Finset.mem_filter, Finset.mem_union] at hr1 hr2
          rcases hr2 with h | h <;> (rw [hr1.2] at h; exact absurd h.2 (by decide))
        have hd2 : Disjoint (Finset.univ.filter (fun r : Fin (k + 2) => a r = 1))
            (Finset.univ.filter (fun r => a r = 2)) := by
          rw [Finset.disjoint_left]; intro r hr1 hr2
          simp only [Finset.mem_filter] at hr1 hr2
          rw [hr1.2] at hr2; exact absurd hr2.2 (by decide)
        conv_lhs => rw [h012]
        rw [Finset.prod_union hd1, Finset.prod_union hd2]
        have hp0 : (∏ r ∈ Finset.univ.filter (fun r => a r = 0), (![x, y, 1] : Fin 3 → ℂ) (a r)) =
            x ^ occupancy a 0 := by
          have : (∏ r ∈ Finset.univ.filter (fun r => a r = 0), (![x, y, 1] : Fin 3 → ℂ) (a r)) =
              ∏ _r ∈ Finset.univ.filter (fun r => a r = 0), x := by
            refine Finset.prod_congr rfl fun r hr => ?_
            simp only [Finset.mem_filter] at hr; simp [hr.2]
          rw [this, Finset.prod_const, occupancy]
        have hp1 : (∏ r ∈ Finset.univ.filter (fun r => a r = 1), (![x, y, 1] : Fin 3 → ℂ) (a r)) =
            y ^ occupancy a 1 := by
          have : (∏ r ∈ Finset.univ.filter (fun r => a r = 1), (![x, y, 1] : Fin 3 → ℂ) (a r)) =
              ∏ _r ∈ Finset.univ.filter (fun r => a r = 1), y := by
            refine Finset.prod_congr rfl fun r hr => ?_
            simp only [Finset.mem_filter] at hr; simp [hr.2]
          rw [this, Finset.prod_const, occupancy]
        have hp2 : (∏ r ∈ Finset.univ.filter (fun r => a r = 2), (![x, y, 1] : Fin 3 → ℂ) (a r)) = 1 := by
          refine Finset.prod_eq_one fun r hr => ?_
          simp only [Finset.mem_filter] at hr; simp [hr.2]
        rw [hp0, hp1, hp2, mul_one, mul_comm]
      simp_rw [hterm]
      have hocc_sum : ∀ a : Fin (k + 2) → Fin 3, occupancy a 0 + occupancy a 1 + occupancy a 2 = k + 2 := by
        intro a
        have h := sum_occupancy_eq a
        simpa [Fin.sum_univ_three, add_assoc] using h
      have hrhs : ∀ u ∈ Finset.range (k + 3), ∀ v ∈ Finset.range (k + 3 - u),
          (c u v : ℂ) * y ^ v * x ^ u =
          ∑ a : Fin (k + 2) → Fin 3,
            if occupancy a 0 = u ∧ occupancy a 1 = v then
              (S.coeff a : ℂ) * (y ^ occupancy a 1 * x ^ occupancy a 0)
            else 0 := by
        intro u hu v hv
        simp only [Finset.mem_range] at hu hv
        simp only [c, tensorCountLaw, Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hiff : occupancy a = ![u, v, k + 2 - u - v] ↔ occupancy a 0 = u ∧ occupancy a 1 = v := by
          constructor
          · intro h; exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
          · rintro ⟨h0, h1⟩
            have htot := hocc_sum a
            funext j; fin_cases j <;> simp [h0, h1]; omega
        by_cases h : occupancy a 0 = u ∧ occupancy a 1 = v
        · rw [if_pos (hiff.mpr h), if_pos h, h.1, h.2]; ring
        · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]; simp
      rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hrhs u hu v hv]
      have hswap : (∑ u ∈ Finset.range (k + 3), ∑ v ∈ Finset.range (k + 3 - u),
            ∑ a : Fin (k + 2) → Fin 3,
              if occupancy a 0 = u ∧ occupancy a 1 = v then
                (S.coeff a : ℂ) * (y ^ occupancy a 1 * x ^ occupancy a 0)
              else 0) =
          ∑ a : Fin (k + 2) → Fin 3, ∑ u ∈ Finset.range (k + 3), ∑ v ∈ Finset.range (k + 3 - u),
            if occupancy a 0 = u ∧ occupancy a 1 = v then
              (S.coeff a : ℂ) * (y ^ occupancy a 1 * x ^ occupancy a 0)
            else 0 := by
        simp_rw [Finset.sum_comm (s := Finset.range (k + 3 - _))]
        rw [Finset.sum_comm]
      rw [hswap]
      refine Finset.sum_congr rfl fun a _ => ?_
      have htot := hocc_sum a
      have hu : occupancy a 0 ∈ Finset.range (k + 3) := Finset.mem_range.mpr (by omega)
      have hv : occupancy a 1 ∈ Finset.range (k + 3 - occupancy a 0) := Finset.mem_range.mpr (by omega)
      symm
      rw [Finset.sum_eq_single (occupancy a 0)
            (fun u _ hne => Finset.sum_eq_zero fun v _ => by simp [Ne.symm hne])
            (fun h => absurd hu h)]
      rw [Finset.sum_eq_single (occupancy a 1)
            (fun v _ hne => by simp [Ne.symm hne])
            (fun h => absurd hv h)]
      simp
    rw [hsum_occ]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [P, eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
  have hc00_pos : 0 < c 0 0 := by
    simp only [c, tensorCountLaw]
    refine Finset.sum_pos' (fun a _ => ?_) ⟨fun _ => 2, Finset.mem_univ _, ?_⟩
    · split_ifs; exact le_of_lt (hpos a); exact le_refl 0
    · have hocc : occupancy (fun _ : Fin (k + 2) => (2 : Fin 3)) = ![0, 0, k + 2 - 0 - 0] := by
        funext j; fin_cases j <;> simp [occupancy]
      rw [if_pos hocc]; exact hpos _
  have hP0_bound : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ‖(P 0).eval (Complex.I * ε) - ((c 0 0 : ℂ) + (c 0 1 : ℂ) * (Complex.I * ε))‖ ≤ M₀ * ε ^ 2 := by
    let M₀ : ℝ := ∑ v ∈ Finset.range (k + 3), if 2 ≤ v then |c 0 v| else 0
    refine ⟨M₀, Finset.sum_nonneg fun v _ => by split_ifs <;> positivity, fun ε hε hε1 => ?_⟩
    have hP0_eq : (P 0).eval (Complex.I * ε) - ((c 0 0 : ℂ) + (c 0 1 : ℂ) * (Complex.I * ε)) =
        ∑ v ∈ Finset.range (k + 3), if 2 ≤ v then (c 0 v : ℂ) * (Complex.I * ε) ^ v else 0 := by
      simp only [P, Nat.sub_zero, eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hshift : (∑ v ∈ Finset.range (k + 1), (c 0 (v + 1 + 1) : ℂ) * (Complex.I * ε) ^ (v + 1 + 1)) =
          ∑ v ∈ Finset.range (k + 3), if 2 ≤ v then (c 0 v : ℂ) * (Complex.I * ε) ^ v else 0 := by
        conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.not_le_of_lt (show 0 < 2 by omega), Nat.not_le_of_lt (show 1 < 2 by omega),
          ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun v _ => by rw [if_pos (by omega)]
      rw [← hshift]; simp [pow_zero, pow_one]; ring
    rw [hP0_eq]
    calc ‖∑ v ∈ Finset.range (k + 3), if 2 ≤ v then (c 0 v : ℂ) * (Complex.I * ε) ^ v else 0‖
        ≤ ∑ v ∈ Finset.range (k + 3), ‖if 2 ≤ v then (c 0 v : ℂ) * (Complex.I * ε) ^ v else 0‖ :=
          norm_sum_le _ _
      _ ≤ ∑ v ∈ Finset.range (k + 3), (if 2 ≤ v then |c 0 v| else 0) * ε ^ 2 := by
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs with hv
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul,
              Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (le_of_lt hε) hε1 hv) (abs_nonneg _)
          · simp
      _ = M₀ * ε ^ 2 := by rw [← Finset.sum_mul]
  have hP1_bound : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ‖(P 1).eval (Complex.I * ε) - ((c 1 0 : ℂ) + (c 1 1 : ℂ) * (Complex.I * ε))‖ ≤ M₁ * ε ^ 2 := by
    let M₁ : ℝ := ∑ v ∈ Finset.range (k + 2), if 2 ≤ v then |c 1 v| else 0
    refine ⟨M₁, Finset.sum_nonneg fun v _ => by split_ifs <;> positivity, fun ε hε hε1 => ?_⟩
    have hP1_eq : (P 1).eval (Complex.I * ε) - ((c 1 0 : ℂ) + (c 1 1 : ℂ) * (Complex.I * ε)) =
        ∑ v ∈ Finset.range (k + 2), if 2 ≤ v then (c 1 v : ℂ) * (Complex.I * ε) ^ v else 0 := by
      simp only [P, show k + 3 - 1 = k + 2 by omega, eval_finset_sum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hshift : (∑ v ∈ Finset.range k, (c 1 (v + 1 + 1) : ℂ) * (Complex.I * ε) ^ (v + 1 + 1)) =
          ∑ v ∈ Finset.range (k + 2), if 2 ≤ v then (c 1 v : ℂ) * (Complex.I * ε) ^ v else 0 := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp
      rw [← hshift]; simp [pow_zero, pow_one]; ring
    rw [hP1_eq]
    calc ‖∑ v ∈ Finset.range (k + 2), if 2 ≤ v then (c 1 v : ℂ) * (Complex.I * ε) ^ v else 0‖
        ≤ ∑ v ∈ Finset.range (k + 2), ‖if 2 ≤ v then (c 1 v : ℂ) * (Complex.I * ε) ^ v else 0‖ :=
          norm_sum_le _ _
      _ ≤ ∑ v ∈ Finset.range (k + 2), (if 2 ≤ v then |c 1 v| else 0) * ε ^ 2 := by
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs with hv
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul,
              Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (le_of_lt hε) hε1 hv) (abs_nonneg _)
          · simp
      _ = M₁ * ε ^ 2 := by rw [← Finset.sum_mul]
  obtain ⟨M₀, hM₀, hB0⟩ := hP0_bound
  obtain ⟨M₁, hM₁, hB1⟩ := hP1_bound
  have him_le : ∀ y : ℂ, 0 < y.im → (P 0).eval y ≠ 0 →
      ((P 1).eval y * starRingEnd ℂ ((P 0).eval y)).im ≤ 0 := by
    intro y hy hP0y
    let g : Polynomial ℂ :=
      ∑ u ∈ Finset.range (k + 3),
        Polynomial.C ((-1 : ℂ) ^ u * (P u).eval y) * Polynomial.X ^ (k + 2 - u)
    have hg_eval : ∀ x : ℂ, x ≠ 0 → g.eval x = x ^ (k + 2) * evalC S ![-x⁻¹, y, 1] := by
      intro x hx
      rw [eval_finset_sum, heval_xy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      simp only [Finset.mem_range] at hu
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hpow : x ^ (k + 2) * (-x⁻¹) ^ u = (-1 : ℂ) ^ u * x ^ (k + 2 - u) := by
        rw [show (-x⁻¹ : ℂ) = (-1 : ℂ) * x⁻¹ by ring, mul_pow, ← mul_assoc,
          mul_comm (x ^ (k + 2)), mul_assoc]
        congr 1
        rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero u hx), ← pow_add,
          Nat.sub_add_cancel (by omega)]
      calc (-1 : ℂ) ^ u * (P u).eval y * x ^ (k + 2 - u)
          = (P u).eval y * ((-1 : ℂ) ^ u * x ^ (k + 2 - u)) := by ring
        _ = (P u).eval y * (x ^ (k + 2) * (-x⁻¹) ^ u) := by rw [← hpow]
        _ = x ^ (k + 2) * ((P u).eval y * (-x⁻¹) ^ u) := by ring
    have hg_no : ∀ x : ℂ, 0 < x.im → g.eval x ≠ 0 := by
      intro x hx
      have hx0 : x ≠ 0 := by intro h; rw [h] at hx; simp at hx
      rw [hg_eval x hx0]
      refine mul_ne_zero (pow_ne_zero _ hx0) ?_
      have hneg_inv_im : 0 < (-x⁻¹).im := by
        rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
        exact div_pos hx (Complex.normSq_pos.mpr hx0)
      let B : ℝ := max (|(-x⁻¹).re| + 1) (|y.re| + 1)
      let m : ℝ := min (-x⁻¹).im y.im
      have hm : 0 < m := lt_min hneg_inv_im hy
      have hB : 0 < B := lt_of_lt_of_le (by positivity) (le_max_left _ _)
      let δ : ℝ := m / (2 * B)
      have hδ : 0 < δ := div_pos hm (by positivity)
      let w : ℂ := ⟨1, δ⟩
      have hhom : evalC S ![-x⁻¹ * w, y * w, 1 * w] = w ^ (k + 2) * evalC S ![-x⁻¹, y, 1] := by
        unfold evalC
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hprod : (∏ r : Fin (k + 2), (![-x⁻¹ * w, y * w, 1 * w] : Fin 3 → ℂ) (a r)) =
            w ^ (k + 2) * ∏ r : Fin (k + 2), (![-x⁻¹, y, 1] : Fin 3 → ℂ) (a r) := by
          have : (∏ r : Fin (k + 2), (![-x⁻¹ * w, y * w, 1 * w] : Fin 3 → ℂ) (a r)) =
              ∏ r : Fin (k + 2), ((![-x⁻¹, y, 1] : Fin 3 → ℂ) (a r) * w) := by
            refine Finset.prod_congr rfl fun r _ => ?_
            generalize a r = v; fin_cases v <;> simp
          rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
        rw [hprod]; ring
      have hRS_w : evalC S ![-x⁻¹ * w, y * w, 1 * w] ≠ 0 := by
        refine hRS ![-x⁻¹ * w, y * w, 1 * w] (fun j => ?_)
        fin_cases j
        · change 0 < (-x⁻¹ * w).im
          rw [Complex.mul_im]
          have h1 : |(-x⁻¹).re| ≤ B := le_trans (by linarith) (le_max_left _ _)
          have h2 : (-x⁻¹).re * δ ≥ -(|(-x⁻¹).re| * δ) := by nlinarith [neg_abs_le (-x⁻¹).re]
          have h3 : |(-x⁻¹).re| * δ ≤ B * δ := mul_le_mul_of_nonneg_right h1 (le_of_lt hδ)
          have h4 : B * δ = m / 2 := by dsimp [δ]; field_simp [ne_of_gt hB]
          have h5 : m ≤ (-x⁻¹).im := min_le_left _ _
          simp only [w, mul_one]; linarith
        · change 0 < (y * w).im
          rw [Complex.mul_im]
          have h1 : |y.re| ≤ B := le_trans (by linarith) (le_max_right _ _)
          have h2 : y.re * δ ≥ -(|y.re| * δ) := by nlinarith [neg_abs_le y.re]
          have h3 : |y.re| * δ ≤ B * δ := mul_le_mul_of_nonneg_right h1 (le_of_lt hδ)
          have h4 : B * δ = m / 2 := by dsimp [δ]; field_simp [ne_of_gt hB]
          have h5 : m ≤ y.im := min_le_right _ _
          simp only [w, mul_one]; linarith
        · change 0 < (1 * w).im
          simp [w, hδ]
      rw [hhom] at hRS_w
      exact right_ne_zero_of_mul hRS_w
    have hg_deg : g.natDegree = k + 2 := by
      apply le_antisymm
      · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun u _ =>
          le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (Nat.sub_le _ _)
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [coeff_finset_sum]
        rw [Finset.sum_eq_single 0]
        · simp [Polynomial.coeff_C_mul_X_pow, hP0y]
        · intro u hu hne
          simp only [Finset.mem_range] at hu
          rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    have hiter_C_X : ∀ (m : ℕ) (a : ℂ) (n : ℕ),
        Polynomial.derivative^[m] (Polynomial.C a * Polynomial.X ^ n) =
        Polynomial.C (a * (Nat.descFactorial n m : ℂ)) * Polynomial.X ^ (n - m) := by
      intro m
      induction m with
      | zero => intro a n; simp
      | succ m ih =>
        intro a n
        rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul,
          Polynomial.derivative_X_pow]
        ext j
        by_cases hnm : n < m
        · have hdf1 : Nat.descFactorial n m = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hnm
          have hdf2 : Nat.descFactorial n (m + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          simp [hdf1, hdf2]
        · rw [Nat.descFactorial_succ]
          push_cast
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow]
          rw [show n - m - 1 = n - (m + 1) by omega]
          split_ifs <;> ring
    have hiter_sum : ∀ (m : ℕ) (s : Finset ℕ) (F : ℕ → Polynomial ℂ),
        Polynomial.derivative^[m] (∑ u ∈ s, F u) = ∑ u ∈ s, Polynomial.derivative^[m] (F u) := by
      intro m s F
      induction m with
      | zero => simp
      | succ m ih =>
        simp only [Function.iterate_succ_apply', ih, map_sum]
    have hg_iter : Polynomial.derivative^[k + 1] g =
        Polynomial.C (((k + 2).factorial : ℂ) * (P 0).eval y) * Polynomial.X -
        Polynomial.C (((k + 1).factorial : ℂ) * (P 1).eval y) := by
      simp only [g, hiter_sum, hiter_C_X]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hrest : (∑ u ∈ Finset.range (k + 1),
          Polynomial.C ((-1 : ℂ) ^ (u + 1 + 1) * (P (u + 1 + 1)).eval y *
            (Nat.descFactorial (k + 2 - (u + 1 + 1)) (k + 1) : ℂ)) *
          Polynomial.X ^ (k + 2 - (u + 1 + 1) - (k + 1))) = 0 := by
        refine Finset.sum_eq_zero fun u _ => ?_
        have hdf : Nat.descFactorial (k + 2 - (u + 1 + 1)) (k + 1) = 0 :=
          Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        simp [hdf]
      rw [hrest, zero_add]
      have hd0 : Nat.descFactorial (k + 2) (k + 1) = (k + 2).factorial := by
        have hch : (k + 2).choose (k + 1) = k + 2 := by
          rw [← Nat.choose_symm (by omega : k + 1 ≤ k + 2), show k + 2 - (k + 1) = 1 by omega,
            Nat.choose_one_right]
        rw [Nat.descFactorial_eq_factorial_mul_choose, hch, mul_comm, ← Nat.factorial_succ]
      have hd1 : Nat.descFactorial (k + 1) (k + 1) = (k + 1).factorial :=
        Nat.descFactorial_self (k + 1)
      have h1_eq : k + 2 - (k + 1) = 1 := by omega
      have h2_eq : k + 2 - 1 = k + 1 := by omega
      simp only [zero_add, Nat.sub_zero, pow_zero, one_mul, pow_one, h1_eq, h2_eq,
        Nat.sub_self, hd0, hd1, mul_one]
      have hneg : Polynomial.C ((-1 : ℂ) * (P 1).eval y * ((k + 1).factorial : ℂ)) =
          -Polynomial.C (((k + 1).factorial : ℂ) * (P 1).eval y) := by
        rw [← map_neg]; congr 1; ring
      have hpos_t : Polynomial.C ((P 0).eval y * ((k + 2).factorial : ℂ)) =
          Polynomial.C (((k + 2).factorial : ℂ) * (P 0).eval y) := by congr 1; ring
      rw [hneg, hpos_t]; ring
    have hno_iter := gauss_lucas_uhp_iter (k + 1) g (by omega) hg_no
    let x0 : ℂ := (P 1).eval y / (((k + 2 : ℕ) : ℂ) * (P 0).eval y)
    have hx0_root : (Polynomial.derivative^[k + 1] g).eval x0 = 0 := by
      rw [hg_iter]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, x0]
      have hfac : ((k + 2).factorial : ℂ) = ((k + 2 : ℕ) : ℂ) * ((k + 1).factorial : ℂ) := by
        have hnat : (k + 2).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
        exact_mod_cast hnat
      have hden : ((k + 2 : ℕ) : ℂ) * (P 0).eval y ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hP0y
      rw [hfac]
      calc ((k + 2 : ℕ) : ℂ) * ((k + 1).factorial : ℂ) * (P 0).eval y *
              ((P 1).eval y / (((k + 2 : ℕ) : ℂ) * (P 0).eval y)) -
            ((k + 1).factorial : ℂ) * (P 1).eval y
          = ((k + 1).factorial : ℂ) * (P 1).eval y *
              ((((k + 2 : ℕ) : ℂ) * (P 0).eval y) / (((k + 2 : ℕ) : ℂ) * (P 0).eval y)) -
            ((k + 1).factorial : ℂ) * (P 1).eval y := by ring
        _ = 0 := by rw [div_self hden, mul_one, sub_self]
    have hx0_im : x0.im ≤ 0 := by
      by_contra h
      push Not at h
      exact hno_iter x0 h hx0_root
    have hnorm : 0 < Complex.normSq (((k + 2 : ℕ) : ℂ) * (P 0).eval y) :=
      Complex.normSq_pos.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hP0y)
    have hx0_im_eq : x0.im =
        ((k + 2 : ℕ) : ℝ) * ((P 1).eval y * starRingEnd ℂ ((P 0).eval y)).im /
          Complex.normSq (((k + 2 : ℕ) : ℂ) * (P 0).eval y) := by
      dsimp only [x0]
      rw [Complex.div_im]
      have hconj : ((P 1).eval y * starRingEnd ℂ ((P 0).eval y)).im =
          ((P 1).eval y).im * ((P 0).eval y).re - ((P 1).eval y).re * ((P 0).eval y).im := by
        simp [Complex.mul_im]; ring
      rw [hconj]
      simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
        zero_mul, sub_zero, add_zero]
      ring
    rw [hx0_im_eq, div_le_iff₀ hnorm, zero_mul] at hx0_im
    nlinarith [show (0 : ℝ) < ((k + 2 : ℕ) : ℝ) by positivity]
  by_contra hlt
  push Not at hlt
  let Δ : ℝ := c 0 0 * c 1 1 - c 1 0 * c 0 1
  have hΔ : 0 < Δ := by
    have hc00 : c 0 0 = tensorCountLaw S ![0, 0, k + 2] := by simp [c]
    have hc11 : c 1 1 = tensorCountLaw S ![1, 1, k] := by simp [c]
    have hc10 : c 1 0 = tensorCountLaw S ![1, 0, k + 1] := by simp [c]
    have hc01 : c 0 1 = tensorCountLaw S ![0, 1, k + 1] := by simp [c]
    dsimp [Δ]; rw [hc00, hc11, hc10, hc01]; linarith
  let C : ℝ := |c 0 0| + |c 0 1| + |c 1 0| + |c 1 1| + M₀ + M₁ + 1
  let ε : ℝ := min 1 (min (c 0 0 / (2 * (|c 0 1| + M₀ + 1))) (Δ / (2 * (C * (M₀ + M₁ + 1) + M₀ * M₁ + 1))))
  have hε_pos : 0 < ε := by
    dsimp [ε]
    refine lt_min zero_lt_one (lt_min (div_pos hc00_pos (by positivity)) (div_pos hΔ (by positivity)))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_le_p0 : ε ≤ c 0 0 / (2 * (|c 0 1| + M₀ + 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_le_err : ε ≤ Δ / (2 * (C * (M₀ + M₁ + 1) + M₀ * M₁ + 1)) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  let r0 : ℂ := (P 0).eval (Complex.I * ε) - ((c 0 0 : ℂ) + (c 0 1 : ℂ) * (Complex.I * ε))
  let r1 : ℂ := (P 1).eval (Complex.I * ε) - ((c 1 0 : ℂ) + (c 1 1 : ℂ) * (Complex.I * ε))
  have hr0 : ‖r0‖ ≤ M₀ * ε ^ 2 := hB0 ε hε_pos hε_le1
  have hr1 : ‖r1‖ ≤ M₁ * ε ^ 2 := hB1 ε hε_pos hε_le1
  have hP0_ne : (P 0).eval (Complex.I * ε) ≠ 0 := by
    intro h0
    have heq : (c 0 0 : ℂ) = -(r0 + (c 0 1 : ℂ) * (Complex.I * ε)) := by
      dsimp [r0] at *; rw [h0]; ring
    have hnorm_c00 : c 0 0 ≤ ‖r0‖ + |c 0 1| * ε := by
      calc c 0 0 = ‖(c 0 0 : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc00_pos]
        _ = ‖r0 + (c 0 1 : ℂ) * (Complex.I * ε)‖ := by rw [heq, norm_neg]
        _ ≤ ‖r0‖ + ‖(c 0 1 : ℂ) * (Complex.I * ε)‖ := norm_add_le _ _
        _ = ‖r0‖ + |c 0 1| * ε := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I,
              one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos]
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    have hbound : ‖r0‖ + |c 0 1| * ε ≤ (|c 0 1| + M₀ + 1) * ε := by nlinarith
    have hstrict : (|c 0 1| + M₀ + 1) * ε ≤ c 0 0 / 2 := by
      have hden : (0 : ℝ) < 2 * (|c 0 1| + M₀ + 1) := by positivity
      have := (le_div_iff₀ hden).mp hε_le_p0
      linarith
    linarith
  have hy_im : 0 < (Complex.I * (ε : ℂ)).im := by simp [hε_pos]
  have him := him_le (Complex.I * ε) hy_im hP0_ne
  let a0 : ℂ := (c 0 0 : ℂ) + (c 0 1 : ℂ) * (Complex.I * ε)
  let a1 : ℂ := (c 1 0 : ℂ) + (c 1 1 : ℂ) * (Complex.I * ε)
  have hprod_eq : (P 1).eval (Complex.I * ε) * starRingEnd ℂ ((P 0).eval (Complex.I * ε)) =
      a1 * starRingEnd ℂ a0 + (a1 * starRingEnd ℂ r0 + r1 * starRingEnd ℂ a0 + r1 * starRingEnd ℂ r0) := by
    have hp0 : (P 0).eval (Complex.I * ε) = a0 + r0 := by dsimp [a0, r0]; ring
    have hp1 : (P 1).eval (Complex.I * ε) = a1 + r1 := by dsimp [a1, r1]; ring
    rw [hp0, hp1, map_add]; ring
  have hmain_im : (a1 * starRingEnd ℂ a0).im = ε * Δ := by
    dsimp [a0, a1, Δ]
    simp [Complex.mul_im, Complex.add_re, Complex.add_im]
    ring
  have ha0_norm : ‖a0‖ ≤ C := by
    calc ‖a0‖ ≤ ‖(c 0 0 : ℂ)‖ + ‖(c 0 1 : ℂ) * (Complex.I * ε)‖ := norm_add_le _ _
      _ = |c 0 0| + |c 0 1| * ε := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos]
      _ ≤ |c 0 0| + |c 0 1| := by nlinarith [abs_nonneg (c 0 1)]
      _ ≤ C := by dsimp [C]; linarith [abs_nonneg (c 1 0), abs_nonneg (c 1 1)]
  have ha1_norm : ‖a1‖ ≤ C := by
    calc ‖a1‖ ≤ ‖(c 1 0 : ℂ)‖ + ‖(c 1 1 : ℂ) * (Complex.I * ε)‖ := norm_add_le _ _
      _ = |c 1 0| + |c 1 1| * ε := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos]
      _ ≤ |c 1 0| + |c 1 1| := by nlinarith [abs_nonneg (c 1 1)]
      _ ≤ C := by dsimp [C]; linarith [abs_nonneg (c 0 0), abs_nonneg (c 0 1)]
  let err : ℂ := a1 * starRingEnd ℂ r0 + r1 * starRingEnd ℂ a0 + r1 * starRingEnd ℂ r0
  have hC_nn : 0 ≤ C := by positivity
  have herr_norm : ‖err‖ ≤ (C * (M₀ + M₁ + 1) + M₀ * M₁ + 1) * ε ^ 2 := by
    have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith
    have hε4 : ε ^ 4 ≤ ε ^ 2 := by
      have : ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
      rw [this]; exact mul_le_of_le_one_right (sq_nonneg ε) hε2_le1
    have h1 : ‖a1‖ * ‖r0‖ ≤ C * (M₀ * ε ^ 2) :=
      mul_le_mul ha1_norm hr0 (norm_nonneg _) hC_nn
    have h2 : ‖r1‖ * ‖a0‖ ≤ (M₁ * ε ^ 2) * C :=
      mul_le_mul hr1 ha0_norm (norm_nonneg _) (mul_nonneg hM₁ (sq_nonneg ε))
    have h3 : ‖r1‖ * ‖r0‖ ≤ (M₁ * ε ^ 2) * (M₀ * ε ^ 2) :=
      mul_le_mul hr1 hr0 (norm_nonneg _) (mul_nonneg hM₁ (sq_nonneg ε))
    have h4 : (M₁ * ε ^ 2) * (M₀ * ε ^ 2) ≤ (M₀ * M₁) * ε ^ 2 := by
      have heq : (M₁ * ε ^ 2) * (M₀ * ε ^ 2) = (M₀ * M₁) * ε ^ 4 := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_left hε4 (mul_nonneg hM₀ hM₁)
    have htri : ‖err‖ ≤ ‖a1‖ * ‖r0‖ + ‖r1‖ * ‖a0‖ + ‖r1‖ * ‖r0‖ := by
      have h12 : ‖a1 * starRingEnd ℂ r0 + r1 * starRingEnd ℂ a0‖ ≤
          ‖a1 * starRingEnd ℂ r0‖ + ‖r1 * starRingEnd ℂ a0‖ := norm_add_le _ _
      have h123 : ‖err‖ ≤ ‖a1 * starRingEnd ℂ r0 + r1 * starRingEnd ℂ a0‖ + ‖r1 * starRingEnd ℂ r0‖ :=
        norm_add_le _ _
      simp only [norm_mul, RingHomIsometric.norm_map] at h12 h123
      linarith
    have hsum : C * (M₀ * ε ^ 2) + (M₁ * ε ^ 2) * C + (M₀ * M₁) * ε ^ 2 ≤
        (C * (M₀ + M₁ + 1) + M₀ * M₁ + 1) * ε ^ 2 := by
      have : (C * (M₀ + M₁ + 1) + M₀ * M₁ + 1) * ε ^ 2 -
          (C * (M₀ * ε ^ 2) + (M₁ * ε ^ 2) * C + (M₀ * M₁) * ε ^ 2) = (C + 1) * ε ^ 2 := by ring
      have hpos_diff : 0 ≤ (C + 1) * ε ^ 2 := mul_nonneg (by linarith) (sq_nonneg ε)
      linarith
    linarith
  have herr_im : |err.im| ≤ (C * (M₀ + M₁ + 1) + M₀ * M₁ + 1) * ε ^ 2 :=
    le_trans (Complex.abs_im_le_norm err) herr_norm
  have hstrict_err : (C * (M₀ + M₁ + 1) + M₀ * M₁ + 1) * ε ^ 2 ≤ ε * (Δ / 2) := by
    have hKpos : 0 < C * (M₀ + M₁ + 1) + M₀ * M₁ + 1 := by positivity
    have hden : (0 : ℝ) < 2 * (C * (M₀ + M₁ + 1) + M₀ * M₁ + 1) := by positivity
    have h1 := (le_div_iff₀ hden).mp hε_le_err
    have h2 : (C * (M₀ + M₁ + 1) + M₀ * M₁ + 1) * ε ≤ Δ / 2 := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hε_pos)
    have h4 : ε * ((C * (M₀ + M₁ + 1) + M₀ * M₁ + 1) * ε) =
        (C * (M₀ + M₁ + 1) + M₀ * M₁ + 1) * ε ^ 2 := by ring
    linarith
  have hprod_eq' : (P 1).eval (Complex.I * ε) * starRingEnd ℂ ((P 0).eval (Complex.I * ε)) =
      a1 * starRingEnd ℂ a0 + err := hprod_eq
  rw [hprod_eq', Complex.add_im, hmain_im] at him
  have : -err.im ≤ |err.im| := neg_le_abs err.im
  nlinarith

lemma realStable3_adj_rr2 {d : ℕ} (T : SymTensor d 3)
    (hpos : ∀ a, 0 < T.coeff a) (hRS : RealStable T)
    (i j k : ℕ) (hsum : i + j + (k + 2) = d) :
    tensorCountLaw T ![i, j, k + 2] * tensorCountLaw T ![i + 1, j + 1, k] ≤
      tensorCountLaw T ![i + 1, j, k + 1] * tensorCountLaw T ![i, j + 1, k + 1] := by
  induction i generalizing d T with
  | zero =>
    induction j generalizing d T with
    | zero =>
      subst hsum
      simpa using realStable3_base_adj_rr2 T hpos hRS
    | succ j ihj =>
      have hd : d = (j + (k + 2)) + 1 := by omega
      subst hd
      have hpos' : ∀ a, 0 < (deriv 1 T).coeff a := fun a => hpos _
      have hRS' : RealStable (deriv 1 T) := realStable_deriv 1 T hpos hRS
      have hih := ihj (deriv 1 T) hpos' hRS' (by omega)
      have hrel : ∀ (a b c : ℕ),
          ((b + 1 : ℕ) : ℝ) * tensorCountLaw T ![a, b + 1, c] =
          ((j + (k + 2) + 1 : ℕ) : ℝ) * tensorCountLaw (deriv 1 T) ![a, b, c] := by
        intro a b c
        unfold tensorCountLaw deriv
        have hlhs : ((b + 1 : ℕ) : ℝ) * (∑ f : Fin (j + (k + 2) + 1) → Fin 3,
              if occupancy f = ![a, b + 1, c] then T.coeff f else 0) =
            ∑ r : Fin (j + (k + 2) + 1), ∑ f : Fin (j + (k + 2) + 1) → Fin 3,
              if occupancy f = ![a, b + 1, c] ∧ f r = 1 then T.coeff f else 0 := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          by_cases hf : occupancy f = ![a, b + 1, c]
          · simp only [hf, true_and, ↓reduceIte]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hcard : (Finset.univ.filter (fun r => f r = 1)).card = b + 1 := by
              simpa [occupancy] using congrFun hf 1
            rw [hcard]
          · simp [hf]
        rw [hlhs]
        have hinner : ∀ r : Fin (j + (k + 2) + 1),
            (∑ f : Fin (j + (k + 2) + 1) → Fin 3,
              if occupancy f = ![a, b + 1, c] ∧ f r = 1 then T.coeff f else 0) =
            ∑ g : Fin (j + (k + 2)) → Fin 3,
              if occupancy g = ![a, b, c] then T.coeff (Fin.cons 1 g) else 0 := by
          intro r
          let e : (Fin (j + (k + 2)) → Fin 3) ≃ {f : Fin (j + (k + 2) + 1) → Fin 3 // f r = 1} :=
            { toFun := fun g => ⟨Fin.cons 1 g ∘ Equiv.swap 0 r, by simp⟩
              invFun := fun f => fun idx => f.1 ((Equiv.swap 0 r) idx.succ)
              left_inv := fun g => by funext idx; simp
              right_inv := fun f => by
                apply Subtype.ext; funext s
                by_cases hs : s = r
                · subst hs; simp [f.2]
                · have hne0 : (Equiv.swap (0 : Fin (j + (k + 2) + 1)) r) s ≠ 0 := by
                    intro h; exact hs ((Equiv.swap (0 : Fin (j + (k + 2) + 1)) r).injective (by simpa [Equiv.swap_apply_right] using h))
                  obtain ⟨idx, hidx⟩ := Fin.eq_succ_of_ne_zero hne0
                  change Fin.cons (α := fun _ => Fin 3) 1 (fun i => f.1 ((Equiv.swap 0 r) i.succ)) ((Equiv.swap 0 r) s) = f.1 s
                  rw [hidx, Fin.cons_succ, ← hidx, Equiv.swap_apply_self] }
          let e2 : (Fin (j + (k + 2)) → Fin 3) ≃
              {f : Fin (j + (k + 2) + 1) → Fin 3 // f ∈ Finset.univ.filter (fun f => f r = 1)} :=
            e.trans (Equiv.subtypeEquivRight (fun f => by simp))
          rw [show (∑ f : Fin (j + (k + 2) + 1) → Fin 3,
                if occupancy f = ![a, b + 1, c] ∧ f r = 1 then T.coeff f else 0) =
              ∑ f ∈ Finset.univ.filter (fun f : Fin (j + (k + 2) + 1) → Fin 3 => f r = 1),
                if occupancy f = ![a, b + 1, c] then T.coeff f else 0 by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun f _ => by by_cases h : f r = 1 <;> simp [h]]
          rw [← Finset.sum_coe_sort (Finset.univ.filter (fun f : Fin (j + (k + 2) + 1) → Fin 3 => f r = 1))]
          refine (Fintype.sum_equiv e2 _ _ fun g => ?_).symm
          have hocc : occupancy (Fin.cons 1 g ∘ Equiv.swap 0 r) = ![a, b + 1, c] ↔
              occupancy g = ![a, b, c] := by
            have hperm : ∀ z : Fin 3, occupancy (Fin.cons 1 g ∘ Equiv.swap 0 r) z =
                (if (1 : Fin 3) = z then 1 else 0) + occupancy g z := by
              intro z
              have h1 : occupancy (Fin.cons 1 g ∘ Equiv.swap 0 r) z = occupancy (Fin.cons 1 g) z := by
                unfold occupancy
                refine Finset.card_bij (fun s _ => Equiv.swap 0 r s)
                  (fun s hs => by simpa using hs) (fun _ _ _ _ h => (Equiv.swap 0 r).injective h)
                  (fun s hs => ⟨Equiv.swap 0 r s, by simpa using hs, by simp⟩)
              rw [h1]
              unfold occupancy
              have hsum1 : (Finset.univ.filter (fun s : Fin (j + (k + 2) + 1) => Fin.cons (α := fun _ => Fin 3) 1 g s = z)).card =
                  ∑ s : Fin (j + (k + 2) + 1), if Fin.cons (α := fun _ => Fin 3) 1 g s = z then 1 else 0 := by
                rw [Finset.sum_boole]; simp
              have hsum2 : (Finset.univ.filter (fun s : Fin (j + (k + 2)) => g s = z)).card =
                  ∑ s : Fin (j + (k + 2)), if g s = z then 1 else 0 := by
                rw [Finset.sum_boole]; simp
              rw [hsum1, hsum2, Fin.sum_univ_succ]; simp
            constructor
            · intro h; funext z
              have hz := congrFun h z; rw [hperm z] at hz
              fin_cases z <;> (simp at hz ⊢; omega)
            · intro h; funext z
              rw [hperm z, h]; fin_cases z <;> simp [add_comm]
          simp only [e2, e, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.subtypeEquivRight_apply, hocc, T.symm]
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 := hrel 0 j (k + 2)
      have h2 := hrel 1 (j + 1) k
      have h3 := hrel 1 j (k + 1)
      have h4 := hrel 0 (j + 1) (k + 1)
      have hpos_j1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hpos_j2 : (0 : ℝ) < ((j + 1 + 1 : ℕ) : ℝ) := by positivity
      have hmul : (((j + 1 : ℕ) : ℝ) * ((j + 1 + 1 : ℕ) : ℝ)) *
            (tensorCountLaw T ![0, j + 1, k + 2] * tensorCountLaw T ![1, j + 1 + 1, k]) ≤
          (((j + 1 : ℕ) : ℝ) * ((j + 1 + 1 : ℕ) : ℝ)) *
            (tensorCountLaw T ![1, j + 1, k + 1] * tensorCountLaw T ![0, j + 1 + 1, k + 1]) := by
        calc (((j + 1 : ℕ) : ℝ) * ((j + 1 + 1 : ℕ) : ℝ)) *
              (tensorCountLaw T ![0, j + 1, k + 2] * tensorCountLaw T ![1, j + 1 + 1, k])
            = (((j + 1 : ℕ) : ℝ) * tensorCountLaw T ![0, j + 1, k + 2]) *
              (((j + 1 + 1 : ℕ) : ℝ) * tensorCountLaw T ![1, j + 1 + 1, k]) := by ring
          _ = (((j + (k + 2) + 1 : ℕ) : ℝ) ^ 2) *
              (tensorCountLaw (deriv 1 T) ![0, j, k + 2] *
               tensorCountLaw (deriv 1 T) ![1, j + 1, k]) := by rw [h1, h2]; ring
          _ ≤ (((j + (k + 2) + 1 : ℕ) : ℝ) ^ 2) *
              (tensorCountLaw (deriv 1 T) ![1, j, k + 1] *
               tensorCountLaw (deriv 1 T) ![0, j + 1, k + 1]) :=
              mul_le_mul_of_nonneg_left hih (sq_nonneg _)
          _ = (((j + 1 : ℕ) : ℝ) * tensorCountLaw T ![1, j + 1, k + 1]) *
              (((j + 1 + 1 : ℕ) : ℝ) * tensorCountLaw T ![0, j + 1 + 1, k + 1]) := by rw [h3, h4]; ring
          _ = (((j + 1 : ℕ) : ℝ) * ((j + 1 + 1 : ℕ) : ℝ)) *
              (tensorCountLaw T ![1, j + 1, k + 1] * tensorCountLaw T ![0, j + 1 + 1, k + 1]) := by ring
      exact le_of_mul_le_mul_left hmul (mul_pos hpos_j1 hpos_j2)
  | succ i ihi =>
    have hd : d = (i + j + (k + 2)) + 1 := by omega
    subst hd
    have hpos' : ∀ a, 0 < (deriv 0 T).coeff a := fun a => hpos _
    have hRS' : RealStable (deriv 0 T) := realStable_deriv 0 T hpos hRS
    have hih := ihi (deriv 0 T) hpos' hRS' (by omega)
    have hrel : ∀ (a b c : ℕ),
        ((a + 1 : ℕ) : ℝ) * tensorCountLaw T ![a + 1, b, c] =
        ((i + j + (k + 2) + 1 : ℕ) : ℝ) * tensorCountLaw (deriv 0 T) ![a, b, c] := by
      intro a b c
      unfold tensorCountLaw deriv
      have hlhs : ((a + 1 : ℕ) : ℝ) * (∑ f : Fin (i + j + (k + 2) + 1) → Fin 3,
            if occupancy f = ![a + 1, b, c] then T.coeff f else 0) =
          ∑ r : Fin (i + j + (k + 2) + 1), ∑ f : Fin (i + j + (k + 2) + 1) → Fin 3,
            if occupancy f = ![a + 1, b, c] ∧ f r = 0 then T.coeff f else 0 := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hf : occupancy f = ![a + 1, b, c]
        · simp only [hf, true_and, ↓reduceIte]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ.filter (fun r => f r = 0)).card = a + 1 := by
            simpa [occupancy] using congrFun hf 0
          rw [hcard]
        · simp [hf]
      rw [hlhs]
      have hinner : ∀ r : Fin (i + j + (k + 2) + 1),
          (∑ f : Fin (i + j + (k + 2) + 1) → Fin 3,
            if occupancy f = ![a + 1, b, c] ∧ f r = 0 then T.coeff f else 0) =
          ∑ g : Fin (i + j + (k + 2)) → Fin 3,
            if occupancy g = ![a, b, c] then T.coeff (Fin.cons 0 g) else 0 := by
        intro r
        let e : (Fin (i + j + (k + 2)) → Fin 3) ≃ {f : Fin (i + j + (k + 2) + 1) → Fin 3 // f r = 0} :=
          { toFun := fun g => ⟨Fin.cons 0 g ∘ Equiv.swap 0 r, by simp⟩
            invFun := fun f => fun idx => f.1 ((Equiv.swap 0 r) idx.succ)
            left_inv := fun g => by funext idx; simp
            right_inv := fun f => by
              apply Subtype.ext; funext s
              by_cases hs : s = r
              · subst hs; simp [f.2]
              · have hne0 : (Equiv.swap (0 : Fin (i + j + (k + 2) + 1)) r) s ≠ 0 := by
                  intro h; exact hs ((Equiv.swap (0 : Fin (i + j + (k + 2) + 1)) r).injective (by simpa [Equiv.swap_apply_right] using h))
                obtain ⟨idx, hidx⟩ := Fin.eq_succ_of_ne_zero hne0
                change Fin.cons (α := fun _ => Fin 3) 0 (fun l => f.1 ((Equiv.swap 0 r) l.succ)) ((Equiv.swap 0 r) s) = f.1 s
                rw [hidx, Fin.cons_succ, ← hidx, Equiv.swap_apply_self] }
        let e2 : (Fin (i + j + (k + 2)) → Fin 3) ≃
            {f : Fin (i + j + (k + 2) + 1) → Fin 3 // f ∈ Finset.univ.filter (fun f => f r = 0)} :=
          e.trans (Equiv.subtypeEquivRight (fun f => by simp))
        rw [show (∑ f : Fin (i + j + (k + 2) + 1) → Fin 3,
              if occupancy f = ![a + 1, b, c] ∧ f r = 0 then T.coeff f else 0) =
            ∑ f ∈ Finset.univ.filter (fun f : Fin (i + j + (k + 2) + 1) → Fin 3 => f r = 0),
              if occupancy f = ![a + 1, b, c] then T.coeff f else 0 by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun f _ => by by_cases h : f r = 0 <;> simp [h]]
        rw [← Finset.sum_coe_sort (Finset.univ.filter (fun f : Fin (i + j + (k + 2) + 1) → Fin 3 => f r = 0))]
        refine (Fintype.sum_equiv e2 _ _ fun g => ?_).symm
        have hocc : occupancy (Fin.cons 0 g ∘ Equiv.swap 0 r) = ![a + 1, b, c] ↔
            occupancy g = ![a, b, c] := by
          have hperm : ∀ z : Fin 3, occupancy (Fin.cons 0 g ∘ Equiv.swap 0 r) z =
              (if (0 : Fin 3) = z then 1 else 0) + occupancy g z := by
            intro z
            have h1 : occupancy (Fin.cons 0 g ∘ Equiv.swap 0 r) z = occupancy (Fin.cons 0 g) z := by
              unfold occupancy
              refine Finset.card_bij (fun s _ => Equiv.swap 0 r s)
                (fun s hs => by simpa using hs) (fun _ _ _ _ h => (Equiv.swap 0 r).injective h)
                (fun s hs => ⟨Equiv.swap 0 r s, by simpa using hs, by simp⟩)
            rw [h1]
            unfold occupancy
            have hsum1 : (Finset.univ.filter (fun s : Fin (i + j + (k + 2) + 1) => Fin.cons (α := fun _ => Fin 3) 0 g s = z)).card =
                ∑ s : Fin (i + j + (k + 2) + 1), if Fin.cons (α := fun _ => Fin 3) 0 g s = z then 1 else 0 := by
              rw [Finset.sum_boole]; simp
            have hsum2 : (Finset.univ.filter (fun s : Fin (i + j + (k + 2)) => g s = z)).card =
                ∑ s : Fin (i + j + (k + 2)), if g s = z then 1 else 0 := by
              rw [Finset.sum_boole]; simp
            rw [hsum1, hsum2, Fin.sum_univ_succ]; simp
          constructor
          · intro h; funext z
            have hz := congrFun h z; rw [hperm z] at hz
            fin_cases z <;> (simp at hz ⊢; omega)
          · intro h; funext z
            rw [hperm z, h]; fin_cases z <;> simp [add_comm]
        simp only [e2, e, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.subtypeEquivRight_apply, hocc, T.symm]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 := hrel i j (k + 2)
    have h2 := hrel (i + 1) (j + 1) k
    have h3 := hrel (i + 1) j (k + 1)
    have h4 := hrel i (j + 1) (k + 1)
    have hpos_i1 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    have hpos_i2 : (0 : ℝ) < ((i + 1 + 1 : ℕ) : ℝ) := by positivity
    have hmul : (((i + 1 : ℕ) : ℝ) * ((i + 1 + 1 : ℕ) : ℝ)) *
          (tensorCountLaw T ![i + 1, j, k + 2] * tensorCountLaw T ![i + 1 + 1, j + 1, k]) ≤
        (((i + 1 : ℕ) : ℝ) * ((i + 1 + 1 : ℕ) : ℝ)) *
          (tensorCountLaw T ![i + 1 + 1, j, k + 1] * tensorCountLaw T ![i + 1, j + 1, k + 1]) := by
      calc (((i + 1 : ℕ) : ℝ) * ((i + 1 + 1 : ℕ) : ℝ)) *
            (tensorCountLaw T ![i + 1, j, k + 2] * tensorCountLaw T ![i + 1 + 1, j + 1, k])
          = (((i + 1 : ℕ) : ℝ) * tensorCountLaw T ![i + 1, j, k + 2]) *
            (((i + 1 + 1 : ℕ) : ℝ) * tensorCountLaw T ![i + 1 + 1, j + 1, k]) := by ring
        _ = (((i + j + (k + 2) + 1 : ℕ) : ℝ) ^ 2) *
            (tensorCountLaw (deriv 0 T) ![i, j, k + 2] *
             tensorCountLaw (deriv 0 T) ![i + 1, j + 1, k]) := by rw [h1, h2]; ring
        _ ≤ (((i + j + (k + 2) + 1 : ℕ) : ℝ) ^ 2) *
            (tensorCountLaw (deriv 0 T) ![i + 1, j, k + 1] *
             tensorCountLaw (deriv 0 T) ![i, j + 1, k + 1]) :=
            mul_le_mul_of_nonneg_left hih (sq_nonneg _)
        _ = (((i + 1 + 1 : ℕ) : ℝ) * tensorCountLaw T ![i + 1 + 1, j, k + 1]) *
            (((i + 1 : ℕ) : ℝ) * tensorCountLaw T ![i + 1, j + 1, k + 1]) := by rw [h3, h4]; ring
        _ = (((i + 1 : ℕ) : ℝ) * ((i + 1 + 1 : ℕ) : ℝ)) *
            (tensorCountLaw T ![i + 1 + 1, j, k + 1] * tensorCountLaw T ![i + 1, j + 1, k + 1]) := by ring
    exact le_of_mul_le_mul_left hmul (mul_pos hpos_i1 hpos_i2)

lemma tensorCountLaw3_pos {d : ℕ} (T : SymTensor d 3) (hpos : ∀ f, 0 < T.coeff f)
    {a b : ℕ} (hab : a + b ≤ d) :
    0 < tensorCountLaw T ![a, b, d - a - b] := by
  unfold tensorCountLaw
  let f₀ : Fin d → Fin 3 := fun r =>
    if r.val < a then 0 else if r.val < a + b then 1 else 2
  have hf₀ : occupancy f₀ = ![a, b, d - a - b] := by
    funext j
    fin_cases j
    · change (Finset.univ.filter (fun r : Fin d => f₀ r = 0)).card = a
      have hset : Finset.univ.filter (fun r : Fin d => f₀ r = 0) =
          Finset.univ.filter (fun r : Fin d => r.val < a) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f₀]
        split_ifs with h1 h2 <;> simp [h1]
      rw [hset]
      refine (Finset.card_bij (fun r hr => (⟨r.val, (Finset.mem_filter.mp hr).2⟩ : Fin a))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using h))
        (fun i _ => ⟨⟨i.val, by omega⟩, by simp, rfl⟩)).trans (by simp)
    · change (Finset.univ.filter (fun r : Fin d => f₀ r = 1)).card = b
      have hset : Finset.univ.filter (fun r : Fin d => f₀ r = 1) =
          Finset.univ.filter (fun r : Fin d => a ≤ r.val ∧ r.val < a + b) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f₀]
        by_cases h1 : r.val < a
        · simp [h1]
        · by_cases h2 : r.val < a + b
          · simp [h1, h2]; omega
          · simp [h1, h2]
      rw [hset]
      refine (Finset.card_bij (fun r hr => (⟨r.val - a, by
          simp only [Finset.mem_filter] at hr; omega⟩ : Fin b))
        (fun _ _ => Finset.mem_univ _)
        (fun r₁ hr₁ r₂ hr₂ h => by
          simp only [Finset.mem_filter] at hr₁ hr₂
          have hval : r₁.val - a = r₂.val - a := by simpa using h
          exact Fin.ext (by omega))
        (fun i _ => ⟨⟨a + i.val, by omega⟩, by simp, by ext; simp⟩)).trans (by simp)
    · change (Finset.univ.filter (fun r : Fin d => f₀ r = 2)).card = d - a - b
      have hset : Finset.univ.filter (fun r : Fin d => f₀ r = 2) =
          Finset.univ.filter (fun r : Fin d => a + b ≤ r.val) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f₀]
        by_cases h1 : r.val < a
        · simp [h1]; omega
        · by_cases h2 : r.val < a + b
          · simp [h1, h2]
          · simp [h1, h2]; omega
      rw [hset]
      refine (Finset.card_bij (fun r hr => (⟨r.val - (a + b), by
          simp only [Finset.mem_filter] at hr; omega⟩ : Fin (d - a - b)))
        (fun _ _ => Finset.mem_univ _)
        (fun r₁ hr₁ r₂ hr₂ h => by
          simp only [Finset.mem_filter] at hr₁ hr₂
          have hval : r₁.val - (a + b) = r₂.val - (a + b) := by simpa using h
          exact Fin.ext (by omega))
        (fun i _ => ⟨⟨a + b + i.val, by omega⟩, by simp, by ext; simp⟩)).trans (by simp)
  refine Finset.sum_pos' (fun f _ => by split_ifs; exact le_of_lt (hpos f); exact le_refl 0)
    ⟨f₀, Finset.mem_univ _, by rw [if_pos hf₀]; exact hpos f₀⟩

lemma realStable3_global_rr2 {d : ℕ} (T : SymTensor d 3)
    (hpos : ∀ a, 0 < T.coeff a) (hRS : RealStable T) :
    RR2 (fun a b => if a + b ≤ d then tensorCountLaw T ![a, b, d - a - b] else 0) := by
  let M : ℕ → ℕ → ℝ := fun a b => if a + b ≤ d then tensorCountLaw T ![a, b, d - a - b] else 0
  have hMnn : ∀ a b, 0 ≤ M a b := by
    intro a b; dsimp [M]; split_ifs with h
    · exact le_of_lt (tensorCountLaw3_pos T hpos h)
    · exact le_refl 0
  have hadj : ∀ a b, M a b * M (a + 1) (b + 1) ≤ M (a + 1) b * M a (b + 1) := by
    intro a b
    by_cases h : a + 1 + (b + 1) ≤ d
    · dsimp [M]
      rw [if_pos (by omega), if_pos h, if_pos (by omega), if_pos (by omega)]
      have h1 := realStable3_adj_rr2 T hpos hRS a b (d - a - b - 2) (by omega)
      have heq1 : d - a - b = d - a - b - 2 + 2 := by omega
      have heq2 : d - (a + 1) - (b + 1) = d - a - b - 2 := by omega
      have heq3 : d - (a + 1) - b = d - a - b - 2 + 1 := by omega
      have heq4 : d - a - (b + 1) = d - a - b - 2 + 1 := by omega
      rw [heq1, heq2, heq3, heq4]; exact h1
    · dsimp [M]; rw [if_neg h, mul_zero]; exact mul_nonneg (hMnn _ _) (hMnn _ _)
  have hstep_b : ∀ a b₁ δ, M a b₁ * M (a + 1) (b₁ + δ) ≤ M (a + 1) b₁ * M a (b₁ + δ) := by
    intro a b₁ δ
    induction δ with
    | zero => simp [mul_comm]
    | succ δ ih =>
      rw [← add_assoc]
      by_cases h : a + 1 + (b₁ + δ + 1) ≤ d
      · have hmid_pos : 0 < M (a + 1) (b₁ + δ) := by
          dsimp [M]; rw [if_pos (by omega)]; exact tensorCountLaw3_pos T hpos (by omega)
        have hmid_pos2 : 0 < M a (b₁ + δ) := by
          dsimp [M]; rw [if_pos (by omega)]; exact tensorCountLaw3_pos T hpos (by omega)
        have h1 := hadj a (b₁ + δ)
        have hmul : (M a (b₁ + δ) * M (a + 1) (b₁ + δ)) * (M a b₁ * M (a + 1) (b₁ + δ + 1)) ≤
            (M a (b₁ + δ) * M (a + 1) (b₁ + δ)) * (M (a + 1) b₁ * M a (b₁ + δ + 1)) := by
          calc (M a (b₁ + δ) * M (a + 1) (b₁ + δ)) * (M a b₁ * M (a + 1) (b₁ + δ + 1))
              = (M a b₁ * M (a + 1) (b₁ + δ)) * (M a (b₁ + δ) * M (a + 1) (b₁ + δ + 1)) := by ring
            _ ≤ (M (a + 1) b₁ * M a (b₁ + δ)) * (M (a + 1) (b₁ + δ) * M a (b₁ + δ + 1)) :=
                mul_le_mul ih h1 (mul_nonneg (hMnn _ _) (hMnn _ _)) (mul_nonneg (hMnn _ _) (hMnn _ _))
            _ = (M a (b₁ + δ) * M (a + 1) (b₁ + δ)) * (M (a + 1) b₁ * M a (b₁ + δ + 1)) := by ring
        exact le_of_mul_le_mul_left hmul (mul_pos hmid_pos2 hmid_pos)
      · have hz : M (a + 1) (b₁ + δ + 1) = 0 := by dsimp [M]; rw [if_neg h]
        rw [hz, mul_zero]; exact mul_nonneg (hMnn _ _) (hMnn _ _)
  intro a₁ a₂ b₁ b₂ ha hb
  obtain ⟨δb, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨δa, rfl⟩ := Nat.exists_eq_add_of_le ha
  clear ha hb
  change M a₁ b₁ * M (a₁ + δa) (b₁ + δb) ≤ M a₁ (b₁ + δb) * M (a₁ + δa) b₁
  induction δa with
  | zero => simp [mul_comm]
  | succ δa ih =>
    rw [← add_assoc]
    by_cases h : a₁ + δa + 1 + (b₁ + δb) ≤ d
    · have hp1 : 0 < M (a₁ + δa) b₁ := by
        dsimp [M]; rw [if_pos (by omega)]; exact tensorCountLaw3_pos T hpos (by omega)
      have hp2 : 0 < M (a₁ + δa) (b₁ + δb) := by
        dsimp [M]; rw [if_pos (by omega)]; exact tensorCountLaw3_pos T hpos (by omega)
      have h1 := hstep_b (a₁ + δa) b₁ δb
      have hmul : (M (a₁ + δa) b₁ * M (a₁ + δa) (b₁ + δb)) *
            (M a₁ b₁ * M (a₁ + δa + 1) (b₁ + δb)) ≤
          (M (a₁ + δa) b₁ * M (a₁ + δa) (b₁ + δb)) *
            (M a₁ (b₁ + δb) * M (a₁ + δa + 1) b₁) := by
        calc (M (a₁ + δa) b₁ * M (a₁ + δa) (b₁ + δb)) * (M a₁ b₁ * M (a₁ + δa + 1) (b₁ + δb))
            = (M a₁ b₁ * M (a₁ + δa) (b₁ + δb)) * (M (a₁ + δa) b₁ * M (a₁ + δa + 1) (b₁ + δb)) := by ring
          _ ≤ (M a₁ (b₁ + δb) * M (a₁ + δa) b₁) * (M (a₁ + δa + 1) b₁ * M (a₁ + δa) (b₁ + δb)) :=
              mul_le_mul ih h1 (mul_nonneg (hMnn _ _) (hMnn _ _)) (mul_nonneg (hMnn _ _) (hMnn _ _))
          _ = (M (a₁ + δa) b₁ * M (a₁ + δa) (b₁ + δb)) * (M a₁ (b₁ + δb) * M (a₁ + δa + 1) b₁) := by ring
      exact le_of_mul_le_mul_left hmul (mul_pos hp1 hp2)
    · have hz : M (a₁ + δa + 1) (b₁ + δb) = 0 := by dsimp [M]; rw [if_neg h]
      rw [hz, mul_zero]; exact mul_nonneg (hMnn _ _) (hMnn _ _)

lemma ordered_sub_rr2 {d : ℕ} {w : ℕ → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hwo : Ordered w) :
    RR2 (fun a b => if a + b ≤ d then w (d - a - b) else 0) := by
  intro a₁ a₂ b₁ b₂ ha hb
  dsimp only
  by_cases h22 : a₂ + b₂ ≤ d
  · rw [if_pos (by omega), if_pos h22, if_pos (by omega), if_pos (by omega)]
    have hstep : ∀ s t δ, s ≤ t → w s * w (t + δ) ≤ w (s + δ) * w t := by
      intro s t δ hst
      induction δ generalizing s t with
      | zero => simp [mul_comm]
      | succ δ ih =>
        rw [← add_assoc, ← add_assoc]
        by_cases h0 : w (t + δ) = 0
        · have hord := hwo s (t + δ) (by omega)
          rw [h0, mul_zero] at hord
          have hmul0 : w s * w (t + δ + 1) = 0 :=
            le_antisymm hord (mul_nonneg (hw0 _) (hw0 _))
          rw [hmul0]; exact mul_nonneg (hw0 _) (hw0 _)
        · have hpos : 0 < w (t + δ) := lt_of_le_of_ne (hw0 _) (Ne.symm h0)
          have h1 := ih s t hst
          have h2 := hwo (s + δ) (t + δ) (by omega)
          have hmul : w (t + δ) * (w s * w (t + δ + 1)) ≤ w (t + δ) * (w (s + δ + 1) * w t) := by
            by_cases hsd : w (s + δ) = 0
            · rw [hsd, zero_mul] at h1
              have hws0 : w s = 0 := by
                rcases eq_or_lt_of_le (hw0 s) with h | h
                · exact h.symm
                · linarith [mul_pos h hpos]
              rw [hws0, zero_mul, mul_zero]; exact mul_nonneg (hw0 _) (mul_nonneg (hw0 _) (hw0 _))
            · have hpos2 : 0 < w (s + δ) := lt_of_le_of_ne (hw0 _) (Ne.symm hsd)
              have hmul2 : (w (s + δ) * w (t + δ)) * (w s * w (t + δ + 1)) ≤
                  (w (s + δ) * w (t + δ)) * (w (s + δ + 1) * w t) := by
                calc (w (s + δ) * w (t + δ)) * (w s * w (t + δ + 1))
                    = (w s * w (t + δ)) * (w (s + δ) * w (t + δ + 1)) := by ring
                  _ ≤ (w (s + δ) * w t) * (w (s + δ + 1) * w (t + δ)) :=
                      mul_le_mul h1 h2 (mul_nonneg (hw0 _) (hw0 _)) (mul_nonneg (hw0 _) (hw0 _))
                  _ = (w (s + δ) * w (t + δ)) * (w (s + δ + 1) * w t) := by ring
              exact le_of_mul_le_mul_left (by simpa only [mul_assoc] using hmul2) hpos2
          exact le_of_mul_le_mul_left hmul hpos
    have h := hstep (d - a₂ - b₂) (d - a₁ - b₂) (b₂ - b₁) (by omega)
    rw [show d - a₁ - b₂ + (b₂ - b₁) = d - a₁ - b₁ by omega,
        show d - a₂ - b₂ + (b₂ - b₁) = d - a₂ - b₁ by omega] at h
    linarith
  · rw [if_neg h22, mul_zero]
    split_ifs <;> first | exact le_refl 0 | exact mul_nonneg (hw0 _) (hw0 _) | simp

/-- **THEOREM A (`realStable3_tilted_cna`)**:
Every 3-variable homogeneous real-stable polynomial `T` with positive coefficients
(in particular, every 3-block disjoint partition of a positive homogeneous Strongly Rayleigh
measure) satisfies full `Ordered`-tilted negative association (`negCovCounts`) — and therefore
full interval-report conditional negative association! -/
theorem realStable3_tilted_cna {d : ℕ} (T : SymTensor d 3)
    (hpos : ∀ a, 0 < T.coeff a) (hRS : RealStable T)
    (w : Fin 3 → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hwo : ∀ j, Ordered (w j))
    (I J : Finset (Fin 3)) (hIJ : Disjoint I J)
    (f g : Counts 3 → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts d (fun x => tensorCountLaw T x * ∏ j : Fin 3, w j (x j)) f g := by
  let C : (Counts 3 → ℝ) → Prop := fun ν =>
    ∃ w' : Fin 3 → ℕ → ℝ, (∀ j k, 0 ≤ w' j k) ∧ (∀ j, Ordered (w' j)) ∧
      ν = fun x => tensorCountLaw T x * ∏ j : Fin 3, w' j (x j)
  refine count_law_NA_of_rr2 C ?_ ?_ ?_ _ ⟨w, hw0, hwo, rfl⟩ I J hIJ f g hf hg
  · rintro _ ⟨w', hw0', _, rfl⟩ x _
    refine mul_nonneg (Finset.sum_nonneg fun a _ => ?_) (Finset.prod_nonneg fun j _ => hw0' j _)
    split_ifs; exact le_of_lt (hpos a); exact le_refl 0
  · rintro _ ⟨w', hw0', hwo', rfl⟩ j₀ t b
    let mult : ℕ → ℝ := fun k => if decide (t.val < k) = b then 1 else 0
    have hmult0 : ∀ k, 0 ≤ mult k := fun k => by dsimp [mult]; split_ifs <;> norm_num
    have hmulto : Ordered mult := by
      intro i j hij
      dsimp [mult]
      cases b <;> by_cases h1 : t.val < i <;> by_cases h2 : t.val < j <;>
        by_cases h3 : t.val < i + 1 <;> by_cases h4 : t.val < j + 1 <;>
        simp [h1, h2, h3, h4] <;> omega
    let w'' : Fin 3 → ℕ → ℝ := fun j k => if j = j₀ then w' j k * mult k else w' j k
    refine ⟨w'', fun j k => by dsimp [w'']; split_ifs; exact mul_nonneg (hw0' j k) (hmult0 k); exact hw0' j k,
      fun j => by
        dsimp [w'']; split_ifs
        · intro a b hab
          calc (w' j a * mult a) * (w' j (b + 1) * mult (b + 1))
              = (w' j a * w' j (b + 1)) * (mult a * mult (b + 1)) := by ring
            _ ≤ (w' j (a + 1) * w' j b) * (mult (a + 1) * mult b) :=
                mul_le_mul (hwo' j a b hab) (hmulto a b hab)
                  (mul_nonneg (hmult0 _) (hmult0 _)) (mul_nonneg (hw0' _ _) (hw0' _ _))
            _ = (w' j (a + 1) * mult (a + 1)) * (w' j b * mult b) := by ring
        · exact hwo' j, ?_⟩
    funext x
    by_cases h : decide (t.val < x j₀) = b
    · simp only [h, ↓reduceIte, w'', mult]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = j₀
      · subst hj; simp [h]
      · simp [hj]
    · simp only [h, ↓reduceIte, w'', mult]
      have hprod0 : (∏ j : Fin 3, if j = j₀ then w' j (x j) * (if decide (t.val < x j) = b then 1 else 0) else w' j (x j)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        simp [h]
      rw [hprod0, mul_zero]
  · rintro _ ⟨w', hw0', hwo', rfl⟩ u v huv
    have hex_r : ∃ r : Fin 3, r ≠ u ∧ r ≠ v := by
      fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
    obtain ⟨r, hru, hrv⟩ := hex_r
    let π : Equiv.Perm (Fin 3) :=
      Equiv.ofBijective (fun j : Fin 3 => match j with | 0 => u | 1 => v | 2 => r) (by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨fun a b h => ?_, rfl⟩
        fin_cases a <;> fin_cases b <;> simp_all [Ne.symm huv, Ne.symm hru, Ne.symm hrv])
    have hπ0 : π 0 = u := rfl
    have hπ1 : π 1 = v := rfl
    have hπ2 : π 2 = r := rfl
    let T' : SymTensor d 3 := permVars π T
    have hpos' : ∀ a, 0 < T'.coeff a := fun a => hpos _
    have hRS' : RealStable T' := realStable_permVars π T hRS
    have hrr2_T' := realStable3_global_rr2 T' hpos' hRS'
    have hrr2_w := ordered_sub_rr2 (d := d) (hw0' r) (hwo' r)
    have hpair : ∀ a b : ℕ,
        (∑ x ∈ validCounts d 3, if x u = a ∧ x v = b then tensorCountLaw T x * ∏ j : Fin 3, w' j (x j) else 0) =
        w' u a * w' v b * ((if a + b ≤ d then tensorCountLaw T' ![a, b, d - a - b] else 0) *
          (if a + b ≤ d then w' r (d - a - b) else 0)) := by
      intro a b
      by_cases hab : a + b ≤ d
      · rw [if_pos hab, if_pos hab]
        let x₀ : Counts 3 := fun j => if j = u then a else if j = v then b else d - a - b
        have hx₀_u : x₀ u = a := by simp [x₀]
        have hx₀_v : x₀ v = b := by simp [x₀, Ne.symm huv]
        have hx₀_r : x₀ r = d - a - b := by simp [x₀, hru, hrv]
        have hx₀_mem : x₀ ∈ validCounts d 3 := by
          rw [mem_validCounts]
          have hsum3 : (∑ j : Fin 3, x₀ j) = x₀ u + x₀ v + x₀ r := by
            rw [← Fintype.sum_equiv π _ _ (fun j => rfl), Fin.sum_univ_three, hπ0, hπ1, hπ2]
          rw [hsum3, hx₀_u, hx₀_v, hx₀_r]; omega
        rw [Finset.sum_eq_single x₀]
        · rw [if_pos ⟨hx₀_u, hx₀_v⟩]
          have hprod3 : (∏ j : Fin 3, w' j (x₀ j)) = w' u a * w' v b * w' r (d - a - b) := by
            rw [← Fintype.prod_equiv π _ _ (fun j => rfl), Fin.prod_univ_three, hπ0, hπ1, hπ2,
              hx₀_u, hx₀_v, hx₀_r]
          have hlaw : tensorCountLaw T x₀ = tensorCountLaw T' ![a, b, d - a - b] := by
            unfold tensorCountLaw T' permVars
            let e : (Fin d → Fin 3) ≃ (Fin d → Fin 3) :=
              { toFun := fun f => π ∘ f
                invFun := fun f => π.symm ∘ f
                left_inv := fun f => by funext i; simp
                right_inv := fun f => by funext i; simp }
            refine (Fintype.sum_equiv e _ _ fun f => ?_).symm
            have hiff : occupancy (π ∘ f) = x₀ ↔ occupancy f = ![a, b, d - a - b] := by
              have hocc_π : ∀ j : Fin 3, occupancy (π ∘ f) (π j) = occupancy f j := by
                intro j; unfold occupancy
                congr 1; ext i; simp [π.injective.eq_iff]
              constructor
              · intro h; funext j
                have hj := congrFun h (π j); rw [hocc_π j] at hj
                fin_cases j
                · change occupancy f 0 = a
                  change occupancy f 0 = x₀ (π 0) at hj
                  rw [hπ0, hx₀_u] at hj; exact hj
                · change occupancy f 1 = b
                  change occupancy f 1 = x₀ (π 1) at hj
                  rw [hπ1, hx₀_v] at hj; exact hj
                · change occupancy f 2 = d - a - b
                  change occupancy f 2 = x₀ (π 2) at hj
                  rw [hπ2, hx₀_r] at hj; exact hj
              · intro h; funext j
                obtain ⟨i, rfl⟩ := π.surjective j
                rw [hocc_π i, h]
                fin_cases i
                · change a = x₀ (π 0); rw [hπ0, hx₀_u]
                · change b = x₀ (π 1); rw [hπ1, hx₀_v]
                · change d - a - b = x₀ (π 2); rw [hπ2, hx₀_r]
            simp only [e, Equiv.coe_fn_mk, hiff]
          rw [hprod3, hlaw]; ring
        · intro x hx hne
          rw [if_neg]
          rintro ⟨hxu, hxv⟩
          apply hne
          have hsumx : x u + x v + x r = d := by
            have := (mem_validCounts.mp hx)
            rw [← Fintype.sum_equiv π _ _ (fun j => rfl), Fin.sum_univ_three, hπ0, hπ1, hπ2] at this
            omega
          funext j
          obtain ⟨i, rfl⟩ := π.surjective j
          fin_cases i
          · simp [hπ0, hx₀_u, hxu]
          · simp [hπ1, hx₀_v, hxv]
          · simp [hπ2, hx₀_r]; omega
        · intro h; exact absurd hx₀_mem h
      · rw [if_neg hab, if_neg hab, mul_zero, mul_zero]
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [if_neg]
        rintro ⟨hxu, hxv⟩
        have hsumx : x u + x v + x r = d := by
          have := (mem_validCounts.mp hx)
          rw [← Fintype.sum_equiv π _ _ (fun j => rfl), Fin.sum_univ_three, hπ0, hπ1, hπ2] at this
          omega
        omega
    intro a₁ a₂ b₁ b₂ ha hb
    dsimp only
    rw [hpair, hpair, hpair, hpair]
    have h1 := hrr2_T' a₁ a₂ b₁ b₂ ha hb
    have h2 := hrr2_w a₁ a₂ b₁ b₂ ha hb
    have hnn2 : 0 ≤ (if a₁ + b₁ ≤ d then w' r (d - a₁ - b₁) else 0) *
        (if a₂ + b₂ ≤ d then w' r (d - a₂ - b₂) else 0) := by
      split_ifs <;> first | exact le_refl 0 | exact mul_nonneg (hw0' _ _) (hw0' _ _) | simp
    have hnn3 : 0 ≤ (if a₁ + b₂ ≤ d then tensorCountLaw T' ![a₁, b₂, d - a₁ - b₂] else 0) *
        (if a₂ + b₁ ≤ d then tensorCountLaw T' ![a₂, b₁, d - a₂ - b₁] else 0) := by
      split_ifs <;> first | exact le_refl 0 | exact mul_nonneg (le_of_lt (tensorCountLaw3_pos T' hpos' ‹_›)) (le_of_lt (tensorCountLaw3_pos T' hpos' ‹_›)) | simp
    have hprod_rr2 := mul_le_mul h1 h2 hnn2 hnn3
    have hfac_nn : 0 ≤ (w' u a₁ * w' u a₂) * (w' v b₁ * w' v b₂) :=
      mul_nonneg (mul_nonneg (hw0' _ _) (hw0' _ _)) (mul_nonneg (hw0' _ _) (hw0' _ _))
    have hfinal := mul_le_mul_of_nonneg_left hprod_rr2 hfac_nn
    linarith

/-! ## Part 4: Theorem B — Sharp Separation Between Lorentzian and Real-Stable Polynomials -/

def lorentzianSepCoeffNat (a : Fin 3 → Fin 3) : ℕ :=
  if occupancy a 2 = 3 then 2
  else if occupancy a 2 = 2 then 1
  else if occupancy a 0 = 1 ∧ occupancy a 1 = 1 ∧ occupancy a 2 = 1 then 1
  else 0

/-- The degree-3 homogeneous symmetric tensor for `H(x, y, z) = 6xyz + 3xz² + 3yz² + 2z³`. -/
def lorentzianSepTensor : SymTensor 3 3 where
  coeff a := (lorentzianSepCoeffNat a : ℝ)
  symm a σ := by
    have hocc : ∀ z : Fin 3, occupancy (a ∘ σ) z = occupancy a z := by
      intro z; unfold occupancy
      refine Finset.card_bij (fun r _ => σ r) (fun r hr => by simpa using hr)
        (fun _ _ _ _ h => σ.injective h) (fun r hr => ⟨σ.symm r, by simpa using hr, by simp⟩)
    simp only [lorentzianSepCoeffNat, hocc]

private lemma lorentzianSep_val (k i j : Fin 3) :
    lorentzianSepTensor.coeff (Fin.cons k ![i, j]) =
      ((lorentzianSepCoeffNat ![k, i, j] : ℕ) : ℝ) := by
  have heq : Fin.cons (α := fun _ => Fin 3) k ![i, j] = ![k, i, j] := by
    funext r; fin_cases r <;> rfl
  rw [heq]; rfl

/-- **THEOREM B (`lorentzian_not_rr2_and_pos_cov`)**:
1. Every degree-2 partial derivative `deriv k lorentzianSepTensor` has `AtMostOnePosEig`
   (so `H(x, y, z) = 6xyz + 3xz² + 3yz² + 2z³` is genuinely Lorentzian!).
2. Yet its count law **violates `RR2`** (`ν(0,0,3) * ν(1,1,1) = 2 * 6 = 12 > 9 = 3 * 3`).
3. Even stronger, it **violates unconditioned negative association**: `Cov(X_0, X_1) > 0`
   (`14 * 6 = 84 > 81 = 9 * 9`, i.e., `Cov = +3/196`). -/
theorem lorentzian_not_rr2_and_pos_cov :
    (∀ k : Fin 3, AtMostOnePosEig (hessian (deriv k lorentzianSepTensor))) ∧
    ¬ RR2 (fun i j => tensorCountLaw lorentzianSepTensor ![i, j, 3 - i - j]) ∧
    ¬ negCovCounts 3 (tensorCountLaw lorentzianSepTensor) (fun x => (x 0 : ℝ)) (fun x => (x 1 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · refine ⟨![0, 1, 1], fun x hx => ?_⟩
      simp only [Fin.sum_univ_three] at hx
      change 0 * x 0 + 1 * x 1 + 1 * x 2 = 0 at hx
      have hqf : qf (hessian (deriv 0 lorentzianSepTensor)) x =
          2 * x 1 * x 2 + x 2 * x 2 := by
        simp only [qf, Fin.sum_univ_three, hessian, deriv, lorentzianSep_val]
        have h00 : lorentzianSepCoeffNat ![0, 0, 0] = 0 := by decide
        have h01 : lorentzianSepCoeffNat ![0, 0, 1] = 0 := by decide
        have h02 : lorentzianSepCoeffNat ![0, 0, 2] = 0 := by decide
        have h10 : lorentzianSepCoeffNat ![0, 1, 0] = 0 := by decide
        have h11 : lorentzianSepCoeffNat ![0, 1, 1] = 0 := by decide
        have h12 : lorentzianSepCoeffNat ![0, 1, 2] = 1 := by decide
        have h20 : lorentzianSepCoeffNat ![0, 2, 0] = 0 := by decide
        have h21 : lorentzianSepCoeffNat ![0, 2, 1] = 1 := by decide
        have h22 : lorentzianSepCoeffNat ![0, 2, 2] = 1 := by decide
        rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
        push_cast; ring
      change qf (hessian (deriv 0 lorentzianSepTensor)) x ≤ 0
      have hx1 : x 1 = -x 2 := by linarith
      rw [hqf, hx1]; nlinarith [sq_nonneg (x 2)]
    · refine ⟨![1, 0, 1], fun x hx => ?_⟩
      simp only [Fin.sum_univ_three] at hx
      change 1 * x 0 + 0 * x 1 + 1 * x 2 = 0 at hx
      have hqf : qf (hessian (deriv 1 lorentzianSepTensor)) x =
          2 * x 0 * x 2 + x 2 * x 2 := by
        simp only [qf, Fin.sum_univ_three, hessian, deriv, lorentzianSep_val]
        have h00 : lorentzianSepCoeffNat ![1, 0, 0] = 0 := by decide
        have h01 : lorentzianSepCoeffNat ![1, 0, 1] = 0 := by decide
        have h02 : lorentzianSepCoeffNat ![1, 0, 2] = 1 := by decide
        have h10 : lorentzianSepCoeffNat ![1, 1, 0] = 0 := by decide
        have h11 : lorentzianSepCoeffNat ![1, 1, 1] = 0 := by decide
        have h12 : lorentzianSepCoeffNat ![1, 1, 2] = 0 := by decide
        have h20 : lorentzianSepCoeffNat ![1, 2, 0] = 1 := by decide
        have h21 : lorentzianSepCoeffNat ![1, 2, 1] = 0 := by decide
        have h22 : lorentzianSepCoeffNat ![1, 2, 2] = 1 := by decide
        rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
        push_cast; ring
      change qf (hessian (deriv 1 lorentzianSepTensor)) x ≤ 0
      have hx0 : x 0 = -x 2 := by linarith
      rw [hqf, hx0]; nlinarith [sq_nonneg (x 2)]
    · refine ⟨![1, 1, 2], fun x hx => ?_⟩
      simp only [Fin.sum_univ_three] at hx
      change 1 * x 0 + 1 * x 1 + 2 * x 2 = 0 at hx
      have hqf : qf (hessian (deriv 2 lorentzianSepTensor)) x =
          2 * x 0 * x 1 + 2 * x 0 * x 2 + 2 * x 1 * x 2 + 2 * x 2 * x 2 := by
        simp only [qf, Fin.sum_univ_three, hessian, deriv, lorentzianSep_val]
        have h00 : lorentzianSepCoeffNat ![2, 0, 0] = 0 := by decide
        have h01 : lorentzianSepCoeffNat ![2, 0, 1] = 1 := by decide
        have h02 : lorentzianSepCoeffNat ![2, 0, 2] = 1 := by decide
        have h10 : lorentzianSepCoeffNat ![2, 1, 0] = 1 := by decide
        have h11 : lorentzianSepCoeffNat ![2, 1, 1] = 0 := by decide
        have h12 : lorentzianSepCoeffNat ![2, 1, 2] = 1 := by decide
        have h20 : lorentzianSepCoeffNat ![2, 2, 0] = 1 := by decide
        have h21 : lorentzianSepCoeffNat ![2, 2, 1] = 1 := by decide
        have h22 : lorentzianSepCoeffNat ![2, 2, 2] = 2 := by decide
        rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
        push_cast; ring
      change qf (hessian (deriv 2 lorentzianSepTensor)) x ≤ 0
      rw [hqf]; nlinarith [sq_nonneg (x 0 - x 1)]
  · have hnat_eval : ∀ x : Counts 3,
        tensorCountLaw lorentzianSepTensor x =
        ((∑ a : Fin 3 → Fin 3, if occupancy a = x then lorentzianSepCoeffNat a else 0 : ℕ) : ℝ) := by
      intro x; unfold tensorCountLaw lorentzianSepTensor
      push_cast; refine Finset.sum_congr rfl fun a _ => by split_ifs <;> rfl
    have h00 : tensorCountLaw lorentzianSepTensor ![0, 0, 3] = 2 := by
      rw [hnat_eval]; norm_cast
    have h10 : tensorCountLaw lorentzianSepTensor ![1, 0, 2] = 3 := by
      rw [hnat_eval]; norm_cast
    have h01 : tensorCountLaw lorentzianSepTensor ![0, 1, 2] = 3 := by
      rw [hnat_eval]; norm_cast
    have h11 : tensorCountLaw lorentzianSepTensor ![1, 1, 1] = 6 := by
      rw [hnat_eval]; norm_cast
    intro hrr2
    have h := hrr2 0 1 0 1 (by omega) (by omega)
    simp only [Nat.sub_zero, show 3 - 1 - 1 = 1 by omega, show 3 - 1 = 2 by omega] at h
    rw [h00, h11, h10, h01] at h
    linarith
  · intro hnc
    unfold negCovCounts at hnc
    have hsum_fn : ∀ (F : Counts 3 → ℝ),
        (∑ x ∈ validCounts 3 3, tensorCountLaw lorentzianSepTensor x * F x) =
        ∑ a : Fin 3 → Fin 3, lorentzianSepTensor.coeff a * F (occupancy a) := by
      intro F
      unfold tensorCountLaw
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (occupancy a)]
      · simp
      · intro x _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (occupancy_mem_validCounts a) h
    have hZ : (∑ x ∈ validCounts 3 3, tensorCountLaw lorentzianSepTensor x) = 14 := by
      have := hsum_fn (fun _ => 1)
      simp only [mul_one] at this
      rw [this]
      change (∑ a : Fin 3 → Fin 3, (lorentzianSepCoeffNat a : ℝ)) = 14
      norm_cast
    have hX0 : (∑ x ∈ validCounts 3 3, tensorCountLaw lorentzianSepTensor x * (x 0 : ℝ)) = 9 := by
      rw [hsum_fn]
      change (∑ a : Fin 3 → Fin 3, (lorentzianSepCoeffNat a : ℝ) * (occupancy a 0 : ℝ)) = 9
      norm_cast
    have hX1 : (∑ x ∈ validCounts 3 3, tensorCountLaw lorentzianSepTensor x * (x 1 : ℝ)) = 9 := by
      rw [hsum_fn]
      change (∑ a : Fin 3 → Fin 3, (lorentzianSepCoeffNat a : ℝ) * (occupancy a 1 : ℝ)) = 9
      norm_cast
    have hX01 : (∑ x ∈ validCounts 3 3, tensorCountLaw lorentzianSepTensor x * ((x 0 : ℝ) * (x 1 : ℝ))) = 6 := by
      rw [hsum_fn]
      change (∑ a : Fin 3 → Fin 3, (lorentzianSepCoeffNat a : ℝ) * ((occupancy a 0 : ℝ) * (occupancy a 1 : ℝ))) = 6
      norm_cast
    rw [hZ, hX0, hX1, hX01] at hnc
    linarith

/-! ## Part 5: Theorem C — Exact Sharpness of Uniform Ambassador (`λ_c = 1`) -/

def amb2x2 (lam w00 w10 w01 w11 : ℝ) (a b : Fin 2) : ℝ :=
  match a, b with
  | 0, 0 => w00
  | 1, 1 => w11
  | 1, 0 => (w10 + w01) * (lam / (1 + lam))
  | 0, 1 => (w10 + w01) * (1 / (1 + lam))

/-- **THEOREM C1 (`ambassador_exact_threshold_one`)**:
For the 2-card Ambassador kernel on the uniform prior `(1, 1, 1, 1)`, the exact `RR2` minor is
`W(0,0)*W(1,1) - W(1,0)*W(0,1) = (λ - 1)² / (1 + λ)²`, which is nonpositive iff **`λ = 1`**. -/
theorem ambassador_exact_threshold_one (lam : ℝ) (hlam : 0 < lam) :
    amb2x2 lam 1 1 1 1 0 0 * amb2x2 lam 1 1 1 1 1 1 -
      amb2x2 lam 1 1 1 1 1 0 * amb2x2 lam 1 1 1 1 0 1 =
    (lam - 1) ^ 2 / (1 + lam) ^ 2 ∧
    (amb2x2 lam 1 1 1 1 0 0 * amb2x2 lam 1 1 1 1 1 1 ≤
      amb2x2 lam 1 1 1 1 1 0 * amb2x2 lam 1 1 1 1 0 1 ↔ lam = 1) := by
  have hden : 1 + lam ≠ 0 := by linarith
  have heq : amb2x2 lam 1 1 1 1 0 0 * amb2x2 lam 1 1 1 1 1 1 -
      amb2x2 lam 1 1 1 1 1 0 * amb2x2 lam 1 1 1 1 0 1 =
      (lam - 1) ^ 2 / (1 + lam) ^ 2 := by
    simp only [amb2x2]
    field_simp [hden]
    ring
  refine ⟨heq, ?_⟩
  constructor
  · intro hle
    have h0 : (lam - 1) ^ 2 / (1 + lam) ^ 2 ≤ 0 := by linarith
    have hsq : (lam - 1) ^ 2 ≤ 0 := by
      have hp : 0 < (1 + lam) ^ 2 := by positivity
      exact (div_le_iff₀ hp).mp h0 |>.trans (by simp)
    have : lam - 1 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    linarith
  · intro h1; subst h1
    linarith [show (1 - 1 : ℝ) ^ 2 / (1 + 1) ^ 2 = 0 by norm_num]

/-- **THEOREM C2 (`ambassador_hypergeom_pos_cov_of_ne_one`)**:
For **every** preference weight `λ > 0` with `λ ≠ 1`, there exists an **unconditioned**
3-urn multivariate hypergeometric Coup deal (`h_0 = 1, h_d = 1, h_1 = 2K, m = K + 1`)
such that a single Ambassador move `A_{0 ↔ d}^{(λ, 1)}` creates **strictly positive covariance**
`Cov(D_0, D_d) > 0`! Thus `λ_c = 1` is exact even for unconditioned Coup deals. -/
theorem ambassador_hypergeom_pos_cov_of_ne_one (lam : ℝ) (hlam : 0 < lam) (hne : lam ≠ 1) :
    ∃ K : ℕ, 1 ≤ K ∧
      let w00 : ℝ := (Nat.choose (2 * K) (K + 1) : ℝ)
      let w10 : ℝ := (Nat.choose (2 * K) K : ℝ)
      let w01 : ℝ := (Nat.choose (2 * K) K : ℝ)
      let w11 : ℝ := (Nat.choose (2 * K) (K - 1) : ℝ)
      let W := amb2x2 lam w00 w10 w01 w11
      W 1 0 * W 0 1 < W 0 0 * W 1 1 := by
  have hdiff : 0 < (lam - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hden : 0 < (1 + lam) ^ 2 := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * (1 + lam) ^ 2 / (lam - 1) ^ 2 + 1)
  have hK1 : 1 ≤ K := by
    have hnn : 0 ≤ 2 * (1 + lam) ^ 2 / (lam - 1) ^ 2 := by positivity
    have : (1 : ℝ) < (K : ℝ) := by linarith
    exact_mod_cast le_of_lt this
  refine ⟨K, hK1, ?_⟩
  dsimp only [amb2x2]
  have hsym : Nat.choose (2 * K) (K + 1) = Nat.choose (2 * K) (K - 1) := by
    rw [← Nat.choose_symm (by omega : K - 1 ≤ 2 * K), show 2 * K - (K - 1) = K + 1 by omega]
  have hrec : (K + 1) * Nat.choose (2 * K) (K + 1) = K * Nat.choose (2 * K) K := by
    have h := Nat.choose_succ_right_eq (2 * K) K
    rw [show 2 * K - K = K by omega] at h
    linarith
  have hrecR : ((K : ℝ) + 1) * (Nat.choose (2 * K) (K + 1) : ℝ) = (K : ℝ) * (Nat.choose (2 * K) K : ℝ) := by
    exact_mod_cast hrec
  have hCpos : (0 : ℝ) < (Nat.choose (2 * K) K : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : K ≤ 2 * K)
  have hK1R : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  rw [← hsym]
  have hratio : (Nat.choose (2 * K) (K + 1) : ℝ) = ((K : ℝ) / ((K : ℝ) + 1)) * (Nat.choose (2 * K) K : ℝ) := by
    field_simp [ne_of_gt hK1R]; linarith
  rw [hratio]
  have hstep : 4 * lam / (1 + lam) ^ 2 < ((K : ℝ) / ((K : ℝ) + 1)) ^ 2 := by
    have hK_mul : 2 * (1 + lam) ^ 2 < ((K : ℝ) - 1) * (lam - 1) ^ 2 := by
      have := (div_lt_iff₀ hdiff).mp (show 2 * (1 + lam) ^ 2 / (lam - 1) ^ 2 < (K : ℝ) - 1 by linarith)
      linarith
    have h1 : (2 * (K : ℝ) + 1) * (1 + lam) ^ 2 < ((K : ℝ) + 1) ^ 2 * (lam - 1) ^ 2 := by
      have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      nlinarith
    rw [div_pow, div_lt_div_iff₀ hden (sq_pos_of_pos hK1R)]
    nlinarith
  have hCsq : 0 < (Nat.choose (2 * K) K : ℝ) ^ 2 := sq_pos_of_pos hCpos
  have hLHS : ((Nat.choose (2 * K) K : ℝ) + (Nat.choose (2 * K) K : ℝ)) * (lam / (1 + lam)) *
      (((Nat.choose (2 * K) K : ℝ) + (Nat.choose (2 * K) K : ℝ)) * (1 / (1 + lam))) =
      (4 * lam / (1 + lam) ^ 2) * (Nat.choose (2 * K) K : ℝ) ^ 2 := by
    have h1l : 1 + lam ≠ 0 := by linarith
    field_simp [h1l]; ring
  have hRHS : ((K : ℝ) / ((K : ℝ) + 1) * (Nat.choose (2 * K) K : ℝ)) *
      ((K : ℝ) / ((K : ℝ) + 1) * (Nat.choose (2 * K) K : ℝ)) =
      ((K : ℝ) / ((K : ℝ) + 1)) ^ 2 * (Nat.choose (2 * K) K : ℝ) ^ 2 := by ring
  rw [hLHS, hRHS]
  exact mul_lt_mul_of_pos_right hstep hCsq

/-! ## Part 6: Theorem D — Full-Deck Uniform Ambassador (`λ = 1, h_d = r`) Preserves Full CNA -/

/-- The pooled weight `Ψ(s)` of Full-Deck Uniform Ambassador (`λ = 1, h_d = r`) for player `p`
    (hand size `hp`, prior `Ordered` weight `wp`) and deck `d` (size `r`, prior `Ordered` weight `wd`). -/
def fullDeckAmbWeight (hp r : ℕ) (wp wd : ℕ → ℝ) (s : ℕ) : ℝ :=
  if s ≤ hp + r then
    (∑ dp ∈ Finset.range (s + 1),
        (Nat.choose hp dp : ℝ) * wp dp * ((Nat.choose r (s - dp) : ℝ) * wd (s - dp))) /
      (Nat.choose (hp + r) s : ℝ)
  else 0

lemma fullDeckAmbWeight_nonneg (hp r : ℕ) {wp wd : ℕ → ℝ}
    (hwp0 : ∀ k, 0 ≤ wp k) (hwd0 : ∀ k, 0 ≤ wd k) (s : ℕ) :
    0 ≤ fullDeckAmbWeight hp r wp wd s := by
  unfold fullDeckAmbWeight
  split_ifs with hs
  · refine div_nonneg (Finset.sum_nonneg fun dp _ => ?_) (Nat.cast_nonneg _)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hwp0 _))
      (mul_nonneg (Nat.cast_nonneg _) (hwd0 _))
  · exact le_refl 0

private lemma ordered_rev (M : ℕ) {w : ℕ → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hwo : Ordered w) :
    Ordered (fun k => if k ≤ M then w (M - k) else 0) := by
  intro i j hij
  dsimp only
  by_cases hj : j + 1 ≤ M
  · rw [if_pos (by omega), if_pos hj, if_pos (by omega), if_pos (by omega)]
    have h := hwo (M - (j + 1)) (M - (i + 1)) (by omega)
    rw [show M - (i + 1) + 1 = M - i by omega, show M - (j + 1) + 1 = M - j by omega] at h
    linarith
  · rw [if_neg hj, mul_zero]
    split_ifs <;> first | exact le_refl 0 | exact mul_nonneg (hw0 _) (hw0 _) | exact mul_zero _ | simp

/-- **THEOREM D1 (`fullDeckAmbWeight_ordered`)**:
For all `h_p, r` and all nonnegative `Ordered` prior weights `wp, wd`, the Full-Deck Uniform
Ambassador pooled weight `fullDeckAmbWeight hp r wp wd` is `Ordered`!
Proved cleanly by reducing directly to `tilted_marginal_ulc` (Brändén–Huh ULC) on `h_p + r`
balls in 3 urns. -/
theorem fullDeckAmbWeight_ordered (hp r : ℕ) {wp wd : ℕ → ℝ}
    (hwp0 : ∀ k, 0 ≤ wp k) (hwd0 : ∀ k, 0 ≤ wd k)
    (hwpo : Ordered wp) (hwdo : Ordered wd) :
    Ordered (fullDeckAmbWeight hp r wp wd) := by
  let p : Fin (hp + r) → Fin 3 → ℝ := fun idx j =>
    if idx.val < hp then (if j = 0 ∨ j = 2 then 1 else 0)
    else (if j = 1 ∨ j = 2 then 1 else 0)
  let w : Fin 3 → ℕ → ℝ := fun j k =>
    match j with
    | 0 => if k ≤ hp then wp (hp - k) else 0
    | 1 => if k ≤ r then wd (r - k) else 0
    | 2 => 1
  have hp_nn : ∀ idx j, 0 ≤ p idx j := fun idx j => by
    dsimp [p]; split_ifs <;> norm_num
  have hw_nn : ∀ j k, 0 ≤ w j k := by
    intro j k
    fin_cases j
    · dsimp [w]; split_ifs; exact hwp0 _; exact le_refl 0
    · dsimp [w]; split_ifs; exact hwd0 _; exact le_refl 0
    · dsimp [w]; norm_num
  have hw_ord : ∀ j, Ordered (w j) := fun j => by
    fin_cases j
    · exact ordered_rev hp hwp0 hwpo
    · exact ordered_rev r hwd0 hwdo
    · intro i j _; simp [w]
  have hulc := tilted_marginal_ulc p hp_nn w hw_nn hw_ord 2
  -- Show rawMarg p w 2 s = ∑ dp ∈ range (s + 1), C(hp, dp) * wp dp * (C(r, s - dp) * wd (s - dp))
  have hraw_eq : ∀ s ≤ hp + r,
      rawMarg p w 2 s =
      ∑ dp ∈ Finset.range (s + 1),
        (Nat.choose hp dp : ℝ) * wp dp * ((Nat.choose r (s - dp) : ℝ) * wd (s - dp)) := by
    intro s hs
    unfold rawMarg
    -- Any assignment a with nonzero product has first hp entries in {0, 2} and last r entries in {1, 2}
    let S₁ : Finset (Fin (hp + r)) := Finset.univ.filter (fun idx => idx.val < hp)
    let S₂ : Finset (Fin (hp + r)) := Finset.univ.filter (fun idx => hp ≤ idx.val)
    have hS₁_card : S₁.card = hp := by
      refine (Finset.card_bij (fun idx h => (⟨idx.val, (Finset.mem_filter.mp h).2⟩ : Fin hp))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using h))
        (fun i _ => ⟨⟨i.val, by omega⟩, by simp [S₁], rfl⟩)).trans (by simp)
    have hS₂_card : S₂.card = r := by
      refine (Finset.card_bij (fun idx h => (⟨idx.val - hp, by
          simp only [S₂, Finset.mem_filter] at h; omega⟩ : Fin r))
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => by
          simp only [S₂, Finset.mem_filter] at ha hb
          have hv : a.val - hp = b.val - hp := by simpa using h
          exact Fin.ext (by omega))
        (fun i _ => ⟨⟨hp + i.val, by omega⟩, by simp [S₂], by ext; simp⟩)).trans (by simp)
    -- Bijection between valid assignments a (with nonzero prod p) and pairs (A, B) of subsets A ⊆ S₁, B ⊆ S₂
    let ofPair : Finset (Fin (hp + r)) × Finset (Fin (hp + r)) → (Fin (hp + r) → Fin 3) :=
      fun ⟨A, B⟩ idx =>
        if idx.val < hp then (if idx ∈ A then 2 else 0)
        else (if idx ∈ B then 2 else 1)
    have hvalid_iff : ∀ a : Fin (hp + r) → Fin 3,
        (∏ idx : Fin (hp + r), p idx (a idx)) =
        if (∀ idx, idx.val < hp → a idx = 0 ∨ a idx = 2) ∧ (∀ idx, hp ≤ idx.val → a idx = 1 ∨ a idx = 2)
        then 1 else 0 := by
      intro a
      by_cases h : (∀ idx, idx.val < hp → a idx = 0 ∨ a idx = 2) ∧ (∀ idx, hp ≤ idx.val → a idx = 1 ∨ a idx = 2)
      · rw [if_pos h]
        refine Finset.prod_eq_one fun idx _ => ?_
        dsimp [p]
        by_cases hlt : idx.val < hp
        · rw [if_pos hlt, if_pos (h.1 idx hlt)]
        · rw [if_neg hlt, if_pos (h.2 idx (by omega))]
      · rw [if_neg h]
        have hex : ∃ idx : Fin (hp + r), p idx (a idx) = 0 := by
          by_contra hall; push Not at hall
          apply h; constructor
          · intro idx hlt
            have := hall idx; dsimp [p] at this; rw [if_pos hlt] at this
            by_contra hnot; rw [if_neg hnot] at this; exact this rfl
          · intro idx hge
            have := hall idx; dsimp [p] at this; rw [if_neg (by omega)] at this
            by_contra hnot; rw [if_neg hnot] at this; exact this rfl
        obtain ⟨idx₀, hidx₀⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ idx₀) hidx₀
    -- Sum over valid a equals sum over (A, B) ∈ powerset S₁ × powerset S₂
    have hsum_pairs : (∑ a : Fin (hp + r) → Fin 3,
          if occupancy a 2 = s then
            (∏ idx, p idx (a idx)) * (∏ z ∈ Finset.univ.erase (2 : Fin 3), w z (occupancy a z))
          else 0) =
        ∑ P ∈ S₁.powerset ×ˢ S₂.powerset,
          if P.1.card + P.2.card = s then wp P.1.card * wd P.2.card else 0 := by
      rw [show (∑ a : Fin (hp + r) → Fin 3,
            if occupancy a 2 = s then
              (∏ idx, p idx (a idx)) * (∏ z ∈ Finset.univ.erase (2 : Fin 3), w z (occupancy a z))
            else 0) =
          ∑ a ∈ Finset.univ.filter (fun a : Fin (hp + r) → Fin 3 =>
              (∀ idx, idx.val < hp → a idx = 0 ∨ a idx = 2) ∧ (∀ idx, hp ≤ idx.val → a idx = 1 ∨ a idx = 2)),
            if occupancy a 2 = s then ∏ z ∈ Finset.univ.erase (2 : Fin 3), w z (occupancy a z) else 0 by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hvalid_iff a]
        split_ifs <;> simp]
      symm
      refine Finset.sum_bij (fun P _ => ofPair P) ?_ ?_ ?_ ?_
      · intro P _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ofPair]
        constructor
        · intro idx hlt; rw [if_pos hlt]; split_ifs <;> simp
        · intro idx hge; rw [if_neg (by omega)]; split_ifs <;> simp
      · intro P₁ hP₁ P₂ hP₂ heq
        simp only [Finset.mem_product, Finset.mem_powerset] at hP₁ hP₂
        ext idx
        · constructor
          · intro h1
            have hlt : idx.val < hp := (Finset.mem_filter.mp (hP₁.1 h1)).2
            have hv := congrFun heq idx
            simp only [ofPair, hlt, ↓reduceIte, h1] at hv
            by_contra h2; simp [h2] at hv
          · intro h2
            have hlt : idx.val < hp := (Finset.mem_filter.mp (hP₂.1 h2)).2
            have hv := congrFun heq idx
            simp only [ofPair, hlt, ↓reduceIte, h2] at hv
            by_contra h1; simp [h1] at hv
        · constructor
          · intro h1
            have hge : hp ≤ idx.val := (Finset.mem_filter.mp (hP₁.2 h1)).2
            have hv := congrFun heq idx
            simp only [ofPair, show ¬ idx.val < hp by omega, ↓reduceIte, h1] at hv
            by_contra h2; simp [h2] at hv
          · intro h2
            have hge : hp ≤ idx.val := (Finset.mem_filter.mp (hP₂.2 h2)).2
            have hv := congrFun heq idx
            simp only [ofPair, show ¬ idx.val < hp by omega, ↓reduceIte, h2] at hv
            by_contra h1; simp [h1] at hv
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        refine ⟨(S₁.filter (fun idx => a idx = 2), S₂.filter (fun idx => a idx = 2)),
          Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
            Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩, ?_⟩
        funext idx
        dsimp [ofPair]
        by_cases hlt : idx.val < hp
        · rw [if_pos hlt]
          rcases ha.1 idx hlt with h0 | h2
          · rw [if_neg (by simp [h0]), h0]
          · rw [if_pos (by simp [S₁, hlt, h2]), h2]
        · rw [if_neg hlt]
          rcases ha.2 idx (by omega) with h1 | h2
          · rw [if_neg (by simp [h1]), h1]
          · rw [if_pos (by simp [S₂, show hp ≤ idx.val by omega, h2]), h2]
      · intro P hP
        simp only [Finset.mem_product, Finset.mem_powerset] at hP
        have hdisj : Disjoint P.1 P.2 := by
          rw [Finset.disjoint_left]; intro idx h1 h2
          have hlt := (Finset.mem_filter.mp (hP.1 h1)).2
          have hge := (Finset.mem_filter.mp (hP.2 h2)).2
          omega
        have hocc2 : occupancy (ofPair P) 2 = P.1.card + P.2.card := by
          unfold occupancy
          have hset : Finset.univ.filter (fun idx => ofPair P idx = 2) = P.1 ∪ P.2 := by
            ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ofPair]
            by_cases hlt : idx.val < hp
            · rw [if_pos hlt]
              have hnot2 : idx ∉ P.2 := fun h => by have := (Finset.mem_filter.mp (hP.2 h)).2; omega
              simp [hnot2]
            · rw [if_neg hlt]
              have hnot1 : idx ∉ P.1 := fun h => by have := (Finset.mem_filter.mp (hP.1 h)).2; omega
              simp [hnot1]
          rw [hset, Finset.card_union_of_disjoint hdisj]
        have hocc0 : occupancy (ofPair P) 0 = hp - P.1.card := by
          unfold occupancy
          have hset : Finset.univ.filter (fun idx => ofPair P idx = 0) = S₁ \ P.1 := by
            ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, S₁, ofPair]
            by_cases hlt : idx.val < hp
            · rw [if_pos hlt]; split_ifs with h1 <;> simp [hlt, h1]
            · rw [if_neg hlt]; split_ifs <;> simp [hlt]
          rw [hset, Finset.card_sdiff_of_subset hP.1, hS₁_card]
        have hocc1 : occupancy (ofPair P) 1 = r - P.2.card := by
          unfold occupancy
          have hset : Finset.univ.filter (fun idx => ofPair P idx = 1) = S₂ \ P.2 := by
            ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, S₂, ofPair]
            by_cases hlt : idx.val < hp
            · rw [if_pos hlt]; split_ifs <;> (simp; try omega)
            · rw [if_neg hlt]; split_ifs with h2 <;> simp [show hp ≤ idx.val by omega, h2]
          rw [hset, Finset.card_sdiff_of_subset hP.2, hS₂_card]
        have hP1_le : P.1.card ≤ hp := by
          have := Finset.card_le_card hP.1; omega
        have hP2_le : P.2.card ≤ r := by
          have := Finset.card_le_card hP.2; omega
        have herase : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
        rw [hocc2, herase, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1), hocc0, hocc1]
        dsimp [w]
        rw [if_pos (Nat.sub_le hp _), if_pos (Nat.sub_le r _),
          Nat.sub_sub_self hP1_le, Nat.sub_sub_self hP2_le]
    rw [hsum_pairs, Finset.sum_product]
    -- Group sum over A ∈ powerset S₁, B ∈ powerset S₂ by dp = A.card
    have hgroup : (∑ A ∈ S₁.powerset, ∑ B ∈ S₂.powerset,
          if A.card + B.card = s then wp A.card * wd B.card else 0) =
        ∑ dp ∈ Finset.range (s + 1),
          (∑ A ∈ S₁.powerset.filter (fun A => A.card = dp),
            ∑ B ∈ S₂.powerset.filter (fun B => B.card = s - dp),
              wp dp * wd (s - dp)) := by
      have hinner : ∀ A ∈ S₁.powerset,
          (∑ B ∈ S₂.powerset, if A.card + B.card = s then wp A.card * wd B.card else 0) =
          ∑ dp ∈ Finset.range (s + 1),
            if A.card = dp then
              ∑ B ∈ S₂.powerset.filter (fun B => B.card = s - dp), wp dp * wd (s - dp)
            else 0 := by
        intro A _
        by_cases hAs : A.card ≤ s
        · rw [Finset.sum_eq_single A.card
            (fun dp _ hne => if_neg (Ne.symm hne))
            (fun h => absurd (Finset.mem_range.mpr (by omega)) h), if_pos rfl]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun B _ => ?_
          by_cases hB : B.card = s - A.card
          · rw [if_pos (by omega), if_pos hB, hB]
          · rw [if_neg (by omega), if_neg hB]
        · rw [Finset.sum_eq_zero fun B _ => if_neg (by omega)]
          symm
          exact Finset.sum_eq_zero fun dp hdp => if_neg (by simp only [Finset.mem_range] at hdp; omega)
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun dp _ => by rw [← Finset.sum_filter]
    rw [hgroup]
    refine Finset.sum_congr rfl fun dp _ => ?_
    simp_rw [Finset.sum_const, nsmul_eq_mul]
    rw [show S₁.powerset.filter (fun A => A.card = dp) = S₁.powersetCard dp by
          ext A; simp [Finset.mem_powersetCard],
        show S₂.powerset.filter (fun B => B.card = s - dp) = S₂.powersetCard (s - dp) by
          ext B; simp [Finset.mem_powersetCard],
        Finset.card_powersetCard, Finset.card_powersetCard, hS₁_card, hS₂_card]
    ring
  -- Conclude from hulc
  have hfun : fullDeckAmbWeight hp r wp wd =
      fun k => if k ≤ hp + r then rawMarg p w 2 k / ((hp + r).choose k : ℝ) else 0 := by
    funext s
    unfold fullDeckAmbWeight
    split_ifs with hs
    · rw [hraw_eq s hs]
    · rfl
  rw [hfun]
  exact hulc

/-- **THEOREM D2 (`full_deck_uniform_ambassador_cna`)**:
For any hand sizes `h : Fin n → ℕ`, player `p ≠ d` with full-deck draw `r = h d`,
any nonnegative `Ordered` pre-move weights `wp, wd` on `(p, d)` and `w_other` on all other
players, and any nonnegative `Ordered` post-move weights `up, ud` on `(p, d)`,
the post-move count law of Full-Deck Uniform Ambassador (`λ = 1, h_d = r`)
satisfies **full negative association (`negCovCounts`)** — and hence full interval-report CNA! -/
theorem full_deck_uniform_ambassador_cna {m n : ℕ} (h : Fin n → ℕ) (p d : Fin n) (hpd : p ≠ d)
    (wp wd up ud : ℕ → ℝ) (w_other : Fin n → ℕ → ℝ)
    (hwp0 : ∀ k, 0 ≤ wp k) (hwd0 : ∀ k, 0 ≤ wd k)
    (hup0 : ∀ k, 0 ≤ up k) (hud0 : ∀ k, 0 ≤ ud k)
    (hwo0 : ∀ j k, 0 ≤ w_other j k)
    (hwpo : Ordered wp) (hwdo : Ordered wd)
    (hupo : Ordered up) (hudo : Ordered ud)
    (hwoo : ∀ j, Ordered (w_other j))
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    let Ψ := fullDeckAmbWeight (h p) (h d) wp wd
    let ν : Counts n → ℝ := fun x =>
      ((Nat.choose (h p) (x p) : ℝ) * up (x p)) *
      ((Nat.choose (h d) (x d) : ℝ) * ud (x d)) *
      Ψ (x p + x d) *
      ∏ q ∈ (Finset.univ.erase p).erase d, ((Nat.choose (h q) (x q) : ℝ) * w_other q (x q))
    negCovCounts m ν f g := by
  -- Build a 2-level LaminarTree with internal node {p, d} carrying Ψ (which is Ordered by Theorem D1!)
  -- and apply `laminar_poisson_lc_cna`!
  dsimp only
  have hΨ0 : ∀ s, 0 ≤ fullDeckAmbWeight (h p) (h d) wp wd s :=
    fullDeckAmbWeight_nonneg (h p) (h d) hwp0 hwd0
  have hΨo : Ordered (fullDeckAmbWeight (h p) (h d) wp wd) :=
    fullDeckAmbWeight_ordered (h p) (h d) hwp0 hwd0 hwpo hwdo
  -- Construct the LaminarTree: root combines {p, d}-subtree (weight Ψ) with remaining leaves
  let leafW : Fin n → ℕ → ℝ := fun q k =>
    (Nat.choose (h q) k : ℝ) * (if q = p then up k else if q = d then ud k else w_other q k)
  have hplc_leaf : ∀ q : Fin n,
      (∀ k, 0 ≤ (k.factorial : ℝ) * leafW q k) ∧ Ordered (fun k => ((k.factorial : ℝ) * leafW q k) / (k.factorial : ℝ)) := by
    intro q
    have hu0 : ∀ k, 0 ≤ (if q = p then up k else if q = d then ud k else w_other q k) := by
      intro k; split_ifs <;> first | exact hup0 k | exact hud0 k | exact hwo0 q k
    have huo : Ordered (fun k => if q = p then up k else if q = d then ud k else w_other q k) := by
      by_cases hqp : q = p
      · subst hqp; simpa using hupo
      · by_cases hqd : q = d
        · subst hqd; simp only [hqp, ↓reduceIte]; exact hudo
        · simp only [hqp, hqd, ↓reduceIte]; exact hwoo q
    have hbin_ord : Ordered (fun k => (Nat.choose (h q) k : ℝ)) := by
      intro i j hij
      have hnat : Nat.choose (h q) i * Nat.choose (h q) (j + 1) ≤
          Nat.choose (h q) (i + 1) * Nat.choose (h q) j := by
        by_cases hj : j + 1 ≤ h q
        · have h1 := Nat.choose_succ_right_eq (h q) i
          have h2 := Nat.choose_succ_right_eq (h q) j
          have hmul : (i + 1) * (j + 1) * (Nat.choose (h q) i * Nat.choose (h q) (j + 1)) ≤
              (i + 1) * (j + 1) * (Nat.choose (h q) (i + 1) * Nat.choose (h q) j) := by
            calc (i + 1) * (j + 1) * (Nat.choose (h q) i * Nat.choose (h q) (j + 1))
                = (i + 1) * Nat.choose (h q) i * ((j + 1) * Nat.choose (h q) (j + 1)) := by ring
              _ = (i + 1) * Nat.choose (h q) i * ((h q - j) * Nat.choose (h q) j) := by
                  rw [show (j + 1) * Nat.choose (h q) (j + 1) = (h q - j) * Nat.choose (h q) j by linarith]
              _ = (i + 1) * (h q - j) * (Nat.choose (h q) i * Nat.choose (h q) j) := by ring
              _ ≤ (j + 1) * (h q - i) * (Nat.choose (h q) i * Nat.choose (h q) j) := by
                  apply Nat.mul_le_mul_right
                  exact Nat.mul_le_mul (by omega) (by omega)
              _ = (j + 1) * Nat.choose (h q) j * ((h q - i) * Nat.choose (h q) i) := by ring
              _ = (j + 1) * Nat.choose (h q) j * ((i + 1) * Nat.choose (h q) (i + 1)) := by
                  rw [show (i + 1) * Nat.choose (h q) (i + 1) = (h q - i) * Nat.choose (h q) i by linarith]
              _ = (i + 1) * (j + 1) * (Nat.choose (h q) (i + 1) * Nat.choose (h q) j) := by ring
          exact Nat.le_of_mul_le_mul_left hmul (by positivity)
        · rw [Nat.choose_eq_zero_of_lt (show h q < j + 1 by omega)]; simp
      dsimp only
      exact_mod_cast hnat
    constructor
    · intro k; exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hu0 k))
    · have heq : (fun k => ((k.factorial : ℝ) * leafW q k) / (k.factorial : ℝ)) = leafW q := by
        funext k; exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      rw [heq]
      intro a b hab
      dsimp [leafW]
      calc ((Nat.choose (h q) a : ℝ) * _) * ((Nat.choose (h q) (b + 1) : ℝ) * _)
          = ((Nat.choose (h q) a : ℝ) * (Nat.choose (h q) (b + 1) : ℝ)) * (_ * _) := by ring
        _ ≤ ((Nat.choose (h q) (a + 1) : ℝ) * (Nat.choose (h q) b : ℝ)) * (_ * _) :=
            mul_le_mul (hbin_ord a b hab) (huo a b hab)
              (mul_nonneg (hu0 _) (hu0 _)) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        _ = ((Nat.choose (h q) (a + 1) : ℝ) * _) * ((Nat.choose (h q) b : ℝ) * _) := by ring
  -- Build binary LaminarTree by folding remaining leaves onto `pairTree_plc` with constant weight 1
  let leafW_plc : Fin n → ℕ → ℝ := fun q k => (k.factorial : ℝ) * leafW q k
  let pairTree_plc : LaminarTree n :=
    LaminarTree.node (fullDeckAmbWeight (h p) (h d) wp wd)
      (LaminarTree.leaf p (leafW_plc p)) (LaminarTree.leaf d (leafW_plc d))
  let foldLeaves : List (Fin n) → LaminarTree n → LaminarTree n :=
    fun L base => L.foldr (fun q acc => LaminarTree.node (fun _ => 1) (LaminarTree.leaf q (leafW_plc q)) acc) base
  let restList : List (Fin n) := ((Finset.univ.erase p).erase d).toList
  let T_plc : LaminarTree n := foldLeaves restList pairTree_plc
  have hfold_props : ∀ (L : List (Fin n)) (base : LaminarTree n),
      L.Nodup → Disjoint L.toFinset base.leaves → ValidPLC base →
      (foldLeaves L base).leaves = L.toFinset ∪ base.leaves ∧
      ValidPLC (foldLeaves L base) ∧
      (∀ x : Counts n, (foldLeaves L base).weight x =
        (∏ q ∈ L.toFinset, leafW_plc q (x q)) * base.weight x) := by
    intro L base hnd hdisj hbase
    induction L with
    | nil => simp [foldLeaves, hbase]
    | cons a L ih =>
      rw [List.nodup_cons] at hnd
      rw [List.toFinset_cons, Finset.disjoint_insert_left] at hdisj
      obtain ⟨hL_leaves, hL_valid, hL_wt⟩ := ih hnd.2 hdisj.2
      have ha_not_L : a ∉ L.toFinset := by simpa using hnd.1
      have hdisj_a : Disjoint (LaminarTree.leaf a (leafW_plc a)).leaves (foldLeaves L base).leaves := by
        rw [hL_leaves, LaminarTree.leaves, Finset.disjoint_singleton_left, Finset.mem_union]
        exact not_or.mpr ⟨ha_not_L, hdisj.1⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [foldLeaves, List.foldr_cons, LaminarTree.leaves, hL_leaves, List.toFinset_cons]
        ext q; simp [or_assoc]
      · exact ⟨hdisj_a, fun _ => zero_le_one, fun _ _ _ => by simp, hplc_leaf a, hL_valid⟩
      · intro x
        simp only [foldLeaves, List.foldr_cons, LaminarTree.weight, one_mul, hL_wt x,
          List.toFinset_cons, Finset.prod_insert ha_not_L]
        ring
  have hpair_valid : ValidPLC pairTree_plc :=
    ⟨by simp [LaminarTree.leaves, hpd], hΨ0, hΨo, hplc_leaf p, hplc_leaf d⟩
  have hrest_disj : Disjoint restList.toFinset pairTree_plc.leaves := by
    rw [Finset.toList_toFinset]
    simp only [pairTree_plc, LaminarTree.leaves, Finset.disjoint_union_right,
      Finset.disjoint_singleton_right]
    exact ⟨fun h => Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h) rfl,
           fun h => Finset.ne_of_mem_erase h rfl⟩
  obtain ⟨hT_leaves_eq, hT_valid, hT_wt_eq⟩ :=
    hfold_props restList pairTree_plc (Finset.nodup_toList _) hrest_disj hpair_valid
  have hT_leaves : T_plc.leaves = Finset.univ := by
    rw [hT_leaves_eq, Finset.toList_toFinset]
    ext q
    simp only [pairTree_plc, LaminarTree.leaves, Finset.mem_union, Finset.mem_erase,
      Finset.mem_univ, and_true, Finset.mem_singleton, iff_true]
    by_cases hqp : q = p
    · exact Or.inr (Or.inl hqp)
    · by_cases hqd : q = d
      · exact Or.inr (Or.inr hqd)
      · exact Or.inl ⟨hqd, hqp⟩
  have hna := laminar_poisson_lc_cna (m := m) (fun _ : Fin n => (1 : ℝ)) (fun _ => zero_le_one)
    T_plc hT_valid hT_leaves I J hIJ f g hf hg
  have hT_weight : ∀ x : Counts n,
      T_plc.weight x = (∏ q : Fin n, ((x q).factorial : ℝ)) *
        (((Nat.choose (h p) (x p) : ℝ) * up (x p)) *
         ((Nat.choose (h d) (x d) : ℝ) * ud (x d)) *
         fullDeckAmbWeight (h p) (h d) wp wd (x p + x d) *
         ∏ q ∈ (Finset.univ.erase p).erase d, ((Nat.choose (h q) (x q) : ℝ) * w_other q (x q))) := by
    intro x
    rw [hT_wt_eq x, Finset.toList_toFinset]
    have hrest_eq : (∏ q ∈ (Finset.univ.erase p).erase d, leafW_plc q (x q)) =
        (∏ q ∈ (Finset.univ.erase p).erase d, ((x q).factorial : ℝ)) *
        (∏ q ∈ (Finset.univ.erase p).erase d, ((Nat.choose (h q) (x q) : ℝ) * w_other q (x q))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqp : q ≠ p := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)
      have hqd : q ≠ d := Finset.ne_of_mem_erase hq
      simp only [leafW_plc, leafW, hqp, hqd, ↓reduceIte]
    have hpair_sum : (∑ q ∈ pairTree_plc.leaves, x q) = x p + x d := by
      simp [pairTree_plc, LaminarTree.leaves, Finset.sum_pair hpd]
    have hpair_wt : pairTree_plc.weight x =
        fullDeckAmbWeight (h p) (h d) wp wd (x p + x d) *
        (((x p).factorial : ℝ) * ((Nat.choose (h p) (x p) : ℝ) * up (x p))) *
        (((x d).factorial : ℝ) * ((Nat.choose (h d) (x d) : ℝ) * ud (x d))) := by
      have h1 : pairTree_plc.weight x =
          fullDeckAmbWeight (h p) (h d) wp wd (∑ q ∈ pairTree_plc.leaves, x q) *
          leafW_plc p (x p) * leafW_plc d (x d) := rfl
      rw [h1, hpair_sum]
      simp only [leafW_plc, leafW, ↓reduceIte, hpd.symm]
    have hprod_all : (∏ q : Fin n, ((x q).factorial : ℝ)) =
        ((x p).factorial : ℝ) * ((x d).factorial : ℝ) *
        ∏ q ∈ (Finset.univ.erase p).erase d, ((x q).factorial : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
          ← Finset.mul_prod_erase (Finset.univ.erase p) _ (Finset.mem_erase.mpr ⟨hpd.symm, Finset.mem_univ d⟩)]
      ring
    rw [hrest_eq, hpair_wt, hprod_all]
    ring
  have hmass_eq : ∀ a : Fin m → Fin n,
      laminarMass (fun _ : Fin n => (1 : ℝ)) T_plc a =
      (m.factorial : ℝ) * assignLawOfCountLaw
        (fun x => ((Nat.choose (h p) (x p) : ℝ) * up (x p)) *
          ((Nat.choose (h d) (x d) : ℝ) * ud (x d)) *
          fullDeckAmbWeight (h p) (h d) wp wd (x p + x d) *
          ∏ q ∈ (Finset.univ.erase p).erase d, ((Nat.choose (h q) (x q) : ℝ) * w_other q (x q))) a := by
    intro a
    unfold laminarMass assignLawOfCountLaw
    simp only [Finset.prod_const_one, one_mul, hT_weight]
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hmf]
  let ν : Counts n → ℝ := fun x =>
    ((Nat.choose (h p) (x p) : ℝ) * up (x p)) *
    ((Nat.choose (h d) (x d) : ℝ) * ud (x d)) *
    fullDeckAmbWeight (h p) (h d) wp wd (x p + x d) *
    ∏ q ∈ (Finset.univ.erase p).erase d, ((Nat.choose (h q) (x q) : ℝ) * w_other q (x q))
  have hmass_eq' : ∀ a : Fin m → Fin n,
      laminarMass (fun _ : Fin n => (1 : ℝ)) T_plc a = (m.factorial : ℝ) * assignLawOfCountLaw ν a :=
    hmass_eq
  unfold negCov at hna
  unfold negCovCounts
  simp_rw [hmass_eq', Function.comp_apply] at hna
  have h1 := sum_assignLawOfCountLaw (m := m) ν (fun x => f x * g x)
  have h2 := sum_assignLawOfCountLaw (m := m) ν (fun _ => (1 : ℝ))
  have h3 := sum_assignLawOfCountLaw (m := m) ν f
  have h4 := sum_assignLawOfCountLaw (m := m) ν g
  simp only [mul_one] at h2
  have hs0 : (∑ a : Fin m → Fin n, (m.factorial : ℝ) * assignLawOfCountLaw ν a) =
      (m.factorial : ℝ) * ∑ x ∈ validCounts m n, ν x := by
    rw [← Finset.mul_sum, h2]
  have hs1 : (∑ a : Fin m → Fin n, (m.factorial : ℝ) * assignLawOfCountLaw ν a * (f (occupancy a) * g (occupancy a))) =
      (m.factorial : ℝ) * ∑ x ∈ validCounts m n, ν x * (f x * g x) := by
    simp_rw [mul_assoc, ← Finset.mul_sum, h1]
  have hs2 : (∑ a : Fin m → Fin n, (m.factorial : ℝ) * assignLawOfCountLaw ν a * f (occupancy a)) =
      (m.factorial : ℝ) * ∑ x ∈ validCounts m n, ν x * f x := by
    simp_rw [mul_assoc, ← Finset.mul_sum, h3]
  have hs3 : (∑ a : Fin m → Fin n, (m.factorial : ℝ) * assignLawOfCountLaw ν a * g (occupancy a)) =
      (m.factorial : ℝ) * ∑ x ∈ validCounts m n, ν x * g x := by
    simp_rw [mul_assoc, ← Finset.mul_sum, h4]
  rw [hs0, hs1, hs2, hs3] at hna
  have hmf2 : (0 : ℝ) < (m.factorial : ℝ) * (m.factorial : ℝ) := by positivity
  have hmul : ((m.factorial : ℝ) * (m.factorial : ℝ)) *
      ((∑ x ∈ validCounts m n, ν x * (f x * g x)) * (∑ x ∈ validCounts m n, ν x)) ≤
      ((m.factorial : ℝ) * (m.factorial : ℝ)) *
      ((∑ x ∈ validCounts m n, ν x * f x) * (∑ x ∈ validCounts m n, ν x * g x)) := by
    linarith
  exact le_of_mul_le_mul_left hmul hmf2

end IntervalUrns.BoldAdvances
