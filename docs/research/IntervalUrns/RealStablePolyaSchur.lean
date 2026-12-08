import research.IntervalUrns.LorentzianULC
import research.IntervalUrns.BoldAdvances
import research.IntervalUrns.CoupConjectures

/-!
# Pólya–Schur Multipliers, Szegő Composition, and Borcea–Brändén–Liggett CNA
# for Arbitrary Degree `d` and Arbitrary Block Count `n`

This file develops the **all-degree (`d`), all-block (`n ≥ 2`)** real-stability and
Strongly Rayleigh machinery complementing `RealStableMultiBlock.lean`:

1. **Part 1 — Laguerre's Polar Derivative Theorem & Szegő Composition Theorem**:
   - `laguerre_polar_deriv_uhp`: Elementary 15-line proof via convexity of
     `Φ_w(s) = w.im * normSq s + s.im`: if `f : Polynomial ℂ` has `natDegree ≤ d`, `f ≠ 0`,
     and no zeros in the upper half-plane `ℍ`, then for all `α > 0`, `β > 0`, `ζ ∈ ℍ`,
     the polar derivative `α (d f(z) - z f'(z)) + β ζ f'(z)` has no zeros in `ℍ`.
   - `szego_pos_factors_uhp`: Inductive proof of Szegő's composition theorem for any
     real-rooted polynomial `Q(t) = ∏ i : Fin d, (α i + β i * t)` with `α i > 0, β i > 0`.

2. **Part 2 — Borcea–Brändén / Pólya–Schur Real-Stability Preservation & All-`n`, All-`d` `RR₂`**:
   - `realStable_polyaSchur_pos_tilt`: Multiplying a single block `j₀` of any positive
     homogeneous real-stable `T : SymTensor d n` by a Pólya–Schur real-rooted multiplier
     preserves `RealStable` and positivity for **all `n` and all `d`**.
   - `realStable_polyaSchur_rr2`: Taking the `ε → 0⁺` limit on the closed `RR₂` inequality
     extends global 2-coordinate `RR₂` to **all nonnegative** factor pairs `(α, β)` with
     `α + β > 0` across **all `n` blocks simultaneously**, covering:
     - exact count pinnings `B_r = c_r` on arbitrary subsets of blocks,
     - length-2 interval reports `B_r ∈ {c_r, c_r + 1}` with arbitrary nonnegative weights,
     - arbitrary exponential, falling-factorial, rising-factorial, and Pólya–Schur tilts.

3. **Part 3 — Borcea–Brändén–Liggett (2009) Full CNA for All Homogeneous Strongly Rayleigh
   Measures & Arbitrary `n`-Block Partitions**:
   - `stronglyRayleigh_rayleigh_ineq`: Elementary 20-line proof of the Rayleigh inequality
     `c₀₀ c₁₁ ≤ c₁₀ c₀₁` for any homogeneous Strongly Rayleigh measure under arbitrary
     binary coordinate pinnings (`pin0`, `pin1`) and external fields (`c_i ≥ 0`).
   - `stronglyRayleigh_cna`: Full Conditional Negative Association (CNA) for every
     homogeneous Strongly Rayleigh measure on `{0, 1}^N` (all `N`, all `d`), via
     `count_law_NA_of_rr2`.
   - `stronglyRayleigh_block_cna`: For **any `n`-block disjoint partition** of `[N]`
     (`n` arbitrary, `d` arbitrary), the block-count vector `(B₁, …, Bₙ)` satisfies full
     Negative Association under arbitrary coordinate pinnings and external fields.
-/

open scoped BigOperators
open BrandenHuhULC
open IntervalUrns.BoldAdvances
open IntervalUrns.CoupConjectures

namespace IntervalUrns.RealStablePolyaSchur

noncomputable section

/-! ## Part 1: Laguerre's Polar Derivative Theorem & Szegő Composition Theorem -/

/-- Auxiliary identity: for `y = w.im` and `r ≠ w`,
`y * normSq ((w - r)⁻¹) + ((w - r)⁻¹).im = r.im / normSq (w - r)`. -/
lemma phi_inv_sub (w r : ℂ) (hwr : w - r ≠ 0) :
    w.im * Complex.normSq ((w - r)⁻¹) + ((w - r)⁻¹).im = r.im / Complex.normSq (w - r) := by
  rw [Complex.normSq_inv, Complex.inv_im, Complex.sub_im]
  have hpos : Complex.normSq (w - r) ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr hwr)
  field_simp [hpos]
  ring

/-- Elementary real Cauchy–Schwarz: `(∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, (f i)^2`. -/
lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := by
      intro i _
      have hsub : ∀ j ∈ s, (f i - f j) ^ 2 = f i ^ 2 - 2 * f i * f j + f j ^ 2 := fun j _ => by ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ s, 2 * f i * (∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [h2]; ring
  linarith

/-- Cauchy–Schwarz for `Complex.normSq` of a finite sum:
`Complex.normSq (∑ i ∈ s, f i) ≤ s.card * ∑ i ∈ s, Complex.normSq (f i)`. -/
lemma normSq_sum_le_card_mul_sum_normSq {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    Complex.normSq (∑ i ∈ s, f i) ≤ (s.card : ℝ) * ∑ i ∈ s, Complex.normSq (f i) := by
  have hre : (∑ i ∈ s, (f i).re) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i).re ^ 2 :=
    sq_sum_le_card_mul_sum_sq' s (fun i => (f i).re)
  have him : (∑ i ∈ s, (f i).im) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i).im ^ 2 :=
    sq_sum_le_card_mul_sum_sq' s (fun i => (f i).im)
  have hL : Complex.normSq (∑ i ∈ s, f i) =
      (∑ i ∈ s, (f i).re) ^ 2 + (∑ i ∈ s, (f i).im) ^ 2 := by
    rw [Complex.normSq_apply, Complex.re_sum, Complex.im_sum, sq, sq]
  have hR : ∑ i ∈ s, Complex.normSq (f i) =
      (∑ i ∈ s, (f i).re ^ 2) + (∑ i ∈ s, (f i).im ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.normSq_apply, sq, sq]
  rw [hL, hR, mul_add]
  linarith

/-- Multiset version of `normSq_sum_le_card_mul_sum_normSq`:
`Complex.normSq s.sum ≤ s.card * (s.map Complex.normSq).sum`. -/
lemma normSq_multiset_sum_le (s : Multiset ℂ) :
    Complex.normSq s.sum ≤ (s.card : ℝ) * (s.map Complex.normSq).sum := by
  have hlist_C : ∀ l : List ℂ, l.sum = ∑ i : Fin l.length, l.get i := fun l => by
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.sum_cons, ih]
      change a + ∑ i : Fin t.length, t.get i = ∑ i : Fin (t.length + 1), (a :: t).get i
      rw [Fin.sum_univ_succ]; rfl
  have hlist_R : ∀ l : List ℝ, l.sum = ∑ i : Fin l.length, l.get i := fun l => by
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.sum_cons, ih]
      change a + ∑ i : Fin t.length, t.get i = ∑ i : Fin (t.length + 1), (a :: t).get i
      rw [Fin.sum_univ_succ]; rfl
  induction s using Quotient.inductionOn with
  | h l =>
    change Complex.normSq l.sum ≤ (l.length : ℝ) * (l.map Complex.normSq).sum
    rw [hlist_C l, hlist_R (l.map Complex.normSq)]
    have hmap : (∑ i : Fin (l.map Complex.normSq).length, (l.map Complex.normSq).get i) =
        ∑ i : Fin l.length, Complex.normSq (l.get i) := by
      refine Finset.sum_nbij' (fun i => ⟨i.val, by simpa using i.isLt⟩)
        (fun i => ⟨i.val, by simp [i.isLt]⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
        (fun _ _ => by ext; rfl) (fun _ _ => by ext; rfl)
        (fun i _ => by simp)
    rw [hmap]
    simpa [Fintype.card_fin] using
      normSq_sum_le_card_mul_sum_normSq (Finset.univ : Finset (Fin l.length)) (fun i => l.get i)

private lemma eval_multiset_sum' (w : ℂ) (s : Multiset (Polynomial ℂ)) :
    s.sum.eval w = (s.map (Polynomial.eval w)).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma multiset_sum_mul' (s : Multiset ℂ) (c : ℂ) :
    s.sum * c = (s.map (· * c)).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [add_mul, ih]

/-- **Laguerre's Polar Derivative Theorem (1880)** on the upper half-plane `ℍ`:
If `d ≥ 1`, `f : Polynomial ℂ` has `f ≠ 0`, `f.natDegree ≤ d`, and no zeros in `ℍ`,
then for any `α > 0`, `β > 0`, and `ζ ∈ ℍ`, the polar derivative
`α * (d * f - X * f') + β * ζ * f'` has no zeros in `ℍ`. -/
theorem laguerre_polar_deriv_uhp {d : ℕ} (hd : 0 < d) (f : Polynomial ℂ) (hne : f ≠ 0)
    (hdeg : f.natDegree ≤ d) (hno : ∀ w : ℂ, 0 < w.im → f.eval w ≠ 0)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (ζ : ℂ) (hζ : 0 < ζ.im) :
    ∀ w : ℂ, 0 < w.im →
      ((α : ℂ) * ((d : ℂ) * f.eval w - w * (Polynomial.derivative f).eval w) +
        (β : ℂ) * ζ * (Polynomial.derivative f).eval w) ≠ 0 := by
  intro w hw hzero
  have hfw : f.eval w ≠ 0 := hno w hw
  -- If `f'(w) = 0`, then `α * d * f(w) = 0`, impossible since `α > 0`, `d > 0`, `f(w) ≠ 0`.
  by_cases hdf : (Polynomial.derivative f).eval w = 0
  · rw [hdf, mul_zero, sub_zero, mul_zero, add_zero] at hzero
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hα)
    have hdc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd)
    exact hfw ((mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hαc)).resolve_left hdc)
  -- Otherwise `f'(w) ≠ 0`, so `(f'(w) / f(w)) / d = (w - u)⁻¹` where `u = (β / α) * ζ ∈ ℍ`.
  let u : ℂ := ((β / α : ℝ) : ℂ) * ζ
  have hu_im : 0 < u.im := by
    simp only [u, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos (div_pos hβ hα) hζ
  have hwu : w - u ≠ 0 := by
    intro h0
    have hwu_eq : w = u := sub_eq_zero.mp h0
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hα)
    have hwu_alg : (α : ℂ) * w - (β : ℂ) * ζ = 0 := by
      rw [hwu_eq]; simp only [u, Complex.ofReal_div]
      field_simp [hαc]; ring
    have hzero' : (α : ℂ) * (d : ℂ) * f.eval w - ((α : ℂ) * w - (β : ℂ) * ζ) * (Polynomial.derivative f).eval w = 0 := by
      linear_combination hzero
    rw [hwu_alg, zero_mul, sub_zero] at hzero'
    have hdc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd)
    exact hfw ((mul_eq_zero.mp hzero').resolve_left (mul_ne_zero hαc hdc))
  -- Factor `f` into linear factors over `ℂ` to express `f'(w) / f(w) = ∑ r ∈ f.roots, (w - r)⁻¹`.
  have hsplits : f.Splits := IsAlgClosed.splits f
  have hcard : f.roots.card = f.natDegree := hsplits.natDegree_eq_card_roots.symm
  have hfac : Polynomial.C f.leadingCoeff *
      (f.roots.map fun r => Polynomial.X - Polynomial.C r).prod = f :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hprod_eval : ∀ s : Multiset ℂ,
      (s.map fun r => Polynomial.X - Polynomial.C r).prod.eval w =
      (s.map fun r => w - r).prod := by
    intro s; induction s using Multiset.induction with
    | empty => simp
    | cons a s ih => simp [ih]
  have hfw_eq : f.eval w = f.leadingCoeff * (f.roots.map fun r => w - r).prod := by
    conv_lhs => rw [← hfac]
    simp [Polynomial.eval_mul, Polynomial.eval_C, hprod_eval]
  have hprod_ne : (f.roots.map fun r => w - r).prod ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hfw_eq; exact hfw hfw_eq
  have hderiv_eq : (Polynomial.derivative f).eval w =
      f.leadingCoeff * (f.roots.map fun r => ((f.roots.erase r).map fun s => w - s).prod).sum := by
    conv_lhs => rw [← hfac]
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_prod, Polynomial.eval_mul, Polynomial.eval_C, eval_multiset_sum']
    congr 2
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun r _ => ?_
    simp only [Function.comp_apply, Polynomial.derivative_X_sub_C, mul_one, hprod_eval]
  have hlog : (Polynomial.derivative f).eval w / f.eval w =
      (f.roots.map fun r => (w - r)⁻¹).sum := by
    have hmul : (f.roots.map fun r => (w - r)⁻¹).sum * (f.roots.map fun r => w - r).prod =
        (f.roots.map fun r => ((f.roots.erase r).map fun s => w - s).prod).sum := by
      rw [multiset_sum_mul', Multiset.map_map]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun r hr => ?_)
      have hwr : w - r ≠ 0 := by
        intro h0
        have hr_eq : r = w := (sub_eq_zero.mp h0).symm
        subst hr_eq; exact hfw ((Polynomial.mem_roots hne).mp hr)
      have herase : (f.roots.map fun s => w - s).prod =
          (w - r) * ((f.roots.erase r).map fun s => w - s).prod := by
        conv_lhs => rw [← Multiset.cons_erase hr]; simp
      rw [Function.comp_apply, herase, ← mul_assoc, inv_mul_cancel₀ hwr, one_mul]
    rw [div_eq_iff hfw, hderiv_eq, hfw_eq]
    linear_combination -f.leadingCoeff * hmul
  -- From `hzero`, `(f'(w) / f(w)) = d * (w - u)⁻¹`.
  have hsum_eq : (f.roots.map fun r => (w - r)⁻¹).sum = (d : ℂ) * (w - u)⁻¹ := by
    rw [← hlog]
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hα)
    have hwu_alg : (α : ℂ) * (w - u) = (α : ℂ) * w - (β : ℂ) * ζ := by
      simp only [u, Complex.ofReal_div]; field_simp [hαc]
    have hkey : ((α : ℂ) * (w - u)) * (Polynomial.derivative f).eval w = (α : ℂ) * (d : ℂ) * f.eval w := by
      rw [hwu_alg]; linear_combination -hzero
    have hkey2 : (w - u) * (Polynomial.derivative f).eval w = (d : ℂ) * f.eval w :=
      mul_left_cancel₀ hαc (by linear_combination hkey)
    rw [div_eq_iff hfw]
    field_simp [hwu]
    linear_combination hkey2
  -- Now compare `Φ_w(s) = w.im * normSq s + s.im` at `s = (w - u)⁻¹` (strictly `> 0`)
  -- vs. the average of `s_r = (w - r)⁻¹` (each `≤ 0`) padded with `d - f.roots.card` zeros!
  let S : Multiset ℂ := f.roots.map fun r => (w - r)⁻¹
  have hS_card : S.card ≤ d := by simp only [S, Multiset.card_map, hcard]; exact hdeg
  have hS_normSq : Complex.normSq S.sum ≤ (d : ℝ) * (S.map Complex.normSq).sum := by
    have h1 := normSq_multiset_sum_le S
    have h2 : (S.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hS_card
    have hnn : 0 ≤ (S.map Complex.normSq).sum := by
      have : ∀ t : Multiset ℂ, 0 ≤ (t.map Complex.normSq).sum := fun t => by
        induction t using Multiset.induction with
        | empty => simp
        | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons]; linarith [Complex.normSq_nonneg a]
      exact this S
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 hnn)
  -- Each term `r ∈ f.roots` satisfies `w.im * normSq ((w - r)⁻¹) + ((w - r)⁻¹).im ≤ 0`.
  have hS_phi : w.im * (S.map Complex.normSq).sum + S.sum.im ≤ 0 := by
    have him_map : ∀ t : Multiset ℂ, t.sum.im = (t.map Complex.im).sum := fun t => by
      induction t using Multiset.induction with
      | empty => simp
      | cons a t ih => simp [ih]
    have hsum_le : ∀ t : Multiset ℂ, (∀ r ∈ t, r.im ≤ 0 ∧ w - r ≠ 0) →
        w.im * ((t.map fun r => (w - r)⁻¹).map Complex.normSq).sum +
        ((t.map fun r => (w - r)⁻¹).map Complex.im).sum ≤ 0 := by
      intro t ht
      induction t using Multiset.induction with
      | empty => simp
      | cons a t ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, mul_add]
        have ⟨ha_im, ha_ne⟩ := ht a (Multiset.mem_cons_self a t)
        have hterm : w.im * Complex.normSq ((w - a)⁻¹) + ((w - a)⁻¹).im ≤ 0 := by
          rw [phi_inv_sub w a ha_ne]
          exact div_nonpos_of_nonpos_of_nonneg ha_im (Complex.normSq_nonneg _)
        have hrest := ih fun r hr => ht r (Multiset.mem_cons_of_mem hr)
        linarith
    rw [him_map]
    refine hsum_le f.roots fun r hr => ?_
    have hrim : r.im ≤ 0 := by
      by_contra hpos; push Not at hpos
      exact hno r hpos ((Polynomial.mem_roots hne).mp hr)
    have hwr : w - r ≠ 0 := by
      intro h0
      have hrim2 : 0 < (w - r).im := by rw [Complex.sub_im]; linarith
      rw [h0] at hrim2; simp at hrim2
    exact ⟨hrim, hwr⟩
  -- Combine `hS_normSq` and `hS_phi` using `S.sum = d * (w - u)⁻¹`!
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hS_normSq_eq : Complex.normSq S.sum = (d : ℝ) ^ 2 * Complex.normSq ((w - u)⁻¹) := by
    change Complex.normSq ((f.roots.map fun r => (w - r)⁻¹).sum) = _
    rw [hsum_eq, Complex.normSq_mul, Complex.normSq_natCast, sq]
  have hS_im_eq : S.sum.im = (d : ℝ) * ((w - u)⁻¹).im := by
    change ((f.roots.map fun r => (w - r)⁻¹).sum).im = _
    rw [hsum_eq, Complex.mul_im]
    simp
  have hphi_u_le : (d : ℝ) * (w.im * Complex.normSq ((w - u)⁻¹) + ((w - u)⁻¹).im) ≤ 0 := by
    have h1 : w.im * ((d : ℝ) ^ 2 * Complex.normSq ((w - u)⁻¹)) ≤
        (d : ℝ) * (w.im * (S.map Complex.normSq).sum) := by
      have := mul_le_mul_of_nonneg_left hS_normSq (le_of_lt hw)
      rw [hS_normSq_eq] at this
      linarith
    have h2 : w.im * ((d : ℝ) * Complex.normSq ((w - u)⁻¹)) ≤ w.im * (S.map Complex.normSq).sum := by
      nlinarith
    nlinarith [hS_phi, hS_im_eq]
  have hphi_u_pos : 0 < w.im * Complex.normSq ((w - u)⁻¹) + ((w - u)⁻¹).im := by
    rw [phi_inv_sub w u hwu]
    exact div_pos hu_im (Complex.normSq_pos.mpr hwu)
  nlinarith

/-- Binomial-scaled Szegő composition of a degree-`≤ d` polynomial `f` with a multiplier
`w : ℕ → ℝ`: `(szegoComp d f w)(z) = ∑ k ∈ Finset.range (d + 1), f.coeff k * w k * z^k`. -/
def szegoComp (d : ℕ) (f : Polynomial ℂ) (w : ℕ → ℝ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (d + 1), Polynomial.C (f.coeff k * (w k : ℂ)) * Polynomial.X ^ k

lemma eval_szegoComp (d : ℕ) (f : Polynomial ℂ) (w : ℕ → ℝ) (z : ℂ) :
    (szegoComp d f w).eval z =
      ∑ k ∈ Finset.range (d + 1), f.coeff k * (w k : ℂ) * z ^ k := by
  unfold szegoComp
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp [Polynomial.coe_evalRingHom]

/-- Multiplier sequence generated by a product of `d` linear factors `∏ i : Fin d, (α i + β i * t)`:
`factorMult d α β k = ([t^k] ∏ i : Fin d, (α i + β i * t)) / Nat.choose d k`. -/
def factorPoly (d : ℕ) (α β : Fin d → ℝ) : Polynomial ℝ :=
  ∏ i : Fin d, (Polynomial.C (α i) + Polynomial.C (β i) * Polynomial.X)

def factorMult (d : ℕ) (α β : Fin d → ℝ) (k : ℕ) : ℝ :=
  (factorPoly d α β).coeff k / (Nat.choose d k : ℝ)

lemma factorPoly_zero (α β : Fin 0 → ℝ) : factorPoly 0 α β = 1 := by
  simp [factorPoly]

lemma factorPoly_succ (d : ℕ) (α β : Fin (d + 1) → ℝ) :
    factorPoly (d + 1) α β =
      (Polynomial.C (α 0) + Polynomial.C (β 0) * Polynomial.X) *
      factorPoly d (fun i => α i.succ) (fun i => β i.succ) := by
  simp [factorPoly, Fin.prod_univ_succ]

lemma factorPoly_coeff_succ (d : ℕ) (α β : Fin (d + 1) → ℝ) (k : ℕ) :
    (factorPoly (d + 1) α β).coeff k =
      α 0 * (factorPoly d (fun i => α i.succ) (fun i => β i.succ)).coeff k +
      if k = 0 then 0 else β 0 * (factorPoly d (fun i => α i.succ) (fun i => β i.succ)).coeff (k - 1) := by
  rw [factorPoly_succ, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc,
      Polynomial.coeff_C_mul]
  cases k with
  | zero => simp
  | succ k => simp [Polynomial.coeff_X_mul]

lemma factorPoly_natDegree_le : ∀ (d : ℕ) (α β : Fin d → ℝ), (factorPoly d α β).natDegree ≤ d
  | 0, α, β => by simp [factorPoly_zero]
  | d + 1, α, β => by
    rw [factorPoly_succ]
    have h1 : (Polynomial.C (α 0) + Polynomial.C (β 0) * Polynomial.X).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) ?_
      simp only [Polynomial.natDegree_C, zero_le, max_eq_right]
      exact le_trans Polynomial.natDegree_mul_le (by simp)
    have h2 := factorPoly_natDegree_le d (fun i => α i.succ) (fun i => β i.succ)
    exact le_trans Polynomial.natDegree_mul_le (by omega)

lemma factorPoly_coeff_pos (d : ℕ) (α β : Fin d → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (k : ℕ) (hk : k ≤ d) :
    0 < (factorPoly d α β).coeff k := by
  induction d generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; simp [factorPoly]
  | succ d ih =>
    rw [factorPoly_coeff_succ]
    have hα' : ∀ i : Fin d, 0 < α i.succ := fun i => hα i.succ
    have hβ' : ∀ i : Fin d, 0 < β i.succ := fun i => hβ i.succ
    cases k with
    | zero =>
      simp only [↓reduceIte, add_zero]
      exact mul_pos (hα 0) (ih (fun i => α i.succ) (fun i => β i.succ) hα' hβ' 0 (Nat.zero_le _))
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h2 : 0 < β 0 * (factorPoly d (fun i => α i.succ) (fun i => β i.succ)).coeff k :=
        mul_pos (hβ 0) (ih (fun i => α i.succ) (fun i => β i.succ) hα' hβ' k (by omega))
      by_cases hkd : k + 1 ≤ d
      · have h1 : 0 < α 0 * (factorPoly d (fun i => α i.succ) (fun i => β i.succ)).coeff (k + 1) :=
          mul_pos (hα 0) (ih (fun i => α i.succ) (fun i => β i.succ) hα' hβ' (k + 1) hkd)
        linarith
      · have hzero : (factorPoly d (fun i => α i.succ) (fun i => β i.succ)).coeff (k + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (factorPoly_natDegree_le d _ _) (by omega))
        rw [hzero, mul_zero, zero_add]; exact h2

lemma factorMult_pos (d : ℕ) (α β : Fin d → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (k : ℕ) (hk : k ≤ d) :
    0 < factorMult d α β k :=
  div_pos (factorPoly_coeff_pos d α β hα hβ k hk) (Nat.cast_pos.mpr (Nat.choose_pos hk))

/-- **Szegő's Composition Theorem (1922)** for positive linear factors:
If `f : Polynomial ℂ` has `f ≠ 0`, `f.natDegree ≤ d`, and no zeros in `ℍ`, and
`α, β : Fin d → ℝ` satisfy `α i > 0, β i > 0`, then `szegoComp d f (factorMult d α β)`
has no zeros in `ℍ`. -/
theorem szego_pos_factors_uhp : ∀ (d : ℕ) (f : Polynomial ℂ), f ≠ 0 → f.natDegree ≤ d →
    (∀ w : ℂ, 0 < w.im → f.eval w ≠ 0) →
    ∀ (α β : Fin d → ℝ), (∀ i, 0 < α i) → (∀ i, 0 < β i) →
    ∀ ζ : ℂ, 0 < ζ.im → (szegoComp d f (factorMult d α β)).eval ζ ≠ 0
  | 0, f, hne, hdeg, _, α, β, _, _, ζ, _ => by
    rw [eval_szegoComp]
    intro h0
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
      factorMult, factorPoly_zero, Polynomial.coeff_one_zero, Nat.choose_zero_right,
      Nat.cast_one, div_one, Complex.ofReal_one] at h0
    apply hne
    ext k
    cases k with
    | zero => simpa using h0
    | succ k => exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  | d + 1, f, hne, hdeg, hno, α, β, hα, hβ, ζ, hζ => by
    -- Form the degree-`≤ d` Laguerre polar derivative `g = (α 0 * ((d+1)*f - X*f') + β 0 * ζ * f') / (d + 1)`.
    let g : Polynomial ℂ :=
      Polynomial.C ((α 0 : ℂ) / ((d + 1 : ℕ) : ℂ)) * (((d + 1 : ℕ) : ℂ) • f - Polynomial.X * Polynomial.derivative f) +
      Polynomial.C ((β 0 : ℂ) * ζ / ((d + 1 : ℕ) : ℂ)) * Polynomial.derivative f
    have hd1_ne : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    have hg_eval (w : ℂ) : g.eval w =
        ((α 0 : ℂ) * (((d + 1 : ℕ) : ℂ) * f.eval w - w * (Polynomial.derivative f).eval w) +
         (β 0 : ℂ) * ζ * (Polynomial.derivative f).eval w) / ((d + 1 : ℕ) : ℂ) := by
      simp only [g, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_smul, smul_eq_mul]
      field_simp [hd1_ne]
    have hg_no : ∀ w : ℂ, 0 < w.im → g.eval w ≠ 0 := fun w hw => by
      rw [hg_eval w]
      exact div_ne_zero
        (laguerre_polar_deriv_uhp (Nat.succ_pos d) f hne hdeg hno (α 0) (β 0) (hα 0) (hβ 0) ζ hζ w hw)
        hd1_ne
    have hg_ne : g ≠ 0 := by
      intro h0
      have := hg_no Complex.I (by simp)
      rw [h0, Polynomial.eval_zero] at this
      exact this rfl
    have hg_coeff (k : ℕ) : g.coeff k =
        ((α 0 : ℂ) * (((d + 1 : ℕ) : ℂ) - (k : ℂ)) * f.coeff k +
         (β 0 : ℂ) * ζ * ((k + 1 : ℕ) : ℂ) * f.coeff (k + 1)) / ((d + 1 : ℕ) : ℂ) := by
      simp only [g, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
        Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_derivative]
      cases k with
      | zero =>
        simp only [Polynomial.coeff_X_mul_zero, sub_zero, Nat.cast_zero, zero_add]
        field_simp [hd1_ne]; ring
      | succ k =>
        simp only [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
        field_simp [hd1_ne]
        push_cast; ring
    have hg_deg : g.natDegree ≤ d := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      rw [hg_coeff k]
      by_cases hkd : k = d + 1
      · subst hkd
        have hfk1 : f.coeff (d + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hfk1]; simp
      · have hfk : f.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hfk1 : f.coeff (k + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hfk, hfk1]; simp
    -- Exact algebraic identity: `(szegoComp (d+1) f (factorMult (d+1) α β)).eval ζ = (szegoComp d g (factorMult d α' β')).eval ζ`!
    let α' : Fin d → ℝ := fun i => α i.succ
    let β' : Fin d → ℝ := fun i => β i.succ
    have hident : (szegoComp (d + 1) f (factorMult (d + 1) α β)).eval ζ =
        (szegoComp d g (factorMult d α' β')).eval ζ := by
      rw [eval_szegoComp, eval_szegoComp]
      -- Expand `g.coeff k` on RHS and split into `α 0` and `β 0` sums!
      have hrhs_split :
          (∑ k ∈ Finset.range (d + 1), g.coeff k * (factorMult d α' β' k : ℂ) * ζ ^ k) =
          (∑ k ∈ Finset.range (d + 1),
            f.coeff k * ((α 0 * (factorPoly d α' β').coeff k / (Nat.choose (d + 1) k : ℝ) : ℝ) : ℂ) * ζ ^ k) +
          (∑ k ∈ Finset.range (d + 1),
            f.coeff (k + 1) * ((β 0 * (factorPoly d α' β').coeff k / (Nat.choose (d + 1) (k + 1) : ℝ) : ℝ) : ℂ) * ζ ^ (k + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [hg_coeff k]
        unfold factorMult
        have hc1 : (Nat.choose d k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hkd))
        have hc2 : (Nat.choose (d + 1) k : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega)))
        have hc3 : (Nat.choose (d + 1) (k + 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega)))
        -- Two binomial identities:
        -- `(d + 1 - k) * C(d + 1, k) = (d + 1) * C(d, k)`
        -- `(k + 1) * C(d + 1, k + 1) = (d + 1) * C(d, k)`
        have hbin1 : (((d + 1 : ℕ) : ℂ) - (k : ℂ)) / (((d + 1 : ℕ) : ℂ) * (Nat.choose d k : ℂ)) =
            1 / (Nat.choose (d + 1) k : ℂ) := by
          have hnat : (d + 1 - k) * Nat.choose (d + 1) k = (d + 1) * Nat.choose d k := by
            have h1 := Nat.choose_succ_right_eq (d + 1) k
            have h2 : (d + 1) * Nat.choose d k = Nat.choose (d + 1) (k + 1) * (k + 1) := by
              simpa [mul_comm] using Nat.add_one_mul_choose_eq d k
            rw [mul_comm, ← h1, ← h2]
          have hC : (((d + 1 : ℕ) : ℂ) - (k : ℂ)) * (Nat.choose (d + 1) k : ℂ) =
              ((d + 1 : ℕ) : ℂ) * (Nat.choose d k : ℂ) := by
            have hsub : ((d + 1 - k : ℕ) : ℂ) = ((d + 1 : ℕ) : ℂ) - (k : ℂ) := by
              rw [Nat.cast_sub (by omega)]
            rw [← hsub]; exact_mod_cast hnat
          have hc1C : (Nat.choose d k : ℂ) ≠ 0 := by exact_mod_cast hc1
          have hc2C : (Nat.choose (d + 1) k : ℂ) ≠ 0 := by exact_mod_cast hc2
          field_simp [hd1_ne, hc1C, hc2C]
          linear_combination hC
        have hbin2 : ((k + 1 : ℕ) : ℂ) / (((d + 1 : ℕ) : ℂ) * (Nat.choose d k : ℂ)) =
            1 / (Nat.choose (d + 1) (k + 1) : ℂ) := by
          have hnat : (k + 1) * Nat.choose (d + 1) (k + 1) = (d + 1) * Nat.choose d k := by
            simpa [mul_comm] using (Nat.add_one_mul_choose_eq d k).symm
          have hC : ((k + 1 : ℕ) : ℂ) * (Nat.choose (d + 1) (k + 1) : ℂ) =
              ((d + 1 : ℕ) : ℂ) * (Nat.choose d k : ℂ) := by
            exact_mod_cast hnat
          have hc1C : (Nat.choose d k : ℂ) ≠ 0 := by exact_mod_cast hc1
          have hc3C : (Nat.choose (d + 1) (k + 1) : ℂ) ≠ 0 := by exact_mod_cast hc3
          field_simp [hd1_ne, hc1C, hc3C]
          linear_combination hC
        simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, pow_succ]
        have hc1C : (Nat.choose d k : ℂ) ≠ 0 := by exact_mod_cast hc1
        have hc2C : (Nat.choose (d + 1) k : ℂ) ≠ 0 := by exact_mod_cast hc2
        have hc3C : (Nat.choose (d + 1) (k + 1) : ℂ) ≠ 0 := by exact_mod_cast hc3
        calc ((α 0 : ℂ) * (((d + 1 : ℕ) : ℂ) - (k : ℂ)) * f.coeff k +
                (β 0 : ℂ) * ζ * ((k + 1 : ℕ) : ℂ) * f.coeff (k + 1)) / ((d + 1 : ℕ) : ℂ) *
              (((factorPoly d α' β').coeff k : ℂ) / (Nat.choose d k : ℂ)) * ζ ^ k
            = f.coeff k * (α 0 : ℂ) * ((factorPoly d α' β').coeff k : ℂ) *
                ((((d + 1 : ℕ) : ℂ) - (k : ℂ)) / (((d + 1 : ℕ) : ℂ) * (Nat.choose d k : ℂ))) * ζ ^ k +
              f.coeff (k + 1) * (β 0 : ℂ) * ((factorPoly d α' β').coeff k : ℂ) *
                (((k + 1 : ℕ) : ℂ) / (((d + 1 : ℕ) : ℂ) * (Nat.choose d k : ℂ))) * (ζ ^ k * ζ) := by
              field_simp [hd1_ne, hc1C]
          _ = f.coeff k * ((α 0 : ℂ) * ((factorPoly d α' β').coeff k : ℂ) / (Nat.choose (d + 1) k : ℂ)) * ζ ^ k +
              f.coeff (k + 1) * ((β 0 : ℂ) * ((factorPoly d α' β').coeff k : ℂ) / (Nat.choose (d + 1) (k + 1) : ℂ)) * (ζ ^ k * ζ) := by
              rw [hbin1, hbin2]; ring
      rw [hrhs_split]
      -- Match LHS `∑ k ∈ range (d + 2)` against the two `range (d + 1)` sums!
      rw [Finset.sum_range_succ, Finset.sum_range_succ' (f := fun k => f.coeff k * (factorMult (d + 1) α β k : ℂ) * ζ ^ k)]
      -- Wait: even cleaner: split LHS by `factorPoly_coeff_succ` directly!
      have hdeg_fP : (factorPoly d α' β').coeff (d + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (factorPoly_natDegree_le d α' β') (by omega))
      -- Undo the two rewrites and just split `range (d + 2)` cleanly!
      rw [← Finset.sum_range_succ' (f := fun k => f.coeff k * (factorMult (d + 1) α β k : ℂ) * ζ ^ k),
          ← Finset.sum_range_succ]
      have hlhs_split :
          (∑ k ∈ Finset.range (d + 2), f.coeff k * (factorMult (d + 1) α β k : ℂ) * ζ ^ k) =
          (∑ k ∈ Finset.range (d + 2),
            f.coeff k * ((α 0 * (factorPoly d α' β').coeff k / (Nat.choose (d + 1) k : ℝ) : ℝ) : ℂ) * ζ ^ k) +
          (∑ k ∈ Finset.range (d + 2),
            if k = 0 then 0 else
              f.coeff k * ((β 0 * (factorPoly d α' β').coeff (k - 1) / (Nat.choose (d + 1) k : ℝ) : ℝ) : ℂ) * ζ ^ k) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold factorMult
        rw [factorPoly_coeff_succ]
        cases k with
        | zero => simp [α', β']
        | succ k =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_div,
            Complex.ofReal_add, mul_add, add_mul]; rfl
      rw [hlhs_split]
      congr 1
      · rw [Finset.sum_range_succ, hdeg_fP]; simp
      · rw [Finset.sum_range_succ']; simp
    rw [hident]
    exact szego_pos_factors_uhp d g hg_ne hg_deg hg_no α' β' (fun i => hα i.succ) (fun i => hβ i.succ) ζ hζ

/-! ## Part 2: Borcea–Brändén / Pólya–Schur Multiplier Preservation & All-`n`, All-`d` `RR₂` -/

lemma occupancy_comp_perm {d n : ℕ} (a : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) (z : Fin n) :
    occupancy (a ∘ σ) z = occupancy a z := by
  unfold occupancy
  refine Finset.card_bij (fun r _ => σ r) ?_ ?_ ?_
  · intro r hr; simpa using hr
  · intro r₁ _ r₂ _ h; exact σ.injective h
  · intro r hr; exact ⟨σ.symm r, by simpa using hr, by simp⟩

/-- Tilt a single coordinate `j₀ : Fin n` of a symmetric `d`-tensor by a multiplier `w : ℕ → ℝ`. -/
def tiltVar {d n : ℕ} (j₀ : Fin n) (w : ℕ → ℝ) (T : SymTensor d n) : SymTensor d n where
  coeff a := w (occupancy a j₀) * T.coeff a
  symm a σ := by rw [occupancy_comp_perm, T.symm]

/-- Tilt all coordinates of a symmetric `d`-tensor by product multipliers `w : Fin n → ℕ → ℝ`. -/
def tiltVars {d n : ℕ} (w : Fin n → ℕ → ℝ) (T : SymTensor d n) : SymTensor d n where
  coeff a := (∏ z : Fin n, w z (occupancy a z)) * T.coeff a
  symm a σ := by
    have hocc : ∀ z : Fin n, occupancy (a ∘ σ) z = occupancy a z := fun z => occupancy_comp_perm a σ z
    simp only [hocc, T.symm]

/-- Univariate slice polynomial `w ↦ evalC T (Function.update z j₀ w)` of degree `≤ d`. -/
def slicePoly {d n : ℕ} (T : SymTensor d n) (j₀ : Fin n) (z : Fin n → ℂ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (d + 1),
    Polynomial.C (∑ a ∈ Finset.univ.filter (fun a : Fin d → Fin n => occupancy a j₀ = k),
      (T.coeff a : ℂ) * ∏ r ∈ Finset.univ.filter (fun r : Fin d => a r ≠ j₀), z (a r)) *
    Polynomial.X ^ k

lemma slicePoly_coeff {d n : ℕ} (T : SymTensor d n) (j₀ : Fin n) (z : Fin n → ℂ) (k : ℕ) :
    (slicePoly T j₀ z).coeff k =
      if k ≤ d then
        ∑ a ∈ Finset.univ.filter (fun a : Fin d → Fin n => occupancy a j₀ = k),
          (T.coeff a : ℂ) * ∏ r ∈ Finset.univ.filter (fun r : Fin d => a r ≠ j₀), z (a r)
      else 0 := by
  unfold slicePoly
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ d
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp
    · intro b _ hne; exact if_neg (Ne.symm hne)
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbd : b ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    exact if_neg (by omega)

lemma slicePoly_natDegree_le {d n : ℕ} (T : SymTensor d n) (j₀ : Fin n) (z : Fin n → ℂ) :
    (slicePoly T j₀ z).natDegree ≤ d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [slicePoly_coeff, if_neg (by omega)]

lemma prod_update_split {d n : ℕ} (a : Fin d → Fin n) (j₀ : Fin n) (z : Fin n → ℂ) (w : ℂ) :
    (∏ r : Fin d, Function.update z j₀ w (a r)) =
      (∏ r ∈ Finset.univ.filter (fun r : Fin d => a r ≠ j₀), z (a r)) * w ^ occupancy a j₀ := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin d => a r ≠ j₀)]
  congr 1
  · refine Finset.prod_congr rfl fun r hr => ?_
    exact Function.update_of_ne (Finset.mem_filter.mp hr).2 _ _
  · have hfilt : Finset.univ.filter (fun r : Fin d => ¬ a r ≠ j₀) =
        Finset.univ.filter (fun r : Fin d => a r = j₀) := by
      ext r; simp
    rw [hfilt]
    have hconst : ∀ r ∈ Finset.univ.filter (fun r : Fin d => a r = j₀),
        Function.update z j₀ w (a r) = w := fun r hr => by
      rw [(Finset.mem_filter.mp hr).2, Function.update_self]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    rfl

lemma eval_slicePoly {d n : ℕ} (T : SymTensor d n) (j₀ : Fin n) (z : Fin n → ℂ) (w : ℂ) :
    (slicePoly T j₀ z).eval w = evalC T (Function.update z j₀ w) := by
  unfold slicePoly evalC
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
  have hfib : (∑ a : Fin d → Fin n, (T.coeff a : ℂ) * ∏ r : Fin d, Function.update z j₀ w (a r)) =
      ∑ k ∈ Finset.range (d + 1),
        ∑ a ∈ Finset.univ.filter (fun a : Fin d → Fin n => occupancy a j₀ = k),
          (T.coeff a : ℂ) * ∏ r : Fin d, Function.update z j₀ w (a r) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun a _ => ?_) _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (by
      calc occupancy a j₀ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
        _ = d := Fintype.card_fin d)
  rw [hfib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a ha => ?_
  have hcnt : occupancy a j₀ = k := (Finset.mem_filter.mp ha).2
  rw [prod_update_split, hcnt]; ring

lemma eval_szegoComp_slicePoly {d n : ℕ} (T : SymTensor d n) (j₀ : Fin n) (w : ℕ → ℝ)
    (z : Fin n → ℂ) :
    (szegoComp d (slicePoly T j₀ z) w).eval (z j₀) = evalC (tiltVar j₀ w T) z := by
  rw [eval_szegoComp]
  unfold evalC tiltVar
  have hfib : (∑ a : Fin d → Fin n, ((w (occupancy a j₀) * T.coeff a : ℝ) : ℂ) * ∏ r : Fin d, z (a r)) =
      ∑ k ∈ Finset.range (d + 1),
        ∑ a ∈ Finset.univ.filter (fun a : Fin d → Fin n => occupancy a j₀ = k),
          ((w (occupancy a j₀) * T.coeff a : ℝ) : ℂ) * ∏ r : Fin d, z (a r) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun a _ => ?_) _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (by
      calc occupancy a j₀ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
        _ = d := Fintype.card_fin d)
  rw [hfib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [slicePoly_coeff, if_pos hkd, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hcnt : occupancy a j₀ = k := (Finset.mem_filter.mp ha).2
  have hprod : (∏ r : Fin d, z (a r)) =
      (∏ r ∈ Finset.univ.filter (fun r : Fin d => a r ≠ j₀), z (a r)) * (z j₀) ^ k := by
    have := prod_update_split a j₀ z (z j₀)
    simpa [Function.update_eq_self, hcnt] using this
  rw [hcnt, hprod, Complex.ofReal_mul]; ring

/-- **Borcea–Brändén / Pólya–Schur Single-Block Real-Stability Preservation (All `n`, All `d`)**:
For any homogeneous real-stable `T : SymTensor d n`, any block `j₀ : Fin n`, and any positive
linear-factor multiplier `factorMult d α β` (`α i > 0, β i > 0`), `tiltVar j₀ (factorMult d α β) T`
is again homogeneous real-stable. -/
theorem realStable_tiltVar_factorMult {d n : ℕ} (T : SymTensor d n) (hRS : RealStable T)
    (j₀ : Fin n) (α β : Fin d → ℝ) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) :
    RealStable (tiltVar j₀ (factorMult d α β) T) := by
  intro z hz
  rw [← eval_szegoComp_slicePoly]
  have hno : ∀ w : ℂ, 0 < w.im → (slicePoly T j₀ z).eval w ≠ 0 := fun w hw => by
    rw [eval_slicePoly]
    refine hRS (Function.update z j₀ w) fun j => ?_
    by_cases hj : j = j₀
    · subst hj; simpa using hw
    · simp [Function.update_of_ne hj, hz j]
  have hne : slicePoly T j₀ z ≠ 0 := by
    intro h0
    have := hno (z j₀) (hz j₀)
    rw [h0, Polynomial.eval_zero] at this
    exact this rfl
  exact szego_pos_factors_uhp d (slicePoly T j₀ z) hne (slicePoly_natDegree_le T j₀ z) hno
    α β hα hβ (z j₀) (hz j₀)

/-- **Borcea–Brändén / Pólya–Schur Product-Tilt Real-Stability Preservation (All `n`, All `d`)**:
Applying a positive-factor Pólya–Schur multiplier `factorMult d (α j) (β j)` independently to
**every** block `j : Fin n` preserves homogeneous real stability of `T : SymTensor d n`. -/
private lemma symTensor_ext {d n : ℕ} {T₁ T₂ : SymTensor d n}
    (h : ∀ a, T₁.coeff a = T₂.coeff a) : T₁ = T₂ := by
  cases T₁; cases T₂; congr 1; funext a; exact h a

/-- **Borcea–Brändén / Pólya–Schur Product-Tilt Real-Stability Preservation (All `n`, All `d`)**:
Applying a positive-factor Pólya–Schur multiplier `factorMult d (α j) (β j)` independently to
**every** block `j : Fin n` preserves homogeneous real stability of `T : SymTensor d n`. -/
theorem realStable_tiltVars_factorMult {d n : ℕ} (T : SymTensor d n) (hRS : RealStable T)
    (α β : Fin n → Fin d → ℝ) (hα : ∀ j i, 0 < α j i) (hβ : ∀ j i, 0 < β j i) :
    RealStable (tiltVars (fun j => factorMult d (α j) (β j)) T) := by
  suffices hgen : ∀ s : Finset (Fin n),
      RealStable (tiltVars (fun j k => if j ∈ s then factorMult d (α j) (β j) k else 1) T) by
    have heq : tiltVars (fun j => factorMult d (α j) (β j)) T =
        tiltVars (fun j k => if j ∈ (Finset.univ : Finset (Fin n)) then factorMult d (α j) (β j) k else 1) T :=
      symTensor_ext fun a => by simp [tiltVars]
    rw [heq]; exact hgen Finset.univ
  intro s
  induction s using Finset.induction with
  | empty =>
    have heq : tiltVars (fun j k => if j ∈ (∅ : Finset (Fin n)) then factorMult d (α j) (β j) k else 1) T = T :=
      symTensor_ext fun a => by simp [tiltVars]
    rw [heq]; exact hRS
  | insert j₀ s hj₀ ih =>
    have heq : tiltVars (fun j k => if j ∈ insert j₀ s then factorMult d (α j) (β j) k else 1) T =
        tiltVar j₀ (factorMult d (α j₀) (β j₀))
          (tiltVars (fun j k => if j ∈ s then factorMult d (α j) (β j) k else 1) T) := by
      refine symTensor_ext fun a => ?_
      simp only [tiltVars, tiltVar]
      rw [← mul_assoc]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase Finset.univ (fun z => if z ∈ s then factorMult d (α z) (β z) (occupancy a z) else 1) (Finset.mem_univ j₀)]
      simp only [Finset.mem_insert_self, ↓reduceIte, hj₀, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
      simp [Finset.mem_insert, hne]
    rw [heq]
    exact realStable_tiltVar_factorMult _ ih j₀ (α j₀) (β j₀) (hα j₀) (hβ j₀)

/-- Self-contained variable merge `SymTensor d n → SymTensor d 3` mapping `u ↦ 0`, `v ↦ 1`,
and all other coordinates to `2`. -/
def mergePairTensor {d n : ℕ} (u v : Fin n) (T : SymTensor d n) : SymTensor d 3 where
  coeff b := ∑ a ∈ Finset.univ.filter (fun a : Fin d → Fin n =>
      (fun r => if a r = u then (0 : Fin 3) else if a r = v then 1 else 2) = b), T.coeff a
  symm b σ := by
    refine Finset.sum_nbij' (fun a => a ∘ σ.symm) (fun a => a ∘ σ) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      funext r; simpa [Function.comp] using congrFun ha (σ.symm r)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      funext r; simpa [Function.comp] using congrFun ha (σ r)
    · intro a _; funext r; simp
    · intro a _; funext r; simp
    · intro a _; exact (T.symm a σ.symm).symm

lemma evalC_mergePairTensor {d n : ℕ} (u v : Fin n) (T : SymTensor d n) (z : Fin 3 → ℂ) :
    evalC (mergePairTensor u v T) z =
      evalC T (fun j => z (if j = u then 0 else if j = v then 1 else 2)) := by
  unfold evalC mergePairTensor
  let φ : (Fin d → Fin n) → (Fin d → Fin 3) :=
    fun a r => if a r = u then 0 else if a r = v then 1 else 2
  have h1 : (∑ b : Fin d → Fin 3,
      ((∑ a ∈ Finset.univ.filter (fun a => φ a = b), T.coeff a : ℝ) : ℂ) * ∏ r : Fin d, z (b r)) =
      ∑ b : Fin d → Fin 3, ∑ a ∈ Finset.univ.filter (fun a => φ a = b),
        (T.coeff a : ℂ) * ∏ r : Fin d, z (φ a r) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.mp ha).2]
  rw [h1]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

lemma realStable_mergePairTensor {d n : ℕ} (u v : Fin n) (T : SymTensor d n)
    (hRS : RealStable T) : RealStable (mergePairTensor u v T) := by
  intro z hz
  rw [evalC_mergePairTensor]
  exact hRS _ (fun j => hz _)

lemma mergePairTensor_coeff_pos {d n : ℕ} (hn : 3 ≤ n) (u v : Fin n) (huv : u ≠ v)
    (T : SymTensor d n) (hT : ∀ a, 0 < T.coeff a) :
    ∀ b : Fin d → Fin 3, 0 < (mergePairTensor u v T).coeff b := by
  -- Pick a third coordinate `w₀ ≠ u, v`.
  have hex : ∃ w₀ : Fin n, w₀ ≠ u ∧ w₀ ≠ v := by
    have hcard : ({u, v} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    have hlt : ({u, v} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨w₀, _, hw₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨w₀, by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw₀; exact hw₀⟩
  obtain ⟨w₀, hwu, hwv⟩ := hex
  intro b
  let a₀ : Fin d → Fin n := fun r => if b r = 0 then u else if b r = 1 then v else w₀
  have ha₀ : a₀ ∈ Finset.univ.filter (fun a : Fin d → Fin n =>
      (fun r => if a r = u then (0 : Fin 3) else if a r = v then 1 else 2) = b) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    funext r
    have hbr : b r = 0 ∨ b r = 1 ∨ b r = 2 := by
      have := (b r).isLt; omega
    rcases hbr with h0 | h1 | h2
    · simp [a₀, h0]
    · simp [a₀, h1, huv.symm]
    · simp [a₀, h2, hwu, hwv]
  exact Finset.sum_pos (fun a _ => hT a) ⟨a₀, ha₀⟩

lemma pairMarginal_eq_mergePair {d n : ℕ} (u v : Fin n) (huv : u ≠ v)
    (T : SymTensor d n) (i j : ℕ) :
    (∑ x ∈ validCounts d n, if x u = i ∧ x v = j then tensorCountLaw T x else 0) =
      tensorCountLaw (mergePairTensor u v T) (fun k : Fin 3 => if k = 0 then i else if k = 1 then j else d - i - j) := by
  let φ : (Fin d → Fin n) → (Fin d → Fin 3) :=
    fun a r => if a r = u then 0 else if a r = v then 1 else 2
  have hL : (∑ x ∈ validCounts d n, if x u = i ∧ x v = j then tensorCountLaw T x else 0) =
      ∑ a : Fin d → Fin n, if occupancy a u = i ∧ occupancy a v = j then T.coeff a else 0 := by
    have h1 : ∀ x ∈ validCounts d n,
        (if x u = i ∧ x v = j then tensorCountLaw T x else 0) =
        ∑ a : Fin d → Fin n, if occupancy a = x ∧ x u = i ∧ x v = j then T.coeff a else 0 := by
      intro x _
      unfold tensorCountLaw
      by_cases hcond : x u = i ∧ x v = j
      · rw [if_pos hcond]; refine Finset.sum_congr rfl fun a _ => by simp [hcond]
      · rw [if_neg hcond]; symm; refine Finset.sum_eq_zero fun a _ => by simp [hcond]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (occupancy a)]
    · by_cases hcond : occupancy a u = i ∧ occupancy a v = j <;> simp [hcond]
    · intro x _ hne; rw [if_neg]; rintro ⟨heq, _⟩; exact hne heq.symm
    · intro hnot
      exfalso; apply hnot
      rw [mem_validCounts]
      unfold occupancy
      have : (∑ j : Fin n, (Finset.univ.filter (fun r : Fin d => a r = j)).card) =
          (Finset.univ : Finset (Fin d)).card := by
        rw [← Finset.card_biUnion (fun j₁ _ j₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2))]
        congr 1; ext r; simp
      simpa using this
  rw [hL]
  unfold tensorCountLaw mergePairTensor
  have hR : (∑ b : Fin d → Fin 3,
      if occupancy b = (fun k : Fin 3 => if k = 0 then i else if k = 1 then j else d - i - j) then
        ∑ a ∈ Finset.univ.filter (fun a => φ a = b), T.coeff a
      else 0) =
      ∑ b : Fin d → Fin 3, ∑ a ∈ Finset.univ.filter (fun a => φ a = b),
        if occupancy (φ a) = (fun k : Fin 3 => if k = 0 then i else if k = 1 then j else d - i - j)
        then T.coeff a else 0 := by
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : occupancy b = (fun k : Fin 3 => if k = 0 then i else if k = 1 then j else d - i - j)
    · rw [if_pos hb]; refine Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2, if_pos hb]
    · rw [if_neg hb]; symm; refine Finset.sum_eq_zero fun a ha => by rw [(Finset.mem_filter.mp ha).2, if_neg hb]
  rw [hR, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hocc0 : occupancy (φ a) 0 = occupancy a u := by
    unfold occupancy φ
    congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : a r = u
    · simp [h1]
    · by_cases h2 : a r = v <;> simp [h1, h2]
  have hocc1 : occupancy (φ a) 1 = occupancy a v := by
    unfold occupancy φ
    congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : a r = u
    · simp [h1, huv]
    · by_cases h2 : a r = v <;> simp [h1, h2, huv.symm]
  have hocc_sum : occupancy (φ a) 0 + occupancy (φ a) 1 + occupancy (φ a) 2 = d := by
    have hsum : (∑ k : Fin 3, occupancy (φ a) k) = d := by
      unfold occupancy
      have : (∑ k : Fin 3, (Finset.univ.filter (fun r : Fin d => φ a r = k)).card) =
          (Finset.univ : Finset (Fin d)).card := by
        rw [← Finset.card_biUnion (fun k₁ _ k₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2))]
        congr 1; ext r; simp
      simpa using this
    rw [Fin.sum_univ_three] at hsum; exact hsum
  have hiff : occupancy (φ a) = (fun k : Fin 3 => if k = 0 then i else if k = 1 then j else d - i - j) ↔
      occupancy a u = i ∧ occupancy a v = j := by
    constructor
    · intro h
      have h0 := congrFun h 0; have h1 := congrFun h 1
      simp only [↓reduceIte, hocc0, hocc1] at h0 h1
      exact ⟨h0, by simpa using h1⟩
    · rintro ⟨hu, hv⟩
      funext k
      fin_cases k
      · simp [hocc0, hu]
      · simp [hocc1, hv]
      · simp; omega
  by_cases hcond : occupancy a u = i ∧ occupancy a v = j
  · rw [if_pos hcond, if_pos (hiff.mpr hcond)]
  · rw [if_neg hcond, if_neg (fun h => hcond (hiff.mp h))]

/-- **THEOREM 2A — Global 2-Coordinate `RR₂` for All `n ≥ 3` and All `d ≥ 0` under Positive-Factor
Pólya–Schur Multipliers**:
For ANY `n ≥ 3`, ANY degree `d`, ANY positive homogeneous real-stable `T : SymTensor d n`, and
ANY positive-factor Pólya–Schur multipliers `factorMult d (α j) (β j)` (`α j i > 0, β j i > 0`)
on all `n` blocks simultaneously, every pair of distinct blocks `(u, v)` satisfies global `RR₂`. -/
theorem realStable_polyaSchur_pos_rr2 {d n : ℕ} (hn : 3 ≤ n) (T : SymTensor d n)
    (hRS : RealStable T) (hT : ∀ a, 0 < T.coeff a)
    (α β : Fin n → Fin d → ℝ) (hα : ∀ j i, 0 < α j i) (hβ : ∀ j i, 0 < β j i)
    (u v : Fin n) (huv : u ≠ v) (i₁ i₂ j₁ j₂ : ℕ) (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) :
    (∑ x ∈ validCounts d n, if x u = i₁ ∧ x v = j₁ then tensorCountLaw (tiltVars (fun j => factorMult d (α j) (β j)) T) x else 0) *
    (∑ x ∈ validCounts d n, if x u = i₂ ∧ x v = j₂ then tensorCountLaw (tiltVars (fun j => factorMult d (α j) (β j)) T) x else 0) ≤
    (∑ x ∈ validCounts d n, if x u = i₁ ∧ x v = j₂ then tensorCountLaw (tiltVars (fun j => factorMult d (α j) (β j)) T) x else 0) *
    (∑ x ∈ validCounts d n, if x u = i₂ ∧ x v = j₁ then tensorCountLaw (tiltVars (fun j => factorMult d (α j) (β j)) T) x else 0) := by
  let T' := tiltVars (fun j => factorMult d (α j) (β j)) T
  have hRS' : RealStable T' := realStable_tiltVars_factorMult T hRS α β hα hβ
  have hT' : ∀ a, 0 < T'.coeff a := fun a => by
    unfold T' tiltVars
    refine mul_pos (Finset.prod_pos fun j _ => factorMult_pos d (α j) (β j) (hα j) (hβ j) (occupancy a j) ?_) (hT a)
    calc occupancy a j ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
      _ = d := Fintype.card_fin d
  let S : SymTensor d 3 := mergePairTensor u v T'
  have hS_RS : RealStable S := realStable_mergePairTensor u v T' hRS'
  have hS_pos : ∀ b, 0 < S.coeff b := mergePairTensor_coeff_pos hn u v huv T' hT'
  rw [pairMarginal_eq_mergePair u v huv T' i₁ j₁, pairMarginal_eq_mergePair u v huv T' i₂ j₂,
      pairMarginal_eq_mergePair u v huv T' i₁ j₂, pairMarginal_eq_mergePair u v huv T' i₂ j₁]
  -- If `i₂ + j₂ > d` then `tensorCountLaw S (i₂, j₂, d - i₂ - j₂) = 0`, so LHS = 0 ≤ RHS!
  by_cases hle : i₂ + j₂ ≤ d
  · have hrr2 := realStable3_global_rr2 S hS_pos hS_RS i₁ i₂ j₁ j₂ hi hj
    simp only [show i₁ + j₁ ≤ d by omega, hle, show i₁ + j₂ ≤ d by omega,
      show i₂ + j₁ ≤ d by omega, ↓reduceIte] at hrr2
    have hlaw (a b : ℕ) :
        tensorCountLaw S (fun k : Fin 3 => if k = 0 then a else if k = 1 then b else d - a - b) =
        tensorCountLaw S ![a, b, d - a - b] := by
      congr 1; funext k; fin_cases k <;> rfl
    rw [hlaw i₁ j₁, hlaw i₂ j₂, hlaw i₁ j₂, hlaw i₂ j₁]
    exact hrr2
  · have hzero : tensorCountLaw S (fun k : Fin 3 => if k = 0 then i₂ else if k = 1 then j₂ else d - i₂ - j₂) = 0 := by
      unfold tensorCountLaw
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg]; intro heq
      have h0 : occupancy b 0 = i₂ := congrFun heq 0
      have h1 : occupancy b 1 = j₂ := congrFun heq 1
      have hsum : occupancy b 0 + occupancy b 1 + occupancy b 2 = d := by
        have hs : (∑ k : Fin 3, occupancy b k) = d := by
          unfold occupancy
          have : (∑ k : Fin 3, (Finset.univ.filter (fun r : Fin d => b r = k)).card) =
              (Finset.univ : Finset (Fin d)).card := by
            rw [← Finset.card_biUnion (fun k₁ _ k₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2))]
            congr 1; ext r; simp
          simpa using this
        rw [Fin.sum_univ_three] at hs; exact hs
      omega
    rw [hzero, mul_zero]
    exact mul_nonneg
      (Finset.sum_nonneg fun b _ => by split_ifs; exact le_of_lt (hS_pos b); exact le_rfl)
      (Finset.sum_nonneg fun b _ => by split_ifs; exact le_of_lt (hS_pos b); exact le_rfl)

private lemma continuous_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact continuous_const
  | insert a s ha ih =>
    have heq : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuous_factorMult (d : ℕ) (α β : Fin d → ℝ) (k : ℕ) :
    Continuous (fun ε : ℝ => factorMult d (fun i => α i + ε) (fun i => β i + ε) k) := by
  unfold factorMult
  refine Continuous.div_const ?_ _
  induction d generalizing k with
  | zero =>
    simp only [factorPoly_zero]; exact continuous_const
  | succ d ih =>
    have heq : (fun ε : ℝ => (factorPoly (d + 1) (fun i => α i + ε) (fun i => β i + ε)).coeff k) =
        fun ε : ℝ => (α 0 + ε) * (factorPoly d (fun i => α i.succ + ε) (fun i => β i.succ + ε)).coeff k +
          if k = 0 then 0 else (β 0 + ε) * (factorPoly d (fun i => α i.succ + ε) (fun i => β i.succ + ε)).coeff (k - 1) := by
      funext ε; exact factorPoly_coeff_succ d (fun i => α i + ε) (fun i => β i + ε) k
    rw [heq]
    refine Continuous.add ((continuous_const.add continuous_id).mul (ih (fun i => α i.succ) (fun i => β i.succ) k)) ?_
    cases k with
    | zero =>
      exact continuous_const
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact (continuous_const.add continuous_id).mul (ih (fun i => α i.succ) (fun i => β i.succ) k)

/-- **THEOREM 2B — Global 2-Coordinate `RR₂` for All `n ≥ 3` and All `d ≥ 0` under Arbitrary
Nonnegative Pólya–Schur Multipliers (Including Exact Count Pinnings & Length-2 Intervals)**:
By continuity as `ε → 0⁺`, `realStable_polyaSchur_pos_rr2` extends to ALL nonnegative factor
pairs `α j i ≥ 0, β j i ≥ 0` across all `n` blocks simultaneously. -/
theorem realStable_polyaSchur_rr2 {d n : ℕ} (hn : 3 ≤ n) (T : SymTensor d n)
    (hRS : RealStable T) (hT : ∀ a, 0 < T.coeff a)
    (α β : Fin n → Fin d → ℝ) (hα : ∀ j i, 0 ≤ α j i) (hβ : ∀ j i, 0 ≤ β j i)
    (u v : Fin n) (huv : u ≠ v) (i₁ i₂ j₁ j₂ : ℕ) (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) :
    (∑ x ∈ validCounts d n, if x u = i₁ ∧ x v = j₁ then tensorCountLaw (tiltVars (fun j => factorMult d (α j) (β j)) T) x else 0) *
    (∑ x ∈ validCounts d n, if x u = i₂ ∧ x v = j₂ then tensorCountLaw (tiltVars (fun j => factorMult d (α j) (β j)) T) x else 0) ≤
    (∑ x ∈ validCounts d n, if x u = i₁ ∧ x v = j₂ then tensorCountLaw (tiltVars (fun j => factorMult d (α j) (β j)) T) x else 0) *
    (∑ x ∈ validCounts d n, if x u = i₂ ∧ x v = j₁ then tensorCountLaw (tiltVars (fun j => factorMult d (α j) (β j)) T) x else 0) := by
  let M (a b : ℕ) (ε : ℝ) : ℝ :=
    ∑ x ∈ validCounts d n, if x u = a ∧ x v = b then
      tensorCountLaw (tiltVars (fun j => factorMult d (fun i => α j i + ε) (fun i => β j i + ε)) T) x
    else 0
  have hcont (a b : ℕ) : Continuous (M a b) := by
    refine continuous_sum_real _ _ fun x _ => ?_
    by_cases hcond : x u = a ∧ x v = b
    · simp only [hcond, ↓reduceIte, tensorCountLaw]
      refine continuous_sum_real _ _ fun t _ => ?_
      by_cases hocc : occupancy t = x
      · simp only [hocc, ↓reduceIte, tiltVars]
        exact (continuous_prod_real _ _ fun j _ => continuous_factorMult d (α j) (β j) (x j)).mul continuous_const
      · simp only [hocc, ↓reduceIte]; exact continuous_const
    · simp only [hcond, ↓reduceIte]; exact continuous_const
  have hL : Filter.Tendsto (fun ε : ℝ => M i₁ j₁ ε * M i₂ j₂ ε) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (M i₁ j₁ 0 * M i₂ j₂ 0)) :=
    ((hcont i₁ j₁).mul (hcont i₂ j₂)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hR : Filter.Tendsto (fun ε : ℝ => M i₁ j₂ ε * M i₂ j₁ ε) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (M i₁ j₂ 0 * M i₂ j₁ 0)) :=
    ((hcont i₁ j₂).mul (hcont i₂ j₁)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), M i₁ j₁ ε * M i₂ j₂ ε ≤ M i₁ j₂ ε * M i₂ j₁ ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    exact realStable_polyaSchur_pos_rr2 hn T hRS hT
      (fun j i => α j i + ε) (fun j i => β j i + ε)
      (fun j i => by linarith [hα j i]) (fun j i => by linarith [hβ j i])
      u v huv i₁ i₂ j₁ j₂ hi hj
  have hlim := le_of_tendsto_of_tendsto hL hR hev
  simpa [M] using hlim

/-- Exact-count indicator `k = c` (scaled by `1 / C(d, c)`) is a nonnegative `factorMult d α β`
for any `c ≤ d`: take `c` factors `(0, 1)` (`t`) and `d - c` factors `(1, 0)` (`1`). -/
lemma factorMult_exact_pin {d c : ℕ} (hc : c ≤ d) :
    ∃ α β : Fin d → ℝ, (∀ i, 0 ≤ α i) ∧ (∀ i, 0 ≤ β i) ∧
      ∀ k ≤ d, factorMult d α β k = if k = c then (1 : ℝ) / (Nat.choose d c : ℝ) else 0 := by
  let α : Fin d → ℝ := fun i => if i.val < c then 0 else 1
  let β : Fin d → ℝ := fun i => if i.val < c then 1 else 0
  refine ⟨α, β, fun i => by dsimp [α]; split_ifs <;> norm_num,
    fun i => by dsimp [β]; split_ifs <;> norm_num, fun k _ => ?_⟩
  have hpoly : factorPoly d α β = Polynomial.X ^ c := by
    unfold factorPoly
    have hsplit : (∏ i : Fin d, (Polynomial.C (α i) + Polynomial.C (β i) * Polynomial.X)) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin d => i.val < c),
          (Polynomial.C (α i) + Polynomial.C (β i) * Polynomial.X)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin d => ¬ i.val < c),
          (Polynomial.C (α i) + Polynomial.C (β i) * Polynomial.X)) :=
      (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
    rw [hsplit]
    have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin d => i.val < c),
        (Polynomial.C (α i) + Polynomial.C (β i) * Polynomial.X)) = Polynomial.X ^ c := by
      have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin d => i.val < c),
          Polynomial.C (α i) + Polynomial.C (β i) * Polynomial.X = Polynomial.X := fun i hi => by
        have hlt : i.val < c := (Finset.mem_filter.mp hi).2
        simp [α, β, hlt]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const]
      congr 1
      have hcard : (Finset.univ.filter (fun i : Fin d => i.val < c)).card = c := by
        trans (Finset.univ : Finset (Fin c)).card
        · refine Finset.card_bij (fun (i : Fin d) hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin c))
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hc⟩, by simp [j.isLt], by ext; rfl⟩)
        · simp
      exact hcard
    have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin d => ¬ i.val < c),
        (Polynomial.C (α i) + Polynomial.C (β i) * Polynomial.X)) = 1 :=
      Finset.prod_eq_one fun i hi => by
        have hge : ¬ i.val < c := (Finset.mem_filter.mp hi).2
        simp [α, β, hge]
    rw [h1, h2, mul_one]
  unfold factorMult
  rw [hpoly, Polynomial.coeff_X_pow]
  by_cases hkc : k = c
  · subst hkc; simp
  · simp [hkc]

/-- Length-2 interval weight `k ∈ {c, c + 1}` with arbitrary nonnegative weights `(γ₀, γ₁)` is
a nonnegative `factorMult d α β` for any `c + 1 ≤ d`! -/
lemma factorMult_len2_interval {d c : ℕ} (hc : c + 1 ≤ d) (γ₀ γ₁ : ℝ) (hγ₀ : 0 ≤ γ₀) (hγ₁ : 0 ≤ γ₁) :
    ∃ α β : Fin d → ℝ, (∀ i, 0 ≤ α i) ∧ (∀ i, 0 ≤ β i) ∧
      ∀ k ≤ d, factorMult d α β k = if k = c then γ₀ else if k = c + 1 then γ₁ else 0 := by
  let a0 : ℝ := γ₀ * (Nat.choose d c : ℝ)
  let b0 : ℝ := γ₁ * (Nat.choose d (c + 1) : ℝ)
  let α : Fin d → ℝ := fun i => if i.val < c then 0 else if i.val = c then a0 else 1
  let β : Fin d → ℝ := fun i => if i.val < c then 1 else if i.val = c then b0 else 0
  refine ⟨α, β, fun i => by dsimp [α, a0]; split_ifs <;> positivity,
    fun i => by dsimp [β, b0]; split_ifs <;> positivity, fun k _ => ?_⟩
  have hpoly : factorPoly d α β = Polynomial.X ^ c * (Polynomial.C a0 + Polynomial.C b0 * Polynomial.X) := by
    unfold factorPoly
    let i₀ : Fin d := ⟨c, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hi₀ : Polynomial.C (α i₀) + Polynomial.C (β i₀) * Polynomial.X =
        Polynomial.C a0 + Polynomial.C b0 * Polynomial.X := by
      simp [α, β, i₀]
    rw [hi₀, mul_comm]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase i₀) (fun i : Fin d => i.val < c)]
    have h1 : (∏ i ∈ (Finset.univ.erase i₀).filter (fun i : Fin d => i.val < c),
        (Polynomial.C (α i) + Polynomial.C (β i) * Polynomial.X)) = Polynomial.X ^ c := by
      have hterm : ∀ i ∈ (Finset.univ.erase i₀).filter (fun i : Fin d => i.val < c),
          Polynomial.C (α i) + Polynomial.C (β i) * Polynomial.X = Polynomial.X := fun i hi => by
        have hlt : i.val < c := (Finset.mem_filter.mp hi).2
        simp [α, β, hlt]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const]
      congr 1
      have hcard : ((Finset.univ.erase i₀).filter (fun i : Fin d => i.val < c)).card = c := by
        trans (Finset.univ : Finset (Fin c)).card
        · refine Finset.card_bij (fun (i : Fin d) hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin c))
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt (by omega)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h), Finset.mem_univ _⟩, j.isLt⟩,
              by ext; rfl⟩)
        · simp
      exact hcard
    have h2 : (∏ i ∈ (Finset.univ.erase i₀).filter (fun i : Fin d => ¬ i.val < c),
        (Polynomial.C (α i) + Polynomial.C (β i) * Polynomial.X)) = 1 :=
      Finset.prod_eq_one fun i hi => by
        have hmem := Finset.mem_filter.mp hi
        have hne : i.val ≠ c := fun h => Finset.ne_of_mem_erase hmem.1 (Fin.ext h)
        simp [α, β, hmem.2, hne]
    rw [h1, h2, mul_one]
  unfold factorMult
  rw [hpoly, mul_add, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul',
      mul_left_comm, ← pow_succ, Polynomial.coeff_C_mul_X_pow]
  by_cases hkc : k = c
  · subst hkc
    have hcpos : (Nat.choose d k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega)))
    have hne : k ≠ k + 1 := by omega
    simp [a0, hne, hcpos]
  · by_cases hkc1 : k = c + 1
    · subst hkc1
      have hcpos : (Nat.choose d (c + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hc))
      simp [b0, hkc, hcpos]
    · simp only [hkc, hkc1, ↓reduceIte]
      have h1 : (if c ≤ k then (Polynomial.C a0).coeff (k - c) else 0) = 0 := by
        split_ifs with hle
        · rw [Polynomial.coeff_C, if_neg (by omega)]
        · rfl
      rw [h1, add_zero, zero_div]

/-! ## Part 3: Borcea–Brändén–Liggett (2009) Full CNA for All Homogeneous Strongly Rayleigh
    Measures & Arbitrary `n`-Block Disjoint Partitions -/

/-- Complex generating polynomial of a homogeneous degree-`d` measure `μ` on `{0, 1}^N`:
`srPoly d μ z = ∑ S ∈ powersetCard d univ, μ S * ∏ i ∈ S, z i`. -/
def srPoly {N : ℕ} (d : ℕ) (μ : Finset (Fin N) → ℝ) (z : Fin N → ℂ) : ℂ :=
  ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d, (μ S : ℂ) * ∏ i ∈ S, z i

/-- A homogeneous degree-`d` measure `μ` on `{0, 1}^N` is **Strongly Rayleigh** iff its
weights are nonnegative and its generating polynomial `srPoly d μ` is real-stable. -/
def IsHomogeneousSR {N : ℕ} (d : ℕ) (μ : Finset (Fin N) → ℝ) : Prop :=
  (∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d, 0 ≤ μ S) ∧
  (∀ z : Fin N → ℂ, (∀ i, 0 < (z i).im) → srPoly d μ z ≠ 0)

/-- Binary indicator count vector `ind S : Counts N` of a subset `S : Finset (Fin N)`. -/
def setInd {N : ℕ} (S : Finset (Fin N)) : Counts N :=
  fun i => if i ∈ S then 1 else 0

/-- Pinned and externally tilted binary count law on `Counts N` of a homogeneous degree-`d`
Strongly Rayleigh measure `μ`: subsets `S` of size `d` containing `pin1` receive weight
`μ S * ∏ i ∈ S, c i` (forced-0 coordinates are encoded via `c i = 0`). -/
def srCountLaw {N : ℕ} (d : ℕ) (μ : Finset (Fin N) → ℝ)
    (pin1 : Finset (Fin N)) (c : Fin N → ℝ) : Counts N → ℝ :=
  fun x => ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
    if pin1 ⊆ S ∧ setInd S = x then μ S * ∏ i ∈ S, c i else 0

/-- Elementary 15-line quadratic stability lemma: if `A w^2 + B w z + C z^2 ≠ 0` for all
`w, z ∈ ℍ` (with `A, B, C : ℝ` and `0 ≤ A, 0 ≤ C`), then `4 * A * C ≤ B ^ 2`. -/
lemma quad_disc_nonneg_of_uhp {A B C : ℝ} (hA : 0 ≤ A)
    (hno : ∀ w z : ℂ, 0 < w.im → 0 < z.im → (A : ℂ) * w ^ 2 + (B : ℂ) * w * z + (C : ℂ) * z ^ 2 ≠ 0) :
    4 * A * C ≤ B ^ 2 := by
  by_contra hlt
  push Not at hlt
  have hApos : 0 < A := by
    rcases eq_or_lt_of_le hA with rfl | hpos
    · exfalso; nlinarith [sq_nonneg B]
    · exact hpos
  let Δ : ℝ := 4 * A * C - B ^ 2
  have hΔ : 0 < Δ := by dsimp [Δ]; linarith
  let b : ℝ := Real.sqrt Δ / (2 * A)
  have hb : 0 < b := div_pos (Real.sqrt_pos.mpr hΔ) (by linarith)
  let a : ℝ := -B / (2 * A)
  let t₀ : ℂ := ⟨a, b⟩
  let δ : ℝ := b / (2 * (|a| + 1))
  have hδ : 0 < δ := div_pos hb (by positivity)
  let z : ℂ := ⟨1, δ⟩
  let w : ℂ := t₀ * z
  have hz_im : 0 < z.im := hδ
  have hw_im : 0 < w.im := by
    simp only [w, t₀, z, Complex.mul_im]
    have h1 : |a| * δ ≤ b / 2 := by
      dsimp only [δ]
      have hden : 0 < 2 * (|a| + 1) := by positivity
      rw [mul_div_assoc', div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg a]
    have h2 : -(a * δ) ≤ |a| * δ := by
      have : -a ≤ |a| := neg_le_abs a
      nlinarith
    linarith
  apply hno w z hw_im hz_im
  have hquad : (A : ℂ) * t₀ ^ 2 + (B : ℂ) * t₀ + (C : ℂ) = 0 := by
    apply Complex.ext
    · simp only [t₀, sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.zero_re]
      have hsq : b ^ 2 = Δ / (4 * A ^ 2) := by
        dsimp only [b]; rw [div_pow, Real.sq_sqrt (le_of_lt hΔ)]; ring
      have hAne : A ≠ 0 := ne_of_gt hApos
      dsimp only [a, Δ] at hsq ⊢
      have h1 : A * (a * a - b * b) + B * a + C = A * a ^ 2 - A * b ^ 2 + B * a + C := by ring
      rw [h1, hsq]; dsimp only [a, Δ]; field_simp [hAne]; ring
    · simp only [t₀, sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.zero_im]
      have hAne : A ≠ 0 := ne_of_gt hApos
      dsimp only [a]; field_simp [hAne]; ring
  calc (A : ℂ) * w ^ 2 + (B : ℂ) * w * z + (C : ℂ) * z ^ 2
      = z ^ 2 * ((A : ℂ) * t₀ ^ 2 + (B : ℂ) * t₀ + (C : ℂ)) := by simp only [w]; ring
    _ = 0 := by rw [hquad, mul_zero]

/-- Elementary 10-line trick: if `4 * α * c₀₀ * c₁₁ ≤ (α * c₁₀ + c₀₁)^2` for all `α > 0`
(with `0 ≤ c₀₀, c₁₀, c₀₁, c₁₁`), then `c₀₀ * c₁₁ ≤ c₁₀ * c₀₁`. -/
lemma rayleigh_of_forall_alpha {c00 c10 c01 c11 : ℝ}
    (h00 : 0 ≤ c00) (h10 : 0 ≤ c10) (h01 : 0 ≤ c01) (h11 : 0 ≤ c11)
    (h : ∀ α : ℝ, 0 < α → 4 * α * c00 * c11 ≤ (α * c10 + c01) ^ 2) :
    c00 * c11 ≤ c10 * c01 := by
  by_cases h10_pos : 0 < c10
  · by_cases h01_pos : 0 < c01
    · have hα := h (c01 / c10) (div_pos h01_pos h10_pos)
      have hc10 : c10 ≠ 0 := ne_of_gt h10_pos
      have h1 : c01 / c10 * c10 + c01 = 2 * c01 := by field_simp [hc10]; ring
      rw [h1] at hα
      have h2 : 4 * (c01 / c10) * c00 * c11 ≤ 4 * c01 ^ 2 := by linarith
      have h3 : (c01 / c10) * (c00 * c11) ≤ c01 * c01 := by linarith
      have h4 : c00 * c11 / c10 ≤ c01 := by
        have hmul : c01 * (c00 * c11 / c10) ≤ c01 * c01 := by
          have : c01 * (c00 * c11 / c10) = c01 / c10 * (c00 * c11) := by ring
          linarith
        nlinarith
      linarith [(div_le_iff₀ h10_pos).mp h4]
    · have h01_0 : c01 = 0 := le_antisymm (not_lt.mp h01_pos) h01
      subst h01_0; rw [mul_zero]
      by_contra hgt; push Not at hgt
      have hα := h (c00 * c11 / c10 ^ 2) (div_pos hgt (sq_pos_of_pos h10_pos))
      have hc10 : c10 ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos h10_pos)
      have : 4 * (c00 * c11 / c10 ^ 2) * c00 * c11 ≤ (c00 * c11 / c10 ^ 2 * c10) ^ 2 := by
        simpa using hα
      have hsimp : (c00 * c11 / c10 ^ 2 * c10) ^ 2 = (c00 * c11) ^ 2 / c10 ^ 2 := by
        field_simp [ne_of_gt h10_pos]
      have hsimpL : 4 * (c00 * c11 / c10 ^ 2) * c00 * c11 = 4 * ((c00 * c11) ^ 2 / c10 ^ 2) := by ring
      rw [hsimp, hsimpL] at this
      have hpos : 0 < (c00 * c11) ^ 2 / c10 ^ 2 := div_pos (sq_pos_of_pos hgt) (sq_pos_of_pos h10_pos)
      linarith
  · have h10_0 : c10 = 0 := le_antisymm (not_lt.mp h10_pos) h10
    subst h10_0; rw [zero_mul]
    by_contra hgt; push Not at hgt
    have hα := h ((c01 ^ 2 + 1) / (4 * (c00 * c11))) (div_pos (by positivity) (by linarith))
    have hne : c00 * c11 ≠ 0 := ne_of_gt hgt
    have hL : 4 * ((c01 ^ 2 + 1) / (4 * (c00 * c11))) * c00 * c11 = c01 ^ 2 + 1 := by
      have h4ne : (4 : ℝ) * (c00 * c11) ≠ 0 := by linarith
      calc 4 * ((c01 ^ 2 + 1) / (4 * (c00 * c11))) * c00 * c11
          = (c01 ^ 2 + 1) * ((4 * (c00 * c11)) / (4 * (c00 * c11))) := by ring
        _ = c01 ^ 2 + 1 := by rw [div_self h4ne, mul_one]
    simp only [mul_zero, zero_add] at hα
    rw [hL] at hα
    linarith

/-- **Pinned Rayleigh Inequality for All Homogeneous Strongly Rayleigh Measures**:
For ANY homogeneous Strongly Rayleigh measure `μ` of degree `d` on `{0, 1}^N`, ANY forced-1 set
`pin1`, ANY nonnegative external fields `c : Fin N → ℝ`, and ANY distinct `u ≠ v`,
the pinned pair marginal satisfies `c₀₀ * c₁₁ ≤ c₁₀ * c₀₁`. -/
theorem stronglyRayleigh_pinned_rr2 {N : ℕ} (d : ℕ) (μ : Finset (Fin N) → ℝ)
    (hSR : IsHomogeneousSR d μ) (pin1 : Finset (Fin N)) (c : Fin N → ℝ) (hc : ∀ i, 0 ≤ c i)
    (u v : Fin N) (huv : u ≠ v) :
    (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      if pin1 ⊆ S ∧ u ∉ S ∧ v ∉ S then μ S * ∏ i ∈ S, c i else 0) *
    (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      if pin1 ⊆ S ∧ u ∈ S ∧ v ∈ S then μ S * ∏ i ∈ S, c i else 0) ≤
    (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      if pin1 ⊆ S ∧ u ∈ S ∧ v ∉ S then μ S * ∏ i ∈ S, c i else 0) *
    (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      if pin1 ⊆ S ∧ u ∉ S ∧ v ∈ S then μ S * ∏ i ∈ S, c i else 0) := by
  have hμ := hSR.1
  have hRS := hSR.2
  -- Trivial cases: `u ∈ pin1`, `v ∈ pin1`, or `d < 2` make the LHS equal to `0 ≤ RHS`.
  by_cases hupin : u ∈ pin1
  · have h0 : (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
        if pin1 ⊆ S ∧ u ∉ S ∧ v ∉ S then μ S * ∏ i ∈ S, c i else 0) = 0 :=
      Finset.sum_eq_zero fun S _ => if_neg fun h => h.2.1 (h.1 hupin)
    rw [h0, zero_mul]
    exact mul_nonneg
      (Finset.sum_nonneg fun S hS => by split_ifs; exact mul_nonneg (hμ S hS) (Finset.prod_nonneg fun i _ => hc i); exact le_rfl)
      (Finset.sum_nonneg fun S hS => by split_ifs; exact mul_nonneg (hμ S hS) (Finset.prod_nonneg fun i _ => hc i); exact le_rfl)
  by_cases hvpin : v ∈ pin1
  · have h0 : (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
        if pin1 ⊆ S ∧ u ∉ S ∧ v ∉ S then μ S * ∏ i ∈ S, c i else 0) = 0 :=
      Finset.sum_eq_zero fun S _ => if_neg fun h => h.2.2 (h.1 hvpin)
    rw [h0, zero_mul]
    exact mul_nonneg
      (Finset.sum_nonneg fun S hS => by split_ifs; exact mul_nonneg (hμ S hS) (Finset.prod_nonneg fun i _ => hc i); exact le_rfl)
      (Finset.sum_nonneg fun S hS => by split_ifs; exact mul_nonneg (hμ S hS) (Finset.prod_nonneg fun i _ => hc i); exact le_rfl)
  by_cases hd2 : d < 2
  · have h0 : (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
        if pin1 ⊆ S ∧ u ∈ S ∧ v ∈ S then μ S * ∏ i ∈ S, c i else 0) = 0 :=
      Finset.sum_eq_zero fun S hS => if_neg fun h => by
        have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
        have h2 : ({u, v} : Finset (Fin N)) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exact h.2.1; exact h.2.2
        have hle := Finset.card_le_card h2
        rw [Finset.card_pair huv, hcard] at hle; omega
    rw [h0, mul_zero]
    exact mul_nonneg
      (Finset.sum_nonneg fun S hS => by split_ifs; exact mul_nonneg (hμ S hS) (Finset.prod_nonneg fun i _ => hc i); exact le_rfl)
      (Finset.sum_nonneg fun S hS => by split_ifs; exact mul_nonneg (hμ S hS) (Finset.prod_nonneg fun i _ => hc i); exact le_rfl)
  -- Main case: `u ∉ pin1`, `v ∉ pin1`, `2 ≤ d`.
  have hd_ge : 2 ≤ d := by omega
  let W (ε : ℝ) (S : Finset (Fin N)) : ℝ :=
    μ S * (∏ i ∈ S, (c i + ε)) * ε ^ (pin1.card - (S ∩ pin1).card)
  let C00 (ε : ℝ) := ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d, if u ∉ S ∧ v ∉ S then W ε S else 0
  let C10 (ε : ℝ) := ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d, if u ∈ S ∧ v ∉ S then W ε S else 0
  let C01 (ε : ℝ) := ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d, if u ∉ S ∧ v ∈ S then W ε S else 0
  let C11 (ε : ℝ) := ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d, if u ∈ S ∧ v ∈ S then W ε S else 0
  -- At `ε = 0`, `W 0 S = if pin1 ⊆ S then μ S * ∏ i ∈ S, c i else 0`!
  have hW0 (S : Finset (Fin N)) : W 0 S = if pin1 ⊆ S then μ S * ∏ i ∈ S, c i else 0 := by
    dsimp only [W]
    by_cases hsub : pin1 ⊆ S
    · have hinter : S ∩ pin1 = pin1 := Finset.inter_eq_right.mpr hsub
      rw [if_pos hsub, hinter, Nat.sub_self, pow_zero, mul_one]
      congr 1; exact Finset.prod_congr rfl fun i _ => add_zero (c i)
    · rw [if_neg hsub]
      have hlt : (S ∩ pin1).card < pin1.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,
          fun heq => hsub (by rw [← heq]; exact Finset.inter_subset_left)⟩)
      have hne : pin1.card - (S ∩ pin1).card ≠ 0 := by omega
      rw [zero_pow hne, mul_zero]
  have hC00_0 : C00 0 = ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      if pin1 ⊆ S ∧ u ∉ S ∧ v ∉ S then μ S * ∏ i ∈ S, c i else 0 :=
    Finset.sum_congr rfl fun S _ => by rw [hW0]; by_cases h1 : pin1 ⊆ S <;> by_cases h2 : u ∉ S ∧ v ∉ S <;> simp [h1, h2]
  have hC10_0 : C10 0 = ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      if pin1 ⊆ S ∧ u ∈ S ∧ v ∉ S then μ S * ∏ i ∈ S, c i else 0 :=
    Finset.sum_congr rfl fun S _ => by rw [hW0]; by_cases h1 : pin1 ⊆ S <;> by_cases h2 : u ∈ S ∧ v ∉ S <;> simp [h1, h2]
  have hC01_0 : C01 0 = ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      if pin1 ⊆ S ∧ u ∉ S ∧ v ∈ S then μ S * ∏ i ∈ S, c i else 0 :=
    Finset.sum_congr rfl fun S _ => by rw [hW0]; by_cases h1 : pin1 ⊆ S <;> by_cases h2 : u ∉ S ∧ v ∈ S <;> simp [h1, h2]
  have hC11_0 : C11 0 = ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      if pin1 ⊆ S ∧ u ∈ S ∧ v ∈ S then μ S * ∏ i ∈ S, c i else 0 :=
    Finset.sum_congr rfl fun S _ => by rw [hW0]; by_cases h1 : pin1 ⊆ S <;> by_cases h2 : u ∈ S ∧ v ∈ S <;> simp [h1, h2]
  rw [← hC00_0, ← hC10_0, ← hC01_0, ← hC11_0]
  -- Apply `rayleigh_of_forall_alpha`!
  refine rayleigh_of_forall_alpha
    (by rw [hC00_0]; exact Finset.sum_nonneg fun S hS => by split_ifs; exact mul_nonneg (hμ S hS) (Finset.prod_nonneg fun i _ => hc i); exact le_rfl)
    (by rw [hC10_0]; exact Finset.sum_nonneg fun S hS => by split_ifs; exact mul_nonneg (hμ S hS) (Finset.prod_nonneg fun i _ => hc i); exact le_rfl)
    (by rw [hC01_0]; exact Finset.sum_nonneg fun S hS => by split_ifs; exact mul_nonneg (hμ S hS) (Finset.prod_nonneg fun i _ => hc i); exact le_rfl)
    (by rw [hC11_0]; exact Finset.sum_nonneg fun S hS => by split_ifs; exact mul_nonneg (hμ S hS) (Finset.prod_nonneg fun i _ => hc i); exact le_rfl)
    fun α hα => ?_
  -- For every `ε > 0`, `4 * α * C00 ε * C11 ε ≤ (α * C10 ε + C01 ε)^2` via `quad_disc_nonneg_of_uhp`!
  have hfor_eps : ∀ ε : ℝ, 0 < ε → 4 * α * C00 ε * C11 ε ≤ (α * C10 ε + C01 ε) ^ 2 := by
    intro ε hε
    have hC11_nn : 0 ≤ α * C11 ε := mul_nonneg (le_of_lt hα)
      (Finset.sum_nonneg fun S hS => by
        split_ifs
        · exact mul_nonneg (mul_nonneg (hμ S hS) (Finset.prod_nonneg fun i _ => by linarith [hc i])) (pow_nonneg (le_of_lt hε) _)
        · exact le_rfl)
    have hquad := quad_disc_nonneg_of_uhp (A := α * C11 ε) (B := α * C10 ε + C01 ε) (C := C00 ε) hC11_nn
      fun w z hw hz => ?_
    · linarith
    -- Evaluate `srPoly d μ` at `z_vec` with `z_vec u = α * (c u + ε) * w`, `z_vec v = (c v + ε) * w`,
    -- `z_vec i = ((c i + ε) / ε) * z` for `i ∈ pin1`, and `z_vec i = (c i + ε) * z` otherwise!
    let zvec : Fin N → ℂ := fun i =>
      if i = u then ((α * (c u + ε) : ℝ) : ℂ) * w
      else if i = v then ((c v + ε : ℝ) : ℂ) * w
      else if i ∈ pin1 then (((c i + ε) / ε : ℝ) : ℂ) * z
      else ((c i + ε : ℝ) : ℂ) * z
    have hzvec_im : ∀ i, 0 < (zvec i).im := fun i => by
      dsimp only [zvec]
      split_ifs
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos (mul_pos hα (by linarith [hc u])) hw
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos (by linarith [hc v]) hw
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos (div_pos (by linarith [hc i]) hε) hz
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos (by linarith [hc i]) hz
    have hne : srPoly d μ zvec ≠ 0 := hRS zvec hzvec_im
    have hεne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hε)
    have hzne : z ≠ 0 := fun h0 => by rw [h0] at hz; simp at hz
    -- Exact identity: `(ε : ℂ)^pin1.card * srPoly d μ zvec = z^(d - 2) * (α C11 w^2 + (α C10 + C01) w z + C00 z^2)`.
    have hterm (S : Finset (Fin N)) (hS : S ∈ (Finset.univ : Finset (Fin N)).powersetCard d) :
        (ε : ℂ) ^ pin1.card * ((μ S : ℂ) * ∏ i ∈ S, zvec i) =
        z ^ (d - 2) *
          (if u ∈ S ∧ v ∈ S then ((α * W ε S : ℝ) : ℂ) * w ^ 2
           else if u ∈ S ∧ v ∉ S then ((α * W ε S : ℝ) : ℂ) * w * z
           else if u ∉ S ∧ v ∈ S then ((W ε S : ℝ) : ℂ) * w * z
           else ((W ε S : ℝ) : ℂ) * z ^ 2) := by
      have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
      have hε_pow : (ε : ℂ) ^ pin1.card = (ε : ℂ) ^ (S ∩ pin1).card * (ε : ℂ) ^ (pin1.card - (S ∩ pin1).card) := by
        rw [← pow_add, Nat.add_sub_of_le (Finset.card_le_card Finset.inter_subset_right)]
      have hprod_zvec : (∏ i ∈ S, zvec i) =
          (∏ i ∈ S, ((c i + ε : ℝ) : ℂ)) * ((ε : ℂ) ^ (S ∩ pin1).card)⁻¹ *
          (if u ∈ S ∧ v ∈ S then (α : ℂ) * w ^ 2 * z ^ (d - 2)
           else if u ∈ S ∧ v ∉ S then (α : ℂ) * w * z ^ (d - 1)
           else if u ∉ S ∧ v ∈ S then w * z ^ (d - 1)
           else z ^ d) := by
        -- Factor `zvec i = (c i + ε) * (if i ∈ pin1 then ε⁻¹ else 1) * (if i = u then α * w else if i = v then w else z)`.
        have hfac : ∀ i ∈ S, zvec i =
            ((c i + ε : ℝ) : ℂ) * (if i ∈ pin1 then (ε : ℂ)⁻¹ else 1) *
            (if i = u then (α : ℂ) * w else if i = v then w else z) := fun i _ => by
          dsimp only [zvec]
          by_cases hiu : i = u
          · subst hiu; simp [hupin, Complex.ofReal_mul]; ring
          · by_cases hiv : i = v
            · subst hiv; simp [hiu, hvpin]
            · by_cases hip : i ∈ pin1
              · simp [hiu, hiv, hip, Complex.ofReal_div, div_eq_mul_inv]
              · simp [hiu, hiv, hip]
        rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        congr 1
        · congr 1
          rw [← Finset.prod_filter_mul_prod_filter_not S (fun i => i ∈ pin1)]
          have h1 : (∏ i ∈ S.filter (fun i => i ∈ pin1), if i ∈ pin1 then (ε : ℂ)⁻¹ else 1) =
              ((ε : ℂ) ^ (S ∩ pin1).card)⁻¹ := by
            have hconst : ∀ i ∈ S.filter (fun i => i ∈ pin1), (if i ∈ pin1 then (ε : ℂ)⁻¹ else 1) = (ε : ℂ)⁻¹ :=
              fun i hi => if_pos (Finset.mem_filter.mp hi).2
            rw [Finset.prod_congr rfl hconst, Finset.prod_const, inv_pow]
            have hfilt : S.filter (fun i => i ∈ pin1) = S ∩ pin1 := by ext i; simp
            rw [hfilt]
          have h2 : (∏ i ∈ S.filter (fun i => i ∉ pin1), if i ∈ pin1 then (ε : ℂ)⁻¹ else 1) = 1 :=
            Finset.prod_eq_one fun i hi => if_neg (Finset.mem_filter.mp hi).2
          rw [h1, h2, mul_one]
        · by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
          · simp only [hu, hv, and_self, ↓reduceIte]
            have hv' : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
            rw [← Finset.mul_prod_erase S _ hu, ← Finset.mul_prod_erase (S.erase u) _ hv']
            have hrest : (∏ i ∈ (S.erase u).erase v, if i = u then (α : ℂ) * w else if i = v then w else z) = z ^ (d - 2) := by
              have hconst : ∀ i ∈ (S.erase u).erase v, (if i = u then (α : ℂ) * w else if i = v then w else z) = z := fun i hi => by
                simp [Finset.ne_of_mem_erase hi, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)]
              rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_erase_of_mem hv',
                  Finset.card_erase_of_mem hu, hcard, Nat.sub_sub]
            rw [hrest]; simp [huv.symm]; ring
          · simp only [hu, hv, not_false_eq_true, and_self, and_false, ↓reduceIte]
            rw [← Finset.mul_prod_erase S _ hu]
            have hrest : (∏ i ∈ S.erase u, if i = u then (α : ℂ) * w else if i = v then w else z) = z ^ (d - 1) := by
              have hconst : ∀ i ∈ S.erase u, (if i = u then (α : ℂ) * w else if i = v then w else z) = z := fun i hi => by
                have hne_u : i ≠ u := Finset.ne_of_mem_erase hi
                have hne_v : i ≠ v := fun h => hv (h ▸ Finset.mem_of_mem_erase hi)
                simp [hne_u, hne_v]
              rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_erase_of_mem hu, hcard]
            rw [hrest]; simp
          · simp only [hu, hv, not_false_eq_true, and_self, false_and, ↓reduceIte]
            rw [← Finset.mul_prod_erase S _ hv]
            have hrest : (∏ i ∈ S.erase v, if i = u then (α : ℂ) * w else if i = v then w else z) = z ^ (d - 1) := by
              have hconst : ∀ i ∈ S.erase v, (if i = u then (α : ℂ) * w else if i = v then w else z) = z := fun i hi => by
                have hne_v : i ≠ v := Finset.ne_of_mem_erase hi
                have hne_u : i ≠ u := fun h => hu (h ▸ Finset.mem_of_mem_erase hi)
                simp [hne_u, hne_v]
              rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_erase_of_mem hv, hcard]
            rw [hrest]; simp [huv.symm]
          · simp only [hu, hv, not_false_eq_true, false_and, and_false, ↓reduceIte]
            have hconst : ∀ i ∈ S, (if i = u then (α : ℂ) * w else if i = v then w else z) = z := fun i hi => by
              have hne_u : i ≠ u := fun h => hu (h ▸ hi)
              have hne_v : i ≠ v := fun h => hv (h ▸ hi)
              simp [hne_u, hne_v]
            rw [Finset.prod_congr rfl hconst, Finset.prod_const, hcard]
      rw [hprod_zvec, hε_pow]
      have hcancel : (ε : ℂ) ^ (S ∩ pin1).card * ((ε : ℂ) ^ (S ∩ pin1).card)⁻¹ = 1 :=
        mul_inv_cancel₀ (pow_ne_zero _ hεne)
      have hd1 : z ^ (d - 1) = z ^ (d - 2) * z := by
        rw [← pow_succ]; congr 1; omega
      have hd0 : z ^ d = z ^ (d - 2) * z ^ 2 := by
        rw [← pow_add]; congr 1; omega
      dsimp only [W]
      simp only [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_pow]
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
        simp only [hu, hv, not_false_eq_true, and_self, and_false, false_and, ↓reduceIte, hd1, hd0]
      · calc (ε : ℂ) ^ (S ∩ pin1).card * (ε : ℂ) ^ (pin1.card - (S ∩ pin1).card) *
              ((μ S : ℂ) * ((∏ i ∈ S, ((c i + ε : ℝ) : ℂ)) * ((ε : ℂ) ^ (S ∩ pin1).card)⁻¹ *
                ((α : ℂ) * w ^ 2 * z ^ (d - 2))))
            = ((ε : ℂ) ^ (S ∩ pin1).card * ((ε : ℂ) ^ (S ∩ pin1).card)⁻¹) *
              (z ^ (d - 2) * ((α : ℂ) * ((μ S : ℂ) * (∏ i ∈ S, ((c i + ε : ℝ) : ℂ)) * (ε : ℂ) ^ (pin1.card - (S ∩ pin1).card)) * w ^ 2)) := by ring
          _ = _ := by rw [hcancel, one_mul]
      · calc (ε : ℂ) ^ (S ∩ pin1).card * (ε : ℂ) ^ (pin1.card - (S ∩ pin1).card) *
              ((μ S : ℂ) * ((∏ i ∈ S, ((c i + ε : ℝ) : ℂ)) * ((ε : ℂ) ^ (S ∩ pin1).card)⁻¹ *
                ((α : ℂ) * w * (z ^ (d - 2) * z))))
            = ((ε : ℂ) ^ (S ∩ pin1).card * ((ε : ℂ) ^ (S ∩ pin1).card)⁻¹) *
              (z ^ (d - 2) * ((α : ℂ) * ((μ S : ℂ) * (∏ i ∈ S, ((c i + ε : ℝ) : ℂ)) * (ε : ℂ) ^ (pin1.card - (S ∩ pin1).card)) * w * z)) := by ring
          _ = _ := by rw [hcancel, one_mul]
      · calc (ε : ℂ) ^ (S ∩ pin1).card * (ε : ℂ) ^ (pin1.card - (S ∩ pin1).card) *
              ((μ S : ℂ) * ((∏ i ∈ S, ((c i + ε : ℝ) : ℂ)) * ((ε : ℂ) ^ (S ∩ pin1).card)⁻¹ *
                (w * (z ^ (d - 2) * z))))
            = ((ε : ℂ) ^ (S ∩ pin1).card * ((ε : ℂ) ^ (S ∩ pin1).card)⁻¹) *
              (z ^ (d - 2) * (((μ S : ℂ) * (∏ i ∈ S, ((c i + ε : ℝ) : ℂ)) * (ε : ℂ) ^ (pin1.card - (S ∩ pin1).card)) * w * z)) := by ring
          _ = _ := by rw [hcancel, one_mul]
      · calc (ε : ℂ) ^ (S ∩ pin1).card * (ε : ℂ) ^ (pin1.card - (S ∩ pin1).card) *
              ((μ S : ℂ) * ((∏ i ∈ S, ((c i + ε : ℝ) : ℂ)) * ((ε : ℂ) ^ (S ∩ pin1).card)⁻¹ *
                (z ^ (d - 2) * z ^ 2)))
            = ((ε : ℂ) ^ (S ∩ pin1).card * ((ε : ℂ) ^ (S ∩ pin1).card)⁻¹) *
              (z ^ (d - 2) * (((μ S : ℂ) * (∏ i ∈ S, ((c i + ε : ℝ) : ℂ)) * (ε : ℂ) ^ (pin1.card - (S ∩ pin1).card)) * z ^ 2)) := by ring
          _ = _ := by rw [hcancel, one_mul]
    have hsum_eq : (ε : ℂ) ^ pin1.card * srPoly d μ zvec =
        z ^ (d - 2) * (((α * C11 ε : ℝ) : ℂ) * w ^ 2 + ((α * C10 ε + C01 ε : ℝ) : ℂ) * w * z + ((C00 ε : ℝ) : ℂ) * z ^ 2) := by
      unfold srPoly
      rw [Finset.mul_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      dsimp only [C00, C10, C01, C11]
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      simp only [Finset.sum_mul]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
        simp [hu, hv, Complex.ofReal_mul] <;> ring
    intro h0
    rw [h0, mul_zero] at hsum_eq
    exact mul_ne_zero (pow_ne_zero _ hεne) hne hsum_eq
  -- Take `ε → 0⁺` by continuity!
  have hcontW (S : Finset (Fin N)) : Continuous (fun ε : ℝ => W ε S) :=
    (continuous_const.mul (continuous_prod_real S _ fun i _ => continuous_const.add continuous_id)).mul
      (continuous_pow _)
  have hcont_if (P : Finset (Fin N) → Prop) [DecidablePred P] :
      Continuous (fun ε : ℝ => ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d, if P S then W ε S else 0) :=
    continuous_sum_real _ _ fun S _ => by
      by_cases hP : P S
      · simp only [hP, ↓reduceIte]; exact hcontW S
      · simp only [hP, ↓reduceIte]; exact continuous_const
  have hL : Filter.Tendsto (fun ε : ℝ => 4 * α * C00 ε * C11 ε) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (4 * α * C00 0 * C11 0)) :=
    (((continuous_const.mul (hcont_if _)).mul (hcont_if _)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hR : Filter.Tendsto (fun ε : ℝ => (α * C10 ε + C01 ε) ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((α * C10 0 + C01 0) ^ 2)) :=
    ((((continuous_const.mul (hcont_if _)).add (hcont_if _)).pow 2).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 4 * α * C00 ε * C11 ε ≤ (α * C10 ε + C01 ε) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hfor_eps ε hε
  exact le_of_tendsto_of_tendsto hL hR hev

set_option maxHeartbeats 400000 in
/-- **THEOREM 3 — Borcea–Brändén–Liggett (2009) Full Conditional Negative Association (CNA)
for ALL Homogeneous Strongly Rayleigh Measures on `{0, 1}^N` (Arbitrary `N`, Arbitrary `d`)**:
Under arbitrary forced-1 pinnings `pin1`, arbitrary forced-0 pinnings (`c i = 0`), and arbitrary
nonnegative external fields `c i ≥ 0`, every disjoint pair `I, J : Finset (Fin N)` and increasing
local tests `f` on `I`, `g` on `J` satisfy `negCovCounts d (srCountLaw d μ pin1 c) f g`. -/
theorem stronglyRayleigh_cna {N : ℕ} (d : ℕ) (μ : Finset (Fin N) → ℝ)
    (hSR : IsHomogeneousSR d μ) (pin1 : Finset (Fin N)) (c : Fin N → ℝ) (hc : ∀ i, 0 ≤ c i)
    (I J : Finset (Fin N)) (hIJ : Disjoint I J)
    (f g : Counts N → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts d (srCountLaw d μ pin1 c) f g := by
  let C : (Counts N → ℝ) → Prop := fun ν =>
    ∃ (α : ℝ) (pin1' : Finset (Fin N)) (c' : Fin N → ℝ),
      0 ≤ α ∧ (∀ i, 0 ≤ c' i) ∧ ν = fun x => α * srCountLaw d μ pin1' c' x
  apply count_law_NA_of_rr2 C _ _ _ (srCountLaw d μ pin1 c)
    ⟨1, pin1, c, by norm_num, hc, by funext x; ring⟩ I J hIJ f g hf hg
  · rintro _ ⟨α, pin1', c', hα, hc', rfl⟩ x _
    exact mul_nonneg hα (Finset.sum_nonneg fun S hS => by
      split_ifs
      · exact mul_nonneg (hSR.1 S hS) (Finset.prod_nonneg fun i _ => hc' i)
      · exact le_rfl)
  · -- Closure under threshold pinning `decide (t.val < x i₀) = bit`!
    rintro _ ⟨α, pin1', c', hα, hc', rfl⟩ i₀ t bit
    by_cases ht0 : t.val = 0
    · cases bit
      · -- `x i₀ = 0`: set `c' i₀ := 0` (or `α := 0` if `i₀ ∈ pin1'`).
        by_cases hmem : i₀ ∈ pin1'
        · refine ⟨0, pin1', c', le_rfl, hc', funext fun x => ?_⟩
          simp only [zero_mul]
          by_cases hcond : decide (t.val < x i₀) = false
          · rw [if_pos hcond]
            have hx0 : x i₀ = 0 := by simp [ht0] at hcond; omega
            have h0 : srCountLaw d μ pin1' c' x = 0 := by
              unfold srCountLaw
              refine Finset.sum_eq_zero fun S _ => if_neg ?_
              rintro ⟨hsub, heq⟩
              have := congrFun heq i₀
              simp [setInd, hsub hmem, hx0] at this
            rw [h0, mul_zero]
          · rw [if_neg hcond]
        · let c'' : Fin N → ℝ := fun i => if i = i₀ then 0 else c' i
          have hc'' : ∀ i, 0 ≤ c'' i := fun i => by dsimp only [c'']; split_ifs; exact le_rfl; exact hc' i
          refine ⟨α, pin1', c'', hα, hc'', funext fun x => ?_⟩
          by_cases hx0 : x i₀ = 0
          · have hcond : decide (t.val < x i₀) = false := by simp [ht0, hx0]
            rw [if_pos hcond]; dsimp only; congr 1
            unfold srCountLaw
            refine Finset.sum_congr rfl fun S _ => ?_
            by_cases hcondS : pin1' ⊆ S ∧ setInd S = x
            · rw [if_pos hcondS, if_pos hcondS]; congr 1
              refine Finset.prod_congr rfl fun i hi => ?_
              have hne : i ≠ i₀ := by
                intro heq; subst heq
                have := congrFun hcondS.2 i
                simp [setInd, hi, hx0] at this
              simp [c'', hne]
            · rw [if_neg hcondS, if_neg hcondS]
          · have hcond : ¬ (decide (t.val < x i₀) = false) := by simp [ht0]; omega
            rw [if_neg hcond]
            have h0 : srCountLaw d μ pin1' c'' x = 0 := by
              unfold srCountLaw
              refine Finset.sum_eq_zero fun S _ => ?_
              by_cases hcondS : pin1' ⊆ S ∧ setInd S = x
              · rw [if_pos hcondS]
                have hi₀ : i₀ ∈ S := by
                  by_contra hnot
                  have := congrFun hcondS.2 i₀
                  simp [setInd, hnot] at this; exact hx0 this.symm
                rw [Finset.prod_eq_zero hi₀ (by simp [c'']), mul_zero]
              · rw [if_neg hcondS]
            rw [h0, mul_zero]
      · -- `x i₀ = 1` (on binary support): insert `i₀` into `pin1'`!
        refine ⟨α, insert i₀ pin1', c', hα, hc', funext fun x => ?_⟩
        by_cases hx1 : x i₀ = 1
        · have hcond : decide (t.val < x i₀) = true := by simp [ht0, hx1]
          rw [if_pos hcond]; dsimp only; congr 1
          unfold srCountLaw
          refine Finset.sum_congr rfl fun S _ => ?_
          by_cases h1 : pin1' ⊆ S ∧ setInd S = x
          · have hi₀ : i₀ ∈ S := by
              by_contra hnot
              have := congrFun h1.2 i₀
              simp [setInd, hnot, hx1] at this
            have h2 : insert i₀ pin1' ⊆ S ∧ setInd S = x :=
              ⟨Finset.insert_subset_iff.mpr ⟨hi₀, h1.1⟩, h1.2⟩
            rw [if_pos h1, if_pos h2]
          · have h2 : ¬ (insert i₀ pin1' ⊆ S ∧ setInd S = x) := fun h =>
              h1 ⟨(Finset.insert_subset_iff.mp h.1).2, h.2⟩
            rw [if_neg h1, if_neg h2]
        · by_cases hx0 : x i₀ = 0
          · have hcond : ¬ (decide (t.val < x i₀) = true) := by simp [ht0, hx0]
            rw [if_neg hcond]
            have h0 : srCountLaw d μ (insert i₀ pin1') c' x = 0 := by
              unfold srCountLaw
              refine Finset.sum_eq_zero fun S _ => if_neg ?_
              rintro ⟨hsub, heq⟩
              have := congrFun heq i₀
              simp [setInd, (Finset.insert_subset_iff.mp hsub).1, hx0] at this
            rw [h0, mul_zero]
          · have h0 (P : Finset (Fin N)) : srCountLaw d μ P c' x = 0 := by
              unfold srCountLaw
              refine Finset.sum_eq_zero fun S _ => if_neg ?_
              rintro ⟨_, heq⟩
              have := congrFun heq i₀
              dsimp only [setInd] at this; split_ifs at this <;> omega
            dsimp only; rw [h0, h0, mul_zero]; split_ifs <;> rfl
    · -- `t.val ≥ 1`: on binary support `x i₀ ≤ 1`, `t.val < x i₀` is always false!
      cases bit
      · refine ⟨α, pin1', c', hα, hc', funext fun x => ?_⟩
        by_cases hxle : x i₀ ≤ 1
        · have hcond : decide (t.val < x i₀) = false := by simp; omega
          rw [if_pos hcond]
        · have h0 : srCountLaw d μ pin1' c' x = 0 := by
            unfold srCountLaw
            refine Finset.sum_eq_zero fun S _ => if_neg ?_
            rintro ⟨_, heq⟩
            have := congrFun heq i₀
            dsimp only [setInd] at this; split_ifs at this <;> omega
          dsimp only; rw [h0, mul_zero]; split_ifs <;> rfl
      · refine ⟨0, pin1', c', le_rfl, hc', funext fun x => ?_⟩
        simp only [zero_mul]
        by_cases hxle : x i₀ ≤ 1
        · have hcond : ¬ (decide (t.val < x i₀) = true) := by simp; omega
          rw [if_neg hcond]
        · have h0 : srCountLaw d μ pin1' c' x = 0 := by
            unfold srCountLaw
            refine Finset.sum_eq_zero fun S _ => if_neg ?_
            rintro ⟨_, heq⟩
            have := congrFun heq i₀
            dsimp only [setInd] at this; split_ifs at this <;> omega
          rw [h0, mul_zero]; split_ifs <;> rfl
  · -- Pairwise `RR₂` on `validCounts d N` from `stronglyRayleigh_pinned_rr2`!
    rintro _ ⟨α, pin1', c', hα, hc', rfl⟩ u v huv i₁ i₂ j₁ j₂ hi hj
    have hsum_pair (a b : ℕ) :
        (∑ x ∈ validCounts d N, if x u = a ∧ x v = b then α * srCountLaw d μ pin1' c' x else 0) =
        α * ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
          if pin1' ⊆ S ∧ setInd S u = a ∧ setInd S v = b then μ S * ∏ i ∈ S, c' i else 0 := by
      rw [Finset.mul_sum]
      have h1 : ∀ x ∈ validCounts d N,
          (if x u = a ∧ x v = b then α * srCountLaw d μ pin1' c' x else 0) =
          ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
            if pin1' ⊆ S ∧ setInd S = x ∧ setInd S u = a ∧ setInd S v = b then α * (μ S * ∏ i ∈ S, c' i) else 0 := by
        intro x _
        unfold srCountLaw
        by_cases hcond : x u = a ∧ x v = b
        · rw [if_pos hcond, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => ?_
          by_cases hS : pin1' ⊆ S ∧ setInd S = x
          · simp [hS, hcond]
          · rw [if_neg hS, mul_zero, if_neg (fun h => hS ⟨h.1, h.2.1⟩)]
        · rw [if_neg hcond]; symm
          refine Finset.sum_eq_zero fun S _ => if_neg ?_
          rintro ⟨_, heq, hu, hv⟩
          exact hcond ⟨by rw [← heq]; exact hu, by rw [← heq]; exact hv⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hSind : setInd S ∈ validCounts d N := by
        rw [mem_validCounts]
        have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
        have hsum : (∑ i : Fin N, setInd S i) = S.card := by
          unfold setInd; simp
        rw [hsum, hcard]
      rw [Finset.sum_eq_single (setInd S)]
      · by_cases hcond : pin1' ⊆ S ∧ setInd S u = a ∧ setInd S v = b <;> simp [hcond]
      · intro x _ hne; rw [if_neg]; rintro ⟨_, heq, _⟩; exact hne heq.symm
      · intro hnot; exact absurd hSind hnot
    dsimp only
    rw [hsum_pair i₁ j₁, hsum_pair i₂ j₂, hsum_pair i₁ j₂, hsum_pair i₂ j₁]
    by_cases hbin : i₁ = 0 ∧ i₂ = 1 ∧ j₁ = 0 ∧ j₂ = 1
    · rcases hbin with ⟨rfl, rfl, rfl, rfl⟩
      have hiff (S : Finset (Fin N)) :
          (setInd S u = 0 ↔ u ∉ S) ∧ (setInd S u = 1 ↔ u ∈ S) ∧
          (setInd S v = 0 ↔ v ∉ S) ∧ (setInd S v = 1 ↔ v ∈ S) := by
        unfold setInd; by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
      have hrr2 := stronglyRayleigh_pinned_rr2 d μ hSR pin1' c' hc' u v huv
      have hα2 : 0 ≤ α * α := mul_nonneg hα hα
      have heq00 : (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
            if pin1' ⊆ S ∧ setInd S u = 0 ∧ setInd S v = 0 then μ S * ∏ i ∈ S, c' i else 0) =
          ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
            if pin1' ⊆ S ∧ u ∉ S ∧ v ∉ S then μ S * ∏ i ∈ S, c' i else 0 :=
        Finset.sum_congr rfl fun S _ => by simp only [(hiff S).1, (hiff S).2.2.1]
      have heq11 : (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
            if pin1' ⊆ S ∧ setInd S u = 1 ∧ setInd S v = 1 then μ S * ∏ i ∈ S, c' i else 0) =
          ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
            if pin1' ⊆ S ∧ u ∈ S ∧ v ∈ S then μ S * ∏ i ∈ S, c' i else 0 :=
        Finset.sum_congr rfl fun S _ => by simp only [(hiff S).2.1, (hiff S).2.2.2]
      have heq01 : (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
            if pin1' ⊆ S ∧ setInd S u = 0 ∧ setInd S v = 1 then μ S * ∏ i ∈ S, c' i else 0) =
          ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
            if pin1' ⊆ S ∧ u ∉ S ∧ v ∈ S then μ S * ∏ i ∈ S, c' i else 0 :=
        Finset.sum_congr rfl fun S _ => by simp only [(hiff S).1, (hiff S).2.2.2]
      have heq10 : (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
            if pin1' ⊆ S ∧ setInd S u = 1 ∧ setInd S v = 0 then μ S * ∏ i ∈ S, c' i else 0) =
          ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
            if pin1' ⊆ S ∧ u ∈ S ∧ v ∉ S then μ S * ∏ i ∈ S, c' i else 0 :=
        Finset.sum_congr rfl fun S _ => by simp only [(hiff S).2.1, (hiff S).2.2.1]
      rw [heq00, heq11, heq01, heq10]
      have hmul := mul_le_mul_of_nonneg_left hrr2 hα2
      linarith
    · by_cases heqi : i₁ = i₂
      · subst heqi; ring_nf; exact le_rfl
      · by_cases heqj : j₁ = j₂
        · subst heqj; ring_nf; exact le_rfl
        · -- Otherwise `i₂ ≥ 2` or `j₂ ≥ 2`, so the second LHS factor is `0 ≤ RHS`!
          have hgt : 2 ≤ i₂ ∨ 2 ≤ j₂ := by omega
          have hzero : (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
              if pin1' ⊆ S ∧ setInd S u = i₂ ∧ setInd S v = j₂ then μ S * ∏ i ∈ S, c' i else 0) = 0 :=
            Finset.sum_eq_zero fun S _ => if_neg fun h => by
              have hu1 : setInd S u ≤ 1 := by unfold setInd; split_ifs <;> omega
              have hv1 : setInd S v ≤ 1 := by unfold setInd; split_ifs <;> omega
              omega
          rw [hzero, mul_zero, mul_zero]
          exact mul_nonneg
            (mul_nonneg hα (Finset.sum_nonneg fun S hS => by split_ifs; exact mul_nonneg (hSR.1 S hS) (Finset.prod_nonneg fun i _ => hc' i); exact le_rfl))
            (mul_nonneg hα (Finset.sum_nonneg fun S hS => by split_ifs; exact mul_nonneg (hSR.1 S hS) (Finset.prod_nonneg fun i _ => hc' i); exact le_rfl))

/-- Block-count projection `blockCounts block x j = ∑ i with block i = j, x i`. -/
def blockCounts {N n : ℕ} (block : Fin N → Fin n) (x : Counts N) : Counts n :=
  fun j => ∑ i ∈ Finset.univ.filter (fun i : Fin N => block i = j), x i

/-- Induced block-count law of a pinned, externally tilted homogeneous Strongly Rayleigh measure
partitioned into `n` disjoint blocks by `block : Fin N → Fin n`. -/
def srBlockLaw {N n : ℕ} (d : ℕ) (μ : Finset (Fin N) → ℝ)
    (pin1 : Finset (Fin N)) (c : Fin N → ℝ) (block : Fin N → Fin n) : Counts n → ℝ :=
  fun y => ∑ x ∈ validCounts d N, if blockCounts block x = y then srCountLaw d μ pin1 c x else 0

/-- **COROLLARY 3' — Full Negative Association for Arbitrary `n`-Block Disjoint Partitions
of ALL Homogeneous Strongly Rayleigh Measures (All `n ≥ 2`, All `d ≥ 0`)**:
For ANY homogeneous Strongly Rayleigh measure `μ` of degree `d` on `{0, 1}^N`, ANY partition
`block : Fin N → Fin n` into `n` disjoint blocks, ANY coordinate pinnings `pin1` and external
fields `c ≥ 0`, ANY disjoint block subsets `I, J : Finset (Fin n)`, and ANY increasing local
tests `f` on `I` and `g` on `J`:
`negCovCounts d (srBlockLaw d μ pin1 c block) f g`. -/
theorem stronglyRayleigh_block_cna {N n : ℕ} (d : ℕ) (μ : Finset (Fin N) → ℝ)
    (hSR : IsHomogeneousSR d μ) (pin1 : Finset (Fin N)) (c : Fin N → ℝ) (hc : ∀ i, 0 ≤ c i)
    (block : Fin N → Fin n) (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts d (srBlockLaw d μ pin1 c block) f g := by
  let I' : Finset (Fin N) := Finset.univ.filter (fun i => block i ∈ I)
  let J' : Finset (Fin N) := Finset.univ.filter (fun i => block i ∈ J)
  have hIJ' : Disjoint I' J' := Finset.disjoint_filter.mpr fun i _ hI hJ =>
    Finset.disjoint_left.mp hIJ hI hJ
  let f' : Counts N → ℝ := fun x => f (blockCounts block x)
  let g' : Counts N → ℝ := fun x => g (blockCounts block x)
  have hf' : localTest I' f' := by
    refine ⟨fun x y hxy => hf.1 (fun j => Finset.sum_le_sum fun i _ => hxy i),
      fun x y hxy => hf.2 (blockCounts block x) (blockCounts block y) fun j hj =>
        Finset.sum_congr rfl fun i hi => hxy i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [(Finset.mem_filter.mp hi).2]; exact hj⟩)⟩
  have hg' : localTest J' g' := by
    refine ⟨fun x y hxy => hg.1 (fun j => Finset.sum_le_sum fun i _ => hxy i),
      fun x y hxy => hg.2 (blockCounts block x) (blockCounts block y) fun j hj =>
        Finset.sum_congr rfl fun i hi => hxy i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [(Finset.mem_filter.mp hi).2]; exact hj⟩)⟩
  have hna := stronglyRayleigh_cna d μ hSR pin1 c hc I' J' hIJ' f' g' hf' hg'
  -- Push forward each sum from `validCounts d N` to `validCounts d n` via `blockCounts block`!
  have hmaps : ∀ x ∈ validCounts d N, blockCounts block x ∈ validCounts d n := by
    intro x hx
    rw [mem_validCounts] at hx ⊢
    unfold blockCounts
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    exact hx
  have hpush (h : Counts n → ℝ) :
      (∑ y ∈ validCounts d n, srBlockLaw d μ pin1 c block y * h y) =
      ∑ x ∈ validCounts d N, srCountLaw d μ pin1 c x * h (blockCounts block x) := by
    unfold srBlockLaw
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_eq_single (blockCounts block x)]
    · simp
    · intro y _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (hmaps x hx) hnot
  unfold negCovCounts at hna ⊢
  have h1 := hpush (fun y => 1)
  have hf_eq := hpush f
  have hg_eq := hpush g
  have hfg_eq := hpush (fun y => f y * g y)
  simp only [mul_one] at h1
  rw [h1, hf_eq, hg_eq, hfg_eq]
  exact hna

end

end IntervalUrns.RealStablePolyaSchur
