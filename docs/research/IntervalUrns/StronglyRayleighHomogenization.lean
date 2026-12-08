import research.IntervalUrns.MobiusRayleighContraction
import research.IntervalUrns.StronglyRayleighLadder
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.Compact

/-!
# Single-Variable Homogenization for General (Non-Homogeneous) Strongly Rayleigh Measures

This module formalizes the Borcea–Brändén–Liggett (2009) **Homogenization Theorem** for
general (non-homogeneous) Strongly Rayleigh measures `μ : (Fin N → Bool) → ℝ`:

  If `μ` is Strongly Rayleigh (`IsStronglyRayleigh N μ`), then its degree-`N` single-variable
  homogenization
    `H_μ(z₁, ..., z_N, w) = ∑_ω μ(ω) (∏_{ω i} z_i) w^{N - |ω|}`
  is **real-stable** as a `SymTensor N (N + 1)` with nonnegative coefficients.

## Proof Architecture (100% self-contained, 0 `sorry`, 0 custom `axiom`)
1. **3-Line Monic Hurwitz Lemma (`norm_eval_ge_pow_of_roots_far`)**:
   If `p ∈ ℂ[X]` is nonzero and every root `r` of `p` satisfies `δ ≤ ‖z - r‖`, then
   `‖p.leadingCoeff‖ * δ ^ p.natDegree ≤ ‖p.eval z‖`.
2. **Clopen Root-Sign Persistence (`poly_all_roots_im_neg_of_homotopy`)**:
   For a continuous family `F : ℝ → ℂ[X]` of degree-`d` polynomials with constant nonzero
   leading coefficient `c ≠ 0` on `[0, 1]`, if `F 0` has all roots in `Im < 0` and no `F τ`
   has a real root, then `F 1` has all roots in `Im < 0`. (Proved via compactness of
   `{z : 0 ≤ z.im ∧ ‖z‖ ≤ R}` + `isClopen_iff` on `Set.Icc 0 1` + the 3-line Hurwitz lemma.)
3. **Gårding's 6-Line Hyperbolicity Cone Argument (`isStronglyRayleigh_homog_ne_zero`)**:
   Let `d = max { |ω| : μ ω > 0 }` (exact total degree). Then `H_d(z, w) = ∑_ω μ(ω) (∏ z_i) w^{d - |ω|}`
   is hyperbolic w.r.t. `e = (1, ..., 1, 0)` (with `w = 0` handled by `R → ∞` via the 3-line
   Hurwitz lemma), and every `v ∈ ℝ_{>0}^{N+1}` lies in the open hyperbolicity cone `C(e)`.
   Applying `poly_all_roots_im_neg_of_homotopy` to `t ↦ H_d(τ x + s e + t v)` (`s ∈ ℍ`) and
   letting `s = iε → 0⁺` shows `H_d` is hyperbolic w.r.t. every `v ∈ ℝ_{>0}^{N+1}`, hence
   `H_d(z, w) ≠ 0` on `ℍ^{N+1}`, and multiplying by `w^{N - d}` gives `H_N(z, w) ≠ 0` on `ℍ^{N+1}`.
4. **Unconditional Lifts of `#196` and `#203` to ALL Non-Homogeneous Strongly Rayleigh Measures**:
   - `srHomogTensor N μ : SymTensor N (N + 1)` is `RealStable` with nonnegative coefficients.
   - `srGeneral_pf2_block_rr2`: for EVERY (non-homogeneous) `IsStronglyRayleigh N μ`, disjoint
     blocks `U, V, R`, and ANY `PF₂` / interval weight on `R`, the `(U, V)` count table is `RR₂`.
   - `srGeneral_interval_block_cna` & `srGeneral_interval_block_stoch_dom`: negative covariance
     and stochastic dominance for EVERY non-homogeneous Strongly Rayleigh measure under any
     interval constraint `L ≤ |S ∩ R| ≤ U`.
   - `srGeneral_2block_simultaneous_interval_cna`: full simultaneous arbitrary-interval CNA on
     `(|S ∩ U|, |S ∩ V|, N - |S|)` for any 2-block partition `(U, V)` of a general SR measure.
-/

open scoped BigOperators
open IntervalUrns IntervalUrns.Conjectures IntervalUrns.CoupConjectures IntervalUrns.BoldAdvances
  IntervalUrns.StronglyRayleighLowerCutoff
  IntervalUrns.StronglyRayleighGlobalCNA IntervalUrns.StronglyRayleighIntervalReport
  IntervalUrns.StronglyRayleighLadder IntervalUrns.MobiusRayleighContraction

noncomputable section

namespace IntervalUrns.StronglyRayleighHomogenization

private lemma continuous_finset_sum' {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod' {α β ι : Type*} [TopologicalSpace α] [CommMonoid β]
    [TopologicalSpace β] [ContinuousMul β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∏ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma eval_finset_sum' {ι : Type*} (w : ℂ) (s : Finset ι) (g : ι → Polynomial ℂ) :
    (∑ i ∈ s, g i).eval w = ∑ i ∈ s, (g i).eval w := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma eval_finset_prod' {ι : Type*} (w : ℂ) (s : Finset ι) (g : ι → Polynomial ℂ) :
    (∏ i ∈ s, g i).eval w = ∏ i ∈ s, (g i).eval w := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.prod_insert ha, ih]

private lemma coeff_finset_sum' {ι : Type*} (k : ℕ) (s : Finset ι) (g : ι → Polynomial ℂ) :
    (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-! ### Part 1: 3-Line Monic Hurwitz Lemma & Clopen Root-Sign Persistence -/

/-- **3-Line Monic Hurwitz Lower Bound**:
If `p : Polynomial ℂ` is nonzero and every root `r ∈ p.roots` satisfies `δ ≤ ‖z - r‖` (with `0 ≤ δ`),
then `‖p.leadingCoeff‖ * δ ^ p.natDegree ≤ ‖p.eval z‖`. -/
lemma norm_eval_ge_pow_of_roots_far (p : Polynomial ℂ) (hp : p ≠ 0) (z : ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hfar : ∀ r ∈ p.roots, δ ≤ ‖z - r‖) :
    ‖p.leadingCoeff‖ * δ ^ p.natDegree ≤ ‖p.eval z‖ := by
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = p.natDegree := hsplits.natDegree_eq_card_roots.symm
  have hfac : Polynomial.C p.leadingCoeff *
      (p.roots.map fun r => Polynomial.X - Polynomial.C r).prod = p :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hprod_eval : ∀ s : Multiset ℂ,
      (s.map fun r => Polynomial.X - Polynomial.C r).prod.eval z =
      (s.map fun r => z - r).prod := by
    intro s
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih => simp [ih]
  have heval : p.eval z = p.leadingCoeff * (p.roots.map fun r => z - r).prod := by
    conv_lhs => rw [← hfac]
    simp [Polynomial.eval_mul, Polynomial.eval_C, hprod_eval]
  rw [heval, norm_mul]
  have hnorm_prod : ∀ s : Multiset ℂ, (∀ r ∈ s, δ ≤ ‖z - r‖) →
      δ ^ s.card ≤ ‖(s.map fun r => z - r).prod‖ := by
    intro s hs
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
      exact mul_le_mul (hs a (Multiset.mem_cons_self a s))
        (ih fun r hr => hs r (Multiset.mem_cons_of_mem hr))
        (pow_nonneg hδ _) (norm_nonneg _)
  rw [← hcard]
  exact mul_le_mul_of_nonneg_left (hnorm_prod p.roots hfar) (norm_nonneg _)

/-- **Cauchy Root Bound**:
Every root `r` of a degree-`d` polynomial `p = c_d X^d + ∑_{k < d} c_k X^k` with `c_d ≠ 0`
satisfies `‖r‖ ≤ 1 + (∑ k ∈ Finset.range d, ‖p.coeff k‖) / ‖p.coeff d‖`. -/
lemma cauchy_root_bound (p : Polynomial ℂ) (d : ℕ) (hdeg : p.natDegree = d)
    (hcd : p.coeff d ≠ 0) {r : ℂ} (hr : p.eval r = 0) :
    ‖r‖ ≤ 1 + (∑ k ∈ Finset.range d, ‖p.coeff k‖) / ‖p.coeff d‖ := by
  by_cases hr1 : ‖r‖ ≤ 1
  · have hnn : 0 ≤ (∑ k ∈ Finset.range d, ‖p.coeff k‖) / ‖p.coeff d‖ :=
      div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
    linarith
  · push_neg at hr1
    have hr_pos : 0 < ‖r‖ := by linarith
    have hcd_pos : 0 < ‖p.coeff d‖ := norm_pos_iff.mpr hcd
    have heval : p.eval r = p.coeff d * r ^ d + ∑ k ∈ Finset.range d, p.coeff k * r ^ k := by
      rw [Polynomial.eval_eq_sum_range' (by omega : p.natDegree < d + 1),
          Finset.sum_range_succ, add_comm]
    have htop : p.coeff d * r ^ d = -(∑ k ∈ Finset.range d, p.coeff k * r ^ k) := by
      have : p.coeff d * r ^ d + ∑ k ∈ Finset.range d, p.coeff k * r ^ k = 0 := by
        rw [← heval, hr]
      exact eq_neg_of_add_eq_zero_left this
    have hle : ‖p.coeff d‖ * ‖r‖ ^ d ≤ (∑ k ∈ Finset.range d, ‖p.coeff k‖) * ‖r‖ ^ (d - 1) := by
      calc ‖p.coeff d‖ * ‖r‖ ^ d
          = ‖p.coeff d * r ^ d‖ := by rw [norm_mul, norm_pow]
        _ = ‖∑ k ∈ Finset.range d, p.coeff k * r ^ k‖ := by rw [htop, norm_neg]
        _ ≤ ∑ k ∈ Finset.range d, ‖p.coeff k * r ^ k‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.range d, ‖p.coeff k‖ * ‖r‖ ^ k := by
            refine Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_pow]
        _ ≤ ∑ k ∈ Finset.range d, ‖p.coeff k‖ * ‖r‖ ^ (d - 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkd : k ≤ d - 1 := by
              have := Finset.mem_range.mp hk; omega
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_of_lt hr1) hkd) (norm_nonneg _)
        _ = (∑ k ∈ Finset.range d, ‖p.coeff k‖) * ‖r‖ ^ (d - 1) := (Finset.sum_mul _ _ _).symm
    have hd_pos : 1 ≤ d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      subst hd_eq
      simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, zero_mul] at hle
      linarith
    have hpow : ‖r‖ ^ d = ‖r‖ ^ (d - 1) * ‖r‖ := by
      conv_lhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ]
    rw [hpow] at hle
    have hpow_pos : 0 < ‖r‖ ^ (d - 1) := pow_pos hr_pos _
    have hmul : ‖p.coeff d‖ * ‖r‖ ≤ ∑ k ∈ Finset.range d, ‖p.coeff k‖ := by
      nlinarith
    have hdiv : ‖r‖ ≤ (∑ k ∈ Finset.range d, ‖p.coeff k‖) / ‖p.coeff d‖ := by
      rw [le_div_iff₀ hcd_pos]; linarith
    linarith

/-- **Clopen Root-Sign Persistence**:
Let `F : ℝ → Polynomial ℂ` be a family of degree-`d` polynomials whose coefficients `k ↦ (F τ).coeff k`
are continuous on `ℝ`, with constant nonzero leading coefficient `c ≠ 0` (`(F τ).coeff d = c` and
`(F τ).natDegree = d` for all `τ ∈ [0, 1]`).
If `F 0` has all roots in the open lower half-plane (`r.im < 0`), and for every `τ ∈ [0, 1]`
`F τ` has NO real root (`∀ t : ℝ, (F τ).eval t ≠ 0`), then `F 1` has all roots in `Im < 0`. -/
lemma poly_all_roots_im_neg_of_homotopy (d : ℕ) (c : ℂ) (hc : c ≠ 0)
    (F : ℝ → Polynomial ℂ)
    (hdeg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, (F τ).natDegree = d)
    (hlead : ∀ τ ∈ Set.Icc (0 : ℝ) 1, (F τ).coeff d = c)
    (hcont : ∀ k ≤ d, Continuous (fun τ : ℝ => (F τ).coeff k))
    (h0 : ∀ r ∈ (F 0).roots, r.im < 0)
    (hnoreal : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, (F τ).eval (t : ℂ) ≠ 0) :
    ∀ r ∈ (F 1).roots, r.im < 0 := by
  -- Step 1: Uniform Cauchy root bound `R` on `τ ∈ [0, 1]`.
  have hcomp_I : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have hne_I : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have hsum_cont : Continuous (fun τ : ℝ => ∑ k ∈ Finset.range d, ‖(F τ).coeff k‖) :=
    continuous_finset_sum' _ _ fun k hk =>
      (hcont k (le_of_lt (Finset.mem_range.mp hk))).norm
  obtain ⟨τ_max, _, hτ_max⟩ := hcomp_I.exists_isMaxOn hne_I hsum_cont.continuousOn
  set M : ℝ := ∑ k ∈ Finset.range d, ‖(F τ_max).coeff k‖
  set R : ℝ := 1 + M / ‖c‖
  have hR_bound : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ r : ℂ, (F τ).eval r = 0 → ‖r‖ ≤ R := by
    intro τ hτ r hr
    have hcb := cauchy_root_bound (F τ) d (hdeg τ hτ) (by rw [hlead τ hτ]; exact hc) hr
    rw [hlead τ hτ] at hcb
    have hM : ∑ k ∈ Finset.range d, ‖(F τ).coeff k‖ ≤ M := hτ_max hτ
    have hdiv : (∑ k ∈ Finset.range d, ‖(F τ).coeff k‖) / ‖c‖ ≤ M / ‖c‖ :=
      div_le_div_of_nonneg_right hM (norm_nonneg _)
    linarith
  -- Step 2: Compact set `K = {z : 0 ≤ z.im ∧ ‖z‖ ≤ R}` and joint continuity of `(τ, z) ↦ (F τ).eval z`.
  set K : Set ℂ := {z : ℂ | 0 ≤ z.im ∧ ‖z‖ ≤ R}
  have hK_compact : IsCompact K := by
    have hclosed : IsClosed {z : ℂ | 0 ≤ z.im} :=
      isClosed_le continuous_const Complex.continuous_im
    have hball : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
    have hK_eq : K = Metric.closedBall (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im} := by
      ext z; simp [K, Metric.mem_closedBall, dist_zero_right, and_comm]
    rw [hK_eq]
    exact hball.inter_right hclosed
  have hF_eval_eq : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ,
      (F τ).eval z = ∑ k ∈ Finset.range (d + 1), (F τ).coeff k * z ^ k := by
    intro τ hτ z
    have hlt : (F τ).natDegree < d + 1 := by have := hdeg τ hτ; omega
    exact Polynomial.eval_eq_sum_range' hlt z
  have hjoint_cont : Continuous (fun p : ℝ × ℂ => ∑ k ∈ Finset.range (d + 1), (F p.1).coeff k * p.2 ^ k) :=
    continuous_finset_sum' _ _ fun k hk =>
      ((hcont k (by have := Finset.mem_range.mp hk; omega)).comp continuous_fst).mul
        (continuous_pow k |>.comp continuous_snd)
  -- Step 3: Define `S = {τ ∈ [0, 1] | ∀ r ∈ (F τ).roots, r.im < 0}` as a subset of `Subtype (Set.Icc 0 1)`.
  let I := Set.Icc (0 : ℝ) 1
  let S : Set I := {τ : I | ∀ r ∈ (F τ.1).roots, r.im < 0}
  have hF_ne : ∀ τ ∈ I, F τ ≠ 0 := by
    intro τ hτ h0'
    have := hlead τ hτ
    rw [h0', Polynomial.coeff_zero] at this
    exact hc this.symm
  -- Equivalence: `τ ∈ S ↔ ∀ z ∈ K, (F τ).eval z ≠ 0`.
  have hS_iff : ∀ τ : I, τ ∈ S ↔ ∀ z ∈ K, (F τ.1).eval z ≠ 0 := by
    intro τ
    constructor
    · intro hτ z hz hev
      have hr : z ∈ (F τ.1).roots := (Polynomial.mem_roots (hF_ne τ.1 τ.2)).mpr hev
      linarith [hτ z hr, hz.1]
    · intro hno r hr
      have hev : (F τ.1).eval r = 0 := (Polynomial.mem_roots (hF_ne τ.1 τ.2)).mp hr
      by_contra hge
      push_neg at hge
      exact hno r ⟨hge, hR_bound τ.1 τ.2 r hev⟩ hev
  -- Step 4: `S` is OPEN in `I`.
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro τ₀ hτ₀
    by_cases hK_empty : K = ∅
    · refine ⟨Set.univ, ?_, isOpen_univ, Set.mem_univ _⟩
      intro τ _; rw [hS_iff]; intro z hz; rw [hK_empty] at hz; exact False.elim hz
    · have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_empty
      have hnorm_cont : Continuous (fun z : ℂ => ‖(F τ₀.1).eval z‖) :=
        (Polynomial.continuous_eval₂ _ _).norm
      obtain ⟨z_min, hz_min, hmin⟩ := hK_compact.exists_isMinOn hK_ne hnorm_cont.continuousOn
      set δ : ℝ := ‖(F τ₀.1).eval z_min‖
      have hδ_pos : 0 < δ := norm_pos_iff.mpr ((hS_iff τ₀).mp hτ₀ z_min hz_min)
      -- Uniform bound on `‖(F τ).eval z - (F τ₀).eval z‖` over `z ∈ K`!
      have hdiff_small : ∃ ε > 0, ∀ τ : I, |τ.1 - τ₀.1| < ε →
          ∀ z ∈ K, ‖(F τ.1).eval z - (F τ₀.1).eval z‖ < δ := by
        -- For each `k ≤ d`, `‖z‖^k ≤ (max 1 R)^d` on `K`.
        set B : ℝ := (max 1 R) ^ d
        have hB_pos : 0 < B := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 R)) d
        have hcoeff_small : ∀ k ≤ d, ∃ ε_k > 0, ∀ τ : ℝ, |τ - τ₀.1| < ε_k →
            ‖(F τ).coeff k - (F τ₀.1).coeff k‖ < δ / ((d + 1 : ℝ) * B) := by
          intro k hk
          have hpos : 0 < δ / ((d + 1 : ℝ) * B) := by positivity
          have hc_at := Metric.continuousAt_iff.mp ((hcont k hk).continuousAt (x := τ₀.1)) _ hpos
          obtain ⟨ε_k, hε_k, hbound⟩ := hc_at
          exact ⟨ε_k, hε_k, fun τ hτ => by simpa [Real.dist_eq, dist_eq_norm] using hbound hτ⟩
        choose εf hεf_pos hεf_bound using hcoeff_small
        -- Take min over `k ∈ Finset.range (d + 1)`.
        have hne_fin : (Finset.range (d + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ d)⟩
        let εs := (Finset.range (d + 1)).attach.image fun k => εf k.1 (by have := Finset.mem_range.mp k.2; omega)
        have hεs_ne : εs.Nonempty := hne_fin.attach.image _
        set ε : ℝ := εs.min' hεs_ne
        have hε_pos : 0 < ε := by
          obtain ⟨x, _, heq⟩ := Finset.mem_image.mp (Finset.min'_mem εs hεs_ne)
          have hx_pos := hεf_pos x.1 (by have := Finset.mem_range.mp x.2; omega)
          linarith
        refine ⟨ε, hε_pos, fun τ hτ z hz => ?_⟩
        rw [hF_eval_eq τ.1 τ.2 z, hF_eval_eq τ₀.1 τ₀.2 z, ← Finset.sum_sub_distrib]
        calc ‖∑ k ∈ Finset.range (d + 1), ((F τ.1).coeff k * z ^ k - (F τ₀.1).coeff k * z ^ k)‖
            ≤ ∑ k ∈ Finset.range (d + 1), ‖(F τ.1).coeff k * z ^ k - (F τ₀.1).coeff k * z ^ k‖ :=
              norm_sum_le _ _
          _ < ∑ _k ∈ Finset.range (d + 1), (δ / ((d + 1 : ℝ) * B)) * B := by
              refine Finset.sum_lt_sum_of_nonempty hne_fin fun k hk => ?_
              have hkd : k ≤ d := by have := Finset.mem_range.mp hk; omega
              have hε_le : ε ≤ εf k hkd :=
                Finset.min'_le εs _ (Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, rfl⟩)
              have hck := hεf_bound k hkd τ.1 (lt_of_lt_of_le hτ hε_le)
              have hzk : ‖z ^ k‖ ≤ B := by
                rw [norm_pow]
                calc ‖z‖ ^ k ≤ (max 1 R) ^ k :=
                      pow_le_pow_left₀ (norm_nonneg _) (le_trans hz.2 (le_max_right 1 R)) k
                  _ ≤ (max 1 R) ^ d := pow_le_pow_right₀ (le_max_left 1 R) hkd
              have heq_sub : (F τ.1).coeff k * z ^ k - (F τ₀.1).coeff k * z ^ k =
                  ((F τ.1).coeff k - (F τ₀.1).coeff k) * z ^ k := by ring
              rw [heq_sub, norm_mul]
              calc ‖(F τ.1).coeff k - (F τ₀.1).coeff k‖ * ‖z ^ k‖
                  ≤ ‖(F τ.1).coeff k - (F τ₀.1).coeff k‖ * B :=
                    mul_le_mul_of_nonneg_left hzk (norm_nonneg _)
                _ < (δ / ((d + 1 : ℝ) * B)) * B :=
                    mul_lt_mul_of_pos_right hck hB_pos
          _ = δ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              have hd1 : (d + 1 : ℝ) ≠ 0 := by positivity
              have hB0 : B ≠ 0 := ne_of_gt hB_pos
              push_cast; field_simp
      obtain ⟨ε, hε_pos, hε⟩ := hdiff_small
      refine ⟨{τ : I | |τ.1 - τ₀.1| < ε}, ?_, ?_, by simp [hε_pos]⟩
      · intro τ hτ
        rw [hS_iff]
        intro z hz hev
        have h1 : δ ≤ ‖(F τ₀.1).eval z‖ := hmin hz
        have h2 : ‖(F τ.1).eval z - (F τ₀.1).eval z‖ < δ := hε τ hτ z hz
        rw [hev, zero_sub, norm_neg] at h2
        linarith
      · exact isOpen_lt (continuous_abs.comp (continuous_subtype_val.sub continuous_const)) continuous_const
  -- Step 5: `S` is CLOSED in `I` (via our 3-line Monic Hurwitz lemma + `hnoreal`!).
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro τ₀ hτ₀
    have hnot : ¬ (∀ r ∈ (F τ₀.1).roots, r.im < 0) := hτ₀
    push_neg at hnot
    obtain ⟨r₀, hr₀, hr₀_im⟩ := hnot
    have hr₀_ev : (F τ₀.1).eval r₀ = 0 := (Polynomial.mem_roots (hF_ne τ₀.1 τ₀.2)).mp hr₀
    have hr₀_pos : 0 < r₀.im := by
      rcases eq_or_lt_of_le hr₀_im with heq | hlt
      · exfalso
        have hr₀_real : r₀ = (r₀.re : ℂ) := Complex.ext rfl (by simp [← heq])
        rw [hr₀_real] at hr₀_ev
        exact hnoreal τ₀.1 τ₀.2 r₀.re hr₀_ev
      · exact hlt
    -- Any `τ ∈ S` has all roots in `Im < 0`, so every root is at distance `≥ r₀.im` from `r₀`!
    -- By the 3-line Hurwitz lemma, `‖c‖ * r₀.im ^ d ≤ ‖(F τ).eval r₀‖`.
    -- Yet `(F τ).eval r₀ → (F τ₀).eval r₀ = 0` continuously as `τ → τ₀`!
    set η : ℝ := ‖c‖ * r₀.im ^ d
    have hη_pos : 0 < η := mul_pos (norm_pos_iff.mpr hc) (pow_pos hr₀_pos d)
    have hev_cont : Continuous (fun τ : I => ∑ k ∈ Finset.range (d + 1), (F τ.1).coeff k * r₀ ^ k) :=
      continuous_finset_sum' _ _ fun k hk =>
        ((hcont k (by have := Finset.mem_range.mp hk; omega)).comp continuous_subtype_val).mul continuous_const
    let U : Set I := {τ : I | ‖∑ k ∈ Finset.range (d + 1), (F τ.1).coeff k * r₀ ^ k‖ < η}
    refine ⟨U, ?_, isOpen_lt hev_cont.norm continuous_const, ?_⟩
    · intro τ hτ hτS
      have hfar : ∀ r ∈ (F τ.1).roots, r₀.im ≤ ‖r₀ - r‖ := by
        intro r hr
        have hrim : r.im < 0 := hτS r hr
        have him : r₀.im ≤ (r₀ - r).im := by simp; linarith
        exact le_trans him (le_trans (le_abs_self _) (Complex.abs_im_le_norm (r₀ - r)))
      have hlb := norm_eval_ge_pow_of_roots_far (F τ.1) (hF_ne τ.1 τ.2) r₀ (le_of_lt hr₀_pos) hfar
      rw [Polynomial.leadingCoeff, hdeg τ.1 τ.2, hlead τ.1 τ.2] at hlb
      rw [hF_eval_eq τ.1 τ.2 r₀] at hlb
      exact not_lt_of_ge hlb hτ
    · show ‖∑ k ∈ Finset.range (d + 1), (F τ₀.1).coeff k * r₀ ^ k‖ < η
      rw [← hF_eval_eq τ₀.1 τ₀.2 r₀, hr₀_ev, norm_zero]
      exact hη_pos
  -- Step 6: Since `I = [0, 1]` is connected, `S` is clopen and `0 ∈ S`, we get `S = univ`, so `1 ∈ S`!
  have hconn : ConnectedSpace I :=
    Subtype.connectedSpace ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, isPreconnected_Icc⟩
  have hclopen : IsClopen S := ⟨hS_closed, hS_open⟩
  have hS_ne : S.Nonempty := ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, h0⟩
  have hS_univ : S = Set.univ := hclopen.eq_univ hS_ne
  have h1_mem : (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ : I) ∈ S := by rw [hS_univ]; trivial
  exact h1_mem

/-! ### Part 2: Gårding's 6-Line Hyperbolicity Cone Proof of Single-Variable Homogenization -/

/-- Support cardinality of a Boolean configuration `ω : Fin N → Bool`. -/
def boolCard {N : ℕ} (ω : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin N => ω i = true).card

lemma boolCard_le {N : ℕ} (ω : Fin N → Bool) : boolCard ω ≤ N := by
  unfold boolCard
  exact le_trans (Finset.card_le_univ _) (by simp)

/-- Single-variable degree-`d` homogenization of `μ : (Fin N → Bool) → ℝ`:
`H_d(z, w) = ∑ ω, μ ω * (∏ i, if ω i then z i else 1) * w ^ (d - boolCard ω)`. -/
def homogEval {N : ℕ} (μ : (Fin N → Bool) → ℝ) (d : ℕ) (z : Fin N → ℂ) (w : ℂ) : ℂ :=
  ∑ ω : Fin N → Bool, (μ ω : ℂ) * (∏ i : Fin N, if ω i then z i else 1) * w ^ (d - boolCard ω)

/-- Generating polynomial evaluation of `μ : (Fin N → Bool) → ℝ` at `z : Fin N → ℂ`. -/
def genPolyEval {N : ℕ} (μ : (Fin N → Bool) → ℝ) (z : Fin N → ℂ) : ℂ :=
  ∑ ω : Fin N → Bool, (μ ω : ℂ) * ∏ i : Fin N, if ω i then z i else 1

/-- For `w ≠ 0` and `∀ ω, μ ω ≠ 0 → boolCard ω ≤ d`, `homogEval μ d z w = w^d * genPolyEval μ (z / w)`. -/
lemma homogEval_eq_pow_mul_genPolyEval {N : ℕ} (μ : (Fin N → Bool) → ℝ) (d : ℕ)
    (hdeg : ∀ ω, μ ω ≠ 0 → boolCard ω ≤ d) (z : Fin N → ℂ) {w : ℂ} (hw : w ≠ 0) :
    homogEval μ d z w = w ^ d * genPolyEval μ (fun i => z i / w) := by
  unfold homogEval genPolyEval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hμ : μ ω = 0
  · simp [hμ]
  · have hle : boolCard ω ≤ d := hdeg ω hμ
    have hprod : (∏ i : Fin N, if ω i then z i / w else (1 : ℂ)) =
        (∏ i : Fin N, if ω i then z i else 1) / w ^ boolCard ω := by
      have h1 : (∏ i : Fin N, if ω i then z i / w else (1 : ℂ)) =
          ∏ i : Fin N, (if ω i then z i else 1) / (if ω i then w else 1) :=
        Finset.prod_congr rfl fun i _ => by cases ω i <;> simp
      rw [h1, Finset.prod_div_distrib]
      congr 1
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      rfl
    rw [hprod]
    have hpow : w ^ d = w ^ (d - boolCard ω) * w ^ boolCard ω := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have hw_pow : w ^ boolCard ω ≠ 0 := pow_ne_zero _ hw
    rw [hpow]
    field_simp

/-- Conjugation symmetry: if `IsStronglyRayleigh N μ`, then `genPolyEval μ z ≠ 0` on `(-ℍ)^N`. -/
lemma genPolyEval_ne_zero_of_im_neg {N : ℕ} {μ : (Fin N → Bool) → ℝ} (hSR : IsStronglyRayleigh N μ)
    (z : Fin N → ℂ) (hz : ∀ i, (z i).im < 0) : genPolyEval μ z ≠ 0 := by
  have hconj : starRingEnd ℂ (genPolyEval μ z) = genPolyEval μ (fun i => starRingEnd ℂ (z i)) := by
    unfold genPolyEval
    simp only [map_sum, map_mul, Complex.conj_ofReal, map_prod]
    refine Finset.sum_congr rfl fun ω _ => congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
    cases ω i <;> simp
  intro h0
  have h0' : genPolyEval μ (fun i => starRingEnd ℂ (z i)) = 0 := by
    rw [← hconj, h0, map_zero]
  exact hSR.2 (fun i => starRingEnd ℂ (z i))
    (fun i => Or.inl (by simp [hz i])) h0'

/-- **Exact Total Degree** of a nonzero nonnegative measure `μ : (Fin N → Bool) → ℝ`. -/
def maxSupportCard {N : ℕ} (μ : (Fin N → Bool) → ℝ) : ℕ :=
  ((Finset.univ : Finset (Fin N → Bool)).filter (fun ω => μ ω ≠ 0)).sup boolCard

lemma maxSupportCard_le {N : ℕ} (μ : (Fin N → Bool) → ℝ) : maxSupportCard μ ≤ N := by
  unfold maxSupportCard
  exact Finset.sup_le fun ω _ => boolCard_le ω

lemma boolCard_le_maxSupportCard {N : ℕ} (μ : (Fin N → Bool) → ℝ) {ω : Fin N → Bool} (hω : μ ω ≠ 0) :
    boolCard ω ≤ maxSupportCard μ :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hω⟩)

/-- **Top-Degree Homogeneous Part** of `μ` at `d = maxSupportCard μ` is strictly positive at `1`. -/
lemma topPart_one_pos {N : ℕ} {μ : (Fin N → Bool) → ℝ} (hSR : IsStronglyRayleigh N μ) :
    0 < ∑ ω : Fin N → Bool, if boolCard ω = maxSupportCard μ then μ ω else 0 := by
  have hne : ((Finset.univ : Finset (Fin N → Bool)).filter (fun ω => μ ω ≠ 0)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall : ∀ ω, μ ω = 0 := by
      intro ω; by_contra hne0
      have : ω ∈ Finset.univ.filter (fun ω => μ ω ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hne0⟩
      rw [hempty] at this; exact Finset.notMem_empty _ this
    have hzero : genPolyEval μ (fun _ => (1 : ℂ)) = 0 := by
      unfold genPolyEval; simp [hall]
    exact hSR.2 (fun _ => (1 : ℂ)) (fun _ => Or.inr ⟨by simp, by norm_num⟩) hzero
  obtain ⟨ω₀, hω₀_mem, hω₀_max⟩ :=
    Finset.exists_mem_eq_sup _ hne boolCard
  have hμ₀_pos : 0 < μ ω₀ :=
    lt_of_le_of_ne (hSR.1 ω₀) (Ne.symm (Finset.mem_filter.mp hω₀_mem).2)
  have hcard₀ : boolCard ω₀ = maxSupportCard μ := hω₀_max.symm
  calc 0 < μ ω₀ := hμ₀_pos
    _ = (if boolCard ω₀ = maxSupportCard μ then μ ω₀ else 0) := by simp [hcard₀]
    _ ≤ ∑ ω : Fin N → Bool, if boolCard ω = maxSupportCard μ then μ ω else 0 :=
        Finset.single_le_sum (f := fun ω => if boolCard ω = maxSupportCard μ then μ ω else 0)
          (fun ω _ => by by_cases h : boolCard ω = maxSupportCard μ <;> simp [h, hSR.1 ω])
          (Finset.mem_univ ω₀)

/-- Helper: polynomial `s ↦ homogEval μ d (x + s • 1) w` as a `Polynomial ℂ`. -/
def homogLinePoly {N : ℕ} (μ : (Fin N → Bool) → ℝ) (d : ℕ)
    (x v : Fin N → ℂ) (x₀ v₀ : ℂ) : Polynomial ℂ :=
  ∑ ω : Fin N → Bool,
    Polynomial.C (μ ω : ℂ) *
    (∏ i : Fin N, if ω i then Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X else 1) *
    (Polynomial.C x₀ + Polynomial.C v₀ * Polynomial.X) ^ (d - boolCard ω)

lemma homogLinePoly_eval {N : ℕ} (μ : (Fin N → Bool) → ℝ) (d : ℕ)
    (x v : Fin N → ℂ) (x₀ v₀ t : ℂ) :
    (homogLinePoly μ d x v x₀ v₀).eval t =
      homogEval μ d (fun i => x i + v i * t) (x₀ + v₀ * t) := by
  unfold homogLinePoly homogEval
  rw [eval_finset_sum']
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, eval_finset_prod']
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  cases ω i <;> simp

lemma homogLinePoly_natDegree_le {N : ℕ} (μ : (Fin N → Bool) → ℝ) (d : ℕ)
    (hdeg : ∀ ω, μ ω ≠ 0 → boolCard ω ≤ d) (x v : Fin N → ℂ) (x₀ v₀ : ℂ) :
    (homogLinePoly μ d x v x₀ v₀).natDegree ≤ d := by
  unfold homogLinePoly
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  refine Finset.sup_le fun ω _ => ?_
  by_cases hμ : μ ω = 0
  · simp [hμ]
  · have hle : boolCard ω ≤ d := hdeg ω hμ
    have hprod_deg : (∏ i : Fin N, if ω i then Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X else 1).natDegree ≤
        boolCard ω := by
      calc (∏ i : Fin N, if ω i then Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X else 1).natDegree
          ≤ ∑ i : Fin N, (if ω i then Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X else 1).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ i : Fin N, if ω i then 1 else 0 := by
            refine Finset.sum_le_sum fun i _ => ?_
            cases ω i
            · simp
            · simp only [↓reduceIte]
              exact le_trans (Polynomial.natDegree_add_le _ _)
                (max_le (by simp) (le_trans (Polynomial.natDegree_mul_le) (by simp)))
        _ = boolCard ω := by
            unfold boolCard; rw [Finset.sum_boole, Nat.cast_id]
    have hpow_deg : ((Polynomial.C x₀ + Polynomial.C v₀ * Polynomial.X) ^ (d - boolCard ω)).natDegree ≤
        d - boolCard ω := by
      refine le_trans (Polynomial.natDegree_pow_le) ?_
      have hlin : (Polynomial.C x₀ + Polynomial.C v₀ * Polynomial.X).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_add_le _ _)
          (max_le (by simp) (le_trans (Polynomial.natDegree_mul_le) (by simp)))
      nlinarith
    have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (μ ω : ℂ) *
        ∏ i : Fin N, if ω i then Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X else 1)
      (q := (Polynomial.C x₀ + Polynomial.C v₀ * Polynomial.X) ^ (d - boolCard ω))
    have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C (μ ω : ℂ))
      (q := ∏ i : Fin N, if ω i then Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X else 1)
    simp only [Polynomial.natDegree_C, zero_add] at h2
    calc _ ≤ (Polynomial.C (μ ω : ℂ) *
            ∏ i : Fin N, if ω i then Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X else 1).natDegree +
            ((Polynomial.C x₀ + Polynomial.C v₀ * Polynomial.X) ^ (d - boolCard ω)).natDegree := h1
      _ ≤ boolCard ω + (d - boolCard ω) := Nat.add_le_add (le_trans h2 hprod_deg) hpow_deg
      _ = d := Nat.add_sub_of_le hle

/-- Coefficient of `X^d` in `homogLinePoly μ d x v x₀ v₀` is `homogEval μ d v v₀`! -/
lemma homogLinePoly_coeff_top {N : ℕ} (μ : (Fin N → Bool) → ℝ) (d : ℕ)
    (hdeg : ∀ ω, μ ω ≠ 0 → boolCard ω ≤ d) (x v : Fin N → ℂ) (x₀ v₀ : ℂ) :
    (homogLinePoly μ d x v x₀ v₀).coeff d = homogEval μ d v v₀ := by
  unfold homogLinePoly homogEval
  rw [coeff_finset_sum']
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hμ : μ ω = 0
  · simp [hμ]
  · have hle : boolCard ω ≤ d := hdeg ω hμ
    rw [mul_assoc, Polynomial.coeff_C_mul, mul_assoc]
    congr 1
    -- Degree of `P := ∏ i, ...` is `≤ boolCard ω`, degree of `Q := (x₀ + v₀ X)^(d - boolCard ω)` is `≤ d - boolCard ω`,
    -- and their sum is `d`! So `(P * Q).coeff d = P.coeff (boolCard ω) * Q.coeff (d - boolCard ω)`.
    set P : Polynomial ℂ := ∏ i : Fin N, if ω i then Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X else 1
    set Q : Polynomial ℂ := (Polynomial.C x₀ + Polynomial.C v₀ * Polynomial.X) ^ (d - boolCard ω)
    have hP_deg : ∀ k > boolCard ω, P.coeff k = 0 := by
      intro k hk
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      calc P.natDegree
          ≤ ∑ i : Fin N, (if ω i then Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X else 1).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ i : Fin N, if ω i then 1 else 0 := by
            refine Finset.sum_le_sum fun i _ => ?_
            cases ω i
            · simp
            · simp only [↓reduceIte]
              exact le_trans (Polynomial.natDegree_add_le _ _)
                (max_le (by simp) (le_trans (Polynomial.natDegree_mul_le) (by simp)))
        _ = boolCard ω := by unfold boolCard; rw [Finset.sum_boole, Nat.cast_id]
        _ < k := hk
    have hQ_deg : ∀ k > d - boolCard ω, Q.coeff k = 0 := by
      intro k hk
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      calc Q.natDegree
          ≤ (d - boolCard ω) * (Polynomial.C x₀ + Polynomial.C v₀ * Polynomial.X).natDegree :=
            Polynomial.natDegree_pow_le
        _ ≤ (d - boolCard ω) * 1 := by
            refine Nat.mul_le_mul_left _ ?_
            exact le_trans (Polynomial.natDegree_add_le _ _)
              (max_le (by simp) (le_trans (Polynomial.natDegree_mul_le) (by simp)))
        _ < k := by omega
    have hmul : (P * Q).coeff d = P.coeff (boolCard ω) * Q.coeff (d - boolCard ω) := by
      rw [Polynomial.coeff_mul]
      rw [Finset.sum_eq_single (boolCard ω, d - boolCard ω)]
      · intro ab hab hne
        have hsum := Finset.mem_antidiagonal.mp hab
        by_cases h1 : ab.1 > boolCard ω
        · rw [hP_deg ab.1 h1, zero_mul]
        · have h2 : ab.2 > d - boolCard ω := by
            by_contra h2; push_neg at h1 h2
            have ha : ab.1 = boolCard ω := by omega
            have hb : ab.2 = d - boolCard ω := by omega
            exact hne (Prod.ext ha hb)
          rw [hQ_deg ab.2 h2, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le hle)) hnot
    change (P * Q).coeff d = _
    rw [hmul]
    -- Now compute `P.coeff (boolCard ω) = ∏ i, if ω i then v i else 1` and `Q.coeff (d - boolCard ω) = v₀ ^ (d - boolCard ω)`.
    have hQ_top : Q.coeff (d - boolCard ω) = v₀ ^ (d - boolCard ω) := by
      have hrec : ∀ m : ℕ, ((Polynomial.C x₀ + Polynomial.C v₀ * Polynomial.X) ^ m).coeff m = v₀ ^ m := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, Polynomial.coeff_mul]
          rw [Finset.sum_eq_single (m, 1)]
          · rw [ih]; simp [Polynomial.coeff_C]; ring
          · intro ab hab hne
            have hsum := Finset.mem_antidiagonal.mp hab
            by_cases h1 : ab.1 > m
            · have hdegm : ((Polynomial.C x₀ + Polynomial.C v₀ * Polynomial.X) ^ m).natDegree ≤ m := by
                refine le_trans Polynomial.natDegree_pow_le ?_
                have hlin : (Polynomial.C x₀ + Polynomial.C v₀ * Polynomial.X).natDegree ≤ 1 :=
                  le_trans (Polynomial.natDegree_add_le _ _)
                    (max_le (by simp) (le_trans Polynomial.natDegree_mul_le (by simp)))
                nlinarith
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegm h1), zero_mul]
            · have h2 : ab.2 > 1 := by
                by_contra h2; push_neg at h1 h2
                exact hne (Prod.ext (by omega) (by omega))
              have hlin : (Polynomial.C x₀ + Polynomial.C v₀ * Polynomial.X).natDegree ≤ 1 :=
                le_trans (Polynomial.natDegree_add_le _ _)
                  (max_le (by simp) (le_trans Polynomial.natDegree_mul_le (by simp)))
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hlin h2), mul_zero]
          · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
      exact hrec (d - boolCard ω)
    have hP_top : P.coeff (boolCard ω) = ∏ i : Fin N, if ω i then v i else 1 := by
      have hrec : ∀ s : Finset (Fin N),
          (∏ i ∈ s, if ω i then Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X else 1).coeff
            ((s.filter fun i => ω i = true).card) = ∏ i ∈ s, if ω i then v i else 1 := by
        intro s; induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.filter_insert]
          cases hωa : ω a
          · simp [ih]
          · simp only [↓reduceIte]
            have ha_not : a ∉ s.filter (fun i => ω i = true) := fun h => ha (Finset.mem_filter.mp h).1
            rw [Finset.card_insert_of_notMem ha_not]
            rw [Polynomial.coeff_mul, Finset.sum_eq_single (1, (s.filter fun i => ω i = true).card)]
            · rw [ih]; simp [Polynomial.coeff_C]
            · intro ab hab hne
              have hsum := Finset.mem_antidiagonal.mp hab
              by_cases h1 : ab.1 > 1
              · have hlin : (Polynomial.C (x a) + Polynomial.C (v a) * Polynomial.X).natDegree ≤ 1 :=
                  le_trans (Polynomial.natDegree_add_le _ _)
                    (max_le (by simp) (le_trans Polynomial.natDegree_mul_le (by simp)))
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hlin h1), zero_mul]
              · have h2 : ab.2 > (s.filter fun i => ω i = true).card := by
                  by_contra h2; push_neg at h1 h2
                  exact hne (Prod.ext (by omega) (by omega))
                have hds : (∏ i ∈ s, if ω i then Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X else 1).natDegree ≤
                    (s.filter fun i => ω i = true).card := by
                  calc _ ≤ ∑ i ∈ s, (if ω i then Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X else 1).natDegree :=
                        Polynomial.natDegree_prod_le _ _
                    _ ≤ ∑ i ∈ s, if ω i then 1 else 0 := by
                        refine Finset.sum_le_sum fun i _ => ?_
                        cases ω i
                        · simp
                        · simp only [↓reduceIte]
                          exact le_trans (Polynomial.natDegree_add_le _ _)
                            (max_le (by simp) (le_trans Polynomial.natDegree_mul_le (by simp)))
                    _ = (s.filter fun i => ω i = true).card := by
                        rw [Finset.sum_boole, Nat.cast_id]
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hds h2), mul_zero]
            · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
      exact hrec Finset.univ
    rw [hP_top, hQ_top]

/-- Continuity of `τ ↦ (homogLinePoly μ d (fun i => τ * x i + s * 1) v (τ * x₀) v₀).coeff k`. -/
lemma continuous_homogLinePoly_coeff {N : ℕ} (μ : (Fin N → Bool) → ℝ) (d : ℕ)
    (x : Fin N → ℝ) (s : ℂ) (v : Fin N → ℝ) (x₀ v₀ : ℝ) (k : ℕ) :
    Continuous (fun τ : ℝ =>
      (homogLinePoly μ d (fun i => (τ : ℂ) * (x i : ℂ) + s) (fun i => (v i : ℂ))
        ((τ : ℂ) * (x₀ : ℂ)) (v₀ : ℂ)).coeff k) := by
  -- Use `Polynomial.coeff` linearity: every coefficient of a finite sum/product of polynomials
  -- whose coefficients are continuous functions of `τ` is continuous in `τ`!
  have hprod_cont : ∀ (s' : Finset (Fin N)) (f : Fin N → ℝ → Polynomial ℂ),
      (∀ i ∈ s', ∀ j, Continuous (fun τ : ℝ => (f i τ).coeff j)) →
      ∀ j, Continuous (fun τ : ℝ => (∏ i ∈ s', f i τ).coeff j) := by
    intro s'
    induction s' using Finset.induction with
    | empty => intro f _ j; simp only [Finset.prod_empty]; exact continuous_const
    | insert a s' ha ih =>
      intro f hf j
      have hmul : ∀ τ, (∏ i ∈ insert a s', f i τ).coeff j =
          ∑ ab ∈ Finset.antidiagonal j, (f a τ).coeff ab.1 * (∏ i ∈ s', f i τ).coeff ab.2 := by
        intro τ; rw [Finset.prod_insert ha, Polynomial.coeff_mul]
      simp_rw [hmul]
      exact continuous_finset_sum' _ _ fun ab _ =>
        (hf a (Finset.mem_insert_self a s') ab.1).mul
          (ih f (fun i hi => hf i (Finset.mem_insert_of_mem hi)) ab.2)
  have hpow_cont : ∀ (g : ℝ → Polynomial ℂ),
      (∀ j, Continuous (fun τ : ℝ => (g τ).coeff j)) →
      ∀ m j, Continuous (fun τ : ℝ => ((g τ) ^ m).coeff j) := by
    intro g hg m
    induction m with
    | zero => intro j; simp only [pow_zero]; exact continuous_const
    | succ m ih =>
      intro j
      have hmul : ∀ τ, ((g τ) ^ (m + 1)).coeff j =
          ∑ ab ∈ Finset.antidiagonal j, ((g τ) ^ m).coeff ab.1 * (g τ).coeff ab.2 := by
        intro τ; rw [pow_succ, Polynomial.coeff_mul]
      simp_rw [hmul]
      exact continuous_finset_sum' _ _ fun ab _ => (ih ab.1).mul (hg ab.2)
  have hlin_cont : ∀ (a : ℝ → ℂ) (b : ℂ), Continuous a →
      ∀ j, Continuous (fun τ : ℝ => (Polynomial.C (a τ) + Polynomial.C b * Polynomial.X).coeff j) := by
    intro a b ha j
    have hcoeff : ∀ τ, (Polynomial.C (a τ) + Polynomial.C b * Polynomial.X).coeff j =
        (if j = 0 then a τ else 0) + (if j = 1 then b else 0) := by
      intro τ
      rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      by_cases h0 : j = 0 <;> by_cases h1 : j = 1 <;> simp [h0, h1, Ne.symm]
    simp_rw [hcoeff]
    by_cases h0 : j = 0
    · subst h0; simp only [↓reduceIte, zero_ne_one, add_zero]; exact ha
    · by_cases h1 : j = 1
      · subst h1; simp only [one_ne_zero, ↓reduceIte, zero_add]; exact continuous_const
      · simp only [h0, h1, ↓reduceIte, add_zero]; exact continuous_const
  unfold homogLinePoly
  simp_rw [coeff_finset_sum']
  refine continuous_finset_sum' _ _ fun ω _ => ?_
  have hmul : ∀ τ : ℝ,
      (Polynomial.C (μ ω : ℂ) *
        (∏ i : Fin N, if ω i then Polynomial.C ((τ : ℂ) * (x i : ℂ) + s) + Polynomial.C (v i : ℂ) * Polynomial.X else 1) *
        (Polynomial.C ((τ : ℂ) * (x₀ : ℂ)) + Polynomial.C (v₀ : ℂ) * Polynomial.X) ^ (d - boolCard ω)).coeff k =
      (μ ω : ℂ) * ∑ ab ∈ Finset.antidiagonal k,
        (∏ i : Fin N, if ω i then Polynomial.C ((τ : ℂ) * (x i : ℂ) + s) + Polynomial.C (v i : ℂ) * Polynomial.X else 1).coeff ab.1 *
        ((Polynomial.C ((τ : ℂ) * (x₀ : ℂ)) + Polynomial.C (v₀ : ℂ) * Polynomial.X) ^ (d - boolCard ω)).coeff ab.2 := by
    intro τ; rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul]
  simp_rw [hmul]
  refine continuous_const.mul (continuous_finset_sum' _ _ fun ab _ => ?_)
  refine (hprod_cont Finset.univ
    (fun i τ => if ω i then Polynomial.C ((τ : ℂ) * (x i : ℂ) + s) + Polynomial.C (v i : ℂ) * Polynomial.X else 1)
    (fun i _ j => ?_) ab.1).mul
    (hpow_cont (fun τ => Polynomial.C ((τ : ℂ) * (x₀ : ℂ)) + Polynomial.C (v₀ : ℂ) * Polynomial.X)
      (hlin_cont _ _ (Complex.continuous_ofReal.mul continuous_const)) (d - boolCard ω) ab.2)
  cases ω i
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact continuous_const
  · simp only [↓reduceIte]
    exact hlin_cont _ _ ((Complex.continuous_ofReal.mul continuous_const).add continuous_const) j

/-- **Hyperbolicity in direction `e = (1, ..., 1, 0)`**:
For ANY `IsStronglyRayleigh N μ`, `d = maxSupportCard μ`, ANY real `(x, x₀) ∈ ℝ^{N+1}`, and ANY
`s ∈ ℂ` with `0 < s.im`, we have `homogEval μ d (x + s) x₀ ≠ 0`.
(The `x₀ ≠ 0` case is 2 lines from `IsStronglyRayleigh`; the `x₀ = 0` top-degree case follows in
5 lines by scaling `R → ∞` via our 3-line Monic Hurwitz lemma!) -/
lemma homogEval_hyperbolic_e {N : ℕ} {μ : (Fin N → Bool) → ℝ} (hSR : IsStronglyRayleigh N μ)
    (x : Fin N → ℝ) (x₀ : ℝ) {s : ℂ} (hs : 0 < s.im) :
    homogEval μ (maxSupportCard μ) (fun i => (x i : ℂ) + s) (x₀ : ℂ) ≠ 0 := by
  set d := maxSupportCard μ
  have hdeg : ∀ ω, μ ω ≠ 0 → boolCard ω ≤ d := fun ω hω => boolCard_le_maxSupportCard μ hω
  by_cases hx₀ : x₀ = 0
  · -- Top-degree homogeneous part (`x₀ = 0`): take limit of `homogEval μ d (x + s) (1 / R)` as `R → ∞`!
    subst hx₀
    intro hzero
    -- Consider `p_ε(t) := homogLinePoly μ d x 1 ε 0` for `ε > 0`.
    -- Its `X^d` coeff is `homogEval μ d 1 0 = topPart_one > 0` (independent of `ε`!),
    -- and every root `r` of `p_ε` is REAL (by the `ε > 0` branch)!
    set c_top : ℝ := ∑ ω : Fin N → Bool, if boolCard ω = d then μ ω else 0
    have hc_pos : 0 < c_top := topPart_one_pos hSR
    have hlead_eq : ∀ ε : ℝ, homogEval μ d (fun _ => (1 : ℂ)) (0 : ℂ) = (c_top : ℂ) := by
      intro _; unfold homogEval c_top
      simp only [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hprod1 : (∏ i : Fin N, if ω i then (1 : ℂ) else 1) = 1 := by simp
      rw [hprod1, mul_one]
      by_cases hμ : μ ω = 0
      · simp [hμ]
      · have hle : boolCard ω ≤ d := hdeg ω hμ
        by_cases heq : boolCard ω = d
        · simp [heq]
        · have hne : d - boolCard ω ≠ 0 := by omega
          simp [heq, zero_pow hne]
    -- For every `ε > 0`, `p_ε` has all roots real, so `‖s - r‖ ≥ s.im` for all roots `r` of `p_ε`!
    have hlb : ∀ ε : ℝ, 0 < ε → c_top * s.im ^ d ≤
        ‖homogEval μ d (fun i => (x i : ℂ) + s) (ε : ℂ)‖ := by
      intro ε hε
      let p := homogLinePoly μ d (fun i => (x i : ℂ)) (fun _ => (1 : ℂ)) (ε : ℂ) 0
      have hp_lead : p.coeff d = (c_top : ℂ) := by
        rw [homogLinePoly_coeff_top μ d hdeg, hlead_eq ε]
      have hp_deg : p.natDegree = d := by
        apply le_antisymm (homogLinePoly_natDegree_le μ d hdeg _ _ _ _)
        exact Polynomial.le_natDegree_of_ne_zero (by rw [hp_lead]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos))
      have hp_ne : p ≠ 0 := by
        intro h0; rw [h0, Polynomial.coeff_zero] at hp_lead
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos) hp_lead.symm
      have hroots_real : ∀ r ∈ p.roots, r.im = 0 := by
        intro r hr
        have hev : homogEval μ d (fun i => (x i : ℂ) + 1 * r) ((ε : ℂ) + 0 * r) = 0 := by
          rw [← homogLinePoly_eval]; exact (Polynomial.mem_roots hp_ne).mp hr
        simp only [one_mul, zero_mul, add_zero] at hev
        have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hε)
        rw [homogEval_eq_pow_mul_genPolyEval μ d hdeg _ hε_ne] at hev
        have hg0 : genPolyEval μ (fun i => ((x i : ℂ) + r) / (ε : ℂ)) = 0 :=
          (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hε_ne)
        by_contra him
        rcases lt_or_gt_of_ne him with hlt | hgt
        · exact genPolyEval_ne_zero_of_im_neg hSR _ (fun i => by
            rw [Complex.div_ofReal_im]; exact div_neg_of_neg_of_pos (by simp [hlt]) hε) hg0
        · exact hSR.2 _ (fun i => Or.inl (by
            rw [Complex.div_ofReal_im]; exact div_pos (by simp [hgt]) hε)) hg0
      have hfar : ∀ r ∈ p.roots, s.im ≤ ‖s - r‖ := fun r hr => by
        have him : s.im = (s - r).im := by simp [hroots_real r hr]
        rw [him]
        exact le_trans (le_abs_self _) (Complex.abs_im_le_norm (s - r))
      have hbound := norm_eval_ge_pow_of_roots_far p hp_ne s (le_of_lt hs) hfar
      rw [Polynomial.leadingCoeff, hp_deg, hp_lead, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hc_pos)] at hbound
      simpa [p, homogLinePoly_eval] using hbound
    -- Yet `ε ↦ ‖homogEval μ d (x + s) ε‖` is continuous and equals `0` at `ε = 0`!
    have hcont : Continuous (fun ε : ℝ => ‖homogEval μ d (fun i => (x i : ℂ) + s) (ε : ℂ)‖) := by
      unfold homogEval
      exact (continuous_finset_sum' _ _ fun ω _ =>
        continuous_const.mul (continuous_pow _ |>.comp Complex.continuous_ofReal)).norm
    have hlim : Filter.Tendsto (fun ε : ℝ => ‖homogEval μ d (fun i => (x i : ℂ) + s) (ε : ℂ)‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h0 : ‖homogEval μ d (fun i => (x i : ℂ) + s) ((0 : ℝ) : ℂ)‖ = 0 := by
        simpa using congrArg norm hzero
      have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [h0] at ht
    have hge : c_top * s.im ^ d ≤ 0 :=
      ge_of_tendsto hlim (Filter.mem_of_superset self_mem_nhdsWithin fun ε hε => hlb ε hε)
    have hpos : 0 < c_top * s.im ^ d := mul_pos hc_pos (pow_pos hs d)
    linarith
  · -- `x₀ ≠ 0`: direct 2-line consequence of `IsStronglyRayleigh`!
    have hx₀_ne : (x₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx₀
    rw [homogEval_eq_pow_mul_genPolyEval μ d hdeg _ hx₀_ne]
    refine mul_ne_zero (pow_ne_zero _ hx₀_ne) ?_
    rcases lt_or_gt_of_ne hx₀ with hlt | hgt
    · exact genPolyEval_ne_zero_of_im_neg hSR _ (fun i => by
        rw [Complex.div_ofReal_im]; exact div_neg_of_pos_of_neg (by simp [hs]) hlt)
    · exact hSR.2 _ (fun i => Or.inl (by
        rw [Complex.div_ofReal_im]; exact div_pos (by simp [hs]) hgt))

/-- **Single-Variable Homogenization Theorem (Borcea–Brändén–Liggett 2009)**:
If `μ : (Fin N → Bool) → ℝ` is a general (non-homogeneous) Strongly Rayleigh measure,
then for every `z : Fin N → ℂ` with `∀ i, 0 < (z i).im` and every `w : ℂ` with `0 < w.im`,
its degree-`N` single-variable homogenization does not vanish:
  `homogEval μ N z w ≠ 0`. -/
theorem isStronglyRayleigh_homog_ne_zero {N : ℕ} {μ : (Fin N → Bool) → ℝ}
    (hSR : IsStronglyRayleigh N μ) (z : Fin N → ℂ) (w : ℂ)
    (hz : ∀ i, 0 < (z i).im) (hw : 0 < w.im) :
    homogEval μ N z w ≠ 0 := by
  set d := maxSupportCard μ
  have hdN : d ≤ N := maxSupportCard_le μ
  have hdeg : ∀ ω, μ ω ≠ 0 → boolCard ω ≤ d := fun ω hω => boolCard_le_maxSupportCard μ hω
  -- Reduce `homogEval μ N z w` to `w^(N - d) * homogEval μ d z w`.
  have hfactor : homogEval μ N z w = w ^ (N - d) * homogEval μ d z w := by
    unfold homogEval
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hμ : μ ω = 0
    · simp [hμ]
    · have hle : boolCard ω ≤ d := hdeg ω hμ
      have hexp : N - boolCard ω = (N - d) + (d - boolCard ω) := by omega
      rw [hexp, pow_add]; ring
  have hw_ne : w ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at hw; exact lt_irrefl 0 hw
  rw [hfactor]
  refine mul_ne_zero (pow_ne_zero _ hw_ne) ?_
  -- Write `z i = x i + i * v i` and `w = x₀ + i * v₀` with `v i > 0`, `v₀ > 0`.
  set x : Fin N → ℝ := fun i => (z i).re
  set v : Fin N → ℝ := fun i => (z i).im
  set x₀ : ℝ := w.re
  set v₀ : ℝ := w.im
  have hv_pos : ∀ i, 0 < v i := hz
  have hv₀_pos : 0 < v₀ := hw
  -- `homogEval μ d v v₀ > 0` (strictly positive real number!).
  have hPv_pos : 0 < ∑ ω : Fin N → Bool, μ ω * (∏ i : Fin N, if ω i then v i else 1) * v₀ ^ (d - boolCard ω) := by
    have htop := topPart_one_pos hSR
    -- Find `ω₀` with `μ ω₀ > 0`!
    by_contra hle
    push_neg at hle
    have hall_zero : ∀ ω, μ ω * (∏ i : Fin N, if ω i then v i else 1) * v₀ ^ (d - boolCard ω) = 0 := by
      intro ω
      have hterm_nn : ∀ ω', 0 ≤ μ ω' * (∏ i : Fin N, if ω' i then v i else 1) * v₀ ^ (d - boolCard ω') := fun ω' =>
        mul_nonneg (mul_nonneg (hSR.1 ω') (Finset.prod_nonneg fun i _ => by cases ω' i; exact zero_le_one; exact le_of_lt (hv_pos i)))
          (pow_nonneg (le_of_lt hv₀_pos) _)
      have hle_sum := Finset.single_le_sum (fun ω' _ => hterm_nn ω') (Finset.mem_univ ω)
      linarith [hterm_nn ω]
    have hμ_zero : ∀ ω, μ ω = 0 := fun ω => by
      have h1 := hall_zero ω
      have hp1 : 0 < ∏ i : Fin N, if ω i then v i else 1 :=
        Finset.prod_pos fun i _ => by cases ω i; exact zero_lt_one; exact hv_pos i
      have hp2 : 0 < v₀ ^ (d - boolCard ω) := pow_pos hv₀_pos _
      rcases mul_eq_zero.mp h1 with h2 | h3
      · rcases mul_eq_zero.mp h2 with h4 | h5
        · exact h4
        · linarith
      · linarith
    have : (∑ ω : Fin N → Bool, if boolCard ω = d then μ ω else 0) = 0 := by simp [hμ_zero]
    linarith
  set Pv : ℝ := ∑ ω : Fin N → Bool, μ ω * (∏ i : Fin N, if ω i then v i else 1) * v₀ ^ (d - boolCard ω)
  have hPv_eq : homogEval μ d (fun i => (v i : ℂ)) (v₀ : ℂ) = (Pv : ℂ) := by
    unfold homogEval Pv
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_prod]
    refine Finset.sum_congr rfl fun ω _ => ?_
    congr 2; refine Finset.prod_congr rfl fun i _ => by cases ω i <;> simp
  -- **Gårding's 6-line core**: For EVERY `ε > 0`, all roots of `t ↦ homogEval μ d (x + iε + t v) (x₀ + t v₀)`
  -- lie in the open lower half-plane `Im < 0`!
  have hroots_neg : ∀ ε : ℝ, 0 < ε →
      ∀ r ∈ (homogLinePoly μ d (fun i => (x i : ℂ) + (ε : ℂ) * Complex.I) (fun i => (v i : ℂ))
        (x₀ : ℂ) (v₀ : ℂ)).roots, r.im < 0 := by
    intro ε hε
    let s : ℂ := (ε : ℂ) * Complex.I
    have hs_im : 0 < s.im := by simp [s, hε]
    let F : ℝ → Polynomial ℂ := fun τ =>
      homogLinePoly μ d (fun i => (τ : ℂ) * (x i : ℂ) + s) (fun i => (v i : ℂ))
        ((τ : ℂ) * (x₀ : ℂ)) (v₀ : ℂ)
    have hF_lead : ∀ τ ∈ Set.Icc (0 : ℝ) 1, (F τ).coeff d = (Pv : ℂ) := fun τ _ => by
      rw [homogLinePoly_coeff_top μ d hdeg, hPv_eq]
    have hF_deg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, (F τ).natDegree = d := fun τ hτ => by
      apply le_antisymm (homogLinePoly_natDegree_le μ d hdeg _ _ _ _)
      exact Polynomial.le_natDegree_of_ne_zero (by
        rw [hF_lead τ hτ]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt hPv_pos))
    have hF_cont : ∀ k ≤ d, Continuous (fun τ : ℝ => (F τ).coeff k) := fun k _ =>
      continuous_homogLinePoly_coeff μ d x s v x₀ v₀ k
    -- At `τ = 0`: `F 0` evaluated at `t` is `homogEval μ d (s + t v) (t v₀)`.
    have hF0 : ∀ r ∈ (F 0).roots, r.im < 0 := by
      intro r hr
      have hF0_ne : F 0 ≠ 0 := by
        intro h0; have := hF_lead 0 (by norm_num)
        rw [h0, Polynomial.coeff_zero] at this
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt hPv_pos) this.symm
      have hev : homogEval μ d (fun i => s + (v i : ℂ) * r) ((v₀ : ℂ) * r) = 0 := by
        have := (Polynomial.mem_roots hF0_ne).mp hr
        simpa [F, homogLinePoly_eval] using this
      have hr_ne : r ≠ 0 := by
        intro h0; subst h0
        simp only [mul_zero, add_zero] at hev
        exact homogEval_hyperbolic_e hSR (fun _ => 0) 0 hs_im (by simpa using hev)
      have hv₀r_ne : (v₀ : ℂ) * r ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hv₀_pos)) hr_ne
      rw [homogEval_eq_pow_mul_genPolyEval μ d hdeg _ hv₀r_ne] at hev
      have hg0 : genPolyEval μ (fun i => (s + (v i : ℂ) * r) / ((v₀ : ℂ) * r)) = 0 :=
        (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hv₀r_ne)
      -- Note: `(s + v_i r) / (v₀ r) = v_i / v₀ + (s / (v₀ r))`.
      -- What is `Im(s / (v₀ r))`? Since `s = i ε`, `s / (v₀ r) = i ε / (v₀ r)`,
      -- whose imaginary part is `ε * r.re / (v₀ * ‖r‖²)`? Wait: `s / r = (i ε * conj r) / ‖r‖² = (ε r.im + i ε r.re) / ‖r‖²`!
      -- BETTER: `u := s / r` has `homogEval μ d (v + u) v₀ = 0`, so `u` is a root of `u ↦ homogEval μ d (v + u) v₀`,
      -- hence `u` is a STRICTLY NEGATIVE REAL NUMBER!
      have hdiv_eq : ∀ i, (s + (v i : ℂ) * r) / ((v₀ : ℂ) * r) = ((v i : ℂ) + s / r) / (v₀ : ℂ) := by
        intro i; field_simp [hr_ne, Complex.ofReal_ne_zero.mpr (ne_of_gt hv₀_pos)]; ring
      simp_rw [hdiv_eq] at hg0
      set u : ℂ := s / r
      have hu_im : u.im = 0 := by
        by_contra him
        rcases lt_or_gt_of_ne him with hlt | hgt
        · exact genPolyEval_ne_zero_of_im_neg hSR _ (fun i => by
            rw [Complex.div_ofReal_im]; exact div_neg_of_neg_of_pos (by simp [hlt]) hv₀_pos) hg0
        · exact hSR.2 _ (fun i => Or.inl (by
            rw [Complex.div_ofReal_im]; exact div_pos (by simp [hgt]) hv₀_pos)) hg0
      have hu_neg : u.re < 0 := by
        by_contra hge; push_neg at hge
        have hu_eq : u = (u.re : ℂ) := Complex.ext rfl (by simp [hu_im])
        have hpos_i : ∀ i, 0 < ((v i : ℂ) + u).re / v₀ := fun i =>
          div_pos (by simp; linarith [hv_pos i]) hv₀_pos
        exact hSR.2 _ (fun i => Or.inr ⟨by rw [Complex.div_ofReal_im]; simp [hu_im],
          by rw [Complex.div_ofReal_re]; exact hpos_i i⟩) hg0
      -- Since `u = s / r` is negative real and `s = i ε`, `r = s / u = (i ε) / u.re`, so `r.im = ε / u.re < 0`!
      have hu_ne : u ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hu_neg; exact lt_irrefl 0 hu_neg
      have hr_eq : r = s / u := by
        rw [eq_div_iff hu_ne]; dsimp only [u]; rw [mul_div_cancel₀ _ hr_ne]
      have hu_real : u = (u.re : ℂ) := Complex.ext rfl (by simp [hu_im])
      rw [hr_eq, hu_real, Complex.div_ofReal_im]
      exact div_neg_of_pos_of_neg hs_im hu_neg
    -- No real root for any `τ ∈ [0, 1]` (1 line from `homogEval_hyperbolic_e`!).
    have hnoreal : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, (F τ).eval (t : ℂ) ≠ 0 := by
      intro τ _ t
      rw [homogLinePoly_eval]
      have hrew : (fun i : Fin N => (τ : ℂ) * (x i : ℂ) + s + (v i : ℂ) * (t : ℂ)) =
          fun i : Fin N => ((τ * x i + v i * t : ℝ) : ℂ) + s := by
        funext i; push_cast; ring
      have hrew0 : (τ : ℂ) * (x₀ : ℂ) + (v₀ : ℂ) * (t : ℂ) = ((τ * x₀ + v₀ * t : ℝ) : ℂ) := by
        push_cast; ring
      rw [hrew, hrew0]
      exact homogEval_hyperbolic_e hSR (fun i => τ * x i + v i * t) (τ * x₀ + v₀ * t) hs_im
    have h1 := poly_all_roots_im_neg_of_homotopy d (Pv : ℂ)
      (Complex.ofReal_ne_zero.mpr (ne_of_gt hPv_pos)) F hF_deg hF_lead hF_cont hF0 hnoreal
    simpa [F] using h1
  -- **Final Step (`ε → 0⁺`)**: Evaluate at `t = I` (so `x + I v = z` and `x₀ + I v₀ = w`)!
  -- For every `ε > 0`, every root `r` of `p_ε` has `r.im < 0`, so `‖I - r‖ ≥ 1`!
  -- By the 3-line Monic Hurwitz lemma, `Pv * 1^d ≤ ‖homogEval μ d (z + iε) w‖`.
  -- Letting `ε → 0⁺` gives `Pv ≤ ‖homogEval μ d z w‖`, so `homogEval μ d z w ≠ 0`!
  have hlb : ∀ ε : ℝ, 0 < ε → Pv ≤ ‖homogEval μ d (fun i => z i + (ε : ℂ) * Complex.I) w‖ := by
    intro ε hε
    let p := homogLinePoly μ d (fun i => (x i : ℂ) + (ε : ℂ) * Complex.I) (fun i => (v i : ℂ))
      (x₀ : ℂ) (v₀ : ℂ)
    have hp_lead : p.coeff d = (Pv : ℂ) := by
      rw [homogLinePoly_coeff_top μ d hdeg, hPv_eq]
    have hp_deg : p.natDegree = d := by
      apply le_antisymm (homogLinePoly_natDegree_le μ d hdeg _ _ _ _)
      exact Polynomial.le_natDegree_of_ne_zero (by rw [hp_lead]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt hPv_pos))
    have hp_ne : p ≠ 0 := by
      intro h0; rw [h0, Polynomial.coeff_zero] at hp_lead
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hPv_pos) hp_lead.symm
    have hfar : ∀ r ∈ p.roots, (1 : ℝ) ≤ ‖Complex.I - r‖ := fun r hr => by
      have hrim : r.im < 0 := hroots_neg ε hε r hr
      have him : (1 : ℝ) ≤ (Complex.I - r).im := by simp; linarith
      exact le_trans him (le_trans (le_abs_self _) (Complex.abs_im_le_norm (Complex.I - r)))
    have hbound := norm_eval_ge_pow_of_roots_far p hp_ne Complex.I zero_le_one hfar
    rw [Polynomial.leadingCoeff, hp_deg, hp_lead, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hPv_pos), one_pow, mul_one] at hbound
    have hev_eq : p.eval Complex.I = homogEval μ d (fun i => z i + (ε : ℂ) * Complex.I) w := by
      rw [homogLinePoly_eval]
      have hz_eq : (fun i : Fin N => (x i : ℂ) + (ε : ℂ) * Complex.I + (v i : ℂ) * Complex.I) =
          fun i : Fin N => z i + (ε : ℂ) * Complex.I := by
        funext i
        have := Complex.re_add_im (z i)
        dsimp only [x, v]; linear_combination this
      have hw_eq : (x₀ : ℂ) + (v₀ : ℂ) * Complex.I = w := Complex.re_add_im w
      rw [hz_eq, hw_eq]
    rwa [hev_eq] at hbound
  have hcont : Continuous (fun ε : ℝ => ‖homogEval μ d (fun i => z i + (ε : ℂ) * Complex.I) w‖) := by
    unfold homogEval
    exact (continuous_finset_sum' _ _ fun ω _ =>
      (continuous_const.mul (continuous_finset_prod' _ _ fun i _ => by
        cases ω i
        · exact continuous_const
        · exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).mul
        continuous_const).norm
  have hlim : Filter.Tendsto (fun ε : ℝ => ‖homogEval μ d (fun i => z i + (ε : ℂ) * Complex.I) w‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖homogEval μ d z w‖) := by
    have h0 : ‖homogEval μ d (fun i => z i + ((0 : ℝ) : ℂ) * Complex.I) w‖ = ‖homogEval μ d z w‖ := by
      simp
    rw [← h0]
    exact (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hge : Pv ≤ ‖homogEval μ d z w‖ :=
    ge_of_tendsto hlim (Filter.mem_of_superset self_mem_nhdsWithin fun ε hε => hlb ε hε)
  intro hzero
  rw [hzero, norm_zero] at hge
  linarith

/-! ### Part 3: The Homogenized `SymTensor` and Unconditional Lifts of `#196` & `#203` -/

/-- General block-count law of a (possibly non-homogeneous) measure `μ : (Fin N → Bool) → ℝ`
on `n` blocks `block : Fin N → Fin n`, augmented with the slack coordinate `Fin.last n`
recording `N - |ω|` so that total count equals `N` (`validCounts N (n + 1)`). -/
def srGeneralAugLaw {N n : ℕ} (μ : (Fin N → Bool) → ℝ) (block : Fin N → Fin n)
    (x : Counts (n + 1)) : ℝ :=
  ∑ ω : Fin N → Bool,
    if (∀ r : Fin n, ((Finset.univ.filter fun i : Fin N => ω i = true ∧ block i = r).card) = x r.castSucc) ∧
       N - boolCard ω = x (Fin.last n)
    then μ ω else 0

/-- Every valid count vector `x ∈ validCounts N m` is the occupancy of at least one tuple
`a : Fin N → Fin m`. -/
private lemma exists_tuple_occupancy {N m : ℕ} (x : Counts m) (hx : x ∈ validCounts N m) :
    ∃ a : Fin N → Fin m, occupancy a = x := by
  have hsum : ∑ r : Fin m, x r = N := (Finset.mem_filter.mp hx).2
  induction N generalizing x with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    funext r; unfold occupancy
    have hx0 : x r = 0 := Nat.eq_zero_of_le_zero (hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
    simp [hx0]
  | succ N ih =>
    have hex : ∃ r₀ : Fin m, 0 < x r₀ := by
      by_contra hall; push_neg at hall
      have h0 : ∑ r : Fin m, x r = 0 := Finset.sum_eq_zero fun r _ => Nat.eq_zero_of_le_zero (hall r)
      omega
    obtain ⟨r₀, hr₀⟩ := hex
    let x' : Counts m := Function.update x r₀ (x r₀ - 1)
    have hx'_sum : ∑ r : Fin m, x' r = N := by
      have h1 : ∑ r : Fin m, x' r + 1 = ∑ r : Fin m, x r := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
        have hrest : ∑ r ∈ Finset.univ.erase r₀, x' r = ∑ r ∈ Finset.univ.erase r₀, x r :=
          Finset.sum_congr rfl fun r hr => by simp [x', (Finset.mem_erase.mp hr).1]
        rw [hrest]; simp only [x', Function.update_self]; omega
      omega
    have hx'_mem : x' ∈ validCounts N m := by
      unfold validCounts
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r => Finset.mem_range.mpr ?_, hx'_sum⟩
      have hle := Finset.single_le_sum (f := x') (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      omega
    obtain ⟨a', ha'⟩ := ih x' hx'_mem hx'_sum
    refine ⟨Fin.cons r₀ a', ?_⟩
    funext r
    have hocc : occupancy (Fin.cons r₀ a') r = (if r₀ = r then 1 else 0) + occupancy a' r := by
      unfold occupancy
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ,
          Finset.card_eq_sum_ones, Finset.sum_filter]
      simp
    rw [hocc, ha']
    by_cases hr : r = r₀
    · subst hr; simp only [↓reduceIte, x', Function.update_self]; omega
    · simp [x', Ne.symm hr, hr]

/-- The symmetric degree-`N` tensor on `n + 1` variables (`n` blocks + 1 slack variable `Fin.last n`)
representing `H_μ(z_{block 0}, ..., z_{block (N-1)}, w)`. -/
def srGeneralBlockTensor {N n : ℕ} (μ : (Fin N → Bool) → ℝ) (block : Fin N → Fin n) :
    SymTensor N (n + 1) where
  coeff a := srGeneralAugLaw μ block (occupancy a) /
    ((Finset.univ.filter fun b : Fin N → Fin (n + 1) => occupancy b = occupancy a).card : ℝ)
  symm a σ := by
    have hocc : occupancy (a ∘ σ) = occupancy a := by
      funext r; unfold occupancy
      exact Finset.card_bij (fun i _ => σ i)
        (fun i hi => by simpa using hi)
        (fun _ _ _ _ h => σ.injective h)
        (fun j hj => ⟨σ.symm j, by simpa using hj, by simp⟩)
    rw [hocc]

lemma srGeneralBlockTensor_coeff_nonneg {N n : ℕ} {μ : (Fin N → Bool) → ℝ}
    (hnn : ∀ ω, 0 ≤ μ ω) (block : Fin N → Fin n) (a : Fin N → Fin (n + 1)) :
    0 ≤ (srGeneralBlockTensor μ block).coeff a := by
  unfold srGeneralBlockTensor srGeneralAugLaw
  refine div_nonneg (Finset.sum_nonneg fun ω _ => ?_) (Nat.cast_nonneg _)
  split_ifs
  · exact hnn ω
  · exact le_rfl

/-- `tensorCountLaw (srGeneralBlockTensor μ block) x = srGeneralAugLaw μ block x` for all `x ∈ validCounts N (n + 1)`. -/
lemma srGeneralBlockTensor_countLaw {N n : ℕ} (μ : (Fin N → Bool) → ℝ) (block : Fin N → Fin n)
    (x : Counts (n + 1)) (hx : x ∈ validCounts N (n + 1)) :
    tensorCountLaw (srGeneralBlockTensor μ block) x = srGeneralAugLaw μ block x := by
  unfold tensorCountLaw srGeneralBlockTensor
  dsimp only
  obtain ⟨a₀, ha₀⟩ := exists_tuple_occupancy x hx
  have hcard_pos : 0 < (Finset.univ.filter fun b : Fin N → Fin (n + 1) => occupancy b = x).card :=
    Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀⟩⟩
  have hpos : (0 : ℝ) < ((Finset.univ.filter fun b : Fin N → Fin (n + 1) => occupancy b = x).card : ℝ) := by
    exact_mod_cast hcard_pos
  calc (∑ a : Fin N → Fin (n + 1),
          if occupancy a = x then srGeneralAugLaw μ block (occupancy a) /
            ((Finset.univ.filter fun b : Fin N → Fin (n + 1) => occupancy b = occupancy a).card : ℝ) else 0)
      = ∑ a : Fin N → Fin (n + 1),
          if occupancy a = x then srGeneralAugLaw μ block x /
            ((Finset.univ.filter fun b : Fin N → Fin (n + 1) => occupancy b = x).card : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun a _ => by split_ifs with h; rw [h]; rfl
    _ = ((Finset.univ.filter fun a : Fin N → Fin (n + 1) => occupancy a = x).card : ℝ) *
          (srGeneralAugLaw μ block x /
            ((Finset.univ.filter fun b : Fin N → Fin (n + 1) => occupancy b = x).card : ℝ)) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = srGeneralAugLaw μ block x := by
        field_simp [ne_of_gt hpos]

/-- Evaluation identity: `evalC (srGeneralBlockTensor μ block) z = homogEval μ N (z ∘ Fin.castSucc ∘ block) (z (Fin.last n))`. -/
lemma srGeneralBlockTensor_evalC {N n : ℕ} (μ : (Fin N → Bool) → ℝ) (block : Fin N → Fin n)
    (z : Fin (n + 1) → ℂ) :
    evalC (srGeneralBlockTensor μ block) z =
      homogEval μ N (fun i => z (block i).castSucc) (z (Fin.last n)) := by
  rw [evalC_eq_sum_validCounts]
  have hlaw : ∑ x ∈ validCounts N (n + 1), (tensorCountLaw (srGeneralBlockTensor μ block) x : ℂ) *
        ∏ r : Fin (n + 1), z r ^ x r =
      ∑ x ∈ validCounts N (n + 1), (srGeneralAugLaw μ block x : ℂ) *
        ∏ r : Fin (n + 1), z r ^ x r :=
    Finset.sum_congr rfl fun x hx => by rw [srGeneralBlockTensor_countLaw μ block x hx]
  rw [hlaw]
  unfold srGeneralAugLaw homogEval
  simp_rw [Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  -- Unique `xω ∈ validCounts N (n + 1)` matching `ω`!
  let xω : Counts (n + 1) := Fin.lastCases (N - boolCard ω)
    (fun r => (Finset.univ.filter fun i : Fin N => ω i = true ∧ block i = r).card)
  have hxω_sum : ∑ r : Fin (n + 1), xω r = N := by
    rw [Fin.sum_univ_castSucc]
    simp only [xω, Fin.lastCases_castSucc, Fin.lastCases_last]
    have hpart : (∑ r : Fin n, (Finset.univ.filter fun i : Fin N => ω i = true ∧ block i = r).card) =
        boolCard ω := by
      unfold boolCard
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hω : ω i = true
      · simp [hω]
      · simp [hω]
    rw [hpart, Nat.add_sub_of_le (boolCard_le ω)]
  have hxω_mem : xω ∈ validCounts N (n + 1) := by
    unfold validCounts
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r => Finset.mem_range.mpr ?_, hxω_sum⟩
    have hle : xω r ≤ ∑ j : Fin (n + 1), xω j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    omega
  rw [Finset.sum_eq_single xω]
  · simp only [xω, Fin.lastCases_castSucc, Fin.lastCases_last]
    simp only [and_true, implies_true, ↓reduceIte]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
    rw [mul_assoc]
    congr 1
    -- Show `∏ r : Fin n, z r.castSucc ^ #{i | ω i ∧ block i = r} = ∏ i, if ω i then z (block i).castSucc else 1`.
    congr 1
    have hprod_eq : (∏ r : Fin n, z r.castSucc ^ (Finset.univ.filter fun i : Fin N => ω i = true ∧ block i = r).card) =
        ∏ i : Fin N, if ω i then z (block i).castSucc else 1 := by
      have h1 : ∀ r : Fin n,
          z r.castSucc ^ (Finset.univ.filter fun i : Fin N => ω i = true ∧ block i = r).card =
          ∏ i : Fin N, if ω i = true ∧ block i = r then z r.castSucc else 1 := fun r => by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      simp_rw [h1]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hω : ω i = true
      · simp only [hω, true_and, ↓reduceIte]
        rw [Finset.prod_eq_single (block i)]
        · simp
        · intro r _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hω]
    exact hprod_eq
  · intro x _ hne
    have hnot : ¬ ((∀ r : Fin n, (Finset.univ.filter fun i : Fin N => ω i = true ∧ block i = r).card = x r.castSucc) ∧
        N - boolCard ω = x (Fin.last n)) := by
      rintro ⟨h1, h2⟩
      apply hne; funext j
      refine Fin.lastCases ?_ (fun r => ?_) j
      · simp only [xω, Fin.lastCases_last]; exact h2.symm
      · simp only [xω, Fin.lastCases_castSucc]; exact (h1 r).symm
    simp [hnot]
  · intro h; exact absurd hxω_mem h

/-- **Main Bridge Theorem**: For ANY general (non-homogeneous) Strongly Rayleigh measure
`μ : (Fin N → Bool) → ℝ` and ANY block partition `block : Fin N → Fin n`, the homogenized
block-count tensor `srGeneralBlockTensor μ block : SymTensor N (n + 1)` is `RealStable`! -/
theorem srGeneralBlockTensor_realStable {N n : ℕ} {μ : (Fin N → Bool) → ℝ}
    (hSR : IsStronglyRayleigh N μ) (block : Fin N → Fin n) :
    RealStable (srGeneralBlockTensor μ block) := by
  intro z hz
  rw [srGeneralBlockTensor_evalC]
  exact isStronglyRayleigh_homog_ne_zero hSR _ _ (fun i => hz (block i).castSucc) (hz (Fin.last n))

/-- **Unconditional Lift of `#196` to ALL Non-Homogeneous Strongly Rayleigh Measures**:
For ANY general (non-homogeneous) Strongly Rayleigh measure `μ : (Fin N → Bool) → ℝ`,
any block partition `block : Fin N → Fin n`, distinct blocks `u, v, r₀ : Fin n`,
and ANY `PF₂` weight `w : ℕ → ℝ` (in particular any arbitrary interval indicator `1_{[L, U]}`)
on block `r₀`, the `(u, v)` joint count table weighted by `w(|S ∩ R₀|)` is `RR₂`! -/
theorem srGeneral_pf2_block_rr2 {N n : ℕ} {μ : (Fin N → Bool) → ℝ}
    (hSR : IsStronglyRayleigh N μ) (block : Fin N → Fin n)
    (u v r₀ : Fin n) (huv : u ≠ v) (hur : u ≠ r₀) (hvr : v ≠ r₀)
    (w : ℕ → ℝ) (hw : IsPF2Seq w) :
    RR2 (fun i j => ∑ ω : Fin N → Bool,
      if (Finset.univ.filter fun a : Fin N => ω a = true ∧ block a = u).card = i ∧
         (Finset.univ.filter fun a : Fin N => ω a = true ∧ block a = v).card = j
      then μ ω * w (Finset.univ.filter fun a : Fin N => ω a = true ∧ block a = r₀).card
      else 0) := by
  have huv' : u.castSucc ≠ v.castSucc := fun h => huv (Fin.castSucc_injective n h)
  have hur' : u.castSucc ≠ r₀.castSucc := fun h => hur (Fin.castSucc_injective n h)
  have hvr' : v.castSucc ≠ r₀.castSucc := fun h => hvr (Fin.castSucc_injective n h)
  let wt : Fin (n + 1) → ℕ → ℝ := fun r => if r = r₀.castSucc then w else fun _ => 1
  have hwt_pf2 : ∀ r, IsPF2Seq (wt r) := fun r => by
    by_cases hr : r = r₀.castSucc
    · subst hr; simp [wt, hw]
    · simp only [wt, hr, ↓reduceIte]
      exact ⟨fun _ => zero_le_one, fun _ _ _ _ => by ring_nf; exact le_rfl⟩
  have hrr := pf2TiltRR2_one N (n + 1) (srGeneralBlockTensor μ block)
    (srGeneralBlockTensor_realStable hSR block)
    (srGeneralBlockTensor_coeff_nonneg hSR.1 block)
    u.castSucc v.castSucc huv' wt hwt_pf2
    ⟨{r₀.castSucc}, by simp, fun r _ _ hnr => by
      simp only [Finset.mem_singleton] at hnr
      have hwt : wt r = fun _ => 1 := by simp [wt, hnr]
      rw [hwt]; exact isPSMult_one N⟩
  -- Match the tensor `(u.castSucc, v.castSucc)` marginal table with the direct sum over `ω`!
  have hprod_wt : ∀ x : Counts (n + 1), (∏ r : Fin (n + 1), wt r (x r)) = w (x r₀.castSucc) := fun x => by
    rw [Finset.prod_eq_single r₀.castSucc]
    · simp [wt]
    · intro r _ hne; simp [wt, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have htable : (fun i j => ∑ x ∈ validCounts N (n + 1),
      if x u.castSucc = i ∧ x v.castSucc = j then
        tensorCountLaw (srGeneralBlockTensor μ block) x * ∏ r : Fin (n + 1), wt r (x r) else 0) =
      (fun i j => ∑ ω : Fin N → Bool,
        if (Finset.univ.filter fun a : Fin N => ω a = true ∧ block a = u).card = i ∧
           (Finset.univ.filter fun a : Fin N => ω a = true ∧ block a = v).card = j
        then μ ω * w (Finset.univ.filter fun a : Fin N => ω a = true ∧ block a = r₀).card
        else 0) := by
    funext i j
    have h1 : (∑ x ∈ validCounts N (n + 1),
        if x u.castSucc = i ∧ x v.castSucc = j then
          tensorCountLaw (srGeneralBlockTensor μ block) x * ∏ r : Fin (n + 1), wt r (x r) else 0) =
        ∑ x ∈ validCounts N (n + 1),
          if x u.castSucc = i ∧ x v.castSucc = j then
            srGeneralAugLaw μ block x * w (x r₀.castSucc) else 0 :=
      Finset.sum_congr rfl fun x hx => by
        split_ifs
        · rw [srGeneralBlockTensor_countLaw μ block x hx, hprod_wt x]
        · rfl
    rw [h1]
    unfold srGeneralAugLaw
    have h2 : (∑ x ∈ validCounts N (n + 1),
        if x u.castSucc = i ∧ x v.castSucc = j then
          (∑ ω : Fin N → Bool,
            if (∀ r : Fin n, (Finset.univ.filter fun a : Fin N => ω a = true ∧ block a = r).card = x r.castSucc) ∧
               N - boolCard ω = x (Fin.last n)
            then μ ω else 0) * w (x r₀.castSucc) else 0) =
        ∑ ω : Fin N → Bool, ∑ x ∈ validCounts N (n + 1),
          if x u.castSucc = i ∧ x v.castSucc = j ∧
             (∀ r : Fin n, (Finset.univ.filter fun a : Fin N => ω a = true ∧ block a = r).card = x r.castSucc) ∧
             N - boolCard ω = x (Fin.last n)
          then μ ω * w (x r₀.castSucc) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hij : x u.castSucc = i ∧ x v.castSucc = j
      · simp only [hij, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω _ => by
          by_cases hcond : (∀ r : Fin n, (Finset.univ.filter fun a : Fin N => ω a = true ∧ block a = r).card = x r.castSucc) ∧
              N - boolCard ω = x (Fin.last n)
          · simp [hcond]
          · simp [hcond]
      · simp only [hij, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun ω _ => ?_
        have hf : ¬ (x u.castSucc = i ∧ x v.castSucc = j ∧
            (∀ r : Fin n, (Finset.univ.filter fun a : Fin N => ω a = true ∧ block a = r).card = x r.castSucc) ∧
            N - boolCard ω = x (Fin.last n)) := fun h => hij ⟨h.1, h.2.1⟩
        simp [hf]
    rw [h2]
    refine Finset.sum_congr rfl fun ω _ => ?_
    let xω : Counts (n + 1) := Fin.lastCases (N - boolCard ω)
      (fun r => (Finset.univ.filter fun a : Fin N => ω a = true ∧ block a = r).card)
    have hxω_sum : ∑ r : Fin (n + 1), xω r = N := by
      rw [Fin.sum_univ_castSucc]
      simp only [xω, Fin.lastCases_castSucc, Fin.lastCases_last]
      have hpart : (∑ r : Fin n, (Finset.univ.filter fun a : Fin N => ω a = true ∧ block a = r).card) =
          boolCard ω := by
        unfold boolCard; simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => by by_cases hω : ω a = true <;> simp [hω]
      rw [hpart, Nat.add_sub_of_le (boolCard_le ω)]
    have hxω_mem : xω ∈ validCounts N (n + 1) := by
      unfold validCounts
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r => Finset.mem_range.mpr ?_, hxω_sum⟩
      have hle : xω r ≤ ∑ j : Fin (n + 1), xω j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      omega
    rw [Finset.sum_eq_single xω]
    · simp [xω]
    · intro x _ hne
      have hnot : ¬ ((∀ r : Fin n, (Finset.univ.filter fun a : Fin N => ω a = true ∧ block a = r).card = x r.castSucc) ∧
          N - boolCard ω = x (Fin.last n)) := by
        rintro ⟨ha, hb⟩
        apply hne; funext k
        refine Fin.lastCases ?_ (fun r => ?_) k
        · simp only [xω, Fin.lastCases_last]; exact hb.symm
        · simp only [xω, Fin.lastCases_castSucc]; exact (ha r).symm
      simp [hnot]
    · intro h; exact absurd hxω_mem h
  rwa [htable] at hrr

/-- **Unconditional Lift of `#196` Negative Covariance to ALL Non-Homogeneous Strongly Rayleigh Measures**:
For ANY general (non-homogeneous) Strongly Rayleigh measure `μ : (Fin N → Bool) → ℝ`,
disjoint blocks `U, V, R` (encoded via `block : Fin N → Fin n` with distinct `u, v, r₀`),
ANY interval `[L, U_b]` on block `r₀`, and ANY increasing functions `f, g : ℕ → ℝ`,
`Cov(f(|S ∩ U|), g(|S ∩ V|) | L ≤ |S ∩ R| ≤ U_b) ≤ 0`. -/
theorem srGeneral_interval_block_cna {N n : ℕ} {μ : (Fin N → Bool) → ℝ}
    (hSR : IsStronglyRayleigh N μ) (block : Fin N → Fin n)
    (u v r₀ : Fin n) (huv : u ≠ v) (hur : u ≠ r₀) (hvr : v ≠ r₀)
    (L U_b : ℕ) (f g : ℕ → ℝ) (hf : Monotone f) (hg : Monotone g) :
    let M : ℕ → ℕ → ℝ := fun i j => ∑ ω : Fin N → Bool,
      if (Finset.univ.filter fun a : Fin N => ω a = true ∧ block a = u).card = i ∧
         (Finset.univ.filter fun a : Fin N => ω a = true ∧ block a = v).card = j
      then μ ω * (if L ≤ (Finset.univ.filter fun a : Fin N => ω a = true ∧ block a = r₀).card ∧
                     (Finset.univ.filter fun a : Fin N => ω a = true ∧ block a = r₀).card ≤ U_b
                  then (1 : ℝ) else 0)
      else 0
    (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), M i j) *
      (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), M i j * f i * g j) ≤
    (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), M i j * f i) *
      (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), M i j * g j) :=
  rr2_implies_neg_cov N _
    (srGeneral_pf2_block_rr2 hSR block u v r₀ huv hur hvr
      (fun m => if L ≤ m ∧ m ≤ U_b then (1 : ℝ) else 0) (isPF2Seq_interval L U_b))
    f g hf hg

/-- **Unconditional Lift of `#203` 3-Block Simultaneous Interval CNA to General (Non-Homogeneous)
Strongly Rayleigh Measures on 2 Blocks + Total Size**:
For ANY general (non-homogeneous) Strongly Rayleigh measure `μ : (Fin N → Bool) → ℝ`
partitioned into 2 blocks `block : Fin N → Fin 2`, the 3-tuple `(|S ∩ B₀|, |S ∩ B₁|, N - |S|)`
satisfies **full multi-block Negative Association under arbitrary simultaneous interval
constraints** `[L_r, U_r]` on `|S ∩ B₀|`, `|S ∩ B₁|`, AND `N - |S|` (i.e., total cardinality `|S|`)! -/
theorem srGeneral_2block_and_total_simultaneous_interval_cna {N : ℕ}
    {μ : (Fin N → Bool) → ℝ} (hSR : IsStronglyRayleigh N μ)
    (block : Fin N → Fin 2)
    (L U : Fin 3 → ℕ)
    (I J : Finset (Fin 3)) (hIJ : Disjoint I J)
    (f g : Counts 3 → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts N (fun x =>
      srGeneralAugLaw μ block x *
        ∏ r : Fin 3, if L r ≤ x r ∧ x r ≤ U r then (1 : ℝ) else 0) f g := by
  have h := tensor_pf2_cna_of_pf2TiltRR2 (d := N) (n := 3) (pf2TiltRR2_one N 3)
    (srGeneralBlockTensor μ block)
    (srGeneralBlockTensor_realStable hSR block)
    (srGeneralBlockTensor_coeff_nonneg hSR.1 block)
    (fun r m => if L r ≤ m ∧ m ≤ U r then (1 : ℝ) else 0)
    (fun r => isPF2Seq_interval (L r) (U r))
    I J hIJ f g hf hg
  unfold negCovCounts at h ⊢
  have hsum (H : Counts 3 → ℝ) :
      (∑ x ∈ validCounts N 3,
        (tensorCountLaw (srGeneralBlockTensor μ block) x *
          ∏ r : Fin 3, if L r ≤ x r ∧ x r ≤ U r then (1 : ℝ) else 0) * H x) =
      ∑ x ∈ validCounts N 3,
        (srGeneralAugLaw μ block x *
          ∏ r : Fin 3, if L r ≤ x r ∧ x r ≤ U r then (1 : ℝ) else 0) * H x :=
    Finset.sum_congr rfl fun x hx => by
      rw [srGeneralBlockTensor_countLaw μ block x hx]
  have hZ := hsum (fun _ => 1)
  simp only [mul_one] at hZ
  rw [← hZ, ← hsum f, ← hsum g, ← hsum (fun x => f x * g x)]
  exact h

end IntervalUrns.StronglyRayleighHomogenization
