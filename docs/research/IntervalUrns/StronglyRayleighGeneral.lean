import research.IntervalUrns.StronglyRayleighSynthesis
import research.IntervalUrns.StronglyRayleighIntervalNA
import research.IntervalUrns.StronglyRayleighTruncation
import research.IntervalUrns.IntervalRR2

/-!
# General (Non-Homogeneous) Strongly Rayleigh Measures via BBL Symmetric Homogenization

This module proves **Borcea–Brändén–Liggett Theorem 4.2 (Symmetric Homogenization)** from
first principles — with **zero `sorry`**, **zero custom axioms**, and **zero complex-analysis
dependencies** beyond `IsAlgClosed.exists_root` (FTA), Bolzano–Weierstrass on closed balls in
`ℂ`, and `isConnected_Icc` — and lifts the homogeneous Strongly Rayleigh theorems of this
repository to **all general (non-homogeneous) Strongly Rayleigh measures** `IsStronglyRayleigh N μ`:

1. **Part 1 (Elementary Root-Stability & Gårding Hyperbolicity Transfer)**:
   - `cauchy_root_bound`: every root of a degree-`≤ d` polynomial `p : Polynomial ℂ` with
     `p.coeff d ≠ 0` lies in the closed ball of radius `1 + (∑_{k < d} ‖p.coeff k‖) / ‖p.coeff d‖`.
   - `root_limit_im_nonpos`: if `p n → q` coefficientwise with `deg ≤ d`, `q.coeff d ≠ 0`, and
     every root of `p n` has `im ≤ 0`, then every root of `q` has `im ≤ 0` (via FTA factorization
     and Bolzano–Weierstrass on `(Fin d → ℂ)`).
   - `homogPoly_ne_zero_uhp`: for every `IsStronglyRayleigh N μ`, the single-variable
     homogenization `F(z, y) = ∑ ω, μ ω * (∏_{ω i} z i) * y^(N - |ω|)` is nonvanishing on `ℍ^{N+1}`.
2. **Part 2 (Grace–Walsh–Szegő Polarization on `ℍ`)**:
   - `walsh_one_step` & `grace_walsh_szego_uhp`: 15-line algebraic proof via the disk identity
     `h ≤ z.im ↔ ‖z⁻¹ + i / (2h)‖ ≤ 1 / (2h)` and induction on `N`.
3. **Part 3 (BBL Theorem 4.2 — `symHomog_isHomogeneousSR`)**:
   - For every `IsStronglyRayleigh N μ`, its symmetric homogenization `symHomog μ` on
     `Fin (N + N)` satisfies `IsHomogeneousSR N (symHomog μ)`.
4. **Part 4 (Lifts to All General Non-Homogeneous Strongly Rayleigh Measures)**:
   - `generalSR_pf2_full_NA`: arbitrary `PF₂` weight on any block `R` implies full NA on `univ \ R`.
   - `generalSR_interval_full_NA`: arbitrary interval report `L ≤ |S ∩ R| ≤ U` implies full NA
     on `univ \ R`.
   - `generalSR_unconditional_NA` (**BBL Theorem 4.9**): every general Strongly Rayleigh measure
     on `{0, 1}^N` is negatively associated.
   - `generalSR_slice_isHomogeneousSR`: conditioning any general SR measure on a single
     cardinality `|S| = k` (with positive mass) yields `IsHomogeneousSR k`.
   - `generalSR_2block_pf2RR2` & `generalSR_2block_intervalRR2`: for every 2-block partition
     `(B₁, B₂)` of `Fin N`, the 3-coordinate count law `(|S ∩ B₁|, |S ∩ B₂|, N - |S|)` is
     `PF2RR2` (and hence `IntervalRR2`).
-/

open scoped BigOperators
open Filter Topology
open IntervalUrns IntervalUrns.MobiusRayleighContraction IntervalUrns.RealStablePolyaSchur
open IntervalUrns.StronglyRayleighSynthesis IntervalUrns.StronglyRayleighIntervalNA
open IntervalUrns.StronglyRayleighTruncation IntervalUrns.StronglyRayleighLowerCutoff
open IntervalUrns.StronglyRayleighIntervalReport IntervalUrns.StronglyRayleighGlobalCNA

namespace IntervalUrns.StronglyRayleighGeneral

/-! ### Part 1: Elementary Root-Stability & Gårding Hyperbolicity Transfer -/

private lemma tendsto_finset_sum_aux {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_prod_aux {ι α M : Type*} [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma continuous_finset_sum_aux {ι X M : Type*} [AddCommMonoid M] [TopologicalSpace X]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (h : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma coeff_mul_top {R : Type*} [Semiring R] {p q : Polynomial R} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single (a, b) ?_ ?_
  · rintro ⟨i, j⟩ hij hne
    have hsum : i + j = a + b := Finset.mem_antidiagonal.mp hij
    by_cases hi : a < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hi), zero_mul]
    · have hj : b < j := by
        have : i ≠ a ∨ j ≠ b := by
          by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hj), mul_zero]
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr (rfl : a + b = a + b)) hnot

private lemma list_prod_eq_fin_prod {M : Type*} [CommMonoid M] (L : List M) :
    L.prod = ∏ j : Fin L.length, L.get j := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.prod_cons, List.length_cons, Fin.prod_univ_succ, List.get_eq_getElem,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    congr 1

/-- **Cauchy's Root Bound**: every root `z` of a complex polynomial `p` of degree `≤ d` with
`p.coeff d ≠ 0` satisfies `‖z‖ ≤ 1 + (∑ k ∈ Finset.range d, ‖p.coeff k‖) / ‖p.coeff d‖`. -/
lemma cauchy_root_bound {d : ℕ} {p : Polynomial ℂ} (hdeg : p.natDegree ≤ d)
    (hc : p.coeff d ≠ 0) {z : ℂ} (hz : p.eval z = 0) :
    ‖z‖ ≤ 1 + (∑ k ∈ Finset.range d, ‖p.coeff k‖) / ‖p.coeff d‖ := by
  by_cases hz1 : ‖z‖ ≤ 1
  · have hnn : 0 ≤ (∑ k ∈ Finset.range d, ‖p.coeff k‖) / ‖p.coeff d‖ :=
      div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
    linarith
  · push Not at hz1
    have hzp : 0 < ‖z‖ := by linarith
    have heval : p.eval z = ∑ k ∈ Finset.range (d + 1), p.coeff k * z ^ k :=
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) z
    rw [Finset.sum_range_succ, hz] at heval
    have htop : p.coeff d * z ^ d = -(∑ k ∈ Finset.range d, p.coeff k * z ^ k) := by
      linear_combination -heval
    have hnorm : ‖p.coeff d‖ * ‖z‖ ^ d ≤ ∑ k ∈ Finset.range d, ‖p.coeff k‖ * ‖z‖ ^ k := by
      calc ‖p.coeff d‖ * ‖z‖ ^ d = ‖p.coeff d * z ^ d‖ := by rw [norm_mul, norm_pow]
        _ = ‖∑ k ∈ Finset.range d, p.coeff k * z ^ k‖ := by rw [htop, norm_neg]
        _ ≤ ∑ k ∈ Finset.range d, ‖p.coeff k * z ^ k‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.range d, ‖p.coeff k‖ * ‖z‖ ^ k := by
          refine Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_pow]
    have hd_pos : 1 ≤ d := by
      by_contra hd0
      have hd' : d = 0 := by omega
      subst hd'
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero, mul_one] at hnorm
      have : 0 < ‖p.coeff 0‖ := norm_pos_iff.mpr hc
      linarith
    have hle_pow : ∑ k ∈ Finset.range d, ‖p.coeff k‖ * ‖z‖ ^ k ≤
        (∑ k ∈ Finset.range d, ‖p.coeff k‖) * ‖z‖ ^ (d - 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' : k ≤ d - 1 := by
        have := Finset.mem_range.mp hk; omega
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_of_lt hz1) hk') (norm_nonneg _)
    have hpow_eq : ‖z‖ ^ d = ‖z‖ * ‖z‖ ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
    have hmul : ‖p.coeff d‖ * ‖z‖ ≤ ∑ k ∈ Finset.range d, ‖p.coeff k‖ := by
      have h1 : ‖p.coeff d‖ * ‖z‖ * ‖z‖ ^ (d - 1) ≤ (∑ k ∈ Finset.range d, ‖p.coeff k‖) * ‖z‖ ^ (d - 1) := by
        calc ‖p.coeff d‖ * ‖z‖ * ‖z‖ ^ (d - 1) = ‖p.coeff d‖ * (‖z‖ * ‖z‖ ^ (d - 1)) := by ring
          _ = ‖p.coeff d‖ * ‖z‖ ^ d := by rw [← hpow_eq]
          _ ≤ ∑ k ∈ Finset.range d, ‖p.coeff k‖ * ‖z‖ ^ k := hnorm
          _ ≤ (∑ k ∈ Finset.range d, ‖p.coeff k‖) * ‖z‖ ^ (d - 1) := hle_pow
      exact le_of_mul_le_mul_right h1 (pow_pos hzp _)
    have hdiv : ‖z‖ ≤ (∑ k ∈ Finset.range d, ‖p.coeff k‖) / ‖p.coeff d‖ := by
      rw [le_div_iff₀ (norm_pos_iff.mpr hc)]
      linarith
    linarith

/-- Any complex polynomial `p` of exact degree `d` (`p.natDegree ≤ d` and `p.coeff d ≠ 0`) factors
as `p.eval s = p.coeff d * ∏ j : Fin d, (s - r j)` for some `r : Fin d → ℂ`, where every `r j`
is a root of `p`. -/
lemma exists_fin_roots_eq_prod {d : ℕ} {p : Polynomial ℂ} (hdeg : p.natDegree ≤ d)
    (hc : p.coeff d ≠ 0) :
    ∃ r : Fin d → ℂ,
      (∀ j, p.eval (r j) = 0) ∧
      (∀ s : ℂ, p.eval s = p.coeff d * ∏ j : Fin d, (s - r j)) := by
  have hnat : p.natDegree = d := le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero hc)
  have hlead : p.leadingCoeff = p.coeff d := by rw [Polynomial.leadingCoeff, hnat]
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = d := by rw [← hnat]; exact Polynomial.Splits.natDegree_eq_card_roots hsplits |>.symm
  let L : List ℂ := p.roots.toList
  have hLlen : L.length = d := by rw [Multiset.length_toList, hcard]
  let r : Fin d → ℂ := fun j => L.get (j.cast hLlen.symm)
  refine ⟨r, fun j => ?_, fun s => ?_⟩
  · have hmem : r j ∈ p.roots := by
      rw [← Multiset.mem_toList]
      exact List.get_mem L _
    have hp_ne : p ≠ 0 := fun h => hc (by simp [h])
    exact (Polynomial.mem_roots hp_ne).mp hmem
  · have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (hsplits.natDegree_eq_card_roots.symm)
    have hev := congrArg (Polynomial.eval s) hfac
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, hlead] at hev
    rw [← hev]; congr 1
    have hms : (p.roots.map fun a => s - a).prod = (L.map fun a => s - a).prod := by
      simp [L]
    rw [hms, list_prod_eq_fin_prod (L.map fun a => s - a)]
    refine Finset.prod_equiv (finCongr (by rw [List.length_map, hLlen])) (fun _ => by simp) fun j _ => ?_
    simp [r]

/-- **Bolzano–Weierstrass Root-Limit Lemma (Closed LHP)**:
If `p n → q` coefficientwise for polynomials of degree `≤ d` with `q.coeff d ≠ 0`, and for every
`n` all roots of `p n` satisfy `im ≤ 0`, then all roots of `q` satisfy `im ≤ 0`. -/
lemma root_limit_im_nonpos {d : ℕ} {p : ℕ → Polynomial ℂ} {q : Polynomial ℂ}
    (hdeg_p : ∀ n, (p n).natDegree ≤ d) (hdeg_q : q.natDegree ≤ d)
    (hcq : q.coeff d ≠ 0)
    (htend : ∀ k ≤ d, Tendsto (fun n => (p n).coeff k) atTop (𝓝 (q.coeff k)))
    (hroots : ∀ n (w : ℂ), (p n).eval w = 0 → w.im ≤ 0) :
    ∀ w : ℂ, q.eval w = 0 → w.im ≤ 0 := by
  -- Eventually `‖(p n).coeff d‖ ≥ ‖q.coeff d‖ / 2 > 0` and all lower coeffs are bounded.
  have hcq_pos : 0 < ‖q.coeff d‖ := norm_pos_iff.mpr hcq
  have hnorm_d : Tendsto (fun n => ‖(p n).coeff d‖) atTop (𝓝 ‖q.coeff d‖) :=
    (htend d le_rfl).norm
  have hev_d : ∀ᶠ n in atTop, ‖q.coeff d‖ / 2 < ‖(p n).coeff d‖ :=
    hnorm_d.eventually (lt_mem_nhds (by linarith))
  have hsum_tend : Tendsto (fun n => ∑ k ∈ Finset.range d, ‖(p n).coeff k‖) atTop
      (𝓝 (∑ k ∈ Finset.range d, ‖q.coeff k‖)) :=
    tendsto_finset_sum_aux _ fun k hk => (htend k (le_of_lt (Finset.mem_range.mp hk))).norm
  let B : ℝ := ∑ k ∈ Finset.range d, ‖q.coeff k‖
  have hev_sum : ∀ᶠ n in atTop, ∑ k ∈ Finset.range d, ‖(p n).coeff k‖ < B + 1 :=
    hsum_tend.eventually (gt_mem_nhds (by linarith))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev_d.and hev_sum)
  let M : ℝ := 1 + (B + 1) / (‖q.coeff d‖ / 2)
  have hM_nn : 0 ≤ M := by
    have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
    positivity
  -- For `n ≥ N₀`, factor `p (n + N₀)` into `d` roots `r n : Fin d → ℂ` in `closedBall 0 M`.
  have hfac : ∀ n, ∃ r : Fin d → ℂ,
      (∀ j, (p (n + N₀)).eval (r j) = 0) ∧
      (∀ s : ℂ, (p (n + N₀)).eval s = (p (n + N₀)).coeff d * ∏ j : Fin d, (s - r j)) := by
    intro n
    have hne : (p (n + N₀)).coeff d ≠ 0 := by
      have hgt := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).1
      exact norm_pos_iff.mp (by linarith)
    exact exists_fin_roots_eq_prod (hdeg_p (n + N₀)) hne
  choose r hr_root hr_prod using hfac
  have hr_mem : ∀ n, r n ∈ Set.pi Set.univ (fun _ : Fin d => Metric.closedBall (0 : ℂ) M) := by
    intro n j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hgt := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).1
    have hlt := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).2
    have hne : (p (n + N₀)).coeff d ≠ 0 := norm_pos_iff.mp (by linarith)
    have hcb := cauchy_root_bound (hdeg_p (n + N₀)) hne (hr_root n j)
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range d, ‖(p (n + N₀)).coeff k‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hdiv_le : (∑ k ∈ Finset.range d, ‖(p (n + N₀)).coeff k‖) / ‖(p (n + N₀)).coeff d‖ ≤
        (B + 1) / (‖q.coeff d‖ / 2) := by
      calc (∑ k ∈ Finset.range d, ‖(p (n + N₀)).coeff k‖) / ‖(p (n + N₀)).coeff d‖
          ≤ (B + 1) / ‖(p (n + N₀)).coeff d‖ :=
            div_le_div_of_nonneg_right (le_of_lt hlt) (norm_nonneg _)
        _ ≤ (B + 1) / (‖q.coeff d‖ / 2) :=
            div_le_div_of_nonneg_left (by linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range d) => norm_nonneg (q.coeff k)])
              (by linarith) (le_of_lt hgt)
    dsimp only [M]; linarith
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin d => Metric.closedBall (0 : ℂ) M)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall 0 M
  obtain ⟨r₀, _, φ, hφ_mono, hr_tend⟩ := hcomp.tendsto_subseq hr_mem
  have hr₀_im : ∀ j, (r₀ j).im ≤ 0 := fun j => by
    have hj : Tendsto (fun n => (r (φ n) j).im) atTop (𝓝 (r₀ j).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hr_tend) j)
    exact le_of_tendsto hj (Eventually.of_forall fun n => hroots (φ n + N₀) (r (φ n) j) (hr_root (φ n) j))
  -- Evaluate at any `s : ℂ`: `q.eval s = q.coeff d * ∏ j, (s - r₀ j)`!
  have hq_prod : ∀ s : ℂ, q.eval s = q.coeff d * ∏ j : Fin d, (s - r₀ j) := by
    intro s
    have hshift : Tendsto (fun n => φ n + N₀) atTop atTop :=
      (tendsto_add_atTop_nat N₀).comp hφ_mono.tendsto_atTop
    have hlhs : Tendsto (fun n => (p (φ n + N₀)).eval s) atTop (𝓝 (q.eval s)) := by
      have h1 : ∀ n, (p (φ n + N₀)).eval s = ∑ k ∈ Finset.range (d + 1), (p (φ n + N₀)).coeff k * s ^ k :=
        fun n => Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg_p _)) s
      have h2 : q.eval s = ∑ k ∈ Finset.range (d + 1), q.coeff k * s ^ k :=
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_q) s
      simp_rw [h1, h2]
      exact tendsto_finset_sum_aux _ fun k hk =>
        ((htend k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).comp hshift).mul tendsto_const_nhds
    have hrhs : Tendsto (fun n => (p (φ n + N₀)).coeff d * ∏ j : Fin d, (s - r (φ n) j))
        atTop (𝓝 (q.coeff d * ∏ j : Fin d, (s - r₀ j))) := by
      refine ((htend d le_rfl).comp hshift).mul ?_
      exact tendsto_finset_prod_aux _ fun j _ =>
        tendsto_const_nhds.sub ((tendsto_pi_nhds.mp hr_tend) j)
    have heq : (fun n => (p (φ n + N₀)).eval s) =
        (fun n => (p (φ n + N₀)).coeff d * ∏ j : Fin d, (s - r (φ n) j)) :=
      funext fun n => hr_prod (φ n) s
    rw [heq] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  intro w hw
  rw [hq_prod w] at hw
  have hprod0 : ∏ j : Fin d, (w - r₀ j) = 0 := (mul_eq_zero.mp hw).resolve_left hcq
  obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hprod0
  have hwr : w = r₀ j := sub_eq_zero.mp hj0
  rw [hwr]
  exact hr₀_im j

/-- **Bolzano–Weierstrass Root-Limit Lemma (Closed UHP — for Openness)**:
If `p n → q` coefficientwise for polynomials of degree `≤ d` with `q.coeff d ≠ 0`, and every
`p n` has a root with `0 ≤ im`, then `q` also has a root with `0 ≤ im`. -/
lemma root_limit_exists_im_nonneg {d : ℕ} {p : ℕ → Polynomial ℂ} {q : Polynomial ℂ}
    (hdeg_p : ∀ n, (p n).natDegree ≤ d) (hdeg_q : q.natDegree ≤ d)
    (hcq : q.coeff d ≠ 0)
    (htend : ∀ k ≤ d, Tendsto (fun n => (p n).coeff k) atTop (𝓝 (q.coeff k)))
    (hex : ∀ n, ∃ w : ℂ, (p n).eval w = 0 ∧ 0 ≤ w.im) :
    ∃ w : ℂ, q.eval w = 0 ∧ 0 ≤ w.im := by
  have hcq_pos : 0 < ‖q.coeff d‖ := norm_pos_iff.mpr hcq
  have hev_d : ∀ᶠ n in atTop, ‖q.coeff d‖ / 2 < ‖(p n).coeff d‖ :=
    (htend d le_rfl).norm.eventually (lt_mem_nhds (by linarith))
  let B : ℝ := ∑ k ∈ Finset.range d, ‖q.coeff k‖
  have hsum_tend : Tendsto (fun n => ∑ k ∈ Finset.range d, ‖(p n).coeff k‖) atTop (𝓝 B) :=
    tendsto_finset_sum_aux _ fun k hk => (htend k (le_of_lt (Finset.mem_range.mp hk))).norm
  have hev_sum : ∀ᶠ n in atTop, ∑ k ∈ Finset.range d, ‖(p n).coeff k‖ < B + 1 :=
    hsum_tend.eventually (gt_mem_nhds (by linarith))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev_d.and hev_sum)
  let M : ℝ := 1 + (B + 1) / (‖q.coeff d‖ / 2)
  choose w hw_root hw_im using hex
  have hw_mem : ∀ n, w (n + N₀) ∈ Metric.closedBall (0 : ℂ) M := fun n => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hgt := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).1
    have hlt := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).2
    have hne : (p (n + N₀)).coeff d ≠ 0 := norm_pos_iff.mp (by linarith)
    have hcb := cauchy_root_bound (hdeg_p (n + N₀)) hne (hw_root (n + N₀))
    have hdiv_le : (∑ k ∈ Finset.range d, ‖(p (n + N₀)).coeff k‖) / ‖(p (n + N₀)).coeff d‖ ≤
        (B + 1) / (‖q.coeff d‖ / 2) := by
      calc (∑ k ∈ Finset.range d, ‖(p (n + N₀)).coeff k‖) / ‖(p (n + N₀)).coeff d‖
          ≤ (B + 1) / ‖(p (n + N₀)).coeff d‖ :=
            div_le_div_of_nonneg_right (le_of_lt hlt) (norm_nonneg _)
        _ ≤ (B + 1) / (‖q.coeff d‖ / 2) :=
            div_le_div_of_nonneg_left (by linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range d) => norm_nonneg (q.coeff k)])
              (by linarith) (le_of_lt hgt)
    dsimp only [M]; linarith
  obtain ⟨w₀, _, φ, hφ_mono, hw_tend⟩ := (isCompact_closedBall (0 : ℂ) M).tendsto_subseq hw_mem
  have hshift : Tendsto (fun n => φ n + N₀) atTop atTop :=
    (tendsto_add_atTop_nat N₀).comp hφ_mono.tendsto_atTop
  have heval_tend : Tendsto (fun n => (p (φ n + N₀)).eval (w (φ n + N₀))) atTop (𝓝 (q.eval w₀)) := by
    have h1 : ∀ n, (p (φ n + N₀)).eval (w (φ n + N₀)) =
        ∑ k ∈ Finset.range (d + 1), (p (φ n + N₀)).coeff k * (w (φ n + N₀)) ^ k :=
      fun n => Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg_p _)) _
    have h2 : q.eval w₀ = ∑ k ∈ Finset.range (d + 1), q.coeff k * w₀ ^ k :=
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_q) _
    simp_rw [h1, h2]
    exact tendsto_finset_sum_aux _ fun k hk =>
      ((htend k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).comp hshift).mul (hw_tend.pow k)
  have h0_eq : q.eval w₀ = 0 := by
    have hconst : (fun n => (p (φ n + N₀)).eval (w (φ n + N₀))) = fun _ => (0 : ℂ) :=
      funext fun n => hw_root (φ n + N₀)
    rw [hconst] at heval_tend
    exact tendsto_nhds_unique heval_tend tendsto_const_nhds
  have him_nn : 0 ≤ w₀.im :=
    ge_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp hw_tend)
      (Eventually.of_forall fun n => hw_im (φ n + N₀))
  exact ⟨w₀, h0_eq, him_nn⟩

/-! ### Single-Variable Homogenization of `IsStronglyRayleigh N μ` -/

/-- Maximum support cardinality among configurations with `0 < μ ω`. -/
noncomputable def maxSupportCard {N : ℕ} (μ : (Fin N → Bool) → ℝ) : ℕ :=
  ((Finset.univ : Finset (Fin N → Bool)).filter (fun ω => 0 < μ ω)).sup
    (fun ω => (supportOfBool ω).card)

/-- The degree-`d` single-variable homogenization of `μ : (Fin N → Bool) → ℝ`:
`homogPoly d μ z y = ∑ ω, μ ω * (∏_{ω i = true} z i) * y^(d - |ω|)`
(summing over `ω` with `|ω| ≤ d`). -/
def homogPoly {N : ℕ} (d : ℕ) (μ : (Fin N → Bool) → ℝ) (z : Fin N → ℂ) (y : ℂ) : ℂ :=
  ∑ ω : Fin N → Bool,
    if (supportOfBool ω).card ≤ d then
      (μ ω : ℂ) * (∏ i ∈ supportOfBool ω, z i) * y ^ (d - (supportOfBool ω).card)
    else 0

/-- The univariate slice polynomial `t ↦ homogPoly d μ (a + t b) (a₀ + t b₀)`. -/
noncomputable def homogSlicePoly {N : ℕ} (d : ℕ) (μ : (Fin N → Bool) → ℝ)
    (a b : Fin N → ℂ) (a₀ b₀ : ℂ) : Polynomial ℂ :=
  ∑ ω : Fin N → Bool,
    if (supportOfBool ω).card ≤ d then
      Polynomial.C (μ ω : ℂ) *
        (∏ i ∈ supportOfBool ω, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)) *
        (Polynomial.C a₀ + Polynomial.C b₀ * Polynomial.X) ^ (d - (supportOfBool ω).card)
    else 0

lemma homogSlicePoly_eval {N : ℕ} (d : ℕ) (μ : (Fin N → Bool) → ℝ)
    (a b : Fin N → ℂ) (a₀ b₀ t : ℂ) :
    (homogSlicePoly d μ a b a₀ b₀).eval t =
    homogPoly d μ (fun i => a i + b i * t) (a₀ + b₀ * t) := by
  unfold homogSlicePoly homogPoly
  change Polynomial.evalRingHom t _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs
  · simp [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
  · simp

lemma natDegree_C_add_C_mul_X_le (a b : ℂ) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simp
  · exact (Polynomial.natDegree_mul_le).trans (by simp [Polynomial.natDegree_X])

lemma coeff_one_C_add_C_mul_X (a b : ℂ) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X).coeff 1 = b := by
  simp

lemma natDegree_prod_linear_le {ι : Type*} (S : Finset ι) (a b : ι → ℂ) :
    (∏ i ∈ S, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)).natDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    exact (Polynomial.natDegree_mul_le).trans (by linarith [natDegree_C_add_C_mul_X_le (a x) (b x)])

lemma coeff_top_prod_linear {ι : Type*} (S : Finset ι) (a b : ι → ℂ) :
    (∏ i ∈ S, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)).coeff S.card =
    ∏ i ∈ S, b i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, Finset.prod_insert hx,
      show s.card + 1 = 1 + s.card by omega]
    rw [coeff_mul_top (natDegree_C_add_C_mul_X_le _ _) (natDegree_prod_linear_le s a b)]
    rw [coeff_one_C_add_C_mul_X, ih]

lemma coeff_top_pow_linear (a₀ b₀ : ℂ) (k : ℕ) :
    ((Polynomial.C a₀ + Polynomial.C b₀ * Polynomial.X) ^ k).coeff k = b₀ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    have hdeg1 : ((Polynomial.C a₀ + Polynomial.C b₀ * Polynomial.X) ^ k).natDegree ≤ k :=
      (Polynomial.natDegree_pow_le).trans (by
        have h1 := natDegree_C_add_C_mul_X_le a₀ b₀
        exact (Nat.mul_le_mul_left k h1).trans (by simp))
    rw [coeff_mul_top hdeg1 (natDegree_C_add_C_mul_X_le a₀ b₀), ih, coeff_one_C_add_C_mul_X]

lemma homogSlicePoly_natDegree_le {N : ℕ} (d : ℕ) (μ : (Fin N → Bool) → ℝ)
    (a b : Fin N → ℂ) (a₀ b₀ : ℂ) :
    (homogSlicePoly d μ a b a₀ b₀).natDegree ≤ d := by
  unfold homogSlicePoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun ω _ => ?_
  split_ifs with hle
  · have h1 : (Polynomial.C (μ ω : ℂ) *
        ∏ i ∈ supportOfBool ω, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)).natDegree ≤
        (supportOfBool ω).card :=
      (Polynomial.natDegree_mul_le).trans (by simpa using natDegree_prod_linear_le (supportOfBool ω) a b)
    have h2 : ((Polynomial.C a₀ + Polynomial.C b₀ * Polynomial.X) ^ (d - (supportOfBool ω).card)).natDegree ≤
        d - (supportOfBool ω).card :=
      (Polynomial.natDegree_pow_le).trans (by
        have h := natDegree_C_add_C_mul_X_le a₀ b₀
        exact (Nat.mul_le_mul_left _ h).trans (by simp))
    exact (Polynomial.natDegree_mul_le).trans (by omega)
  · simp

lemma homogSlicePoly_coeff_top {N : ℕ} (d : ℕ) (μ : (Fin N → Bool) → ℝ)
    (a b : Fin N → ℂ) (a₀ b₀ : ℂ) :
    (homogSlicePoly d μ a b a₀ b₀).coeff d = homogPoly d μ b b₀ := by
  unfold homogSlicePoly homogPoly
  change Polynomial.lcoeff ℂ d _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs with hle
  · have h1 : (Polynomial.C (μ ω : ℂ) *
        ∏ i ∈ supportOfBool ω, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)).natDegree ≤
        (supportOfBool ω).card :=
      (Polynomial.natDegree_mul_le).trans (by simpa using natDegree_prod_linear_le (supportOfBool ω) a b)
    have h2 : ((Polynomial.C a₀ + Polynomial.C b₀ * Polynomial.X) ^ (d - (supportOfBool ω).card)).natDegree ≤
        d - (supportOfBool ω).card :=
      (Polynomial.natDegree_pow_le).trans (by
        have h := natDegree_C_add_C_mul_X_le a₀ b₀
        exact (Nat.mul_le_mul_left _ h).trans (by simp))
    have hdeq : d = (supportOfBool ω).card + (d - (supportOfBool ω).card) := by omega
    have hterm := coeff_mul_top h1 h2
    rw [← hdeq, Polynomial.coeff_C_mul, coeff_top_prod_linear, coeff_top_pow_linear] at hterm
    exact hterm
  · simp

/-- Continuity of `coeff k` of `homogSlicePoly` along any continuous path `(f, f₀)`. -/
lemma continuous_homogSlicePoly_coeff_comp {N : ℕ} {X : Type} [TopologicalSpace X]
    (d : ℕ) (μ : (Fin N → Bool) → ℝ)
    (b : Fin N → ℂ) (b₀ : ℂ) (k : ℕ)
    {f : X → Fin N → ℂ} {f₀ : X → ℂ}
    (hf : Continuous f) (hf₀ : Continuous f₀) :
    Continuous (fun x : X => (homogSlicePoly d μ (f x) b (f₀ x) b₀).coeff k) := by
  have hlin : ∀ (g : X → ℂ) (c : ℂ) (m : ℕ),
      Continuous g → Continuous (fun x : X => (Polynomial.C (g x) + Polynomial.C c * Polynomial.X).coeff m) := by
    intro g c m hg
    rcases m with _ | _ | m
    · simpa [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X] using hg
    · simpa [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X] using continuous_const
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_C_mul, Polynomial.coeff_X]
      exact continuous_const
  have hmul : ∀ (P Q : X → Polynomial ℂ),
      (∀ m, Continuous (fun x => (P x).coeff m)) →
      (∀ m, Continuous (fun x => (Q x).coeff m)) →
      ∀ m, Continuous (fun x => (P x * Q x).coeff m) := by
    intro P Q hP hQ m
    simp_rw [Polynomial.coeff_mul]
    exact continuous_finset_sum_aux _ fun ab _ => (hP ab.1).mul (hQ ab.2)
  have hpow : ∀ (P : X → Polynomial ℂ) (r : ℕ),
      (∀ m, Continuous (fun x => (P x).coeff m)) →
      ∀ m, Continuous (fun x => ((P x) ^ r).coeff m) := by
    intro P r hP
    induction r with
    | zero => intro m; simp only [pow_zero]; exact continuous_const
    | succ r ih => intro m; simp_rw [pow_succ]; exact hmul _ _ ih hP m
  have hprod : ∀ (S : Finset (Fin N)) (g : Fin N → X → ℂ) (c : Fin N → ℂ),
      (∀ i, Continuous (g i)) →
      ∀ m, Continuous (fun x => (∏ i ∈ S, (Polynomial.C (g i x) + Polynomial.C (c i) * Polynomial.X)).coeff m) := by
    intro S g c hg
    classical
    induction S using Finset.induction_on with
    | empty => intro m; simp only [Finset.prod_empty]; exact continuous_const
    | @insert i s hi ih =>
      intro m
      simp_rw [Finset.prod_insert hi]
      exact hmul _ _ (fun j => hlin (g i) (c i) j (hg i)) ih m
  have hsum_eq : (fun x : X => (homogSlicePoly d μ (f x) b (f₀ x) b₀).coeff k) =
      fun x : X => ∑ ω : Fin N → Bool,
        (if (supportOfBool ω).card ≤ d then
          Polynomial.C (μ ω : ℂ) *
            (∏ i ∈ supportOfBool ω, (Polynomial.C (f x i) + Polynomial.C (b i) * Polynomial.X)) *
            (Polynomial.C (f₀ x) + Polynomial.C b₀ * Polynomial.X) ^ (d - (supportOfBool ω).card)
        else 0).coeff k := funext fun x => by
    unfold homogSlicePoly
    change Polynomial.lcoeff ℂ k _ = _
    rw [map_sum]
    rfl
  rw [hsum_eq]
  refine continuous_finset_sum_aux _ fun ω _ => ?_
  split_ifs
  · refine hmul _ _ ?_ ?_ k
    · intro m
      simp_rw [Polynomial.coeff_C_mul]
      exact continuous_const.mul (hprod (supportOfBool ω) (fun i x => f x i) b
        (fun i => (continuous_apply i).comp hf) m)
    · exact hpow _ _ (fun m => hlin f₀ b₀ m hf₀)
  · exact continuous_const

/-- Sequential limit of `coeff k` of `homogSlicePoly` along any convergent sequence `(f n, f₀ n) → (a, a₀)`. -/
lemma tendsto_homogSlicePoly_coeff {N : ℕ} (d : ℕ) (μ : (Fin N → Bool) → ℝ)
    (b : Fin N → ℂ) (b₀ : ℂ) (k : ℕ)
    {f : ℕ → Fin N → ℂ} {f₀ : ℕ → ℂ} {a : Fin N → ℂ} {a₀ : ℂ}
    (hf : Tendsto f atTop (𝓝 a)) (hf₀ : Tendsto f₀ atTop (𝓝 a₀)) :
    Tendsto (fun n => (homogSlicePoly d μ (f n) b (f₀ n) b₀).coeff k) atTop
      (𝓝 ((homogSlicePoly d μ a b a₀ b₀).coeff k)) := by
  have hgen : ∀ (F : (Fin N → ℂ) × ℂ → ℂ), Continuous F →
      Tendsto (fun n => F (f n, f₀ n)) atTop (𝓝 (F (a, a₀))) :=
    fun F hF => (hF.tendsto (a, a₀)).comp (hf.prodMk_nhds hf₀)
  exact hgen (fun p => (homogSlicePoly d μ p.1 b p.2 b₀).coeff k)
    (continuous_homogSlicePoly_coeff_comp d μ b b₀ k continuous_fst continuous_snd)

/-- Conjugation symmetry of `homogPoly` for real `μ`. -/
lemma homogPoly_conj {N : ℕ} (d : ℕ) (μ : (Fin N → Bool) → ℝ) (z : Fin N → ℂ) (y : ℂ) :
    starRingEnd ℂ (homogPoly d μ z y) = homogPoly d μ (fun i => starRingEnd ℂ (z i)) (starRingEnd ℂ y) := by
  unfold homogPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs
  · simp [map_mul, map_prod, map_pow, Complex.conj_ofReal]
  · simp

/-- Homogeneity of `homogPoly d μ`. -/
lemma homogPoly_scale {N : ℕ} (d : ℕ) (μ : (Fin N → Bool) → ℝ) (c : ℂ) (z : Fin N → ℂ) (y : ℂ) :
    homogPoly d μ (fun i => c * z i) (c * y) = c ^ d * homogPoly d μ z y := by
  unfold homogPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs with hle
  · rw [Finset.prod_mul_distrib, Finset.prod_const, mul_pow]
    have hpow : c ^ (supportOfBool ω).card * c ^ (d - (supportOfBool ω).card) = c ^ d := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    calc (μ ω : ℂ) * (c ^ (supportOfBool ω).card * ∏ i ∈ supportOfBool ω, z i) *
          (c ^ (d - (supportOfBool ω).card) * y ^ (d - (supportOfBool ω).card))
        = (c ^ (supportOfBool ω).card * c ^ (d - (supportOfBool ω).card)) *
          ((μ ω : ℂ) * (∏ i ∈ supportOfBool ω, z i) * y ^ (d - (supportOfBool ω).card)) := by ring
      _ = c ^ d * ((μ ω : ℂ) * (∏ i ∈ supportOfBool ω, z i) * y ^ (d - (supportOfBool ω).card)) := by rw [hpow]
  · ring

/-- On real `z_i > 0` and `y ≥ 0`, `homogPoly d μ` (for `d = maxSupportCard μ`) is strictly positive. -/
lemma homogPoly_pos_on_pos {N : ℕ} {μ : (Fin N → Bool) → ℝ} (hSR : IsStronglyRayleigh N μ)
    (x : Fin N → ℝ) (hx : ∀ i, 0 < x i) (y : ℝ) (hy : 0 ≤ y) :
    homogPoly (maxSupportCard μ) μ (fun i => (x i : ℂ)) (y : ℂ) ≠ 0 := by
  set d := maxSupportCard μ
  -- First show `∃ ω₀, 0 < μ ω₀ ∧ (supportOfBool ω₀).card = d`.
  let S : Finset (Fin N → Bool) := Finset.univ.filter fun ω => 0 < μ ω
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hzero : ∀ ω, μ ω = 0 := fun ω => by
      have hnot : ω ∉ S := by rw [h]; exact Finset.notMem_empty ω
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot (hSR.1 ω)
    have hne := hSR.2 (fun _ => (1 : ℂ)) (fun _ => Or.inr ⟨Complex.one_im, by norm_num⟩)
    apply hne
    simp [hzero]
  obtain ⟨ω₀, hω₀S, hω₀card⟩ := Finset.exists_mem_eq_sup S hS_ne (fun ω => (supportOfBool ω).card)
  have hω₀pos : 0 < μ ω₀ := (Finset.mem_filter.mp hω₀S).2
  have hre : (homogPoly d μ (fun i => (x i : ℂ)) (y : ℂ)).re =
      ∑ ω : Fin N → Bool,
        if (supportOfBool ω).card ≤ d then
          μ ω * (∏ i ∈ supportOfBool ω, x i) * y ^ (d - (supportOfBool ω).card)
        else 0 := by
    unfold homogPoly
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs
    · have hp : (∏ i ∈ supportOfBool ω, (x i : ℂ)) = ((∏ i ∈ supportOfBool ω, x i : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hp, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    · simp
  have hpos : 0 < (homogPoly d μ (fun i => (x i : ℂ)) (y : ℂ)).re := by
    rw [hre]
    have hterm_pos : 0 < (if (supportOfBool ω₀).card ≤ d then
        μ ω₀ * (∏ i ∈ supportOfBool ω₀, x i) * y ^ (d - (supportOfBool ω₀).card) else 0) := by
      have hle : (supportOfBool ω₀).card ≤ d := hω₀card.symm.le
      simp only [hle, ↓reduceIte]
      have hsub : d - (supportOfBool ω₀).card = 0 := Nat.sub_eq_zero_of_le hω₀card.le
      rw [hsub, pow_zero, mul_one]
      exact mul_pos hω₀pos (Finset.prod_pos fun i _ => hx i)
    have hnn : ∀ ω ∈ (Finset.univ : Finset (Fin N → Bool)), 0 ≤
        (if (supportOfBool ω).card ≤ d then
          μ ω * (∏ i ∈ supportOfBool ω, x i) * y ^ (d - (supportOfBool ω).card) else 0) := by
      intro ω _
      split_ifs
      · exact mul_nonneg (mul_nonneg (hSR.1 ω) (Finset.prod_nonneg fun i _ => le_of_lt (hx i)))
          (pow_nonneg hy _)
      · exact le_rfl
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hnn (Finset.mem_univ ω₀))
  intro h0
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- **Hyperbolicity of `homogPoly d μ` in direction `e = (1, ..., 1, 0)`**:
For every real `(a, a₀)` and every non-real `t : ℂ`, `homogPoly d μ (a + t) a₀ ≠ 0`. -/
lemma homogPoly_hyperbolic_e_aux {N d : ℕ} {μ : (Fin N → Bool) → ℝ} (hSR : IsStronglyRayleigh N μ)
    (hd : d = maxSupportCard μ) (a : Fin N → ℝ) (a₀ : ℝ) :
    ∀ t : ℂ, t.im ≠ 0 → homogPoly d μ (fun i => (a i : ℂ) + t) (a₀ : ℂ) ≠ 0 := by
  have hpos_d : ∀ (x : Fin N → ℝ), (∀ i, 0 < x i) → ∀ y : ℝ, 0 ≤ y →
      homogPoly d μ (fun i => (x i : ℂ)) (y : ℂ) ≠ 0 := fun x hx y hy => by
    rw [hd]; exact homogPoly_pos_on_pos hSR x hx y hy
  -- Helper for `a₀ ≠ 0` and `0 < t.im` (or `t.im < 0`):
  have hnonzero_a0 : ∀ (a₀' : ℝ), a₀' ≠ 0 → ∀ t : ℂ, t.im ≠ 0 →
      homogPoly d μ (fun i => (a i : ℂ) + t) (a₀' : ℂ) ≠ 0 := by
    intro a₀' ha₀' t ht
    -- Reduce to `0 < (t / a₀').im` via conjugation if needed.
    suffices hpos : ∀ s : ℂ, 0 < (s / (a₀' : ℂ)).im →
        homogPoly d μ (fun i => (a i : ℂ) + s) (a₀' : ℂ) ≠ 0 by
      have him : (t / (a₀' : ℂ)).im = t.im / a₀' := by
        rw [Complex.div_ofReal_im]
      rcases lt_or_gt_of_ne ht with hneg | hgt
      · rcases lt_or_gt_of_ne ha₀' with ha_neg | ha_pos
        · exact hpos t (by rw [him]; exact div_pos_of_neg_of_neg hneg ha_neg)
        · intro h0
          have hconj := congrArg (starRingEnd ℂ) h0
          rw [map_zero, homogPoly_conj] at hconj
          simp only [map_add, Complex.conj_ofReal] at hconj
          exact hpos (starRingEnd ℂ t) (by
            rw [Complex.div_ofReal_im, Complex.conj_im]
            exact div_pos (by linarith) ha_pos) hconj
      · rcases lt_or_gt_of_ne ha₀' with ha_neg | ha_pos
        · intro h0
          have hconj := congrArg (starRingEnd ℂ) h0
          rw [map_zero, homogPoly_conj] at hconj
          simp only [map_add, Complex.conj_ofReal] at hconj
          exact hpos (starRingEnd ℂ t) (by
            rw [Complex.div_ofReal_im, Complex.conj_im]
            exact div_pos_of_neg_of_neg (by linarith) ha_neg) hconj
        · exact hpos t (by rw [him]; exact div_pos hgt ha_pos)
    intro s hs
    have ha₀c : (a₀' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₀'
    let w : Fin N → ℂ := fun i => ((a i : ℂ) + s) / (a₀' : ℂ)
    have hw_im : ∀ i, 0 < (w i).im := fun i => by
      dsimp only [w]
      rw [add_div, Complex.add_im, ← Complex.ofReal_div, Complex.ofReal_im, zero_add]
      exact hs
    have hscale : homogPoly d μ (fun i => (a i : ℂ) + s) (a₀' : ℂ) =
        (a₀' : ℂ) ^ d * homogPoly d μ w 1 := by
      have h1 := homogPoly_scale d μ (a₀' : ℂ) w 1
      have h2 : (fun i => (a₀' : ℂ) * w i) = fun i => (a i : ℂ) + s := funext fun i => by
        dsimp only [w]; exact mul_div_cancel₀ _ ha₀c
      rw [h2, mul_one] at h1
      exact h1
    rw [hscale]
    refine mul_ne_zero (pow_ne_zero d ha₀c) ?_
    have hgen : homogPoly d μ w 1 =
        ∑ ω : Fin N → Bool, (μ ω : ℂ) * ∏ i : Fin N, if ω i then w i else 1 := by
      unfold homogPoly
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hprod : (∏ i ∈ supportOfBool ω, w i) = ∏ i : Fin N, if ω i then w i else 1 := by
        rw [← Finset.prod_filter]; rfl
      split_ifs with hle
      · rw [one_pow, mul_one, hprod]
      · have hμ0 : μ ω = 0 := by
          by_contra hne
          have hpos' : 0 < μ ω := lt_of_le_of_ne (hSR.1 ω) (Ne.symm hne)
          have hmem : ω ∈ Finset.univ.filter (fun ω => 0 < μ ω) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos'⟩
          rw [hd] at hle
          exact hle (Finset.le_sup (f := fun ω => (supportOfBool ω).card) hmem)
        simp [hμ0]
    rw [hgen]
    exact hSR.2 w (fun i => Or.inl (hw_im i))
  by_cases ha₀ : a₀ = 0
  · subst ha₀
    -- Pass to the limit `a₀' = 1 / (n + 1) → 0` via `root_limit_im_nonpos`!
    have hcq : (homogSlicePoly d μ (fun i => (a i : ℂ)) (fun _ => 1) 0 0).coeff d ≠ 0 := by
      rw [homogSlicePoly_coeff_top]
      exact hpos_d (fun _ => 1) (fun _ => zero_lt_one) 0 le_rfl
    have htend_a0 : Tendsto (fun n : ℕ => (((1 : ℝ) / (n + 1 : ℝ) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      rw [← Complex.ofReal_zero]
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    have htend : ∀ k ≤ d, Tendsto (fun n : ℕ => (homogSlicePoly d μ (fun i => (a i : ℂ)) (fun _ => 1)
        (((1 : ℝ) / (n + 1 : ℝ) : ℝ) : ℂ) 0).coeff k) atTop
        (𝓝 ((homogSlicePoly d μ (fun i => (a i : ℂ)) (fun _ => 1) 0 0).coeff k)) := fun k _ =>
      tendsto_homogSlicePoly_coeff d μ (fun _ => 1) 0 k tendsto_const_nhds htend_a0
    have hroots : ∀ (n : ℕ) (w : ℂ), (homogSlicePoly d μ (fun i => (a i : ℂ)) (fun _ => 1)
        (((1 : ℝ) / (n + 1 : ℝ) : ℝ) : ℂ) 0).eval w = 0 → w.im ≤ 0 := fun n w hw => by
      rw [homogSlicePoly_eval] at hw
      simp only [one_mul, zero_mul, add_zero] at hw
      have hne : (1 : ℝ) / ((n : ℝ) + 1) ≠ 0 := by positivity
      by_contra hgt
      push Not at hgt
      exact hnonzero_a0 ((1 : ℝ) / ((n : ℝ) + 1)) hne w (ne_of_gt hgt) hw
    have hle0 := root_limit_im_nonpos (fun n => homogSlicePoly_natDegree_le d μ _ _ _ _)
      (homogSlicePoly_natDegree_le d μ _ _ _ _) hcq htend hroots
    intro t ht h0
    have hq_eval : ∀ s, (homogSlicePoly d μ (fun i => (a i : ℂ)) (fun _ => 1) 0 0).eval s =
        homogPoly d μ (fun i => (a i : ℂ) + s) 0 := fun s => by
      rw [homogSlicePoly_eval]; simp
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · have hconj := congrArg (starRingEnd ℂ) h0
      rw [map_zero, homogPoly_conj] at hconj
      simp only [map_add, Complex.conj_ofReal] at hconj
      have := hle0 (starRingEnd ℂ t) (by rw [hq_eval]; exact hconj)
      rw [Complex.conj_im] at this
      linarith
    · have := hle0 t (by rw [hq_eval]; exact h0)
      linarith
  · exact hnonzero_a0 a₀ ha₀

/-- **Gårding Transfer for `homogPoly d μ`**: for abstract `d = maxSupportCard μ`,
`homogPoly d μ z y ≠ 0` on `ℍ^{N+1}`. -/
lemma homogPoly_ne_zero_uhp_aux {N d : ℕ} {μ : (Fin N → Bool) → ℝ} (hSR : IsStronglyRayleigh N μ)
    (hd : d = maxSupportCard μ)
    (z : Fin N → ℂ) (hz : ∀ i, 0 < (z i).im) (y : ℂ) (hy : 0 < y.im) :
    homogPoly d μ z y ≠ 0 := by
  have hpos_d : ∀ (x : Fin N → ℝ), (∀ i, 0 < x i) → ∀ r : ℝ, 0 ≤ r →
      homogPoly d μ (fun i => (x i : ℂ)) (r : ℂ) ≠ 0 := fun x hx r hr => by
    rw [hd]; exact homogPoly_pos_on_pos hSR x hx r hr
  let a : Fin N → ℝ := fun i => (z i).re
  let b : Fin N → ℝ := fun i => (z i).im
  let a₀ : ℝ := y.re
  let b₀ : ℝ := y.im
  have hb : ∀ i, 0 < b i := hz
  have hb₀ : 0 < b₀ := hy
  have hGarding : ∀ (ε : ℝ), 0 < ε → ∀ (s : ℂ),
      homogPoly d μ (fun i => (a i : ℂ) + ((ε : ℂ) * Complex.I) + (b i : ℂ) * s)
        ((a₀ : ℂ) + (b₀ : ℂ) * s) = 0 → s.im < 0 := by
    intro ε hε
    let t : ℂ := (ε : ℂ) * Complex.I
    have ht_im : 0 < t.im := by simp [t, hε]
    let P : ℝ → Polynomial ℂ := fun α =>
      homogSlicePoly d μ (fun i => ((α * a i : ℝ) : ℂ) + t) (fun i => (b i : ℂ))
        ((α * a₀ : ℝ) : ℂ) (b₀ : ℂ)
    have hP_eval : ∀ α s, (P α).eval s =
        homogPoly d μ (fun i => ((α * a i : ℝ) : ℂ) + t + (b i : ℂ) * s)
          (((α * a₀ : ℝ) : ℂ) + (b₀ : ℂ) * s) := fun α s => by
      rw [homogSlicePoly_eval]
    have hP_top : ∀ α, (P α).coeff d ≠ 0 := fun α => by
      rw [homogSlicePoly_coeff_top]
      exact hpos_d b hb b₀ (le_of_lt hb₀)
    have hP_no_real : ∀ α (r : ℝ), (P α).eval (r : ℂ) ≠ 0 := fun α r => by
      rw [hP_eval]
      have h1 : (fun i => ((α * a i : ℝ) : ℂ) + t + (b i : ℂ) * (r : ℂ)) =
          fun i => ((α * a i + b i * r : ℝ) : ℂ) + t := funext fun i => by push_cast; ring
      have h2 : ((α * a₀ : ℝ) : ℂ) + (b₀ : ℂ) * (r : ℂ) = ((α * a₀ + b₀ * r : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1, h2]
      exact homogPoly_hyperbolic_e_aux hSR hd (fun i => α * a i + b i * r) (α * a₀ + b₀ * r) t (ne_of_gt ht_im)
    have hP_cont : ∀ k, Continuous (fun α : ℝ =>
        (homogSlicePoly d μ (fun i => ((α * a i : ℝ) : ℂ) + t) (fun i => (b i : ℂ))
          ((α * a₀ : ℝ) : ℂ) (b₀ : ℂ)).coeff k) := fun k => by
      have h1 : Continuous (fun α : ℝ => fun i : Fin N => ((α * a i : ℝ) : ℂ) + t) :=
        continuous_pi fun i =>
          (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).add continuous_const
      have h2 : Continuous (fun α : ℝ => ((α * a₀ : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)
      exact continuous_homogSlicePoly_coeff_comp d μ (fun i => (b i : ℂ)) (b₀ : ℂ) k h1 h2
    let U : Set ℝ := {α : ℝ | ∀ s : ℂ, (P α).eval s = 0 → s.im < 0}
    have h0U : (0 : ℝ) ∈ U := by
      intro s hs
      rw [hP_eval] at hs
      simp only [zero_mul, Complex.ofReal_zero, zero_add] at hs
      have hs_ne : s ≠ 0 := by
        intro hs0; subst hs0
        simp only [mul_zero, add_zero] at hs
        have hsc : homogPoly d μ (fun _ => t) 0 = t ^ d * homogPoly d μ (fun _ => 1) 0 := by
          have := homogPoly_scale d μ t (fun _ => 1) 0; simpa using this
        rw [hsc] at hs
        have htne : t ≠ 0 := by intro h; rw [h, Complex.zero_im] at ht_im; exact lt_irrefl 0 ht_im
        exact mul_ne_zero (pow_ne_zero d htne) (hpos_d (fun _ => 1) (fun _ => zero_lt_one) 0 le_rfl) hs
      have hsc : homogPoly d μ (fun i => t + (b i : ℂ) * s) ((b₀ : ℂ) * s) =
          s ^ d * homogPoly d μ (fun i => (b i : ℂ) + t / s) (b₀ : ℂ) := by
        have h1 := homogPoly_scale d μ s (fun i => (b i : ℂ) + t / s) (b₀ : ℂ)
        have h2 : (fun i => s * ((b i : ℂ) + t / s)) = fun i => t + (b i : ℂ) * s := funext fun i => by
          rw [mul_add, mul_div_cancel₀ _ hs_ne]; ring
        rw [h2, mul_comm s (b₀ : ℂ)] at h1
        exact h1
      rw [hsc] at hs
      have hroot := (mul_eq_zero.mp hs).resolve_left (pow_ne_zero d hs_ne)
      have hreal : (t / s).im = 0 := by
        by_contra hne
        exact homogPoly_hyperbolic_e_aux hSR hd b b₀ (t / s) hne hroot
      have hre_neg : (t / s).re < 0 := by
        by_contra hge
        push Not at hge
        have hts : t / s = ((t / s).re : ℂ) := Complex.ext rfl (by simp [hreal])
        rw [hts] at hroot
        have h1 : (fun i => (b i : ℂ) + ((t / s).re : ℂ)) = fun i => ((b i + (t / s).re : ℝ) : ℂ) :=
          funext fun i => by push_cast; rfl
        rw [h1] at hroot
        exact hpos_d (fun i => b i + (t / s).re) (fun i => by linarith [hb i])
          b₀ (le_of_lt hb₀) hroot
      have hs_eq : s = t / (t / s) := by
        have htne : t ≠ 0 := by intro h; rw [h, Complex.zero_im] at ht_im; exact lt_irrefl 0 ht_im
        exact (div_div_cancel₀ htne).symm
      have hts : t / s = ((t / s).re : ℂ) := Complex.ext rfl (by simp [hreal])
      rw [hs_eq, hts, Complex.div_ofReal_im]
      exact div_neg_of_pos_of_neg ht_im hre_neg
    have hU_closed : IsClosed U := by
      rw [← isSeqClosed_iff_isClosed]
      intro αseq α₀ hmem htend s hs
      have hle := root_limit_im_nonpos (fun n => homogSlicePoly_natDegree_le d μ _ _ _ _)
        (homogSlicePoly_natDegree_le d μ _ _ _ _) (hP_top α₀)
        (fun k _ => (hP_cont k).tendsto α₀ |>.comp htend)
        (fun n w hw => le_of_lt (hmem n w hw)) s hs
      refine lt_of_le_of_ne hle fun heq0 => ?_
      have hs_real : s = (s.re : ℂ) := Complex.ext rfl (by simp [heq0])
      rw [hs_real] at hs
      exact hP_no_real α₀ s.re hs
    have hUc_closed : IsClosed Uᶜ := by
      rw [← isSeqClosed_iff_isClosed]
      intro αseq α₀ hmem htend
      have hex : ∀ n, ∃ w : ℂ, (P (αseq n)).eval w = 0 ∧ 0 ≤ w.im := fun n => by
        have hnot := hmem n
        simp only [Set.mem_compl_iff, U, Set.mem_ofPred_eq, not_forall, not_lt] at hnot
        obtain ⟨w, hw1, hw2⟩ := hnot
        exact ⟨w, hw1, hw2⟩
      obtain ⟨w₀, hw₀, hw₀_im⟩ := root_limit_exists_im_nonneg
        (fun n => homogSlicePoly_natDegree_le d μ _ _ _ _)
        (homogSlicePoly_natDegree_le d μ _ _ _ _) (hP_top α₀)
        (fun k _ => (hP_cont k).tendsto α₀ |>.comp htend) hex
      intro hα₀
      linarith [hα₀ w₀ hw₀]
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ U := by
      by_contra hnot
      rw [Set.not_subset] at hnot
      obtain ⟨x₁, hx₁I, hx₁notU⟩ := hnot
      have h1 : (Set.Icc (0 : ℝ) 1 ∩ U).Nonempty := ⟨0, Set.left_mem_Icc.mpr zero_le_one, h0U⟩
      have h2 : (Set.Icc (0 : ℝ) 1 ∩ Uᶜ).Nonempty := ⟨x₁, hx₁I, hx₁notU⟩
      have hU_open : IsOpen U := isClosed_compl_iff.mp hUc_closed
      obtain ⟨y₀, _, hyU, hyUc⟩ := isPreconnected_Icc U Uᶜ hU_open
        hU_closed.isOpen_compl (fun x _ => Classical.em (x ∈ U)) h1 h2
      exact hyUc hyU
    have h1U : (1 : ℝ) ∈ U := hsub (Set.right_mem_Icc.mpr zero_le_one)
    intro s hs
    refine h1U s ?_
    rw [hP_eval]
    simpa using hs
  have hcq : (homogSlicePoly d μ (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) (a₀ : ℂ) (b₀ : ℂ)).coeff d ≠ 0 := by
    rw [homogSlicePoly_coeff_top]
    exact hpos_d b hb b₀ (le_of_lt hb₀)
  have htend_ε : Tendsto (fun n : ℕ => (((1 : ℝ) / (n + 1 : ℝ) : ℝ) : ℂ) * Complex.I) atTop (𝓝 (0 : ℂ)) := by
    have h1 : Tendsto (fun n : ℕ => (((1 : ℝ) / (n + 1 : ℝ) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      rw [← Complex.ofReal_zero]
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using h1.mul tendsto_const_nhds
  have htend : ∀ k ≤ d, Tendsto (fun n : ℕ =>
      (homogSlicePoly d μ (fun i => (a i : ℂ) + (((1 : ℝ) / (n + 1 : ℝ) : ℝ) : ℂ) * Complex.I)
        (fun i => (b i : ℂ)) (a₀ : ℂ) (b₀ : ℂ)).coeff k) atTop
      (𝓝 ((homogSlicePoly d μ (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) (a₀ : ℂ) (b₀ : ℂ)).coeff k)) := fun k _ => by
    have hf : Tendsto (fun n : ℕ => fun i : Fin N => (a i : ℂ) + (((1 : ℝ) / (n + 1 : ℝ) : ℝ) : ℂ) * Complex.I)
        atTop (𝓝 (fun i => (a i : ℂ))) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      simpa using tendsto_const_nhds.add htend_ε
    exact tendsto_homogSlicePoly_coeff d μ (fun i => (b i : ℂ)) (b₀ : ℂ) k hf tendsto_const_nhds
  have hroots : ∀ (n : ℕ) (w : ℂ), (homogSlicePoly d μ
      (fun i => (a i : ℂ) + (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
      (fun i => (b i : ℂ)) (a₀ : ℂ) (b₀ : ℂ)).eval w = 0 → w.im ≤ 0 := fun n w hw => by
    rw [homogSlicePoly_eval] at hw
    exact le_of_lt (hGarding ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity) w hw)
  have hle0 := root_limit_im_nonpos (fun n => homogSlicePoly_natDegree_le d μ _ _ _ _)
    (homogSlicePoly_natDegree_le d μ _ _ _ _) hcq htend hroots
  intro h0
  have hqI : (homogSlicePoly d μ (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) (a₀ : ℂ) (b₀ : ℂ)).eval Complex.I = 0 := by
    rw [homogSlicePoly_eval]
    have hz_eq : (fun i => (a i : ℂ) + (b i : ℂ) * Complex.I) = z := funext fun i => Complex.re_add_im (z i)
    have hy_eq : (a₀ : ℂ) + (b₀ : ℂ) * Complex.I = y := Complex.re_add_im y
    rw [hz_eq, hy_eq]
    exact h0
  have := hle0 Complex.I hqI
  simp only [Complex.I_im] at this
  linarith

/-- **Single-Variable Homogenization Theorem (BBL 2009, Proposition 4.1 via Gårding Transfer)**:
For every general (non-homogeneous) Strongly Rayleigh measure `μ` on `{0, 1}^N`,
`homogPoly N μ z y ≠ 0` for all `z : Fin N → ℂ` with `∀ i, 0 < (z i).im` and `0 < y.im`. -/
theorem homogPoly_ne_zero_uhp {N : ℕ} {μ : (Fin N → Bool) → ℝ} (hSR : IsStronglyRayleigh N μ)
    (z : Fin N → ℂ) (hz : ∀ i, 0 < (z i).im) (y : ℂ) (hy : 0 < y.im) :
    homogPoly N μ z y ≠ 0 := by
  have hdN : maxSupportCard μ ≤ N := by
    refine Finset.sup_le fun ω _ => ?_
    calc (supportOfBool ω).card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
      _ = N := Fintype.card_fin N
  have hFd : homogPoly (maxSupportCard μ) μ z y ≠ 0 :=
    homogPoly_ne_zero_uhp_aux hSR rfl z hz y hy
  have hy_ne : y ≠ 0 := by intro h; rw [h, Complex.zero_im] at hy; exact lt_irrefl 0 hy
  have hlift : homogPoly N μ z y = y ^ (N - maxSupportCard μ) * homogPoly (maxSupportCard μ) μ z y := by
    unfold homogPoly
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hcardN : (supportOfBool ω).card ≤ N := by
      calc (supportOfBool ω).card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
        _ = N := Fintype.card_fin N
    simp only [hcardN, ↓reduceIte]
    split_ifs with hle
    · have hexp : N - (supportOfBool ω).card = (N - maxSupportCard μ) + (maxSupportCard μ - (supportOfBool ω).card) := by omega
      rw [hexp, pow_add]; ring
    · have hμ0 : μ ω = 0 := by
        by_contra hne
        have hpos' : 0 < μ ω := lt_of_le_of_ne (hSR.1 ω) (Ne.symm hne)
        exact hle (Finset.le_sup (f := fun ω => (supportOfBool ω).card)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos'⟩))
      simp [hμ0]
  rw [hlift]
  exact mul_ne_zero (pow_ne_zero _ hy_ne) hFd

/-! ### Part 2: Grace–Walsh–Szegő Polarization on `ℍ` (15-Line Algebraic Proof) -/

/-- **Disk Identity**: for `h > 0` and `z ≠ 0`, `h ≤ z.im ↔ ‖z⁻¹ + i / (2h)‖ ≤ 1 / (2h)`. -/
lemma disk_im_ge_iff {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ≠ 0) :
    h ≤ z.im ↔ ‖z⁻¹ + Complex.I / ((2 * h : ℝ) : ℂ)‖ ≤ 1 / (2 * h) := by
  have h2h : 0 < 2 * h := by linarith
  have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  have hre : (z⁻¹ + Complex.I / ((2 * h : ℝ) : ℂ)).re = z.re / Complex.normSq z := by
    rw [Complex.add_re, Complex.inv_re, Complex.div_ofReal_re, Complex.I_re, zero_div, add_zero]
  have him : (z⁻¹ + Complex.I / ((2 * h : ℝ) : ℂ)).im = -z.im / Complex.normSq z + 1 / (2 * h) := by
    rw [Complex.add_im, Complex.inv_im, Complex.div_ofReal_im, Complex.I_im]
  have hsq_iff : ‖z⁻¹ + Complex.I / ((2 * h : ℝ) : ℂ)‖ ≤ 1 / (2 * h) ↔
      Complex.normSq (z⁻¹ + Complex.I / ((2 * h : ℝ) : ℂ)) ≤ (1 / (2 * h)) ^ 2 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm]
  rw [hsq_iff, Complex.normSq_apply, hre, him]
  have hns_eq : z.re * z.re + z.im * z.im = Complex.normSq z := by
    rw [Complex.normSq_apply]
  have hident :
      (z.re / Complex.normSq z) * (z.re / Complex.normSq z) +
      (-z.im / Complex.normSq z + 1 / (2 * h)) * (-z.im / Complex.normSq z + 1 / (2 * h)) -
      (1 / (2 * h)) ^ 2 = (h - z.im) / (h * Complex.normSq z) := by
    have hns_ne : Complex.normSq z ≠ 0 := ne_of_gt hns
    have hh_ne : h ≠ 0 := ne_of_gt hh
    field_simp
    nlinarith [hns_eq]
  constructor
  · intro hle
    have hle0 : (h - z.im) / (h * Complex.normSq z) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  · intro hle
    have hle0 : (h - z.im) / (h * Complex.normSq z) ≤ 0 := by linarith
    have hnum : h - z.im ≤ 0 := by
      by_contra hgt; push Not at hgt
      have : 0 < (h - z.im) / (h * Complex.normSq z) := div_pos hgt (mul_pos hh hns)
      linarith
    linarith

/-- **Walsh's One-Step Polarization Lemma on `ℍ`**:
If `p : Polynomial ℂ` has `p.natDegree ≤ N + 1` and no roots in `ℍ`, then for every `w ∈ ℍ`,
`q(y) = (N + 1) * p(y) + (w - y) * p'(y)` has `q.natDegree ≤ N` and no roots in `ℍ`. -/
lemma walsh_one_step {N : ℕ} {p : Polynomial ℂ} (hdeg : p.natDegree ≤ N + 1)
    (hno : ∀ y : ℂ, 0 < y.im → p.eval y ≠ 0) {w : ℂ} (hw : 0 < w.im) :
    let q : Polynomial ℂ := Polynomial.C ((N + 1 : ℕ) : ℂ) * p +
      (Polynomial.C w - Polynomial.X) * p.derivative
    q.natDegree ≤ N ∧ ∀ y : ℂ, 0 < y.im → q.eval y ≠ 0 := by
  intro q
  refine ⟨?_, ?_⟩
  · -- Degree ≤ N: coeff of `X^(N+1)` cancels, and all higher coeffs are 0!
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hq_c : q.coeff k = ((N + 1 : ℕ) : ℂ) * p.coeff k +
        w * p.derivative.coeff k - (Polynomial.X * p.derivative).coeff k := by
      simp only [q, Polynomial.coeff_add, Polynomial.coeff_C_mul, sub_mul, Polynomial.coeff_sub]
      ring
    rw [hq_c, Polynomial.coeff_derivative]
    have hk1 : k ≥ 1 := by omega
    have hXk : (Polynomial.X * p.derivative).coeff k = ((k : ℕ) : ℂ) * p.coeff k := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      push_cast; ring
    rw [hXk]
    have hp_k1 : p.coeff (k + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hp_k1, zero_mul, mul_zero, add_zero]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hgt
    · push_cast; ring
    · have hp_k : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hp_k, mul_zero, mul_zero, sub_self]
  · -- Nonvanishing on `ℍ` via the disk identity!
    intro y hy hqy
    have hpy : p.eval y ≠ 0 := hno y hy
    have hne0 : p ≠ 0 := fun h => hpy (by simp [h])
    set d := p.natDegree
    have hd_le : d ≤ N + 1 := hdeg
    have hlead : p.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne0
    obtain ⟨r, hr_root, hr_prod⟩ := exists_fin_roots_eq_prod (le_refl d) hlead
    -- Logarithmic derivative: `p'(y) / p(y) = ∑ j : Fin d, (y - r j)⁻¹`!
    have hderiv : p.derivative.eval y = p.eval y * ∑ j : Fin d, (y - r j)⁻¹ := by
      have hpoly_eq : p = Polynomial.C (p.coeff d) * ∏ j : Fin d, (Polynomial.X - Polynomial.C (r j)) := by
        apply Polynomial.funext; intro s
        rw [hr_prod s, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        simp
      have hder_prod : ∀ (S : Finset (Fin d)),
          (∏ j ∈ S, (Polynomial.X - Polynomial.C (r j))).derivative =
          ∑ j ∈ S, ∏ k ∈ S.erase j, (Polynomial.X - Polynomial.C (r k)) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih =>
          rw [Finset.prod_insert hx, Polynomial.derivative_mul, Polynomial.derivative_sub,
            Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, ih,
            Finset.mul_sum, Finset.sum_insert hx, Finset.erase_insert hx]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j ≠ x := fun h => hx (h ▸ hj)
          rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [hx])]
      have hder_eq : p.derivative = Polynomial.C (p.coeff d) *
          ∑ j : Fin d, ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (r k)) := by
        conv_lhs => rw [hpoly_eq]
        rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, hder_prod]
      rw [hder_eq, Polynomial.eval_mul, Polynomial.eval_C]
      change p.coeff d * Polynomial.evalRingHom y _ = _
      rw [map_sum, hr_prod y, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hne_j : y - r j ≠ 0 := by
        intro h0; have : y = r j := sub_eq_zero.mp h0
        rw [this] at hpy; exact hpy (hr_root j)
      change Polynomial.evalRingHom y (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (r k))) =
        (∏ k : Fin d, (y - r k)) * (y - r j)⁻¹
      have hsplit : (∏ k : Fin d, (y - r k)) = (y - r j) * ∏ k ∈ Finset.univ.erase j, (y - r k) :=
        (Finset.mul_prod_erase Finset.univ (fun k => y - r k) (Finset.mem_univ j)).symm
      rw [hsplit]
      simp only [map_prod, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      field_simp
    -- From `q.eval y = 0`, obtain `(y - w)⁻¹ = (1 / (N + 1)) * ∑ j : Fin d, (y - r j)⁻¹`!
    have hqe : ((N + 1 : ℕ) : ℂ) * p.eval y + (w - y) * p.derivative.eval y = 0 := by
      simpa [q] using hqy
    rw [hderiv] at hqe
    have hsum_eq : ((N + 1 : ℕ) : ℂ) + (w - y) * ∑ j : Fin d, (y - r j)⁻¹ = 0 := by
      have : p.eval y * (((N + 1 : ℕ) : ℂ) + (w - y) * ∑ j : Fin d, (y - r j)⁻¹) = 0 := by
        linear_combination hqe
      exact (mul_eq_zero.mp this).resolve_left hpy
    have hyw_ne : y - w ≠ 0 := by
      intro h0
      have hwy : w - y = 0 := by linear_combination -h0
      rw [hwy, zero_mul, add_zero] at hsum_eq
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N) hsum_eq
    have havg : (y - w)⁻¹ = (∑ j : Fin d, (y - r j)⁻¹) / ((N + 1 : ℕ) : ℂ) := by
      have hNne : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
      rw [eq_div_iff hNne, inv_mul_eq_iff_eq_mul₀ hyw_ne]
      linear_combination hsum_eq
    -- Every `(y - r j)⁻¹` lies in the closed disk `D = closedBall (-i / (2 y.im), 1 / (2 y.im))`,
    -- and `0 ∈ D`! By convexity (triangle inequality), `(y - w)⁻¹ ∈ D`, so `y.im ≤ (y - w).im`,
    -- contradicting `0 < w.im`!
    let c : ℂ := Complex.I / ((2 * y.im : ℝ) : ℂ)
    have hrad : ∀ j : Fin d, ‖(y - r j)⁻¹ + c‖ ≤ 1 / (2 * y.im) := fun j => by
      have hne_j : y - r j ≠ 0 := by
        intro h0; rw [sub_eq_zero.mp h0] at hpy; exact hpy (hr_root j)
      have hrim : (r j).im ≤ 0 := by
        by_contra hgt; push Not at hgt; exact hno (r j) hgt (hr_root j)
      exact (disk_im_ge_iff hy hne_j).mp (by simp only [Complex.sub_im]; linarith)
    have hc_norm : ‖c‖ = 1 / (2 * y.im) := by
      dsimp only [c]
      rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have havg_disk : ‖(y - w)⁻¹ + c‖ ≤ 1 / (2 * y.im) := by
      have hNpos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
      have hrew : (y - w)⁻¹ + c =
          ((∑ j : Fin d, ((y - r j)⁻¹ + c)) + ((N + 1 - d : ℕ) : ℂ) * c) / ((N + 1 : ℕ) : ℂ) := by
        rw [havg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have hNne : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
        have hadd : ((d : ℕ) : ℂ) + ((N + 1 - d : ℕ) : ℂ) = ((N + 1 : ℕ) : ℂ) := by
          norm_cast; omega
        field_simp
        linear_combination -c * hadd
      rw [hrew, norm_div, Complex.norm_natCast]
      rw [div_le_iff₀ hNpos]
      calc ‖(∑ j : Fin d, ((y - r j)⁻¹ + c)) + ((N + 1 - d : ℕ) : ℂ) * c‖
          ≤ ‖∑ j : Fin d, ((y - r j)⁻¹ + c)‖ + ‖((N + 1 - d : ℕ) : ℂ) * c‖ := norm_add_le _ _
        _ ≤ (∑ j : Fin d, ‖(y - r j)⁻¹ + c‖) + ((N + 1 - d : ℕ) : ℝ) * ‖c‖ := by
          gcongr
          · exact norm_sum_le _ _
          · rw [norm_mul, Complex.norm_natCast]
        _ ≤ (∑ _j : Fin d, (1 / (2 * y.im))) + ((N + 1 - d : ℕ) : ℝ) * (1 / (2 * y.im)) := by
          rw [hc_norm]
          exact add_le_add (Finset.sum_le_sum fun j _ => hrad j) le_rfl
        _ = (1 / (2 * y.im)) * ((N + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hadd : (d : ℝ) + ((N + 1 - d : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) := by
            norm_cast; omega
          linear_combination (1 / (2 * y.im)) * hadd
    have hyw_im := (disk_im_ge_iff hy hyw_ne).mpr havg_disk
    simp only [Complex.sub_im] at hyw_im
    linarith

/-- The `N`-variable symmetric polarization of a degree-`≤ N` univariate polynomial `p`:
`polarize N p w = ∑ k ∈ range (N + 1), p.coeff k * (∑ W ∈ univ.powersetCard k, ∏ j ∈ W, w j) / C(N, k)`. -/
noncomputable def polarize (N : ℕ) (p : Polynomial ℂ) (w : Fin N → ℂ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1),
    p.coeff k * (∑ W ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∏ j ∈ W, w j) /
      ((Nat.choose N k : ℕ) : ℂ)

/-- **Grace–Walsh–Szegő Theorem on `ℍ`**:
If `p : Polynomial ℂ` has `p.natDegree ≤ N` and no roots in `ℍ`, then `polarize N p w ≠ 0`
for all `w : Fin N → ℂ` with `∀ j, 0 < (w j).im`. -/
theorem grace_walsh_szego_uhp : ∀ (N : ℕ) (p : Polynomial ℂ) (_hdeg : p.natDegree ≤ N)
    (_hno : ∀ y : ℂ, 0 < y.im → p.eval y ≠ 0) (w : Fin N → ℂ) (_hw : ∀ j, 0 < (w j).im),
    polarize N p w ≠ 0
  | 0, p, hdeg, hno, w, _ => by
    unfold polarize
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Finset.powersetCard_zero,
      Finset.prod_empty, mul_one, Nat.choose_zero_right, Nat.cast_one, div_one]
    have hconst : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hdeg
    have hne := hno Complex.I (by simp)
    rw [hconst, Polynomial.eval_C] at hne
    exact hne
  | N + 1, p, hdeg, hno, w, hw => by
    let q : Polynomial ℂ := Polynomial.C ((N + 1 : ℕ) : ℂ) * p +
      (Polynomial.C (w 0) - Polynomial.X) * p.derivative
    obtain ⟨hq_deg, hq_no⟩ := walsh_one_step hdeg hno (hw 0)
    have ih := grace_walsh_szego_uhp N q hq_deg hq_no (fun j => w j.succ) (fun j => hw j.succ)
    -- Show `polarize (N + 1) p w = polarize N q (fun j => w j.succ) / (N + 1)`!
    have hrel : polarize (N + 1) p w =
        polarize N q (fun j => w j.succ) / ((N + 1 : ℕ) : ℂ) := by
      -- Express `q.coeff k = ((N + 1 - k : ℕ) : ℂ) * p.coeff k + ((k + 1 : ℕ) : ℂ) * w 0 * p.coeff (k + 1)`
      have hq_coeff : ∀ k ≤ N, q.coeff k =
          ((N + 1 - k : ℕ) : ℂ) * p.coeff k + ((k + 1 : ℕ) : ℂ) * w 0 * p.coeff (k + 1) := by
        intro k hk
        have h1 : q.coeff k = ((N + 1 : ℕ) : ℂ) * p.coeff k +
            w 0 * p.derivative.coeff k - (Polynomial.X * p.derivative).coeff k := by
          simp only [q, Polynomial.coeff_add, Polynomial.coeff_C_mul, sub_mul, Polynomial.coeff_sub]
          ring
        rw [h1, Polynomial.coeff_derivative]
        have hXk : (Polynomial.X * p.derivative).coeff k = ((k : ℕ) : ℂ) * p.coeff k := by
          rcases k with _ | k
          · simp
          · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring
        rw [hXk]
        have hsub : ((N + 1 : ℕ) : ℂ) - ((k : ℕ) : ℂ) = ((N + 1 - k : ℕ) : ℂ) := by
          rw [Nat.cast_sub (by omega)]
        rw [← hsub]
        push_cast
        ring
      -- Split `e_k(w 0, w 1, ..., w N) = e_k(w 1, ..., w N) + w 0 * e_{k-1}(w 1, ..., w N)`!
      let e (k : ℕ) : ℂ := ∑ W ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∏ j ∈ W, w j.succ
      have he_split : ∀ k,
          (∑ W ∈ (Finset.univ : Finset (Fin (N + 1))).powersetCard k, ∏ j ∈ W, w j) =
          e k + (if k = 0 then 0 else w 0 * e (k - 1)) := by
        intro k
        rw [← Finset.sum_filter_add_sum_filter_not _ (fun W => (0 : Fin (N + 1)) ∉ W)]
        congr 1
        · -- `0 ∉ W`: bijection `W' ↦ W'.image Fin.succ`
          refine (Finset.sum_bij (fun W' _ => W'.image Fin.succ) ?_ ?_ ?_ ?_).symm
          · intro W' hW'
            have hc := (Finset.mem_powersetCard.mp hW').2
            refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
            · rw [Finset.card_image_of_injective _ (Fin.succ_injective N), hc]
            · simp [Fin.succ_ne_zero]
          · intro W₁ _ W₂ _ h; exact Finset.image_injective (Fin.succ_injective N) h
          · intro W hW
            obtain ⟨hWc, h0not⟩ := Finset.mem_filter.mp hW
            let W' : Finset (Fin N) := Finset.univ.filter fun j => j.succ ∈ W
            have himg : W'.image Fin.succ = W := by
              ext x; simp only [Finset.mem_image, W', Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨j, hj, rfl⟩; exact hj
              · intro hx
                refine Fin.cases (fun h0 => absurd h0 h0not) (fun j hj => ⟨j, hj, rfl⟩) x hx
            refine ⟨W', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, himg⟩
            have := congrArg Finset.card himg
            rw [Finset.card_image_of_injective _ (Fin.succ_injective N),
              (Finset.mem_powersetCard.mp hWc).2] at this
            exact this
          · intro W' _
            rw [Finset.prod_image (fun _ _ _ _ h => Fin.succ_injective N h)]
        · -- `0 ∈ W`
          simp only [not_not]
          rcases k with _ | k
          · simp only [↓reduceIte, Finset.powersetCard_zero]
            apply Finset.sum_eq_zero; intro W hW
            obtain ⟨hW0, h0in⟩ := Finset.mem_filter.mp hW
            rw [Finset.mem_singleton.mp hW0] at h0in
            exact absurd h0in (Finset.notMem_empty _)
          · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            dsimp only [e]
            rw [Finset.mul_sum]
            refine (Finset.sum_bij (fun W' _ => insert 0 (W'.image Fin.succ)) ?_ ?_ ?_ ?_).symm
            · intro W' hW'
              have hc := (Finset.mem_powersetCard.mp hW').2
              have h0not : (0 : Fin (N + 1)) ∉ W'.image Fin.succ := by simp [Fin.succ_ne_zero]
              refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
                Finset.mem_insert_self _ _⟩
              rw [Finset.card_insert_of_notMem h0not,
                Finset.card_image_of_injective _ (Fin.succ_injective N), hc]
            · intro W₁ _ W₂ _ h
              have h0not₁ : (0 : Fin (N + 1)) ∉ W₁.image Fin.succ := by simp [Fin.succ_ne_zero]
              have h0not₂ : (0 : Fin (N + 1)) ∉ W₂.image Fin.succ := by simp [Fin.succ_ne_zero]
              have he := congrArg (fun S => S.erase 0) h
              rw [Finset.erase_insert h0not₁, Finset.erase_insert h0not₂] at he
              exact Finset.image_injective (Fin.succ_injective N) he
            · intro W hW
              obtain ⟨hWc, h0in⟩ := Finset.mem_filter.mp hW
              let W' : Finset (Fin N) := Finset.univ.filter fun j => j.succ ∈ W
              have hins : insert 0 (W'.image Fin.succ) = W := by
                ext x; simp only [Finset.mem_insert, Finset.mem_image, W',
                  Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro (rfl | ⟨j, hj, rfl⟩); exact h0in; exact hj
                · intro hx; refine Fin.cases (fun _ => Or.inl rfl) (fun j hj => Or.inr ⟨j, hj, rfl⟩) x hx
              refine ⟨W', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hins⟩
              have h0not : (0 : Fin (N + 1)) ∉ W'.image Fin.succ := by simp [Fin.succ_ne_zero]
              have := congrArg Finset.card hins
              rw [Finset.card_insert_of_notMem h0not,
                Finset.card_image_of_injective _ (Fin.succ_injective N),
                (Finset.mem_powersetCard.mp hWc).2] at this
              omega
            · intro W' _
              have h0not : (0 : Fin (N + 1)) ∉ W'.image Fin.succ := by simp [Fin.succ_ne_zero]
              rw [Finset.prod_insert h0not,
                Finset.prod_image (fun _ _ _ _ h => Fin.succ_injective N h)]
      -- Now match terms of `polarize (N + 1) p w` and `polarize N q (fun j => w j.succ) / (N + 1)`!
      unfold polarize
      rw [Finset.sum_div]
      have hterm1 : ∑ k ∈ Finset.range (N + 2),
          p.coeff k * (e k + (if k = 0 then 0 else w 0 * e (k - 1))) / ((Nat.choose (N + 1) k : ℕ) : ℂ) =
          (∑ k ∈ Finset.range (N + 1), p.coeff k * e k / ((Nat.choose (N + 1) k : ℕ) : ℂ)) +
          (∑ k ∈ Finset.range (N + 1), p.coeff (k + 1) * (w 0 * e k) / ((Nat.choose (N + 1) (k + 1) : ℕ) : ℂ)) := by
        have hsplit : ∀ k, p.coeff k * (e k + (if k = 0 then 0 else w 0 * e (k - 1))) / ((Nat.choose (N + 1) k : ℕ) : ℂ) =
            p.coeff k * e k / ((Nat.choose (N + 1) k : ℕ) : ℂ) +
            (if k = 0 then 0 else p.coeff k * (w 0 * e (k - 1)) / ((Nat.choose (N + 1) k : ℕ) : ℂ)) := fun k => by
          split_ifs <;> ring
        simp_rw [hsplit, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_range_succ]
          have heN : e (N + 1) = 0 := by
            dsimp only [e]
            rw [Finset.powersetCard_eq_empty.mpr (by simp)]
            simp
          rw [heN, mul_zero, zero_div, add_zero]
        · rw [Finset.sum_range_succ']
          simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      simp_rw [he_split]
      rw [hterm1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [hq_coeff k hkN]
      -- Combinatorial identities:
      -- `(N + 1) * C(N, k) = (N + 1 - k) * C(N + 1, k)` and `(N + 1) * C(N, k) = (k + 1) * C(N + 1, k + 1)`!
      have hid1 : ((N + 1 : ℕ) : ℂ) * ((Nat.choose N k : ℕ) : ℂ) =
          ((N + 1 - k : ℕ) : ℂ) * ((Nat.choose (N + 1) k : ℕ) : ℂ) := by
        norm_cast
        have hsym1 := Nat.choose_symm hkN
        have hsym2 := Nat.choose_symm (show k ≤ N + 1 by omega)
        have h1 := Nat.add_one_mul_choose_eq N (N - k)
        have h2 : N - k + 1 = N + 1 - k := by omega
        rw [h2, hsym1, hsym2] at h1
        linarith
      have hid2 : ((N + 1 : ℕ) : ℂ) * ((Nat.choose N k : ℕ) : ℂ) =
          ((k + 1 : ℕ) : ℂ) * ((Nat.choose (N + 1) (k + 1) : ℕ) : ℂ) := by
        norm_cast
        have h := Nat.add_one_mul_choose_eq N k
        linarith
      have hc1 : ((Nat.choose (N + 1) k : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hc2 : ((Nat.choose (N + 1) (k + 1) : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hc0 : ((Nat.choose N k : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hkN).ne'
      have hNne : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
      have hpart1 : p.coeff k * e k / ((Nat.choose (N + 1) k : ℕ) : ℂ) =
          ((N + 1 - k : ℕ) : ℂ) * p.coeff k * e k / ((Nat.choose N k : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ) := by
        field_simp
        linear_combination p.coeff k * e k * hid1
      have hpart2 : p.coeff (k + 1) * (w 0 * e k) / ((Nat.choose (N + 1) (k + 1) : ℕ) : ℂ) =
          ((k + 1 : ℕ) : ℂ) * w 0 * p.coeff (k + 1) * e k / ((Nat.choose N k : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ) := by
        field_simp
        linear_combination p.coeff (k + 1) * w 0 * e k * hid2
      rw [hpart1, hpart2]
      dsimp only [e]
      ring
    rw [hrel]
    exact div_ne_zero ih (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N))

/-! ### Part 3: Borcea–Brändén–Liggett Theorem 4.2 (`symHomog_isHomogeneousSR`) -/

/-- **BBL Symmetric Homogenization** of a general (non-homogeneous) Boolean measure
`μ : (Fin N → Bool) → ℝ` as a homogeneous degree-`N` subset measure on `Fin (N + N)`. -/
noncomputable def symHomog {N : ℕ} (μ : (Fin N → Bool) → ℝ) (T : Finset (Fin (N + N))) : ℝ :=
  let S : Finset (Fin N) := Finset.univ.filter fun i => Fin.castAdd N i ∈ T
  μ (boolOfFinset S) / (Nat.choose N (N - S.card) : ℝ)

/-- **Borcea–Brändén–Liggett Theorem 4.2 (Symmetric Homogenization)**:
For EVERY general (non-homogeneous) Strongly Rayleigh measure `μ` on `{0, 1}^N`,
its symmetric homogenization `symHomog μ` on `Fin (N + N)` is `IsHomogeneousSR N (symHomog μ)`! -/
theorem symHomog_isHomogeneousSR {N : ℕ} {μ : (Fin N → Bool) → ℝ}
    (hSR : IsStronglyRayleigh N μ) :
    IsHomogeneousSR N (symHomog μ) := by
  refine ⟨fun T _ => div_nonneg (hSR.1 _) (by positivity), fun z hz => ?_⟩
  let zL : Fin N → ℂ := fun i => z (Fin.castAdd N i)
  let zR : Fin N → ℂ := fun j => z (Fin.natAdd N j)
  -- Express `srPoly N (symHomog μ) z` as `polarize N p zR` where `p(y) = homogPoly N μ zL y`!
  let p : Polynomial ℂ :=
    ∑ ω : Fin N → Bool,
      Polynomial.C ((μ ω : ℂ) * ∏ i ∈ supportOfBool ω, zL i) *
        Polynomial.X ^ (N - (supportOfBool ω).card)
  have hp_deg : p.natDegree ≤ N := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun ω _ => ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)
  have hp_eval : ∀ y : ℂ, p.eval y = homogPoly N μ zL y := fun y => by
    unfold p homogPoly
    change Polynomial.evalRingHom y _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hcard : (supportOfBool ω).card ≤ N := by
      calc (supportOfBool ω).card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
        _ = N := Fintype.card_fin N
    simp only [hcard, ↓reduceIte, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hp_no : ∀ y : ℂ, 0 < y.im → p.eval y ≠ 0 := fun y hy => by
    rw [hp_eval y]
    exact homogPoly_ne_zero_uhp hSR zL (fun i => hz _) y hy
  have hpol_ne : polarize N p zR ≠ 0 :=
    grace_walsh_szego_uhp N p hp_deg hp_no zR (fun j => hz _)
  -- Now prove `srPoly N (symHomog μ) z = polarize N p zR`!
  have hsr_eq : srPoly N (symHomog μ) z = polarize N p zR := by
    unfold srPoly polarize
    -- Expand `p.coeff k = ∑_{ω : N - |ω| = k} μ ω * ∏_{i ∈ supp ω} zL i`
    have hp_coeff : ∀ k, p.coeff k =
        ∑ ω : Fin N → Bool, if N - (supportOfBool ω).card = k then
          (μ ω : ℂ) * ∏ i ∈ supportOfBool ω, zL i else 0 := fun k => by
      unfold p
      change Polynomial.lcoeff ℂ k _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      change (Polynomial.C ((μ ω : ℂ) * ∏ i ∈ supportOfBool ω, zL i) *
        Polynomial.X ^ (N - (supportOfBool ω).card)).coeff k = _
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h : k = N - (supportOfBool ω).card
      · subst h; simp
      · have h' : N - (supportOfBool ω).card ≠ k := Ne.symm h
        simp [h, h']
    simp_rw [hp_coeff]
    -- Rewrite RHS as a sum over `(ω, W)` with `|W| = N - |ω|`, matching `T ∈ univ.powersetCard N`!
    have hrhs :
        (∑ k ∈ Finset.range (N + 1),
          (∑ ω : Fin N → Bool, if N - (supportOfBool ω).card = k then
            (μ ω : ℂ) * ∏ i ∈ supportOfBool ω, zL i else 0) *
          (∑ W ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∏ j ∈ W, zR j) /
            ((Nat.choose N k : ℕ) : ℂ)) =
        ∑ S : Finset (Fin N), ∑ W ∈ (Finset.univ : Finset (Fin N)).powersetCard (N - S.card),
          ((μ (boolOfFinset S) : ℂ) / ((Nat.choose N (N - S.card) : ℕ) : ℂ)) *
            ((∏ i ∈ S, zL i) * (∏ j ∈ W, zR j)) := by
      have h1 : ∀ k ∈ Finset.range (N + 1),
          (∑ ω : Fin N → Bool, if N - (supportOfBool ω).card = k then
            (μ ω : ℂ) * ∏ i ∈ supportOfBool ω, zL i else 0) *
          (∑ W ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∏ j ∈ W, zR j) /
            ((Nat.choose N k : ℕ) : ℂ) =
          ∑ ω : Fin N → Bool, if N - (supportOfBool ω).card = k then
            ∑ W ∈ (Finset.univ : Finset (Fin N)).powersetCard (N - (supportOfBool ω).card),
              ((μ ω : ℂ) / ((Nat.choose N (N - (supportOfBool ω).card) : ℕ) : ℂ)) *
                ((∏ i ∈ supportOfBool ω, zL i) * (∏ j ∈ W, zR j))
          else 0 := fun k _ => by
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun ω _ => ?_
        split_ifs with hk
        · subst hk
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun W _ => by ring
        · simp
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∀ ω : Fin N → Bool,
          (∑ k ∈ Finset.range (N + 1),
            if N - (supportOfBool ω).card = k then
              ∑ W ∈ (Finset.univ : Finset (Fin N)).powersetCard (N - (supportOfBool ω).card),
                ((μ ω : ℂ) / ((Nat.choose N (N - (supportOfBool ω).card) : ℕ) : ℂ)) *
                  ((∏ i ∈ supportOfBool ω, zL i) * (∏ j ∈ W, zR j))
            else 0) =
          ∑ W ∈ (Finset.univ : Finset (Fin N)).powersetCard (N - (supportOfBool ω).card),
            ((μ ω : ℂ) / ((Nat.choose N (N - (supportOfBool ω).card) : ℕ) : ℂ)) *
              ((∏ i ∈ supportOfBool ω, zL i) * (∏ j ∈ W, zR j)) := fun ω => by
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_range, show N - (supportOfBool ω).card < N + 1 by omega, ↓reduceIte]
      simp_rw [h2]
      exact Fintype.sum_equiv (boolEquivFinset N) _ _ fun ω => by
        simp [boolEquivFinset, boolOfFinset_supportOfBool]
    rw [hrhs]
    trans (∑ q ∈ (Finset.univ : Finset (Finset (Fin N))).sigma
        (fun S => (Finset.univ : Finset (Fin N)).powersetCard (N - S.card)),
        ((μ (boolOfFinset q.1) : ℂ) / ((Nat.choose N (N - q.1.card) : ℕ) : ℂ)) *
          ((∏ i ∈ q.1, zL i) * (∏ j ∈ q.2, zR j)))
    swap
    · exact Finset.sum_sigma _ _ _
    -- Bijection between `T ∈ univ.powersetCard N` and `Σ S : Finset (Fin N), univ.powersetCard (N - S.card)`!
    refine Finset.sum_bij (fun T _ =>
      ⟨Finset.univ.filter fun i => Fin.castAdd N i ∈ T,
       Finset.univ.filter fun j => Fin.natAdd N j ∈ T⟩) ?_ ?_ ?_ ?_
    · intro T hT
      have hcard := (Finset.mem_powersetCard.mp hT).2
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩
      let L : Finset (Fin (N + N)) := T.filter fun x => x.val < N
      let R : Finset (Fin (N + N)) := T.filter fun x => ¬ x.val < N
      have hLR : L.card + R.card = T.card := Finset.card_filter_add_card_filter_not _
      have hL : (Finset.univ.filter fun i : Fin N => Fin.castAdd N i ∈ T).card = L.card := by
        refine Finset.card_bij (fun i _ => Fin.castAdd N i) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
        · intro i₁ _ i₂ _ h; exact Fin.castAdd_injective N N h
        · intro x hx
          obtain ⟨hxT, hxlt⟩ := Finset.mem_filter.mp hx
          exact ⟨⟨x.val, hxlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hxT⟩, by ext; rfl⟩
      have hR : (Finset.univ.filter fun j : Fin N => Fin.natAdd N j ∈ T).card = R.card := by
        refine Finset.card_bij (fun j _ => Fin.natAdd N j) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, by simp⟩
        · intro j₁ _ j₂ _ h; exact Fin.natAdd_injective N N h
        · intro x hx
          obtain ⟨hxT, hxnlt⟩ := Finset.mem_filter.mp hx
          have hlt : x.val - N < N := by omega
          exact ⟨⟨x.val - N, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            convert hxT using 1; ext; dsimp; omega⟩, by ext; dsimp; omega⟩
      dsimp only
      omega
    · intro T₁ _ T₂ _ h
      have h1 : (Finset.univ.filter fun i : Fin N => Fin.castAdd N i ∈ T₁) =
          (Finset.univ.filter fun i : Fin N => Fin.castAdd N i ∈ T₂) := congrArg Sigma.fst h
      have h2 : (Finset.univ.filter fun j : Fin N => Fin.natAdd N j ∈ T₁) =
          (Finset.univ.filter fun j : Fin N => Fin.natAdd N j ∈ T₂) := by
        simpa using congrArg Sigma.snd h
      ext x
      refine Fin.addCases (fun i => ?_) (fun j => ?_) x
      · have := Finset.ext_iff.mp h1 i; simpa using this
      · have := Finset.ext_iff.mp h2 j; simpa using this
    · intro p hp
      obtain ⟨_, hWp⟩ := Finset.mem_sigma.mp hp
      have hWcard := (Finset.mem_powersetCard.mp hWp).2
      let T : Finset (Fin (N + N)) :=
        p.1.image (Fin.castAdd N) ∪ p.2.image (Fin.natAdd N)
      have hdisj : Disjoint (p.1.image (Fin.castAdd N)) (p.2.image (Fin.natAdd N)) := by
        refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx2
        have := congrArg Fin.val hj; simp at this; omega
      have hS_le : p.1.card ≤ N := by
        calc p.1.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
          _ = N := Fintype.card_fin N
      refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (Fin.castAdd_injective N N),
          Finset.card_image_of_injective _ (Fin.natAdd_injective N N), hWcard]
        omega
      · have hfst : (Finset.univ.filter fun i : Fin N => Fin.castAdd N i ∈ T) = p.1 := by
          ext x
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro (⟨i, hi, heq⟩ | ⟨j, _, heq⟩)
            · rwa [← Fin.castAdd_injective N N heq]
            · have := congrArg Fin.val heq; simp at this; omega
          · intro hx; exact Or.inl ⟨x, hx, rfl⟩
        have hsnd : (Finset.univ.filter fun j : Fin N => Fin.natAdd N j ∈ T) = p.2 := by
          ext x
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro (⟨i, _, heq⟩ | ⟨j, hj, heq⟩)
            · have := congrArg Fin.val heq; simp at this; omega
            · rwa [← Fin.natAdd_injective N N heq]
          · intro hx; exact Or.inr ⟨x, hx, rfl⟩
        exact Sigma.ext hfst (heq_of_eq hsnd)
    · intro T _
      dsimp only [symHomog, zL, zR]
      push_cast
      congr 1
      let TL := (Finset.univ.filter fun i : Fin N => Fin.castAdd N i ∈ T).image (Fin.castAdd N)
      let TR := (Finset.univ.filter fun j : Fin N => Fin.natAdd N j ∈ T).image (Fin.natAdd N)
      have hT_eq : T = TL ∪ TR := by
        ext x; simp only [TL, TR, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        refine Fin.addCases (fun i => ?_) (fun j => ?_) x
        · constructor
          · intro hi; exact Or.inl ⟨i, hi, rfl⟩
          · rintro (⟨i', hi', heq⟩ | ⟨j', _, heq⟩)
            · rwa [← Fin.castAdd_injective N N heq]
            · have := congrArg Fin.val heq; simp at this; omega
        · constructor
          · intro hj; exact Or.inr ⟨j, hj, rfl⟩
          · rintro (⟨i', _, heq⟩ | ⟨j', hj', heq⟩)
            · have := congrArg Fin.val heq; simp at this; omega
            · rwa [← Fin.natAdd_injective N N heq]
      have hdisj : Disjoint TL TR := by
        refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx2
        have := congrArg Fin.val hj; simp at this; omega
      conv_lhs => rw [hT_eq]
      rw [Finset.prod_union hdisj,
        Finset.prod_image (fun _ _ _ _ h => Fin.castAdd_injective N N h),
        Finset.prod_image (fun _ _ _ _ h => Fin.natAdd_injective N N h)]
  rw [hsr_eq]
  exact hpol_ne

/-! ### Part 4: Lifting Homogeneous SR Theorems to ALL General Non-Homogeneous SR Measures -/

/-- Projection of a subset `T : Finset (Fin (N + N))` onto the original coordinates `Fin N`. -/
def leftProj {N : ℕ} (T : Finset (Fin (N + N))) : Finset (Fin N) :=
  Finset.univ.filter fun i => Fin.castAdd N i ∈ T

lemma leftProj_image_castAdd {N : ℕ} (S : Finset (Fin N)) :
    leftProj (S.image (Fin.castAdd N)) = S := by
  ext i
  simp only [leftProj, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, heq⟩; rwa [← Fin.castAdd_injective N N heq]
  · intro hi; exact ⟨i, hi, rfl⟩

lemma leftProj_inter_image_castAdd {N : ℕ} (T : Finset (Fin (N + N))) (A : Finset (Fin N)) :
    (T ∩ A.image (Fin.castAdd N)).card = (leftProj T ∩ A).card := by
  refine Finset.card_bij (fun x hx => ⟨x.val, by
    obtain ⟨_, hxA⟩ := Finset.mem_inter.mp hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
    exact i.isLt⟩) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxT, hxA⟩ := Finset.mem_inter.mp hx
    obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp hxA
    refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hxT⟩, ?_⟩
    simpa using hiA
  · intro x _ y _ h
    exact Fin.ext (congrArg (Fin.val (n := N)) h)
  · intro i hi
    obtain ⟨hiT, hiA⟩ := Finset.mem_inter.mp hi
    have hiT' : Fin.castAdd N i ∈ T := (Finset.mem_filter.mp hiT).2
    refine ⟨Fin.castAdd N i, Finset.mem_inter.mpr ⟨hiT', Finset.mem_image_of_mem _ hiA⟩, by ext; rfl⟩

/-- **Universal Marginalization Lemma for `symHomog`**:
Summing `symHomog μ T * Φ (leftProj T)` over `T ∈ univ.powersetCard N` recovers
`∑ ω : Fin N → Bool, μ ω * Φ (supportOfBool ω)` identically! -/
lemma sum_symHomog_left {N : ℕ} (μ : (Fin N → Bool) → ℝ) (Φ : Finset (Fin N) → ℝ) :
    (∑ T ∈ (Finset.univ : Finset (Fin (N + N))).powersetCard N,
      symHomog μ T * Φ (leftProj T)) =
    ∑ ω : Fin N → Bool, μ ω * Φ (supportOfBool ω) := by
  trans (∑ q ∈ (Finset.univ : Finset (Finset (Fin N))).sigma
      (fun S => (Finset.univ : Finset (Fin N)).powersetCard (N - S.card)),
      (μ (boolOfFinset q.1) / (Nat.choose N (N - q.1.card) : ℝ)) * Φ q.1)
  · refine Finset.sum_bij (fun T _ =>
      ⟨leftProj T, Finset.univ.filter fun j => Fin.natAdd N j ∈ T⟩) ?_ ?_ ?_ ?_
    · intro T hT
      have hcard := (Finset.mem_powersetCard.mp hT).2
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩
      let L : Finset (Fin (N + N)) := T.filter fun x => x.val < N
      let R : Finset (Fin (N + N)) := T.filter fun x => ¬ x.val < N
      have hLR : L.card + R.card = T.card := Finset.card_filter_add_card_filter_not _
      have hL : (leftProj T).card = L.card := by
        refine Finset.card_bij (fun i _ => Fin.castAdd N i) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
        · intro i₁ _ i₂ _ h; exact Fin.castAdd_injective N N h
        · intro x hx
          obtain ⟨hxT, hxlt⟩ := Finset.mem_filter.mp hx
          exact ⟨⟨x.val, hxlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hxT⟩, by ext; rfl⟩
      have hR : (Finset.univ.filter fun j : Fin N => Fin.natAdd N j ∈ T).card = R.card := by
        refine Finset.card_bij (fun j _ => Fin.natAdd N j) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, by simp⟩
        · intro j₁ _ j₂ _ h; exact Fin.natAdd_injective N N h
        · intro x hx
          obtain ⟨hxT, hxnlt⟩ := Finset.mem_filter.mp hx
          have hlt : x.val - N < N := by omega
          exact ⟨⟨x.val - N, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            convert hxT using 1; ext; dsimp; omega⟩, by ext; dsimp; omega⟩
      dsimp only
      omega
    · intro T₁ _ T₂ _ h
      have h1 : leftProj T₁ = leftProj T₂ := congrArg Sigma.fst h
      have h2 : (Finset.univ.filter fun j : Fin N => Fin.natAdd N j ∈ T₁) =
          (Finset.univ.filter fun j : Fin N => Fin.natAdd N j ∈ T₂) := by
        simpa using congrArg Sigma.snd h
      ext x
      refine Fin.addCases (fun i => ?_) (fun j => ?_) x
      · have := Finset.ext_iff.mp h1 i; simpa [leftProj] using this
      · have := Finset.ext_iff.mp h2 j; simpa using this
    · intro p hp
      obtain ⟨_, hWp⟩ := Finset.mem_sigma.mp hp
      have hWcard := (Finset.mem_powersetCard.mp hWp).2
      let T : Finset (Fin (N + N)) :=
        p.1.image (Fin.castAdd N) ∪ p.2.image (Fin.natAdd N)
      have hdisj : Disjoint (p.1.image (Fin.castAdd N)) (p.2.image (Fin.natAdd N)) := by
        refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx2
        have := congrArg Fin.val hj; simp at this; omega
      have hS_le : p.1.card ≤ N := by
        calc p.1.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
          _ = N := Fintype.card_fin N
      refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (Fin.castAdd_injective N N),
          Finset.card_image_of_injective _ (Fin.natAdd_injective N N), hWcard]
        omega
      · have hfst : leftProj T = p.1 := by
          ext x
          simp only [leftProj, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro (⟨i, hi, heq⟩ | ⟨j, _, heq⟩)
            · rwa [← Fin.castAdd_injective N N heq]
            · have := congrArg Fin.val heq; simp at this; omega
          · intro hx; exact Or.inl ⟨x, hx, rfl⟩
        have hsnd : (Finset.univ.filter fun j : Fin N => Fin.natAdd N j ∈ T) = p.2 := by
          ext x
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro (⟨i, _, heq⟩ | ⟨j, hj, heq⟩)
            · have := congrArg Fin.val heq; simp at this; omega
            · rwa [← Fin.natAdd_injective N N heq]
          · intro hx; exact Or.inr ⟨x, hx, rfl⟩
        exact Sigma.ext hfst (heq_of_eq hsnd)
    · intro T _
      rfl
  · trans (∑ S : Finset (Fin N),
        ∑ _W ∈ (Finset.univ : Finset (Fin N)).powersetCard (N - S.card),
          μ (boolOfFinset S) / (Nat.choose N (N - S.card) : ℝ) * Φ S)
    · exact Finset.sum_sigma _ _ _
    trans (∑ S : Finset (Fin N), μ (boolOfFinset S) * Φ S)
    · refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hpos : (Nat.choose N (N - S.card) : ℝ) ≠ 0 := by
        have hle : N - S.card ≤ N := Nat.sub_le N S.card
        exact Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
      field_simp
    · exact (Fintype.sum_equiv (boolEquivFinset N) _ _ fun ω => by
        simp [boolEquivFinset, boolOfFinset_supportOfBool]).symm

/-- **Lift 1 (`generalSR_pf2_full_NA`) — Full Negative Association on `[N] \ R` under ANY `PF₂`
Weight on `R` for EVERY General (Non-Homogeneous) Strongly Rayleigh Measure**:
For EVERY `IsStronglyRayleigh N μ`, EVERY subset `R`, EVERY `PF₂` weight `wr` on `|S ∩ R|`,
EVERY disjoint `I, J ⊆ univ \ R`, and EVERY increasing `f, g` depending only on `I` and `J`,
the `wr`-tilted measure on `univ \ R` satisfies `Z * E[f g] ≤ E[f] * E[g]`. -/
theorem generalSR_pf2_full_NA {N : ℕ} (μ : (Fin N → Bool) → ℝ)
    (hSR : IsStronglyRayleigh N μ)
    (R : Finset (Fin N))
    {wr : ℕ → ℝ} (hwr : IsPF2Seq wr)
    (I J : Finset (Fin N))
    (hIR : Disjoint I R) (hJR : Disjoint J R) (hIJ : Disjoint I J)
    (f g : Finset (Fin N) → ℝ)
    (hf : ∀ S₁ S₂, S₁ ⊆ Finset.univ \ R → S₂ ⊆ Finset.univ \ R →
      (∀ i ∈ I, i ∈ S₁ → i ∈ S₂) → f S₁ ≤ f S₂)
    (hg : ∀ S₁ S₂, S₁ ⊆ Finset.univ \ R → S₂ ⊆ Finset.univ \ R →
      (∀ j ∈ J, j ∈ S₁ → j ∈ S₂) → g S₁ ≤ g S₂) :
    let M : Finset (Fin N) := Finset.univ \ R
    let wω (ω : Fin N → Bool) : ℝ := μ ω * wr (supportOfBool ω ∩ R).card
    let Z : ℝ := ∑ ω : Fin N → Bool, wω ω
    Z * (∑ ω : Fin N → Bool, wω ω * f (supportOfBool ω ∩ M) * g (supportOfBool ω ∩ M)) ≤
    (∑ ω : Fin N → Bool, wω ω * f (supportOfBool ω ∩ M)) *
    (∑ ω : Fin N → Bool, wω ω * g (supportOfBool ω ∩ M)) := by
  intro M wω Z
  let R' : Finset (Fin (N + N)) := R.image (Fin.castAdd N)
  let I' : Finset (Fin (N + N)) := I.image (Fin.castAdd N)
  let J' : Finset (Fin (N + N)) := J.image (Fin.castAdd N)
  have hdisj_img : ∀ {A B : Finset (Fin N)}, Disjoint A B →
      Disjoint (A.image (Fin.castAdd N)) (B.image (Fin.castAdd N)) := fun hAB =>
    Finset.disjoint_left.mpr fun x hx1 hx2 => by
      obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨j, hjB, heq⟩ := Finset.mem_image.mp hx2
      exact Finset.disjoint_left.mp hAB hiA (Fin.castAdd_injective N N heq ▸ hjB)
  have hIR' : Disjoint I' R' := hdisj_img hIR
  have hJR' : Disjoint J' R' := hdisj_img hJR
  have hIJ' : Disjoint I' J' := hdisj_img hIJ
  let f' : Finset (Fin (N + N)) → ℝ := fun U => f (leftProj U)
  let g' : Finset (Fin (N + N)) → ℝ := fun U => g (leftProj U)
  have hsub_left : ∀ U : Finset (Fin (N + N)), U ⊆ Finset.univ \ R' → leftProj U ⊆ M := by
    intro U hU i hi
    have hiU : Fin.castAdd N i ∈ U := (Finset.mem_filter.mp hi).2
    have hnotR' : Fin.castAdd N i ∉ R' := (Finset.mem_sdiff.mp (hU hiU)).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hiR => hnotR' (Finset.mem_image_of_mem _ hiR)⟩
  have hf' : ∀ U₁ U₂, U₁ ⊆ Finset.univ \ R' → U₂ ⊆ Finset.univ \ R' →
      (∀ x ∈ I', x ∈ U₁ → x ∈ U₂) → f' U₁ ≤ f' U₂ := fun U₁ U₂ hU₁ hU₂ hmono => by
    refine hf (leftProj U₁) (leftProj U₂) (hsub_left U₁ hU₁) (hsub_left U₂ hU₂) fun i hiI hi1 => ?_
    have hi1' : Fin.castAdd N i ∈ U₁ := (Finset.mem_filter.mp hi1).2
    have hi2' : Fin.castAdd N i ∈ U₂ := hmono _ (Finset.mem_image_of_mem _ hiI) hi1'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi2'⟩
  have hg' : ∀ U₁ U₂, U₁ ⊆ Finset.univ \ R' → U₂ ⊆ Finset.univ \ R' →
      (∀ x ∈ J', x ∈ U₁ → x ∈ U₂) → g' U₁ ≤ g' U₂ := fun U₁ U₂ hU₁ hU₂ hmono => by
    refine hg (leftProj U₁) (leftProj U₂) (hsub_left U₁ hU₁) (hsub_left U₂ hU₂) fun j hjJ hj1 => ?_
    have hj1' : Fin.castAdd N j ∈ U₁ := (Finset.mem_filter.mp hj1).2
    have hj2' : Fin.castAdd N j ∈ U₂ := hmono _ (Finset.mem_image_of_mem _ hjJ) hj1'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj2'⟩
  have hna := stronglyRayleigh_pf2_full_NA (symHomog μ) (symHomog_isHomogeneousSR hSR)
    R' hwr I' J' hIR' hJR' hIJ' f' g' hf' hg'
  -- Notice `leftProj (T ∩ (univ \ R')) = leftProj T ∩ M` and `(T ∩ R').card = (leftProj T ∩ R).card`!
  have hproj_M : ∀ T : Finset (Fin (N + N)),
      leftProj (T ∩ (Finset.univ \ R')) = leftProj T ∩ M := fun T => by
    ext i
    simp only [leftProj, M, R', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
      Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨hiT, hnot⟩
      exact ⟨hiT, fun hiR => hnot ⟨i, hiR, rfl⟩⟩
    · rintro ⟨hiT, hnot⟩
      refine ⟨hiT, fun ⟨j, hjR, heq⟩ => hnot (Fin.castAdd_injective N N heq ▸ hjR)⟩
  have hZ : (∑ T ∈ (Finset.univ : Finset (Fin (N + N))).powersetCard N,
      symHomog μ T * wr (T ∩ R').card) = Z := by
    have h1 : ∀ T, symHomog μ T * wr (T ∩ R').card = symHomog μ T * wr (leftProj T ∩ R).card :=
      fun T => by rw [leftProj_inter_image_castAdd]
    simp_rw [h1]
    exact sum_symHomog_left μ (fun S => wr (S ∩ R).card)
  have hfg : (∑ T ∈ (Finset.univ : Finset (Fin (N + N))).powersetCard N,
      symHomog μ T * wr (T ∩ R').card * f' (T ∩ (Finset.univ \ R')) * g' (T ∩ (Finset.univ \ R'))) =
      ∑ ω : Fin N → Bool, wω ω * f (supportOfBool ω ∩ M) * g (supportOfBool ω ∩ M) := by
    have h1 : ∀ T, symHomog μ T * wr (T ∩ R').card * f' (T ∩ (Finset.univ \ R')) * g' (T ∩ (Finset.univ \ R')) =
        symHomog μ T * (wr (leftProj T ∩ R).card * f (leftProj T ∩ M) * g (leftProj T ∩ M)) := fun T => by
      dsimp only [f', g']; rw [leftProj_inter_image_castAdd, hproj_M]; ring
    simp_rw [h1]
    rw [sum_symHomog_left μ (fun S => wr (S ∩ R).card * f (S ∩ M) * g (S ∩ M))]
    refine Finset.sum_congr rfl fun ω _ => by dsimp only [wω]; ring
  have hf_sum : (∑ T ∈ (Finset.univ : Finset (Fin (N + N))).powersetCard N,
      symHomog μ T * wr (T ∩ R').card * f' (T ∩ (Finset.univ \ R'))) =
      ∑ ω : Fin N → Bool, wω ω * f (supportOfBool ω ∩ M) := by
    have h1 : ∀ T, symHomog μ T * wr (T ∩ R').card * f' (T ∩ (Finset.univ \ R')) =
        symHomog μ T * (wr (leftProj T ∩ R).card * f (leftProj T ∩ M)) := fun T => by
      dsimp only [f']; rw [leftProj_inter_image_castAdd, hproj_M]; ring
    simp_rw [h1]
    rw [sum_symHomog_left μ (fun S => wr (S ∩ R).card * f (S ∩ M))]
    refine Finset.sum_congr rfl fun ω _ => by dsimp only [wω]; ring
  have hg_sum : (∑ T ∈ (Finset.univ : Finset (Fin (N + N))).powersetCard N,
      symHomog μ T * wr (T ∩ R').card * g' (T ∩ (Finset.univ \ R'))) =
      ∑ ω : Fin N → Bool, wω ω * g (supportOfBool ω ∩ M) := by
    have h1 : ∀ T, symHomog μ T * wr (T ∩ R').card * g' (T ∩ (Finset.univ \ R')) =
        symHomog μ T * (wr (leftProj T ∩ R).card * g (leftProj T ∩ M)) := fun T => by
      dsimp only [g']; rw [leftProj_inter_image_castAdd, hproj_M]; ring
    simp_rw [h1]
    rw [sum_symHomog_left μ (fun S => wr (S ∩ R).card * g (S ∩ M))]
    refine Finset.sum_congr rfl fun ω _ => by dsimp only [wω]; ring
  dsimp only at hna
  rwa [hZ, hfg, hf_sum, hg_sum] at hna

/-- **Lift 2 (`generalSR_interval_full_NA`) — Arbitrary Interval Report `L ≤ |S ∩ R| ≤ U`
Full Negative Association on `[N] \ R` for EVERY General Strongly Rayleigh Measure**. -/
theorem generalSR_interval_full_NA {N : ℕ} (μ : (Fin N → Bool) → ℝ)
    (hSR : IsStronglyRayleigh N μ)
    (R : Finset (Fin N)) (L U : ℕ)
    (I J : Finset (Fin N))
    (hIR : Disjoint I R) (hJR : Disjoint J R) (hIJ : Disjoint I J)
    (f g : Finset (Fin N) → ℝ)
    (hf : ∀ S₁ S₂, S₁ ⊆ Finset.univ \ R → S₂ ⊆ Finset.univ \ R →
      (∀ i ∈ I, i ∈ S₁ → i ∈ S₂) → f S₁ ≤ f S₂)
    (hg : ∀ S₁ S₂, S₁ ⊆ Finset.univ \ R → S₂ ⊆ Finset.univ \ R →
      (∀ j ∈ J, j ∈ S₁ → j ∈ S₂) → g S₁ ≤ g S₂) :
    let M : Finset (Fin N) := Finset.univ \ R
    let wω (ω : Fin N → Bool) : ℝ :=
      if L ≤ (supportOfBool ω ∩ R).card ∧ (supportOfBool ω ∩ R).card ≤ U then μ ω else 0
    let Z : ℝ := ∑ ω : Fin N → Bool, wω ω
    Z * (∑ ω : Fin N → Bool, wω ω * f (supportOfBool ω ∩ M) * g (supportOfBool ω ∩ M)) ≤
    (∑ ω : Fin N → Bool, wω ω * f (supportOfBool ω ∩ M)) *
    (∑ ω : Fin N → Bool, wω ω * g (supportOfBool ω ∩ M)) := by
  intro M wω Z
  have h := generalSR_pf2_full_NA μ hSR R
    (wr := IntervalUrns.StronglyRayleighMultiInterval.intervalWeight L U)
    (isPF2Seq_interval L U)
    I J hIR hJR hIJ f g hf hg
  have hw_eq : ∀ ω, μ ω * IntervalUrns.StronglyRayleighMultiInterval.intervalWeight L U
      (supportOfBool ω ∩ R).card = wω ω := fun ω => by
    dsimp only [wω, IntervalUrns.StronglyRayleighMultiInterval.intervalWeight]
    split_ifs <;> ring
  dsimp only at h
  simp_rw [hw_eq] at h
  exact h

/-- **Lift 3 (`generalSR_unconditional_NA` — Borcea–Brändén–Liggett Theorem 4.9)**:
Every general (non-homogeneous) Strongly Rayleigh measure `μ` on `{0, 1}^N` is **negatively
associated**: for all disjoint `I, J ⊆ Fin N` and all increasing `f, g` depending only on
`I` and `J`, `(∑ μ) * (∑ μ f g) ≤ (∑ μ f) * (∑ μ g)`. -/
theorem generalSR_unconditional_NA {N : ℕ} (μ : (Fin N → Bool) → ℝ)
    (hSR : IsStronglyRayleigh N μ)
    (I J : Finset (Fin N)) (hIJ : Disjoint I J)
    (f g : Finset (Fin N) → ℝ)
    (hf : ∀ S₁ S₂, (∀ i ∈ I, i ∈ S₁ → i ∈ S₂) → f S₁ ≤ f S₂)
    (hg : ∀ S₁ S₂, (∀ j ∈ J, j ∈ S₁ → j ∈ S₂) → g S₁ ≤ g S₂) :
    (∑ ω : Fin N → Bool, μ ω) *
      (∑ ω : Fin N → Bool, μ ω * f (supportOfBool ω) * g (supportOfBool ω)) ≤
    (∑ ω : Fin N → Bool, μ ω * f (supportOfBool ω)) *
      (∑ ω : Fin N → Bool, μ ω * g (supportOfBool ω)) := by
  have h := generalSR_interval_full_NA μ hSR ∅ 0 0 I J
    (Finset.disjoint_empty_right I) (Finset.disjoint_empty_right J) hIJ f g
    (fun S₁ S₂ _ _ h => hf S₁ S₂ h) (fun S₁ S₂ _ _ h => hg S₁ S₂ h)
  simpa using h

/-- **Lift 4 (`generalSR_slice_isHomogeneousSR` — BBL Corollary 4.18)**:
Conditioning ANY general (non-homogeneous) Strongly Rayleigh measure `μ` on a single
cardinality `|S| = k` (with positive total mass on that slice) yields a homogeneous
Strongly Rayleigh measure `IsHomogeneousSR k (fun S => μ (boolOfFinset S))`. -/
theorem generalSR_slice_isHomogeneousSR {N : ℕ} (μ : (Fin N → Bool) → ℝ)
    (hSR : IsStronglyRayleigh N μ) (k : ℕ) (hk : k ≤ N)
    (hpos : 0 < ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, μ (boolOfFinset S)) :
    IsHomogeneousSR k (fun S => μ (boolOfFinset S)) := by
  let B : Finset (Fin (N + N)) := (Finset.univ : Finset (Fin N)).image (Fin.castAdd N)
  have hmass : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
      sliceMass N (symHomog μ) B (S.image (Fin.castAdd N)) = μ (boolOfFinset S) := by
    intro S _
    unfold sliceMass
    have hiff : ∀ T : Finset (Fin (N + N)),
        (T ∩ B = S.image (Fin.castAdd N)) ↔ leftProj T = S := fun T => by
      constructor
      · intro h
        have := congrArg leftProj h
        rw [leftProj_image_castAdd] at this
        rw [← this]; ext i
        simp only [leftProj, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
          Finset.mem_image]
        exact ⟨fun h1 => ⟨h1, ⟨i, rfl⟩⟩, fun h1 => h1.1⟩
      · intro h
        ext x
        simp only [Finset.mem_inter, B, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hxT, ⟨i, rfl⟩⟩
          refine ⟨i, ?_, rfl⟩
          rw [← h]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxT⟩
        · rintro ⟨i, hiS, rfl⟩
          rw [← h] at hiS
          exact ⟨(Finset.mem_filter.mp hiS).2, ⟨i, rfl⟩⟩
    have hrew : (∑ T ∈ (Finset.univ : Finset (Fin (N + N))).powersetCard N,
        if T ∩ B = S.image (Fin.castAdd N) then symHomog μ T else 0) =
        ∑ T ∈ (Finset.univ : Finset (Fin (N + N))).powersetCard N,
          symHomog μ T * (if leftProj T = S then 1 else 0) :=
      Finset.sum_congr rfl fun T _ => by simp only [hiff T]; split_ifs <;> ring
    rw [hrew, sum_symHomog_left μ (fun U => if U = S then 1 else 0)]
    rw [Fintype.sum_equiv (boolEquivFinset N) _ (fun U : Finset (Fin N) => μ (boolOfFinset U) * if U = S then 1 else 0)]
    · rw [Finset.sum_eq_single S]
      · simp
      · intro U _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ S) h
    · intro ω
      simp only [boolEquivFinset, Equiv.coe_fn_mk, boolOfFinset_supportOfBool]
      by_cases hω : supportOfBool ω = S <;> simp [hω]
  have hpos_B : 0 < ∑ T_B ∈ B.powersetCard k, sliceMass N (symHomog μ) B T_B := by
    have heq_sum : (∑ T_B ∈ B.powersetCard k, sliceMass N (symHomog μ) B T_B) =
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, μ (boolOfFinset S) := by
      refine (Finset.sum_bij (fun S _ => S.image (Fin.castAdd N)) ?_ ?_ ?_ ?_).symm
      · intro S hS
        refine Finset.mem_powersetCard.mpr ⟨Finset.image_subset_image (Finset.subset_univ _), ?_⟩
        rw [Finset.card_image_of_injective _ (Fin.castAdd_injective N N), (Finset.mem_powersetCard.mp hS).2]
      · intro S₁ _ S₂ _ h; exact Finset.image_injective (Fin.castAdd_injective N N) h
      · intro T_B hTB
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hTB
        refine ⟨leftProj T_B, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · have himg : (leftProj T_B).image (Fin.castAdd N) = T_B := by
            ext x
            simp only [Finset.mem_image, leftProj, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact hi
            · intro hx
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hsub hx)
              exact ⟨i, hx, rfl⟩
          have := congrArg Finset.card himg
          rw [Finset.card_image_of_injective _ (Fin.castAdd_injective N N), hcard] at this
          exact this
        · ext x
          simp only [Finset.mem_image, leftProj, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hx
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hsub hx)
            exact ⟨i, hx, rfl⟩
      · intro S hS; exact (hmass S hS).symm
    rw [heq_sum]; exact hpos
  have hslice := homogeneousSR_slice_isHomogeneousSR (symHomog_isHomogeneousSR hSR) B k hk hpos_B
  refine ⟨fun S _ => hSR.1 (boolOfFinset S), fun z hz => ?_⟩
  let z' : Fin (N + N) → ℂ := Fin.addCases z (fun _ => Complex.I)
  have hz' : ∀ x : Fin (N + N), 0 < (z' x).im := fun x =>
    Fin.addCases (fun i => by simpa [z'] using hz i)
      (fun _ => by simp only [z', Fin.addCases_right, Complex.I_im]; exact zero_lt_one) x
  have hne := hslice.2 z' hz'
  -- Show `srPoly k (fun T_B => if T_B ⊆ B then sliceMass ... else 0) z' = srPoly k (fun S => μ (boolOfFinset S)) z`!
  have hpoly : srPoly k (fun T_B => if T_B ⊆ B then sliceMass N (symHomog μ) B T_B else 0) z' =
      srPoly k (fun S => μ (boolOfFinset S)) z := by
    unfold srPoly
    rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset (Fin (N + N))).powersetCard k)
      (fun T_B => T_B ⊆ B)]
    have hz0 : ∑ T_B ∈ ((Finset.univ : Finset (Fin (N + N))).powersetCard k).filter (fun T_B => ¬ T_B ⊆ B),
        ((if T_B ⊆ B then sliceMass N (symHomog μ) B T_B else 0 : ℝ) : ℂ) * ∏ x ∈ T_B, z' x = 0 := by
      apply Finset.sum_eq_zero; intro T_B hTB
      have hnot := (Finset.mem_filter.mp hTB).2
      simp [hnot]
    rw [hz0, add_zero]
    refine (Finset.sum_bij (fun S _ => S.image (Fin.castAdd N)) ?_ ?_ ?_ ?_).symm
    · intro S hS
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        Finset.image_subset_image (Finset.subset_univ _)⟩
      rw [Finset.card_image_of_injective _ (Fin.castAdd_injective N N), (Finset.mem_powersetCard.mp hS).2]
    · intro S₁ _ S₂ _ h; exact Finset.image_injective (Fin.castAdd_injective N N) h
    · intro T_B hTB
      obtain ⟨hcard', hsub⟩ := Finset.mem_filter.mp hTB
      have hcard := (Finset.mem_powersetCard.mp hcard').2
      have himg : (leftProj T_B).image (Fin.castAdd N) = T_B := by
        ext x
        simp only [Finset.mem_image, leftProj, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hsub hx)
          exact ⟨i, hx, rfl⟩
      refine ⟨leftProj T_B, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, himg⟩
      have := congrArg Finset.card himg
      rw [Finset.card_image_of_injective _ (Fin.castAdd_injective N N), hcard] at this
      exact this
    · intro S hS
      have hsub : S.image (Fin.castAdd N) ⊆ B := Finset.image_subset_image (Finset.subset_univ _)
      simp only [hsub, ↓reduceIte, hmass S hS]
      congr 1
      rw [Finset.prod_image (fun _ _ _ _ h => Fin.castAdd_injective N N h)]
      refine Finset.prod_congr rfl fun i _ => by simp [z']
  rw [← hpoly]
  exact hne

/-- The 3-coordinate count law `( |S ∩ B₀|, |S ∩ B₁|, N - |S| )` on `validCounts N 3`
associated to a general (non-homogeneous) Boolean measure `μ` and a 2-block partition
`block : Fin N → Fin 2`. -/
def generalSR2BlockLaw {N : ℕ} (μ : (Fin N → Bool) → ℝ) (block : Fin N → Fin 2) :
    Counts 3 → ℝ :=
  fun x => ∑ ω : Fin N → Bool,
    if (supportOfBool ω |>.filter fun i => block i = 0).card = x 0 ∧
       (supportOfBool ω |>.filter fun i => block i = 1).card = x 1 ∧
       N - (supportOfBool ω).card = x 2
    then μ ω else 0

/-- **Lift 5 (`generalSR_2block_pf2RR2` & `generalSR_2block_intervalRR2`)**:
For EVERY general (non-homogeneous) Strongly Rayleigh measure `μ` on `{0, 1}^N` and EVERY
2-block partition `block : Fin N → Fin 2`, the 3-coordinate count law
`(|S ∩ B₀|, |S ∩ B₁|, N - |S|)` on `validCounts N 3` is `PF2RR2 N 3` (and hence `IntervalRR2 N 3`),
plugging directly into `negCovCounts_of_pf2RR2` and `negCovCounts_of_intervalRR2`! -/
theorem generalSR_2block_pf2RR2 {N : ℕ} (μ : (Fin N → Bool) → ℝ)
    (hSR : IsStronglyRayleigh N μ) (block : Fin N → Fin 2) :
    PF2RR2 N 3 (generalSR2BlockLaw μ block) := by
  let block' : Fin (N + N) → Fin 3 :=
    Fin.addCases (fun i => Fin.castSucc (block i)) (fun _ => 2)
  have h3 := srBlockLaw_3block_pf2RR2 (symHomog μ) (symHomog_isHomogeneousSR hSR) block'
  -- Show `srBlockLaw N (symHomog μ) ∅ (fun _ => 1) block' = generalSR2BlockLaw μ block`!
  have heq : srBlockLaw N (symHomog μ) ∅ (fun _ => 1) block' = generalSR2BlockLaw μ block := by
    funext x
    unfold srBlockLaw srCountLaw generalSR2BlockLaw
    -- Collapse `∑ y ∈ validCounts N (N + N), if blockCounts block' y = x then ∑ T ∈ powersetCard N, if setInd T = y then symHomog μ T else 0 else 0`
    -- into `∑ T ∈ powersetCard N, if blockCounts block' (setInd T) = x then symHomog μ T else 0`!
    have hcollapse :
        (∑ y ∈ IntervalUrns.CoupConjectures.validCounts N (N + N),
          if blockCounts block' y = x then
            ∑ T ∈ (Finset.univ : Finset (Fin (N + N))).powersetCard N,
              if ∅ ⊆ T ∧ setInd T = y then symHomog μ T * ∏ _i ∈ T, (1 : ℝ) else 0
          else 0) =
        ∑ T ∈ (Finset.univ : Finset (Fin (N + N))).powersetCard N,
          if (fun r : Fin 3 => (T.filter fun e => block' e = r).card) = x then symHomog μ T else 0 := by
      have h1 : ∀ y ∈ IntervalUrns.CoupConjectures.validCounts N (N + N),
          (if blockCounts block' y = x then
            ∑ T ∈ (Finset.univ : Finset (Fin (N + N))).powersetCard N,
              if ∅ ⊆ T ∧ setInd T = y then symHomog μ T * ∏ _i ∈ T, (1 : ℝ) else 0
          else 0) =
          ∑ T ∈ (Finset.univ : Finset (Fin (N + N))).powersetCard N,
            if setInd T = y then (if blockCounts block' y = x then symHomog μ T else 0) else 0 := fun y _ => by
        by_cases hbx : blockCounts block' y = x
        · simp only [hbx, ↓reduceIte, Finset.empty_subset, true_and, Finset.prod_const_one, mul_one]
        · simp [hbx]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hTcard := (Finset.mem_powersetCard.mp hT).2
      have hmem : setInd T ∈ IntervalUrns.CoupConjectures.validCounts N (N + N) := by
        rw [IntervalUrns.CoupConjectures.mem_validCounts]
        simp only [setInd]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        have : Finset.univ.filter (fun i : Fin (N + N) => i ∈ T) = T := by ext i; simp
        rw [this, hTcard]
      rw [Finset.sum_ite_eq]
      simp only [hmem, ↓reduceIte]
      have hbc : blockCounts block' (setInd T) = fun r : Fin 3 => (T.filter fun e => block' e = r).card := by
        funext r
        unfold blockCounts setInd
        rw [← Finset.sum_filter]
        have hfilt_eq : (Finset.univ.filter fun i : Fin (N + N) => block' i = r).filter (fun e => e ∈ T) =
            T.filter (fun e => block' e = r) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
        rw [hfilt_eq]
        simp
      rw [hbc]
    rw [hcollapse]
    have hterm : ∀ T ∈ (Finset.univ : Finset (Fin (N + N))).powersetCard N,
        (if (fun r : Fin 3 => (T.filter fun e => block' e = r).card) = x then symHomog μ T else 0) =
        symHomog μ T *
          (if ((leftProj T).filter fun i => block i = 0).card = x 0 ∧
              ((leftProj T).filter fun i => block i = 1).card = x 1 ∧
              N - (leftProj T).card = x 2 then 1 else 0) := by
      intro T hT
      have hTcard := (Finset.mem_powersetCard.mp hT).2
      have hc0 : (T.filter fun e => block' e = 0).card = ((leftProj T).filter fun i => block i = 0).card := by
        refine (Finset.card_bij (fun i _ => Fin.castAdd N i) ?_ ?_ ?_).symm
        · intro i hi
          obtain ⟨hiL, hbi⟩ := Finset.mem_filter.mp hi
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiL).2, ?_⟩
          simp [block', hbi]
        · intro i₁ _ i₂ _ h; exact Fin.castAdd_injective N N h
        · intro e he
          obtain ⟨heT, hbe⟩ := Finset.mem_filter.mp he
          refine Fin.addCases (fun i hi => ?_) (fun j hj => ?_) e (⟨heT, hbe⟩ : e ∈ T ∧ block' e = 0)
          · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1⟩, ?_⟩, rfl⟩
            have := hi.2; simp only [block', Fin.addCases_left] at this
            exact Fin.ext (by simpa using congrArg Fin.val this)
          · exfalso; have := hj.2; simp only [block', Fin.addCases_right] at this
            exact absurd (congrArg Fin.val this) (by decide)
      have hc1 : (T.filter fun e => block' e = 1).card = ((leftProj T).filter fun i => block i = 1).card := by
        refine (Finset.card_bij (fun i _ => Fin.castAdd N i) ?_ ?_ ?_).symm
        · intro i hi
          obtain ⟨hiL, hbi⟩ := Finset.mem_filter.mp hi
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiL).2, ?_⟩
          simp [block', hbi]
        · intro i₁ _ i₂ _ h; exact Fin.castAdd_injective N N h
        · intro e he
          obtain ⟨heT, hbe⟩ := Finset.mem_filter.mp he
          refine Fin.addCases (fun i hi => ?_) (fun j hj => ?_) e (⟨heT, hbe⟩ : e ∈ T ∧ block' e = 1)
          · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1⟩, ?_⟩, rfl⟩
            have := hi.2; simp only [block', Fin.addCases_left] at this
            exact Fin.ext (by simpa using congrArg Fin.val this)
          · exfalso; have := hj.2; simp only [block', Fin.addCases_right] at this
            exact absurd (congrArg Fin.val this) (by decide)
      have hc2 : (T.filter fun e => block' e = 2).card = N - (leftProj T).card := by
        have hpart : (T.filter fun e => block' e = 0).card + (T.filter fun e => block' e = 1).card +
            (T.filter fun e => block' e = 2).card = T.card := by
          have hdisj01 : Disjoint (T.filter fun e => block' e = 0) (T.filter fun e => block' e = 1) :=
            Finset.disjoint_left.mpr fun e h1 h2 => by
              have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
              exact absurd (congrArg Fin.val this) (by decide)
          have hdisj012 : Disjoint ((T.filter fun e => block' e = 0) ∪ (T.filter fun e => block' e = 1))
              (T.filter fun e => block' e = 2) :=
            Finset.disjoint_left.mpr fun e h1 h2 => by
              rcases Finset.mem_union.mp h1 with h | h
              · have := (Finset.mem_filter.mp h).2.symm.trans (Finset.mem_filter.mp h2).2
                exact absurd (congrArg Fin.val this) (by decide)
              · have := (Finset.mem_filter.mp h).2.symm.trans (Finset.mem_filter.mp h2).2
                exact absurd (congrArg Fin.val this) (by decide)
          have hunion : (T.filter fun e => block' e = 0) ∪ (T.filter fun e => block' e = 1) ∪
              (T.filter fun e => block' e = 2) = T := by
            ext e; simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ((h | h) | h) <;> exact h.1
            · intro he
              have hcases : block' e = 0 ∨ block' e = 1 ∨ block' e = 2 := by
                have hlt := (block' e).isLt
                rcases eq_or_lt_of_le (Nat.zero_le (block' e).val) with h0 | hpos
                · exact Or.inl (Fin.ext h0.symm)
                · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hgt1
                  · exact Or.inr (Or.inl (Fin.ext h1.symm))
                  · exact Or.inr (Or.inr (Fin.ext (by omega)))
              rcases hcases with h0 | h1 | h2
              · exact Or.inl (Or.inl ⟨he, h0⟩)
              · exact Or.inl (Or.inr ⟨he, h1⟩)
              · exact Or.inr ⟨he, h2⟩
          rw [← Finset.card_union_of_disjoint hdisj01, ← Finset.card_union_of_disjoint hdisj012, hunion]
        have hLpart : ((leftProj T).filter fun i => block i = 0).card +
            ((leftProj T).filter fun i => block i = 1).card = (leftProj T).card := by
          have hdisj : Disjoint ((leftProj T).filter fun i => block i = 0)
              ((leftProj T).filter fun i => block i = 1) :=
            Finset.disjoint_left.mpr fun i h1 h2 => by
              have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
              exact absurd (congrArg Fin.val this) (by decide)
          have hunion : ((leftProj T).filter fun i => block i = 0) ∪
              ((leftProj T).filter fun i => block i = 1) = leftProj T := by
            ext i; simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (h | h) <;> exact h.1
            · intro hi
              have hcases : block i = 0 ∨ block i = 1 := by
                have hlt := (block i).isLt
                rcases eq_or_lt_of_le (Nat.zero_le (block i).val) with h0 | hpos
                · exact Or.inl (Fin.ext h0.symm)
                · exact Or.inr (Fin.ext (by omega))
              rcases hcases with h0 | h1
              · exact Or.inl ⟨hi, h0⟩
              · exact Or.inr ⟨hi, h1⟩
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        omega
      have hiff : ((fun r : Fin 3 => (T.filter fun e => block' e = r).card) = x) ↔
          (((leftProj T).filter fun i => block i = 0).card = x 0 ∧
           ((leftProj T).filter fun i => block i = 1).card = x 1 ∧
           N - (leftProj T).card = x 2) := by
        constructor
        · intro h
          refine ⟨?_, ?_, ?_⟩
          · rw [← hc0]; exact congrFun h 0
          · rw [← hc1]; exact congrFun h 1
          · rw [← hc2]; exact congrFun h 2
        · rintro ⟨h0, h1, h2⟩
          funext r
          fin_cases r
          · exact hc0.trans h0
          · exact hc1.trans h1
          · exact hc2.trans h2
      by_cases hcond : (fun r : Fin 3 => (T.filter fun e => block' e = r).card) = x
      · simp [hcond, hiff.mp hcond]
      · have hnot : ¬ (((leftProj T).filter fun i => block i = 0).card = x 0 ∧
            ((leftProj T).filter fun i => block i = 1).card = x 1 ∧
            N - (leftProj T).card = x 2) := fun h => hcond (hiff.mpr h)
        simp [hcond, hnot]
    rw [Finset.sum_congr rfl hterm,
      sum_symHomog_left μ (fun S =>
        if (S.filter fun i => block i = 0).card = x 0 ∧
           (S.filter fun i => block i = 1).card = x 1 ∧
           N - S.card = x 2 then 1 else 0)]
    refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
  rwa [heq] at h3

theorem generalSR_2block_intervalRR2 {N : ℕ} (μ : (Fin N → Bool) → ℝ)
    (hSR : IsStronglyRayleigh N μ) (block : Fin N → Fin 2) :
    IntervalRR2 N 3 (generalSR2BlockLaw μ block) :=
  (generalSR_2block_pf2RR2 μ hSR block).toIntervalRR2

end IntervalUrns.StronglyRayleighGeneral
