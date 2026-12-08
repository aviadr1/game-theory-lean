import research.IntervalUrns.MobiusRayleighContraction
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Goldman's Theorem 3 for ALL Strongly Rayleigh Measures (Homogeneous & Non-Homogeneous)

This module proves **Goldman's Theorem 3** — pairwise negative correlation conditioned on **two
simultaneous non-Pólya–Schur lower cutoffs** `|T ∩ R₁| ≥ 1 ∧ |T ∩ R₂| ≥ 1` with arbitrary
background, and across the entire 2-parameter `PF₂` square `(α₁, α₂) ∈ [0, 1]²` — for **every
Strongly Rayleigh measure** `μ : (Fin n → Bool) → ℝ` (homogeneous or non-homogeneous, including
non-determinantal measures such as symmetric exclusion processes and HPP matroids).

Goldman (2020/2023, arXiv:2005.12824) proved Theorem 3 for **determinantal point processes** via
the CS decomposition and principal angles; `DetGoldmanTwoBlocks.lean` gave a basis-free matrix
proof for DPPs via root-monotonicity of the rank-2 determinant pencil. Here we lift that exact
root-monotonicity mechanism directly to **all multiaffine real-stable polynomials** (zero
matrices, zero calculus/integrals, zero CS decomposition):

1. **All-Real Rayleigh Inequality (`srRayleigh_all_real`)**:
   For any `IsStronglyRayleigh n μ`, distinct `i ≠ j`, and ANY real vector `x : Fin n → ℝ`
   (including negative entries!), writing `g_μ(x[i ↦ u, j ↦ v]) = a + b u + c v + d u v`,
   we have `a * d ≤ b * c`.
2. **Wronskian & Single-Element Root Shift (`diagQuad_wronskian_nonneg`, `diagRoot_mono_insert`)**:
   Summing `srRayleigh_all_real` on `(e, j)` and `(f, j)` gives `Q₀'(t) Q₁(t) - Q₀(t) Q₁'(t) ≥ 0`
   for `Q₀(t) + z_j Q₁(t) = g_μ(t, t, z_j, ...)`, so the smaller root `r(S)` of `t ↦ Q_S(t)`
   decreases when inserting `j` (`r(insert j S) ≤ r(S)`).
3. **Telescoped Rayleigh Ratio (`rayleigh_ratio_antitone`)**:
   For `t < r(B ∪ R₁)`, every `Q_{B ∪ S}(t) > 0` (`S ⊆ R₁`), and telescoping `srRayleigh_all_real`
   over `j ∈ R₁` gives `∂_v Q_{B ∪ R₁}(t) / Q_{B ∪ R₁}(t) ≤ ∂_v Q_B(t) / Q_B(t)`.
4. **Root Monotonicity of `F₁` & Real-Rootedness of `F₂` (`srA1Root_mono_insert`, `F2_disc_nonneg_sr`)**:
   For `F₁(t; B) = Q_{B ∪ R₁}(t) - c₁ Q_B(t)`, taking `t = a₁(B) - δ → a₁(B)⁻` gives
   `F₁(a₁(B); insert v B) ≤ 0`, hence `a₁(B ∪ R₂) ≤ a₁(B)`, hence `F₂(a₁(B ∪ R₂)) ≤ 0`,
   hence `4 * p₀₀ * p₁₁ ≤ (p₁₀ + p₀₁)²`.
5. **External-Field Lift (`stronglyRayleigh_two_blocks_pf2_rr2`, `stronglyRayleigh_goldman_theorem3`)**:
   Scaling `z_e ↦ λ z_e, z_f ↦ λ⁻¹ z_f` with `λ = √(p₀₁ / p₁₀)` preserves `IsStronglyRayleigh`
   and lifts `4 * p₀₀ * p₁₁ ≤ (p₁₀ + p₀₁)²` directly to `p₀₀ * p₁₁ ≤ p₁₀ * p₀₁`.
-/

namespace IntervalUrns.StronglyRayleighGoldmanTwoBlocks

open scoped BigOperators
open IntervalUrns.MobiusRayleighContraction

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

/-! ## Part 1: Real & Complex Generating Polynomials and All-Real Rayleigh Inequality -/

/-- Real evaluation of the multiaffine generating polynomial of `μ`. -/
def srEvalR {n : ℕ} (μ : (Fin n → Bool) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ ω : Fin n → Bool, μ ω * ∏ i : Fin n, if ω i then x i else 1

/-- Complex evaluation of the multiaffine generating polynomial of `μ`. -/
def srEvalC {n : ℕ} (μ : (Fin n → Bool) → ℝ) (z : Fin n → ℂ) : ℂ :=
  ∑ ω : Fin n → Bool, (μ ω : ℂ) * ∏ i : Fin n, if ω i then z i else 1

lemma srEvalC_ofReal {n : ℕ} (μ : (Fin n → Bool) → ℝ) (x : Fin n → ℝ) :
    srEvalC μ (fun i => (x i : ℂ)) = (srEvalR μ x : ℂ) := by
  simp only [srEvalC, srEvalR, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod]
  refine Finset.sum_congr rfl fun ω _ => ?_
  congr 1; refine Finset.prod_congr rfl fun i _ => by split_ifs <;> simp

/-- Multiaffine decomposition of `srEvalC` in two distinct coordinates `i ≠ j`. -/
lemma srEvalC_decomp2 {n : ℕ} (μ : (Fin n → Bool) → ℝ) {i j : Fin n} (hij : i ≠ j)
    (z : Fin n → ℂ) (u v : ℂ) :
    srEvalC μ (Function.update (Function.update z i u) j v) =
      (∑ ω : Fin n → Bool, if ω i = false ∧ ω j = false then
        (μ ω : ℂ) * ∏ k ∈ (Finset.univ.erase i).erase j, if ω k then z k else 1 else 0) +
      u * (∑ ω : Fin n → Bool, if ω i = true ∧ ω j = false then
        (μ ω : ℂ) * ∏ k ∈ (Finset.univ.erase i).erase j, if ω k then z k else 1 else 0) +
      v * (∑ ω : Fin n → Bool, if ω i = false ∧ ω j = true then
        (μ ω : ℂ) * ∏ k ∈ (Finset.univ.erase i).erase j, if ω k then z k else 1 else 0) +
      u * v * (∑ ω : Fin n → Bool, if ω i = true ∧ ω j = true then
        (μ ω : ℂ) * ∏ k ∈ (Finset.univ.erase i).erase j, if ω k then z k else 1 else 0) := by
  dsimp only [srEvalC]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hj_mem : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hprod : (∏ k : Fin n, if ω k then Function.update (Function.update z i u) j v k else 1) =
      (if ω i then u else 1) * (if ω j then v else 1) *
        ∏ k ∈ (Finset.univ.erase i).erase j, if ω k then z k else 1 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
    have hi_val : Function.update (Function.update z i u) j v i = u := by
      rw [Function.update_of_ne hij, Function.update_self]
    have hj_val : Function.update (Function.update z i u) j v j = v := Function.update_self _ _ _
    rw [hi_val, hj_val, ← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [Function.update_of_ne hkj, Function.update_of_ne hki]
  rw [hprod]
  cases hwi : ω i <;> cases hwj : ω j <;> simp <;> ring

/-- Real multiaffine decomposition of `srEvalR` in two distinct coordinates `i ≠ j`. -/
lemma srEvalR_decomp2 {n : ℕ} (μ : (Fin n → Bool) → ℝ) {i j : Fin n} (hij : i ≠ j)
    (x : Fin n → ℝ) (u v : ℝ) :
    srEvalR μ (Function.update (Function.update x i u) j v) =
      (∑ ω : Fin n → Bool, if ω i = false ∧ ω j = false then
        μ ω * ∏ k ∈ (Finset.univ.erase i).erase j, if ω k then x k else 1 else 0) +
      u * (∑ ω : Fin n → Bool, if ω i = true ∧ ω j = false then
        μ ω * ∏ k ∈ (Finset.univ.erase i).erase j, if ω k then x k else 1 else 0) +
      v * (∑ ω : Fin n → Bool, if ω i = false ∧ ω j = true then
        μ ω * ∏ k ∈ (Finset.univ.erase i).erase j, if ω k then x k else 1 else 0) +
      u * v * (∑ ω : Fin n → Bool, if ω i = true ∧ ω j = true then
        μ ω * ∏ k ∈ (Finset.univ.erase i).erase j, if ω k then x k else 1 else 0) := by
  have hC := srEvalC_decomp2 μ hij (fun k => (x k : ℂ)) (u : ℂ) (v : ℂ)
  have hupd : Function.update (Function.update (fun k => (x k : ℂ)) i (u : ℂ)) j (v : ℂ) =
      fun k => (Function.update (Function.update x i u) j v k : ℂ) := by
    ext k
    by_cases hkj : k = j
    · subst hkj; simp
    · by_cases hki : k = i
      · subst hki; simp [hkj]
      · simp [hkj, hki]
  rw [hupd, srEvalC_ofReal] at hC
  have hcast : ∀ (P : (Fin n → Bool) → Prop) [DecidablePred P],
      (∑ ω : Fin n → Bool, if P ω then (μ ω : ℂ) * ∏ k ∈ (Finset.univ.erase i).erase j,
        if ω k then (x k : ℂ) else 1 else 0) =
      ((∑ ω : Fin n → Bool, if P ω then μ ω * ∏ k ∈ (Finset.univ.erase i).erase j,
        if ω k then x k else 1 else 0 : ℝ) : ℂ) := by
    intro P _
    simp only [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs
    · simp only [Complex.ofReal_mul, Complex.ofReal_prod]
      congr 1; refine Finset.prod_congr rfl fun k _ => by split_ifs <;> simp
    · simp
  rw [hcast, hcast, hcast, hcast] at hC
  exact_mod_cast hC

/-- **All-Real Rayleigh Inequality (`srRayleigh_all_real`)**:
For EVERY Strongly Rayleigh measure `μ` on `{0, 1}^n`, EVERY distinct `i ≠ j`, and EVERY real
vector `x : Fin n → ℝ` (positive, zero, OR negative!), writing
`g_μ(x[i ↦ u, j ↦ v]) = a + u * b + v * c + u * v * d`, we have `a * d ≤ b * c`. -/
theorem srRayleigh_all_real {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    {i j : Fin n} (hij : i ≠ j) (x : Fin n → ℝ) :
    (∑ ω : Fin n → Bool, if ω i = false ∧ ω j = false then
      μ ω * ∏ k ∈ (Finset.univ.erase i).erase j, if ω k then x k else 1 else 0) *
    (∑ ω : Fin n → Bool, if ω i = true ∧ ω j = true then
      μ ω * ∏ k ∈ (Finset.univ.erase i).erase j, if ω k then x k else 1 else 0) ≤
    (∑ ω : Fin n → Bool, if ω i = true ∧ ω j = false then
      μ ω * ∏ k ∈ (Finset.univ.erase i).erase j, if ω k then x k else 1 else 0) *
    (∑ ω : Fin n → Bool, if ω i = false ∧ ω j = true then
      μ ω * ∏ k ∈ (Finset.univ.erase i).erase j, if ω k then x k else 1 else 0) := by
  set a := ∑ ω : Fin n → Bool, if ω i = false ∧ ω j = false then
    μ ω * ∏ k ∈ (Finset.univ.erase i).erase j, if ω k then x k else 1 else 0
  set b := ∑ ω : Fin n → Bool, if ω i = true ∧ ω j = false then
    μ ω * ∏ k ∈ (Finset.univ.erase i).erase j, if ω k then x k else 1 else 0
  set c := ∑ ω : Fin n → Bool, if ω i = false ∧ ω j = true then
    μ ω * ∏ k ∈ (Finset.univ.erase i).erase j, if ω k then x k else 1 else 0
  set d := ∑ ω : Fin n → Bool, if ω i = true ∧ ω j = true then
    μ ω * ∏ k ∈ (Finset.univ.erase i).erase j, if ω k then x k else 1 else 0
  by_contra hlt
  push Not at hlt
  let zε (ε : ℝ) : Fin n → ℂ := fun k => (x k : ℂ) + (ε : ℂ) * Complex.I
  let coeffC (P : (Fin n → Bool) → Prop) [DecidablePred P] (ε : ℝ) : ℂ :=
    ∑ ω : Fin n → Bool, if P ω then
      (μ ω : ℂ) * ∏ k ∈ (Finset.univ.erase i).erase j, if ω k then zε ε k else 1 else 0
  let aε := coeffC (fun ω => ω i = false ∧ ω j = false)
  let bε := coeffC (fun ω => ω i = true ∧ ω j = false)
  let cε := coeffC (fun ω => ω i = false ∧ ω j = true)
  let dε := coeffC (fun ω => ω i = true ∧ ω j = true)
  have hcont_coeff : ∀ (P : (Fin n → Bool) → Prop) [DecidablePred P], Continuous (coeffC P) := by
    intro P _
    dsimp only [coeffC]
    refine continuous_finset_sum' _ _ fun ω _ => ?_
    split_ifs
    · refine continuous_const.mul (continuous_finset_prod' _ _ fun k _ => ?_)
      split_ifs
      · dsimp only [zε]; fun_prop
      · exact continuous_const
    · exact continuous_const
  have h0_cast : ∀ (P : (Fin n → Bool) → Prop) [DecidablePred P],
      coeffC P 0 = ((∑ ω : Fin n → Bool, if P ω then
        μ ω * ∏ k ∈ (Finset.univ.erase i).erase j, if ω k then x k else 1 else 0 : ℝ) : ℂ) := by
    intro P _
    dsimp only [coeffC, zε]
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs
    · simp only [Complex.ofReal_mul, Complex.ofReal_prod]
      congr 1; refine Finset.prod_congr rfl fun k _ => by split_ifs <;> simp
    · simp
  have ha0 : aε 0 = (a : ℂ) := h0_cast _
  have hb0 : bε 0 = (b : ℂ) := h0_cast _
  have hc0 : cε 0 = (c : ℂ) := h0_cast _
  have hd0 : dε 0 = (d : ℂ) := h0_cast _
  have hden0 : (c : ℂ) + Complex.I * (d : ℂ) ≠ 0 := by
    intro h0
    have hre : ((c : ℂ) + Complex.I * (d : ℂ)).re = 0 := congrArg Complex.re h0
    have him : ((c : ℂ) + Complex.I * (d : ℂ)).im = 0 := congrArg Complex.im h0
    simp at hre him
    rw [hre, him, mul_zero, mul_zero] at hlt
    exact lt_irrefl 0 hlt
  let den (ε : ℝ) : ℂ := cε ε + Complex.I * dε ε
  let num (ε : ℝ) : ℂ := -(aε ε + Complex.I * bε ε)
  let vε (ε : ℝ) : ℂ := num ε / den ε
  have hden_cont : Continuous den := (hcont_coeff _).add (continuous_const.mul (hcont_coeff _))
  have hnum_cont : Continuous num := ((hcont_coeff _).add (continuous_const.mul (hcont_coeff _))).neg
  have hden_0 : den 0 = (c : ℂ) + Complex.I * (d : ℂ) := by dsimp only [den]; rw [hc0, hd0]
  have hnum_0 : num 0 = -((a : ℂ) + Complex.I * (b : ℂ)) := by dsimp only [num]; rw [ha0, hb0]
  have hv_cont : ContinuousAt vε 0 :=
    hnum_cont.continuousAt.div hden_cont.continuousAt (hden_0 ▸ hden0)
  have hv_im_pos : 0 < (vε 0).im := by
    dsimp only [vε]
    rw [hnum_0, hden_0, Complex.div_im]
    have hnorm : 0 < Complex.normSq ((c : ℂ) + Complex.I * (d : ℂ)) :=
      Complex.normSq_pos.mpr hden0
    simp only [Complex.neg_im, Complex.neg_re, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, mul_zero, sub_zero,
      add_zero, zero_add]
    have hnum_eq : -b * c / Complex.normSq ((c : ℂ) + Complex.I * (d : ℂ)) -
        -a * d / Complex.normSq ((c : ℂ) + Complex.I * (d : ℂ)) =
        (a * d - b * c) / Complex.normSq ((c : ℂ) + Complex.I * (d : ℂ)) := by ring
    rw [hnum_eq]
    exact div_pos (sub_pos.mpr hlt) hnorm
  have hev_den : ∀ᶠ ε in nhds (0 : ℝ), den ε ≠ 0 :=
    hden_cont.continuousAt.eventually_ne (hden_0 ▸ hden0)
  have hev_im : ∀ᶠ ε in nhds (0 : ℝ), 0 < (vε ε).im :=
    (Complex.continuous_im.continuousAt.comp hv_cont).eventually (isOpen_Ioi.mem_nhds hv_im_pos)
  have hev_both : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε ∧ den ε ≠ 0 ∧ 0 < (vε ε).im := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev_den, nhdsWithin_le_nhds hev_im]
      with ε h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hneBot : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioi]; exact Set.mem_Ici.mpr le_rfl
  obtain ⟨ε, hε, hdenε, himε⟩ := hev_both.exists
  have hzero : srEvalC μ (Function.update (Function.update (zε ε) i Complex.I) j (vε ε)) = 0 := by
    rw [srEvalC_decomp2 μ hij (zε ε) Complex.I (vε ε)]
    change aε ε + Complex.I * bε ε + vε ε * cε ε + Complex.I * vε ε * dε ε = 0
    have hfac : aε ε + Complex.I * bε ε + vε ε * cε ε + Complex.I * vε ε * dε ε =
        (aε ε + Complex.I * bε ε) + vε ε * (cε ε + Complex.I * dε ε) := by ring
    rw [hfac]
    dsimp only [vε, num, den] at hdenε ⊢
    rw [div_mul_cancel₀ _ hdenε]; ring
  have hpos_im : ∀ k : Fin n,
      0 < (Function.update (Function.update (zε ε) i Complex.I) j (vε ε) k).im ∨
      ((Function.update (Function.update (zε ε) i Complex.I) j (vε ε) k).im = 0 ∧
       0 < (Function.update (Function.update (zε ε) i Complex.I) j (vε ε) k).re) := by
    intro k; left
    by_cases hkj : k = j
    · subst hkj; simpa using himε
    · by_cases hki : k = i
      · subst hki; simp [hkj]
      · simp [hkj, hki, zε, hε]
  exact hSR.2 _ hpos_im hzero

/-! ## Part 2: Diagonal Quadratic `Q_S(t)`, Wronskian & Single-Element Root Shift -/

/-- The specialization vector `diagVec e f t S`: `e ↦ t`, `f ↦ t`, `k ∈ S ↦ 1`, else `0`. -/
def diagVec {n : ℕ} (e f : Fin n) (t : ℝ) (S : Finset (Fin n)) : Fin n → ℝ :=
  fun k => if k = e ∨ k = f then t else if k ∈ S then 1 else 0

/-- The quadratic `Q_S(t) = srEvalR μ (diagVec e f t S)`. -/
def diagQuad {n : ℕ} (μ : (Fin n → Bool) → ℝ) (e f : Fin n) (S : Finset (Fin n)) (t : ℝ) : ℝ :=
  srEvalR μ (diagVec e f t S)

/-- Coefficient `coeffEF μ e f S be bf`: sum of `μ ω` over all `ω` with `ω e = be`, `ω f = bf`,
and all other `true` coordinates inside `S`. -/
def coeffEF {n : ℕ} (μ : (Fin n → Bool) → ℝ) (e f : Fin n) (S : Finset (Fin n)) (be bf : Bool) : ℝ :=
  ∑ ω : Fin n → Bool,
    if ω e = be ∧ ω f = bf ∧ (∀ k, k ≠ e → k ≠ f → ω k = true → k ∈ S) then μ ω else 0

lemma coeffEF_eq_prod_sum {n : ℕ} (μ : (Fin n → Bool) → ℝ) (e f : Fin n) (S : Finset (Fin n))
    (be bf : Bool) :
    (∑ ω : Fin n → Bool, if ω e = be ∧ ω f = bf then
      μ ω * ∏ k ∈ (Finset.univ.erase e).erase f, if ω k then (if k ∈ S then (1 : ℝ) else 0) else 1 else 0) =
    coeffEF μ e f S be bf := by
  dsimp only [coeffEF]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : ω e = be ∧ ω f = bf
  · by_cases hall : ∀ k, k ≠ e → k ≠ f → ω k = true → k ∈ S
    · have hprod : (∏ k ∈ (Finset.univ.erase e).erase f,
          if ω k then (if k ∈ S then (1 : ℝ) else 0) else 1) = 1 :=
        Finset.prod_eq_one fun k hk => by
          have hkf : k ≠ f := (Finset.mem_erase.mp hk).1
          have hke : k ≠ e := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          cases hwk : ω k
          · simp
          · simp [hall k hke hkf hwk]
      rw [if_pos h, if_pos ⟨h.1, h.2, hall⟩, hprod, mul_one]
    · push Not at hall
      obtain ⟨k, hke, hkf, hwk, hkS⟩ := hall
      have hprod : (∏ k ∈ (Finset.univ.erase e).erase f,
          if ω k then (if k ∈ S then (1 : ℝ) else 0) else 1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkf, Finset.mem_erase.mpr ⟨hke, Finset.mem_univ k⟩⟩)
          (by simp [hwk, hkS])
      have hnot : ¬(ω e = be ∧ ω f = bf ∧ ∀ k, k ≠ e → k ≠ f → ω k = true → k ∈ S) :=
        fun h1 => hkS (h1.2.2 k hke hkf hwk)
      rw [if_pos h, if_neg hnot, hprod, mul_zero]
  · have hnot : ¬(ω e = be ∧ ω f = bf ∧ ∀ k, k ≠ e → k ≠ f → ω k = true → k ∈ S) :=
      fun h1 => h ⟨h1.1, h1.2.1⟩
    rw [if_neg h, if_neg hnot]

lemma diagQuad_eq_quad {n : ℕ} (μ : (Fin n → Bool) → ℝ) {e f : Fin n} (hef : e ≠ f)
    (S : Finset (Fin n)) (t : ℝ) :
    diagQuad μ e f S t =
      coeffEF μ e f S false false +
      (coeffEF μ e f S true false + coeffEF μ e f S false true) * t +
      coeffEF μ e f S true true * t ^ 2 := by
  have hupd : diagVec e f t S =
      Function.update (Function.update (fun k => if k ∈ S then (1 : ℝ) else 0) e t) f t := by
    ext k
    by_cases hkf : k = f
    · subst hkf; simp [diagVec]
    · by_cases hke : k = e
      · subst hke; simp [diagVec, hkf]
      · simp [diagVec, hke, hkf]
  dsimp only [diagQuad]
  rw [hupd, srEvalR_decomp2 μ hef (fun k => if k ∈ S then (1 : ℝ) else 0) t t,
      coeffEF_eq_prod_sum, coeffEF_eq_prod_sum, coeffEF_eq_prod_sum, coeffEF_eq_prod_sum]
  ring

lemma coeffEF_mono {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    {e f : Fin n} {S T : Finset (Fin n)} (hST : S ⊆ T) (be bf : Bool) :
    coeffEF μ e f S be bf ≤ coeffEF μ e f T be bf := by
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; exact h2 ⟨h1.1, h1.2.1, fun k hke hkf hwk => hST (h1.2.2 k hke hkf hwk)⟩
  · exact hμ ω
  · exact le_rfl

/-- Real-rootedness of `diagQuad`: `4 * p₀₀ * p₁₁ ≤ (p₁₀ + p₀₁)²` (2 lines from `srRayleigh_all_real`). -/
lemma diagQuad_disc_nonneg {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    {e f : Fin n} (hef : e ≠ f) (S : Finset (Fin n)) :
    4 * coeffEF μ e f S false false * coeffEF μ e f S true true ≤
      (coeffEF μ e f S true false + coeffEF μ e f S false true) ^ 2 := by
  have hR := srRayleigh_all_real hSR hef (fun k => if k ∈ S then (1 : ℝ) else 0)
  rw [coeffEF_eq_prod_sum, coeffEF_eq_prod_sum, coeffEF_eq_prod_sum, coeffEF_eq_prod_sum] at hR
  nlinarith only [hR, sq_nonneg (coeffEF μ e f S true false - coeffEF μ e f S false true)]

/-- The smaller root of `diagQuad μ e f S`. -/
noncomputable def diagRoot {n : ℕ} (μ : (Fin n → Bool) → ℝ) (e f : Fin n) (S : Finset (Fin n)) : ℝ :=
  let p₀ := coeffEF μ e f S false false
  let p₁ := coeffEF μ e f S true false + coeffEF μ e f S false true
  let p₂ := coeffEF μ e f S true true
  (-p₁ - Real.sqrt (p₁ ^ 2 - 4 * p₀ * p₂)) / (2 * p₂)

/-- **Wronskian Nonnegativity (`diagQuad_wronskian_nonneg`)**:
For `j ∉ S ∪ {e, f}`, `Q₀'(t) Q₁(t) - Q₀(t) Q₁'(t) ≥ 0` for EVERY `t : ℝ`. -/
lemma diagQuad_wronskian_nonneg {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    {e f j : Fin n} (hef : e ≠ f) (hje : j ≠ e) (hjf : j ≠ f)
    {S : Finset (Fin n)} (hjS : j ∉ S) (t : ℝ) :
    let Q₀ := diagQuad μ e f S t
    let Q₀' := (coeffEF μ e f S true false + coeffEF μ e f S false true) +
               2 * coeffEF μ e f S true true * t
    let Q₁ := diagQuad μ e f (insert j S) t - diagQuad μ e f S t
    let Q₁' := ((coeffEF μ e f (insert j S) true false + coeffEF μ e f (insert j S) false true) -
                (coeffEF μ e f S true false + coeffEF μ e f S false true)) +
               2 * (coeffEF μ e f (insert j S) true true - coeffEF μ e f S true true) * t
    0 ≤ Q₀' * Q₁ - Q₀ * Q₁' := by
  intro Q₀ Q₀' Q₁ Q₁'
  let x := diagVec e f t S
  have hRe := srRayleigh_all_real hSR hje.symm x
  have hRf := srRayleigh_all_real hSR hjf.symm x
  set ae := ∑ ω : Fin n → Bool, if ω e = false ∧ ω j = false then
    μ ω * ∏ k ∈ (Finset.univ.erase e).erase j, if ω k then x k else 1 else 0
  set be := ∑ ω : Fin n → Bool, if ω e = true ∧ ω j = false then
    μ ω * ∏ k ∈ (Finset.univ.erase e).erase j, if ω k then x k else 1 else 0
  set ce := ∑ ω : Fin n → Bool, if ω e = false ∧ ω j = true then
    μ ω * ∏ k ∈ (Finset.univ.erase e).erase j, if ω k then x k else 1 else 0
  set de := ∑ ω : Fin n → Bool, if ω e = true ∧ ω j = true then
    μ ω * ∏ k ∈ (Finset.univ.erase e).erase j, if ω k then x k else 1 else 0
  set af := ∑ ω : Fin n → Bool, if ω f = false ∧ ω j = false then
    μ ω * ∏ k ∈ (Finset.univ.erase f).erase j, if ω k then x k else 1 else 0
  set bf := ∑ ω : Fin n → Bool, if ω f = true ∧ ω j = false then
    μ ω * ∏ k ∈ (Finset.univ.erase f).erase j, if ω k then x k else 1 else 0
  set cf := ∑ ω : Fin n → Bool, if ω f = false ∧ ω j = true then
    μ ω * ∏ k ∈ (Finset.univ.erase f).erase j, if ω k then x k else 1 else 0
  set df := ∑ ω : Fin n → Bool, if ω f = true ∧ ω j = true then
    μ ω * ∏ k ∈ (Finset.univ.erase f).erase j, if ω k then x k else 1 else 0
  have hQ0_e : Q₀ = ae + t * be := by
    have h1 := srEvalR_decomp2 μ hje.symm x t 0
    have hupd : Function.update (Function.update x e t) j 0 = x := by
      ext k; by_cases hkj : k = j
      · subst hkj; simp [x, diagVec, hje, hjf, hjS]
      · by_cases hke : k = e
        · subst hke; simp [x, diagVec, hkj]
        · simp [hkj, hke]
    rw [hupd] at h1; dsimp only [Q₀, diagQuad]; rw [h1]; ring
  have hQ1_e : Q₁ = ce + t * de := by
    have h1 := srEvalR_decomp2 μ hje.symm x t 1
    have hupd : Function.update (Function.update x e t) j 1 = diagVec e f t (insert j S) := by
      ext k; by_cases hkj : k = j
      · subst hkj; simp [diagVec, hje, hjf]
      · by_cases hke : k = e
        · subst hke; simp [x, diagVec, hkj]
        · simp [x, diagVec, hkj, hke]
    rw [hupd] at h1; dsimp only [Q₁, diagQuad] at *; dsimp only [Q₀, diagQuad] at hQ0_e
    linear_combination h1 - hQ0_e
  have hQ0_f : Q₀ = af + t * bf := by
    have h1 := srEvalR_decomp2 μ hjf.symm x t 0
    have hupd : Function.update (Function.update x f t) j 0 = x := by
      ext k; by_cases hkj : k = j
      · subst hkj; simp [x, diagVec, hje, hjf, hjS]
      · by_cases hkf : k = f
        · subst hkf; simp [x, diagVec, hkj]
        · simp [hkj, hkf]
    rw [hupd] at h1; dsimp only [Q₀, diagQuad]; rw [h1]; ring
  have hQ1_f : Q₁ = cf + t * df := by
    have h1 := srEvalR_decomp2 μ hjf.symm x t 1
    have hupd : Function.update (Function.update x f t) j 1 = diagVec e f t (insert j S) := by
      ext k; by_cases hkj : k = j
      · subst hkj; simp [diagVec, hje, hjf]
      · by_cases hkf : k = f
        · subst hkf; simp [x, diagVec, hkj]
        · simp [x, diagVec, hkj, hkf]
    rw [hupd] at h1; dsimp only [Q₁, diagQuad] at *; dsimp only [Q₀, diagQuad] at hQ0_f
    linear_combination h1 - hQ0_f
  have hbe : be = coeffEF μ e f S true false + coeffEF μ e f S true true * t := by
    have h1 := srEvalR_decomp2 μ hje.symm x 1 0
    have h0 := srEvalR_decomp2 μ hje.symm x 0 0
    have h1' := srEvalR_decomp2 μ hef (fun k => if k ∈ S then (1 : ℝ) else 0) 1 t
    have h0' := srEvalR_decomp2 μ hef (fun k => if k ∈ S then (1 : ℝ) else 0) 0 t
    have hu1 : Function.update (Function.update x e 1) j 0 =
        Function.update (Function.update (fun k => if k ∈ S then (1 : ℝ) else 0) e 1) f t := by
      ext k; by_cases hkj : k = j
      · subst hkj; simp [hjf, hje, hjS]
      · by_cases hke : k = e
        · subst hke; simp [hkj, hef]
        · by_cases hkf : k = f
          · subst hkf; simp [x, diagVec, hkj, hke]
          · simp [x, diagVec, hkj, hke, hkf]
    have hu0 : Function.update (Function.update x e 0) j 0 =
        Function.update (Function.update (fun k => if k ∈ S then (1 : ℝ) else 0) e 0) f t := by
      ext k; by_cases hkj : k = j
      · subst hkj; simp [hjf, hje, hjS]
      · by_cases hke : k = e
        · subst hke; simp [hkj, hef]
        · by_cases hkf : k = f
          · subst hkf; simp [x, diagVec, hkj, hke]
          · simp [x, diagVec, hkj, hke, hkf]
    rw [hu1] at h1; rw [hu0] at h0
    rw [coeffEF_eq_prod_sum, coeffEF_eq_prod_sum, coeffEF_eq_prod_sum, coeffEF_eq_prod_sum] at h1' h0'
    linarith
  have hbf : bf = coeffEF μ e f S false true + coeffEF μ e f S true true * t := by
    have h1 := srEvalR_decomp2 μ hjf.symm x 1 0
    have h0 := srEvalR_decomp2 μ hjf.symm x 0 0
    have h1' := srEvalR_decomp2 μ hef (fun k => if k ∈ S then (1 : ℝ) else 0) t 1
    have h0' := srEvalR_decomp2 μ hef (fun k => if k ∈ S then (1 : ℝ) else 0) t 0
    have hu1 : Function.update (Function.update x f 1) j 0 =
        Function.update (Function.update (fun k => if k ∈ S then (1 : ℝ) else 0) e t) f 1 := by
      ext k; by_cases hkj : k = j
      · subst hkj; simp [hjf, hje, hjS]
      · by_cases hkf : k = f
        · subst hkf; simp [hkj]
        · by_cases hke : k = e
          · subst hke; simp [x, diagVec, hkj, hkf]
          · simp [x, diagVec, hkj, hke, hkf]
    have hu0 : Function.update (Function.update x f 0) j 0 =
        Function.update (Function.update (fun k => if k ∈ S then (1 : ℝ) else 0) e t) f 0 := by
      ext k; by_cases hkj : k = j
      · subst hkj; simp [hjf, hje, hjS]
      · by_cases hkf : k = f
        · subst hkf; simp [hkj]
        · by_cases hke : k = e
          · subst hke; simp [x, diagVec, hkj, hkf]
          · simp [x, diagVec, hkj, hke, hkf]
    rw [hu1] at h1; rw [hu0] at h0
    rw [coeffEF_eq_prod_sum, coeffEF_eq_prod_sum, coeffEF_eq_prod_sum, coeffEF_eq_prod_sum] at h1' h0'
    linarith
  have hbe_de : be + de = coeffEF μ e f (insert j S) true false + coeffEF μ e f (insert j S) true true * t := by
    have h1 := srEvalR_decomp2 μ hje.symm x 1 1
    have h0 := srEvalR_decomp2 μ hje.symm x 0 1
    have h1' := srEvalR_decomp2 μ hef (fun k => if k ∈ insert j S then (1 : ℝ) else 0) 1 t
    have h0' := srEvalR_decomp2 μ hef (fun k => if k ∈ insert j S then (1 : ℝ) else 0) 0 t
    have hu1 : Function.update (Function.update x e 1) j 1 =
        Function.update (Function.update (fun k => if k ∈ insert j S then (1 : ℝ) else 0) e 1) f t := by
      ext k; by_cases hkj : k = j
      · subst hkj; simp [hjf, hje]
      · by_cases hke : k = e
        · subst hke; simp [hkj, hef]
        · by_cases hkf : k = f
          · subst hkf; simp [x, diagVec, hkj, hke]
          · simp [x, diagVec, hkj, hke, hkf]
    have hu0 : Function.update (Function.update x e 0) j 1 =
        Function.update (Function.update (fun k => if k ∈ insert j S then (1 : ℝ) else 0) e 0) f t := by
      ext k; by_cases hkj : k = j
      · subst hkj; simp [hjf, hje]
      · by_cases hke : k = e
        · subst hke; simp [hkj, hef]
        · by_cases hkf : k = f
          · subst hkf; simp [x, diagVec, hkj, hke]
          · simp [x, diagVec, hkj, hke, hkf]
    rw [hu1] at h1; rw [hu0] at h0
    rw [coeffEF_eq_prod_sum, coeffEF_eq_prod_sum, coeffEF_eq_prod_sum, coeffEF_eq_prod_sum] at h1' h0'
    linarith
  have hbf_df : bf + df = coeffEF μ e f (insert j S) false true + coeffEF μ e f (insert j S) true true * t := by
    have h1 := srEvalR_decomp2 μ hjf.symm x 1 1
    have h0 := srEvalR_decomp2 μ hjf.symm x 0 1
    have h1' := srEvalR_decomp2 μ hef (fun k => if k ∈ insert j S then (1 : ℝ) else 0) t 1
    have h0' := srEvalR_decomp2 μ hef (fun k => if k ∈ insert j S then (1 : ℝ) else 0) t 0
    have hu1 : Function.update (Function.update x f 1) j 1 =
        Function.update (Function.update (fun k => if k ∈ insert j S then (1 : ℝ) else 0) e t) f 1 := by
      ext k; by_cases hkj : k = j
      · subst hkj; simp [hjf, hje]
      · by_cases hkf : k = f
        · subst hkf; simp [hkj]
        · by_cases hke : k = e
          · subst hke; simp [x, diagVec, hkj, hkf]
          · simp [x, diagVec, hkj, hke, hkf]
    have hu0 : Function.update (Function.update x f 0) j 1 =
        Function.update (Function.update (fun k => if k ∈ insert j S then (1 : ℝ) else 0) e t) f 0 := by
      ext k; by_cases hkj : k = j
      · subst hkj; simp [hjf, hje]
      · by_cases hkf : k = f
        · subst hkf; simp [hkj]
        · by_cases hke : k = e
          · subst hke; simp [x, diagVec, hkj, hkf]
          · simp [x, diagVec, hkj, hke, hkf]
    rw [hu1] at h1; rw [hu0] at h0
    rw [coeffEF_eq_prod_sum, coeffEF_eq_prod_sum, coeffEF_eq_prod_sum, coeffEF_eq_prod_sum] at h1' h0'
    linarith
  have hsum_id : Q₀' * Q₁ - Q₀ * Q₁' = (be * ce - ae * de) + (bf * cf - af * df) := by
    have hQ0' : Q₀' = be + bf := by dsimp only [Q₀']; linarith
    have hQ1' : Q₁' = de + df := by dsimp only [Q₁']; linarith
    rw [hQ0', hQ1']
    linear_combination be * hQ1_e - de * hQ0_e + bf * hQ1_f - df * hQ0_f
  rw [hsum_id]
  linarith

/-- Helper: `diagQuad μ e f S (diagRoot μ e f S) = 0` and `diagQuad μ e f (insert j S) (diagRoot μ e f S) ≤ 0`. -/
lemma diagQuad_insert_le_zero_at_root {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    {e f j : Fin n} (hef : e ≠ f) (hje : j ≠ e) (hjf : j ≠ f)
    {S : Finset (Fin n)} (hjS : j ∉ S) (hp2 : 0 < coeffEF μ e f S true true) :
    diagQuad μ e f S (diagRoot μ e f S) = 0 ∧
    diagQuad μ e f (insert j S) (diagRoot μ e f S) ≤ 0 := by
  set p₀ := coeffEF μ e f S false false
  set p₁ := coeffEF μ e f S true false + coeffEF μ e f S false true
  set p₂ := coeffEF μ e f S true true
  set r₀ := diagRoot μ e f S
  have hdisc : 0 ≤ p₁ ^ 2 - 4 * p₀ * p₂ := by
    have := diagQuad_disc_nonneg hSR hef S; linarith
  set sp := Real.sqrt (p₁ ^ 2 - 4 * p₀ * p₂)
  have hsp_sq : sp ^ 2 = p₁ ^ 2 - 4 * p₀ * p₂ := Real.sq_sqrt hdisc
  have hp2_ne : p₂ ≠ 0 := ne_of_gt hp2
  have h2p₂ : 2 * p₂ ≠ 0 := by linarith
  have hr0_def : r₀ = (-p₁ - sp) / (2 * p₂) := rfl
  have hr0_root : diagQuad μ e f S r₀ = 0 := by
    rw [diagQuad_eq_quad μ hef S r₀]
    have hmul : (2 * p₂) ^ 2 * (p₀ + p₁ * r₀ + p₂ * r₀ ^ 2) =
        p₂ * (sp ^ 2 - (p₁ ^ 2 - 4 * p₀ * p₂)) := by
      rw [hr0_def]; field_simp [hp2_ne]; ring
    rw [hsp_sq, sub_self, mul_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 h2p₂)
  refine ⟨hr0_root, ?_⟩
  have hQ1_le : diagQuad μ e f (insert j S) r₀ - diagQuad μ e f S r₀ ≤ 0 := by
    by_cases hsp0 : sp = 0
    · set q₀ := coeffEF μ e f (insert j S) false false - p₀
      set q₁ := (coeffEF μ e f (insert j S) true false + coeffEF μ e f (insert j S) false true) - p₁
      set q₂ := coeffEF μ e f (insert j S) true true - p₂
      have h1 : 2 * p₂ * r₀ = -p₁ := by rw [hr0_def, hsp0]; field_simp [hp2_ne]; ring
      have h2 : p₁ ^ 2 = 4 * p₀ * p₂ := by nlinarith only [hsp_sq, hsp0]
      have hQ0_fac : ∀ t : ℝ, diagQuad μ e f S t = p₂ * (t - r₀) ^ 2 := by
        intro t; rw [diagQuad_eq_quad μ hef S t]
        have hmul : 4 * p₂ * (p₀ + p₁ * t + p₂ * t ^ 2 - p₂ * (t - r₀) ^ 2) = 0 := by
          linear_combination -h2 + (4 * p₂ * t + p₁ - 2 * p₂ * r₀) * h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by linarith))
      have hQ1_eq : ∀ t : ℝ, diagQuad μ e f (insert j S) t - diagQuad μ e f S t =
          q₀ + q₁ * t + q₂ * t ^ 2 := by
        intro t; rw [diagQuad_eq_quad μ hef (insert j S) t, diagQuad_eq_quad μ hef S t]
        dsimp only [q₀, q₁, q₂, p₀, p₁, p₂]; ring
      have hle_left : ∀ t : ℝ, t < r₀ →
          2 * (q₀ + q₁ * t + q₂ * t ^ 2) - (t - r₀) * (q₁ + 2 * q₂ * t) ≤ 0 := by
        intro t ht
        have hw := diagQuad_wronskian_nonneg hSR hef hje hjf hjS t
        change 0 ≤ (p₁ + 2 * p₂ * t) * (diagQuad μ e f (insert j S) t - diagQuad μ e f S t) -
          diagQuad μ e f S t * (q₁ + 2 * q₂ * t) at hw
        rw [hQ1_eq t, hQ0_fac t, show p₁ + 2 * p₂ * t = 2 * p₂ * (t - r₀) by linarith] at hw
        have hfac : 2 * p₂ * (t - r₀) * (q₀ + q₁ * t + q₂ * t ^ 2) -
            p₂ * (t - r₀) ^ 2 * (q₁ + 2 * q₂ * t) =
            p₂ * (t - r₀) * (2 * (q₀ + q₁ * t + q₂ * t ^ 2) - (t - r₀) * (q₁ + 2 * q₂ * t)) := by
          ring
        rw [hfac] at hw
        have hneg : p₂ * (t - r₀) < 0 := mul_neg_of_pos_of_neg hp2 (sub_neg.mpr ht)
        nlinarith only [hw, hneg]
      have hcont : Continuous (fun t : ℝ =>
          2 * (q₀ + q₁ * t + q₂ * t ^ 2) - (t - r₀) * (q₁ + 2 * q₂ * t)) := by fun_prop
      have : Filter.NeBot (nhdsWithin r₀ (Set.Iio r₀)) := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio]; exact Set.mem_Iic.mpr le_rfl
      have hlim := le_of_tendsto ((hcont.tendsto r₀).mono_left (nhdsWithin_le_nhds (s := Set.Iio r₀)))
        (by filter_upwards [self_mem_nhdsWithin] with t ht; exact hle_left t (Set.mem_Iio.mp ht))
      have hval : 2 * (q₀ + q₁ * r₀ + q₂ * r₀ ^ 2) ≤ 0 := by simpa using hlim
      rw [hQ1_eq r₀]; linarith
    · have hsp_pos : 0 < sp := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hsp0)
      have hw := diagQuad_wronskian_nonneg hSR hef hje hjf hjS r₀
      dsimp only at hw
      rw [hr0_root, zero_mul, sub_zero] at hw
      have hderiv : p₁ + 2 * p₂ * r₀ = -sp := by
        rw [hr0_def]; field_simp [hp2_ne]; ring
      change 0 ≤ (p₁ + 2 * p₂ * r₀) * (diagQuad μ e f (insert j S) r₀ - 0) at hw
      rw [sub_zero, hderiv] at hw
      nlinarith only [hw, hsp_pos, hr0_root]
  linarith

/-- **Single-Element Root Monotonicity (`diagRoot_mono_insert`)**:
If `0 < coeffEF μ e f S true true`, then `diagRoot μ e f (insert j S) ≤ diagRoot μ e f S`. -/
lemma diagRoot_mono_insert {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    {e f j : Fin n} (hef : e ≠ f) (hje : j ≠ e) (hjf : j ≠ f)
    {S : Finset (Fin n)} (hjS : j ∉ S) (hp2 : 0 < coeffEF μ e f S true true) :
    diagRoot μ e f (insert j S) ≤ diagRoot μ e f S := by
  have htop_le := (diagQuad_insert_le_zero_at_root hSR hef hje hjf hjS hp2).2
  set r₀ := diagRoot μ e f S
  set r₁_0 := coeffEF μ e f (insert j S) false false
  set r₁_1 := coeffEF μ e f (insert j S) true false + coeffEF μ e f (insert j S) false true
  set r₁_2 := coeffEF μ e f (insert j S) true true
  have hr12_pos : 0 < r₁_2 :=
    lt_of_lt_of_le hp2 (coeffEF_mono hSR.1 (Finset.subset_insert j S) true true)
  rw [diagQuad_eq_quad μ hef (insert j S) r₀] at htop_le
  have hdisc1 : 0 ≤ r₁_1 ^ 2 - 4 * r₁_0 * r₁_2 := by
    have hsq : (2 * r₁_2 * r₀ + r₁_1) ^ 2 - (r₁_1 ^ 2 - 4 * r₁_0 * r₁_2) =
        4 * r₁_2 * (r₁_0 + r₁_1 * r₀ + r₁_2 * r₀ ^ 2) := by ring
    nlinarith only [sq_nonneg (2 * r₁_2 * r₀ + r₁_1), hsq, hr12_pos, htop_le]
  set sq1 := Real.sqrt (r₁_1 ^ 2 - 4 * r₁_0 * r₁_2)
  have hsq1_sq : sq1 ^ 2 = r₁_1 ^ 2 - 4 * r₁_0 * r₁_2 := Real.sq_sqrt hdisc1
  have hsq1_nn : 0 ≤ sq1 := Real.sqrt_nonneg _
  have hbound : -sq1 ≤ 2 * r₁_2 * r₀ + r₁_1 := by
    have hsq2 : (2 * r₁_2 * r₀ + r₁_1) ^ 2 ≤ sq1 ^ 2 := by
      have h1 : (2 * r₁_2 * r₀ + r₁_1) ^ 2 - (r₁_1 ^ 2 - 4 * r₁_0 * r₁_2) =
          4 * r₁_2 * (r₁_0 + r₁_1 * r₀ + r₁_2 * r₀ ^ 2) := by ring
      nlinarith only [h1, hsq1_sq, hr12_pos, htop_le]
    nlinarith only [hsq2, hsq1_nn]
  change (-r₁_1 - sq1) / (2 * r₁_2) ≤ r₀
  rw [div_le_iff₀ (by linarith only [hr12_pos])]
  linarith only [hbound]

/-- Subset monotonicity of `diagRoot`. -/
lemma diagRoot_mono_subset {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    {e f : Fin n} (hef : e ≠ f) {S T : Finset (Fin n)} (hST : S ⊆ T)
    (heT : e ∉ T) (hfT : f ∉ T) (hp2 : 0 < coeffEF μ e f S true true) :
    diagRoot μ e f T ≤ diagRoot μ e f S := by
  classical
  have hT_eq : T = S ∪ (T \ S) := (Finset.union_sdiff_of_subset hST).symm
  suffices h : ∀ D : Finset (Fin n), Disjoint S D → e ∉ S ∪ D → f ∉ S ∪ D →
      diagRoot μ e f (S ∪ D) ≤ diagRoot μ e f S by
    rw [hT_eq]
    exact h (T \ S) disjoint_sdiff_self_right (hT_eq ▸ heT) (hT_eq ▸ hfT)
  intro D
  induction D using Finset.induction with
  | empty => intro _ _ _; simp
  | insert j D' hjD' ih =>
    intro hdisj heU hfU
    have hjS : j ∉ S := fun h => Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self j D')
    have hdisj' : Disjoint S D' := Finset.disjoint_of_subset_right (Finset.subset_insert j D') hdisj
    have hUeq : S ∪ insert j D' = insert j (S ∪ D') := by ext k; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have hje : j ≠ e := fun h => heU (hUeq ▸ h ▸ Finset.mem_insert_self j _)
    have hjf : j ≠ f := fun h => hfU (hUeq ▸ h ▸ Finset.mem_insert_self j _)
    have hjSD' : j ∉ S ∪ D' := by simp [hjS, hjD']
    have heSD' : e ∉ S ∪ D' := fun h => heU (hUeq ▸ Finset.mem_insert_of_mem h)
    have hfSD' : f ∉ S ∪ D' := fun h => hfU (hUeq ▸ Finset.mem_insert_of_mem h)
    have hp2' : 0 < coeffEF μ e f (S ∪ D') true true :=
      lt_of_lt_of_le hp2 (coeffEF_mono hSR.1 Finset.subset_union_left true true)
    rw [hUeq]
    exact le_trans (diagRoot_mono_insert hSR hef hje hjf hjSD' hp2') (ih hdisj' heSD' hfSD')

/-- For `t < diagRoot μ e f S` (with `0 < coeffEF μ e f S true true`), `0 < diagQuad μ e f S t`. -/
lemma diagQuad_pos_of_lt_root {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    {e f : Fin n} (hef : e ≠ f) (S : Finset (Fin n))
    (hp2 : 0 < coeffEF μ e f S true true) {t : ℝ} (ht : t < diagRoot μ e f S) :
    0 < diagQuad μ e f S t := by
  rw [diagQuad_eq_quad μ hef S t]
  set p₀ := coeffEF μ e f S false false
  set p₁ := coeffEF μ e f S true false + coeffEF μ e f S false true
  set p₂ := coeffEF μ e f S true true
  have hdisc : 0 ≤ p₁ ^ 2 - 4 * p₀ * p₂ := by
    have := diagQuad_disc_nonneg hSR hef S; linarith
  set sp := Real.sqrt (p₁ ^ 2 - 4 * p₀ * p₂)
  have hsp_sq : sp ^ 2 = p₁ ^ 2 - 4 * p₀ * p₂ := Real.sq_sqrt hdisc
  have hsp_nn : 0 ≤ sp := Real.sqrt_nonneg _
  have hlt : 2 * p₂ * t + p₁ < -sp := by
    have h1 : 2 * p₂ * diagRoot μ e f S = -p₁ - sp := by
      change 2 * p₂ * ((-p₁ - sp) / (2 * p₂)) = -p₁ - sp
      field_simp [ne_of_gt hp2]
    nlinarith only [ht, hp2, h1]
  have hsq : sp ^ 2 < (2 * p₂ * t + p₁) ^ 2 := by nlinarith only [hlt, hsp_nn]
  have hfac : 4 * p₂ * (p₀ + p₁ * t + p₂ * t ^ 2) =
      (2 * p₂ * t + p₁) ^ 2 - (p₁ ^ 2 - 4 * p₀ * p₂) := by ring
  nlinarith only [hfac, hsq, hsp_sq, hp2]

/-! ## Part 3: Telescoped Rayleigh Ratio & Root Monotonicity of `F₁` -/

/-- **Telescoped Rayleigh Ratio (`rayleigh_ratio_antitone`)**. -/
lemma rayleigh_ratio_antitone {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    {e f v : Fin n} (hef : e ≠ f) (hve : v ≠ e) (hvf : v ≠ f)
    {B R₁ : Finset (Fin n)} (hBR₁ : Disjoint B R₁)
    (heU : e ∉ B ∪ R₁) (hfU : f ∉ B ∪ R₁) (hvU : v ∉ B ∪ R₁)
    (hp2 : 0 < coeffEF μ e f B true true) {t : ℝ} (ht : t < diagRoot μ e f (B ∪ R₁)) :
    (diagQuad μ e f (insert v (B ∪ R₁)) t - diagQuad μ e f (B ∪ R₁) t) / diagQuad μ e f (B ∪ R₁) t ≤
      (diagQuad μ e f (insert v B) t - diagQuad μ e f B t) / diagQuad μ e f B t := by
  classical
  induction R₁ using Finset.induction with
  | empty => simp
  | insert j R' hjR' ih =>
    have hUeq : B ∪ insert j R' = insert j (B ∪ R') := by ext k; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have hjB : j ∉ B := fun h => Finset.disjoint_left.mp hBR₁ h (Finset.mem_insert_self j R')
    have hjBR' : j ∉ B ∪ R' := by simp [hjB, hjR']
    have hBR' : Disjoint B R' := Finset.disjoint_of_subset_right (Finset.subset_insert j R') hBR₁
    have heBR' : e ∉ B ∪ R' := fun h => heU (hUeq ▸ Finset.mem_insert_of_mem h)
    have hfBR' : f ∉ B ∪ R' := fun h => hfU (hUeq ▸ Finset.mem_insert_of_mem h)
    have hvBR' : v ∉ B ∪ R' := fun h => hvU (hUeq ▸ Finset.mem_insert_of_mem h)
    have hjv : j ≠ v := fun h => hvU (hUeq ▸ h ▸ Finset.mem_insert_self j _)
    have hje : j ≠ e := fun h => heU (hUeq ▸ h ▸ Finset.mem_insert_self j _)
    have hjf : j ≠ f := fun h => hfU (hUeq ▸ h ▸ Finset.mem_insert_self j _)
    have hp2_BR' : 0 < coeffEF μ e f (B ∪ R') true true :=
      lt_of_lt_of_le hp2 (coeffEF_mono hSR.1 Finset.subset_union_left true true)
    have ht' : t < diagRoot μ e f (B ∪ R') :=
      lt_of_lt_of_le ht (diagRoot_mono_subset hSR hef (hUeq ▸ Finset.subset_insert j (B ∪ R'))
        heU hfU hp2_BR')
    let S := B ∪ R'
    have hQ0_pos : 0 < diagQuad μ e f S t := diagQuad_pos_of_lt_root hSR hef S hp2_BR' ht'
    have hQ1_pos : 0 < diagQuad μ e f (insert j S) t :=
      diagQuad_pos_of_lt_root hSR hef (insert j S)
        (lt_of_lt_of_le hp2_BR' (coeffEF_mono hSR.1 (Finset.subset_insert j S) true true)) (hUeq ▸ ht)
    have hstep : (diagQuad μ e f (insert v (insert j S)) t - diagQuad μ e f (insert j S) t) /
          diagQuad μ e f (insert j S) t ≤
        (diagQuad μ e f (insert v S) t - diagQuad μ e f S t) / diagQuad μ e f S t := by
      let x := diagVec e f t S
      have hR := srRayleigh_all_real hSR hjv x
      have hev00 := srEvalR_decomp2 μ hjv x 0 0
      have hev10 := srEvalR_decomp2 μ hjv x 1 0
      have hev01 := srEvalR_decomp2 μ hjv x 0 1
      have hev11 := srEvalR_decomp2 μ hjv x 1 1
      have hu00 : Function.update (Function.update x j 0) v 0 = diagVec e f t S := by
        ext k; by_cases hkv : k = v
        · subst hkv; simp [x, S, diagVec, hve, hvf, hvBR']
        · by_cases hkj : k = j
          · subst hkj; simp [x, S, diagVec, hje, hjf, hjBR', hkv]
          · simp [x, hkv, hkj]
      have hu10 : Function.update (Function.update x j 1) v 0 = diagVec e f t (insert j S) := by
        ext k; by_cases hkv : k = v
        · subst hkv; simp [S, diagVec, hve, hvf, hjv.symm, hvBR']
        · by_cases hkj : k = j
          · subst hkj; simp [diagVec, hje, hjf, hkv]
          · simp [x, diagVec, hkv, hkj]
      have hu01 : Function.update (Function.update x j 0) v 1 = diagVec e f t (insert v S) := by
        ext k; by_cases hkv : k = v
        · subst hkv; simp [diagVec, hve, hvf]
        · by_cases hkj : k = j
          · subst hkj; simp [S, diagVec, hje, hjf, hkv, hjBR']
          · simp [x, diagVec, hkv, hkj]
      have hu11 : Function.update (Function.update x j 1) v 1 = diagVec e f t (insert v (insert j S)) := by
        ext k; by_cases hkv : k = v
        · subst hkv; simp [diagVec, hve, hvf]
        · by_cases hkj : k = j
          · subst hkj; simp [diagVec, hje, hjf, hkv]
          · simp [x, diagVec, hkv, hkj]
      rw [hu00] at hev00; rw [hu10] at hev10; rw [hu01] at hev01; rw [hu11] at hev11
      simp only [zero_mul, one_mul, mul_zero, mul_one, add_zero] at hev00 hev10 hev01 hev11
      rw [div_le_div_iff₀ hQ1_pos hQ0_pos]
      dsimp only [diagQuad, x] at *
      rw [hev00, hev10, hev01, hev11]
      nlinarith only [hR]
    rw [hUeq]
    exact le_trans hstep (ih hBR' heBR' hfBR' hvBR' ht')

/-- The `k = 1` quadratic `srF1 μ e f B R₁ c₁ t := Q_{B ∪ R₁}(t) - c₁ Q_B(t)`. -/
def srF1 {n : ℕ} (μ : (Fin n → Bool) → ℝ) (e f : Fin n) (B R₁ : Finset (Fin n)) (c₁ t : ℝ) : ℝ :=
  diagQuad μ e f (B ∪ R₁) t - c₁ * diagQuad μ e f B t

/-- The smaller root of `srF1 μ e f B R₁ c₁`. -/
noncomputable def srA1Root {n : ℕ} (μ : (Fin n → Bool) → ℝ) (e f : Fin n)
    (B R₁ : Finset (Fin n)) (c₁ : ℝ) : ℝ :=
  let p₀ := coeffEF μ e f (B ∪ R₁) false false - c₁ * coeffEF μ e f B false false
  let p₁ := (coeffEF μ e f (B ∪ R₁) true false + coeffEF μ e f (B ∪ R₁) false true) -
            c₁ * (coeffEF μ e f B true false + coeffEF μ e f B false true)
  let p₂ := coeffEF μ e f (B ∪ R₁) true true - c₁ * coeffEF μ e f B true true
  (-p₁ - Real.sqrt (p₁ ^ 2 - 4 * p₀ * p₂)) / (2 * p₂)

/-- Basic root properties of `srF1`: `srF1(a₁) = 0`, `a₁ ≤ r(B ∪ R₁)`, `0 ≤ srF1` on `(-∞, a₁]`,
and `0 < srF1` on `(-∞, a₁)`. -/
lemma srF1_root_props {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    {e f : Fin n} (hef : e ≠ f) {B R₁ : Finset (Fin n)}
    (heU : e ∉ B ∪ R₁) (hfU : f ∉ B ∪ R₁)
    {c₁ : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1)
    (hp2B : 0 < coeffEF μ e f B true true) :
    srF1 μ e f B R₁ c₁ (srA1Root μ e f B R₁ c₁) = 0 ∧
    srA1Root μ e f B R₁ c₁ ≤ diagRoot μ e f (B ∪ R₁) ∧
    (∀ t : ℝ, t ≤ srA1Root μ e f B R₁ c₁ → 0 ≤ srF1 μ e f B R₁ c₁ t) ∧
    (∀ t : ℝ, t < srA1Root μ e f B R₁ c₁ → 0 < srF1 μ e f B R₁ c₁ t) := by
  set p₀ := coeffEF μ e f (B ∪ R₁) false false - c₁ * coeffEF μ e f B false false
  set p₁ := (coeffEF μ e f (B ∪ R₁) true false + coeffEF μ e f (B ∪ R₁) false true) -
            c₁ * (coeffEF μ e f B true false + coeffEF μ e f B false true)
  set p₂ := coeffEF μ e f (B ∪ R₁) true true - c₁ * coeffEF μ e f B true true
  have hp2_pos : 0 < p₂ := by
    have hm := coeffEF_mono hSR.1 (e := e) (f := f) (Finset.subset_union_left (s₁ := B) (s₂ := R₁)) true true
    dsimp only [p₂]; nlinarith only [hm, hp2B, hc₁1]
  have hF1_eq : ∀ t : ℝ, srF1 μ e f B R₁ c₁ t = p₀ + p₁ * t + p₂ * t ^ 2 := by
    intro t; dsimp only [srF1, p₀, p₁, p₂]
    rw [diagQuad_eq_quad μ hef (B ∪ R₁) t, diagQuad_eq_quad μ hef B t]; ring
  set r₁ := diagRoot μ e f (B ∪ R₁)
  have hp2U : 0 < coeffEF μ e f (B ∪ R₁) true true :=
    lt_of_lt_of_le hp2B (coeffEF_mono hSR.1 Finset.subset_union_left true true)
  have hr1_Q1 : diagQuad μ e f (B ∪ R₁) r₁ = 0 := by
    rw [diagQuad_eq_quad μ hef (B ∪ R₁) r₁]
    set u₀ := coeffEF μ e f (B ∪ R₁) false false
    set u₁ := coeffEF μ e f (B ∪ R₁) true false + coeffEF μ e f (B ∪ R₁) false true
    set u₂ := coeffEF μ e f (B ∪ R₁) true true
    have hd : 0 ≤ u₁ ^ 2 - 4 * u₀ * u₂ := by
      have := diagQuad_disc_nonneg hSR hef (B ∪ R₁); linarith
    have hmul : (2 * u₂) ^ 2 * (u₀ + u₁ * r₁ + u₂ * r₁ ^ 2) =
        u₂ * (Real.sqrt (u₁ ^ 2 - 4 * u₀ * u₂) ^ 2 - (u₁ ^ 2 - 4 * u₀ * u₂)) := by
      have hr1_eq : r₁ = (-u₁ - Real.sqrt (u₁ ^ 2 - 4 * u₀ * u₂)) / (2 * u₂) := rfl
      rw [hr1_eq]; field_simp [ne_of_gt hp2U]; ring
    rw [Real.sq_sqrt hd, sub_self, mul_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 (by linarith))
  have hr1_Q0_nn : 0 ≤ diagQuad μ e f B r₁ := by
    have hcont : Continuous (fun t => diagQuad μ e f B t) := by
      simp_rw [diagQuad_eq_quad μ hef B]; fun_prop
    have hr1_le := diagRoot_mono_subset hSR hef Finset.subset_union_left heU hfU hp2B
    have : Filter.NeBot (nhdsWithin r₁ (Set.Iio r₁)) := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio]; exact Set.mem_Iic.mpr le_rfl
    exact ge_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with t ht
          exact le_of_lt (diagQuad_pos_of_lt_root hSR hef B hp2B (lt_of_lt_of_le (Set.mem_Iio.mp ht) hr1_le)))
  have hF1_r1_le : srF1 μ e f B R₁ c₁ r₁ ≤ 0 := by
    dsimp only [srF1]; rw [hr1_Q1]; nlinarith only [hc₁0, hr1_Q0_nn]
  have hdisc_nn : 0 ≤ p₁ ^ 2 - 4 * p₀ * p₂ := by
    have hfr : p₀ + p₁ * r₁ + p₂ * r₁ ^ 2 ≤ 0 := (hF1_eq r₁) ▸ hF1_r1_le
    have hsq : (2 * p₂ * r₁ + p₁) ^ 2 - (p₁ ^ 2 - 4 * p₀ * p₂) =
        4 * p₂ * (p₀ + p₁ * r₁ + p₂ * r₁ ^ 2) := by ring
    nlinarith only [sq_nonneg (2 * p₂ * r₁ + p₁), hsq, hp2_pos, hfr]
  set a₁ := srA1Root μ e f B R₁ c₁
  set sp := Real.sqrt (p₁ ^ 2 - 4 * p₀ * p₂)
  have hsp_sq : sp ^ 2 = p₁ ^ 2 - 4 * p₀ * p₂ := Real.sq_sqrt hdisc_nn
  have hsp_nn : 0 ≤ sp := Real.sqrt_nonneg _
  have hp2_ne : p₂ ≠ 0 := ne_of_gt hp2_pos
  have ha₁_def : a₁ = (-p₁ - sp) / (2 * p₂) := rfl
  have ha₁_root : srF1 μ e f B R₁ c₁ a₁ = 0 := by
    rw [hF1_eq]
    have hmul : (2 * p₂) ^ 2 * (p₀ + p₁ * a₁ + p₂ * a₁ ^ 2) =
        p₂ * (sp ^ 2 - (p₁ ^ 2 - 4 * p₀ * p₂)) := by
      rw [ha₁_def]; field_simp [hp2_ne]; ring
    rw [hsp_sq, sub_self, mul_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 (by linarith))
  have hF1_nn : ∀ t : ℝ, t ≤ a₁ → 0 ≤ srF1 μ e f B R₁ c₁ t := by
    intro t ht; rw [hF1_eq]
    have hfac : 4 * p₂ * (p₀ + p₁ * t + p₂ * t ^ 2) =
        (2 * p₂ * t + p₁) ^ 2 - (p₁ ^ 2 - 4 * p₀ * p₂) := by ring
    have h1 : 2 * p₂ * a₁ = -p₁ - sp := by rw [ha₁_def]; field_simp [hp2_ne]
    have hle : 2 * p₂ * t + p₁ ≤ -sp := by nlinarith only [h1, ht, hp2_pos]
    have hsq : sp ^ 2 ≤ (2 * p₂ * t + p₁) ^ 2 := by nlinarith only [hle, hsp_nn]
    nlinarith only [hfac, hsq, hsp_sq, hp2_pos]
  have hF1_pos : ∀ t : ℝ, t < a₁ → 0 < srF1 μ e f B R₁ c₁ t := by
    intro t ht; rw [hF1_eq]
    have hfac : 4 * p₂ * (p₀ + p₁ * t + p₂ * t ^ 2) =
        (2 * p₂ * t + p₁) ^ 2 - (p₁ ^ 2 - 4 * p₀ * p₂) := by ring
    have h1 : 2 * p₂ * a₁ = -p₁ - sp := by rw [ha₁_def]; field_simp [hp2_ne]
    have hlt : 2 * p₂ * t + p₁ < -sp := by nlinarith only [h1, ht, hp2_pos]
    have hsq : sp ^ 2 < (2 * p₂ * t + p₁) ^ 2 := by nlinarith only [hlt, hsp_nn]
    nlinarith only [hfac, hsq, hsp_sq, hp2_pos]
  have ha₁_le : a₁ ≤ r₁ := by
    by_contra hlt; push Not at hlt
    linarith [hF1_pos r₁ hlt, hF1_r1_le]
  exact ⟨ha₁_root, ha₁_le, hF1_nn, hF1_pos⟩

/-- **Core Root-Monotonicity Theorem (`srA1Root_mono_insert`)**:
For ANY `IsStronglyRayleigh n μ`, `c₁ ∈ (0, 1)`, `0 < coeffEF μ e f B true true`, and
`v ∉ B ∪ R₁ ∪ {e, f}`, `srA1Root μ e f (insert v B) R₁ c₁ ≤ srA1Root μ e f B R₁ c₁`. -/
theorem srA1Root_mono_insert {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    {e f v : Fin n} (hef : e ≠ f) (hve : v ≠ e) (hvf : v ≠ f)
    {B R₁ : Finset (Fin n)} (hBR₁ : Disjoint B R₁)
    (heU : e ∉ B ∪ R₁) (hfU : f ∉ B ∪ R₁) (hvU : v ∉ B ∪ R₁)
    {c₁ : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1)
    (hp2B : 0 < coeffEF μ e f B true true) :
    srA1Root μ e f (insert v B) R₁ c₁ ≤ srA1Root μ e f B R₁ c₁ := by
  have hvB : v ∉ B := fun h => hvU (Finset.mem_union_left R₁ h)
  have hprops := srF1_root_props hSR hef heU hfU hc₁0 hc₁1 hp2B
  set a₁ := srA1Root μ e f B R₁ c₁
  set r₁ := diagRoot μ e f (B ∪ R₁)
  have hp2U : 0 < coeffEF μ e f (B ∪ R₁) true true :=
    lt_of_lt_of_le hp2B (coeffEF_mono hSR.1 Finset.subset_union_left true true)
  have hG1_le : srF1 μ e f (insert v B) R₁ c₁ a₁ ≤ 0 := by
    have hins_U : insert v B ∪ R₁ = insert v (B ∪ R₁) := Finset.insert_union v B R₁
    by_cases hQB_pos : 0 < diagQuad μ e f B a₁
    · have hcross : ∀ t : ℝ, t < a₁ →
          (diagQuad μ e f (insert v (B ∪ R₁)) t - diagQuad μ e f (B ∪ R₁) t) * diagQuad μ e f B t ≤
          (diagQuad μ e f (insert v B) t - diagQuad μ e f B t) * diagQuad μ e f (B ∪ R₁) t := by
        intro t ht
        have htr : t < r₁ := lt_of_lt_of_le ht hprops.2.1
        have hrat := rayleigh_ratio_antitone hSR hef hve hvf hBR₁ heU hfU hvU hp2B htr
        have hQU : 0 < diagQuad μ e f (B ∪ R₁) t := diagQuad_pos_of_lt_root hSR hef (B ∪ R₁) hp2U htr
        have hQB : 0 < diagQuad μ e f B t :=
          diagQuad_pos_of_lt_root hSR hef B hp2B
            (lt_of_lt_of_le htr (diagRoot_mono_subset hSR hef Finset.subset_union_left heU hfU hp2B))
        exact (div_le_div_iff₀ hQU hQB).mp hrat
      have hcontL : Continuous (fun t =>
          (diagQuad μ e f (insert v (B ∪ R₁)) t - diagQuad μ e f (B ∪ R₁) t) * diagQuad μ e f B t) := by
        simp_rw [diagQuad_eq_quad μ hef (insert v (B ∪ R₁)),
          diagQuad_eq_quad μ hef (B ∪ R₁), diagQuad_eq_quad μ hef B]; fun_prop
      have hcontR : Continuous (fun t =>
          (diagQuad μ e f (insert v B) t - diagQuad μ e f B t) * diagQuad μ e f (B ∪ R₁) t) := by
        simp_rw [diagQuad_eq_quad μ hef (insert v B),
          diagQuad_eq_quad μ hef B, diagQuad_eq_quad μ hef (B ∪ R₁)]; fun_prop
      have : Filter.NeBot (nhdsWithin a₁ (Set.Iio a₁)) := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio]; exact Set.mem_Iic.mpr le_rfl
      have hlim := le_of_tendsto_of_tendsto
        ((hcontL.tendsto a₁).mono_left (nhdsWithin_le_nhds (s := Set.Iio a₁)))
        ((hcontR.tendsto a₁).mono_left (nhdsWithin_le_nhds (s := Set.Iio a₁)))
        (by filter_upwards [self_mem_nhdsWithin] with t ht; exact hcross t (Set.mem_Iio.mp ht))
      have hQU_eq : diagQuad μ e f (B ∪ R₁) a₁ = c₁ * diagQuad μ e f B a₁ := by
        have h0 := hprops.1; dsimp only [srF1] at h0; linarith
      dsimp only [srF1]; rw [hins_U]
      rw [hQU_eq] at hlim
      nlinarith only [hlim, hQB_pos, hQU_eq]
    · have hQB_zero : diagQuad μ e f B a₁ = 0 := by
        have hnn : 0 ≤ diagQuad μ e f B a₁ := by
          have hcont : Continuous (fun t => diagQuad μ e f B t) := by
            simp_rw [diagQuad_eq_quad μ hef B]; fun_prop
          have hr_le := le_trans hprops.2.1 (diagRoot_mono_subset hSR hef Finset.subset_union_left heU hfU hp2B)
          have : Filter.NeBot (nhdsWithin a₁ (Set.Iio a₁)) := by
            rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio]; exact Set.mem_Iic.mpr le_rfl
          exact ge_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
            (by filter_upwards [self_mem_nhdsWithin] with t ht
                exact le_of_lt (diagQuad_pos_of_lt_root hSR hef B hp2B (lt_of_lt_of_le (Set.mem_Iio.mp ht) hr_le)))
        linarith
      have hQU_zero : diagQuad μ e f (B ∪ R₁) a₁ = 0 := by
        have h0 := hprops.1; dsimp only [srF1] at h0; rw [hQB_zero] at h0; linarith
      have ha₁_eq_rB : a₁ = diagRoot μ e f B := by
        have hle := le_trans hprops.2.1 (diagRoot_mono_subset hSR hef Finset.subset_union_left heU hfU hp2B)
        by_contra hne
        linarith [diagQuad_pos_of_lt_root hSR hef B hp2B (lt_of_le_of_ne hle hne)]
      have ha₁_eq_r1 : a₁ = r₁ := by
        by_contra hne
        linarith [diagQuad_pos_of_lt_root hSR hef (B ∪ R₁) hp2U (lt_of_le_of_ne hprops.2.1 hne)]
      have hGB_le : diagQuad μ e f (insert v B) a₁ ≤ 0 := by
        rw [ha₁_eq_rB]; exact (diagQuad_insert_le_zero_at_root hSR hef hve hvf hvB hp2B).2
      by_cases hGB_neg : diagQuad μ e f (insert v B) a₁ < 0
      · have hcontGB : Continuous (fun t => diagQuad μ e f (insert v B) t - diagQuad μ e f B t) := by
          simp_rw [diagQuad_eq_quad μ hef (insert v B), diagQuad_eq_quad μ hef B]; fun_prop
        have hcontGU : Continuous (fun t => diagQuad μ e f (insert v (B ∪ R₁)) t - diagQuad μ e f (B ∪ R₁) t) := by
          simp_rw [diagQuad_eq_quad μ hef (insert v (B ∪ R₁)), diagQuad_eq_quad μ hef (B ∪ R₁)]; fun_prop
        have hev_neg : ∀ᶠ t in nhdsWithin a₁ (Set.Iio a₁),
            diagQuad μ e f (insert v B) t - diagQuad μ e f B t < 0 :=
          nhdsWithin_le_nhds (hcontGB.continuousAt.eventually
            (isOpen_Iio.mem_nhds (by dsimp only; rw [hQB_zero, sub_zero]; exact hGB_neg)))
        have hev_le : ∀ᶠ t in nhdsWithin a₁ (Set.Iio a₁),
            diagQuad μ e f (insert v (B ∪ R₁)) t - diagQuad μ e f (B ∪ R₁) t ≤
              c₁ * (diagQuad μ e f (insert v B) t - diagQuad μ e f B t) := by
          filter_upwards [self_mem_nhdsWithin, hev_neg] with t ht hgb
          have ht' : t < a₁ := Set.mem_Iio.mp ht
          have htr : t < r₁ := lt_of_lt_of_le ht' hprops.2.1
          have hrat := rayleigh_ratio_antitone hSR hef hve hvf hBR₁ heU hfU hvU hp2B htr
          have hQU : 0 < diagQuad μ e f (B ∪ R₁) t := diagQuad_pos_of_lt_root hSR hef (B ∪ R₁) hp2U htr
          have hQB : 0 < diagQuad μ e f B t :=
            diagQuad_pos_of_lt_root hSR hef B hp2B
              (lt_of_lt_of_le htr (diagRoot_mono_subset hSR hef Finset.subset_union_left heU hfU hp2B))
          have hF1pos : 0 < srF1 μ e f B R₁ c₁ t := hprops.2.2.2 t ht'
          have hgt : c₁ < diagQuad μ e f (B ∪ R₁) t / diagQuad μ e f B t := by
            rw [lt_div_iff₀ hQB]; dsimp only [srF1] at hF1pos; linarith
          have h1 : diagQuad μ e f (insert v (B ∪ R₁)) t - diagQuad μ e f (B ∪ R₁) t ≤
              (diagQuad μ e f (B ∪ R₁) t / diagQuad μ e f B t) *
                (diagQuad μ e f (insert v B) t - diagQuad μ e f B t) := by
            have := (div_le_iff₀ hQU).mp hrat
            rw [div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div] at this
            exact this
          nlinarith only [h1, hgt, hgb]
        have : Filter.NeBot (nhdsWithin a₁ (Set.Iio a₁)) := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio]; exact Set.mem_Iic.mpr le_rfl
        have hlim := le_of_tendsto_of_tendsto
          (hcontGU.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          ((continuous_const.mul hcontGB).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          hev_le
        dsimp only [Pi.mul_apply] at hlim
        rw [hQU_zero, hQB_zero, sub_zero, sub_zero] at hlim
        dsimp only [srF1]; rw [hins_U]
        linarith
      · have hGB_zero : diagQuad μ e f (insert v B) a₁ = 0 := by linarith
        have hGU_le : diagQuad μ e f (insert v (B ∪ R₁)) a₁ ≤ 0 := by
          rw [ha₁_eq_r1]; exact (diagQuad_insert_le_zero_at_root hSR hef hve hvf hvU hp2U).2
        dsimp only [srF1]; rw [hins_U, hGB_zero, mul_zero, sub_zero]; exact hGU_le
  set B' := insert v B
  set q₀ := coeffEF μ e f (B' ∪ R₁) false false - c₁ * coeffEF μ e f B' false false
  set q₁ := (coeffEF μ e f (B' ∪ R₁) true false + coeffEF μ e f (B' ∪ R₁) false true) -
            c₁ * (coeffEF μ e f B' true false + coeffEF μ e f B' false true)
  set q₂ := coeffEF μ e f (B' ∪ R₁) true true - c₁ * coeffEF μ e f B' true true
  have hp2B' : 0 < coeffEF μ e f B' true true :=
    lt_of_lt_of_le hp2B (coeffEF_mono hSR.1 (Finset.subset_insert v B) true true)
  have hq₂_pos : 0 < q₂ := by
    have hm := coeffEF_mono hSR.1 (e := e) (f := f) (Finset.subset_union_left (s₁ := B') (s₂ := R₁)) true true
    dsimp only [q₂]; nlinarith only [hm, hp2B', hc₁1]
  have hF1'_le : q₀ + q₁ * a₁ + q₂ * a₁ ^ 2 ≤ 0 := by
    have heq : srF1 μ e f B' R₁ c₁ a₁ = q₀ + q₁ * a₁ + q₂ * a₁ ^ 2 := by
      dsimp only [srF1, q₀, q₁, q₂]
      rw [diagQuad_eq_quad μ hef (B' ∪ R₁) a₁, diagQuad_eq_quad μ hef B' a₁]; ring
    linarith [hG1_le]
  have hdisc'_nn : 0 ≤ q₁ ^ 2 - 4 * q₀ * q₂ := by
    have hsq : (2 * q₂ * a₁ + q₁) ^ 2 - (q₁ ^ 2 - 4 * q₀ * q₂) =
        4 * q₂ * (q₀ + q₁ * a₁ + q₂ * a₁ ^ 2) := by ring
    nlinarith only [sq_nonneg (2 * q₂ * a₁ + q₁), hsq, hq₂_pos, hF1'_le]
  set sq := Real.sqrt (q₁ ^ 2 - 4 * q₀ * q₂)
  have hsq_q : sq ^ 2 = q₁ ^ 2 - 4 * q₀ * q₂ := Real.sq_sqrt hdisc'_nn
  have hsq_nn : 0 ≤ sq := Real.sqrt_nonneg _
  have hbound : -sq ≤ 2 * q₂ * a₁ + q₁ := by
    have hsq2 : (2 * q₂ * a₁ + q₁) ^ 2 ≤ sq ^ 2 := by
      have h1 : (2 * q₂ * a₁ + q₁) ^ 2 - (q₁ ^ 2 - 4 * q₀ * q₂) =
          4 * q₂ * (q₀ + q₁ * a₁ + q₂ * a₁ ^ 2) := by ring
      nlinarith only [h1, hsq_q, hq₂_pos, hF1'_le]
    nlinarith only [hsq2, hsq_nn]
  change (-q₁ - sq) / (2 * q₂) ≤ a₁
  rw [div_le_iff₀ (by linarith only [hq₂_pos])]
  linarith only [hbound]

/-- Multi-element root monotonicity: `srA1Root μ e f (B ∪ R₂) R₁ c₁ ≤ srA1Root μ e f B R₁ c₁`. -/
lemma srA1Root_mono_union {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    {e f : Fin n} (hef : e ≠ f)
    {B R₁ R₂ : Finset (Fin n)} (hBR₁ : Disjoint B R₁) (hBR₂ : Disjoint B R₂) (hR₁R₂ : Disjoint R₁ R₂)
    (heAll : e ∉ B ∪ R₁ ∪ R₂) (hfAll : f ∉ B ∪ R₁ ∪ R₂)
    {c₁ : ℝ} (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1)
    (hp2B : 0 < coeffEF μ e f B true true) :
    srA1Root μ e f (B ∪ R₂) R₁ c₁ ≤ srA1Root μ e f B R₁ c₁ := by
  classical
  induction R₂ using Finset.induction with
  | empty => simp
  | insert v R' hvR' ih =>
    have hBR' : Disjoint B R' := Finset.disjoint_of_subset_right (Finset.subset_insert v R') hBR₂
    have hR₁R' : Disjoint R₁ R' := Finset.disjoint_of_subset_right (Finset.subset_insert v R') hR₁R₂
    have he' : e ∉ B ∪ R₁ ∪ R' := fun h => heAll (by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h2))
    have hf' : f ∉ B ∪ R₁ ∪ R' := fun h => hfAll (by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h2))
    have hve : v ≠ e := fun h => heAll (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self v R'))
    have hvf : v ≠ f := fun h => hfAll (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self v R'))
    have hvB : v ∉ B := fun h => Finset.disjoint_left.mp hBR₂ h (Finset.mem_insert_self v R')
    have hvR₁ : v ∉ R₁ := fun h => Finset.disjoint_left.mp hR₁R₂ h (Finset.mem_insert_self v R')
    have hdisj' : Disjoint (B ∪ R') R₁ := Finset.disjoint_union_left.mpr ⟨hBR₁, hR₁R'.symm⟩
    have heU' : e ∉ (B ∪ R') ∪ R₁ := by
      intro h; apply he'; simp only [Finset.mem_union] at h ⊢; tauto
    have hfU' : f ∉ (B ∪ R') ∪ R₁ := by
      intro h; apply hf'; simp only [Finset.mem_union] at h ⊢; tauto
    have hvU' : v ∉ (B ∪ R') ∪ R₁ := by simp [hvB, hvR', hvR₁]
    have hp2' : 0 < coeffEF μ e f (B ∪ R') true true :=
      lt_of_lt_of_le hp2B (coeffEF_mono hSR.1 Finset.subset_union_left true true)
    have hUeq : B ∪ insert v R' = insert v (B ∪ R') := by ext k; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    rw [hUeq]
    exact le_trans (srA1Root_mono_insert hSR hef hve hvf hdisj' heU' hfU' hvU' hc₁0 hc₁1 hp2')
      (ih hBR' hR₁R' he' hf')

/-! ## Part 4: Real-Rootedness of `F₂`, External-Field Lift & General SR Goldman Theorem 3 -/

/-- Weighted two-block joint table entry `twoBlockEntry μ e f R₁ R₂ α₁ α₂ be bf`:
sum of `μ ω * (if ω ∩ R₁ ≠ ∅ then 1 else α₁) * (if ω ∩ R₂ ≠ ∅ then 1 else α₂)` over all `ω` with
`ω e = be` and `ω f = bf`. -/
def twoBlockEntry {n : ℕ} (μ : (Fin n → Bool) → ℝ) (e f : Fin n)
    (R₁ R₂ : Finset (Fin n)) (α₁ α₂ : ℝ) (be bf : Bool) : ℝ :=
  ∑ ω : Fin n → Bool,
    if ω e = be ∧ ω f = bf then
      μ ω * (if ∃ i ∈ R₁, ω i = true then 1 else α₁) *
            (if ∃ j ∈ R₂, ω j = true then 1 else α₂)
    else 0

/-- Inclusion–exclusion identity linking `twoBlockEntry` to `coeffEF` with
`B := (Finset.univ \ {e, f}) \ (R₁ ∪ R₂)`. -/
lemma twoBlockEntry_eq_ie {n : ℕ} (μ : (Fin n → Bool) → ℝ) {e f : Fin n}
    {R₁ R₂ : Finset (Fin n)} (hR₁R₂ : Disjoint R₁ R₂)
    (heR₁ : e ∉ R₁) (hfR₁ : f ∉ R₁) (heR₂ : e ∉ R₂) (hfR₂ : f ∉ R₂)
    (α₁ α₂ : ℝ) (be bf : Bool) :
    let B := ((Finset.univ.erase e).erase f) \ (R₁ ∪ R₂)
    let c₁ := 1 - α₁; let c₂ := 1 - α₂
    twoBlockEntry μ e f R₁ R₂ α₁ α₂ be bf =
      coeffEF μ e f (B ∪ R₁ ∪ R₂) be bf - c₁ * coeffEF μ e f (B ∪ R₂) be bf -
      c₂ * coeffEF μ e f (B ∪ R₁) be bf + c₁ * c₂ * coeffEF μ e f B be bf := by
  intro B c₁ c₂
  have hmem_all : ∀ k : Fin n, k ≠ e → k ≠ f → k ∈ B ∪ R₁ ∪ R₂ := by
    intro k hke hkf
    by_cases h1 : k ∈ R₁
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
    · by_cases h2 : k ∈ R₂
      · exact Finset.mem_union_right _ h2
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hkf, Finset.mem_erase.mpr ⟨hke, Finset.mem_univ k⟩⟩,
          by simp [h1, h2]⟩
  have hmem_noR1 : ∀ k : Fin n, k ≠ e → k ≠ f → (k ∈ B ∪ R₂ ↔ k ∉ R₁) := by
    intro k hke hkf; constructor
    · intro hk h1
      rcases Finset.mem_union.mp hk with hB | h2
      · exact (Finset.mem_sdiff.mp hB).2 (Finset.mem_union_left _ h1)
      · exact Finset.disjoint_left.mp hR₁R₂ h1 h2
    · intro h1
      by_cases h2 : k ∈ R₂
      · exact Finset.mem_union_right _ h2
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨hkf, Finset.mem_erase.mpr ⟨hke, Finset.mem_univ k⟩⟩, by simp [h1, h2]⟩)
  have hmem_noR2 : ∀ k : Fin n, k ≠ e → k ≠ f → (k ∈ B ∪ R₁ ↔ k ∉ R₂) := by
    intro k hke hkf; constructor
    · intro hk h2
      rcases Finset.mem_union.mp hk with hB | h1
      · exact (Finset.mem_sdiff.mp hB).2 (Finset.mem_union_right _ h2)
      · exact Finset.disjoint_left.mp hR₁R₂ h1 h2
    · intro h2
      by_cases h1 : k ∈ R₁
      · exact Finset.mem_union_right _ h1
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨hkf, Finset.mem_erase.mpr ⟨hke, Finset.mem_univ k⟩⟩, by simp [h1, h2]⟩)
  have hmem_B : ∀ k : Fin n, k ≠ e → k ≠ f → (k ∈ B ↔ k ∉ R₁ ∧ k ∉ R₂) := by
    intro k hke hkf; simp [B, hke, hkf]
  dsimp only [twoBlockEntry, coeffEF]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hefω : ω e = be ∧ ω f = bf
  · have hA : ∀ k, k ≠ e → k ≠ f → ω k = true → k ∈ B ∪ R₁ ∪ R₂ := fun k hke hkf _ => hmem_all k hke hkf
    have h1 : (∀ k, k ≠ e → k ≠ f → ω k = true → k ∈ B ∪ R₂) ↔ ¬∃ i ∈ R₁, ω i = true := by
      push Not; constructor
      · intro h i hi hwi
        have hie : i ≠ e := fun h => heR₁ (h ▸ hi)
        have hif : i ≠ f := fun h => hfR₁ (h ▸ hi)
        exact ((hmem_noR1 i hie hif).mp (h i hie hif hwi)) hi
      · intro h k hke hkf hwk
        exact (hmem_noR1 k hke hkf).mpr fun hk1 => h k hk1 hwk
    have h2 : (∀ k, k ≠ e → k ≠ f → ω k = true → k ∈ B ∪ R₁) ↔ ¬∃ j ∈ R₂, ω j = true := by
      push Not; constructor
      · intro h j hj hwj
        have hje : j ≠ e := fun h => heR₂ (h ▸ hj)
        have hjf : j ≠ f := fun h => hfR₂ (h ▸ hj)
        exact ((hmem_noR2 j hje hjf).mp (h j hje hjf hwj)) hj
      · intro h k hke hkf hwk
        exact (hmem_noR2 k hke hkf).mpr fun hk2 => h k hk2 hwk
    have h12 : (∀ k, k ≠ e → k ≠ f → ω k = true → k ∈ B) ↔
        (¬∃ i ∈ R₁, ω i = true) ∧ (¬∃ j ∈ R₂, ω j = true) := by
      rw [← h1, ← h2]; constructor
      · intro h; exact ⟨fun k hke hkf hwk => Finset.mem_union_left _ (h k hke hkf hwk),
                        fun k hke hkf hwk => Finset.mem_union_left _ (h k hke hkf hwk)⟩
      · intro ⟨h1', h2'⟩ k hke hkf hwk
        exact (hmem_B k hke hkf).mpr ⟨(hmem_noR1 k hke hkf).mp (h1' k hke hkf hwk),
                                      (hmem_noR2 k hke hkf).mp (h2' k hke hkf hwk)⟩
    simp only [hefω.1, hefω.2, true_and, eq_true hA, ↓reduceIte]
    by_cases p1 : ∃ i ∈ R₁, ω i = true <;> by_cases p2 : ∃ j ∈ R₂, ω j = true
    · simp only [p1, p2, ↓reduceIte, h1, h2, h12, not_true_eq_false, false_and]
      ring
    · simp only [p1, p2, ↓reduceIte, h1, h2, h12, not_true_eq_false, not_false_eq_true, false_and]
      dsimp only [c₁, c₂]; ring
    · simp only [p1, p2, ↓reduceIte, h1, h2, h12, not_true_eq_false, not_false_eq_true, and_false]
      dsimp only [c₁, c₂]; ring
    · simp only [p1, p2, ↓reduceIte, h1, h2, h12, not_false_eq_true, and_self]
      dsimp only [c₁, c₂]; ring
  · have hne : ∀ P : Prop, ¬(ω e = be ∧ ω f = bf ∧ P) := fun _ h => hefω ⟨h.1, h.2.1⟩
    simp [hefω, hne]

/-- **Univariate ULC (`4 * p₀₀ * p₁₁ ≤ (p₁₀ + p₀₁)²`)** for any `IsStronglyRayleigh n μ`
with `0 < coeffEF μ e f B true true` and `α₁ ∈ (0, 1), α₂ ∈ [0, 1]`. -/
lemma F2_disc_nonneg_sr {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    {e f : Fin n} (hef : e ≠ f)
    {R₁ R₂ : Finset (Fin n)} (hR₁R₂ : Disjoint R₁ R₂)
    (heR₁ : e ∉ R₁) (hfR₁ : f ∉ R₁) (heR₂ : e ∉ R₂) (hfR₂ : f ∉ R₂)
    {α₁ α₂ : ℝ} (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hp2B : 0 < coeffEF μ e f (((Finset.univ.erase e).erase f) \ (R₁ ∪ R₂)) true true) :
    4 * twoBlockEntry μ e f R₁ R₂ α₁ α₂ false false *
        twoBlockEntry μ e f R₁ R₂ α₁ α₂ true true ≤
      (twoBlockEntry μ e f R₁ R₂ α₁ α₂ true false +
       twoBlockEntry μ e f R₁ R₂ α₁ α₂ false true) ^ 2 := by
  let B := ((Finset.univ.erase e).erase f) \ (R₁ ∪ R₂)
  set c₁ := 1 - α₁; set c₂ := 1 - α₂
  have hc₁0 : 0 < c₁ := by linarith
  have hc₁1 : c₁ < 1 := by linarith
  have hc₂0 : 0 ≤ c₂ := by linarith
  have hBR₁ : Disjoint B R₁ := Finset.disjoint_left.mpr fun k hk h1 =>
    (Finset.mem_sdiff.mp hk).2 (Finset.mem_union_left _ h1)
  have hBR₂ : Disjoint B R₂ := Finset.disjoint_left.mpr fun k hk h2 =>
    (Finset.mem_sdiff.mp hk).2 (Finset.mem_union_right _ h2)
  have heB : e ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).2).1 rfl
  have hfB : f ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  have heAll : e ∉ B ∪ R₁ ∪ R₂ := by simp [heB, heR₁, heR₂]
  have hfAll : f ∉ B ∪ R₁ ∪ R₂ := by simp [hfB, hfR₁, hfR₂]
  set p₀₀ := twoBlockEntry μ e f R₁ R₂ α₁ α₂ false false
  set p₁₀ := twoBlockEntry μ e f R₁ R₂ α₁ α₂ true false
  set p₀₁ := twoBlockEntry μ e f R₁ R₂ α₁ α₂ false true
  set p₁₁ := twoBlockEntry μ e f R₁ R₂ α₁ α₂ true true
  have hp₀₀_nn : 0 ≤ p₀₀ := Finset.sum_nonneg fun ω _ => by
    by_cases h : ω e = false ∧ ω f = false
    · rw [if_pos h]
      exact mul_nonneg (mul_nonneg (hSR.1 ω) (by split_ifs <;> linarith)) (by split_ifs <;> linarith)
    · rw [if_neg h]
  by_cases hp₁₁ : p₁₁ ≤ 0
  · nlinarith only [hp₀₀_nn, hp₁₁, sq_nonneg (p₁₀ + p₀₁)]
  · push Not at hp₁₁
    set t₀ := srA1Root μ e f (B ∪ R₂) R₁ c₁
    have hmono := srA1Root_mono_union hSR hef hBR₁ hBR₂ hR₁R₂ heAll hfAll hc₁0 hc₁1 hp2B
    have htop := srF1_root_props hSR hef
      (show e ∉ (B ∪ R₂) ∪ R₁ by simp [heB, heR₁, heR₂])
      (show f ∉ (B ∪ R₂) ∪ R₁ by simp [hfB, hfR₁, hfR₂]) hc₁0 hc₁1
      (lt_of_lt_of_le hp2B (coeffEF_mono hSR.1 Finset.subset_union_left true true))
    have hbot := srF1_root_props hSR hef
      (show e ∉ B ∪ R₁ by rw [Finset.mem_union]; push Not; exact ⟨heB, heR₁⟩)
      (show f ∉ B ∪ R₁ by rw [Finset.mem_union]; push Not; exact ⟨hfB, hfR₁⟩) hc₁0 hc₁1 hp2B
    have hF2_le : srF1 μ e f (B ∪ R₂) R₁ c₁ t₀ - c₂ * srF1 μ e f B R₁ c₁ t₀ ≤ 0 := by
      have h0 : srF1 μ e f (B ∪ R₂) R₁ c₁ t₀ = 0 := htop.1
      have hnn : 0 ≤ srF1 μ e f B R₁ c₁ t₀ := hbot.2.2.1 t₀ hmono
      nlinarith only [h0, hnn, hc₂0]
    have hUcomm : (B ∪ R₂) ∪ R₁ = B ∪ R₁ ∪ R₂ := by ext k; simp only [Finset.mem_union]; tauto
    have hF2_eq : srF1 μ e f (B ∪ R₂) R₁ c₁ t₀ - c₂ * srF1 μ e f B R₁ c₁ t₀ =
        p₀₀ + (p₁₀ + p₀₁) * t₀ + p₁₁ * t₀ ^ 2 := by
      dsimp only [srF1]
      rw [hUcomm, diagQuad_eq_quad μ hef (B ∪ R₁ ∪ R₂) t₀, diagQuad_eq_quad μ hef (B ∪ R₂) t₀,
          diagQuad_eq_quad μ hef (B ∪ R₁) t₀, diagQuad_eq_quad μ hef B t₀]
      dsimp only [p₀₀, p₁₀, p₀₁, p₁₁]
      rw [twoBlockEntry_eq_ie μ hR₁R₂ heR₁ hfR₁ heR₂ hfR₂ α₁ α₂ false false,
          twoBlockEntry_eq_ie μ hR₁R₂ heR₁ hfR₁ heR₂ hfR₂ α₁ α₂ true false,
          twoBlockEntry_eq_ie μ hR₁R₂ heR₁ hfR₁ heR₂ hfR₂ α₁ α₂ false true,
          twoBlockEntry_eq_ie μ hR₁R₂ heR₁ hfR₁ heR₂ hfR₂ α₁ α₂ true true]
      ring
    rw [hF2_eq] at hF2_le
    have hsq : (2 * p₁₁ * t₀ + (p₁₀ + p₀₁)) ^ 2 - ((p₁₀ + p₀₁) ^ 2 - 4 * p₀₀ * p₁₁) =
        4 * p₁₁ * (p₀₀ + (p₁₀ + p₀₁) * t₀ + p₁₁ * t₀ ^ 2) := by ring
    nlinarith only [sq_nonneg (2 * p₁₁ * t₀ + (p₁₀ + p₀₁)), hsq, hp₁₁, hF2_le]

/-- External field on `(e, f)`: multiplies `μ ω` by `λ` if `ω e = true`, and `λ⁻¹` if `ω f = true`. -/
noncomputable def srExtFieldEF {n : ℕ} (μ : (Fin n → Bool) → ℝ) (e f : Fin n) (lam : ℝ) : (Fin n → Bool) → ℝ :=
  fun ω => μ ω * (if ω e then lam else 1) * (if ω f then lam⁻¹ else 1)

lemma isStronglyRayleigh_extFieldEF {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    {e f : Fin n} (hef : e ≠ f) {lam : ℝ} (hlam : 0 < lam) :
    IsStronglyRayleigh n (srExtFieldEF μ e f lam) := by
  refine ⟨fun ω => mul_nonneg (mul_nonneg (hSR.1 ω) (by split_ifs; exact le_of_lt hlam; exact zero_le_one))
    (by split_ifs; exact inv_nonneg.mpr (le_of_lt hlam); exact zero_le_one), fun z hz => ?_⟩
  let z' : Fin n → ℂ := fun k =>
    if k = e then (lam : ℂ) * z e else if k = f then (lam⁻¹ : ℂ) * z f else z k
  have hEq : (∑ ω : Fin n → Bool, (srExtFieldEF μ e f lam ω : ℂ) * ∏ i : Fin n, if ω i then z i else 1) =
      ∑ ω : Fin n → Bool, (μ ω : ℂ) * ∏ i : Fin n, if ω i then z' i else 1 := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hf_mem : f ∈ (Finset.univ : Finset (Fin n)).erase e :=
      Finset.mem_erase.mpr ⟨hef.symm, Finset.mem_univ f⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e),
        ← Finset.mul_prod_erase (Finset.univ.erase e) _ hf_mem]
    symm
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e),
        ← Finset.mul_prod_erase (Finset.univ.erase e) _ hf_mem]
    have hrest : (∏ i ∈ (Finset.univ.erase e).erase f, if ω i then z' i else 1) =
        ∏ i ∈ (Finset.univ.erase e).erase f, if ω i then z i else 1 := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkf : k ≠ f := (Finset.mem_erase.mp hk).1
      have hke : k ≠ e := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [z', hke, hkf]
    rw [hrest]
    dsimp only [srExtFieldEF, z']
    cases hwe : ω e <;> cases hwf : ω f <;> simp [hef.symm] <;> ring
  rw [hEq]
  refine hSR.2 z' fun k => ?_
  dsimp only [z']
  split_ifs with hke hkf
  · rcases hz e with him | ⟨him0, hre⟩
    · left; simp [Complex.mul_im, mul_pos hlam him]
    · right; exact ⟨by simp [Complex.mul_im, him0], by simp [Complex.mul_re, him0]; exact mul_pos hlam hre⟩
  · have hlinv : 0 < lam⁻¹ := inv_pos.mpr hlam
    rcases hz f with him | ⟨him0, hre⟩
    · left; simp [Complex.mul_im, mul_pos hlinv him]
    · right; exact ⟨by simp [Complex.mul_im, him0], by simp [Complex.mul_re, him0]; exact mul_pos hlinv hre⟩
  · exact hz k

/-- Möbius perturbation on `(e, f)`: replaces `g(z_e, z_f, z_rest)` by
`(1 + ε z_e)(1 + ε z_f) g(z_e/(1 + ε z_e), z_f/(1 + ε z_f), z_rest)`. -/
def srMobiusEF {n : ℕ} (ε : ℝ) (e f : Fin n) (μ : (Fin n → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun ω =>
    μ ω
    + (if ω e = true then ε * μ (Function.update ω e false) else 0)
    + (if ω f = true then ε * μ (Function.update ω f false) else 0)
    + (if ω e = true ∧ ω f = true then ε ^ 2 * μ (Function.update (Function.update ω e false) f false) else 0)

lemma srMobiusEF_genPoly {n : ℕ} (ε : ℝ) {e f : Fin n} (hef : e ≠ f)
    (μ : (Fin n → Bool) → ℝ) (z : Fin n → ℂ)
    (he_ne : 1 + (ε : ℂ) * z e ≠ 0) (hf_ne : 1 + (ε : ℂ) * z f ≠ 0) :
    srEvalC (srMobiusEF ε e f μ) z =
      (1 + (ε : ℂ) * z e) * (1 + (ε : ℂ) * z f) *
        srEvalC μ (Function.update (Function.update z e (z e / (1 + (ε : ℂ) * z e)))
          f (z f / (1 + (ε : ℂ) * z f))) := by
  have h1 := srEvalC_decomp2 (srMobiusEF ε e f μ) hef z (z e) (z f)
  have hupd_id : Function.update (Function.update z e (z e)) f (z f) = z := by
    ext k; by_cases hkf : k = f; subst hkf; simp
    by_cases hke : k = e; subst hke; simp [hkf]; simp [hkf, hke]
  rw [hupd_id] at h1
  have h2 := srEvalC_decomp2 μ hef z (z e / (1 + (ε : ℂ) * z e)) (z f / (1 + (ε : ℂ) * z f))
  rw [h1, h2]
  set a := ∑ ω : Fin n → Bool, if ω e = false ∧ ω f = false then
    (μ ω : ℂ) * ∏ k ∈ (Finset.univ.erase e).erase f, if ω k then z k else 1 else 0
  set b := ∑ ω : Fin n → Bool, if ω e = true ∧ ω f = false then
    (μ ω : ℂ) * ∏ k ∈ (Finset.univ.erase e).erase f, if ω k then z k else 1 else 0
  set c := ∑ ω : Fin n → Bool, if ω e = false ∧ ω f = true then
    (μ ω : ℂ) * ∏ k ∈ (Finset.univ.erase e).erase f, if ω k then z k else 1 else 0
  set d := ∑ ω : Fin n → Bool, if ω e = true ∧ ω f = true then
    (μ ω : ℂ) * ∏ k ∈ (Finset.univ.erase e).erase f, if ω k then z k else 1 else 0
  have hflipE : ∀ (bf : Bool),
      (∑ ω : Fin n → Bool, if ω e = true ∧ ω f = bf then
        (μ (Function.update ω e false) : ℂ) * ∏ k ∈ (Finset.univ.erase e).erase f, if ω k then z k else 1 else 0) =
      (∑ ω : Fin n → Bool, if ω e = false ∧ ω f = bf then
        (μ ω : ℂ) * ∏ k ∈ (Finset.univ.erase e).erase f, if ω k then z k else 1 else 0) := by
    intro bf
    refine Fintype.sum_equiv (Equiv.mk (fun ω => Function.update ω e (!ω e))
      (fun ω => Function.update ω e (!ω e))
      (fun ω => by ext k; by_cases hk : k = e; subst hk; simp; simp [hk])
      (fun ω => by ext k; by_cases hk : k = e; subst hk; simp; simp [hk])) _ _ fun ω => ?_
    dsimp only [Equiv.coe_fn_mk]
    have hrest : (∏ k ∈ (Finset.univ.erase e).erase f, if Function.update ω e (!ω e) k then z k else 1) =
        ∏ k ∈ (Finset.univ.erase e).erase f, if ω k then z k else 1 :=
      Finset.prod_congr rfl fun k hk => by
        have hke : k ≠ e := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1; simp [hke]
    by_cases h : ω e = true ∧ ω f = bf
    · have h' : Function.update ω e (!ω e) e = false ∧ Function.update ω e (!ω e) f = bf := by
        simp [h.1, h.2, hef.symm]
      have hupd : Function.update ω e (!ω e) = Function.update ω e false := by
        ext k; by_cases hk : k = e; subst hk; simp [h.1]; simp [hk]
      rw [if_pos h, if_pos h', hrest, hupd]
    · have h' : ¬(Function.update ω e (!ω e) e = false ∧ Function.update ω e (!ω e) f = bf) := by
        intro ⟨h1, h2⟩; apply h
        simp only [Function.update_self, Bool.not_eq_false'] at h1
        simp only [Function.update_of_ne hef.symm] at h2; exact ⟨h1, h2⟩
      rw [if_neg h, if_neg h']
  have hflipF : ∀ (be : Bool),
      (∑ ω : Fin n → Bool, if ω e = be ∧ ω f = true then
        (μ (Function.update ω f false) : ℂ) * ∏ k ∈ (Finset.univ.erase e).erase f, if ω k then z k else 1 else 0) =
      (∑ ω : Fin n → Bool, if ω e = be ∧ ω f = false then
        (μ ω : ℂ) * ∏ k ∈ (Finset.univ.erase e).erase f, if ω k then z k else 1 else 0) := by
    intro be
    refine Fintype.sum_equiv (Equiv.mk (fun ω => Function.update ω f (!ω f))
      (fun ω => Function.update ω f (!ω f))
      (fun ω => by ext k; by_cases hk : k = f; subst hk; simp; simp [hk])
      (fun ω => by ext k; by_cases hk : k = f; subst hk; simp; simp [hk])) _ _ fun ω => ?_
    dsimp only [Equiv.coe_fn_mk]
    have hrest : (∏ k ∈ (Finset.univ.erase e).erase f, if Function.update ω f (!ω f) k then z k else 1) =
        ∏ k ∈ (Finset.univ.erase e).erase f, if ω k then z k else 1 :=
      Finset.prod_congr rfl fun k hk => by
        have hkf : k ≠ f := (Finset.mem_erase.mp hk).1; simp [hkf]
    by_cases h : ω e = be ∧ ω f = true
    · have h' : Function.update ω f (!ω f) e = be ∧ Function.update ω f (!ω f) f = false := by
        simp [h.1, h.2, hef]
      have hupd : Function.update ω f (!ω f) = Function.update ω f false := by
        ext k; by_cases hk : k = f; subst hk; simp [h.2]; simp [hk]
      rw [if_pos h, if_pos h', hrest, hupd]
    · have h' : ¬(Function.update ω f (!ω f) e = be ∧ Function.update ω f (!ω f) f = false) := by
        intro ⟨h1, h2⟩; apply h
        simp only [Function.update_of_ne hef] at h1
        simp only [Function.update_self, Bool.not_eq_false'] at h2; exact ⟨h1, h2⟩
      rw [if_neg h, if_neg h']
  have ha' : (∑ ω : Fin n → Bool, if ω e = false ∧ ω f = false then
      (srMobiusEF ε e f μ ω : ℂ) * ∏ k ∈ (Finset.univ.erase e).erase f, if ω k then z k else 1 else 0) = a := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : ω e = false ∧ ω f = false <;> simp [srMobiusEF, h]
  have hb' : (∑ ω : Fin n → Bool, if ω e = true ∧ ω f = false then
      (srMobiusEF ε e f μ ω : ℂ) * ∏ k ∈ (Finset.univ.erase e).erase f, if ω k then z k else 1 else 0) =
      b + (ε : ℂ) * a := by
    dsimp only [a, b]; rw [← hflipE false, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : ω e = true ∧ ω f = false
    · rw [if_pos h, if_pos h, if_pos h]; simp [srMobiusEF, h.1, h.2]; ring
    · rw [if_neg h, if_neg h, if_neg h]; ring
  have hc' : (∑ ω : Fin n → Bool, if ω e = false ∧ ω f = true then
      (srMobiusEF ε e f μ ω : ℂ) * ∏ k ∈ (Finset.univ.erase e).erase f, if ω k then z k else 1 else 0) =
      c + (ε : ℂ) * a := by
    dsimp only [a, c]; rw [← hflipF false, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : ω e = false ∧ ω f = true
    · rw [if_pos h, if_pos h, if_pos h]; simp [srMobiusEF, h.1, h.2]; ring
    · rw [if_neg h, if_neg h, if_neg h]; ring
  have hd' : (∑ ω : Fin n → Bool, if ω e = true ∧ ω f = true then
      (srMobiusEF ε e f μ ω : ℂ) * ∏ k ∈ (Finset.univ.erase e).erase f, if ω k then z k else 1 else 0) =
      d + (ε : ℂ) * c + (ε : ℂ) * b + (ε : ℂ) ^ 2 * a := by
    have hflipEF : (∑ ω : Fin n → Bool, if ω e = true ∧ ω f = true then
        (μ (Function.update (Function.update ω e false) f false) : ℂ) *
          ∏ k ∈ (Finset.univ.erase e).erase f, if ω k then z k else 1 else 0) = a := by
      let flipEF : (Fin n → Bool) → (Fin n → Bool) :=
        fun ω => Function.update (Function.update ω e (!ω e)) f (!ω f)
      refine Fintype.sum_equiv (Equiv.mk flipEF flipEF
        (fun ω => by ext k; by_cases hkf : k = f; subst hkf; simp [flipEF, hef.symm]
                     by_cases hke : k = e; subst hke; simp [flipEF, hkf]; simp [flipEF, hkf, hke])
        (fun ω => by ext k; by_cases hkf : k = f; subst hkf; simp [flipEF, hef.symm]
                     by_cases hke : k = e; subst hke; simp [flipEF, hkf]; simp [flipEF, hkf, hke])) _ _ fun ω => ?_
      dsimp only [Equiv.coe_fn_mk]
      have hrest : (∏ k ∈ (Finset.univ.erase e).erase f, if flipEF ω k then z k else 1) =
          ∏ k ∈ (Finset.univ.erase e).erase f, if ω k then z k else 1 :=
        Finset.prod_congr rfl fun k hk => by
          have hkf : k ≠ f := (Finset.mem_erase.mp hk).1
          have hke : k ≠ e := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [flipEF, hkf, hke]
      by_cases h : ω e = true ∧ ω f = true
      · have h' : flipEF ω e = false ∧ flipEF ω f = false := by simp [flipEF, h.1, h.2, hef]
        have hupd : flipEF ω = Function.update (Function.update ω e false) f false := by
          ext k; by_cases hkf : k = f; subst hkf; simp [flipEF, h.2]
          by_cases hke : k = e; subst hke; simp [flipEF, hkf, h.1]; simp [flipEF, hkf, hke]
        rw [if_pos h, if_pos h', hrest, hupd]
      · have h' : ¬(flipEF ω e = false ∧ flipEF ω f = false) := by
          intro ⟨h1, h2⟩; apply h
          simp only [flipEF, Function.update_of_ne hef, Function.update_self, Bool.not_eq_false'] at h1 h2
          exact ⟨h1, h2⟩
        rw [if_neg h, if_neg h']
    rw [← hflipEF]
    dsimp only [d, c, b]
    rw [← hflipE true, ← hflipF true]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : ω e = true ∧ ω f = true
    · rw [if_pos h, if_pos h, if_pos h, if_pos h, if_pos h]; simp [srMobiusEF, h.1, h.2]; ring
    · rw [if_neg h, if_neg h, if_neg h, if_neg h, if_neg h]; ring
  rw [ha', hb', hc', hd']
  have hme : (1 + (ε : ℂ) * z e) * (z e / (1 + (ε : ℂ) * z e)) = z e := mul_div_cancel₀ _ he_ne
  have hmf : (1 + (ε : ℂ) * z f) * (z f / (1 + (ε : ℂ) * z f)) = z f := mul_div_cancel₀ _ hf_ne
  linear_combination
    -(1 + (ε : ℂ) * z f) * b * hme
    - (1 + (ε : ℂ) * z e) * c * hmf
    - (1 + (ε : ℂ) * z f) * (z f / (1 + (ε : ℂ) * z f)) * d * hme
    - z e * d * hmf

lemma isStronglyRayleigh_mobiusEF {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hSR : IsStronglyRayleigh n μ)
    {e f : Fin n} (hef : e ≠ f) {ε : ℝ} (hε : 0 < ε) :
    IsStronglyRayleigh n (srMobiusEF ε e f μ) := by
  refine ⟨fun ω => by
    dsimp only [srMobiusEF]
    have h1 := hSR.1 ω
    have h2 : 0 ≤ (if ω e = true then ε * μ (Function.update ω e false) else 0) := by
      split_ifs; exact mul_nonneg (le_of_lt hε) (hSR.1 _); exact le_rfl
    have h3 : 0 ≤ (if ω f = true then ε * μ (Function.update ω f false) else 0) := by
      split_ifs; exact mul_nonneg (le_of_lt hε) (hSR.1 _); exact le_rfl
    have h4 : 0 ≤ (if ω e = true ∧ ω f = true then
        ε ^ 2 * μ (Function.update (Function.update ω e false) f false) else 0) := by
      split_ifs; exact mul_nonneg (sq_nonneg ε) (hSR.1 _); exact le_rfl
    linarith, fun z hz => ?_⟩
  have hmob : ∀ w : ℂ, (0 < w.im ∨ (w.im = 0 ∧ 0 < w.re)) →
      1 + (ε : ℂ) * w ≠ 0 ∧ (0 < (w / (1 + (ε : ℂ) * w)).im ∨
        ((w / (1 + (ε : ℂ) * w)).im = 0 ∧ 0 < (w / (1 + (ε : ℂ) * w)).re)) := by
    intro w hw
    rcases hw with him | ⟨him0, hre⟩
    · have hm := im_mobius_pos ε him
      exact ⟨hm.1, Or.inl hm.2⟩
    · have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simp [him0])
      have hpos : 0 < 1 + ε * w.re := by nlinarith only [hε, hre]
      have hne : 1 + (ε : ℂ) * w ≠ 0 := by rw [hw_eq]; exact_mod_cast (ne_of_gt hpos)
      refine ⟨hne, Or.inr ⟨?_, ?_⟩⟩
      · rw [hw_eq]
        have : (w.re : ℂ) / (1 + (ε : ℂ) * (w.re : ℂ)) = ((w.re / (1 + ε * w.re) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [this]; exact Complex.ofReal_im _
      · rw [hw_eq]
        have : (w.re : ℂ) / (1 + (ε : ℂ) * (w.re : ℂ)) = ((w.re / (1 + ε * w.re) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [this, Complex.ofReal_re]; exact div_pos hre hpos
  have hme := hmob (z e) (hz e)
  have hmf := hmob (z f) (hz f)
  change srEvalC (srMobiusEF ε e f μ) z ≠ 0
  rw [srMobiusEF_genPoly ε hef μ z hme.1 hmf.1]
  refine mul_ne_zero (mul_ne_zero hme.1 hmf.1) ?_
  refine hSR.2 _ fun k => ?_
  by_cases hkf : k = f
  · subst hkf; simpa using hmf.2
  · by_cases hke : k = e
    · subst hke; simpa [hkf] using hme.2
    · simpa [hkf, hke] using hz k

/-- **MAIN THEOREM — Goldman's Theorem 3 & Full `PF₂` Square `[0, 1]²` for ALL Strongly Rayleigh Measures**:
For EVERY (homogeneous or non-homogeneous) Strongly Rayleigh measure `μ : (Fin n → Bool) → ℝ`,
EVERY distinct `e ≠ f`, EVERY disjoint `R₁, R₂ : Finset (Fin n)` (disjoint from `{e, f}`), and
EVERY pair of weights `α₁, α₂ ∈ [0, 1]`,
`p₀₀(α₁, α₂) * p₁₁(α₁, α₂) ≤ p₁₀(α₁, α₂) * p₀₁(α₁, α₂)`. -/
theorem stronglyRayleigh_two_blocks_pf2_rr2 {n : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ) {e f : Fin n} (hef : e ≠ f)
    {R₁ R₂ : Finset (Fin n)} (hR₁R₂ : Disjoint R₁ R₂)
    (heR₁ : e ∉ R₁) (hfR₁ : f ∉ R₁) (heR₂ : e ∉ R₂) (hfR₂ : f ∉ R₂)
    {α₁ α₂ : ℝ} (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) :
    twoBlockEntry μ e f R₁ R₂ α₁ α₂ false false *
        twoBlockEntry μ e f R₁ R₂ α₁ α₂ true true ≤
      twoBlockEntry μ e f R₁ R₂ α₁ α₂ true false *
        twoBlockEntry μ e f R₁ R₂ α₁ α₂ false true := by
  let μ_eps (ε : ℝ) : (Fin n → Bool) → ℝ := srMobiusEF ε e f (srShift n ε μ)
  let a1e (ε : ℝ) : ℝ := (1 - ε) * α₁ + ε / 2
  let a2e (ε : ℝ) : ℝ := (1 - ε) * α₂ + ε / 2
  have hcont_shift : ∀ ω : Fin n → Bool, Continuous (fun ε : ℝ => srShift n ε μ ω) := by
    intro ω; dsimp only [srShift]
    refine continuous_finset_sum' _ _ fun τ _ => ?_
    split_ifs
    · exact continuous_const.mul (continuous_pow _)
    · exact continuous_const
  have hcont_μ : ∀ ω : Fin n → Bool, Continuous (fun ε : ℝ => μ_eps ε ω) := by
    intro ω; dsimp only [μ_eps, srMobiusEF]
    refine (((hcont_shift ω).add ?_).add ?_).add ?_
    · split_ifs; exact continuous_id.mul (hcont_shift _); exact continuous_const
    · split_ifs; exact continuous_id.mul (hcont_shift _); exact continuous_const
    · split_ifs; exact (continuous_pow 2).mul (hcont_shift _); exact continuous_const
  have hcont_a1 : Continuous a1e := by dsimp only [a1e]; fun_prop
  have hcont_a2 : Continuous a2e := by dsimp only [a2e]; fun_prop
  have hcont_entry (be bf : Bool) :
      Continuous (fun ε : ℝ => twoBlockEntry (μ_eps ε) e f R₁ R₂ (a1e ε) (a2e ε) be bf) := by
    dsimp only [twoBlockEntry]
    refine continuous_finset_sum' _ _ fun ω _ => ?_
    by_cases h : ω e = be ∧ ω f = bf
    · simp only [if_pos h]
      refine ((hcont_μ ω).mul ?_).mul ?_
      · by_cases p1 : ∃ i ∈ R₁, ω i = true
        · simp only [if_pos p1]; exact continuous_const
        · simp only [if_neg p1]; exact hcont_a1
      · by_cases p2 : ∃ j ∈ R₂, ω j = true
        · simp only [if_pos p2]; exact continuous_const
        · simp only [if_neg p2]; exact hcont_a2
    · simp only [if_neg h]; exact continuous_const
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioo 0 1),
      twoBlockEntry (μ_eps ε) e f R₁ R₂ (a1e ε) (a2e ε) false false *
        twoBlockEntry (μ_eps ε) e f R₁ R₂ (a1e ε) (a2e ε) true true ≤
      twoBlockEntry (μ_eps ε) e f R₁ R₂ (a1e ε) (a2e ε) true false *
        twoBlockEntry (μ_eps ε) e f R₁ R₂ (a1e ε) (a2e ε) false true := by
    filter_upwards [self_mem_nhdsWithin] with ε ⟨hε0, hε1⟩
    have hsh := isStronglyRayleigh_shift hSR hε0
    have hSRε : IsStronglyRayleigh n (μ_eps ε) := isStronglyRayleigh_mobiusEF hsh.1 hef hε0
    have ha1_0 : 0 < a1e ε := by dsimp only [a1e]; nlinarith
    have ha1_1 : a1e ε < 1 := by dsimp only [a1e]; nlinarith
    have ha2_0 : 0 ≤ a2e ε := by dsimp only [a2e]; nlinarith
    have ha2_1 : a2e ε ≤ 1 := by dsimp only [a2e]; nlinarith
    let ω_ef : Fin n → Bool := fun k => decide (k = e ∨ k = f)
    have hω_ef_pos : 0 < μ_eps ε ω_ef := by
      dsimp only [μ_eps, srMobiusEF]
      have h1 : 0 ≤ srShift n ε μ ω_ef := hsh.1.1 ω_ef
      have h2 : 0 ≤ (if ω_ef e = true then ε * srShift n ε μ (Function.update ω_ef e false) else 0) := by
        split_ifs; exact mul_nonneg (le_of_lt hε0) (hsh.1.1 _); exact le_rfl
      have h3 : 0 ≤ (if ω_ef f = true then ε * srShift n ε μ (Function.update ω_ef f false) else 0) := by
        split_ifs; exact mul_nonneg (le_of_lt hε0) (hsh.1.1 _); exact le_rfl
      have hupd0 : Function.update (Function.update ω_ef e false) f false = fun _ => false := by
        ext k; by_cases hkf : k = f; subst hkf; simp
        by_cases hke : k = e; subst hke; simp [hkf]; simp [ω_ef, hkf, hke]
      have h4 : 0 < (if ω_ef e = true ∧ ω_ef f = true then
          ε ^ 2 * srShift n ε μ (Function.update (Function.update ω_ef e false) f false) else 0) := by
        simp only [ω_ef, true_or, or_true, decide_true, and_self, ↓reduceIte]
        rw [hupd0]; exact mul_pos (pow_pos hε0 2) hsh.2
      linarith
    have hp2B : 0 < coeffEF (μ_eps ε) e f (((Finset.univ.erase e).erase f) \ (R₁ ∪ R₂)) true true := by
      dsimp only [coeffEF]
      refine Finset.sum_pos' (fun ω _ => ?_) ⟨ω_ef, Finset.mem_univ _, ?_⟩
      · split_ifs
        · exact hSRε.1 ω
        · exact le_rfl
      have hcond : ω_ef e = true ∧ ω_ef f = true ∧
          ∀ k, k ≠ e → k ≠ f → ω_ef k = true → k ∈ ((Finset.univ.erase e).erase f) \ (R₁ ∪ R₂) :=
        ⟨by simp [ω_ef], by simp [ω_ef], fun k hke hkf hwk => by simp [ω_ef, hke, hkf] at hwk⟩
      rw [if_pos hcond]; exact hω_ef_pos
    set p₀₀ := twoBlockEntry (μ_eps ε) e f R₁ R₂ (a1e ε) (a2e ε) false false
    set p₁₀ := twoBlockEntry (μ_eps ε) e f R₁ R₂ (a1e ε) (a2e ε) true false
    set p₀₁ := twoBlockEntry (μ_eps ε) e f R₁ R₂ (a1e ε) (a2e ε) false true
    set p₁₁ := twoBlockEntry (μ_eps ε) e f R₁ R₂ (a1e ε) (a2e ε) true true
    have hlam_bound : ∀ lam : ℝ, 0 < lam → 4 * p₀₀ * p₁₁ ≤ (lam * p₁₀ + lam⁻¹ * p₀₁) ^ 2 := by
      intro lam hlam
      have hSRl := isStronglyRayleigh_extFieldEF hSRε hef hlam
      have hp2Bl : 0 < coeffEF (srExtFieldEF (μ_eps ε) e f lam) e f
          (((Finset.univ.erase e).erase f) \ (R₁ ∪ R₂)) true true := by
        have hEq : coeffEF (srExtFieldEF (μ_eps ε) e f lam) e f
            (((Finset.univ.erase e).erase f) \ (R₁ ∪ R₂)) true true =
            coeffEF (μ_eps ε) e f (((Finset.univ.erase e).erase f) \ (R₁ ∪ R₂)) true true := by
          dsimp only [coeffEF, srExtFieldEF]
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases h : ω e = true ∧ ω f = true ∧
              ∀ k, k ≠ e → k ≠ f → ω k = true → k ∈ ((Finset.univ.erase e).erase f) \ (R₁ ∪ R₂)
          · rw [if_pos h, if_pos h, h.1, h.2.1]; simp [mul_assoc, mul_inv_cancel₀ (ne_of_gt hlam)]
          · rw [if_neg h, if_neg h]
        rw [hEq]; exact hp2B
      have hdisc := F2_disc_nonneg_sr hSRl hef hR₁R₂ heR₁ hfR₁ heR₂ hfR₂ ha1_0 ha1_1 ha2_0 ha2_1 hp2Bl
      have h00 : twoBlockEntry (srExtFieldEF (μ_eps ε) e f lam) e f R₁ R₂ (a1e ε) (a2e ε) false false = p₀₀ := by
        dsimp only [p₀₀, twoBlockEntry, srExtFieldEF]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : ω e = false ∧ ω f = false
        · rw [if_pos h, if_pos h, h.1, h.2]; simp
        · rw [if_neg h, if_neg h]
      have h11 : twoBlockEntry (srExtFieldEF (μ_eps ε) e f lam) e f R₁ R₂ (a1e ε) (a2e ε) true true = p₁₁ := by
        dsimp only [p₁₁, twoBlockEntry, srExtFieldEF]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : ω e = true ∧ ω f = true
        · rw [if_pos h, if_pos h, h.1, h.2]; simp [mul_assoc, mul_inv_cancel₀ (ne_of_gt hlam)]
        · rw [if_neg h, if_neg h]
      have h10 : twoBlockEntry (srExtFieldEF (μ_eps ε) e f lam) e f R₁ R₂ (a1e ε) (a2e ε) true false = lam * p₁₀ := by
        dsimp only [p₁₀, twoBlockEntry, srExtFieldEF]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : ω e = true ∧ ω f = false
        · rw [if_pos h, if_pos h, h.1, h.2]; simp; ring
        · rw [if_neg h, if_neg h, mul_zero]
      have h01 : twoBlockEntry (srExtFieldEF (μ_eps ε) e f lam) e f R₁ R₂ (a1e ε) (a2e ε) false true = lam⁻¹ * p₀₁ := by
        dsimp only [p₀₁, twoBlockEntry, srExtFieldEF]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : ω e = false ∧ ω f = true
        · rw [if_pos h, if_pos h, h.1, h.2]; simp; ring
        · rw [if_neg h, if_neg h, mul_zero]
      rw [h00, h11, h10, h01] at hdisc
      exact hdisc
    have hp₁₀_nn : 0 ≤ p₁₀ := Finset.sum_nonneg fun ω _ => by
      by_cases h : ω e = true ∧ ω f = false
      · rw [if_pos h]
        exact mul_nonneg (mul_nonneg (hSRε.1 ω) (by split_ifs <;> linarith)) (by split_ifs <;> linarith)
      · rw [if_neg h]
    have hp₀₁_nn : 0 ≤ p₀₁ := Finset.sum_nonneg fun ω _ => by
      by_cases h : ω e = false ∧ ω f = true
      · rw [if_pos h]
        exact mul_nonneg (mul_nonneg (hSRε.1 ω) (by split_ifs <;> linarith)) (by split_ifs <;> linarith)
      · rw [if_neg h]
    by_cases h10 : p₁₀ = 0
    · rw [h10, zero_mul]
      by_contra hgt; push Not at hgt
      let lam := p₀₁ + 1 + (p₀₁ + 1) / Real.sqrt (p₀₀ * p₁₁)
      have hlam_pos : 0 < lam := by positivity
      have hb := hlam_bound lam hlam_pos
      rw [h10, mul_zero, zero_add] at hb
      have h1 : lam⁻¹ * p₀₁ ≤ Real.sqrt (p₀₀ * p₁₁) := by
        rw [inv_mul_eq_div, div_le_iff₀ hlam_pos]
        have hsr : 0 < Real.sqrt (p₀₀ * p₁₁) := Real.sqrt_pos.mpr hgt
        have hmul : (p₀₁ + 1) / Real.sqrt (p₀₀ * p₁₁) * Real.sqrt (p₀₀ * p₁₁) = p₀₁ + 1 :=
          div_mul_cancel₀ _ (ne_of_gt hsr)
        dsimp only [lam]; nlinarith only [hmul, hsr, hp₀₁_nn]
      have h2 : (lam⁻¹ * p₀₁) ^ 2 ≤ p₀₀ * p₁₁ := by
        have hnn : 0 ≤ lam⁻¹ * p₀₁ := mul_nonneg (inv_nonneg.mpr (le_of_lt hlam_pos)) hp₀₁_nn
        nlinarith only [h1, hnn, Real.sq_sqrt (le_of_lt hgt)]
      linarith
    · by_cases h01 : p₀₁ = 0
      · rw [h01, mul_zero]
        by_contra hgt; push Not at hgt
        let lam := Real.sqrt (p₀₀ * p₁₁) / (p₁₀ + 1)
        have hlam_pos : 0 < lam := div_pos (Real.sqrt_pos.mpr hgt) (by linarith)
        have hb := hlam_bound lam hlam_pos
        rw [h01, mul_zero, add_zero] at hb
        have h1 : lam * p₁₀ ≤ Real.sqrt (p₀₀ * p₁₁) := by
          dsimp only [lam]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < p₁₀ + 1)]
          nlinarith only [Real.sqrt_pos.mpr hgt, hp₁₀_nn]
        have h2 : (lam * p₁₀) ^ 2 ≤ p₀₀ * p₁₁ := by
          have hnn : 0 ≤ lam * p₁₀ := mul_nonneg (le_of_lt hlam_pos) hp₁₀_nn
          nlinarith only [h1, hnn, Real.sq_sqrt (le_of_lt hgt)]
        linarith
      · have hp10_pos : 0 < p₁₀ := lt_of_le_of_ne hp₁₀_nn (Ne.symm h10)
        have hp01_pos : 0 < p₀₁ := lt_of_le_of_ne hp₀₁_nn (Ne.symm h01)
        let lam := Real.sqrt (p₀₁ / p₁₀)
        have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos hp01_pos hp10_pos)
        have hb := hlam_bound lam hlam_pos
        have hsq : lam ^ 2 = p₀₁ / p₁₀ := Real.sq_sqrt (le_of_lt (div_pos hp01_pos hp10_pos))
        have hval : (lam * p₁₀ + lam⁻¹ * p₀₁) ^ 2 = 4 * p₁₀ * p₀₁ := by
          have h1 : lam * p₁₀ = lam⁻¹ * p₀₁ := by
            have hne : lam ≠ 0 := ne_of_gt hlam_pos
            field_simp [hne, ne_of_gt hp10_pos]
            have : lam ^ 2 * p₁₀ = p₀₁ := by rw [hsq]; exact div_mul_cancel₀ _ (ne_of_gt hp10_pos)
            linarith
          have h2 : (lam * p₁₀) * (lam⁻¹ * p₀₁) = p₁₀ * p₀₁ := by
            field_simp [ne_of_gt hlam_pos]
          nlinarith only [h1, h2]
        rw [hval] at hb
        linarith
  have : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, zero_le_one⟩
  have hlim := le_of_tendsto_of_tendsto
    (((hcont_entry false false).mul (hcont_entry true true)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (((hcont_entry true false).mul (hcont_entry false true)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    hev
  have hμ0 : μ_eps 0 = μ := by
    ext ω; dsimp only [μ_eps, srMobiusEF, srShift]
    simp only [zero_mul, ite_self, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [Finset.sum_eq_single ω]
    · simp
    · intro τ _ hτω
      split_ifs with hle
      · have hne : (Finset.univ.filter fun i : Fin n => τ i = true ∧ ω i = false).card ≠ 0 := by
          intro h0
          have hemp := Finset.card_eq_zero.mp h0
          apply hτω; ext i
          cases hτi : τ i <;> cases hωi : ω i
          · rfl
          · exfalso; have := hle i hωi; rw [hτi] at this; cases this
          · exfalso; have hmem : i ∈ Finset.univ.filter (fun i : Fin n => τ i = true ∧ ω i = false) := by
              simp [hτi, hωi]
            rw [hemp] at hmem; exact Finset.notMem_empty i hmem
          · rfl
        simp [zero_pow hne]
      · rfl
    · simp
  have ha10 : a1e 0 = α₁ := by simp [a1e]
  have ha20 : a2e 0 = α₂ := by simp [a2e]
  dsimp only [Pi.mul_apply] at hlim
  rw [hμ0, ha10, ha20] at hlim
  exact hlim

/-- **COROLLARY — Goldman's Theorem 3 for ALL Strongly Rayleigh Measures**:
For EVERY Strongly Rayleigh measure `μ` on `{0, 1}^n` (homogeneous or non-homogeneous, including
non-determinantal measures such as symmetric exclusion processes), EVERY distinct `e ≠ f`, and
EVERY disjoint `R₁, R₂ : Finset (Fin n)` (disjoint from `{e, f}`), conditioning on the two
simultaneous non-Pólya–Schur events `|ω ∩ R₁| ≥ 1 ∧ |ω ∩ R₂| ≥ 1` preserves negative correlation
between `e` and `f`. -/
theorem stronglyRayleigh_goldman_theorem3 {n : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ) {e f : Fin n} (hef : e ≠ f)
    {R₁ R₂ : Finset (Fin n)} (hR₁R₂ : Disjoint R₁ R₂)
    (heR₁ : e ∉ R₁) (hfR₁ : f ∉ R₁) (heR₂ : e ∉ R₂) (hfR₂ : f ∉ R₂) :
    twoBlockEntry μ e f R₁ R₂ 0 0 false false *
        twoBlockEntry μ e f R₁ R₂ 0 0 true true ≤
      twoBlockEntry μ e f R₁ R₂ 0 0 true false *
        twoBlockEntry μ e f R₁ R₂ 0 0 false true :=
  stronglyRayleigh_two_blocks_pf2_rr2 hSR hef hR₁R₂ heR₁ hfR₁ heR₂ hfR₂
    le_rfl zero_le_one le_rfl zero_le_one

end IntervalUrns.StronglyRayleighGoldmanTwoBlocks
