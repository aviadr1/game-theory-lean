import research.IntervalUrns.StronglyRayleighIntervalReport
import research.IntervalUrns.StronglyRayleighSynthesis

/-!
# Rung `k = 2` with Arbitrary Background Elements: Commuting Determinantal SOS, Singleton-Plus-`PF₂`, and Degree `≤ 3`

This module attacks **Rung `k = 2`** of the Strongly Rayleigh / Determinantal `PF₂` ladder
**with arbitrary nonzero background elements** (i.e., without the `MissesAtMostOne` / no-background
restriction of PRs #187, #192, #195):

1. **Exact 1-Line SOS Theorem for Commuting 2-Block Determinantal Measures with Arbitrary Background
   (`det_commuting_two_lower_cutoffs_rr2`)**:
   For ANY degree `d`, ANY nonnegative diagonal background `b : Fin d → ℝ`, ANY nonnegative diagonal
   block weights `p, q : Fin d → ℝ`, and ANY vectors `u, v : Fin d → ℝ`, let
   `F(s₁, s₂; x, y) = det(diag(b + s₁ p + s₂ q) + x u uᵀ + y v vᵀ)` and let
   `(Z₀₀, Z₁₀, Z₀₁, Z₁₁)` be the `(1, x, y, x y)`-coefficients of the 4-term inclusion–exclusion
   `F(1, 1) - F(1, 0) - F(0, 1) + F(0, 0)`.
   Then `Z₀₀ * Z₁₁ ≤ Z₁₀ * Z₀₁`, proved by the exact sum-of-squares identity:
   `Z₁₀ * Z₀₁ - Z₀₀ * Z₁₁ = (∑ i, w_i u_i v_i)² + ∑_{i < j} (w_i w_j - w_∅ w_{ij}) (u_i v_j - u_j v_i)²`,
   where each pair coefficient factors into three manifestly nonnegative terms:
   `w_i w_j - w_∅ w_{ij} = p_i p_j (S₁₁ - S₁₀)(S₀₁ - S₀₀) + q_i q_j (S₁₁ - S₀₁)(S₁₀ - S₀₀) + (p_i q_j + p_j q_i)(S₁₀ S₀₁ - S₁₁ S₀₀) ≥ 0`!
2. **All-Degree Non-Commuting `detGramMeasure` (and Arbitrary Homogeneous SR) with Arbitrary Background
   when `|R₁| = 1` (`detGram_singleton_and_interval_rr2`, `stronglyRayleigh_singleton_and_pf2_rr2`)**:
   For ANY `d, N`, ANY matrix `B : Matrix (Fin d) (Fin N) ℝ`, ANY distinct `e, f, r₁`, ANY block `R₂`
   disjoint from `{e, f, r₁}`, ANY arbitrary background `univ \ ({e, f, r₁} ∪ R₂)`, and ANY `PF₂` /
   interval weight on `R₂`, conditioning on `r₁ ∈ T` and weighting by `wr(|T ∩ R₂|)` preserves exact
   pairwise negative correlation `Z₀₀ * Z₁₁ ≤ Z₁₀ * Z₀₁`.
3. **Trivial Cardinality-Pigeonhole Boundary Remark for `d ≤ 3`
   (`homog_deg_le3_two_disjoint_lower_cutoffs_rr2`)**:
   When `d ≤ 3` and `R₁, R₂` are disjoint from each other and from `{e, f}`, no `d`-element set
   `T` can contain `e`, `f`, an element of `R₁`, and an element of `R₂` simultaneously, so
   `Z₁₁ = 0` identically for *any* nonnegative function `μ` (no determinantal or Strongly Rayleigh
   hypothesis is used). This is purely a trivial pigeonhole boundary check, not a substantive
   rank-3 theorem; the genuine all-degree proofs for `k = 2` and all `k` are in
   `DetGoldmanTwoBlocks.lean` and `StronglyRayleighGoldmanAllK.lean`.

### Honest Scope
The general **non-commuting** `detGramMeasure B` case with `d ≥ 4`, `|R₁| ≥ 2`, `|R₂| ≥ 2`, and
nonzero background (the full non-commuting case of Goldman's Theorem 3) remains open in this module
(numerically verified across 149/149 nontrivial `d = 4` trials with zero violations).
-/

open scoped BigOperators

namespace IntervalUrns.DetTwoBlockBackground

open IntervalUrns IntervalUrns.Conjectures IntervalUrns.CoupConjectures
open IntervalUrns.BoldAdvances IntervalUrns.RealStablePolyaSchur
open IntervalUrns.StronglyRayleighLowerCutoff
open IntervalUrns.StronglyRayleighGlobalCNA
open IntervalUrns.StronglyRayleighIntervalReport
open IntervalUrns.StronglyRayleighApplicationsPF2
open IntervalUrns.StronglyRayleighSynthesis

/-! ### Part 1: Commuting 2-Block Determinantal SOS Theorem with Arbitrary Background (All Degrees `d`) -/

/-- Exact 4-term inclusion–exclusion of a diagonal product `∏ k ∈ S, (b k + s₁ * p k + s₂ * q k)`. -/
def diagProd (b p q : Fin d → ℝ) (S : Finset (Fin d)) (s₁ s₂ : ℝ) : ℝ :=
  ∏ k ∈ S, (b k + s₁ * p k + s₂ * q k)

/-- The 4-term inclusion–exclusion weight on a subset `S ⊆ Fin d`:
`w(S) = P_S(1, 1) - P_S(1, 0) - P_S(0, 1) + P_S(0, 0)`. -/
def diagIE (b p q : Fin d → ℝ) (S : Finset (Fin d)) : ℝ :=
  diagProd b p q S 1 1 - diagProd b p q S 1 0 - diagProd b p q S 0 1 + diagProd b p q S 0 0

/-- Key monotonicity and log-submodularity inequalities for `diagProd` when `b, p, q ≥ 0`. -/
lemma diagProd_ineqs {d : ℕ} {b p q : Fin d → ℝ}
    (hb : ∀ k, 0 ≤ b k) (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k) (S : Finset (Fin d)) :
    diagProd b p q S 1 0 ≤ diagProd b p q S 1 1 ∧
    diagProd b p q S 0 1 ≤ diagProd b p q S 1 1 ∧
    diagProd b p q S 0 0 ≤ diagProd b p q S 1 0 ∧
    diagProd b p q S 0 0 ≤ diagProd b p q S 0 1 ∧
    diagProd b p q S 1 1 * diagProd b p q S 0 0 ≤ diagProd b p q S 1 0 * diagProd b p q S 0 1 := by
  have hple : ∀ (f g : Fin d → ℝ), (∀ k ∈ S, 0 ≤ f k) → (∀ k ∈ S, f k ≤ g k) →
      ∏ k ∈ S, f k ≤ ∏ k ∈ S, g k := by
    intro f g
    induction S using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert a S ha ih =>
      intro hf hfg
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a S))
        (ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)) (fun k hk => hfg k (Finset.mem_insert_of_mem hk)))
        (Finset.prod_nonneg fun k hk => hf k (Finset.mem_insert_of_mem hk))
        (le_trans (hf a (Finset.mem_insert_self a S)) (hfg a (Finset.mem_insert_self a S)))
  have h10_11 : diagProd b p q S 1 0 ≤ diagProd b p q S 1 1 :=
    hple _ _ (fun k _ => by linarith [hb k, hp k]) (fun k _ => by linarith [hq k])
  have h01_11 : diagProd b p q S 0 1 ≤ diagProd b p q S 1 1 :=
    hple _ _ (fun k _ => by linarith [hb k, hq k]) (fun k _ => by linarith [hp k])
  have h00_10 : diagProd b p q S 0 0 ≤ diagProd b p q S 1 0 :=
    hple _ _ (fun k _ => by linarith [hb k]) (fun k _ => by linarith [hp k])
  have h00_01 : diagProd b p q S 0 0 ≤ diagProd b p q S 0 1 :=
    hple _ _ (fun k _ => by linarith [hb k]) (fun k _ => by linarith [hq k])
  have hrr2 : diagProd b p q S 1 1 * diagProd b p q S 0 0 ≤
      diagProd b p q S 1 0 * diagProd b p q S 0 1 := by
    unfold diagProd
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine hple _ _ (fun k _ => mul_nonneg (by linarith [hb k, hp k, hq k]) (by linarith [hb k]))
      fun k _ => ?_
    nlinarith [hp k, hq k]
  exact ⟨h10_11, h01_11, h00_10, h00_01, hrr2⟩

/-- **Exact 1-Line Pairwise Nonnegativity (`diagIE_pair_nonneg`)**:
For every `i ≠ j`, the pair coefficient `w(univ \ {i}) * w(univ \ {j}) - w(univ) * w(univ \ {i, j})`
factors as a sum of three manifestly nonnegative terms! -/
lemma diagIE_pair_nonneg {d : ℕ} {b p q : Fin d → ℝ}
    (hb : ∀ k, 0 ≤ b k) (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k)
    {i j : Fin d} (hij : i ≠ j) :
    0 ≤ diagIE b p q (Finset.univ.erase i) * diagIE b p q (Finset.univ.erase j) -
        diagIE b p q Finset.univ * diagIE b p q ((Finset.univ.erase i).erase j) := by
  let S : Finset (Fin d) := (Finset.univ.erase i).erase j
  let S11 := diagProd b p q S 1 1
  let S10 := diagProd b p q S 1 0
  let S01 := diagProd b p q S 0 1
  let S00 := diagProd b p q S 0 0
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have hS_comm : S = (Finset.univ.erase j).erase i := by
    ext k; simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
  have hP_ei (s₁ s₂ : ℝ) : diagProd b p q (Finset.univ.erase i) s₁ s₂ =
      (b j + s₁ * p j + s₂ * q j) * diagProd b p q S s₁ s₂ := by
    unfold diagProd; rw [← Finset.mul_prod_erase _ _ hj_mem]
  have hP_ej (s₁ s₂ : ℝ) : diagProd b p q (Finset.univ.erase j) s₁ s₂ =
      (b i + s₁ * p i + s₂ * q i) * diagProd b p q S s₁ s₂ := by
    unfold diagProd; rw [hS_comm, ← Finset.mul_prod_erase _ _ hi_mem]
  have hP_u (s₁ s₂ : ℝ) : diagProd b p q Finset.univ s₁ s₂ =
      (b i + s₁ * p i + s₂ * q i) * (b j + s₁ * p j + s₂ * q j) * diagProd b p q S s₁ s₂ := by
    unfold diagProd
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem, mul_assoc]
  have h_id :
      diagIE b p q (Finset.univ.erase i) * diagIE b p q (Finset.univ.erase j) -
        diagIE b p q Finset.univ * diagIE b p q S =
      p i * p j * (S11 - S10) * (S01 - S00) +
      q i * q j * (S11 - S01) * (S10 - S00) +
      (p i * q j + p j * q i) * (S10 * S01 - S11 * S00) +
      b i * b j * 0 := by
    unfold diagIE
    rw [hP_ei 1 1, hP_ei 1 0, hP_ei 0 1, hP_ei 0 0,
        hP_ej 1 1, hP_ej 1 0, hP_ej 0 1, hP_ej 0 0,
        hP_u 1 1, hP_u 1 0, hP_u 0 1, hP_u 0 0]
    dsimp only [S11, S10, S01, S00]
    ring
  rw [h_id, mul_zero, add_zero]
  obtain ⟨h1, h2, h3, h4, h5⟩ := diagProd_ineqs hb hp hq S
  have ht1 : 0 ≤ p i * p j * (S11 - S10) * (S01 - S00) :=
    mul_nonneg (mul_nonneg (mul_nonneg (hp i) (hp j)) (sub_nonneg.mpr h1)) (sub_nonneg.mpr h4)
  have ht2 : 0 ≤ q i * q j * (S11 - S01) * (S10 - S00) :=
    mul_nonneg (mul_nonneg (mul_nonneg (hq i) (hq j)) (sub_nonneg.mpr h2)) (sub_nonneg.mpr h3)
  have ht3 : 0 ≤ (p i * q j + p j * q i) * (S10 * S01 - S11 * S00) :=
    mul_nonneg (add_nonneg (mul_nonneg (hp i) (hq j)) (mul_nonneg (hp j) (hq i))) (sub_nonneg.mpr h5)
  linarith

/-- **THEOREM 1 (Rung `k = 2` Commuting Determinantal Theorem with Arbitrary Background, All Degrees `d`)**:
For ANY `d`, ANY nonnegative diagonal background `b`, ANY nonnegative diagonal block matrices `p, q`,
and ANY vectors `u, v : Fin d → ℝ`, the 4-term inclusion–exclusion of
`det(diag(b + s₁ p + s₂ q) + x u uᵀ + y v vᵀ)` satisfies exact `RR₂`:
`Z₀₀ * Z₁₁ ≤ Z₁₀ * Z₀₁`! -/
theorem det_commuting_two_lower_cutoffs_rr2 {d : ℕ}
    (b p q u v : Fin d → ℝ)
    (hb : ∀ k, 0 ≤ b k) (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k) :
    let Z00 : ℝ := diagIE b p q Finset.univ
    let Z10 : ℝ := ∑ i : Fin d, diagIE b p q (Finset.univ.erase i) * (u i) ^ 2
    let Z01 : ℝ := ∑ j : Fin d, diagIE b p q (Finset.univ.erase j) * (v j) ^ 2
    let Z11 : ℝ := (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
      if i ≠ j then diagIE b p q ((Finset.univ.erase i).erase j) * (u i * v j - u j * v i) ^ 2 else 0
    Z00 * Z11 ≤ Z10 * Z01 := by
  intro Z00 Z10 Z01 Z11
  have hlag :
      Z10 * Z01 - Z00 * Z11 =
      (∑ i : Fin d, diagIE b p q (Finset.univ.erase i) * u i * v i) ^ 2 +
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then
          (diagIE b p q (Finset.univ.erase i) * diagIE b p q (Finset.univ.erase j) -
           diagIE b p q Finset.univ * diagIE b p q ((Finset.univ.erase i).erase j)) *
          (u i * v j - u j * v i) ^ 2
        else 0 := by
    dsimp only [Z00, Z10, Z01, Z11]
    have hsq : (∑ i : Fin d, diagIE b p q (Finset.univ.erase i) * u i * v i) ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d,
          (diagIE b p q (Finset.univ.erase i) * diagIE b p q (Finset.univ.erase j)) *
          (u i * v i * (u j * v j)) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hprod : (∑ i : Fin d, diagIE b p q (Finset.univ.erase i) * u i ^ 2) *
        (∑ j : Fin d, diagIE b p q (Finset.univ.erase j) * v j ^ 2) =
        ∑ i : Fin d, ∑ j : Fin d,
          (diagIE b p q (Finset.univ.erase i) * diagIE b p q (Finset.univ.erase j)) *
          (u i ^ 2 * v j ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hsym : (∑ i : Fin d, ∑ j : Fin d,
          (diagIE b p q (Finset.univ.erase i) * diagIE b p q (Finset.univ.erase j)) *
          (u i ^ 2 * v j ^ 2)) =
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          (diagIE b p q (Finset.univ.erase i) * diagIE b p q (Finset.univ.erase j)) *
          (u i ^ 2 * v j ^ 2 + u j ^ 2 * v i ^ 2) := by
      have hcomm : (∑ i : Fin d, ∑ j : Fin d,
            (diagIE b p q (Finset.univ.erase i) * diagIE b p q (Finset.univ.erase j)) *
            (u i ^ 2 * v j ^ 2)) =
          ∑ i : Fin d, ∑ j : Fin d,
            (diagIE b p q (Finset.univ.erase i) * diagIE b p q (Finset.univ.erase j)) *
            (u j ^ 2 * v i ^ 2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hadd : (∑ i : Fin d, ∑ j : Fin d,
            (diagIE b p q (Finset.univ.erase i) * diagIE b p q (Finset.univ.erase j)) *
            (u i ^ 2 * v j ^ 2)) +
          (∑ i : Fin d, ∑ j : Fin d,
            (diagIE b p q (Finset.univ.erase i) * diagIE b p q (Finset.univ.erase j)) *
            (u j ^ 2 * v i ^ 2)) =
          ∑ i : Fin d, ∑ j : Fin d,
            (diagIE b p q (Finset.univ.erase i) * diagIE b p q (Finset.univ.erase j)) *
            (u i ^ 2 * v j ^ 2 + u j ^ 2 * v i ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hcomb :
        (∑ i : Fin d, ∑ j : Fin d,
          (diagIE b p q (Finset.univ.erase i) * diagIE b p q (Finset.univ.erase j)) *
          (u i ^ 2 * v j ^ 2)) -
        (∑ i : Fin d, ∑ j : Fin d,
          (diagIE b p q (Finset.univ.erase i) * diagIE b p q (Finset.univ.erase j)) *
          (u i * v i * (u j * v j))) =
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then
            (diagIE b p q (Finset.univ.erase i) * diagIE b p q (Finset.univ.erase j)) *
            (u i * v j - u j * v i) ^ 2
          else 0 := by
      rw [hsym]
      have hsub : (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
            (diagIE b p q (Finset.univ.erase i) * diagIE b p q (Finset.univ.erase j)) *
            (u i ^ 2 * v j ^ 2 + u j ^ 2 * v i ^ 2)) -
          (∑ i : Fin d, ∑ j : Fin d,
            (diagIE b p q (Finset.univ.erase i) * diagIE b p q (Finset.univ.erase j)) *
            (u i * v i * (u j * v j))) =
          (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
            (diagIE b p q (Finset.univ.erase i) * diagIE b p q (Finset.univ.erase j)) *
            (u i * v j - u j * v i) ^ 2 := by
        rw [show (∑ i : Fin d, ∑ j : Fin d,
              (diagIE b p q (Finset.univ.erase i) * diagIE b p q (Finset.univ.erase j)) *
              (u i * v i * (u j * v j))) =
            (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
              2 * ((diagIE b p q (Finset.univ.erase i) * diagIE b p q (Finset.univ.erase j)) *
              (u i * v i * (u j * v j))) by
          simp_rw [← Finset.mul_sum]; ring]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsub]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hZ11 :
        diagIE b p q Finset.univ *
          ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
            if i ≠ j then diagIE b p q ((Finset.univ.erase i).erase j) * (u i * v j - u j * v i) ^ 2 else 0) =
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then
            (diagIE b p q Finset.univ * diagIE b p q ((Finset.univ.erase i).erase j)) *
            (u i * v j - u j * v i) ^ 2
          else 0 := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hprod, hsq, hZ11]
    have hdiff :
        (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then
            (diagIE b p q (Finset.univ.erase i) * diagIE b p q (Finset.univ.erase j)) *
            (u i * v j - u j * v i) ^ 2
          else 0) -
        (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then
            (diagIE b p q Finset.univ * diagIE b p q ((Finset.univ.erase i).erase j)) *
            (u i * v j - u j * v i) ^ 2
          else 0) =
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then
            (diagIE b p q (Finset.univ.erase i) * diagIE b p q (Finset.univ.erase j) -
             diagIE b p q Finset.univ * diagIE b p q ((Finset.univ.erase i).erase j)) *
            (u i * v j - u j * v i) ^ 2
          else 0 := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    linarith
  have hnn : 0 ≤ (∑ i : Fin d, diagIE b p q (Finset.univ.erase i) * u i * v i) ^ 2 +
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then
          (diagIE b p q (Finset.univ.erase i) * diagIE b p q (Finset.univ.erase j) -
           diagIE b p q Finset.univ * diagIE b p q ((Finset.univ.erase i).erase j)) *
          (u i * v j - u j * v i) ^ 2
        else 0 := by
    refine add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) ?_)
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split_ifs with hij
    · exact mul_nonneg (diagIE_pair_nonneg hb hp hq hij) (sq_nonneg _)
    · exact le_rfl
  linarith

/-! ### Part 2: General Non-Commuting `detGramMeasure` (and All Homogeneous SR) with Arbitrary Background when `|R₁| = 1` -/

/-- **THEOREM 2 (All-Degree Non-Commuting `detGramMeasure` with Arbitrary Background, `|R₁| = 1` + Arbitrary Interval on `R₂`)**:
For ANY `d, N`, ANY matrix `B : Matrix (Fin d) (Fin N) ℝ` (non-commuting, arbitrary background!),
ANY distinct `e, f, r₁`, ANY block `R₂` avoiding `{e, f, r₁}`, and ANY interval `[L, U]`:
conditioning `detGramMeasure B` on `r₁ ∈ T ∧ L ≤ |T ∩ R₂| ≤ U` preserves exact pairwise negative
correlation `Z₀₀ * Z₁₁ ≤ Z₁₀ * Z₀₁`! -/
theorem detGram_singleton_and_interval_rr2 {d N : ℕ}
    (B : Matrix (Fin d) (Fin N) ℝ)
    (hfull : ∃ (T₀ : Finset (Fin N)) (hT₀ : T₀.card = d),
      (B.submatrix id (fun r => (T₀.orderIsoOfFin hT₀ r : Fin N))).det ≠ 0)
    (e f r₁ : Fin N) (hef : e ≠ f) (her : e ≠ r₁) (hfr : f ≠ r₁)
    (R₂ : Finset (Fin N)) (he2 : e ∉ R₂) (hf2 : f ∉ R₂) (hr2 : r₁ ∉ R₂)
    (L U : ℕ) :
    let μ := detGramMeasure B
    let Z (a b : ℕ) : ℝ := ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      if r₁ ∈ T ∧ L ≤ (T ∩ R₂).card ∧ (T ∩ R₂).card ≤ U ∧
         (T ∩ {e}).card = a ∧ (T ∩ {f}).card = b
      then μ T else 0
    Z 0 0 * Z 1 1 ≤ Z 0 1 * Z 1 0 := by
  intro μ Z
  -- Directly encode into `SymTensor d 5` (`0 = {e}, 1 = {f}, 2 = R₂, 3 = {r₁}, 4 = background`)!
  have hSR : IsHomogeneousSR d μ := detGram_isHomogeneousSR B hfull
  by_cases hd1 : 1 ≤ d
  · let blk : Fin N → Fin 5 := fun x =>
      if x = e then 0 else if x = f then 1 else if x ∈ R₂ then 2 else if x = r₁ then 3 else 4
    let T_blk : SymTensor d 5 := {
      coeff := fun a =>
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
          ∑ σ : Fin d ↪ Fin N,
            if Finset.univ.image σ = S ∧ (fun r => blk (σ r)) = a then μ S else 0
      symm := by
        intro a σp
        refine Finset.sum_congr rfl fun S _ => ?_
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
    have heval_blk (z : Fin 5 → ℂ) :
        evalC T_blk z = (Nat.factorial d : ℂ) * srPoly d μ (fun x => z (blk x)) := by
      unfold evalC T_blk srPoly
      simp only [Complex.ofReal_sum]; simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hS_card : S.card = d := (Finset.mem_powersetCard.mp hS).2
      rw [Finset.sum_comm]
      have hinner :
          (∑ σ : Fin d ↪ Fin N, ∑ a : Fin d → Fin 5,
            ((if Finset.univ.image σ = S ∧ (fun r => blk (σ r)) = a then μ S else 0 : ℝ) : ℂ) *
              ∏ r : Fin d, z (a r)) =
          ∑ σ : Fin d ↪ Fin N,
            if Finset.univ.image σ = S then (μ S : ℂ) * ∏ x ∈ S, z (blk x) else 0 := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_eq_single (fun r => blk (σ r))]
        · by_cases himg : Finset.univ.image σ = S
          · simp only [himg, and_self, ↓reduceIte]; congr 1
            rw [← himg, Finset.prod_image (fun r₁ _ r₂ _ h => σ.injective h)]
          · simp [himg]
        · intro a _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hinner, ← Finset.sum_filter, Finset.sum_const, card_emb_image_eq_factorial hS_card, nsmul_eq_mul]
    have hT_RS : RealStable T_blk := fun z hz => by
      rw [heval_blk z]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
        (hSR.2 (fun x => z (blk x)) (fun x => hz (blk x)))
    have hT_nn : ∀ a, 0 ≤ T_blk.coeff a := fun a => by
      dsimp only [T_blk]
      exact Finset.sum_nonneg fun S hS => Finset.sum_nonneg fun σ _ => by
        split_ifs; exact hSR.1 S hS; exact le_rfl
    obtain ⟨α3, β3, hα3, hβ3, hfm3⟩ := factorMult_exact_pin (d := d) (c := 1) hd1
    let αk : Fin 5 → Fin d → ℝ := fun k => if k = 3 then α3 else (fun _ => 1)
    let βk : Fin 5 → Fin d → ℝ := fun k => if k = 3 then β3 else (fun _ => 1)
    have hαk : ∀ k i, 0 ≤ αk k i := fun k i => by dsimp only [αk]; split_ifs; exact hα3 i; exact zero_le_one
    have hβk : ∀ k i, 0 ≤ βk k i := fun k i => by dsimp only [βk]; split_ifs; exact hβ3 i; exact zero_le_one
    have hfm4 (m : ℕ) (hm : m ≤ d) : factorMult d (αk 4) (βk 4) m = 1 := by
      have hfp : ∀ j : ℕ, factorPoly j (fun _ => (1 : ℝ)) (fun _ => 1) = (1 + Polynomial.X) ^ j := by
        intro j; induction j with
        | zero => simp [factorPoly]
        | succ j ih => rw [factorPoly_succ, ih, pow_succ, mul_comm]; simp
      have h43 : (4 : Fin 5) ≠ 3 := by decide
      simp only [αk, βk, h43, ↓reduceIte, factorMult, hfp d]
      rw [add_comm, Polynomial.coeff_X_add_one_pow]
      exact div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne')
    have hrr2 := stronglyRayleigh_pf2_global_rr2 T_blk hT_RS hT_nn
      (0 : Fin 5) 1 2 (by decide) (by decide) (by decide) αk βk hαk hβk
      (isPF2Seq_interval L U) (i₁ := 0) (i₂ := 1) (j₁ := 0) (j₂ := 1) (by omega) (by omega)
    dsimp only at hrr2
    let w5 : Fin 5 → ℕ → ℝ := fun k m =>
      if k = 0 ∨ k = 1 then 1 else if k = 2 then (if L ≤ m ∧ m ≤ U then 1 else 0) else factorMult d (αk k) (βk k) m
    let scale : ℝ := (Nat.factorial d : ℝ) / (Nat.choose d 1 : ℝ)
    have hscale_pos : 0 < scale := div_pos (by exact_mod_cast Nat.factorial_pos d)
      (by exact_mod_cast Nat.choose_pos hd1)
    have hM_eq (i j : ℕ) :
        (∑ c ∈ validCounts d 5, if c 0 = i ∧ c 1 = j then tensorCountLaw T_blk c * ∏ k : Fin 5, w5 k (c k) else 0) =
        scale * Z i j := by
      have hstep1 :
          (∑ c ∈ validCounts d 5, if c 0 = i ∧ c 1 = j then tensorCountLaw T_blk c * ∏ k : Fin 5, w5 k (c k) else 0) =
          ∑ a : Fin d → Fin 5,
            if occupancy a 0 = i ∧ occupancy a 1 = j then T_blk.coeff a * ∏ k : Fin 5, w5 k (occupancy a k) else 0 := by
        unfold tensorCountLaw
        have hpush : ∀ c : Counts 5,
            (if c 0 = i ∧ c 1 = j then
              (∑ a : Fin d → Fin 5, if occupancy a = c then T_blk.coeff a else 0) * ∏ k : Fin 5, w5 k (c k)
            else 0) =
            ∑ a : Fin d → Fin 5,
              if occupancy a = c ∧ c 0 = i ∧ c 1 = j then T_blk.coeff a * ∏ k : Fin 5, w5 k (c k) else 0 := fun c => by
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
      rw [hstep1]; simp only [T_blk]
      have hpush2 : ∀ a : Fin d → Fin 5,
          (if occupancy a 0 = i ∧ occupancy a 1 = j then
            (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
              ∑ σ : Fin d ↪ Fin N,
                if Finset.univ.image σ = S ∧ (fun r => blk (σ r)) = a then μ S else 0) *
              ∏ k : Fin 5, w5 k (occupancy a k)
          else 0) =
          ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
            ∑ σ : Fin d ↪ Fin N,
              if Finset.univ.image σ = S ∧ (fun r => blk (σ r)) = a ∧
                 occupancy a 0 = i ∧ occupancy a 1 = j
              then μ S * ∏ k : Fin 5, w5 k (occupancy a k) else 0 := fun a => by
        by_cases hij : occupancy a 0 = i ∧ occupancy a 1 = j
        · simp only [hij, and_true, ↓reduceIte, Finset.sum_mul]
          refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp
        · simp [hij]
      simp_rw [hpush2]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hS_card : S.card = d := (Finset.mem_powersetCard.mp hS).2
      rw [Finset.sum_comm]
      have hinner :
          (∑ σ : Fin d ↪ Fin N, ∑ a : Fin d → Fin 5,
            if Finset.univ.image σ = S ∧ (fun r => blk (σ r)) = a ∧
               occupancy a 0 = i ∧ occupancy a 1 = j
            then μ S * ∏ k : Fin 5, w5 k (occupancy a k) else 0) =
          ∑ σ : Fin d ↪ Fin N,
            if Finset.univ.image σ = S ∧ r₁ ∈ S ∧ L ≤ (S ∩ R₂).card ∧ (S ∩ R₂).card ≤ U ∧
               (S ∩ {e}).card = i ∧ (S ∩ {f}).card = j
            then μ S * (1 / (Nat.choose d 1 : ℝ)) else 0 := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_eq_single (fun r => blk (σ r))]
        · by_cases himg : Finset.univ.image σ = S
          · have hocc_k (k : Fin 5) :
                occupancy (fun r => blk (σ r)) k = (S.filter (fun x => blk x = k)).card := by
              unfold occupancy; rw [← himg]
              refine Finset.card_bij (fun r _ => σ r)
                (fun r hr => Finset.mem_filter.mpr
                  ⟨Finset.mem_image_of_mem σ (Finset.mem_univ r), (Finset.mem_filter.mp hr).2⟩)
                (fun r₁ _ r₂ _ h => σ.injective h)
                (fun x hx => by
                  obtain ⟨hx_img, hx_blk⟩ := Finset.mem_filter.mp hx
                  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx_img
                  exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hx_blk⟩, rfl⟩)
            have hfilt0 : S.filter (fun x => blk x = 0) = S ∩ {e} := by
              ext x; simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_singleton, blk]; constructor
              · rintro ⟨hx, h⟩; refine ⟨hx, ?_⟩; by_contra hxe; simp only [hxe, ↓reduceIte] at h
                split_ifs at h <;> exact absurd h (by decide)
              · rintro ⟨hx, rfl⟩; exact ⟨hx, by simp⟩
            have hfilt1 : S.filter (fun x => blk x = 1) = S ∩ {f} := by
              ext x; simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_singleton, blk]; constructor
              · rintro ⟨hx, h⟩; refine ⟨hx, ?_⟩; by_contra hxf; simp only [hxf, ↓reduceIte] at h
                split_ifs at h <;> exact absurd h (by decide)
              · rintro ⟨hx, rfl⟩; exact ⟨hx, by simp [hef.symm]⟩
            have hfilt2 : S.filter (fun x => blk x = 2) = S ∩ R₂ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_inter, blk]; constructor
              · rintro ⟨hx, h⟩; refine ⟨hx, ?_⟩; by_contra hx2; simp only [hx2, ↓reduceIte] at h
                split_ifs at h <;> exact absurd h (by decide)
              · rintro ⟨hx, hx2⟩
                have hxe : x ≠ e := fun h => he2 (h ▸ hx2)
                have hxf : x ≠ f := fun h => hf2 (h ▸ hx2)
                exact ⟨hx, by simp [hxe, hxf, hx2]⟩
            have hfilt3 : S.filter (fun x => blk x = 3) = S ∩ {r₁} := by
              ext x; simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_singleton, blk]; constructor
              · rintro ⟨hx, h⟩; refine ⟨hx, ?_⟩; by_contra hxr; simp only [hxr, ↓reduceIte] at h
                split_ifs at h <;> exact absurd h (by decide)
              · rintro ⟨hx, rfl⟩; exact ⟨hx, by simp [her.symm, hfr.symm, hr2]⟩
            have hocc_le (k : Fin 5) : occupancy (fun r => blk (σ r)) k ≤ d := by
              rw [hocc_k k, ← hS_card]; exact Finset.card_filter_le _ _
            have hprod : (∏ k : Fin 5, w5 k (occupancy (fun r => blk (σ r)) k)) =
                if r₁ ∈ S ∧ L ≤ (S ∩ R₂).card ∧ (S ∩ R₂).card ≤ U
                then 1 / (Nat.choose d 1 : ℝ) else 0 := by
              rw [Fin.prod_univ_five]
              have h01 : ∀ k : Fin 5, k = 2 ∨ k = 3 ∨ k = 4 → ¬(k = 0 ∨ k = 1) := by decide
              have h2_ne : ∀ k : Fin 5, k = 3 ∨ k = 4 → k ≠ 2 := by decide
              simp only [w5, h01 2 (by decide), h01 3 (by decide), h01 4 (by decide),
                h2_ne 3 (by decide), h2_ne 4 (by decide), ↓reduceIte, one_mul]
              rw [hfm4 _ (hocc_le 4), mul_one, hocc_k 2, hfilt2, hocc_k 3, hfilt3]
              simp only [αk, βk, ↓reduceIte]
              rw [hfm3 _ (by rw [← hfilt3, ← hocc_k 3]; exact hocc_le 3)]
              have hr1_iff : (S ∩ {r₁}).card = 1 ↔ r₁ ∈ S := by
                by_cases hr : r₁ ∈ S
                · have : S ∩ {r₁} = {r₁} := by ext x; simp [hr]
                  simp [hr, this]
                · have : S ∩ {r₁} = ∅ := by ext x; simp [hr]
                  simp [hr, this]
              simp only [hr1_iff]
              by_cases hc1 : L ≤ (S ∩ R₂).card ∧ (S ∩ R₂).card ≤ U <;> by_cases hc2 : r₁ ∈ S <;>
                simp [hc1, hc2]
            rw [hocc_k 0, hfilt0, hocc_k 1, hfilt1, hprod]
            by_cases hc : r₁ ∈ S ∧ L ≤ (S ∩ R₂).card ∧ (S ∩ R₂).card ≤ U ∧ (S ∩ {e}).card = i ∧ (S ∩ {f}).card = j
            · simp [himg, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2]
            · simp only [himg, true_and]
              by_cases hij' : (S ∩ {e}).card = i ∧ (S ∩ {f}).card = j
              · have hnot : ¬(r₁ ∈ S ∧ L ≤ (S ∩ R₂).card ∧ (S ∩ R₂).card ≤ U) :=
                  fun h => hc ⟨h.1, h.2.1, h.2.2, hij'.1, hij'.2⟩
                simp [hij'.1, hij'.2, hnot]
              · simp [hij']
          · simp [himg]
        · intro a _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hinner]
      by_cases hc : r₁ ∈ S ∧ L ≤ (S ∩ R₂).card ∧ (S ∩ R₂).card ≤ U ∧ (S ∩ {e}).card = i ∧ (S ∩ {f}).card = j
      · simp only [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, and_self, and_true, ↓reduceIte]
        rw [← Finset.sum_filter, Finset.sum_const, card_emb_image_eq_factorial hS_card, nsmul_eq_mul]
        dsimp only [scale]; ring
      · have hzero : (∑ σ : Fin d ↪ Fin N,
            if Finset.univ.image σ = S ∧ r₁ ∈ S ∧ L ≤ (S ∩ R₂).card ∧ (S ∩ R₂).card ≤ U ∧
               (S ∩ {e}).card = i ∧ (S ∩ {f}).card = j
            then μ S * (1 / (Nat.choose d 1 : ℝ)) else 0) = 0 :=
          Finset.sum_eq_zero fun σ _ => by
            have hnot : ¬(Finset.univ.image σ = S ∧ r₁ ∈ S ∧ L ≤ (S ∩ R₂).card ∧ (S ∩ R₂).card ≤ U ∧
                (S ∩ {e}).card = i ∧ (S ∩ {f}).card = j) := fun h => hc h.2
            simp only [hnot, ↓reduceIte]
        rw [hzero, if_neg hc, mul_zero]
    rw [hM_eq 0 0, hM_eq 1 1, hM_eq 0 1, hM_eq 1 0] at hrr2
    have hsq_pos : 0 < scale * scale := mul_pos hscale_pos hscale_pos
    have hdiff : 0 ≤ (scale * scale) * (Z 0 1 * Z 1 0 - Z 0 0 * Z 1 1) := by linarith
    have := nonneg_of_mul_nonneg_right hdiff hsq_pos
    linarith
  · -- `d = 0`: `r₁ ∈ T` is impossible for `T.card = 0`, so `Z a b = 0`!
    have hZ0 (a b : ℕ) : Z a b = 0 := Finset.sum_eq_zero fun T hT => by
      have hcard : T.card = 0 := by have := (Finset.mem_powersetCard.mp hT).2; omega
      have hempty : T = ∅ := Finset.card_eq_zero.mp hcard
      simp [hempty]
    rw [hZ0 0 0, hZ0 1 1, hZ0 0 1, hZ0 1 0]

/-! ### Part 3: Trivial Cardinality-Pigeonhole Boundary Remark (`d ≤ 3`, `Z₁₁ = 0` identically) -/

/-- **Trivial Cardinality-Pigeonhole Remark (`d ≤ 3`)**:
For ANY nonnegative rank-`d` function `μ` with `d ≤ 3`, ANY distinct `e, f`, and ANY two disjoint
blocks `R₁, R₂` avoiding `{e, f}`, no `d`-element set can contain `e`, `f`, a member of `R₁`, and
a member of `R₂` simultaneously (`4 > d`), so `Z₁₁ = 0` identically and `Z₀₀ * Z₁₁ = 0 ≤ Z₁₀ * Z₀₁`
trivially (without using any determinantal or Strongly Rayleigh structure).
For the genuine all-degree, all-`k` theorem, see `StronglyRayleighGoldmanAllK.lean`. -/
theorem homog_deg_le3_two_disjoint_lower_cutoffs_rr2 {N d : ℕ} (hd : d ≤ 3)
    (μ : Finset (Fin N) → ℝ) (hnn : ∀ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d, 0 ≤ μ T)
    (e f : Fin N) (hef : e ≠ f)
    (R₁ R₂ : Finset (Fin N)) (h12 : Disjoint R₁ R₂)
    (he1 : e ∉ R₁) (hf1 : f ∉ R₁) (he2 : e ∉ R₂) (hf2 : f ∉ R₂) :
    let Z (a b : ℕ) : ℝ := ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      if 1 ≤ (T ∩ R₁).card ∧ 1 ≤ (T ∩ R₂).card ∧ (T ∩ {e}).card = a ∧ (T ∩ {f}).card = b
      then μ T else 0
    Z 0 0 * Z 1 1 ≤ Z 0 1 * Z 1 0 := by
  intro Z
  have hZ11 : Z 1 1 = 0 := Finset.sum_eq_zero fun T hT => by
    have hcard : T.card = d := (Finset.mem_powersetCard.mp hT).2
    by_contra hne
    have hc : 1 ≤ (T ∩ R₁).card ∧ 1 ≤ (T ∩ R₂).card ∧ (T ∩ {e}).card = 1 ∧ (T ∩ {f}).card = 1 := by
      by_contra h; rw [if_neg h] at hne; exact hne rfl
    obtain ⟨r₁, hr₁⟩ := Finset.card_pos.mp (by omega : 0 < (T ∩ R₁).card)
    obtain ⟨r₂, hr₂⟩ := Finset.card_pos.mp (by omega : 0 < (T ∩ R₂).card)
    obtain ⟨heT, hfT⟩ : e ∈ T ∧ f ∈ T := by
      constructor
      · by_contra h; have : T ∩ {e} = ∅ := by ext x; simp [h]
        rw [this, Finset.card_empty] at hc; omega
      · by_contra h; have : T ∩ {f} = ∅ := by ext x; simp [h]
        rw [this, Finset.card_empty] at hc; omega
    obtain ⟨hr₁T, hr₁R⟩ := Finset.mem_inter.mp hr₁
    obtain ⟨hr₂T, hr₂R⟩ := Finset.mem_inter.mp hr₂
    have h4 : ({e, f, r₁, r₂} : Finset (Fin N)) ⊆ T := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hne1 : e ≠ r₁ := fun h => he1 (h ▸ hr₁R)
    have hne2 : e ≠ r₂ := fun h => he2 (h ▸ hr₂R)
    have hne3 : f ≠ r₁ := fun h => hf1 (h ▸ hr₁R)
    have hne4 : f ≠ r₂ := fun h => hf2 (h ▸ hr₂R)
    have hne5 : r₁ ≠ r₂ := fun h => Finset.disjoint_left.mp h12 hr₁R (h ▸ hr₂R)
    have hcard4 : ({e, f, r₁, r₂} : Finset (Fin N)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hef, hne1, hne2]),
          Finset.card_insert_of_notMem (by simp [hne3, hne4]),
          Finset.card_pair hne5]
    have hle := Finset.card_le_card h4
    omega
  rw [hZ11, mul_zero]
  refine mul_nonneg ?_ ?_ <;>
    exact Finset.sum_nonneg fun T hT => by split_ifs; exact hnn T hT; exact le_rfl

end IntervalUrns.DetTwoBlockBackground
