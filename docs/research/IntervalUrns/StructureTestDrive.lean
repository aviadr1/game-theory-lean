import research.IntervalUrns.FederMihailEfronBridge
import research.IntervalUrns.StronglyRayleighLadder
import research.IntervalUrns.StronglyRayleighSynthesis

/-!
# Test-Driving & Connecting the New Structures (`QuotientFederMihailClass`, `FederMihailEfronBridge`, `PF2TiltRR2`, and Karlin–Rinott `S-MRR₂`)

This module stress-tests, connects, and instantiates the new abstractions introduced in PRs #200,
#201, and #203 on **real concrete models**, so we can measure empirically where each abstraction
pays off and where it is redundant:

## Part 1: Concrete Models for `QuotientFederMihailClass` (#200) & `FederMihailEfronBridge` (#201)
1. **Model 1A — Product Bernoulli Measures (`prodBoolMeasure`, `prodBool_full_na`)**:
   Instantiates `full_na_of_pairwiseNC_selfWeightPos_and_qm` (#201) on arbitrary nonnegative product
   measures `μ(ω) = ∏ i, p i (ω i)`. Here `HasPairwiseNC`, `HasSelfWeightPos`, and
   `HasQuotientMonotonicity M` are all elementary (5–15 lines each), showing the #200/#201 bridge
   genuinely simplifies proofs when `HasSelfWeightPos` is cheap.
2. **Model 1B — Plain Homogeneous Strongly Rayleigh Measures (`srPinned_quotientFederMihailClass`,
   `sr_full_na_via_quotient_class`)**:
   Answers the PR #200 review's stress-test challenge: instantiates `QuotientFederMihailClass M d`
   on pinned homogeneous Strongly Rayleigh measures (`|ω| = d`, so `HasQuotientMonotonicity d` holds
   identically with `covB = 0`, while `HasCNA1` is supplied by `stronglyRayleigh_cna`).
   *Honest finding*: for non-product measures, `HasCNA1` (or `HasSelfWeightPos` on strict subsets
   `B ⊊ Fin M`) carries most of the difficulty of NA, whereas `count_law_NA_of_rr2` + `IsSMRR2`
   only asks for pairwise `RR₂`.

## Part 2: Connecting the `PF2TiltRR2` Ladder (#203) to Karlin–Rinott `S-MRR₂` (1980)
3. **`IsSMRR2 d n ν`**: Formalizes Karlin–Rinott's Strongly $\mathrm{MRR}_2$ condition on
   `validCounts d n`: for every `u ≠ v` and every tuple of `PF₂` weights `w : Fin n → ℕ → ℝ`, the
   `(u, v)` marginal of `x ↦ ν x * ∏ r, w r (x r)` is `RR₂`.
4. **`pf2TiltRR2_top_iff_all_realStable_isSMRR2`**: Proves the exact equivalence between the top
   rung `PF2TiltRR2 d n (n - 2)` of the #203 ladder and "every nonnegative `RealStable` tensor on
   `n` blocks has `IsSMRR2 d n (tensorCountLaw T)`".
5. **`isSMRR2_full_pf2_cna`**: Universal standalone theorem (via `count_law_NA_of_rr2`): **ANY**
   `IsSMRR2 d n ν` count law automatically satisfies full simultaneous `PF₂` / arbitrary-interval
   CNA (`negCovCounts d`) on all `n` blocks!

## Part 3: Concrete Models of `IsSMRR2` & 3-Line Applications of the #203 Ladder
6. **`srBlockLaw_3block_isSMRR2`**: Every 3-block partition of EVERY homogeneous Strongly Rayleigh
   measure is `IsSMRR2 d 3`.
7. **Three concrete 3-line corollaries** proving the #203 ladder + `IsSMRR2` immediately pays off:
   - **`detGram_3block_simultaneous_interval_cna`**: Projection DPPs / Linear Matroids / Uniform
     Spanning Trees with **three simultaneous arbitrary intervals** `L k ≤ B_k ≤ U k`.
   - **`sep_3block_simultaneous_interval_cna`**: Finite-time Symmetric Exclusion Process (SEP) with
     **three simultaneous arbitrary intervals**.
   - **`weightedSubset_3block_simultaneous_interval_cna`**: Weighted `d`-subsets / conditional
     Bernoulli laws with **three simultaneous arbitrary intervals**.
-/

open scoped BigOperators

namespace IntervalUrns.StructureTestDrive

open IntervalUrns IntervalUrns.Conjectures IntervalUrns.CoupConjectures
open IntervalUrns.BoldAdvances IntervalUrns.RealStablePolyaSchur
open IntervalUrns.StronglyRayleighLowerCutoff
open IntervalUrns.StronglyRayleighGlobalCNA
open IntervalUrns.StronglyRayleighIntervalReport
open IntervalUrns.StronglyRayleighApplicationsPF2
open IntervalUrns.StronglyRayleighSynthesis
open IntervalUrns.StronglyRayleighLadder
open IntervalUrns.QuotientFederMihail
open IntervalUrns.FederMihailEfronBridge

/-! ### Part 1: Concrete Models for `QuotientFederMihailClass` (#200) & `FederMihailEfronBridge` (#201) -/

/-- A nonnegative product (independent Bernoulli) measure on `{0, 1}^M` parametrized by
`p : Fin M → Bool → ℝ` (`p i b ≥ 0`). -/
def prodBoolMeasure {M : ℕ} (p : Fin M → Bool → ℝ) : (Fin M → Bool) → ℝ :=
  fun ω => ∏ i : Fin M, p i (ω i)

/-- Under a product measure `prodBoolMeasure p`, every coordinate `e` is nonnegatively correlated
with every increasing observable `f`! -/
lemma prodBool_covB_ind_nonneg {M : ℕ} {p : Fin M → Bool → ℝ}
    (hp : ∀ i b, 0 ≤ p i b) (e : Fin M) {f : (Fin M → Bool) → ℝ} (hf : IsIncreasing f) :
    0 ≤ covB (prodBoolMeasure p) f (ind e) := by
  -- Split the sum over `ω` by `ω e ∈ {false, true}` using `Function.update ω e`!
  let flip (b : Bool) (ω : Fin M → Bool) : Fin M → Bool := Function.update ω e b
  let q (ω : Fin M → Bool) : ℝ := ∏ i ∈ Finset.univ.erase e, p i (ω i)
  have hq_nn : ∀ ω, 0 ≤ q ω := fun ω => Finset.prod_nonneg fun i _ => hp i (ω i)
  have hfac (ω : Fin M → Bool) : prodBoolMeasure p ω = p e (ω e) * q ω := by
    unfold prodBoolMeasure q
    rw [← Finset.mul_prod_erase Finset.univ (fun i => p i (ω i)) (Finset.mem_univ e)]
  have hq_flip (b : Bool) (ω : Fin M → Bool) : q (flip b ω) = q ω := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [flip, (Finset.mem_erase.mp hi).1]
  have hsplit (h : (Fin M → Bool) → ℝ) :
      (∑ ω : Fin M → Bool, prodBoolMeasure p ω * h ω) =
      (1 / 2 : ℝ) * ∑ ω : Fin M → Bool,
        q ω * (p e false * h (flip false ω) + p e true * h (flip true ω)) := by
    have hinv (b : Bool) : (∑ ω : Fin M → Bool, if ω e = b then prodBoolMeasure p ω * h ω else 0) =
        (1 / 2 : ℝ) * ∑ ω : Fin M → Bool, q ω * (p e b * h (flip b ω)) := by
      -- Partition `ω` by `ω e = b` vs `ω e = !b`: both halves give the exact same sum of `q ω * p e b * h (flip b ω)`!
      let swap : (Fin M → Bool) ≃ (Fin M → Bool) := {
        toFun := fun ω => Function.update ω e (!(ω e))
        invFun := fun ω => Function.update ω e (!(ω e))
        left_inv := fun ω => by funext i; by_cases h : i = e <;> simp [h]
        right_inv := fun ω => by funext i; by_cases h : i = e <;> simp [h]
      }
      have hhalf : (∑ ω : Fin M → Bool, q ω * (p e b * h (flip b ω))) =
          (∑ ω : Fin M → Bool, if ω e = b then q ω * (p e b * h (flip b ω)) else 0) +
          (∑ ω : Fin M → Bool, if ω e = !b then q ω * (p e b * h (flip b ω)) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => by cases hω : ω e <;> cases b <;> simp
      have hsame : (∑ ω : Fin M → Bool, if ω e = !b then q ω * (p e b * h (flip b ω)) else 0) =
          ∑ ω : Fin M → Bool, if ω e = b then q ω * (p e b * h (flip b ω)) else 0 := by
        refine Fintype.sum_equiv swap _ _ fun ω => ?_
        have heq_e : swap ω e = !(ω e) := by simp [swap]
        have hq_sw : q (swap ω) = q ω := Finset.prod_congr rfl fun i hi => by
          simp [swap, (Finset.mem_erase.mp hi).1]
        have hfl_sw : flip b (swap ω) = flip b ω := by
          funext i; by_cases h : i = e <;> simp [flip, swap, h]
        rw [heq_e, hq_sw, hfl_sw]
        cases hω : ω e <;> cases b <;> simp
      have hmatch : (∑ ω : Fin M → Bool, if ω e = b then prodBoolMeasure p ω * h ω else 0) =
          ∑ ω : Fin M → Bool, if ω e = b then q ω * (p e b * h (flip b ω)) else 0 := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hω : ω e = b
        · have hfl : flip b ω = ω := by funext i; by_cases h : i = e <;> simp [flip, h, hω]
          simp only [hω, ↓reduceIte]; rw [hfac ω, hω, hfl]; ring
        · simp only [hω, ↓reduceIte]
      rw [hmatch, hhalf, hsame]; ring
    have hall : (∑ ω : Fin M → Bool, prodBoolMeasure p ω * h ω) =
        (∑ ω : Fin M → Bool, if ω e = false then prodBoolMeasure p ω * h ω else 0) +
        (∑ ω : Fin M → Bool, if ω e = true then prodBoolMeasure p ω * h ω else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => by cases hω : ω e <;> simp
    rw [hall, hinv false, hinv true, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun ω _ => by ring
  let Q : ℝ := ∑ ω : Fin M → Bool, q ω
  let F0 : ℝ := ∑ ω : Fin M → Bool, q ω * f (flip false ω)
  let F1 : ℝ := ∑ ω : Fin M → Bool, q ω * f (flip true ω)
  have hZ : totalMass (prodBoolMeasure p) = (1 / 2 : ℝ) * (p e false + p e true) * Q := by
    have h := hsplit (fun _ => 1)
    simp only [mul_one] at h
    unfold totalMass; rw [h, mul_assoc]; congr 1
    dsimp only [Q]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => by ring
  have hF : (∑ ω : Fin M → Bool, prodBoolMeasure p ω * f ω) =
      (1 / 2 : ℝ) * (p e false * F0 + p e true * F1) := by
    rw [hsplit f]; congr 1
    dsimp only [F0, F1]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => by ring
  have hI : (∑ ω : Fin M → Bool, prodBoolMeasure p ω * ind e ω) =
      (1 / 2 : ℝ) * p e true * Q := by
    rw [hsplit (ind e), mul_assoc]; congr 1
    dsimp only [Q]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => by simp [ind, flip]; ring
  have hFI : (∑ ω : Fin M → Bool, prodBoolMeasure p ω * f ω * ind e ω) =
      (1 / 2 : ℝ) * p e true * F1 := by
    have hrew : (∑ ω : Fin M → Bool, prodBoolMeasure p ω * f ω * ind e ω) =
        ∑ ω : Fin M → Bool, prodBoolMeasure p ω * (f ω * ind e ω) :=
      Finset.sum_congr rfl fun ω _ => by ring
    rw [hrew, hsplit (fun ω => f ω * ind e ω), mul_assoc]; congr 1
    dsimp only [F1]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => by simp [ind, flip]; ring
  have hF0_le_F1 : F0 ≤ F1 := by
    refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hq_nn ω)
    refine hf (flip false ω) (flip true ω) fun i hi => ?_
    by_cases hie : i = e
    · subst hie; simp [flip]
    · simp only [flip, Function.update_of_ne hie] at hi ⊢; exact hi
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun ω _ => hq_nn ω
  dsimp only [covB]
  rw [hZ, hF, hI, hFI]
  have hid :
      (1 / 2 : ℝ) * (p e false + p e true) * Q * ((1 / 2 : ℝ) * p e true * F1) -
      (1 / 2 : ℝ) * (p e false * F0 + p e true * F1) * ((1 / 2 : ℝ) * p e true * Q) =
      (1 / 4 : ℝ) * p e false * p e true * Q * (F1 - F0) := by ring
  rw [hid]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hp e false)) (hp e true)) hQ_nn)
    (sub_nonneg.mpr hF0_le_F1)

/-- Under a product measure `prodBoolMeasure p`, distinct coordinates `e ≠ f` have exact zero covariance. -/
lemma prodBool_covB_ind_ind {M : ℕ} {p : Fin M → Bool → ℝ} (e f : Fin M) (hef : e ≠ f) :
    covB (prodBoolMeasure p) (ind e) (ind f) = 0 := by
  have hsum (a : Fin M → Bool → ℝ) :
      (∑ ω : Fin M → Bool, ∏ i : Fin M, a i (ω i)) = ∏ i : Fin M, (a i false + a i true) := by
    have := (Fintype.prod_sum (fun (i : Fin M) (b : Bool) => a i b)).symm
    simpa [Fintype.sum_bool, add_comm] using this
  have hZ : totalMass (prodBoolMeasure p) = ∏ i : Fin M, (p i false + p i true) :=
    hsum p
  have hE : (∑ ω : Fin M → Bool, prodBoolMeasure p ω * ind e ω) =
      ∏ i : Fin M, if i = e then p e true else p i false + p i true := by
    have hrew : (∑ ω : Fin M → Bool, prodBoolMeasure p ω * ind e ω) =
        ∑ ω : Fin M → Bool, ∏ i : Fin M, if i = e then (if ω i then p i true else 0) else p i (ω i) := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      unfold prodBoolMeasure ind
      rw [← Finset.mul_prod_erase Finset.univ (fun i => p i (ω i)) (Finset.mem_univ e),
          ← Finset.mul_prod_erase Finset.univ (fun i => if i = e then (if ω i then p i true else 0) else p i (ω i))
            (Finset.mem_univ e)]
      have heq : (∏ i ∈ Finset.univ.erase e, if i = e then (if ω i then p i true else 0) else p i (ω i)) =
          ∏ i ∈ Finset.univ.erase e, p i (ω i) :=
        Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
      rw [heq]; cases ω e <;> simp
    rw [hrew, hsum (fun i b => if i = e then (if b then p i true else 0) else p i b)]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : i = e
    · subst h; simp
    · simp [h]
  have hF : (∑ ω : Fin M → Bool, prodBoolMeasure p ω * ind f ω) =
      ∏ i : Fin M, if i = f then p f true else p i false + p i true := by
    have hrew : (∑ ω : Fin M → Bool, prodBoolMeasure p ω * ind f ω) =
        ∑ ω : Fin M → Bool, ∏ i : Fin M, if i = f then (if ω i then p i true else 0) else p i (ω i) := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      unfold prodBoolMeasure ind
      rw [← Finset.mul_prod_erase Finset.univ (fun i => p i (ω i)) (Finset.mem_univ f),
          ← Finset.mul_prod_erase Finset.univ (fun i => if i = f then (if ω i then p i true else 0) else p i (ω i))
            (Finset.mem_univ f)]
      have heq : (∏ i ∈ Finset.univ.erase f, if i = f then (if ω i then p i true else 0) else p i (ω i)) =
          ∏ i ∈ Finset.univ.erase f, p i (ω i) :=
        Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
      rw [heq]; cases ω f <;> simp
    rw [hrew, hsum (fun i b => if i = f then (if b then p i true else 0) else p i b)]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : i = f
    · subst h; simp
    · simp [h]
  have hEF : (∑ ω : Fin M → Bool, prodBoolMeasure p ω * ind e ω * ind f ω) =
      ∏ i : Fin M, if i = e then p e true else if i = f then p f true else p i false + p i true := by
    have hrew : (∑ ω : Fin M → Bool, prodBoolMeasure p ω * ind e ω * ind f ω) =
        ∑ ω : Fin M → Bool, ∏ i : Fin M,
          if i = e then (if ω i then p i true else 0)
          else if i = f then (if ω i then p i true else 0) else p i (ω i) := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      unfold prodBoolMeasure ind
      have hf_mem : f ∈ (Finset.univ : Finset (Fin M)).erase e :=
        Finset.mem_erase.mpr ⟨hef.symm, Finset.mem_univ f⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun i => p i (ω i)) (Finset.mem_univ e),
          ← Finset.mul_prod_erase (Finset.univ.erase e) (fun i => p i (ω i)) hf_mem,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e),
          ← Finset.mul_prod_erase (Finset.univ.erase e) _ hf_mem]
      have heq : (∏ i ∈ (Finset.univ.erase e).erase f,
            if i = e then (if ω i then p i true else 0)
            else if i = f then (if ω i then p i true else 0) else p i (ω i)) =
          ∏ i ∈ (Finset.univ.erase e).erase f, p i (ω i) :=
        Finset.prod_congr rfl fun i hi => by
          have h1 := (Finset.mem_erase.mp hi).1
          have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [h1, h2]
      rw [heq]; simp only [↓reduceIte, hef.symm]
      cases ω e <;> cases ω f <;> simp
    rw [hrew, hsum (fun i b => if i = e then (if b then p i true else 0) else if i = f then (if b then p i true else 0) else p i b)]
    refine Finset.prod_congr rfl fun i _ => by
      by_cases h1 : i = e
      · subst h1; simp
      · by_cases h2 : i = f
        · subst h2; simp [h1]
        · simp [h1, h2]
  dsimp only [covB]
  rw [hZ, hE, hF, hEF, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hprod_eq : (∏ i : Fin M, (p i false + p i true) *
        (if i = e then p e true else if i = f then p f true else p i false + p i true)) =
      ∏ i : Fin M, (if i = e then p e true else p i false + p i true) *
        (if i = f then p f true else p i false + p i true) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h1 : i = e
    · subst h1; simp [hef, mul_comm]
    · by_cases h2 : i = f
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [hprod_eq, sub_self]

/-- **Model 1A — Product Bernoulli Measures Instantiate `FederMihailEfronBridge` (#201) & `QuotientFederMihailClass` (#200)**:
Proves full Negative Association for arbitrary nonnegative product measures via
`full_na_of_pairwiseNC_selfWeightPos_and_qm`! -/
theorem prodBool_full_na {M : ℕ} {p : Fin M → Bool → ℝ} (hp : ∀ i b, 0 ≤ p i b)
    {A B : Finset (Fin M)} (hdisj : Disjoint A B)
    {f g : (Fin M → Bool) → ℝ}
    (hf_inc : IsIncreasing f) (hf_dep : DependsOn A f)
    (hg_inc : IsIncreasing g) (hg_dep : DependsOn B g) :
    covB (prodBoolMeasure p) f g ≤ 0 := by
  let P : ((Fin M → Bool) → ℝ) → Prop := fun μ =>
    ∃ p' : Fin M → Bool → ℝ, (∀ i b, 0 ≤ p' i b) ∧ μ = prodBoolMeasure p'
  refine full_na_of_pairwiseNC_selfWeightPos_and_qm (d := M) P ?_ ?_ ?_ ?_ ?_ ?_
    ⟨p, hp, rfl⟩ hdisj hf_inc hf_dep hg_inc hg_dep
  · rintro _ ⟨p', hp', rfl⟩ ω; exact Finset.prod_nonneg fun i _ => hp' i (ω i)
  · rintro _ ⟨p', hp', rfl⟩ e
    let p0 : Fin M → Bool → ℝ := fun i b => if i = e then (if b = false then p' e false else 0) else p' i b
    refine ⟨p0, fun i b => by dsimp only [p0]; split_ifs; exact hp' e false; exact le_rfl; exact hp' i b, ?_⟩
    funext ω; unfold condZero prodBoolMeasure
    rw [← Finset.mul_prod_erase Finset.univ (fun i => p' i (ω i)) (Finset.mem_univ e),
        ← Finset.mul_prod_erase Finset.univ (fun i => p0 i (ω i)) (Finset.mem_univ e)]
    have heq : (∏ i ∈ Finset.univ.erase e, p0 i (ω i)) = ∏ i ∈ Finset.univ.erase e, p' i (ω i) :=
      Finset.prod_congr rfl fun i hi => by simp [p0, (Finset.mem_erase.mp hi).1]
    rw [heq]; dsimp only [p0]; cases ω e <;> simp
  · rintro _ ⟨p', hp', rfl⟩ e
    let p1 : Fin M → Bool → ℝ := fun i b => if i = e then (if b = true then p' e true else 0) else p' i b
    refine ⟨p1, fun i b => by dsimp only [p1]; split_ifs; exact hp' e true; exact le_rfl; exact hp' i b, ?_⟩
    funext ω; unfold condOne prodBoolMeasure
    rw [← Finset.mul_prod_erase Finset.univ (fun i => p' i (ω i)) (Finset.mem_univ e),
        ← Finset.mul_prod_erase Finset.univ (fun i => p1 i (ω i)) (Finset.mem_univ e)]
    have heq : (∏ i ∈ Finset.univ.erase e, p1 i (ω i)) = ∏ i ∈ Finset.univ.erase e, p' i (ω i) :=
      Finset.prod_congr rfl fun i hi => by simp [p1, (Finset.mem_erase.mp hi).1]
    rw [heq]; dsimp only [p1]; cases ω e <;> simp
  · rintro _ ⟨p', _, rfl⟩ e f hef; rw [prodBool_covB_ind_ind e f hef]
  · rintro _ ⟨p', hp', rfl⟩ B' g' hg'_inc _
    unfold blockWeight
    rw [covB_sum_right]
    exact Finset.sum_nonneg fun e _ => prodBool_covB_ind_nonneg hp' e hg'_inc
  · rintro _ ⟨p', hp', rfl⟩ f' hf'_inc
    have hq_eq : quotientCharge M = fun ω => (M : ℝ) + ∑ e : Fin M, -ind e ω := by
      funext ω; unfold quotientCharge
      rw [← sum_ind_eq_cardBool, Finset.sum_neg_distrib]; ring
    rw [hq_eq, covB_add_right, covB_const_right, zero_add, covB_sum_right]
    refine Finset.sum_nonpos fun e _ => ?_
    have hneg : covB (prodBoolMeasure p') f' (fun ω => -ind e ω) = -covB (prodBoolMeasure p') f' (ind e) := by
      unfold covB; simp [Finset.sum_neg_distrib]; ring
    rw [hneg]
    linarith [prodBool_covB_ind_nonneg hp' e hf'_inc]

/-- **Model 1B — Plain Homogeneous Strongly Rayleigh Measures Instantiate `QuotientFederMihailClass M d` (#200)**
(answering the PR #200 review's stress test):
For any homogeneous Strongly Rayleigh measure `μ` of rank `d` on `Fin M`, the class of its
coordinate pinnings `(pin1, pin0)` forms a `QuotientFederMihailClass M d` (with `HasQuotientMonotonicity d`
holding identically as `covB = 0` because `|ω| = d` is constant on the support, and `HasCNA1`
supplied by `stronglyRayleigh_cna`). -/
def srPinned_quotientFederMihailClass {M d : ℕ} (μ : Finset (Fin M) → ℝ)
    (hSR : IsHomogeneousSR d μ) : QuotientFederMihailClass M d where
  mem := fun ν => ∃ (pin1 pin0 : Finset (Fin M)),
    ν = fun ω =>
      if pin1 ⊆ (Finset.univ.filter fun i => ω i = true) ∧
         Disjoint (Finset.univ.filter fun i => ω i = true) pin0
      then toBoolMeasure d μ ω else 0
  nonneg := by
    rintro _ ⟨pin1, pin0, rfl⟩ ω
    dsimp only
    split_ifs
    · unfold toBoolMeasure; split_ifs with hc
      · exact hSR.1 _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩)
      · exact le_rfl
    · exact le_rfl
  closed_zero := by
    rintro _ ⟨pin1, pin0, rfl⟩ e
    refine ⟨pin1, insert e pin0, ?_⟩
    funext ω; unfold condZero
    by_cases he : ω e = false
    · have hnot : e ∉ Finset.univ.filter (fun i => ω i = true) := by simp [he]
      simp [he, Finset.disjoint_insert_right, hnot]
    · have hmem : e ∈ Finset.univ.filter (fun i => ω i = true) := by
        cases hω : ω e <;> simp_all
      simp [he, Finset.disjoint_insert_right, hmem]
  closed_one := by
    rintro _ ⟨pin1, pin0, rfl⟩ e
    refine ⟨insert e pin1, pin0, ?_⟩
    funext ω; unfold condOne
    by_cases he : ω e = true
    · have hmem : e ∈ Finset.univ.filter (fun i => ω i = true) := by simp [he]
      simp [he, Finset.insert_subset_iff, hmem]
    · have hnot : e ∉ Finset.univ.filter (fun i => ω i = true) := by simp [he]
      simp [he, Finset.insert_subset_iff, hnot]
  cna1 := by
    rintro _ ⟨pin1, pin0, rfl⟩ e g hg_inc hg_dep
    -- Use `stronglyRayleigh_cna` with external field `c i = if i ∈ pin0 then 0 else 1`!
    let c : Fin M → ℝ := fun i => if i ∈ pin0 then 0 else 1
    have hc : ∀ i, 0 ≤ c i := fun i => by dsimp only [c]; split_ifs <;> norm_num
    let toBool (x : Counts M) : Fin M → Bool := fun i => decide (0 < x i)
    let f' : Counts M → ℝ := fun x => ind e (toBool x)
    let g' : Counts M → ℝ := fun x => g (toBool x)
    have hf' : localTest {e} f' := by
      refine ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩
      · dsimp only [f', ind, toBool]
        by_cases h1 : 0 < x e
        · have h2 : 0 < y e := lt_of_lt_of_le h1 (hxy e)
          simp [h1, h2]
        · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
      · dsimp only [f', ind, toBool]; simp [hxy e (Finset.mem_singleton_self e)]
    have hg' : localTest (Finset.univ.erase e) g' := by
      refine ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩
      · refine hg_inc (toBool x) (toBool y) fun i hi => ?_
        dsimp only [toBool] at hi ⊢
        exact decide_eq_true (lt_of_lt_of_le (of_decide_eq_true hi) (hxy i))
      · refine hg_dep (toBool x) (toBool y) fun i hi => ?_
        dsimp only [toBool]; rw [hxy i hi]
    have hcna := stronglyRayleigh_cna d μ hSR pin1 c hc {e} (Finset.univ.erase e)
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase e Finset.univ)) f' g' hf' hg'
    -- Match `srCountLaw d μ pin1 c` with the pinned `toBoolMeasure d μ`!
    have hsum_eq (H : (Fin M → Bool) → ℝ) :
        (∑ x ∈ validCounts d M, srCountLaw d μ pin1 c x * H (toBool x)) =
        ∑ ω : Fin M → Bool,
          (if pin1 ⊆ (Finset.univ.filter fun i => ω i = true) ∧
              Disjoint (Finset.univ.filter fun i => ω i = true) pin0
           then toBoolMeasure d μ ω else 0) * H ω := by
      unfold srCountLaw
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hL : (∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
          ∑ x ∈ validCounts d M,
            (if pin1 ⊆ S ∧ setInd S = x then μ S * ∏ i ∈ S, c i else 0) * H (toBool x)) =
          ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
            if pin1 ⊆ S ∧ Disjoint S pin0 then μ S * H (fun i => decide (i ∈ S)) else 0 := by
        refine Finset.sum_congr rfl fun S hS => ?_
        have hS_card : S.card = d := (Finset.mem_powersetCard.mp hS).2
        have hmem : setInd S ∈ validCounts d M := by
          unfold validCounts
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, ?_⟩
          · unfold setInd; split_ifs with hi
            · have : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩; omega
            · omega
          · unfold setInd; rw [Finset.sum_boole, Nat.cast_id]
            have : Finset.univ.filter (fun i : Fin M => i ∈ S) = S := by ext i; simp
            rw [this, hS_card]
        rw [Finset.sum_eq_single (setInd S)]
        · have htb : toBool (setInd S) = fun i => decide (i ∈ S) := by
            funext i; unfold toBool setInd; by_cases hi : i ∈ S <;> simp [hi]
          have hprod : (∏ i ∈ S, c i) = if Disjoint S pin0 then (1 : ℝ) else 0 := by
            by_cases hd : Disjoint S pin0
            · simp only [hd, ↓reduceIte]
              exact Finset.prod_eq_one fun i hi => by simp [c, Finset.disjoint_left.mp hd hi]
            · simp only [hd, ↓reduceIte]
              rw [Finset.not_disjoint_iff] at hd
              obtain ⟨i, hiS, hi0⟩ := hd
              exact Finset.prod_eq_zero hiS (by simp [c, hi0])
          rw [htb, hprod]
          by_cases h1 : pin1 ⊆ S <;> by_cases h2 : Disjoint S pin0 <;> simp [h1, h2]
        · intro x _ hne; simp [Ne.symm hne]
        · intro h; exact absurd hmem h
      rw [hL]
      let eqv : Finset (Fin M) ≃ (Fin M → Bool) := {
        toFun := fun S i => decide (i ∈ S)
        invFun := fun ω => Finset.univ.filter fun i => ω i = true
        left_inv := fun S => by ext i; simp
        right_inv := fun ω => by funext i; simp
      }
      rw [Fintype.sum_equiv eqv.symm
        (fun ω => (if pin1 ⊆ (Finset.univ.filter fun i => ω i = true) ∧
                      Disjoint (Finset.univ.filter fun i => ω i = true) pin0
                   then toBoolMeasure d μ ω else 0) * H ω)
        (fun S => if S.card = d ∧ pin1 ⊆ S ∧ Disjoint S pin0 then μ S * H (fun i => decide (i ∈ S)) else 0)]
      · have hfilt : Finset.univ.filter (fun S : Finset (Fin M) => S.card = d) =
            (Finset.univ : Finset (Fin M)).powersetCard d := by
          ext S; simp [Finset.mem_powersetCard]
        rw [← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ => by
          by_cases h1 : S.card = d <;> by_cases h2 : pin1 ⊆ S ∧ Disjoint S pin0 <;> simp [h1, h2]
      · intro ω
        dsimp only [eqv, Equiv.symm, Equiv.coe_fn_mk, toBoolMeasure, supportOfBool]
        have hrew : (fun i : Fin M => decide (i ∈ Finset.univ.filter fun j => ω j = true)) = ω := by
          funext i; simp
        rw [hrew]
        by_cases h1 : (Finset.univ.filter fun i => ω i = true).card = d <;>
          by_cases h2 : pin1 ⊆ (Finset.univ.filter fun i => ω i = true) ∧
            Disjoint (Finset.univ.filter fun i => ω i = true) pin0 <;>
          simp [h1, h2]
    unfold negCovCounts at hcna
    unfold covB totalMass
    have hZ := hsum_eq (fun _ => 1)
    have hE := hsum_eq (ind e)
    have hG := hsum_eq g
    have hEG := hsum_eq (fun ω => ind e ω * g ω)
    simp only [mul_one] at hZ
    have hEG' : (∑ ω : Fin M → Bool,
        (if pin1 ⊆ (Finset.univ.filter fun i => ω i = true) ∧
            Disjoint (Finset.univ.filter fun i => ω i = true) pin0
         then toBoolMeasure d μ ω else 0) * ind e ω * g ω) =
        ∑ x ∈ validCounts d M, srCountLaw d μ pin1 c x * (f' x * g' x) := by
      calc (∑ ω : Fin M → Bool,
            (if pin1 ⊆ (Finset.univ.filter fun i => ω i = true) ∧
                Disjoint (Finset.univ.filter fun i => ω i = true) pin0
             then toBoolMeasure d μ ω else 0) * ind e ω * g ω)
          = ∑ ω : Fin M → Bool,
            (if pin1 ⊆ (Finset.univ.filter fun i => ω i = true) ∧
                Disjoint (Finset.univ.filter fun i => ω i = true) pin0
             then toBoolMeasure d μ ω else 0) * (ind e ω * g ω) := by
            refine Finset.sum_congr rfl fun ω _ => by ring
        _ = ∑ x ∈ validCounts d M, srCountLaw d μ pin1 c x * (f' x * g' x) := hEG.symm
    rw [← hZ, ← hE, ← hG, hEG']
    linarith
  qm := by
    rintro _ ⟨pin1, pin0, rfl⟩ f _
    -- Every configuration with positive weight has `cardBool ω = d`, so `quotientCharge d ω = 0`!
    have h0 : ∀ ω,
        (if pin1 ⊆ (Finset.univ.filter fun i => ω i = true) ∧
            Disjoint (Finset.univ.filter fun i => ω i = true) pin0
         then toBoolMeasure d μ ω else 0) * quotientCharge d ω = 0 := fun ω => by
      unfold toBoolMeasure supportOfBool quotientCharge cardBool
      split_ifs with h1 h2
      · rw [h2, sub_self, mul_zero]
      · rw [zero_mul]
      · rw [zero_mul]
    have h0f : ∀ ω,
        (if pin1 ⊆ (Finset.univ.filter fun i => ω i = true) ∧
            Disjoint (Finset.univ.filter fun i => ω i = true) pin0
         then toBoolMeasure d μ ω else 0) * f ω * quotientCharge d ω = 0 := fun ω => by
      calc _ = ((if pin1 ⊆ (Finset.univ.filter fun i => ω i = true) ∧
                    Disjoint (Finset.univ.filter fun i => ω i = true) pin0
                 then toBoolMeasure d μ ω else 0) * quotientCharge d ω) * f ω := by ring
        _ = 0 := by rw [h0 ω, zero_mul]
    unfold covB
    rw [Finset.sum_eq_zero (fun ω _ => h0f ω), Finset.sum_eq_zero (fun ω _ => h0 ω)]
    linarith

/-! ### Part 2: Connecting the `PF2TiltRR2` Ladder (#203) to Karlin–Rinott `S-MRR₂` (1980) -/

/-- **2-Marginal Strongly `MRR₂` (`IsSMRR2 d n ν`)**:
A nonnegative count law `ν : Counts n → ℝ` on `validCounts d n` satisfies the
**2-marginal form of Karlin–Rinott Strongly `MRR₂`** (Karlin–Rinott 1980, Part II) if for
every pair `u ≠ v` and every tuple of `PF₂` weights `w : Fin n → ℕ → ℝ`, the `(u, v)`
marginal table of `x ↦ ν x * ∏ r, w r (x r)` is `RR₂`.
(Karlin–Rinott's original `S-MRR₂` asks that every `|I|`-marginal after `PF₂` tilting on `Iᶜ`
be `MRR₂`; for positive densities on a product of chains this is equivalent to the 2-marginal
form via coordinate slices, and the 2-marginal form is exactly what drives `count_law_NA_of_rr2`.) -/
def IsSMRR2 (d n : ℕ) (ν : Counts n → ℝ) : Prop :=
  (∀ x ∈ validCounts d n, 0 ≤ ν x) ∧
  ∀ (u v : Fin n), u ≠ v →
  ∀ (w : Fin n → ℕ → ℝ), (∀ r, IsPF2Seq (w r)) →
    RR2 (fun i j => ∑ x ∈ validCounts d n,
      if x u = i ∧ x v = j then ν x * ∏ r : Fin n, w r (x r) else 0)

/-- **Exact Equivalence between the Top Rung of the #203 Ladder and Karlin–Rinott `S-MRR₂`**:
`PF2TiltRR2 d n (n - 2)` holds if and only if EVERY nonnegative `RealStable` symmetric tensor
`T : SymTensor d n` has `IsSMRR2 d n (tensorCountLaw T)`! -/
theorem pf2TiltRR2_top_iff_all_realStable_isSMRR2 (d n : ℕ) :
    PF2TiltRR2 d n (n - 2) ↔
    ∀ (T : SymTensor d n), RealStable T → (∀ a, 0 ≤ T.coeff a) →
      IsSMRR2 d n (tensorCountLaw T) := by
  constructor
  · intro hrung T hRS hnn
    refine ⟨fun x _ => Finset.sum_nonneg fun a _ => by split_ifs; exact hnn a; exact le_rfl,
      fun u v huv w hw => hrung T hRS hnn u v huv w hw ⟨((Finset.univ : Finset (Fin n)).erase u).erase v, ?_, ?_⟩⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      omega
    · intro r hru hrv hnot
      exact absurd (Finset.mem_erase.mpr ⟨hrv, Finset.mem_erase.mpr ⟨hru, Finset.mem_univ r⟩⟩) hnot
  · intro hall T hRS hnn u v huv w hw _
    exact (hall T hRS hnn).2 u v huv w hw

/-- **Universal Karlin–Rinott `S-MRR₂` $\implies$ Full Simultaneous `PF₂` / Interval CNA**:
Via `count_law_NA_of_rr2`, **ANY** `IsSMRR2 d n ν` count law (Strongly Rayleigh or not!) tilted
by ANY tuple of `PF₂` weights `w : Fin n → ℕ → ℝ` satisfies full Negative Association
`negCovCounts d` on all `n` blocks! -/
theorem isSMRR2_full_pf2_cna {d n : ℕ} {ν : Counts n → ℝ} (hsm : IsSMRR2 d n ν)
    (w : Fin n → ℕ → ℝ) (hw : ∀ r, IsPF2Seq (w r))
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts d (fun x => ν x * ∏ r : Fin n, w r (x r)) f g := by
  let C : (Counts n → ℝ) → Prop := fun law =>
    ∃ w' : Fin n → ℕ → ℝ, (∀ r, IsPF2Seq (w' r)) ∧
      law = fun x => ν x * ∏ r : Fin n, w' r (x r)
  have hmul_pf2 : ∀ {w1 w2 : ℕ → ℝ}, IsPF2Seq w1 → IsPF2Seq w2 → IsPF2Seq (fun k => w1 k * w2 k) := by
    intro w1 w2 h1 h2
    refine ⟨fun k => mul_nonneg (h1.1 k) (h2.1 k), fun i j m hij => ?_⟩
    calc (w1 i * w2 i) * (w1 (j + m) * w2 (j + m))
        = (w1 i * w1 (j + m)) * (w2 i * w2 (j + m)) := by ring
      _ ≤ (w1 (i + m) * w1 j) * (w2 (i + m) * w2 j) :=
          mul_le_mul (h1.2 i j m hij) (h2.2 i j m hij)
            (mul_nonneg (h2.1 i) (h2.1 (j + m))) (mul_nonneg (h1.1 (i + m)) (h1.1 j))
      _ = (w1 (i + m) * w2 (i + m)) * (w1 j * w2 j) := by ring
  apply count_law_NA_of_rr2 C
  · rintro _ ⟨w', hw', rfl⟩ x hx
    exact mul_nonneg (hsm.1 x hx) (Finset.prod_nonneg fun r _ => (hw' r).1 _)
  · rintro _ ⟨w', hw', rfl⟩ j t b
    let ind : ℕ → ℝ := fun k => if decide (t.val < k) = b then 1 else 0
    have hind : IsPF2Seq ind := by
      cases b with
      | true =>
        have : ind = fun k => if t.val + 1 ≤ k then 1 else 0 := by
          funext k; dsimp only [ind]; by_cases h : t.val < k
          · have h' : t.val + 1 ≤ k := by omega
            simp [h, h']
          · have h' : ¬(t.val + 1 ≤ k) := by omega
            simp [h, h']
        rw [this]; exact isPF2Seq_lower_cutoff (t.val + 1)
      | false =>
        have : ind = fun k => if k ≤ t.val then 1 else 0 := by
          funext k; dsimp only [ind]; by_cases h : t.val < k
          · have h' : ¬(k ≤ t.val) := by omega
            simp [h, h']
          · have h' : k ≤ t.val := by omega
            simp [h, h']
        rw [this]; exact isPF2Seq_upper_cutoff t.val
    let w'' : Fin n → ℕ → ℝ := fun r k => if r = j then w' j k * ind k else w' r k
    refine ⟨w'', fun r => by dsimp only [w'']; split_ifs; exact hmul_pf2 (hw' j) hind; exact hw' r, ?_⟩
    funext x
    have hprod : (∏ r : Fin n, w'' r (x r)) = ind (x j) * ∏ r : Fin n, w' r (x r) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun r => w'' r (x r)) (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ (fun r => w' r (x r)) (Finset.mem_univ j)]
      have herase : (∏ r ∈ Finset.univ.erase j, w'' r (x r)) = ∏ r ∈ Finset.univ.erase j, w' r (x r) :=
        Finset.prod_congr rfl fun r hr => by simp [w'', (Finset.mem_erase.mp hr).1]
      rw [herase]; simp only [w'', ↓reduceIte]; ring
    rw [hprod]; dsimp only [ind]; split_ifs <;> ring
  · rintro _ ⟨w', hw', rfl⟩ u v huv
    exact hsm.2 u v huv w' hw'
  · exact ⟨w, hw, rfl⟩
  · exact hIJ
  · exact hf
  · exact hg

/-! ### Part 3: Concrete Models of `IsSMRR2` & 3-Line Applications of the #203 Ladder -/

/-- **Every 3-Block Partition of EVERY Homogeneous Strongly Rayleigh Measure is Karlin–Rinott `IsSMRR2 d 3`**! -/
theorem srBlockLaw_3block_isSMRR2 {N d : ℕ} (μ : Finset (Fin N) → ℝ)
    (hSR : IsHomogeneousSR d μ) (block : Fin N → Fin 3) :
    IsSMRR2 d 3 (srBlockLaw d μ ∅ (fun _ => 1) block) := by
  obtain ⟨T, hRS, hnn, hT_eq⟩ := srBlockLaw_tensor_encoding μ hSR block
  have hT_sm := (pf2TiltRR2_top_iff_all_realStable_isSMRR2 d 3).mp (pf2TiltRR2_one d 3) T hRS hnn
  have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := by exact_mod_cast Nat.factorial_pos d
  refine ⟨fun x hx => ?_, fun u v huv w hw i₁ i₂ j₁ j₂ hi hj => ?_⟩
  · have h := hT_sm.1 x hx; rw [hT_eq x] at h
    exact nonneg_of_mul_nonneg_right h hfac_pos
  · have h := hT_sm.2 u v huv w hw i₁ i₂ j₁ j₂ hi hj
    have hscale (i j : ℕ) :
        (∑ x ∈ validCounts d 3, if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin 3, w r (x r) else 0) =
        (Nat.factorial d : ℝ) *
          ∑ x ∈ validCounts d 3, if x u = i ∧ x v = j
            then srBlockLaw d μ ∅ (fun _ => 1) block x * ∏ r : Fin 3, w r (x r) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by split_ifs; rw [hT_eq x]; ring; rw [mul_zero]
    dsimp only at h ⊢
    rw [hscale i₁ j₁, hscale i₂ j₂, hscale i₁ j₂, hscale i₂ j₁] at h
    have hsq_pos : 0 < (Nat.factorial d : ℝ) * (Nat.factorial d : ℝ) := mul_pos hfac_pos hfac_pos
    have hdiff : 0 ≤ ((Nat.factorial d : ℝ) * (Nat.factorial d : ℝ)) *
        ((∑ x ∈ validCounts d 3, if x u = i₁ ∧ x v = j₂ then srBlockLaw d μ ∅ (fun _ => 1) block x * ∏ r : Fin 3, w r (x r) else 0) *
         (∑ x ∈ validCounts d 3, if x u = i₂ ∧ x v = j₁ then srBlockLaw d μ ∅ (fun _ => 1) block x * ∏ r : Fin 3, w r (x r) else 0) -
         (∑ x ∈ validCounts d 3, if x u = i₁ ∧ x v = j₁ then srBlockLaw d μ ∅ (fun _ => 1) block x * ∏ r : Fin 3, w r (x r) else 0) *
         (∑ x ∈ validCounts d 3, if x u = i₂ ∧ x v = j₂ then srBlockLaw d μ ∅ (fun _ => 1) block x * ∏ r : Fin 3, w r (x r) else 0)) := by
      linarith
    have := nonneg_of_mul_nonneg_right hdiff hsq_pos
    linarith

/-- **3-Line Application 1 — Projection DPPs / Linear Matroids / Uniform Spanning Trees**:
Every 3-block partition of `detGramMeasure B` satisfies full Negative Association under
**three simultaneous arbitrary intervals** `L k ≤ B_k ≤ U k` (`k ∈ Fin 3`)! -/
theorem detGram_3block_simultaneous_interval_cna {d N : ℕ}
    (B : Matrix (Fin d) (Fin N) ℝ)
    (hfull : ∃ (T₀ : Finset (Fin N)) (hT₀ : T₀.card = d),
      (B.submatrix id (fun r => (T₀.orderIsoOfFin hT₀ r : Fin N))).det ≠ 0)
    (block : Fin N → Fin 3) (L U : Fin 3 → ℕ)
    (I J : Finset (Fin 3)) (hIJ : Disjoint I J)
    (f g : Counts 3 → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts d (fun x =>
      srBlockLaw d (detGramMeasure B) ∅ (fun _ => 1) block x *
        ∏ r : Fin 3, if L r ≤ x r ∧ x r ≤ U r then (1 : ℝ) else 0) f g :=
  stronglyRayleigh_3block_simultaneous_interval_cna (detGramMeasure B)
    (detGram_isHomogeneousSR B hfull) block L U I J hIJ f g hf hg

/-- **3-Line Application 2 — Finite-Time Symmetric Exclusion Process (SEP)**:
Every 3-block partition of `sepChain steps (fun T => if T = T₀ then 1 else 0)` satisfies full
Negative Association under **three simultaneous arbitrary intervals** `L k ≤ B_k ≤ U k`! -/
theorem sep_3block_simultaneous_interval_cna {N d : ℕ}
    (T₀ : Finset (Fin N)) (hT₀ : T₀.card = d)
    (steps : List (Fin N × Fin N × ℝ)) (hsteps : ∀ s ∈ steps, 0 ≤ s.2.2 ∧ s.2.2 ≤ 1)
    (block : Fin N → Fin 3) (L U : Fin 3 → ℕ)
    (I J : Finset (Fin 3)) (hIJ : Disjoint I J)
    (f g : Counts 3 → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts d (fun x =>
      srBlockLaw d (sepChain steps (fun T => if T = T₀ then 1 else 0)) ∅ (fun _ => 1) block x *
        ∏ r : Fin 3, if L r ≤ x r ∧ x r ≤ U r then (1 : ℝ) else 0) f g :=
  stronglyRayleigh_3block_simultaneous_interval_cna _
    (sepChain_preserves_isHomogeneousSR steps hsteps _ (singleton_isHomogeneousSR T₀ hT₀))
    block L U I J hIJ f g hf hg

/-- **3-Line Application 3 — Weighted `d`-Subsets / Conditional Bernoulli Sampling**:
Every 3-block partition of `fun T => ∏ i ∈ T, w i` satisfies full Negative Association under
**three simultaneous arbitrary intervals** `L k ≤ B_k ≤ U k`! -/
theorem weightedSubset_3block_simultaneous_interval_cna {N d : ℕ} (hd : d ≤ N)
    (w : Fin N → ℝ) (hw : ∀ i, 0 < w i)
    (block : Fin N → Fin 3) (L U : Fin 3 → ℕ)
    (I J : Finset (Fin 3)) (hIJ : Disjoint I J)
    (f g : Counts 3 → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts d (fun x =>
      srBlockLaw d (fun T => ∏ i ∈ T, w i) ∅ (fun _ => 1) block x *
        ∏ r : Fin 3, if L r ≤ x r ∧ x r ≤ U r then (1 : ℝ) else 0) f g :=
  stronglyRayleigh_3block_simultaneous_interval_cna _
    (weightedSubset_isHomogeneousSR hd w hw) block L U I J hIJ f g hf hg

end IntervalUrns.StructureTestDrive
