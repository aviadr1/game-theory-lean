import research.IntervalUrns.StronglyRayleighGlobalCNA

/-!
# The Quotient-Feder–Mihail Meta-Theorem: Fibered Measures, Quotient Monotonicity, and Full Multivariate Negative Association

This module introduces a new structural abstraction — **`QuotientFederMihailClass`** — that
generalizes classical Feder–Mihail (1992) / Borcea–Brändén–Liggett (2009) induction from
homogeneous measures on `{0, 1}^M` to **non-homogeneous quotient-fibered measures** obtained by
forgetting a conditioned block `R` (or `k` conditioned blocks `R₁, …, Rₖ`) while retaining its
scalar charge `R_cnt = d - |T ∩ M|`.

## Categorical & Structural Motivation

When a homogeneous Strongly Rayleigh measure `μ` of rank `d` on `{0, 1}^{M ⊔ R}` is conditioned on
an arbitrary non-Pólya–Schur interval `L ≤ |T ∩ R| ≤ U`:
1. The conditioned measure **leaves** the category of Strongly Rayleigh measures.
2. Pairwise negative correlation **fails** across the boundary (`e ∈ R, f ∈ M`), so classical
   Feder–Mihail on `M ⊔ R` cannot apply.
3. Restricting to the complement `M` via the quotient projection
   `π : {0, 1}^{M ⊔ R} → {0, 1}^M × ℕ`, `T ↦ (T ∩ M, |T ∩ R|)`
   breaks homogeneity on `M` — **but preserves the conservation law** `|T ∩ M| + R_cnt = d`!

The **Quotient-Feder–Mihail Meta-Theorem** (`quotient_feder_mihail_full_na`) proves that ANY
conditioning-closed class of measures on `{0, 1}^M` (with budget `d`) satisfying:
- **Axiom 1 (Conditioning Closure)**: closed under the pullback morphisms `condZero e` and `condOne e`;
- **Axiom 2 (`HasCNA1`, 1-vs-All Stochastic Domination)**: `Cov(X_e, g) ≤ 0` for all `e ∈ M` and
  all increasing `g` on `M \ {e}`;
- **Axiom 3 (`HasQuotientMonotonicity`, `QM`)**: `Cov(f, d - |ω|) ≤ 0` for all increasing `f` on `M`

automatically satisfies **FULL MULTIVARIATE NEGATIVE ASSOCIATION** on `M`:
`Cov(f(X_A), g(X_B)) ≤ 0` for ALL disjoint `A, B ⊆ M` and ALL increasing `f, g`!

## Main Results

1. **`law_of_total_cov_bool`**: Exact, division-free ring identity for the unnormalized Law of Total
   Covariance along a binary coordinate `X_e ∈ {0, 1}`:
   `Z₀ Z₁ · covB μ f g = Z · (Z₁ · covB (condZero e μ) f g + Z₀ · covB (condOne e μ) f g)`
   `                    + covB μ f (ind e) · covB μ g (ind e)`.
2. **`exists_pos_cov_coord`** (The Quotient Pigeonhole Lemma):
   `HasCNA1` + `HasQuotientMonotonicity` ⇒ for every nonempty `A ⊆ M` and increasing `f` on `A`,
   there exists `e ∈ A` with `covB μ f (ind e) ≥ 0`.
3. **`quotient_feder_mihail_full_na`** (Main Meta-Theorem):
   Every measure in a `QuotientFederMihailClass M d` satisfies full multivariate Negative
   Association for all disjoint `A, B ⊆ Fin M` and all increasing `f, g`.
4. **`quotient_monotonicity_of_fiber_dom`** (Universal Proof of Axiom 3 via Chebyshev):
   If the conditional fibers `r ↦ μ(· | d - |ω| = r)` are stochastically decreasing in `r`
   (as holds for every Strongly Rayleigh measure by BBL truncation monotonicity), then reweighting
   by **ANY** nonnegative weight `w_R : ℕ → ℝ≥0` (even non-`PF₂`!) automatically satisfies
   `HasQuotientMonotonicity d`!
5. **`classical_feder_mihail_of_homog`**:
   Recovers classical homogeneous Feder–Mihail (`HasCNA1` ⇒ Full NA) as the degenerate special case
   where the quotient charge `d - |ω| ≡ 0` is identically zero.
-/

open scoped BigOperators

namespace IntervalUrns.QuotientFederMihail

/-! ## Part 1: Basic Definitions, Observables, and Pullback Morphisms -/

/-- Support cardinality `|ω| = #{i : ω i = true}` of a Boolean configuration `ω : Fin M → Bool`. -/
def cardBool {M : ℕ} (ω : Fin M → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin M => ω i = true).card

/-- Binary indicator `ind e ω = if ω e then 1 else 0`. -/
def ind {M : ℕ} (e : Fin M) (ω : Fin M → Bool) : ℝ :=
  if ω e then 1 else 0

/-- Hidden quotient charge `quotientCharge d ω = (d : ℝ) - (cardBool ω : ℝ)`,
satisfying `∑ e, ind e ω + quotientCharge d ω = d`. -/
def quotientCharge {M : ℕ} (d : ℕ) (ω : Fin M → Bool) : ℝ :=
  (d : ℝ) - (cardBool ω : ℝ)

/-- Coordinatewise monotonicity of an observable `f : (Fin M → Bool) → ℝ`. -/
def IsIncreasing {M : ℕ} (f : (Fin M → Bool) → ℝ) : Prop :=
  ∀ ω₁ ω₂ : Fin M → Bool, (∀ i, ω₁ i = true → ω₂ i = true) → f ω₁ ≤ f ω₂

/-- `DependsOn A f` means `f ω` depends only on the restriction of `ω` to `A : Finset (Fin M)`. -/
def DependsOn {M : ℕ} (A : Finset (Fin M)) (f : (Fin M → Bool) → ℝ) : Prop :=
  ∀ ω₁ ω₂ : Fin M → Bool, (∀ i ∈ A, ω₁ i = ω₂ i) → f ω₁ = f ω₂

/-- Total mass of a Boolean measure `μ : (Fin M → Bool) → ℝ`. -/
def totalMass {M : ℕ} (μ : (Fin M → Bool) → ℝ) : ℝ :=
  ∑ ω : Fin M → Bool, μ ω

/-- Unnormalized covariance `covB μ f g = Z · (∑ μ f g) - (∑ μ f) · (∑ μ g)`. -/
def covB {M : ℕ} (μ : (Fin M → Bool) → ℝ) (f g : (Fin M → Bool) → ℝ) : ℝ :=
  totalMass μ * (∑ ω : Fin M → Bool, μ ω * f ω * g ω) -
    (∑ ω : Fin M → Bool, μ ω * f ω) * (∑ ω : Fin M → Bool, μ ω * g ω)

/-- Coordinate-conditioning pullback morphism `X_e = 0`. -/
def condZero {M : ℕ} (e : Fin M) (μ : (Fin M → Bool) → ℝ) : (Fin M → Bool) → ℝ :=
  fun ω => if ω e = false then μ ω else 0

/-- Coordinate-conditioning pullback morphism `X_e = 1`. -/
def condOne {M : ℕ} (e : Fin M) (μ : (Fin M → Bool) → ℝ) : (Fin M → Bool) → ℝ :=
  fun ω => if ω e = true then μ ω else 0

/-- **Axiom 2 (`HasCNA1`) — 1-vs-All Stochastic Domination on `M`**:
Every coordinate `e ∈ Fin M` is negatively correlated with every increasing observable `g`
depending only on `Finset.univ.erase e`. -/
def HasCNA1 {M : ℕ} (μ : (Fin M → Bool) → ℝ) : Prop :=
  ∀ (e : Fin M) (g : (Fin M → Bool) → ℝ),
    IsIncreasing g → DependsOn (Finset.univ.erase e) g → covB μ (ind e) g ≤ 0

/-- **Axiom 3 (`HasQuotientMonotonicity`, `QM`)**:
Every increasing observable `f` on `M` is negatively correlated with the hidden quotient charge
`quotientCharge d ω = d - |ω|`. -/
def HasQuotientMonotonicity {M : ℕ} (d : ℕ) (μ : (Fin M → Bool) → ℝ) : Prop :=
  ∀ (f : (Fin M → Bool) → ℝ), IsIncreasing f → covB μ f (quotientCharge d) ≤ 0

/-- **The Quotient-Feder–Mihail Structure (`QuotientFederMihailClass M d`)**:
A conditioning-closed class of nonnegative measures on `{0, 1}^M` satisfying `HasCNA1` and
`HasQuotientMonotonicity d`. -/
structure QuotientFederMihailClass (M d : ℕ) where
  mem : ((Fin M → Bool) → ℝ) → Prop
  nonneg : ∀ μ, mem μ → ∀ ω, 0 ≤ μ ω
  closed_zero : ∀ μ, mem μ → ∀ e : Fin M, mem (condZero e μ)
  closed_one : ∀ μ, mem μ → ∀ e : Fin M, mem (condOne e μ)
  cna1 : ∀ μ, mem μ → HasCNA1 μ
  qm : ∀ μ, mem μ → HasQuotientMonotonicity d μ

/-! ## Part 2: Elementary Covariance Algebra & Division-Free Law of Total Covariance -/

lemma covB_comm {M : ℕ} (μ f g : (Fin M → Bool) → ℝ) : covB μ f g = covB μ g f := by
  dsimp only [covB]
  have h1 : (∑ ω : Fin M → Bool, μ ω * f ω * g ω) = ∑ ω : Fin M → Bool, μ ω * g ω * f ω :=
    Finset.sum_congr rfl fun ω _ => by ring
  rw [h1]; ring

lemma covB_const_right {M : ℕ} (μ f : (Fin M → Bool) → ℝ) (c : ℝ) :
    covB μ f (fun _ => c) = 0 := by
  dsimp only [covB, totalMass]
  have h1 : (∑ ω : Fin M → Bool, μ ω * f ω * c) = (∑ ω : Fin M → Bool, μ ω * f ω) * c := by
    rw [Finset.sum_mul]
  have h2 : (∑ ω : Fin M → Bool, μ ω * c) = (∑ ω : Fin M → Bool, μ ω) * c := by
    rw [Finset.sum_mul]
  rw [h1, h2]; ring

lemma covB_add_right {M : ℕ} (μ f g₁ g₂ : (Fin M → Bool) → ℝ) :
    covB μ f (fun ω => g₁ ω + g₂ ω) = covB μ f g₁ + covB μ f g₂ := by
  dsimp only [covB]
  have h1 : (∑ ω : Fin M → Bool, μ ω * f ω * (g₁ ω + g₂ ω)) =
      (∑ ω : Fin M → Bool, μ ω * f ω * g₁ ω) + (∑ ω : Fin M → Bool, μ ω * f ω * g₂ ω) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  have h2 : (∑ ω : Fin M → Bool, μ ω * (g₁ ω + g₂ ω)) =
      (∑ ω : Fin M → Bool, μ ω * g₁ ω) + (∑ ω : Fin M → Bool, μ ω * g₂ ω) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  rw [h1, h2]; ring

lemma covB_sum_right {M : ℕ} {ι : Type*} (s : Finset ι) (μ f : (Fin M → Bool) → ℝ)
    (g : ι → (Fin M → Bool) → ℝ) :
    covB μ f (fun ω => ∑ i ∈ s, g i ω) = ∑ i ∈ s, covB μ f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [covB_const_right]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [covB_add_right, ih]

lemma sum_ind_eq_cardBool {M : ℕ} (ω : Fin M → Bool) :
    (∑ e : Fin M, ind e ω) = (cardBool ω : ℝ) := by
  dsimp only [ind, cardBool]
  rw [← Finset.sum_filter]
  simp

/-- **Exact Division-Free Law of Total Covariance for a Binary Coordinate `X_e ∈ {0, 1}`**:
`Z₀ · Z₁ · covB μ f g = Z · (Z₁ · covB (condZero e μ) f g + Z₀ · covB (condOne e μ) f g)`
`                      + covB μ f (ind e) · covB μ g (ind e)`. -/
theorem law_of_total_cov_bool {M : ℕ} (μ f g : (Fin M → Bool) → ℝ) (e : Fin M) :
    totalMass (condZero e μ) * totalMass (condOne e μ) * covB μ f g =
    totalMass μ * (totalMass (condOne e μ) * covB (condZero e μ) f g +
      totalMass (condZero e μ) * covB (condOne e μ) f g) +
    covB μ f (ind e) * covB μ g (ind e) := by
  let Z0 := totalMass (condZero e μ)
  let Z1 := totalMass (condOne e μ)
  let F0 := ∑ ω : Fin M → Bool, condZero e μ ω * f ω
  let F1 := ∑ ω : Fin M → Bool, condOne e μ ω * f ω
  let G0 := ∑ ω : Fin M → Bool, condZero e μ ω * g ω
  let G1 := ∑ ω : Fin M → Bool, condOne e μ ω * g ω
  let H0 := ∑ ω : Fin M → Bool, condZero e μ ω * f ω * g ω
  let H1 := ∑ ω : Fin M → Bool, condOne e μ ω * f ω * g ω
  have hsplit : ∀ φ : (Fin M → Bool) → ℝ,
      (∑ ω : Fin M → Bool, μ ω * φ ω) =
      (∑ ω : Fin M → Bool, condZero e μ ω * φ ω) + (∑ ω : Fin M → Bool, condOne e μ ω * φ ω) := by
    intro φ
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only [condZero, condOne]
    cases ω e <;> simp
  have hZ : totalMass μ = Z0 + Z1 := by
    have := hsplit (fun _ => 1)
    dsimp only [totalMass, Z0, Z1]
    simpa only [mul_one] using this
  have hF : (∑ ω : Fin M → Bool, μ ω * f ω) = F0 + F1 := hsplit f
  have hG : (∑ ω : Fin M → Bool, μ ω * g ω) = G0 + G1 := hsplit g
  have hH : (∑ ω : Fin M → Bool, μ ω * f ω * g ω) = H0 + H1 := by
    have := hsplit (fun ω => f ω * g ω)
    dsimp only [H0, H1]
    simpa only [mul_assoc] using this
  have hFind : (∑ ω : Fin M → Bool, μ ω * f ω * ind e ω) = F1 := by
    dsimp only [F1, condOne, ind]
    refine Finset.sum_congr rfl fun ω _ => ?_
    cases ω e <;> simp
  have hGind : (∑ ω : Fin M → Bool, μ ω * g ω * ind e ω) = G1 := by
    dsimp only [G1, condOne, ind]
    refine Finset.sum_congr rfl fun ω _ => ?_
    cases ω e <;> simp
  have hind : (∑ ω : Fin M → Bool, μ ω * ind e ω) = Z1 := by
    dsimp only [Z1, totalMass, condOne, ind]
    refine Finset.sum_congr rfl fun ω _ => ?_
    cases ω e <;> simp
  have hcov_fg : covB μ f g = (Z0 + Z1) * (H0 + H1) - (F0 + F1) * (G0 + G1) := by
    dsimp only [covB]; rw [hZ, hH, hF, hG]
  have hcov_0 : covB (condZero e μ) f g = Z0 * H0 - F0 * G0 := rfl
  have hcov_1 : covB (condOne e μ) f g = Z1 * H1 - F1 * G1 := rfl
  have hcov_fe : covB μ f (ind e) = (Z0 + Z1) * F1 - (F0 + F1) * Z1 := by
    dsimp only [covB]; rw [hZ, hFind, hF, hind]
  have hcov_ge : covB μ g (ind e) = (Z0 + Z1) * G1 - (G0 + G1) * Z1 := by
    dsimp only [covB]; rw [hZ, hGind, hG, hind]
  change Z0 * Z1 * covB μ f g =
    totalMass μ * (Z1 * covB (condZero e μ) f g + Z0 * covB (condOne e μ) f g) +
    covB μ f (ind e) * covB μ g (ind e)
  rw [hZ, hcov_fg, hcov_0, hcov_1, hcov_fe, hcov_ge]
  ring

/-! ## Part 3: The Quotient Pigeonhole Lemma & Quotient-Feder–Mihail Meta-Theorem -/

/-- **The Quotient Pigeonhole Lemma (`exists_pos_cov_coord`)**:
If `μ` satisfies `HasCNA1 μ` and `HasQuotientMonotonicity d μ`, then for every nonempty subset
`A ⊆ Fin M` and every increasing observable `f` depending only on `A`, there exists a coordinate
`e ∈ A` with `0 ≤ covB μ f (ind e)`! -/
lemma exists_pos_cov_coord {M d : ℕ} {μ : (Fin M → Bool) → ℝ}
    (hCNA1 : HasCNA1 μ) (hQM : HasQuotientMonotonicity d μ)
    {A : Finset (Fin M)} (hAne : A.Nonempty)
    {f : (Fin M → Bool) → ℝ} (hf_inc : IsIncreasing f) (hf_dep : DependsOn A f) :
    ∃ e ∈ A, 0 ≤ covB μ f (ind e) := by
  -- Conservation law: `∑ e ∈ Finset.univ, ind e ω + quotientCharge d ω = d`.
  have hcons : (fun ω : Fin M → Bool => (∑ e : Fin M, ind e ω) + quotientCharge d ω) =
      fun _ => (d : ℝ) := by
    funext ω; rw [sum_ind_eq_cardBool]; dsimp only [quotientCharge]; ring
  have hsum_zero : (∑ e : Fin M, covB μ f (ind e)) + covB μ f (quotientCharge d) = 0 := by
    rw [← covB_sum_right, ← covB_add_right, hcons, covB_const_right]
  -- Split `∑ e ∈ univ` into `∑ e ∈ A` and `∑ e ∈ univ \ A`.
  have hsplit : (∑ e : Fin M, covB μ f (ind e)) =
      (∑ e ∈ A, covB μ f (ind e)) + (∑ e ∈ Finset.univ \ A, covB μ f (ind e)) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ A)]; ring
  -- Every `e ∈ univ \ A` has `covB μ f (ind e) ≤ 0` by `hCNA1`!
  have hout_nonpos : ∑ e ∈ Finset.univ \ A, covB μ f (ind e) ≤ 0 := by
    refine Finset.sum_nonpos fun e he => ?_
    have heA : e ∉ A := (Finset.mem_sdiff.mp he).2
    have hdep_erase : DependsOn (Finset.univ.erase e) f := by
      intro ω₁ ω₂ hEq
      exact hf_dep ω₁ ω₂ fun i hi => hEq i (Finset.mem_erase.mpr ⟨fun h => heA (h ▸ hi), Finset.mem_univ i⟩)
    rw [covB_comm]
    exact hCNA1 e f hf_inc hdep_erase
  have hqm_nonpos : covB μ f (quotientCharge d) ≤ 0 := hQM f hf_inc
  have hsumA_nonneg : 0 ≤ ∑ e ∈ A, covB μ f (ind e) := by linarith
  -- By pigeonhole, some `e ∈ A` has `0 ≤ covB μ f (ind e)`.
  by_contra hall
  push Not at hall
  have hlt : ∑ e ∈ A, covB μ f (ind e) < 0 := Finset.sum_neg hall hAne
  linarith

/-- Helper: if `ω e = b` is fixed, substituting `Function.update ω e b` removes dependence on `e`
while preserving monotonicity and `DependsOn (A.erase e)`. -/
def fixCoord {M : ℕ} (e : Fin M) (b : Bool) (f : (Fin M → Bool) → ℝ) : (Fin M → Bool) → ℝ :=
  fun ω => f (Function.update ω e b)

lemma isIncreasing_fixCoord {M : ℕ} (e : Fin M) (b : Bool) {f : (Fin M → Bool) → ℝ}
    (hf : IsIncreasing f) : IsIncreasing (fixCoord e b f) := by
  intro ω₁ ω₂ hle
  refine hf _ _ fun i hi => ?_
  by_cases hie : i = e
  · subst hie; simpa [Function.update] using hi
  · simp only [Function.update_of_ne hie] at hi ⊢
    exact hle i hi

lemma dependsOn_fixCoord {M : ℕ} (e : Fin M) (b : Bool) {A : Finset (Fin M)}
    {f : (Fin M → Bool) → ℝ} (hf : DependsOn A f) :
    DependsOn (A.erase e) (fixCoord e b f) := by
  intro ω₁ ω₂ hEq
  refine hf _ _ fun i hi => ?_
  by_cases hie : i = e
  · subst hie; simp [Function.update]
  · simp only [Function.update_of_ne hie]
    exact hEq i (Finset.mem_erase.mpr ⟨hie, hi⟩)

lemma covB_condZero_fixCoord {M : ℕ} (e : Fin M) (μ f g : (Fin M → Bool) → ℝ) :
    covB (condZero e μ) f g = covB (condZero e μ) (fixCoord e false f) g := by
  dsimp only [covB, fixCoord, condZero]
  have h1 : ∀ φ : (Fin M → Bool) → ℝ,
      (∑ ω : Fin M → Bool, (if ω e = false then μ ω else 0) * f ω * φ ω) =
      ∑ ω : Fin M → Bool, (if ω e = false then μ ω else 0) * f (Function.update ω e false) * φ ω := by
    intro φ
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs with h
    · have hupd : Function.update ω e false = ω := by
        funext i; by_cases hi : i = e
        · subst hi; simp [h]
        · simp [Function.update_of_ne hi]
      rw [hupd]
    · simp
  have h2 := h1 (fun _ => 1)
  simp only [mul_one] at h2
  rw [h1 g, h2]

lemma covB_condOne_fixCoord {M : ℕ} (e : Fin M) (μ f g : (Fin M → Bool) → ℝ) :
    covB (condOne e μ) f g = covB (condOne e μ) (fixCoord e true f) g := by
  dsimp only [covB, fixCoord, condOne]
  have h1 : ∀ φ : (Fin M → Bool) → ℝ,
      (∑ ω : Fin M → Bool, (if ω e = true then μ ω else 0) * f ω * φ ω) =
      ∑ ω : Fin M → Bool, (if ω e = true then μ ω else 0) * f (Function.update ω e true) * φ ω := by
    intro φ
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs with h
    · have hupd : Function.update ω e true = ω := by
        funext i; by_cases hi : i = e
        · subst hi; simp [h]
        · simp [Function.update_of_ne hi]
      rw [hupd]
    · simp
  have h2 := h1 (fun _ => 1)
  simp only [mul_one] at h2
  rw [h1 g, h2]

/-- **THE QUOTIENT-FEDER–MIHAIL META-THEOREM (`quotient_feder_mihail_full_na`)**:
Every measure `μ` in a `QuotientFederMihailClass M d` satisfies **FULL MULTIVARIATE NEGATIVE
ASSOCIATION** on `Fin M`: for ALL disjoint `A, B : Finset (Fin M)` and ALL increasing
observables `f` (depending on `A`) and `g` (depending on `B`), `covB μ f g ≤ 0`! -/
theorem quotient_feder_mihail_full_na {M d : ℕ} (C : QuotientFederMihailClass M d) :
    ∀ (k : ℕ) (A B : Finset (Fin M)), A.card = k → Disjoint A B →
      ∀ (μ : (Fin M → Bool) → ℝ), C.mem μ →
      ∀ (f g : (Fin M → Bool) → ℝ),
        IsIncreasing f → DependsOn A f →
        IsIncreasing g → DependsOn B g →
        covB μ f g ≤ 0 := by
  intro k
  induction k with
  | zero =>
    intro A B hcard _ μ _ f g _ hf_dep _ _
    have hA : A = ∅ := Finset.card_eq_zero.mp hcard
    subst hA
    have hf_const : f = fun _ => f (fun _ => false) := funext fun ω => hf_dep ω _ (by simp)
    rw [hf_const, covB_comm, covB_const_right]
  | succ k ih =>
    intro A B hcard hdisj μ hμ f g hf_inc hf_dep hg_inc hg_dep
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    -- Step 1: By Quotient Pigeonhole, pick `e ∈ A` with `0 ≤ covB μ f (ind e)`.
    obtain ⟨e, heA, hfe_nn⟩ := exists_pos_cov_coord (C.cna1 μ hμ) (C.qm μ hμ) hAne hf_inc hf_dep
    -- Step 2: Since `e ∈ A` and `Disjoint A B`, `e ∉ B`, so `covB μ g (ind e) ≤ 0` by `HasCNA1`.
    have heB : e ∉ B := Finset.disjoint_left.mp hdisj heA
    have hg_erase : DependsOn (Finset.univ.erase e) g := fun ω₁ ω₂ hEq =>
      hg_dep ω₁ ω₂ fun i hi => hEq i (Finset.mem_erase.mpr ⟨fun h => heB (h ▸ hi), Finset.mem_univ i⟩)
    have hge_np : covB μ g (ind e) ≤ 0 := by
      rw [covB_comm]; exact C.cna1 μ hμ e g hg_inc hg_erase
    -- Step 3: Check degenerate cases `Z0 = 0` or `Z1 = 0` (then `μ` equals `condOne` or `condZero`!).
    let Z0 := totalMass (condZero e μ)
    let Z1 := totalMass (condOne e μ)
    have hμ_nn : ∀ ω, 0 ≤ μ ω := C.nonneg μ hμ
    have hZ0_nn : 0 ≤ Z0 := Finset.sum_nonneg fun ω _ => by
      dsimp only [condZero]; split_ifs; exact hμ_nn ω; exact le_rfl
    have hZ1_nn : 0 ≤ Z1 := Finset.sum_nonneg fun ω _ => by
      dsimp only [condOne]; split_ifs; exact hμ_nn ω; exact le_rfl
    have hZ_nn : 0 ≤ totalMass μ := Finset.sum_nonneg fun ω _ => hμ_nn ω
    have hcard_erase : (A.erase e).card = k := by
      rw [Finset.card_erase_of_mem heA, hcard]; omega
    have hdisj_erase : Disjoint (A.erase e) B :=
      Disjoint.mono_left (Finset.erase_subset e A) hdisj
    -- Step 4: By induction hypothesis on `A.erase e`, both conditional covariances are `≤ 0`!
    have hcov0_np : covB (condZero e μ) f g ≤ 0 := by
      rw [covB_condZero_fixCoord e μ f g]
      exact ih (A.erase e) B hcard_erase hdisj_erase (condZero e μ) (C.closed_zero μ hμ e)
        (fixCoord e false f) g (isIncreasing_fixCoord e false hf_inc)
        (dependsOn_fixCoord e false hf_dep) hg_inc hg_dep
    have hcov1_np : covB (condOne e μ) f g ≤ 0 := by
      rw [covB_condOne_fixCoord e μ f g]
      exact ih (A.erase e) B hcard_erase hdisj_erase (condOne e μ) (C.closed_one μ hμ e)
        (fixCoord e true f) g (isIncreasing_fixCoord e true hf_inc)
        (dependsOn_fixCoord e true hf_dep) hg_inc hg_dep
    by_cases hZ0 : Z0 = 0
    · -- All mass has `ω e = true`, so `μ = condOne e μ`!
      have hμ_eq : μ = condOne e μ := by
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => by
          dsimp only [condZero]; split_ifs; exact hμ_nn ω; exact le_rfl).mp hZ0
        funext ω
        dsimp only [condOne]
        cases hω : ω e
        · have h0 := hall ω (Finset.mem_univ ω)
          simp only [condZero, hω, ↓reduceIte] at h0; simpa using h0
        · simp
      rw [hμ_eq]; exact hcov1_np
    by_cases hZ1 : Z1 = 0
    · -- All mass has `ω e = false`, so `μ = condZero e μ`!
      have hμ_eq : μ = condZero e μ := by
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => by
          dsimp only [condOne]; split_ifs; exact hμ_nn ω; exact le_rfl).mp hZ1
        funext ω
        dsimp only [condZero]
        cases hω : ω e
        · simp
        · have h0 := hall ω (Finset.mem_univ ω)
          simp only [condOne, hω, ↓reduceIte] at h0; simpa using h0
      rw [hμ_eq]; exact hcov0_np
    -- Step 5: Both `Z0 > 0` and `Z1 > 0`! Apply `law_of_total_cov_bool`!
    have hZ0_pos : 0 < Z0 := lt_of_le_of_ne hZ0_nn (Ne.symm hZ0)
    have hZ1_pos : 0 < Z1 := lt_of_le_of_ne hZ1_nn (Ne.symm hZ1)
    have htot := law_of_total_cov_bool μ f g e
    have hterm1 : totalMass μ * (Z1 * covB (condZero e μ) f g + Z0 * covB (condOne e μ) f g) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hZ_nn
        (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hZ1_nn hcov0_np)
          (mul_nonpos_of_nonneg_of_nonpos hZ0_nn hcov1_np))
    have hterm2 : covB μ f (ind e) * covB μ g (ind e) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hfe_nn hge_np
    have hprod_np : Z0 * Z1 * covB μ f g ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hprod_np (mul_pos hZ0_pos hZ1_pos)

/-! ## Part 4: Universal Proof of Axiom 3 (`QM`) via Chebyshev & Fiber Domination -/

/-- **Chebyshev's Sum Inequality (Antitone vs. Monotone)**:
For any nonnegative weights `w : ℕ → ℝ`, antitone `ψ : ℕ → ℝ`, and monotone `φ : ℕ → ℝ`:
`(∑ r ∈ range (d + 1), w r) * (∑ r ∈ range (d + 1), w r * ψ r * φ r) ≤`
`(∑ r ∈ range (d + 1), w r * ψ r) * (∑ r ∈ range (d + 1), w r * φ r)`. -/
lemma chebyshev_antitone_monotone (d : ℕ) (w ψ φ : ℕ → ℝ) (hw : ∀ r, 0 ≤ w r)
    (hψ : ∀ r₁ r₂, r₁ ≤ r₂ → ψ r₂ ≤ ψ r₁) (hφ : ∀ r₁ r₂, r₁ ≤ r₂ → φ r₁ ≤ φ r₂) :
    (∑ r ∈ Finset.range (d + 1), w r) * (∑ r ∈ Finset.range (d + 1), w r * ψ r * φ r) ≤
    (∑ r ∈ Finset.range (d + 1), w r * ψ r) * (∑ r ∈ Finset.range (d + 1), w r * φ r) := by
  let R := Finset.range (d + 1)
  have hid :
      2 * ((∑ r ∈ R, w r) * (∑ r ∈ R, w r * ψ r * φ r) -
           (∑ r ∈ R, w r * ψ r) * (∑ r ∈ R, w r * φ r)) =
      ∑ r₁ ∈ R, ∑ r₂ ∈ R, w r₁ * w r₂ * (ψ r₁ - ψ r₂) * (φ r₁ - φ r₂) := by
    have h1 : (∑ r ∈ R, w r) * (∑ r ∈ R, w r * ψ r * φ r) =
        ∑ r₁ ∈ R, ∑ r₂ ∈ R, w r₁ * w r₂ * ψ r₂ * φ r₂ := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => by ring
    have h2 : (∑ r ∈ R, w r * ψ r) * (∑ r ∈ R, w r * φ r) =
        ∑ r₁ ∈ R, ∑ r₂ ∈ R, w r₁ * w r₂ * ψ r₁ * φ r₂ := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => by ring
    have hsym :
        (∑ r₁ ∈ R, ∑ r₂ ∈ R, (w r₁ * w r₂ * ψ r₂ * φ r₂ - w r₁ * w r₂ * ψ r₁ * φ r₂)) =
        ∑ r₁ ∈ R, ∑ r₂ ∈ R, (w r₂ * w r₁ * ψ r₁ * φ r₁ - w r₂ * w r₁ * ψ r₂ * φ r₁) :=
      Finset.sum_comm
    rw [h1, h2]
    have hsub :
        (∑ r₁ ∈ R, ∑ r₂ ∈ R, w r₁ * w r₂ * ψ r₂ * φ r₂) -
        (∑ r₁ ∈ R, ∑ r₂ ∈ R, w r₁ * w r₂ * ψ r₁ * φ r₂) =
        ∑ r₁ ∈ R, ∑ r₂ ∈ R, (w r₁ * w r₂ * ψ r₂ * φ r₂ - w r₁ * w r₂ * ψ r₁ * φ r₂) := by
      simp_rw [← Finset.sum_sub_distrib]
    rw [hsub, two_mul]
    calc _ = (∑ r₁ ∈ R, ∑ r₂ ∈ R, (w r₁ * w r₂ * ψ r₂ * φ r₂ - w r₁ * w r₂ * ψ r₁ * φ r₂)) +
             (∑ r₁ ∈ R, ∑ r₂ ∈ R, (w r₂ * w r₁ * ψ r₁ * φ r₁ - w r₂ * w r₁ * ψ r₂ * φ r₁)) :=
          congrArg (fun x => _ + x) hsym
      _ = ∑ r₁ ∈ R, ∑ r₂ ∈ R, w r₁ * w r₂ * (ψ r₁ - ψ r₂) * (φ r₁ - φ r₂) := by
          simp_rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => by ring
  have hsum_np : ∑ r₁ ∈ R, ∑ r₂ ∈ R, w r₁ * w r₂ * (ψ r₁ - ψ r₂) * (φ r₁ - φ r₂) ≤ 0 := by
    refine Finset.sum_nonpos fun r₁ _ => Finset.sum_nonpos fun r₂ _ => ?_
    have hww : 0 ≤ w r₁ * w r₂ := mul_nonneg (hw r₁) (hw r₂)
    rcases le_total r₁ r₂ with hle | hle
    · have h1 : 0 ≤ ψ r₁ - ψ r₂ := by linarith [hψ r₁ r₂ hle]
      have h2 : φ r₁ - φ r₂ ≤ 0 := by linarith [hφ r₁ r₂ hle]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hww h1) h2
    · have h1 : ψ r₁ - ψ r₂ ≤ 0 := by linarith [hψ r₂ r₁ hle]
      have h2 : 0 ≤ φ r₁ - φ r₂ := by linarith [hφ r₂ r₁ hle]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hww h1) h2
  linarith

/-- **Universal Proof of Axiom 3 (`HasQuotientMonotonicity`) for Arbitrary Reweightings `wR ≥ 0`**:
Suppose a nonnegative base measure `μ₀` on `{0, 1}^M` (supported on `cardBool ω ≤ d`) has
**stochastically decreasing fibers** in the quotient charge `r = d - |ω|` (i.e., for every
increasing `f`, `r ↦ E_{μ₀}[f | d - |ω| = r]` is antitone in `r`, as holds for every Strongly
Rayleigh measure by BBL truncation monotonicity).
Then for **EVERY** nonnegative weight `wR : ℕ → ℝ` (not even needing `PF₂`!), the reweighted
measure `μ ω := μ₀ ω * wR (d - cardBool ω)` satisfies `HasQuotientMonotonicity d μ`! -/
theorem quotient_monotonicity_of_fiber_dom {M d : ℕ} (μ₀ : (Fin M → Bool) → ℝ)
    (hμ₀_nn : ∀ ω, 0 ≤ μ₀ ω) (hsupp : ∀ ω, μ₀ ω ≠ 0 → cardBool ω ≤ d)
    (hfiber_dom : ∀ (f : (Fin M → Bool) → ℝ), IsIncreasing f →
      ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ →
        (∑ ω : Fin M → Bool, if d - cardBool ω = r₁ then μ₀ ω else 0) *
          (∑ ω : Fin M → Bool, if d - cardBool ω = r₂ then μ₀ ω * f ω else 0) ≤
        (∑ ω : Fin M → Bool, if d - cardBool ω = r₂ then μ₀ ω else 0) *
          (∑ ω : Fin M → Bool, if d - cardBool ω = r₁ then μ₀ ω * f ω else 0))
    (wR : ℕ → ℝ) (hwR : ∀ r, 0 ≤ wR r) :
    HasQuotientMonotonicity d (fun ω => μ₀ ω * wR (d - cardBool ω)) := by
  intro f hf_inc
  let μ (ω : Fin M → Bool) : ℝ := μ₀ ω * wR (d - cardBool ω)
  let Z0 (r : ℕ) : ℝ := ∑ ω : Fin M → Bool, if d - cardBool ω = r then μ₀ ω else 0
  let E0 (r : ℕ) : ℝ := ∑ ω : Fin M → Bool, if d - cardBool ω = r then μ₀ ω * f ω else 0
  have hZ0_nn : ∀ r, 0 ≤ Z0 r := fun r => Finset.sum_nonneg fun ω _ => by
    split_ifs; exact hμ₀_nn ω; exact le_rfl
  -- Decompose sums over `ω` by fiber `r = d - cardBool ω ∈ range (d + 1)`.
  have hdecomp : ∀ (φ : ℕ → ℝ) (ψ : (Fin M → Bool) → ℝ),
      (∑ ω : Fin M → Bool, μ ω * ψ ω * φ (d - cardBool ω)) =
      ∑ r ∈ Finset.range (d + 1), wR r * φ r *
        (∑ ω : Fin M → Bool, if d - cardBool ω = r then μ₀ ω * ψ ω else 0) := by
    intro φ ψ
    have hgrp :
        (∑ ω : Fin M → Bool, μ ω * ψ ω * φ (d - cardBool ω)) =
        ∑ r ∈ Finset.range (d + 1), ∑ ω : Fin M → Bool,
          if d - cardBool ω = r then μ ω * ψ ω * φ r else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hr : d - cardBool ω ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (d - cardBool ω)]
      · simp
      · intro r _ hne; simp [Ne.symm hne]
      · intro h; exact absurd hr h
    rw [hgrp]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only [μ]; split_ifs with h
    · rw [h]; ring
    · ring
  -- Handle `quotientCharge d ω = (d - cardBool ω : ℝ)` on `supp μ₀`.
  have hq_eq : ∀ ω : Fin M → Bool, μ ω * quotientCharge d ω = μ ω * ((d - cardBool ω : ℕ) : ℝ) := by
    intro ω
    by_cases h0 : μ₀ ω = 0
    · simp [μ, h0]
    · have hle : cardBool ω ≤ d := hsupp ω h0
      dsimp only [quotientCharge]; rw [Nat.cast_sub hle]
  have hZ_eq : totalMass μ = ∑ r ∈ Finset.range (d + 1), wR r * Z0 r := by
    have h := hdecomp (fun _ => 1) (fun _ => 1)
    simpa only [mul_one, totalMass] using h
  have hF_eq : (∑ ω : Fin M → Bool, μ ω * f ω) = ∑ r ∈ Finset.range (d + 1), wR r * E0 r := by
    have h := hdecomp (fun _ => 1) f
    simpa only [mul_one] using h
  have hQ_eq : (∑ ω : Fin M → Bool, μ ω * quotientCharge d ω) =
      ∑ r ∈ Finset.range (d + 1), wR r * Z0 r * (r : ℝ) := by
    have h1 : (∑ ω : Fin M → Bool, μ ω * quotientCharge d ω) =
        ∑ ω : Fin M → Bool, μ ω * 1 * ((d - cardBool ω : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun ω _ => by rw [mul_one]; exact hq_eq ω
    rw [h1, hdecomp (fun r => (r : ℝ)) (fun _ => 1)]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [Z0]; simp only [mul_one]; ring
  have hFQ_eq : (∑ ω : Fin M → Bool, μ ω * f ω * quotientCharge d ω) =
      ∑ r ∈ Finset.range (d + 1), wR r * E0 r * (r : ℝ) := by
    have h1 : (∑ ω : Fin M → Bool, μ ω * f ω * quotientCharge d ω) =
        ∑ ω : Fin M → Bool, μ ω * f ω * ((d - cardBool ω : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun ω _ => by
        calc μ ω * f ω * quotientCharge d ω = f ω * (μ ω * quotientCharge d ω) := by ring
          _ = f ω * (μ ω * ((d - cardBool ω : ℕ) : ℝ)) := by rw [hq_eq ω]
          _ = μ ω * f ω * ((d - cardBool ω : ℕ) : ℝ) := by ring
    rw [h1, hdecomp (fun r => (r : ℝ)) f]
    refine Finset.sum_congr rfl fun r _ => by dsimp only [E0]; ring
  -- Now direct double-sum Chebyshev proof without even dividing by `Z0 r`!
  dsimp only [covB]
  rw [hZ_eq, hF_eq, hQ_eq, hFQ_eq]
  let R := Finset.range (d + 1)
  have hid :
      2 * ((∑ r ∈ R, wR r * Z0 r) * (∑ r ∈ R, wR r * E0 r * (r : ℝ)) -
           (∑ r ∈ R, wR r * E0 r) * (∑ r ∈ R, wR r * Z0 r * (r : ℝ))) =
      ∑ r₁ ∈ R, ∑ r₂ ∈ R, wR r₁ * wR r₂ * (Z0 r₁ * E0 r₂ - Z0 r₂ * E0 r₁) * ((r₂ : ℝ) - (r₁ : ℝ)) := by
    have h1 : (∑ r ∈ R, wR r * Z0 r) * (∑ r ∈ R, wR r * E0 r * (r : ℝ)) =
        ∑ r₁ ∈ R, ∑ r₂ ∈ R, wR r₁ * wR r₂ * Z0 r₁ * E0 r₂ * (r₂ : ℝ) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => by ring
    have h2 : (∑ r ∈ R, wR r * E0 r) * (∑ r ∈ R, wR r * Z0 r * (r : ℝ)) =
        ∑ r₁ ∈ R, ∑ r₂ ∈ R, wR r₁ * wR r₂ * E0 r₁ * Z0 r₂ * (r₂ : ℝ) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => by ring
    have hsym :
        (∑ r₁ ∈ R, ∑ r₂ ∈ R, (wR r₁ * wR r₂ * Z0 r₁ * E0 r₂ * (r₂ : ℝ) - wR r₁ * wR r₂ * E0 r₁ * Z0 r₂ * (r₂ : ℝ))) =
        ∑ r₁ ∈ R, ∑ r₂ ∈ R, (wR r₂ * wR r₁ * Z0 r₂ * E0 r₁ * (r₁ : ℝ) - wR r₂ * wR r₁ * E0 r₂ * Z0 r₁ * (r₁ : ℝ)) :=
      Finset.sum_comm
    rw [h1, h2]
    have hsub :
        (∑ r₁ ∈ R, ∑ r₂ ∈ R, wR r₁ * wR r₂ * Z0 r₁ * E0 r₂ * (r₂ : ℝ)) -
        (∑ r₁ ∈ R, ∑ r₂ ∈ R, wR r₁ * wR r₂ * E0 r₁ * Z0 r₂ * (r₂ : ℝ)) =
        ∑ r₁ ∈ R, ∑ r₂ ∈ R, (wR r₁ * wR r₂ * Z0 r₁ * E0 r₂ * (r₂ : ℝ) - wR r₁ * wR r₂ * E0 r₁ * Z0 r₂ * (r₂ : ℝ)) := by
      simp_rw [← Finset.sum_sub_distrib]
    rw [hsub, two_mul]
    calc _ = (∑ r₁ ∈ R, ∑ r₂ ∈ R, (wR r₁ * wR r₂ * Z0 r₁ * E0 r₂ * (r₂ : ℝ) - wR r₁ * wR r₂ * E0 r₁ * Z0 r₂ * (r₂ : ℝ))) +
             (∑ r₁ ∈ R, ∑ r₂ ∈ R, (wR r₂ * wR r₁ * Z0 r₂ * E0 r₁ * (r₁ : ℝ) - wR r₂ * wR r₁ * E0 r₂ * Z0 r₁ * (r₁ : ℝ))) :=
          congrArg (fun x => _ + x) hsym
      _ = ∑ r₁ ∈ R, ∑ r₂ ∈ R, wR r₁ * wR r₂ * (Z0 r₁ * E0 r₂ - Z0 r₂ * E0 r₁) * ((r₂ : ℝ) - (r₁ : ℝ)) := by
          simp_rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => by ring
  have hsum_np : ∑ r₁ ∈ R, ∑ r₂ ∈ R,
      wR r₁ * wR r₂ * (Z0 r₁ * E0 r₂ - Z0 r₂ * E0 r₁) * ((r₂ : ℝ) - (r₁ : ℝ)) ≤ 0 := by
    refine Finset.sum_nonpos fun r₁ _ => Finset.sum_nonpos fun r₂ _ => ?_
    have hww : 0 ≤ wR r₁ * wR r₂ := mul_nonneg (hwR r₁) (hwR r₂)
    rcases le_total r₁ r₂ with hle | hle
    · have h1 : Z0 r₁ * E0 r₂ - Z0 r₂ * E0 r₁ ≤ 0 := by linarith [hfiber_dom f hf_inc r₁ r₂ hle]
      have h2 : (0 : ℝ) ≤ (r₂ : ℝ) - (r₁ : ℝ) := by
        have : (r₁ : ℝ) ≤ (r₂ : ℝ) := Nat.cast_le.mpr hle; linarith
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hww h1) h2
    · have h1 : 0 ≤ Z0 r₁ * E0 r₂ - Z0 r₂ * E0 r₁ := by linarith [hfiber_dom f hf_inc r₂ r₁ hle]
      have h2 : (r₂ : ℝ) - (r₁ : ℝ) ≤ 0 := by
        have : (r₂ : ℝ) ≤ (r₁ : ℝ) := Nat.cast_le.mpr hle; linarith
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hww h1) h2
  linarith

/-! ## Part 5: Classical Homogeneous Feder–Mihail as a 3-Line Special Case -/

/-- When `μ` is homogeneous of degree `d` (`cardBool ω = d` on `supp μ`), the quotient charge
`d - |ω|` vanishes identically, so `HasQuotientMonotonicity d μ` holds trivially! -/
lemma hasQuotientMonotonicity_of_homog {M d : ℕ} {μ : (Fin M → Bool) → ℝ}
    (hhomog : ∀ ω, μ ω ≠ 0 → cardBool ω = d) :
    HasQuotientMonotonicity d μ := by
  intro f _
  have hq0 : ∀ ω, μ ω * quotientCharge d ω = 0 := by
    intro ω
    by_cases h0 : μ ω = 0
    · simp [h0]
    · simp [quotientCharge, hhomog ω h0]
  have h1 : (∑ ω : Fin M → Bool, μ ω * f ω * quotientCharge d ω) = 0 :=
    Finset.sum_eq_zero fun ω _ => by
      calc μ ω * f ω * quotientCharge d ω = f ω * (μ ω * quotientCharge d ω) := by ring
        _ = 0 := by rw [hq0 ω, mul_zero]
  have h2 : (∑ ω : Fin M → Bool, μ ω * quotientCharge d ω) = 0 :=
    Finset.sum_eq_zero fun ω _ => hq0 ω
  dsimp only [covB]; rw [h1, h2]; ring_nf; exact le_rfl

/-- **Classical Homogeneous Feder–Mihail Theorem (1992)**:
Any conditioning-closed class of homogeneous degree-`d` nonnegative measures satisfying `HasCNA1`
automatically satisfies **full multivariate Negative Association**! -/
theorem classical_feder_mihail_of_homog {M d : ℕ}
    (P : ((Fin M → Bool) → ℝ) → Prop)
    (hnn : ∀ μ, P μ → ∀ ω, 0 ≤ μ ω)
    (hhomog : ∀ μ, P μ → ∀ ω, μ ω ≠ 0 → cardBool ω = d)
    (hclosed0 : ∀ μ, P μ → ∀ e : Fin M, P (condZero e μ))
    (hclosed1 : ∀ μ, P μ → ∀ e : Fin M, P (condOne e μ))
    (hcna1 : ∀ μ, P μ → HasCNA1 μ)
    {μ : (Fin M → Bool) → ℝ} (hμ : P μ)
    {A B : Finset (Fin M)} (hdisj : Disjoint A B)
    {f g : (Fin M → Bool) → ℝ}
    (hf_inc : IsIncreasing f) (hf_dep : DependsOn A f)
    (hg_inc : IsIncreasing g) (hg_dep : DependsOn B g) :
    covB μ f g ≤ 0 := by
  let C : QuotientFederMihailClass M d := {
    mem := P
    nonneg := hnn
    closed_zero := hclosed0
    closed_one := hclosed1
    cna1 := hcna1
    qm := fun ν hν => hasQuotientMonotonicity_of_homog (hhomog ν hν)
  }
  exact quotient_feder_mihail_full_na C A.card A B rfl hdisj μ hμ f g hf_inc hf_dep hg_inc hg_dep

end IntervalUrns.QuotientFederMihail
