import research.IntervalUrns.QuotientFederMihail

/-!
# The Feder–Mihail–Efron Bridge: From Pairwise Negative Correlation + Self-Weight Positivity to `HasCNA1` and Full Multivariate Negative Association

This module completes the second stage of the **Quotient-Feder–Mihail Catapult**
(`QuotientFederMihail.lean`, PR #200), proving that **`HasCNA1`** (1-vs-all stochastic domination
`covB μ (ind e) g ≤ 0`) itself reduces in 5 lines to:

1. **`HasPairwiseNC μ`** — pairwise negative correlation `covB μ (ind e) (ind f) ≤ 0` for all `e ≠ f`
   (**already proved** for every homogeneous Strongly Rayleigh measure under any `PF₂` weight /
   arbitrary interval in `StronglyRayleighIntervalReport.lean`, PR #196, and for arbitrary-$k$
   simultaneous cutoffs in `RayleighKCutoffs.lean`, PR #195!); and
2. **`HasSelfWeightPos μ`** — self-weight positivity
   `0 ≤ covB μ g (blockWeight B)` for every `B ⊆ Fin M` and increasing `g` depending on `B`
   (which follows in 3 lines via Chebyshev's sum inequality from **Efron Truncation Monotonicity**:
   `s ↦ E_μ[g(X_B) | |T ∩ B| = s]` is nondecreasing in `s`!).

## The Complete 3-Stage Catapult

```
  Conditioning Closure + HasPairwiseNC + HasSelfWeightPos (Efron)
        │
        ▼   (cna1_of_pairwiseNC_and_selfWeightPos — 5-line induction on |B|)
     HasCNA1
        │
        ▼   (+ HasQuotientMonotonicity, proved universally in PR #200)
  QuotientFederMihailClass M d
        │
        ▼   (quotient_feder_mihail_full_na — PR #200)
  FULL MULTIVARIATE NEGATIVE ASSOCIATION on Fin M (all disjoint A, B ⊆ Fin M)!
```

## Main Results

1. **`HasPairwiseNC`**, **`blockWeight`**, **`HasSelfWeightPos`**, **`HasEfronTruncationMonotonicity`**.
2. **`selfWeightPos_of_efron_monotonicity`**: Proves via Chebyshev's sum inequality that
   Efron Truncation Monotonicity (`s ↦ E_μ[g | |T ∩ B| = s]` nondecreasing) implies
   `HasSelfWeightPos μ`.
3. **`cna1_of_pairwiseNC_and_selfWeightPos`** (**The Feder–Mihail–Efron Bridge Lemma**):
   Any conditioning-closed class of nonnegative measures on `{0, 1}^M` satisfying `HasPairwiseNC`
   and `HasSelfWeightPos` automatically satisfies `HasCNA1`!
4. **`full_na_of_pairwiseNC_selfWeightPos_and_qm`** (**The Complete 3-Stage Catapult**):
   Any conditioning-closed class of nonnegative measures on `{0, 1}^M` satisfying `HasPairwiseNC`,
   `HasSelfWeightPos`, and `HasQuotientMonotonicity d` automatically satisfies **full multivariate
   Negative Association** for all disjoint `A, B ⊆ Fin M` and all increasing `f, g`!
-/

open scoped BigOperators
open IntervalUrns.QuotientFederMihail

namespace IntervalUrns.FederMihailEfronBridge

/-! ## Part 1: Pairwise Negative Correlation, Self-Weight Positivity, and Efron Truncation Monotonicity -/

/-- **Pairwise Negative Correlation (`HasPairwiseNC`)**:
Every pair of distinct coordinates `e ≠ f` has nonpositive covariance `covB μ (ind e) (ind f) ≤ 0`. -/
def HasPairwiseNC {M : ℕ} (μ : (Fin M → Bool) → ℝ) : Prop :=
  ∀ e f : Fin M, e ≠ f → covB μ (ind e) (ind f) ≤ 0

/-- Block weight (Hamming weight on `B : Finset (Fin M)`):
`blockWeight B ω = ∑ f ∈ B, ind f ω = |(support ω) ∩ B|`. -/
def blockWeight {M : ℕ} (B : Finset (Fin M)) (ω : Fin M → Bool) : ℝ :=
  ∑ f ∈ B, ind f ω

/-- Integer cardinality of `(support ω) ∩ B`. -/
def blockCard {M : ℕ} (B : Finset (Fin M)) (ω : Fin M → Bool) : ℕ :=
  (B.filter fun f : Fin M => ω f = true).card

lemma blockWeight_eq_blockCard {M : ℕ} (B : Finset (Fin M)) (ω : Fin M → Bool) :
    blockWeight B ω = (blockCard B ω : ℝ) := by
  dsimp only [blockWeight, blockCard, ind]
  rw [← Finset.sum_filter]
  simp

/-- **Self-Weight Positivity (`HasSelfWeightPos`)**:
Every increasing observable `g` depending only on `B : Finset (Fin M)` is nonnegatively correlated
with its own block weight `blockWeight B = ∑ f ∈ B, X_f`. -/
def HasSelfWeightPos {M : ℕ} (μ : (Fin M → Bool) → ℝ) : Prop :=
  ∀ (B : Finset (Fin M)) (g : (Fin M → Bool) → ℝ),
    IsIncreasing g → DependsOn B g → 0 ≤ covB μ g (blockWeight B)

/-- **Efron Truncation Monotonicity (`HasEfronTruncationMonotonicity`)**:
For every `B : Finset (Fin M)` and every increasing observable `g` depending on `B`, the
conditional expectation `s ↦ E_μ[g | |ω ∩ B| = s]` is nondecreasing in `s`
(cleared of denominators). -/
def HasEfronTruncationMonotonicity {M : ℕ} (μ : (Fin M → Bool) → ℝ) : Prop :=
  ∀ (B : Finset (Fin M)) (g : (Fin M → Bool) → ℝ),
    IsIncreasing g → DependsOn B g →
    ∀ s₁ s₂ : ℕ, s₁ ≤ s₂ →
      (∑ ω : Fin M → Bool, if blockCard B ω = s₂ then μ ω else 0) *
        (∑ ω : Fin M → Bool, if blockCard B ω = s₁ then μ ω * g ω else 0) ≤
      (∑ ω : Fin M → Bool, if blockCard B ω = s₁ then μ ω else 0) *
        (∑ ω : Fin M → Bool, if blockCard B ω = s₂ then μ ω * g ω else 0)

/-- **Efron Truncation Monotonicity Implies Self-Weight Positivity** (via Chebyshev's Sum Inequality):
If `s ↦ E_μ[g | |ω ∩ B| = s]` is nondecreasing in `s`, then `0 ≤ covB μ g (blockWeight B)`. -/
theorem selfWeightPos_of_efron_monotonicity {M : ℕ} {μ : (Fin M → Bool) → ℝ}
    (hEfron : HasEfronTruncationMonotonicity μ) :
    HasSelfWeightPos μ := by
  intro B g hg_inc hg_dep
  let Z (s : ℕ) : ℝ := ∑ ω : Fin M → Bool, if blockCard B ω = s then μ ω else 0
  let E (s : ℕ) : ℝ := ∑ ω : Fin M → Bool, if blockCard B ω = s then μ ω * g ω else 0
  let R := Finset.range (M + 1)
  have hcard_le : ∀ ω : Fin M → Bool, blockCard B ω ≤ M := fun ω =>
    le_trans (Finset.card_le_card (Finset.filter_subset _ _))
      (le_trans (Finset.card_le_univ B) (by simp))
  have hdecomp : ∀ (φ : ℕ → ℝ) (ψ : (Fin M → Bool) → ℝ),
      (∑ ω : Fin M → Bool, μ ω * ψ ω * φ (blockCard B ω)) =
      ∑ s ∈ R, φ s * (∑ ω : Fin M → Bool, if blockCard B ω = s then μ ω * ψ ω else 0) := by
    intro φ ψ
    have hgrp :
        (∑ ω : Fin M → Bool, μ ω * ψ ω * φ (blockCard B ω)) =
        ∑ s ∈ R, ∑ ω : Fin M → Bool, if blockCard B ω = s then μ ω * ψ ω * φ s else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hs : blockCard B ω ∈ R := Finset.mem_range.mpr (Nat.lt_succ_of_le (hcard_le ω))
      rw [Finset.sum_eq_single (blockCard B ω)]
      · simp
      · intro s _ hne; simp [Ne.symm hne]
      · intro h; exact absurd hs h
    rw [hgrp]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
  have hZ_eq : totalMass μ = ∑ s ∈ R, Z s := by
    have h := hdecomp (fun _ => 1) (fun _ => 1)
    simpa only [mul_one, one_mul, totalMass] using h
  have hG_eq : (∑ ω : Fin M → Bool, μ ω * g ω) = ∑ s ∈ R, E s := by
    have h := hdecomp (fun _ => 1) g
    simpa only [mul_one, one_mul] using h
  have hW_eq : (∑ ω : Fin M → Bool, μ ω * blockWeight B ω) = ∑ s ∈ R, (s : ℝ) * Z s := by
    have h1 : (∑ ω : Fin M → Bool, μ ω * blockWeight B ω) =
        ∑ ω : Fin M → Bool, μ ω * 1 * (blockCard B ω : ℝ) :=
      Finset.sum_congr rfl fun ω _ => by rw [mul_one, blockWeight_eq_blockCard]
    rw [h1, hdecomp (fun s => (s : ℝ)) (fun _ => 1)]
    refine Finset.sum_congr rfl fun s _ => by dsimp only [Z]; simp only [mul_one]
  have hGW_eq : (∑ ω : Fin M → Bool, μ ω * g ω * blockWeight B ω) = ∑ s ∈ R, (s : ℝ) * E s := by
    have h1 : (∑ ω : Fin M → Bool, μ ω * g ω * blockWeight B ω) =
        ∑ ω : Fin M → Bool, μ ω * g ω * (blockCard B ω : ℝ) :=
      Finset.sum_congr rfl fun ω _ => by rw [blockWeight_eq_blockCard]
    rw [h1, hdecomp (fun s => (s : ℝ)) g]
  dsimp only [covB]
  rw [hZ_eq, hG_eq, hW_eq, hGW_eq]
  have hid :
      2 * ((∑ s ∈ R, Z s) * (∑ s ∈ R, (s : ℝ) * E s) -
           (∑ s ∈ R, E s) * (∑ s ∈ R, (s : ℝ) * Z s)) =
      ∑ s₁ ∈ R, ∑ s₂ ∈ R, (Z s₁ * E s₂ - Z s₂ * E s₁) * ((s₂ : ℝ) - (s₁ : ℝ)) := by
    have h1 : (∑ s ∈ R, Z s) * (∑ s ∈ R, (s : ℝ) * E s) =
        ∑ s₁ ∈ R, ∑ s₂ ∈ R, Z s₁ * E s₂ * (s₂ : ℝ) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => by ring
    have h2 : (∑ s ∈ R, E s) * (∑ s ∈ R, (s : ℝ) * Z s) =
        ∑ s₁ ∈ R, ∑ s₂ ∈ R, E s₁ * Z s₂ * (s₂ : ℝ) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => by ring
    have hsym :
        (∑ s₁ ∈ R, ∑ s₂ ∈ R, (Z s₁ * E s₂ * (s₂ : ℝ) - E s₁ * Z s₂ * (s₂ : ℝ))) =
        ∑ s₁ ∈ R, ∑ s₂ ∈ R, (Z s₂ * E s₁ * (s₁ : ℝ) - E s₂ * Z s₁ * (s₁ : ℝ)) :=
      Finset.sum_comm
    rw [h1, h2]
    have hsub :
        (∑ s₁ ∈ R, ∑ s₂ ∈ R, Z s₁ * E s₂ * (s₂ : ℝ)) -
        (∑ s₁ ∈ R, ∑ s₂ ∈ R, E s₁ * Z s₂ * (s₂ : ℝ)) =
        ∑ s₁ ∈ R, ∑ s₂ ∈ R, (Z s₁ * E s₂ * (s₂ : ℝ) - E s₁ * Z s₂ * (s₂ : ℝ)) := by
      simp_rw [← Finset.sum_sub_distrib]
    rw [hsub, two_mul]
    calc _ = (∑ s₁ ∈ R, ∑ s₂ ∈ R, (Z s₁ * E s₂ * (s₂ : ℝ) - E s₁ * Z s₂ * (s₂ : ℝ))) +
             (∑ s₁ ∈ R, ∑ s₂ ∈ R, (Z s₂ * E s₁ * (s₁ : ℝ) - E s₂ * Z s₁ * (s₁ : ℝ))) :=
          congrArg (fun x => _ + x) hsym
      _ = ∑ s₁ ∈ R, ∑ s₂ ∈ R, (Z s₁ * E s₂ - Z s₂ * E s₁) * ((s₂ : ℝ) - (s₁ : ℝ)) := by
          simp_rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => by ring
  have hsum_nn : 0 ≤ ∑ s₁ ∈ R, ∑ s₂ ∈ R, (Z s₁ * E s₂ - Z s₂ * E s₁) * ((s₂ : ℝ) - (s₁ : ℝ)) := by
    refine Finset.sum_nonneg fun s₁ _ => Finset.sum_nonneg fun s₂ _ => ?_
    rcases le_total s₁ s₂ with hle | hle
    · have h1 : 0 ≤ Z s₁ * E s₂ - Z s₂ * E s₁ := by linarith [hEfron B g hg_inc hg_dep s₁ s₂ hle]
      have h2 : (0 : ℝ) ≤ (s₂ : ℝ) - (s₁ : ℝ) := by
        have : (s₁ : ℝ) ≤ (s₂ : ℝ) := Nat.cast_le.mpr hle; linarith
      exact mul_nonneg h1 h2
    · have h1 : Z s₁ * E s₂ - Z s₂ * E s₁ ≤ 0 := by linarith [hEfron B g hg_inc hg_dep s₂ s₁ hle]
      have h2 : (s₂ : ℝ) - (s₁ : ℝ) ≤ 0 := by
        have : (s₂ : ℝ) ≤ (s₁ : ℝ) := Nat.cast_le.mpr hle; linarith
      exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  linarith

/-! ## Part 2: The 5-Line Feder–Mihail–Efron Bridge Lemma (`HasPairwiseNC` + `HasSelfWeightPos` ⇒ `HasCNA1`) -/

/-- **THE FEDER–MIHAIL–EFRON BRIDGE LEMMA (`cna1_of_pairwiseNC_and_selfWeightPos`)**:
Let `P` be a conditioning-closed class of nonnegative measures on `{0, 1}^M` satisfying:
- `HasPairwiseNC μ` (pairwise negative correlation `covB μ (ind e) (ind f) ≤ 0` for all `e ≠ f`), and
- `HasSelfWeightPos μ` (`0 ≤ covB μ g (blockWeight B)` for all increasing `g` depending on `B`).
Then EVERY `μ` in `P` automatically satisfies **`HasCNA1 μ`**! -/
theorem cna1_of_pairwiseNC_and_selfWeightPos {M : ℕ}
    (P : ((Fin M → Bool) → ℝ) → Prop)
    (hnn : ∀ μ, P μ → ∀ ω, 0 ≤ μ ω)
    (hclosed0 : ∀ μ, P μ → ∀ e : Fin M, P (condZero e μ))
    (hclosed1 : ∀ μ, P μ → ∀ e : Fin M, P (condOne e μ))
    (hpnc : ∀ μ, P μ → HasPairwiseNC μ)
    (hswp : ∀ μ, P μ → HasSelfWeightPos μ) :
    ∀ μ, P μ → HasCNA1 μ := by
  -- Prove by induction on `k = B.card` that `covB μ (ind e) g ≤ 0` for all `e ∉ B`.
  have hmain : ∀ (k : ℕ) (B : Finset (Fin M)), B.card = k →
      ∀ (μ : (Fin M → Bool) → ℝ), P μ →
      ∀ (e : Fin M), e ∉ B →
      ∀ (g : (Fin M → Bool) → ℝ), IsIncreasing g → DependsOn B g →
        covB μ (ind e) g ≤ 0 := by
    intro k
    induction k with
    | zero =>
      intro B hcard μ _ e _ g _ hg_dep
      have hB : B = ∅ := Finset.card_eq_zero.mp hcard
      subst hB
      have hg_const : g = fun _ => g (fun _ => false) := funext fun ω => hg_dep ω _ (by simp)
      rw [hg_const, covB_const_right]
    | succ k ih =>
      intro B hcard μ hμ e heB g hg_inc hg_dep
      have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
      -- By `HasSelfWeightPos`, `0 ≤ covB μ g (blockWeight B) = ∑ f ∈ B, covB μ g (ind f)`,
      -- so by pigeonhole there exists `f ∈ B` with `0 ≤ covB μ g (ind f)`!
      have hsum_nn : 0 ≤ ∑ f ∈ B, covB μ g (ind f) := by
        rw [← covB_sum_right]
        exact hswp μ hμ B g hg_inc hg_dep
      have hex_f : ∃ f ∈ B, 0 ≤ covB μ g (ind f) := by
        by_contra hall
        push Not at hall
        have hlt : ∑ f ∈ B, covB μ g (ind f) < 0 := Finset.sum_neg hall hBne
        linarith
      rcases hex_f with ⟨f, hfB, hgf_nn⟩
      have hef : e ≠ f := fun h => heB (h ▸ hfB)
      have hef_np : covB μ (ind e) (ind f) ≤ 0 := hpnc μ hμ e f hef
      -- Both conditional covariances at `f = 0` and `f = 1` are `≤ 0` by induction on `B.erase f`!
      have hcard_erase : (B.erase f).card = k := by
        rw [Finset.card_erase_of_mem hfB, hcard]; omega
      have heB_erase : e ∉ B.erase f := fun h => heB (Finset.mem_of_mem_erase h)
      have hcov0_np : covB (condZero f μ) (ind e) g ≤ 0 := by
        rw [covB_comm, covB_condZero_fixCoord f μ g (ind e), covB_comm]
        exact ih (B.erase f) hcard_erase (condZero f μ) (hclosed0 μ hμ f) e heB_erase
          (fixCoord f false g) (isIncreasing_fixCoord f false hg_inc) (dependsOn_fixCoord f false hg_dep)
      have hcov1_np : covB (condOne f μ) (ind e) g ≤ 0 := by
        rw [covB_comm, covB_condOne_fixCoord f μ g (ind e), covB_comm]
        exact ih (B.erase f) hcard_erase (condOne f μ) (hclosed1 μ hμ f) e heB_erase
          (fixCoord f true g) (isIncreasing_fixCoord f true hg_inc) (dependsOn_fixCoord f true hg_dep)
      let Z0 := totalMass (condZero f μ)
      let Z1 := totalMass (condOne f μ)
      have hμ_nn : ∀ ω, 0 ≤ μ ω := hnn μ hμ
      have hZ0_nn : 0 ≤ Z0 := Finset.sum_nonneg fun ω _ => by
        dsimp only [condZero]; split_ifs; exact hμ_nn ω; exact le_rfl
      have hZ1_nn : 0 ≤ Z1 := Finset.sum_nonneg fun ω _ => by
        dsimp only [condOne]; split_ifs; exact hμ_nn ω; exact le_rfl
      have hZ_nn : 0 ≤ totalMass μ := Finset.sum_nonneg fun ω _ => hμ_nn ω
      by_cases hZ0 : Z0 = 0
      · have hμ_eq : μ = condOne f μ := by
          have hall := (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => by
            dsimp only [condZero]; split_ifs; exact hμ_nn ω; exact le_rfl).mp hZ0
          funext ω; dsimp only [condOne]; cases hω : ω f
          · have h0 := hall ω (Finset.mem_univ ω); simp only [condZero, hω, ↓reduceIte] at h0; simpa using h0
          · simp
        rw [hμ_eq]; exact hcov1_np
      by_cases hZ1 : Z1 = 0
      · have hμ_eq : μ = condZero f μ := by
          have hall := (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => by
            dsimp only [condOne]; split_ifs; exact hμ_nn ω; exact le_rfl).mp hZ1
          funext ω; dsimp only [condZero]; cases hω : ω f
          · simp
          · have h0 := hall ω (Finset.mem_univ ω); simp only [condOne, hω, ↓reduceIte] at h0; simpa using h0
        rw [hμ_eq]; exact hcov0_np
      have hZ0_pos : 0 < Z0 := lt_of_le_of_ne hZ0_nn (Ne.symm hZ0)
      have hZ1_pos : 0 < Z1 := lt_of_le_of_ne hZ1_nn (Ne.symm hZ1)
      have htot := law_of_total_cov_bool μ (ind e) g f
      have hterm1 : totalMass μ * (Z1 * covB (condZero f μ) (ind e) g +
          Z0 * covB (condOne f μ) (ind e) g) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hZ_nn
          (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hZ1_nn hcov0_np)
            (mul_nonpos_of_nonneg_of_nonpos hZ0_nn hcov1_np))
      have hterm2 : covB μ (ind e) (ind f) * covB μ g (ind f) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hef_np hgf_nn
      have hprod_np : Z0 * Z1 * covB μ (ind e) g ≤ 0 := by linarith
      exact nonpos_of_mul_nonpos_right hprod_np (mul_pos hZ0_pos hZ1_pos)
  intro μ hμ e g hg_inc hg_dep
  exact hmain (Finset.univ.erase e).card (Finset.univ.erase e) rfl μ hμ e
    (Finset.notMem_erase e Finset.univ) g hg_inc hg_dep

/-! ## Part 3: The Complete 3-Stage Catapult to Full Multivariate Negative Association -/

/-- **THE COMPLETE 3-STAGE CATAPULT (`full_na_of_pairwiseNC_selfWeightPos_and_qm`)**:
Any conditioning-closed class of nonnegative measures on `{0, 1}^M` satisfying:
1. `HasPairwiseNC` (pairwise negative correlation),
2. `HasSelfWeightPos` (self-weight positivity, e.g. from Efron Truncation Monotonicity), and
3. `HasQuotientMonotonicity d` (proved universally from fiber domination in `QuotientFederMihail.lean`)
automatically satisfies **FULL MULTIVARIATE NEGATIVE ASSOCIATION** for ALL disjoint `A, B ⊆ Fin M`
and ALL increasing `f, g`! -/
theorem full_na_of_pairwiseNC_selfWeightPos_and_qm {M d : ℕ}
    (P : ((Fin M → Bool) → ℝ) → Prop)
    (hnn : ∀ μ, P μ → ∀ ω, 0 ≤ μ ω)
    (hclosed0 : ∀ μ, P μ → ∀ e : Fin M, P (condZero e μ))
    (hclosed1 : ∀ μ, P μ → ∀ e : Fin M, P (condOne e μ))
    (hpnc : ∀ μ, P μ → HasPairwiseNC μ)
    (hswp : ∀ μ, P μ → HasSelfWeightPos μ)
    (hqm : ∀ μ, P μ → HasQuotientMonotonicity d μ)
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
    cna1 := cna1_of_pairwiseNC_and_selfWeightPos P hnn hclosed0 hclosed1 hpnc hswp
    qm := hqm
  }
  exact quotient_feder_mihail_full_na C A.card A B rfl hdisj μ hμ f g hf_inc hf_dep hg_inc hg_dep

end IntervalUrns.FederMihailEfronBridge
