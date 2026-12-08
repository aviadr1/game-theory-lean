import research.IntervalUrns.StronglyRayleighApplicationsPF2

/-!
# Efron's Monotonicity Theorem (1965) & Joag-Dev–Proschan Full Multivariate Negative Association (1983)

This module formalizes two classical pillars of multivariate negative dependence completely from
scratch (elementary finite summation-by-parts, zero measure theory, zero `sorry`):

1. **Exact Positive Summation-by-Parts Proof of 2-Variable Efron Monotonicity (`efron_two_pf2`)**:
   For any two `PF₂` sequences `p, q : ℕ → ℝ`, any coordinatewise monotone `φ : ℕ → ℕ → ℝ`, and
   any `s : ℕ`, with `u a = p a * q (s - a)`, `v a = p a * q (s + 1 - a)`, tail sums
   `U k = ∑ a ∈ Ico k (s + 1), u a`, `V k = ∑ a ∈ Ico k (s + 2), v a`, and nonnegative increments
   `Δ k = φ (k + 1) (s - k) - φ k (s - k) ≥ 0`, `Γ k = φ k (s + 1 - k) - φ k (s - k) ≥ 0`:
   `Z_u * (∑ a ≤ s + 1, v a * φ a (s + 1 - a)) - Z_v * (∑ a ≤ s, u a * φ a (s - a))`
   `= Γ 0 * v 0 * Z_u + Δ s * V (s + 1) * Z_u`
   `  + ∑ k < s, Δ k * (Z_u * V (k + 1) - Z_v * U (k + 1))`
   `  + ∑ k ∈ Icc 1 s, Γ k * (Z_v * U k - Z_u * V (k + 1)) ≥ 0`.
   Via `IsPF2Seq` gap-freeness (`pf2_pos_between`), this lifts unconditionally to all `s₁ ≤ s₂`
   with zero positivity hypotheses (`efron_two_pf2_le`).

2. **Full `m`-Variable Efron Monotonicity Theorem (`efron_multi_pf2`)**:
   For ANY `m : ℕ` independent `PF₂` variables `p : Fin m → ℕ → ℝ` and ANY coordinatewise monotone
   `f : (Fin m → ℕ) → ℝ`, the conditional expectation `E[f(X₁, …, Xₘ) | X₁ + … + Xₘ = s]` is
   monotone nondecreasing in `s` (cleared of denominators: `Z(s₂) * E(s₁) ≤ Z(s₁) * E(s₂)` for
   all `s₁ ≤ s₂`).

3. **Joag-Dev & Proschan (1983, Thm 2.8) Full Multivariate Negative Association
   (`joagDev_proschan_pf2_full_na`)**:
   For ANY `n₁, n₂ : ℕ`, independent `PF₂` sequences `p : Fin n₁ → ℕ → ℝ`, `q : Fin n₂ → ℕ → ℝ`,
   ANY slack `PF₂` sequence `h : ℕ → ℝ` (absorbing arbitrarily many conditioned blocks via
   `isPF2Seq_conv`!), ANY total sum `d : ℕ`, and ANY coordinatewise monotone
   `f : (Fin n₁ → ℕ) → ℝ` and `g : (Fin n₂ → ℕ) → ℝ`:
   `Cov(f(X₁, …, X_{n₁}), g(Y₁, …, Y_{n₂}) | ∑ Xᵢ + ∑ Yⱼ + S = d) ≤ 0`.

4. **Crown Corollary (`weightedSubset_multi_interval_full_na`)**:
   For EVERY weighted `k`-subset / conditional Bernoulli (Competing Urns) measure of size `d` on
   `{0, 1}^N`, **ARBITRARILY MANY (`k ≥ 0`) SIMULTANEOUS ARBITRARY INTERVAL REPORTS**
   `Lᵣ ≤ |T ∩ Rᵣ| ≤ Uᵣ`, and **ARBITRARILY MANY (`n₁ + n₂ ≥ 2`) REMAINING DISJOINT BLOCKS**
   `U₁, …, U_{n₁}` and `V₁, …, V_{n₂}`, **FULL MULTIVARIATE NEGATIVE ASSOCIATION** holds for ALL
   coordinatewise increasing `f : (Fin n₁ → ℕ) → ℝ` and `g : (Fin n₂ → ℕ) → ℝ`!
-/

open scoped BigOperators
open IntervalUrns.StronglyRayleighGlobalCNA
open IntervalUrns.StronglyRayleighIntervalReport
open IntervalUrns.StronglyRayleighApplicationsPF2

namespace IntervalUrns.EfronMultivariateNA

/-! ## Part 1: Gap-Freeness of `PF₂` & Exact Summation-by-Parts 2-Variable Efron Theorem -/

/-- A `PF₂` sequence has no interior zeros: if `a s₁ > 0` and `a s₂ > 0` with `s₁ ≤ s ≤ s₂`,
then `a s > 0`. -/
lemma pf2_pos_between {a : ℕ → ℝ} (ha : IsPF2Seq a) {s₁ s s₂ : ℕ}
    (h1 : s₁ ≤ s) (h2 : s ≤ s₂) (hp1 : 0 < a s₁) (hp2 : 0 < a s₂) :
    0 < a s := by
  have hprod : 0 < a s₁ * a s₂ := mul_pos hp1 hp2
  have hstep : a s₁ * a s₂ ≤ a s * a (s₁ + (s₂ - s)) := by
    have h := ha.2 s₁ (s₁ + (s₂ - s)) (s - s₁) (by omega)
    have h1' : s₁ + (s - s₁) = s := by omega
    have h2' : s₁ + (s₂ - s) + (s - s₁) = s₂ := by omega
    rw [h1', h2'] at h
    exact h
  have hnn : 0 ≤ a (s₁ + (s₂ - s)) := ha.1 _
  have hpos_prod : 0 < a s * a (s₁ + (s₂ - s)) := lt_of_lt_of_le hprod hstep
  by_contra hle
  push Not at hle
  have h0 : a s = 0 := le_antisymm hle (ha.1 s)
  rw [h0, zero_mul] at hpos_prod
  exact lt_irrefl 0 hpos_prod

/-- Tail domination (left): for `IsPF2Seq p`, `IsPF2Seq q`, and any `k ≤ s + 1`,
`Z_v * (∑ a ∈ Ico k (s + 1), p a * q (s - a)) ≤ Z_u * (∑ a ∈ Ico k (s + 2), p a * q (s + 1 - a))`. -/
lemma pf2_tail_dom_left {p q : ℕ → ℝ} (hp : IsPF2Seq p) (hq : IsPF2Seq q) (s k : ℕ)
    (hk : k ≤ s + 1) :
    (∑ a ∈ Finset.range (s + 2), p a * q (s + 1 - a)) *
      (∑ a ∈ Finset.Ico k (s + 1), p a * q (s - a)) ≤
    (∑ a ∈ Finset.range (s + 1), p a * q (s - a)) *
      (∑ a ∈ Finset.Ico k (s + 2), p a * q (s + 1 - a)) := by
  let u (a : ℕ) : ℝ := p a * q (s - a)
  let v (a : ℕ) : ℝ := p a * q (s + 1 - a)
  have hsplit_u : (∑ a ∈ Finset.range (s + 1), u a) =
      (∑ a ∈ Finset.range k, u a) + (∑ a ∈ Finset.Ico k (s + 1), u a) := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    exact (Finset.sum_Ico_consecutive u (Nat.zero_le k) hk).symm
  have hsplit_v : (∑ a ∈ Finset.range (s + 2), v a) =
      (∑ a ∈ Finset.range k, v a) + (∑ a ∈ Finset.Ico k (s + 2), v a) := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    exact (Finset.sum_Ico_consecutive v (Nat.zero_le k) (by omega)).symm
  change (∑ a ∈ Finset.range (s + 2), v a) * (∑ a ∈ Finset.Ico k (s + 1), u a) ≤
    (∑ a ∈ Finset.range (s + 1), u a) * (∑ a ∈ Finset.Ico k (s + 2), v a)
  rw [hsplit_u, hsplit_v]
  have hcross :
      (∑ a ∈ Finset.range k, v a) * (∑ b ∈ Finset.Ico k (s + 1), u b) ≤
      (∑ a ∈ Finset.range k, u a) * (∑ b ∈ Finset.Ico k (s + 2), v b) := by
    have hsub_v : (∑ b ∈ Finset.Ico k (s + 1), v b) ≤ ∑ b ∈ Finset.Ico k (s + 2), v b := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
        fun b _ _ => mul_nonneg (hp.1 b) (hq.1 _)
    have hu_nn : 0 ≤ ∑ a ∈ Finset.range k, u a :=
      Finset.sum_nonneg fun a _ => mul_nonneg (hp.1 a) (hq.1 _)
    have hle1 :
        (∑ a ∈ Finset.range k, v a) * (∑ b ∈ Finset.Ico k (s + 1), u b) ≤
        (∑ a ∈ Finset.range k, u a) * (∑ b ∈ Finset.Ico k (s + 1), v b) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
      have ha_lt : a < k := Finset.mem_range.mp ha
      have hb_ge : k ≤ b := (Finset.mem_Ico.mp hb).1
      have hb_le : b ≤ s := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hb).2
      have hq_pf2 := hq.2 (s - b) (s - a) 1 (by omega)
      have h1 : s - b + 1 = s + 1 - b := by omega
      have h2 : s - a + 1 = s + 1 - a := by omega
      rw [h1, h2] at hq_pf2
      have hp_nn : 0 ≤ p a * p b := mul_nonneg (hp.1 a) (hp.1 b)
      dsimp only [u, v]; nlinarith
    exact le_trans hle1 (mul_le_mul_of_nonneg_left hsub_v hu_nn)
  linarith

/-- Tail domination (right): for `IsPF2Seq p`, `IsPF2Seq q`, and any `1 ≤ k ≤ s`,
`Z_u * (∑ a ∈ Ico (k + 1) (s + 2), p a * q (s + 1 - a)) ≤ Z_v * (∑ a ∈ Ico k (s + 1), p a * q (s - a))`. -/
lemma pf2_tail_dom_right {p q : ℕ → ℝ} (hp : IsPF2Seq p) (hq : IsPF2Seq q) (s k : ℕ)
    (hk1 : 1 ≤ k) (hks : k ≤ s) :
    (∑ a ∈ Finset.range (s + 1), p a * q (s - a)) *
      (∑ a ∈ Finset.Ico (k + 1) (s + 2), p a * q (s + 1 - a)) ≤
    (∑ a ∈ Finset.range (s + 2), p a * q (s + 1 - a)) *
      (∑ a ∈ Finset.Ico k (s + 1), p a * q (s - a)) := by
  let u (a : ℕ) : ℝ := p a * q (s - a)
  let v (a : ℕ) : ℝ := p a * q (s + 1 - a)
  have hsplit_u : (∑ a ∈ Finset.range (s + 1), u a) =
      (∑ a ∈ Finset.range k, u a) + (∑ a ∈ Finset.Ico k (s + 1), u a) := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    exact (Finset.sum_Ico_consecutive u (Nat.zero_le k) (by omega)).symm
  have hsplit_v : (∑ a ∈ Finset.range (s + 2), v a) =
      (∑ a ∈ Finset.range (k + 1), v a) + (∑ a ∈ Finset.Ico (k + 1) (s + 2), v a) := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    exact (Finset.sum_Ico_consecutive v (Nat.zero_le (k + 1)) (by omega)).symm
  change (∑ a ∈ Finset.range (s + 1), u a) * (∑ a ∈ Finset.Ico (k + 1) (s + 2), v a) ≤
    (∑ a ∈ Finset.range (s + 2), v a) * (∑ a ∈ Finset.Ico k (s + 1), u a)
  rw [hsplit_u, hsplit_v]
  -- Shift `a ∈ Ico (k + 1) (s + 2)` to `b = a - 1 ∈ Ico k (s + 1)` and `a ∈ range k` to `a + 1 ∈ Ico 1 (k + 1)`!
  have hshift_v1 : (∑ a ∈ Finset.Ico (k + 1) (s + 2), v a) =
      ∑ b ∈ Finset.Ico k (s + 1), p (b + 1) * q (s - b) := by
    refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
    · intro a ha; rcases Finset.mem_Ico.mp ha with ⟨h1, h2⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      have := (Finset.mem_Ico.mp ha₁).1; have := (Finset.mem_Ico.mp ha₂).1; omega
    · intro b hb; rcases Finset.mem_Ico.mp hb with ⟨h1, h2⟩
      exact ⟨b + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro a ha; rcases Finset.mem_Ico.mp ha with ⟨h1, h2⟩
      have h1' : a - 1 + 1 = a := by omega
      have h2' : s - (a - 1) = s + 1 - a := by omega
      simp only [v, h1', h2']
  have hshift_v0 : (∑ a ∈ Finset.range k, p (a + 1) * q (s - a)) ≤
      ∑ a ∈ Finset.range (k + 1), v a := by
    have heq : (∑ a ∈ Finset.range k, p (a + 1) * q (s - a)) =
        ∑ b ∈ Finset.Ico 1 (k + 1), v b := by
      refine Finset.sum_bij (fun a _ => a + 1) ?_ ?_ ?_ ?_
      · intro a ha; have := Finset.mem_range.mp ha; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro a₁ _ a₂ _ heq; omega
      · intro b hb; rcases Finset.mem_Ico.mp hb with ⟨h1, h2⟩
        exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro a ha; have := Finset.mem_range.mp ha
        have h1 : s + 1 - (a + 1) = s - a := by omega
        simp only [v, h1]
    rw [heq]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun b _ _ => mul_nonneg (hp.1 b) (hq.1 _)
    intro b hb; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hb).2
  have hu_nn : 0 ≤ ∑ b ∈ Finset.Ico k (s + 1), u b :=
    Finset.sum_nonneg fun b _ => mul_nonneg (hp.1 b) (hq.1 _)
  have hcross :
      (∑ a ∈ Finset.range k, u a) * (∑ b ∈ Finset.Ico k (s + 1), p (b + 1) * q (s - b)) ≤
      (∑ a ∈ Finset.range k, p (a + 1) * q (s - a)) * (∑ b ∈ Finset.Ico k (s + 1), u b) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
    have ha_lt : a < k := Finset.mem_range.mp ha
    have hb_ge : k ≤ b := (Finset.mem_Ico.mp hb).1
    have hp_pf2 := hp.2 a b 1 (by omega)
    have hq_nn : 0 ≤ q (s - a) * q (s - b) := mul_nonneg (hq.1 _) (hq.1 _)
    dsimp only [u]; nlinarith
  have hstep :
      (∑ a ∈ Finset.range k, u a) * (∑ a ∈ Finset.Ico (k + 1) (s + 2), v a) ≤
      (∑ a ∈ Finset.range (k + 1), v a) * (∑ b ∈ Finset.Ico k (s + 1), u b) := by
    rw [hshift_v1]
    exact le_trans hcross (mul_le_mul_of_nonneg_right hshift_v0 hu_nn)
  linarith

/-- **2-Variable Efron Monotonicity Theorem (One-Step, Exact Positive Summation-by-Parts)**:
For any `IsPF2Seq p`, `IsPF2Seq q`, any coordinatewise monotone `φ : ℕ → ℕ → ℝ`, and any `s : ℕ`:
`Z_{s+1} * E_s[φ] ≤ Z_s * E_{s+1}[φ]`. -/
theorem efron_two_pf2 {p q : ℕ → ℝ} (hp : IsPF2Seq p) (hq : IsPF2Seq q)
    (φ : ℕ → ℕ → ℝ) (hφ : ∀ a₁ a₂ b₁ b₂, a₁ ≤ a₂ → b₁ ≤ b₂ → φ a₁ b₁ ≤ φ a₂ b₂) (s : ℕ) :
    (∑ a ∈ Finset.range (s + 2), p a * q (s + 1 - a)) *
      (∑ a ∈ Finset.range (s + 1), p a * q (s - a) * φ a (s - a)) ≤
    (∑ a ∈ Finset.range (s + 1), p a * q (s - a)) *
      (∑ a ∈ Finset.range (s + 2), p a * q (s + 1 - a) * φ a (s + 1 - a)) := by
  let u (a : ℕ) : ℝ := p a * q (s - a)
  let v (a : ℕ) : ℝ := p a * q (s + 1 - a)
  let Zu : ℝ := ∑ a ∈ Finset.range (s + 1), u a
  let Zv : ℝ := ∑ a ∈ Finset.range (s + 2), v a
  let U (k : ℕ) : ℝ := ∑ a ∈ Finset.Ico k (s + 1), u a
  let V (k : ℕ) : ℝ := ∑ a ∈ Finset.Ico k (s + 2), v a
  let Δ (k : ℕ) : ℝ := φ (k + 1) (s - k) - φ k (s - k)
  let Γ (k : ℕ) : ℝ := φ k (s + 1 - k) - φ k (s - k)
  have hΔ_nn : ∀ k, 0 ≤ Δ k := fun k => by
    dsimp only [Δ]; linarith [hφ k (k + 1) (s - k) (s - k) (Nat.le_succ k) le_rfl]
  have hΓ_nn : ∀ k ≤ s, 0 ≤ Γ k := fun k hk => by
    dsimp only [Γ]; linarith [hφ k k (s - k) (s + 1 - k) le_rfl (by omega)]
  -- Telescoping identity 1: for `a ≤ s`, `φ a (s - a) = φ 0 s + ∑ k < a, Δ k - ∑ k ∈ Icc 1 a, Γ k`.
  have htel_u : ∀ a ≤ s,
      φ a (s - a) = φ 0 s + (∑ k ∈ Finset.range a, Δ k) - ∑ k ∈ Finset.Ico 1 (a + 1), Γ k := by
    intro a ha
    induction a with
    | zero => simp
    | succ a ih =>
      have h1 := ih (by omega)
      rw [Finset.sum_range_succ, Finset.sum_Ico_succ_top (by omega : 1 ≤ a + 1)]
      have hs1 : s + 1 - (a + 1) = s - a := by omega
      dsimp only [Δ, Γ]; rw [hs1]; linarith
  -- Telescoping identity 2: for `a ≤ s + 1`,
  -- `φ a (s + 1 - a) = φ 0 s + (if a = 0 then Γ 0 else 0) + ∑ k < a, Δ k - ∑ k ∈ Ico 1 a, Γ k`.
  have htel_v : ∀ a ≤ s + 1,
      φ a (s + 1 - a) = φ 0 s + (if a = 0 then Γ 0 else 0) +
        (∑ k ∈ Finset.range a, Δ k) - ∑ k ∈ Finset.Ico 1 a, Γ k := by
    intro a ha
    cases a with
    | zero => simp [Γ]
    | succ a =>
      have h1 := htel_u a (by omega)
      have hs1 : s + 1 - (a + 1) = s - a := by omega
      rw [hs1, Finset.sum_range_succ]
      simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]
      dsimp only [Δ]; linarith
  -- Summation by parts for `u`:
  have hEu : (∑ a ∈ Finset.range (s + 1), u a * φ a (s - a)) =
      φ 0 s * Zu + (∑ k ∈ Finset.range s, Δ k * U (k + 1)) -
        ∑ k ∈ Finset.Ico 1 (s + 1), Γ k * U k := by
    have hrew : (∑ a ∈ Finset.range (s + 1), u a * φ a (s - a)) =
        ∑ a ∈ Finset.range (s + 1),
          (u a * φ 0 s + (∑ k ∈ Finset.range a, u a * Δ k) -
            ∑ k ∈ Finset.Ico 1 (a + 1), u a * Γ k) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [htel_u a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)), mul_sub, mul_add,
          Finset.mul_sum, Finset.mul_sum]
    rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h0 : (∑ a ∈ Finset.range (s + 1), u a * φ 0 s) = φ 0 s * Zu := by
      dsimp only [Zu]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have h1 : (∑ a ∈ Finset.range (s + 1), ∑ k ∈ Finset.range a, u a * Δ k) =
        ∑ k ∈ Finset.range s, Δ k * U (k + 1) := by
      have hflt : (∑ a ∈ Finset.range (s + 1), ∑ k ∈ Finset.range a, u a * Δ k) =
          ∑ a ∈ Finset.range (s + 1), ∑ k ∈ Finset.range s, if k < a then u a * Δ k else 0 := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha_le : a ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k; simp only [Finset.mem_range, Finset.mem_filter]; omega
      rw [hflt, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < s := Finset.mem_range.mp hk
      rw [← Finset.sum_filter]
      have hset : (Finset.range (s + 1)).filter (fun a => k < a) = Finset.Ico (k + 1) (s + 1) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hset]; dsimp only [U]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have h2 : (∑ a ∈ Finset.range (s + 1), ∑ k ∈ Finset.Ico 1 (a + 1), u a * Γ k) =
        ∑ k ∈ Finset.Ico 1 (s + 1), Γ k * U k := by
      have hflt : (∑ a ∈ Finset.range (s + 1), ∑ k ∈ Finset.Ico 1 (a + 1), u a * Γ k) =
          ∑ a ∈ Finset.range (s + 1), ∑ k ∈ Finset.Ico 1 (s + 1), if k ≤ a then u a * Γ k else 0 := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha_le : a ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
      rw [hflt, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← Finset.sum_filter]
      have hset : (Finset.range (s + 1)).filter (fun a => k ≤ a) = Finset.Ico k (s + 1) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hset]; dsimp only [U]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [h0, h1, h2]
  -- Summation by parts for `v`:
  have hEv : (∑ a ∈ Finset.range (s + 2), v a * φ a (s + 1 - a)) =
      φ 0 s * Zv + Γ 0 * v 0 + (∑ k ∈ Finset.range (s + 1), Δ k * V (k + 1)) -
        ∑ k ∈ Finset.Ico 1 (s + 1), Γ k * V (k + 1) := by
    have hrew : (∑ a ∈ Finset.range (s + 2), v a * φ a (s + 1 - a)) =
        ∑ a ∈ Finset.range (s + 2),
          (v a * φ 0 s + (if a = 0 then v a * Γ 0 else 0) +
            (∑ k ∈ Finset.range a, v a * Δ k) -
            ∑ k ∈ Finset.Ico 1 a, v a * Γ k) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [htel_v a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)), mul_sub, mul_add, mul_add,
          Finset.mul_sum, Finset.mul_sum]
      split_ifs <;> ring
    rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h0 : (∑ a ∈ Finset.range (s + 2), v a * φ 0 s) = φ 0 s * Zv := by
      dsimp only [Zv]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have h0' : (∑ a ∈ Finset.range (s + 2), if a = 0 then v a * Γ 0 else 0) = Γ 0 * v 0 := by
      rw [Finset.sum_eq_single 0]
      · simp; ring
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    have h1 : (∑ a ∈ Finset.range (s + 2), ∑ k ∈ Finset.range a, v a * Δ k) =
        ∑ k ∈ Finset.range (s + 1), Δ k * V (k + 1) := by
      have hflt : (∑ a ∈ Finset.range (s + 2), ∑ k ∈ Finset.range a, v a * Δ k) =
          ∑ a ∈ Finset.range (s + 2), ∑ k ∈ Finset.range (s + 1), if k < a then v a * Δ k else 0 := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha_le : a ≤ s + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k; simp only [Finset.mem_range, Finset.mem_filter]; omega
      rw [hflt, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← Finset.sum_filter]
      have hset : (Finset.range (s + 2)).filter (fun a => k < a) = Finset.Ico (k + 1) (s + 2) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hset]; dsimp only [V]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have h2 : (∑ a ∈ Finset.range (s + 2), ∑ k ∈ Finset.Ico 1 a, v a * Γ k) =
        ∑ k ∈ Finset.Ico 1 (s + 1), Γ k * V (k + 1) := by
      have hflt : (∑ a ∈ Finset.range (s + 2), ∑ k ∈ Finset.Ico 1 a, v a * Γ k) =
          ∑ a ∈ Finset.range (s + 2), ∑ k ∈ Finset.Ico 1 (s + 1), if k < a then v a * Γ k else 0 := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha_le : a ≤ s + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
      rw [hflt, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← Finset.sum_filter]
      have hset : (Finset.range (s + 2)).filter (fun a => k < a) = Finset.Ico (k + 1) (s + 2) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hset]; dsimp only [V]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [h0, h0', h1, h2]
  -- Combine into the manifestly nonnegative positive-linear-combination identity!
  change Zv * (∑ a ∈ Finset.range (s + 1), u a * φ a (s - a)) ≤
    Zu * (∑ a ∈ Finset.range (s + 2), v a * φ a (s + 1 - a))
  rw [hEu, hEv, Finset.sum_range_succ (fun k => Δ k * V (k + 1)) s]
  have hZu_nn : 0 ≤ Zu := Finset.sum_nonneg fun a _ => mul_nonneg (hp.1 a) (hq.1 _)
  have hv0_nn : 0 ≤ v 0 := mul_nonneg (hp.1 0) (hq.1 _)
  have hVs1_nn : 0 ≤ V (s + 1) := Finset.sum_nonneg fun a _ => mul_nonneg (hp.1 a) (hq.1 _)
  have hsum1 : 0 ≤ ∑ k ∈ Finset.range s, Δ k * (Zu * V (k + 1) - Zv * U (k + 1)) := by
    refine Finset.sum_nonneg fun k hk => mul_nonneg (hΔ_nn k) ?_
    have hk_lt : k < s := Finset.mem_range.mp hk
    linarith [pf2_tail_dom_left hp hq s (k + 1) (by omega)]
  have hsum2 : 0 ≤ ∑ k ∈ Finset.Ico 1 (s + 1), Γ k * (Zv * U k - Zu * V (k + 1)) := by
    refine Finset.sum_nonneg fun k hk => ?_
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
    refine mul_nonneg (hΓ_nn k (by omega)) ?_
    linarith [pf2_tail_dom_right hp hq s k hk1 (by omega)]
  have hid :
      Zu * (φ 0 s * Zv + Γ 0 * v 0 + ((∑ k ∈ Finset.range s, Δ k * V (k + 1)) + Δ s * V (s + 1)) -
        ∑ k ∈ Finset.Ico 1 (s + 1), Γ k * V (k + 1)) -
      Zv * (φ 0 s * Zu + (∑ k ∈ Finset.range s, Δ k * U (k + 1)) -
        ∑ k ∈ Finset.Ico 1 (s + 1), Γ k * U k) =
      Γ 0 * v 0 * Zu + Δ s * V (s + 1) * Zu +
        (∑ k ∈ Finset.range s, Δ k * (Zu * V (k + 1) - Zv * U (k + 1))) +
        (∑ k ∈ Finset.Ico 1 (s + 1), Γ k * (Zv * U k - Zu * V (k + 1))) := by
    have hA :
        Zu * (∑ k ∈ Finset.range s, Δ k * V (k + 1)) -
        Zv * (∑ k ∈ Finset.range s, Δ k * U (k + 1)) =
        ∑ k ∈ Finset.range s, Δ k * (Zu * V (k + 1) - Zv * U (k + 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hB :
        Zv * (∑ k ∈ Finset.Ico 1 (s + 1), Γ k * U k) -
        Zu * (∑ k ∈ Finset.Ico 1 (s + 1), Γ k * V (k + 1)) =
        ∑ k ∈ Finset.Ico 1 (s + 1), Γ k * (Zv * U k - Zu * V (k + 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    linarith
  have hterm1 : 0 ≤ Γ 0 * v 0 * Zu := mul_nonneg (mul_nonneg (hΓ_nn 0 (Nat.zero_le s)) hv0_nn) hZu_nn
  have hterm2 : 0 ≤ Δ s * V (s + 1) * Zu := mul_nonneg (mul_nonneg (hΔ_nn s) hVs1_nn) hZu_nn
  linarith

/-- **2-Variable Efron Monotonicity for All `s₁ ≤ s₂` (Unconditional, Zero Positivity Hypotheses)**:
Uses `pf2_pos_between` on `pf2Conv p q` to telescope `efron_two_pf2` from `s₁` to `s₂`. -/
theorem efron_two_pf2_le {p q : ℕ → ℝ} (hp : IsPF2Seq p) (hq : IsPF2Seq q)
    (φ : ℕ → ℕ → ℝ) (hφ : ∀ a₁ a₂ b₁ b₂, a₁ ≤ a₂ → b₁ ≤ b₂ → φ a₁ b₁ ≤ φ a₂ b₂)
    {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    pf2Conv p q s₂ * (∑ a ∈ Finset.range (s₁ + 1), p a * q (s₁ - a) * φ a (s₁ - a)) ≤
    pf2Conv p q s₁ * (∑ a ∈ Finset.range (s₂ + 1), p a * q (s₂ - a) * φ a (s₂ - a)) := by
  let Z (s : ℕ) : ℝ := pf2Conv p q s
  let E (s : ℕ) : ℝ := ∑ a ∈ Finset.range (s + 1), p a * q (s - a) * φ a (s - a)
  have hZ_pf2 : IsPF2Seq Z := isPF2Seq_conv hp hq
  have hzero_imp : ∀ s, Z s = 0 → E s = 0 := by
    intro s hZs
    have hnn : ∀ a ∈ Finset.range (s + 1), 0 ≤ p a * q (s - a) :=
      fun a _ => mul_nonneg (hp.1 a) (hq.1 _)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hZs
    exact Finset.sum_eq_zero fun a ha => by rw [hall a ha, zero_mul]
  change Z s₂ * E s₁ ≤ Z s₁ * E s₂
  by_cases h1 : Z s₁ = 0
  · rw [h1, hzero_imp s₁ h1, mul_zero, zero_mul]
  by_cases h2 : Z s₂ = 0
  · rw [h2, hzero_imp s₂ h2, zero_mul, mul_zero]
  have hp1 : 0 < Z s₁ := lt_of_le_of_ne (hZ_pf2.1 s₁) (Ne.symm h1)
  have hp2 : 0 < Z s₂ := lt_of_le_of_ne (hZ_pf2.1 s₂) (Ne.symm h2)
  -- Show `E s₁ / Z s₁ ≤ E s₂ / Z s₂` by induction on `s₂ - s₁`!
  have hdiv : ∀ k : ℕ, s₁ + k ≤ s₂ → E s₁ / Z s₁ ≤ E (s₁ + k) / Z (s₁ + k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hmid_pos : 0 < Z (s₁ + k) := pf2_pos_between hZ_pf2 (by omega) (by omega) hp1 hp2
      have hnxt_pos : 0 < Z (s₁ + k + 1) := pf2_pos_between hZ_pf2 (by omega) (by omega) hp1 hp2
      have hstep : E (s₁ + k) / Z (s₁ + k) ≤ E (s₁ + k + 1) / Z (s₁ + k + 1) := by
        rw [div_le_div_iff₀ hmid_pos hnxt_pos]
        have h := efron_two_pf2 hp hq φ hφ (s₁ + k)
        dsimp only [Z, E, pf2Conv] at h ⊢
        linarith
      exact le_trans (ih (by omega)) hstep
  have hfin := hdiv (s₂ - s₁) (by omega)
  have hadd : s₁ + (s₂ - s₁) = s₂ := by omega
  rw [hadd, div_le_div_iff₀ hp1 hp2] at hfin
  linarith

/-! ## Part 2: Full `m`-Variable Efron Monotonicity Theorem (1965) -/

/-- Recursive `m`-fold sum over all `x : Fin m → ℕ` with `∑ i, x i = s`.
Defined cleanly by recursion on `m` (avoiding `Fintype` bounds on `Fin m → ℕ`)! -/
def sumFixedTotal : ∀ {m : ℕ}, ℕ → ((Fin m → ℕ) → ℝ) → ℝ
  | 0, s, F => if s = 0 then F Fin.elim0 else 0
  | m + 1, s, F =>
      ∑ a ∈ Finset.range (s + 1),
        sumFixedTotal (s - a) (fun y : Fin m → ℕ => F (Fin.cons a y))

/-- The `m`-fold partition function `ZFixed p s = sumFixedTotal s (fun x => ∏ i, p i (x i))`. -/
def ZFixed {m : ℕ} (p : Fin m → ℕ → ℝ) (s : ℕ) : ℝ :=
  sumFixedTotal s (fun x : Fin m → ℕ => ∏ i : Fin m, p i (x i))

lemma sumFixedTotal_const_mul {m : ℕ} (s : ℕ) (c : ℝ) (F : (Fin m → ℕ) → ℝ) :
    sumFixedTotal s (fun x => c * F x) = c * sumFixedTotal s F := by
  induction m generalizing s with
  | zero =>
    dsimp only [sumFixedTotal]; split_ifs <;> ring
  | succ m ih =>
    dsimp only [sumFixedTotal]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => ih (s - a) _

lemma sumFixedTotal_nonneg {m : ℕ} (s : ℕ) (F : (Fin m → ℕ) → ℝ) (hF : ∀ x, 0 ≤ F x) :
    0 ≤ sumFixedTotal s F := by
  induction m generalizing s with
  | zero =>
    dsimp only [sumFixedTotal]; split_ifs
    · exact hF _
    · exact le_rfl
  | succ m ih =>
    dsimp only [sumFixedTotal]
    exact Finset.sum_nonneg fun a _ => ih (s - a) _ fun y => hF _

lemma sumFixedTotal_eq_zero_of_eq_zero {m : ℕ} (s : ℕ) (W F : (Fin m → ℕ) → ℝ)
    (hW : ∀ x, 0 ≤ W x) (hZ : sumFixedTotal s W = 0) :
    sumFixedTotal s (fun x => W x * F x) = 0 := by
  induction m generalizing s with
  | zero =>
    dsimp only [sumFixedTotal] at hZ ⊢
    split_ifs at hZ ⊢
    · rw [hZ, zero_mul]
    · rfl
  | succ m ih =>
    dsimp only [sumFixedTotal] at hZ ⊢
    have hnn : ∀ a ∈ Finset.range (s + 1),
        0 ≤ sumFixedTotal (s - a) (fun y : Fin m → ℕ => W (Fin.cons a y)) :=
      fun a _ => sumFixedTotal_nonneg (s - a) _ fun y => hW _
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hZ
    exact Finset.sum_eq_zero fun a ha => ih (s - a) _ _ (fun y => hW _) (hall a ha)

lemma ZFixed_succ {m : ℕ} (p : Fin (m + 1) → ℕ → ℝ) (s : ℕ) :
    ZFixed p s = pf2Conv (p 0) (ZFixed (fun i : Fin m => p i.succ)) s := by
  dsimp only [ZFixed, sumFixedTotal, pf2Conv]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hcons : ∀ y : Fin m → ℕ,
      (∏ i : Fin (m + 1), p i ((Fin.cons a y : Fin (m + 1) → ℕ) i)) =
      p 0 a * ∏ i : Fin m, p i.succ (y i) := fun y => by
    rw [Fin.prod_univ_succ]; simp
  simp_rw [hcons]
  exact sumFixedTotal_const_mul (s - a) (p 0 a) _

lemma ZFixed_isPF2Seq {m : ℕ} (p : Fin m → ℕ → ℝ) (hp : ∀ i, IsPF2Seq (p i)) :
    IsPF2Seq (ZFixed p) := by
  induction m with
  | zero =>
    have heq : ZFixed p = fun s => if s = 0 then (1 : ℝ) else 0 := by
      funext s; simp [ZFixed, sumFixedTotal]
    rw [heq]; exact isPF2Seq_delta0
  | succ m ih =>
    have heq : ZFixed p = pf2Conv (p 0) (ZFixed (fun i : Fin m => p i.succ)) := by
      funext s; exact ZFixed_succ p s
    rw [heq]
    exact isPF2Seq_conv (hp 0) (ih (fun i => p i.succ) (fun i => hp i.succ))

/-- **Full `m`-Variable Efron Monotonicity Theorem (1965)**:
For ANY `m : ℕ`, ANY `m` `PF₂` sequences `p : Fin m → ℕ → ℝ`, and ANY coordinatewise monotone
`f : (Fin m → ℕ) → ℝ` (`∀ x y, (∀ i, x i ≤ y i) → f x ≤ f y`),
`ZFixed p s₂ * E_{s₁}[f] ≤ ZFixed p s₁ * E_{s₂}[f]` for ALL `s₁ ≤ s₂`! -/
theorem efron_multi_pf2 : ∀ {m : ℕ} (p : Fin m → ℕ → ℝ) (_hp : ∀ i, IsPF2Seq (p i))
    (f : (Fin m → ℕ) → ℝ) (_hf : ∀ x y : Fin m → ℕ, (∀ i, x i ≤ y i) → f x ≤ f y)
    {s₁ s₂ : ℕ} (_hs : s₁ ≤ s₂),
    ZFixed p s₂ * sumFixedTotal s₁ (fun x => (∏ i : Fin m, p i (x i)) * f x) ≤
    ZFixed p s₁ * sumFixedTotal s₂ (fun x => (∏ i : Fin m, p i (x i)) * f x)
  | 0, p, _, f, _, s₁, s₂, _ => by
    dsimp only [ZFixed, sumFixedTotal]
    split_ifs <;> ring_nf <;> exact le_rfl
  | m + 1, p, hp, f, hf, s₁, s₂, hs => by
    let p0 : ℕ → ℝ := p 0
    let p' : Fin m → ℕ → ℝ := fun i => p i.succ
    let Z' : ℕ → ℝ := ZFixed p'
    have hZ'_pf2 : IsPF2Seq Z' := ZFixed_isPF2Seq p' (fun i => hp i.succ)
    -- Define the conditional expectation `φ a b = E[f(a, Y) | ∑ Y = b]` (with `0` when `Z' b = 0`,
    -- or monotonically extended across zeros!).
    -- Wait: to keep `φ a b` coordinatewise monotone EVEN where `Z' b = 0`, note that `Z'` is `PF₂`,
    -- so its support `{b : Z' b > 0}` is a contiguous interval `[b_min, b_max]`!
    -- Even simpler: define `φ a b := if Z' b > 0 then E'(a, b) / Z' b else ...`?
    -- Better yet: define `φ a b := sup` on `{b' ≤ b : Z' b' > 0}` or just restrict `q := Z'`!
    -- Check: in `efron_two_pf2_le`, we only evaluate `φ a b` at `b` where `q b > 0`, EXCEPT
    -- `hφ` asks for monotonicity for ALL `b₁ ≤ b₂`!
    -- So define `φ_raw a b := sumFixedTotal b (fun y => (∏ i, p' i (y i)) * f (Fin.cons a y)) / Z' b`.
    -- On `{b : Z' b > 0}`, `φ_raw a b` is monotone in BOTH `a` and `b`!
    -- To extend `φ_raw` monotonically to ALL `b : ℕ`:
    -- If `∀ b, Z' b = 0`, both sides of the goal are `0`!
    -- Otherwise, let `b₀` be the minimum `b` with `Z' b > 0` (exists by `Nat.find`)!
    -- Wait: even cleaner — if `Z' b > 0` for `b`, then for `b < b_min` set `φ a b = φ_raw a b_min`,
    -- and for `b > b_max`? What if `Z' b > 0` for infinitely many `b`? Since we only care about
    -- `b ≤ s₂`, replace `q` by `q_trunc b := if b ≤ s₂ then Z' b else 0` (STILL `IsPF2Seq`!!)!
    -- On `{0, ..., s₂}`, the nonempty finite set `S = (range (s₂ + 1)).filter (fun b => 0 < Z' b)`
    -- has BOTH a minimum `b_min` AND a maximum `b_max`, and by `pf2_pos_between`,
    -- `S = Icc b_min b_max`!! So clamping `b ↦ min (max b b_min) b_max` gives a GLOBALLY monotone
    -- `φ : ℕ → ℕ → ℝ` agreeing with `φ_raw` on EVERY `b ∈ S`!!
    let S := (Finset.range (s₂ + 1)).filter (fun b => 0 < Z' b)
    by_cases hS : S.Nonempty
    · let b_min := S.min' hS
      let b_max := S.max' hS
      have hbmin_mem : b_min ∈ S := Finset.min'_mem S hS
      have hbmax_mem : b_max ∈ S := Finset.max'_mem S hS
      have hbmin_pos : 0 < Z' b_min := (Finset.mem_filter.mp hbmin_mem).2
      have hbmax_pos : 0 < Z' b_max := (Finset.mem_filter.mp hbmax_mem).2
      have hbmin_le_max : b_min ≤ b_max := Finset.min'_le S b_max hbmax_mem
      let clamp (b : ℕ) : ℕ := min (max b b_min) b_max
      have hclamp_mono : Monotone clamp := fun b₁ b₂ hb =>
        min_le_min_right b_max (max_le_max_right b_min hb)
      have hclamp_pos : ∀ b, 0 < Z' (clamp b) := fun b =>
        pf2_pos_between hZ'_pf2 (le_min (le_max_right b b_min) hbmin_le_max) (min_le_right _ _)
          hbmin_pos hbmax_pos
      have hclamp_eq : ∀ b ≤ s₂, 0 < Z' b → clamp b = b := by
        intro b hb hpos
        have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpos⟩
        have h1 : b_min ≤ b := Finset.min'_le S b hbS
        have h2 : b ≤ b_max := Finset.le_max' S b hbS
        dsimp only [clamp]; omega
      let E' (a b : ℕ) : ℝ :=
        sumFixedTotal b (fun y : Fin m → ℕ => (∏ i : Fin m, p' i (y i)) * f (Fin.cons a y))
      let φ (a b : ℕ) : ℝ := E' a (clamp b) / Z' (clamp b)
      have hφ_mono : ∀ a₁ a₂ b₁ b₂, a₁ ≤ a₂ → b₁ ≤ b₂ → φ a₁ b₁ ≤ φ a₂ b₂ := by
        intro a₁ a₂ b₁ b₂ ha hb
        -- Step 1: monotonicity in `a` (for fixed `clamp b₁`):
        have hstep_a : φ a₁ b₁ ≤ φ a₂ b₁ := by
          dsimp only [φ]
          refine div_le_div_of_nonneg_right ?_ (le_of_lt (hclamp_pos b₁))
          have hsub : 0 ≤ sumFixedTotal (clamp b₁)
              (fun y : Fin m → ℕ => (∏ i : Fin m, p' i (y i)) * (f (Fin.cons a₂ y) - f (Fin.cons a₁ y))) := by
            refine sumFixedTotal_nonneg _ _ fun y => mul_nonneg (Finset.prod_nonneg fun i _ => (hp i.succ).1 _) ?_
            have hle : f (Fin.cons a₁ y) ≤ f (Fin.cons a₂ y) := hf _ _ fun i => by
              cases i using Fin.cases with
              | zero => simpa using ha
              | succ j => simp
            linarith
          have hlin : ∀ (k : ℕ) (s : ℕ) (A B : (Fin k → ℕ) → ℝ),
              sumFixedTotal s (fun y => A y - B y) = sumFixedTotal s A - sumFixedTotal s B := by
            intro k; induction k with
            | zero => intro s A B; dsimp only [sumFixedTotal]; split_ifs <;> ring
            | succ k ihk =>
              intro s A B; dsimp only [sumFixedTotal]
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun a _ => ihk (s - a) _ _
          have hrew : sumFixedTotal (clamp b₁)
              (fun y : Fin m → ℕ => (∏ i : Fin m, p' i (y i)) * (f (Fin.cons a₂ y) - f (Fin.cons a₁ y))) =
              E' a₂ (clamp b₁) - E' a₁ (clamp b₁) := by
            rw [← hlin]; refine congrArg (sumFixedTotal (clamp b₁)) (funext fun y => by ring)
          linarith
        -- Step 2: monotonicity in `b` (for fixed `a₂`), by the induction hypothesis `efron_multi_pf2`!
        have hstep_b : φ a₂ b₁ ≤ φ a₂ b₂ := by
          dsimp only [φ]
          rw [div_le_div_iff₀ (hclamp_pos b₁) (hclamp_pos b₂)]
          have hih := efron_multi_pf2 p' (fun i => hp i.succ) (fun y => f (Fin.cons a₂ y))
            (fun y₁ y₂ hy => hf _ _ fun i => by
              cases i using Fin.cases with
              | zero => simp
              | succ j => simpa using hy j)
            (hclamp_mono hb)
          dsimp only [Z', E'] at hih ⊢; linarith
        exact le_trans hstep_a hstep_b
      -- Now apply `efron_two_pf2_le` to `p0` and `Z'` with `φ`!
      have h2 := efron_two_pf2_le (hp 0) hZ'_pf2 φ hφ_mono hs
      have hZ_eq : ∀ s, ZFixed p s = pf2Conv p0 Z' s := fun s => ZFixed_succ p s
      have hE_eq : ∀ s ≤ s₂,
          sumFixedTotal s (fun x => (∏ i : Fin (m + 1), p i (x i)) * f x) =
          ∑ a ∈ Finset.range (s + 1), p0 a * Z' (s - a) * φ a (s - a) := by
        intro s hs_le
        dsimp only [sumFixedTotal]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hcons : ∀ y : Fin m → ℕ,
            (∏ i : Fin (m + 1), p i ((Fin.cons a y : Fin (m + 1) → ℕ) i)) * f (Fin.cons a y) =
            p0 a * ((∏ i : Fin m, p' i (y i)) * f (Fin.cons a y)) := fun y => by
          rw [Fin.prod_univ_succ]; simp [p0, p']; ring
        simp_rw [hcons, sumFixedTotal_const_mul]
        by_cases hZ0 : Z' (s - a) = 0
        · have hE0 : E' a (s - a) = 0 := sumFixedTotal_eq_zero_of_eq_zero (s - a)
            (fun y => ∏ i : Fin m, p' i (y i)) (fun y => f (Fin.cons a y))
            (fun y => Finset.prod_nonneg fun i _ => (hp i.succ).1 _) hZ0
          dsimp only [E'] at hE0
          rw [hE0, hZ0]; ring
        · have hZpos : 0 < Z' (s - a) := lt_of_le_of_ne (hZ'_pf2.1 (s - a)) (Ne.symm hZ0)
          have hcl : clamp (s - a) = s - a := hclamp_eq (s - a) (by omega) hZpos
          dsimp only [φ, E']; rw [hcl, mul_assoc, mul_div_cancel₀ _ hZ0]
      rw [hZ_eq s₁, hZ_eq s₂, hE_eq s₁ hs, hE_eq s₂ le_rfl]
      exact h2
    · -- `S` is empty: `Z' b = 0` for all `b ≤ s₂`, so `ZFixed p s₁ = 0` and `ZFixed p s₂ = 0`!
      have hZ'_all0 : ∀ b ≤ s₂, Z' b = 0 := by
        intro b hb
        by_contra hne
        have hpos : 0 < Z' b := lt_of_le_of_ne (hZ'_pf2.1 b) (Ne.symm hne)
        exact hS ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpos⟩⟩
      dsimp only [Z', p'] at hZ'_all0
      have hZ1 : ZFixed p s₁ = 0 := by
        rw [ZFixed_succ]; refine Finset.sum_eq_zero fun a _ => by rw [hZ'_all0 (s₁ - a) (by omega), mul_zero]
      have hZ2 : ZFixed p s₂ = 0 := by
        rw [ZFixed_succ]; refine Finset.sum_eq_zero fun a _ => by rw [hZ'_all0 (s₂ - a) (by omega), mul_zero]
      rw [hZ1, hZ2, zero_mul, zero_mul]

/-! ## Part 3: Joag-Dev & Proschan (1983, Thm 2.8) — Full Multivariate Negative Association -/

/-- **Joag-Dev & Proschan (1983, Theorem 2.8) — Full Multivariate Negative Association**:
Let `p : Fin n₁ → ℕ → ℝ`, `q : Fin n₂ → ℕ → ℝ`, and `h : ℕ → ℝ` all be `PF₂` sequences
(where `h` absorbs arbitrarily many conditioned blocks via `isPF2Seq_conv`!).
Then for ANY total sum `d : ℕ` and ANY coordinatewise monotone functions
`f : (Fin n₁ → ℕ) → ℝ` and `g : (Fin n₂ → ℕ) → ℝ`:
`Cov(f(X), g(Y) | ∑ X + ∑ Y + S = d) ≤ 0` (cleared of denominators)! -/
theorem joagDev_proschan_pf2_full_na {n₁ n₂ : ℕ}
    (p : Fin n₁ → ℕ → ℝ) (hp : ∀ i, IsPF2Seq (p i))
    (q : Fin n₂ → ℕ → ℝ) (hq : ∀ j, IsPF2Seq (q j))
    (h : ℕ → ℝ) (hh : IsPF2Seq h) (d : ℕ)
    (f : (Fin n₁ → ℕ) → ℝ) (hf : ∀ x₁ x₂ : Fin n₁ → ℕ, (∀ i, x₁ i ≤ x₂ i) → f x₁ ≤ f x₂)
    (g : (Fin n₂ → ℕ) → ℝ) (hg : ∀ y₁ y₂ : Fin n₂ → ℕ, (∀ j, y₁ j ≤ y₂ j) → g y₁ ≤ g y₂) :
    let Z_X := ZFixed p
    let Z_Y := ZFixed q
    let E_X (i : ℕ) : ℝ := sumFixedTotal i (fun x => (∏ r : Fin n₁, p r (x r)) * f x)
    let E_Y (j : ℕ) : ℝ := sumFixedTotal j (fun y => (∏ r : Fin n₂, q r (y r)) * g y)
    let M (i j : ℕ) : ℝ := if i + j ≤ d then Z_X i * Z_Y j * h (d - i - j) else 0
    (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), M i j) *
      (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
        if i + j ≤ d then E_X i * E_Y j * h (d - i - j) else 0) ≤
    (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
        if i + j ≤ d then E_X i * Z_Y j * h (d - i - j) else 0) *
      (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
        if i + j ≤ d then Z_X i * E_Y j * h (d - i - j) else 0) := by
  intro Z_X Z_Y E_X E_Y M
  have hZX_pf2 : IsPF2Seq Z_X := ZFixed_isPF2Seq p hp
  have hZY_pf2 : IsPF2Seq Z_Y := ZFixed_isPF2Seq q hq
  -- Global `RR₂` of `M i j`:
  have hM_rr2 : ∀ i₁ i₂ j₁ j₂, i₁ ≤ i₂ → j₁ ≤ j₂ → M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁ := by
    intro i₁ i₂ j₁ j₂ hi hj
    dsimp only [M]
    split_ifs with h11 h22 h12 h21
    · have hpf := hh.2 (d - i₂ - j₂) (d - i₁ - j₂) (j₂ - j₁) (by omega)
      have h1 : d - i₂ - j₂ + (j₂ - j₁) = d - i₂ - j₁ := by omega
      have h2 : d - i₁ - j₂ + (j₂ - j₁) = d - i₁ - j₁ := by omega
      rw [h1, h2] at hpf
      have hc : 0 ≤ Z_X i₁ * Z_X i₂ * (Z_Y j₁ * Z_Y j₂) :=
        mul_nonneg (mul_nonneg (hZX_pf2.1 i₁) (hZX_pf2.1 i₂))
          (mul_nonneg (hZY_pf2.1 j₁) (hZY_pf2.1 j₂))
      nlinarith
    all_goals first
      | omega
      | (simp only [mul_zero, zero_mul]; exact mul_nonneg (mul_nonneg (mul_nonneg (hZX_pf2.1 _) (hZY_pf2.1 _)) (hh.1 _)) (mul_nonneg (mul_nonneg (hZX_pf2.1 _) (hZY_pf2.1 _)) (hh.1 _)))
      | (simp only [mul_zero, zero_mul]; exact le_rfl)
  -- Build globally monotone `F_bar i = E_X i / Z_X i` and `G_bar j = E_Y j / Z_Y j` (clamped on support)!
  let SX := (Finset.range (d + 1)).filter (fun i => 0 < Z_X i)
  let SY := (Finset.range (d + 1)).filter (fun j => 0 < Z_Y j)
  by_cases hSX : SX.Nonempty
  swap
  · have hZX0 : ∀ i ≤ d, Z_X i = 0 := fun i hi => by
      by_contra hne
      exact hSX ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        lt_of_le_of_ne (hZX_pf2.1 i) (Ne.symm hne)⟩⟩
    have hEX0 : ∀ i ≤ d, E_X i = 0 := fun i hi =>
      sumFixedTotal_eq_zero_of_eq_zero i _ _ (fun x => Finset.prod_nonneg fun r _ => (hp r).1 _) (hZX0 i hi)
    have hL : (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), M i j) = 0 :=
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => by
        dsimp only [M]; split_ifs <;> simp [hZX0 i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    have hR : (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
        if i + j ≤ d then E_X i * Z_Y j * h (d - i - j) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => by
        split_ifs <;> simp [hEX0 i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    rw [hL, hR, zero_mul, zero_mul]
  by_cases hSY : SY.Nonempty
  swap
  · have hZY0 : ∀ j ≤ d, Z_Y j = 0 := fun j hj => by
      by_contra hne
      exact hSY ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        lt_of_le_of_ne (hZY_pf2.1 j) (Ne.symm hne)⟩⟩
    have hEY0 : ∀ j ≤ d, E_Y j = 0 := fun j hj =>
      sumFixedTotal_eq_zero_of_eq_zero j _ _ (fun y => Finset.prod_nonneg fun r _ => (hq r).1 _) (hZY0 j hj)
    have hL : (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), M i j) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => by
        dsimp only [M]; split_ifs <;> simp [hZY0 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    have hR : (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
        if i + j ≤ d then Z_X i * E_Y j * h (d - i - j) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => by
        split_ifs <;> simp [hEY0 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    rw [hL, hR, zero_mul, mul_zero]
  -- Clamped monotone conditional expectations `F_bar` and `G_bar`:
  let cX (i : ℕ) : ℕ := min (max i (SX.min' hSX)) (SX.max' hSX)
  let cY (j : ℕ) : ℕ := min (max j (SY.min' hSY)) (SY.max' hSY)
  have hcX_pos : ∀ i, 0 < Z_X (cX i) := fun i =>
    pf2_pos_between hZX_pf2
      (le_min (le_max_right i _) (Finset.min'_le SX _ (Finset.max'_mem SX hSX)))
      (min_le_right _ _)
      (Finset.mem_filter.mp (Finset.min'_mem SX hSX)).2
      (Finset.mem_filter.mp (Finset.max'_mem SX hSX)).2
  have hcY_pos : ∀ j, 0 < Z_Y (cY j) := fun j =>
    pf2_pos_between hZY_pf2
      (le_min (le_max_right j _) (Finset.min'_le SY _ (Finset.max'_mem SY hSY)))
      (min_le_right _ _)
      (Finset.mem_filter.mp (Finset.min'_mem SY hSY)).2
      (Finset.mem_filter.mp (Finset.max'_mem SY hSY)).2
  let F_bar (i : ℕ) : ℝ := E_X (cX i) / Z_X (cX i)
  let G_bar (j : ℕ) : ℝ := E_Y (cY j) / Z_Y (cY j)
  have hF_mono : Monotone F_bar := fun i₁ i₂ hi => by
    dsimp only [F_bar]
    rw [div_le_div_iff₀ (hcX_pos i₁) (hcX_pos i₂)]
    have hc_le : cX i₁ ≤ cX i₂ := min_le_min_right _ (max_le_max_right _ hi)
    have h := efron_multi_pf2 p hp f hf hc_le
    dsimp only [Z_X, E_X] at h ⊢; linarith
  have hG_mono : Monotone G_bar := fun j₁ j₂ hj => by
    dsimp only [G_bar]
    rw [div_le_div_iff₀ (hcY_pos j₁) (hcY_pos j₂)]
    have hc_le : cY j₁ ≤ cY j₂ := min_le_min_right _ (max_le_max_right _ hj)
    have h := efron_multi_pf2 q hq g hg hc_le
    dsimp only [Z_Y, E_Y] at h ⊢; linarith
  have hEF_eq : ∀ i ≤ d, Z_X i * F_bar i = E_X i := by
    intro i hi
    by_cases h0 : Z_X i = 0
    · rw [h0, zero_mul]
      exact (sumFixedTotal_eq_zero_of_eq_zero i _ _
        (fun x => Finset.prod_nonneg fun r _ => (hp r).1 _) h0).symm
    · have hpos : 0 < Z_X i := lt_of_le_of_ne (hZX_pf2.1 i) (Ne.symm h0)
      have hiS : i ∈ SX := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpos⟩
      have h1 : SX.min' hSX ≤ i := Finset.min'_le SX i hiS
      have h2 : i ≤ SX.max' hSX := Finset.le_max' SX i hiS
      have hcl : cX i = i := by dsimp only [cX]; omega
      dsimp only [F_bar]; rw [hcl, mul_div_cancel₀ _ h0]
  have hEG_eq : ∀ j ≤ d, Z_Y j * G_bar j = E_Y j := by
    intro j hj
    by_cases h0 : Z_Y j = 0
    · rw [h0, zero_mul]
      exact (sumFixedTotal_eq_zero_of_eq_zero j _ _
        (fun y => Finset.prod_nonneg fun r _ => (hq r).1 _) h0).symm
    · have hpos : 0 < Z_Y j := lt_of_le_of_ne (hZY_pf2.1 j) (Ne.symm h0)
      have hjS : j ∈ SY := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpos⟩
      have h1 : SY.min' hSY ≤ j := Finset.min'_le SY j hjS
      have h2 : j ≤ SY.max' hSY := Finset.le_max' SY j hjS
      have hcl : cY j = j := by dsimp only [cY]; omega
      dsimp only [G_bar]; rw [hcl, mul_div_cancel₀ _ h0]
  -- Apply `rr2_implies_neg_cov` to `M` with `F_bar` and `G_bar`!
  have hcov := rr2_implies_neg_cov d M hM_rr2 F_bar G_bar hF_mono hG_mono
  have h1 : (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), M i j * F_bar i) =
      ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
        if i + j ≤ d then E_X i * Z_Y j * h (d - i - j) else 0 := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    dsimp only [M]; split_ifs
    · calc Z_X i * Z_Y j * h (d - i - j) * F_bar i
          = (Z_X i * F_bar i) * Z_Y j * h (d - i - j) := by ring
        _ = E_X i * Z_Y j * h (d - i - j) := by rw [hEF_eq i hi_le]
    · simp
  have h2 : (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), M i j * G_bar j) =
      ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
        if i + j ≤ d then Z_X i * E_Y j * h (d - i - j) else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    dsimp only [M]; split_ifs
    · calc Z_X i * Z_Y j * h (d - i - j) * G_bar j
          = Z_X i * (Z_Y j * G_bar j) * h (d - i - j) := by ring
        _ = Z_X i * E_Y j * h (d - i - j) := by rw [hEG_eq j hj_le]
    · simp
  have h3 : (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), M i j * F_bar i * G_bar j) =
      ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
        if i + j ≤ d then E_X i * E_Y j * h (d - i - j) else 0 := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    dsimp only [M]; split_ifs
    · calc Z_X i * Z_Y j * h (d - i - j) * F_bar i * G_bar j
          = (Z_X i * F_bar i) * (Z_Y j * G_bar j) * h (d - i - j) := by ring
        _ = E_X i * E_Y j * h (d - i - j) := by rw [hEF_eq i hi_le, hEG_eq j hj_le]
    · simp
  rw [h1, h2, h3] at hcov
  exact hcov

/-! ## Part 4: Crown Corollary — All-`k` Simultaneous Arbitrary Intervals + Full `m`-Block Multivariate NA for Competing Urns / Conditional Bernoulli -/

/-- **Crown Corollary (`competingUrns_multi_interval_full_na`)**:
For ANY nonnegative element weights `w : Fin N → ℝ`, ANY cardinality `d`,
**ARBITRARILY MANY (`n₁ + n₂`) PAIRWISE DISJOINT OUTPUT BLOCKS** `U : Fin n₁ → Finset (Fin N)` and
`V : Fin n₂ → Finset (Fin N)`, and **ARBITRARILY MANY (`k`) DISJOINT CONDITIONED BLOCKS** `Rs`
weighted by **ARBITRARY `PF₂` WEIGHTS** `ws` (in particular, **SIMULTANEOUS ARBITRARY INTERVAL
REPORTS** `Lᵣ ≤ |T ∩ Rᵣ| ≤ Uᵣ`), **FULL MULTIVARIATE NEGATIVE ASSOCIATION** holds for ALL
coordinatewise monotone functions `f : (Fin n₁ → ℕ) → ℝ` and `g : (Fin n₂ → ℕ) → ℝ`! -/
theorem competingUrns_multi_interval_full_na {N d n₁ n₂ : ℕ}
    (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i)
    (U : Fin n₁ → Finset (Fin N)) (V : Fin n₂ → Finset (Fin N))
    (Rs : List (Finset (Fin N))) (bounds : List (ℕ × ℕ))
    (f : (Fin n₁ → ℕ) → ℝ) (hf : ∀ x₁ x₂ : Fin n₁ → ℕ, (∀ i, x₁ i ≤ x₂ i) → f x₁ ≤ f x₂)
    (g : (Fin n₂ → ℕ) → ℝ) (hg : ∀ y₁ y₂ : Fin n₂ → ℕ, (∀ j, y₁ j ≤ y₂ j) → g y₁ ≤ g y₂) :
    let p : Fin n₁ → ℕ → ℝ := fun r => elemSym w (U r)
    let q : Fin n₂ → ℕ → ℝ := fun r => elemSym w (V r)
    let ws : List (ℕ → ℝ) := bounds.map (fun lu k => if lu.1 ≤ k ∧ k ≤ lu.2 then 1 else 0)
    let h : ℕ → ℝ := listConv (List.zipWith (fun R wr k => elemSym w R k * wr k) Rs ws)
    let Z_X := ZFixed p
    let Z_Y := ZFixed q
    let E_X (i : ℕ) : ℝ := sumFixedTotal i (fun x => (∏ r : Fin n₁, p r (x r)) * f x)
    let E_Y (j : ℕ) : ℝ := sumFixedTotal j (fun y => (∏ r : Fin n₂, q r (y r)) * g y)
    let M (i j : ℕ) : ℝ := if i + j ≤ d then Z_X i * Z_Y j * h (d - i - j) else 0
    (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), M i j) *
      (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
        if i + j ≤ d then E_X i * E_Y j * h (d - i - j) else 0) ≤
    (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
        if i + j ≤ d then E_X i * Z_Y j * h (d - i - j) else 0) *
      (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
        if i + j ≤ d then Z_X i * E_Y j * h (d - i - j) else 0) := by
  intro p q ws h
  have hp : ∀ r, IsPF2Seq (p r) := fun r => elemSym_isPF2Seq w hw (U r)
  have hq : ∀ r, IsPF2Seq (q r) := fun r => elemSym_isPF2Seq w hw (V r)
  have hh : IsPF2Seq h := by
    refine isPF2Seq_listConv _ ?_
    intro s hs
    rw [List.mem_iff_get] at hs
    rcases hs with ⟨idx, rfl⟩
    simp only [List.get_eq_getElem, List.getElem_zipWith]
    have hws_mem : ws[idx.val]'(by have := idx.isLt; simp only [List.length_zipWith] at this; omega) ∈ ws :=
      List.getElem_mem _
    rw [List.mem_map] at hws_mem
    rcases hws_mem with ⟨lu, _, hlu⟩
    have hpf : IsPF2Seq (ws[idx.val]'(by have := idx.isLt; simp only [List.length_zipWith] at this; omega)) := by
      rw [← hlu]; exact isPF2Seq_interval lu.1 lu.2
    exact isPF2Seq_mul (elemSym_isPF2Seq w hw _) hpf
  exact joagDev_proschan_pf2_full_na p hp q hq h hh d f hf g hg

end IntervalUrns.EfronMultivariateNA
