import research.IntervalUrns.IntervalRR2

/-!
# Unconditional All-`n` Simultaneous Arbitrary-Interval CNA for Degree-3 Strongly Rayleigh Measures

This module upgrades PR #207's `n = 4` degree-3 theorem (`tensor_deg3_4block_interval_rr2`) to
**ALL `n : ℕ`** (`IntervalRR2 3 n`), plugging directly into PR #209's `IntervalRR2` interface
and `negCovCounts_of_intervalRR2` (`count_law_NA_of_rr2`).

## Main Theorems (0 `sorry`, 0 custom `axiom`)
1. **`isPSMult_interval_01`**: The length-2 interval indicator `intervalWeight 0 1` (`m ≤ 1`)
   is a Pólya–Schur multiplier (`IsPSMult d`) for every `d ≥ 1`.
2. **`tensor_deg3_all_n_interval_rr2`**: For EVERY `n : ℕ`, EVERY nonnegative `RealStable`
   `T : SymTensor 3 n`, EVERY `u ≠ v : Fin n`, and EVERY simultaneous box of arbitrary intervals
   `L U : Fin n → ℕ`, the `(u, v)` marginal table satisfies `RR2`.
3. **`srBlockLaw_deg3_all_n_intervalRR2`**: For EVERY `n : ℕ` and EVERY degree-3 homogeneous
   Strongly Rayleigh measure `μ`, `IntervalRR2 3 n (srBlockLaw 3 μ ∅ 1 block)`.
4. **`stronglyRayleigh_deg3_all_n_simultaneous_interval_cna`**: **Unconditional all-`n`-block
   simultaneous arbitrary-interval full Negative Association** for every degree-3 homogeneous
   Strongly Rayleigh measure.

## Proof Mechanism
For `d = 3`, every non-trivial `2 × 2` minor `(i₁, j₁) < (i₂, j₂)` with `i₂ + j₂ ≤ 3` falls into:
- **Top-diagonal adjacent (`i₁ + j₁ + 2 = 3`)**: handled for all `n` by `top_diag_adjacent_rr2_all_k` (PR #207).
- **`(i₁, j₁) = (0, 0)` with `i₂ + j₂ = 3`**: at `(i₂, j₂)` the remaining sum is `R = 0`, so either
  `M i₂ j₂ = 0` or `L r = 0` for all `r ∉ {u, v}`. Replacing every `[0, 2]` by constant `1`
  leaves the three corners with `R ≤ 2` unchanged and only increases `M 0 0`, reducing directly to
  Rung `k = 0` (`pf2TiltRR2_zero 3 n`).
- **`(i₁, j₁) = (0, 0)` and `(i₂, j₂) = (1, 1)`**: at `(1, 1)` the remaining sum is `R = 1`.
  - If `∑_{r ∉ {u,v}} L r > 1`: `M 1 1 = 0`.
  - If `∑_{r ∉ {u,v}} L r = 1`: there is a unique `r* ∉ {u, v}` with `L r* = 1`, and all other
    `r ∉ {u, v, r*}` have `L r = 0` and automatically satisfy `x r ≤ 2` on the support, so every
    `r ∉ {u, v, r*}` agrees with an `IsPSMult 3` weight (`[0, 0]`, `[0, 1]`, or `1`), reducing
    directly to Rung `k = 1` (`pf2TiltRR2_one 3 n`).
  - If `∑_{r ∉ {u,v}} L r = 0`: every `L r = 0` (`r ∉ {u, v}`). Replacing every `[0, 2]` by
    constant `1` leaves `(1, 1)`, `(0, 1)`, `(1, 0)` unchanged (all have `R ≤ 2`) and only
    increases `M 0 0`, reducing directly to Rung `k = 0` (`pf2TiltRR2_zero 3 n`).
-/

open scoped BigOperators
open IntervalUrns IntervalUrns.Conjectures IntervalUrns.CoupConjectures
open IntervalUrns.BoldAdvances IntervalUrns.RealStablePolyaSchur
open IntervalUrns.StronglyRayleighLowerCutoff IntervalUrns.StronglyRayleighGlobalCNA
open IntervalUrns.StronglyRayleighIntervalReport IntervalUrns.StronglyRayleighLadder
open IntervalUrns.StronglyRayleighMultiInterval

noncomputable section

namespace IntervalUrns.StronglyRayleighDeg3AllN

/-- The zero weight `fun _ => 0` is a Pólya–Schur multiplier (`IsPSMult d`). -/
lemma isPSMult_zero (d : ℕ) : IsPSMult d (fun _ => 0) :=
  ⟨0, fun _ => 1, fun _ => 1, le_rfl, fun _ => zero_le_one, fun _ => zero_le_one,
    fun _ _ => by simp⟩

/-- The length-2 interval `[0, 1]` (`intervalWeight 0 1`) is a Pólya–Schur multiplier (`IsPSMult d`)
for every `d ≥ 1`. -/
lemma isPSMult_interval_01 {d : ℕ} (hd : 1 ≤ d) :
    IsPSMult d (intervalWeight 0 1) := by
  obtain ⟨α, β, hα, hβ, hfm⟩ := factorMult_len2_interval (d := d) (c := 0) hd 1 1
    zero_le_one zero_le_one
  refine ⟨1, α, β, zero_le_one, hα, hβ, fun m hm => ?_⟩
  rw [one_mul, hfm m hm]
  unfold intervalWeight
  by_cases h0 : m = 0
  · subst h0; simp
  · by_cases h1 : m = 1
    · subst h1; simp
    · simp [h0, h1]; omega

/-- Any interval `[0, U]` with `U ≠ 2` (or `U ≥ 3`, or `U = 0`, or `U = 1`) is `IsPSMult 3`! -/
lemma isPSMult_deg3_of_L0_ne2 (U : ℕ) (hU : U ≠ 2) :
    IsPSMult 3 (intervalWeight 0 U) := by
  by_cases h0 : U = 0
  · subst h0
    have heq : intervalWeight 0 0 = fun m => if m = 0 then (1 : ℝ) else 0 := by
      funext m; unfold intervalWeight; by_cases hm : m = 0 <;> simp [hm]
    rw [heq]; exact isPSMult_exact_pin (d := 3) (q := 0) (by omega)
  · by_cases h1 : U = 1
    · subst h1; exact isPSMult_interval_01 (d := 3) (by omega)
    · have hge : 3 ≤ U := by omega
      obtain ⟨c, α, β, hc, hα, hβ, hfm⟩ := isPSMult_one 3
      refine ⟨c, α, β, hc, hα, hβ, fun m hm => ?_⟩
      rw [← hfm m hm]
      unfold intervalWeight
      simp [show 0 ≤ m ∧ m ≤ U by omega]

/-- **Core Theorem (`tensor_deg3_all_n_interval_rr2`)**:
For EVERY `n : ℕ`, EVERY nonnegative `RealStable` `T : SymTensor 3 n`, EVERY pair `u ≠ v : Fin n`,
and EVERY box of arbitrary intervals `L U : Fin n → ℕ`, the `(u, v)` marginal table satisfies `RR2`! -/
theorem tensor_deg3_all_n_interval_rr2 {n : ℕ}
    (T : SymTensor 3 n) (hRS : RealStable T) (hnn : ∀ a, 0 ≤ T.coeff a)
    (u v : Fin n) (huv : u ≠ v) (L U : Fin n → ℕ) :
    RR2 (fun i j => ∑ x ∈ validCounts 3 n,
      if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, intervalWeight (L r) (U r) (x r)
      else 0) := by
  let M : ℕ → ℕ → ℝ := fun i j => ∑ x ∈ validCounts 3 n,
    if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, intervalWeight (L r) (U r) (x r)
    else 0
  change RR2 M
  have hTnn : ∀ x, 0 ≤ tensorCountLaw T x := fun x =>
    Finset.sum_nonneg fun a _ => by split_ifs; exact hnn a; exact le_rfl
  have hMnn : ∀ i j, 0 ≤ M i j := fun i j =>
    Finset.sum_nonneg fun x _ => by
      split_ifs
      · exact mul_nonneg (hTnn x)
          (Finset.prod_nonneg fun r _ => (isPF2Seq_interval (L r) (U r)).1 _)
      · exact le_rfl
  -- Helper: remaining sum identity for `x ∈ validCounts 3 n`.
  have hrem_sum : ∀ x ∈ validCounts 3 n,
      x u + x v + ∑ r ∈ (Finset.univ.erase u).erase v, x r = 3 := by
    intro x hx
    have hsum : ∑ r : Fin n, x r = 3 := (Finset.mem_filter.mp hx).2
    have hv_mem : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
      Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ u),
        ← Finset.add_sum_erase (Finset.univ.erase u) x hv_mem] at hsum
    omega
  -- Helper: if `∃ r, U r < L r`, then `M i j = 0` everywhere, so `RR2 M` is trivial.
  by_cases hempty : ∃ r : Fin n, U r < L r
  · obtain ⟨r₀, hr₀⟩ := hempty
    have hM0 : ∀ i j, M i j = 0 := fun i j => Finset.sum_eq_zero fun x _ => by
      split_ifs
      · have hw0 : intervalWeight (L r₀) (U r₀) (x r₀) = 0 := by
          unfold intervalWeight
          have hnot : ¬ (L r₀ ≤ x r₀ ∧ x r₀ ≤ U r₀) := by omega
          simp [hnot]
        rw [Finset.prod_eq_zero (Finset.mem_univ r₀) hw0, mul_zero]
      · rfl
    intro i₁ i₂ j₁ j₂ _ _
    simp [M, hM0]
  push Not at hempty
  -- Helper: when `∀ r ∉ {u, v}, L r = 0`, replacing every `[0, 2]` (`r ∉ {u, v}`) by constant `1`
  -- gives an `RR2` upper-envelope table `M'` that agrees with `M` wherever `i + j ≥ 1` and satisfies `M 0 0 ≤ M' 0 0`!
  have hall_L0_case : (∀ r : Fin n, r ≠ u → r ≠ v → L r = 0) →
      ∀ i₁ i₂ j₁ j₂, i₁ < i₂ → j₁ < j₂ → M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁ := by
    intro hL0 i₁ i₂ j₁ j₂ hi hj
    let w' : Fin n → ℕ → ℝ := fun r =>
      if r = u ∨ r = v then intervalWeight (L r) (U r)
      else if U r = 2 then fun _ => 1
      else intervalWeight 0 (U r)
    have hw'_pf2 : ∀ r, IsPF2Seq (w' r) := fun r => by
      dsimp only [w']; split_ifs
      · exact isPF2Seq_interval (L r) (U r)
      · exact ⟨fun _ => zero_le_one, fun _ _ _ _ => by ring_nf; exact le_rfl⟩
      · exact isPF2Seq_interval 0 (U r)
    have hw'_ps : ∀ r, r ≠ u → r ≠ v → IsPSMult 3 (w' r) := fun r hru hrv => by
      dsimp only [w']
      have hnot : ¬ (r = u ∨ r = v) := by tauto
      simp only [hnot, ↓reduceIte]
      split_ifs with hU2
      · exact isPSMult_one 3
      · exact isPSMult_deg3_of_L0_ne2 (U r) hU2
    have hrr' := pf2TiltRR2_zero 3 n T hRS hnn u v huv w' hw'_pf2
      ⟨∅, by simp, fun r hru hrv _ => hw'_ps r hru hrv⟩
    let M' : ℕ → ℕ → ℝ := fun i j => ∑ x ∈ validCounts 3 n,
      if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w' r (x r) else 0
    have hM_le : ∀ i j, M i j ≤ M' i j := fun i j => Finset.sum_le_sum fun x _ => by
      split_ifs
      · refine mul_le_mul_of_nonneg_left ?_ (hTnn x)
        have hprod_le : ∀ (s : Finset (Fin n)) (a b : Fin n → ℝ),
            (∀ r ∈ s, 0 ≤ a r) → (∀ r ∈ s, a r ≤ b r) → ∏ r ∈ s, a r ≤ ∏ r ∈ s, b r := by
          intro s a b ha hab
          induction s using Finset.induction with
          | empty => simp
          | insert r s hr ih =>
            rw [Finset.prod_insert hr, Finset.prod_insert hr]
            exact mul_le_mul (hab r (Finset.mem_insert_self r s))
              (ih (fun k hk => ha k (Finset.mem_insert_of_mem hk))
                  (fun k hk => hab k (Finset.mem_insert_of_mem hk)))
              (Finset.prod_nonneg fun k hk => ha k (Finset.mem_insert_of_mem hk))
              (le_trans (ha r (Finset.mem_insert_self r s)) (hab r (Finset.mem_insert_self r s)))
        refine hprod_le Finset.univ (fun r => intervalWeight (L r) (U r) (x r))
          (fun r => w' r (x r)) (fun r _ => (isPF2Seq_interval (L r) (U r)).1 _) fun r _ => ?_
        dsimp only [w']
        by_cases huv_r : r = u ∨ r = v
        · simp only [huv_r, ↓reduceIte]; exact le_rfl
        · push Not at huv_r
          have hnot : ¬ (r = u ∨ r = v) := by tauto
          simp only [hnot, ↓reduceIte]
          rw [hL0 r huv_r.1 huv_r.2]
          split_ifs with hU2
          · unfold intervalWeight; split_ifs <;> norm_num
          · exact le_rfl
      · exact le_rfl
    have hM_eq : ∀ i j, 1 ≤ i + j → M i j = M' i j := fun i j hij =>
      Finset.sum_congr rfl fun x hx => by
        split_ifs with hxy
        · congr 1
          refine Finset.prod_congr rfl fun r _ => ?_
          dsimp only [w']
          by_cases huv_r : r = u ∨ r = v
          · simp [huv_r]
          · push Not at huv_r
            have hnot : ¬ (r = u ∨ r = v) := by tauto
            simp only [hnot, ↓reduceIte]
            rw [hL0 r huv_r.1 huv_r.2]
            split_ifs with hU2
            · have hr_mem : r ∈ (Finset.univ.erase u).erase v :=
                Finset.mem_erase.mpr ⟨huv_r.2, Finset.mem_erase.mpr ⟨huv_r.1, Finset.mem_univ r⟩⟩
              have hxr_le : x r ≤ ∑ s ∈ (Finset.univ.erase u).erase v, x s :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr_mem
              have hrem := hrem_sum x hx
              have hxr2 : x r ≤ 2 := by omega
              unfold intervalWeight; simp [hU2, hxr2]
            · rfl
        · rfl
    have hM'nn : ∀ i j, 0 ≤ M' i j := fun i j => le_trans (hMnn i j) (hM_le i j)
    have h12 : 1 ≤ i₁ + j₂ := by omega
    have h21 : 1 ≤ i₂ + j₁ := by omega
    have h22 : 1 ≤ i₂ + j₂ := by omega
    rw [hM_eq i₁ j₂ h12, hM_eq i₂ j₁ h21, hM_eq i₂ j₂ h22]
    exact le_trans (mul_le_mul_of_nonneg_right (hM_le i₁ j₁) (hM'nn i₂ j₂))
      (hrr' i₁ i₂ j₁ j₂ (le_of_lt hi) (le_of_lt hj))
  -- Now prove `RR2 M` by clean case analysis on `(i₁, i₂, j₁, j₂)`!
  intro i₁ i₂ j₁ j₂ hi_le hj_le
  rcases eq_or_lt_of_le hi_le with rfl | hi
  · linarith
  rcases eq_or_lt_of_le hj_le with rfl | hj
  · linarith
  -- Case 1: `i₂ + j₂ > 3` → `M i₂ j₂ = 0`.
  by_cases hgt3 : 3 < i₂ + j₂
  · have hM22 : M i₂ j₂ = 0 := Finset.sum_eq_zero fun x hx => by
      split_ifs with hxy
      · exfalso; have := hrem_sum x hx; omega
      · rfl
    rw [hM22, mul_zero]
    exact mul_nonneg (hMnn i₁ j₂) (hMnn i₂ j₁)
  -- Case 2: `i₁ + j₁ + 2 = 3` (top-diagonal adjacent!) → `top_diag_adjacent_rr2_all_k`!
  by_cases hdiag : i₁ + j₁ + 2 = 3 ∧ i₂ = i₁ + 1 ∧ j₂ = j₁ + 1
  · rcases hdiag with ⟨hd, hi2, hj2⟩
    subst hi2; subst hj2
    exact top_diag_adjacent_rr2_all_k T hRS hnn u v huv
      (fun r => intervalWeight (L r) (U r)) (fun r => isPF2Seq_interval (L r) (U r)) i₁ j₁ hd
  -- Remaining cases: since `i₁ < i₂`, `j₁ < j₂`, `i₂ + j₂ ≤ 3`, and NOT top-diagonal adjacent,
  -- we MUST have `i₁ = 0 ∧ j₁ = 0` and either `i₂ + j₂ = 3` or `(i₂, j₂) = (1, 1)`!
  have hi10 : i₁ = 0 := by omega
  have hj10 : j₁ = 0 := by omega
  subst hi10; subst hj10
  -- Subcase A: `i₂ + j₂ = 3` → at `(i₂, j₂)`, remaining sum is `R = 0`.
  by_cases hsum3 : i₂ + j₂ = 3
  · by_cases hall0 : ∀ r : Fin n, r ≠ u → r ≠ v → L r = 0
    · exact hall_L0_case hall0 0 i₂ 0 j₂ hi hj
    · push Not at hall0
      obtain ⟨r₀, hru, hrv, hLr₀⟩ := hall0
      have hM22 : M i₂ j₂ = 0 := Finset.sum_eq_zero fun x hx => by
        split_ifs with hxy
        · have hr_mem : r₀ ∈ (Finset.univ.erase u).erase v :=
            Finset.mem_erase.mpr ⟨hrv, Finset.mem_erase.mpr ⟨hru, Finset.mem_univ r₀⟩⟩
          have hxr_le : x r₀ ≤ ∑ s ∈ (Finset.univ.erase u).erase v, x s :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr_mem
          have hrem := hrem_sum x hx
          have hxr0 : x r₀ = 0 := by omega
          have hw0 : intervalWeight (L r₀) (U r₀) (x r₀) = 0 := by
            unfold intervalWeight; rw [hxr0]; simp [hLr₀]
          rw [Finset.prod_eq_zero (Finset.mem_univ r₀) hw0, mul_zero]
        · rfl
      rw [hM22, mul_zero]
      exact mul_nonneg (hMnn 0 j₂) (hMnn i₂ 0)
  -- Subcase B: `(i₂, j₂) = (1, 1)` → at `(1, 1)`, remaining sum is `R = 1`.
  have hi21 : i₂ = 1 := by omega
  have hj21 : j₂ = 1 := by omega
  subst hi21; subst hj21
  let S_rem : Finset (Fin n) := (Finset.univ.erase u).erase v
  -- Split on `∑ r ∈ S_rem, L r`: either `> 1`, `= 1`, or `= 0`!
  by_cases hLsum_gt : 1 < ∑ r ∈ S_rem, L r
  · -- `∑_{r ∈ S_rem} L r > 1` → `M 1 1 = 0`!
    have hM11 : M 1 1 = 0 := Finset.sum_eq_zero fun x hx => by
      split_ifs with hxy
      · have hrem := hrem_sum x hx
        change x u + x v + ∑ r ∈ S_rem, x r = 3 at hrem
        have hnot_all : ¬ (∀ r ∈ S_rem, L r ≤ x r) := by
          intro hall
          have hle := Finset.sum_le_sum hall
          change ∑ r ∈ S_rem, L r ≤ ∑ r ∈ S_rem, x r at hle
          omega
        push Not at hnot_all
        obtain ⟨r₀, hr₀, hlt⟩ := hnot_all
        have hw0 : intervalWeight (L r₀) (U r₀) (x r₀) = 0 := by
          unfold intervalWeight
          have hnot : ¬ (L r₀ ≤ x r₀ ∧ x r₀ ≤ U r₀) := by omega
          simp [hnot]
        rw [Finset.prod_eq_zero (Finset.mem_univ r₀) hw0, mul_zero]
      · rfl
    rw [hM11, mul_zero]
    exact mul_nonneg (hMnn 0 1) (hMnn 1 0)
  · by_cases hLsum_eq1 : ∑ r ∈ S_rem, L r = 1
    · -- Unique `r* ∈ S_rem` with `L r* = 1`, and ALL other `r ∈ S_rem \ {r*}` have `L r = 0`!
      have hex : ∃ r₀ ∈ S_rem, 0 < L r₀ := by
        by_contra hall; push Not at hall
        have h0 : ∑ r ∈ S_rem, L r = 0 := Finset.sum_eq_zero fun r hr => Nat.eq_zero_of_le_zero (hall r hr)
        omega
      obtain ⟨r₀, hr₀_mem, hLr₀_pos⟩ := hex
      have hLr₀_le : L r₀ ≤ ∑ r ∈ S_rem, L r :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr₀_mem
      have hLr₀_eq1 : L r₀ = 1 := by omega
      have hL_other : ∀ r ∈ S_rem, r ≠ r₀ → L r = 0 := by
        intro r hr hne
        have hsplit := Finset.add_sum_erase S_rem L hr₀_mem
        have hrest0 : ∑ s ∈ S_rem.erase r₀, L s = 0 := by omega
        have hle := Finset.single_le_sum (f := L) (fun _ _ => Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hne, hr⟩)
        omega
      -- Replace every `r ∈ S_rem \ {r₀}` with `U r ≥ 2` by constant `1`!
      -- On the support (`x r₀ ≥ L r₀ = 1`), EVERY `r ∈ S_rem \ {r₀}` automatically has `x r ≤ 2`,
      -- so replacing `intervalWeight 0 (U r)` (for `U r ≥ 2`) by `1` does NOT change `M` AT ALL!
      let w' : Fin n → ℕ → ℝ := fun r =>
        if r = u ∨ r = v ∨ r = r₀ then intervalWeight (L r) (U r)
        else if 2 ≤ U r then fun _ => 1
        else intervalWeight 0 (U r)
      have hw'_pf2 : ∀ r, IsPF2Seq (w' r) := fun r => by
        dsimp only [w']; split_ifs
        · exact isPF2Seq_interval (L r) (U r)
        · exact ⟨fun _ => zero_le_one, fun _ _ _ _ => by ring_nf; exact le_rfl⟩
        · exact isPF2Seq_interval 0 (U r)
      have hw'_ps : ∀ r, r ≠ u → r ≠ v → r ∉ ({r₀} : Finset (Fin n)) → IsPSMult 3 (w' r) := by
        intro r hru hrv hnr₀
        simp only [Finset.mem_singleton] at hnr₀
        dsimp only [w']
        have hnot : ¬ (r = u ∨ r = v ∨ r = r₀) := by tauto
        simp only [hnot, ↓reduceIte]
        split_ifs with hU2
        · exact isPSMult_one 3
        · exact isPSMult_deg3_of_L0_ne2 (U r) (by omega)
      have hrr' := pf2TiltRR2_one 3 n T hRS hnn u v huv w' hw'_pf2
        ⟨{r₀}, by simp, hw'_ps⟩
      have hM_eq' : ∀ i j, M i j = ∑ x ∈ validCounts 3 n,
          if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w' r (x r) else 0 := by
        intro i j
        refine Finset.sum_congr rfl fun x hx => ?_
        split_ifs
        · congr 1
          by_cases hxr₀ : L r₀ ≤ x r₀ ∧ x r₀ ≤ U r₀
          · refine Finset.prod_congr rfl fun r _ => ?_
            dsimp only [w']
            by_cases hspec : r = u ∨ r = v ∨ r = r₀
            · simp [hspec]
            · push Not at hspec
              have hnot : ¬ (r = u ∨ r = v ∨ r = r₀) := by tauto
              simp only [hnot, ↓reduceIte]
              have hr_mem : r ∈ S_rem :=
                Finset.mem_erase.mpr ⟨hspec.2.1, Finset.mem_erase.mpr ⟨hspec.1, Finset.mem_univ r⟩⟩
              rw [hL_other r hr_mem hspec.2.2]
              split_ifs with hU2
              · have hrem := hrem_sum x hx
                change x u + x v + ∑ s ∈ S_rem, x s = 3 at hrem
                have hpair : x r₀ + x r ≤ ∑ s ∈ S_rem, x s := by
                  have hsub : ({r₀, r} : Finset (Fin n)) ⊆ S_rem := by
                    intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                    rcases hs with rfl | rfl; exact hr₀_mem; exact hr_mem
                  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := x) hsub (fun _ _ _ => Nat.zero_le _)
                  rwa [Finset.sum_pair (Ne.symm hspec.2.2)] at hle
                have hxr2 : x r ≤ 2 := by omega
                unfold intervalWeight; simp [show 0 ≤ x r ∧ x r ≤ U r by omega]
              · rfl
          · -- `x r₀` violates `[L r₀, U r₀]`, so BOTH products vanish at `r₀`!
            have hw0 : intervalWeight (L r₀) (U r₀) (x r₀) = 0 := by
              unfold intervalWeight; simp [hxr₀]
            have hw0' : w' r₀ (x r₀) = 0 := by simp [w', hw0]
            rw [Finset.prod_eq_zero (Finset.mem_univ r₀) hw0,
                Finset.prod_eq_zero (Finset.mem_univ r₀) hw0']
        · rfl
      rw [hM_eq' 0 0, hM_eq' 1 1, hM_eq' 0 1, hM_eq' 1 0]
      exact hrr' 0 1 0 1 (by omega) (by omega)
    · -- `∑_{r ∈ S_rem} L r = 0` → `∀ r ∉ {u, v}, L r = 0` → `hall_L0_case`!
      have hall0 : ∀ r : Fin n, r ≠ u → r ≠ v → L r = 0 := fun r hru hrv => by
        have hr_mem : r ∈ S_rem :=
          Finset.mem_erase.mpr ⟨hrv, Finset.mem_erase.mpr ⟨hru, Finset.mem_univ r⟩⟩
        have hle := Finset.single_le_sum (f := L) (fun _ _ => Nat.zero_le _) hr_mem
        omega
      exact hall_L0_case hall0 0 1 0 1 (by omega) (by omega)

/-- **Tensor-Level `IntervalRR2` for Degree 3, ALL `n`**:
Every nonnegative `RealStable` degree-3 symmetric tensor on ANY number of variables `n`
satisfies `IntervalRR2 3 n`. -/
theorem tensor_deg3_all_n_intervalRR2 {n : ℕ}
    (T : SymTensor 3 n) (hRS : RealStable T) (hnn : ∀ a, 0 ≤ T.coeff a) :
    IntervalRR2 3 n (tensorCountLaw T) :=
  ⟨fun x _ => Finset.sum_nonneg fun a _ => by split_ifs; exact hnn a; exact le_rfl,
   fun L U u v huv => tensor_deg3_all_n_interval_rr2 T hRS hnn u v huv L U⟩

/-- **Instance Upgrade (All `n`-Block Degree-3 Homogeneous Strongly Rayleigh Measures)**:
Upgrades PR #207 / #209's `srBlockLaw_deg3_4block_intervalRR2` from `n = 4` to **ALL `n : ℕ`**! -/
theorem srBlockLaw_deg3_all_n_intervalRR2 {N n : ℕ}
    (μ : Finset (Fin N) → ℝ) (hSR : IsHomogeneousSR 3 μ) (block : Fin N → Fin n) :
    IntervalRR2 3 n (srBlockLaw 3 μ ∅ (fun _ => 1) block) := by
  obtain ⟨T, hRS, hnn, hlaw⟩ := srBlockLaw_tensor_encoding (d := 3) μ hSR block
  have hT := tensor_deg3_all_n_intervalRR2 T hRS hnn
  have hfac : (0 : ℝ) < (Nat.factorial 3 : ℝ) := by positivity
  have hsmul := hT.smul (inv_nonneg.mpr (le_of_lt hfac))
  have heq : (fun x => (Nat.factorial 3 : ℝ)⁻¹ * tensorCountLaw T x) =
      srBlockLaw 3 μ ∅ (fun _ => 1) block := by
    funext x; rw [hlaw x, inv_mul_cancel_left₀ (ne_of_gt hfac)]
  rwa [heq] at hsmul

/-- **Unconditional All-`n`-Block Simultaneous Arbitrary-Interval Full CNA for Degree-3
Homogeneous Strongly Rayleigh Measures**:
Plugs `srBlockLaw_deg3_all_n_intervalRR2` directly into `negCovCounts_of_intervalRR2` (PR #209)! -/
theorem stronglyRayleigh_deg3_all_n_simultaneous_interval_cna {N n : ℕ}
    (μ : Finset (Fin N) → ℝ) (hSR : IsHomogeneousSR 3 μ) (block : Fin N → Fin n)
    (L U : Fin n → ℕ) (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts 3 (fun x =>
      srBlockLaw 3 μ ∅ (fun _ => 1) block x * ∏ r : Fin n, intervalWeight (L r) (U r) (x r)) f g :=
  negCovCounts_of_intervalRR2 (srBlockLaw_deg3_all_n_intervalRR2 μ hSR block) L U I J hIJ f g hf hg

end IntervalUrns.StronglyRayleighDeg3AllN
