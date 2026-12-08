import research.IntervalUrns.DetAllDegLowerCutoff
import research.IntervalUrns.StronglyRayleighMultiInterval
import research.IntervalUrns.StronglyRayleighAllKBoxes
import research.IntervalUrns.IntervalRR2

/-!
# All-Degree ($d \ge 2$) Two-Background-Block General-$\mathrm{PF}_2$ $\mathrm{RR}_2$ Minor & Goldman's Theorem 3

This module proves an **all-degree (`d ≥ 2`), non-commuting, two-background-block (`n = 4`, `k = 2`),
arbitrary-`PF₂`-weight** `(0, 0) < (1, 1)` `RR₂` minor theorem for every `d × d` PSD determinantal
polynomial `det(∑ j : Fin 4, z_j • (X j)ᵀ * X j)` — resolving **Goldman's Theorem 3**
(`[1, d] × [1, d]` and every simultaneous arbitrary-width box `[L₂, U₂] × [L₃, U₃]`) for **all
degrees `d ≥ 2`** with **zero commutativity assumptions**, and completing **full `PF2RR2` + full
simultaneous general-`PF₂` negative association** for all degree-3, 4-block determinantal measures!

## Proof Architecture (Simultaneous Diagonalization + Exact Lagrange–Cauchy–Binet SOS Identity)

1. **Self-Contained `PF₂` Correlation & Independent-Balls Inequality (`independent_balls_gg_ge_Zh`)**:
   For any `p : Fin d → ℝ` (`0 ≤ p k`), any `PF₂` weights `w₂, w₃ : ℕ → ℝ`, and any `i ≠ j`, let
   `Z = Λ_W(∏_k (z₂ + p_k z₃))`, `g_i = Λ_W(∏_{k ≠ i} (z₂ + p_k z₃))`,
   `h_{ij} = Λ_W(∏_{k ∉ {i, j}} (z₂ + p_k z₃))`. Expanding by the remaining factors `c_r`
   (which form a `PF₂` sequence by induction on `d - 2`),
   `g_i * g_j - Z * h_{ij}` splits into three nonnegative `PF₂` correlation/cross minors via
   a 10-line Cauchy–Binet double sum, giving `Z * h_{ij} ≤ g_i * g_j`.
2. **Exact Lagrange / Cauchy–Binet Sum-of-Squares Identity (`lagrange_sos_identity`)**:
   For any `g : Fin d → ℝ`, symmetric `h : Fin d → Fin d → ℝ`, `Z : ℝ`, and `x, y : Fin d → ℝ`:
   `(∑ i, g i * x i ^ 2) * (∑ j, g j * y j ^ 2) - Z * ∑ i ≠ j, h i j * (x i ^ 2 * y j ^ 2 - x i * x j * y i * y j)`
   `= (∑ i, g i * x i * y i) ^ 2 + (1 / 2) * ∑ i ≠ j, (g i * g j - Z * h i j) * (x i * y j - x j * y i) ^ 2 ≥ 0`.
   Summing over the rows `x_r` of `X_u` and `y_s` of `X_v` immediately proves
   `M(0, 0) * M(1, 1) ≤ M(1, 0) * M(0, 1)` whenever `A₂ = I_d` and `A₃ = diag(p)`.
3. **Simultaneous Congruence Diagonalization + Perturbation Limit (`det_4block_allDeg_pf2_minor0011`)**:
   Perturbing `X r₀ ↦ X r₀ + ε • 1` (avoiding the finitely many eigenvalues), congruence by
   `Q = (Y r₀)⁻¹ * U` (using Mathlib's Spectral Theorem on `((Y r₀)⁻¹)ᵀ (Y r₁)ᵀ (Y r₁) (Y r₀)⁻¹`)
   simultaneously diagonalizes `A_{r₀} ↦ I_d` and `A_{r₁} ↦ diag(p)` (`p_k ≥ 0`), scaling every
   coefficient by `Q.det ^ 2 > 0`. Sending `ε → 0⁺` removes the nonsingularity assumption.
4. **Immediate Corollaries**:
   - `goldman_thm3_allDeg`: All-degree `d ≥ 2`, non-commuting 4-block simultaneous arbitrary-interval
     `[L₂, U₂] × [L₃, U₃]` (including `[1, d] × [1, d]`) `(0, 0) < (1, 1)` minor.
   - `det3_4block_pf2RR2` & `det3_4block_pf2_cna`: Full `PF2RR2 3 4` and full simultaneous
     general-`PF₂` negative association (`negCovCounts 3`) for every degree-3, 4-block
     determinantal measure (closing the `d = 3, n = 4` general non-indicator `PF₂` open target!).
-/

open scoped BigOperators Matrix
open Filter Topology
open IntervalUrns IntervalUrns.Conjectures IntervalUrns.CoupConjectures
open IntervalUrns.BoldAdvances BrandenHuhULC
open IntervalUrns.DetDeg3IntervalCNA IntervalUrns.DetAllDegLowerCutoff
open IntervalUrns.StronglyRayleighIntervalReport IntervalUrns.StronglyRayleighMultiInterval

namespace IntervalUrns.DetAllDegTwoBlockPF2

/-! ### Part 1: Self-Contained `PF₂` Algebra & Independent-Balls `Z * h_{ij} ≤ g_i * g_j` -/

/-- Pointwise product of two `PF₂` sequences is `PF₂`. -/
lemma isPF2Seq_mul {u v : ℕ → ℝ} (hu : IsPF2Seq u) (hv : IsPF2Seq v) :
    IsPF2Seq (fun k => u k * v k) := by
  refine ⟨fun k => mul_nonneg (hu.1 k) (hv.1 k), fun i j m hij => ?_⟩
  have h1 := hu.2 i j m hij
  have h2 := hv.2 i j m hij
  calc (u i * v i) * (u (j + m) * v (j + m))
      = (u i * u (j + m)) * (v i * v (j + m)) := by ring
    _ ≤ (u (i + m) * u j) * (v (i + m) * v j) :=
        mul_le_mul h1 h2 (mul_nonneg (hv.1 i) (hv.1 (j + m))) (mul_nonneg (hu.1 (i + m)) (hu.1 j))
    _ = (u (i + m) * v (i + m)) * (u j * v j) := by ring

/-- Reversal of a `PF₂` sequence supported on `[0, N]` is `PF₂`. -/
lemma isPF2Seq_rev (N : ℕ) {w : ℕ → ℝ} (hw : IsPF2Seq w) :
    IsPF2Seq (fun k => if k ≤ N then w (N - k) else 0) := by
  refine ⟨fun k => by dsimp only; split_ifs; exact hw.1 _; exact le_rfl, fun i j m hij => ?_⟩
  dsimp only
  by_cases hjm : j + m ≤ N
  · have hi : i ≤ N := by omega
    have him : i + m ≤ N := by omega
    have hj : j ≤ N := by omega
    simp only [hi, him, hj, hjm, ↓reduceIte]
    have h := hw.2 (N - (j + m)) (N - (i + m)) m (by omega)
    have h1 : N - (i + m) + m = N - i := by omega
    have h2 : N - (j + m) + m = N - j := by omega
    rw [h1, h2] at h
    linarith
  · simp only [hjm, ↓reduceIte, mul_zero]
    exact mul_nonneg (by split_ifs; exact hw.1 _; exact le_rfl)
      (by split_ifs; exact hw.1 _; exact le_rfl)

/-- Convolution of a `PF₂` sequence `c` with a 2-point nonnegative kernel `(1, p)` is `PF₂`. -/
lemma isPF2Seq_step {c : ℕ → ℝ} (hc : IsPF2Seq c) {p : ℝ} (hp : 0 ≤ p) :
    IsPF2Seq (fun k => c k + p * (if k = 0 then 0 else c (k - 1))) := by
  let f : ℕ → ℝ := fun k => c k + p * (if k = 0 then 0 else c (k - 1))
  have hf_nn : ∀ k, 0 ≤ f k := fun k =>
    add_nonneg (hc.1 k) (mul_nonneg hp (by split_ifs; exact le_rfl; exact hc.1 _))
  refine ⟨hf_nn, fun i j m hij => ?_⟩
  change f i * f (j + m) ≤ f (i + m) * f j
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
  · simp only [add_zero]; exact le_rfl
  have hdiff : f (i + m) * f j - f i * f (j + m) =
      (c (i + m) * c j - c i * c (j + m)) +
      p ^ 2 * ((if i + m = 0 then 0 else c (i + m - 1)) * (if j = 0 then 0 else c (j - 1)) -
               (if i = 0 then 0 else c (i - 1)) * (if j + m = 0 then 0 else c (j + m - 1))) +
      p * ((c (i + m) * (if j = 0 then 0 else c (j - 1)) - c i * (if j + m = 0 then 0 else c (j + m - 1))) +
           ((if i + m = 0 then 0 else c (i + m - 1)) * c j - (if i = 0 then 0 else c (i - 1)) * c (j + m))) := by
    dsimp only [f]; ring
  suffices h0 : 0 ≤ f (i + m) * f j - f i * f (j + m) by linarith
  rw [hdiff]
  have hterm1 : 0 ≤ c (i + m) * c j - c i * c (j + m) := sub_nonneg.mpr (hc.2 i j m hij)
  have hterm2 : 0 ≤ (if i + m = 0 then 0 else c (i + m - 1)) * (if j = 0 then 0 else c (j - 1)) -
      (if i = 0 then 0 else c (i - 1)) * (if j + m = 0 then 0 else c (j + m - 1)) := by
    by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte, zero_mul, sub_zero]
      exact mul_nonneg (by split_ifs; exact le_rfl; exact hc.1 _)
        (by split_ifs; exact le_rfl; exact hc.1 _)
    · have hj0 : j ≠ 0 := by omega
      have him0 : i + m ≠ 0 := by omega
      have hjm0 : j + m ≠ 0 := by omega
      simp only [hi0, hj0, him0, hjm0, ↓reduceIte]
      have h := hc.2 (i - 1) (j - 1) m (by omega)
      have h1 : i - 1 + m = i + m - 1 := by omega
      have h2 : j - 1 + m = j + m - 1 := by omega
      rw [h1, h2] at h
      linarith
  have hterm3 : 0 ≤ (c (i + m) * (if j = 0 then 0 else c (j - 1)) -
        c i * (if j + m = 0 then 0 else c (j + m - 1))) +
      ((if i + m = 0 then 0 else c (i + m - 1)) * c j -
        (if i = 0 then 0 else c (i - 1)) * c (j + m)) := by
    have him0 : i + m ≠ 0 := by omega
    have hjm0 : j + m ≠ 0 := by omega
    simp only [him0, hjm0, ↓reduceIte]
    by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte, zero_mul, sub_zero]
      have h1 : c 0 * c (j + m - 1) ≤ c (0 + m - 1) * c j := by
        have h := hc.2 0 j (m - 1) (by omega)
        have ha : 0 + (m - 1) = 0 + m - 1 := by omega
        have hb : j + (m - 1) = j + m - 1 := by omega
        rw [ha, hb] at h; exact h
      have h2 : 0 ≤ c (0 + m) * (if j = 0 then 0 else c (j - 1)) :=
        mul_nonneg (hc.1 _) (by split_ifs; exact le_rfl; exact hc.1 _)
      linarith
    · have hj0 : j ≠ 0 := by omega
      simp only [hi0, hj0, ↓reduceIte]
      have h1 : c i * c (j + m - 1) ≤ c (i + m - 1) * c j := by
        have h := hc.2 i j (m - 1) hij
        have ha : i + (m - 1) = i + m - 1 := by omega
        have hb : j + (m - 1) = j + m - 1 := by omega
        rw [ha, hb] at h; exact h
      have h2 : c (i - 1) * c (j + m) ≤ c (i + m) * c (j - 1) := by
        have h := hc.2 (i - 1) (j - 1) (m + 1) (by omega)
        have ha : i - 1 + (m + 1) = i + m := by omega
        have hb : j - 1 + (m + 1) = j + m := by omega
        rw [ha, hb] at h; exact h
      linarith
  exact add_nonneg (add_nonneg hterm1 (mul_nonneg (sq_nonneg p) hterm2)) (mul_nonneg hp hterm3)

/-- Elementary symmetric sum `elemSymm S p r = ∑_{A ⊆ S, |A| = r} ∏_{k ∈ A} p k`. -/
def elemSymm {d : ℕ} (S : Finset (Fin d)) (p : Fin d → ℝ) (r : ℕ) : ℝ :=
  ∑ A ∈ S.powersetCard r, ∏ k ∈ A, p k

lemma elemSymm_empty {d : ℕ} (p : Fin d → ℝ) (r : ℕ) :
    elemSymm (∅ : Finset (Fin d)) p r = if r = 0 then 1 else 0 := by
  unfold elemSymm
  cases r with
  | zero => simp
  | succ r => rw [Finset.powersetCard_eq_empty.mpr (by simp)]; simp

lemma elemSymm_insert {d : ℕ} {S : Finset (Fin d)} {k : Fin d} (hk : k ∉ S) (p : Fin d → ℝ) (r : ℕ) :
    elemSymm (insert k S) p r =
      elemSymm S p r + p k * (if r = 0 then 0 else elemSymm S p (r - 1)) := by
  unfold elemSymm
  cases r with
  | zero => simp
  | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Finset.powersetCard_succ_insert hk, Finset.sum_union]
      · congr 1
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun A hA => ?_
          have hkA : k ∉ A := fun h => hk ((Finset.mem_powersetCard.mp hA).1 h)
          rw [Finset.prod_insert hkA]
        · intro A₁ hA₁ A₂ hA₂ heq
          have hk1 : k ∉ A₁ := fun h => hk ((Finset.mem_powersetCard.mp hA₁).1 h)
          have hk2 : k ∉ A₂ := fun h => hk ((Finset.mem_powersetCard.mp hA₂).1 h)
          have := congrArg (fun s => s.erase k) heq
          simpa [Finset.erase_insert hk1, Finset.erase_insert hk2] using this
      · rw [Finset.disjoint_left]
        intro A hA1 hA2
        obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hA2
        exact hk ((Finset.mem_powersetCard.mp hA1).1 (Finset.mem_insert_self k B))

lemma elemSymm_eq_zero_of_gt {d : ℕ} (S : Finset (Fin d)) (p : Fin d → ℝ) {r : ℕ} (hr : S.card < r) :
    elemSymm S p r = 0 := by
  unfold elemSymm
  rw [Finset.powersetCard_eq_empty.mpr hr, Finset.sum_empty]

lemma elemSymm_isPF2Seq {d : ℕ} (S : Finset (Fin d)) {p : Fin d → ℝ} (hp : ∀ k, 0 ≤ p k) :
    IsPF2Seq (elemSymm S p) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have h : elemSymm (∅ : Finset (Fin d)) p = fun r => if r = 0 then 1 else 0 :=
        funext (elemSymm_empty p)
      rw [h]
      refine ⟨fun r => by dsimp only; split_ifs <;> norm_num, fun i j m hij => ?_⟩
      dsimp only
      split_ifs <;> norm_num <;> omega
  | insert a S ha ih =>
      have h : elemSymm (insert a S) p =
          fun r => elemSymm S p r + p a * (if r = 0 then 0 else elemSymm S p (r - 1)) :=
        funext (elemSymm_insert ha p)
      rw [h]
      exact isPF2Seq_step ih (hp a)

/-- **Self-Contained 10-line Cauchy–Binet `PF₂` Correlation Inequality**:
For any `PF₂` sequences `u, w` and any `N : ℕ` with `∀ r > N, u r = 0`,
`(∑ r ∈ range (N + 1), u r * w (r + 2)) * (∑ r ∈ range (N + 1), u r * w r) ≤ (∑ r ∈ range (N + 1), u r * w (r + 1)) ^ 2`. -/
lemma pf2_corr_sq_ge (N : ℕ) {u w : ℕ → ℝ} (hu : IsPF2Seq u) (hw : IsPF2Seq w)
    (hsupp : ∀ r, N < r → u r = 0) :
    (∑ r ∈ Finset.range (N + 1), u r * w (r + 2)) * (∑ r ∈ Finset.range (N + 1), u r * w r) ≤
      (∑ r ∈ Finset.range (N + 1), u r * w (r + 1)) ^ 2 := by
  let u' : ℕ → ℝ := fun s => if s = 0 then 0 else u (s - 1)
  have hsum1 : ∑ s ∈ Finset.range (N + 2), u' s * w s =
      ∑ r ∈ Finset.range (N + 1), u r * w (r + 1) := by
    rw [Finset.sum_range_succ']; simp [u']
  have hsum2 : ∑ s ∈ Finset.range (N + 2), u' s * w (s + 1) =
      ∑ r ∈ Finset.range (N + 1), u r * w (r + 2) := by
    rw [Finset.sum_range_succ']; simp [u']
  have hsum0 : ∑ r ∈ Finset.range (N + 2), u r * w r =
      ∑ r ∈ Finset.range (N + 1), u r * w r := by
    rw [Finset.sum_range_succ, hsupp (N + 1) (by omega), zero_mul, add_zero]
  have hsum1' : ∑ r ∈ Finset.range (N + 2), u r * w (r + 1) =
      ∑ r ∈ Finset.range (N + 1), u r * w (r + 1) := by
    rw [Finset.sum_range_succ, hsupp (N + 1) (by omega), zero_mul, add_zero]
  have hid : 2 * ((∑ r ∈ Finset.range (N + 2), u r * w (r + 1)) * (∑ s ∈ Finset.range (N + 2), u' s * w s) -
      (∑ s ∈ Finset.range (N + 2), u' s * w (s + 1)) * (∑ r ∈ Finset.range (N + 2), u r * w r)) =
      ∑ r ∈ Finset.range (N + 2), ∑ s ∈ Finset.range (N + 2),
        (u r * u' s - u s * u' r) * (w (r + 1) * w s - w r * w (s + 1)) := by
    have hexp : ∀ r s, (u r * u' s - u s * u' r) * (w (r + 1) * w s - w r * w (s + 1)) =
        (u r * w (r + 1)) * (u' s * w s) + (u s * w (s + 1)) * (u' r * w r) -
        (u' s * w (s + 1)) * (u r * w r) - (u' r * w (r + 1)) * (u s * w s) := fun r s => by ring
    have hss : ∀ f g : ℕ → ℝ,
        ∑ r ∈ Finset.range (N + 2), ∑ s ∈ Finset.range (N + 2), f r * g s =
        (∑ r ∈ Finset.range (N + 2), f r) * (∑ s ∈ Finset.range (N + 2), g s) := fun f g => by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]
    have hss' : ∀ f g : ℕ → ℝ,
        ∑ r ∈ Finset.range (N + 2), ∑ s ∈ Finset.range (N + 2), f s * g r =
        (∑ s ∈ Finset.range (N + 2), f s) * (∑ r ∈ Finset.range (N + 2), g r) := fun f g => by
      rw [Finset.sum_comm]; exact hss f g
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, hss, hss']
    ring
  have hnn : 0 ≤ ∑ r ∈ Finset.range (N + 2), ∑ s ∈ Finset.range (N + 2),
      (u r * u' s - u s * u' r) * (w (r + 1) * w s - w r * w (s + 1)) := by
    refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => ?_
    rcases lt_trichotomy r s with hlt | rfl | hgt
    · have hs0 : s ≠ 0 := by omega
      have hf1 : 0 ≤ u r * u' s - u s * u' r := by
        by_cases hr0 : r = 0
        · simp only [u', hr0, hs0, ↓reduceIte, mul_zero, sub_zero]
          exact mul_nonneg (hu.1 0) (hu.1 (s - 1))
        · simp only [u', hr0, hs0, ↓reduceIte]
          have h := hu.2 (r - 1) (s - 1) 1 (by omega)
          have h1 : r - 1 + 1 = r := by omega
          have h2 : s - 1 + 1 = s := by omega
          rw [h1, h2] at h; linarith
      have hf2 : 0 ≤ w (r + 1) * w s - w r * w (s + 1) := by
        have h := hw.2 r s 1 (by omega); linarith
      exact mul_nonneg hf1 hf2
    · simp
    · have hr0 : r ≠ 0 := by omega
      have hf1 : u r * u' s - u s * u' r ≤ 0 := by
        by_cases hs0 : s = 0
        · simp only [u', hs0, hr0, ↓reduceIte, mul_zero, zero_sub, neg_nonpos]
          exact mul_nonneg (hu.1 0) (hu.1 (r - 1))
        · simp only [u', hs0, hr0, ↓reduceIte]
          have h := hu.2 (s - 1) (r - 1) 1 (by omega)
          have h1 : s - 1 + 1 = s := by omega
          have h2 : r - 1 + 1 = r := by omega
          rw [h1, h2] at h; linarith
      have hf2 : w (r + 1) * w s - w r * w (s + 1) ≤ 0 := by
        have h := hw.2 s r 1 (by omega); linarith
      exact mul_nonneg_of_nonpos_of_nonpos hf1 hf2
  rw [hsum0, hsum1, hsum1', hsum2] at hid
  nlinarith

/-- **Self-Contained 5-line `PF₂` Cross-Term Inequality**:
For any nonnegative `c` and any `PF₂` weights `w₂, w₃`,
`(∑ r ∈ range (m + 1), c r * w₂ (r + 1) * w₃ (m + 1 - r)) * (∑ r ∈ range (m + 1), c r * w₂ r * w₃ (m - r))`
`≤ (∑ r ∈ range (m + 1), c r * w₂ (r + 1) * w₃ (m - r)) * (∑ r ∈ range (m + 1), c r * w₂ r * w₃ (m + 1 - r))`. -/
lemma pf2_cross_ge (m : ℕ) {c w₂ w₃ : ℕ → ℝ} (hc : ∀ r, 0 ≤ c r)
    (hw₂ : IsPF2Seq w₂) (hw₃ : IsPF2Seq w₃) :
    (∑ r ∈ Finset.range (m + 1), c r * w₂ (r + 1) * w₃ (m + 1 - r)) *
      (∑ r ∈ Finset.range (m + 1), c r * w₂ r * w₃ (m - r)) ≤
    (∑ r ∈ Finset.range (m + 1), c r * w₂ (r + 1) * w₃ (m - r)) *
      (∑ r ∈ Finset.range (m + 1), c r * w₂ r * w₃ (m + 1 - r)) := by
  have hid : 2 * ((∑ r ∈ Finset.range (m + 1), c r * w₂ (r + 1) * w₃ (m - r)) *
        (∑ s ∈ Finset.range (m + 1), c s * w₂ s * w₃ (m + 1 - s)) -
      (∑ r ∈ Finset.range (m + 1), c r * w₂ (r + 1) * w₃ (m + 1 - r)) *
        (∑ s ∈ Finset.range (m + 1), c s * w₂ s * w₃ (m - s))) =
      ∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m + 1),
        c r * c s * (w₂ (r + 1) * w₂ s - w₂ r * w₂ (s + 1)) *
          (w₃ (m - r) * w₃ (m + 1 - s) - w₃ (m + 1 - r) * w₃ (m - s)) := by
    have hexp : ∀ r s, c r * c s * (w₂ (r + 1) * w₂ s - w₂ r * w₂ (s + 1)) *
        (w₃ (m - r) * w₃ (m + 1 - s) - w₃ (m + 1 - r) * w₃ (m - s)) =
        (c r * w₂ (r + 1) * w₃ (m - r)) * (c s * w₂ s * w₃ (m + 1 - s)) +
        (c s * w₂ (s + 1) * w₃ (m - s)) * (c r * w₂ r * w₃ (m + 1 - r)) -
        (c r * w₂ (r + 1) * w₃ (m + 1 - r)) * (c s * w₂ s * w₃ (m - s)) -
        (c s * w₂ (s + 1) * w₃ (m + 1 - s)) * (c r * w₂ r * w₃ (m - r)) := fun r s => by ring
    have hss : ∀ f g : ℕ → ℝ,
        ∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m + 1), f r * g s =
        (∑ r ∈ Finset.range (m + 1), f r) * (∑ s ∈ Finset.range (m + 1), g s) := fun f g => by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]
    have hss' : ∀ f g : ℕ → ℝ,
        ∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m + 1), f s * g r =
        (∑ s ∈ Finset.range (m + 1), f s) * (∑ r ∈ Finset.range (m + 1), g r) := fun f g => by
      rw [Finset.sum_comm]; exact hss f g
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, hss, hss']
    ring
  have hnn : 0 ≤ ∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m + 1),
      c r * c s * (w₂ (r + 1) * w₂ s - w₂ r * w₂ (s + 1)) *
        (w₃ (m - r) * w₃ (m + 1 - s) - w₃ (m + 1 - r) * w₃ (m - s)) := by
    refine Finset.sum_nonneg fun r hr => Finset.sum_nonneg fun s hs => ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [mul_assoc]
    refine mul_nonneg (mul_nonneg (hc r) (hc s)) ?_
    rcases lt_trichotomy r s with hlt | rfl | hgt
    · have hf1 : 0 ≤ w₂ (r + 1) * w₂ s - w₂ r * w₂ (s + 1) := by
        have := hw₂.2 r s 1 (by omega); linarith
      have hf2 : 0 ≤ w₃ (m - r) * w₃ (m + 1 - s) - w₃ (m + 1 - r) * w₃ (m - s) := by
        have h := hw₃.2 (m - s) (m - r) 1 (by omega)
        have h1 : m - s + 1 = m + 1 - s := by omega
        have h2 : m - r + 1 = m + 1 - r := by omega
        rw [h1, h2] at h; linarith
      exact mul_nonneg hf1 hf2
    · exact le_of_eq (by ring)
    · have hf1 : w₂ (r + 1) * w₂ s - w₂ r * w₂ (s + 1) ≤ 0 := by
        have := hw₂.2 s r 1 (by omega); linarith
      have hf2 : w₃ (m - r) * w₃ (m + 1 - s) - w₃ (m + 1 - r) * w₃ (m - s) ≤ 0 := by
        have h := hw₃.2 (m - r) (m - s) 1 (by omega)
        have h1 : m - r + 1 = m + 1 - r := by omega
        have h2 : m - s + 1 = m + 1 - s := by omega
        rw [h1, h2] at h; linarith
      exact mul_nonneg_of_nonpos_of_nonpos hf1 hf2
  linarith

/-- Weighted evaluation `Λ_W(∏_{k ∈ S} (z₂ + p k * z₃)) = ∑_{r = 0}^{|S|} elemSymm S p r * w₂ (|S| - r) * w₃ r`. -/
def ballWeight {d : ℕ} (S : Finset (Fin d)) (p : Fin d → ℝ) (w₂ w₃ : ℕ → ℝ) : ℝ :=
  ∑ r ∈ Finset.range (S.card + 1), elemSymm S p r * w₂ (S.card - r) * w₃ r

/-- **Independent-Balls Key Inequality (`independent_balls_gg_ge_Zh`)**:
For any `p : Fin d → ℝ` (`0 ≤ p k`), any `PF₂` weights `w₂, w₃`, and any `i ≠ j : Fin d`,
`ballWeight univ p w₂ w₃ * ballWeight ((univ.erase i).erase j) p w₂ w₃`
`≤ ballWeight (univ.erase i) p w₂ w₃ * ballWeight (univ.erase j) p w₂ w₃`. -/
lemma independent_balls_gg_ge_Zh {d : ℕ} (p : Fin d → ℝ) (hp : ∀ k, 0 ≤ p k)
    (w₂ w₃ : ℕ → ℝ) (hw₂ : IsPF2Seq w₂) (hw₃ : IsPF2Seq w₃)
    {i j : Fin d} (hij : i ≠ j) :
    ballWeight Finset.univ p w₂ w₃ * ballWeight ((Finset.univ.erase i).erase j) p w₂ w₃ ≤
      ballWeight (Finset.univ.erase i) p w₂ w₃ * ballWeight (Finset.univ.erase j) p w₂ w₃ := by
  let S : Finset (Fin d) := (Finset.univ.erase i).erase j
  let m : ℕ := S.card
  have hiS : i ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hjS : j ∉ S := fun h => (Finset.mem_erase.mp h).1 rfl
  have hUi : Finset.univ.erase i = insert j S := by
    ext k; simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_univ, and_true]
    by_cases hkj : k = j
    · subst hkj; simp [hij.symm]
    · simp [hkj]
  have hUj : Finset.univ.erase j = insert i S := by
    ext k; simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_univ, and_true]
    by_cases hki : k = i
    · subst hki; simp [hij]
    · simp [hki]
  have hU : (Finset.univ : Finset (Fin d)) = insert i (insert j S) := by
    rw [← hUi]; ext k; simp
  have hi_not_jS : i ∉ insert j S := by simp [hij, hiS]
  let c : ℕ → ℝ := elemSymm S p
  let A (a b : ℕ) : ℝ := ∑ r ∈ Finset.range (m + 1), c r * w₂ (m - r + a) * w₃ (r + b)
  have hH : ballWeight S p w₂ w₃ = A 0 0 := by
    simp only [ballWeight, A, c, m, add_zero]
  have hstep_wt : ∀ (T : Finset (Fin d)) (k : Fin d) (hk : k ∉ T),
      ballWeight (insert k T) p w₂ w₃ =
        ∑ r ∈ Finset.range (T.card + 1), elemSymm T p r *
          (w₂ (T.card + 1 - r) * w₃ r + p k * w₂ (T.card - r) * w₃ (r + 1)) := by
    intro T k hk
    unfold ballWeight
    rw [Finset.card_insert_of_notMem hk]
    simp_rw [elemSymm_insert hk p]
    have hsplit : (∑ r ∈ Finset.range (T.card + 1 + 1),
        (elemSymm T p r + p k * (if r = 0 then 0 else elemSymm T p (r - 1))) *
          w₂ (T.card + 1 - r) * w₃ r) =
      (∑ r ∈ Finset.range (T.card + 1 + 1), elemSymm T p r * w₂ (T.card + 1 - r) * w₃ r) +
      (∑ r ∈ Finset.range (T.card + 1 + 1),
        p k * (if r = 0 then 0 else elemSymm T p (r - 1)) * w₂ (T.card + 1 - r) * w₃ r) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hsplit]
    have hs1 : ∑ r ∈ Finset.range (T.card + 1 + 1), elemSymm T p r * w₂ (T.card + 1 - r) * w₃ r =
        ∑ r ∈ Finset.range (T.card + 1), elemSymm T p r * w₂ (T.card + 1 - r) * w₃ r := by
      rw [Finset.sum_range_succ, elemSymm_eq_zero_of_gt T p (by omega), zero_mul, zero_mul, add_zero]
    have hs2 : ∑ r ∈ Finset.range (T.card + 1 + 1),
        p k * (if r = 0 then 0 else elemSymm T p (r - 1)) * w₂ (T.card + 1 - r) * w₃ r =
        ∑ r ∈ Finset.range (T.card + 1), elemSymm T p r * (p k * w₂ (T.card - r) * w₃ (r + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, mul_zero, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsub : T.card + 1 - (r + 1) = T.card - r := by omega
      rw [hsub]; ring
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hgi : ballWeight (Finset.univ.erase i) p w₂ w₃ = A 1 0 + p j * A 0 1 := by
    rw [hUi, hstep_wt S j hjS]
    dsimp only [A, c, m]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrm : r ≤ S.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hsub : S.card + 1 - r = S.card - r + 1 := by omega
    rw [hsub]; ring
  have hgj : ballWeight (Finset.univ.erase j) p w₂ w₃ = A 1 0 + p i * A 0 1 := by
    rw [hUj, hstep_wt S i hiS]
    dsimp only [A, c, m]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrm : r ≤ S.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hsub : S.card + 1 - r = S.card - r + 1 := by omega
    rw [hsub]; ring
  have hZ : ballWeight Finset.univ p w₂ w₃ =
      A 2 0 + (p i + p j) * A 1 1 + p i * p j * A 0 2 := by
    rw [hU, hstep_wt (insert j S) i hi_not_jS, Finset.card_insert_of_notMem hjS]
    simp_rw [elemSymm_insert hjS p]
    have hsplit : (∑ r ∈ Finset.range (m + 1 + 1),
        (c r + p j * (if r = 0 then 0 else c (r - 1))) *
          (w₂ (m + 1 + 1 - r) * w₃ r + p i * w₂ (m + 1 - r) * w₃ (r + 1))) =
      (∑ r ∈ Finset.range (m + 1 + 1), c r * (w₂ (m + 2 - r) * w₃ r + p i * w₂ (m + 1 - r) * w₃ (r + 1))) +
      (∑ r ∈ Finset.range (m + 1 + 1),
        p j * (if r = 0 then 0 else c (r - 1)) * (w₂ (m + 2 - r) * w₃ r + p i * w₂ (m + 1 - r) * w₃ (r + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hsplit]
    have hs1 : (∑ r ∈ Finset.range (m + 1 + 1),
          c r * (w₂ (m + 2 - r) * w₃ r + p i * w₂ (m + 1 - r) * w₃ (r + 1))) =
        A 2 0 + p i * A 1 1 := by
      rw [Finset.sum_range_succ, show c (m + 1) = 0 from elemSymm_eq_zero_of_gt S p (by omega),
        zero_mul, add_zero]
      dsimp only [A, c, m]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrm : r ≤ S.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have h1 : S.card + 2 - r = S.card - r + 2 := by omega
      have h2 : S.card + 1 - r = S.card - r + 1 := by omega
      rw [h1, h2]; ring
    have hs2 : (∑ r ∈ Finset.range (m + 1 + 1),
          p j * (if r = 0 then 0 else c (r - 1)) * (w₂ (m + 2 - r) * w₃ r + p i * w₂ (m + 1 - r) * w₃ (r + 1))) =
        p j * A 1 1 + p i * p j * A 0 2 := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, mul_zero, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      dsimp only [A, c, m]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrm : r ≤ S.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have h1 : S.card + 2 - (r + 1) = S.card - r + 1 := by omega
      have h2 : S.card + 1 - (r + 1) = S.card - r := by omega
      rw [h1, h2]; ring
    rw [hs1, hs2]; ring
  rw [hH, hgi, hgj, hZ]
  have hc_pf2 : IsPF2Seq c := elemSymm_isPF2Seq S hp
  have hT1 : A 2 0 * A 0 0 ≤ A 1 0 ^ 2 := by
    let cRev : ℕ → ℝ := fun k => if k ≤ m then c (m - k) else 0
    let w₃Rev : ℕ → ℝ := fun k => if k ≤ m then w₃ (m - k) else 0
    let u : ℕ → ℝ := fun k => cRev k * w₃Rev k
    have hu_pf2 : IsPF2Seq u := isPF2Seq_mul (isPF2Seq_rev m hc_pf2) (isPF2Seq_rev m hw₃)
    have hu_supp : ∀ r, m < r → u r = 0 := fun r hr => by
      have hnot : ¬ (r ≤ m) := by omega
      simp [u, cRev, hnot]
    have hA_eq : ∀ a : ℕ, A a 0 = ∑ k ∈ Finset.range (m + 1), u k * w₂ (k + a) := fun a => by
      dsimp only [A]
      rw [← Finset.sum_range_reflect (fun k => u k * w₂ (k + a)) (m + 1)]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have h1 : m + 1 - 1 - r = m - r := by omega
      have h2 : m - r ≤ m := by omega
      have h3 : m - (m - r) = r := by omega
      simp only [h1, u, cRev, w₃Rev, h2, ↓reduceIte, h3, add_zero]
      ring
    rw [hA_eq 2, hA_eq 0, hA_eq 1]
    exact pf2_corr_sq_ge m hu_pf2 hw₂ hu_supp
  have hT2 : A 0 2 * A 0 0 ≤ A 0 1 ^ 2 := by
    let w₂Rev : ℕ → ℝ := fun r => if r ≤ m then w₂ (m - r) else 0
    let u : ℕ → ℝ := fun r => c r * w₂Rev r
    have hu_pf2 : IsPF2Seq u := isPF2Seq_mul hc_pf2 (isPF2Seq_rev m hw₂)
    have hu_supp : ∀ r, m < r → u r = 0 := fun r hr => by
      have hnot : ¬ (r ≤ m) := by omega
      simp [u, w₂Rev, hnot]
    have hA_eq : ∀ b : ℕ, A 0 b = ∑ r ∈ Finset.range (m + 1), u r * w₃ (r + b) := fun b => by
      dsimp only [A]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      simp only [u, w₂Rev, hrm, ↓reduceIte, add_zero]
    rw [hA_eq 2, hA_eq 0, hA_eq 1]
    exact pf2_corr_sq_ge m hu_pf2 hw₃ hu_supp
  have hT3 : A 1 1 * A 0 0 ≤ A 1 0 * A 0 1 := by
    let cRev : ℕ → ℝ := fun k => if k ≤ m then c (m - k) else 0
    have hcRev_nn : ∀ k, 0 ≤ cRev k := fun k => by
      dsimp only [cRev]; split_ifs; exact hc_pf2.1 _; exact le_rfl
    have hA_eq : ∀ a b : ℕ, A a b = ∑ k ∈ Finset.range (m + 1), cRev k * w₂ (k + a) * w₃ (m + b - k) := by
      intro a b; dsimp only [A]
      rw [← Finset.sum_range_reflect (fun k => cRev k * w₂ (k + a) * w₃ (m + b - k)) (m + 1)]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have h1 : m + 1 - 1 - r = m - r := by omega
      have h2 : m - r ≤ m := by omega
      have h3 : m - (m - r) = r := by omega
      have h4 : m + b - (m - r) = r + b := by omega
      simp only [h1, cRev, h2, ↓reduceIte, h3, h4]
    rw [hA_eq 1 1, hA_eq 0 0, hA_eq 1 0, hA_eq 0 1]
    simpa only [add_zero] using pf2_cross_ge m hcRev_nn hw₂ hw₃
  have hpi := hp i
  have hpj := hp j
  have h1 : 0 ≤ A 1 0 ^ 2 - A 2 0 * A 0 0 := sub_nonneg.mpr hT1
  have h2 : 0 ≤ A 0 1 ^ 2 - A 0 2 * A 0 0 := sub_nonneg.mpr hT2
  have h3 : 0 ≤ A 1 0 * A 0 1 - A 1 1 * A 0 0 := sub_nonneg.mpr hT3
  nlinarith [mul_nonneg (add_nonneg hpi hpj) h3, mul_nonneg (mul_nonneg hpi hpj) h2]

/-! ### Part 2: Exact Lagrange / Cauchy–Binet SOS Identity for Diagonalized 4-Block Determinants -/

/-- **Exact Lagrange / Cauchy–Binet Sum-of-Squares Identity**. -/
lemma lagrange_sos_identity {d : ℕ} (g : Fin d → ℝ) (h : Fin d → Fin d → ℝ)
    (hsym : ∀ i j, h i j = h j i) (Z : ℝ) (x y : Fin d → ℝ) :
    (∑ i : Fin d, g i * x i ^ 2) * (∑ j : Fin d, g j * y j ^ 2) -
      Z * (∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then h i j * (x i ^ 2 * y j ^ 2 - x i * x j * y i * y j) else 0) =
    (∑ i : Fin d, g i * x i * y i) ^ 2 +
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then (g i * g j - Z * h i j) * (x i * y j - x j * y i) ^ 2 else 0 := by
  have hsq : (∑ i : Fin d, g i * x i * y i) ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, (g i * x i * y i) * (g j * x j * y j) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  have hprod : (∑ i : Fin d, g i * x i ^ 2) * (∑ j : Fin d, g j * y j ^ 2) =
      ∑ i : Fin d, ∑ j : Fin d, (g i * x i ^ 2) * (g j * y j ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  have hsym_sum : (∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then h i j * (x i ^ 2 * y j ^ 2 - x i * x j * y i * y j) else 0) =
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then h i j * (x i * y j - x j * y i) ^ 2 else 0 := by
    have hswap : (∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then h i j * (x i ^ 2 * y j ^ 2 - x i * x j * y i * y j) else 0) =
        ∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then h i j * (x j ^ 2 * y i ^ 2 - x j * x i * y j * y i) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, Ne.symm hij, hsym j i]
    have hadd : 2 * (∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then h i j * (x i ^ 2 * y j ^ 2 - x i * x j * y i * y j) else 0) =
        ∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then h i j * (x i * y j - x j * y i) ^ 2 else 0 := by
      calc 2 * _ = (∑ i, ∑ j, if i ≠ j then h i j * (x i ^ 2 * y j ^ 2 - x i * x j * y i * y j) else 0) +
            (∑ i, ∑ j, if i ≠ j then h i j * (x j ^ 2 * y i ^ 2 - x j * x i * y j * y i) else 0) := by
            rw [← hswap]; ring
        _ = _ := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
    linarith
  have hlag_g : (∑ i : Fin d, g i * x i ^ 2) * (∑ j : Fin d, g j * y j ^ 2) -
        (∑ i : Fin d, g i * x i * y i) ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then g i * g j * (x i * y j - x j * y i) ^ 2 else 0 := by
    rw [hprod, hsq]
    have hdiff : (∑ i : Fin d, ∑ j : Fin d, (g i * x i ^ 2) * (g j * y j ^ 2)) -
          (∑ i : Fin d, ∑ j : Fin d, (g i * x i * y i) * (g j * x j * y j)) =
        ∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then g i * g j * (x i ^ 2 * y j ^ 2 - x i * x j * y i * y j) else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]; ring
    have hswap : (∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then g i * g j * (x i ^ 2 * y j ^ 2 - x i * x j * y i * y j) else 0) =
        ∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then g i * g j * (x j ^ 2 * y i ^ 2 - x j * x i * y j * y i) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, Ne.symm hij]; ring
    have h2 : 2 * (∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then g i * g j * (x i ^ 2 * y j ^ 2 - x i * x j * y i * y j) else 0) =
        ∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then g i * g j * (x i * y j - x j * y i) ^ 2 else 0 := by
      calc 2 * _ = (∑ i, ∑ j, if i ≠ j then g i * g j * (x i ^ 2 * y j ^ 2 - x i * x j * y i * y j) else 0) +
            (∑ i, ∑ j, if i ≠ j then g i * g j * (x j ^ 2 * y i ^ 2 - x j * x i * y j * y i) else 0) := by
            rw [← hswap]; ring
        _ = _ := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
    linarith
  rw [hsym_sum]
  have hcomb : (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then g i * g j * (x i * y j - x j * y i) ^ 2 else 0) -
      Z * ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then h i j * (x i * y j - x j * y i) ^ 2 else 0) =
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then (g i * g j - Z * h i j) * (x i * y j - x j * y i) ^ 2 else 0 := by
    have hpull : Z * ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then h i j * (x i * y j - x j * y i) ^ 2 else 0) =
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then Z * h i j * (x i * y j - x j * y i) ^ 2 else 0 := by
      rw [← mul_assoc, mul_comm Z, mul_assoc]; congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hpull, ← mul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  linarith

/-- **Summed Matrix Form**: For `A = X_uᵀ X_u`, `B = X_vᵀ X_v`, if `Z * h i j ≤ g i * g j` for all
`i ≠ j` (with `h` symmetric), then
`Z * (∑ i ≠ j, h i j * (A i i * B j j - A j i * B i j)) ≤ (∑ i, g i * A i i) * (∑ j, g j * B j j)`. -/
lemma det_diag_lagrange_psd {d : ℕ} (X_u X_v : Matrix (Fin d) (Fin d) ℝ)
    (g : Fin d → ℝ) (h : Fin d → Fin d → ℝ) (hsym : ∀ i j, h i j = h j i) (Z : ℝ)
    (hgg : ∀ i j, i ≠ j → Z * h i j ≤ g i * g j) :
    let A := X_u.transpose * X_u
    let B := X_v.transpose * X_v
    Z * (∑ i : Fin d, ∑ j : Fin d, if i ≠ j then h i j * (A i i * B j j - A j i * B i j) else 0) ≤
      (∑ i : Fin d, g i * A i i) * (∑ j : Fin d, g j * B j j) := by
  intro A B
  have hA : ∀ i j, A i j = ∑ r : Fin d, X_u r i * X_u r j := fun i j => by
    simp [A, Matrix.mul_apply, Matrix.transpose_apply]
  have hB : ∀ i j, B i j = ∑ s : Fin d, X_v s i * X_v s j := fun i j => by
    simp [B, Matrix.mul_apply, Matrix.transpose_apply]
  have hM10 : ∑ i : Fin d, g i * A i i = ∑ r : Fin d, ∑ i : Fin d, g i * (X_u r i) ^ 2 := by
    simp_rw [hA, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring
  have hM01 : ∑ j : Fin d, g j * B j j = ∑ s : Fin d, ∑ j : Fin d, g j * (X_v s j) ^ 2 := by
    simp_rw [hB, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => by ring
  have hM11 : (∑ i : Fin d, ∑ j : Fin d, if i ≠ j then h i j * (A i i * B j j - A j i * B i j) else 0) =
      ∑ r : Fin d, ∑ s : Fin d, ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then h i j * ((X_u r i) ^ 2 * (X_v s j) ^ 2 - X_u r i * X_u r j * X_v s i * X_v s j) else 0 := by
    have hterm : ∀ i j : Fin d,
        (if i ≠ j then h i j * (A i i * B j j - A j i * B i j) else 0) =
        ∑ r : Fin d, ∑ s : Fin d,
          if i ≠ j then h i j * ((X_u r i) ^ 2 * (X_v s j) ^ 2 - X_u r i * X_u r j * X_v s i * X_v s j) else 0 := by
      intro i j
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, hA, hB]
        rw [Finset.sum_mul, Finset.sum_mul]
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    simp_rw [hterm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hM10, hM01, hM11, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  have hid := lagrange_sos_identity g h hsym Z (X_u r) (X_v s)
  have hnn : 0 ≤ (∑ i : Fin d, g i * X_u r i * X_v s i) ^ 2 +
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then (g i * g j - Z * h i j) * (X_u r i * X_v s j - X_u r j * X_v s i) ^ 2 else 0 := by
    refine add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) ?_)
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split_ifs with hij
    · exact mul_nonneg (sub_nonneg.mpr (hgg i j hij)) (sq_nonneg _)
    · exact le_rfl
  linarith

/-! ### Part 3: Polynomial Coefficient Extraction for Diagonalized 4-Block Determinants -/

/-- Exact expansion of `∏ k ∈ S, (1 + p k * t)` in powers of `t`. -/
lemma prod_one_add_mul_eq_sum_elemSymm {d : ℕ} (S : Finset (Fin d)) (p : Fin d → ℝ) (t : ℝ) :
    (∏ k ∈ S, (1 + p k * t)) = ∑ r ∈ Finset.range (S.card + 1), elemSymm S p r * t ^ r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [elemSymm_empty]
  | insert a S ha ih =>
      rw [Finset.prod_insert ha, ih, Finset.card_insert_of_notMem ha]
      simp_rw [elemSymm_insert ha p]
      have h1 : (1 + p a * t) * (∑ r ∈ Finset.range (S.card + 1), elemSymm S p r * t ^ r) =
          (∑ r ∈ Finset.range (S.card + 1), elemSymm S p r * t ^ r) +
          (∑ r ∈ Finset.range (S.card + 1), p a * elemSymm S p r * t ^ (r + 1)) := by
        rw [add_mul, one_mul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun r _ => by ring
      rw [h1]
      have hr1 : ∑ r ∈ Finset.range (S.card + 1 + 1),
            (elemSymm S p r + p a * (if r = 0 then 0 else elemSymm S p (r - 1))) * t ^ r =
          (∑ r ∈ Finset.range (S.card + 1 + 1), elemSymm S p r * t ^ r) +
          (∑ r ∈ Finset.range (S.card + 1 + 1),
            p a * (if r = 0 then 0 else elemSymm S p (r - 1)) * t ^ r) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hr1]
      congr 1
      · conv_rhs => rw [Finset.sum_range_succ, elemSymm_eq_zero_of_gt S p (Nat.lt_succ_self S.card), zero_mul, add_zero]
      · conv_rhs =>
          rw [Finset.sum_range_succ']
          simp only [↓reduceIte, mul_zero, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]

/-- Univariate polynomial coefficient equality: if `∑ r ∈ range n, a r * t^r = ∑ r ∈ range n, b r * t^r`
for all `t : ℝ`, then `a r = b r` for all `r < n`. -/
private lemma coeff_eq_of_sum_pow_eq {n : ℕ} {a b : ℕ → ℝ}
    (h : ∀ t : ℝ, ∑ r ∈ Finset.range n, a r * t ^ r = ∑ r ∈ Finset.range n, b r * t ^ r)
    {r : ℕ} (hr : r < n) : a r = b r := by
  let P : Polynomial ℝ := ∑ k ∈ Finset.range n, Polynomial.C (a k) * Polynomial.X ^ k
  let Q : Polynomial ℝ := ∑ k ∈ Finset.range n, Polynomial.C (b k) * Polynomial.X ^ k
  have hPQ : P = Q := Polynomial.funext fun t => by
    change (Polynomial.evalRingHom t) P = (Polynomial.evalRingHom t) Q
    simp only [P, Q, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
    exact h t
  have hcoeff := congrArg (fun f : Polynomial ℝ => Polynomial.lcoeff ℝ r f) hPQ
  simp only [P, Q, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero] at hcoeff
  rw [Finset.sum_eq_single r, Finset.sum_eq_single r] at hcoeff
  · simpa using hcoeff
  · intro k _ hkr; simp [hkr.symm]
  · intro hmem; exact absurd (Finset.mem_range.mpr hr) hmem
  · intro k _ hkr; simp [hkr.symm]
  · intro hmem; exact absurd (Finset.mem_range.mpr hr) hmem

/-- Bivariate polynomial coefficient equality on `range (d + 1) × range (d + 1)`. -/
private lemma bivar_coeff_eq' {d : ℕ} {c c' : ℕ → ℕ → ℝ}
    (h : ∀ x y : ℝ,
      (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), c i j * x ^ i * y ^ j) =
      (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), c' i j * x ^ i * y ^ j))
    {i j : ℕ} (hi : i < d + 1) (hj : j < d + 1) : c i j = c' i j := by
  have hx : ∀ x : ℝ, (∑ i ∈ Finset.range (d + 1), c i j * x ^ i) =
      ∑ i ∈ Finset.range (d + 1), c' i j * x ^ i := fun x => by
    refine coeff_eq_of_sum_pow_eq (n := d + 1)
      (a := fun j => ∑ i ∈ Finset.range (d + 1), c i j * x ^ i)
      (b := fun j => ∑ i ∈ Finset.range (d + 1), c' i j * x ^ i) (fun y => ?_) hj
    have h1 : (∑ j ∈ Finset.range (d + 1), (∑ i ∈ Finset.range (d + 1), c i j * x ^ i) * y ^ j) =
        ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), c i j * x ^ i * y ^ j := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    have h2 : (∑ j ∈ Finset.range (d + 1), (∑ i ∈ Finset.range (d + 1), c' i j * x ^ i) * y ^ j) =
        ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), c' i j * x ^ i * y ^ j := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    rw [h1, h2, h x y]
  exact coeff_eq_of_sum_pow_eq (n := d + 1) hx hi

private lemma det_4block_diag_eval_poly {d : ℕ}
    (W : Fin 4 → Matrix (Fin d) (Fin d) ℝ)
    (u v r₀ r₁ : Fin 4) (huv : u ≠ v) (hru : r₀ ≠ u) (hrv : r₀ ≠ v)
    (hr₁u : r₁ ≠ u) (hr₁v : r₁ ≠ v) (hr₀₁ : r₀ ≠ r₁)
    (hWr₀ : (W r₀).transpose * W r₀ = 1)
    (p : Fin d → ℝ) (hWr₁ : (W r₁).transpose * W r₁ = Matrix.diagonal p)
    (t x y : ℝ) :
    (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
      (∑ c ∈ validCounts d 4,
        if c u = i ∧ c v = j then tensorCountLaw (detTensor d W) c * t ^ (c r₁) else 0) * x ^ i * y ^ j) =
    (x • ((W u).transpose * W u) + y • ((W v).transpose * W v) +
      Matrix.diagonal (fun k => 1 + p k * t)).det := by
  let z : Fin 4 → ℂ := fun k =>
    if k = u then (x : ℂ) else if k = v then (y : ℂ) else if k = r₀ then 1 else (t : ℂ)
  have hcard4 : ({u, v, r₀, r₁} : Finset (Fin 4)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_insert_of_notMem (by simp [huv, hru.symm, hr₁u.symm]),
        Finset.card_insert_of_notMem (by simp [hrv.symm, hr₁v.symm]),
        Finset.card_insert_of_notMem (by simp [hr₀₁]),
        Finset.card_singleton, Fintype.card_fin]
  have heval := evalC_detTensor d W z
  have hdetC : (∑ j : Fin 4, z j • (((W j).transpose * W j).map (Complex.ofReal : ℝ → ℂ))).det =
      ((x • ((W u).transpose * W u) + y • ((W v).transpose * W v) +
        Matrix.diagonal (fun k => 1 + p k * t)).det : ℂ) := by
    change _ = Complex.ofRealHom _
    rw [RingHom.map_det Complex.ofRealHom]
    congr 1
    have hsum4 : ∀ f : Fin 4 → Matrix (Fin d) (Fin d) ℂ,
        ∑ j : Fin 4, f j = f u + f v + f r₀ + f r₁ := fun f => by
      rw [← hcard4, Finset.sum_insert (by simp [huv, hru.symm, hr₁u.symm]),
          Finset.sum_insert (by simp [hrv.symm, hr₁v.symm]),
          Finset.sum_insert (by simp [hr₀₁]), Finset.sum_singleton]
      abel
    rw [hsum4]
    have hzu : z u = (x : ℂ) := by simp [z]
    have hzv : z v = (y : ℂ) := by simp [z, huv.symm]
    have hzr0 : z r₀ = 1 := by simp [z, hru, hrv]
    have hzr1 : z r₁ = (t : ℂ) := by simp [z, hr₁u, hr₁v, hr₀₁.symm]
    rw [hzu, hzv, hzr0, hzr1, hWr₀, hWr₁]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
      RingHom.mapMatrix_apply, Complex.ofRealHom_eq_coe, Matrix.one_apply, Matrix.diagonal_apply,
      Complex.ofReal_add, Complex.ofReal_mul]
    by_cases hab : a = b
    · subst hab; simp; ring
    · simp [hab]
  have hlhsC : evalC (detTensor d W) z =
      ((∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
        (∑ c ∈ validCounts d 4,
          if c u = i ∧ c v = j then tensorCountLaw (detTensor d W) c * t ^ (c r₁) else 0) * x ^ i * y ^ j : ℝ) : ℂ) := by
    have heval_counts : evalC (detTensor d W) z =
        ∑ c ∈ validCounts d 4, (tensorCountLaw (detTensor d W) c : ℂ) * ∏ k : Fin 4, (z k) ^ (c k) := by
      unfold evalC tensorCountLaw
      have hpush : ∀ c : Counts 4,
          ((∑ a : Fin d → Fin 4, if occupancy a = c then (detTensor d W).coeff a else 0 : ℝ) : ℂ) * ∏ k : Fin 4, (z k) ^ (c k) =
          ∑ a : Fin d → Fin 4, if occupancy a = c then ((detTensor d W).coeff a : ℂ) * ∏ k : Fin 4, (z k) ^ (c k) else 0 := by
        intro c; rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
      simp_rw [hpush]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (occupancy a)]
      · simp only [↓reduceIte]; congr 1
        have hpart : (Finset.univ : Finset (Fin d)) =
            Finset.univ.biUnion (fun k : Fin 4 => Finset.univ.filter (fun r => a r = k)) := by
          ext r; simp
        conv_lhs => rw [hpart]
        rw [Finset.prod_biUnion (fun k₁ _ k₂ _ hne => by
          dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro r hr1 hr2
          simp only [Finset.mem_filter] at hr1 hr2; exact hne (hr1.2.symm.trans hr2.2))]
        refine Finset.prod_congr rfl fun k _ => ?_
        have hconst : (∏ r ∈ Finset.univ.filter (fun r : Fin d => a r = k), z (a r)) =
            ∏ _r ∈ Finset.univ.filter (fun r : Fin d => a r = k), z k :=
          Finset.prod_congr rfl fun r hr => by simp only [Finset.mem_filter] at hr; rw [hr.2]
        rw [hconst, Finset.prod_const, occupancy]
      · intro c _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (occupancy_mem_validCounts a) h
    rw [heval_counts]
    have hprod_z : ∀ c : Counts 4,
        (∏ k : Fin 4, (z k) ^ (c k)) = ((t ^ (c r₁) * x ^ (c u) * y ^ (c v) : ℝ) : ℂ) := by
      intro c
      rw [← hcard4, Finset.prod_insert (by simp [huv, hru.symm, hr₁u.symm]),
          Finset.prod_insert (by simp [hrv.symm, hr₁v.symm]),
          Finset.prod_insert (by simp [hr₀₁]), Finset.prod_singleton]
      have hzu : z u = (x : ℂ) := by simp [z]
      have hzv : z v = (y : ℂ) := by simp [z, huv.symm]
      have hzr0 : z r₀ = 1 := by simp [z, hru, hrv]
      have hzr1 : z r₁ = (t : ℂ) := by simp [z, hr₁u, hr₁v, hr₀₁.symm]
      rw [hzu, hzv, hzr0, hzr1, one_pow]
      simp only [Complex.ofReal_mul, Complex.ofReal_pow]; ring
    simp_rw [hprod_z]
    symm
    have hpush2 : ((∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
          (∑ c ∈ validCounts d 4,
            if c u = i ∧ c v = j then tensorCountLaw (detTensor d W) c * t ^ (c r₁) else 0) * x ^ i * y ^ j : ℝ) : ℂ) =
        ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), ∑ c ∈ validCounts d 4,
          if c u = i ∧ c v = j then
            (tensorCountLaw (detTensor d W) c : ℂ) * ((t ^ (c r₁) * x ^ i * y ^ j : ℝ) : ℂ)
          else 0 := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs
      · simp [Complex.ofReal_mul, Complex.ofReal_pow]; ring
      · simp
    rw [hpush2]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcu : c u ∈ Finset.range (d + 1) := by
      rw [Finset.mem_range]
      have htot := mem_validCounts.mp hc
      have := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
      omega
    have hcv : c v ∈ Finset.range (d + 1) := by
      rw [Finset.mem_range]
      have htot := mem_validCounts.mp hc
      have := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      omega
    rw [Finset.sum_eq_single (c u)]
    · rw [Finset.sum_eq_single (c v)]
      · simp
      · intro j _ hne; simp [Ne.symm hne]
      · intro h; exact absurd hcv h
    · intro i _ hne
      exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hne]
    · intro h; exact absurd hcu h
  exact Complex.ofReal_injective (by rw [← hlhsC, heval, hdetC])

/-- **Diagonalized 4-Block Theorem**: When `(W r₀)ᵀ W r₀ = 1` and `(W r₁)ᵀ W r₁ = diag(p)` (`p k ≥ 0`),
for ANY `PF₂` weights `w₂, w₃ : ℕ → ℝ`, `M 0 0 * M 1 1 ≤ M 1 0 * M 0 1`. -/
private lemma det_4block_diag_pf2_minor0011 {d : ℕ} (hd : 2 ≤ d)
    (W : Fin 4 → Matrix (Fin d) (Fin d) ℝ)
    (u v r₀ r₁ : Fin 4) (huv : u ≠ v) (hru : r₀ ≠ u) (hrv : r₀ ≠ v)
    (hr₁u : r₁ ≠ u) (hr₁v : r₁ ≠ v) (hr₀₁ : r₀ ≠ r₁)
    (hWr₀ : (W r₀).transpose * W r₀ = 1)
    (p : Fin d → ℝ) (hp : ∀ k, 0 ≤ p k) (hWr₁ : (W r₁).transpose * W r₁ = Matrix.diagonal p)
    (w₂ w₃ : ℕ → ℝ) (hw₂ : IsPF2Seq w₂) (hw₃ : IsPF2Seq w₃) :
    let w : Fin 4 → ℕ → ℝ := fun k =>
      if k = u ∨ k = v then fun _ => 1 else if k = r₀ then w₂ else w₃
    let M (i j : ℕ) : ℝ := ∑ c ∈ validCounts d 4,
      if c u = i ∧ c v = j then tensorCountLaw (detTensor d W) c * ∏ k : Fin 4, w k (c k) else 0
    M 0 0 * M 1 1 ≤ M 1 0 * M 0 1 := by
  intro w M
  let A := (W u).transpose * W u
  let B := (W v).transpose * W v
  let f (i j : ℕ) (t : ℝ) : ℝ := ∑ c ∈ validCounts d 4,
    if c u = i ∧ c v = j then tensorCountLaw (detTensor d W) c * t ^ (c r₁) else 0
  have hpoly : ∀ t : ℝ,
      f 0 0 t = (∏ k : Fin d, (1 + p k * t)) ∧
      f 1 0 t = (∑ i : Fin d, A i i * ∏ k ∈ Finset.univ.erase i, (1 + p k * t)) ∧
      f 0 1 t = (∑ j : Fin d, B j j * ∏ k ∈ Finset.univ.erase j, (1 + p k * t)) ∧
      f 1 1 t = (∑ i : Fin d, ∑ j : Fin d, if i ≠ j then
        (A i i * B j j - A j i * B i j) * ∏ k ∈ (Finset.univ.erase i).erase j, (1 + p k * t) else 0) := by
    intro t
    obtain ⟨C, hCeval, hC00, hC10, hC01, hC11⟩ := det_diag_bivar_expansion A B (fun k => 1 + p k * t)
    have hfeq : ∀ i j, i < d + 1 → j < d + 1 → f i j t = C i j := fun i j hi hj =>
      bivar_coeff_eq' (fun x y =>
        (det_4block_diag_eval_poly W u v r₀ r₁ huv hru hrv hr₁u hr₁v hr₀₁ hWr₀ p hWr₁ t x y).trans (hCeval x y)) hi hj
    exact ⟨(hfeq 0 0 (by omega) (by omega)).trans hC00,
           (hfeq 1 0 (by omega) (by omega)).trans hC10,
           (hfeq 0 1 (by omega) (by omega)).trans hC01,
           (hfeq 1 1 (by omega) (by omega)).trans hC11⟩
  have hcard4 : ({u, v, r₀, r₁} : Finset (Fin 4)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_insert_of_notMem (by simp [huv, hru.symm, hr₁u.symm]),
        Finset.card_insert_of_notMem (by simp [hrv.symm, hr₁v.symm]),
        Finset.card_insert_of_notMem (by simp [hr₀₁]),
        Finset.card_singleton, Fintype.card_fin]
  have hsum_c : ∀ c ∈ validCounts d 4, c u + c v + c r₀ + c r₁ = d := fun c hc => by
    have htot := mem_validCounts.mp hc
    rw [← hcard4, Finset.sum_insert (by simp [huv, hru.symm, hr₁u.symm]),
        Finset.sum_insert (by simp [hrv.symm, hr₁v.symm]),
        Finset.sum_insert (by simp [hr₀₁]), Finset.sum_singleton] at htot
    omega
  have hprod_w : ∀ c : Counts 4, (∏ k : Fin 4, w k (c k)) = w₂ (c r₀) * w₃ (c r₁) := fun c => by
    rw [← hcard4, Finset.prod_insert (by simp [huv, hru.symm, hr₁u.symm]),
        Finset.prod_insert (by simp [hrv.symm, hr₁v.symm]),
        Finset.prod_insert (by simp [hr₀₁]), Finset.prod_singleton]
    simp [w, hru, hrv, hr₁u, hr₁v, hr₀₁.symm]
  let C (i j r : ℕ) : ℝ := ∑ c ∈ validCounts d 4,
    if c u = i ∧ c v = j ∧ c r₁ = r then tensorCountLaw (detTensor d W) c else 0
  have hf_sum : ∀ i j : ℕ, i + j ≤ d → ∀ t : ℝ,
      f i j t = ∑ r ∈ Finset.range (d - i - j + 1), C i j r * t ^ r := by
    intro i j hij t
    dsimp only [f, C]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c hc => ?_
    by_cases huvc : c u = i ∧ c v = j
    · have hcr1 : c r₁ < d - i - j + 1 := by have := hsum_c c hc; omega
      rw [Finset.sum_eq_single (c r₁)]
      · simp [huvc]
      · intro r _ hne; simp [Ne.symm hne]
      · intro hmem; exact absurd (Finset.mem_range.mpr hcr1) hmem
    · simp only [huvc, ↓reduceIte]
      symm; refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with h
      · exact absurd ⟨h.1, h.2.1⟩ huvc
      · simp
  have hM_sum : ∀ i j : ℕ, i + j ≤ d →
      M i j = ∑ r ∈ Finset.range (d - i - j + 1), C i j r * w₂ (d - i - j - r) * w₃ r := by
    intro i j hij
    dsimp only [M, C]
    simp_rw [hprod_w, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c hc => ?_
    by_cases huvc : c u = i ∧ c v = j
    · have htot := hsum_c c hc
      have hcr1 : c r₁ < d - i - j + 1 := by omega
      have hcr0 : c r₀ = d - i - j - c r₁ := by omega
      rw [Finset.sum_eq_single (c r₁)]
      · simp only [huvc, and_self, ↓reduceIte, hcr0]; ring
      · intro r _ hne; simp [Ne.symm hne]
      · intro hmem; exact absurd (Finset.mem_range.mpr hcr1) hmem
    · simp only [huvc, ↓reduceIte]
      symm; refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with h
      · exact absurd ⟨h.1, h.2.1⟩ huvc
      · simp
  let Z : ℝ := ballWeight Finset.univ p w₂ w₃
  let g : Fin d → ℝ := fun i => ballWeight (Finset.univ.erase i) p w₂ w₃
  let h : Fin d → Fin d → ℝ := fun i j => ballWeight ((Finset.univ.erase i).erase j) p w₂ w₃
  have hM00 : M 0 0 = Z := by
    rw [hM_sum 0 0 (by omega)]
    dsimp only [Z, ballWeight]
    have hcard : (Finset.univ : Finset (Fin d)).card = d := Fintype.card_fin d
    rw [hcard]
    simp only [Nat.sub_zero]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hC00 : C 0 0 r = elemSymm Finset.univ p r := by
      refine coeff_eq_of_sum_pow_eq (n := d + 1) (fun t => ?_) (Finset.mem_range.mp hr)
      have h00 := hf_sum 0 0 (by omega) t
      simp only [Nat.sub_zero] at h00
      rw [← h00, (hpoly t).1, prod_one_add_mul_eq_sum_elemSymm, hcard]
    rw [hC00]
  have hM10 : M 1 0 = ∑ i : Fin d, g i * A i i := by
    rw [hM_sum 1 0 (by omega)]
    have hC10 : ∀ r ∈ Finset.range (d - 1 + 1),
        C 1 0 r = ∑ i : Fin d, A i i * elemSymm (Finset.univ.erase i) p r := fun r hr => by
      refine coeff_eq_of_sum_pow_eq (n := d - 1 + 1)
        (a := C 1 0) (b := fun r => ∑ i : Fin d, A i i * elemSymm (Finset.univ.erase i) p r)
        (fun t => ?_) (Finset.mem_range.mp hr)
      have h10 := hf_sum 1 0 (by omega) t
      simp only [Nat.sub_zero] at h10
      rw [← h10, (hpoly t).2.1]
      simp_rw [prod_one_add_mul_eq_sum_elemSymm, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hci : (Finset.univ.erase i).card = d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [hci]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp only [Nat.sub_zero]
    calc ∑ r ∈ Finset.range (d - 1 + 1), C 1 0 r * w₂ (d - 1 - r) * w₃ r
        = ∑ r ∈ Finset.range (d - 1 + 1), (∑ i : Fin d, A i i * elemSymm (Finset.univ.erase i) p r) *
            w₂ (d - 1 - r) * w₃ r :=
          Finset.sum_congr rfl fun r hr => by rw [hC10 r hr]
      _ = ∑ i : Fin d, g i * A i i := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [g, ballWeight]
          have hci : (Finset.univ.erase i).card = d - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          rw [hci, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by ring
  have hM01 : M 0 1 = ∑ j : Fin d, g j * B j j := by
    rw [hM_sum 0 1 (by omega)]
    have hC01 : ∀ r ∈ Finset.range (d - 1 + 1),
        C 0 1 r = ∑ j : Fin d, B j j * elemSymm (Finset.univ.erase j) p r := fun r hr => by
      refine coeff_eq_of_sum_pow_eq (n := d - 1 + 1)
        (a := C 0 1) (b := fun r => ∑ j : Fin d, B j j * elemSymm (Finset.univ.erase j) p r)
        (fun t => ?_) (Finset.mem_range.mp hr)
      have h01 := hf_sum 0 1 (by omega) t
      simp only [Nat.sub_zero] at h01
      rw [← h01, (hpoly t).2.2.1]
      simp_rw [prod_one_add_mul_eq_sum_elemSymm, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcj : (Finset.univ.erase j).card = d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      rw [hcj]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp only [Nat.sub_zero]
    calc ∑ r ∈ Finset.range (d - 1 + 1), C 0 1 r * w₂ (d - 1 - r) * w₃ r
        = ∑ r ∈ Finset.range (d - 1 + 1), (∑ j : Fin d, B j j * elemSymm (Finset.univ.erase j) p r) *
            w₂ (d - 1 - r) * w₃ r :=
          Finset.sum_congr rfl fun r hr => by rw [hC01 r hr]
      _ = ∑ j : Fin d, g j * B j j := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [g, ballWeight]
          have hcj : (Finset.univ.erase j).card = d - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
          rw [hcj, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by ring
  have hM11 : M 1 1 = ∑ i : Fin d, ∑ j : Fin d,
      if i ≠ j then h i j * (A i i * B j j - A j i * B i j) else 0 := by
    rw [hM_sum 1 1 (by omega)]
    have hC11 : ∀ r ∈ Finset.range (d - 2 + 1),
        C 1 1 r = ∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then (A i i * B j j - A j i * B i j) * elemSymm ((Finset.univ.erase i).erase j) p r else 0 := by
      intro r hr
      refine coeff_eq_of_sum_pow_eq (n := d - 2 + 1)
        (a := C 1 1)
        (b := fun r => ∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then (A i i * B j j - A j i * B i j) * elemSymm ((Finset.univ.erase i).erase j) p r else 0)
        (fun t => ?_) (Finset.mem_range.mp hr)
      have h11 : d - 1 - 1 + 1 = d - 2 + 1 := by omega
      conv_lhs => rw [← h11, ← hf_sum 1 1 (by omega) t, (hpoly t).2.2.2]
      have hrhs : (∑ k ∈ Finset.range (d - 2 + 1),
            (∑ i : Fin d, ∑ j : Fin d, if i ≠ j then
              (A i i * B j j - A j i * B i j) * elemSymm ((Finset.univ.erase i).erase j) p k else 0) * t ^ k) =
          ∑ i : Fin d, ∑ j : Fin d, ∑ k ∈ Finset.range (d - 2 + 1),
            if i ≠ j then
              (A i i * B j j - A j i * B i j) * elemSymm ((Finset.univ.erase i).erase j) p k * t ^ k else 0 := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      rw [hrhs]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
        have hcij : ((Finset.univ.erase i).erase j).card = d - 2 := by
          have hj_in : j ∈ (Finset.univ : Finset (Fin d)).erase i :=
            Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
          rw [Finset.card_erase_of_mem hj_in, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]
          omega
        rw [prod_one_add_mul_eq_sum_elemSymm, hcij, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    have h11 : d - 1 - 1 = d - 2 := by omega
    simp only [h11]
    calc ∑ r ∈ Finset.range (d - 2 + 1), C 1 1 r * w₂ (d - 2 - r) * w₃ r
        = ∑ r ∈ Finset.range (d - 2 + 1),
            (∑ i : Fin d, ∑ j : Fin d,
              if i ≠ j then (A i i * B j j - A j i * B i j) * elemSymm ((Finset.univ.erase i).erase j) p r else 0) *
            w₂ (d - 2 - r) * w₃ r :=
          Finset.sum_congr rfl fun r hr => by rw [hC11 r hr]
      _ = ∑ i : Fin d, ∑ j : Fin d,
            if i ≠ j then h i j * (A i i * B j j - A j i * B i j) else 0 := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i = j
          · subst hij; simp
          · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
            dsimp only [h, ballWeight]
            have hcij : ((Finset.univ.erase i).erase j).card = d - 2 := by
              have hj_in : j ∈ (Finset.univ : Finset (Fin d)).erase i :=
                Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
              rw [Finset.card_erase_of_mem hj_in, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, Fintype.card_fin]
              omega
            rw [hcij, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by ring
  rw [hM00, hM10, hM01, hM11]
  have hsym : ∀ i j, h i j = h j i := fun i j => by
    dsimp only [h]; rw [Finset.erase_right_comm]
  exact det_diag_lagrange_psd (W u) (W v) g h hsym Z
    (fun i j hij => independent_balls_gg_ge_Zh p hp w₂ w₃ hw₂ hw₃ hij)

/-! ### Part 4: Main Theorem (All-Degree `d ≥ 2`, Non-Commuting 4-Block General-`PF₂` Minor) & Corollaries -/

private lemma cont_fsum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma cont_fprod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Helper: for any `d × d` matrix `M`, `(M + (1 / (k + 1)) • 1).det ≠ 0` for all sufficiently large `k`. -/
private lemma eventually_det_add_inv_succ_ne_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ∀ᶠ (k : ℕ) in atTop, (M + ((1 : ℝ) / ((k : ℝ) + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ)).det ≠ 0 := by
  let Mpoly : Matrix (Fin d) (Fin d) (Polynomial ℝ) :=
    M.map (Polynomial.C (R := ℝ)) + (Polynomial.X : Polynomial ℝ) • (1 : Matrix (Fin d) (Fin d) (Polynomial ℝ))
  have hPne : Mpoly.det ≠ 0 := by
    intro h0
    have hlead : Mpoly.det.coeff d = 1 := by
      rw [Matrix.det_apply]
      have hperm : ∀ σ : Equiv.Perm (Fin d),
          ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin d, Mpoly (σ i) i).coeff d = if σ = 1 then 1 else 0 := by
        intro σ
        by_cases hσ : σ = 1
        · subst hσ
          simp only [Equiv.Perm.sign_one, Units.val_one, one_zsmul, ↓reduceIte, Equiv.Perm.one_apply]
          have hmonic_i : ∀ i ∈ (Finset.univ : Finset (Fin d)), (Mpoly i i).Monic := fun i _ => by
            have hmi : Mpoly i i = Polynomial.X + Polynomial.C (M i i) := by
              simp [Mpoly, add_comm]
            rw [hmi]; exact Polynomial.monic_X_add_C _
          have hmonic : (∏ i : Fin d, Mpoly i i).Monic :=
            Polynomial.monic_prod_of_monic _ _ hmonic_i
          have hdeg : (∏ i : Fin d, Mpoly i i).natDegree = d := by
            rw [Polynomial.natDegree_prod_of_monic _ _ hmonic_i]
            have hdi : ∀ i : Fin d, (Mpoly i i).natDegree = 1 := fun i => by
              have hmi : Mpoly i i = Polynomial.X + Polynomial.C (M i i) := by
                simp [Mpoly, add_comm]
              rw [hmi, Polynomial.natDegree_X_add_C]
            simp [hdi]
          have hlead_prod := hmonic.leadingCoeff
          rwa [Polynomial.leadingCoeff, hdeg] at hlead_prod
        · simp only [hσ, ↓reduceIte, zsmul_eq_mul, Polynomial.coeff_intCast_mul]
          have hex : ∃ i₀ : Fin d, σ i₀ ≠ i₀ := by
            by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
          obtain ⟨i₀, hi₀⟩ := hex
          have hlt : (∏ i : Fin d, Mpoly (σ i) i).natDegree < d := by
            have hle : (∏ i : Fin d, Mpoly (σ i) i).natDegree ≤ ∑ i : Fin d, (Mpoly (σ i) i).natDegree :=
              Polynomial.natDegree_prod_le _ _
            have hdeg_le : ∀ i : Fin d, (Mpoly (σ i) i).natDegree ≤ 1 := fun i => by
              by_cases h : σ i = i
              · have hmi : Mpoly (σ i) i = Polynomial.X + Polynomial.C (M (σ i) i) := by
                  simp [Mpoly, h, add_comm]
                rw [hmi, Polynomial.natDegree_X_add_C]
              · simp [Mpoly, h]
            have hdeg_0 : (Mpoly (σ i₀) i₀).natDegree = 0 := by simp [Mpoly, hi₀]
            have hsum_lt : ∑ i : Fin d, (Mpoly (σ i) i).natDegree < d := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hdeg_0, zero_add]
              calc ∑ i ∈ Finset.univ.erase i₀, (Mpoly (σ i) i).natDegree
                  ≤ ∑ _i ∈ Finset.univ.erase i₀, 1 := Finset.sum_le_sum fun i _ => hdeg_le i
                _ = (Finset.univ.erase i₀).card := by simp
                _ < d := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
                  have : 0 < d := Fin.pos i₀
                  omega
            omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
      change (Polynomial.lcoeff ℝ d) (∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin d, Mpoly (σ i) i) = 1
      rw [map_sum]
      simp_rw [Polynomial.lcoeff_apply, hperm]
      simp
    rw [h0, Polynomial.coeff_zero] at hlead
    exact zero_ne_one hlead
  have hPeval : ∀ ε : ℝ, (M + ε • (1 : Matrix (Fin d) (Fin d) ℝ)).det = Mpoly.det.eval ε := fun ε => by
    change _ = (Polynomial.evalRingHom ε) Mpoly.det
    rw [RingHom.map_det (Polynomial.evalRingHom ε)]
    congr 1; ext a b
    by_cases hab : a = b
    · subst hab; simp [Mpoly]
    · simp [Mpoly, hab]
  have hfin_nat : {k : ℕ | Mpoly.det.eval ((1 : ℝ) / ((k : ℝ) + 1)) = 0}.Finite := by
    have hinj : Function.Injective (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) := by
      intro k₁ k₂ heq
      have h1 : (0 : ℝ) < (k₁ : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (k₂ : ℝ) + 1 := by positivity
      have h3 : (k₁ : ℝ) + 1 = (k₂ : ℝ) + 1 := by
        have := (div_eq_div_iff (ne_of_gt h1) (ne_of_gt h2)).mp heq
        linarith
      exact Nat.cast_injective (show (k₁ : ℝ) = (k₂ : ℝ) by linarith)
    change ((fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) ⁻¹' {x : ℝ | Mpoly.det.eval x = 0}).Finite
    refine Set.Finite.preimage hinj.injOn ?_
    exact (Mpoly.det.roots.toFinset.finite_toSet).subset fun x hx => by
      simp only [Set.mem_ofPred_eq] at hx
      simp [Polynomial.mem_roots hPne, hx]
  rw [Filter.eventually_atTop]
  by_cases hne : hfin_nat.toFinset.Nonempty
  · refine ⟨hfin_nat.toFinset.max' hne + 1, fun k hk => ?_⟩
    rw [hPeval]; intro h0
    have hle := Finset.le_max' _ k (hfin_nat.mem_toFinset.mpr h0)
    omega
  · refine ⟨0, fun k _ => ?_⟩
    rw [hPeval]; intro h0
    exact hne ⟨k, hfin_nat.mem_toFinset.mpr h0⟩

private lemma continuous_detTensor_marginal {d : ℕ}
    (Xε : ℝ → Fin 4 → Matrix (Fin d) (Fin d) ℝ)
    (hX : ∀ k r s, Continuous (fun ε : ℝ => Xε ε k r s))
    (u v : Fin 4) (w : Fin 4 → ℕ → ℝ) (i j : ℕ) :
    Continuous (fun ε : ℝ => ∑ c ∈ validCounts d 4,
      if c u = i ∧ c v = j then tensorCountLaw (detTensor d (Xε ε)) c * ∏ k : Fin 4, w k (c k) else 0) := by
  refine cont_fsum _ _ fun c _ => ?_
  by_cases huvc : c u = i ∧ c v = j
  · simp only [huvc, and_self, ↓reduceIte]
    refine Continuous.mul ?_ continuous_const
    show Continuous (fun ε : ℝ => ∑ a : Fin d → Fin 4,
      if occupancy a = c then (detTensor d (Xε ε)).coeff a else 0)
    refine cont_fsum _ _ fun a _ => ?_
    by_cases ha : occupancy a = c
    · simp only [ha, ↓reduceIte]
      show Continuous (fun ε : ℝ => (1 / (Nat.factorial d : ℝ)) *
        ∑ q : Fin d → Fin d, (Matrix.of fun r s => Xε ε (a r) (q r) s).det ^ 2)
      refine continuous_const.mul (cont_fsum _ _ fun q _ => Continuous.pow ?_ 2)
      rw [show (fun ε => (Matrix.of fun r s => Xε ε (a r) (q r) s).det) =
          (fun ε => ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ r : Fin d, Xε ε (a (σ r)) (q (σ r)) r) from funext fun ε => by
            simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul, Matrix.of_apply]]
      refine cont_fsum Finset.univ _ fun σ _ =>
        continuous_const.mul (cont_fprod Finset.univ
          (fun r ε => Xε ε (a (σ r)) (q (σ r)) r)
          fun r _ => hX (a (σ r)) (q (σ r)) r)
    · simp only [ha, ↓reduceIte]; exact continuous_const
  · simp only [huvc, ↓reduceIte]; exact continuous_const

/-- **MAIN THEOREM (`det_4block_allDeg_pf2_minor0011`)**:
For **every** degree `d ≥ 2`, **every** 4-tuple of `d × d` real matrices
`X : Fin 4 → Matrix (Fin d) (Fin d) ℝ` (forming arbitrary non-commuting PSD matrices `A_j = X_jᵀ X_j`),
**every** distinct `u, v, r₀, r₁ : Fin 4`, and **every** pair of `PF₂` weights `w₂, w₃ : ℕ → ℝ`,
the `(u, v)` marginal table `M` of `tensorCountLaw (detTensor d X)` weighted by `w₂` on `r₀`
and `w₃` on `r₁` satisfies
`M 0 0 * M 1 1 ≤ M 1 0 * M 0 1`. -/
theorem det_4block_allDeg_pf2_minor0011 {d : ℕ} (hd : 2 ≤ d)
    (X : Fin 4 → Matrix (Fin d) (Fin d) ℝ)
    (u v r₀ r₁ : Fin 4) (huv : u ≠ v) (hru : r₀ ≠ u) (hrv : r₀ ≠ v)
    (hr₁u : r₁ ≠ u) (hr₁v : r₁ ≠ v) (hr₀₁ : r₀ ≠ r₁)
    (w₂ w₃ : ℕ → ℝ) (hw₂ : IsPF2Seq w₂) (hw₃ : IsPF2Seq w₃) :
    let w : Fin 4 → ℕ → ℝ := fun k =>
      if k = u ∨ k = v then fun _ => 1 else if k = r₀ then w₂ else w₃
    let M (i j : ℕ) : ℝ := ∑ c ∈ validCounts d 4,
      if c u = i ∧ c v = j then tensorCountLaw (detTensor d X) c * ∏ k : Fin 4, w k (c k) else 0
    M 0 0 * M 1 1 ≤ M 1 0 * M 0 1 := by
  intro w M
  have h_nonsing : ∀ (Y : Fin 4 → Matrix (Fin d) (Fin d) ℝ), (Y r₀).det ≠ 0 →
      let MY (i j : ℕ) : ℝ := ∑ c ∈ validCounts d 4,
        if c u = i ∧ c v = j then tensorCountLaw (detTensor d Y) c * ∏ k : Fin 4, w k (c k) else 0
      MY 0 0 * MY 1 1 ≤ MY 1 0 * MY 0 1 := by
    intro Y hYdet MY
    let Z : Fin 4 → Matrix (Fin d) (Fin d) ℝ := fun k => Y k * (Y r₀)⁻¹
    have hZr₀ : Z r₀ = 1 := Matrix.mul_nonsing_inv (Y r₀) (isUnit_iff_ne_zero.mpr hYdet)
    let D : Matrix (Fin d) (Fin d) ℝ := (Z r₁).transpose * Z r₁
    have hDherm : D.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp only [D, Matrix.transpose_mul, Matrix.transpose_transpose]
    let U : Matrix (Fin d) (Fin d) ℝ := (hDherm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
    let p : Fin d → ℝ := hDherm.eigenvalues
    have hU_orth : U.transpose * U = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp hDherm.eigenvectorUnitary.2
      simpa only [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hU_det_sq : U.det ^ 2 = 1 := by
      have := congrArg Matrix.det hU_orth
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at this
      exact this
    have hD_diag : U.transpose * D * U = Matrix.diagonal p := by
      have h := hDherm.conjStarAlgAut_star_eigenvectorUnitary
      simpa only [U, p, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose, RCLike.ofReal_real_eq_id, Function.id_comp] using h
    have hp_nn : ∀ k : Fin d, 0 ≤ p k := fun k => by
      have heig := hDherm.eigenvalues_eq k
      simp only [RCLike.re_to_real, star_trivial] at heig
      dsimp only [p]; rw [heig]
      let ek : Fin d → ℝ := ⇑(hDherm.eigenvectorBasis k)
      have hdot : dotProduct ek (D.mulVec ek) = ∑ m : Fin d, ((Z r₁).mulVec ek m) ^ 2 := by
        simp only [D]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp only [dotProduct, sq]
      rw [hdot]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    let Q : Matrix (Fin d) (Fin d) ℝ := (Y r₀)⁻¹ * U
    let W : Fin 4 → Matrix (Fin d) (Fin d) ℝ := fun k => Y k * Q
    have hQdet_sq : 0 < Q.det ^ 2 := by
      rw [Matrix.det_mul, mul_pow, hU_det_sq, mul_one, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', inv_pow]
      exact inv_pos.mpr (sq_pos_of_ne_zero hYdet)
    have hW_eq_ZU : ∀ k, W k = Z k * U := fun k => by simp [W, Z, Q, Matrix.mul_assoc]
    have hWr₀ : (W r₀).transpose * W r₀ = 1 := by
      rw [hW_eq_ZU, hZr₀, Matrix.one_mul, hU_orth]
    have hWr₁ : (W r₁).transpose * W r₁ = Matrix.diagonal p := by
      have h1 : (W r₁).transpose * W r₁ = U.transpose * D * U := by
        simp only [D, hW_eq_ZU, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [h1, hD_diag]
    have hMW := det_4block_diag_pf2_minor0011 hd W u v r₀ r₁ huv hru hrv hr₁u hr₁v hr₀₁ hWr₀ p hp_nn hWr₁ w₂ w₃ hw₂ hw₃
    have hscale : ∀ i j,
        (∑ c ∈ validCounts d 4,
          if c u = i ∧ c v = j then tensorCountLaw (detTensor d W) c * ∏ k : Fin 4, w k (c k) else 0) =
        Q.det ^ 2 * MY i j := fun i j => by
      dsimp only [MY]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hlaw : tensorCountLaw (detTensor d W) c = Q.det ^ 2 * tensorCountLaw (detTensor d Y) c := by
        unfold tensorCountLaw
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by
          split_ifs; exact detTensor_mul_right d Y Q a; rw [mul_zero]
      split_ifs <;> simp [hlaw, mul_assoc]
    dsimp only at hMW
    rw [hscale, hscale, hscale, hscale] at hMW
    have hQ4 : 0 < (Q.det ^ 2) ^ 2 := sq_pos_of_pos hQdet_sq
    nlinarith
  let Xε (ε : ℝ) : Fin 4 → Matrix (Fin d) (Fin d) ℝ :=
    fun k => if k = r₀ then X r₀ + ε • (1 : Matrix (Fin d) (Fin d) ℝ) else X k
  let Mε (ε : ℝ) (i j : ℕ) : ℝ := ∑ c ∈ validCounts d 4,
    if c u = i ∧ c v = j then tensorCountLaw (detTensor d (Xε ε)) c * ∏ k : Fin 4, w k (c k) else 0
  have hcont_M : ∀ i j, Continuous (fun ε : ℝ => Mε ε i j) := fun i j =>
    continuous_detTensor_marginal Xε (fun k r s => by
      dsimp only [Xε]
      by_cases hk : k = r₀
      · simp only [hk, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        exact continuous_const.add (continuous_id.mul continuous_const)
      · simp only [hk, ↓reduceIte]; exact continuous_const) u v w i j
  have hev : ∀ᶠ (k : ℕ) in atTop, (Xε ((1 : ℝ) / ((k : ℝ) + 1)) r₀).det ≠ 0 := by
    simpa only [Xε, ↓reduceIte] using eventually_det_add_inv_succ_ne_zero (X r₀)
  have hε0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hM0 : ∀ i j, Mε 0 i j = M i j := fun i j => by
    dsimp only [Mε, M, Xε]
    have hX0 : (fun k : Fin 4 => if k = r₀ then X r₀ + (0 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) else X k) = X := by
      funext k; split_ifs with hk
      · subst hk; simp
      · rfl
    rw [hX0]
  have hMtend : ∀ i j, Tendsto (fun k : ℕ => Mε ((1 : ℝ) / ((k : ℝ) + 1)) i j) atTop (𝓝 (M i j)) := fun i j => by
    rw [← hM0 i j]
    exact ((hcont_M i j).tendsto 0).comp hε0
  refine le_of_tendsto_of_tendsto
    ((hMtend 0 0).mul (hMtend 1 1))
    ((hMtend 1 0).mul (hMtend 0 1))
    (hev.mono fun k hk => h_nonsing (Xε ((1 : ℝ) / ((k : ℝ) + 1))) hk)

/-- **Corollary 1 (`goldman_thm3_allDeg`) — All-Degree ($d \ge 2$) Non-Commuting Goldman Theorem 3**:
For **every** degree `d ≥ 2`, **every** 4-tuple of `d × d` PSD matrices `A_j = X_jᵀ X_j` (NO commutativity!),
and **every** simultaneous pair of arbitrary-width intervals `[L₂, U₂] × [L₃, U₃]` (including `[1, d] × [1, d]`!),
the `(0, 1)` marginal table `M` satisfies `M 0 0 * M 1 1 ≤ M 1 0 * M 0 1`. -/
theorem goldman_thm3_allDeg {d : ℕ} (hd : 2 ≤ d)
    (X : Fin 4 → Matrix (Fin d) (Fin d) ℝ) (L₂ U₂ L₃ U₃ : ℕ) :
    let M (i j : ℕ) : ℝ := ∑ c ∈ validCounts d 4,
      if c 0 = i ∧ c 1 = j ∧ L₂ ≤ c 2 ∧ c 2 ≤ U₂ ∧ L₃ ≤ c 3 ∧ c 3 ≤ U₃
      then tensorCountLaw (detTensor d X) c else 0
    M 0 0 * M 1 1 ≤ M 1 0 * M 0 1 := by
  intro M
  have h := det_4block_allDeg_pf2_minor0011 hd X 0 1 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (intervalWeight L₂ U₂) (intervalWeight L₃ U₃)
    (isPF2Seq_interval L₂ U₂) (isPF2Seq_interval L₃ U₃)
  have hMeq : ∀ i j,
      (∑ c ∈ validCounts d 4,
        if c 0 = i ∧ c 1 = j then
          tensorCountLaw (detTensor d X) c *
          ∏ k : Fin 4, (if k = 0 ∨ k = 1 then fun _ => (1 : ℝ)
            else if k = 2 then intervalWeight L₂ U₂ else intervalWeight L₃ U₃) (c k)
        else 0) = M i j := fun i j => by
    dsimp only [M]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fin.prod_univ_four]
    simp only [Fin.isValue, true_or, ↓reduceIte, or_true, one_mul, Fin.reduceEq, or_self]
    unfold intervalWeight
    by_cases h01 : c 0 = i ∧ c 1 = j
    · by_cases h2 : L₂ ≤ c 2 ∧ c 2 ≤ U₂
      · by_cases h3 : L₃ ≤ c 3 ∧ c 3 ≤ U₃
        · simp [h01, h2, h3]
        · simp [h01, h2, h3]
      · simp [h01, h2]
        intro h2a h2b; exact absurd ⟨h2a, h2b⟩ h2
    · simp [h01]
      intro h0 h1; exact absurd ⟨h0, h1⟩ h01
  dsimp only at h
  rw [hMeq, hMeq, hMeq, hMeq] at h
  exact h

/-- Helper for `det3_4block_pf2RR2`: when all 4 matrices `Y k : Matrix (Fin 3) (Fin 3) ℝ` are
nonsingular, `detTensor 3 Y` is `RealStable` and `tensorCountLaw (detTensor 3 Y) c > 0` on all
`c ∈ validCounts 3 4`. -/
private lemma det3_pos_of_nonsing (Y : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ) (hY : ∀ k, (Y k).det ≠ 0) :
    RealStable (detTensor 3 Y) ∧ ∀ c ∈ validCounts 3 4, 0 < tensorCountLaw (detTensor 3 Y) c := by
  refine ⟨realStable_detTensor 3 Y 0 (hY 0), fun c hc => ?_⟩
  obtain ⟨a, ha⟩ := IntervalUrns.StronglyRayleighAllKBoxes.exists_tuple_of_mem_validCounts hc
  have hcoeff_pos : 0 < (detTensor 3 Y).coeff a := by
    unfold detTensor; dsimp only
    refine mul_pos (by positivity) ?_
    by_contra hle; push Not at hle
    have hall0 : ∀ p : Fin 3 → Fin 3, (Matrix.of fun i j => Y (a i) (p i) j).det = 0 := fun p => by
      have hsq : (Matrix.of fun i j => Y (a i) (p i) j).det ^ 2 ≤ 0 :=
        le_trans (Finset.single_le_sum
          (f := fun q : Fin 3 → Fin 3 => (Matrix.of fun i j => Y (a i) (q i) j).det ^ 2)
          (fun q _ => sq_nonneg _) (Finset.mem_univ p)) hle
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have hcross0 : ∀ p₀ p₁ : Fin 3,
        Y (a 0) p₀ 1 * Y (a 1) p₁ 2 - Y (a 0) p₀ 2 * Y (a 1) p₁ 1 = 0 ∧
        Y (a 0) p₀ 2 * Y (a 1) p₁ 0 - Y (a 0) p₀ 0 * Y (a 1) p₁ 2 = 0 ∧
        Y (a 0) p₀ 0 * Y (a 1) p₁ 1 - Y (a 0) p₀ 1 * Y (a 1) p₁ 0 = 0 := by
      intro p₀ p₁
      let w : Fin 3 → ℝ := ![
        Y (a 0) p₀ 1 * Y (a 1) p₁ 2 - Y (a 0) p₀ 2 * Y (a 1) p₁ 1,
        Y (a 0) p₀ 2 * Y (a 1) p₁ 0 - Y (a 0) p₀ 0 * Y (a 1) p₁ 2,
        Y (a 0) p₀ 0 * Y (a 1) p₁ 1 - Y (a 0) p₀ 1 * Y (a 1) p₁ 0]
      have hYw : (Y (a 2)).mulVec w = 0 := by
        ext p₂
        have hd0 := hall0 ![p₀, p₁, p₂]
        rw [Matrix.det_fin_three] at hd0
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply, w, Fin.isValue] at hd0 ⊢
        linarith
      have hw0 : w = 0 := by
        have := congrArg (fun v => (Y (a 2))⁻¹.mulVec v) hYw
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hY (a 2))),
            Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
      exact ⟨congrFun hw0 0, congrFun hw0 1, congrFun hw0 2⟩
    have hex0 : ∃ p₀ j₀ : Fin 3, Y (a 0) p₀ j₀ ≠ 0 := by
      by_contra h; push Not at h
      apply hY (a 0)
      rw [show Y (a 0) = 0 from by ext p j; exact h p j, Matrix.det_zero]
    obtain ⟨p₀, j₀, hj₀⟩ := hex0
    apply hY (a 1)
    rw [Matrix.det_fin_three]
    fin_cases j₀
    · have hne : Y (a 0) p₀ 0 ≠ 0 := hj₀
      have hr1 : ∀ r : Fin 3, Y (a 1) r 1 = Y (a 1) r 0 * Y (a 0) p₀ 1 / Y (a 0) p₀ 0 := fun r => by
        have h := (hcross0 p₀ r).2.2; field_simp; linarith
      have hr2 : ∀ r : Fin 3, Y (a 1) r 2 = Y (a 1) r 0 * Y (a 0) p₀ 2 / Y (a 0) p₀ 0 := fun r => by
        have h := (hcross0 p₀ r).2.1; field_simp; linarith
      rw [hr1 0, hr1 1, hr1 2, hr2 0, hr2 1, hr2 2]; ring
    · have hne : Y (a 0) p₀ 1 ≠ 0 := hj₀
      have hr0 : ∀ r : Fin 3, Y (a 1) r 0 = Y (a 1) r 1 * Y (a 0) p₀ 0 / Y (a 0) p₀ 1 := fun r => by
        have h := (hcross0 p₀ r).2.2; field_simp; linarith
      have hr2 : ∀ r : Fin 3, Y (a 1) r 2 = Y (a 1) r 1 * Y (a 0) p₀ 2 / Y (a 0) p₀ 1 := fun r => by
        have h := (hcross0 p₀ r).1; field_simp; linarith
      rw [hr0 0, hr0 1, hr0 2, hr2 0, hr2 1, hr2 2]; ring
    · have hne : Y (a 0) p₀ 2 ≠ 0 := hj₀
      have hr0 : ∀ r : Fin 3, Y (a 1) r 0 = Y (a 1) r 2 * Y (a 0) p₀ 0 / Y (a 0) p₀ 2 := fun r => by
        have h := (hcross0 p₀ r).2.1; field_simp; linarith
      have hr1 : ∀ r : Fin 3, Y (a 1) r 1 = Y (a 1) r 2 * Y (a 0) p₀ 1 / Y (a 0) p₀ 2 := fun r => by
        have h := (hcross0 p₀ r).1; field_simp; linarith
      rw [hr0 0, hr0 1, hr0 2, hr1 0, hr1 1, hr1 2]; ring
  unfold tensorCountLaw
  have hterm_nn : ∀ b ∈ (Finset.univ : Finset (Fin 3 → Fin 4)),
      0 ≤ if occupancy b = c then (detTensor 3 Y).coeff b else 0 := fun b _ => by
    split_ifs; exact detTensor_coeff_nonneg 3 Y b; exact le_rfl
  have hle := Finset.single_le_sum hterm_nn (Finset.mem_univ a)
  simp only [ha, ↓reduceIte] at hle
  exact lt_of_lt_of_le hcoeff_pos hle

/-- **Corollary 2 (`det3_4block_pf2RR2`) — Full `PF2RR2` for All Degree-3, 4-Block Determinantal Measures**:
Combines `det_4block_allDeg_pf2_minor0011` (at `d = 3`, closing the `(0, 0) < (1, 1)` minor for
arbitrary non-indicator `PF₂` weights) with `top_diag_adjacent_rr2_all_k` (PR #207, closing the
top-diagonal `(1, 0) < (2, 1)` and `(0, 1) < (1, 2)` minors) to prove `PF2RR2 3 4 (tensorCountLaw (detTensor 3 X))`! -/
theorem det3_4block_pf2RR2 (X : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ) :
    PF2RR2 3 4 (tensorCountLaw (detTensor 3 X)) := by
  refine ⟨fun c _ => Finset.sum_nonneg fun a _ => by
    split_ifs; exact detTensor_coeff_nonneg 3 X a; exact le_rfl, ?_⟩
  intro w hw u v huv
  let w' : Fin 4 → ℕ → ℝ := fun k => if k = u ∨ k = v then fun _ => 1 else w k
  have hw'_pf2 : ∀ k, IsPF2Seq (w' k) := fun k => by
    dsimp only [w']; split_ifs
    · exact ⟨fun _ => zero_le_one, fun _ _ _ _ => by simp⟩
    · exact hw k
  suffices hM' : RR2 (fun i j => ∑ c ∈ validCounts 3 4,
      if c u = i ∧ c v = j then tensorCountLaw (detTensor 3 X) c * ∏ k : Fin 4, w' k (c k) else 0) by
    intro i₁ i₂ j₁ j₂ hi hj
    have hfac : ∀ i j,
        (∑ c ∈ validCounts 3 4, if c u = i ∧ c v = j then
          tensorCountLaw (detTensor 3 X) c * ∏ k : Fin 4, w k (c k) else 0) =
        (w u i * w v j) * (∑ c ∈ validCounts 3 4, if c u = i ∧ c v = j then
          tensorCountLaw (detTensor 3 X) c * ∏ k : Fin 4, w' k (c k) else 0) := fun i j => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases huvc : c u = i ∧ c v = j
      · simp only [huvc, and_self, ↓reduceIte]
        have hpw : (∏ k : Fin 4, w k (c k)) = (w u i * w v j) * ∏ k : Fin 4, w' k (c k) := by
          have hv_in : v ∈ (Finset.univ : Finset (Fin 4)).erase u :=
            Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
              ← Finset.mul_prod_erase (Finset.univ.erase u) _ hv_in]
          conv_rhs =>
            rw [← Finset.mul_prod_erase Finset.univ (fun k => w' k (c k)) (Finset.mem_univ u),
                ← Finset.mul_prod_erase (Finset.univ.erase u) (fun k => w' k (c k)) hv_in]
          simp only [w', ↓reduceIte, true_or, or_true, one_mul, huvc.1, huvc.2]
          rw [← mul_assoc]
          congr 1
          refine Finset.prod_congr rfl fun k hk => ?_
          have hkv := Finset.ne_of_mem_erase hk
          have hku := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
          simp [hku, hkv]
        rw [hpw]; ring
      · simp [huvc]
    dsimp only
    rw [hfac, hfac, hfac, hfac]
    have hbase := hM' i₁ i₂ j₁ j₂ hi hj
    have hnn : 0 ≤ (w u i₁ * w v j₁) * (w u i₂ * w v j₂) :=
      mul_nonneg (mul_nonneg ((hw u).1 _) ((hw v).1 _)) (mul_nonneg ((hw u).1 _) ((hw v).1 _))
    have heq_w : (w u i₁ * w v j₁) * (w u i₂ * w v j₂) = (w u i₁ * w v j₂) * (w u i₂ * w v j₁) := by ring
    calc ((w u i₁ * w v j₁) * _) * ((w u i₂ * w v j₂) * _)
        = ((w u i₁ * w v j₁) * (w u i₂ * w v j₂)) * (_ * _) := by ring
      _ ≤ ((w u i₁ * w v j₁) * (w u i₂ * w v j₂)) * (_ * _) := mul_le_mul_of_nonneg_left hbase hnn
      _ = ((w u i₁ * w v j₂) * _) * ((w u i₂ * w v j₁) * _) := by rw [heq_w]; ring
  have hcard_rest : ((Finset.univ.erase u).erase v).card = 2 := by
    have hv_in : v ∈ (Finset.univ : Finset (Fin 4)).erase u :=
      Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Fintype.card_fin]
  obtain ⟨r₀, r₁, hr₀₁, hrest_eq⟩ := Finset.card_eq_two.mp hcard_rest
  have hr₀_mem : r₀ ∈ (Finset.univ.erase u).erase v := by rw [hrest_eq]; simp
  have hr₁_mem : r₁ ∈ (Finset.univ.erase u).erase v := by rw [hrest_eq]; simp
  have hrv : r₀ ≠ v := (Finset.mem_erase.mp hr₀_mem).1
  have hru : r₀ ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hr₀_mem).2).1
  have hr₁v : r₁ ≠ v := (Finset.mem_erase.mp hr₁_mem).1
  have hr₁u : r₁ ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hr₁_mem).2).1
  have hcard4 : ({u, v, r₀, r₁} : Finset (Fin 4)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_insert_of_notMem (by simp [huv, hru.symm, hr₁u.symm]),
        Finset.card_insert_of_notMem (by simp [hrv.symm, hr₁v.symm]),
        Finset.card_insert_of_notMem (by simp [hr₀₁]),
        Finset.card_singleton, Fintype.card_fin]
  have hw'_eq : w' = fun k => if k = u ∨ k = v then fun _ => 1 else if k = r₀ then w r₀ else w r₁ := by
    funext k; dsimp only [w']
    by_cases hkuv : k = u ∨ k = v
    · simp [hkuv]
    · push Not at hkuv
      have hk_mem : k ∈ ({r₀, r₁} : Finset (Fin 4)) := by
        rw [← hrest_eq]
        exact Finset.mem_erase.mpr ⟨hkuv.2, Finset.mem_erase.mpr ⟨hkuv.1, Finset.mem_univ k⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk_mem
      rcases hk_mem with rfl | rfl
      · simp [hkuv.1, hkuv.2]
      · simp [hkuv.1, hkuv.2, hr₀₁.symm]
  have hprod_w' : ∀ c : Counts 4, (∏ k : Fin 4, w' k (c k)) = w r₀ (c r₀) * w r₁ (c r₁) := fun c => by
    rw [← hcard4, Finset.prod_insert (by simp [huv, hru.symm, hr₁u.symm]),
        Finset.prod_insert (by simp [hrv.symm, hr₁v.symm]),
        Finset.prod_insert (by simp [hr₀₁]), Finset.prod_singleton]
    simp [w', hru, hrv, hr₁u, hr₁v]
  have hpos_case : ∀ (Y : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ),
      RealStable (detTensor 3 Y) →
      (∀ c ∈ validCounts 3 4, 0 < tensorCountLaw (detTensor 3 Y) c) →
      RR2 (fun i j => ∑ c ∈ validCounts 3 4,
        if c u = i ∧ c v = j then tensorCountLaw (detTensor 3 Y) c * ∏ k : Fin 4, w' k (c k) else 0) := by
    intro Y hRS hpos_law
    let MY (i j : ℕ) : ℝ := ∑ c ∈ validCounts 3 4,
      if c u = i ∧ c v = j then tensorCountLaw (detTensor 3 Y) c * ∏ k : Fin 4, w' k (c k) else 0
    have hMY_nn : ∀ i j, 0 ≤ MY i j := fun i j => Finset.sum_nonneg fun c _ => by
      split_ifs
      · exact mul_nonneg (Finset.sum_nonneg fun a _ => by split_ifs; exact detTensor_coeff_nonneg 3 Y a; exact le_rfl)
          (Finset.prod_nonneg fun k _ => (hw'_pf2 k).1 _)
      · exact le_rfl
    have hMY_zero : ∀ i j, 3 < i + j → MY i j = 0 := fun i j hgt => by
      apply Finset.sum_eq_zero; intro c hc
      split_ifs with huvc
      · exfalso
        have htot := mem_validCounts.mp hc
        have hle := Finset.sum_le_sum_of_subset (f := c) (Finset.subset_univ ({u, v} : Finset (Fin 4)))
        rw [Finset.sum_pair huv, htot] at hle; omega
      · rfl
    have h0011 : MY 0 0 * MY 1 1 ≤ MY 1 0 * MY 0 1 := by
      have h := det_4block_allDeg_pf2_minor0011 (d := 3) (by omega) Y u v r₀ r₁
        huv hru hrv hr₁u hr₁v hr₀₁ (w r₀) (w r₁) (hw r₀) (hw r₁)
      simpa only [MY, hw'_eq] using h
    have h1021 : MY 1 0 * MY 2 1 ≤ MY 2 0 * MY 1 1 := by
      have h := top_diag_adjacent_rr2_all_k (d := 3) (n := 4) (detTensor 3 Y) hRS
        (detTensor_coeff_nonneg 3 Y) u v huv w' hw'_pf2 1 0 (by omega)
      simpa only [MY, mul_comm] using h
    have h0112 : MY 0 1 * MY 1 2 ≤ MY 1 1 * MY 0 2 := by
      have h := top_diag_adjacent_rr2_all_k (d := 3) (n := 4) (detTensor 3 Y) hRS
        (detTensor_coeff_nonneg 3 Y) u v huv w' hw'_pf2 0 1 (by omega)
      simpa only [MY, mul_comm] using h
    have hzero_term : ∀ (i j a b : ℕ), i + j + a + b = 3 → MY i j = 0 →
        w r₀ a * w r₁ b = 0 := by
      intro i j a b hsum hMY0
      let c : Counts 4 := fun k =>
        if k = u then i else if k = v then j else if k = r₀ then a else b
      have hc_mem : c ∈ validCounts 3 4 := by
        rw [mem_validCounts, ← hcard4, Finset.sum_insert (by simp [huv, hru.symm, hr₁u.symm]),
            Finset.sum_insert (by simp [hrv.symm, hr₁v.symm]),
            Finset.sum_insert (by simp [hr₀₁]), Finset.sum_singleton]
        simp [c, huv.symm, hru, hrv, hr₁u, hr₁v, hr₀₁.symm]; omega
      have hnonneg : ∀ x ∈ validCounts 3 4,
          0 ≤ (if x u = i ∧ x v = j then tensorCountLaw (detTensor 3 Y) x * ∏ k : Fin 4, w' k (x k) else 0) :=
        fun x hx => by
          split_ifs
          · exact mul_nonneg (le_of_lt (hpos_law x hx)) (Finset.prod_nonneg fun k _ => (hw'_pf2 k).1 _)
          · exact le_rfl
      have hle : (if c u = i ∧ c v = j then tensorCountLaw (detTensor 3 Y) c * ∏ k : Fin 4, w' k (c k) else 0) ≤ 0 := by
        calc (if c u = i ∧ c v = j then tensorCountLaw (detTensor 3 Y) c * ∏ k : Fin 4, w' k (c k) else 0)
            ≤ MY i j := Finset.single_le_sum hnonneg hc_mem
          _ = 0 := hMY0
      have hcuv : c u = i ∧ c v = j := ⟨by simp [c], by simp [c, huv.symm]⟩
      simp only [hcuv, and_self, ↓reduceIte, hprod_w'] at hle
      have hcr0 : c r₀ = a := by simp [c, hru, hrv]
      have hcr1 : c r₁ = b := by simp [c, hr₁u, hr₁v, hr₀₁.symm]
      rw [hcr0, hcr1] at hle
      have hnn_w : 0 ≤ w r₀ a * w r₁ b := mul_nonneg ((hw r₀).1 a) ((hw r₁).1 b)
      have hpos_c := hpos_law c hc_mem
      nlinarith
    have hM00_zero_of_2 : w r₀ 2 = 0 → w r₁ 2 = 0 →
        w r₀ 0 > 0 → w r₁ 0 > 0 → MY 0 0 = 0 := by
      intro hr02 hr12 hr00 hr10
      have hr03 : w r₀ 3 = 0 := by
        have h := (hw r₀).2 0 1 2 (by omega)
        simp only [Nat.zero_add, show (1 : ℕ) + 2 = 3 by omega, hr02, zero_mul] at h
        exact le_antisymm (by nlinarith [(hw r₀).1 3]) ((hw r₀).1 3)
      have hr13 : w r₁ 3 = 0 := by
        have h := (hw r₁).2 0 1 2 (by omega)
        simp only [Nat.zero_add, show (1 : ℕ) + 2 = 3 by omega, hr12, zero_mul] at h
        exact le_antisymm (by nlinarith [(hw r₁).1 3]) ((hw r₁).1 3)
      apply Finset.sum_eq_zero; intro c hc
      split_ifs with huvc
      · rw [hprod_w']
        have htot := mem_validCounts.mp hc
        rw [← hcard4, Finset.sum_insert (by simp [huv, hru.symm, hr₁u.symm]),
            Finset.sum_insert (by simp [hrv.symm, hr₁v.symm]),
            Finset.sum_insert (by simp [hr₀₁]), Finset.sum_singleton] at htot
        have hcases : (c r₀ = 3 ∧ c r₁ = 0) ∨ (c r₀ = 2 ∧ c r₁ = 1) ∨
            (c r₀ = 1 ∧ c r₁ = 2) ∨ (c r₀ = 0 ∧ c r₁ = 3) := by omega
        rcases hcases with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
        · simp [h1, hr03]
        · simp [h1, hr02]
        · simp [h2, hr12]
        · simp [h2, hr13]
      · rfl
    have hw00_of_sum3 : ∀ i j, i + j = 3 → MY i j ≠ 0 → 0 < w r₀ 0 ∧ 0 < w r₁ 0 := by
      intro i j hij hne
      have hw00_ne : w r₀ 0 * w r₁ 0 ≠ 0 := by
        intro h0; apply hne; apply Finset.sum_eq_zero; intro c hc
        split_ifs with huvc
        · rw [hprod_w']
          have htot := mem_validCounts.mp hc
          rw [← hcard4, Finset.sum_insert (by simp [huv, hru.symm, hr₁u.symm]),
              Finset.sum_insert (by simp [hrv.symm, hr₁v.symm]),
              Finset.sum_insert (by simp [hr₀₁]), Finset.sum_singleton] at htot
          have hcr0 : c r₀ = 0 := by omega
          have hcr1 : c r₁ = 0 := by omega
          rw [hcr0, hcr1, h0, mul_zero]
        · rfl
      exact ⟨lt_of_le_of_ne ((hw r₀).1 0) (fun h => hw00_ne (by simp [← h])),
             lt_of_le_of_ne ((hw r₁).1 0) (fun h => hw00_ne (by simp [← h]))⟩
    have hM00_of_M11_zero : MY 1 1 = 0 → 0 < w r₀ 0 → 0 < w r₁ 0 → MY 0 0 = 0 := by
      intro h11 hr00 hr10
      have hz10 := hzero_term 1 1 1 0 (by omega) h11
      have hz01 := hzero_term 1 1 0 1 (by omega) h11
      have hr01 : w r₀ 1 = 0 := (mul_eq_zero.mp hz10).resolve_right (ne_of_gt hr10)
      have hr11 : w r₁ 1 = 0 := (mul_eq_zero.mp hz01).resolve_left (ne_of_gt hr00)
      have hr02 : w r₀ 2 = 0 := by
        have h := (hw r₀).2 0 1 1 (by omega)
        simp only [Nat.zero_add, show (1 : ℕ) + 1 = 2 by omega, hr01, mul_zero] at h
        exact le_antisymm (by nlinarith [(hw r₀).1 2]) ((hw r₀).1 2)
      have hr12 : w r₁ 2 = 0 := by
        have h := (hw r₁).2 0 1 1 (by omega)
        simp only [Nat.zero_add, show (1 : ℕ) + 1 = 2 by omega, hr11, mul_zero] at h
        exact le_antisymm (by nlinarith [(hw r₁).1 2]) ((hw r₁).1 2)
      exact hM00_zero_of_2 hr02 hr12 hr00 hr10
    have h0201 : MY 0 0 * MY 2 1 ≤ MY 0 1 * MY 2 0 := by
      by_cases h21 : MY 2 1 = 0
      · rw [h21, mul_zero]; exact mul_nonneg (hMY_nn 0 1) (hMY_nn 2 0)
      · obtain ⟨hr00, hr10⟩ := hw00_of_sum3 2 1 (by omega) h21
        by_cases h10 : MY 1 0 = 0
        · have hr02 : w r₀ 2 = 0 := (mul_eq_zero.mp (hzero_term 1 0 2 0 (by omega) h10)).resolve_right (ne_of_gt hr10)
          have hr12 : w r₁ 2 = 0 := (mul_eq_zero.mp (hzero_term 1 0 0 2 (by omega) h10)).resolve_left (ne_of_gt hr00)
          rw [hM00_zero_of_2 hr02 hr12 hr00 hr10, zero_mul]; exact mul_nonneg (hMY_nn 0 1) (hMY_nn 2 0)
        · by_cases h11 : MY 1 1 = 0
          · rw [hM00_of_M11_zero h11 hr00 hr10, zero_mul]; exact mul_nonneg (hMY_nn 0 1) (hMY_nn 2 0)
          · have h10_pos : 0 < MY 1 0 := lt_of_le_of_ne (hMY_nn 1 0) (Ne.symm h10)
            have h11_pos : 0 < MY 1 1 := lt_of_le_of_ne (hMY_nn 1 1) (Ne.symm h11)
            have hmul : (MY 0 0 * MY 1 1) * (MY 1 0 * MY 2 1) ≤ (MY 1 0 * MY 0 1) * (MY 2 0 * MY 1 1) :=
              mul_le_mul h0011 h1021 (mul_nonneg (hMY_nn 1 0) (hMY_nn 2 1)) (mul_nonneg (hMY_nn 1 0) (hMY_nn 0 1))
            have hpos : 0 < MY 1 0 * MY 1 1 := mul_pos h10_pos h11_pos
            nlinarith
    have h0102 : MY 0 0 * MY 1 2 ≤ MY 0 2 * MY 1 0 := by
      by_cases h12 : MY 1 2 = 0
      · rw [h12, mul_zero]; exact mul_nonneg (hMY_nn 0 2) (hMY_nn 1 0)
      · obtain ⟨hr00, hr10⟩ := hw00_of_sum3 1 2 (by omega) h12
        by_cases h01 : MY 0 1 = 0
        · have hr02 : w r₀ 2 = 0 := (mul_eq_zero.mp (hzero_term 0 1 2 0 (by omega) h01)).resolve_right (ne_of_gt hr10)
          have hr12 : w r₁ 2 = 0 := (mul_eq_zero.mp (hzero_term 0 1 0 2 (by omega) h01)).resolve_left (ne_of_gt hr00)
          rw [hM00_zero_of_2 hr02 hr12 hr00 hr10, zero_mul]; exact mul_nonneg (hMY_nn 0 2) (hMY_nn 1 0)
        · by_cases h11 : MY 1 1 = 0
          · rw [hM00_of_M11_zero h11 hr00 hr10, zero_mul]; exact mul_nonneg (hMY_nn 0 2) (hMY_nn 1 0)
          · have h01_pos : 0 < MY 0 1 := lt_of_le_of_ne (hMY_nn 0 1) (Ne.symm h01)
            have h11_pos : 0 < MY 1 1 := lt_of_le_of_ne (hMY_nn 1 1) (Ne.symm h11)
            have hmul : (MY 0 0 * MY 1 1) * (MY 0 1 * MY 1 2) ≤ (MY 1 0 * MY 0 1) * (MY 1 1 * MY 0 2) :=
              mul_le_mul h0011 h0112 (mul_nonneg (hMY_nn 0 1) (hMY_nn 1 2)) (mul_nonneg (hMY_nn 1 0) (hMY_nn 0 1))
            have hpos : 0 < MY 0 1 * MY 1 1 := mul_pos h01_pos h11_pos
            nlinarith
    intro i₁ i₂ j₁ j₂ hi hj
    rcases eq_or_lt_of_le hi with rfl | hi_lt
    · exact le_of_eq (by ring)
    rcases eq_or_lt_of_le hj with rfl | hj_lt
    · exact le_of_eq (by ring)
    by_cases hgt : 3 < i₂ + j₂
    · dsimp only
      rw [show (∑ c ∈ validCounts 3 4, if c u = i₂ ∧ c v = j₂ then _ else 0) = MY i₂ j₂ from rfl,
          hMY_zero i₂ j₂ hgt, mul_zero]
      exact mul_nonneg (hMY_nn i₁ j₂) (hMY_nn i₂ j₁)
    · have hcases : (i₁ = 0 ∧ i₂ = 1 ∧ j₁ = 0 ∧ j₂ = 1) ∨
          (i₁ = 1 ∧ i₂ = 2 ∧ j₁ = 0 ∧ j₂ = 1) ∨
          (i₁ = 0 ∧ i₂ = 1 ∧ j₁ = 1 ∧ j₂ = 2) ∨
          (i₁ = 0 ∧ i₂ = 2 ∧ j₁ = 0 ∧ j₂ = 1) ∨
          (i₁ = 0 ∧ i₂ = 1 ∧ j₁ = 0 ∧ j₂ = 2) := by omega
      rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact h0011.trans (le_of_eq (mul_comm _ _))
      · exact h1021.trans (le_of_eq (mul_comm _ _))
      · exact h0112.trans (le_of_eq (mul_comm _ _))
      · exact h0201
      · exact h0102
  let Xε (ε : ℝ) : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ :=
    fun k => X k + ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  let Mε (ε : ℝ) (i j : ℕ) : ℝ := ∑ c ∈ validCounts 3 4,
    if c u = i ∧ c v = j then tensorCountLaw (detTensor 3 (Xε ε)) c * ∏ k : Fin 4, w' k (c k) else 0
  have hev_all : ∀ᶠ (m : ℕ) in atTop, ∀ k : Fin 4, (Xε ((1 : ℝ) / ((m : ℝ) + 1)) k).det ≠ 0 := by
    rw [Filter.eventually_all]
    exact fun k => eventually_det_add_inv_succ_ne_zero (X k)
  have hcont_M : ∀ i j, Continuous (fun ε : ℝ => Mε ε i j) := fun i j =>
    continuous_detTensor_marginal Xε (fun k r s => by
      simp only [Xε, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact continuous_const.add (continuous_id.mul continuous_const)) u v w' i j
  have hε0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hM0 : ∀ i j, Mε 0 i j =
      ∑ c ∈ validCounts 3 4,
        if c u = i ∧ c v = j then tensorCountLaw (detTensor 3 X) c * ∏ k : Fin 4, w' k (c k) else 0 := fun i j => by
    dsimp only [Mε, Xε]
    have hX0 : (fun k : Fin 4 => X k + (0 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = X := by
      funext k; simp
    rw [hX0]
  have hMtend : ∀ i j, Tendsto (fun m : ℕ => Mε ((1 : ℝ) / ((m : ℝ) + 1)) i j) atTop
      (𝓝 (∑ c ∈ validCounts 3 4,
        if c u = i ∧ c v = j then tensorCountLaw (detTensor 3 X) c * ∏ k : Fin 4, w' k (c k) else 0)) := fun i j => by
    rw [← hM0 i j]
    exact ((hcont_M i j).tendsto 0).comp hε0
  intro i₁ i₂ j₁ j₂ hi hj
  refine le_of_tendsto_of_tendsto
    ((hMtend i₁ j₁).mul (hMtend i₂ j₂))
    ((hMtend i₁ j₂).mul (hMtend i₂ j₁))
    (hev_all.mono fun m hm => ?_)
  obtain ⟨hRS, hpos_law⟩ := det3_pos_of_nonsing (Xε ((1 : ℝ) / ((m : ℝ) + 1))) hm
  exact hpos_case (Xε ((1 : ℝ) / ((m : ℝ) + 1))) hRS hpos_law i₁ i₂ j₁ j₂ hi hj

/-- **Corollary 3 (`det3_4block_pf2_cna`) — Full Simultaneous General-`PF₂` Negative Association
for Every Degree-3, 4-Block Determinantal Measure**:
Plugs `det3_4block_pf2RR2` in 1 line into `negCovCounts_of_pf2RR2` (`IntervalRR2.lean`)! -/
theorem det3_4block_pf2_cna (X : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ)
    (w : Fin 4 → ℕ → ℝ) (hw : ∀ r, IsPF2Seq (w r))
    (I J : Finset (Fin 4)) (hIJ : Disjoint I J)
    (f g : Counts 4 → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts 3 (fun c => tensorCountLaw (detTensor 3 X) c * ∏ r : Fin 4, w r (c r)) f g :=
  negCovCounts_of_pf2RR2 (det3_4block_pf2RR2 X) w hw I J hIJ f g hf hg

end IntervalUrns.DetAllDegTwoBlockPF2
