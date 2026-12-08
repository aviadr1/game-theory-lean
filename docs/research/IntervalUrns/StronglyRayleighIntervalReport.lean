import research.IntervalUrns.StronglyRayleighGlobalCNA

/-!
# Grand Unified Arbitrary-Interval & `PF₂`-Weight Strongly Rayleigh Theorem

This module lifts the single lower-cutoff (`B_{r₀} ≥ 1`) Strongly Rayleigh theory of
`StronglyRayleighLowerCutoff.lean` and `StronglyRayleighGlobalCNA.lean` to **ARBITRARY
`PF₂` (log-concave) weights `w : ℕ → ℝ≥0` on block `r₀`** — in particular **ANY arbitrary
interval report `L ≤ B_{r₀} ≤ U` for ANY `0 ≤ L ≤ U ≤ d`** — combined simultaneously with
**arbitrary nonnegative Pólya–Schur tilts on all other blocks**!

## Key Algebraic Breakthrough (8-Line Proof!)

In the diagonal complex Hermitian realization
`f(x, y, t) = det(diag(b_k + e_k t) + x u u^* + y v v^*)`,
for ANY linear functional `M_w(P) := ∑_{m=0}^d w(m) * P.coeff m` with weight `w : ℕ → ℝ`,
the Jacobi defect factors via complex Lagrange's identity as:
`M_w(b) * M_w(c) - M_w(a) * M_w(d₂) = ‖∑ i, A_i ū_i v_i‖² + (1/2) ∑_{i ≠ j} e_i e_j (S₁² - S₀ S₂) ‖u_i v_j - u_j v_i‖²`,
where `S_r := M_{w(· + r)}(P_{ij})` and `P_{ij}(t) = ∏_{k ∉ {i, j}} (b_k + e_k t)`.

Whenever `w` is `PF₂` (`0 ≤ w k` and `w i * w (j + m) ≤ w (i + m) * w j` for all `i ≤ j`),
multiplying by each linear factor `(b_k + e_k t)` (`b_k, e_k ≥ 0`) maps `S k ↦ b_k S k + e_k S (k + 1)`,
which **preserves `IsPF2Seq` in 8 lines** (`isPF2Seq_linear_step`)! Thus `S₁² ≥ S₀ S₂` for every
`i ≠ j`, and the entire 5-stage Strongly Rayleigh machine (Rayleigh factorization → diagonal
complex Hermitian realization → Nuij root separation → Pólya–Schur truncation → simplex +
two-sided `PF₂` smoothing → telescoping → `RR₂ → NA`) yields:

1. **`realStable_bivar_pf2_rr2`**: Bivariate real-stable `RR₂` for ANY `IsPF2Seq w`.
2. **`stronglyRayleigh_pf2_global_rr2`**: Global all-pairs `RR₂` for EVERY homogeneous
   `RealStable` tensor under ANY `IsPF2Seq w` on `r₀` + arbitrary Pólya–Schur tilts on all
   other blocks.
3. **`stronglyRayleigh_interval_block_cna`** & **`stronglyRayleigh_interval_stoch_dom`**:
   Full block-count Conditional Negative Association
   `Cov(f(|T ∩ U|), g(|T ∩ V|) | L ≤ |T ∩ R| ≤ U) ≤ 0` and first-order stochastic dominance
   for EVERY homogeneous Strongly Rayleigh measure and EVERY interval `[L, U]`!
4. **`sep_interval_block_cna`** & **`weightedSubset_interval_block_cna`**:
   Immediate corollaries for the Symmetric Exclusion Process (SEP) and weighted `k`-subset /
   conditional Bernoulli sampling under arbitrary interval reports `L ≤ |T ∩ R| ≤ U`!
-/

namespace IntervalUrns.StronglyRayleighIntervalReport

open scoped BigOperators
open IntervalUrns IntervalUrns.Conjectures IntervalUrns.CoupConjectures
open IntervalUrns.BoldAdvances IntervalUrns.RealStablePolyaSchur
open IntervalUrns.StronglyRayleighLowerCutoff
open IntervalUrns.StronglyRayleighGlobalCNA

private lemma poly_eval_finset_sum' {ι R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma poly_eval_finset_prod' {ι R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∏ i ∈ s, f i).eval x = ∏ i ∈ s, (f i).eval x :=
  map_prod (Polynomial.evalRingHom x) f s

/-! ## Part 1: `PF₂` Sequences & Linear-Factor Preservation -/

/-- A nonnegative sequence `w : ℕ → ℝ` is `PF₂` (Pólya frequency of order 2, i.e., log-concave
with no internal zeros) if `w i * w (j + m) ≤ w (i + m) * w j` for all `i ≤ j` and `m`. -/
def IsPF2Seq (w : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ w k) ∧ ∀ i j m, i ≤ j → w i * w (j + m) ≤ w (i + m) * w j

/-- Every interval indicator `k ↦ 1_{L ≤ k ≤ U}` is `PF₂`! -/
lemma isPF2Seq_interval (L U : ℕ) :
    IsPF2Seq (fun k => if L ≤ k ∧ k ≤ U then (1 : ℝ) else 0) := by
  refine ⟨fun k => by dsimp only; split_ifs <;> norm_num, fun i j m hij => ?_⟩
  dsimp only; split_ifs <;> first | (norm_num; done) | omega

/-- Every lower-cutoff indicator `k ↦ 1_{L ≤ k}` is `PF₂`! -/
lemma isPF2Seq_lower_cutoff (L : ℕ) :
    IsPF2Seq (fun k => if L ≤ k then (1 : ℝ) else 0) := by
  refine ⟨fun k => by dsimp only; split_ifs <;> norm_num, fun i j m hij => ?_⟩
  dsimp only; split_ifs <;> first | (norm_num; done) | omega

/-- Every upper-cutoff indicator `k ↦ 1_{k ≤ U}` is `PF₂`! -/
lemma isPF2Seq_upper_cutoff (U : ℕ) :
    IsPF2Seq (fun k => if k ≤ U then (1 : ℝ) else 0) := by
  refine ⟨fun k => by dsimp only; split_ifs <;> norm_num, fun i j m hij => ?_⟩
  dsimp only; split_ifs <;> first | (norm_num; done) | omega

/-- **8-Line Forward Linear-Step Preservation of `IsPF2Seq`**:
If `w` is `PF₂` and `b, e ≥ 0`, then `k ↦ b * w k + e * w (k + 1)` is `PF₂`! -/
lemma isPF2Seq_linear_step {w : ℕ → ℝ} (hw : IsPF2Seq w) {b e : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e) :
    IsPF2Seq (fun k => b * w k + e * w (k + 1)) := by
  refine ⟨fun k => add_nonneg (mul_nonneg hb (hw.1 k)) (mul_nonneg he (hw.1 (k + 1))),
    fun i j m hij => ?_⟩
  have hid :
      (b * w (i + m) + e * w (i + m + 1)) * (b * w j + e * w (j + 1)) -
        (b * w i + e * w (i + 1)) * (b * w (j + m) + e * w (j + m + 1)) =
      b ^ 2 * (w (i + m) * w j - w i * w (j + m)) +
      e ^ 2 * (w (i + 1 + m) * w (j + 1) - w (i + 1) * w (j + 1 + m)) +
      b * e * ((w (i + m) * w (j + 1) - w i * w (j + 1 + m)) +
               (w (i + 1 + m) * w j - w (i + 1) * w (j + m))) := by
    have h1 : i + m + 1 = i + 1 + m := by omega
    have h2 : j + m + 1 = j + 1 + m := by omega
    rw [h1, h2]; ring
  have ht1 : 0 ≤ w (i + m) * w j - w i * w (j + m) := by linarith [hw.2 i j m hij]
  have ht2 : 0 ≤ w (i + 1 + m) * w (j + 1) - w (i + 1) * w (j + 1 + m) := by
    linarith [hw.2 (i + 1) (j + 1) m (by omega)]
  have ht3 : 0 ≤ (w (i + m) * w (j + 1) - w i * w (j + 1 + m)) +
      (w (i + 1 + m) * w j - w (i + 1) * w (j + m)) := by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · have : (w (i + m) * w (i + 1) - w i * w (i + 1 + m)) +
          (w (i + 1 + m) * w i - w (i + 1) * w (i + m)) = 0 := by ring
      linarith
    · have ha : 0 ≤ w (i + m) * w (j + 1) - w i * w (j + 1 + m) := by
        linarith [hw.2 i (j + 1) m (by omega)]
      have hb' : 0 ≤ w (i + 1 + m) * w j - w (i + 1) * w (j + m) := by
        linarith [hw.2 (i + 1) j m (by omega)]
      linarith
  have hge : 0 ≤ (b * w (i + m) + e * w (i + m + 1)) * (b * w j + e * w (j + 1)) -
      (b * w i + e * w (i + 1)) * (b * w (j + m) + e * w (j + m + 1)) := by
    rw [hid]
    exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg b) ht1) (mul_nonneg (sq_nonneg e) ht2))
      (mul_nonneg (mul_nonneg hb he) ht3)
  linarith

/-- **8-Line Backward Linear-Step Preservation of `IsPF2Seq`**:
If `w` is `PF₂` and `b, e ≥ 0`, then `k ↦ b * w k + e * (if k = 0 then 0 else w (k - 1))` is `PF₂`! -/
lemma isPF2Seq_backward_step {w : ℕ → ℝ} (hw : IsPF2Seq w) {b e : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e) :
    IsPF2Seq (fun k => b * w k + e * (if k = 0 then 0 else w (k - 1))) := by
  let wprev : ℕ → ℝ := fun k => if k = 0 then 0 else w (k - 1)
  have hwprev_nn : ∀ k, 0 ≤ wprev k := fun k => by dsimp only [wprev]; split_ifs; exact le_rfl; exact hw.1 _
  have hwprev_pf2 : ∀ i j m, i ≤ j → wprev i * wprev (j + m) ≤ wprev (i + m) * wprev j := by
    intro i j m hij
    cases i with
    | zero => simp only [wprev, ↓reduceIte, zero_mul]; exact mul_nonneg (hwprev_nn _) (hwprev_nn _)
    | succ i =>
      have hj : j ≠ 0 := by omega
      have hjm : j + m ≠ 0 := by omega
      have him : i + 1 + m ≠ 0 := by omega
      simp only [wprev, Nat.succ_ne_zero, hj, hjm, him, ↓reduceIte, Nat.add_sub_cancel]
      have hsub1 : i + 1 + m - 1 = i + m := by omega
      have hsub2 : j + m - 1 = (j - 1) + m := by omega
      rw [hsub1, hsub2]
      exact hw.2 i (j - 1) m (by omega)
  have hcross1 : ∀ i j m, i ≤ j → wprev i * w (j + m) ≤ wprev (i + m) * w j := by
    intro i j m hij
    cases i with
    | zero => simp only [wprev, ↓reduceIte, zero_mul]; exact mul_nonneg (hwprev_nn _) (hw.1 _)
    | succ i =>
      have him : i + 1 + m ≠ 0 := by omega
      simp only [wprev, Nat.succ_ne_zero, him, ↓reduceIte, Nat.add_sub_cancel]
      have hsub1 : i + 1 + m - 1 = i + m := by omega
      rw [hsub1]
      exact hw.2 i j m (by omega)
  have hcross2 : ∀ i j m, i < j → w i * wprev (j + m) ≤ w (i + m) * wprev j := by
    intro i j m hlt
    have hj : j ≠ 0 := by omega
    have hjm : j + m ≠ 0 := by omega
    simp only [wprev, hj, hjm, ↓reduceIte]
    have hsub2 : j + m - 1 = (j - 1) + m := by omega
    rw [hsub2]
    exact hw.2 i (j - 1) m (by omega)
  refine ⟨fun k => add_nonneg (mul_nonneg hb (hw.1 k)) (mul_nonneg he (hwprev_nn k)),
    fun i j m hij => ?_⟩
  change (b * w i + e * wprev i) * (b * w (j + m) + e * wprev (j + m)) ≤
    (b * w (i + m) + e * wprev (i + m)) * (b * w j + e * wprev j)
  have hid :
      (b * w (i + m) + e * wprev (i + m)) * (b * w j + e * wprev j) -
        (b * w i + e * wprev i) * (b * w (j + m) + e * wprev (j + m)) =
      b ^ 2 * (w (i + m) * w j - w i * w (j + m)) +
      e ^ 2 * (wprev (i + m) * wprev j - wprev i * wprev (j + m)) +
      b * e * ((wprev (i + m) * w j - wprev i * w (j + m)) +
               (w (i + m) * wprev j - w i * wprev (j + m))) := by ring
  have ht1 : 0 ≤ w (i + m) * w j - w i * w (j + m) := by linarith [hw.2 i j m hij]
  have ht2 : 0 ≤ wprev (i + m) * wprev j - wprev i * wprev (j + m) := by
    linarith [hwprev_pf2 i j m hij]
  have ht3 : 0 ≤ (wprev (i + m) * w j - wprev i * w (j + m)) +
      (w (i + m) * wprev j - w i * wprev (j + m)) := by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · have : (wprev (i + m) * w i - wprev i * w (i + m)) +
          (w (i + m) * wprev i - w i * wprev (i + m)) = 0 := by ring
      linarith
    · linarith [hcross1 i j m (le_of_lt hlt), hcross2 i j m hlt]
  have hge : 0 ≤ (b * w (i + m) + e * wprev (i + m)) * (b * w j + e * wprev j) -
      (b * w i + e * wprev i) * (b * w (j + m) + e * wprev (j + m)) := by
    rw [hid]
    exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg b) ht1) (mul_nonneg (sq_nonneg e) ht2))
      (mul_nonneg (mul_nonneg hb he) ht3)
  linarith

/-- Two-sided `PF₂` smoothing of a sequence `w`: applies `d` forward steps `(1, ε)` and `d`
backward steps `(1, ε)`. For any `ε > 0` and any `w` with `∃ k₀ ≤ d, 0 < w k₀`, the smoothed
sequence is `PF₂`, strictly positive on `{0, ..., d}`, continuous in `ε`, and equals `w` at `ε = 0`! -/
def smoothPF2 (d : ℕ) (ε : ℝ) (w : ℕ → ℝ) : ℕ → ℝ :=
  (fun f k => f k + ε * f (k + 1))^[d] ((fun f k => f k + ε * (if k = 0 then 0 else f (k - 1)))^[d] w)

lemma isPF2Seq_smoothPF2 (d : ℕ) {ε : ℝ} (hε : 0 ≤ ε) {w : ℕ → ℝ} (hw : IsPF2Seq w) :
    IsPF2Seq (smoothPF2 d ε w) := by
  have hfwd : ∀ (m : ℕ) (f : ℕ → ℝ), IsPF2Seq f →
      IsPF2Seq ((fun g k => g k + ε * g (k + 1))^[m] f) := by
    intro m; induction m with
    | zero => intro f hf; exact hf
    | succ m ih =>
      intro f hf; rw [Function.iterate_succ_apply']
      simpa [one_mul] using isPF2Seq_linear_step (ih f hf) zero_le_one hε
  have hbwd : ∀ (m : ℕ) (f : ℕ → ℝ), IsPF2Seq f →
      IsPF2Seq ((fun g k => g k + ε * (if k = 0 then 0 else g (k - 1)))^[m] f) := by
    intro m; induction m with
    | zero => intro f hf; exact hf
    | succ m ih =>
      intro f hf; rw [Function.iterate_succ_apply']
      simpa [one_mul] using isPF2Seq_backward_step (ih f hf) zero_le_one hε
  exact hfwd d _ (hbwd d w hw)

lemma smoothPF2_zero (d : ℕ) (w : ℕ → ℝ) : smoothPF2 d 0 w = w := by
  have h1 : ∀ (m : ℕ) (f : ℕ → ℝ), (fun g k => g k + (0 : ℝ) * g (k + 1))^[m] f = f := by
    intro m; induction m with
    | zero => intro f; rfl
    | succ m ih => intro f; rw [Function.iterate_succ_apply', ih]; funext k; simp
  have h2 : ∀ (m : ℕ) (f : ℕ → ℝ),
      (fun g k => g k + (0 : ℝ) * (if k = 0 then 0 else g (k - 1)))^[m] f = f := by
    intro m; induction m with
    | zero => intro f; rfl
    | succ m ih => intro f; rw [Function.iterate_succ_apply', ih]; funext k; simp
  dsimp only [smoothPF2]; rw [h2, h1]

lemma continuous_smoothPF2 (d : ℕ) (w : ℕ → ℝ) (k : ℕ) :
    Continuous (fun ε : ℝ => smoothPF2 d ε w k) := by
  have h1 : ∀ (m : ℕ) (F : ℝ → ℕ → ℝ), (∀ j, Continuous (fun ε => F ε j)) →
      ∀ j, Continuous (fun ε => ((fun g r => g r + ε * g (r + 1))^[m] (F ε)) j) := by
    intro m; induction m with
    | zero => intro F hF j; exact hF j
    | succ m ih =>
      intro F hF j
      have heq : (fun ε => ((fun g r => g r + ε * g (r + 1))^[m + 1] (F ε)) j) =
          fun ε => ((fun g r => g r + ε * g (r + 1))^[m] (F ε)) j +
            ε * ((fun g r => g r + ε * g (r + 1))^[m] (F ε)) (j + 1) := by
        funext ε; rw [Function.iterate_succ_apply']
      rw [heq]; exact (ih F hF j).add (continuous_id.mul (ih F hF (j + 1)))
  have h2 : ∀ (m : ℕ) (j : ℕ),
      Continuous (fun ε : ℝ => ((fun g r => g r + ε * (if r = 0 then 0 else g (r - 1)))^[m] w) j) := by
    intro m; induction m with
    | zero => intro j; exact continuous_const
    | succ m ih =>
      intro j
      have heq : (fun ε : ℝ => ((fun g r => g r + ε * (if r = 0 then 0 else g (r - 1)))^[m + 1] w) j) =
          fun ε => ((fun g r => g r + ε * (if r = 0 then 0 else g (r - 1)))^[m] w) j +
            ε * (if j = 0 then 0 else ((fun g r => g r + ε * (if r = 0 then 0 else g (r - 1)))^[m] w) (j - 1)) := by
        funext ε; rw [Function.iterate_succ_apply']
      rw [heq]
      have hcont_if : Continuous (fun ε : ℝ =>
          if j = 0 then (0 : ℝ) else ((fun g r => g r + ε * (if r = 0 then 0 else g (r - 1)))^[m] w) (j - 1)) := by
        split_ifs
        · exact continuous_const
        · exact ih (j - 1)
      exact (ih j).add (continuous_id.mul hcont_if)
  exact h1 d (fun ε => (fun g r => g r + ε * (if r = 0 then 0 else g (r - 1)))^[d] w) (h2 d) k

lemma smoothPF2_pos (d : ℕ) {ε : ℝ} (hε : 0 < ε) {w : ℕ → ℝ} (hnn : ∀ k, 0 ≤ w k)
    {k₀ : ℕ} (hk₀_le : k₀ ≤ d) (hk₀_pos : 0 < w k₀) {k : ℕ} (hk_le : k ≤ d) :
    0 < smoothPF2 d ε w k := by
  -- Backward steps spread positivity upward from `k₀` to `d` (specifically to `k₀ + m` after `m` steps).
  have hbwd_nn : ∀ (m : ℕ) (j : ℕ),
      0 ≤ ((fun g r => g r + ε * (if r = 0 then 0 else g (r - 1)))^[m] w) j := by
    intro m; induction m with
    | zero => exact hnn
    | succ m ih =>
      intro j; rw [Function.iterate_succ_apply']
      refine add_nonneg (ih j) (mul_nonneg (le_of_lt hε) ?_)
      split_ifs; exact le_rfl; exact ih (j - 1)
  have hbwd_pos : ∀ (m : ℕ) (j : ℕ), k₀ ≤ j → j ≤ k₀ + m →
      0 < ((fun g r => g r + ε * (if r = 0 then 0 else g (r - 1)))^[m] w) j := by
    intro m; induction m with
    | zero => intro j h1 h2; have hjk : j = k₀ := by omega
              rw [hjk]; exact hk₀_pos
    | succ m ih =>
      intro j h1 h2; rw [Function.iterate_succ_apply']
      by_cases hj : j ≤ k₀ + m
      · have hpos := ih j h1 hj
        have hnonneg : 0 ≤ ε * (if j = 0 then 0 else ((fun g r => g r + ε * (if r = 0 then 0 else g (r - 1)))^[m] w) (j - 1)) := by
          refine mul_nonneg (le_of_lt hε) ?_
          by_cases hj0 : j = 0
          · simp only [hj0, ↓reduceIte]; exact le_rfl
          · simp only [hj0, ↓reduceIte]; exact hbwd_nn m (j - 1)
        linarith
      · have hj_ne : j ≠ 0 := by omega
        simp only [hj_ne, ↓reduceIte]
        have hpos := ih (j - 1) (by omega) (by omega)
        linarith [hbwd_nn m j, mul_pos hε hpos]
  let w₁ := (fun g r => g r + ε * (if r = 0 then 0 else g (r - 1)))^[d] w
  have hw₁_nn : ∀ j, 0 ≤ w₁ j := hbwd_nn d
  have hw₁_d_pos : 0 < w₁ d := hbwd_pos d d hk₀_le (by omega)
  -- Forward steps spread positivity downward from `d` to `0`!
  have hfwd_nn : ∀ (m : ℕ) (j : ℕ), 0 ≤ ((fun g r => g r + ε * g (r + 1))^[m] w₁) j := by
    intro m; induction m with
    | zero => exact hw₁_nn
    | succ m ih =>
      intro j; rw [Function.iterate_succ_apply']
      exact add_nonneg (ih j) (mul_nonneg (le_of_lt hε) (ih (j + 1)))
  have hfwd_pos : ∀ (m : ℕ) (j : ℕ), d - m ≤ j → j ≤ d →
      0 < ((fun g r => g r + ε * g (r + 1))^[m] w₁) j := by
    intro m; induction m with
    | zero => intro j h1 h2; have hjd : j = d := by omega
              rw [hjd]; exact hw₁_d_pos
    | succ m ih =>
      intro j h1 h2; rw [Function.iterate_succ_apply']
      by_cases hj : d - m ≤ j
      · linarith [ih j hj h2, mul_nonneg (le_of_lt hε) (hfwd_nn m (j + 1))]
      · have hj1 : d - m ≤ j + 1 := by omega
        have hj2 : j + 1 ≤ d := by omega
        linarith [hfwd_nn m j, mul_pos hε (ih (j + 1) hj1 hj2)]
  exact hfwd_pos d k (by omega) hk_le

/-! ## Part 2: Weighted Polynomial Evaluation & Complex Diagonal Hermitian `PF₂` SOS -/

/-- Weighted evaluation of a real polynomial up to degree `d`:
`polyWeightEval d w P = ∑ m ∈ Finset.range (d + 1), w m * P.coeff m`. -/
def polyWeightEval (d : ℕ) (w : ℕ → ℝ) (P : Polynomial ℝ) : ℝ :=
  ∑ m ∈ Finset.range (d + 1), w m * P.coeff m

lemma polyWeightEval_add (d : ℕ) (w : ℕ → ℝ) (P Q : Polynomial ℝ) :
    polyWeightEval d w (P + Q) = polyWeightEval d w P + polyWeightEval d w Q := by
  simp only [polyWeightEval, Polynomial.coeff_add, mul_add, Finset.sum_add_distrib]

lemma polyWeightEval_C_mul (d : ℕ) (w : ℕ → ℝ) (c : ℝ) (P : Polynomial ℝ) :
    polyWeightEval d w (Polynomial.C c * P) = c * polyWeightEval d w P := by
  simp only [polyWeightEval, Polynomial.coeff_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => by ring

lemma polyWeightEval_finset_sum {ι : Type*} (d : ℕ) (w : ℕ → ℝ) (s : Finset ι)
    (f : ι → Polynomial ℝ) :
    polyWeightEval d w (∑ i ∈ s, f i) = ∑ i ∈ s, polyWeightEval d w (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [polyWeightEval]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, polyWeightEval_add, ih]

/-- Key linear-factor identity for `polyWeightEval`:
`polyWeightEval d w ((C b + C e * X) * P) = polyWeightEval d (fun k => b * w k + e * w (k + 1)) P`
whenever `P.natDegree + 1 ≤ d`! -/
lemma polyWeightEval_linear_mul {d : ℕ} (w : ℕ → ℝ) (b e : ℝ) (P : Polynomial ℝ)
    (hdeg : P.natDegree + 1 ≤ d) :
    polyWeightEval d w ((Polynomial.C b + Polynomial.C e * Polynomial.X) * P) =
    polyWeightEval d (fun k => b * w k + e * w (k + 1)) P := by
  unfold polyWeightEval
  have hcoeff (m : ℕ) : ((Polynomial.C b + Polynomial.C e * Polynomial.X) * P).coeff m =
      b * P.coeff m + (if m = 0 then 0 else e * P.coeff (m - 1)) := by
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul]
    cases m with
    | zero => simp
    | succ m => simp [Polynomial.coeff_X_mul]
  simp_rw [hcoeff, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ m ∈ Finset.range (d + 1), w m * (b * P.coeff m)) =
      ∑ m ∈ Finset.range (d + 1), b * w m * P.coeff m :=
    Finset.sum_congr rfl fun m _ => by ring
  have h2 : (∑ m ∈ Finset.range (d + 1), w m * (if m = 0 then 0 else e * P.coeff (m - 1))) =
      ∑ m ∈ Finset.range (d + 1), e * w (m + 1) * P.coeff m := by
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, mul_zero, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
    have htop : P.coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [Finset.sum_range_succ, htop, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => by ring

/-- Multiplying by a product of nonnegative linear factors preserves `IsPF2Seq`! -/
lemma isPF2Seq_prod_linear_weighted {d : ℕ} {bv ev : Fin d → ℝ}
    (hb : ∀ i, 0 ≤ bv i) (he : ∀ i, 0 ≤ ev i)
    {w : ℕ → ℝ} (hw : IsPF2Seq w) (s : Finset (Fin d)) :
    IsPF2Seq (fun r => polyWeightEval d (fun k => w (k + r))
      (∏ k ∈ s, (Polynomial.C (bv k) + Polynomial.C (ev k) * Polynomial.X))) := by
  classical
  induction s using Finset.induction generalizing w with
  | empty =>
    have heq : (fun r => polyWeightEval d (fun k => w (k + r)) 1) = w := by
      funext r
      unfold polyWeightEval
      rw [Finset.sum_eq_single 0]
      · simp
      · intro m _ hm; simp [Polynomial.coeff_one, hm]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h
    simpa only [Finset.prod_empty, heq] using hw
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hdeg : (∏ k ∈ s, (Polynomial.C (bv k) + Polynomial.C (ev k) * Polynomial.X)).natDegree + 1 ≤ d := by
      have hle : (∏ k ∈ s, (Polynomial.C (bv k) + Polynomial.C (ev k) * Polynomial.X)).natDegree ≤ s.card := by
        clear ih ha
        induction s using Finset.induction with
        | empty => simp
        | insert x t hx ih' =>
          rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
          have hlin : (Polynomial.C (bv x) + Polynomial.C (ev x) * Polynomial.X).natDegree ≤ 1 := by
            calc (Polynomial.C (bv x) + Polynomial.C (ev x) * Polynomial.X).natDegree
                ≤ max (Polynomial.C (bv x)).natDegree (Polynomial.C (ev x) * Polynomial.X).natDegree :=
                  Polynomial.natDegree_add_le _ _
              _ ≤ max 0 ((Polynomial.C (ev x)).natDegree + Polynomial.X.natDegree) := by
                  rw [Polynomial.natDegree_C]
                  exact max_le_max_left _ Polynomial.natDegree_mul_le
              _ = 1 := by simp
          calc ((Polynomial.C (bv x) + Polynomial.C (ev x) * Polynomial.X) *
                  ∏ k ∈ t, (Polynomial.C (bv k) + Polynomial.C (ev k) * Polynomial.X)).natDegree
              ≤ (Polynomial.C (bv x) + Polynomial.C (ev x) * Polynomial.X).natDegree +
                  (∏ k ∈ t, (Polynomial.C (bv k) + Polynomial.C (ev k) * Polynomial.X)).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ 1 + t.card := Nat.add_le_add hlin ih'
            _ = t.card + 1 := by omega
      have hcard_lt : s.card + 1 ≤ d := by
        have hsub : insert a s ⊆ Finset.univ := Finset.subset_univ _
        have hle' := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem ha, Finset.card_univ, Fintype.card_fin] at hle'
        exact hle'
      omega
    have heq : (fun r => polyWeightEval d (fun k => w (k + r))
        ((Polynomial.C (bv a) + Polynomial.C (ev a) * Polynomial.X) *
          ∏ k ∈ s, (Polynomial.C (bv k) + Polynomial.C (ev k) * Polynomial.X))) =
        (fun r => polyWeightEval d (fun k => (fun m => bv a * w m + ev a * w (m + 1)) (k + r))
          (∏ k ∈ s, (Polynomial.C (bv k) + Polynomial.C (ev k) * Polynomial.X))) := by
      funext r
      rw [polyWeightEval_linear_mul (fun k => w (k + r)) (bv a) (ev a) _ hdeg]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only
      have : k + 1 + r = k + r + 1 := by omega
      rw [this]
    rw [heq]
    exact ih (isPF2Seq_linear_step hw (hb a) (he a))

/-- **Part 2 Main Theorem — Complex Diagonal Hermitian `PF₂`-Weight `RR₂` (Exact SOS!)**:
For any `bv, ev : Fin d → ℝ` (`bv k, ev k ≥ 0`), any complex vectors `u, v : Fin d → ℂ`,
and ANY `PF₂` weight `w : ℕ → ℝ`, the weighted marginals of
`det(diag(bv_k + ev_k t) + x u u^* + y v v^*)` satisfy `M_a * M_d ≤ M_b * M_c`! -/
theorem diag_complex_pf2_rr2 {d : ℕ} (bv ev : Fin d → ℝ)
    (hb : ∀ i, 0 ≤ bv i) (he : ∀ i, 0 ≤ ev i)
    (u v : Fin d → ℂ) {w : ℕ → ℝ} (hw : IsPF2Seq w) :
    let P_all : Polynomial ℝ := ∏ k : Fin d, (Polynomial.C (bv k) + Polynomial.C (ev k) * Polynomial.X)
    let P_1 (i : Fin d) : Polynomial ℝ :=
      ∏ k ∈ Finset.univ.erase i, (Polynomial.C (bv k) + Polynomial.C (ev k) * Polynomial.X)
    let P_2 (i j : Fin d) : Polynomial ℝ :=
      ∏ k ∈ (Finset.univ.erase i).erase j, (Polynomial.C (bv k) + Polynomial.C (ev k) * Polynomial.X)
    let Ma : ℝ := polyWeightEval d w P_all
    let Mb : ℝ := ∑ i : Fin d, Complex.normSq (u i) * polyWeightEval d w (P_1 i)
    let Mc : ℝ := ∑ i : Fin d, Complex.normSq (v i) * polyWeightEval d w (P_1 i)
    let Md : ℝ := (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
      Complex.normSq (u i * v j - u j * v i) * polyWeightEval d w (P_2 i j)
    Ma * Md ≤ Mb * Mc := by
  intro P_all P_1 P_2 Ma Mb Mc Md
  let A : Fin d → ℝ := fun i => polyWeightEval d w (P_1 i)
  have hlag := complex_weighted_lagrange_id A u v
  -- Show `A i * A j - Ma * polyWeightEval d w (P_2 i j) ≥ 0` for every `i ≠ j`!
  have hpair (i j : Fin d) (hij : j ∈ Finset.univ.erase i) :
      0 ≤ A i * A j - Ma * polyWeightEval d w (P_2 i j) := by
    have hji : j ≠ i := (Finset.mem_erase.mp hij).1
    have hi_in : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
    let S (r : ℕ) : ℝ := polyWeightEval d (fun k => w (k + r)) (P_2 i j)
    have hS_pf2 : IsPF2Seq S := isPF2Seq_prod_linear_weighted hb he hw ((Finset.univ.erase i).erase j)
    have hS_lc : S 0 * S 2 ≤ S 1 * S 1 := hS_pf2.2 0 1 1 (Nat.zero_le 1)
    have hP2_deg : (P_2 i j).natDegree + 2 ≤ d := by
      have hcard : ((Finset.univ.erase i).erase j).card + 2 = d := by
        rw [Finset.card_erase_of_mem hij, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]
        have hd2 : 2 ≤ d := by
          have : ({i, j} : Finset (Fin d)).card ≤ (Finset.univ : Finset (Fin d)).card :=
            Finset.card_le_card (Finset.subset_univ _)
          rw [Finset.card_pair hji.symm, Finset.card_univ, Fintype.card_fin] at this
          exact this
        omega
      have hle : (P_2 i j).natDegree ≤ ((Finset.univ.erase i).erase j).card := by
        have hgen : ∀ s : Finset (Fin d),
            (∏ k ∈ s, (Polynomial.C (bv k) + Polynomial.C (ev k) * Polynomial.X)).natDegree ≤ s.card := by
          intro s; classical
          induction s using Finset.induction with
          | empty => simp
          | insert x t hx ih =>
            rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
            have hlin : (Polynomial.C (bv x) + Polynomial.C (ev x) * Polynomial.X).natDegree ≤ 1 := by
              calc (Polynomial.C (bv x) + Polynomial.C (ev x) * Polynomial.X).natDegree
                  ≤ max (Polynomial.C (bv x)).natDegree (Polynomial.C (ev x) * Polynomial.X).natDegree :=
                    Polynomial.natDegree_add_le _ _
                _ ≤ max 0 ((Polynomial.C (ev x)).natDegree + Polynomial.X.natDegree) := by
                    rw [Polynomial.natDegree_C]
                    exact max_le_max_left _ Polynomial.natDegree_mul_le
                _ = 1 := by simp
            calc _ ≤ (Polynomial.C (bv x) + Polynomial.C (ev x) * Polynomial.X).natDegree +
                    (∏ k ∈ t, (Polynomial.C (bv k) + Polynomial.C (ev k) * Polynomial.X)).natDegree :=
                  Polynomial.natDegree_mul_le
              _ ≤ 1 + t.card := Nat.add_le_add hlin ih
              _ = t.card + 1 := by omega
        exact hgen _
      omega
    have hP1i : P_1 i = (Polynomial.C (bv j) + Polynomial.C (ev j) * Polynomial.X) * P_2 i j := by
      dsimp only [P_1, P_2]
      exact (Finset.mul_prod_erase (Finset.univ.erase i) _ hij).symm
    have hP1j : P_1 j = (Polynomial.C (bv i) + Polynomial.C (ev i) * Polynomial.X) * P_2 i j := by
      dsimp only [P_1, P_2]
      rw [Finset.erase_right_comm]
      exact (Finset.mul_prod_erase (Finset.univ.erase j) _ hi_in).symm
    have hPall : P_all = (Polynomial.C (bv i) + Polynomial.C (ev i) * Polynomial.X) * P_1 i := by
      dsimp only [P_all, P_1]
      exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
    have hP1i_deg : (P_1 i).natDegree + 1 ≤ d := by
      rw [hP1i]
      have hlin : (Polynomial.C (bv j) + Polynomial.C (ev j) * Polynomial.X).natDegree ≤ 1 := by
        calc (Polynomial.C (bv j) + Polynomial.C (ev j) * Polynomial.X).natDegree
            ≤ max (Polynomial.C (bv j)).natDegree (Polynomial.C (ev j) * Polynomial.X).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ ≤ max 0 ((Polynomial.C (ev j)).natDegree + Polynomial.X.natDegree) := by
              rw [Polynomial.natDegree_C]
              exact max_le_max_left _ Polynomial.natDegree_mul_le
          _ = 1 := by simp
      have hmul := Polynomial.natDegree_mul_le (p := Polynomial.C (bv j) + Polynomial.C (ev j) * Polynomial.X) (q := P_2 i j)
      omega
    have hAi : A i = bv j * S 0 + ev j * S 1 := by
      dsimp only [A, S]
      rw [hP1i, polyWeightEval_linear_mul w (bv j) (ev j) (P_2 i j) (by omega)]
      simp only [polyWeightEval, add_mul, Finset.sum_add_distrib, Finset.mul_sum, add_zero]
      congr 1 <;> refine Finset.sum_congr rfl fun m _ => by ring
    have hAj : A j = bv i * S 0 + ev i * S 1 := by
      dsimp only [A, S]
      rw [hP1j, polyWeightEval_linear_mul w (bv i) (ev i) (P_2 i j) (by omega)]
      simp only [polyWeightEval, add_mul, Finset.sum_add_distrib, Finset.mul_sum, add_zero]
      congr 1 <;> refine Finset.sum_congr rfl fun m _ => by ring
    have hMa : Ma = bv i * bv j * S 0 + (bv i * ev j + bv j * ev i) * S 1 + ev i * ev j * S 2 := by
      dsimp only [Ma, S]
      rw [hPall, polyWeightEval_linear_mul w (bv i) (ev i) (P_1 i) hP1i_deg,
          hP1i, polyWeightEval_linear_mul _ (bv j) (ev j) (P_2 i j) (by omega)]
      simp only [polyWeightEval, add_zero]
      have hring : ∀ m : ℕ,
          (bv j * (bv i * w m + ev i * w (m + 1)) + ev j * (bv i * w (m + 1) + ev i * w (m + 1 + 1))) *
            (P_2 i j).coeff m =
          bv i * bv j * (w m * (P_2 i j).coeff m) +
            ((bv i * ev j + bv j * ev i) * (w (m + 1) * (P_2 i j).coeff m) +
              ev i * ev j * (w (m + 2) * (P_2 i j).coeff m)) := by
        intro m; ring
      have hsum := Finset.sum_congr rfl fun m (_ : m ∈ Finset.range (d + 1)) => hring m
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      linarith
    have hB : polyWeightEval d w (P_2 i j) = S 0 := by
      dsimp only [S, polyWeightEval]; simp only [add_zero]
    rw [hAi, hAj, hMa, hB]
    have hdiff : (bv j * S 0 + ev j * S 1) * (bv i * S 0 + ev i * S 1) -
        (bv i * bv j * S 0 + (bv i * ev j + bv j * ev i) * S 1 + ev i * ev j * S 2) * S 0 =
        ev i * ev j * (S 1 * S 1 - S 0 * S 2) := by ring
    rw [hdiff]
    exact mul_nonneg (mul_nonneg (he i) (he j)) (by linarith)
  have hdefect : Mb * Mc - Ma * Md =
      Complex.normSq (∑ i : Fin d, (A i : ℂ) * starRingEnd ℂ (u i) * v i) +
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        (A i * A j - Ma * polyWeightEval d w (P_2 i j)) * Complex.normSq (u i * v j - u j * v i) := by
    dsimp only [Mb, Mc, Md]
    have hMb : (∑ i : Fin d, Complex.normSq (u i) * A i) = ∑ i : Fin d, A i * Complex.normSq (u i) :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hMc : (∑ i : Fin d, Complex.normSq (v i) * A i) = ∑ i : Fin d, A i * Complex.normSq (v i) :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hlag' : (∑ i : Fin d, Complex.normSq (u i) * A i) * (∑ i : Fin d, Complex.normSq (v i) * A i) =
        Complex.normSq (∑ i : Fin d, (A i : ℂ) * starRingEnd ℂ (u i) * v i) +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
          A i * A j * Complex.normSq (u i * v j - u j * v i) := by
      rw [hMb, hMc]
      simp only [RCLike.star_def] at hlag
      linarith [hlag]
    change (∑ i : Fin d, Complex.normSq (u i) * A i) * (∑ i : Fin d, Complex.normSq (v i) * A i) - _ = _
    rw [hlag']
    have hsub :
        (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
            A i * A j * Complex.normSq (u i * v j - u j * v i)) -
          Ma * ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
            Complex.normSq (u i * v j - u j * v i) * polyWeightEval d w (P_2 i j)) =
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
          (A i * A j - Ma * polyWeightEval d w (P_2 i j)) * Complex.normSq (u i * v j - u j * v i) := by
      rw [← mul_assoc, mul_comm Ma (1 / 2 : ℝ), mul_assoc, ← mul_sub]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hsum_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
      (A i * A j - Ma * polyWeightEval d w (P_2 i j)) * Complex.normSq (u i * v j - u j * v i) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj =>
      mul_nonneg (hpair i j hj) (Complex.normSq_nonneg _))
  linarith [Complex.normSq_nonneg (∑ i : Fin d, (A i : ℂ) * starRingEnd ℂ (u i) * v i)]

/-! ## Part 3: Bivariate Real-Stable `PF₂`-Weight `RR₂` (Simple Roots & General Nuij Limit) -/

private lemma eval_dd_of_lagrange' {d : ℕ} (bv ev : Fin d → ℝ) (u v : Fin d → ℂ) (t : ℝ)
    (at_ bt ct dt : ℝ) (pt : ℂ)
    (ha_eq : at_ = ∏ j : Fin d, (bv j + ev j * t))
    (hb_eq : bt = ∑ i : Fin d, Complex.normSq (u i) * ∏ j ∈ Finset.univ.erase i, (bv j + ev j * t))
    (hc_eq : ct = ∑ i : Fin d, Complex.normSq (v i) * ∏ j ∈ Finset.univ.erase i, (bv j + ev j * t))
    (hp_eq : pt = ∑ i : Fin d, starRingEnd ℂ (u i) * v i *
      ((∏ j ∈ Finset.univ.erase i, (bv j + ev j * t) : ℝ) : ℂ))
    (hray : bt * ct - at_ * dt = Complex.normSq pt)
    (ha_ne : at_ ≠ 0) :
    dt = (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
      Complex.normSq (u i * v j - u j * v i) *
      ∏ k ∈ (Finset.univ.erase i).erase j, (bv k + ev k * t) := by
  let wt : Fin d → ℝ := fun i => ∏ j ∈ Finset.univ.erase i, (bv j + ev j * t)
  have hlag := complex_weighted_lagrange_id wt u v
  have hpt : ∑ i : Fin d, (wt i : ℂ) * starRingEnd ℂ (u i) * v i = pt := by
    rw [hp_eq]; refine Finset.sum_congr rfl fun i _ => by ring
  have hprod_pair : ∀ i : Fin d, ∀ j ∈ Finset.univ.erase i,
      wt i * wt j = at_ * ∏ k ∈ (Finset.univ.erase i).erase j, (bv k + ev k * t) := by
    intro i j hj
    have h1 : wt i = (bv j + ev j * t) * ∏ k ∈ (Finset.univ.erase i).erase j, (bv k + ev k * t) :=
      (Finset.mul_prod_erase (Finset.univ.erase i) (fun k => bv k + ev k * t) hj).symm
    have h2 : at_ = (bv j + ev j * t) * wt j := by
      rw [ha_eq]; exact (Finset.mul_prod_erase Finset.univ (fun k => bv k + ev k * t) (Finset.mem_univ j)).symm
    rw [h1, h2]; ring
  have hbc : bt * ct = (∑ i : Fin d, wt i * Complex.normSq (u i)) *
      (∑ j : Fin d, wt j * Complex.normSq (v j)) := by
    rw [hb_eq, hc_eq]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hdiff : at_ * dt = (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
      wt i * wt j * Complex.normSq (u i * v j - u j * v i) := by
    simp only [RCLike.star_def] at hlag
    rw [hpt] at hlag; linarith [hbc, hray, hlag]
  have hrhs : (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
      wt i * wt j * Complex.normSq (u i * v j - u j * v i) =
      at_ * ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        Complex.normSq (u i * v j - u j * v i) *
        ∏ k ∈ (Finset.univ.erase i).erase j, (bv k + ev k * t)) := by
    rw [← mul_assoc, mul_comm at_ (1 / 2 : ℝ), mul_assoc]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hprod_pair i j hj]; ring
  rw [hrhs] at hdiff
  exact mul_left_cancel₀ ha_ne hdiff

/-- **Simple-Root Bivariate Real-Stable `PF₂`-Weight `RR₂`**:
For any simple-root bivariate real-stable `(a, b, c, dd)` with `a = ∏ (bv_i + ev_i X)`
(`bv_i, ev_i > 0`, distinct roots) and ANY `IsPF2Seq w`:
`polyWeightEval d w a * polyWeightEval d w dd ≤ polyWeightEval d w b * polyWeightEval d w c`. -/
theorem realStable_bivar_simple_pf2_rr2 {d : ℕ} (bv ev : Fin d → ℝ)
    (hbv : ∀ i, 0 < bv i) (hev : ∀ i, 0 < ev i)
    (hinj : Function.Injective (fun i => -bv i / ev i))
    (b c dd : Polynomial ℝ)
    (hb_deg : b = 0 ∨ b.natDegree < d)
    (hc_deg : c = 0 ∨ c.natDegree < d)
    (hdd_deg : dd = 0 ∨ dd.natDegree + 2 ≤ d)
    (hres_b : ∀ i, 0 ≤ ev i * b.eval (-bv i / ev i) /
      (∏ j : Fin d, (Polynomial.C (bv j) + Polynomial.C (ev j) * Polynomial.X)).derivative.eval (-bv i / ev i))
    (hres_c : ∀ i, 0 ≤ ev i * c.eval (-bv i / ev i) /
      (∏ j : Fin d, (Polynomial.C (bv j) + Polynomial.C (ev j) * Polynomial.X)).derivative.eval (-bv i / ev i))
    (hray : ∀ t : ℝ, 0 ≤ b.eval t * c.eval t -
      (∏ j : Fin d, (Polynomial.C (bv j) + Polynomial.C (ev j) * Polynomial.X)).eval t * dd.eval t)
    {w : ℕ → ℝ} (hw : IsPF2Seq w) :
    let a : Polynomial ℝ := ∏ j : Fin d, (Polynomial.C (bv j) + Polynomial.C (ev j) * Polynomial.X)
    polyWeightEval d w a * polyWeightEval d w dd ≤ polyWeightEval d w b * polyWeightEval d w c := by
  intro a
  by_cases hd0 : d = 0
  · subst hd0
    have hdd0 : dd = 0 := by rcases hdd_deg with rfl | h; rfl; omega
    have hb0 : b = 0 := by rcases hb_deg with rfl | h; rfl; omega
    have hc0 : c = 0 := by rcases hc_deg with rfl | h; rfl; omega
    simp [hdd0, hb0, hc0, polyWeightEval]
  let r : Fin d → ℝ := fun i => -bv i / ev i
  have he_ne : ∀ i, ev i ≠ 0 := fun i => ne_of_gt (hev i)
  let Δ : Polynomial ℝ := b * c - a * dd
  have hΔ_nn : ∀ t : ℝ, 0 ≤ Δ.eval t := fun t => by simp only [Δ, Polynomial.eval_sub, Polynomial.eval_mul]; exact hray t
  obtain ⟨p, hp_deg_le, hp_eq⟩ := nonneg_poly_eq_normSq_eval Δ hΔ_nn
  have ha_deg : a.natDegree ≤ d := by
    have hgen : ∀ s : Finset (Fin d),
        (∏ j ∈ s, (Polynomial.C (bv j) + Polynomial.C (ev j) * Polynomial.X)).natDegree ≤ s.card := by
      intro s; classical
      induction s using Finset.induction with
      | empty => simp
      | insert x t hx ih =>
        rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
        have hlin : (Polynomial.C (bv x) + Polynomial.C (ev x) * Polynomial.X).natDegree ≤ 1 := by
          calc _ ≤ max (Polynomial.C (bv x)).natDegree (Polynomial.C (ev x) * Polynomial.X).natDegree :=
                Polynomial.natDegree_add_le _ _
            _ ≤ max 0 ((Polynomial.C (ev x)).natDegree + Polynomial.X.natDegree) := by
                rw [Polynomial.natDegree_C]; exact max_le_max_left _ Polynomial.natDegree_mul_le
            _ = 1 := by simp
        calc _ ≤ (Polynomial.C (bv x) + Polynomial.C (ev x) * Polynomial.X).natDegree +
                (∏ j ∈ t, (Polynomial.C (bv j) + Polynomial.C (ev j) * Polynomial.X)).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 1 + t.card := Nat.add_le_add hlin ih
          _ = t.card + 1 := by omega
    simpa [a] using hgen Finset.univ
  have hp_deg : p = 0 ∨ p.natDegree < d := by
    by_cases hp0 : p = 0
    · exact Or.inl hp0
    · right
      have hΔ_deg : Δ.natDegree < 2 * d := by
        have hbc : (b * c).natDegree < 2 * d := by
          rcases hb_deg with rfl | hbd
          · simp; omega
          · rcases hc_deg with rfl | hcd
            · simp; omega
            · calc (b * c).natDegree ≤ b.natDegree + c.natDegree := Polynomial.natDegree_mul_le
                _ < 2 * d := by omega
        have had : (a * dd).natDegree < 2 * d := by
          rcases hdd_deg with rfl | hdd
          · simp; omega
          · calc (a * dd).natDegree ≤ a.natDegree + dd.natDegree := Polynomial.natDegree_mul_le
              _ < 2 * d := by omega
        calc Δ.natDegree ≤ max (b * c).natDegree (a * dd).natDegree := Polynomial.natDegree_sub_le _ _
          _ < 2 * d := max_lt hbc had
      omega
  have ha_deriv_ne : ∀ i : Fin d, a.derivative.eval (r i) ≠ 0 := by
    intro i
    have hprod_d : a.derivative.eval (r i) = ev i * ∏ j ∈ Finset.univ.erase i, (bv j + ev j * r i) := by
      have h1 := prod_linear_deriv_eval bv ev he_ne i
      simpa only [a, r] using h1
    rw [hprod_d]
    refine mul_ne_zero (he_ne i) (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    intro h0
    have hr_eq : r i = r j := by
      dsimp only [r]
      have : ev j * (-bv i / ev i) = -bv j := by linarith
      field_simp [he_ne i, he_ne j] at this ⊢; linarith
    exact hji (hinj hr_eq).symm
  have ha_root : ∀ i : Fin d, a.eval (r i) = 0 := fun i => by
    have hev_prod : a.eval (r i) = ∏ j : Fin d, (bv j + ev j * r i) := by
      dsimp only [a]
      exact (map_prod (Polynomial.evalRingHom (r i)) _ Finset.univ).trans
        (Finset.prod_congr rfl fun j _ => by simp)
    rw [hev_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    dsimp only [r]; field_simp [he_ne i]; ring
  let α : Fin d → ℝ := fun i => ev i * b.eval (r i) / a.derivative.eval (r i)
  let β : Fin d → ℝ := fun i => ev i * c.eval (r i) / a.derivative.eval (r i)
  let γ : Fin d → ℂ := fun i => ((ev i : ℝ) : ℂ) * p.eval (r i : ℂ) / ((a.derivative.eval (r i) : ℝ) : ℂ)
  have hαβ_eq_γ : ∀ i : Fin d, α i * β i = Complex.normSq (γ i) := fun i => by
    have hΔr : Δ.eval (r i) = b.eval (r i) * c.eval (r i) := by
      simp only [Δ, Polynomial.eval_sub, Polynomial.eval_mul, ha_root i, zero_mul, sub_zero]
    have hp_r : Complex.normSq (p.eval (r i : ℂ)) = b.eval (r i) * c.eval (r i) := by
      rw [← hΔr]; exact (hp_eq (r i)).symm
    dsimp only [α, β, γ]
    rw [Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal, hp_r]
    field_simp [ha_deriv_ne i]
  let u : Fin d → ℂ := fun i => ((Real.sqrt (α i) : ℝ) : ℂ)
  let v : Fin d → ℂ := fun i =>
    if α i = 0 then ((Real.sqrt (β i) : ℝ) : ℂ)
    else γ i / ((Real.sqrt (α i) : ℝ) : ℂ)
  have hu_ns : ∀ i : Fin d, Complex.normSq (u i) = α i := fun i => by
    dsimp only [u]; rw [Complex.normSq_ofReal, Real.mul_self_sqrt (hres_b i)]
  have hv_ns : ∀ i : Fin d, Complex.normSq (v i) = β i := fun i => by
    dsimp only [v]
    split_ifs with h0
    · rw [Complex.normSq_ofReal, Real.mul_self_sqrt (hres_c i)]
    · rw [Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt (hres_b i), ← hαβ_eq_γ i]
      exact mul_div_cancel_left₀ (β i) h0
  have huv_eq : ∀ i : Fin d, starRingEnd ℂ (u i) * v i = γ i := fun i => by
    dsimp only [u, v]
    rw [Complex.conj_ofReal]
    split_ifs with h0
    · rw [h0, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
      have hγ0 : Complex.normSq (γ i) = 0 := by rw [← hαβ_eq_γ i, h0, zero_mul]
      exact (Complex.normSq_eq_zero.mp hγ0).symm
    · have hsq_ne : ((Real.sqrt (α i) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hres_b i) (Ne.symm h0)))
      exact mul_div_cancel₀ _ hsq_ne
  let P_1 (i : Fin d) : Polynomial ℝ :=
    ∏ k ∈ Finset.univ.erase i, (Polynomial.C (bv k) + Polynomial.C (ev k) * Polynomial.X)
  let P_2 (i j : Fin d) : Polynomial ℝ :=
    ∏ k ∈ (Finset.univ.erase i).erase j, (Polynomial.C (bv k) + Polynomial.C (ev k) * Polynomial.X)
  have hb_poly : b = ∑ i : Fin d, Polynomial.C (Complex.normSq (u i)) * P_1 i := by
    have hlag_all := lagrange_interp_linear_factors bv ev he_ne hinj (b.map (algebraMap ℝ ℂ))
      (by rcases hb_deg with rfl | h; exact Or.inl (by simp); right; rwa [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ))])
    dsimp only at hlag_all
    refine Polynomial.map_injective (algebraMap ℝ ℂ) (RingHom.injective _) ?_
    rw [hlag_all, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_C]
    congr 1
    · have hbr : (b.map (algebraMap ℝ ℂ)).eval ((r i : ℝ) : ℂ) = ((b.eval (r i) : ℝ) : ℂ) := by
        rw [Polynomial.eval_map]
        exact (Polynomial.hom_eval₂ b (RingHom.id ℝ) (algebraMap ℝ ℂ) (r i)).symm
      rw [hbr, hu_ns i]; dsimp only [α, a, r]; congr 1
      have hprod : (∏ j : Fin d, (Polynomial.C (bv j) + Polynomial.C (ev j) * Polynomial.X)) =
          ∏ j : Fin d, (Polynomial.X * Polynomial.C (ev j) + Polynomial.C (bv j)) :=
        Finset.prod_congr rfl fun _ _ => by ring
      rw [hprod]; simp only [Complex.coe_algebraMap]; push_cast; ring
    · simp only [P_1, Polynomial.map_prod, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X]; rfl
  have hc_poly : c = ∑ i : Fin d, Polynomial.C (Complex.normSq (v i)) * P_1 i := by
    have hlag_all := lagrange_interp_linear_factors bv ev he_ne hinj (c.map (algebraMap ℝ ℂ))
      (by rcases hc_deg with rfl | h; exact Or.inl (by simp); right; rwa [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ))])
    dsimp only at hlag_all
    refine Polynomial.map_injective (algebraMap ℝ ℂ) (RingHom.injective _) ?_
    rw [hlag_all, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_C]
    congr 1
    · have hcr : (c.map (algebraMap ℝ ℂ)).eval ((r i : ℝ) : ℂ) = ((c.eval (r i) : ℝ) : ℂ) := by
        rw [Polynomial.eval_map]
        exact (Polynomial.hom_eval₂ c (RingHom.id ℝ) (algebraMap ℝ ℂ) (r i)).symm
      rw [hcr, hv_ns i]; dsimp only [β, a, r]; congr 1
      have hprod : (∏ j : Fin d, (Polynomial.C (bv j) + Polynomial.C (ev j) * Polynomial.X)) =
          ∏ j : Fin d, (Polynomial.X * Polynomial.C (ev j) + Polynomial.C (bv j)) :=
        Finset.prod_congr rfl fun _ _ => by ring
      rw [hprod]; simp only [Complex.coe_algebraMap]; push_cast; ring
    · simp only [P_1, Polynomial.map_prod, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X]; rfl
  have hdd_poly : dd = Polynomial.C (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
      Polynomial.C (Complex.normSq (u i * v j - u j * v i)) * P_2 i j := by
    -- Agree on all `t ≥ 0` (infinitely many points, where `a.eval t > 0`), hence equal as polynomials!
    let RHS : Polynomial ℝ := Polynomial.C (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
      Polynomial.C (Complex.normSq (u i * v j - u j * v i)) * P_2 i j
    have heq_pos : ∀ t : ℝ, 0 ≤ t → dd.eval t = RHS.eval t := by
      intro t ht
      have hat_eq : a.eval t = ∏ j : Fin d, (bv j + ev j * t) := by
        dsimp only [a]
        exact (map_prod (Polynomial.evalRingHom t) _ Finset.univ).trans
          (Finset.prod_congr rfl fun j _ => by simp)
      have hat_ne : a.eval t ≠ 0 := by
        rw [hat_eq]
        exact Finset.prod_ne_zero_iff.mpr fun j _ => ne_of_gt (by nlinarith [hbv j, hev j])
      have hbt_eq : b.eval t = ∑ i : Fin d, Complex.normSq (u i) * ∏ j ∈ Finset.univ.erase i, (bv j + ev j * t) := by
        conv_lhs => rw [hb_poly]
        rw [poly_eval_finset_sum']
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, P_1, poly_eval_finset_prod',
          Polynomial.eval_add, Polynomial.eval_X]
      have hct_eq : c.eval t = ∑ i : Fin d, Complex.normSq (v i) * ∏ j ∈ Finset.univ.erase i, (bv j + ev j * t) := by
        conv_lhs => rw [hc_poly]
        rw [poly_eval_finset_sum']
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, P_1, poly_eval_finset_prod',
          Polynomial.eval_add, Polynomial.eval_X]
      have hpt_eq : p.eval (t : ℂ) = ∑ i : Fin d, starRingEnd ℂ (u i) * v i *
          ((∏ j ∈ Finset.univ.erase i, (bv j + ev j * t) : ℝ) : ℂ) := by
        have hlag_all := lagrange_interp_linear_factors bv ev he_ne hinj p hp_deg
        dsimp only at hlag_all
        conv_lhs => rw [hlag_all]
        rw [poly_eval_finset_sum']
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, poly_eval_finset_prod',
          Polynomial.eval_add, Polynomial.eval_X, huv_eq i, Complex.ofReal_prod]
        dsimp only [γ, r, a]
        congr 1
        · ring
        · refine Finset.prod_congr rfl fun j _ => by push_cast; rfl
      have hdd_t := eval_dd_of_lagrange' bv ev u v t (a.eval t) (b.eval t) (c.eval t) (dd.eval t)
        (p.eval (t : ℂ)) hat_eq hbt_eq hct_eq hpt_eq (by simpa [Δ] using hp_eq t) hat_ne
      rw [hdd_t]
      dsimp only [RHS]
      rw [Polynomial.eval_mul, Polynomial.eval_C, poly_eval_finset_sum']
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [poly_eval_finset_sum']
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, P_2, poly_eval_finset_prod',
        Polynomial.eval_add, Polynomial.eval_X]
    -- Two polynomials agreeing on all `t ≥ 0` are equal (`dd - RHS` has infinitely many roots)!
    by_contra hne
    have hsub_ne : dd - RHS ≠ 0 := sub_ne_zero.mpr hne
    have hinf : Set.Infinite {t : ℝ | (dd - RHS).eval t = 0} :=
      (Set.Ici_infinite (0 : ℝ)).mono fun t ht => by simp [heq_pos t ht]
    have hfin : {t : ℝ | (dd - RHS).eval t = 0}.Finite := by
      have hsub : {t : ℝ | (dd - RHS).eval t = 0} ⊆ ((dd - RHS).roots.toFinset : Set ℝ) := by
        intro t ht
        exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsub_ne).mpr ht))
      exact (Finset.finite_toSet _).subset hsub
    exact hinf hfin
  -- Apply `polyWeightEval d w` to `hb_poly, hc_poly, hdd_poly` and close with `diag_complex_pf2_rr2`!
  have hMb : polyWeightEval d w b = ∑ i : Fin d, Complex.normSq (u i) * polyWeightEval d w (P_1 i) := by
    rw [hb_poly, polyWeightEval_finset_sum]
    refine Finset.sum_congr rfl fun i _ => polyWeightEval_C_mul d w _ _
  have hMc : polyWeightEval d w c = ∑ i : Fin d, Complex.normSq (v i) * polyWeightEval d w (P_1 i) := by
    rw [hc_poly, polyWeightEval_finset_sum]
    refine Finset.sum_congr rfl fun i _ => polyWeightEval_C_mul d w _ _
  have hMd : polyWeightEval d w dd = (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
      Complex.normSq (u i * v j - u j * v i) * polyWeightEval d w (P_2 i j) := by
    rw [hdd_poly, polyWeightEval_C_mul, polyWeightEval_finset_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [polyWeightEval_finset_sum]
    refine Finset.sum_congr rfl fun j _ => polyWeightEval_C_mul d w _ _
  rw [hMb, hMc, hMd]
  exact diag_complex_pf2_rr2 bv ev (fun i => le_of_lt (hbv i)) (fun i => le_of_lt (hev i)) u v hw

/-- Continuity of `ε ↦ (nuijIter ε k p).coeff m`. -/
private lemma continuous_nuijIter_coeff (p : Polynomial ℝ) (k m : ℕ) :
    Continuous (fun ε : ℝ => (nuijIter ε k p).coeff m) := by
  induction k generalizing m with
  | zero => simpa [nuijIter] using continuous_const
  | succ k ih =>
    have heq : (fun ε : ℝ => (nuijIter ε (k + 1) p).coeff m) =
        fun ε => (nuijIter ε k p).coeff m + ε * ((nuijIter ε k p).coeff (m + 1) * ((m : ℝ) + 1)) := by
      funext ε
      simp only [nuijIter, nuijStep, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
    rw [heq]
    exact (ih m).add (continuous_id.mul ((ih (m + 1)).mul continuous_const))

/-- **Part 3 Main Theorem — General Bivariate Real-Stable `PF₂`-Weight `RR₂` (All Degrees `d`)**:
For ANY bivariate real-stable `(a, b, c, dd)` with `a` having nonnegative coefficients,
`a.natDegree = d`, `0 < a.eval 0`, `b, c` of degree `< d`, `dd` of degree `≤ d - 2`,
and ANY `IsPF2Seq w`:
`polyWeightEval d w a * polyWeightEval d w dd ≤ polyWeightEval d w b * polyWeightEval d w c`! -/
theorem realStable_bivar_pf2_rr2 {d : ℕ} (a b c dd : Polynomial ℝ)
    (hRS : IsBivarRealStable a b c dd)
    (ha_uhp : ∀ t : ℂ, 0 < t.im → (a.map (algebraMap ℝ ℂ)).eval t ≠ 0)
    (ha_nn : ∀ k, 0 ≤ a.coeff k)
    (ha_deg : a.natDegree = d)
    (ha0 : 0 < a.eval 0)
    (hb_deg : b = 0 ∨ b.natDegree < d)
    (hc_deg : c = 0 ∨ c.natDegree < d)
    (hdd_deg : dd = 0 ∨ dd.natDegree + 2 ≤ d)
    {w : ℕ → ℝ} (hw : IsPF2Seq w) :
    polyWeightEval d w a * polyWeightEval d w dd ≤ polyWeightEval d w b * polyWeightEval d w c := by
  by_cases hd0 : d = 0
  · subst hd0
    have hdd0 : dd = 0 := by rcases hdd_deg with rfl | h; rfl; omega
    have hb0 : b = 0 := by rcases hb_deg with rfl | h; rfl; omega
    have hc0 : c = 0 := by rcases hc_deg with rfl | h; rfl; omega
    simp [hdd0, hb0, hc0, polyWeightEval]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have ha_ne : a ≠ 0 := fun h0 => by rw [h0, Polynomial.eval_zero] at ha0; exact lt_irrefl 0 ha0
  have hpos_eps (ε : ℝ) (hε : 0 < ε) :
      polyWeightEval d w (nuijIter ε d a) * polyWeightEval d w (nuijIter ε d dd) ≤
        polyWeightEval d w (nuijIter ε d b) * polyWeightEval d w (nuijIter ε d c) := by
    let a' := nuijIter ε d a
    let b' := nuijIter ε d b
    let c' := nuijIter ε d c
    let dd' := nuijIter ε d dd
    have hRS' : IsBivarRealStable a' b' c' dd' := by
      have hiter : ∀ k, IsBivarRealStable (nuijIter ε k a) (nuijIter ε k b) (nuijIter ε k c) (nuijIter ε k dd) := by
        intro k; induction k with
        | zero => exact hRS
        | succ k ih => exact nuij_step_isBivarRealStable ih hε
      exact hiter d
    have hsep := nuijIter_simple_neg_roots ha_ne ha_nn ha0 ha_uhp hε
    rw [ha_deg] at hsep
    obtain ⟨hdeg', hlead_pos, hsp', hroots_neg, hnodup⟩ := hsep
    have hdeg_le : ∀ (k : ℕ) (p : Polynomial ℝ), (nuijIter ε k p).natDegree ≤ p.natDegree := by
      intro k p; induction k with
      | zero => exact le_rfl
      | succ k ih => exact (nuijStep_natDegree_le _ ε).trans ih
    have hb'_deg : b' = 0 ∨ b'.natDegree < d := by
      rcases hb_deg with rfl | h; exact Or.inl (by
        have hz : ∀ k, nuijIter ε k 0 = 0 := fun k => by induction k with | zero => rfl | succ k ih => simp [nuijIter, nuijStep, ih]
        exact hz d)
      exact Or.inr (lt_of_le_of_lt (hdeg_le d b) h)
    have hc'_deg : c' = 0 ∨ c'.natDegree < d := by
      rcases hc_deg with rfl | h; exact Or.inl (by
        have hz : ∀ k, nuijIter ε k 0 = 0 := fun k => by induction k with | zero => rfl | succ k ih => simp [nuijIter, nuijStep, ih]
        exact hz d)
      exact Or.inr (lt_of_le_of_lt (hdeg_le d c) h)
    have hdd'_deg : dd' = 0 ∨ dd'.natDegree + 2 ≤ d := by
      rcases hdd_deg with rfl | h; exact Or.inl (by
        have hz : ∀ k, nuijIter ε k 0 = 0 := fun k => by induction k with | zero => rfl | succ k ih => simp [nuijIter, nuijStep, ih]
        exact hz d)
      exact Or.inr (by have := hdeg_le d dd; dsimp only [dd']; omega)
    have hroots_card : a'.roots.card = d := by
      dsimp only [a']; have := hsp'.natDegree_eq_card_roots; omega
    let rlist : List ℝ := a'.roots.toList
    have hrlist_len : rlist.length = d := by simp [rlist, hroots_card]
    have hL_nodup : rlist.Nodup := by
      dsimp only [rlist, a']
      exact Multiset.coe_nodup.mp (by rw [Multiset.coe_toList]; exact hnodup)
    let rv : Fin d → ℝ := fun i => rlist[i.val]'(by omega)
    have hrv_mem : ∀ i : Fin d, rv i ∈ a'.roots := fun i => by
      rw [← Multiset.mem_toList]; exact List.getElem_mem _
    have hrv_neg : ∀ i : Fin d, rv i < 0 := fun i => hroots_neg (rv i) (hrv_mem i)
    have hrv_inj : Function.Injective rv := fun i j hij =>
      Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp hij)
    let e0 : ℝ := a'.leadingCoeff ^ ((d : ℝ)⁻¹)
    have he0_pos : 0 < e0 := Real.rpow_pos_of_pos hlead_pos _
    have he0_pow : e0 ^ d = a'.leadingCoeff := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hlead_pos),
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt hd_pos)), Real.rpow_one]
    let ev : Fin d → ℝ := fun _ => e0
    let bv : Fin d → ℝ := fun i => -e0 * rv i
    have hev_pos : ∀ i, 0 < ev i := fun _ => he0_pos
    have hbv_pos : ∀ i, 0 < bv i := fun i => by dsimp only [bv]; nlinarith [he0_pos, hrv_neg i]
    have hneg_div : ∀ i, -bv i / ev i = rv i := fun i => by
      dsimp only [bv, ev]; field_simp [ne_of_gt he0_pos]
    have hinj' : Function.Injective (fun i => -bv i / ev i) := by
      simpa only [hneg_div] using hrv_inj
    have ha'_fac : a' = Polynomial.C a'.leadingCoeff *
        (a'.roots.map (fun ρ => Polynomial.X - Polynomial.C ρ)).prod :=
      (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hsp'.natDegree_eq_card_roots.symm).symm
    have ha'_prod : a' = ∏ j : Fin d, (Polynomial.C (bv j) + Polynomial.C (ev j) * Polynomial.X) := by
      have hprod_list : (a'.roots.map (fun ρ => Polynomial.X - Polynomial.C ρ)).prod =
          ∏ j : Fin d, (Polynomial.X - Polynomial.C (rv j)) := by
        have hcoe : (rlist : Multiset ℝ) = a'.roots := Multiset.coe_toList _
        rw [← hcoe, Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
        congr 1
        refine List.ext_getElem (by simp [hrlist_len]) fun i hi1 hi2 => ?_
        simp [rv]
      rw [ha'_fac, hprod_list, ← he0_pow]
      have hCpow : Polynomial.C (e0 ^ d) = ∏ _j : Fin d, Polynomial.C e0 := by
        rw [Finset.prod_const, Finset.card_fin, ← map_pow]
      rw [hCpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [bv, ev]
      rw [mul_sub, ← Polynomial.C_mul, show -e0 * rv j = -(e0 * rv j) by ring, map_neg]; ring
    have ha'_ne : a' ≠ 0 := fun h0 => by
      have hpos : 0 < a'.leadingCoeff := hlead_pos
      rw [h0, Polynomial.leadingCoeff_zero] at hpos; linarith
    have ha'_root : ∀ i : Fin d, a'.eval (rv i) = 0 := fun i =>
      (Polynomial.mem_roots ha'_ne).mp (hrv_mem i)
    have ha'_deriv_ne : ∀ i : Fin d, a'.derivative.eval (rv i) ≠ 0 := by
      intro i
      rw [ha'_prod, ← hneg_div i, prod_linear_deriv_eval bv ev (fun j => ne_of_gt (hev_pos j)) i]
      refine mul_ne_zero (ne_of_gt (hev_pos i)) (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      intro h0
      rw [hneg_div i] at h0
      have : rv i = rv j := by
        dsimp only [bv, ev] at h0
        have : e0 * (rv i - rv j) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h (ne_of_gt he0_pos)
        · linarith
      exact hji (hrv_inj this).symm
    have hres_b' : ∀ i : Fin d, 0 ≤ ev i * b'.eval (-bv i / ev i) /
        (∏ j : Fin d, (Polynomial.C (bv j) + Polynomial.C (ev j) * Polynomial.X)).derivative.eval (-bv i / ev i) := by
      intro i; rw [hneg_div i, ← ha'_prod]
      exact residue_nonneg_of_isBivarRealStable hRS' (ha'_root i) (ha'_deriv_ne i) (hev_pos i)
    have hres_c' : ∀ i : Fin d, 0 ≤ ev i * c'.eval (-bv i / ev i) /
        (∏ j : Fin d, (Polynomial.C (bv j) + Polynomial.C (ev j) * Polynomial.X)).derivative.eval (-bv i / ev i) := by
      intro i; rw [hneg_div i, ← ha'_prod]
      have hRS'_swap : IsBivarRealStable a' c' b' dd' := fun x y t hx hy ht h0 =>
        hRS' y x t hy hx ht (by linear_combination h0)
      exact residue_nonneg_of_isBivarRealStable hRS'_swap (ha'_root i) (ha'_deriv_ne i) (hev_pos i)
    have hray' : ∀ t : ℝ, 0 ≤ b'.eval t * c'.eval t -
        (∏ j : Fin d, (Polynomial.C (bv j) + Polynomial.C (ev j) * Polynomial.X)).eval t * dd'.eval t :=
      fun t => by rw [← ha'_prod]; exact rayleigh_of_isBivarRealStable hRS' t
    have hsimple := realStable_bivar_simple_pf2_rr2 bv ev hbv_pos hev_pos hinj' b' c' dd'
      hb'_deg hc'_deg hdd'_deg hres_b' hres_c' hray' hw
    dsimp only at hsimple
    rwa [← ha'_prod] at hsimple
  -- Take `ε → 0⁺` by continuity of `ε ↦ polyWeightEval d w (nuijIter ε d p)`!
  have hcont_w (p : Polynomial ℝ) : Continuous (fun ε : ℝ => polyWeightEval d w (nuijIter ε d p)) := by
    unfold polyWeightEval
    have hcs : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℝ),
        (∀ m ∈ s, Continuous (f m)) → Continuous (fun ε => ∑ m ∈ s, f m ε) := by
      intro s f hf; classical
      induction s using Finset.induction with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert m s hm ih =>
        have heq : (fun ε => ∑ x ∈ insert m s, f x ε) = fun ε => f m ε + ∑ x ∈ s, f x ε := by
          funext ε; exact Finset.sum_insert hm
        rw [heq]; exact (hf m (Finset.mem_insert_self m s)).add (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
    exact hcs (Finset.range (d + 1)) _ fun m _ => continuous_const.mul (continuous_nuijIter_coeff p d m)
  have hnuij0 (p : Polynomial ℝ) : nuijIter 0 d p = p := nuijIter_zero_eps d p
  have hL : Filter.Tendsto
      (fun ε : ℝ => polyWeightEval d w (nuijIter ε d a) * polyWeightEval d w (nuijIter ε d dd))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (polyWeightEval d w a * polyWeightEval d w dd)) := by
    have h := (((hcont_w a).continuousAt (x := 0) |>.tendsto).mul
      ((hcont_w dd).continuousAt (x := 0) |>.tendsto)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [hnuij0] using h
  have hR : Filter.Tendsto
      (fun ε : ℝ => polyWeightEval d w (nuijIter ε d b) * polyWeightEval d w (nuijIter ε d c))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (polyWeightEval d w b * polyWeightEval d w c)) := by
    have h := (((hcont_w b).continuousAt (x := 0) |>.tendsto).mul
      ((hcont_w c).continuousAt (x := 0) |>.tendsto)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [hnuij0] using h
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      polyWeightEval d w (nuijIter ε d a) * polyWeightEval d w (nuijIter ε d dd) ≤
      polyWeightEval d w (nuijIter ε d b) * polyWeightEval d w (nuijIter ε d c) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact hpos_eps ε hε
  exact le_of_tendsto_of_tendsto hL hR hev

/-! ## Part 4: Grand Unified Arbitrary-Interval & `PF₂`-Weight Strongly Rayleigh Theorems -/

private lemma continuous_poly_coeff_mul (P Q : ℝ → Polynomial ℝ)
    (hP : ∀ m, Continuous (fun δ => (P δ).coeff m))
    (hQ : ∀ m, Continuous (fun δ => (Q δ).coeff m)) (m : ℕ) :
    Continuous (fun δ => (P δ * Q δ).coeff m) := by
  have heq : (fun δ => (P δ * Q δ).coeff m) =
      fun δ => ∑ x ∈ Finset.antidiagonal m, (P δ).coeff x.1 * (Q δ).coeff x.2 := by
    funext δ; exact Polynomial.coeff_mul (P δ) (Q δ) m
  rw [heq]
  have hcs : ∀ (s : Finset (ℕ × ℕ)) (f : (ℕ × ℕ) → ℝ → ℝ),
      (∀ x ∈ s, Continuous (f x)) → Continuous (fun δ => ∑ x ∈ s, f x δ) := by
    intro s f hf; classical
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert x s hx ih =>
      have heq' : (fun δ => ∑ y ∈ insert x s, f y δ) = fun δ => f x δ + ∑ y ∈ s, f y δ := by
        funext δ; exact Finset.sum_insert hx
      rw [heq']; exact (hf x (Finset.mem_insert_self x s)).add (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))
  exact hcs (Finset.antidiagonal m) _ fun x _ => (hP x.1).mul (hQ x.2)

private lemma continuous_poly_coeff_pow (P : ℝ → Polynomial ℝ)
    (hP : ∀ m, Continuous (fun δ => (P δ).coeff m)) (k m : ℕ) :
    Continuous (fun δ => ((P δ) ^ k).coeff m) := by
  induction k generalizing m with
  | zero =>
    have : (fun δ => ((P δ) ^ 0).coeff m) = fun _ => (1 : Polynomial ℝ).coeff m := by
      funext δ; simp
    rw [this]; exact continuous_const
  | succ k ih =>
    have : (fun δ => ((P δ) ^ (k + 1)).coeff m) = fun δ => ((P δ) ^ k * P δ).coeff m := by
      funext δ; rw [pow_succ]
    rw [this]
    exact continuous_poly_coeff_mul _ _ ih hP m

private lemma factorMult_nonneg_of_nonneg' (d : ℕ) (α β : Fin d → ℝ)
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i) (m : ℕ) :
    0 ≤ factorMult d α β m := by
  have hmul : ∀ (P Q : Polynomial ℝ), (∀ k, 0 ≤ P.coeff k) → (∀ k, 0 ≤ Q.coeff k) →
      ∀ k, 0 ≤ (P * Q).coeff k := fun P Q hP hQ k => by
    rw [Polynomial.coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hP x.1) (hQ x.2)
  have hrec : ∀ (k : ℕ) (a0 b0 : Fin k → ℝ), (∀ i, 0 ≤ a0 i) → (∀ i, 0 ≤ b0 i) →
      ∀ r, 0 ≤ (factorPoly k a0 b0).coeff r := by
    intro k; induction k with
    | zero =>
      intro _ _ _ _ r
      simp only [factorPoly, Finset.univ_eq_empty, Finset.prod_empty, Polynomial.coeff_one]
      split_ifs <;> norm_num
    | succ k ih =>
      intro a0 b0 ha0 hb0 r
      rw [factorPoly_succ]
      refine hmul _ _ (fun j => ?_) (ih _ _ (fun i => ha0 i.succ) (fun i => hb0 i.succ)) r
      rcases j with _ | _ | j <;> simp [ha0 0, hb0 0]
  exact div_nonneg (hrec d α β hα hβ m) (Nat.cast_nonneg _)

/-- **Adjacent-Pair `PF₂`-Weight `RR₂` with Arbitrary Simultaneous Pólya–Schur Tilts**:
For ANY homogeneous `RealStable` tensor `T : SymTensor d n` with nonnegative entries,
ANY distinct blocks `u, v, r₀ : Fin n`, ANY `IsPF2Seq wr` on block `r₀`, ANY nonnegative
Pólya–Schur tilts `(αk, βk)` on all other blocks `k ∉ {u, v, r₀}`, and ANY `(a₀, b₀)`:
`M(a₀, b₀) * M(a₀ + 1, b₀ + 1) ≤ M(a₀ + 1, b₀) * M(a₀, b₀ + 1)`. -/
theorem stronglyRayleigh_pf2_tilted_adj_rr2 {d n : ℕ}
    (T : SymTensor d n) (hRS : RealStable T) (hnn : ∀ a, 0 ≤ T.coeff a)
    (u v r₀ : Fin n) (huv : u ≠ v) (hru : r₀ ≠ u) (hrv : r₀ ≠ v)
    (αk βk : Fin n → Fin d → ℝ) (hαk : ∀ k i, 0 ≤ αk k i) (hβk : ∀ k i, 0 ≤ βk k i)
    {wr : ℕ → ℝ} (hwr : IsPF2Seq wr) (a₀ b₀ : ℕ) :
    let w : Fin n → ℕ → ℝ := fun k m =>
      if k = u ∨ k = v then 1
      else if k = r₀ then wr m
      else factorMult d (αk k) (βk k) m
    let M (i j : ℕ) : ℝ := ∑ c ∈ validCounts d n,
      if c u = i ∧ c v = j then tensorCountLaw T c * ∏ k : Fin n, w k (c k) else 0
    M a₀ b₀ * M (a₀ + 1) (b₀ + 1) ≤ M (a₀ + 1) b₀ * M a₀ (b₀ + 1) := by
  intro w M
  have hw_nn (k : Fin n) (m : ℕ) : 0 ≤ w k m := by
    dsimp only [w]; split_ifs
    · exact zero_le_one
    · exact hwr.1 m
    · exact factorMult_nonneg_of_nonneg' d (αk k) (βk k) (hαk k) (hβk k) m
  have hM_nn (i j : ℕ) : 0 ≤ M i j :=
    Finset.sum_nonneg fun c _ => by
      split_ifs
      · exact mul_nonneg (Finset.sum_nonneg fun a _ => by split_ifs; exact hnn a; exact le_rfl)
          (Finset.prod_nonneg fun k _ => hw_nn k (c k))
      · exact le_rfl
  by_cases hd : d < a₀ + b₀ + 2
  · have hM11 : M (a₀ + 1) (b₀ + 1) = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      split_ifs with hij
      · exfalso
        have hsum : ∑ k : Fin n, c k = d := (Finset.mem_filter.mp hc).2
        have h2 : c u + c v ≤ ∑ k : Fin n, c k := by
          calc c u + c v = ∑ k ∈ ({u, v} : Finset (Fin n)), c k := by rw [Finset.sum_pair huv]
            _ ≤ ∑ k : Fin n, c k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ => Nat.zero_le _)
        omega
      · rfl
    rw [hM11, mul_zero]; exact mul_nonneg (hM_nn _ _) (hM_nn _ _)
  push Not at hd
  let wt : Fin n → ℕ → ℝ := fun k m =>
    if k = u then (if m = a₀ ∨ m = a₀ + 1 then 1 else 0)
    else if k = v then (if m = b₀ ∨ m = b₀ + 1 then 1 else 0)
    else if k = r₀ then 1
    else factorMult d (αk k) (βk k) m
  have hwt_factor : ∀ k : Fin n, ∃ (ak bk : Fin d → ℝ),
      (∀ i, 0 ≤ ak i) ∧ (∀ i, 0 ≤ bk i) ∧ (∀ m ≤ d, wt k m = factorMult d ak bk m) := by
    intro k
    by_cases hku : k = u
    · obtain ⟨ak, bk, hak, hbk, hfm⟩ := factorMult_len2_interval (d := d) (c := a₀) (by omega) 1 1
        zero_le_one zero_le_one
      refine ⟨ak, bk, hak, hbk, fun m hm => ?_⟩
      rw [hfm m hm]; simp only [wt, hku, ↓reduceIte]
      by_cases h1 : m = a₀
      · simp [h1]
      · by_cases h2 : m = a₀ + 1 <;> simp [h1, h2]
    · by_cases hkv : k = v
      · obtain ⟨ak, bk, hak, hbk, hfm⟩ := factorMult_len2_interval (d := d) (c := b₀) (by omega) 1 1
          zero_le_one zero_le_one
        refine ⟨ak, bk, hak, hbk, fun m hm => ?_⟩
        rw [hfm m hm]; simp only [wt, hkv, huv.symm, ↓reduceIte]
        by_cases h1 : m = b₀
        · simp [h1]
        · by_cases h2 : m = b₀ + 1 <;> simp [h1, h2]
      · by_cases hkr : k = r₀
        · refine ⟨fun _ => 1, fun _ => 1, fun _ => zero_le_one, fun _ => zero_le_one, fun m hm => ?_⟩
          simp only [wt, hkr, hru, hrv, ↓reduceIte]
          have hfp : ∀ j : ℕ, factorPoly j (fun _ => (1 : ℝ)) (fun _ => 1) = (1 + Polynomial.X) ^ j := by
            intro j; induction j with
            | zero => simp [factorPoly]
            | succ j ih => rw [factorPoly_succ, ih, pow_succ, mul_comm]; simp
          unfold factorMult; rw [hfp d, add_comm, Polynomial.coeff_X_add_one_pow]
          exact (div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne')).symm
        · refine ⟨αk k, βk k, hαk k, hβk k, fun m _ => ?_⟩
          simp [wt, hku, hkv, hkr]
  choose αf βf hαf hβf hfm_eq using hwt_factor
  let T' : SymTensor d n := tiltVars wt T
  have hT'_eq : T' = tiltVars (fun k => factorMult d (αf k) (βf k)) T := by
    ext a; simp only [T', tiltVars]; congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    exact hfm_eq k (occupancy a k) (by
      calc occupancy a k ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
        _ = d := Fintype.card_fin d)
  have hT'_nn : ∀ a, 0 ≤ T'.coeff a := fun a => by
    simp only [T', tiltVars]
    refine mul_nonneg (Finset.prod_nonneg fun k _ => ?_) (hnn a)
    simp only [wt]; split_ifs
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact factorMult_nonneg_of_nonneg' d (αk k) (βk k) (hαk k) (hβk k) _
  have hT'_law (c : Counts n) :
      tensorCountLaw T' c = tensorCountLaw T c * ∏ k : Fin n, wt k (c k) := by
    simp only [tensorCountLaw, T', tiltVars, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by split_ifs with h; rw [h]; ring; simp
  have hT'_law_nn (c : Counts n) : 0 ≤ tensorCountLaw T' c :=
    Finset.sum_nonneg fun a _ => by split_ifs; exact hT'_nn a; exact le_rfl
  let S : Finset (Fin n) := Finset.univ \ {u, v, r₀}
  have hwt_to_w (c : Counts n) (hcu : c u = a₀ ∨ c u = a₀ + 1) (hcv : c v = b₀ ∨ c v = b₀ + 1) :
      tensorCountLaw T' c * wr (c r₀) = tensorCountLaw T c * ∏ k : Fin n, w k (c k) := by
    rw [hT'_law c]
    have hpart : (Finset.univ : Finset (Fin n)) = {u, v, r₀} ∪ S := by ext k; simp [S]
    have hdisj : Disjoint ({u, v, r₀} : Finset (Fin n)) S := Finset.disjoint_sdiff
    have hwt_prod : ∏ k : Fin n, wt k (c k) = ∏ k ∈ S, factorMult d (αk k) (βk k) (c k) := by
      conv_lhs => rw [hpart, Finset.prod_union hdisj]
      rw [Finset.prod_insert (by simp [huv, hru.symm]),
          Finset.prod_insert (by simp [hrv.symm]), Finset.prod_singleton]
      have h1 : wt u (c u) = 1 := by simp [wt, hcu]
      have h2 : wt v (c v) = 1 := by simp [wt, huv.symm, hcv]
      have h3 : wt r₀ (c r₀) = 1 := by simp [wt, hru, hrv]
      rw [h1, h2, h3, one_mul, one_mul, one_mul]
      refine Finset.prod_congr rfl fun k hk => ?_
      simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hk
      simp [wt, hk.1, hk.2.1, hk.2.2]
    have hw_prod : ∏ k : Fin n, w k (c k) = wr (c r₀) * ∏ k ∈ S, factorMult d (αk k) (βk k) (c k) := by
      conv_lhs => rw [hpart, Finset.prod_union hdisj]
      rw [Finset.prod_insert (by simp [huv, hru.symm]),
          Finset.prod_insert (by simp [hrv.symm]), Finset.prod_singleton]
      have h1 : w u (c u) = 1 := by simp [w]
      have h2 : w v (c v) = 1 := by simp [w]
      have h3 : w r₀ (c r₀) = wr (c r₀) := by simp [w, hru, hrv]
      rw [h1, h2, h3, one_mul, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hk
      simp [w, hk.1, hk.2.1, hk.2.2]
    rw [hwt_prod, hw_prod]; ring
  by_cases hzero : ∀ c ∈ validCounts d n, tensorCountLaw T' c = 0
  · have hM_zero (i j : ℕ) (hi : i = a₀ ∨ i = a₀ + 1) (hj : j = b₀ ∨ j = b₀ + 1) : M i j = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      split_ifs with hij
      · rw [← hwt_to_w c (hij.1 ▸ hi) (hij.2 ▸ hj), hzero c hc, zero_mul]
      · rfl
    rw [hM_zero a₀ b₀ (Or.inl rfl) (Or.inl rfl), hM_zero (a₀ + 1) (b₀ + 1) (Or.inr rfl) (Or.inr rfl),
        hM_zero (a₀ + 1) b₀ (Or.inr rfl) (Or.inl rfl), hM_zero a₀ (b₀ + 1) (Or.inl rfl) (Or.inr rfl)]
  push Not at hzero
  obtain ⟨c₀, hc₀_mem, hc₀_ne⟩ := hzero
  have hc₀_pos : 0 < tensorCountLaw T' c₀ := lt_of_le_of_ne (hT'_law_nn c₀) (Ne.symm hc₀_ne)
  have hT'_pos_exists : ∃ a, 0 < T'.coeff a := by
    by_contra hall; push Not at hall
    have h0 : tensorCountLaw T' c₀ = 0 :=
      Finset.sum_eq_zero fun a _ => by split_ifs; exact le_antisymm (hall a) (hT'_nn a); rfl
    linarith
  have hT'_RS : RealStable T' := by
    rw [hT'_eq]
    exact realStable_tiltVars_factorMult_nonneg (Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ u)))
      T hRS hnn αf βf hαf hβf (by rwa [← hT'_eq])
  have hT'_supp (c : Counts n) (hc : tensorCountLaw T' c ≠ 0) :
      (c u = a₀ ∨ c u = a₀ + 1) ∧ (c v = b₀ ∨ c v = b₀ + 1) := by
    rw [hT'_law c] at hc
    have hprod_ne : ∏ k : Fin n, wt k (c k) ≠ 0 := right_ne_zero_of_mul hc
    constructor
    · by_contra hnot; exact hprod_ne (Finset.prod_eq_zero (Finset.mem_univ u) (by simp [wt, hnot]))
    · by_contra hnot; exact hprod_ne (Finset.prod_eq_zero (Finset.mem_univ v) (by simp [wt, huv.symm, hnot]))
  let d' : ℕ := d - a₀ - b₀
  let L_u (δ : ℝ) : Polynomial ℝ := Polynomial.C δ * (1 + Polynomial.X)
  let L_r (δ : ℝ) : Polynomial ℝ := Polynomial.C δ + Polynomial.X
  let L_S (δ : ℝ) : Polynomial ℝ := 1 + Polynomial.C δ * Polynomial.X
  let basePoly (δ : ℝ) (c : Counts n) : Polynomial ℝ := L_r δ ^ (c r₀) * L_S δ ^ (∑ k ∈ S, c k)
  let aδ (δ : ℝ) : Polynomial ℝ :=
    ∑ c ∈ validCounts d n, Polynomial.C (tensorCountLaw T' c) * L_u δ ^ ((c u - a₀) + (c v - b₀)) * basePoly δ c
  let bδ (δ : ℝ) : Polynomial ℝ :=
    ∑ c ∈ validCounts d n,
      if c u = a₀ + 1 then Polynomial.C (tensorCountLaw T' c) * L_u δ ^ (c v - b₀) * basePoly δ c else 0
  let cδ (δ : ℝ) : Polynomial ℝ :=
    ∑ c ∈ validCounts d n,
      if c v = b₀ + 1 then Polynomial.C (tensorCountLaw T' c) * L_u δ ^ (c u - a₀) * basePoly δ c else 0
  let ddδ (δ : ℝ) : Polynomial ℝ :=
    ∑ c ∈ validCounts d n,
      if c u = a₀ + 1 ∧ c v = b₀ + 1 then Polynomial.C (tensorCountLaw T' c) * basePoly δ c else 0
  have heval_shift (δ : ℝ) (x y t : ℂ) :
      (x + (δ : ℂ) * (1 + t)) ^ a₀ * (y + (δ : ℂ) * (1 + t)) ^ b₀ *
      (((aδ δ).map (algebraMap ℝ ℂ)).eval t +
       ((bδ δ).map (algebraMap ℝ ℂ)).eval t * x +
       ((cδ δ).map (algebraMap ℝ ℂ)).eval t * y +
       ((ddδ δ).map (algebraMap ℝ ℂ)).eval t * x * y) =
      evalC T' (fun k =>
        if k = u then x + (δ : ℂ) * (1 + t)
        else if k = v then y + (δ : ℂ) * (1 + t)
        else if k = r₀ then (δ : ℂ) + t
        else 1 + (δ : ℂ) * t) := by
    let z : Fin n → ℂ := fun k =>
      if k = u then x + (δ : ℂ) * (1 + t)
      else if k = v then y + (δ : ℂ) * (1 + t)
      else if k = r₀ then (δ : ℂ) + t
      else 1 + (δ : ℂ) * t
    rw [evalC_eq_sum_validCounts T' z]
    simp only [aδ, bδ, cδ, ddδ, Polynomial.map_sum, poly_eval_finset_sum']
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h0 : tensorCountLaw T' c = 0
    · simp [h0]
    obtain ⟨hcu, hcv⟩ := hT'_supp c h0
    have hprod_z : ∏ k : Fin n, (z k) ^ (c k) =
        (x + (δ : ℂ) * (1 + t)) ^ (c u) * (y + (δ : ℂ) * (1 + t)) ^ (c v) *
        ((δ : ℂ) + t) ^ (c r₀) * (1 + (δ : ℂ) * t) ^ (∑ k ∈ S, c k) := by
      have hpart : (Finset.univ : Finset (Fin n)) = {u, v, r₀} ∪ S := by ext k; simp [S]
      have hdisj : Disjoint ({u, v, r₀} : Finset (Fin n)) S := Finset.disjoint_sdiff
      conv_lhs => rw [hpart, Finset.prod_union hdisj]
      rw [Finset.prod_insert (by simp [huv, hru.symm]),
          Finset.prod_insert (by simp [hrv.symm]), Finset.prod_singleton]
      have hzu : z u = x + (δ : ℂ) * (1 + t) := by simp [z]
      have hzv : z v = y + (δ : ℂ) * (1 + t) := by simp [z, huv.symm]
      have hzr : z r₀ = (δ : ℂ) + t := by simp [z, hru, hrv]
      have hzS : ∀ k ∈ S, z k = 1 + (δ : ℂ) * t := fun k hk => by
        simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or] at hk
        simp [z, hk.1, hk.2.1, hk.2.2]
      rw [hzu, hzv, hzr]
      have hSprod : ∏ k ∈ S, (z k) ^ (c k) = (1 + (δ : ℂ) * t) ^ (∑ k ∈ S, c k) := by
        calc ∏ k ∈ S, (z k) ^ (c k) = ∏ k ∈ S, (1 + (δ : ℂ) * t) ^ (c k) :=
              Finset.prod_congr rfl fun k hk => by rw [hzS k hk]
          _ = (1 + (δ : ℂ) * t) ^ (∑ k ∈ S, c k) := by rw [Finset.prod_pow_eq_pow_sum]
      rw [hSprod]; ring
    rw [hprod_z]
    have hbase : ((basePoly δ c).map (algebraMap ℝ ℂ)).eval t =
        ((δ : ℂ) + t) ^ (c r₀) * (1 + (δ : ℂ) * t) ^ (∑ k ∈ S, c k) := by simp [basePoly, L_r, L_S]
    have hLu : ((L_u δ).map (algebraMap ℝ ℂ)).eval t = (δ : ℂ) * (1 + t) := by simp [L_u]
    rcases hcu with hcu | hcu <;> rcases hcv with hcv | hcv <;>
      simp [hcu, hcv, hbase, hLu, pow_succ] <;> ring
  have hpos_delta (δ : ℝ) (hδ : 0 < δ) :
      polyWeightEval d' wr (aδ δ) * polyWeightEval d' wr (ddδ δ) ≤
        polyWeightEval d' wr (bδ δ) * polyWeightEval d' wr (cδ δ) := by
    have hRSδ : IsBivarRealStable (aδ δ) (bδ δ) (cδ δ) (ddδ δ) := by
      intro x y t hx hy ht h0
      have hzero_rhs : evalC T' (fun k =>
          if k = u then x + (δ : ℂ) * (1 + t)
          else if k = v then y + (δ : ℂ) * (1 + t)
          else if k = r₀ then (δ : ℂ) + t
          else 1 + (δ : ℂ) * t) = 0 := by rw [← heval_shift δ x y t, h0, mul_zero]
      apply hT'_RS _ _ hzero_rhs
      intro k; split_ifs
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_im, zero_add, zero_mul, add_zero]; linarith [mul_pos hδ ht]
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_im, zero_add, zero_mul, add_zero]; linarith [mul_pos hδ ht]
      · simp [ht]
      · simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; exact mul_pos hδ ht
    have ha_uhp : ∀ t : ℂ, 0 < t.im → ((aδ δ).map (algebraMap ℝ ℂ)).eval t ≠ 0 := by
      intro t ht h0
      have hev0 := heval_shift δ 0 0 t
      simp only [mul_zero, add_zero, zero_add] at hev0
      rw [h0, mul_zero] at hev0
      apply hT'_RS _ _ hev0.symm
      intro k; split_ifs
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_im, Complex.one_im, zero_add, zero_mul, add_zero]; exact mul_pos hδ ht
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_im, Complex.one_im, zero_add, zero_mul, add_zero]; exact mul_pos hδ ht
      · simp [ht]
      · simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; exact mul_pos hδ ht
    have hcoeff_nn_lin (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (m : ℕ) :
        0 ≤ (Polynomial.C p + Polynomial.C q * Polynomial.X).coeff m := by
      rcases m with _ | _ | m <;> simp [hp, hq]
    have hcoeff_nn_mul (P Q : Polynomial ℝ) (hP : ∀ m, 0 ≤ P.coeff m) (hQ : ∀ m, 0 ≤ Q.coeff m)
        (m : ℕ) : 0 ≤ (P * Q).coeff m := by
      rw [Polynomial.coeff_mul]; exact Finset.sum_nonneg fun x _ => mul_nonneg (hP x.1) (hQ x.2)
    have hcoeff_nn_pow (P : Polynomial ℝ) (hP : ∀ m, 0 ≤ P.coeff m) (k m : ℕ) :
        0 ≤ (P ^ k).coeff m := by
      induction k generalizing m with
      | zero => rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> norm_num
      | succ k ih => rw [pow_succ]; exact hcoeff_nn_mul _ _ ih hP m
    have hLu_nn (m : ℕ) : 0 ≤ (L_u δ).coeff m := by
      have : L_u δ = Polynomial.C δ + Polynomial.C δ * Polynomial.X := by simp [L_u, mul_add]
      rw [this]; exact hcoeff_nn_lin δ δ (le_of_lt hδ) (le_of_lt hδ) m
    have hLr_nn (m : ℕ) : 0 ≤ (L_r δ).coeff m := by
      have : L_r δ = Polynomial.C δ + Polynomial.C 1 * Polynomial.X := by simp [L_r]
      rw [this]; exact hcoeff_nn_lin δ 1 (le_of_lt hδ) zero_le_one m
    have hLS_nn (m : ℕ) : 0 ≤ (L_S δ).coeff m := by
      have : L_S δ = Polynomial.C 1 + Polynomial.C δ * Polynomial.X := by simp [L_S]
      rw [this]; exact hcoeff_nn_lin 1 δ zero_le_one (le_of_lt hδ) m
    have hbase_nn (c : Counts n) (m : ℕ) : 0 ≤ (basePoly δ c).coeff m :=
      hcoeff_nn_mul _ _ (hcoeff_nn_pow _ hLr_nn _) (hcoeff_nn_pow _ hLS_nn _) m
    have hsum_coeff (s : Finset (Counts n)) (f : Counts n → Polynomial ℝ) (m : ℕ) :
        (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
    have ha_nn (m : ℕ) : 0 ≤ (aδ δ).coeff m := by
      dsimp only [aδ]; rw [hsum_coeff]
      refine Finset.sum_nonneg fun c _ =>
        hcoeff_nn_mul _ _ (hcoeff_nn_mul _ _ (fun k => by
          rcases k with _ | k <;> simp [hT'_law_nn c]) (hcoeff_nn_pow _ hLu_nn _)) (hbase_nn c) m
    have hnatDeg_lin (p q : ℝ) (hq : q ≠ 0) :
        (Polynomial.C p + Polynomial.C q * Polynomial.X).natDegree = 1 := by
      refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by simp [hq]))
      calc _ ≤ max (Polynomial.C p).natDegree (Polynomial.C q * Polynomial.X).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max 0 ((Polynomial.C q).natDegree + Polynomial.X.natDegree) := by
            rw [Polynomial.natDegree_C]; exact max_le_max_left _ Polynomial.natDegree_mul_le
        _ = 1 := by simp
    have hLu_deg : (L_u δ).natDegree = 1 := by
      have : L_u δ = Polynomial.C δ + Polynomial.C δ * Polynomial.X := by simp [L_u, mul_add]
      rw [this]; exact hnatDeg_lin δ δ (ne_of_gt hδ)
    have hLr_deg : (L_r δ).natDegree = 1 := by
      have : L_r δ = Polynomial.C δ + Polynomial.C 1 * Polynomial.X := by simp [L_r]
      rw [this]; exact hnatDeg_lin δ 1 one_ne_zero
    have hLS_deg : (L_S δ).natDegree = 1 := by
      have : L_S δ = Polynomial.C 1 + Polynomial.C δ * Polynomial.X := by simp [L_S]
      rw [this]; exact hnatDeg_lin 1 δ (ne_of_gt hδ)
    have hLu_lead : (L_u δ).leadingCoeff = δ := by rw [Polynomial.leadingCoeff, hLu_deg]; simp [L_u, mul_add]
    have hLr_lead : (L_r δ).leadingCoeff = 1 := by rw [Polynomial.leadingCoeff, hLr_deg]; simp [L_r]
    have hLS_lead : (L_S δ).leadingCoeff = δ := by rw [Polynomial.leadingCoeff, hLS_deg]; simp [L_S, Polynomial.coeff_one]
    have hcount_sum (c : Counts n) (hc_mem : c ∈ validCounts d n) (hc_ne : tensorCountLaw T' c ≠ 0) :
        (c u - a₀) + (c v - b₀) + c r₀ + ∑ k ∈ S, c k = d' := by
      obtain ⟨hcu, hcv⟩ := hT'_supp c hc_ne
      have hsum : ∑ k : Fin n, c k = d := (Finset.mem_filter.mp hc_mem).2
      have hpart : (Finset.univ : Finset (Fin n)) = {u, v, r₀} ∪ S := by ext k; simp [S]
      have hdisj : Disjoint ({u, v, r₀} : Finset (Fin n)) S := Finset.disjoint_sdiff
      rw [hpart, Finset.sum_union hdisj,
          Finset.sum_insert (by simp [huv, hru.symm]),
          Finset.sum_insert (by simp [hrv.symm]), Finset.sum_singleton] at hsum
      dsimp only [d']; omega
    have ha_deg_le : (aδ δ).natDegree ≤ d' := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun c hc => ?_
      by_cases h0 : tensorCountLaw T' c = 0
      · simp [h0]
      have htot := hcount_sum c hc h0
      calc _ ≤ ((Polynomial.C (tensorCountLaw T' c)).natDegree + (L_u δ ^ ((c u - a₀) + (c v - b₀))).natDegree) +
              ((L_r δ ^ (c r₀)).natDegree + (L_S δ ^ (∑ k ∈ S, c k)).natDegree) :=
            Polynomial.natDegree_mul_le.trans
              (Nat.add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_mul_le)
        _ ≤ (0 + ((c u - a₀) + (c v - b₀)) * (L_u δ).natDegree) +
              (c r₀ * (L_r δ).natDegree + (∑ k ∈ S, c k) * (L_S δ).natDegree) := by
            rw [Polynomial.natDegree_C]
            exact Nat.add_le_add (Nat.add_le_add le_rfl Polynomial.natDegree_pow_le)
              (Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le)
        _ = d' := by rw [hLu_deg, hLr_deg, hLS_deg]; omega
    have ha_coeff_d_pos : 0 < (aδ δ).coeff d' := by
      dsimp only [aδ]; rw [hsum_coeff]
      refine Finset.sum_pos' (fun c _ => hcoeff_nn_mul _ _ (hcoeff_nn_mul _ _ (fun k => by
        rcases k with _ | k <;> simp [hT'_law_nn c]) (hcoeff_nn_pow _ hLu_nn _))
        (hbase_nn c) d') ⟨c₀, hc₀_mem, ?_⟩
      have htot := hcount_sum c₀ hc₀_mem hc₀_ne
      let P0 := Polynomial.C (tensorCountLaw T' c₀) * L_u δ ^ ((c₀ u - a₀) + (c₀ v - b₀)) * basePoly δ c₀
      have hP0_deg : P0.natDegree = d' := by
        have hLu_ne : L_u δ ≠ 0 := by intro h; rw [h, Polynomial.leadingCoeff_zero] at hLu_lead; linarith
        have hLr_ne : L_r δ ≠ 0 := by intro h; rw [h, Polynomial.leadingCoeff_zero] at hLr_lead; linarith
        have hLS_ne : L_S δ ≠ 0 := by intro h; rw [h, Polynomial.leadingCoeff_zero] at hLS_lead; linarith
        dsimp only [P0, basePoly]
        rw [Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hc₀_ne) (pow_ne_zero _ hLu_ne))
              (mul_ne_zero (pow_ne_zero _ hLr_ne) (pow_ne_zero _ hLS_ne)),
            Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hc₀_ne) (pow_ne_zero _ hLu_ne),
            Polynomial.natDegree_mul (pow_ne_zero _ hLr_ne) (pow_ne_zero _ hLS_ne),
            Polynomial.natDegree_C, Polynomial.natDegree_pow, Polynomial.natDegree_pow,
            Polynomial.natDegree_pow, hLu_deg, hLr_deg, hLS_deg]; omega
      have hP0_lead : 0 < P0.leadingCoeff := by
        dsimp only [P0, basePoly]
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
            Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_pow,
            Polynomial.leadingCoeff_pow, hLu_lead, hLr_lead, hLS_lead]; positivity
      change 0 < P0.coeff d'; rw [← hP0_deg]; exact hP0_lead
    have ha_deg : (aδ δ).natDegree = d' :=
      le_antisymm ha_deg_le (Polynomial.le_natDegree_of_ne_zero (ne_of_gt ha_coeff_d_pos))
    have ha0 : 0 < (aδ δ).eval 0 := by
      dsimp only [aδ]; rw [poly_eval_finset_sum']
      refine Finset.sum_pos' (fun c _ => ?_) ⟨c₀, hc₀_mem, ?_⟩
      · simp only [basePoly, L_u, L_r, L_S, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
          add_zero, mul_one, mul_zero, one_pow]
        exact mul_nonneg (mul_nonneg (hT'_law_nn c) (pow_nonneg (le_of_lt hδ) _)) (pow_nonneg (le_of_lt hδ) _)
      · simp only [basePoly, L_u, L_r, L_S, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
          add_zero, mul_one, mul_zero, one_pow]; positivity
    have hb_deg : bδ δ = 0 ∨ (bδ δ).natDegree < d' := by
      right
      have hle : (bδ δ).natDegree ≤ d' - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun c hc => ?_
        split_ifs with hcu1
        · by_cases h0 : tensorCountLaw T' c = 0
          · simp [h0]
          have htot := hcount_sum c hc h0
          calc _ ≤ ((Polynomial.C (tensorCountLaw T' c)).natDegree + (L_u δ ^ (c v - b₀)).natDegree) +
                  ((L_r δ ^ (c r₀)).natDegree + (L_S δ ^ (∑ k ∈ S, c k)).natDegree) :=
                Polynomial.natDegree_mul_le.trans
                  (Nat.add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_mul_le)
            _ ≤ (0 + (c v - b₀) * (L_u δ).natDegree) +
                  (c r₀ * (L_r δ).natDegree + (∑ k ∈ S, c k) * (L_S δ).natDegree) := by
                rw [Polynomial.natDegree_C]
                exact Nat.add_le_add (Nat.add_le_add le_rfl Polynomial.natDegree_pow_le)
                  (Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le)
            _ = d' - 1 := by rw [hLu_deg, hLr_deg, hLS_deg]; omega
        · simp
      dsimp only [d'] at hle ⊢; omega
    have hc_deg : cδ δ = 0 ∨ (cδ δ).natDegree < d' := by
      right
      have hle : (cδ δ).natDegree ≤ d' - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun c hc => ?_
        split_ifs with hcv1
        · by_cases h0 : tensorCountLaw T' c = 0
          · simp [h0]
          have htot := hcount_sum c hc h0
          calc _ ≤ ((Polynomial.C (tensorCountLaw T' c)).natDegree + (L_u δ ^ (c u - a₀)).natDegree) +
                  ((L_r δ ^ (c r₀)).natDegree + (L_S δ ^ (∑ k ∈ S, c k)).natDegree) :=
                Polynomial.natDegree_mul_le.trans
                  (Nat.add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_mul_le)
            _ ≤ (0 + (c u - a₀) * (L_u δ).natDegree) +
                  (c r₀ * (L_r δ).natDegree + (∑ k ∈ S, c k) * (L_S δ).natDegree) := by
                rw [Polynomial.natDegree_C]
                exact Nat.add_le_add (Nat.add_le_add le_rfl Polynomial.natDegree_pow_le)
                  (Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le)
            _ = d' - 1 := by rw [hLu_deg, hLr_deg, hLS_deg]; omega
        · simp
      dsimp only [d'] at hle ⊢; omega
    have hdd_deg : ddδ δ = 0 ∨ (ddδ δ).natDegree + 2 ≤ d' := by
      right
      have hle : (ddδ δ).natDegree ≤ d' - 2 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun c hc => ?_
        split_ifs with hcuv1
        · by_cases h0 : tensorCountLaw T' c = 0
          · simp [h0]
          have htot := hcount_sum c hc h0
          calc _ ≤ (Polynomial.C (tensorCountLaw T' c)).natDegree +
                  ((L_r δ ^ (c r₀)).natDegree + (L_S δ ^ (∑ k ∈ S, c k)).natDegree) :=
                Polynomial.natDegree_mul_le.trans (Nat.add_le_add le_rfl Polynomial.natDegree_mul_le)
            _ ≤ 0 + (c r₀ * (L_r δ).natDegree + (∑ k ∈ S, c k) * (L_S δ).natDegree) := by
                rw [Polynomial.natDegree_C]
                exact Nat.add_le_add le_rfl (Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le)
            _ = d' - 2 := by rw [hLr_deg, hLS_deg]; omega
        · simp
      dsimp only [d'] at hle ⊢; omega
    exact realStable_bivar_pf2_rr2 (aδ δ) (bδ δ) (cδ δ) (ddδ δ)
      hRSδ ha_uhp ha_nn ha_deg ha0 hb_deg hc_deg hdd_deg hwr
  -- Continuity of `δ ↦ polyWeightEval d' wr (P δ)` for `P ∈ {aδ, bδ, cδ, ddδ}`!
  have hcont_Lu (m : ℕ) : Continuous (fun δ : ℝ => (L_u δ).coeff m) := by
    have heq : (fun δ : ℝ => (L_u δ).coeff m) = fun δ => if m = 0 ∨ m = 1 then δ else 0 := by
      funext δ; rcases m with _ | _ | m <;> simp [L_u, mul_add]
    rw [heq]; split_ifs; exact continuous_id; exact continuous_const
  have hcont_Lr (m : ℕ) : Continuous (fun δ : ℝ => (L_r δ).coeff m) := by
    have heq : (fun δ : ℝ => (L_r δ).coeff m) = fun δ => if m = 0 then δ else if m = 1 then 1 else 0 := by
      funext δ; rcases m with _ | _ | m <;> simp [L_r, Polynomial.coeff_X]
    rw [heq]; split_ifs; exact continuous_id; exact continuous_const; exact continuous_const
  have hcont_LS (m : ℕ) : Continuous (fun δ : ℝ => (L_S δ).coeff m) := by
    have heq : (fun δ : ℝ => (L_S δ).coeff m) = fun δ => if m = 0 then 1 else if m = 1 then δ else 0 := by
      funext δ; rcases m with _ | _ | m <;> simp [L_S, Polynomial.coeff_one]
    rw [heq]; split_ifs; exact continuous_const; exact continuous_id; exact continuous_const
  have hcont_base (c : Counts n) (m : ℕ) : Continuous (fun δ : ℝ => (basePoly δ c).coeff m) :=
    continuous_poly_coeff_mul _ _ (continuous_poly_coeff_pow L_r hcont_Lr _)
      (continuous_poly_coeff_pow L_S hcont_LS _) m
  have hcont_C (r : ℝ) (m : ℕ) : Continuous (fun _ : ℝ => (Polynomial.C r).coeff m) := continuous_const
  have hcont_pwe (P : ℝ → Polynomial ℝ) (hP : ∀ m, Continuous (fun δ => (P δ).coeff m)) :
      Continuous (fun δ => polyWeightEval d' wr (P δ)) := by
    unfold polyWeightEval
    have hcs : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℝ),
        (∀ m ∈ s, Continuous (f m)) → Continuous (fun δ => ∑ m ∈ s, f m δ) := by
      intro s f hf; classical
      induction s using Finset.induction with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert m s hm ih =>
        have heq : (fun δ => ∑ x ∈ insert m s, f x δ) = fun δ => f m δ + ∑ x ∈ s, f x δ := by
          funext δ; exact Finset.sum_insert hm
        rw [heq]; exact (hf m (Finset.mem_insert_self m s)).add (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
    exact hcs (Finset.range (d' + 1)) _ fun m _ => continuous_const.mul (hP m)
  have hcont_sum_c (f : Counts n → ℝ → Polynomial ℝ)
      (hf : ∀ c m, Continuous (fun δ => (f c δ).coeff m)) (m : ℕ) :
      Continuous (fun δ => (∑ c ∈ validCounts d n, f c δ).coeff m) := by
    have hsc : ∀ (s : Finset (Counts n)) (δ : ℝ),
        (∑ c ∈ s, f c δ).coeff m = ∑ c ∈ s, (f c δ).coeff m := by
      intro s δ; classical
      induction s using Finset.induction with
      | empty => simp
      | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Polynomial.coeff_add, ih]
    have heq : (fun δ => (∑ c ∈ validCounts d n, f c δ).coeff m) =
        fun δ => ∑ c ∈ validCounts d n, (f c δ).coeff m := funext fun δ => hsc _ δ
    rw [heq]
    have hcs : ∀ (s : Finset (Counts n)) (g : Counts n → ℝ → ℝ),
        (∀ c ∈ s, Continuous (g c)) → Continuous (fun δ => ∑ c ∈ s, g c δ) := by
      intro s g hg; classical
      induction s using Finset.induction with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert x s hx ih =>
        have heq' : (fun δ => ∑ y ∈ insert x s, g y δ) = fun δ => g x δ + ∑ y ∈ s, g y δ := by
          funext δ; exact Finset.sum_insert hx
        rw [heq']; exact (hg x (Finset.mem_insert_self x s)).add (ih fun y hy => hg y (Finset.mem_insert_of_mem hy))
    exact hcs (validCounts d n) _ fun c _ => hf c m
  have hcont_a : Continuous (fun δ => polyWeightEval d' wr (aδ δ)) :=
    hcont_pwe aδ (hcont_sum_c _ fun c =>
      continuous_poly_coeff_mul _ _ (continuous_poly_coeff_mul _ _ (hcont_C _)
        (continuous_poly_coeff_pow L_u hcont_Lu _)) (hcont_base c))
  have hcont_b : Continuous (fun δ => polyWeightEval d' wr (bδ δ)) :=
    hcont_pwe bδ (hcont_sum_c _ fun c m => by
      by_cases h : c u = a₀ + 1
      · simp only [h, ↓reduceIte]
        exact continuous_poly_coeff_mul _ _ (continuous_poly_coeff_mul _ _ (hcont_C _)
          (continuous_poly_coeff_pow L_u hcont_Lu _)) (hcont_base c) m
      · simp only [h, ↓reduceIte, Polynomial.coeff_zero]; exact continuous_const)
  have hcont_c : Continuous (fun δ => polyWeightEval d' wr (cδ δ)) :=
    hcont_pwe cδ (hcont_sum_c _ fun c m => by
      by_cases h : c v = b₀ + 1
      · simp only [h, ↓reduceIte]
        exact continuous_poly_coeff_mul _ _ (continuous_poly_coeff_mul _ _ (hcont_C _)
          (continuous_poly_coeff_pow L_u hcont_Lu _)) (hcont_base c) m
      · simp only [h, ↓reduceIte, Polynomial.coeff_zero]; exact continuous_const)
  have hcont_dd : Continuous (fun δ => polyWeightEval d' wr (ddδ δ)) :=
    hcont_pwe ddδ (hcont_sum_c _ fun c m => by
      by_cases h : c u = a₀ + 1 ∧ c v = b₀ + 1
      · simp only [h, and_self, ↓reduceIte]
        exact continuous_poly_coeff_mul _ _ (hcont_C _) (hcont_base c) m
      · simp only [h, ↓reduceIte, Polynomial.coeff_zero]; exact continuous_const)
  have hlim :
      polyWeightEval d' wr (aδ 0) * polyWeightEval d' wr (ddδ 0) ≤
        polyWeightEval d' wr (bδ 0) * polyWeightEval d' wr (cδ 0) := by
    have hL := ((hcont_a.continuousAt (x := 0) |>.tendsto).mul
      (hcont_dd.continuousAt (x := 0) |>.tendsto)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hR := ((hcont_b.continuousAt (x := 0) |>.tendsto).mul
      (hcont_c.continuousAt (x := 0) |>.tendsto)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hev : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
        polyWeightEval d' wr (aδ δ) * polyWeightEval d' wr (ddδ δ) ≤
        polyWeightEval d' wr (bδ δ) * polyWeightEval d' wr (cδ δ) := by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      exact hpos_delta δ hδ
    exact le_of_tendsto_of_tendsto hL hR hev
  -- Match `polyWeightEval d' wr` at `δ = 0` with `M a₀ b₀, M (a₀+1) b₀, M a₀ (b₀+1), M (a₀+1) (b₀+1)`!
  have hpwe_X_pow (r : ℝ) (k : ℕ) (hk : k ≤ d') :
      polyWeightEval d' wr (Polynomial.C r * Polynomial.X ^ k) = r * wr k := by
    unfold polyWeightEval
    rw [Finset.sum_eq_single k]
    · simp; ring
    · intro m _ hm; simp [hm]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h
  have hcr_le (c : Counts n) (hc : c ∈ validCounts d n) (hcu : a₀ ≤ c u) (hcv : b₀ ≤ c v) :
      c r₀ ≤ d' := by
    have hsum : ∑ k : Fin n, c k = d := (Finset.mem_filter.mp hc).2
    have h3 : c u + c v + c r₀ ≤ ∑ k : Fin n, c k := by
      calc c u + c v + c r₀ = ∑ k ∈ ({u, v, r₀} : Finset (Fin n)), c k := by
            rw [Finset.sum_insert (by simp [huv, hru.symm]),
                Finset.sum_insert (by simp [hrv.symm]), Finset.sum_singleton]; omega
        _ ≤ ∑ k : Fin n, c k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Nat.zero_le _)
    dsimp only [d']; omega
  have hbase0 (c : Counts n) : basePoly 0 c = Polynomial.X ^ (c r₀) := by
    simp [basePoly, L_r, L_S]
  have hLu0 : L_u 0 = 0 := by simp [L_u]
  have hM00 : polyWeightEval d' wr (aδ 0) = M a₀ b₀ := by
    dsimp only [aδ, M]; rw [polyWeightEval_finset_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [hbase0, hLu0]
    by_cases hij : c u = a₀ ∧ c v = b₀
    · simp only [hij, Nat.sub_self, add_zero, pow_zero, mul_one, and_self, ↓reduceIte]
      rw [hpwe_X_pow _ _ (hcr_le c hc (by omega) (by omega)), hwt_to_w c (Or.inl hij.1) (Or.inl hij.2)]
    · by_cases h0 : tensorCountLaw T' c = 0
      · simp [hij, h0, polyWeightEval]
      obtain ⟨hcu, hcv⟩ := hT'_supp c h0
      have hpos : (c u - a₀) + (c v - b₀) ≠ 0 := by omega
      simp [hij, zero_pow hpos, polyWeightEval]
  have hM10 : polyWeightEval d' wr (bδ 0) = M (a₀ + 1) b₀ := by
    dsimp only [bδ, M]; rw [polyWeightEval_finset_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [hbase0, hLu0]
    by_cases hcu1 : c u = a₀ + 1
    · by_cases hcv0 : c v = b₀
      · simp only [hcu1, hcv0, Nat.sub_self, pow_zero, mul_one, and_self, ↓reduceIte]
        rw [hpwe_X_pow _ _ (hcr_le c hc (by omega) (by omega)), hwt_to_w c (Or.inr hcu1) (Or.inl hcv0)]
      · by_cases h0 : tensorCountLaw T' c = 0
        · simp [hcu1, hcv0, h0, polyWeightEval]
        obtain ⟨_, hcv⟩ := hT'_supp c h0
        have hpos : c v - b₀ ≠ 0 := by omega
        simp [hcu1, hcv0, zero_pow hpos, polyWeightEval]
    · simp [hcu1, polyWeightEval]
  have hM01 : polyWeightEval d' wr (cδ 0) = M a₀ (b₀ + 1) := by
    dsimp only [cδ, M]; rw [polyWeightEval_finset_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [hbase0, hLu0]
    by_cases hcv1 : c v = b₀ + 1
    · by_cases hcu0 : c u = a₀
      · simp only [hcu0, hcv1, Nat.sub_self, pow_zero, mul_one, and_self, ↓reduceIte]
        rw [hpwe_X_pow _ _ (hcr_le c hc (by omega) (by omega)), hwt_to_w c (Or.inl hcu0) (Or.inr hcv1)]
      · by_cases h0 : tensorCountLaw T' c = 0
        · simp [hcu0, hcv1, h0, polyWeightEval]
        obtain ⟨hcu, _⟩ := hT'_supp c h0
        have hpos : c u - a₀ ≠ 0 := by omega
        simp [hcu0, hcv1, zero_pow hpos, polyWeightEval]
    · simp [hcv1, polyWeightEval]
  have hM11 : polyWeightEval d' wr (ddδ 0) = M (a₀ + 1) (b₀ + 1) := by
    dsimp only [ddδ, M]; rw [polyWeightEval_finset_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [hbase0]
    by_cases hij : c u = a₀ + 1 ∧ c v = b₀ + 1
    · simp only [hij, and_self, ↓reduceIte]
      rw [hpwe_X_pow _ _ (hcr_le c hc (by omega) (by omega)), hwt_to_w c (Or.inr hij.1) (Or.inr hij.2)]
    · simp [hij, polyWeightEval]
  rw [hM00, hM10, hM01, hM11] at hlim
  exact hlim

/-- **GRAND UNIFIED THEOREM (Tensor Form) — Global All-Pairs `RR₂` for EVERY Homogeneous
Real-Stable Tensor under ANY `PF₂` Weight on `r₀` + Arbitrary Pólya–Schur Tilts on All Other Blocks**: -/
theorem stronglyRayleigh_pf2_global_rr2 {d n : ℕ}
    (T : SymTensor d n) (hRS : RealStable T) (hnn : ∀ a, 0 ≤ T.coeff a)
    (u v r₀ : Fin n) (huv : u ≠ v) (hru : r₀ ≠ u) (hrv : r₀ ≠ v)
    (αk βk : Fin n → Fin d → ℝ) (hαk : ∀ k i, 0 ≤ αk k i) (hβk : ∀ k i, 0 ≤ βk k i)
    {wr : ℕ → ℝ} (hwr : IsPF2Seq wr)
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) :
    let w : Fin n → ℕ → ℝ := fun k m =>
      if k = u ∨ k = v then 1
      else if k = r₀ then wr m
      else factorMult d (αk k) (βk k) m
    let M (i j : ℕ) : ℝ := ∑ c ∈ validCounts d n,
      if c u = i ∧ c v = j then tensorCountLaw T c * ∏ k : Fin n, w k (c k) else 0
    M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁ := by
  intro w M
  -- Handle trivial cases where `T = 0` or `wr` vanishes on `{0, ..., d}`.
  by_cases hTzero : ∀ a, T.coeff a = 0
  · have hM0 (i j : ℕ) : M i j = 0 :=
      Finset.sum_eq_zero fun c _ => by
        split_ifs
        · have : tensorCountLaw T c = 0 := Finset.sum_eq_zero fun a _ => by split_ifs; exact hTzero a; rfl
          rw [this, zero_mul]
        · rfl
    rw [hM0 i₁ j₁, hM0 i₂ j₂, hM0 i₁ j₂, hM0 i₂ j₁]
  by_cases hwrzero : ∀ k ≤ d, wr k = 0
  · have hM0 (i j : ℕ) : M i j = 0 :=
      Finset.sum_eq_zero fun c hc => by
        split_ifs
        · have hcr : c r₀ ≤ d := by
            have hsum : ∑ k : Fin n, c k = d := (Finset.mem_filter.mp hc).2
            rw [← hsum]; exact Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r₀)
          have hpw0 : ∏ k : Fin n, w k (c k) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [w, hru, hrv, hwrzero (c r₀) hcr])
          rw [hpw0, mul_zero]
        · rfl
    rw [hM0 i₁ j₁, hM0 i₂ j₂, hM0 i₁ j₂, hM0 i₂ j₁]
  push Not at hTzero hwrzero
  obtain ⟨a₀, ha₀_ne⟩ := hTzero
  have ha₀_pos : 0 < T.coeff a₀ := lt_of_le_of_ne (hnn a₀) (Ne.symm ha₀_ne)
  obtain ⟨k₀, hk₀_le, hk₀_ne⟩ := hwrzero
  have hk₀_pos : 0 < wr k₀ := lt_of_le_of_ne (hwr.1 k₀) (Ne.symm hk₀_ne)
  -- Perturb `T → simplexPerturb ε T`, `αk, βk → αk + ε, βk + ε`, `wr → smoothPF2 d ε wr`!
  let wε (ε : ℝ) : Fin n → ℕ → ℝ := fun k m =>
    if k = u ∨ k = v then 1
    else if k = r₀ then smoothPF2 d ε wr m
    else factorMult d (fun i => αk k i + ε) (fun i => βk k i + ε) m
  let Mε (ε : ℝ) (i j : ℕ) : ℝ := ∑ c ∈ validCounts d n,
    if c u = i ∧ c v = j
    then tensorCountLaw (simplexPerturb ε T) c * ∏ k : Fin n, wε ε k (c k) else 0
  have hpos_eps (ε : ℝ) (hε0 : 0 < ε) : Mε ε i₁ j₁ * Mε ε i₂ j₂ ≤ Mε ε i₁ j₂ * Mε ε i₂ j₁ := by
    have hTε_pos : ∀ a, 0 < (simplexPerturb ε T).coeff a :=
      simplexPerturb_coeff_pos hε0 hnn ⟨a₀, ha₀_pos⟩
    have hTε_RS : RealStable (simplexPerturb ε T) := realStable_simplexPerturb (le_of_lt hε0) hRS
    have hwrε_pf2 : IsPF2Seq (smoothPF2 d ε wr) := isPF2Seq_smoothPF2 d (le_of_lt hε0) hwr
    have hadj : ∀ i j, Mε ε i j * Mε ε (i + 1) (j + 1) ≤ Mε ε (i + 1) j * Mε ε i (j + 1) :=
      fun i j => stronglyRayleigh_pf2_tilted_adj_rr2 (simplexPerturb ε T) hTε_RS
        (fun a => le_of_lt (hTε_pos a)) u v r₀ huv hru hrv
        (fun k r => αk k r + ε) (fun k r => βk k r + ε)
        (fun k r => by linarith [hαk k r]) (fun k r => by linarith [hβk k r]) hwrε_pf2 i j
    have hMε_pos : ∀ i j, i + j ≤ d → 0 < Mε ε i j := by
      intro i j hij
      let a_wit : Fin d → Fin n := fun r => if r.val < i then u else if r.val < i + j then v else r₀
      let c_wit : Counts n := occupancy a_wit
      have hc_mem : c_wit ∈ validCounts d n := occupancy_mem_validCounts a_wit
      have hcu : c_wit u = i := by
        have hfilt : (Finset.univ.filter fun r : Fin d => a_wit r = u) =
            Finset.univ.filter fun r : Fin d => r.val < i := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, a_wit]
          split_ifs with h1 h2
          · simp [h1]
          · simp [huv.symm, h1]
          · simp [hru, h1]
        change (Finset.univ.filter fun r : Fin d => a_wit r = u).card = i
        rw [hfilt]
        have hbij : (Finset.univ.filter fun r : Fin d => r.val < i).card = (Finset.range i).card :=
          Finset.card_bij (fun r _ => r.val)
            (fun r hr => Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun m hm => ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) (by omega)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      have hcv : c_wit v = j := by
        have hfilt : (Finset.univ.filter fun r : Fin d => a_wit r = v) =
            Finset.univ.filter fun r : Fin d => i ≤ r.val ∧ r.val < i + j := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, a_wit]
          split_ifs with h1 h2
          · simp [huv]; omega
          · simp [h2]; omega
          · simp [hrv]; omega
        change (Finset.univ.filter fun r : Fin d => a_wit r = v).card = j
        rw [hfilt]
        have hbij : (Finset.univ.filter fun r : Fin d => i ≤ r.val ∧ r.val < i + j).card =
            (Finset.range j).card :=
          Finset.card_bij (fun r _ => r.val - i)
            (fun r hr => by have := (Finset.mem_filter.mp hr).2; exact Finset.mem_range.mpr (by omega))
            (fun r₁ hr₁ r₂ hr₂ h => by
              have h1 := (Finset.mem_filter.mp hr₁).2; have h2 := (Finset.mem_filter.mp hr₂).2
              exact Fin.ext (by omega))
            (fun m hm => ⟨⟨i + m, by have := Finset.mem_range.mp hm; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := Finset.mem_range.mp hm; omega⟩,
              by simp⟩)
        rw [hbij, Finset.card_range]
      have hwε_pos (c : Counts n) (hc : c ∈ validCounts d n) : 0 < ∏ k : Fin n, wε ε k (c k) := by
        refine Finset.prod_pos fun k _ => ?_
        have hck_le : c k ≤ d := by
          have hsum : ∑ j : Fin n, c j = d := (Finset.mem_filter.mp hc).2
          rw [← hsum]; exact Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        dsimp only [wε]; split_ifs
        · exact zero_lt_one
        · exact smoothPF2_pos d hε0 hwr.1 hk₀_le hk₀_pos hck_le
        · exact factorMult_pos d (fun r => αk k r + ε) (fun r => βk k r + ε)
            (fun r => by linarith [hαk k r]) (fun r => by linarith [hβk k r]) (c k) hck_le
      refine Finset.sum_pos' (fun c hc => ?_) ⟨c_wit, hc_mem, ?_⟩
      · split_ifs
        · exact mul_nonneg (Finset.sum_nonneg fun a _ => by split_ifs; exact le_of_lt (hTε_pos a); exact le_rfl)
            (le_of_lt (hwε_pos c hc))
        · exact le_rfl
      · simp only [hcu, hcv, and_self, ↓reduceIte]
        have hlaw_pos : 0 < tensorCountLaw (simplexPerturb ε T) c_wit :=
          Finset.sum_pos' (fun a _ => by split_ifs; exact le_of_lt (hTε_pos a); exact le_rfl)
            ⟨a_wit, Finset.mem_univ a_wit, by simp [c_wit, hTε_pos a_wit]⟩
        exact mul_pos hlaw_pos (hwε_pos c_wit hc_mem)
    have hMε_zero : ∀ i j, d < i + j → Mε ε i j = 0 := fun i j hij =>
      Finset.sum_eq_zero fun c hc => by
        split_ifs with h
        · exfalso
          have hsum : ∑ k : Fin n, c k = d := (Finset.mem_filter.mp hc).2
          have h2 : c u + c v ≤ ∑ k : Fin n, c k := by
            calc c u + c v = ∑ k ∈ ({u, v} : Finset (Fin n)), c k := by rw [Finset.sum_pair huv]
              _ ≤ ∑ k : Fin n, c k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun _ _ _ => Nat.zero_le _)
          omega
        · rfl
    exact rr2_global_of_adj_pos hMε_pos hMε_zero hadj hi hj
  have hcont_M (i j : ℕ) : Continuous (fun ε : ℝ => Mε ε i j) := by
    have hcs : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ),
        (∀ x ∈ s, Continuous (f x)) → Continuous (fun ε => ∑ x ∈ s, f x ε) := by
      intro ι s f hf; classical
      induction s using Finset.induction with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert x s hx ih =>
        have heq : (fun ε => ∑ y ∈ insert x s, f y ε) = fun ε => f x ε + ∑ y ∈ s, f y ε := by
          funext ε; exact Finset.sum_insert hx
        rw [heq]; exact (hf x (Finset.mem_insert_self x s)).add (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))
    have hcp : ∀ (s : Finset (Fin n)) (f : Fin n → ℝ → ℝ),
        (∀ k ∈ s, Continuous (f k)) → Continuous (fun ε => ∏ k ∈ s, f k ε) := by
      intro s f hf; classical
      induction s using Finset.induction with
      | empty => simp only [Finset.prod_empty]; exact continuous_const
      | insert k s hk ih =>
        have heq : (fun ε => ∏ y ∈ insert k s, f y ε) = fun ε => f k ε * ∏ y ∈ s, f y ε := by
          funext ε; exact Finset.prod_insert hk
        rw [heq]; exact (hf k (Finset.mem_insert_self k s)).mul (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))
    refine hcs (validCounts d n) _ fun c _ => ?_
    by_cases hij : c u = i ∧ c v = j
    · simp only [hij, and_self, ↓reduceIte]
      have hlaw_cont : Continuous (fun ε : ℝ => tensorCountLaw (simplexPerturb ε T) c) := by
        unfold tensorCountLaw
        refine hcs Finset.univ _ fun a _ => ?_
        by_cases hocc : occupancy a = c
        · simp only [hocc, ↓reduceIte]; exact continuous_simplexPerturb_coeff T a
        · simp only [hocc, ↓reduceIte]; exact continuous_const
      have hprod_cont : Continuous (fun ε : ℝ => ∏ k : Fin n, wε ε k (c k)) := by
        refine hcp Finset.univ _ fun k _ => ?_
        dsimp only [wε]; split_ifs
        · exact continuous_const
        · exact continuous_smoothPF2 d wr (c k)
        · exact continuous_factorMult d (αk k) (βk k) (c k)
      exact hlaw_cont.mul hprod_cont
    · simp only [hij, ↓reduceIte]; exact continuous_const
  have hM0 (i j : ℕ) : Mε 0 i j = M i j := by
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · congr 1
      · rw [simplexPerturb_zero]
      · refine Finset.prod_congr rfl fun k _ => ?_
        simp [wε, w, smoothPF2_zero]
    · rfl
  have hL : Filter.Tendsto (fun ε : ℝ => Mε ε i₁ j₁ * Mε ε i₂ j₂)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (M i₁ j₁ * M i₂ j₂)) := by
    have h := (((hcont_M i₁ j₁).continuousAt (x := 0) |>.tendsto).mul
      ((hcont_M i₂ j₂).continuousAt (x := 0) |>.tendsto)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [hM0] using h
  have hR : Filter.Tendsto (fun ε : ℝ => Mε ε i₁ j₂ * Mε ε i₂ j₁)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (M i₁ j₂ * M i₂ j₁)) := by
    have h := (((hcont_M i₁ j₂).continuousAt (x := 0) |>.tendsto).mul
      ((hcont_M i₂ j₁).continuousAt (x := 0) |>.tendsto)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [hM0] using h
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      Mε ε i₁ j₁ * Mε ε i₂ j₂ ≤ Mε ε i₁ j₂ * Mε ε i₂ j₁ := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε0 : 0 < ε)
    exact hpos_eps ε hε0
  exact le_of_tendsto_of_tendsto hL hR hev

/-- **Global All-Pairs Block-Count `RR₂` under ANY `PF₂` Weight on Block `R`** for EVERY
Homogeneous Strongly Rayleigh Measure: -/
theorem stronglyRayleigh_pf2_block_rr2 {N d : ℕ} (μ : Finset (Fin N) → ℝ)
    (hSR : IsHomogeneousSR d μ)
    (U V R S : Finset (Fin N))
    (hUV : Disjoint U V) (hUR : Disjoint U R) (hUS : Disjoint U S)
    (hVR : Disjoint V R) (hVS : Disjoint V S) (hRS : Disjoint R S)
    {wr : ℕ → ℝ} (hwr : IsPF2Seq wr)
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) :
    let wS : Finset (Fin N) → ℝ := fun T =>
      if T ⊆ U ∪ V ∪ R ∪ S then wr (T ∩ R).card else 0
    let M (i j : ℕ) : ℝ := ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      if (T ∩ U).card = i ∧ (T ∩ V).card = j then μ T * wS T else 0
    M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁ := by
  intro wS M
  let blk : Fin N → Fin 5 := fun x =>
    if x ∈ U then 0 else if x ∈ V then 1 else if x ∈ R then 2 else if x ∈ S then 3 else 4
  let T_blk : SymTensor d 5 := {
    coeff := fun a =>
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
        ∑ σ : Fin d ↪ Fin N,
          if Finset.univ.image σ = T ∧ (fun r => blk (σ r)) = a then μ T else 0
    symm := by
      intro a σp
      refine Finset.sum_congr rfl fun T _ => ?_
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
    refine Finset.sum_congr rfl fun T hT => ?_
    have hT_card : T.card = d := (Finset.mem_powersetCard.mp hT).2
    rw [Finset.sum_comm]
    have hinner :
        (∑ σ : Fin d ↪ Fin N, ∑ a : Fin d → Fin 5,
          ((if Finset.univ.image σ = T ∧ (fun r => blk (σ r)) = a then μ T else 0 : ℝ) : ℂ) *
            ∏ r : Fin d, z (a r)) =
        ∑ σ : Fin d ↪ Fin N,
          if Finset.univ.image σ = T then (μ T : ℂ) * ∏ x ∈ T, z (blk x) else 0 := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_eq_single (fun r => blk (σ r))]
      · by_cases himg : Finset.univ.image σ = T
        · simp only [himg, and_self, ↓reduceIte]; congr 1
          rw [← himg, Finset.prod_image (fun r₁ _ r₂ _ h => σ.injective h)]
        · simp [himg]
      · intro a _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hinner, ← Finset.sum_filter, Finset.sum_const, card_emb_image_eq_factorial hT_card, nsmul_eq_mul]
  have hT_blk_RS : RealStable T_blk := fun z hz => by
    rw [heval_blk z]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
      (hSR.2 (fun x => z (blk x)) (fun x => hz (blk x)))
  have hT_blk_nn : ∀ a, 0 ≤ T_blk.coeff a := fun a => by
    dsimp only [T_blk]
    exact Finset.sum_nonneg fun T hT => Finset.sum_nonneg fun σ _ => by
      split_ifs; exact hSR.1 T hT; exact le_rfl
  obtain ⟨α4, β4, hα4, hβ4, hfm4⟩ := factorMult_exact_pin (d := d) (c := 0) (Nat.zero_le d)
  let αk : Fin 5 → Fin d → ℝ := fun k => if k = 3 then (fun _ => 1) else α4
  let βk : Fin 5 → Fin d → ℝ := fun k => if k = 3 then (fun _ => 1) else β4
  have hαk : ∀ k i, 0 ≤ αk k i := fun k i => by dsimp only [αk]; split_ifs; exact zero_le_one; exact hα4 i
  have hβk : ∀ k i, 0 ≤ βk k i := fun k i => by dsimp only [βk]; split_ifs; exact zero_le_one; exact hβ4 i
  have hfm3 (m : ℕ) (hm : m ≤ d) : factorMult d (αk 3) (βk 3) m = 1 := by
    have hfp : ∀ j : ℕ, factorPoly j (fun _ => (1 : ℝ)) (fun _ => 1) = (1 + Polynomial.X) ^ j := by
      intro j; induction j with
      | zero => simp [factorPoly]
      | succ j ih => rw [factorPoly_succ, ih, pow_succ, mul_comm]; simp
    simp only [αk, βk, ↓reduceIte, factorMult, hfp d]
    rw [add_comm, Polynomial.coeff_X_add_one_pow]
    exact div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne')
  have hfm4' (m : ℕ) (hm : m ≤ d) : factorMult d (αk 4) (βk 4) m = if m = 0 then 1 else 0 := by
    have h43 : (4 : Fin 5) ≠ 3 := by decide
    simp only [αk, βk, h43, ↓reduceIte, hfm4 m hm, Nat.choose_zero_right, Nat.cast_one, div_one]
  have hrr2_blk := stronglyRayleigh_pf2_global_rr2 T_blk hT_blk_RS hT_blk_nn
    (0 : Fin 5) 1 2 (by decide) (by decide) (by decide) αk βk hαk hβk hwr hi hj
  dsimp only at hrr2_blk
  let w5 : Fin 5 → ℕ → ℝ := fun k m =>
    if k = 0 ∨ k = 1 then 1 else if k = 2 then wr m else factorMult d (αk k) (βk k) m
  have hM_eq (i j : ℕ) :
      (∑ c ∈ validCounts d 5, if c 0 = i ∧ c 1 = j then tensorCountLaw T_blk c * ∏ k : Fin 5, w5 k (c k) else 0) =
      (Nat.factorial d : ℝ) * M i j := by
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
            if occupancy a = c ∧ c 0 = i ∧ c 1 = j then T_blk.coeff a * ∏ k : Fin 5, w5 k (c k) else 0 := by
        intro c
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
          (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
            ∑ σ : Fin d ↪ Fin N,
              if Finset.univ.image σ = T ∧ (fun r => blk (σ r)) = a then μ T else 0) *
            ∏ k : Fin 5, w5 k (occupancy a k)
        else 0) =
        ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
          ∑ σ : Fin d ↪ Fin N,
            if Finset.univ.image σ = T ∧ (fun r => blk (σ r)) = a ∧
               occupancy a 0 = i ∧ occupancy a 1 = j
            then μ T * ∏ k : Fin 5, w5 k (occupancy a k) else 0 := by
      intro a
      by_cases hij : occupancy a 0 = i ∧ occupancy a 1 = j
      · simp only [hij, and_true, ↓reduceIte, Finset.sum_mul]
        refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp
      · simp [hij]
    simp_rw [hpush2]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hT_card : T.card = d := (Finset.mem_powersetCard.mp hT).2
    rw [Finset.sum_comm]
    have hinner :
        (∑ σ : Fin d ↪ Fin N, ∑ a : Fin d → Fin 5,
          if Finset.univ.image σ = T ∧ (fun r => blk (σ r)) = a ∧
             occupancy a 0 = i ∧ occupancy a 1 = j
          then μ T * ∏ k : Fin 5, w5 k (occupancy a k) else 0) =
        ∑ σ : Fin d ↪ Fin N,
          if Finset.univ.image σ = T ∧ (T ∩ U).card = i ∧ (T ∩ V).card = j
          then μ T * wS T else 0 := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_eq_single (fun r => blk (σ r))]
      · by_cases himg : Finset.univ.image σ = T
        · have hocc_k (k : Fin 5) :
              occupancy (fun r => blk (σ r)) k = (T.filter (fun x => blk x = k)).card := by
            unfold occupancy; rw [← himg]
            refine Finset.card_bij (fun r _ => σ r)
              (fun r hr => Finset.mem_filter.mpr
                ⟨Finset.mem_image_of_mem _ (Finset.mem_univ r), (Finset.mem_filter.mp hr).2⟩)
              (fun r₁ _ r₂ _ h => σ.injective h)
              (fun x hx => by
                obtain ⟨hxm, hxk⟩ := Finset.mem_filter.mp hx
                obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hxm
                exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hxk⟩, rfl⟩)
          have hocc0 : occupancy (fun r => blk (σ r)) 0 = (T ∩ U).card := by
            rw [hocc_k 0]; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_inter]
            refine and_congr_right fun _ => ⟨fun h => ?_, fun h => by simp [blk, h]⟩
            by_contra hnU; simp only [blk, hnU, ↓reduceIte] at h; split_ifs at h <;> simp at h
          have hocc1 : occupancy (fun r => blk (σ r)) 1 = (T ∩ V).card := by
            rw [hocc_k 1]; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_inter]
            refine and_congr_right fun _ => ⟨fun h => ?_, fun h => by
              have hnU : x ∉ U := fun hU => Finset.disjoint_left.mp hUV hU h
              simp [blk, hnU, h]⟩
            by_contra hnV; simp only [blk, hnV, ↓reduceIte] at h; split_ifs at h <;> simp at h
          have hocc2 : occupancy (fun r => blk (σ r)) 2 = (T ∩ R).card := by
            rw [hocc_k 2]; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_inter]
            refine and_congr_right fun _ => ⟨fun h => ?_, fun h => by
              have hnU : x ∉ U := fun hU => Finset.disjoint_left.mp hUR hU h
              have hnV : x ∉ V := fun hV => Finset.disjoint_left.mp hVR hV h
              simp [blk, hnU, hnV, h]⟩
            by_contra hnR; simp only [blk, hnR, ↓reduceIte] at h; split_ifs at h <;> simp at h
          have hocc4 : occupancy (fun r => blk (σ r)) 4 = 0 ↔ T ⊆ U ∪ V ∪ R ∪ S := by
            rw [hocc_k 4, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            constructor
            · intro h x hxT; by_contra hnot; simp only [Finset.mem_union, not_or] at hnot
              exact h hxT (by simp [blk, hnot.1.1.1, hnot.1.1.2, hnot.1.2, hnot.2])
            · intro h x hxT h4
              have hmem := h hxT; simp only [Finset.mem_union] at hmem
              rcases hmem with ((hxU | hxV) | hxR) | hxS
              · simp [blk, hxU] at h4
              · have hnU : x ∉ U := fun hU => Finset.disjoint_left.mp hUV hU hxV
                simp [blk, hnU, hxV] at h4
              · have hnU : x ∉ U := fun hU => Finset.disjoint_left.mp hUR hU hxR
                have hnV : x ∉ V := fun hV => Finset.disjoint_left.mp hVR hV hxR
                simp [blk, hnU, hnV, hxR] at h4
              · have hnU : x ∉ U := fun hU => Finset.disjoint_left.mp hUS hU hxS
                have hnV : x ∉ V := fun hV => Finset.disjoint_left.mp hVS hV hxS
                have hnR : x ∉ R := fun hR => Finset.disjoint_left.mp hRS hR hxS
                simp [blk, hnU, hnV, hnR, hxS] at h4
          have hocc_le (k : Fin 5) : occupancy (fun r => blk (σ r)) k ≤ d := by
            calc occupancy (fun r => blk (σ r)) k ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
              _ = d := Fintype.card_fin d
          have hw_eq : ∏ k : Fin 5, w5 k (occupancy (fun r => blk (σ r)) k) = wS T := by
            rw [Fin.prod_univ_five]
            simp only [w5, wS, Fin.isValue, Fin.reduceEq, true_or, false_or, or_self, ↓reduceIte,
              one_mul, hfm3 _ (hocc_le 3), hfm4' _ (hocc_le 4), mul_one, hocc2]
            by_cases hsub : T ⊆ U ∪ V ∪ R ∪ S
            · simp only [hsub, hocc4.mpr hsub, ↓reduceIte, mul_one]
            · have h4ne : occupancy (fun r => blk (σ r)) 4 ≠ 0 := fun h => hsub (hocc4.mp h)
              simp only [hsub, h4ne, ↓reduceIte, mul_zero]
          simp only [himg, true_and, hocc0, hocc1, hw_eq]
        · simp [himg]
      · intro a _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hinner]
    by_cases hijT : (T ∩ U).card = i ∧ (T ∩ V).card = j
    · simp only [hijT, and_true, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, card_emb_image_eq_factorial hT_card, nsmul_eq_mul]
    · simp [hijT]
  rw [hM_eq i₁ j₁, hM_eq i₂ j₂, hM_eq i₁ j₂, hM_eq i₂ j₁] at hrr2_blk
  have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) ^ 2 := by positivity
  nlinarith

/-- **GRAND UNIFIED THEOREM (Arbitrary Interval-Report Block-Count CNA)**:
For EVERY homogeneous Strongly Rayleigh measure `μ` on `Finset (Fin N)` of size `d`,
ANY pairwise disjoint blocks `U, V, R, S : Finset (Fin N)`, ANY interval `[L, U_hi]` (`0 ≤ L, U_hi`),
and ANY two nondecreasing functions `f, g : ℕ → ℝ`:
`Cov(f(|T ∩ U|), g(|T ∩ V|) | L ≤ |T ∩ R| ≤ U_hi, T ⊆ U ∪ V ∪ R ∪ S) ≤ 0`! -/
theorem stronglyRayleigh_interval_block_cna {N d : ℕ} (μ : Finset (Fin N) → ℝ)
    (hSR : IsHomogeneousSR d μ)
    (U V R S : Finset (Fin N))
    (hUV : Disjoint U V) (hUR : Disjoint U R) (hUS : Disjoint U S)
    (hVR : Disjoint V R) (hVS : Disjoint V S) (hRS : Disjoint R S)
    (L U_hi : ℕ) (f g : ℕ → ℝ) (hf : Monotone f) (hg : Monotone g) :
    let wS : Finset (Fin N) → ℝ := fun T =>
      if T ⊆ U ∪ V ∪ R ∪ S ∧ L ≤ (T ∩ R).card ∧ (T ∩ R).card ≤ U_hi then 1 else 0
    let P := (Finset.univ : Finset (Fin N)).powersetCard d
    (∑ T ∈ P, μ T * wS T) * (∑ T ∈ P, μ T * wS T * f (T ∩ U).card * g (T ∩ V).card) ≤
    (∑ T ∈ P, μ T * wS T * f (T ∩ U).card) * (∑ T ∈ P, μ T * wS T * g (T ∩ V).card) := by
  intro wS P
  let wr : ℕ → ℝ := fun k => if L ≤ k ∧ k ≤ U_hi then 1 else 0
  have hwS_eq : ∀ T, wS T = if T ⊆ U ∪ V ∪ R ∪ S then wr (T ∩ R).card else 0 := fun T => by
    dsimp only [wS, wr]; by_cases h1 : T ⊆ U ∪ V ∪ R ∪ S <;> by_cases h2 : L ≤ (T ∩ R).card ∧ (T ∩ R).card ≤ U_hi <;> simp [h2]
  let M (i j : ℕ) : ℝ := ∑ T ∈ P, if (T ∩ U).card = i ∧ (T ∩ V).card = j then μ T * wS T else 0
  have hrr2 : ∀ i₁ i₂ j₁ j₂, i₁ ≤ i₂ → j₁ ≤ j₂ → M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁ := by
    intro i₁ i₂ j₁ j₂ hi hj
    have h := stronglyRayleigh_pf2_block_rr2 μ hSR U V R S hUV hUR hUS hVR hVS hRS
      (isPF2Seq_interval L U_hi) hi hj
    dsimp only at h
    have hEq (i j : ℕ) : (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
        if (T ∩ U).card = i ∧ (T ∩ V).card = j then
          μ T * (if T ⊆ U ∪ V ∪ R ∪ S then if L ≤ (T ∩ R).card ∧ (T ∩ R).card ≤ U_hi then 1 else 0 else 0)
        else 0) = M i j :=
      Finset.sum_congr rfl fun T _ => by simp only [hwS_eq T, wr]
    rw [hEq i₁ j₁, hEq i₂ j₂, hEq i₁ j₂, hEq i₂ j₁] at h
    exact h
  have hsum_gen (h : ℕ → ℕ → ℝ) :
      (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), M i j * h i j) =
      ∑ T ∈ P, μ T * wS T * h (T ∩ U).card (T ∩ V).card := by
    simp only [M, Finset.sum_mul]
    calc (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
            ∑ T ∈ P, (if (T ∩ U).card = i ∧ (T ∩ V).card = j then μ T * wS T else 0) * h i j)
        = ∑ i ∈ Finset.range (d + 1), ∑ T ∈ P, ∑ j ∈ Finset.range (d + 1),
            (if (T ∩ U).card = i ∧ (T ∩ V).card = j then μ T * wS T else 0) * h i j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ T ∈ P, ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
            (if (T ∩ U).card = i ∧ (T ∩ V).card = j then μ T * wS T else 0) * h i j := Finset.sum_comm
      _ = ∑ T ∈ P, μ T * wS T * h (T ∩ U).card (T ∩ V).card := by
          refine Finset.sum_congr rfl fun T hT => ?_
          have hT_card : T.card = d := (Finset.mem_powersetCard.mp hT).2
          have hU_lt : (T ∩ U).card ∈ Finset.range (d + 1) :=
            Finset.mem_range.mpr (Nat.lt_succ_of_le (hT_card ▸ Finset.card_le_card Finset.inter_subset_left))
          have hV_lt : (T ∩ V).card ∈ Finset.range (d + 1) :=
            Finset.mem_range.mpr (Nat.lt_succ_of_le (hT_card ▸ Finset.card_le_card Finset.inter_subset_left))
          rw [Finset.sum_eq_single (T ∩ U).card]
          · rw [Finset.sum_eq_single (T ∩ V).card]
            · simp
            · intro j _ hne; simp [Ne.symm hne]
            · intro h; exact absurd hV_lt h
          · intro i _ hne; refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hne]
          · intro h; exact absurd hU_lt h
  have hcov := rr2_implies_neg_cov d M hrr2 f g hf hg
  have h0 := hsum_gen (fun _ _ => 1)
  have hf' := hsum_gen (fun i _ => f i)
  have hg' := hsum_gen (fun _ j => g j)
  have hfg := hsum_gen (fun i j => f i * g j)
  simp only [mul_one] at h0
  have hfg' : (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), M i j * f i * g j) =
      ∑ T ∈ P, μ T * wS T * f (T ∩ U).card * g (T ∩ V).card := by
    calc _ = ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), M i j * (f i * g j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ T ∈ P, μ T * wS T * (f (T ∩ U).card * g (T ∩ V).card) := hfg
      _ = ∑ T ∈ P, μ T * wS T * f (T ∩ U).card * g (T ∩ V).card :=
          Finset.sum_congr rfl fun T _ => by ring
  rw [h0, hf', hg', hfg'] at hcov
  exact hcov

/-- **Corollary 1: Symmetric Exclusion Process (SEP) Arbitrary-Interval Block-Count CNA**:
For ANY finite-time Symmetric Exclusion Process starting from ANY configuration `T₀`,
conditioning on ANY interval report `L ≤ |T ∩ R| ≤ U_hi` preserves full block-count CNA! -/
theorem sep_interval_block_cna {N d : ℕ} (T₀ : Finset (Fin N)) (hT₀ : T₀.card = d)
    (steps : List (Fin N × Fin N × ℝ)) (hsteps : ∀ s ∈ steps, 0 ≤ s.2.2 ∧ s.2.2 ≤ 1)
    (U V R S : Finset (Fin N))
    (hUV : Disjoint U V) (hUR : Disjoint U R) (hUS : Disjoint U S)
    (hVR : Disjoint V R) (hVS : Disjoint V S) (hRS : Disjoint R S)
    (L U_hi : ℕ) (f g : ℕ → ℝ) (hf : Monotone f) (hg : Monotone g) :
    let μ := sepChain steps (fun T => if T = T₀ then 1 else 0)
    let wS : Finset (Fin N) → ℝ := fun T =>
      if T ⊆ U ∪ V ∪ R ∪ S ∧ L ≤ (T ∩ R).card ∧ (T ∩ R).card ≤ U_hi then 1 else 0
    let P := (Finset.univ : Finset (Fin N)).powersetCard d
    (∑ T ∈ P, μ T * wS T) * (∑ T ∈ P, μ T * wS T * f (T ∩ U).card * g (T ∩ V).card) ≤
    (∑ T ∈ P, μ T * wS T * f (T ∩ U).card) * (∑ T ∈ P, μ T * wS T * g (T ∩ V).card) :=
  stronglyRayleigh_interval_block_cna _
    (sepChain_preserves_isHomogeneousSR steps hsteps _ (singleton_isHomogeneousSR T₀ hT₀))
    U V R S hUV hUR hUS hVR hVS hRS L U_hi f g hf hg

/-- **Corollary 2: Weighted `k`-Subset / Conditional Bernoulli Arbitrary-Interval Block-Count CNA**: -/
theorem weightedSubset_interval_block_cna {N d : ℕ} (hd : d ≤ N) (w : Fin N → ℝ)
    (hw : ∀ i, 0 < w i)
    (U V R S : Finset (Fin N))
    (hUV : Disjoint U V) (hUR : Disjoint U R) (hUS : Disjoint U S)
    (hVR : Disjoint V R) (hVS : Disjoint V S) (hRS : Disjoint R S)
    (L U_hi : ℕ) (f g : ℕ → ℝ) (hf : Monotone f) (hg : Monotone g) :
    let μ : Finset (Fin N) → ℝ := fun T => ∏ i ∈ T, w i
    let wS : Finset (Fin N) → ℝ := fun T =>
      if T ⊆ U ∪ V ∪ R ∪ S ∧ L ≤ (T ∩ R).card ∧ (T ∩ R).card ≤ U_hi then 1 else 0
    let P := (Finset.univ : Finset (Fin N)).powersetCard d
    (∑ T ∈ P, μ T * wS T) * (∑ T ∈ P, μ T * wS T * f (T ∩ U).card * g (T ∩ V).card) ≤
    (∑ T ∈ P, μ T * wS T * f (T ∩ U).card) * (∑ T ∈ P, μ T * wS T * g (T ∩ V).card) :=
  stronglyRayleigh_interval_block_cna _ (weightedSubset_isHomogeneousSR hd w hw)
    U V R S hUV hUR hUS hVR hVS hRS L U_hi f g hf hg

end IntervalUrns.StronglyRayleighIntervalReport
