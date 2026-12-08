import research.IntervalUrns.StronglyRayleighIntervalReport

/-!
# The Strongly Rayleigh `PF₂` Ladder, `count_law_NA_of_rr2` Bridge, and 3-Block Simultaneous Interval CNA

This module connects the Strongly Rayleigh `PF₂` engine (`StronglyRayleighIntervalReport.lean`, PR #196)
directly to the repo's universal count-law negative association catapult `count_law_NA_of_rr2`
(`CoupConjectures.lean`), following the unified architecture proposed in the PR #200 toolkit review:

1. **Reusable Block-Encoding Lemma (`srBlockLaw_tensor_encoding`)**:
   Every homogeneous Strongly Rayleigh measure `μ` of rank `d` on `Fin N` partitioned by
   `block : Fin N → Fin n` encodes into a nonnegative `RealStable` symmetric tensor `T : SymTensor d n`
   with `tensorCountLaw T x = d! * srBlockLaw d μ ∅ (fun _ => 1) block x`.
2. **Weights as Predicates (`IsPSMult`)**:
   `IsPSMult d w` packages nonnegative scalar multiples of `factorMult d α β`, with producers
   `isPSMult_one`, `isPSMult_exact_pin`, `isPSMult_const_mul`.
3. **The Unified Ladder (`PF2TiltRR2 d n k`)**:
   Rung `k` asserts `RR2` of every `(u, v)` marginal when all coordinates carry `IsPF2Seq` weights
   and at most `k` coordinates outside `{u, v}` fail to be `IsPSMult d`:
   - **`pf2TiltRR2_zero`** (`k = 0`): classical Pólya–Schur case.
   - **`pf2TiltRR2_one`** (`k = 1`): proved from `stronglyRayleigh_pf2_global_rr2` + `rr2_mul_row_col`.
   - `k = 2` (open; contains Goldman's Theorem 3) and `k ≥ 3` (open; contains Goldman's conjecture).
4. **Universal Conditional Meta-Theorem (`tensor_pf2_cna_of_pf2TiltRR2`, `srBlockLaw_pf2_cna_of_pf2TiltRR2`)**:
   Via `count_law_NA_of_rr2`, rung `k = n - 2` (`PF2TiltRR2 d n (n - 2)`) immediately implies **full
   simultaneous `PF₂` / arbitrary-interval Conditional Negative Association** on all `n` blocks!
5. **Unconditional 3-Block Simultaneous Arbitrary-Interval / `PF₂` Full CNA
   (`tensor_3block_simultaneous_pf2_cna`, `stronglyRayleigh_3block_simultaneous_pf2_cna`,
   `stronglyRayleigh_3block_simultaneous_interval_cna`)**:
   For `n = 3`, `n - 2 = 1`, so `pf2TiltRR2_one d 3` fires `count_law_NA_of_rr2` unconditionally!
   For EVERY homogeneous Strongly Rayleigh measure `μ`, EVERY 3-block partition `block : Fin N → Fin 3`,
   and **THREE SIMULTANEOUS arbitrary intervals** `L k ≤ |T ∩ U_k| ≤ U k` (or three simultaneous
   `IsPF2Seq` weights), the 3-block count law satisfies full `negCovCounts`.
-/

open scoped BigOperators

namespace IntervalUrns.StronglyRayleighLadder

open IntervalUrns IntervalUrns.Conjectures IntervalUrns.CoupConjectures
open IntervalUrns.BoldAdvances IntervalUrns.RealStablePolyaSchur
open IntervalUrns.StronglyRayleighLowerCutoff
open IntervalUrns.StronglyRayleighGlobalCNA
open IntervalUrns.StronglyRayleighIntervalReport

private lemma isPF2Seq_mul' {w1 w2 : ℕ → ℝ} (h1 : IsPF2Seq w1) (h2 : IsPF2Seq w2) :
    IsPF2Seq (fun k => w1 k * w2 k) := by
  refine ⟨fun k => mul_nonneg (h1.1 k) (h2.1 k), fun i j m hij => ?_⟩
  have ha := h1.2 i j m hij
  have hb := h2.2 i j m hij
  calc (w1 i * w2 i) * (w1 (j + m) * w2 (j + m))
      = (w1 i * w1 (j + m)) * (w2 i * w2 (j + m)) := by ring
    _ ≤ (w1 (i + m) * w1 j) * (w2 (i + m) * w2 j) :=
        mul_le_mul ha hb (mul_nonneg (h2.1 i) (h2.1 (j + m))) (mul_nonneg (h1.1 (i + m)) (h1.1 j))
    _ = (w1 (i + m) * w2 (i + m)) * (w1 j * w2 j) := by ring

/-! ### Part 1: Reusable Block-Encoding Lemma (`srBlockLaw_tensor_encoding`) -/

/-- **Reusable Block-Encoding Lemma**:
Every homogeneous Strongly Rayleigh measure `μ` of rank `d` on `Fin N` partitioned into `n` blocks
by `block : Fin N → Fin n` encodes into a nonnegative `RealStable` symmetric tensor `T : SymTensor d n`
such that `tensorCountLaw T x = d! * srBlockLaw d μ ∅ (fun _ => 1) block x` for every `x : Counts n`. -/
theorem srBlockLaw_tensor_encoding {N d n : ℕ} (μ : Finset (Fin N) → ℝ)
    (hSR : IsHomogeneousSR d μ) (block : Fin N → Fin n) :
    ∃ T : SymTensor d n, RealStable T ∧ (∀ a, 0 ≤ T.coeff a) ∧
      ∀ x : Counts n, tensorCountLaw T x =
        (Nat.factorial d : ℝ) * srBlockLaw d μ ∅ (fun _ => 1) block x := by
  let T_blk : SymTensor d n := {
    coeff := fun a =>
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
        ∑ σ : Fin d ↪ Fin N,
          if Finset.univ.image σ = S ∧ (fun r => block (σ r)) = a then μ S else 0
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
      have hfun : (fun r => block ((eqv τ) r)) = a ↔ (fun r => block (τ r)) = a ∘ σp := by
        simp only [eqv, Equiv.coe_fn_mk, Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
        constructor
        · intro h; funext r; have := congrFun h (σp r); simpa using this
        · intro h; funext r; have := congrFun h (σp.symm r); simpa using this
      simp only [himg, hfun]
  }
  have heval_blk (z : Fin n → ℂ) :
      evalC T_blk z = (Nat.factorial d : ℂ) * srPoly d μ (fun x => z (block x)) := by
    unfold evalC T_blk srPoly
    simp only [Complex.ofReal_sum]; simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hS_card : S.card = d := (Finset.mem_powersetCard.mp hS).2
    rw [Finset.sum_comm]
    have hinner :
        (∑ σ : Fin d ↪ Fin N, ∑ a : Fin d → Fin n,
          ((if Finset.univ.image σ = S ∧ (fun r => block (σ r)) = a then μ S else 0 : ℝ) : ℂ) *
            ∏ r : Fin d, z (a r)) =
        ∑ σ : Fin d ↪ Fin N,
          if Finset.univ.image σ = S then (μ S : ℂ) * ∏ x ∈ S, z (block x) else 0 := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_eq_single (fun r => block (σ r))]
      · by_cases himg : Finset.univ.image σ = S
        · simp only [himg, and_self, ↓reduceIte]; congr 1
          rw [← himg, Finset.prod_image (fun r₁ _ r₂ _ h => σ.injective h)]
        · simp [himg]
      · intro a _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hinner, ← Finset.sum_filter, Finset.sum_const, card_emb_image_eq_factorial hS_card, nsmul_eq_mul]
  refine ⟨T_blk, fun z hz => ?_, fun a => ?_, fun y => ?_⟩
  · rw [heval_blk z]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
      (hSR.2 (fun x => z (block x)) (fun x => hz (block x)))
  · dsimp only [T_blk]
    exact Finset.sum_nonneg fun S hS => Finset.sum_nonneg fun σ _ => by
      split_ifs; exact hSR.1 S hS; exact le_rfl
  · -- Match `tensorCountLaw T_blk y` with `d! * srBlockLaw d μ ∅ 1 block y`!
    -- First compute `tensorCountLaw T_blk y`:
    have hL : tensorCountLaw T_blk y =
        (Nat.factorial d : ℝ) * ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
          if (fun j : Fin n => (S.filter (fun i => block i = j)).card) = y then μ S else 0 := by
      unfold tensorCountLaw
      dsimp only [T_blk]
      have hpush : ∀ a : Fin d → Fin n,
          (if occupancy a = y then
            ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
              ∑ σ : Fin d ↪ Fin N,
                if Finset.univ.image σ = S ∧ (fun r => block (σ r)) = a then μ S else 0
          else 0) =
          ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
            ∑ σ : Fin d ↪ Fin N,
              if Finset.univ.image σ = S ∧ (fun r => block (σ r)) = a ∧ occupancy a = y then μ S else 0 := fun a => by
        by_cases ha : occupancy a = y
        · simp only [ha, and_true, ↓reduceIte]
        · simp [ha]
      simp_rw [hpush]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hS_card : S.card = d := (Finset.mem_powersetCard.mp hS).2
      rw [Finset.sum_comm]
      have hinner :
          (∑ σ : Fin d ↪ Fin N, ∑ a : Fin d → Fin n,
            if Finset.univ.image σ = S ∧ (fun r => block (σ r)) = a ∧ occupancy a = y then μ S else 0) =
          ∑ σ : Fin d ↪ Fin N,
            if Finset.univ.image σ = S ∧ (fun j : Fin n => (S.filter (fun i => block i = j)).card) = y
            then μ S else 0 := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_eq_single (fun r => block (σ r))]
        · by_cases himg : Finset.univ.image σ = S
          · have hocc_eq : occupancy (fun r => block (σ r)) = fun j : Fin n => (S.filter (fun i => block i = j)).card := by
              funext j; unfold occupancy; rw [← himg]
              refine Finset.card_bij (fun r _ => σ r)
                (fun r hr => Finset.mem_filter.mpr
                  ⟨Finset.mem_image_of_mem σ (Finset.mem_univ r), (Finset.mem_filter.mp hr).2⟩)
                (fun r₁ _ r₂ _ h => σ.injective h)
                (fun i hi => by
                  obtain ⟨hi_img, hi_blk⟩ := Finset.mem_filter.mp hi
                  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi_img
                  exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hi_blk⟩, rfl⟩)
            simp [himg, hocc_eq]
          · simp [himg]
        · intro a _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hinner]
      by_cases hy : (fun j : Fin n => (S.filter (fun i => block i = j)).card) = y
      · simp only [hy, and_true, ↓reduceIte]
        rw [← Finset.sum_filter, Finset.sum_const, card_emb_image_eq_factorial hS_card, nsmul_eq_mul]
      · simp [hy]
    -- Now compute `srBlockLaw d μ ∅ 1 block y` directly over `powersetCard d`:
    have hR : srBlockLaw d μ ∅ (fun _ => 1) block y =
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
          if (fun j : Fin n => (S.filter (fun i => block i = j)).card) = y then μ S else 0 := by
      unfold srBlockLaw
      have hstep : (∑ x ∈ validCounts d N, if blockCounts block x = y then srCountLaw d μ ∅ (fun _ => 1) x else 0) =
          ∑ x ∈ validCounts d N, ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
            if setInd S = x ∧ blockCounts block x = y then μ S else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold srCountLaw
        by_cases hx : blockCounts block x = y
        · simp only [hx, and_true, ↓reduceIte, Finset.empty_subset, Finset.prod_const_one, mul_one, true_and]
        · simp [hx]
      rw [hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hS_card : S.card = d := (Finset.mem_powersetCard.mp hS).2
      have hindS_mem : setInd S ∈ validCounts d N := by
        unfold validCounts
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, ?_⟩
        · unfold setInd; split_ifs with hi
          · have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩; omega
          · omega
        · unfold setInd
          rw [Finset.sum_boole, Nat.cast_id]
          have : Finset.univ.filter (fun i : Fin N => i ∈ S) = S := by ext i; simp
          rw [this, hS_card]
      have hblkS : blockCounts block (setInd S) = fun j : Fin n => (S.filter (fun i => block i = j)).card := by
        funext j; unfold blockCounts setInd
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1; ext i; simp [and_comm]
      rw [Finset.sum_eq_single (setInd S)]
      · simp [hblkS]
      · intro x _ hne; simp [Ne.symm hne]
      · intro h; exact absurd hindS_mem h
    rw [hL, hR]

/-! ### Part 2: Weights as Predicates (`IsPSMult`) & Row/Column Scaling -/

/-- A weight sequence `w : ℕ → ℝ` is a **nonnegative Pólya–Schur multiplier** of degree `d`
if on `{0, ..., d}` it agrees with `c * factorMult d α β` for some `c ≥ 0` and `α, β ≥ 0`. -/
def IsPSMult (d : ℕ) (w : ℕ → ℝ) : Prop :=
  ∃ (c : ℝ) (α β : Fin d → ℝ), 0 ≤ c ∧ (∀ i, 0 ≤ α i) ∧ (∀ i, 0 ≤ β i) ∧
    ∀ m ≤ d, w m = c * factorMult d α β m

/-- The constant-1 weight is a Pólya–Schur multiplier. -/
lemma isPSMult_one (d : ℕ) : IsPSMult d (fun _ => 1) := by
  refine ⟨1, fun _ => 1, fun _ => 1, zero_le_one, fun _ => zero_le_one, fun _ => zero_le_one, fun m hm => ?_⟩
  have hfp : ∀ j : ℕ, factorPoly j (fun _ => (1 : ℝ)) (fun _ => 1) = (1 + Polynomial.X) ^ j := by
    intro j; induction j with
    | zero => simp [factorPoly]
    | succ j ih => rw [factorPoly_succ, ih, pow_succ, mul_comm]; simp
  simp only [one_mul, factorMult, hfp d]
  rw [add_comm, Polynomial.coeff_X_add_one_pow]
  exact (div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne')).symm

/-- Any exact-pin indicator `m ↦ if m = q then 1 else 0` (`q ≤ d`) is a Pólya–Schur multiplier. -/
lemma isPSMult_exact_pin {d q : ℕ} (hq : q ≤ d) :
    IsPSMult d (fun m => if m = q then 1 else 0) := by
  obtain ⟨α, β, hα, hβ, hfm⟩ := factorMult_exact_pin (d := d) (c := q) hq
  refine ⟨(Nat.choose d q : ℝ), α, β, by positivity, hα, hβ, fun m hm => ?_⟩
  dsimp only; rw [hfm m hm]
  split_ifs with hmq
  · rw [mul_one_div, div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hq).ne')]
  · rw [mul_zero]

/-- Multiplying rows and columns of an `RR2` table by nonnegative weights preserves `RR2`. -/
lemma rr2_mul_row_col {M : ℕ → ℕ → ℝ} (hM : RR2 M)
    {a b : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    RR2 (fun i j => a i * b j * M i j) := by
  intro i₁ i₂ j₁ j₂ hi hj
  have h := hM i₁ i₂ j₁ j₂ hi hj
  have hfac : 0 ≤ a i₁ * a i₂ * b j₁ * b j₂ :=
    mul_nonneg (mul_nonneg (mul_nonneg (ha i₁) (ha i₂)) (hb j₁)) (hb j₂)
  calc (a i₁ * b j₁ * M i₁ j₁) * (a i₂ * b j₂ * M i₂ j₂)
      = (a i₁ * a i₂ * b j₁ * b j₂) * (M i₁ j₁ * M i₂ j₂) := by ring
    _ ≤ (a i₁ * a i₂ * b j₁ * b j₂) * (M i₁ j₂ * M i₂ j₁) := mul_le_mul_of_nonneg_left h hfac
    _ = (a i₁ * b j₂ * M i₁ j₂) * (a i₂ * b j₁ * M i₂ j₁) := by ring

/-! ### Part 3: The Unified `PF₂` Ladder (`PF2TiltRR2`) & Rungs `k = 0, 1` -/

/-- **Rung `k` of the Strongly Rayleigh `PF₂` Ladder (`PF2TiltRR2 d n k`)**:
For every nonnegative `RealStable` symmetric tensor `T : SymTensor d n`, every pair `u ≠ v`,
and every tuple of `PF₂` weights `w : Fin n → ℕ → ℝ` such that at most `k` coordinates outside
`{u, v}` fail to be Pólya–Schur multipliers (`IsPSMult d`), the `(u, v)` marginal table of
`x ↦ tensorCountLaw T x * ∏ r, w r (x r)` is `RR2`. -/
def PF2TiltRR2 (d n k : ℕ) : Prop :=
  ∀ (T : SymTensor d n), RealStable T → (∀ a, 0 ≤ T.coeff a) →
  ∀ (u v : Fin n), u ≠ v →
  ∀ (w : Fin n → ℕ → ℝ), (∀ r, IsPF2Seq (w r)) →
    (∃ S : Finset (Fin n), S.card ≤ k ∧ ∀ r, r ≠ u → r ≠ v → r ∉ S → IsPSMult d (w r)) →
    RR2 (fun i j => ∑ x ∈ validCounts d n,
      if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0)

/-- Monotonicity of the ladder: rung `k₂` implies rung `k₁` for `k₁ ≤ k₂`. -/
lemma pf2TiltRR2_mono {d n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : PF2TiltRR2 d n k₂) :
    PF2TiltRR2 d n k₁ :=
  fun T hRS hnn u v huv w hw ⟨S, hSc, hS⟩ =>
    h T hRS hnn u v huv w hw ⟨S, le_trans hSc hk, hS⟩

/-- **Rung `k = 1` of the Ladder (`pf2TiltRR2_one`)**:
Derived directly from `stronglyRayleigh_pf2_global_rr2` (PR #196) plus `rr2_mul_row_col`! -/
theorem pf2TiltRR2_one (d n : ℕ) : PF2TiltRR2 d n 1 := by
  intro T hRS hnn u v huv w hw ⟨S, hSc, hS⟩
  -- Pick `r₀ ∉ {u, v}` carrying the single general `PF₂` weight (if any exists; if `n = 2`, trivial!).
  by_cases hex : ∃ r₀ : Fin n, r₀ ≠ u ∧ r₀ ≠ v
  · -- Choose `r₀`: if `S \ {u, v}` is nonempty, pick its unique element; else pick any `r₀ ∉ {u, v}`.
    have hr₀_ex : ∃ r₀ : Fin n, r₀ ≠ u ∧ r₀ ≠ v ∧ ∀ r, r ≠ u → r ≠ v → r ≠ r₀ → IsPSMult d (w r) := by
      by_cases hS' : (S.filter (fun r => r ≠ u ∧ r ≠ v)).Nonempty
      · obtain ⟨r₀, hr₀⟩ := hS'
        obtain ⟨hr₀S, hr₀u, hr₀v⟩ := Finset.mem_filter.mp hr₀
        refine ⟨r₀, hr₀u, hr₀v, fun r hru hrv hrr₀ => hS r hru hrv fun hrS => ?_⟩
        have hsub : ({r₀, r} : Finset (Fin n)) ⊆ S := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | h2
          · exact hr₀S
          · rw [Finset.mem_singleton.mp h2]; exact hrS
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair (Ne.symm hrr₀)] at h2
        omega
      · obtain ⟨r₀, hr₀u, hr₀v⟩ := hex
        refine ⟨r₀, hr₀u, hr₀v, fun r hru hrv _ => hS r hru hrv fun hrS => ?_⟩
        exact hS' ⟨r, Finset.mem_filter.mpr ⟨hrS, hru, hrv⟩⟩
    obtain ⟨r₀, hru, hrv, hother⟩ := hr₀_ex
    -- Extract `(ck r, αk r, βk r)` for each `r ∉ {u, v, r₀}` via `Classical.choose`!
    have hex_ps : ∀ r : Fin n, ∃ c : ℝ, ∃ α β : Fin d → ℝ,
        0 ≤ c ∧ (∀ i, 0 ≤ α i) ∧ (∀ i, 0 ≤ β i) ∧
        (r ≠ u → r ≠ v → r ≠ r₀ → ∀ m ≤ d, w r m = c * factorMult d α β m) := fun r => by
      by_cases h : r ≠ u ∧ r ≠ v ∧ r ≠ r₀
      · obtain ⟨c, α, β, hc, hα, hβ, heq⟩ := hother r h.1 h.2.1 h.2.2
        exact ⟨c, α, β, hc, hα, hβ, fun _ _ _ => heq⟩
      · exact ⟨1, fun _ => 1, fun _ => 1, zero_le_one, fun _ => zero_le_one, fun _ => zero_le_one,
          fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
    choose ck αk βk hck hαk hβk hweq using hex_ps
    have hbase : RR2 (fun i j => ∑ x ∈ validCounts d n,
        if x u = i ∧ x v = j then tensorCountLaw T x *
          ∏ r : Fin n, (if r = u ∨ r = v then (1 : ℝ) else if r = r₀ then w r₀ (x r) else factorMult d (αk r) (βk r) (x r))
        else 0) :=
      fun i₁ i₂ j₁ j₂ hi hj =>
        stronglyRayleigh_pf2_global_rr2 T hRS hnn u v r₀ huv hru hrv αk βk hαk hβk (hw r₀) hi hj
    -- Factor out `w u i * w v j * C_other`!
    let C_other : ℝ := ∏ r ∈ (Finset.univ : Finset (Fin n)).filter (fun r => r ≠ u ∧ r ≠ v ∧ r ≠ r₀), ck r
    have hC_nn : 0 ≤ C_other := Finset.prod_nonneg fun r _ => hck r
    have hscaled := rr2_mul_row_col hbase (a := fun i => C_other * w u i) (b := w v)
      (fun i => mul_nonneg hC_nn ((hw u).1 i)) (fun j => (hw v).1 j)
    have htable_eq : ∀ i j,
        (∑ x ∈ validCounts d n,
          if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0) =
        (C_other * w u i) * w v j *
        (∑ x ∈ validCounts d n,
          if x u = i ∧ x v = j then tensorCountLaw T x *
            ∏ r : Fin n, (if r = u ∨ r = v then (1 : ℝ) else if r = r₀ then w r₀ (x r) else factorMult d (αk r) (βk r) (x r))
          else 0) := fun i j => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      by_cases hij : x u = i ∧ x v = j
      · simp only [hij, and_self, ↓reduceIte]
        have hx_le : ∀ r : Fin n, x r ≤ d := fun r => by
          have hsum : ∑ k : Fin n, x k = d := (Finset.mem_filter.mp hx).2
          rw [← hsum]; exact Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
        have hprod : (∏ r : Fin n, w r (x r)) =
            (C_other * w u i) * w v j *
            ∏ r : Fin n, (if r = u ∨ r = v then (1 : ℝ) else if r = r₀ then w r₀ (x r) else factorMult d (αk r) (βk r) (x r)) := by
          have hterm : ∀ r : Fin n, w r (x r) =
              (if r = u then w u i else if r = v then w v j else if r = r₀ then 1 else ck r) *
              (if r = u ∨ r = v then (1 : ℝ) else if r = r₀ then w r₀ (x r) else factorMult d (αk r) (βk r) (x r)) := fun r => by
            by_cases h1 : r = u
            · subst h1; simp [hij.1]
            · by_cases h2 : r = v
              · subst h2; simp [h1, hij.2]
              · by_cases h3 : r = r₀
                · subst h3; simp [h1, h2]
                · simp only [h1, h2, h3, or_self, ↓reduceIte]
                  exact hweq r h1 h2 h3 (x r) (hx_le r)
          rw [Finset.prod_congr rfl fun r _ => hterm r, Finset.prod_mul_distrib]
          congr 1
          -- Evaluate `∏ r, (if r = u then w u i else if r = v then w v j else if r = r₀ then 1 else ck r)`!
          have hsplit : (∏ r : Fin n, if r = u then w u i else if r = v then w v j else if r = r₀ then 1 else ck r) =
              w u i * (w v j * (1 * C_other)) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
            simp only [↓reduceIte]
            congr 1
            have hv_mem : v ∈ (Finset.univ : Finset (Fin n)).erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
            rw [← Finset.mul_prod_erase _ _ hv_mem]
            simp only [huv.symm, ↓reduceIte]
            congr 1
            have hr0_mem : r₀ ∈ ((Finset.univ : Finset (Fin n)).erase u).erase v :=
              Finset.mem_erase.mpr ⟨hrv, Finset.mem_erase.mpr ⟨hru, Finset.mem_univ r₀⟩⟩
            rw [← Finset.mul_prod_erase _ _ hr0_mem]
            simp only [hru, hrv, ↓reduceIte]
            congr 1
            have hset : (((Finset.univ : Finset (Fin n)).erase u).erase v).erase r₀ =
                (Finset.univ : Finset (Fin n)).filter (fun r => r ≠ u ∧ r ≠ v ∧ r ≠ r₀) := by
              ext r; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]; tauto
            rw [hset]
            refine Finset.prod_congr rfl fun r hr => ?_
            obtain ⟨_, h1, h2, h3⟩ := Finset.mem_filter.mp hr
            simp [h1, h2, h3]
          rw [hsplit]; ring
        rw [hprod]; ring
      · simp [hij]
    intro i₁ i₂ j₁ j₂ hi hj
    dsimp only
    rw [htable_eq i₁ j₁, htable_eq i₂ j₂, htable_eq i₁ j₂, htable_eq i₂ j₁]
    exact hscaled i₁ i₂ j₁ j₂ hi hj
  · -- Degenerate case `n = 2` (no `r₀ ∉ {u, v}`): every `x ∈ validCounts d n` has `x u + x v = d`!
    -- So `M i j = 0` unless `i + j = d`, which is trivially `RR2` (anti-diagonal)!
    have hdiag : ∀ i j, i + j ≠ d →
        (∑ x ∈ validCounts d n, if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0) = 0 := by
      intro i j hne
      refine Finset.sum_eq_zero fun x hx => ?_
      have hsum : ∑ r : Fin n, x r = d := (Finset.mem_filter.mp hx).2
      have huniv : (Finset.univ : Finset (Fin n)) = {u, v} := by
        ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        by_contra h; push Not at h; exact hex ⟨r, h.1, h.2⟩
      rw [huniv, Finset.sum_pair huv] at hsum
      have hnot : ¬(x u = i ∧ x v = j) := fun ⟨h1, h2⟩ => hne (by omega)
      simp [hnot]
    intro i₁ i₂ j₁ j₂ hi hj
    by_cases h1 : i₁ + j₁ = d ∧ i₂ + j₂ = d
    · have hi_eq : i₁ = i₂ := by omega
      have hj_eq : j₁ = j₂ := by omega
      rw [hi_eq, hj_eq]
    · rw [not_and_or] at h1
      have hL0 : (∑ x ∈ validCounts d n, if x u = i₁ ∧ x v = j₁ then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0) *
          (∑ x ∈ validCounts d n, if x u = i₂ ∧ x v = j₂ then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0) = 0 := by
        rcases h1 with h | h
        · rw [hdiag i₁ j₁ h, zero_mul]
        · rw [hdiag i₂ j₂ h, mul_zero]
      rw [hL0]
      refine mul_nonneg ?_ ?_ <;>
        exact Finset.sum_nonneg fun x _ => by
          split_ifs
          · exact mul_nonneg (Finset.sum_nonneg fun a _ => by split_ifs; exact hnn a; exact le_rfl)
              (Finset.prod_nonneg fun r _ => (hw r).1 _)
          · exact le_rfl

/-- **Rung `k = 0` of the Ladder (`pf2TiltRR2_zero`)**: immediate corollary of `pf2TiltRR2_one`. -/
theorem pf2TiltRR2_zero (d n : ℕ) : PF2TiltRR2 d n 0 :=
  pf2TiltRR2_mono (Nat.zero_le 1) (pf2TiltRR2_one d n)

/-! ### Part 4: Universal Conditional Meta-Theorem (`PF2TiltRR2 d n (n - 2) → Full CNA`) -/

/-- **Conditional Meta-Theorem (Tensor Form)**:
Whenever rung `n - 2` of the ladder holds (`PF2TiltRR2 d n (n - 2)`), EVERY nonnegative `RealStable`
tensor `T : SymTensor d n` tilted by ANY tuple of `PF₂` weights `w : Fin n → ℕ → ℝ` satisfies
**full Negative Association** `negCovCounts d` via `count_law_NA_of_rr2`! -/
theorem tensor_pf2_cna_of_pf2TiltRR2 {d n : ℕ} (hrung : PF2TiltRR2 d n (n - 2))
    (T : SymTensor d n) (hRS : RealStable T) (hnn : ∀ a, 0 ≤ T.coeff a)
    (w : Fin n → ℕ → ℝ) (hw : ∀ r, IsPF2Seq (w r))
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts d (fun x => tensorCountLaw T x * ∏ r : Fin n, w r (x r)) f g := by
  let C : (Counts n → ℝ) → Prop := fun ν =>
    ∃ w' : Fin n → ℕ → ℝ, (∀ r, IsPF2Seq (w' r)) ∧
      ν = fun x => tensorCountLaw T x * ∏ r : Fin n, w' r (x r)
  apply count_law_NA_of_rr2 C
  · rintro _ ⟨w', hw', rfl⟩ x _
    exact mul_nonneg (Finset.sum_nonneg fun a _ => by split_ifs; exact hnn a; exact le_rfl)
      (Finset.prod_nonneg fun r _ => (hw' r).1 _)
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
    refine ⟨w'', fun r => ?_, ?_⟩
    · dsimp only [w'']; split_ifs
      · exact isPF2Seq_mul' (hw' j) hind
      · exact hw' r
    · funext x
      have hprod : (∏ r : Fin n, w'' r (x r)) = ind (x j) * ∏ r : Fin n, w' r (x r) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun r => w'' r (x r)) (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ (fun r => w' r (x r)) (Finset.mem_univ j)]
        have herase : (∏ r ∈ Finset.univ.erase j, w'' r (x r)) = ∏ r ∈ Finset.univ.erase j, w' r (x r) :=
          Finset.prod_congr rfl fun r hr => by simp [w'', (Finset.mem_erase.mp hr).1]
        rw [herase]; simp only [w'', ↓reduceIte]; ring
      rw [hprod]
      dsimp only [ind]
      split_ifs <;> ring
  · rintro _ ⟨w', hw', rfl⟩ u v huv
    refine hrung T hRS hnn u v huv w' hw' ⟨((Finset.univ : Finset (Fin n)).erase u).erase v, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      omega
    · intro r hru hrv hnot
      exact absurd (Finset.mem_erase.mpr ⟨hrv, Finset.mem_erase.mpr ⟨hru, Finset.mem_univ r⟩⟩) hnot
  · exact ⟨w, hw, rfl⟩
  · exact hIJ
  · exact hf
  · exact hg

/-- **Conditional Meta-Theorem (Measure / `srBlockLaw` Form)**:
Whenever `PF2TiltRR2 d n (n - 2)` holds, EVERY homogeneous Strongly Rayleigh measure `μ` of rank `d`
partitioned by `block : Fin N → Fin n` with ANY `PF₂` weights `w : Fin n → ℕ → ℝ` satisfies
full `negCovCounts d`! -/
theorem srBlockLaw_pf2_cna_of_pf2TiltRR2 {N d n : ℕ} (hrung : PF2TiltRR2 d n (n - 2))
    (μ : Finset (Fin N) → ℝ) (hSR : IsHomogeneousSR d μ) (block : Fin N → Fin n)
    (w : Fin n → ℕ → ℝ) (hw : ∀ r, IsPF2Seq (w r))
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts d (fun x => srBlockLaw d μ ∅ (fun _ => 1) block x * ∏ r : Fin n, w r (x r)) f g := by
  obtain ⟨T, hRS, hnn, hT_eq⟩ := srBlockLaw_tensor_encoding μ hSR block
  have hna := tensor_pf2_cna_of_pf2TiltRR2 hrung T hRS hnn w hw I J hIJ f g hf hg
  unfold negCovCounts at hna ⊢
  have hscale (h : Counts n → ℝ) :
      (∑ x ∈ validCounts d n, (tensorCountLaw T x * ∏ r : Fin n, w r (x r)) * h x) =
      (Nat.factorial d : ℝ) * ∑ x ∈ validCounts d n,
        (srBlockLaw d μ ∅ (fun _ => 1) block x * ∏ r : Fin n, w r (x r)) * h x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by rw [hT_eq x]; ring
  have h1 := hscale (fun x => f x * g x)
  have h2 := hscale (fun _ => 1)
  have h3 := hscale f
  have h4 := hscale g
  simp only [mul_one] at h2
  rw [h1, h2, h3, h4] at hna
  have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) * (Nat.factorial d : ℝ) := by
    have : (0 : ℝ) < (Nat.factorial d : ℝ) := by exact_mod_cast Nat.factorial_pos d
    exact mul_pos this this
  have hdiff : 0 ≤ ((Nat.factorial d : ℝ) * (Nat.factorial d : ℝ)) *
      ((∑ x ∈ validCounts d n, (srBlockLaw d μ ∅ (fun _ => 1) block x * ∏ r : Fin n, w r (x r)) * f x) *
       (∑ x ∈ validCounts d n, (srBlockLaw d μ ∅ (fun _ => 1) block x * ∏ r : Fin n, w r (x r)) * g x) -
       (∑ x ∈ validCounts d n, (srBlockLaw d μ ∅ (fun _ => 1) block x * ∏ r : Fin n, w r (x r)) * (f x * g x)) *
       (∑ x ∈ validCounts d n, srBlockLaw d μ ∅ (fun _ => 1) block x * ∏ r : Fin n, w r (x r))) := by
    linarith
  have := nonneg_of_mul_nonneg_right hdiff hfac_pos
  linarith

/-! ### Part 5: Unconditional 3-Block Simultaneous Arbitrary-Interval / `PF₂` Full CNA! -/

/-- **UNCONDITIONAL 3-Block Simultaneous `PF₂` Full CNA (Tensor Form)**:
For EVERY degree-`d` nonnegative `RealStable` tensor `T` on 3 blocks and ANY **three simultaneous
`PF₂` weights** `w : Fin 3 → ℕ → ℝ`, the tilted 3-block count law satisfies full `negCovCounts d`! -/
theorem tensor_3block_simultaneous_pf2_cna {d : ℕ}
    (T : SymTensor d 3) (hRS : RealStable T) (hnn : ∀ a, 0 ≤ T.coeff a)
    (w : Fin 3 → ℕ → ℝ) (hw : ∀ r, IsPF2Seq (w r))
    (I J : Finset (Fin 3)) (hIJ : Disjoint I J)
    (f g : Counts 3 → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts d (fun x => tensorCountLaw T x * ∏ r : Fin 3, w r (x r)) f g :=
  tensor_pf2_cna_of_pf2TiltRR2 (pf2TiltRR2_one d 3) T hRS hnn w hw I J hIJ f g hf hg

/-- **UNCONDITIONAL 3-Block Simultaneous `PF₂` Full CNA (Strongly Rayleigh Measure Form)**:
For EVERY homogeneous Strongly Rayleigh measure `μ` of rank `d` on `Fin N`, EVERY 3-block partition
`block : Fin N → Fin 3`, and ANY **three simultaneous `PF₂` weights** `w : Fin 3 → ℕ → ℝ`,
the tilted 3-block count law satisfies full `negCovCounts d`! -/
theorem stronglyRayleigh_3block_simultaneous_pf2_cna {N d : ℕ}
    (μ : Finset (Fin N) → ℝ) (hSR : IsHomogeneousSR d μ) (block : Fin N → Fin 3)
    (w : Fin 3 → ℕ → ℝ) (hw : ∀ r, IsPF2Seq (w r))
    (I J : Finset (Fin 3)) (hIJ : Disjoint I J)
    (f g : Counts 3 → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts d (fun x => srBlockLaw d μ ∅ (fun _ => 1) block x * ∏ r : Fin 3, w r (x r)) f g :=
  srBlockLaw_pf2_cna_of_pf2TiltRR2 (pf2TiltRR2_one d 3) μ hSR block w hw I J hIJ f g hf hg

/-- **UNCONDITIONAL 3-Block Simultaneous Arbitrary-Interval Full CNA (Strongly Rayleigh Measure Form)**:
For EVERY homogeneous Strongly Rayleigh measure `μ` of rank `d` on `Fin N`, EVERY 3-block partition
`block : Fin N → Fin 3`, and ANY **three simultaneous arbitrary intervals** `[L k, U k]` (`k : Fin 3`),
conditioning on `∀ k : Fin 3, L k ≤ B_k ≤ U k` satisfies full Negative Association `negCovCounts d`! -/
theorem stronglyRayleigh_3block_simultaneous_interval_cna {N d : ℕ}
    (μ : Finset (Fin N) → ℝ) (hSR : IsHomogeneousSR d μ) (block : Fin N → Fin 3)
    (L U : Fin 3 → ℕ)
    (I J : Finset (Fin 3)) (hIJ : Disjoint I J)
    (f g : Counts 3 → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts d (fun x =>
      srBlockLaw d μ ∅ (fun _ => 1) block x *
        ∏ r : Fin 3, if L r ≤ x r ∧ x r ≤ U r then (1 : ℝ) else 0) f g :=
  stronglyRayleigh_3block_simultaneous_pf2_cna μ hSR block
    (fun r k => if L r ≤ k ∧ k ≤ U r then 1 else 0)
    (fun r => isPF2Seq_interval (L r) (U r)) I J hIJ f g hf hg

end IntervalUrns.StronglyRayleighLadder
