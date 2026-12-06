module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Pillar 3: scarcity makes joint non-detection sub-multiplicative

`m` of `N` physical cards are the card a claimant needs.  A bluffing claimant
holds none of them.  Observers hold disjoint blocks of cards drawn without
replacement.  The chance that the first `k` slots in a fixed order are all
non-claim cards is `surv N m k`.  Conjecture 3A.1 asks whether the chance that two
disjoint blocks both avoid the claim card is at most the product of the
marginals.  It is, and strictly so when both blocks are nonempty and `m > 0`. -/

namespace CommittedCoup.ScarcityAudit

/-- Probability that `k` draws without replacement from `N` cards, `m` of them
marked, are all unmarked. -/
noncomputable def surv (N m k : ℕ) : ℝ := ∏ j ∈ Finset.range k, ((N:ℝ) - m - j) / ((N:ℝ) - j)

theorem surv_add (N m k₁ k₂ : ℕ) :
    surv N m (k₁ + k₂) = surv N m k₁ *
      ∏ j ∈ Finset.range k₂, (((N:ℝ) - m - k₁ - j) / ((N:ℝ) - k₁ - j)) := by
  unfold surv
  rw [Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  push_cast; congr 1 <;> ring

theorem factor_le {N m k₁ j : ℕ} (hk : k₁ + j + m < N) :
    ((N:ℝ) - m - k₁ - j) / ((N:ℝ) - k₁ - j) ≤ ((N:ℝ) - m - j) / ((N:ℝ) - j) := by
  have hx : (0:ℝ) < (N:ℝ) - k₁ - j := by
    have : ((k₁ + j + m : ℕ) : ℝ) < N := by exact_mod_cast hk
    push_cast at this; have := (Nat.cast_nonneg m : (0:ℝ) ≤ m); linarith
  have hy : (0:ℝ) < (N:ℝ) - j := by
    have : (0:ℝ) ≤ k₁ := Nat.cast_nonneg _; linarith
  rw [div_le_div_iff₀ hx hy]
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hk0 : (0:ℝ) ≤ k₁ := Nat.cast_nonneg _
  nlinarith [mul_nonneg hm hk0]

theorem surv_nonneg {N m k : ℕ} (h : m + k ≤ N) : 0 ≤ surv N m k := by
  unfold surv
  refine Finset.prod_nonneg fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have h1 : (j:ℝ) + m < N := by exact_mod_cast (by omega : j + m < N)
  have h2 : (0:ℝ) < N - j := by
    have := (Nat.cast_nonneg m : (0:ℝ) ≤ m); linarith
  exact div_nonneg (by linarith) h2.le

/-- **NA sub-multiplicativity.**  Two disjoint blocks of sizes `k₁`, `k₂` both
avoid the `m` claim cards with probability at most the product of the marginals. -/
theorem surv_submul {N m k₁ k₂ : ℕ} (h : m + k₁ + k₂ ≤ N) :
    surv N m (k₁ + k₂) ≤ surv N m k₁ * surv N m k₂ := by
  rw [surv_add]
  have h1 : 0 ≤ surv N m k₁ := surv_nonneg (by omega)
  refine mul_le_mul_of_nonneg_left ?_ h1
  unfold surv
  refine Finset.prod_le_prod₀ (fun j hj => ?_) (fun j hj => ?_)
  · have hj' := Finset.mem_range.mp hj
    have : ((k₁ + j + m : ℕ) : ℝ) < N := by exact_mod_cast (by omega : k₁ + j + m < N)
    push_cast at this
    exact div_nonneg (by linarith) (by linarith)
  · have hj' := Finset.mem_range.mp hj
    exact factor_le (by omega)

/-- The Coup example: four non-Duke cards in the rivals' four slots, three Dukes
among thirteen. -/
theorem coup_survival : surv 13 3 4 = 42/143 := by
  unfold surv; simp [Finset.prod_range_succ]; norm_num

theorem coup_submul : surv 13 3 4 < surv 13 3 2 * surv 13 3 2 := by
  have : surv 13 3 2 = 15/26 := by unfold surv; simp [Finset.prod_range_succ]; norm_num
  rw [coup_survival, this]; norm_num

end CommittedCoup.ScarcityAudit
