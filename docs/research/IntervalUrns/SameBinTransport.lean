module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A one-step transport between two interlaced sequences

If `a2 / a1` is nondecreasing and `a2 (· + 1) / a1` is nonincreasing, the
normalized sequences `a1` and `a2` can be coupled so that the second index is
the first one or the first one plus one. Hence a comparison of conditional
means at equal and at adjacent indices gives a comparison of the full means.
The use of such a transport for urn models is due to Hiphex.
-/

namespace IntervalUrns.SameBin

open Finset

theorem sum_range_cross {a b c d : ℕ → ℝ} {N k : ℕ}
    (H : ∀ t r, t < k → k ≤ r → a r * b t ≤ c t * d r) :
    (∑ r ∈ Ico k N, a r) * ∑ t ∈ range k, b t ≤ (∑ t ∈ range k, c t) * ∑ r ∈ Ico k N, d r := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun r hr => ?_
  exact H t r (mem_range.mp ht) (mem_Ico.mp hr).1

/-- Sums over `0 ≤ t < N`; `a1` vanishes from `N` on. -/
theorem transport {a1 a2 s1 s2 : ℕ → ℝ} (N : ℕ)
    (h1 : ∀ t, 0 ≤ s1 t ∧ s1 t ≤ a1 t) (h2 : ∀ t, 0 ≤ s2 t ∧ s2 t ≤ a2 t)
    (z1 : ∀ t, N ≤ t → a1 t = 0) (z0 : a2 0 = 0)
    (ha : ∀ t, s1 t * a2 t ≤ s2 t * a1 t)
    (hb : ∀ t, s1 t * a2 (t + 1) ≤ s2 (t + 1) * a1 t)
    (c1 : ∀ t r, t ≤ r → a1 r * a2 t ≤ a1 t * a2 r)
    (c2 : ∀ t r, t ≤ r → a1 t * a2 (r + 1) ≤ a1 r * a2 (t + 1)) :
    (∑ t ∈ range N, s1 t) * (∑ t ∈ range (N + 1), a2 t) ≤
      (∑ t ∈ range (N + 1), s2 t) * (∑ t ∈ range N, a1 t) := by
  have n1 (t) : 0 ≤ a1 t := (h1 t).1.trans (h1 t).2
  have n2 (t) : 0 ≤ a2 t := (h2 t).1.trans (h2 t).2
  set P := ∑ t ∈ range N, a1 t with hP
  set Q := ∑ t ∈ range (N + 1), a2 t with hQ
  let A1 (k : ℕ) := ∑ t ∈ range k, a1 t
  let A2 (k : ℕ) := ∑ t ∈ range k, a2 t
  -- `y k` and `x k` are the amounts moved by one step and by no step
  let y (k : ℕ) := Q * A1 (k + 1) - P * A2 (k + 1)
  let x (k : ℕ) := P * A2 (k + 1) - Q * A1 k
  have hy (k) (hk : k < N) : 0 ≤ y k := by
    have e1 := sum_range_add_sum_Ico a1 (show k + 1 ≤ N by omega)
    have e2 := sum_range_add_sum_Ico a2 (show k + 1 ≤ N + 1 by omega)
    have hN : ∑ r ∈ Ico (k + 1) (N + 1), a1 r = ∑ r ∈ Ico (k + 1) N, a1 r := by
      rw [sum_Ico_succ_top (by omega), z1 N le_rfl, add_zero]
    have H := sum_range_cross (a := a1) (b := a2) (c := a1) (d := a2) (N := N + 1) (k := k + 1)
      (fun t r ht hr => c1 t r (by omega))
    rw [hN] at H
    simp only [y, A1, A2]
    rw [hP, hQ, ← e1, ← e2]
    linarith
  have hx (k) (hk : k ≤ N) : 0 ≤ x k := by
    have e1 := sum_range_add_sum_Ico a1 hk
    have e2 := sum_range_add_sum_Ico a2 (show k + 1 ≤ N + 1 by omega)
    have hs : ∑ r ∈ Ico (k + 1) (N + 1), a2 r = ∑ r ∈ Ico k N, a2 (r + 1) := by
      rw [sum_Ico_add' a2 k N 1]
    have hs' : ∑ r ∈ range (k + 1), a2 r = ∑ r ∈ range k, a2 (r + 1) := by
      rw [sum_range_succ', z0, add_zero]
    have H := sum_range_cross (a := fun r => a2 (r + 1)) (b := a1) (c := fun r => a2 (r + 1))
      (d := a1) (N := N) (k := k)
      (fun t r ht hr => by have := c2 t r (by omega); linarith)
    simp only [x, A1, A2]
    rw [hP, hQ, ← e1, ← e2, hs, hs']
    linarith
  have r1 (k) : Q * a1 k = x k + y k := by
    simp only [x, y, A1, A2]; rw [sum_range_succ (fun t => a1 t)]; ring
  have r2 (k) : P * a2 (k + 1) = x (k + 1) + y k := by
    simp only [x, y, A1, A2]; rw [sum_range_succ (fun t => a2 t) (k + 1)]; ring
  have r20 : x 0 = 0 := by simp [x, A1, A2, z0]
  let φ1 (k : ℕ) := s1 k / a1 k
  let φ2 (k : ℕ) := s2 k / a2 k
  have e1 (k) : s1 k = a1 k * φ1 k := by
    rcases (n1 k).eq_or_lt with h | h
    · have : s1 k = 0 := le_antisymm (h ▸ (h1 k).2) (h1 k).1
      simp [this, ← h]
    · simp only [φ1]; field_simp
  have e2 (k) : s2 k = a2 k * φ2 k := by
    rcases (n2 k).eq_or_lt with h | h
    · have : s2 k = 0 := le_antisymm (h ▸ (h2 k).2) (h2 k).1
      simp [this, ← h]
    · simp only [φ2]; field_simp
  have p1 : 0 ≤ P := sum_nonneg fun t _ => n1 t
  have p2 : 0 ≤ Q := sum_nonneg fun t _ => n2 t
  -- the two comparisons, weighted by the amounts moved
  have mx (k) (hk : k < N) : x k * φ1 k ≤ x k * φ2 k := by
    rcases (hx k hk.le).eq_or_lt with h | h
    · simp [← h]
    · have q1 : 0 < a1 k := (n1 k).lt_of_ne fun e => by
        have := r1 k; rw [← e, mul_zero] at this; linarith [hy k hk]
      have q2 : 0 < a2 k := (n2 k).lt_of_ne fun e => by
        cases k with
        | zero => rw [r20] at h; exact lt_irrefl _ h
        | succ j => have := r2 j; rw [← e, mul_zero] at this; linarith [hy j (by omega)]
      refine mul_le_mul_of_nonneg_left ?_ h.le
      exact (div_le_div_iff₀ q1 q2).mpr (ha k)
  have my (k) (hk : k < N) : y k * φ1 k ≤ y k * φ2 (k + 1) := by
    rcases (hy k hk).eq_or_lt with h | h
    · simp [← h]
    · have q1 : 0 < a1 k := (n1 k).lt_of_ne fun e => by
        have := r1 k; rw [← e, mul_zero] at this; linarith [hx k hk.le]
      have q2 : 0 < a2 (k + 1) := (n2 _).lt_of_ne fun e => by
        have := r2 k; rw [← e, mul_zero] at this; linarith [hx (k + 1) (by omega)]
      refine mul_le_mul_of_nonneg_left ?_ h.le
      exact (div_le_div_iff₀ q1 q2).mpr (hb k)
  have xN : x N = 0 := by
    have : A2 (N + 1) = Q := rfl
    have h' : A1 N = P := rfl
    simp only [x, this, h']; ring
  have L : Q * ∑ t ∈ range N, s1 t = ∑ k ∈ range N, (x k * φ1 k + y k * φ1 k) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [e1 k, ← mul_assoc, r1 k]; ring
  have R : P * ∑ t ∈ range (N + 1), s2 t =
      ∑ k ∈ range N, (x k * φ2 k + y k * φ2 (k + 1)) := by
    have s0 : s2 0 = 0 := le_antisymm (z0 ▸ (h2 0).2) (h2 0).1
    rw [sum_range_succ', s0, add_zero, mul_sum, sum_add_distrib]
    have : ∑ k ∈ range N, x k * φ2 k = ∑ k ∈ range N, x (k + 1) * φ2 (k + 1) := by
      have a := sum_range_succ (fun k => x k * φ2 k) N
      have b := sum_range_succ' (fun k => x k * φ2 k) N
      simp only [xN, r20, zero_mul, add_zero] at a b
      rw [← a, ← b]
    rw [this, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [e2 (k + 1), ← mul_assoc, r2 k]; ring
  calc _ = Q * ∑ t ∈ range N, s1 t := mul_comm _ _
    _ ≤ P * ∑ t ∈ range (N + 1), s2 t := by
      rw [L, R]
      exact sum_le_sum fun k hk =>
        add_le_add (mx k (mem_range.mp hk)) (my k (mem_range.mp hk))
    _ = _ := mul_comm _ _

end IntervalUrns.SameBin
