module

public import MathlibSolutions.FiniteOrder.CovarianceFromMinors
public import MathlibSolutions.CompetingUrns.IntervalReportsFromTiltedCounts
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import MathlibSolutions.CompetingUrns.OrientationComparison
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace IntervalUrns

theorem ordered_shift {q : ℕ → ℝ} (h : Ordered q) (a : ℕ) :
    Ordered (fun k => q (a+k)) := by
  intro i j hij
  simpa only [← Nat.add_assoc] using h (a+i) (a+j) (by omega)

/-- Marginalizing one exchangeable bit adds neighboring configuration masses. -/
theorem ordered_delete {q : ℕ → ℝ} (h : Ordered q) :
    Ordered (fun k => q k + q (k+1)) := by
  intro i j hij
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_of_eq (mul_comm ..)
  · nlinarith only [h i j hij, h (i+1) j hlt, h i (j+1) (by omega),
      h (i+1) (j+1) (by omega)]

def marginal (q : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => q
  | n+1 => fun k => marginal q n k + marginal q n (k+1)

/-- The determinant for two free slots after fixing ones and deleting free bits. -/
theorem pinned_pair {q : ℕ → ℝ} (h : Ordered q) (ones deleted : ℕ) :
    let r := marginal (fun k => q (ones+k)) deleted
    r 0 * r 2 ≤ r 1 * r 1 := by
  have H (n : ℕ) : Ordered (marginal (fun k => q (ones+k)) n) := by
    induction n with
    | zero => exact ordered_shift h ones
    | succ n ih => exact ordered_delete ih
  exact H deleted 0 1 (by decide)

theorem centered_product {w : ℕ → ℝ} (h : Ordered w) (offset degree k : ℕ)
    (hk : 2*k < degree) :
    w (offset+k) * w (offset+(degree-k)) ≤
      w (offset+(k+1)) * w (offset+(degree-(k+1))) := by
  have step := h (offset+k) (offset+(degree-(k+1))) (by omega)
  have last : offset+(degree-(k+1))+1 = offset+(degree-k) := by omega
  simpa only [last, Nat.add_assoc] using step

/-- Lift an orientation-count comparison at every vector of lower degree bounds
to a comparison with products of centered nonnegative layer increments.
In the manuscript, depth is the minimum of in- and outdegree. -/
theorem weighted_orientation_comparison {Ω V : Type*} [Fintype V] {M : ℕ}
    (A B : Finset Ω) (depth : Ω → V → ℕ) (Δ : V → Fin (M+1) → ℝ)
    (hΔ : ∀ v k, 0 ≤ Δ v k)
    (bounds : ∀ k : V → Fin (M+1),
      (∑ o ∈ A, ∏ v, (if (k v : ℕ) ≤ depth o v then (1:ℝ) else 0)) ≤
       ∑ o ∈ B, ∏ v, (if (k v : ℕ) ≤ depth o v then (1:ℝ) else 0)) :
    (∑ o ∈ A, ∏ v, ∑ k : Fin (M+1), if (k : ℕ) ≤ depth o v then Δ v k else 0) ≤
     ∑ o ∈ B, ∏ v, ∑ k : Fin (M+1), if (k : ℕ) ≤ depth o v then Δ v k else 0 := by
  classical
  let hit (o : Ω) (v : V) (k : Fin (M+1)) : ℝ := if (k : ℕ) ≤ depth o v then 1 else 0
  have expand (S : Finset Ω) :
      (∑ o ∈ S, ∏ v, ∑ k : Fin (M+1), if (k : ℕ) ≤ depth o v then Δ v k else 0) =
      ∑ k : V → Fin (M+1), (∏ v, Δ v (k v)) * ∑ o ∈ S, ∏ v, hit o v (k v) := by
    have entry (o : Ω) (v : V) (k : Fin (M+1)) :
        (if (k : ℕ) ≤ depth o v then Δ v k else 0) = Δ v k * hit o v k := by
      by_cases h : (k : ℕ) ≤ depth o v <;> simp [hit, h]
    simp_rw [entry, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum]
    exact Finset.sum_comm
  rw [expand A, expand B]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (bounds k)
    (Finset.prod_nonneg fun v _ => hΔ v (k v))

open MathlibSolutions.CompetingUrns.OrientationComparison

/-- The count in either copy is the number of loops at the vertex plus its
outdegree (first copy) or indegree (second copy) among the labeled nonloops. -/
theorem fiber_counts {m n} {l r : Fin m → Fin n} (ab : AssignmentFiber l r) (v : Fin n) :
    let loops := (Finset.univ.filter fun u => l u = r u ∧ l u = v).card
    let degreeInCopy := fun (a : Fin m → Fin n) =>
      (Finset.univ.filter fun u => l u ≠ r u ∧ a u = v).card
    occupancy ab.val.1 v = loops + degreeInCopy ab.val.1 ∧
    occupancy ab.val.2 v = loops + degreeInCopy ab.val.2 := by
  have count (a : Fin m → Fin n) (ha : ∀ u, l u = r u → a u = l u) :
      occupancy a v = (Finset.univ.filter fun u => l u = r u ∧ l u = v).card +
        (Finset.univ.filter fun u => l u ≠ r u ∧ a u = v).card := by
    rw [← Finset.card_union_of_disjoint]
    · unfold occupancy
      apply congrArg Finset.card
      ext u
      by_cases h : l u = r u <;> simp [h, ha u]
    · exact Finset.disjoint_left.mpr fun u hu hv =>
        (Finset.mem_filter.mp hv).2.1 (Finset.mem_filter.mp hu).2.1
  constructor <;> apply count <;> intro u h <;> rcases ab.property u with hh | hh <;> simp_all

end IntervalUrns
