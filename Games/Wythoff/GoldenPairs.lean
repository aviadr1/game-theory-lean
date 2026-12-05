import Init.Data.Nat.Sqrt
import Std.Tactic

namespace Games.Wythoff.GoldenPairs

/-!
## Why would two heaps lead to a quadratic?

List the losing pairs with the smaller heap first: (1,2), (3,5), (4,7), (6,10).
Their gaps are 1, 2, 3, 4. Imagine the smaller entries grow like r times the
index. Then the larger ones grow like (r+1) times the index. If the two lists
cover the positive integers exactly once, their shares must add to one.
Clearing denominators in 1/r + 1/(r+1) = 1 gives r² = r+1. The positive
root is (1+√5)/2. This predicts a pattern. How can we check every pair exactly?

Use A(k) = floor(k(1+√5)/2) and B(k) = A(k)+k. Integer square root lets
Lean find A(k) without rounding errors. The counting proof below establishes
that each positive integer really does appear once in these lists.
-/
/-- Clearing the denominators gives (r+1)+r = r(r+1). Expand the
right-hand side and subtract r on both sides to get the golden quadratic. -/
theorem golden_quadratic {R : Type} [Lean.Grind.CommRing R] (r : R) :
    (r+1)+r = r*(r+1) ↔ r*r = r+1 := by grind

def lower (k : Nat) := (k + (5*k^2).sqrt) / 2
def upper (k : Nat) := lower k + k

private theorem sq_le_sqrt {a n : Nat} : a*a ≤ n ↔ a ≤ n.sqrt := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have le : n.sqrt + 1 ≤ a := by omega
    exact (Nat.not_le_of_lt (Nat.lt_succ_sqrt n)) (Nat.le_trans (Nat.mul_le_mul le le) h)
  · intro h
    exact Nat.le_trans (Nat.mul_le_mul h h) (Nat.sqrt_le n)

/-- An integer x is at most k times the golden ratio precisely on the lower
side of x² = kx+k². Complete the square to get (2x-k)² ≤ 5k². -/
theorem cut (k x : Nat) : x ≤ lower k ↔ x*x ≤ k*x + k*k := by
  unfold lower
  by_cases h : k ≤ 2*x
  · let d := 2*x-k
    have hd : 2*x = d+k := by dsimp [d]; omega
    have step : x ≤ (k + (5*k^2).sqrt)/2 ↔ d ≤ (5*k^2).sqrt := by omega
    rw [step, ← sq_le_sqrt]
    have eq : d*d + 4*(k*x) = 4*(x*x) + k*k := by grind
    simp only [Nat.pow_two]
    omega
  · have hx : x ≤ k := by omega
    have := Nat.mul_le_mul_left x hx
    constructor <;> intro hyp <;> first | omega | grind

@[simp] theorem lower_zero : lower 0 = 0 := rfl
@[simp] theorem upper_zero : upper 0 = 0 := rfl

theorem lower_bounds (k : Nat) : k ≤ lower k ∧ lower k ≤ 2*k := by
  constructor
  · rw [cut]; omega
  · have h := (cut k (lower k)).mp (Nat.le_refl _)
    apply Classical.byContradiction
    intro hn
    have s : 2*k+1 ≤ lower k := by omega
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le s
    rw [hd] at h
    grind

-- There is no positive integer point on the sloping boundary. If x/k solved
-- the golden quadratic exactly, then k/(x-k) would solve it too, with a
-- smaller positive denominator. Repeating would run out of denominators.
private theorem no_boundary (k x : Nat) (hk : 0 < k) : x*x ≠ k*x + k*k := by
  intro eq
  have large : k < x := by
    apply Classical.byContradiction
    intro hn
    have le : x ≤ k := by omega
    have := Nat.mul_le_mul_right x le
    have := Nat.mul_pos hk hk
    omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt large)
  subst x
  have next : k*k = d*k + d*d := by grind
  have small : d < k := by
    apply Classical.byContradiction
    intro hn
    have le : k ≤ d := by omega
    have := Nat.mul_le_mul le le
    have := Nat.mul_pos (by omega : 0 < d) hk
    omega
  exact no_boundary d k (by omega) next
termination_by k

/-- Count indices k with A(k) < t by turning the quadratic inequality around. -/
theorem lower_lt (k t : Nat) (ht : 0 < t) :
    lower k < t ↔ k + t ≤ lower t := by
  rw [← Nat.not_le, cut, cut]
  have ne := no_boundary k t
  by_cases hk : k = 0
  · subst k; simp; exact Nat.ne_of_gt (Nat.mul_pos ht ht)
  · specialize ne (by omega)
    grind

/-- A(k)+k < t gives the other cutoff. Substituting x=t-k into x²-kx-k²
gives exactly the same polynomial as substituting x=2t-k at index t. -/
theorem upper_lt (k t : Nat) : upper k < t ↔ lower t + k < 2*t := by
  unfold upper
  by_cases h : k ≤ t
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    have h₁ : lower k + k < k+d ↔ ¬d ≤ lower k := by omega
    have h₂ : lower (k+d)+k < 2*(k+d) ↔ ¬(k+2*d) ≤ lower (k+d) := by omega
    rw [h₁, h₂, cut, cut]
    grind
  · have := (lower_bounds t).1
    omega

/-- Going from one pair to the next, the smaller heap grows by one or two. -/
theorem step (k : Nat) : lower k + 1 ≤ lower (k+1) ∧ lower (k+1) ≤ lower k + 2 := by
  have bounds := lower_bounds k
  have low := (cut k (lower k)).mp (Nat.le_refl _)
  have high : ¬ (lower k+1)*(lower k+1) ≤ k*(lower k+1)+k*k :=
    fun h => (Nat.not_succ_le_self _) ((cut _ _).mpr h)
  have slope : 3*k ≤ 2*lower k+1 := by
    have h : 2*k ≤ (5*k^2).sqrt := (sq_le_sqrt).mp (by grind)
    unfold lower; omega
  constructor
  · rw [cut]; grind
  · suffices ¬ lower k + 3 ≤ lower (k+1) by omega
    rw [cut]; grind

theorem mono {i j : Nat} (h : i ≤ j) : lower i ≤ lower j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih => exact Nat.le_trans ih (Nat.le_of_lt (step j).1)

theorem strict {i j : Nat} (h : i < j) : lower i < lower j := by
  exact Nat.lt_of_lt_of_le (step i).1 (mono h)

/-- Among the positive indices, the last A-index strictly below t is A(t)-t.
The last B-index is 2t-1-A(t). Together these counts are exactly t-1.
On increasing t by one, exactly one count increases, revealing which list
contains t and the unique index where it occurs. -/
theorem partition (t : Nat) (ht : 0 < t) :
    (∃ i, 0 < i ∧ lower i = t) ↔ ¬ (∃ j, 0 < j ∧ upper j = t) := by
  have hstep := step t
  have bounds := lower_bounds t
  have hb := (upper_lt 0 t).mp (by simpa using ht)
  have atLower (i : Nat) : lower i = t ↔
      lower t < i+t ∧ i+(t+1) ≤ lower (t+1) := by
    have h := lower_lt i t ht
    have h' := lower_lt i (t+1) (by omega)
    omega
  have atUpper (i : Nat) : upper i = t ↔
      2*t ≤ lower t+i ∧ lower (t+1)+i < 2*(t+1) := by
    have h := upper_lt i t
    have h' := upper_lt i (t+1)
    omega
  constructor
  · rintro ⟨i, _, hi⟩ ⟨j, _, hj⟩
    have := (atLower i).mp hi
    have := (atUpper j).mp hj
    omega
  · intro hn
    by_cases h : lower (t+1) = lower t + 2
    · exact ⟨lower t + 1 - t, by omega, (atLower _).mpr (by omega)⟩
    · exact False.elim (hn ⟨2*t-lower t, by omega, (atUpper _).mpr (by omega)⟩)

/-- The catalog writes the floor condition with two squares. They place k√5
between the adjacent cutoffs 2x−k and 2x−k+2. -/
theorem floor_test (k x : Nat) :
    (k ≤ x ∧ (2*x-k)^2 ≤ 5*k^2 ∧ 5*k^2 < (2*x-k+2)^2) ↔ x = lower k := by
  by_cases h : k ≤ x
  · have lo := @sq_le_sqrt (2*x-k) (5*k^2)
    have hi := @sq_le_sqrt (2*x-k+2) (5*k^2)
    simp only [Nat.pow_two] at *
    unfold lower
    simp only [Nat.pow_two]
    omega
  · have := (lower_bounds k).1
    omega

end Games.Wythoff.GoldenPairs
