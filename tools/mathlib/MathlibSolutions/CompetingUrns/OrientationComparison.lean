module

public import MathlibProblems.CompetingUrns.OrientationComparison
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace MathlibSolutions.CompetingUrns.OrientationComparison

open IntervalUrns

/-- The assignments in one fiber of the unordered pair of destinations per ball.
The endpoints need no ordering once one representative of each pair is fixed. -/
def AssignmentFiber {m n} (l r : Fin m → Fin n) :=
  {ab : (Fin m → Fin n) × (Fin m → Fin n) //
    ∀ u, (ab.1 u = l u ∧ ab.2 u = r u) ∨ (ab.1 u = r u ∧ ab.2 u = l u)}

def orientationEquiv {m n} (l r : Fin m → Fin n) :
    Orientations l r ≃ AssignmentFiber l r where
  toFun o := ⟨orientationPair l r o, by
    intro u
    cases h : edgeFlip l r o u <;> simp [orientationPair, h]⟩
  invFun ab u := decide (ab.val.1 u.val ≠ l u.val)
  left_inv o := by
    funext u
    cases h : o u <;> simp [orientationPair, edgeFlip, u.property, h, Ne.symm u.property]
  right_inv ab := by
    apply Subtype.ext
    apply Prod.ext <;> funext u <;>
      rcases ab.property u with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
      by_cases h : l u = r u <;> simp_all [orientationPair, edgeFlip, Ne.symm]

/-- Every orientation in a fiber contributes the same product of assignment weights,
including when either endpoint has mass zero. -/
theorem fiber_weight {m n} {l r : Fin m → Fin n} (p : Fin m → Fin n → ℝ)
    (ab : AssignmentFiber l r) :
    (∏ u, p u (ab.val.1 u)) * (∏ u, p u (ab.val.2 u)) =
      ∏ u, p u (l u) * p u (r u) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro u _
  rcases ab.property u with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [h₁, h₂, mul_comm]

noncomputable instance {m n} (l r : Fin m → Fin n) : Fintype (AssignmentFiber l r) :=
  Fintype.ofEquiv _ (orientationEquiv l r)

/-- Reindex a whole fiber of paired, tilted assignments by graph orientations.
The test can select any prescribed pair of cell counts on the two copies. -/
theorem sum_fiber_mass {m n} (l r : Fin m → Fin n) (p : Fin m → Fin n → ℝ)
    (w : Fin n → ℕ → ℝ) (test : Counts n → Counts n → ℝ) :
    (∑ ab : AssignmentFiber l r, mass p w ab.val.1 * mass p w ab.val.2 *
      test (occupancy ab.val.1) (occupancy ab.val.2)) =
    (∏ u, p u (l u) * p u (r u)) * ∑ o : Orientations l r,
      let ab := (orientationEquiv l r o).val
      (∏ j, w j (occupancy ab.1 j) * w j (occupancy ab.2 j)) *
        test (occupancy ab.1) (occupancy ab.2) := by
  let e := orientationEquiv l r
  rw [← e.sum_comp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  dsimp only
  unfold mass
  rw [← fiber_weight p (e o), Finset.prod_mul_distrib]
  ac_rfl

def pairedAssignmentsEquiv {m n} :
    ((Fin m → Fin n) × (Fin m → Fin n)) ≃
      (lr : EndpointPairs m n) × AssignmentFiber lr.val.1 lr.val.2 where
  toFun ab := ⟨⟨(fun u => min (ab.1 u) (ab.2 u), fun u => max (ab.1 u) (ab.2 u)),
      fun _ => min_le_max⟩, ab, fun u => by
        rcases le_total (ab.1 u) (ab.2 u) with h | h <;> simp [h]⟩
  invFun x := x.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨l,r⟩,ordered⟩,⟨⟨a,b⟩,mem⟩⟩
    have H u : min (a u) (b u) = l u ∧ max (a u) (b u) = r u := by
      have huv : (a u = l u ∧ b u = r u) ∨ (a u = r u ∧ b u = l u) := mem u
      have hlr : l u ≤ r u := ordered u
      rcases huv with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [ha,hb,hlr]
    have hl : (fun u => min (a u) (b u)) = l := funext fun u => (H u).1
    have hr : (fun u => max (a u) (b u)) = r := funext fun u => (H u).2
    subst l
    subst r
    rfl

theorem proof : MathlibProblems.CompetingUrns.OrientationComparison.statement := by
  intro m n p hp w F G H
  classical
  let e := pairedAssignmentsEquiv (m := m) (n := n)
  dsimp only
  rw [← e.symm.sum_comp, ← e.symm.sum_comp (fun ab => _ * G _ _)]
  simp only [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro lr _
  calc
    _ = _ := sum_fiber_mass lr.val.1 lr.val.2 p w F
    _ ≤ _ := mul_le_mul_of_nonneg_left (H lr)
      (Finset.prod_nonneg fun u _ => mul_nonneg (hp u _) (hp u _))
    _ = _ := (sum_fiber_mass lr.val.1 lr.val.2 p w G).symm

end MathlibSolutions.CompetingUrns.OrientationComparison
