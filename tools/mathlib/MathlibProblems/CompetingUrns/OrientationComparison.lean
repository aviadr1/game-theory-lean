module

public import MathlibProblems.CompetingUrns.TiltedCountNA
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace IntervalUrns

/-- A direction for every labeled nonloop edge. Loops have only one assignment pair. -/
abbrev Orientations {m n} (l r : Fin m → Fin n) :=
  (u : {u // l u ≠ r u}) → Bool

def edgeFlip {m n} (l r : Fin m → Fin n) (o : Orientations l r) (u : Fin m) :=
  if h : l u ≠ r u then o ⟨u,h⟩ else false

/-- The two assignments read from opposite ends of each oriented edge. -/
def orientationPair {m n} (l r : Fin m → Fin n) (o : Orientations l r) :
    (Fin m → Fin n) × (Fin m → Fin n) :=
  (fun u => if edgeFlip l r o u then r u else l u,
   fun u => if edgeFlip l r o u then l u else r u)

/-- Choosing sorted endpoints makes the orientation fibers a partition. -/
abbrev EndpointPairs (m n : ℕ) :=
  {lr : (Fin m → Fin n) × (Fin m → Fin n) // ∀ u, lr.1 u ≤ lr.2 u}

/-- Sum of a two-copy count test over the orientations of fixed endpoint pairs. -/
def orientationSum {m n} (lr : EndpointPairs m n) (w : Fin n → ℕ → ℝ)
    (test : Counts n → Counts n → ℝ) : ℝ :=
  ∑ o : Orientations lr.val.1 lr.val.2,
    let ab := orientationPair lr.val.1 lr.val.2 o
    (∏ j, w j (occupancy ab.1 j) * w j (occupancy ab.2 j)) *
      test (occupancy ab.1) (occupancy ab.2)

end IntervalUrns

namespace MathlibProblems.CompetingUrns.OrientationComparison

open IntervalUrns

/-- A comparison on each orientation space implies the comparison for two
independent copies of the assignment model, after occupancy reweighting. -/
def statement : Prop :=
  ∀ {m n} (p : Fin m → Fin n → ℝ), (∀ u j, 0 ≤ p u j) →
  ∀ (w : Fin n → ℕ → ℝ) (F G : Counts n → Counts n → ℝ),
    (∀ lr : EndpointPairs m n, orientationSum lr w F ≤ orientationSum lr w G) →
    let score := fun (T : Counts n → Counts n → ℝ) (ab : (Fin m → Fin n) × (Fin m → Fin n)) =>
      mass p w ab.1 * mass p w ab.2 * T (occupancy ab.1) (occupancy ab.2)
    (∑ ab, score F ab) ≤ ∑ ab, score G ab

end MathlibProblems.CompetingUrns.OrientationComparison
