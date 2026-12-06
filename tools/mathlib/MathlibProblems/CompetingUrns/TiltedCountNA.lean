module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace IntervalUrns

/-- Ratio-free log-concavity, including endpoints with mass zero. -/
def Ordered (q : ℕ → ℝ) : Prop :=
  ∀ i j, i ≤ j → q i * q (j+1) ≤ q (i+1) * q j

abbrev Counts (n : ℕ) := Fin n → ℕ

def occupancy {m n : ℕ} (a : Fin m → Fin n) : Counts n :=
  fun j => (Finset.univ.filter fun u => a u = j).card

def mass {m n : ℕ} (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ)
    (a : Fin m → Fin n) : ℝ := (∏ u, p u (a u)) * ∏ j, w j (occupancy a j)

def localTest {n : ℕ} (I : Finset (Fin n)) (f : Counts n → ℝ) : Prop :=
  Monotone f ∧ ∀ x y, (∀ j ∈ I, x j = y j) → f x = f y

/-- Cross-multiplied covariance for an unnormalized finite law. -/
def negCov {α : Type*} [Fintype α] (μ f g : α → ℝ) : Prop :=
  (∑ a, μ a) * (∑ a, μ a * (f a * g a)) ≤ (∑ a, μ a * f a) * (∑ a, μ a * g a)

/-- The count NA claim, universally quantified over additional allowed tilts. -/
def TiltNA {m n} (p : Fin m → Fin n → ℝ) : Prop :=
  ∀ (w : Fin n → ℕ → ℝ), (∀ j k, 0 ≤ w j k) → (∀ j, Ordered (w j)) →
  ∀ (I J : Finset (Fin n)), Disjoint I J → ∀ f g,
    localTest I f → localTest J g →
    negCov (mass p w) (f ∘ occupancy) (g ∘ occupancy)

end IntervalUrns

namespace MathlibProblems.CompetingUrns.TiltedCountNA

open IntervalUrns

def statement : Prop :=
  ∀ (m n : ℕ) (p : Fin m → Fin n → ℝ), (∀ u j, 0 ≤ p u j) → TiltNA p

end MathlibProblems.CompetingUrns.TiltedCountNA
