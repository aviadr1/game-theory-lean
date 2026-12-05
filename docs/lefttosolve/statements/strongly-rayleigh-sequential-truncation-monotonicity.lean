import Mathlib

open scoped Classical BigOperators

namespace StronglyRayleighSequentialTruncation

noncomputable section

abbrev Config (m h : ℕ) := Fin (m + 1) → Fin h → Bool

def IsProbDist {m h : ℕ} (μ : Config m h → ℝ) : Prop :=
  (∀ ω, 0 ≤ μ ω) ∧ (∑ ω : Config m h, μ ω) = 1

def genPoly {m h : ℕ} (μ : Config m h → ℝ) (z : Fin (m + 1) → Fin h → ℂ) : ℂ :=
  ∑ ω : Config m h,
    (μ ω : ℂ) * ∏ j : Fin (m + 1), ∏ r : Fin h, if ω j r then z j r else 1

def IsStronglyRayleigh {m h : ℕ} (μ : Config m h → ℝ) : Prop :=
  IsProbDist μ ∧
    ∀ z : Fin (m + 1) → Fin h → ℂ,
      (∀ j r, 0 < (z j r).im) → genPoly μ z ≠ 0

def blockSum {m h : ℕ} (ω : Config m h) (j : Fin (m + 1)) : ℕ :=
  (Finset.univ.filter fun r : Fin h => ω j r = true).card

def truncEvent {m h : ℕ} (r : ℕ) (τ : Fin r → ℕ) (ω : Config m h) : Prop :=
  ∀ k : Fin r, ∀ hk : k.1 + 1 < m + 1, blockSum ω ⟨k.1 + 1, hk⟩ ≤ τ k

def CoordMonotoneOnRemaining {m : ℕ} (r : ℕ) (i : Fin (m + 1))
    (f : (Fin (m + 1) → ℕ) → ℝ) : Prop :=
  (∀ v₁ v₂,
      (∀ j : Fin (m + 1), (j.1 = 0 ∨ r < j.1) → j ≠ i → v₁ j = v₂ j) →
      f v₁ = f v₂) ∧
    (∀ v₁ v₂,
      (∀ j : Fin (m + 1), (j.1 = 0 ∨ r < j.1) → j ≠ i → v₁ j ≤ v₂ j) →
      f v₁ ≤ f v₂)

def condMass {m h : ℕ} (μ : Config m h → ℝ) (r : ℕ) (τ : Fin r → ℕ)
    (i : Fin (m + 1)) (c : ℕ) : ℝ :=
  ∑ ω : Config m h, if truncEvent r τ ω ∧ blockSum ω i = c then μ ω else 0

def condExp {m h : ℕ} (μ : Config m h → ℝ) (r : ℕ) (τ : Fin r → ℕ)
    (i : Fin (m + 1)) (c : ℕ) (f : (Fin (m + 1) → ℕ) → ℝ) : ℝ :=
  (∑ ω : Config m h,
      if truncEvent r τ ω ∧ blockSum ω i = c then μ ω * f (blockSum ω) else 0) /
    condMass μ r τ i c

end

end StronglyRayleighSequentialTruncation

open StronglyRayleighSequentialTruncation

theorem main :
    ∀ (m h : ℕ), 2 ≤ m → 2 ≤ h →
    ∀ (μ : Config m h → ℝ), IsStronglyRayleigh μ →
    ∀ (r : ℕ), 1 ≤ r → r ≤ m - 1 →
    ∀ (τ : Fin r → ℕ), (∀ k, τ k ≤ h) →
    ∀ (i : Fin (m + 1)), r < i.1 →
    ∀ (f : (Fin (m + 1) → ℕ) → ℝ), CoordMonotoneOnRemaining r i f →
    ∀ (c₁ c₂ : ℕ), c₁ < c₂ → c₂ ≤ h →
    0 < condMass μ r τ i c₁ →
    0 < condMass μ r τ i c₂ →
    condExp μ r τ i c₂ f ≤ condExp μ r τ i c₁ f := by
  sorry
