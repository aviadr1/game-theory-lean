module

public import MathlibProblems.CompetingUrns.TiltedCountNA

@[expose] public section

namespace IntervalUrns

def report {n : ℕ} (b : Fin n → ℕ → ℕ) (x : Counts n) : Counts n := fun j => b j (x j)

def restrictBins {n : ℕ} (w : Fin n → ℕ → ℝ) (b : Fin n → ℕ → ℕ)
    (C : Finset (Fin n)) (v : Counts n) (j : Fin n) (k : ℕ) : ℝ :=
  if j ∈ C then if b j k = v j then w j k else 0 else w j k

end IntervalUrns

namespace MathlibProblems.CompetingUrns.IntervalReportsCNA

open IntervalUrns

def statement : Prop :=
  ∀ (m n : ℕ) (p : Fin m → Fin n → ℝ), (∀ u j, 0 ≤ p u j) →
  ∀ (w : Fin n → ℕ → ℝ), (∀ j k, 0 ≤ w j k) → (∀ j, Ordered (w j)) →
  ∀ (b : Fin n → ℕ → ℕ), (∀ j, Monotone (b j)) →
  ∀ (C I J : Finset (Fin n)) (v : Counts n), Disjoint I J →
  ∀ f g, localTest I f → localTest J g →
    negCov (mass p (restrictBins w b C v))
      (f ∘ report b ∘ occupancy) (g ∘ report b ∘ occupancy)

end MathlibProblems.CompetingUrns.IntervalReportsCNA
