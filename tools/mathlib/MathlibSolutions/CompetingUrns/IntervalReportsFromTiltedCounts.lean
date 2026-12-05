module

public import MathlibProblems.CompetingUrns.IntervalReportsFromTiltedCounts

@[expose] public section

namespace MathlibSolutions.CompetingUrns.IntervalReportsFromTiltedCounts

open IntervalUrns

private theorem localTest_report {n} {I : Finset (Fin n)} {f : Counts n → ℝ}
    (hf : localTest I f) {b : Fin n → ℕ → ℕ} (hb : ∀ j, Monotone (b j)) :
    localTest I (f ∘ report b) :=
  ⟨fun _ _ h => hf.1 (fun j => hb j (h j)), fun _ _ h =>
    hf.2 _ _ fun j hj => congrArg (b j) (h j hj)⟩

/-- Fixing one bin preserves ordered log-concavity of its occupancy weight. -/
private theorem ordered_bin {w : ℕ → ℝ} (hw : Ordered w) (hn : ∀ k, 0 ≤ w k)
    {b : ℕ → ℕ} (hb : Monotone b) (v : ℕ) :
    Ordered (fun k => if b k = v then w k else 0) := by
  intro i j hij
  by_cases hi : b i = v <;> by_cases hj : b (j+1) = v
  · have H (k) (a : i ≤ k) (c : k ≤ j+1) : b k = v :=
      le_antisymm (hj ▸ hb c) (hi ▸ hb a)
    simpa only [hi, hj, H (i+1) (by omega) (by omega), H j hij (by omega), ite_true]
      using hw i j hij
  all_goals
    simp only [hi, hj, ite_true, ite_false, zero_mul, mul_zero]
    exact mul_nonneg (by split <;> simp [hn]) (by split <;> simp [hn])

theorem proof : MathlibProblems.CompetingUrns.IntervalReportsFromTiltedCounts.statement := by
  intro h m n p hp w hw hc b hb C I J v hij f g hf hg
  apply h m n p hp (restrictBins w b C v) _ _ I J hij (f ∘ report b) (g ∘ report b)
      (localTest_report hf hb) (localTest_report hg hb)
  · intro j k
    by_cases hj : j ∈ C <;> by_cases he : b j k = v j <;> simp [restrictBins, hj, he, hw]
  · intro j
    change Ordered (fun k => restrictBins w b C v j k)
    by_cases hj : j ∈ C
    · simpa only [restrictBins, hj, ite_true] using ordered_bin (hc j) (hw j) (hb j) (v j)
    · simpa only [restrictBins, hj, ite_false] using hc j

end MathlibSolutions.CompetingUrns.IntervalReportsFromTiltedCounts
