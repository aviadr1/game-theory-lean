module

public import research.IntervalUrns.CountThresholds

@[expose] public section

namespace IntervalUrns

/-- Nonloop degree. Both orientations of an edge contribute one to its endpoints'
combined in- and outdegrees. Common destinations carry no orientation bit. -/
def graphDegree {m n} (G : EndpointPairs m n) (z : Fin n) :=
  pooled G z - 2*loopCount G z

private theorem degrees_sum {m n} (G : EndpointPairs m n) (o : Orientation G) (z : Fin n) :
    (firstCount G o z-loopCount G z) + (secondCount G o z-loopCount G z) = graphDegree G z := by
  have := loop_le G o z
  have := count_conserved G o z
  unfold graphDegree
  omega

/-- The interval-splitting argument uses only conservation of degree at
each vertex, so it applies to any finite orientation encoding. -/
structure DegreeLaw (Ω : Type) (n : ℕ) where
  outCount : Ω → Counts n
  inCount : Ω → Counts n
  degree : Counts n
  conserved : ∀ o j, outCount o j + inCount o j = degree j

namespace DegreeLaw

variable {Ω : Type} [Fintype Ω] {n : ℕ}

def weight (G : DegreeLaw Ω n) (a b : Counts n) : ℝ :=
  ∑ o : Ω, if ∀ z, a z ≤ G.outCount o z ∧ b z ≤ G.inCount o z then 1 else 0

def saturated (G : DegreeLaw Ω n) := ∀ a b r s : Counts n,
  (∀ j, r j ≤ a j ∧ s j ≤ a j ∧ r j+s j = a j+b j) →
  (∀ j, a j+b j ≤ G.degree j) →
  (∃ z, 0 < G.degree z ∧ a z+b z = G.degree z) →
  G.weight a b ≤ G.weight r s

private theorem impossible {G : DegreeLaw Ω n} {a b : Counts n}
    (z : Fin n) (h : G.degree z < a z+b z) : G.weight a b = 0 := by
  unfold weight
  apply Finset.sum_eq_zero
  intro o _
  apply ite_eq_right
  intro H
  have := H z
  have := G.conserved o z
  omega

private theorem antitone_bounds (G : DegreeLaw Ω n) {a b r s : Counts n}
    (hr : ∀ j, r j ≤ a j) (hs : ∀ j, s j ≤ b j) :
    G.weight a b ≤ G.weight r s := by
  unfold weight
  apply Finset.sum_le_sum
  intro o _
  split_ifs with h h' <;> norm_num
  exact (h' (fun z => ⟨(hr z).trans (h z).1,(hs z).trans (h z).2⟩)).elim

private theorem split_bounds (G : DegreeLaw Ω n) (a b : Counts n) (z : Fin n)
    (h : a z + b z ≤ G.degree z) (incoming : Bool) :
    G.weight a b =
    G.weight (Function.update a z (if incoming then a z else a z+1))
      (Function.update b z (if incoming then b z+1 else b z)) +
    G.weight (Function.update a z (if incoming then G.degree z-b z else a z))
      (Function.update b z (if incoming then b z else G.degree z-a z)) := by
  unfold weight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro o _
  let F := fun j => G.outCount o j
  let B := fun j => G.inCount o j
  let outside := ∀ j, j ≠ z → a j ≤ F j ∧ b j ≤ B j
  have E (c d : ℕ) : (∀ j, Function.update a z c j ≤ F j ∧ Function.update b z d j ≤ B j) ↔
      (outside ∧ c ≤ F z ∧ d ≤ B z) := by
    constructor
    · intro H
      exact ⟨fun j hj => by simpa [Function.update_of_ne hj] using H j, by simpa using H z⟩
    · rintro ⟨h,hc,hd⟩ j
      by_cases hj : j=z
      · simpa [hj] using And.intro hc hd
      · simpa [Function.update_of_ne hj] using h j hj
  have E₀ : (∀ j, a j ≤ F j ∧ b j ≤ B j) ↔ (outside ∧ a z ≤ F z ∧ b z ≤ B z) := by
    simpa only [Function.update_eq_self] using E (a z) (b z)
  have D : F z + B z = G.degree z := G.conserved o z
  change (if (∀ j, a j ≤ F j ∧ b j ≤ B j) then (1:ℝ) else 0) = _
  cases incoming <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  all_goals
    change _ = (if (∀ j, Function.update a z _ j ≤ F j ∧ Function.update b z _ j ≤ B j) then 1 else 0) +
      (if (∀ j, Function.update a z _ j ≤ F j ∧ Function.update b z _ j ≤ B j) then 1 else 0)
    simp only [E₀,E]
    by_cases ho : outside <;> simp only [ho,true_and,false_and,ite_false,add_zero]
    split_ifs <;> norm_num <;> omega

private def slack (G : DegreeLaw Ω n) (a b : Counts n) :=
  ∑ z, (G.degree z - (a z+b z))

omit [Fintype Ω] in
private theorem lower_slack (G : DegreeLaw Ω n) (a b : Counts n) (z : Fin n)
    (c d : ℕ) (less : a z+b z < c+d) (fits : c+d ≤ G.degree z) :
    slack G (Function.update a z c) (Function.update b z d) < slack G a b := by
  apply Finset.sum_lt_sum
  · intro j _
    by_cases h : j=z
    · simp [h]; omega
    · simp [Function.update_of_ne h]
  · exact ⟨z,Finset.mem_univ _,by simp; omega⟩

private theorem equal_comparison (G : DegreeLaw Ω n) (K : G.saturated) (a b r s : Counts n)
    (bounds : ∀ j, r j ≤ a j ∧ s j ≤ a j ∧ r j+s j = a j+b j)
    (fits : ∀ j, a j+b j ≤ G.degree j) : G.weight a b ≤ G.weight r s := by
  generalize he : slack G a b = N
  induction N using Nat.strong_induction_on generalizing a b r s with
  | ind N ih =>
    by_cases sat : ∃ z, 0 < G.degree z ∧ a z+b z = G.degree z
    · exact K a b r s bounds fits sat
    by_cases same : ∀ z, a z = r z ∧ b z = s z
    · exact antitone_bounds G (fun z => (same z).1.ge) (fun z => (same z).2.ge)
    push Not at same
    obtain ⟨z, hz⟩ := same
    have old := bounds z
    have hdeg := fits z
    have loose : a z+b z < G.degree z := by
      by_contra!
      have h := fun hpos => sat ⟨z,hpos,by omega⟩
      by_cases hg : 0 < G.degree z
      · exact h hg
      · omega
    have branch (A B R T : ℕ) (small : a z+b z < A+B) (feasible : A+B ≤ G.degree z)
        (br : R ≤ A ∧ T ≤ A ∧ R+T = A+B) :
        G.weight (Function.update a z A) (Function.update b z B) ≤
        G.weight (Function.update r z R) (Function.update s z T) := by
      apply ih _ (he ▸ lower_slack G a b z A B small feasible) _ _ _ _
      · intro j
        by_cases e : j=z
        · simpa [e] using br
        · simpa [Function.update_of_ne e] using bounds j
      · intro j
        by_cases e : j=z
        · simpa [e] using feasible
        · simpa [Function.update_of_ne e] using fits j
      · rfl
    by_cases h : s z < a z
    · rw [split_bounds G a b z hdeg true,split_bounds G r s z (by omega) true]
      simp only [ite_true]
      exact add_le_add (branch _ _ _ _ (by omega) (by omega) (by omega))
        (branch _ _ _ _ (by omega) (by omega) (by omega))
    · rw [split_bounds G a b z hdeg true,split_bounds G r s z (by omega) false]
      simp only [Bool.false_eq_true,ite_false,ite_true]
      exact add_le_add (branch _ _ _ _ (by omega) (by omega) (by omega))
        (branch _ _ _ _ (by omega) (by omega) (by omega))

/-- The non-saturated case of Lemma 8 follows by splitting a slack interval
into a shorter interval and its last degree layer. Only the saturated graph
comparison is an input. -/
theorem comparison (G : DegreeLaw Ω n) (K : G.saturated) (a b r s : Counts n)
    (bounds : ∀ j, r j ≤ a j ∧ s j ≤ a j ∧ r j+s j ≤ a j+b j) :
    G.weight a b ≤ G.weight r s := by
  let A := fun j => min (a j) (r j+s j)
  let B := fun j => r j+s j-A j
  have br j : r j ≤ A j ∧ s j ≤ A j ∧ r j+s j = A j+B j := by
    have := bounds j; dsimp [A,B]; omega
  have hA j : A j ≤ a j := min_le_left ..
  have hB j : B j ≤ b j := by have := bounds j; dsimp [B,A]; omega
  apply (antitone_bounds G hA hB).trans
  by_cases fits : ∀ j, A j+B j ≤ G.degree j
  · exact equal_comparison G K A B r s br fits
  · push Not at fits
    obtain ⟨z,hz⟩ := fits
    rw [impossible z hz]
    exact Finset.sum_nonneg fun o _ => by split <;> norm_num

end DegreeLaw

/-- Equal combined bounds and a positive-degree saturated vertex are the
remaining cases in Kahn–Neiman's induction. -/
def SaturatedOrientationComparison : Prop :=
  ∀ {m n} (G : EndpointPairs m n) (a b r s : Counts n),
    (∀ j, r j ≤ a j ∧ s j ≤ a j ∧ r j+s j = a j+b j) →
    (∀ j, a j+b j ≤ graphDegree G j) →
    (∃ z, 0 < graphDegree G z ∧ a z+b z = graphDegree G z) →
    degreeBounds G a b ≤ degreeBounds G r s

theorem orientation_bounds_of_saturated (K : SaturatedOrientationComparison) :
    OrientationBoundInequality := by
  intro m n G a b r s h
  let D : DegreeLaw (Orientation G) n := {
    outCount := fun o j => firstCount G o j-loopCount G j
    inCount := fun o j => secondCount G o j-loopCount G j
    degree := graphDegree G
    conserved := degrees_sum G }
  exact D.comparison (K G) a b r s h

theorem interval_CNA_of_saturated (K : SaturatedOrientationComparison) :
    MathlibProblems.CompetingUrns.IntervalReportsCNA.statement :=
  interval_CNA_of_orientation_bounds (orientation_bounds_of_saturated K)

end IntervalUrns
