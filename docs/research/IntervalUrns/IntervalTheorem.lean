module

public import research.IntervalUrns.GraphInduction

@[expose] public section

namespace IntervalUrns

open StarContraction MathlibSolutions.CompetingUrns.OrientationComparison

/-- Kahn–Neiman's graph comparison in the orientation convention of the
two-copy urn law. Common destinations give offsets and have no orientation bit. -/
theorem orientation_bound : OrientationBoundInequality := by
  intro m n lr a b r s bounds
  let l := lr.val.1
  let t := lr.val.2
  let E := {i : Fin m // l i ≠ t i}
  let G : Edges E (Fin n) := fun i bit => if bit then t i.val else l i.val
  have count (z : Fin n) (f : Fin m → Fin n) :
      (∑ e : E, if f e.val = z then (1:ℕ) else 0) =
      (Finset.univ.filter fun i => l i ≠ t i ∧ f i=z).card := by
    let N := Finset.univ.filter fun i => l i ≠ t i
    rw [← Finset.sum_subtype N (fun i => by simp [N]) (fun i => if f i=z then (1:ℕ) else 0),
      ← Finset.sum_filter]
    simp [N,Finset.filter_filter]
  have weights (c d : Counts n) : degreeBounds lr c d = score G c d := by
    unfold degreeBounds score
    apply Finset.sum_congr rfl
    intro o _
    let ab := (orientationEquiv l t) o
    have H (z : Fin n) : firstCount lr o z - loopCount lr z = outgoing G o z ∧
        secondCount lr o z - loopCount lr z = outgoing G (fun i => !(o i)) z := by
      have h := fiber_counts ab z
      have H₁ : outgoing G o z = ∑ e : E, if ab.val.1 e.val=z then (1:ℕ) else 0 := by
        apply Finset.sum_congr rfl; intro e _
        change (if (if o e then t e.val else l e.val) = z then (1:ℕ) else 0) =
          if (if edgeFlip l t o e.val then t e.val else l e.val) = z then 1 else 0
        simp [edgeFlip,e.property]
      have H₂ : outgoing G (fun i => !(o i)) z = ∑ e : E, if ab.val.2 e.val=z then (1:ℕ) else 0 := by
        apply Finset.sum_congr rfl; intro e _
        change (if (if !(o e) then t e.val else l e.val) = z then (1:ℕ) else 0) =
          if (if edgeFlip l t o e.val then l e.val else t e.val) = z then 1 else 0
        rcases Bool.dichotomy (o e) with hv | hv <;> simp [edgeFlip,e.property,hv]
      rw [H₁,H₂,count,count]
      change occupancy ab.val.1 z - _ = _ ∧ occupancy ab.val.2 z - _ = _
      rw [h.1,h.2]
      simp only [loopCount,l,t,Nat.add_sub_cancel_left,and_self]
    have test : (∀ j, c j ≤ firstCount lr o j-loopCount lr j ∧ d j ≤ secondCount lr o j-loopCount lr j) ↔
        (∀ j, c j ≤ outgoing G o j ∧ d j ≤ outgoing G (fun i => !(o i)) j) := by
      apply forall_congr'; intro z; rw [(H z).1,(H z).2]
    split_ifs <;> tauto
  rw [weights,weights]
  exact graph_comparison G a b r s bounds

/-- Negative association of all independently assigned counts after arbitrary
nonnegative, interval-supported log-concave occupancy tilts. -/
theorem tilted_count_NA : MathlibProblems.CompetingUrns.TiltedCountNA.statement :=
  tilted_NA_of_orientation_bounds orientation_bound

/-- Conditional negative association of the monotone interval reports. -/
theorem interval_report_CNA : MathlibProblems.CompetingUrns.IntervalReportsCNA.statement :=
  MathlibSolutions.CompetingUrns.IntervalReportsFromTiltedCounts.proof tilted_count_NA

/-- The unit-weight specialization has exactly the product of the ball-specific
assignment probabilities on the observed bins and zero everywhere else. On a
positive-mass event, dividing the inequality by the squared event mass gives
the usual conditional covariance inequality of Chan's Question 7.1. -/
theorem chan_interval_reports {m n} (p : Fin m → Fin n → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (bins : Fin n → ℕ → ℕ) (hb : ∀ j, Monotone (bins j)) (C I J : Finset (Fin n))
    (v : Counts n) (hIJ : Disjoint I J) (f g : Counts n → ℝ) (hf : localTest I f)
    (hg : localTest J g) :
    negCov (fun a : Fin m → Fin n => if ∀ j ∈ C, bins j (occupancy a j) = v j
      then ∏ i, p i (a i) else 0) (f ∘ report bins ∘ occupancy) (g ∘ report bins ∘ occupancy) := by
  let unit := fun (_ : Fin n) (_ : ℕ) => (1:ℝ)
  have H := interval_report_CNA m n p hp unit (fun _ _ => zero_le_one)
    (fun _ _ _ _ => le_rfl) bins hb C I J v hIJ f g hf hg
  have E (a : Fin m → Fin n) : mass p (restrictBins unit bins C v) a =
      if ∀ j ∈ C, bins j (occupancy a j)=v j then ∏ i, p i (a i) else 0 := by
    by_cases ok : ∀ j ∈ C, bins j (occupancy a j)=v j
    · have weights (j) : restrictBins unit bins C v j (occupancy a j) = 1 := by
        by_cases hj : j ∈ C <;> simp [restrictBins,unit,hj,ok]
      rw [ite_eq_left ok]; simp [mass,weights]
    · obtain ⟨j,hj,ne⟩ : ∃ j ∈ C, bins j (occupancy a j) ≠ v j := by simpa using ok
      have zero := Finset.prod_eq_zero (s := Finset.univ) (f := fun z => restrictBins unit bins C v z (occupancy a z))
        (Finset.mem_univ j) (by simp [restrictBins,hj,ne])
      simp [mass,zero,ok]
  rwa [show mass p (restrictBins unit bins C v) = _ from funext E] at H

end IntervalUrns
