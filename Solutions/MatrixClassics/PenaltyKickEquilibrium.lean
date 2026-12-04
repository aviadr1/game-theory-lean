import Problems.MatrixClassics.PenaltyKickEquilibrium

namespace Solutions.MatrixClassics.PenaltyKickEquilibrium
open GameTheory Games.MatrixClassics

/-!
## Which way should you kick?

Make three slips of paper. How many should say “right”? A saved shot earns zero.
An unblocked left kick earns one point and an unblocked right kick earns two.

Suppose you kick left on L slips and right on R slips. Against a keeper who always
dives left, your slips earn 2R points in total. Against a keeper who always dives
right, they earn L. Divide by the same number of slips to get the two averages.
If p is the fraction of right slips, the two lines are 2p and 1 − p.
The smaller payoff rises up to their crossing and falls afterwards.
-/

private def slips (left right : Nat) : Mixed 2 := fun i => if i = 0 then left else right

/-- Derive the crossing from the actual payoff table. Three times the number of
right slips equals the whole deck exactly when the two pure dives give equal scores. -/
theorem equalizeKicks (left right : Nat) :
    penaltyKick.score (slips left right) (Mixed.pure 0) =
      penaltyKick.score (slips left right) (Mixed.pure 1) ↔
    3 * right = left + right := by
  have sides : List.finRange 2 = [0, 1] := rfl
  simp [MatrixGame.score, sides, Mixed.pure, slips, penaltyKick]
  omega

private def kicker := slips 2 1
private def keeper := slips 1 2

/-- At the crossing, every pure dive gives the same total on the kicker's three slips. -/
private theorem againstDive (j : Fin 2) :
    penaltyKick.score kicker (Mixed.pure j) = 2 := by decide +revert

/-- Turn the question around. A left kick scores on the keeper's two right slips;
a right kick scores double on the one left slip. Both kicks earn two in total. -/
private theorem againstKick (i : Fin 2) :
    penaltyKick.score (Mixed.pure i) keeper = 2 := by decide +revert

/-- Shuffle both sets of slips independently. Each player guarantees the same average,
so neither can improve by changing sides or by mixing the sides differently. -/
theorem proof : Problems.MatrixClassics.PenaltyKickEquilibrium.statement := by
  refine ⟨by decide, kicker, keeper, ⟨by unfold Mixed.Valid; decide, by unfold Mixed.Valid; decide, ?_, ?_⟩, by decide⟩
  · intro i
    rw [againstKick]
    decide
  · intro j
    rw [againstDive]
    decide

end Solutions.MatrixClassics.PenaltyKickEquilibrium
