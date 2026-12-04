import Problems.GobbletGobblers.OpeningSymmetry

namespace Solutions.GobbletGobblers.OpeningSymmetry
open GameTheory Games.GobbletGobblers

/-- Count the outside edges touched by the square. A corner touches two, a side
square touches one, and the middle touches none. Try marking them on paper. -/
private def outsideEdges : Square → Nat
  | .s0 | .s2 | .s6 | .s8 => 2
  | .s1 | .s3 | .s5 | .s7 => 1
  | .s4 => 0

private def label : Move → Option (Size × Nat)
  | .place size square => some (size, outsideEdges square)
  | .slide _ _ => none

/-- A turn or reflection carries an outside edge to an outside edge. It also
leaves the piece in your hand the same size. Therefore the label survives. -/
private theorem sameLabel (g : D4) (m : Move) : label (actMove g m) = label m := by
  cases m with
  | slide => rfl
  | place size square => cases g <;> cases square <;> rfl

/-- On the list with one center, one corner and one edge per size, no label repeats. -/
private theorem onePerLabel : ∀ c ∈ canonicalOpenings, ∀ d ∈ canonicalOpenings,
    label c = label d → c = d := by decide

/-- On an empty board we have three sizes and nine squares, hence 27 moves.
Rotate each corner to the top left and each side square to the top middle;
the center stays still. The existing coverage proof supplies these rotations.
This gives at most nine kinds. To see we really need all nine, compare labels:
a rotation cannot turn a small into a large, or a corner into a side square. -/
theorem proof : Problems.GobbletGobblers.OpeningSymmetry.statement := by
  refine ⟨opening_raw_count, canonicalOpenings_length, by decide, by decide,
    opening_covered_by_canonical, ?_⟩
  intro c hc d hd g turned
  exact onePerLabel c hc d hd ((sameLabel g c).symm.trans (congrArg label turned))

end Solutions.GobbletGobblers.OpeningSymmetry
