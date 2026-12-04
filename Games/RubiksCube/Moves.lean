import Games.RubiksCube.Rules

namespace Games.RubiksCube

/-- A witness is a list of legal outer-face turns that ends at the solved cube. -/
def checkSolution (start : Cube) (moves : List Cube) : Bool :=
  moves.all (fun m => htmMoves.contains m) && decide (applyAll start moves = Cube.solved)

theorem checkSolution_sound {start : Cube} {moves : List Cube}
    (h : checkSolution start moves = true) :
    (∀ m ∈ moves, m ∈ htmMoves) ∧ applyAll start moves = Cube.solved := by
  simpa [checkSolution, List.all_eq_true] using h

/-- Hold a solved cube in a fixed orientation and scramble it with R U F. -/
def firstScramble : Cube := applyAll Cube.solved [R, U, F]

/-- Three clockwise turns are a single counterclockwise turn in this notation. -/
theorem firstSolve : checkSolution firstScramble [F.pow 3, U.pow 3, R.pow 3] = true := by
  decide

/-- One step of the beginner's white cross. With white on the bottom, suppose
the white/front edge (number 5) is at upper front (slot 1), white facing up
(orientation 0). F2 puts it home at down front (slot 5), white facing down. -/
theorem alignedPetal (c : Cube) (piece : c.ep[1]? = some 5) (orient : c.eo[1]? = some 0) :
    (c * F.pow 2).ep[5]? = some 5 ∧ (c * F.pow 2).eo[5]? = some 0 := by
  change some (c.ep.getD 1 0) = some 5 ∧ some ((c.eo.getD 1 0 + 0) % 2) = some 0
  simp [List.getD_eq_getElem?_getD, piece, orient]

end Games.RubiksCube
