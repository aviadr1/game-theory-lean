import Games.RubiksCube.Rules

namespace Problems.RubiksCube.PreserveCrossEdge

open Games.RubiksCube

/-- With white on the bottom, F2 preserves a solved down-right edge (slot 4)
while transferring an aligned front petal into the white cross. -/
def statement : Prop := ∀ c : Cube, c.ep[4]? = some 4 → c.eo[4]? = some 0 →
  (c * F.pow 2).ep[4]? = some 4 ∧ (c * F.pow 2).eo[4]? = some 0

end Problems.RubiksCube.PreserveCrossEdge
