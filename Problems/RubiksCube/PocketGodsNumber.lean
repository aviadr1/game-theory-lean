/-
# Problem `RubiksCube/PocketGodsNumber`

Metadata, references and status: `catalog/RubiksCube/PocketGodsNumber.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.RubiksCube.PocketGodsNumber.statement` (see `CONTRIBUTING.md`).
-/

import Games.RubiksCube.Rules

namespace Problems.RubiksCube.PocketGodsNumber

open GameTheory Games.RubiksCube

/-- God's number for the 2×2×2 cube in the half-turn metric is 11: every position
is solvable in ≤ 11 moves, and some position needs 11. -/
def statement : Prop :=
  DiameterAtMost pocketMoves 11 ∧ ∃ s, Reachable pocketMoves s ∧ NeedsAtLeast pocketMoves s 11

end Problems.RubiksCube.PocketGodsNumber
