/-
# Problem `RubiksCube/SuperflipTwenty`

Metadata, references and status: `catalog/RubiksCube/SuperflipTwenty.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.RubiksCube.SuperflipTwenty.statement` (see `CONTRIBUTING.md`).
-/

import Games.RubiksCube.Rules

namespace Problems.RubiksCube.SuperflipTwenty

open GameTheory Games.RubiksCube

/-- The superflip needs at least 20 face turns (Reid 1995). -/
def statement : Prop :=
  NeedsAtLeast htmMoves superflip 20

end Problems.RubiksCube.SuperflipTwenty
