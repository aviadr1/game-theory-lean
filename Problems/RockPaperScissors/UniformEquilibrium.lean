/-
# Problem `RockPaperScissors/UniformEquilibrium`

Metadata, references and status: `catalog/RockPaperScissors/UniformEquilibrium.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.RockPaperScissors.UniformEquilibrium.statement` (see `CONTRIBUTING.md`).
-/

import Games.RockPaperScissors.Rules

namespace Problems.RockPaperScissors.UniformEquilibrium

open GameTheory Games.RockPaperScissors

/-- Both players mixing uniformly is a Nash equilibrium of rock–paper–scissors. -/
def statement : Prop :=
  game.IsEquilibrium (Mixed.uniform 3) (Mixed.uniform 3)

end Problems.RockPaperScissors.UniformEquilibrium
