/-
# Problem `RockPaperScissors/UniqueEquilibrium`

Metadata, references and status: `catalog/RockPaperScissors/UniqueEquilibrium.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.RockPaperScissors.UniqueEquilibrium.statement` (see `CONTRIBUTING.md`).
-/

import Games.RockPaperScissors.Rules

namespace Problems.RockPaperScissors.UniqueEquilibrium

open GameTheory Games.RockPaperScissors

/-- The uniform equilibrium is the *only* one: in every Nash equilibrium both
players put equal weight on rock, paper and scissors. (No exploitable bias survives.) -/
def statement : Prop :=
  ∀ x y : Mixed 3, game.IsEquilibrium x y → (x 0 = x 1 ∧ x 1 = x 2) ∧ (y 0 = y 1 ∧ y 1 = y 2)

end Problems.RockPaperScissors.UniqueEquilibrium
