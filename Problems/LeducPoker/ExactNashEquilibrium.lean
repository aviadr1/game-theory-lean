/-
# Problem `LeducPoker/ExactNashEquilibrium`

Metadata, references and status: `catalog/LeducPoker/ExactNashEquilibrium.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.LeducPoker.ExactNashEquilibrium.statement` (see `CONTRIBUTING.md`).
-/

import Games.LeducPoker.Rules

namespace Problems.LeducPoker.ExactNashEquilibrium

open Games.LeducPoker

/-- Exhibit an exact rational behavioral Nash equilibrium `(s1, s2)` of standard
2-player 6-card Leduc Hold'em (288 reduced information sets) and prove neither player
has a profitable unilateral deviation. -/
def statement : Prop :=
  ∃ s1 s2, IsBehavioralNash s1 s2

end Problems.LeducPoker.ExactNashEquilibrium
