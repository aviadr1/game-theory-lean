/-
# Problem `Wythoff/Cold12`

Metadata, references and status: `catalog/Wythoff/Cold12.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.Wythoff.Cold12.statement` (see `CONTRIBUTING.md`).
-/

import Games.Wythoff.Rules

namespace Problems.Wythoff.Cold12

open GameTheory Games.Wythoff

/-- `(1, 2)` is the first non-trivial losing (P-)position of Wythoff's Nim. -/
def statement : Prop :=
  (game 1 2).SecondPlayerWins

end Problems.Wythoff.Cold12
