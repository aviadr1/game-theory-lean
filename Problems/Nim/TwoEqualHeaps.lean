/-
# Problem `Nim/TwoEqualHeaps`

Metadata, references and status: `catalog/Nim/TwoEqualHeaps.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.Nim.TwoEqualHeaps.statement` (see `CONTRIBUTING.md`).
-/

import Games.Nim.Rules

namespace Problems.Nim.TwoEqualHeaps

open GameTheory Games.Nim

/-- Two-heap Nim with equal heaps `[n, n]` is a second-player win for every `n : Nat`
(proved by the classic mirror strategy). -/
def statement : Prop :=
  ∀ n : Nat, (game [n, n]).SecondPlayerWins

end Problems.Nim.TwoEqualHeaps
