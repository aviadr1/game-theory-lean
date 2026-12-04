/-
# Problem `CapSet/Dim5Exact`

Metadata, references and status: `catalog/CapSet/Dim5Exact.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.CapSet.Dim5Exact.statement` (see `CONTRIBUTING.md`).
-/

import Games.CapSet.Rules

namespace Problems.CapSet.Dim5Exact

open Games.CapSet

/-- The maximum cap set in `F_3^5` (243 points) has size exactly `45`
(Edel, Ferret, Landjev & Storme 2002). -/
def statement : Prop :=
  IsMaxCapSetSize 5 45

end Problems.CapSet.Dim5Exact
