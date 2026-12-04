/-
# Problem `CapSet/Dim3Exact`

Metadata, references and status: `catalog/CapSet/Dim3Exact.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.CapSet.Dim3Exact.statement` (see `CONTRIBUTING.md`).
-/

import Games.CapSet.Rules

namespace Problems.CapSet.Dim3Exact

open Games.CapSet

/-- The maximum cap set in the 3D affine space `F_3^3` (27 cards) has size exactly `9`. -/
def statement : Prop :=
  IsMaxCapSetSize 3 9

end Problems.CapSet.Dim3Exact
