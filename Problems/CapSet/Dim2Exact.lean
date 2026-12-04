/-
# Problem `CapSet/Dim2Exact`

Metadata, references and status: `catalog/CapSet/Dim2Exact.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.CapSet.Dim2Exact.statement` (see `CONTRIBUTING.md`).
-/

import Games.CapSet.Rules

namespace Problems.CapSet.Dim2Exact

open Games.CapSet

/-- The maximum cap set (3-AP-free subset) in the 2D affine plane `F_3^2`
(9 points) has size exactly `4`. -/
def statement : Prop :=
  IsMaxCapSetSize 2 4

end Problems.CapSet.Dim2Exact
