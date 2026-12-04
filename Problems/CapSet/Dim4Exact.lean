import Games.CapSet.Rules

namespace Problems.CapSet.Dim4Exact

open Games.CapSet

/-- **Standard SET Cap Set Theorem (Pellegrino, 1970)**:
The maximum size of a cap set (no-SET hand) in `𝔽₃⁴` is exactly `20`.
A 20-cap witness is already kernel-verified in `Games.CapSet.hasCapSet_dim4_20`;
the challenge is formally proving the upper bound `NoCapSet 4 21` (e.g., via
SAT/DRAT certificate checking or symmetry-reduced case analysis in Lean 4). -/
def statement : Prop :=
  IsMaxCapSetSize 4 20

end Problems.CapSet.Dim4Exact
