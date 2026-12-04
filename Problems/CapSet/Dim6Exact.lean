import Games.CapSet.Rules

namespace Problems.CapSet.Dim6Exact

open Games.CapSet

/-- **Six-Dimensional Cap Set Theorem (Potechin, 2008)**:
The maximum size of a cap set in `𝔽₃⁶` is exactly `112`.
This is the largest dimension where `r₃(n)` is known; it was established via
computer search and has never been formally verified in Lean 4. -/
def statement : Prop :=
  IsMaxCapSetSize 6 112

end Problems.CapSet.Dim6Exact
