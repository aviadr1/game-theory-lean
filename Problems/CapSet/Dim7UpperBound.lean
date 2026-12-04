import Games.CapSet.Rules

namespace Problems.CapSet.Dim7UpperBound

open Games.CapSet

/-- **Open Research Problem — Improving the `𝔽₃⁷` Cap Set Upper Bound**:
Dimension `n = 7` is the smallest open cap set dimension, with best-known bounds
`236 ≤ r₃(7) ≤ 288` (Calderbank–Fishburn 1994 / Thackeray 2022).
Proving `NoCapSet 7 288` (i.e. `r₃(7) ≤ 287`) breaks the world-record upper bound;
a refutation (`disproof`) proves `r₃(7) = 288`! -/
def statement : Prop :=
  NoCapSet 7 288

end Problems.CapSet.Dim7UpperBound
