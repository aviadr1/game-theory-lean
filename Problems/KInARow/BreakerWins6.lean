import Games.KInARow.Rules

namespace Problems.KInARow.BreakerWins6

open GameTheory Games.KInARow

/-- **Open Research Problem — Maker–Breaker 6-in-a-Row on `ℤ²`**:
The sharpest unresolved case of `k`-in-a-row on `ℤ²` (Maker wins `k = 5`; `k = 6, 7`
are open; Breaker wins `k ≥ 8`). -/
def statement : Prop :=
  BreakerWins (kInARowHypergraph 6)

end Problems.KInARow.BreakerWins6
