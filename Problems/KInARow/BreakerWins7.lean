import Games.KInARow.Rules

namespace Problems.KInARow.BreakerWins7

open GameTheory Games.KInARow

/-- **Open Research Problem — Maker–Breaker 7-in-a-Row on `ℤ²`**:
Determining the winner of 7-in-a-row on `ℤ²` is a long-standing open problem in
combinatorial game theory (widely conjectured to be a Breaker win; reduced by Czifra et al.
2021 to finite rectangular tiling boards of width `~30`).
Either a `proof` (`BreakerWins`) or `disproof` resolves a genuine open problem! -/
def statement : Prop :=
  BreakerWins (kInARowHypergraph 7)

end Problems.KInARow.BreakerWins7
