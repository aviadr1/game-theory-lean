import Games.KInARow.Rules

namespace Problems.KInARow.BreakerWins9

open GameTheory Games.KInARow

/-- **Hales–Jewett 9-in-a-Row Theorem (1963)**:
Breaker has a winning (blocking) strategy in Maker–Breaker 9-in-a-row on `ℤ²`.
This can be proved via an explicit periodic `8 × 8` toroidal pairing strategy and
`GameTheory.breaker_wins_of_pairing`. -/
def statement : Prop :=
  BreakerWins (kInARowHypergraph 9)

end Problems.KInARow.BreakerWins9
