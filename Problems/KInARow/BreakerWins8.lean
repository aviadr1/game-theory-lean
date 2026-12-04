import Games.KInARow.Rules

namespace Problems.KInARow.BreakerWins8

open GameTheory Games.KInARow

/-- **Zetters' / Brouwer's 8-in-a-Row Theorem (1980)**:
Breaker wins Maker–Breaker 8-in-a-row on `ℤ²` — even though no pairing strategy exists
for `k ≤ 8`! Originally proved via a periodic tiling of `ℤ²` by 12-cell Z-shaped
sub-boards; never formally verified in Lean 4. -/
def statement : Prop :=
  BreakerWins (kInARowHypergraph 8)

end Problems.KInARow.BreakerWins8
