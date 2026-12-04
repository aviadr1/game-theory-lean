import Games.Sprouts.Rules

namespace Problems.Sprouts.Sprouts63

open Games.Sprouts

/-- **Open Frontier Problem — `n = 63`-Spot Sprouts**:
`n = 63` (`63 ≡ 3 mod 6`) is the smallest unresolved starting number of spots in Sprouts
as of 2026 (all `1 ≤ n ≤ 62` have been resolved by the SPOTS solver).
Conjectured to be a first-player win (`SproutsWins (initialState 63)`). -/
def statement : Prop :=
  SproutsWins (initialState 63)

end Problems.Sprouts.Sprouts63
