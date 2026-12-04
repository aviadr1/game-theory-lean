import Games.SylverCoinage.Rules

namespace Problems.SylverCoinage.Opening16

open Games.SylverCoinage

/-- **Conway's $1,000 Prize Open Problem — Opening Move `16` in Sylver Coinage**:
`16` is the smallest starting move in Sylver Coinage whose winning/losing status under
optimal play is unknown (all smaller openings `1..15` are resolved: primes `5, 7, 11, 13`
win, while `1, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15` lose).
Either a `proof` (`OpeningWins 16`) or a `disproof` (`¬ OpeningWins 16`) resolves Conway's prize! -/
def statement : Prop :=
  OpeningWins 16

end Problems.SylverCoinage.Opening16
