import Games.SylverCoinage.Rules

namespace Problems.SylverCoinage.NoCompositeWinningOpening

open Games.SylverCoinage

/-- **Open Research Problem — Are All Composite Openings Losing in Sylver Coinage?**
Every composite number divisible by a prime `p ≥ 5` loses (Player 2 steals `p`), and
all 3-smooth numbers `2^a * 3^b < 16` lose. By Dickson's Lemma at most finitely many
composite openings can win, but it remains open whether *any* composite winning opening exists. -/
def statement : Prop :=
  ∀ m : Nat, 4 ≤ m → ¬ IsPrime m → ¬ OpeningWins m

end Problems.SylverCoinage.NoCompositeWinningOpening
