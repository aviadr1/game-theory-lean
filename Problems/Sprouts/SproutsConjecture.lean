import Games.Sprouts.Rules

namespace Problems.Sprouts.SproutsConjecture

open Games.Sprouts

/-- **The Sprouts Conjecture (Applegate–Jacobson–Sleator, 1991)**:
In normal-play `n`-spot Sprouts (`n ≥ 1`), Player 1 has a winning strategy if and only if
`n ≡ 3, 4, or 5 (mod 6)`.
Computationally verified for all `n ≤ 62` and 27 larger values up to `n = 104`
(Čížek–Balko–Schmid, 2025/2026), but completely open for general `n`! -/
def statement : Prop :=
  ∀ n : Nat, 1 ≤ n →
    (SproutsWins (initialState n) ↔ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5)

end Problems.Sprouts.SproutsConjecture
