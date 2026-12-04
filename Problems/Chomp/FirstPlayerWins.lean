import Games.Chomp.Rules

namespace Problems.Chomp.FirstPlayerWins

open Games.Chomp

/-- **Chomp Strategy-Stealing Theorem (David Gale, 1974)**:
For every rectangular `m × n` chocolate bar other than the `1 × 1` poison square,
Player 1 has a forced winning strategy. -/
def statement : Prop :=
  ∀ m n : Nat, 1 ≤ m → 1 ≤ n → (m ≠ 1 ∨ n ≠ 1) →
    Games.Chomp.FirstPlayerWins (initialBoard m n)

end Problems.Chomp.FirstPlayerWins
