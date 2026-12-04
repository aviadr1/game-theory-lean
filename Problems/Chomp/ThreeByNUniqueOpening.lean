import Games.Chomp.Rules

namespace Problems.Chomp.ThreeByNUniqueOpening

open Games.Chomp

/-- **Uniqueness of the Winning Opening Move in `3 × n` Chomp**
(Gale 1974; Brouwer–Horváth–Molnár-Sáska–Szabó 2005; Sheiner 2026):
For every `n ≥ 1`, the `3 × n` rectangular Chomp board has a *unique* winning opening move
(whereas uniqueness fails in higher dimensions, e.g. `8 × 10`). -/
def statement : Prop :=
  ∀ n : Nat, 1 ≤ n →
    ∃ m : Nat × Nat,
      IsWinningMove (initialBoard 3 n) m ∧
      ∀ m' : Nat × Nat, IsWinningMove (initialBoard 3 n) m' → m' = m

end Problems.Chomp.ThreeByNUniqueOpening
