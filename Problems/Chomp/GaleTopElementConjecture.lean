import Games.Chomp.Rules

namespace Problems.Chomp.GaleTopElementConjecture

open Games.Chomp

/-- **Open Research Problem — Gale's Top-Element Conjecture (1974)**:
On any rectangular `m × n` Chomp board with `m ≥ 3` and `n ≥ 3`, biting only the single
furthest corner `(m - 1, n - 1)` is *never* a winning opening move.
(Open in general for arbitrary `m, n ≥ 3`!) -/
def statement : Prop :=
  ∀ m n : Nat, 3 ≤ m → 3 ≤ n →
    ¬ IsWinningMove (initialBoard m n) (m - 1, n - 1)

end Problems.Chomp.GaleTopElementConjecture
