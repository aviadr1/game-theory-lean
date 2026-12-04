/-
# Subtraction games

A pile of `n` stones; players alternately remove `k` stones for some `k` in a fixed
set `S` (with `k ≤` pile size). Normal play: whoever cannot move loses.
`S = {1, 2, 3}` is the classic "21 game" family; `S = {1, …, m}` is Bachet's game.
-/

import GameTheory.Forcing

namespace Games.SubtractionGame

open GameTheory

/-- A position: stones remaining, and whose turn it is. -/
abbrev Pos := Nat × Player

/-- Successor positions under subtraction set `S`. -/
def moves (S : List Nat) : Pos → List Pos
  | (n, t) => S.filterMap fun k => if 0 < k ∧ k ≤ n then some (n - k, t.other) else none

/-- The subtraction game with set `S`, starting from `n` stones, first player to move. -/
def game (S : List Nat) (n : Nat) : Game :=
  Game.normalPlay (P := Pos) (n, .first) (·.2) (moves S)

end Games.SubtractionGame
