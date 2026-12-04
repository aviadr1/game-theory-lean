/-
# Wythoff's Nim (Two-Heap Queen Game)

Two heaps `(a, b)` of stones. On each turn a player removes either:
1. any positive number of stones from the first heap,
2. any positive number of stones from the second heap, or
3. the *same* positive number of stones from both heaps simultaneously.

Normal play: the player who cannot move (facing `(0, 0)`) loses.
Wythoff (1907) proved that the losing (P-)positions are the complementary Beatty
sequences `(⌊k·φ⌋, ⌊k·φ²⌋)` where `φ = (1 + √5) / 2`.
-/

import GameTheory.Forcing

namespace Games.Wythoff

open GameTheory

/-- A Wythoff position: heap sizes `(a, b)` and whose turn it is. -/
abbrev Pos := Nat × Nat × Player

/-- All legal successor positions from `(a, b, t)`. -/
def moves : Pos → List Pos
  | (a, b, t) =>
    let take1 := (List.range a).map fun a' => (a', b, t.other)
    let take2 := (List.range b).map fun b' => (a, b', t.other)
    let takeBoth := (List.range (min a b)).map fun d => (a - (d + 1), b - (d + 1), t.other)
    take1 ++ take2 ++ takeBoth

/-- Wythoff's Nim starting from heaps `(a, b)`, first player to move. -/
def game (a b : Nat) : Game :=
  Game.normalPlay (P := Pos) (a, b, .first) (·.2.2) moves

-- Sanity checks: (0, 0) is a second-player win; (1, 1) is a 1-move first-player win.
theorem wythoff_0_0_loses : (game 0 0).SecondPlayerWins := by
  exact Game.Forces.terminal (r := -1) (by decide) (by simp [Player.winGoal])

theorem wythoff_1_1_wins : (game 1 1).FirstPlayerWins := by
  refine Game.Forces.choose (t := (0, 0, .second)) (by decide) rfl
    (by simp [game, Game.normalPlay, moves, Player.other]; exact .tail _ (.tail _ (.head _))) ?_
  exact Game.Forces.terminal (r := 1) (by decide) (by simp [Player.winGoal])

end Games.Wythoff
