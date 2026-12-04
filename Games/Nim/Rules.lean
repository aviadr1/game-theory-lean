/-
# Nim

Heaps of stones; a move removes any positive number of stones from a single heap.
Normal play: whoever cannot move (all heaps empty) loses.
-/

import GameTheory.Forcing

namespace Games.Nim

open GameTheory

/-- A position: heap sizes, and whose turn it is. -/
abbrev Pos := List Nat × Player

/-- All ways to shrink heap `i` of `hs` to a strictly smaller size. -/
def shrinkHeap (hs : List Nat) (i : Nat) : List (List Nat) :=
  (List.range (hs.getD i 0)).map fun k => hs.set i k

/-- Successor positions. -/
def moves : Pos → List Pos
  | (hs, t) => ((List.range hs.length).flatMap (shrinkHeap hs)).map (·, t.other)

/-- Nim starting from heaps `hs`, first player to move. -/
def game (hs : List Nat) : Game :=
  Game.normalPlay (P := Pos) (hs, .first) (·.2) moves

/-- The nim-sum (bitwise XOR) of the heap sizes. -/
def nimSum (hs : List Nat) : Nat := hs.foldl (· ^^^ ·) 0

end Games.Nim
