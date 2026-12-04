/-
# Unstable Unicorns: the Neigh war

When a card is played, any opponent may answer with a **Neigh** card, which cancels
it. A Neigh can itself be Neighed, and so on: the reactions form a LIFO stack and
each one cancels the one below it. (Exploding Kittens' **Nope** chains work the same way.)

We model the two-player core: the card's owner (`Player.first`) holds `a` Neighs and
`sa` Super Neighs, the opponent (`Player.second`) holds `b` and `sb`. Whoever is
currently losing the exchange may answer with a Neigh (spending it), answer with a
**Super Neigh** (which cannot be Neighed, so it ends the exchange in their favour), or
pass. When someone passes, the stack resolves: the card takes effect iff the opponent
was the one who passed.

`result = 1` means the card resolved (good for its owner), `-1` means it was cancelled.
-/

import GameTheory.Solver

namespace Games.UnstableUnicorns

open GameTheory

/-- A moment in a Neigh war. -/
structure NeighPos where
  /-- Neighs left in the card owner's hand. -/
  a : Nat
  /-- Neighs left in the opponent's hand. -/
  b : Nat
  /-- Super Neighs left in the card owner's hand. -/
  sa : Nat
  /-- Super Neighs left in the opponent's hand. -/
  sb : Nat
  /-- Who must answer (the player currently losing the exchange). -/
  turn : Player
  /-- `some true`: the card resolved; `some false`: it was cancelled; `none`: still going. -/
  over : Option Bool
  deriving DecidableEq, Repr

/-- The responder's Neighs. -/
def NeighPos.mine (s : NeighPos) : Nat :=
  match s.turn with
  | .first => s.a
  | .second => s.b

/-- The responder's Super Neighs. -/
def NeighPos.mySuper (s : NeighPos) : Nat :=
  match s.turn with
  | .first => s.sa
  | .second => s.sb

/-- Pass: the stack resolves. The card stands iff the opponent passed. -/
def NeighPos.pass (s : NeighPos) : NeighPos :=
  { s with over := some (s.turn == .second) }

/-- Answer with a Neigh: spend one, and the other player must now answer. -/
def NeighPos.neigh (s : NeighPos) : NeighPos :=
  match s.turn with
  | .first => { s with a := s.a - 1, turn := .second }
  | .second => { s with b := s.b - 1, turn := .first }

/-- Answer with a Super Neigh: nobody can answer it, so the responder wins the exchange. -/
def NeighPos.superNeigh (s : NeighPos) : NeighPos :=
  match s.turn with
  | .first => { s with sa := s.sa - 1, over := some true }
  | .second => { s with sb := s.sb - 1, over := some false }

/-- Legal moves: always pass; Neigh or Super Neigh if you still hold one. -/
def moves (s : NeighPos) : List NeighPos :=
  match s.over with
  | some _ => []
  | none => s.pass :: (if s.mine > 0 then [s.neigh] else []) ++
      (if s.mySuper > 0 then [s.superNeigh] else [])

/-- Final result: `1` if the card resolved, `-1` if it was cancelled. -/
def result (s : NeighPos) : Option Int :=
  s.over.map fun ok => if ok then 1 else -1

/-- The Neigh war right after the owner plays a card holding `a` Neighs and `sa` Super
Neighs, against an opponent holding `b` and `sb`. The opponent answers first. -/
def superNeighWar (a b sa sb : Nat) : Game where
  Pos := NeighPos
  start := ⟨a, b, sa, sb, .second, none⟩
  turn := NeighPos.turn
  moves := moves
  result := result

/-- A Neigh war with ordinary Neighs only. -/
abbrev neighWar (a b : Nat) : Game := superNeighWar a b 0 0

-- sanity checks: with no Neighs the card stands; one Neigh against none cancels it.
example : (neighWar 0 0).ValueIs 1 := Game.valueIs_of_solve 5 (by decide)
example : (neighWar 0 1).ValueIs (-1) := Game.valueIs_of_solve 5 (by decide)
example : (neighWar 2 2).ValueIs 1 := Game.valueIs_of_solve 10 (by decide)
example : (superNeighWar 3 1 0 1).ValueIs (-1) := Game.valueIs_of_solve 10 (by decide)

end Games.UnstableUnicorns
