/-
# Hex (`n × n` Board)

Two players alternately place a stone on an empty cell of an `n × n` hexagonal grid:
- `Player.first` wins by connecting the top edge (`row = 0`) to the bottom edge
  (`row = n - 1`) with an orthogonally/hex-adjacent chain of their stones.
- `Player.second` wins by connecting the left edge (`col = 0`) to the right edge
  (`col = n - 1`).

The six hex neighbours of `(r, c)` are `(r-1, c)`, `(r+1, c)`, `(r, c-1)`, `(r, c+1)`,
`(r-1, c+1)`, and `(r+1, c-1)` (standard parallelogram embedding).
-/

import GameTheory.Forcing

namespace Games.Hex

open GameTheory

/-- Board cells in row-major order (`idx = r * n + c`), `none` is empty. -/
abbrev Board := List (Option Player)

/-- A Hex position: the board and whose turn it is. -/
abbrev Pos := Board × Player

/-- The up-to-6 hex-adjacent cell indices of `idx = r * n + c` on an `n × n` board. -/
def neighbors (n idx : Nat) : List Nat :=
  let r : Int := idx / n
  let c : Int := idx % n
  let dirs : List (Int × Int) := [(-1, 0), (1, 0), (0, -1), (0, 1), (-1, 1), (1, -1)]
  dirs.filterMap fun (dr, dc) =>
    let nr := r + dr
    let nc := c + dc
    if 0 ≤ nr ∧ nr < n ∧ 0 ≤ nc ∧ nc < n then
      some (nr.toNat * n + nc.toNat)
    else
      none

/-- One breadth-first expansion step of cells owned by `p`. -/
private def expandOnce (n : Nat) (b : Board) (p : Player) (visited : List Nat) : List Nat :=
  let next := visited.flatMap fun u =>
    (neighbors n u).filter fun v => b.getD v none == some p && !(visited.contains v)
  visited ++ next.eraseDups

/-- Flood-fill reachability bounded by `fuel` steps (setting `fuel = n * n` covers
every simple path on an `n × n` board). -/
private def flood (n : Nat) (b : Board) (p : Player) : Nat → List Nat → List Nat
  | 0, visited => visited
  | k + 1, visited =>
    let visited' := expandOnce n b p visited
    if visited'.length == visited.length then visited
    else flood n b p k visited'

/-- Has `Player.first` connected top (`r = 0`) to bottom (`r = n - 1`)? -/
def firstConnected (n : Nat) (b : Board) : Bool :=
  if n == 0 then false
  else
    let starts := (List.range n).filter fun c => b.getD c none == some .first
    let reached := flood n b .first (n * n) starts
    reached.any fun idx => idx / n == n - 1

/-- Has `Player.second` connected left (`c = 0`) to right (`c = n - 1`)? -/
def secondConnected (n : Nat) (b : Board) : Bool :=
  if n == 0 then false
  else
    let starts := (List.range n).filterMap fun r =>
      if b.getD (r * n) none == some .second then some (r * n) else none
    let reached := flood n b .second (n * n) starts
    reached.any fun idx => idx % n == n - 1

/-- Whether every cell of the `n × n` board is occupied. -/
def isFull (n : Nat) (b : Board) : Prop :=
  b.length = n * n ∧ ∀ i < n * n, (b.getD i none).isSome = true

/-- Terminal result of an `n × n` Hex position. -/
def result (n : Nat) : Pos → Option Int
  | (b, _) =>
    if firstConnected n b then some 1
    else if secondConnected n b then some (-1)
    else if b.all Option.isSome then some 0
    else none

/-- Legal moves: place the mover's stone on any empty cell. -/
def moves : Pos → List Pos
  | (b, t) => (List.range b.length).filterMap fun i =>
      if b.getD i none = none then some (b.set i (some t), t.other) else none

/-- The `n × n` Hex game from the empty board. -/
def game (n : Nat) : Game where
  Pos := Pos
  start := (List.replicate (n * n) none, .first)
  turn := (·.2)
  moves := moves
  result := result n

-- Sanity checks: 1×1 Hex is an immediate 1-move win; acute diagonal on 2×2 connects top to bottom.
example : firstConnected 2 [none, some .first, some .first, none] = true := by decide
example : firstConnected 2 [some .first, none, none, some .first] = false := by decide

theorem hex_1x1_first_wins : (game 1).FirstPlayerWins := by
  refine Game.Forces.choose (t := ([some .first], .second)) rfl rfl
    (by simp [game, moves, Player.other]; exact List.Mem.head _) ?_
  exact Game.Forces.terminal (r := 1) (by decide) (by simp [Player.winGoal])

end Games.Hex
