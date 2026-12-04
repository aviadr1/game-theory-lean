/-
# m,n,k-games (tic-tac-toe, gomoku, …)

Two players alternately place a stone on an empty cell of an `m × n` board
(`m` columns, `n` rows). The first to get `k` or more of their own stones in a row
(horizontally, vertically or diagonally) wins; a full board without such a line
is a draw. Tic-tac-toe is the `3,3,3`-game; freestyle gomoku is `15,15,5`.
-/

import GameTheory.Forcing

namespace Games.MNK

open GameTheory

/-- Board cells in row-major order; `none` is empty. -/
abbrev Board := List (Option Player)

/-- A position: the board, and whose turn it is. -/
abbrev Pos := Board × Player

variable (m n k : Nat)

/-- Cell at column `x`, row `y` (empty if off the board). -/
def cell (b : Board) (x y : Int) : Option Player :=
  if 0 ≤ x ∧ x < m ∧ 0 ≤ y ∧ y < n then b.getD (y.toNat * m + x.toNat) none else none

/-- Does `p` own `k` consecutive cells starting at `(x, y)` in direction `(dx, dy)`? -/
def lineFrom (b : Board) (p : Player) (x y dx dy : Int) : Bool :=
  (List.range k).all fun i => cell m n b (x + dx * i) (y + dy * i) == some p

/-- Does `p` have `k` in a row anywhere? -/
def hasLine (b : Board) (p : Player) : Bool :=
  (List.range n).any fun y => (List.range m).any fun x =>
    [((1 : Int), (0 : Int)), (0, 1), (1, 1), (1, -1)].any fun (dx, dy) =>
      lineFrom m n k b p x y dx dy

/-- Final result if the game is over. -/
def result : Pos → Option Int
  | (b, _) =>
    if hasLine m n k b .first then some 1
    else if hasLine m n k b .second then some (-1)
    else if b.all Option.isSome then some 0
    else none

/-- Place the mover's stone on any empty cell. -/
def moves : Pos → List Pos
  | (b, t) => (List.range b.length).filterMap fun i =>
      if b.getD i none = none then some (b.set i (some t), t.other) else none

/-- The `m,n,k`-game from the empty board. -/
def game : Game where
  Pos := Pos
  start := (List.replicate (m * n) none, .first)
  turn := (·.2)
  moves := moves
  result := result m n k

/-- Tic-tac-toe. -/
abbrev ticTacToe : Game := game 3 3 3

-- sanity checks: a top row for the first player is a win; an empty board is not over.
example : result 3 3 3 ([some .first, some .first, some .first, none, none, none,
    some .second, some .second, none], .second) = some 1 := by decide
example : result 3 3 3 (List.replicate 9 none, .first) = none := by decide
example : (moves (List.replicate 9 none, .first)).length = 9 := by decide

end Games.MNK
