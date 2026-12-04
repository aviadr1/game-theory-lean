/-
# Othello / Reversi on an `n × n` board

* Black (`Player.first`) moves first. The four centre squares start with the
  standard diagonal pattern (for `n = 8`: d4, e5 white; d5, e4 black).
* A move places a disc on an empty square so that at least one straight line
  (8 directions) of opponent discs is bracketed by the new disc and an existing
  own disc; all bracketed discs flip.
* A player without a legal move passes; if neither player can move, the game
  ends. The result is `#black − #white` (positive: black wins).
-/

import GameTheory.Forcing

namespace Games.Othello

open GameTheory

/-- Row-major board; `none` is empty. -/
abbrev Board := List (Option Player)

/-- A position: the board, and whose turn it is. -/
abbrev Pos := Board × Player

variable (n : Nat)

/-- Contents of `(x, y)` (`none` off the board). -/
def cell (b : Board) (x y : Int) : Option Player :=
  if 0 ≤ x ∧ x < n ∧ 0 ≤ y ∧ y < n then b.getD (y.toNat * n + x.toNat) none else none

/-- Board indices flipped in direction `(dx, dy)` when `p` plays at `(x, y)`. -/
def flipsDir (b : Board) (p : Player) (x y dx dy : Int) : List Nat :=
  go n (x + dx) (y + dy) []
where
  go : Nat → Int → Int → List Nat → List Nat
    | 0, _, _, _ => []
    | fuel + 1, cx, cy, acc =>
      match cell n b cx cy with
      | some q => if q = p then acc else go fuel (cx + dx) (cy + dy) ((cy.toNat * n + cx.toNat) :: acc)
      | none => []

/-- The eight directions. -/
def dirs : List (Int × Int) := [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)]

/-- All discs flipped when `p` plays at `(x, y)` (empty if illegal). -/
def flips (b : Board) (p : Player) (x y : Int) : List Nat :=
  if cell n b x y = none then dirs.flatMap fun (dx, dy) => flipsDir n b p x y dx dy else []

/-- Boards resulting from each legal placement by `p`. -/
def placements (b : Board) (p : Player) : List Board :=
  (List.range n).flatMap fun (y : Nat) => (List.range n).filterMap fun (x : Nat) =>
    match flips n b p (x : Int) (y : Int) with
    | [] => none
    | fs => some ((fs.foldl (fun b' i => b'.set i (some p)) b).set (y * n + x) (some p))

/-- Black discs minus white discs. -/
def discDiff (b : Board) : Int :=
  (b.countP (· == some .first) : Int) - (b.countP (· == some .second) : Int)

/-- Successors: legal placements, or a forced pass, or nothing (game over). -/
def moves : Pos → List Pos
  | (b, t) =>
    match placements n b t with
    | [] => if placements n b t.other = [] then [] else [(b, t.other)]
    | bs => bs.map (·, t.other)

/-- Final result when neither player can move. -/
def result : Pos → Option Int
  | (b, t) => if placements n b t = [] ∧ placements n b t.other = [] then some (discDiff b) else none

/-- Standard starting position. -/
def startBoard : Board :=
  let h := n / 2
  (List.replicate (n * n) none)
    |>.set ((h - 1) * n + (h - 1)) (some .second) |>.set ((h - 1) * n + h) (some .first)
    |>.set (h * n + (h - 1)) (some .first) |>.set (h * n + h) (some .second)

/-- Othello on an `n × n` board. -/
def game : Game where
  Pos := Pos
  start := (startBoard n, .first)
  turn := (·.2)
  moves := moves n
  result := result n

-- sanity checks: 4 opening moves on 8×8 and 4×4; each flips exactly one disc.
example : (placements 8 (startBoard 8) .first).length = 4 := by decide +kernel
example : (placements 4 (startBoard 4) .first).length = 4 := by decide +kernel
example : (placements 8 (startBoard 8) .first).all (fun b => discDiff b = 3) = true := by
  decide +kernel

end Games.Othello
