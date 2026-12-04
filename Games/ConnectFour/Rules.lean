/-
# Connect Four (and its `w × h` generalisations)

An `m,n,k`-game with gravity: a stone is dropped into a column and lands on the
lowest empty cell. Row `0` is the bottom row. Standard Connect Four is
`w = 7`, `h = 6`, `k = 4`. Line detection and results are shared with
`Games.MNK`.
-/

import Games.MNK.Rules

namespace Games.ConnectFour

open GameTheory

variable (w h k : Nat)

/-- Drop the mover's stone into each non-full column. -/
def moves : MNK.Pos → List MNK.Pos
  | (b, t) => (List.range w).filterMap fun x =>
      ((List.range h).find? fun y => b.getD (y * w + x) none = none).map fun y =>
        (b.set (y * w + x) (some t), t.other)

/-- Connect-`k` on a board `w` columns wide and `h` rows high. -/
def game : Game where
  Pos := MNK.Pos
  start := (List.replicate (w * h) none, .first)
  turn := (·.2)
  moves := moves w h
  result := MNK.result w h k

/-- Standard Connect Four. -/
abbrev standard : Game := game 7 6 4

-- sanity checks: 7 opening moves; a stone dropped in column 3 lands at the bottom.
example : (moves 7 6 (List.replicate 42 none, .first)).length = 7 := by decide
example : ((moves 7 6 (List.replicate 42 none, .first)).getD 3 ([], .first)).1.getD 3 none
    = some .first := by decide

end Games.ConnectFour
