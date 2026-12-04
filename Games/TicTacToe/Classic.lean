import Games.MNK.Rules
import GameTheory.FiniteGroup

namespace Games.TicTacToe

open GameTheory Games.MNK

/-- Play a square numbered in row-major order. Reject moves after game over. -/
def play (p : Pos) (sq : Square) : Option Pos := do
  guard (ticTacToe.result p).isNone
  let i := sq.ctorIdx
  guard ((← p.1[i]?).isNone)
  return (p.1.set i (some p.2), p.2.other)

def replay (squares : List Square) : Option Pos := squares.foldlM play ticTacToe.start

/-- X completes the top row after O plays twice in the middle row. -/
theorem topRow : (replay [.s0, .s3, .s1, .s4, .s2]).bind ticTacToe.result = some 1 := by decide

end Games.TicTacToe
