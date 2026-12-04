import Games.TicTacToe.Classic

namespace Problems.MNK.CornerFork

open GameTheory Games.MNK Games.TicTacToe

/-- After X0, O1, X4, O8, X can force a win. The existential also requires
the four-move history to be legal in classic 3×3 tic-tac-toe. -/
def statement : Prop := ∃ s, replay [.s0, .s1, .s4, .s8] = some s ∧
  ticTacToe.Forces .first (fun v => 0 < v) s

end Problems.MNK.CornerFork
