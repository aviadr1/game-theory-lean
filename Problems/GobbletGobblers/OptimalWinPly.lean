import Games.GobbletGobblers.Rules

namespace Problems.GobbletGobblers.OptimalWinPly

open GameTheory Games.GobbletGobblers

/-- From the empty board, the first player can force a win in 13 plies.
Every strategy for winning in at most 11 plies admits a defense. -/
def statement : Prop :=
  WinsIn gobbletGame 13 initialBoard ∧ ¬ WinsIn gobbletGame 11 initialBoard

end Problems.GobbletGobblers.OptimalWinPly
