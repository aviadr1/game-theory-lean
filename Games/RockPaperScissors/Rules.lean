/-
# Rock–Paper–Scissors as a matrix game

Actions `0 = rock`, `1 = paper`, `2 = scissors`. Winner gets 1 from the loser.
-/

import GameTheory.MatrixGame

namespace Games.RockPaperScissors

open GameTheory

/-- Payoff to the row player. -/
def payoff (i j : Fin 3) : Int :=
  if i = j then 0 else if j.val = (i.val + 2) % 3 then 1 else -1

/-- Rock–paper–scissors. -/
abbrev game : MatrixGame where
  rows := 3
  cols := 3
  payoff := payoff

-- sanity checks on the payoff table: paper beats rock, rock beats scissors, …
example : payoff 1 0 = 1 ∧ payoff 0 2 = 1 ∧ payoff 2 1 = 1 ∧ payoff 0 1 = -1 := by decide

end Games.RockPaperScissors
