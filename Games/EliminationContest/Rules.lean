import GameTheory.Rational
import Std

/-!
# Challenges and voluntary attacks for a shared prize

A unit prize is split equally among survivors if play stalls. Against rivals
who always pass, a player can eliminate up to `k < n` rivals at a private
utility cost per attack. Moves are undiscounted and each survivor gets
repeated turns. A pure unilateral deviation is valued by its attack count;
target identity and waiting time do not affect its payoff.
-/

namespace Games.EliminationContest

/-- Utility after eliminating `j` rivals, including the cost already paid. -/
def payoff (n j : Nat) (cost : Rat) : Rat :=
  1 / ((n : Rat) - j) - j * cost

/-- Average gain in prize share per elimination, before costs, for `0 < j < n`. -/
def averageGain (n j : Nat) : Rat := 1 / ((n : Rat) * (n - (j : Rat)))

/-- The best payoff is attained by passing forever or using every attack. -/
def bestPayoff (n k : Nat) (cost : Rat) : Rat := max (1 / (n : Rat)) (payoff n k cost)

/-- Equal prior weights for a genuine and a false claimant. A genuine claimant
always claims. A false type gains one unit from an accepted claim and loses one
from a detected claim, relative to silence. The checker gets `passValue` on
acceptance, `winValue` on detection and zero on a mistaken challenge.

`x` is the false type's claim probability and `y` is the check probability
on seeing a claim. The checker's payoff difference is multiplied by `1+x`
to remove the Bayes denominator. Each action used must be a best reply. -/
structure ClaimEquilibrium (passValue winValue x y : Rat) : Prop where
  bluff_nonneg : 0 ≤ x
  bluff_le_one : x ≤ 1
  check_nonneg : 0 ≤ y
  check_le_one : y ≤ 1
  bluff_used : 0 < x → 0 ≤ 1 - 2*y
  silence_used : x < 1 → 1 - 2*y ≤ 0
  check_used : 0 < y → 0 ≤ x*winValue - (1+x)*passValue
  accept_used : y < 1 → x*winValue - (1+x)*passValue ≤ 0

end Games.EliminationContest
