/-
# Classic Normal-Form Matrix Games

Small, iconic two-player zero-sum matrix games built on `GameTheory.MatrixGame`:
1. **Matching Pennies (`matchingPennies`):** The 2×2 atom of pure bluffing and mixed
   strategies (payoff `+1` on match, `-1` on mismatch).
2. **Asymmetric Penalty Kick (`penaltyKick`):** A 2×2 game where the unique Nash
   equilibrium is non-uniform (`(2/3, 1/3)` vs `(1/3, 2/3)`, game value `2/3`).
3. **Rock–Paper–Scissors–Lizard–Spock (`rpsls`):** The 5×5 cyclic tournament
   generalization of Rock–Paper–Scissors (`0=Rock, 1=Paper, 2=Scissors, 3=Spock, 4=Lizard`).
-/

import GameTheory.MatrixGame

namespace Games.MatrixClassics

open GameTheory

/-- **Matching Pennies** (`2 × 2`): row player wins `+1` if both choose the same side
(`0 = Heads`, `1 = Tails`), else `-1`. -/
def matchingPennies : MatrixGame 2 2 where
  payoff i j := if i = j then 1 else -1

/-- **Asymmetric Penalty Kick** (`2 × 2`): kicker chooses Left (`0`) or Right (`1`),
goalkeeper dives Left (`0`) or Right (`1`). Kicking to the kicker's stronger side (`1`)
scores `2` when unblocked vs `1` on the weaker side (`0`), and `0` if guessed right. -/
def penaltyKick : MatrixGame 2 2 where
  payoff
    | ⟨0, _⟩, ⟨0, _⟩ => 0
    | ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => 2
    | ⟨1, _⟩, ⟨1, _⟩ => 0

/-- **Rock–Paper–Scissors–Lizard–Spock** (`5 × 5`):
`0 = Rock`, `1 = Paper`, `2 = Scissors`, `3 = Spock`, `4 = Lizard`.
Action `i` beats `j` iff `(i + 5 - j) % 5 ∈ {1, 3}` (exact standard 10 matchups). -/
def rpslsPayoff (i j : Fin 5) : Int :=
  let d := (i.val + 5 - j.val) % 5
  if d = 0 then 0
  else if d = 1 || d = 3 then 1
  else -1

def rpsls : MatrixGame 5 5 where
  payoff := rpslsPayoff

-- Kernel-verified sanity checks on payoff tables.
example : matchingPennies.payoff 0 0 = 1 ∧ matchingPennies.payoff 0 1 = -1 := by decide
example : penaltyKick.payoff 0 1 = 1 ∧ penaltyKick.payoff 1 0 = 2 := by decide
-- Scissors (2) cuts Paper (1) and decapitates Lizard (4); Spock (3) smashes Scissors (2) and vaporizes Rock (0).
example : rpsls.payoff 2 1 = 1 ∧ rpsls.payoff 2 4 = 1 ∧
          rpsls.payoff 3 2 = 1 ∧ rpsls.payoff 3 0 = 1 ∧
          rpsls.payoff 0 4 = 1 ∧ rpsls.payoff 4 1 = 1 := by decide
-- Skew-symmetry of RPSLS.
theorem rpsls_skew : ∀ i j : Fin 5, rpsls.payoff i j = -rpsls.payoff j i := by
  decide

end Games.MatrixClassics
