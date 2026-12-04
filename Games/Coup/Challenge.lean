/-
# Coup!: Parametric Single-Claim Bayesian Challenge Subgame

Models one canonical Coup! claim-and-challenge interaction parametrised by:
- Prior probability `p / q` (`0 < p < q`) that the Claimant holds the claimed role;
- Action value `gain > 0` if the claim succeeds (unchallenged or wins challenge);
- Challenge stake `penalty > 0` lost by whichever player loses a challenge.

In reduced normal form (`MatrixGame 2 2`, payoffs scaled by `q`):
- Claimant row `0` (`Honest`): claims iff holding the role (otherwise takes `0`).
- Claimant row `1` (`Bluff`): always claims the role.
- Opponent col `0` (`Accept`): never challenges.
- Opponent col `1` (`Challenge`): always challenges the claim.
-/

import GameTheory.MatrixGame

namespace Games.Coup

open GameTheory

/-- The prior-parametrised single-claim Bayesian challenge subgame of Coup!
(expected payoffs to the Claimant, scaled by the prior denominator `q`). -/
def singleClaimGame (p q gain penalty : Nat) : MatrixGame 2 2 where
  payoff
    | ⟨0, _⟩, ⟨0, _⟩ => (p : Int) * (gain : Int)
    | ⟨0, _⟩, ⟨1, _⟩ => (p : Int) * ((gain : Int) + (penalty : Int))
    | ⟨1, _⟩, ⟨0, _⟩ => (q : Int) * (gain : Int)
    | ⟨1, _⟩, ⟨1, _⟩ => (p : Int) * ((gain : Int) + (penalty : Int)) -
                        ((q : Int) - (p : Int)) * (penalty : Int)

-- Sanity check: when p = 1, q = 5 (one hidden card in 15-card deck), gain = 2, penalty = 3:
-- Honest vs Accept = 2, Honest vs Challenge = 5, Bluff vs Accept = 10, Bluff vs Challenge = -7.
example : (singleClaimGame 1 5 2 3).payoff 0 0 = 2 ∧
          (singleClaimGame 1 5 2 3).payoff 0 1 = 5 ∧
          (singleClaimGame 1 5 2 3).payoff 1 0 = 10 ∧
          (singleClaimGame 1 5 2 3).payoff 1 1 = -7 := by decide

end Games.Coup
