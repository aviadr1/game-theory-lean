/-
# Two-Player Kuhn Poker (3-Card Deck, 12 Information Sets)

Formalizes Harold W. Kuhn's classic **2-player 3-card poker** (1950):
- **Deck:** `jack < queen < king`; 1 private card dealt to each player (`3 × 2 = 6`
  equally likely deals, `allDeals`).
- **Betting:** Both players ante `1` chip (pot = `2`), followed by one round of
  limit betting (bet/call size `1`, no raises):
  - P1 checks (`c`) or bets (`b`).
  - After `c`: P2 checks (`cc` → showdown for ±1) or bets (`cb`).
    - After `cb`: P1 folds (`cbf` → -1) or calls (`cbc` → showdown for ±2).
  - After `b`: P2 folds (`bf` → +1) or calls (`bc` → showdown for ±2).
- **Exact Rational Behavioral Strategies:** Built on `GameTheory.Rational` (`Prob`
  and `RatVal`), with zero floating-point or external dependencies.
-/

import GameTheory.Rational

namespace Games.KuhnPoker

open GameTheory

/-- The 3-card deck of classic Kuhn Poker, ordered from weakest to strongest. -/
inductive Card where
  | jack
  | queen
  | king
  deriving DecidableEq, Repr, BEq

def Card.rank : Card → Nat
  | .jack => 0
  | .queen => 1
  | .king => 2

def Card.all : List Card := [.jack, .queen, .king]

/-- A private deal `(c1, c2)` of 2 distinct cards. -/
abbrev Deal := Card × Card

/-- All `3 × 2 = 6` ordered deals of 2 distinct cards. -/
def allDeals : List Deal :=
  Card.all.flatMap fun c1 =>
    (Card.all.filter (· != c1)).map fun c2 => (c1, c2)

theorem allDeals_length : allDeals.length = 6 := rfl

/-- Player 1's behavioral strategy (6 information sets: bet probability at root,
and call probability facing a bet after checking). -/
structure Strat1 where
  betInit : Card → Prob
  callAfterCheckBet : Card → Prob

/-- Player 2's behavioral strategy (6 information sets: bet probability after check,
and call probability facing an initial bet). -/
structure Strat2 where
  betAfterCheck : Card → Prob
  callAfterBet : Card → Prob

/-- Showdown payoff to Player 1 for stake `stake` (`1` or `2`). -/
def showdown (d : Deal) (stake : Int) : RatVal :=
  RatVal.ofInt (if d.1.rank > d.2.rank then stake else -stake)

/-- Exact expected payoff to Player 1 on a single deal `d = (c1, c2)`. -/
def evalDeal (s1 : Strat1) (s2 : Strat2) (d : Deal) : RatVal :=
  let (c1, c2) := d
  let afterCheckBet := Prob.mix (s1.callAfterCheckBet c1) (RatVal.ofInt (-1)) (showdown d 2)
  let afterCheck := Prob.mix (s2.betAfterCheck c2) (showdown d 1) afterCheckBet
  let afterBet := Prob.mix (s2.callAfterBet c2) (RatVal.ofInt 1) (showdown d 2)
  Prob.mix (s1.betInit c1) afterCheck afterBet

/-- Sum of Player 1's expected payoffs across all 6 equally likely deals
(equal to `6 × E[payoff]`). -/
def sumDealsPayoff (s1 : Strat1) (s2 : Strat2) : RatVal :=
  RatVal.sumList (allDeals.map (evalDeal s1 s2))

/-- `(s1, s2)` is a behavioral Nash equilibrium of 2-player Kuhn Poker
(zero-sum: P1 maximizes `sumDealsPayoff`, P2 minimizes `sumDealsPayoff`). -/
def IsBehavioralNash (s1 : Strat1) (s2 : Strat2) : Prop :=
  (∀ s1' : Strat1, (sumDealsPayoff s1' s2).le (sumDealsPayoff s1 s2)) ∧
  (∀ s2' : Strat2, (sumDealsPayoff s1 s2).le (sumDealsPayoff s1 s2'))

/-- The game value for Player 1 is `num / den` (`den > 0`), i.e. some Nash equilibrium
achieves `sumDealsPayoff = 6 * (num / den)`. -/
def ValueIs (num : Int) (den : Int) : Prop :=
  ∃ hden : 0 < den, ∃ s1 s2, IsBehavioralNash s1 s2 ∧
    (sumDealsPayoff s1 s2).eq ⟨6 * num, den, hden⟩

end Games.KuhnPoker
