/-
# Two-Player Leduc Hold'em Poker (6-Card Deck, 288 Information Sets)

Formalizes standard **2-player Leduc Hold'em** (Southey et al. 2005; Lanctot et al.
2017) — the canonical medium-scale imperfect-information poker benchmark for
Counterfactual Regret Minimization (CFR) and exact sequence-form LP duality:
- **Deck:** 6 physical cards — two copies each of `jack`, `queen`, `king`
  (`allDeals` = `6 × 5 × 4 = 120` equally likely ordered deals `(p1, p2, board)`).
- **Betting:** Both players ante `1` chip. Two betting rounds:
  - **Round 1** (private card only): bet/raise size `2`, max `2` bets per round.
  - **Round 2** (public `board` card revealed): bet/raise size `4`, max `2` bets per round.
  - **288 reduced information sets** (`18` in Round 1 + `270` in Round 2).
- **Showdown:** A pair with the public board beats any non-pair; otherwise higher
  private rank wins; equal ranks split the pot (`0`).
- **Known computational value (unverified in any proof assistant):**
  `V₁ ≈ -0.085606424078` chips per hand (exact rational fraction requires exact
  rational sequence-form LP / dual certificate).
-/

import GameTheory.Rational

namespace Games.LeducPoker

open GameTheory

/-- The 3 card ranks in Leduc Hold'em. -/
inductive Rank where
  | jack
  | queen
  | king
  deriving DecidableEq, Repr, BEq

def Rank.val : Rank → Nat
  | .jack => 0
  | .queen => 1
  | .king => 2

/-- A physical card in the 6-card Leduc deck (two suits/copies per rank). -/
abbrev DeckCard := Rank × Bool

def fullDeck : List DeckCard :=
  [(.jack, false), (.jack, true), (.queen, false), (.queen, true), (.king, false), (.king, true)]

/-- An ordered deal `(p1Card, p2Card, boardCard)` of 3 distinct physical cards. -/
abbrev Deal := DeckCard × DeckCard × DeckCard

/-- All `6 × 5 × 4 = 120` equally likely ordered deals. -/
def allDeals : List Deal :=
  fullDeck.flatMap fun c1 =>
    (fullDeck.filter (· != c1)).flatMap fun c2 =>
      (fullDeck.filter fun c3 => c3 != c1 && c3 != c2).map fun c3 => (c1, c2, c3)

theorem allDeals_length : allDeals.length = 120 := rfl

/-- The 5 non-fold betting histories that conclude Round 1 and advance to Round 2. -/
inductive R1End where
  | cc      -- check, check (+0 each)
  | bc      -- bet, call (+2 each)
  | cbc     -- check, bet, call (+2 each)
  | brc     -- bet, raise, call (+4 each)
  | cbrc    -- check, bet, raise, call (+4 each)
  deriving DecidableEq, Repr, BEq

/-- Total chips each player has contributed after a non-fold Round 1 ending
(including the initial 1-chip ante). -/
def R1End.stake : R1End → Int
  | .cc => 1
  | .bc => 3
  | .cbc => 3
  | .brc => 5
  | .cbrc => 5

/-- Player 1's behavioral strategy for a single betting round (3 decision nodes:
`betInit` at `[]`, `fold`/`raiseIfCont` at `[c, b]`, and `callRaise` at `[b, r]`). -/
structure RoundStrat1 where
  betInit : Prob
  foldAfterCB : Prob
  raiseAfterCB : Prob
  callAfterBR : Prob

/-- Player 2's behavioral strategy for a single betting round (3 decision nodes:
`betAfterC` at `[c]`, `fold`/`raiseIfCont` at `[b]`, and `callAfterCBR` at `[c, b, r]`). -/
structure RoundStrat2 where
  betAfterC : Prob
  foldAfterB : Prob
  raiseAfterB : Prob
  callAfterCBR : Prob

/-- Full behavioral strategy for Player 1 (9 info sets in Round 1 + 135 in Round 2 = 144). -/
structure Strat1 where
  r1 : Rank → RoundStrat1
  r2 : Rank → Rank → R1End → RoundStrat1

/-- Full behavioral strategy for Player 2 (9 info sets in Round 1 + 135 in Round 2 = 144). -/
structure Strat2 where
  r1 : Rank → RoundStrat2
  r2 : Rank → Rank → R1End → RoundStrat2

/-- Showdown score for Player 1 when each player has contributed `stake` chips total. -/
def showdownPayoff (r1 r2 board : Rank) (stake : Int) : RatVal :=
  let s1 := (if r1 == board then 10 else 0) + r1.val
  let s2 := (if r2 == board then 10 else 0) + r2.val
  RatVal.ofInt (if s1 > s2 then stake else if s2 > s1 then -stake else 0)

/-- Evaluate one betting round with entry per-player stake `base`, bet size `bet`,
and continuation payoff `cont : R1End → RatVal`. -/
def evalRound (s1 : RoundStrat1) (s2 : RoundStrat2) (base bet : Int)
    (cont : R1End → RatVal) : RatVal :=
  -- Branch 1: P1 checks
  let afterCBR := Prob.mix s2.callAfterCBR (RatVal.ofInt (base + bet)) (cont .cbrc)
  let afterCBCont := Prob.mix s1.raiseAfterCB (cont .cbc) afterCBR
  let afterCB := Prob.mix s1.foldAfterCB afterCBCont (RatVal.ofInt (-base))
  let afterC := Prob.mix s2.betAfterC (cont .cc) afterCB
  -- Branch 2: P1 bets
  let afterBR := Prob.mix s1.callAfterBR (RatVal.ofInt (-(base + bet))) (cont .brc)
  let afterBCont := Prob.mix s2.raiseAfterB (cont .bc) afterBR
  let afterB := Prob.mix s2.foldAfterB afterBCont (RatVal.ofInt base)
  Prob.mix s1.betInit afterC afterB

/-- Exact expected payoff to Player 1 on a single deal `d = ((r1, _), (r2, _), (b, _))`. -/
def evalDeal (s1 : Strat1) (s2 : Strat2) (d : Deal) : RatVal :=
  let r1 := d.1.1
  let r2 := d.2.1.1
  let board := d.2.2.1
  evalRound (s1.r1 r1) (s2.r1 r2) 1 2 fun h1 =>
    let base2 := h1.stake
    evalRound (s1.r2 r1 board h1) (s2.r2 r2 board h1) base2 4 fun h2 =>
      let extra := match h2 with
        | .cc => 0
        | .bc | .cbc => 4
        | .brc | .cbrc => 8
      showdownPayoff r1 r2 board (base2 + extra)

/-- Sum of Player 1's expected payoffs across all `120` equally likely deals
(equal to `120 × E[payoff]`). -/
def sumDealsPayoff (s1 : Strat1) (s2 : Strat2) : RatVal :=
  RatVal.sumList (allDeals.map (evalDeal s1 s2))

/-- `(s1, s2)` is an exact behavioral Nash equilibrium of 2-player Leduc Hold'em. -/
def IsBehavioralNash (s1 : Strat1) (s2 : Strat2) : Prop :=
  (∀ s1' : Strat1, (sumDealsPayoff s1' s2).le (sumDealsPayoff s1 s2)) ∧
  (∀ s2' : Strat2, (sumDealsPayoff s1 s2).le (sumDealsPayoff s1 s2'))

end Games.LeducPoker
