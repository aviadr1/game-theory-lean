/-
# Three-Player Kuhn Poker (4-Card Deck, 48 Information Sets)

This module formalizes **3-Player Kuhn Poker** (Abou Risk & Szafron 2010; Szafron,
Gibson & Sturtevant, AAAI 2013) — the canonical multi-player imperfect-information
game-theory benchmark:
- **Deck:** 4 distinct cards (`jack < queen < king < ace`), 1 card dealt privately to
  each of 3 players (`24` equally likely deals, `allDeals3`).
- **Betting:** Each player antes `1` chip (pot = `3`), followed by one round of
  limit betting (bet/call size `1`, no raises) with **48 information sets** (16 per player).
- **Exact Rational Behavioral Strategies:** Every information set carries an exact
  rational probability `Prob` (`num / den ∈ [0, 1]`), with exact rational expected
  payoffs (`RatVal`) — ready for LP-duality / CFR rational-snapping certificates!

## Kernel-Verified Sanity Checks
- `allDeals3_length`: exactly `4 × 3 × 2 = 24` deals.
- `terminalPayoff_zero_sum`: every terminal betting sequence conserves total chips
  (`u1 + u2 + u3 = 0`) across all 24 deals.
-/

namespace Games.KuhnPoker3

/-- The 4-card deck of 3-player Kuhn Poker, ordered from weakest to strongest. -/
inductive Card where
  | jack
  | queen
  | king
  | ace
  deriving DecidableEq, Repr, BEq

def Card.rank : Card → Nat
  | .jack => 0
  | .queen => 1
  | .king => 2
  | .ace => 3

def Card.all : List Card := [.jack, .queen, .king, .ace]

/-- A private deal of 3 distinct cards `(c1, c2, c3)` to Players 1, 2, 3. -/
abbrev Deal := Card × Card × Card

/-- All `4 × 3 × 2 = 24` ordered deals of 3 distinct cards. -/
def allDeals3 : List Deal :=
  Card.all.flatMap (fun c1 =>
    (Card.all.filter (· != c1)).flatMap (fun c2 =>
      (Card.all.filter (fun c3 => c3 != c1 && c3 != c2)).map (fun c3 => (c1, c2, c3))))

theorem allDeals3_length : allDeals3.length = 24 := rfl

/-! ### Exact Rational Probabilities & Arithmetic (Zero External Dependencies) -/

/-- An exact rational value `num / den` with `den > 0`. -/
structure RatVal where
  num : Int
  den : Int
  den_pos : 0 < den

def RatVal.zero : RatVal := ⟨0, 1, by omega⟩

def RatVal.ofInt (z : Int) : RatVal := ⟨z, 1, by omega⟩

def RatVal.add (a b : RatVal) : RatVal where
  num := a.num * b.den + b.num * a.den
  den := a.den * b.den
  den_pos := Int.mul_pos a.den_pos b.den_pos

def RatVal.mul (a b : RatVal) : RatVal where
  num := a.num * b.num
  den := a.den * b.den
  den_pos := Int.mul_pos a.den_pos b.den_pos

/-- Exact rational inequality `a ≤ b` via cross-multiplication. -/
def RatVal.le (a b : RatVal) : Prop :=
  a.num * b.den ≤ b.num * a.den

/-- Exact rational equality `a = b` via cross-multiplication. -/
def RatVal.eq (a b : RatVal) : Prop :=
  a.num * b.den = b.num * a.den

/-- An exact rational probability `p = num / den ∈ [0, 1]`. -/
structure Prob where
  num : Int
  den : Int
  den_pos : 0 < den
  ge_zero : 0 ≤ num
  le_den : num ≤ den

def Prob.toRat (p : Prob) : RatVal :=
  ⟨p.num, p.den, p.den_pos⟩

def Prob.comp (p : Prob) : Prob where
  num := p.den - p.num
  den := p.den
  den_pos := p.den_pos
  ge_zero := by have := p.le_den; omega
  le_den := by have := p.ge_zero; omega

/-- Convex combination `(1 - p) * v0 + p * v1` of two triples of rational payoffs. -/
def mix3 (p : Prob) (v0 v1 : RatVal × RatVal × RatVal) : RatVal × RatVal × RatVal :=
  let q := p.comp.toRat
  let r := p.toRat
  ( (q.mul v0.1).add (r.mul v1.1),
    (q.mul v0.2.1).add (r.mul v1.2.1),
    (q.mul v0.2.2).add (r.mul v1.2.2) )

/-! ### Exact Terminal Payoffs of 3-Player Kuhn Poker -/

private def showdownPayoffAux (r1 r2 r3 : Nat) (bet1 bet2 bet3 : Int) : Int × Int × Int :=
  let pot := bet1 + bet2 + bet3
  if r1 ≥ r2 && r1 ≥ r3 then
    (pot - bet1, -bet2, -bet3)
  else if r2 ≥ r3 then
    (-bet1, pot - bet2, -bet3)
  else
    (-bet1, -bet2, pot - bet3)

/-- Exact integer payoff triple `(u1, u2, u3)` for a showdown among the active subset
`(in1, in2, in3)` given each player's total chip contribution `(bet1, bet2, bet3)`
(1 ante, or 2 if the player bet/called). Unique highest active card wins the pot. -/
def showdownPayoff (d : Deal) (in1 in2 in3 : Bool) (bet1 bet2 bet3 : Int) : Int × Int × Int :=
  showdownPayoffAux
    (if in1 then d.1.rank + 1 else 0)
    (if in2 then d.2.1.rank + 1 else 0)
    (if in3 then d.2.2.rank + 1 else 0)
    bet1 bet2 bet3

/-- Exact zero-sum conservation at every terminal node (`u1 + u2 + u3 = 0`). -/
theorem showdownPayoff_zero_sum (d : Deal) (in1 in2 in3 : Bool) (bet1 bet2 bet3 : Int) :
    let u := showdownPayoff d in1 in2 in3 bet1 bet2 bet3
    u.1 + u.2.1 + u.2.2 = 0 := by
  have haux : ∀ r1 r2 r3 : Nat,
      let u := showdownPayoffAux r1 r2 r3 bet1 bet2 bet3
      u.1 + u.2.1 + u.2.2 = 0 := by
    intro r1 r2 r3
    unfold showdownPayoffAux
    dsimp only
    by_cases h1 : (decide (r1 ≥ r2) && decide (r1 ≥ r3)) = true
    · simp only [h1, ↓reduceIte]; omega
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : r2 ≥ r3
      · simp only [h2, ↓reduceIte]; omega
      · simp only [h2, ↓reduceIte]; omega
  exact haux _ _ _

private def liftPayoff (u : Int × Int × Int) : RatVal × RatVal × RatVal :=
  (RatVal.ofInt u.1, RatVal.ofInt u.2.1, RatVal.ofInt u.2.2)

/-! ### Behavioral Strategies Across All 48 Information Sets (16 per Player) -/

/-- Behavioral strategy for Player 1 (4 decision points × 4 private cards = 16 info sets). -/
structure Strat1 where
  openBet : Card → Prob              -- root: prob of Bet (vs Check)
  callVsP2AfterP3Fold : Card → Prob  -- history Check, Bet, Fold
  callVsP2AfterP3Call : Card → Prob  -- history Check, Bet, Call
  callVsP3 : Card → Prob             -- history Check, Check, Bet

/-- Behavioral strategy for Player 2 (4 decision points × 4 private cards = 16 info sets). -/
structure Strat2 where
  openBetAfterCheck : Card → Prob    -- history Check
  callVsP1Bet : Card → Prob          -- history Bet
  callVsP3AfterP1Fold : Card → Prob  -- history Check, Check, Bet, Fold
  callVsP3AfterP1Call : Card → Prob  -- history Check, Check, Bet, Call

/-- Behavioral strategy for Player 3 (4 decision points × 4 private cards = 16 info sets). -/
structure Strat3 where
  openBetAfterCC : Card → Prob       -- history Check, Check
  callVsP1AfterP2Fold : Card → Prob  -- history Bet, Fold
  callVsP1AfterP2Call : Card → Prob  -- history Bet, Call
  callVsP2Bet : Card → Prob          -- history Check, Bet

/-- Exact rational expected payoff triple for a fixed deal `d = (c1, c2, c3)`. -/
def evalDeal (s1 : Strat1) (s2 : Strat2) (s3 : Strat3) (d : Deal) :
    RatVal × RatVal × RatVal :=
  let (c1, c2, c3) := d
  -- Branch: P1 Bets (2 chips)
  let b1_f2 := mix3 (s3.callVsP1AfterP2Fold c3)
    (liftPayoff (showdownPayoff d true false false 2 1 1))
    (liftPayoff (showdownPayoff d true false true  2 1 2))
  let b1_c2 := mix3 (s3.callVsP1AfterP2Call c3)
    (liftPayoff (showdownPayoff d true true false 2 2 1))
    (liftPayoff (showdownPayoff d true true true  2 2 2))
  let branchBet := mix3 (s2.callVsP1Bet c2) b1_f2 b1_c2
  -- Branch: P1 Checks, P2 Bets (2 chips)
  let c1_b2_f3 := mix3 (s1.callVsP2AfterP3Fold c1)
    (liftPayoff (showdownPayoff d false true false 1 2 1))
    (liftPayoff (showdownPayoff d true  true false 2 2 1))
  let c1_b2_c3 := mix3 (s1.callVsP2AfterP3Call c1)
    (liftPayoff (showdownPayoff d false true true 1 2 2))
    (liftPayoff (showdownPayoff d true  true true 2 2 2))
  let branchCheckBet := mix3 (s3.callVsP2Bet c3) c1_b2_f3 c1_b2_c3
  -- Branch: P1 Checks, P2 Checks, P3 Bets (2 chips)
  let cc_b3_f1 := mix3 (s2.callVsP3AfterP1Fold c2)
    (liftPayoff (showdownPayoff d false false true 1 1 2))
    (liftPayoff (showdownPayoff d false true  true 1 2 2))
  let cc_b3_c1 := mix3 (s2.callVsP3AfterP1Call c2)
    (liftPayoff (showdownPayoff d true false true 2 1 2))
    (liftPayoff (showdownPayoff d true true  true 2 2 2))
  let branchCCB := mix3 (s1.callVsP3 c1) cc_b3_f1 cc_b3_c1
  -- Branch: P1 Checks, P2 Checks
  let branchCC := mix3 (s3.openBetAfterCC c3)
    (liftPayoff (showdownPayoff d true true true 1 1 1))
    branchCCB
  let branchCheck := mix3 (s2.openBetAfterCheck c2) branchCC branchCheckBet
  mix3 (s1.openBet c1) branchCheck branchBet

/-- Sum of expected payoffs across all 24 uniform deals (exact expected payoff × 24). -/
def sumDealsPayoff (s1 : Strat1) (s2 : Strat2) (s3 : Strat3) :
    RatVal × RatVal × RatVal :=
  allDeals3.foldl
    (fun acc d =>
      let v := evalDeal s1 s2 s3 d
      (acc.1.add v.1, acc.2.1.add v.2.1, acc.2.2.add v.2.2))
    (RatVal.zero, RatVal.zero, RatVal.zero)

/-- Exact rational **Behavioral Nash Equilibrium** in 3-player Kuhn Poker:
no player can strictly increase their expected payoff across the 24 uniform deals
by unilaterally switching to any other behavioral strategy. -/
def IsBehavioralNash (s1 : Strat1) (s2 : Strat2) (s3 : Strat3) : Prop :=
  (∀ s1' : Strat1, (sumDealsPayoff s1' s2 s3).1.le (sumDealsPayoff s1 s2 s3).1) ∧
  (∀ s2' : Strat2, (sumDealsPayoff s1 s2' s3).2.1.le (sumDealsPayoff s1 s2 s3).2.1) ∧
  (∀ s3' : Strat3, (sumDealsPayoff s1 s2 s3').2.2.le (sumDealsPayoff s1 s2 s3).2.2)

end Games.KuhnPoker3
