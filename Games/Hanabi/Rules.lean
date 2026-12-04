/-
# Two-Player Hanabi (Decentralized Epistemic Coordination)

Formalizes standard **2-player Hanabi** (Antoine Bauza, 2010; Bard et al., *The
Hanabi Challenge*, AIJ 2020) — a cooperative imperfect-information Dec-POMDP
where players see their partner's hand but **not their own**:
- **Deck:** 5 suits (`white`, `yellow`, `green`, `blue`, `red`) × ranks `1..5`
  with standard multiplicities `[3, 2, 2, 2, 1]` per suit → **50 cards** (`standardDeck`).
- **Setup:** Each of the 2 players is dealt `5` cards; `8` clue tokens; `3` fuse
  (life) tokens; all 5 firework piles start at `0`.
- **Actions:**
  - `play idx`: play card at slot `idx` (scores `+1` if it equals `fireworks[suit] + 1`,
    reclaiming a clue token on a `5`; otherwise loses `1` fuse token).
  - `discard idx`: discard slot `idx` and gain `+1` clue token (up to `8`; illegal at `8`).
  - `clueSuit s` / `clueRank r`: spend `1` clue token to reveal all cards in the
    partner's hand matching suit `s` or rank `r` (must match at least one card).
- **Epistemic Information Constraint (`Obs`):** A `Policy` takes ONLY the active
  player's legal observation (`Obs`), which contains the partner's cards, public
  fireworks, discard pile, clue/fuse tokens, deck size, and complete public action
  and clue history — **never** the active player's own cards or unseen deck order!
- **Endgame:** Game ends immediately if fuses reach `0` (score `0`), fireworks reach
  `25`, or after each player takes one final turn once the deck becomes empty.
-/

namespace Games.Hanabi

/-- The 5 standard Hanabi firework suits. -/
inductive Suit where
  | white | yellow | green | blue | red
  deriving DecidableEq, Repr, BEq

def Suit.all : List Suit := [.white, .yellow, .green, .blue, .red]

def Suit.idx : Suit → Nat
  | .white => 0 | .yellow => 1 | .green => 2 | .blue => 3 | .red => 4

/-- A Hanabi card: suit and rank in `1..5`. -/
structure Card where
  suit : Suit
  rank : Nat
  deriving DecidableEq, Repr, BEq

/-- Standard 50-card Hanabi deck (ranks `1,1,1, 2,2, 3,3, 4,4, 5` in each of 5 suits). -/
def standardDeck : List Card :=
  Suit.all.flatMap fun s =>
    [1, 1, 1, 2, 2, 3, 3, 4, 4, 5].map fun r => { suit := s, rank := r }

theorem standardDeck_length : standardDeck.length = 50 := rfl

def maxClues : Nat := 8
def initFuses : Nat := 3
def handSize : Nat := 5
def maxScore : Nat := 25

/-- A player's legal action on their turn. -/
inductive Action where
  | play (slot : Fin 5)
  | discard (slot : Fin 5)
  | clueSuit (s : Suit)
  | clueRank (r : Nat)
  deriving DecidableEq, Repr, BEq

/-- Public record of one turn (stored in chronological history). -/
structure TurnRecord where
  actorIsP1 : Bool
  action : Action
  /-- For clues: the exact indices in the recipient's hand that matched. -/
  touchedSlots : List Nat
  /-- For plays/discards: the card that was publicly revealed. -/
  revealedCard : Option Card
  deriving DecidableEq, Repr, BEq

/-- The active player's legal epistemic observation (crucially excludes own cards
and the remaining unseen deck!). -/
structure Obs where
  isP1Turn : Bool
  partnerHand : List Card
  ownHandLen : Nat
  fireworks : List Nat
  discards : List Card
  clues : Nat
  fuses : Nat
  deckRemaining : Nat
  history : List TurnRecord

/-- Full hidden ground-truth state of a 2-player Hanabi game. -/
structure GameState where
  p1Turn : Bool
  hand1 : List Card
  hand2 : List Card
  deck : List Card
  fireworks : List Nat
  discards : List Card
  clues : Nat
  fuses : Nat
  /-- Countdown of remaining turns once the deck empties (`none` while deck nonempty). -/
  finalTurnsLeft : Option Nat
  history : List TurnRecord

/-- A cooperative 2-player deterministic policy mapping each player's private
observation to an action. -/
abbrev Policy := Obs → Action

/-- Extract the active player's legal observation from the hidden state. -/
def observe (st : GameState) : Obs where
  isP1Turn := st.p1Turn
  partnerHand := if st.p1Turn then st.hand2 else st.hand1
  ownHandLen := if st.p1Turn then st.hand1.length else st.hand2.length
  fireworks := st.fireworks
  discards := st.discards
  clues := st.clues
  fuses := st.fuses
  deckRemaining := st.deck.length
  history := st.history

/-- Total firework score (sum of top rank of all 5 piles, `0` if blown up). -/
def currentScore (st : GameState) : Nat :=
  if st.fuses == 0 then 0 else st.fireworks.sum

/-- Whether the game has terminated. -/
def isTerminal (st : GameState) : Bool :=
  st.fuses == 0 || st.fireworks.sum == maxScore || st.finalTurnsLeft == some 0

private def removeAt {α : Type} (xs : List α) (i : Nat) : List α :=
  (xs.take i) ++ (xs.drop (i + 1))

private def advanceEndgame (st : GameState) : Option Nat :=
  match st.finalTurnsLeft with
  | some k => some (k - 1)
  | none => if st.deck.isEmpty then some 2 else none

/-- Execute one turn under `policy`. Illegal actions (e.g. giving a clue with 0
tokens or touching 0 cards, discarding at 8 clues, or indexing past hand length)
cost 1 fuse token as a strict rule penalty. -/
def step (policy : Policy) (st : GameState) : GameState :=
  let act := policy (observe st)
  let ownHand := if st.p1Turn then st.hand1 else st.hand2
  let partnerHand := if st.p1Turn then st.hand2 else st.hand1
  let setOwn (h : List Card) (s : GameState) : GameState :=
    if st.p1Turn then { s with hand1 := h } else { s with hand2 := h }
  let drawReplacement (h : List Card) (d : List Card) : List Card × List Card :=
    match d with
    | [] => (h, [])
    | c :: rest => (h ++ [c], rest)
  let baseNext : GameState :=
    match act with
    | .play slot =>
      match ownHand[slot.val]? with
      | none => { st with fuses := st.fuses - 1 }
      | some c =>
        let (h', d') := drawReplacement (removeAt ownHand slot.val) st.deck
        let cur := st.fireworks.getD c.suit.idx 0
        let tr : TurnRecord := ⟨st.p1Turn, act, [], some c⟩
        if c.rank == cur + 1 then
          let fw' := st.fireworks.set c.suit.idx c.rank
          let cl' := if c.rank == 5 && st.clues < maxClues then st.clues + 1 else st.clues
          setOwn h' { st with deck := d', fireworks := fw', clues := cl',
                              history := st.history ++ [tr] }
        else
          setOwn h' { st with deck := d', discards := c :: st.discards,
                              fuses := st.fuses - 1, history := st.history ++ [tr] }
    | .discard slot =>
      if st.clues ≥ maxClues then
        { st with fuses := st.fuses - 1 }
      else
        match ownHand[slot.val]? with
        | none => { st with fuses := st.fuses - 1 }
        | some c =>
          let (h', d') := drawReplacement (removeAt ownHand slot.val) st.deck
          let tr : TurnRecord := ⟨st.p1Turn, act, [], some c⟩
          setOwn h' { st with deck := d', discards := c :: st.discards,
                              clues := st.clues + 1, history := st.history ++ [tr] }
    | .clueSuit s =>
      let touched := (List.range partnerHand.length).filter fun i =>
        (partnerHand[i]?).map (·.suit == s) == some true
      if st.clues == 0 || touched.isEmpty then
        { st with fuses := st.fuses - 1 }
      else
        let tr : TurnRecord := ⟨st.p1Turn, act, touched, none⟩
        { st with clues := st.clues - 1, history := st.history ++ [tr] }
    | .clueRank r =>
      let touched := (List.range partnerHand.length).filter fun i =>
        (partnerHand[i]?).map (·.rank == r) == some true
      if st.clues == 0 || touched.isEmpty then
        { st with fuses := st.fuses - 1 }
      else
        let tr : TurnRecord := ⟨st.p1Turn, act, touched, none⟩
        { st with clues := st.clues - 1, history := st.history ++ [tr] }
  { baseNext with
    p1Turn := !st.p1Turn
    finalTurnsLeft := advanceEndgame baseNext }

/-- Deal initial hands from a shuffled 50-card deck. -/
def initState (deck : List Card) : GameState where
  p1Turn := true
  hand1 := deck.take handSize
  hand2 := (deck.drop handSize).take handSize
  deck := deck.drop (2 * handSize)
  fireworks := List.replicate 5 0
  discards := []
  clues := maxClues
  fuses := initFuses
  finalTurnsLeft := none
  history := []

/-- Run a Hanabi game up to `fuel` turns (`fuel = 200` is strictly above the
maximum possible legal turns in 2-player 50-card Hanabi: 40 draws + 8 clues + 25 plays). -/
def runGame (policy : Policy) : Nat → GameState → GameState
  | 0, st => st
  | k + 1, st => if isTerminal st then st else runGame policy k (step policy st)

/-- Final score of `policy` on shuffled deck `deck`. -/
def scoreOnDeck (policy : Policy) (deck : List Card) : Nat :=
  currentScore (runGame policy 200 (initState deck))

/-- A permutation of the 50 card indices (`50!` equally likely deck shuffles). -/
def IsDeckPerm (p : List (Fin 50)) : Prop :=
  p.length = 50 ∧ p.Nodup

/-- The shuffled 50-card deck produced by index permutation `p`. -/
def permToDeck (p : List (Fin 50)) : List Card :=
  p.map fun i => standardDeck.getD i.val { suit := .white, rank := 1 }

/-- `policy` achieves expected score at least `num / den` (`den > 0`) uniformly across
all `50!` deck shuffles (existentially witnessing the complete duplicate-free list of
all `50!` permutations so the statement is non-vacuous). -/
def ExpectedScoreAtLeast (policy : Policy) (num den : Nat) : Prop :=
  0 < den ∧
  ∃ allPerms : List (List (Fin 50)),
    allPerms.Nodup ∧
    (∀ p, p ∈ allPerms ↔ IsDeckPerm p) ∧
    den * (allPerms.map fun p => scoreOnDeck policy (permToDeck p)).sum ≥
      num * allPerms.length

-- Sanity check: identity permutation yields 5-card hands and 40-card draw pile.
example : (initState (permToDeck (List.finRange 50))).hand1.length = 5 ∧
          (initState (permToDeck (List.finRange 50))).hand2.length = 5 ∧
          (initState (permToDeck (List.finRange 50))).deck.length = 40 := by decide

end Games.Hanabi
