/-
# Coup!: Official Rules, Symmetries & Court Deck Combinatorics

This module formalizes the official rules and finite combinatorics of **Coup!**
(the classic imperfect-information bluffing and deduction game by Rikki Tahta):

1. **Roles & Court Deck (`Role`, `copiesPerRole`, `deckSize`):**
   5 distinct character roles (`duke`, `assassin`, `captain`, `ambassador`, `contessa`),
   3 identical copies of each role → **15-card Court Deck**.
2. **Actions, Costs, Counteractions & Legality (`Action`, `requiredRole`, `blockingRoles`, `isLegalAction`):**
   - General (unchallengeable): `income` (+1), `foreignAid` (+2, blockable by Duke), `coup` (-7, unblockable, mandatory at ≥ 10 coins).
   - Character (challengeable): `tax` (Duke, +3), `assassinate` (Assassin, -3, blockable by Contessa),
     `steal` (Captain, +2 from target, blockable by Captain/Ambassador), `exchange` (Ambassador).
3. **Symmetry Group of Coup!:**
   - Identical copies of each role yield the deck permutation group `(S_3)^5` of order
     `6^5 = 7,776` (quotiented by representing hands as role multisets / unordered pairs).
   - Seat symmetry in `n`-player Coup is `S_n` (order `n!`; `Z2` in 2-player Coup).
4. **Exact Starting-Hand & Draw Probabilities (Kernel-Verified):**
   - Total unordered 2-card deals from the 15-card deck: `C(15, 2) = 105`.
   - Distinct unordered 2-card hands modulo `(S_3)^5`: `15` (5 pairs + 10 mixed hands).
   - Exact probability of holding at least one copy of a given role (e.g. Duke or Contessa)
     in a 2-card starting hand: `39 / 105 = 13 / 35` (`≈ 37.14%`).
   - Exact probability of holding a given role when down to 1 hidden card: `3 / 15 = 1 / 5` (`20%`).
-/

namespace Games.Coup

/-! ### Characters & Actions -/

/-- The 5 character roles in standard Coup!. -/
inductive Role where
  | duke
  | assassin
  | captain
  | ambassador
  | contessa
  deriving DecidableEq, Repr, BEq

/-- All 5 roles in canonical order. -/
def Role.all : List Role := [.duke, .assassin, .captain, .ambassador, .contessa]

/-- Copies of each role in the standard Court Deck. -/
def copiesPerRole : Nat := 3

/-- Total number of cards in the standard Court Deck (`5 × 3 = 15`). -/
def deckSize : Nat := Role.all.length * copiesPerRole

theorem deckSize_eq : deckSize = 15 := rfl

/-- The 7 actions available on a player's turn in standard Coup!. -/
inductive Action where
  | income
  | foreignAid
  | coup
  | tax
  | assassinate
  | steal
  | exchange
  deriving DecidableEq, Repr, BEq

def Action.all : List Action :=
  [.income, .foreignAid, .coup, .tax, .assassinate, .steal, .exchange]

/-- The role claimed by an action (`none` for general actions that cannot be challenged). -/
def Action.requiredRole : Action → Option Role
  | .income => none
  | .foreignAid => none
  | .coup => none
  | .tax => some .duke
  | .assassinate => some .assassin
  | .steal => some .captain
  | .exchange => some .ambassador

/-- The roles that may legally counteract (block) an action. -/
def Action.blockingRoles : Action → List Role
  | .income => []
  | .foreignAid => [.duke]
  | .coup => []
  | .tax => []
  | .assassinate => [.contessa]
  | .steal => [.captain, .ambassador]
  | .exchange => []

/-- Upfront coin cost to declare an action. -/
def Action.coinCost : Action → Nat
  | .coup => 7
  | .assassinate => 3
  | _ => 0

/-- Mandatory Coup threshold: a player starting their turn with `≥ 10` coins MUST Coup. -/
def mandatoryCoupCoins : Nat := 10

/-- Whether a player with `coins` coins may legally declare `a`. -/
def isLegalAction (coins : Nat) (a : Action) : Bool :=
  if coins ≥ mandatoryCoupCoins then
    a == .coup
  else
    coins ≥ a.coinCost

/-! ### Core Rule Invariants -/

/-- At 10 or more coins, `Action.coup` is the ONLY legal action. -/
theorem must_coup_at_ten {coins : Nat} (h : coins ≥ 10) (a : Action) :
    isLegalAction coins a = true ↔ a = .coup := by
  unfold isLegalAction mandatoryCoupCoins
  simp only [h, ↓reduceIte]
  cases a <;> decide

/-- `income` and `coup` can neither be challenged nor blocked. -/
theorem income_and_coup_unstoppable :
    Action.income.requiredRole = none ∧ Action.income.blockingRoles = [] ∧
    Action.coup.requiredRole = none ∧ Action.coup.blockingRoles = [] := by
  decide

/-- Every action except `income`, `foreignAid`, and `coup` requires claiming a unique role. -/
theorem character_actions_challengeable (a : Action) :
    (a ≠ .income ∧ a ≠ .foreignAid ∧ a ≠ .coup) ↔ a.requiredRole.isSome = true := by
  cases a <;> decide

/-- `contessa` is purely defensive: no action claims `contessa`, yet she blocks `assassinate`. -/
theorem contessa_purely_defensive :
    (Action.all.all (fun a => a.requiredRole != some .contessa) = true) ∧
    (.contessa ∈ Action.assassinate.blockingRoles) :=
  ⟨by decide, by simp [Action.blockingRoles]⟩

/-! ### Deck Symmetry Group `(S_3)^5` & Exact Starting-Hand Combinatorics -/

/-- Order of the card-copy permutation symmetry group `(S_3)^5` on the 15-card Court Deck.
Each of the 5 roles has `3! = 6` indistinguishable permutations, giving `6^5 = 7,776`. -/
def deckCopySymmetryOrder : Nat := (1 * 2 * 3) ^ Role.all.length

theorem deckCopySymmetryOrder_eq : deckCopySymmetryOrder = 7776 := rfl

/-- Standard 15-card Court Deck represented as 15 concrete card slots (`Fin 15 → Role`),
3 copies of each of the 5 roles. -/
def courtDeck (idx : Fin 15) : Role :=
  match idx.val / 3 with
  | 0 => .duke
  | 1 => .assassin
  | 2 => .captain
  | 3 => .ambassador
  | _ => .contessa

/-- Exact count of copies of `r` in the 15-card Court Deck. -/
def countInDeck (r : Role) : Nat :=
  (List.finRange 15).countP (fun i => courtDeck i == r)

theorem countInDeck_eq (r : Role) : countInDeck r = 3 := by
  cases r <;> decide

/-- All unordered 2-card deals `(i, j)` with `i < j` from the 15-card deck (`C(15, 2) = 105`). -/
def allTwoCardDeals : List (Fin 15 × Fin 15) :=
  (List.finRange 15).flatMap (fun i =>
    ((List.finRange 15).filter (fun j => i.val < j.val)).map (fun j => (i, j)))

/-- Total number of unordered 2-card deals from the 15-card Court Deck is `C(15, 2) = 105`. -/
theorem total_two_card_deals : allTwoCardDeals.length = 105 := by
  decide

/-- Number of 2-card deals containing at least one copy of role `r`. -/
def dealsWithRole (r : Role) : Nat :=
  allTwoCardDeals.countP (fun (i, j) => courtDeck i == r || courtDeck j == r)

/-- Exact count: `39` out of `105` starting 2-card hands contain at least one copy of any fixed role `r`
(giving exact probability `39 / 105 = 13 / 35 ≈ 37.14%`). -/
theorem dealsWithRole_eq (r : Role) : dealsWithRole r = 39 := by
  cases r <;> decide

/-- Exact reduced fraction identity: `39 / 105 = 13 / 35`. -/
theorem two_card_role_prob_reduced (r : Role) :
    dealsWithRole r * 35 = allTwoCardDeals.length * 13 := by
  rw [dealsWithRole_eq r, total_two_card_deals]

/-- Number of 2-card deals forming a pair of role `r` (e.g., double Duke) is `C(3, 2) = 3` out of `105`. -/
def dealsWithPair (r : Role) : Nat :=
  allTwoCardDeals.countP (fun (i, j) => courtDeck i == r && courtDeck j == r)

theorem dealsWithPair_eq (r : Role) : dealsWithPair r = 3 := by
  cases r <;> decide

/-- Number of distinct starting 2-card hand types modulo the deck symmetry `(S_3)^5`
is `5` pairs + `C(5, 2) = 10` mixed hands = `15` canonical hands. -/
def canonicalHandsCount : Nat :=
  (List.finRange 5).foldl (fun acc i => acc + (5 - i.val)) 0

theorem canonicalHandsCount_eq : canonicalHandsCount = 15 := rfl

/-- Single-card role probability in a fresh 15-card deck: `3 / 15 = 1 / 5` (`20%`). -/
theorem one_card_role_prob_reduced (r : Role) :
    countInDeck r * 5 = deckSize * 1 := by
  rw [countInDeck_eq r, deckSize_eq]

end Games.Coup
