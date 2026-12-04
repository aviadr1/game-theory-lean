import Games.Coup.Rules

namespace Games.Coup.OpeningHands

/-- Candidate hands of a named opponent after the observer sees two physical cards. -/
def opponentDeals (mine₁ mine₂ : Fin 15) : List (Fin 15 × Fin 15) :=
  allTwoCardDeals.filter fun (i, j) =>
    i != mine₁ && i != mine₂ && j != mine₁ && j != mine₂

/-- Condition on seeing a particular Duke and Assassin. Identical copies have the same role. -/
theorem duke_given_duke_assassin :
    courtDeck 0 = .duke ∧ courtDeck 3 = .assassin ∧
    (opponentDeals 0 3).length = 78 ∧
    (opponentDeals 0 3).countP (fun (i, j) => courtDeck i == .duke || courtDeck j == .duke) = 23 := by
  decide

/-- Count the named target's hands that contain no role able to block this action. -/
def handsWithoutBlock (mine₁ mine₂ : Fin 15) (action : Action) : Nat :=
  let canBlock := fun i => action.blockingRoles.contains (courtDeck i)
  (opponentDeals mine₁ mine₂).countP fun (i, j) => !(canBlock i || canBlock j)

/-- Opening-deal snapshots for the two candidate hands, before any replacement or exchange. -/
theorem captain_and_assassin_block_counts :
    courtDeck 6 = .captain ∧ (opponentDeals 0 6).length = 78 ∧
    handsWithoutBlock 0 6 .steal = 28 ∧ handsWithoutBlock 0 3 .assassinate = 45 := by
  decide

/-- Contributor challenge. For any two distinct cards held by the observer, a target
    lacks a blocker exactly when both cards come from the remaining nonblocking cards.
    Counting their two orders avoids division. See the worked instances above. -/
def BlockCountFormula : Prop :=
  ∀ (a b : Fin 15), a ≠ b → ∀ action : Action,
    let remaining := (List.finRange 15).countP fun i =>
      i != a && i != b && !action.blockingRoles.contains (courtDeck i)
    2 * handsWithoutBlock a b action = remaining * (remaining - 1)

/-- The assassination line also handles Assassin–Captain, which can attack and then
    steal when moving first. See the accompanying argument for all three seats. -/
def rivalHand (a b : Role) : Role × Role :=
  match a, b with
  | .duke, .duke | .captain, .captain
  | .assassin, .captain | .captain, .assassin => (.assassin, .ambassador)
  | _, _ => (.duke, .captain)

/-- The two pairs used in the honest counterplays always fit in the physical deck. -/
theorem counterdeal_fits_deck (a b r : Role) :
    let (x, y) := rivalHand a b
    [a, b, x, y, x, y].count r ≤ countInDeck r := by
  rw [countInDeck_eq]
  cases a <;> cases b <;> cases r <;> decide

end Games.Coup.OpeningHands
