module

public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace CommittedCoup.ThreeSeatHistory

/-! Arithmetic certificates for the two within-deal examples.
The note derives the information sets and continuation payoffs from Coup. -/

inductive Tell | nervous | steady

def likelihood (rate : ℚ) : Tell → ℚ
  | .nervous => rate
  | .steady => 1 - rate

def pairAt (rate : ℚ) (first last : Tell) : ℚ :=
  likelihood rate first * likelihood rate last

/-- Average after taking the product: the load is chosen only once. -/
def falsePair (first last : Tell) : ℚ :=
  (pairAt (3/10) first last + pairAt (9/10) first last)/2

def truePair := pairAt (3/8)

/-- Unordered pairs from a pool of labelled physical cards. -/
def pairs (n : ℕ) := n * (n-1) / 2

def openingBluff (ownDukes : ℕ) (first last : Tell) : ℚ :=
  let noDuke : ℚ := pairs (10 + ownDukes)
  let bluff := noDuke * falsePair first last
  bluff / (bluff + ((pairs 13 : ℚ) - noDuke) * truePair first last)

theorem private_hand_disagreement :
    openingBluff 0 .steady .nervous = 48/103 ∧
    openingBluff 1 .steady .nervous = 176/291 ∧
    (48/103 : ℚ) < 1/2 ∧ (1/2 : ℚ) < 176/291 := by
  norm_num [openingBluff, pairs, truePair, falsePair, pairAt, likelihood]

theorem opening_two_nervous :
    openingBluff 0 .nervous .nervous = 48/59 ∧
    (1/2 : ℚ) < 48/59 ∧ 1/2 < openingBluff 1 .nervous .nervous ∧
    1/2 < openingBluff 2 .nervous .nervous := by
  norm_num [openingBluff, pairs, truePair, falsePair, pairAt, likelihood]

/-- Strict posterior majority for a bluff when B has passed, hence holds
no Duke, and C knows their own two cards. -/
def majorityAfterPass (ownDukes : ℕ) : Prop :=
  let noDuke : ℚ := pairs (8 + ownDukes)
  ((pairs 11 : ℚ) - noDuke) * truePair .steady .nervous <
    noDuke * falsePair .steady .nervous

theorem second_observer_policy :
    ¬ majorityAfterPass 0 ∧ majorityAfterPass 1 ∧ majorityAfterPass 2 := by
  norm_num [majorityAfterPass, pairs, truePair, falsePair, pairAt, likelihood]

/-- Falling-factorial ratio for four non-Dukes in the rivals' four slots. -/
theorem bluff_survives_both :
    (10*9*8*7 : ℚ)/(13*12*11*10) = 42/143 ∧ (42/143 : ℚ) < (15/26)^2 := by
  norm_num

/-- Joint unnormalized masses ordered by the claimant's and bystander's cards. -/
structure Mass where
  dd : ℚ
  ds : ℚ
  sd : ℚ
  ss : ℚ

def Mass.total (m : Mass) := m.dd + m.ds + m.sd + m.ss
def Mass.challenge (m : Mass) := m.sd + m.ss
def Mass.pass (m : Mass) := m.dd + m.sd

theorem deciding_worlds (m : Mass) : m.challenge - m.pass = m.ss - m.dd := by
  unfold Mass.challenge Mass.pass
  ring

/-- Ordered draws without replacement from three Dukes and two Assassins,
weighted by the two likelihoods of the observed history. -/
def worlds (t f : ℚ) : Mass :=
  ⟨3*2*t, 3*2*t, 2*3*f, 2*1*f⟩

def winPair (m : Mass) : ℚ × ℚ :=
  (m.challenge / m.total, m.pass / m.total)

def observed (first last : Tell) :=
  worlds (truePair first last) (falsePair first last)

theorem same_current_tell :
    winPair (observed .steady .nervous) = (32/107, 123/214) ∧
    winPair (observed .nervous .nervous) = (32/47, 63/94) ∧
    (32/107 : ℚ) < 123/214 ∧ (63/94 : ℚ) < 32/47 := by
  norm_num [winPair, observed, worlds, truePair, falsePair, pairAt, likelihood,
    Mass.challenge, Mass.pass, Mass.total, Prod.ext_iff]

theorem fresh_load_comparison :
    winPair (worlds (truePair .nervous .nervous) (pairAt (3/5) .nervous .nervous)) =
      (128/203, 267/406) ∧ (128/203 : ℚ) < 267/406 := by
  norm_num [winPair, worlds, truePair, pairAt, likelihood,
    Mass.challenge, Mass.pass, Mass.total, Prod.ext_iff]

/-- Extra joint win mass when B is allowed to switch from pass on this history,
before normalizing by the twenty equally weighted ordered role draws. -/
def gainOverPass (first last : Tell) : ℚ :=
  let m := observed first last
  max 0 (m.challenge - m.pass) / 20

theorem single_deal_memory_gain :
    winPair (worlds (3/8) (3/5)) = (16/31, 39/62) ∧
    (worlds (3/8) (3/5)).challenge < (worlds (3/8) (3/5)).pass ∧
    (worlds (5/8) (2/5)).challenge < (worlds (5/8) (2/5)).pass ∧
    gainOverPass .nervous .nervous + gainOverPass .nervous .steady +
      gainOverPass .steady .nervous + gainOverPass .steady .steady = 9/3200 := by
  norm_num [gainOverPass, winPair, observed, worlds, truePair, falsePair,
    pairAt, likelihood, Mass.challenge, Mass.pass, Mass.total, Prod.ext_iff]

/-- For two equiprobable rates, persistence shifts the unnormalized margin on
two nervous tells by twice the variance. -/
theorem persistence_margin (a low high : ℚ) :
    let margin := fun f => (worlds (a*a) f).challenge - (worlds (a*a) f).pass
    margin ((low^2+high^2)/2) - margin (((low+high)/2)^2) = (high-low)^2/2 := by
  dsimp [worlds, Mass.challenge, Mass.pass]
  ring

end CommittedCoup.ThreeSeatHistory
