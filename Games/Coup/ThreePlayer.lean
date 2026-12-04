/-
# Coup! — Three-Player 1-Influence Endgame Standoff (Multi-Player Extension)

Extends `Games.Coup` into **3-player game theory** using `GameTheory.MultiPlayerGame`:
- Three survivors each hold `1` influence and `7` coins (enough for an unblockable `Coup`).
- Each player `i ∈ {1, 2, 3}` chooses an action in `Fin 3`:
  - `0` (`attackLeft`): target player `(i + 1) mod 3`,
  - `1` (`attackRight`): target player `(i + 2) mod 3`,
  - `2` (`layLow`): hold fire and hope the other two eliminate each other.
- Any targeted player is eliminated (`0` share); surviving players split the win pot of `6`
  equally (`+6` for sole survivor, `+3` each for 2 survivors, `+2` each if 0 or 3 survive),
  shifted by `-2` so the game is **exact zero-sum** (`payoff1 + payoff2 + payoff3 = 0`).

## Kernel-Verified Sanity Checks
- `coupStandoff3_zero_sum`: exact zero-sum conservation across all `3³ = 27` action profiles.
- `all_layLow_not_nash`: mutual truce `(layLow, layLow, layLow)` is *not* a Nash equilibrium
  (unilaterally attacking breaks the truce from `0` to `+1`).
-/

import GameTheory.MultiPlayerGame

namespace Games.Coup

open GameTheory

/-- Payoff to Player 1 (scaled by 6, zero-sum centered at `-2`) given whether
Players 1, 2, 3 survive the simultaneous targeting round. -/
def standoffShare (s1 s2 s3 : Bool) : Int :=
  let count := (if s1 then 1 else 0) + (if s2 then 1 else 0) + (if s3 then 1 else 0)
  match count with
  | 0 => 0
  | 1 => if s1 then 4 else -2
  | 2 => if s1 then 1 else -2
  | _ => 0

/-- Whether Player 1 survives given actions `a1, a2, a3 : Fin 3`
(`0 = attackLeft`, `1 = attackRight`, `2 = layLow`).
Player 2 attacks Player 1 via `attackRight (1)`; Player 3 attacks Player 1 via `attackLeft (0)`. -/
def survives1 (a2 a3 : Fin 3) : Bool :=
  a2.val != 1 && a3.val != 0

/-- Whether Player 2 survives (`a1 = 0` or `a3 = 1` hits Player 2). -/
def survives2 (a1 a3 : Fin 3) : Bool :=
  a1.val != 0 && a3.val != 1

/-- Whether Player 3 survives (`a1 = 1` or `a2 = 0` hits Player 3). -/
def survives3 (a1 a2 : Fin 3) : Bool :=
  a1.val != 1 && a2.val != 0

/-- The symmetric 3-player 1-influence **Coup! Standoff** normal-form game. -/
def coupStandoff3 : ThreePlayerGame 3 3 3 where
  payoff1 a1 a2 a3 := standoffShare (survives1 a2 a3) (survives2 a1 a3) (survives3 a1 a2)
  payoff2 a1 a2 a3 := standoffShare (survives2 a1 a3) (survives3 a1 a2) (survives1 a2 a3)
  payoff3 a1 a2 a3 := standoffShare (survives3 a1 a2) (survives1 a2 a3) (survives2 a1 a3)

/-- Exact zero-sum conservation across all 27 action profiles of 3-player Coup! Standoff. -/
theorem coupStandoff3_zero_sum : coupStandoff3.IsZeroSum := by
  intro ⟨a1, h1⟩ ⟨a2, h2⟩ ⟨a3, h3⟩
  have hcheck : ∀ x y z : Fin 3,
      coupStandoff3.payoff1 x y z + coupStandoff3.payoff2 x y z + coupStandoff3.payoff3 x y z = 0 := by
    decide
  exact hcheck ⟨a1, h1⟩ ⟨a2, h2⟩ ⟨a3, h3⟩

/-- Mutual truce `(layLow, layLow, layLow)` is *not* a Nash equilibrium: Player 1
strictly gains (`0 → +1`) by unilaterally attacking Player 2 (`attackLeft`). -/
theorem all_layLow_not_nash :
    ¬ coupStandoff3.IsNashEquilibrium
      (MixedStrat.pure ⟨2, by omega⟩)
      (MixedStrat.pure ⟨2, by omega⟩)
      (MixedStrat.pure ⟨2, by omega⟩) := by
  intro ⟨h1, _, _⟩
  have hdev := h1 ⟨0, by omega⟩
  have hbad : ¬ ((MixedStrat.pure (n := 3) ⟨2, by omega⟩).denom *
      coupStandoff3.purePayoff1 ⟨0, by omega⟩
        (MixedStrat.pure ⟨2, by omega⟩) (MixedStrat.pure ⟨2, by omega⟩) ≤
      rawExpected3 coupStandoff3.payoff1
        (JointStrat3.product (MixedStrat.pure ⟨2, by omega⟩)
          (MixedStrat.pure ⟨2, by omega⟩) (MixedStrat.pure ⟨2, by omega⟩))) := by
    decide
  exact hbad hdev

end Games.Coup
