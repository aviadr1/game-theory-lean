/-
# Three-Player Normal-Form Games, Nash Equilibria & Aumann Correlated Equilibria

Unlike 2-player zero-sum games (where Nash equilibria are interchangeable and have a
unique minimax value), **3-player games** exhibit non-interchangeable equilibria,
implicit coalitions, and strictly larger sets of **Aumann Correlated Equilibria**.

This module extends `GameTheory.ZeroSumGame` with exact integer-scaled rational
primitives for 3-player finite normal-form games:
- `ThreePlayerGame m1 m2 m3`: integer-scaled payoffs for Players 1, 2, 3.
- `JointStrat3 m1 m2 m3`: exact rational joint distributions over `Fin m1 × Fin m2 × Fin m3`,
  including independent product profiles `JointStrat3.product`.
- `IsCorrelatedEquilibrium3`: Aumann's exact incentive-compatibility constraints.
- `IsNashEquilibrium3`: 3-player mixed-strategy Nash equilibrium (no unilateral pure deviation).
- `zero_sum_rawPayoff_sum`: conservation of expected payoffs in 3-player zero-sum games.
- `checkCorrelatedEq3` / `correlatedEq3_of_check` and `checkNash3` / `nash3_of_check`:
  kernel-checkable exact certificate verifiers (`by decide`).
-/

import GameTheory.ZeroSumGame

namespace GameTheory

/-- A finite 3-player normal-form game with integer-scaled payoffs. -/
structure ThreePlayerGame (m1 m2 m3 : Nat) where
  payoff1 : Fin m1 → Fin m2 → Fin m3 → Int
  payoff2 : Fin m1 → Fin m2 → Fin m3 → Int
  payoff3 : Fin m1 → Fin m2 → Fin m3 → Int

/-- A 3-player game is zero-sum if the three payoffs sum to `0` at every action profile. -/
def ThreePlayerGame.IsZeroSum {m1 m2 m3 : Nat} (G : ThreePlayerGame m1 m2 m3) : Prop :=
  ∀ a b c, G.payoff1 a b c + G.payoff2 a b c + G.payoff3 a b c = 0

/-- An exact rational joint probability distribution over `Fin m1 × Fin m2 × Fin m3`. -/
structure JointStrat3 (m1 m2 m3 : Nat) where
  weight : Fin m1 → Fin m2 → Fin m3 → Int
  denom : Int
  denom_pos : 0 < denom
  nonneg : ∀ a b c, 0 ≤ weight a b c
  sum_eq : sumFin (fun a => sumFin (fun b => sumFin (fun c => weight a b c))) = denom

/-- Independent product of three mixed strategies as a `JointStrat3`. -/
def JointStrat3.product {m1 m2 m3 : Nat}
    (p1 : MixedStrat m1) (p2 : MixedStrat m2) (p3 : MixedStrat m3) : JointStrat3 m1 m2 m3 where
  weight a b c := p1.weights a * (p2.weights b * p3.weights c)
  denom := p1.denom * (p2.denom * p3.denom)
  denom_pos := Int.mul_pos p1.denom_pos (Int.mul_pos p2.denom_pos p3.denom_pos)
  nonneg a b c := Int.mul_nonneg (p1.nonneg a) (Int.mul_nonneg (p2.nonneg b) (p3.nonneg c))
  sum_eq := by
    have h1 : ∀ a b, sumFin (fun c => p1.weights a * (p2.weights b * p3.weights c)) =
        p1.weights a * (p2.weights b * p3.denom) := by
      intro a b
      rw [sumFin_mul_left, sumFin_mul_left, p3.sum_eq]
    have h2 : ∀ a, sumFin (fun b => sumFin (fun c => p1.weights a * (p2.weights b * p3.weights c))) =
        p1.weights a * (p2.denom * p3.denom) := by
      intro a
      rw [sumFin_congr (h1 a), sumFin_mul_left, sumFin_mul_right, p2.sum_eq]
    rw [sumFin_congr h2, sumFin_mul_right, p1.sum_eq]

/-- Scaled expected payoff for any payoff tensor `u` under joint distribution `σ`
(true expected payoff is `rawExpected u σ / σ.denom`). -/
def rawExpected3 {m1 m2 m3 : Nat}
    (u : Fin m1 → Fin m2 → Fin m3 → Int) (σ : JointStrat3 m1 m2 m3) : Int :=
  sumFin (fun a => sumFin (fun b => sumFin (fun c => σ.weight a b c * u a b c)))

/-- In any 3-player zero-sum game, expected payoffs under any joint distribution sum to `0`. -/
theorem ThreePlayerGame.zero_sum_rawExpected_sum {m1 m2 m3 : Nat}
    (G : ThreePlayerGame m1 m2 m3) (hZero : G.IsZeroSum) (σ : JointStrat3 m1 m2 m3) :
    rawExpected3 G.payoff1 σ + rawExpected3 G.payoff2 σ + rawExpected3 G.payoff3 σ = 0 := by
  unfold rawExpected3
  rw [← sumFin_add, ← sumFin_add]
  have hInner : ∀ a,
      sumFin (fun b => sumFin (fun c => σ.weight a b c * G.payoff1 a b c)) +
      sumFin (fun b => sumFin (fun c => σ.weight a b c * G.payoff2 a b c)) +
      sumFin (fun b => sumFin (fun c => σ.weight a b c * G.payoff3 a b c)) = 0 := by
    intro a
    rw [← sumFin_add, ← sumFin_add]
    have hB : ∀ b,
        sumFin (fun c => σ.weight a b c * G.payoff1 a b c) +
        sumFin (fun c => σ.weight a b c * G.payoff2 a b c) +
        sumFin (fun c => σ.weight a b c * G.payoff3 a b c) = 0 := by
      intro b
      rw [← sumFin_add, ← sumFin_add]
      have hC : ∀ c,
          σ.weight a b c * G.payoff1 a b c +
          σ.weight a b c * G.payoff2 a b c +
          σ.weight a b c * G.payoff3 a b c = 0 := by
        intro c
        rw [← Int.mul_add, ← Int.mul_add, hZero a b c, Int.mul_zero]
      rw [sumFin_congr hC, sumFin_zero]
    rw [sumFin_congr hB, sumFin_zero]
  rw [sumFin_congr hInner, sumFin_zero]

/-! ### Aumann Correlated Equilibrium -/

/-- Player 1's conditional gain from deviating `a ↦ a'` under joint distribution `σ` is `≤ 0`. -/
def ThreePlayerGame.ceCond1 {m1 m2 m3 : Nat}
    (G : ThreePlayerGame m1 m2 m3) (σ : JointStrat3 m1 m2 m3) (a a' : Fin m1) : Prop :=
  sumFin (fun b => sumFin (fun c => σ.weight a b c * G.payoff1 a' b c)) ≤
  sumFin (fun b => sumFin (fun c => σ.weight a b c * G.payoff1 a b c))

/-- Player 2's conditional gain from deviating `b ↦ b'` under joint distribution `σ` is `≤ 0`. -/
def ThreePlayerGame.ceCond2 {m1 m2 m3 : Nat}
    (G : ThreePlayerGame m1 m2 m3) (σ : JointStrat3 m1 m2 m3) (b b' : Fin m2) : Prop :=
  sumFin (fun a => sumFin (fun c => σ.weight a b c * G.payoff2 a b' c)) ≤
  sumFin (fun a => sumFin (fun c => σ.weight a b c * G.payoff2 a b c))

/-- Player 3's conditional gain from deviating `c ↦ c'` under joint distribution `σ` is `≤ 0`. -/
def ThreePlayerGame.ceCond3 {m1 m2 m3 : Nat}
    (G : ThreePlayerGame m1 m2 m3) (σ : JointStrat3 m1 m2 m3) (c c' : Fin m3) : Prop :=
  sumFin (fun a => sumFin (fun b => σ.weight a b c * G.payoff3 a b c')) ≤
  sumFin (fun a => sumFin (fun b => σ.weight a b c * G.payoff3 a b c))

/-- **Aumann Correlated Equilibrium** (3 players): given a mediator's recommended action,
no player has a profitable unilateral deviation. -/
def ThreePlayerGame.IsCorrelatedEquilibrium {m1 m2 m3 : Nat}
    (G : ThreePlayerGame m1 m2 m3) (σ : JointStrat3 m1 m2 m3) : Prop :=
  (∀ a a', G.ceCond1 σ a a') ∧
  (∀ b b', G.ceCond2 σ b b') ∧
  (∀ c c', G.ceCond3 σ c c')

/-- Decidable kernel certificate checker for a 3-player Correlated Equilibrium. -/
def ThreePlayerGame.checkCorrelatedEq {m1 m2 m3 : Nat}
    (G : ThreePlayerGame m1 m2 m3) (σ : JointStrat3 m1 m2 m3) : Bool :=
  allFin (fun a => allFin (fun a' =>
    decide (sumFin (fun b => sumFin (fun c => σ.weight a b c * G.payoff1 a' b c)) ≤
            sumFin (fun b => sumFin (fun c => σ.weight a b c * G.payoff1 a b c))))) &&
  allFin (fun b => allFin (fun b' =>
    decide (sumFin (fun a => sumFin (fun c => σ.weight a b c * G.payoff2 a b' c)) ≤
            sumFin (fun a => sumFin (fun c => σ.weight a b c * G.payoff2 a b c))))) &&
  allFin (fun c => allFin (fun c' =>
    decide (sumFin (fun a => sumFin (fun b => σ.weight a b c * G.payoff3 a b c')) ≤
            sumFin (fun a => sumFin (fun b => σ.weight a b c * G.payoff3 a b c)))))

theorem ThreePlayerGame.correlatedEq_of_check {m1 m2 m3 : Nat}
    (G : ThreePlayerGame m1 m2 m3) (σ : JointStrat3 m1 m2 m3)
    (h : G.checkCorrelatedEq σ = true) :
    G.IsCorrelatedEquilibrium σ := by
  unfold checkCorrelatedEq at h
  simp only [Bool.and_eq_true, allFin_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-! ### Three-Player Mixed-Strategy Nash Equilibrium -/

/-- Expected scaled payoff to Player 1 when playing pure action `a'` against `(p2, p3)`. -/
def ThreePlayerGame.purePayoff1 {m1 m2 m3 : Nat}
    (G : ThreePlayerGame m1 m2 m3) (a' : Fin m1) (p2 : MixedStrat m2) (p3 : MixedStrat m3) : Int :=
  sumFin (fun b => sumFin (fun c => (p2.weights b * p3.weights c) * G.payoff1 a' b c))

/-- Expected scaled payoff to Player 2 when playing pure action `b'` against `(p1, p3)`. -/
def ThreePlayerGame.purePayoff2 {m1 m2 m3 : Nat}
    (G : ThreePlayerGame m1 m2 m3) (p1 : MixedStrat m1) (b' : Fin m2) (p3 : MixedStrat m3) : Int :=
  sumFin (fun a => sumFin (fun c => (p1.weights a * p3.weights c) * G.payoff2 a b' c))

/-- Expected scaled payoff to Player 3 when playing pure action `c'` against `(p1, p2)`. -/
def ThreePlayerGame.purePayoff3 {m1 m2 m3 : Nat}
    (G : ThreePlayerGame m1 m2 m3) (p1 : MixedStrat m1) (p2 : MixedStrat m2) (c' : Fin m3) : Int :=
  sumFin (fun a => sumFin (fun b => (p1.weights a * p2.weights b) * G.payoff3 a b c'))

/-- **Three-Player Mixed-Strategy Nash Equilibrium**: no player can strictly improve
their expected payoff by deviating to any pure action (and hence any mixed strategy). -/
def ThreePlayerGame.IsNashEquilibrium {m1 m2 m3 : Nat}
    (G : ThreePlayerGame m1 m2 m3)
    (p1 : MixedStrat m1) (p2 : MixedStrat m2) (p3 : MixedStrat m3) : Prop :=
  (∀ a' : Fin m1,
    p1.denom * G.purePayoff1 a' p2 p3 ≤ rawExpected3 G.payoff1 (JointStrat3.product p1 p2 p3)) ∧
  (∀ b' : Fin m2,
    p2.denom * G.purePayoff2 p1 b' p3 ≤ rawExpected3 G.payoff2 (JointStrat3.product p1 p2 p3)) ∧
  (∀ c' : Fin m3,
    p3.denom * G.purePayoff3 p1 p2 c' ≤ rawExpected3 G.payoff3 (JointStrat3.product p1 p2 p3))

/-- Decidable kernel certificate checker for a 3-player Mixed-Strategy Nash Equilibrium. -/
def ThreePlayerGame.checkNash {m1 m2 m3 : Nat}
    (G : ThreePlayerGame m1 m2 m3)
    (p1 : MixedStrat m1) (p2 : MixedStrat m2) (p3 : MixedStrat m3) : Bool :=
  let σ := JointStrat3.product p1 p2 p3
  let v1 := rawExpected3 G.payoff1 σ
  let v2 := rawExpected3 G.payoff2 σ
  let v3 := rawExpected3 G.payoff3 σ
  allFin (fun a' => decide (p1.denom * G.purePayoff1 a' p2 p3 ≤ v1)) &&
  allFin (fun b' => decide (p2.denom * G.purePayoff2 p1 b' p3 ≤ v2)) &&
  allFin (fun c' => decide (p3.denom * G.purePayoff3 p1 p2 c' ≤ v3))

theorem ThreePlayerGame.nash_of_check {m1 m2 m3 : Nat}
    (G : ThreePlayerGame m1 m2 m3)
    (p1 : MixedStrat m1) (p2 : MixedStrat m2) (p3 : MixedStrat m3)
    (h : G.checkNash p1 p2 p3 = true) :
    G.IsNashEquilibrium p1 p2 p3 := by
  unfold checkNash at h
  simp only [Bool.and_eq_true, allFin_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

end GameTheory
