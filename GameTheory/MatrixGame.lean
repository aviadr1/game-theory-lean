/-
# Finite two-player zero-sum games in normal form (mixed strategies)

The smallest setting for imperfect information: both players choose
simultaneously, so each must randomize. This is where bluffing first becomes
*mathematically necessary* (no pure strategy is safe).

To stay dependency-free (no Mathlib, no `ℚ`), a mixed strategy is a vector of
natural-number **weights**; the probability of action `i` is `w i / total w`.
All inequalities between expected payoffs are stated after clearing denominators,
so every statement here is a statement about integers.

New statements should use `GameTheory/ZeroSumGame.lean`, whose Nash-equilibrium
certificates (`checkNash`, `checkNoPureNash`) are proved sound. This module is kept
because accepted problem statements use it.
-/

import GameTheory.ZeroSumGame

namespace GameTheory

/-- A mixed strategy over `n` actions, as unnormalized non-negative weights. -/
abbrev Mixed (n : Nat) := Fin n → Nat

namespace Mixed

/-- Sum of the weights (the common denominator of all probabilities). -/
def total {n : Nat} (w : Mixed n) : Nat := ((List.finRange n).map w).sum

/-- A mixed strategy is valid if it puts positive weight somewhere. -/
def Valid {n : Nat} (w : Mixed n) : Prop := 0 < w.total

/-- The uniform strategy. -/
def uniform (n : Nat) : Mixed n := fun _ => 1

/-- The pure strategy that always plays `i`. -/
def pure {n : Nat} (i : Fin n) : Mixed n := fun j => if j = i then 1 else 0

end Mixed

namespace MatrixGame

variable {rows cols : Nat} (M : MatrixGame rows cols)

/-- `Σᵢ Σⱼ x i * y j * payoff i j`: the row player's expected payoff, scaled by
`x.total * y.total`. -/
def score (x : Mixed rows) (y : Mixed cols) : Int :=
  ((List.finRange rows).map fun i =>
    ((List.finRange cols).map fun j =>
      (x i : Int) * (y j : Int) * M.payoff i j).sum).sum

/-- `(x, y)` is a Nash equilibrium: neither player gains by switching to any pure
strategy (which, by linearity, covers all mixed deviations). Inequalities are
cross-multiplied, e.g. `score (pure i) y / y.total ≤ score x y / (x.total * y.total)`. -/
def IsEquilibrium (x : Mixed rows) (y : Mixed cols) : Prop :=
  x.Valid ∧ y.Valid ∧
  (∀ i, M.score (Mixed.pure i) y * x.total ≤ M.score x y) ∧
  (∀ j, M.score x (Mixed.pure j) * y.total ≥ M.score x y)

/-- The value of the game is `num / den` (with `den > 0`): some equilibrium
gives the row player exactly that expected payoff. -/
def ValueIs (num : Int) (den : Nat) : Prop :=
  0 < den ∧ ∃ x y, M.IsEquilibrium x y ∧
    M.score x y * den = num * (x.total * y.total : Nat)

instance {x : Mixed rows} {y : Mixed cols} : Decidable (M.IsEquilibrium x y) := by
  unfold IsEquilibrium Mixed.Valid; exact inferInstance

end MatrixGame

end GameTheory
