/-
# Problem `Wythoff/BeattyCharacterization`

Metadata, references and status: `catalog/Wythoff/BeattyCharacterization.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.Wythoff.BeattyCharacterization.statement` (see `CONTRIBUTING.md`).
-/

import Games.Wythoff.Rules

namespace Problems.Wythoff.BeattyCharacterization

open GameTheory Games.Wythoff

/-- Pure-`Nat` golden-ratio Beatty characterization of Wythoff's losing (P-)positions:
with `x = min a b` and `k = max a b - x`, `x = ⌊k · (1 + √5) / 2⌋` holds iff
`k ≤ x` and `(2x - k)² ≤ 5k² < (2x - k + 2)²`. -/
def IsWythoffCold (a b : Nat) : Prop :=
  let x := min a b
  let k := max a b - x
  k ≤ x ∧ (2 * x - k) ^ 2 ≤ 5 * k ^ 2 ∧ 5 * k ^ 2 < (2 * x - k + 2) ^ 2

/-- Wythoff's Theorem (1907): the second player wins Wythoff's Nim from heaps `(a, b)`
iff `(a, b)` is a golden-ratio Beatty pair `(⌊k·φ⌋, ⌊k·φ²⌋)` (up to order). -/
def statement : Prop :=
  ∀ a b : Nat, (game a b).SecondPlayerWins ↔ IsWythoffCold a b

end Problems.Wythoff.BeattyCharacterization
