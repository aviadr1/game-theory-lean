import Mathlib

open scoped Classical BigOperators

namespace ThirdPartyRetaliationSuppression

noncomputable section

def stage3Payoff {n : ℕ} (hn : 4 ≤ n) (c : ℝ) (A T : Finset (Fin n)) (i : Fin n) : ℝ :=
  let p1 : Fin n := ⟨1, by omega⟩
  if p1 ∈ A then
    let Afin := A \ T
    let share : ℝ := 1 / (Afin.card : ℝ)
    if i = p1 then share - (T.card : ℝ) * c
    else if i ∈ Afin then share
    else 0
  else
    if i ∈ A then 1 / (A.card : ℝ) else 0

def Stage3Outcome {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (c : ℝ)
    (A : Finset (Fin n)) (v : Fin n → ℝ) : Prop :=
  let p1 : Fin n := ⟨1, by omega⟩
  if p1 ∈ A then
    ∃ T : Finset (Fin n),
      T ⊆ A.erase p1 ∧
      T.card ≤ k ∧
      (∀ j : ℕ, j ≤ min k (A.card - 1) →
        1 / ((A.card - j : ℕ) : ℝ) - (j : ℝ) * c ≤
        1 / ((A.card - T.card : ℕ) : ℝ) - (T.card : ℝ) * c) ∧
      v = stage3Payoff hn c A T
  else
    v = stage3Payoff hn c A ∅

def shiftPayoff {n : ℕ} (i : Fin n) (cr : ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun q => if q = i then v q - cr else v q

def Stage2Outcome {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (c cr : ℝ) :
    ℕ → Finset (Fin n) → (Fin n → ℝ) → Prop
  | 0, A, v => Stage3Outcome hn k c A v
  | d + 1, A, v =>
    if hlt : n - (d + 1) < n then
      let idx : Fin n := ⟨n - (d + 1), hlt⟩
      if idx ∈ A then
        (Stage2Outcome hn k c cr d A v ∧
          ∀ t ∈ A.erase idx, ∃ w : Fin n → ℝ,
            Stage2Outcome hn k c cr d (A.erase t) w ∧
            w idx - cr ≤ v idx)
        ∨
        (∃ t ∈ A.erase idx, ∃ v0 : Fin n → ℝ,
          Stage2Outcome hn k c cr d (A.erase t) v0 ∧
          v = shiftPayoff idx cr v0 ∧
          (∃ wPass : Fin n → ℝ,
            Stage2Outcome hn k c cr d A wPass ∧
            wPass idx ≤ v idx) ∧
          (∀ t' ∈ A.erase idx, ∃ w : Fin n → ℝ,
            Stage2Outcome hn k c cr d (A.erase t') w ∧
            w idx - cr ≤ v idx))
      else
        Stage2Outcome hn k c cr d A v
    else
      Stage3Outcome hn k c A v

def PassSet (n : ℕ) : Finset (Fin n) := Finset.univ

def ChallengeSet {n : ℕ} (hn : 4 ≤ n) : Finset (Fin n) :=
  Finset.univ.erase ⟨0, by omega⟩

def UniversalSuppression (n k : ℕ) (hn : 4 ≤ n) : Prop :=
  let p1 : Fin n := ⟨1, by omega⟩
  ∃ c cr : ℝ, 0 < c ∧ 0 < cr ∧
    ∀ u v : Fin n → ℝ,
      Stage2Outcome hn k c cr (n - 2) (PassSet n) u →
      Stage2Outcome hn k c cr (n - 2) (ChallengeSet hn) v →
      v p1 < u p1

end

end ThirdPartyRetaliationSuppression

open ThirdPartyRetaliationSuppression

theorem main :
    ∀ (n k : ℕ) (hn : 6 ≤ n),
      1 ≤ k → k ≤ n - 2 →
      (UniversalSuppression n k (by omega) ↔ k ≠ n - 3) := by
  sorry
