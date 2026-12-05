import Mathlib

open scoped Classical BigOperators

namespace ChallengeEnforcedProtocolDeterrence

noncomputable section

def dealProb (n D k : ℕ) (x : Fin n → Bool) : ℝ :=
  let s := (Finset.univ.filter fun j : Fin n => x j = true).card
  if s ≤ k ∧ k - s ≤ D - n then
    (Nat.choose (D - n) (k - s) : ℝ) / (Nat.choose D k : ℝ)
  else
    0

def claimantPayoffSingle (n : ℕ) (δ : ℝ) (truthful : Bool) : ℝ :=
  if truthful then
    1 / ((n : ℝ) * ((n : ℝ) - 1)) + δ
  else
    -(1 / (n : ℝ))

def bystanderPayoffSingle (n : ℕ) (δ b : ℝ) (truthful isChallenger : Bool) : ℝ :=
  if truthful then
    if isChallenger then
      -(1 / (n : ℝ))
    else
      1 / ((n : ℝ) * ((n : ℝ) - 1)) - δ / ((n : ℝ) - 2)
  else
    if isChallenger then
      1 / ((n : ℝ) * ((n : ℝ) - 1)) + b
    else
      1 / ((n : ℝ) * ((n : ℝ) - 1)) - b / ((n : ℝ) - 2)

def subsetChallengeProb {m : ℕ} (q : Fin m → Bool → ℝ)
    (xb : Fin m → Bool) (C : Finset (Fin m)) : ℝ :=
  ∏ j : Fin m, if j ∈ C then q j (xb j) else 1 - q j (xb j)

def simClaimantPayoffGivenDeal (n : ℕ) (δ : ℝ)
    (q : Fin (n - 1) → Bool → ℝ) (x0 : Bool) (xb : Fin (n - 1) → Bool) : ℝ :=
  ∑ C : Finset (Fin (n - 1)),
    subsetChallengeProb q xb C *
      if C = ∅ then δ else claimantPayoffSingle n δ x0

def simBystanderPayoffGivenDeal (n : ℕ) (δ b : ℝ)
    (q : Fin (n - 1) → Bool → ℝ) (i : Fin (n - 1))
    (x0 : Bool) (xb : Fin (n - 1) → Bool) : ℝ :=
  ∑ C : Finset (Fin (n - 1)),
    subsetChallengeProb q xb C *
      if C = ∅ then
        -(δ / ((n : ℝ) - 1))
      else
        (∑ j ∈ C, bystanderPayoffSingle n δ b x0 (decide (j = i))) / (C.card : ℝ)

def bysSlice {n : ℕ} (hn : 3 ≤ n) (x : Fin n → Bool) : Fin (n - 1) → Bool :=
  fun j => x ⟨j.1 + 1, by have hj := j.2; omega⟩

def claimProb (β : ℝ) (x0 : Bool) : ℝ :=
  if x0 then 1 else β

def simClaimantPayoff (n D k : ℕ) (hn : 3 ≤ n) (δ : ℝ)
    (β : ℝ) (q : Fin (n - 1) → Bool → ℝ) : ℝ :=
  ∑ x : Fin n → Bool,
    dealProb n D k x * claimProb β (x ⟨0, by omega⟩) *
      simClaimantPayoffGivenDeal n δ q (x ⟨0, by omega⟩) (bysSlice hn x)

def simBystanderPayoff (n D k : ℕ) (hn : 3 ≤ n) (δ b : ℝ)
    (β : ℝ) (q : Fin (n - 1) → Bool → ℝ) (i : Fin (n - 1)) : ℝ :=
  ∑ x : Fin n → Bool,
    dealProb n D k x * claimProb β (x ⟨0, by omega⟩) *
      simBystanderPayoffGivenDeal n δ b q i (x ⟨0, by omega⟩) (bysSlice hn x)

def IsSymSimBNE (n D k : ℕ) (hn : 3 ≤ n) (δ b : ℝ)
    (β : ℝ) (q : Bool → ℝ) : Prop :=
  0 ≤ β ∧ β ≤ 1 ∧
  (∀ t : Bool, 0 ≤ q t ∧ q t ≤ 1) ∧
  (∀ β' : ℝ, 0 ≤ β' → β' ≤ 1 →
    simClaimantPayoff n D k hn δ β' (fun _ => q) ≤
      simClaimantPayoff n D k hn δ β (fun _ => q)) ∧
  (∀ q' : Bool → ℝ, (∀ t, 0 ≤ q' t ∧ q' t ≤ 1) →
    simBystanderPayoff n D k hn δ b β
      (fun j => if j.1 = 0 then q' else q) ⟨0, by omega⟩ ≤
      simBystanderPayoff n D k hn δ b β (fun _ => q) ⟨0, by omega⟩)

def passBeforeProb {m : ℕ} (q : Fin m → Bool → ℝ)
    (xb : Fin m → Bool) (j : Fin m) : ℝ :=
  ∏ l ∈ Finset.univ.filter fun l : Fin m => l.1 < j.1, (1 - q l (xb l))

def allPassProb {m : ℕ} (q : Fin m → Bool → ℝ) (xb : Fin m → Bool) : ℝ :=
  ∏ l : Fin m, (1 - q l (xb l))

def seqClaimantPayoffGivenDeal (n : ℕ) (δ : ℝ)
    (q : Fin (n - 1) → Bool → ℝ) (x0 : Bool) (xb : Fin (n - 1) → Bool) : ℝ :=
  allPassProb q xb * δ +
    (1 - allPassProb q xb) * claimantPayoffSingle n δ x0

def seqClaimantPayoff (n D k : ℕ) (hn : 3 ≤ n) (δ : ℝ)
    (β : ℝ) (q : Fin (n - 1) → Bool → ℝ) : ℝ :=
  ∑ x : Fin n → Bool,
    dealProb n D k x * claimProb β (x ⟨0, by omega⟩) *
      seqClaimantPayoffGivenDeal n δ q (x ⟨0, by omega⟩) (bysSlice hn x)

def seqBystanderContinuation (n : ℕ) (δ b : ℝ)
    (q : Fin (n - 1) → Bool → ℝ) (i : Fin (n - 1))
    (x0 : Bool) (xb : Fin (n - 1) → Bool) (p : ℝ) : ℝ :=
  p * bystanderPayoffSingle n δ b x0 true +
  (1 - p) * (
    (∑ j ∈ Finset.univ.filter fun j : Fin (n - 1) => i.1 < j.1,
      (∏ l ∈ Finset.univ.filter fun l : Fin (n - 1) => i.1 < l.1 ∧ l.1 < j.1,
        (1 - q l (xb l))) *
      q j (xb j) *
      bystanderPayoffSingle n δ b x0 false) +
    (∏ l ∈ Finset.univ.filter fun l : Fin (n - 1) => i.1 < l.1,
      (1 - q l (xb l))) *
      (-(δ / ((n : ℝ) - 1)))
  )

def seqReachWeight (n D k : ℕ) (hn : 3 ≤ n) (β : ℝ)
    (q : Fin (n - 1) → Bool → ℝ) (i : Fin (n - 1)) (t : Bool)
    (x : Fin n → Bool) : ℝ :=
  if bysSlice hn x i = t then
    dealProb n D k x * claimProb β (x ⟨0, by omega⟩) *
      passBeforeProb q (bysSlice hn x) i
  else
    0

def IsSeqPBE (n D k : ℕ) (hn : 3 ≤ n) (δ b : ℝ)
    (β : ℝ) (q : Fin (n - 1) → Bool → ℝ) : Prop :=
  0 ≤ β ∧ β ≤ 1 ∧
  (∀ i t, 0 ≤ q i t ∧ q i t ≤ 1) ∧
  (∀ β' : ℝ, 0 ≤ β' → β' ≤ 1 →
    seqClaimantPayoff n D k hn δ β' q ≤ seqClaimantPayoff n D k hn δ β q) ∧
  ∃ μ : Fin (n - 1) → Bool → (Fin n → Bool) → ℝ,
    (∀ i t, (∀ x, 0 ≤ μ i t x) ∧ (∑ x, μ i t x) = 1 ∧
      (∀ x, bysSlice hn x i ≠ t → μ i t x = 0)) ∧
    (∀ i t,
      let Z := ∑ x : Fin n → Bool, seqReachWeight n D k hn β q i t x
      0 < Z → ∀ x, μ i t x = seqReachWeight n D k hn β q i t x / Z) ∧
    (∀ i t p, 0 ≤ p → p ≤ 1 →
      (∑ x : Fin n → Bool,
        μ i t x * seqBystanderContinuation n δ b q i (x ⟨0, by omega⟩) (bysSlice hn x) p) ≤
      (∑ x : Fin n → Bool,
        μ i t x * seqBystanderContinuation n δ b q i (x ⟨0, by omega⟩) (bysSlice hn x) (q i t)))

end

end ChallengeEnforcedProtocolDeterrence

open ChallengeEnforcedProtocolDeterrence

theorem main :
    ∀ (n D k : ℕ) (hn : 3 ≤ n),
      n ≤ D → 2 ≤ k → k ≤ D - 1 →
    ∀ (δ b : ℝ),
      0 < δ → δ < 1 / ((n : ℝ) * ((n : ℝ) - 1)) → 0 ≤ b →
      sInf { β : ℝ | ∃ q, IsSeqPBE n D k hn δ b β q } ≤
        sInf { β : ℝ | ∃ q, IsSymSimBNE n D k hn δ b β q } := by
  sorry
