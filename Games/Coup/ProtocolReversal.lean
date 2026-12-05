/-
# Coup!: Protocol Deterrence Reversal in 3-Player Hypergeometric Claim–Challenge Games

This module proves that neither simultaneous challenging (`Π_sim`) nor sequential
clockwise challenging (`Π_seq`) universally dominates the other in deterring bluffing
in the 3-player binary-evidence hypergeometric claim–challenge game `G(n = 3, D = 15, k = 3, δ, b = 0)`:

1. **Counterexample to universal sequential dominance (`high_delta_sim_beats_seq`):**
   At `δ = 21 / 145 ∈ (0, 1 / 6)`, there exists a symmetric simultaneous Bayesian Nash
   equilibrium with bluffing probability `β_sim = 23173 / 114816 ≈ 0.2018`, whereas
   *every* sequential Perfect Bayesian Equilibrium (in any linearly ordered field `R`,
   including `ℚ` and `ℝ`) has bluffing probability `β ≥ 1011 / 4576 ≈ 0.2209 > β_sim`.
   This strictly disproves the conjecture `β*_seq ≤ β*_sim`.

2. **Strict regime reversal (`low_delta_seq_beats_sim`):**
   At `δ = 51 / 1303 ∈ (0, 1 / 6)`, there exists a sequential Perfect Bayesian Equilibrium
   with bluffing probability `β_seq = 2453 / 8736 ≈ 0.2808`, whereas *every* symmetric
   simultaneous Bayesian Nash equilibrium has bluffing probability
   `β ≥ 84603 / 291200 ≈ 0.2905 > β_seq`.

3. **Combined theorem (`protocol_deterrence_reversal`):**
   Across valid parameters `δ ∈ (0, 1 / 6)` of `G(3, 15, 3, δ, 0)`, the ranking between
   `β*_sim` and `β*_seq` strictly reverses.

All results are proved over an arbitrary linearly ordered field `R` using only Lean 4 core
(zero `sorry`, zero extra axioms, zero Mathlib).
-/

namespace Games.Coup.ProtocolReversal

section OrderedFieldModel

variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
  [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

/-- Unnormalized hypergeometric joint weights for drawing `(X₀, X₁, X₂) ∈ {false, true}³`
without replacement from a deck of `D = 15` cards containing `k = 3` target cards.
The weights sum to `15 * 14 * 13 = 2730`. -/
def weight (x₀ x₁ x₂ : Bool) : R :=
  match x₀, x₁, x₂ with
  | false, false, false => 1320 -- 12 * 11 * 10
  | false, false, true  => 396  -- 12 * 11 * 3
  | false, true,  false => 396  -- 12 * 3 * 11
  | false, true,  true  => 72   -- 12 * 3 * 2
  | true,  false, false => 396  -- 3 * 12 * 11
  | true,  false, true  => 72   -- 3 * 12 * 2
  | true,  true,  false => 72   -- 3 * 2 * 12
  | true,  true,  true  => 6    -- 3 * 2 * 1

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem weight_sum :
    weight (R := R) false false false + weight false false true +
    weight false true false + weight false true true +
    weight true false false + weight true false true +
    weight true true false + weight true true true = 2730 := by
  unfold weight; grind

/-- Claimant `P₀`'s payoff when claiming with true card `x₀` and challenge indicator `anyChal`. -/
def claimantPayoff (δ : R) (x₀ anyChal : Bool) : R :=
  match anyChal, x₀ with
  | false, _     => δ
  | true,  false => -(1 : R) / 3
  | true,  true  => (1 : R) / 6 + δ

/-- Bystander `P₁`'s payoff under simultaneous challenging (`Π_sim`, uniform 50/50 tie-break
when both challenge), given claimant card `x₀` and challenge decisions `(c₁, c₂)` at `n = 3, b = 0`. -/
def bystander1PayoffSim (δ : R) (x₀ c₁ c₂ : Bool) : R :=
  match c₁, c₂, x₀ with
  | false, false, _     => -δ / 2
  | true,  false, false => (1 : R) / 6
  | true,  false, true  => -(1 : R) / 3
  | false, true,  false => (1 : R) / 6
  | false, true,  true  => (1 : R) / 6 - δ
  | true,  true,  false => (1 : R) / 6
  | true,  true,  true  => (-(1 : R) / 3 + ((1 : R) / 6 - δ)) / 2

/-- Bystander `P₁`'s payoff under sequential clockwise challenging (`Π_seq`, `P₁` moves first
and resolves the challenge whenever `c₁ = true`), at `n = 3, b = 0`. -/
def bystander1PayoffSeq (δ : R) (x₀ c₁ c₂ : Bool) : R :=
  match c₁, c₂, x₀ with
  | false, false, _     => -δ / 2
  | true,  _,     false => (1 : R) / 6
  | true,  _,     true  => -(1 : R) / 3
  | false, true,  false => (1 : R) / 6
  | false, true,  true  => (1 : R) / 6 - δ

/-- Bystander `P₂`'s payoff after observing that `P₁` passed in `Π_seq`, given claimant card `x₀`
and `P₂`'s decision `c₂`, at `n = 3, b = 0`. -/
def bystander2PayoffAfterPass (δ : R) (x₀ c₂ : Bool) : R :=
  match c₂, x₀ with
  | false, _     => -δ / 2
  | true,  false => (1 : R) / 6
  | true,  true  => -(1 : R) / 3

/-- Probability that a bystander with strategy `q : Bool → R` chooses action `c : Bool` given card `x`. -/
def actionProb (q : Bool → R) (x c : Bool) : R :=
  if c then q x else 1 - q x

/-- Unnormalized expected payoff to claimant `P₀` from bluffing (given `X₀ = false`)
against bystander strategies `(q₁, q₂)` (passing gives payoff `0`).
Dividing by `2184 = weight false _ _` gives the exact conditional expected payoff. -/
def claimantBluffEU (δ : R) (q₁ q₂ : Bool → R) : R :=
  (weight false false false) *
    ((1 - q₁ false) * (1 - q₂ false) * claimantPayoff δ false false +
     (1 - (1 - q₁ false) * (1 - q₂ false)) * claimantPayoff δ false true) +
  (weight false false true) *
    ((1 - q₁ false) * (1 - q₂ true) * claimantPayoff δ false false +
     (1 - (1 - q₁ false) * (1 - q₂ true)) * claimantPayoff δ false true) +
  (weight false true false) *
    ((1 - q₁ true) * (1 - q₂ false) * claimantPayoff δ false false +
     (1 - (1 - q₁ true) * (1 - q₂ false)) * claimantPayoff δ false true) +
  (weight false true true) *
    ((1 - q₁ true) * (1 - q₂ true) * claimantPayoff δ false false +
     (1 - (1 - q₁ true) * (1 - q₂ true)) * claimantPayoff δ false true)

/-- Unnormalized expected gain of challenging (`c₁ = true`) over passing (`c₁ = false`)
for bystander `P₁` of type `t : Bool` in `Π_sim`, given bluff rate `β` and opponent strategy `q₂`.
Conditioning on `{P₀ claims, X₁ = t}` divides by a strictly positive constant (since `X₀ = true`
always claims and has strictly positive weight for every `t`). -/
def gainSim (δ β : R) (q₂ : Bool → R) (t : Bool) : R :=
  let eval (x₀ x₂ : Bool) (w : R) : R :=
    w * ((1 - q₂ x₂) * (bystander1PayoffSim δ x₀ true false - bystander1PayoffSim δ x₀ false false) +
         q₂ x₂ * (bystander1PayoffSim δ x₀ true true - bystander1PayoffSim δ x₀ false true))
  eval false false (weight false t false * β) +
  eval false true  (weight false t true  * β) +
  eval true  false (weight true  t false) +
  eval true  true  (weight true  t true)

/-- Unnormalized expected gain of challenging over passing for bystander `P₁` of type `t`
in `Π_seq`, given bluff rate `β` and `P₂`'s continuation strategy `q₂`. -/
def gainP1Seq (δ β : R) (q₂ : Bool → R) (t : Bool) : R :=
  let eval (x₀ x₂ : Bool) (w : R) : R :=
    w * ((1 - q₂ x₂) * (bystander1PayoffSeq δ x₀ true false - bystander1PayoffSeq δ x₀ false false) +
         q₂ x₂ * (bystander1PayoffSeq δ x₀ true true - bystander1PayoffSeq δ x₀ false true))
  eval false false (weight false t false * β) +
  eval false true  (weight false t true  * β) +
  eval true  false (weight true  t false) +
  eval true  true  (weight true  t true)

/-- Unnormalized expected gain of challenging over passing for bystander `P₂` of type `t`
in `Π_seq` after observing that `P₀` claimed and `P₁` passed. Whenever `P₁` passes with
positive probability (`1 - q₁ false > 0 ∨ 1 - q₁ true > 0`), Bayes' rule yields this exact
sign-equivalent unnormalized gain (multiplying conditional expected gain by a positive constant). -/
def gainP2Seq (δ β : R) (q₁ : Bool → R) (t : Bool) : R :=
  let eval (x₀ x₁ : Bool) (w : R) : R :=
    w * (1 - q₁ x₁) * (bystander2PayoffAfterPass δ x₀ true - bystander2PayoffAfterPass δ x₀ false)
  eval false false (weight false false t * β) +
  eval false true  (weight false true  t * β) +
  eval true  false (weight true  false t) +
  eval true  true  (weight true  true  t)

/-- Symmetric Bayesian Nash Equilibrium of the simultaneous challenge protocol `Π_sim`
for `G(3, 15, 3, δ, 0)`. -/
structure IsSimBNE (δ β : R) (q : Bool → R) : Prop where
  β_nonneg : 0 ≤ β
  β_le_one : β ≤ 1
  q_nonneg : ∀ t, 0 ≤ q t
  q_le_one : ∀ t, q t ≤ 1
  claimant_br_pos : 0 < β → 0 ≤ claimantBluffEU δ q q
  claimant_br_lt  : β < 1 → claimantBluffEU δ q q ≤ 0
  bystander_br_pos : ∀ t, 0 < q t → 0 ≤ gainSim δ β q t
  bystander_br_lt  : ∀ t, q t < 1 → gainSim δ β q t ≤ 0

/-- Perfect Bayesian Equilibrium of the sequential clockwise challenge protocol `Π_seq`
for `G(3, 15, 3, δ, 0)`. Note that `P₂`'s optimality condition is imposed whenever
`P₂`'s information set (`P₁` passed) is reached with positive probability, making the
definition completely general with respect to off-path beliefs. -/
structure IsSeqPBE (δ β : R) (q₁ q₂ : Bool → R) : Prop where
  β_nonneg : 0 ≤ β
  β_le_one : β ≤ 1
  q₁_nonneg : ∀ t, 0 ≤ q₁ t
  q₁_le_one : ∀ t, q₁ t ≤ 1
  q₂_nonneg : ∀ t, 0 ≤ q₂ t
  q₂_le_one : ∀ t, q₂ t ≤ 1
  claimant_br_pos : 0 < β → 0 ≤ claimantBluffEU δ q₁ q₂
  claimant_br_lt  : β < 1 → claimantBluffEU δ q₁ q₂ ≤ 0
  p1_br_pos : ∀ t, 0 < q₁ t → 0 ≤ gainP1Seq δ β q₂ t
  p1_br_lt  : ∀ t, q₁ t < 1 → gainP1Seq δ β q₂ t ≤ 0
  p2_br_pos : (0 < 1 - q₁ false ∨ 0 < 1 - q₁ true) → ∀ t, 0 < q₂ t → 0 ≤ gainP2Seq δ β q₁ t
  p2_br_lt  : (0 < 1 - q₁ false ∨ 0 < 1 - q₁ true) → ∀ t, q₂ t < 1 → gainP2Seq δ β q₁ t ≤ 0

/-- Helper: product of two non-negative elements of an ordered ring is non-negative. -/
theorem mul_nonneg_of_le {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Lean.Grind.OrderedRing.mul_nonneg ha hb

/-- Helper: monotonic multiplication on the left by a non-negative element. -/
theorem mul_le_mul_of_nonneg_left {a b c : R} (hc : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  have h1 : 0 ≤ c * (b - a) := mul_nonneg_of_le hc (by grind)
  grind

/-! ### Simplified Algebraic Forms of Expected Payoffs -/

theorem claimantBluffEU_eq (δ : R) (q₁ q₂ : Bool → R) :
    claimantBluffEU δ q₁ q₂ =
      (1320 * (1 - q₁ false) * (1 - q₂ false) +
       396  * (1 - q₁ false) * (1 - q₂ true)  +
       396  * (1 - q₁ true)  * (1 - q₂ false) +
       72   * (1 - q₁ true)  * (1 - q₂ true)) * (δ + 1 / 3) - 728 := by
  unfold claimantBluffEU weight claimantPayoff
  grind

theorem gainSim_false_eq (δ β : R) (q : Bool → R) :
    gainSim δ β q false =
      (1320 * (1 - q false) + 396 * (1 - q true)) * β * (1 / 6 + δ / 2) +
      396 * ((1 - q false) * (-1 / 3 + δ / 2) + q false * (-1 / 4 + δ / 2)) +
      72  * ((1 - q true)  * (-1 / 3 + δ / 2) + q true  * (-1 / 4 + δ / 2)) := by
  unfold gainSim weight bystander1PayoffSim
  grind

theorem gainSim_true_eq (δ β : R) (q : Bool → R) :
    gainSim δ β q true =
      (396 * (1 - q false) + 72 * (1 - q true)) * β * (1 / 6 + δ / 2) +
      72 * ((1 - q false) * (-1 / 3 + δ / 2) + q false * (-1 / 4 + δ / 2)) +
      6  * ((1 - q true)  * (-1 / 3 + δ / 2) + q true  * (-1 / 4 + δ / 2)) := by
  unfold gainSim weight bystander1PayoffSim
  grind

theorem gainP1Seq_false_eq (δ β : R) (q₂ : Bool → R) :
    gainP1Seq δ β q₂ false =
      (1320 * (1 - q₂ false) + 396 * (1 - q₂ true)) * β * (1 / 6 + δ / 2) +
      396 * ((1 - q₂ false) * (-1 / 3 + δ / 2) + q₂ false * (-1 / 2 + δ)) +
      72  * ((1 - q₂ true)  * (-1 / 3 + δ / 2) + q₂ true  * (-1 / 2 + δ)) := by
  unfold gainP1Seq weight bystander1PayoffSeq
  grind

theorem gainP1Seq_true_eq (δ β : R) (q₂ : Bool → R) :
    gainP1Seq δ β q₂ true =
      (396 * (1 - q₂ false) + 72 * (1 - q₂ true)) * β * (1 / 6 + δ / 2) +
      72 * ((1 - q₂ false) * (-1 / 3 + δ / 2) + q₂ false * (-1 / 2 + δ)) +
      6  * ((1 - q₂ true)  * (-1 / 3 + δ / 2) + q₂ true  * (-1 / 2 + δ)) := by
  unfold gainP1Seq weight bystander1PayoffSeq
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem gainP2Seq_false_eq (δ β : R) (q₁ : Bool → R) :
    gainP2Seq δ β q₁ false =
      (1320 * (1 - q₁ false) + 396 * (1 - q₁ true)) * β * (1 / 6 + δ / 2) +
      (396  * (1 - q₁ false) + 72  * (1 - q₁ true)) * (-1 / 3 + δ / 2) := by
  unfold gainP2Seq weight bystander2PayoffAfterPass
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem gainP2Seq_true_eq (δ β : R) (q₁ : Bool → R) :
    gainP2Seq δ β q₁ true =
      (396 * (1 - q₁ false) + 72 * (1 - q₁ true)) * β * (1 / 6 + δ / 2) +
      (72  * (1 - q₁ false) + 6  * (1 - q₁ true)) * (-1 / 3 + δ / 2) := by
  unfold gainP2Seq weight bystander2PayoffAfterPass
  grind

/-! ### Regime 1 (`δ_high = 21 / 145`): Simultaneous Strictly Beats Sequential -/

/-- High-stakes parameter `δ_high = 21 / 145 ∈ (0, 1 / 6)`. -/
def δHigh : R := 21 / 145

/-- Exact symmetric simultaneous BNE bluffing rate at `δHigh`. -/
def βSimHigh : R := 23173 / 114816

/-- Exact minimum sequential PBE bluffing rate at `δHigh`. -/
def βSeqHigh : R := 1011 / 4576

theorem δHigh_valid : (0 : R) < δHigh ∧ (δHigh : R) < 1 / 6 := by
  unfold δHigh; grind

theorem βSimHigh_lt_βSeqHigh : (βSimHigh : R) < βSeqHigh := by
  unfold βSimHigh βSeqHigh; grind

/-- Explicit symmetric simultaneous BNE at `δHigh = 21 / 145` with `β = 23173 / 114816`,
`q(false) = 0`, `q(true) = 3 / 4`. -/
theorem simBNE_high_exists :
    IsSimBNE (R := R) δHigh βSimHigh (fun t => if t then 3 / 4 else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold βSimHigh; grind
  · unfold βSimHigh; grind
  · intro t; cases t <;> grind
  · intro t; cases t <;> grind
  · intro _; rw [claimantBluffEU_eq]; unfold δHigh; grind
  · intro _; rw [claimantBluffEU_eq]; unfold δHigh; grind
  · intro t ht
    cases t
    · simp at ht; grind
    · rw [gainSim_true_eq]; unfold δHigh βSimHigh; grind
  · intro t ht
    cases t
    · rw [gainSim_false_eq]; unfold δHigh βSimHigh; grind
    · rw [gainSim_true_eq]; unfold δHigh βSimHigh; grind

/-- Explicit sequential PBE at `δHigh = 21 / 145` achieving `β = 1011 / 4576`, with
`q₁(false) = 0, q₁(true) = 43 / 88, q₂(false) = 0, q₂(true) = 1`. -/
theorem seqPBE_high_exists :
    IsSeqPBE (R := R) δHigh βSeqHigh
      (fun t => if t then 43 / 88 else 0)
      (fun t => if t then 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold βSeqHigh; grind
  · unfold βSeqHigh; grind
  · intro t; cases t <;> grind
  · intro t; cases t <;> grind
  · intro t; cases t <;> grind
  · intro t; cases t <;> grind
  · intro _; rw [claimantBluffEU_eq]; unfold δHigh; grind
  · intro _; rw [claimantBluffEU_eq]; unfold δHigh; grind
  · intro t ht
    cases t
    · simp at ht; grind
    · rw [gainP1Seq_true_eq]; unfold δHigh βSeqHigh; grind
  · intro t ht
    cases t
    · rw [gainP1Seq_false_eq]; unfold δHigh βSeqHigh; grind
    · rw [gainP1Seq_true_eq]; unfold δHigh βSeqHigh; grind
  · intro _ t ht
    cases t
    · simp at ht; grind
    · rw [gainP2Seq_true_eq]; unfold δHigh βSeqHigh; grind
  · intro _ t ht
    cases t
    · rw [gainP2Seq_false_eq]; unfold δHigh βSeqHigh; grind
    · simp at ht; grind

/-- **Lower Bound for All Sequential PBEs at `δHigh`:**
Every sequential Perfect Bayesian Equilibrium `(β, q₁, q₂)` at `δHigh = 21 / 145`
(over any linearly ordered field `R`) satisfies `β ≥ 1011 / 4576`. -/
theorem seqPBE_high_lower_bound {β : R} {q₁ q₂ : Bool → R}
    (h : IsSeqPBE δHigh β q₁ q₂) : βSeqHigh ≤ β := by
  -- Prove by contradiction: assume `β < βSeqHigh`.
  by_cases hge : βSeqHigh ≤ β
  · exact hge
  · exfalso
    have hlt : β < βSeqHigh := by grind
    have hβ0 : 0 ≤ β := h.β_nonneg
    have hβ1 : β < 1 := by unfold βSeqHigh at hlt; grind
    have hq1_0_ge : 0 ≤ q₁ false := h.q₁_nonneg false
    have hq1_0_le : q₁ false ≤ 1 := h.q₁_le_one false
    have hq1_1_ge : 0 ≤ q₁ true := h.q₁_nonneg true
    have hq1_1_le : q₁ true ≤ 1 := h.q₁_le_one true
    have hq2_0_ge : 0 ≤ q₂ false := h.q₂_nonneg false
    have hq2_0_le : q₂ false ≤ 1 := h.q₂_le_one false
    have hq2_1_ge : 0 ≤ q₂ true := h.q₂_nonneg true
    have hq2_1_le : q₂ true ≤ 1 := h.q₂_le_one true
    -- Step 1: `gainP1Seq δHigh β q₂ false < 0`, forcing `q₁ false = 0`.
    have hg1_false_neg : gainP1Seq δHigh β q₂ false < 0 := by
      rw [gainP1Seq_false_eq]
      have hprod1 : (1 - q₂ false) * β ≤ β := by
        have := mul_le_mul_of_nonneg_left hβ0 (a := 1 - q₂ false) (b := 1) (by grind)
        grind
      have hprod2 : (1 - q₂ true) * β ≤ β := by
        have := mul_le_mul_of_nonneg_left hβ0 (a := 1 - q₂ true) (b := 1) (by grind)
        grind
      unfold δHigh βSeqHigh at *
      grind
    have hq1_0 : q₁ false = 0 := by
      by_cases hpos : 0 < q₁ false
      · have := h.p1_br_pos false hpos; grind
      · grind
    -- Step 2: `P₁` passes with positive probability (`1 - q₁ false = 1 > 0`),
    -- and `gainP2Seq δHigh β q₁ false < 0`, forcing `q₂ false = 0`.
    have honpath : 0 < 1 - q₁ false ∨ 0 < 1 - q₁ true := Or.inl (by grind)
    have hg2_false_neg : gainP2Seq δHigh β q₁ false < 0 := by
      rw [gainP2Seq_false_eq, hq1_0]
      have hprod : (1 - q₁ true) * β ≤ β := by
        have := mul_le_mul_of_nonneg_left hβ0 (a := 1 - q₁ true) (b := 1) (by grind)
        grind
      unfold δHigh βSeqHigh at *
      grind
    have hq2_0 : q₂ false = 0 := by
      by_cases hpos : 0 < q₂ false
      · have := h.p2_br_pos honpath false hpos; grind
      · grind
    -- Step 3: Since `β < 1`, claimant weakly prefers passing (`claimantBluffEU ≤ 0`).
    have hclaim := h.claimant_br_lt hβ1
    rw [claimantBluffEU_eq, hq1_0, hq2_0] at hclaim
    let u₁ : R := 1 - q₁ true
    let v₁ : R := 1 - q₂ true
    have hu1_ge : 0 ≤ u₁ := by grind
    have hv1_ge : 0 ≤ v₁ := by grind
    have huv_ge : 0 ≤ u₁ * v₁ := mul_nonneg_of_le hu1_ge hv1_ge
    -- From `hclaim`: `1320 + 396*u₁ + 396*v₁ + 72*u₁*v₁ ≤ 728 / (δHigh + 1/3) = 1522.5`.
    -- In particular `u₁ < 1` (so `q₁ true > 0`) and `v₁ ≤ 45 / 88`.
    have hu1_lt_one : u₁ < 1 := by
      unfold δHigh at hclaim; grind
    have hv1_le : v₁ ≤ 45 / 88 := by
      unfold δHigh at hclaim; grind
    have hq1_1_pos : 0 < q₁ true := by grind
    have hg1_true_ge : 0 ≤ gainP1Seq δHigh β q₂ true := h.p1_br_pos true hq1_1_pos
    rw [gainP1Seq_true_eq, hq2_0] at hg1_true_ge
    -- Step 4: Case split on `q₂ true = 1` vs `q₂ true < 1`.
    by_cases hq2_1_eq : q₂ true = 1
    · -- If `q₂ true = 1`, `gainP1Seq_true ≥ 0` directly forces `β ≥ βSeqHigh`, contradiction.
      rw [hq2_1_eq] at hg1_true_ge
      unfold δHigh βSeqHigh at *
      grind
    · -- If `q₂ true < 1`, `P₂(true)` weakly prefers passing (`gainP2Seq_true ≤ 0`),
      -- which forces `β ≤ 227 / 1144`, whereas `v₁ ≤ 45 / 88` and `gainP1Seq_true ≥ 0`
      -- force `β ≥ 43869 / 220064 > 227 / 1144`, contradiction!
      have hq2_1_lt : q₂ true < 1 := by grind
      have hg2_true_le : gainP2Seq δHigh β q₁ true ≤ 0 := h.p2_br_lt honpath true hq2_1_lt
      rw [gainP2Seq_true_eq, hq1_0] at hg2_true_le
      -- First show `β ≤ 227 / 1144` from `hg2_true_le` using `u₁ ≥ 0`:
      have hβ_upper : β ≤ 227 / 1144 := by
        by_cases hbad : 227 / 1144 < β
        · exfalso
          have hterm : 0 ≤ u₁ * (72 * β * (1 / 6 + δHigh / 2) + 6 * (-1 / 3 + δHigh / 2)) :=
            mul_nonneg_of_le hu1_ge (by unfold δHigh at *; grind)
          unfold δHigh at *
          grind
        · grind
      -- Now use `β ≤ 227 / 1144` and `v₁ ≤ 45 / 88` to show `gainP1Seq_true < 0`, contradicting `hg1_true_ge`!
      have hprod_v1 : v₁ * β ≤ (45 / 88) * (227 / 1144) := by
        have h1 : v₁ * β ≤ (45 / 88) * β := by
          have := mul_le_mul_of_nonneg_left hβ0 hv1_le
          grind
        have h2 : (45 / 88) * β ≤ (45 / 88) * (227 / 1144) :=
          mul_le_mul_of_nonneg_left (by grind) hβ_upper
        grind
      unfold δHigh at *
      grind

/-- **Headline Theorem 1 (Counterexample to `β*_seq ≤ β*_sim`):**
At `(n = 3, D = 15, k = 3, δ = 21 / 145, b = 0)`, there exists a symmetric simultaneous BNE
whose bluffing rate `βSimHigh = 23173 / 114816` is strictly smaller than the bluffing rate
of *every* sequential Perfect Bayesian Equilibrium (whose exact minimum is `1011 / 4576`). -/
theorem high_delta_sim_beats_seq :
    (0 : R) < δHigh ∧ (δHigh : R) < 1 / 6 ∧
    (∃ q, IsSimBNE (R := R) δHigh βSimHigh q) ∧
    (∃ q₁ q₂, IsSeqPBE (R := R) δHigh βSeqHigh q₁ q₂) ∧
    (∀ β q₁ q₂, IsSeqPBE (R := R) δHigh β q₁ q₂ → βSeqHigh ≤ β) ∧
    (βSimHigh : R) < βSeqHigh :=
  ⟨δHigh_valid.1, δHigh_valid.2,
   ⟨_, simBNE_high_exists⟩,
   ⟨_, _, seqPBE_high_exists⟩,
   fun _ _ _ h => seqPBE_high_lower_bound h,
   βSimHigh_lt_βSeqHigh⟩

/-! ### Regime 2 (`δ_low = 51 / 1303`): Sequential Strictly Beats Simultaneous -/

/-- Low-stakes parameter `δ_low = 51 / 1303 ∈ (0, 1 / 6)`. -/
def δLow : R := 51 / 1303

/-- Exact sequential PBE bluffing rate at `δLow`. -/
def βSeqLow : R := 2453 / 8736

/-- Exact minimum symmetric simultaneous BNE bluffing rate at `δLow`. -/
def βSimLow : R := 84603 / 291200

theorem δLow_valid : (0 : R) < δLow ∧ (δLow : R) < 1 / 6 := by
  unfold δLow; grind

theorem βSeqLow_lt_βSimLow : (βSeqLow : R) < βSimLow := by
  unfold βSeqLow βSimLow; grind

/-- Explicit sequential PBE at `δLow = 51 / 1303` with `β = 2453 / 8736`,
`q₁(false) = q₁(true) = 0`, `q₂(false) = 0`, `q₂(true) = 51 / 104`. -/
theorem seqPBE_low_exists :
    IsSeqPBE (R := R) δLow βSeqLow
      (fun _ => 0)
      (fun t => if t then 51 / 104 else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold βSeqLow; grind
  · unfold βSeqLow; grind
  · intro _; grind
  · intro _; grind
  · intro t; cases t <;> grind
  · intro t; cases t <;> grind
  · intro _; rw [claimantBluffEU_eq]; unfold δLow; grind
  · intro _; rw [claimantBluffEU_eq]; unfold δLow; grind
  · intro t ht; grind
  · intro t _
    cases t
    · rw [gainP1Seq_false_eq]; unfold δLow βSeqLow; grind
    · rw [gainP1Seq_true_eq]; unfold δLow βSeqLow; grind
  · intro _ t ht
    cases t
    · simp at ht; grind
    · rw [gainP2Seq_true_eq]; unfold δLow βSeqLow; grind
  · intro _ t _
    cases t
    · rw [gainP2Seq_false_eq]; unfold δLow βSeqLow; grind
    · rw [gainP2Seq_true_eq]; unfold δLow βSeqLow; grind

/-- Explicit symmetric simultaneous BNE at `δLow = 51 / 1303` achieving `β = 84603 / 291200`,
with `q(false) = 0, q(true) = 1 / 4`. -/
theorem simBNE_low_exists :
    IsSimBNE (R := R) δLow βSimLow (fun t => if t then 1 / 4 else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold βSimLow; grind
  · unfold βSimLow; grind
  · intro t; cases t <;> grind
  · intro t; cases t <;> grind
  · intro _; rw [claimantBluffEU_eq]; unfold δLow; grind
  · intro _; rw [claimantBluffEU_eq]; unfold δLow; grind
  · intro t ht
    cases t
    · simp at ht; grind
    · rw [gainSim_true_eq]; unfold δLow βSimLow; grind
  · intro t _
    cases t
    · rw [gainSim_false_eq]; unfold δLow βSimLow; grind
    · rw [gainSim_true_eq]; unfold δLow βSimLow; grind

/-- **Lower Bound for All Symmetric Simultaneous BNEs at `δLow`:**
Every symmetric simultaneous Bayesian Nash equilibrium `(β, q)` at `δLow = 51 / 1303`
(over any linearly ordered field `R`) satisfies `β ≥ 84603 / 291200`. -/
theorem simBNE_low_lower_bound {β : R} {q : Bool → R}
    (h : IsSimBNE δLow β q) : βSimLow ≤ β := by
  by_cases hge : βSimLow ≤ β
  · exact hge
  · exfalso
    have hlt : β < βSimLow := by grind
    have hβ0 : 0 ≤ β := h.β_nonneg
    have hβ1 : β < 1 := by unfold βSimLow at hlt; grind
    have hq0_ge : 0 ≤ q false := h.q_nonneg false
    have hq0_le : q false ≤ 1 := h.q_le_one false
    have hq1_ge : 0 ≤ q true := h.q_nonneg true
    have hq1_le : q true ≤ 1 := h.q_le_one true
    -- Step 1: `gainSim δLow β q false < 0`, forcing `q false = 0`.
    have hg0_neg : gainSim δLow β q false < 0 := by
      rw [gainSim_false_eq]
      have hprod1 : (1 - q false) * β ≤ β := by
        have := mul_le_mul_of_nonneg_left hβ0 (a := 1 - q false) (b := 1) (by grind)
        grind
      have hprod2 : (1 - q true) * β ≤ β := by
        have := mul_le_mul_of_nonneg_left hβ0 (a := 1 - q true) (b := 1) (by grind)
        grind
      unfold δLow βSimLow at *
      grind
    have hq0 : q false = 0 := by
      by_cases hpos : 0 < q false
      · have := h.bystander_br_pos false hpos; grind
      · grind
    -- Step 2: Since `β < 1`, `claimantBluffEU ≤ 0`, which forces `u₁ = 1 - q true ≤ 3 / 4`.
    have hclaim := h.claimant_br_lt hβ1
    rw [claimantBluffEU_eq, hq0] at hclaim
    let u₁ : R := 1 - q true
    have hu1_ge : 0 ≤ u₁ := by grind
    have hu1_le : u₁ ≤ 3 / 4 := by
      by_cases hgt : 3 / 4 < u₁
      · exfalso
        have hsq : (3 / 4 : R) * (3 / 4) ≤ u₁ * u₁ := by
          have h1 : (3 / 4 : R) * (3 / 4) ≤ (3 / 4) * u₁ :=
            mul_le_mul_of_nonneg_left (by grind) (by grind)
          have h2 : (3 / 4 : R) * u₁ ≤ u₁ * u₁ := by
            have := mul_le_mul_of_nonneg_left hu1_ge (a := 3 / 4) (b := u₁) (by grind)
            grind
          grind
        unfold δLow at hclaim
        grind
      · grind
    -- Step 3: Since `u₁ ≤ 3 / 4 < 1`, we have `q true > 0`, so `gainSim_true ≥ 0`.
    have hq1_pos : 0 < q true := by grind
    have hg1_ge : 0 ≤ gainSim δLow β q true := h.bystander_br_pos true hq1_pos
    rw [gainSim_true_eq, hq0] at hg1_ge
    -- Step 4: Bound `u₁ * (72 * β * (1/6 + δLow/2) - 1/2)` above by evaluating at `u₁ = 3/4, β = βSimLow`.
    have hterm_le :
        u₁ * (72 * β * (1 / 6 + δLow / 2) - 1 / 2) ≤
        (3 / 4) * (72 * βSimLow * (1 / 6 + δLow / 2) - 1 / 2) := by
      have hcoef : 72 * β * (1 / 6 + δLow / 2) - 1 / 2 ≤
          72 * βSimLow * (1 / 6 + δLow / 2) - 1 / 2 := by
        unfold δLow βSimLow at *; grind
      have h1 : u₁ * (72 * β * (1 / 6 + δLow / 2) - 1 / 2) ≤
          u₁ * (72 * βSimLow * (1 / 6 + δLow / 2) - 1 / 2) :=
        mul_le_mul_of_nonneg_left hu1_ge hcoef
      have hpos_rhs : (0 : R) ≤ 72 * βSimLow * (1 / 6 + δLow / 2) - 1 / 2 := by
        unfold δLow βSimLow; grind
      have h2 : u₁ * (72 * βSimLow * (1 / 6 + δLow / 2) - 1 / 2) ≤
          (3 / 4) * (72 * βSimLow * (1 / 6 + δLow / 2) - 1 / 2) := by
        have := mul_le_mul_of_nonneg_left hpos_rhs hu1_le
        grind
      grind
    unfold δLow βSimLow at *
    grind

/-- **Headline Theorem 2 (Strict Regime Reversal: `β*_seq < β*_sim`):**
At `(n = 3, D = 15, k = 3, δ = 51 / 1303, b = 0)`, there exists a sequential PBE whose
bluffing rate `βSeqLow = 2453 / 8736` is strictly smaller than the bluffing rate of *every*
symmetric simultaneous BNE (whose exact minimum is `84603 / 291200`). -/
theorem low_delta_seq_beats_sim :
    (0 : R) < δLow ∧ (δLow : R) < 1 / 6 ∧
    (∃ q₁ q₂, IsSeqPBE (R := R) δLow βSeqLow q₁ q₂) ∧
    (∃ q, IsSimBNE (R := R) δLow βSimLow q) ∧
    (∀ β q, IsSimBNE (R := R) δLow β q → βSimLow ≤ β) ∧
    (βSeqLow : R) < βSimLow :=
  ⟨δLow_valid.1, δLow_valid.2,
   ⟨_, _, seqPBE_low_exists⟩,
   ⟨_, simBNE_low_exists⟩,
   fun _ _ h => simBNE_low_lower_bound h,
   βSeqLow_lt_βSimLow⟩

/-- **Main Theorem (Problem 2 — Protocol Deterrence Reversal):**
In the 3-player hypergeometric claim–challenge game `G(3, 15, 3, δ, 0)` over any linearly
ordered field `R`, neither simultaneous nor sequential challenging universally minimizes
equilibrium bluffing:
- There exists `δ₁ ∈ (0, 1 / 6)` and a symmetric simultaneous BNE with bluffing rate `β₁`
  strictly lower than every sequential PBE bluffing rate at `δ₁`.
- There exists `δ₂ ∈ (0, 1 / 6)` and a sequential PBE with bluffing rate `β₂` strictly
  lower than every symmetric simultaneous BNE bluffing rate at `δ₂`. -/
theorem protocol_deterrence_reversal :
    (∃ δ₁ : R, 0 < δ₁ ∧ δ₁ < 1 / 6 ∧
      ∃ β₁ q, IsSimBNE δ₁ β₁ q ∧ ∀ β q₁ q₂, IsSeqPBE δ₁ β q₁ q₂ → β₁ < β) ∧
    (∃ δ₂ : R, 0 < δ₂ ∧ δ₂ < 1 / 6 ∧
      ∃ β₂ q₁ q₂, IsSeqPBE δ₂ β₂ q₁ q₂ ∧ ∀ β q, IsSimBNE δ₂ β q → β₂ < β) := by
  refine ⟨⟨δHigh, δHigh_valid.1, δHigh_valid.2, βSimHigh, _, simBNE_high_exists, ?_⟩,
          ⟨δLow,  δLow_valid.1,  δLow_valid.2,  βSeqLow,  _, _, seqPBE_low_exists, ?_⟩⟩
  · intro β q₁ q₂ h
    have hle := seqPBE_high_lower_bound h
    have hlt := βSimHigh_lt_βSeqHigh (R := R)
    grind
  · intro β q h
    have hle := simBNE_low_lower_bound h
    have hlt := βSeqLow_lt_βSimLow (R := R)
    grind

end OrderedFieldModel

/-- Concrete instantiation over `Rat` (witnessing non-vacuity of the ordered-field hypotheses). -/
theorem protocol_deterrence_reversal_rat :
    (∃ δ₁ : Rat, 0 < δ₁ ∧ δ₁ < 1 / 6 ∧
      ∃ β₁ q, IsSimBNE δ₁ β₁ q ∧ ∀ β q₁ q₂, IsSeqPBE δ₁ β q₁ q₂ → β₁ < β) ∧
    (∃ δ₂ : Rat, 0 < δ₂ ∧ δ₂ < 1 / 6 ∧
      ∃ β₂ q₁ q₂, IsSeqPBE δ₂ β₂ q₁ q₂ ∧ ∀ β q, IsSimBNE δ₂ β q → β₂ < β) :=
  protocol_deterrence_reversal (R := Rat)

end Games.Coup.ProtocolReversal
