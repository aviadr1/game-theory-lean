/-
# Two-Player Zero-Sum Matrix Games & Exact Mixed-Strategy Nash Equilibria

This module provides a reusable, zero-dependency framework for **imperfect-information
and mixed-strategy game theory** in pure Lean 4 core:

1. `sumFin`: finite sums over `Fin n → Int` with clean algebraic lemmas (linearity,
   monotonicity, Fubini / sum-swapping).
2. `MixedStrat n`: exact rational probability distributions over `Fin n`, represented
   as non-negative integer weights summing to a positive common denominator `denom`.
3. `MatrixGame m n`: a finite 2-player zero-sum game with integer-scaled payoff matrix
   `payoff : Fin m → Fin n → Int` (Player 1 maximizes, Player 2 minimizes).
4. **Pure-to-Mixed Security Level Theorems** (`payoff_ge_of_pure`, `payoff_le_of_pure`):
   checking a mixed strategy against all pure responses suffices to bound its expected
   payoff against *every* mixed strategy of the opponent.
5. **Saddle-Point / Nash Equilibrium Soundness (`nash_of_bounds`)**:
   if `(p*, q*)` satisfies the pure lower/upper bounds at value `vNum / vDen`, then
   `(p*, q*)` is a **Nash equilibrium** with exact expected payoff `vNum / vDen`.
6. **Uniqueness of Zero-Sum Game Value (`nash_value_unique`)**:
   all Nash equilibria of a zero-sum game have the exact same value.
7. **Elimination of Strictly Dominated Strategies (`strictly_dominated_zero_weight`)**:
   a strictly dominated pure strategy receives weight `0` in every Nash equilibrium.
8. **Decidable Saddle-Point Certificate Checker (`checkNash`)**:
   verifies any candidate rational Nash equilibrium in Lean's kernel via `by decide`.
-/

namespace GameTheory

/-! ### Finite Sums over `Fin n` -/

/-- Sum of `f i` for `i : Fin n`. -/
def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + sumFin (fun i : Fin n => f i.succ)

theorem sumFin_zero (n : Nat) : sumFin (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Int.mul_add]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Int.add_mul]

theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, h ⟨0, Nat.zero_lt_succ n⟩, ih (fun i => h i.succ)]

theorem sumFin_le {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumFin]
    have h0 := h ⟨0, Nat.zero_lt_succ n⟩
    have hr := ih (fun i => h i.succ)
    omega

theorem sumFin_lt_of_le_and_lt {n : Nat} {f g : Fin n → Int}
    (hle : ∀ i, f i ≤ g i) (k : Fin n) (hlt : f k < g k) :
    sumFin f < sumFin g := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFin]
    cases k using Fin.cases with
    | zero =>
      have hlt0 : f ⟨0, Nat.zero_lt_succ n⟩ < g ⟨0, Nat.zero_lt_succ n⟩ := hlt
      have hr := sumFin_le (fun i : Fin n => hle i.succ)
      omega
    | succ k' =>
      have h0 := hle ⟨0, Nat.zero_lt_succ n⟩
      have hr := ih (fun i => hle i.succ) k' hlt
      omega

theorem sumFin_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFin (fun i => sumFin (fun j => f i j)) =
    sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero => simp [sumFin, sumFin_zero]
  | succ m ih =>
    simp only [sumFin, ih, sumFin_add]

/-- Boolean check that a predicate holds for all `i : Fin n`. -/
def allFin : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p ⟨0, Nat.zero_lt_succ n⟩ && allFin (fun i : Fin n => p i.succ)

theorem allFin_eq_true {n : Nat} {p : Fin n → Bool} :
    allFin p = true ↔ ∀ i : Fin n, p i = true := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ n ih =>
    constructor
    · intro h i
      simp only [allFin, Bool.and_eq_true] at h
      cases i using Fin.cases with
      | zero => exact h.1
      | succ i' => exact ih.mp h.2 i'
    · intro h
      simp only [allFin, Bool.and_eq_true]
      exact ⟨h ⟨0, Nat.zero_lt_succ n⟩, ih.mpr (fun i' => h i'.succ)⟩

/-! ### Exact Rational Mixed Strategies & Zero-Sum Matrix Games -/

/-- Exact probability distribution over `Fin n` with non-negative integer weights
summing to a strictly positive common denominator `denom`. -/
structure MixedStrat (n : Nat) where
  weights : Fin n → Int
  denom : Int
  denom_pos : 0 < denom
  nonneg : ∀ i, 0 ≤ weights i
  sum_eq : sumFin weights = denom

/-- Helper: indicator sum `∑_i 1_{i = k} = 1`. -/
theorem sumFin_indicator {n : Nat} (k : Fin n) :
    sumFin (fun i : Fin n => if i = k then (1 : Int) else 0) = 1 := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    cases k using Fin.cases with
    | zero =>
      simp only [sumFin]
      have h0 : ((⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0) := rfl
      simp only [h0, ↓reduceIte]
      have hz : sumFin (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then (1 : Int) else 0) = 0 := by
        rw [sumFin_congr (g := fun _ => (0 : Int)) (fun i => by simp [Fin.succ_ne_zero])]
        exact sumFin_zero n
      rw [hz]; omega
    | succ k' =>
      simp only [sumFin]
      have hne : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ k'.succ := (Fin.succ_ne_zero k').symm
      simp only [hne, ↓reduceIte, Int.zero_add]
      have hcongr : sumFin (fun i : Fin n => if i.succ = k'.succ then (1 : Int) else 0) =
          sumFin (fun i : Fin n => if i = k' then (1 : Int) else 0) :=
        sumFin_congr (fun i => by simp [Fin.succ_inj])
      rw [hcongr]
      exact ih k'

/-- Pure strategy concentrating all weight (`1/1`) on action `k : Fin n`. -/
def MixedStrat.pure {n : Nat} (k : Fin n) : MixedStrat n where
  weights := fun i => if i = k then 1 else 0
  denom := 1
  denom_pos := by omega
  nonneg := fun i => by split <;> omega
  sum_eq := sumFin_indicator k

/-- A finite two-player zero-sum matrix game (Player 1 maximizes, Player 2 minimizes). -/
structure MatrixGame (m n : Nat) where
  payoff : Fin m → Fin n → Int

namespace MatrixGame

/-- Unnormalized expected payoff numerator `∑_i ∑_j p_i * A_{ij} * q_j`
(the exact rational expected payoff is `rawPayoff G p q / (p.denom * q.denom)`). -/
def rawPayoff {m n : Nat} (G : MatrixGame m n) (p : MixedStrat m) (q : MixedStrat n) : Int :=
  sumFin (fun i => p.weights i * sumFin (fun j => G.payoff i j * q.weights j))

/-- Unnormalized expected payoff of mixed strategy `p` against pure column `j`. -/
def rowPayoff {m n : Nat} (G : MatrixGame m n) (p : MixedStrat m) (j : Fin n) : Int :=
  sumFin (fun i => p.weights i * G.payoff i j)

/-- Unnormalized expected payoff of pure row `i` against mixed strategy `q`. -/
def colPayoff {m n : Nat} (G : MatrixGame m n) (i : Fin m) (q : MixedStrat n) : Int :=
  sumFin (fun j => G.payoff i j * q.weights j)

theorem rawPayoff_eq_col {m n : Nat} (G : MatrixGame m n) (p : MixedStrat m) (q : MixedStrat n) :
    G.rawPayoff p q = sumFin (fun i => p.weights i * G.colPayoff i q) := rfl

theorem rawPayoff_eq_row {m n : Nat} (G : MatrixGame m n) (p : MixedStrat m) (q : MixedStrat n) :
    G.rawPayoff p q = sumFin (fun j => G.rowPayoff p j * q.weights j) := by
  unfold rawPayoff rowPayoff
  calc sumFin (fun i => p.weights i * sumFin (fun j => G.payoff i j * q.weights j))
      = sumFin (fun i => sumFin (fun j => p.weights i * (G.payoff i j * q.weights j))) := by
        apply sumFin_congr; intro i; rw [← sumFin_mul_left]
    _ = sumFin (fun j => sumFin (fun i => p.weights i * (G.payoff i j * q.weights j))) :=
        sumFin_swap _
    _ = sumFin (fun j => sumFin (fun i => (p.weights i * G.payoff i j) * q.weights j)) := by
        apply sumFin_congr; intro j; apply sumFin_congr; intro i; rw [Int.mul_assoc]
    _ = sumFin (fun j => sumFin (fun i => p.weights i * G.payoff i j) * q.weights j) := by
        apply sumFin_congr; intro j; rw [sumFin_mul_right]

/-- Exact rational comparison: `E(p1, q1) ≤ E(p2, q2)` via cross-multiplication. -/
def PayoffLe {m n : Nat} (G : MatrixGame m n)
    (p1 : MixedStrat m) (q1 : MixedStrat n)
    (p2 : MixedStrat m) (q2 : MixedStrat n) : Prop :=
  G.rawPayoff p1 q1 * (p2.denom * q2.denom) ≤ G.rawPayoff p2 q2 * (p1.denom * q1.denom)

/-- Exact rational equality: `E(p, q) = vNum / vDen`. -/
def PayoffEqRat {m n : Nat} (G : MatrixGame m n)
    (p : MixedStrat m) (q : MixedStrat n) (vNum vDen : Int) : Prop :=
  vDen * G.rawPayoff p q = vNum * (p.denom * q.denom)

/-- `(p*, q*)` is a **Nash equilibrium** (saddle point) of zero-sum game `G` iff
neither player can strictly improve their expected payoff by unilaterally deviating
to any mixed strategy. -/
def IsNashEquilibrium {m n : Nat} (G : MatrixGame m n)
    (pStar : MixedStrat m) (qStar : MixedStrat n) : Prop :=
  (∀ p : MixedStrat m, G.PayoffLe p qStar pStar qStar) ∧
  (∀ q : MixedStrat n, G.PayoffLe pStar qStar pStar q)

/-- **Pure-to-Mixed Lower Bound**: if `p` achieves at least `vNum / vDen` against every
pure column `j`, then `p` achieves at least `vNum / vDen` against *every* mixed strategy `q`. -/
theorem payoff_ge_of_pure {m n : Nat} (G : MatrixGame m n)
    (p : MixedStrat m) (vNum vDen : Int)
    (hPure : ∀ j : Fin n, vNum * p.denom ≤ vDen * G.rowPayoff p j)
    (q : MixedStrat n) :
    vNum * (p.denom * q.denom) ≤ vDen * G.rawPayoff p q := by
  rw [rawPayoff_eq_row, ← sumFin_mul_left]
  have h1 : sumFin (fun j => (vNum * p.denom) * q.weights j) ≤
      sumFin (fun j => vDen * (G.rowPayoff p j * q.weights j)) := by
    apply sumFin_le
    intro j
    have hm := Int.mul_le_mul_of_nonneg_right (hPure j) (q.nonneg j)
    rw [Int.mul_assoc vDen] at hm
    exact hm
  rw [sumFin_mul_left, q.sum_eq, Int.mul_assoc] at h1
  exact h1

/-- **Pure-to-Mixed Upper Bound**: if `q` holds every pure row `i` to at most `vNum / vDen`,
then `q` holds *every* mixed strategy `p` to at most `vNum / vDen`. -/
theorem payoff_le_of_pure {m n : Nat} (G : MatrixGame m n)
    (q : MixedStrat n) (vNum vDen : Int)
    (hPure : ∀ i : Fin m, vDen * G.colPayoff i q ≤ vNum * q.denom)
    (p : MixedStrat m) :
    vDen * G.rawPayoff p q ≤ vNum * (p.denom * q.denom) := by
  rw [rawPayoff_eq_col, ← sumFin_mul_left]
  have h1 : sumFin (fun i => vDen * (p.weights i * G.colPayoff i q)) ≤
      sumFin (fun i => p.weights i * (vNum * q.denom)) := by
    apply sumFin_le
    intro i
    have hm := Int.mul_le_mul_of_nonneg_left (hPure i) (p.nonneg i)
    have hrew : vDen * (p.weights i * G.colPayoff i q) = p.weights i * (vDen * G.colPayoff i q) := by
      rw [← Int.mul_assoc, Int.mul_comm vDen (p.weights i), Int.mul_assoc]
    rw [hrew]
    exact hm
  rw [sumFin_mul_right, p.sum_eq] at h1
  have hrew2 : p.denom * (vNum * q.denom) = vNum * (p.denom * q.denom) := by
    rw [← Int.mul_assoc, Int.mul_comm p.denom vNum, Int.mul_assoc]
  rw [hrew2] at h1
  exact h1

/-- Helper: cancel a positive factor from an integer inequality `c * a ≤ c * b`. -/
private theorem le_of_mul_le_mul_left_pos {c a b : Int} (hc : 0 < c) (h : c * a ≤ c * b) :
    a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hgt : b < a := by omega
    have hcm : c * b < c * a := Int.mul_lt_mul_of_pos_left hgt hc
    omega

/-- **Saddle-Point / Minimax Soundness Theorem**:
If `p*` guarantees at least `vNum / vDen` against every pure column, and `q*` holds
every pure row to at most `vNum / vDen` (with `0 < vDen`), then:
1. `(p*, q*)` is a **Nash equilibrium** of `G`, and
2. its exact expected value is `E(p*, q*) = vNum / vDen`. -/
theorem nash_of_bounds {m n : Nat} (G : MatrixGame m n)
    (pStar : MixedStrat m) (qStar : MixedStrat n) (vNum vDen : Int) (hvPos : 0 < vDen)
    (hLower : ∀ j : Fin n, vNum * pStar.denom ≤ vDen * G.rowPayoff pStar j)
    (hUpper : ∀ i : Fin m, vDen * G.colPayoff i qStar ≤ vNum * qStar.denom) :
    G.IsNashEquilibrium pStar qStar ∧ G.PayoffEqRat pStar qStar vNum vDen := by
  have hge := G.payoff_ge_of_pure pStar vNum vDen hLower qStar
  have hle := G.payoff_le_of_pure qStar vNum vDen hUpper pStar
  have heq : vDen * G.rawPayoff pStar qStar = vNum * (pStar.denom * qStar.denom) := by omega
  refine ⟨⟨?_, ?_⟩, heq⟩
  · intro p
    unfold PayoffLe
    have hp := G.payoff_le_of_pure qStar vNum vDen hUpper p
    have hdPos : 0 < pStar.denom * qStar.denom := Int.mul_pos pStar.denom_pos qStar.denom_pos
    have hmul : vDen * (G.rawPayoff p qStar * (pStar.denom * qStar.denom)) ≤
        vDen * (G.rawPayoff pStar qStar * (p.denom * qStar.denom)) := by
      have hL : vDen * (G.rawPayoff p qStar * (pStar.denom * qStar.denom)) =
          (vDen * G.rawPayoff p qStar) * (pStar.denom * qStar.denom) := by rw [Int.mul_assoc]
      have hR : vDen * (G.rawPayoff pStar qStar * (p.denom * qStar.denom)) =
          (vNum * (p.denom * qStar.denom)) * (pStar.denom * qStar.denom) := by
        calc vDen * (G.rawPayoff pStar qStar * (p.denom * qStar.denom))
            = (vDen * G.rawPayoff pStar qStar) * (p.denom * qStar.denom) := by rw [Int.mul_assoc]
          _ = (vNum * (pStar.denom * qStar.denom)) * (p.denom * qStar.denom) := by rw [heq]
          _ = vNum * ((pStar.denom * qStar.denom) * (p.denom * qStar.denom)) := by rw [Int.mul_assoc]
          _ = vNum * ((p.denom * qStar.denom) * (pStar.denom * qStar.denom)) := by
                rw [Int.mul_comm (pStar.denom * qStar.denom)]
          _ = (vNum * (p.denom * qStar.denom)) * (pStar.denom * qStar.denom) := by rw [← Int.mul_assoc]
      rw [hL, hR]
      exact Int.mul_le_mul_of_nonneg_right hp (Int.le_of_lt hdPos)
    exact le_of_mul_le_mul_left_pos hvPos hmul
  · intro q
    unfold PayoffLe
    have hq := G.payoff_ge_of_pure pStar vNum vDen hLower q
    have hdPos : 0 < pStar.denom * qStar.denom := Int.mul_pos pStar.denom_pos qStar.denom_pos
    have hmul : vDen * (G.rawPayoff pStar qStar * (pStar.denom * q.denom)) ≤
        vDen * (G.rawPayoff pStar q * (pStar.denom * qStar.denom)) := by
      have hR : vDen * (G.rawPayoff pStar q * (pStar.denom * qStar.denom)) =
          (vDen * G.rawPayoff pStar q) * (pStar.denom * qStar.denom) := by rw [Int.mul_assoc]
      have hL : vDen * (G.rawPayoff pStar qStar * (pStar.denom * q.denom)) =
          (vNum * (pStar.denom * q.denom)) * (pStar.denom * qStar.denom) := by
        calc vDen * (G.rawPayoff pStar qStar * (pStar.denom * q.denom))
            = (vDen * G.rawPayoff pStar qStar) * (pStar.denom * q.denom) := by rw [Int.mul_assoc]
          _ = (vNum * (pStar.denom * qStar.denom)) * (pStar.denom * q.denom) := by rw [heq]
          _ = vNum * ((pStar.denom * qStar.denom) * (pStar.denom * q.denom)) := by rw [Int.mul_assoc]
          _ = vNum * ((pStar.denom * q.denom) * (pStar.denom * qStar.denom)) := by
                rw [Int.mul_comm (pStar.denom * qStar.denom)]
          _ = (vNum * (pStar.denom * q.denom)) * (pStar.denom * qStar.denom) := by rw [← Int.mul_assoc]
      rw [hL, hR]
      exact Int.mul_le_mul_of_nonneg_right hq (Int.le_of_lt hdPos)
    exact le_of_mul_le_mul_left_pos hvPos hmul

/-- Transitivity of exact rational `≤` for positive denominators. -/
private theorem rat_le_trans {a b c d e f : Int}
    (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h1 : a * d ≤ c * b) (h2 : c * f ≤ e * d) :
    a * f ≤ e * b := by
  have h1' : d * (a * f) ≤ b * (c * f) := by
    have hm := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hf)
    have hL : (a * d) * f = d * (a * f) := by
      rw [Int.mul_comm a d, Int.mul_assoc]
    have hR : (c * b) * f = b * (c * f) := by
      rw [Int.mul_comm c b, Int.mul_assoc]
    rw [← hL, ← hR]; exact hm
  have h2' : b * (c * f) ≤ d * (e * b) := by
    have hm := Int.mul_le_mul_of_nonneg_left h2 (Int.le_of_lt hb)
    have hR : b * (e * d) = d * (e * b) := by
      rw [Int.mul_comm e d, ← Int.mul_assoc, Int.mul_comm b d, Int.mul_assoc, Int.mul_comm b e]
    rw [← hR]; exact hm
  exact le_of_mul_le_mul_left_pos hd (Int.le_trans h1' h2')

/-- **Uniqueness of Zero-Sum Game Value**:
Any two Nash equilibria `(p1, q1)` and `(p2, q2)` of `G` have the exact same rational value! -/
theorem nash_value_unique {m n : Nat} (G : MatrixGame m n)
    {p1 p2 : MixedStrat m} {q1 q2 : MixedStrat n}
    (h1 : G.IsNashEquilibrium p1 q1) (h2 : G.IsNashEquilibrium p2 q2) :
    G.rawPayoff p1 q1 * (p2.denom * q2.denom) = G.rawPayoff p2 q2 * (p1.denom * q1.denom) := by
  have hd11 : 0 < p1.denom * q1.denom := Int.mul_pos p1.denom_pos q1.denom_pos
  have hd12 : 0 < p1.denom * q2.denom := Int.mul_pos p1.denom_pos q2.denom_pos
  have hd21 : 0 < p2.denom * q1.denom := Int.mul_pos p2.denom_pos q1.denom_pos
  have hd22 : 0 < p2.denom * q2.denom := Int.mul_pos p2.denom_pos q2.denom_pos
  have hle1 : G.rawPayoff p1 q1 * (p2.denom * q2.denom) ≤ G.rawPayoff p2 q2 * (p1.denom * q1.denom) :=
    rat_le_trans hd11 hd12 hd22 (h1.2 q2) (h2.1 p1)
  have hle2 : G.rawPayoff p2 q2 * (p1.denom * q1.denom) ≤ G.rawPayoff p1 q1 * (p2.denom * q2.denom) :=
    rat_le_trans hd22 hd21 hd11 (h2.2 q1) (h1.1 p2)
  omega

/-- Every `MixedStrat n` has some coordinate with strictly positive weight. -/
private theorem exists_pos_weight_aux : {n : Nat} → (w : Fin n → Int) →
    (∀ j, 0 ≤ w j) → 0 < sumFin w → ∃ j : Fin n, 0 < w j
  | 0, _, _, hpos => by simp [sumFin] at hpos
  | n + 1, w, hnn, hpos => by
    simp only [sumFin] at hpos
    have h0 := hnn ⟨0, Nat.zero_lt_succ n⟩
    by_cases hgt : 0 < w ⟨0, Nat.zero_lt_succ n⟩
    · exact ⟨⟨0, Nat.zero_lt_succ n⟩, hgt⟩
    · have hrest : 0 < sumFin (fun i : Fin n => w i.succ) := by omega
      obtain ⟨j, hj⟩ := exists_pos_weight_aux (fun i : Fin n => w i.succ) (fun i => hnn i.succ) hrest
      exact ⟨j.succ, hj⟩

private theorem exists_pos_weight {n : Nat} (q : MixedStrat n) :
    ∃ j : Fin n, 0 < q.weights j :=
  exists_pos_weight_aux q.weights q.nonneg (by rw [q.sum_eq]; exact q.denom_pos)

/-- Shift all probability weight from pure action `i0` onto `i1` (when `i0 ≠ i1`). -/
private def shiftWeight {m : Nat} (p : MixedStrat m) (i0 i1 : Fin m) (hne : i0 ≠ i1) :
    MixedStrat m where
  weights := fun i =>
    if i = i0 then 0
    else if i = i1 then p.weights i1 + p.weights i0
    else p.weights i
  denom := p.denom
  denom_pos := p.denom_pos
  nonneg := fun i => by
    split
    · omega
    · split
      · have h0 := p.nonneg i0; have h1 := p.nonneg i1; omega
      · exact p.nonneg i
  sum_eq := by
    have hdiff : sumFin (fun i : Fin m =>
        (if i = i0 then 0 else if i = i1 then p.weights i1 + p.weights i0 else p.weights i) +
        (if i = i0 then p.weights i0 else if i = i1 then -p.weights i0 else 0)) =
        sumFin p.weights := by
      apply sumFin_congr
      intro i
      by_cases h0 : i = i0
      · subst h0; simp
      · by_cases h1 : i = i1
        · subst h1; simp [hne.symm]; omega
        · simp [h0, h1]
    have hdelta : sumFin (fun i : Fin m =>
        if i = i0 then p.weights i0 else if i = i1 then -p.weights i0 else 0) = 0 := by
      have hrewrite : (fun i : Fin m =>
          if i = i0 then p.weights i0 else if i = i1 then -p.weights i0 else 0) =
          (fun i => p.weights i0 * (if i = i0 then 1 else 0) +
                    (-p.weights i0) * (if i = i1 then 1 else 0)) := by
        funext i
        by_cases h0 : i = i0
        · subst h0; simp [hne]
        · by_cases h1 : i = i1
          · subst h1; simp [hne.symm]
          · simp [h0, h1]
      rw [hrewrite, sumFin_add, sumFin_mul_left, sumFin_mul_left,
        sumFin_indicator i0, sumFin_indicator i1]
      omega
    rw [sumFin_add, hdelta, Int.add_zero] at hdiff
    rw [hdiff, p.sum_eq]

/-- **Elimination of Strictly Dominated Strategies**:
If pure strategy `i0` is strictly dominated by pure strategy `i1` (meaning
`∀ j, G.payoff i0 j < G.payoff i1 j`), then in *every* Nash equilibrium `(p*, q*)`
of `G`, Player 1 assigns weight `0` to `i0`! -/
theorem strictly_dominated_zero_weight {m n : Nat} (G : MatrixGame m n)
    (i0 i1 : Fin m) (hDom : ∀ j : Fin n, G.payoff i0 j < G.payoff i1 j)
    {pStar : MixedStrat m} {qStar : MixedStrat n}
    (hNash : G.IsNashEquilibrium pStar qStar) :
    pStar.weights i0 = 0 := by
  obtain ⟨j0, hj0⟩ := exists_pos_weight qStar
  have hne : i0 ≠ i1 := by
    intro heq; subst heq; have := hDom j0; omega
  have hColLt : G.colPayoff i0 qStar < G.colPayoff i1 qStar := by
    unfold colPayoff
    apply sumFin_lt_of_le_and_lt
    · intro j
      exact Int.mul_le_mul_of_nonneg_right (Int.le_of_lt (hDom j)) (qStar.nonneg j)
    · exact Int.mul_lt_mul_of_pos_right (hDom j0) hj0
  have hnn0 := pStar.nonneg i0
  by_cases hzero : pStar.weights i0 = 0
  · exact hzero
  · have hpos0 : 0 < pStar.weights i0 := by omega
    let p' := shiftWeight pStar i0 i1 hne
    have hle := hNash.1 p'
    unfold PayoffLe at hle
    have hdPos : 0 < pStar.denom * qStar.denom := Int.mul_pos pStar.denom_pos qStar.denom_pos
    have hrawLe : G.rawPayoff p' qStar ≤ G.rawPayoff pStar qStar := by
      have hmul : (pStar.denom * qStar.denom) * G.rawPayoff p' qStar ≤
          (pStar.denom * qStar.denom) * G.rawPayoff pStar qStar := by
        rw [Int.mul_comm, Int.mul_comm (pStar.denom * qStar.denom)]
        exact hle
      exact le_of_mul_le_mul_left_pos hdPos hmul
    have hrawLt : G.rawPayoff pStar qStar < G.rawPayoff p' qStar := by
      rw [rawPayoff_eq_col, rawPayoff_eq_col]
      have hdiff : sumFin (fun i : Fin m => p'.weights i * G.colPayoff i qStar) =
          sumFin (fun i : Fin m => pStar.weights i * G.colPayoff i qStar) +
          pStar.weights i0 * (G.colPayoff i1 qStar - G.colPayoff i0 qStar) := by
        have hterm : (fun i : Fin m => p'.weights i * G.colPayoff i qStar) =
            (fun i => pStar.weights i * G.colPayoff i qStar +
              ((pStar.weights i0 * G.colPayoff i1 qStar) * (if i = i1 then 1 else 0) +
               (-(pStar.weights i0 * G.colPayoff i0 qStar)) * (if i = i0 then 1 else 0))) := by
          funext i
          change (if i = i0 then 0 else if i = i1 then pStar.weights i1 + pStar.weights i0 else pStar.weights i) *
              G.colPayoff i qStar = _
          by_cases h0 : i = i0
          · subst h0; simp [hne]; omega
          · by_cases h1 : i = i1
            · subst h1; simp [hne.symm, Int.add_mul]
            · simp [h0, h1]
        rw [hterm, sumFin_add, sumFin_add, sumFin_mul_left, sumFin_mul_left,
          sumFin_indicator i0, sumFin_indicator i1, Int.mul_sub]
        omega
      rw [hdiff]
      have hgain : 0 < pStar.weights i0 * (G.colPayoff i1 qStar - G.colPayoff i0 qStar) :=
        Int.mul_pos hpos0 (by omega)
      omega
    omega

/-! ### Decidable Saddle-Point / Nash Equilibrium Certificate Checker -/

/-- Check that `(p*, q*)` is a verified saddle point (Nash equilibrium) of `G` with
exact rational value `vNum / vDen`. -/
def checkNash {m n : Nat} (G : MatrixGame m n)
    (pStar : MixedStrat m) (qStar : MixedStrat n) (vNum vDen : Int) : Bool :=
  decide (0 < vDen) &&
  allFin (fun j : Fin n => decide (vNum * pStar.denom ≤ vDen * G.rowPayoff pStar j)) &&
  allFin (fun i : Fin m => decide (vDen * G.colPayoff i qStar ≤ vNum * qStar.denom))

/-- **Verified Nash Equilibrium Certificate Soundness**:
A single `by decide` check of `checkNash G p* q* vNum vDen = true` proves that
`(p*, q*)` is a Nash equilibrium of `G` with exact rational value `vNum / vDen`! -/
theorem nash_of_checkNash {m n : Nat} (G : MatrixGame m n)
    (pStar : MixedStrat m) (qStar : MixedStrat n) (vNum vDen : Int)
    (h : G.checkNash pStar qStar vNum vDen = true) :
    G.IsNashEquilibrium pStar qStar ∧ G.PayoffEqRat pStar qStar vNum vDen := by
  simp only [checkNash, Bool.and_eq_true, decide_eq_true_eq, allFin_eq_true] at h
  exact G.nash_of_bounds pStar qStar vNum vDen h.1.1 h.1.2 h.2

/-- Check that a game has NO pure-strategy Nash equilibrium (every pure pair `(i, j)`
has a profitable unilateral pure deviation). -/
def checkNoPureNash {m n : Nat} (G : MatrixGame m n) : Bool :=
  allFin (fun i : Fin m =>
    allFin (fun j : Fin n =>
      !allFin (fun i' : Fin m => decide (G.payoff i' j ≤ G.payoff i j)) ||
      !allFin (fun j' : Fin n => decide (G.payoff i j ≤ G.payoff i j'))))

/-- Helper: `rawPayoff` of two pure strategies equals the matrix entry `G.payoff i j`. -/
theorem rawPayoff_pure {m n : Nat} (G : MatrixGame m n) (i : Fin m) (j : Fin n) :
    G.rawPayoff (MixedStrat.pure i) (MixedStrat.pure j) = G.payoff i j := by
  unfold rawPayoff
  have hinner : ∀ r : Fin m,
      sumFin (fun c : Fin n => G.payoff r c * (MixedStrat.pure j).weights c) = G.payoff r j := by
    intro r
    have hcongr : sumFin (fun c : Fin n => G.payoff r c * (MixedStrat.pure j).weights c) =
        sumFin (fun c : Fin n => G.payoff r j * (if c = j then 1 else 0)) := by
      apply sumFin_congr; intro c
      change G.payoff r c * (if c = j then 1 else 0) = _
      by_cases hc : c = j
      · subst hc; simp
      · simp [hc]
    rw [hcongr, sumFin_mul_left, sumFin_indicator j, Int.mul_one]
  have houter : sumFin (fun r : Fin m =>
      (MixedStrat.pure i).weights r * sumFin (fun c : Fin n => G.payoff r c * (MixedStrat.pure j).weights c)) =
      sumFin (fun r : Fin m => G.payoff i j * (if r = i then 1 else 0)) := by
    apply sumFin_congr; intro r
    rw [hinner r]
    change (if r = i then 1 else 0) * G.payoff r j = _
    by_cases hr : r = i
    · subst hr; simp
    · simp [hr]
  rw [houter, sumFin_mul_left, sumFin_indicator i, Int.mul_one]

/-- Soundness of `checkNoPureNash`: proves no pure pair `(i, j)` is a Nash equilibrium,
certifying that optimal play *genuinely requires randomization* (bluffing/mixed strategies)! -/
theorem no_pure_nash_of_check {m n : Nat} (G : MatrixGame m n)
    (h : G.checkNoPureNash = true) :
    ∀ (i : Fin m) (j : Fin n), ¬ G.IsNashEquilibrium (MixedStrat.pure i) (MixedStrat.pure j) := by
  intro i j hNash
  simp only [checkNoPureNash, allFin_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  have hij := h i j
  rcases hij with hRow | hCol
  · have hall : allFin (fun i' : Fin m => decide (G.payoff i' j ≤ G.payoff i j)) = true := by
      rw [allFin_eq_true]
      intro i'
      have hle := hNash.1 (MixedStrat.pure i')
      unfold PayoffLe at hle
      rw [rawPayoff_pure, rawPayoff_pure] at hle
      simp only [MixedStrat.pure, Int.mul_one] at hle
      exact decide_eq_true hle
    rw [hall] at hRow; cases hRow
  · have hall : allFin (fun j' : Fin n => decide (G.payoff i j ≤ G.payoff i j')) = true := by
      rw [allFin_eq_true]
      intro j'
      have hle := hNash.2 (MixedStrat.pure j')
      unfold PayoffLe at hle
      rw [rawPayoff_pure, rawPayoff_pure] at hle
      simp only [MixedStrat.pure, Int.mul_one] at hle
      exact decide_eq_true hle
    rw [hall] at hCol; cases hCol

end MatrixGame
end GameTheory
