module

public import research.IntervalUrns.CoupConjectures

@[expose] public section

namespace IntervalUrns.ContingencyTableCNA

open IntervalUrns
open IntervalUrns.Extensions
open IntervalUrns.CoupConjectures
open scoped BigOperators Classical

noncomputable section

/-!
# Multi-Role Contingency Tables: Row-Wise `RR2` for Fisher–Yates Tables & Full CNA for Binary `0/1` Tables

This module proves **Conjecture A** (`COUP_CONJECTURES.md`) for:
1. **Arbitrary `R × n` Weighted Fisher–Yates Contingency Tables (`fisher_yates_row_rr2`,
   `fisher_yates_col_rr2`)**:
   For ANY `R, n : ℕ`, row totals `m : Fin R → ℕ`, column totals `h : Fin n → ℕ`, and nonnegative
   cell weights `c : Fin R → Fin n → ℝ` (including arbitrary forbidden cells `c r j = 0`), every
   row `(X_{r, 1}, ..., X_{r, n})` — and by transpose every column — satisfies the full 2-urn
   `RR2` minor under the Fisher–Yates law `P(X) ∝ ∏_{r, j} c_{r, j}^{X_{r, j}} / X_{r, j}!`.
2. **Arbitrary `R × n` Weighted Binary `0/1` Contingency Tables (`binary_contingency_row_cna`)**:
   For ANY `R, n : ℕ`, row totals `m`, column totals `h`, and nonnegative cell weights `c`
   (closed under pinning any subset of cells across ALL rows and columns to `0` or `1`), every
   row `(X_{r, 1}, ..., X_{r, n})` satisfies **full Conditional Negative Association (CNA)**!

## Proof Architecture (3-Vertex Splicing & Triangle Factorization)
1. **3-Vertex Triangle Base Case (`triangle_orientation_ineq`)**:
   On a 3-vertex multigraph with `(A, B, C)` edges between `(0, 1), (0, 2), (1, 2)`, the difference
   between the RHS and LHS exact-out-degree orientation counts factors as a sum of nonnegative
   products:
   `∑_{t > 0} C(C, (C+t)/2) * (C(A, (A+p-t)/2) - C(A, (A+p+t)/2)) * (C(B, (B+q-t)/2) - C(B, (B+q+t)/2)) ≥ 0`.
2. **3-Unbalanced-Vertex Multigraph Splicing (`three_vertex_orientation_ineq`)**:
   For ANY finite multigraph `G` with at most 3 unbalanced vertices `{v₀, v₁, v₂}` having
   target out-degree imbalances `(+p+q, -p, -q)` (LHS) vs `(+p-q, -p, +q)` (RHS) (`p, q ≥ 0`)
   and all other vertices balanced (`2 * out = deg`), strong induction on `|E|` removes self-loops
   and splices out balanced vertices one by one, reducing to `triangle_orientation_ineq`.
3. **Bipartite Fiber Lifting (`fisher_yates_row_rr2`, `binary_contingency_row_cna`)**:
   Grouping pairs `(X, X')` of contingency tables by their cell-sum matrix `S_{r, j} = X_{r, j} + X'_{r, j}`
   turns `1 / (X_{r, j}! X'_{r, j}!) = (1 / S_{r, j}!) * C(S_{r, j}, X_{r, j})` into the exact
   orientation count of a bipartite multigraph with `S_{r, j}` parallel edges between Row `r` and
   Column `j`, with only `{Row r₀, Col u, Col v}` unbalanced!
-/

/-! ## Part 1: Binomial Unimodality & the 3-Vertex Triangle Orientation Inequality -/

/-- Exact unimodality of `Nat.choose`: if `k₁` is at least as close to `N / 2` as `k₂`
(i.e. `|2 * k₁ - N| ≤ |2 * k₂ - N|`), then `C(N, k₂) ≤ C(N, k₁)`. -/
lemma choose_le_of_closer (N k₁ k₂ : ℕ)
    (h : |(2 * (k₁ : ℤ) - (N : ℤ))| ≤ |(2 * (k₂ : ℤ) - (N : ℤ))|) :
    Nat.choose N k₂ ≤ Nat.choose N k₁ := by
  by_cases hk₂ : N < k₂
  · rw [Nat.choose_eq_zero_of_lt hk₂]; exact Nat.zero_le _
  push_neg at hk₂
  have hk₁ : k₁ ≤ N := by
    have h1 : 2 * (k₁ : ℤ) - N ≤ |(2 * (k₁ : ℤ) - N)| := le_abs_self _
    have h2 : |(2 * (k₂ : ℤ) - N)| ≤ N := abs_le.mpr ⟨by omega, by omega⟩
    omega
  -- Fold both `k₁, k₂` into `[0, N / 2]` using `Nat.choose_symm`!
  let m₁ := min k₁ (N - k₁)
  let m₂ := min k₂ (N - k₂)
  have hm₁ : Nat.choose N m₁ = Nat.choose N k₁ := by
    dsimp only [m₁]
    by_cases hle : k₁ ≤ N - k₁
    · rw [min_eq_left hle]
    · rw [min_eq_right (by omega), Nat.choose_symm hk₁]
  have hm₂ : Nat.choose N m₂ = Nat.choose N k₂ := by
    dsimp only [m₂]
    by_cases hle : k₂ ≤ N - k₂
    · rw [min_eq_left hle]
    · rw [min_eq_right (by omega), Nat.choose_symm hk₂]
  rw [← hm₁, ← hm₂]
  have hle_m : m₂ ≤ m₁ := by
    have ha1 : |(2 * (k₁ : ℤ) - N)| = (N : ℤ) - 2 * m₁ := by
      dsimp only [m₁]
      by_cases h1 : k₁ ≤ N - k₁
      · rw [min_eq_left h1, abs_of_nonpos (by omega)]; omega
      · rw [min_eq_right (by omega), abs_of_nonneg (by omega)]; omega
    have ha2 : |(2 * (k₂ : ℤ) - N)| = (N : ℤ) - 2 * m₂ := by
      dsimp only [m₂]
      by_cases h2 : k₂ ≤ N - k₂
      · rw [min_eq_left h2, abs_of_nonpos (by omega)]; omega
      · rw [min_eq_right (by omega), abs_of_nonneg (by omega)]; omega
    omega
  have hm₁_half : m₁ ≤ N / 2 := by dsimp only [m₁]; omega
  -- `Nat.choose N` is increasing on `[0, N / 2]`!
  have hinc : ∀ a b, a ≤ b → b ≤ N / 2 → Nat.choose N a ≤ Nat.choose N b := by
    intro a b hab hb
    induction b with
    | zero =>
      have ha : a = 0 := by omega
      rw [ha]
    | succ b ih =>
      by_cases hlt : a ≤ b
      · refine (ih hlt (by omega)).trans ?_
        have h1 := Nat.choose_succ_right_eq N b
        have h2 : b + 1 ≤ N - b := by omega
        have h3 : Nat.choose N b * (b + 1) ≤ Nat.choose N b * (N - b) :=
          Nat.mul_le_mul_left _ h2
        have h4 : Nat.choose N b * (b + 1) ≤ Nat.choose N (b + 1) * (b + 1) := by linarith
        exact Nat.le_of_mul_le_mul_right h4 (Nat.succ_pos b)
      · have ha : a = b + 1 := by omega
        rw [ha]
  exact hinc m₂ m₁ hle_m hm₁_half

/-- Helper: integer-indexed binomial coefficient (0 if `x < 0` or `x` odd when dividing by 2). -/
def halfChoose (N : ℕ) (num : ℤ) : ℝ :=
  if 0 ≤ num ∧ num % 2 = 0 then (Nat.choose N (num / 2).toNat : ℝ) else 0

lemma halfChoose_nonneg (N : ℕ) (num : ℤ) : 0 ≤ halfChoose N num := by
  unfold halfChoose; split_ifs <;> positivity

lemma halfChoose_symm (N : ℕ) (num : ℤ) :
    halfChoose N (2 * (N : ℤ) - num) = halfChoose N num := by
  unfold halfChoose
  by_cases h1 : 0 ≤ num ∧ num % 2 = 0
  · by_cases hle : num ≤ 2 * (N : ℤ)
    · have h2 : 0 ≤ 2 * (N : ℤ) - num ∧ (2 * (N : ℤ) - num) % 2 = 0 := ⟨by omega, by omega⟩
      simp only [h1, h2, and_self, ↓reduceIte]
      have hk : (num / 2).toNat ≤ N := by omega
      have hsub : ((2 * (N : ℤ) - num) / 2).toNat = N - (num / 2).toNat := by omega
      rw [hsub, Nat.choose_symm hk]
    · have h2 : ¬ (0 ≤ 2 * (N : ℤ) - num ∧ (2 * (N : ℤ) - num) % 2 = 0) := by omega
      simp only [h1, h2, and_self, ↓reduceIte]
      have hgt : N < (num / 2).toNat := by omega
      rw [Nat.choose_eq_zero_of_lt hgt]; norm_num
  · by_cases h2 : 0 ≤ 2 * (N : ℤ) - num ∧ (2 * (N : ℤ) - num) % 2 = 0
    · simp only [h1, h2, and_self, ↓reduceIte]
      have hgt : N < ((2 * (N : ℤ) - num) / 2).toNat := by omega
      rw [Nat.choose_eq_zero_of_lt hgt]; norm_num
    · rw [if_neg h2, if_neg h1]

/-- Core monotonicity of `halfChoose`: for `p ≥ 0` and `t ≥ 0`,
`halfChoose A (A + p + t) ≤ halfChoose A (A + p - t)`. -/
lemma halfChoose_le_of_nonneg (A : ℕ) {p t : ℤ} (hp : 0 ≤ p) (ht : 0 ≤ t) :
    halfChoose A ((A : ℤ) + p + t) ≤ halfChoose A ((A : ℤ) + p - t) := by
  unfold halfChoose
  by_cases h1 : 0 ≤ (A : ℤ) + p + t ∧ ((A : ℤ) + p + t) % 2 = 0
  · have hmod : ((A : ℤ) + p - t) % 2 = 0 := by omega
    by_cases h2 : 0 ≤ (A : ℤ) + p - t
    · simp only [h1, h2, hmod, and_self, ↓reduceIte]
      have hclos : |(2 * (((A : ℤ) + p - t) / 2).toNat - (A : ℤ))| ≤
          |(2 * (((A : ℤ) + p + t) / 2).toNat - (A : ℤ))| := by
        have e1 : 2 * ((((A : ℤ) + p - t) / 2).toNat : ℤ) - A = p - t := by omega
        have e2 : 2 * ((((A : ℤ) + p + t) / 2).toNat : ℤ) - A = p + t := by omega
        rw [e1, e2]
        rw [abs_of_nonneg (by omega : 0 ≤ p + t)]
        exact abs_le.mpr ⟨by omega, by omega⟩
      exact_mod_cast choose_le_of_closer A _ _ hclos
    · -- `A + p - t < 0` => `A + p + t > 2 * A`! So RHS = 0 and LHS = `C(A, > A) = 0`!
      simp only [h1, h2, false_and, ↓reduceIte]
      have hgt : A < (((A : ℤ) + p + t) / 2).toNat := by omega
      rw [Nat.choose_eq_zero_of_lt hgt]; norm_num
  · simp only [h1, ↓reduceIte]
    split_ifs <;> positivity

/-- **3-Vertex Triangle Algebraic Inequality**:
For any `A, B, C : ℕ` and `p, q : ℤ` with `0 ≤ p` and `0 ≤ q`:
`∑_{z=0}^C C(C, z) * halfChoose A (A + p + (2z - C)) * halfChoose B (B + q - (2z - C))`
`≤ ∑_{z=0}^C C(C, z) * halfChoose A (A + p + (2z - C)) * halfChoose B (B + q + (2z - C))`.
Proved by pairing `z` with `C - z` and factoring each pair as
`C(C, z) * (a(p - t) - a(p + t)) * (b(q - t) - b(q + t)) ≥ 0`! -/
theorem triangle_binomial_sum_le (A B C : ℕ) {p q : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (∑ z ∈ Finset.range (C + 1),
      (Nat.choose C z : ℝ) *
        halfChoose A ((A : ℤ) + p + (2 * (z : ℤ) - C)) *
        halfChoose B ((B : ℤ) + q - (2 * (z : ℤ) - C))) ≤
    (∑ z ∈ Finset.range (C + 1),
      (Nat.choose C z : ℝ) *
        halfChoose A ((A : ℤ) + p + (2 * (z : ℤ) - C)) *
        halfChoose B ((B : ℤ) + q + (2 * (z : ℤ) - C))) := by
  let L : ℕ → ℝ := fun z =>
    (Nat.choose C z : ℝ) *
      halfChoose A ((A : ℤ) + p + (2 * (z : ℤ) - C)) *
      halfChoose B ((B : ℤ) + q - (2 * (z : ℤ) - C))
  let R : ℕ → ℝ := fun z =>
    (Nat.choose C z : ℝ) *
      halfChoose A ((A : ℤ) + p + (2 * (z : ℤ) - C)) *
      halfChoose B ((B : ℤ) + q + (2 * (z : ℤ) - C))
  change ∑ z ∈ Finset.range (C + 1), L z ≤ ∑ z ∈ Finset.range (C + 1), R z
  -- Double both sums and pair `z` with `C - z`!
  have hrev (F : ℕ → ℝ) :
      ∑ z ∈ Finset.range (C + 1), F z = ∑ z ∈ Finset.range (C + 1), F (C - z) := by
    refine Finset.sum_bij (fun z _ => C - z) ?_ ?_ ?_ ?_
    · intro z hz; simp only [Finset.mem_range] at hz ⊢; omega
    · intro z₁ hz₁ z₂ hz₂ heq; simp only [Finset.mem_range] at hz₁ hz₂; omega
    · intro z hz; refine ⟨C - z, ?_, ?_⟩
      · simp only [Finset.mem_range] at hz ⊢; omega
      · simp only [Finset.mem_range] at hz; omega
    · intro z hz; simp only [Finset.mem_range] at hz; congr 1; omega
  have h2L : 2 * ∑ z ∈ Finset.range (C + 1), L z =
      ∑ z ∈ Finset.range (C + 1), (L z + L (C - z)) := by
    rw [two_mul, Finset.sum_add_distrib, ← hrev L]
  have h2R : 2 * ∑ z ∈ Finset.range (C + 1), R z =
      ∑ z ∈ Finset.range (C + 1), (R z + R (C - z)) := by
    rw [two_mul, Finset.sum_add_distrib, ← hrev R]
  suffices h : ∑ z ∈ Finset.range (C + 1), (L z + L (C - z)) ≤
      ∑ z ∈ Finset.range (C + 1), (R z + R (C - z)) by linarith
  refine Finset.sum_le_sum fun z hz => ?_
  have hzC : z ≤ C := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
  have hsymC : (Nat.choose C (C - z) : ℝ) = (Nat.choose C z : ℝ) := by
    exact_mod_cast Nat.choose_symm hzC
  have hneg : 2 * ((C - z : ℕ) : ℤ) - (C : ℤ) = -(2 * (z : ℤ) - (C : ℤ)) := by omega
  set t : ℤ := 2 * (z : ℤ) - (C : ℤ)
  have hLz : L z = (Nat.choose C z : ℝ) * halfChoose A ((A : ℤ) + p + t) * halfChoose B ((B : ℤ) + q - t) := rfl
  have hLcz : L (C - z) = (Nat.choose C z : ℝ) * halfChoose A ((A : ℤ) + p - t) * halfChoose B ((B : ℤ) + q + t) := by
    dsimp only [L]; rw [hsymC, hneg]
    have e1 : (A : ℤ) + p + -t = (A : ℤ) + p - t := by omega
    have e2 : (B : ℤ) + q - -t = (B : ℤ) + q + t := by omega
    rw [e1, e2]
  have hRz : R z = (Nat.choose C z : ℝ) * halfChoose A ((A : ℤ) + p + t) * halfChoose B ((B : ℤ) + q + t) := rfl
  have hRcz : R (C - z) = (Nat.choose C z : ℝ) * halfChoose A ((A : ℤ) + p - t) * halfChoose B ((B : ℤ) + q - t) := by
    dsimp only [R]; rw [hsymC, hneg]
    have e1 : (A : ℤ) + p + -t = (A : ℤ) + p - t := by omega
    have e2 : (B : ℤ) + q + -t = (B : ℤ) + q - t := by omega
    rw [e1, e2]
  rw [hLz, hLcz, hRz, hRcz]
  have hfact :
      (Nat.choose C z : ℝ) * halfChoose A ((A : ℤ) + p + t) * halfChoose B ((B : ℤ) + q + t) +
      (Nat.choose C z : ℝ) * halfChoose A ((A : ℤ) + p - t) * halfChoose B ((B : ℤ) + q - t) -
      ((Nat.choose C z : ℝ) * halfChoose A ((A : ℤ) + p + t) * halfChoose B ((B : ℤ) + q - t) +
       (Nat.choose C z : ℝ) * halfChoose A ((A : ℤ) + p - t) * halfChoose B ((B : ℤ) + q + t)) =
      (Nat.choose C z : ℝ) *
        (halfChoose A ((A : ℤ) + p - t) - halfChoose A ((A : ℤ) + p + t)) *
        (halfChoose B ((B : ℤ) + q - t) - halfChoose B ((B : ℤ) + q + t)) := by ring
  suffices hnonneg :
      0 ≤ (Nat.choose C z : ℝ) *
        (halfChoose A ((A : ℤ) + p - t) - halfChoose A ((A : ℤ) + p + t)) *
        (halfChoose B ((B : ℤ) + q - t) - halfChoose B ((B : ℤ) + q + t)) by linarith
  by_cases ht : 0 ≤ t
  · have hA := halfChoose_le_of_nonneg A hp ht
    have hB := halfChoose_le_of_nonneg B hq ht
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith)
  · have hnt : 0 ≤ -t := by omega
    have hA := halfChoose_le_of_nonneg A hp hnt
    have hB := halfChoose_le_of_nonneg B hq hnt
    have eA1 : (A : ℤ) + p + -t = (A : ℤ) + p - t := by omega
    have eA2 : (A : ℤ) + p - -t = (A : ℤ) + p + t := by omega
    have eB1 : (B : ℤ) + q + -t = (B : ℤ) + q - t := by omega
    have eB2 : (B : ℤ) + q - -t = (B : ℤ) + q + t := by omega
    rw [eA1, eA2] at hA; rw [eB1, eB2] at hB
    have hprod : 0 ≤ (halfChoose A ((A : ℤ) + p + t) - halfChoose A ((A : ℤ) + p - t)) *
        (halfChoose B ((B : ℤ) + q + t) - halfChoose B ((B : ℤ) + q - t)) :=
      mul_nonneg (by linarith) (by linarith)
    have hsign :
        (halfChoose A ((A : ℤ) + p - t) - halfChoose A ((A : ℤ) + p + t)) *
        (halfChoose B ((B : ℤ) + q - t) - halfChoose B ((B : ℤ) + q + t)) =
        (halfChoose A ((A : ℤ) + p + t) - halfChoose A ((A : ℤ) + p - t)) *
        (halfChoose B ((B : ℤ) + q + t) - halfChoose B ((B : ℤ) + q - t)) := by ring
    rw [mul_assoc, hsign]
    exact mul_nonneg (Nat.cast_nonneg _) hprod

/-! ## Part 2: General Multigraph Splicing with 3 Unbalanced Vertices -/

/-- A labeled multigraph with edge set `E` and vertex set `V`. -/
abbrev MGraph (E V : Type*) := E → Bool → V

/-- Out-degree of vertex `x` under orientation `o : E → Bool`. -/
def mOut {E V : Type*} [Fintype E] [DecidableEq V] (G : MGraph E V) (o : E → Bool) (x : V) : ℕ :=
  ∑ e : E, if G e (o e) = x then 1 else 0

/-- Total degree of vertex `x` (each loop contributes 2). -/
def mDeg {E V : Type*} [Fintype E] [DecidableEq V] (G : MGraph E V) (x : V) : ℕ :=
  ∑ e : E, ((if G e false = x then 1 else 0) + (if G e true = x then 1 else 0))

/-- Number of orientations of `G` achieving exact out-degree vector `d : V → ℕ`. -/
def exactOrient {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (G : MGraph E V) (d : V → ℕ) : ℝ :=
  ∑ o : E → Bool, if ∀ x : V, mOut G o x = d x then (1 : ℝ) else 0

lemma mOut_sum_eq_card {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (G : MGraph E V) (o : E → Bool) :
    ∑ x : V, mOut G o x = Fintype.card E := by
  unfold mOut
  rw [Finset.sum_comm]
  simp

lemma mDeg_sum_eq_two_card {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (G : MGraph E V) :
    ∑ x : V, mDeg G x = 2 * Fintype.card E := by
  unfold mDeg
  rw [Finset.sum_comm]
  have h1 (e : E) : ∑ x : V, ((if G e false = x then 1 else 0) + (if G e true = x then 1 else 0)) = 2 := by
    rw [Finset.sum_add_distrib]; simp
  simp [h1, mul_comm]

/-- Reindexing edges by an equivalence `e : E' ≃ E` preserves `exactOrient` and `mDeg`. -/
lemma mDeg_equiv {E E' V : Type*} [Fintype E] [Fintype E'] [DecidableEq V]
    (G : MGraph E V) (e : E' ≃ E) (x : V) :
    mDeg (fun i b => G (e i) b) x = mDeg G x :=
  Equiv.sum_comp e (fun i => (if G i false = x then 1 else 0) + (if G i true = x then 1 else 0))

lemma exactOrient_equiv {E E' V : Type*} [Fintype E] [Fintype E'] [Fintype V] [DecidableEq V]
    (G : MGraph E V) (e : E' ≃ E) (d : V → ℕ) :
    exactOrient (fun i b => G (e i) b) d = exactOrient G d := by
  unfold exactOrient
  let φ : (E' → Bool) ≃ (E → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  rw [← Equiv.sum_comp φ (fun o => if ∀ x, mOut G o x = d x then (1 : ℝ) else 0)]
  refine Finset.sum_congr rfl fun o _ => ?_
  have hout (x : V) : mOut G (φ o) x = mOut (fun i b => G (e i) b) o x := by
    unfold mOut
    rw [← Equiv.sum_comp e (fun i => if G i (φ o i) = x then 1 else 0)]
    simp [φ]
  simp [hout]

/-- Flipping the two endpoints of a subset of edges preserves `exactOrient` and `mDeg`. -/
lemma mDeg_flip {E V : Type*} [Fintype E] [DecidableEq V]
    (G : MGraph E V) (f : E → Bool) (x : V) :
    mDeg (fun e b => G e (if f e then !b else b)) x = mDeg G x := by
  unfold mDeg
  refine Finset.sum_congr rfl fun e _ => ?_
  cases h : f e <;> simp [h, add_comm]

lemma exactOrient_flip {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (G : MGraph E V) (f : E → Bool) (d : V → ℕ) :
    exactOrient (fun e b => G e (if f e then !b else b)) d = exactOrient G d := by
  unfold exactOrient
  let φ : (E → Bool) ≃ (E → Bool) :=
    { toFun := fun o e => if f e then !(o e) else o e
      invFun := fun o e => if f e then !(o e) else o e
      left_inv := fun o => by funext e; cases h1 : o e <;> cases h2 : f e <;> simp [h1, h2]
      right_inv := fun o => by funext e; cases h1 : o e <;> cases h2 : f e <;> simp [h1, h2] }
  exact Fintype.sum_equiv φ _ _ fun o => rfl

/-- Removing a single self-loop at vertex `v` multiplies `exactOrient` by `2` (when `1 ≤ d v`). -/
lemma exactOrient_remove_loop {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (G : MGraph (Unit ⊕ E) V) (v : V) (hloop : G (.inl ()) false = v ∧ G (.inl ()) true = v)
    (d : V → ℕ) (hdv : 1 ≤ d v) :
    exactOrient G d = 2 * exactOrient (fun e b => G (.inr e) b) (Function.update d v (d v - 1)) := by
  unfold exactOrient
  let φ : (Bool × (E → Bool)) ≃ (Unit ⊕ E → Bool) :=
    { toFun := fun ⟨b, o⟩ x => match x with | .inl () => b | .inr e => o e
      invFun := fun o => (o (.inl ()), fun e => o (.inr e))
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun o => by funext x; cases x with | inl u => cases u; rfl | inr e => rfl }
  trans ∑ p : Bool × (E → Bool), if ∀ x : V, mOut G (φ p) x = d x then (1 : ℝ) else 0
  · convert (Fintype.sum_equiv φ
      (fun p => if ∀ x : V, mOut G (φ p) x = d x then (1 : ℝ) else 0)
      (fun o => if ∀ x : V, mOut G o x = d x then (1 : ℝ) else 0)
      (fun _ => rfl)).symm
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have hout (b : Bool) (o : E → Bool) (x : V) :
      mOut G (φ (b, o)) x = (if x = v then 1 else 0) + mOut (fun e b' => G (.inr e) b') o x := by
    unfold mOut
    rw [Fintype.sum_sum_type, Fintype.sum_unique]
    cases b <;> simp [φ, hloop.1, hloop.2, eq_comm]
  have hiff (b : Bool) (o : E → Bool) :
      (∀ x, mOut G (φ (b, o)) x = d x) ↔
        ∀ x, mOut (fun e b' => G (.inr e) b') o x = Function.update d v (d v - 1) x := by
    constructor <;> intro h x <;> have hx := h x <;> rw [hout] at *
    · by_cases hxv : x = v
      · subst hxv; simp only [↓reduceIte, Function.update_self] at hx ⊢; omega
      · simp only [hxv, ↓reduceIte, zero_add, Function.update_of_ne hxv] at hx ⊢; exact hx
    · by_cases hxv : x = v
      · subst hxv; simp only [↓reduceIte, Function.update_self] at hx ⊢; omega
      · simp only [hxv, ↓reduceIte, zero_add, Function.update_of_ne hxv] at hx ⊢; exact hx
  simp only [hiff]
  ring

/-- Helper: count of `k`-element subsets of `Fin m` equals `Nat.choose m k`. -/
lemma card_orient_fin_eq_choose (m k : ℕ) :
    (∑ o : Fin m → Bool, if (∑ i : Fin m, if o i = true then 1 else 0) = k then (1 : ℝ) else 0) =
      (Nat.choose m k : ℝ) := by
  have hbij : (Finset.univ.filter fun o : Fin m → Bool =>
      (∑ i : Fin m, if o i = true then 1 else 0) = k).card = Nat.choose m k := by
    calc (Finset.univ.filter fun o : Fin m → Bool =>
            (∑ i : Fin m, if o i = true then 1 else 0) = k).card
        = ((Finset.univ : Finset (Fin m)).powersetCard k).card := by
          refine Finset.card_bij (fun o _ => Finset.univ.filter fun i => o i = true) ?_ ?_ ?_
          · intro o ho
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
            rw [Finset.mem_powersetCard]
            refine ⟨Finset.subset_univ _, ?_⟩
            rw [Finset.card_filter]; exact ho
          · intro o₁ _ o₂ _ heq
            funext i
            have hi : i ∈ Finset.univ.filter (fun j => o₁ j = true) ↔
                i ∈ Finset.univ.filter (fun j => o₂ j = true) := by rw [heq]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            cases h1 : o₁ i <;> cases h2 : o₂ i <;> simp_all
          · intro S hS
            rw [Finset.mem_powersetCard] at hS
            refine ⟨fun i => decide (i ∈ S), ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [← Finset.card_filter]
              convert hS.2
              ext i; simp
            · ext i; simp
      _ = Nat.choose m k := by simp
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hbij]

/-- Exact orientation count on a 3-vertex triangle graph `G` with `(A, B, C)` edges
between `(0, 1), (0, 2), (1, 2)` equals the binomial sum over `z ∈ range (C + 1)`! -/
lemma exactOrient_triangle (A B C : ℕ) (d0 d1 d2 : ℕ)
    (hsum : d0 + d1 + d2 = A + B + C)
    (G : MGraph (Fin A ⊕ Fin B ⊕ Fin C) (Fin 3))
    (hA : ∀ e, G (.inl e) false = 0 ∧ G (.inl e) true = 1)
    (hB : ∀ e, G (.inr (.inl e)) false = 0 ∧ G (.inr (.inl e)) true = 2)
    (hC : ∀ e, G (.inr (.inr e)) false = 1 ∧ G (.inr (.inr e)) true = 2) :
    exactOrient G ![d0, d1, d2] =
      ∑ z ∈ Finset.range (C + 1),
        (Nat.choose C z : ℝ) *
          halfChoose A ((A : ℤ) + ((A + C : ℤ) - 2 * d1) - (2 * (z : ℤ) - C)) *
          halfChoose B ((B : ℤ) + ((B + C : ℤ) - 2 * d2) + (2 * (z : ℤ) - C)) := by
  unfold exactOrient
  let φ : ((Fin A → Bool) × (Fin B → Bool) × (Fin C → Bool)) ≃ (Fin A ⊕ Fin B ⊕ Fin C → Bool) :=
    { toFun := fun ⟨oA, oB, oC⟩ e => match e with
        | .inl i => oA i
        | .inr (.inl j) => oB j
        | .inr (.inr k) => oC k
      invFun := fun o => (fun i => o (.inl i), fun j => o (.inr (.inl j)), fun k => o (.inr (.inr k)))
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun o => by funext e; rcases e with i | j | k <;> rfl }
  trans ∑ p : (Fin A → Bool) × (Fin B → Bool) × (Fin C → Bool),
      if ∀ x : Fin 3, mOut G (φ p) x = ![d0, d1, d2] x then (1 : ℝ) else 0
  · convert (Fintype.sum_equiv φ
      (fun p => if ∀ x : Fin 3, mOut G (φ p) x = ![d0, d1, d2] x then (1 : ℝ) else 0)
      (fun o => if ∀ x : Fin 3, mOut G o x = ![d0, d1, d2] x then (1 : ℝ) else 0)
      (fun _ => rfl)).symm
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  -- Count orientations by `x = #{oA = false}` (0 → 1), `y = #{oB = false}` (0 → 2), `z = #{oC = true}` (2 → 1, wait: `false` = 1, `true` = 2)!
  -- Out-degrees:
  --   out(0) = x + y
  --   out(1) = (A - x) + (C - z)
  --   out(2) = (B - y) + z
  -- where x = #{i | oA i = false}, y = #{j | oB j = false}, z = #{k | oC k = true}!
  let cntF {m : ℕ} (o : Fin m → Bool) : ℕ := ∑ i : Fin m, if o i = false then 1 else 0
  let cntT {m : ℕ} (o : Fin m → Bool) : ℕ := ∑ i : Fin m, if o i = true then 1 else 0
  have hFT {m : ℕ} (o : Fin m → Bool) : cntF o + cntT o = m := by
    dsimp only [cntF, cntT]
    rw [← Finset.sum_add_distrib]
    have h1 (i : Fin m) : (if o i = false then 1 else 0) + (if o i = true then 1 else 0) = 1 := by
      cases o i <;> rfl
    simp [h1]
  have hout0 (oA : Fin A → Bool) (oB : Fin B → Bool) (oC : Fin C → Bool) :
      mOut G (φ (oA, oB, oC)) 0 = cntF oA + cntF oB := by
    unfold mOut; rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have sA : (∑ i : Fin A, if G (.inl i) (oA i) = 0 then 1 else 0) = cntF oA :=
      Finset.sum_congr rfl fun i _ => by cases oA i <;> simp [(hA i).1, (hA i).2]
    have sB : (∑ j : Fin B, if G (.inr (.inl j)) (oB j) = 0 then 1 else 0) = cntF oB :=
      Finset.sum_congr rfl fun j _ => by cases oB j <;> simp [(hB j).1, (hB j).2]
    have sC : (∑ k : Fin C, if G (.inr (.inr k)) (oC k) = 0 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by cases oC k <;> simp [(hC k).1, (hC k).2]
    simp only [φ, Equiv.coe_fn_mk, sA, sB, sC, add_zero]
  have hout1 (oA : Fin A → Bool) (oB : Fin B → Bool) (oC : Fin C → Bool) :
      mOut G (φ (oA, oB, oC)) 1 = cntT oA + cntF oC := by
    unfold mOut; rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have sA : (∑ i : Fin A, if G (.inl i) (oA i) = 1 then 1 else 0) = cntT oA :=
      Finset.sum_congr rfl fun i _ => by cases oA i <;> simp [(hA i).1, (hA i).2]
    have sB : (∑ j : Fin B, if G (.inr (.inl j)) (oB j) = 1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by cases oB j <;> simp [(hB j).1, (hB j).2]
    have sC : (∑ k : Fin C, if G (.inr (.inr k)) (oC k) = 1 then 1 else 0) = cntF oC :=
      Finset.sum_congr rfl fun k _ => by cases oC k <;> simp [(hC k).1, (hC k).2]
    simp only [φ, Equiv.coe_fn_mk, sA, sB, sC, zero_add]
  have hout2 (oA : Fin A → Bool) (oB : Fin B → Bool) (oC : Fin C → Bool) :
      mOut G (φ (oA, oB, oC)) 2 = cntT oB + cntT oC := by
    unfold mOut; rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have sA : (∑ i : Fin A, if G (.inl i) (oA i) = 2 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by cases oA i <;> simp [(hA i).1, (hA i).2]
    have sB : (∑ j : Fin B, if G (.inr (.inl j)) (oB j) = 2 then 1 else 0) = cntT oB :=
      Finset.sum_congr rfl fun j _ => by cases oB j <;> simp [(hB j).1, (hB j).2]
    have sC : (∑ k : Fin C, if G (.inr (.inr k)) (oC k) = 2 then 1 else 0) = cntT oC :=
      Finset.sum_congr rfl fun k _ => by cases oC k <;> simp [(hC k).1, (hC k).2]
    simp only [φ, Equiv.coe_fn_mk, sA, sB, sC, zero_add]
  -- Reorder sums so `oC` is outermost, then group by `z = cntT oC`!
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext oB; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  -- Now outer sum is `oC`, middle is `oA`, inner is `oB`.
  have hcond (oA : Fin A → Bool) (oB : Fin B → Bool) (oC : Fin C → Bool) :
      (∀ x : Fin 3, mOut G (φ (oA, oB, oC)) x = ![d0, d1, d2] x) ↔
        (cntT oA + (C - cntT oC) = d1 ∧ cntT oB + cntT oC = d2) := by
    have hA' := hFT oA; have hB' := hFT oB; have hC' := hFT oC
    constructor
    · intro h
      have h1 := h 1; have h2 := h 2
      rw [hout1] at h1; rw [hout2] at h2
      have hv1 : (![d0, d1, d2] : Fin 3 → ℕ) 1 = d1 := rfl
      have hv2 : (![d0, d1, d2] : Fin 3 → ℕ) 2 = d2 := rfl
      rw [hv1] at h1; rw [hv2] at h2
      omega
    · rintro ⟨h1, h2⟩ x
      fin_cases x
      · change mOut G (φ (oA, oB, oC)) 0 = d0; rw [hout0]; omega
      · change mOut G (φ (oA, oB, oC)) 1 = d1; rw [hout1]; omega
      · change mOut G (φ (oA, oB, oC)) 2 = d2; rw [hout2]; omega
  simp_rw [hcond]
  -- Partition `oC` by `z = cntT oC ∈ Finset.range (C + 1)`!
  have hpart : ∀ oC : Fin C → Bool, cntT oC ∈ Finset.range (C + 1) := fun oC => by
    have := hFT oC; simp only [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to (fun oC _ => hpart oC)]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hzC : z ≤ C := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
  -- For every `oC` with `cntT oC = z`, the inner sum over `(oA, oB)` depends only on `z`!
  have hinner (oC : Fin C → Bool) (hoC : cntT oC = z) :
      (∑ oA : Fin A → Bool, ∑ oB : Fin B → Bool,
        if cntT oA + (C - cntT oC) = d1 ∧ cntT oB + cntT oC = d2 then (1 : ℝ) else 0) =
      halfChoose A ((A : ℤ) + ((A + C : ℤ) - 2 * d1) - (2 * (z : ℤ) - C)) *
        halfChoose B ((B : ℤ) + ((B + C : ℤ) - 2 * d2) + (2 * (z : ℤ) - C)) := by
    rw [hoC]
    have hsplit :
        (∑ oA : Fin A → Bool, ∑ oB : Fin B → Bool,
          if cntT oA + (C - z) = d1 ∧ cntT oB + z = d2 then (1 : ℝ) else 0) =
        (∑ oA : Fin A → Bool, if cntT oA + (C - z) = d1 then (1 : ℝ) else 0) *
        (∑ oB : Fin B → Bool, if cntT oB + z = d2 then (1 : ℝ) else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun oA _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun oB _ => ?_
      split_ifs <;> simp_all
    rw [hsplit]
    congr 1
    · -- Factor A: `cntT oA + (C - z) = d1` iff `cntT oA = d1 - (C - z)`
      -- `A + (A + C - 2 d1) - (2 z - C) = 2 * (A + C - d1 - z)` = `2 * (A - (d1 - (C - z)))`!
      have hnum : (A : ℤ) + ((A + C : ℤ) - 2 * d1) - (2 * (z : ℤ) - C) =
          2 * ((A : ℤ) + C - d1 - z) := by omega
      rw [hnum]
      by_cases h1 : C - z ≤ d1 ∧ d1 ≤ A + (C - z)
      · have heq_cond : ∀ oA : Fin A → Bool, (cntT oA + (C - z) = d1) ↔ cntT oA = d1 - (C - z) :=
          fun oA => by omega
        simp_rw [heq_cond]
        rw [card_orient_fin_eq_choose A (d1 - (C - z))]
        unfold halfChoose
        have hpos : 0 ≤ 2 * ((A : ℤ) + C - d1 - z) ∧ (2 * ((A : ℤ) + C - d1 - z)) % 2 = 0 :=
          ⟨by omega, by omega⟩
        simp only [hpos, and_self, ↓reduceIte]
        have hk : (2 * ((A : ℤ) + C - d1 - z) / 2).toNat = A - (d1 - (C - z)) := by omega
        rw [hk, Nat.choose_symm (by omega)]
      · have hzero : ∀ oA : Fin A → Bool, ¬ (cntT oA + (C - z) = d1) := fun oA => by
          have := hFT oA; omega
        simp_rw [hzero, if_false, Finset.sum_const_zero]
        unfold halfChoose
        by_cases hpos : 0 ≤ 2 * ((A : ℤ) + C - d1 - z) ∧ (2 * ((A : ℤ) + C - d1 - z)) % 2 = 0
        · simp only [hpos, and_self, ↓reduceIte]
          have hgt : A < (2 * ((A : ℤ) + C - d1 - z) / 2).toNat := by omega
          rw [Nat.choose_eq_zero_of_lt hgt]; norm_num
        · rw [if_neg hpos]
    · -- Factor B: `cntT oB + z = d2` iff `cntT oB = d2 - z`
      -- `B + (B + C - 2 d2) + (2 z - C) = 2 * (B - d2 + z)` = `2 * (B - (d2 - z))`!
      have hnum : (B : ℤ) + ((B + C : ℤ) - 2 * d2) + (2 * (z : ℤ) - C) =
          2 * ((B : ℤ) - d2 + z) := by omega
      rw [hnum]
      by_cases h2 : z ≤ d2 ∧ d2 ≤ B + z
      · have heq_cond : ∀ oB : Fin B → Bool, (cntT oB + z = d2) ↔ cntT oB = d2 - z :=
          fun oB => by omega
        simp_rw [heq_cond]
        rw [card_orient_fin_eq_choose B (d2 - z)]
        unfold halfChoose
        have hpos : 0 ≤ 2 * ((B : ℤ) - d2 + z) ∧ (2 * ((B : ℤ) - d2 + z)) % 2 = 0 :=
          ⟨by omega, by omega⟩
        simp only [hpos, and_self, ↓reduceIte]
        have hk : (2 * ((B : ℤ) - d2 + z) / 2).toNat = B - (d2 - z) := by omega
        rw [hk, Nat.choose_symm (by omega)]
      · have hzero : ∀ oB : Fin B → Bool, ¬ (cntT oB + z = d2) := fun oB => by
          have := hFT oB; omega
        simp_rw [hzero, if_false, Finset.sum_const_zero]
        unfold halfChoose
        by_cases hpos : 0 ≤ 2 * ((B : ℤ) - d2 + z) ∧ (2 * ((B : ℤ) - d2 + z)) % 2 = 0
        · simp only [hpos, and_self, ↓reduceIte]
          have hgt : B < (2 * ((B : ℤ) - d2 + z) / 2).toNat := by omega
          rw [Nat.choose_eq_zero_of_lt hgt]; norm_num
        · rw [if_neg hpos]
  -- Pull the constant inner sum out of the `oC` fiber, whose cardinality is `C(C, z)`!
  have hsum_fiber :
      (∑ oC ∈ Finset.univ.filter (fun oC : Fin C → Bool => cntT oC = z),
        ∑ oA : Fin A → Bool, ∑ oB : Fin B → Bool,
          if cntT oA + (C - cntT oC) = d1 ∧ cntT oB + cntT oC = d2 then (1 : ℝ) else 0) =
      (∑ oC ∈ Finset.univ.filter (fun oC : Fin C → Bool => cntT oC = z), (1 : ℝ)) *
        (halfChoose A ((A : ℤ) + ((A + C : ℤ) - 2 * d1) - (2 * (z : ℤ) - C)) *
         halfChoose B ((B : ℤ) + ((B + C : ℤ) - 2 * d2) + (2 * (z : ℤ) - C))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun oC hoC => ?_
    rw [one_mul, hinner oC (Finset.mem_filter.mp hoC).2]
  conv_lhs => arg 2; ext oC; rw [Finset.sum_comm]
  rw [hsum_fiber]
  have hcardC : (∑ oC ∈ Finset.univ.filter (fun oC : Fin C → Bool => cntT oC = z), (1 : ℝ)) =
      (Nat.choose C z : ℝ) := by
    rw [Finset.sum_filter]
    exact card_orient_fin_eq_choose C z
  rw [hcardC, mul_assoc]

/-- **3-Vertex Triangle Orientation Inequality**:
On a triangle graph with `(A, B, C)` edges between `(0, 1), (0, 2), (1, 2)`,
comparing LHS out-degrees `(d0L, d1, d2L)` vs RHS `(d0R, d1, d2R)` with `2 * d1 ≤ A + C`,
`d2L + d2R = B + C`, `d2L ≤ d2R`, and `d0L + d1 + d2L = A + B + C = d0R + d1 + d2R`:
`exactOrient G ![d0L, d1, d2L] ≤ exactOrient G ![d0R, d1, d2R]`. -/
theorem triangle_orientation_ineq (A B C d0L d0R d1 d2L d2R : ℕ)
    (hsumL : d0L + d1 + d2L = A + B + C) (hsumR : d0R + d1 + d2R = A + B + C)
    (h1 : 2 * d1 ≤ A + C) (h2sum : d2L + d2R = B + C) (h2le : d2L ≤ d2R)
    (G : MGraph (Fin A ⊕ Fin B ⊕ Fin C) (Fin 3))
    (hA : ∀ e, G (.inl e) false = 0 ∧ G (.inl e) true = 1)
    (hB : ∀ e, G (.inr (.inl e)) false = 0 ∧ G (.inr (.inl e)) true = 2)
    (hC : ∀ e, G (.inr (.inr e)) false = 1 ∧ G (.inr (.inr e)) true = 2) :
    exactOrient G ![d0L, d1, d2L] ≤ exactOrient G ![d0R, d1, d2R] := by
  rw [exactOrient_triangle A B C d0L d1 d2L hsumL G hA hB hC,
      exactOrient_triangle A B C d0R d1 d2R hsumR G hA hB hC]
  -- Reindex `z ↦ C - z` on both sums so `-(2z - C)` becomes `+(2z - C)`!
  have hreidx (F : ℕ → ℝ) :
      ∑ z ∈ Finset.range (C + 1), F z = ∑ z ∈ Finset.range (C + 1), F (C - z) := by
    refine Finset.sum_bij (fun z _ => C - z) ?_ ?_ ?_ ?_
    · intro z hz; simp only [Finset.mem_range] at hz ⊢; omega
    · intro z₁ hz₁ z₂ hz₂ heq; simp only [Finset.mem_range] at hz₁ hz₂; omega
    · intro z hz; refine ⟨C - z, ?_, ?_⟩
      · simp only [Finset.mem_range] at hz ⊢; omega
      · simp only [Finset.mem_range] at hz; omega
    · intro z hz; simp only [Finset.mem_range] at hz; congr 1; omega
  rw [hreidx (fun z => (Nat.choose C z : ℝ) *
        halfChoose A ((A : ℤ) + ((A + C : ℤ) - 2 * d1) - (2 * (z : ℤ) - C)) *
        halfChoose B ((B : ℤ) + ((B + C : ℤ) - 2 * d2L) + (2 * (z : ℤ) - C))),
      hreidx (fun z => (Nat.choose C z : ℝ) *
        halfChoose A ((A : ℤ) + ((A + C : ℤ) - 2 * d1) - (2 * (z : ℤ) - C)) *
        halfChoose B ((B : ℤ) + ((B + C : ℤ) - 2 * d2R) + (2 * (z : ℤ) - C)))]
  set p : ℤ := (A + C : ℤ) - 2 * d1
  set q : ℤ := (B + C : ℤ) - 2 * d2L
  have hp : 0 ≤ p := by omega
  have hq : 0 ≤ q := by omega
  have hLHS :
      (∑ z ∈ Finset.range (C + 1),
        (Nat.choose C (C - z) : ℝ) *
          halfChoose A ((A : ℤ) + p - (2 * ((C - z : ℕ) : ℤ) - C)) *
          halfChoose B ((B : ℤ) + q + (2 * ((C - z : ℕ) : ℤ) - C))) =
      ∑ z ∈ Finset.range (C + 1),
        (Nat.choose C z : ℝ) *
          halfChoose A ((A : ℤ) + p + (2 * (z : ℤ) - C)) *
          halfChoose B ((B : ℤ) + q - (2 * (z : ℤ) - C)) := by
    refine Finset.sum_congr rfl fun z hz => ?_
    have hzC : z ≤ C := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
    have hsymC : (Nat.choose C (C - z) : ℝ) = (Nat.choose C z : ℝ) := by
      exact_mod_cast Nat.choose_symm hzC
    rw [hsymC]
    congr 1
    · congr 1; congr 1; omega
    · congr 1; omega
  have hRHS :
      (∑ z ∈ Finset.range (C + 1),
        (Nat.choose C (C - z) : ℝ) *
          halfChoose A ((A : ℤ) + p - (2 * ((C - z : ℕ) : ℤ) - C)) *
          halfChoose B ((B : ℤ) + ((B + C : ℤ) - 2 * d2R) + (2 * ((C - z : ℕ) : ℤ) - C))) =
      ∑ z ∈ Finset.range (C + 1),
        (Nat.choose C z : ℝ) *
          halfChoose A ((A : ℤ) + p + (2 * (z : ℤ) - C)) *
          halfChoose B ((B : ℤ) + q + (2 * (z : ℤ) - C)) := by
    refine Finset.sum_congr rfl fun z hz => ?_
    have hzC : z ≤ C := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
    have hsymC : (Nat.choose C (C - z) : ℝ) = (Nat.choose C z : ℝ) := by
      exact_mod_cast Nat.choose_symm hzC
    rw [hsymC]
    congr 1
    · congr 1; congr 1; omega
    · rw [← halfChoose_symm B]
      congr 1; omega
  rw [hLHS, hRHS]
  exact triangle_binomial_sum_le A B C hp hq

/-- Count of permutations `π : Perm (Fin k ⊕ Fin k)` that pair every `i : Fin k` with opposite bits
under `o : Fin k ⊕ Fin k → Bool`. -/
def validPairings (k : ℕ) (o : Fin k ⊕ Fin k → Bool) : ℕ :=
  (Finset.univ.filter fun π : Equiv.Perm (Fin k ⊕ Fin k) =>
    ∀ i : Fin k, o (π (.inl i)) ≠ o (π (.inr i))).card

/-- Helper: `validPairings k o` is constant across all `o` with exactly `k` true bits, and positive! -/
lemma validPairings_eq_const (k : ℕ) (o : Fin k ⊕ Fin k → Bool)
    (ho : (Finset.univ.filter fun j : Fin k ⊕ Fin k => o j = true).card = k) :
    validPairings k o = validPairings k (fun j => match j with | .inl _ => true | .inr _ => false) := by
  let o₀ : Fin k ⊕ Fin k → Bool := fun j => match j with | .inl _ => true | .inr _ => false
  -- Build a permutation `σ : Perm (Fin k ⊕ Fin k)` such that `o ∘ σ = o₀`!
  let S : Finset (Fin k ⊕ Fin k) := Finset.univ.filter fun j => o j = true
  have hScard : Fintype.card S = k := by rw [Fintype.card_coe]; exact ho
  have hScompl : Fintype.card {j : Fin k ⊕ Fin k // j ∉ S} = k := by
    have h1 := Fintype.card_subtype_compl (fun j : Fin k ⊕ Fin k => j ∈ S)
    have h2 : Fintype.card (Fin k ⊕ Fin k) = k + k := by simp
    omega
  let eT : Fin k ≃ S := (Fintype.equivFinOfCardEq hScard).symm
  let eF : Fin k ≃ {j : Fin k ⊕ Fin k // j ∉ S} := (Fintype.equivFinOfCardEq hScompl).symm
  let σ : Equiv.Perm (Fin k ⊕ Fin k) :=
    (Equiv.sumCongr eT eF).trans (Equiv.sumCompl (· ∈ S))
  have hσ : ∀ j, o (σ j) = o₀ j := by
    intro j
    rcases j with i | i
    · have hmem : σ (.inl i) ∈ S := (eT i).2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      simpa [o₀] using hmem
    · have hnot : σ (.inr i) ∉ S := (eF i).2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      cases hval : o (σ (.inr i))
      · rfl
      · exact absurd hval hnot
  unfold validPairings
  refine Finset.card_bij (fun π _ => π.trans σ.symm) ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    intro i
    have hi := hπ i
    have h1 := hσ (σ.symm (π (.inl i)))
    have h2 := hσ (σ.symm (π (.inr i)))
    simp only [Equiv.apply_symm_apply] at h1 h2
    simp only [Equiv.trans_apply]
    change o₀ (σ.symm (π (.inl i))) ≠ o₀ (σ.symm (π (.inr i)))
    rw [← h1, ← h2]
    exact hi
  · intro π₁ _ π₂ _ heq
    ext x
    have := Equiv.congr_fun heq x
    simp only [Equiv.trans_apply] at this
    exact σ.symm.injective this
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    refine ⟨τ.trans σ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      simpa [Equiv.trans_apply, hσ] using hτ i
    · ext x; simp

lemma validPairings_pos (k : ℕ) :
    0 < validPairings k (fun j => match j with | .inl _ => true | .inr _ => false) := by
  unfold validPairings
  refine Finset.card_pos.mpr ⟨Equiv.refl _, ?_⟩
  simp

/-- Star-plus-rest multigraph used in balanced-vertex splicing. -/
def starGraph {V R : Type*} (k : ℕ) (x : V) (v : Fin k ⊕ Fin k → V) (Grest : MGraph R V) :
    MGraph ((Fin k ⊕ Fin k) ⊕ R) V := fun e b =>
  match e with
  | .inl i => if b then x else v i
  | .inr r => Grest r b

/-- Spliced multigraph obtained by pairing the `2 * k` edges incident to `x` via `π`. -/
def splicedGraph {V R : Type*} (k : ℕ) (v : Fin k ⊕ Fin k → V) (Grest : MGraph R V)
    (π : Equiv.Perm (Fin k ⊕ Fin k)) : MGraph (Fin k ⊕ R) V := fun e b =>
  match e with
  | .inl i => if b then v (π (.inr i)) else v (π (.inl i))
  | .inr r => Grest r b

/-- **Balanced-Vertex Splicing Identity**:
If vertex `x` has `2 * k` incident edges (none of which are self-loops), indexed as `Fin k ⊕ Fin k`,
and remaining edges `R`, then for any target vector `d` with `d x = k`:
`C_k * exactOrient (starGraph k x v Grest) d = ∑ π, exactOrient (splicedGraph k v Grest π) (update d x 0)`,
where `C_k = validPairings k o₀ > 0` is independent of `G` and `d`! -/
lemma balanced_vertex_splicing {V R : Type*} [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R]
    (k : ℕ) (x : V) (v : Fin k ⊕ Fin k → V) (hv : ∀ i, v i ≠ x)
    (Grest : MGraph R V) (hrest : ∀ e b, Grest e b ≠ x)
    (d : V → ℕ) (hdx : d x = k) :
    (validPairings k (fun j => match j with | .inl _ => true | .inr _ => false) : ℝ) *
        exactOrient (starGraph k x v Grest) d =
      ∑ π : Equiv.Perm (Fin k ⊕ Fin k),
        exactOrient (splicedGraph k v Grest π) (Function.update d x 0) := by
  let G := starGraph k x v Grest
  let Gspliced := splicedGraph k v Grest
  change _ * exactOrient G d = ∑ π, exactOrient (Gspliced π) (Function.update d x 0)
  -- Map `(π, o_s)` to the orientation `lift π o_s` of `G`:
  let lift (π : Equiv.Perm (Fin k ⊕ Fin k)) (os : Fin k ⊕ R → Bool) : (Fin k ⊕ Fin k) ⊕ R → Bool :=
    fun e => match e with
      | .inl j => match π.symm j with
          | .inl i => os (.inl i)
          | .inr i => !(os (.inl i))
      | .inr r => os (.inr r)
  -- For every `(π, os)`:
  -- 1. `mOut G (lift π os) x = k`
  -- 2. For `z ≠ x`: `mOut G (lift π os) z = mOut (Gspliced π) os z`
  have hlift_out_x (π : Equiv.Perm (Fin k ⊕ Fin k)) (os : Fin k ⊕ R → Bool) :
      mOut G (lift π os) x = k := by
    unfold mOut
    rw [Fintype.sum_sum_type]
    have hR0 : (∑ r : R, if G (.inr r) (lift π os (.inr r)) = x then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun r _ => by simp [G, starGraph, hrest r]
    rw [hR0, add_zero]
    rw [← Equiv.sum_comp π (fun j => if G (.inl j) (lift π os (.inl j)) = x then 1 else 0),
        Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    have hpair (i : Fin k) :
        (if G (.inl (π (.inl i))) (lift π os (.inl (π (.inl i)))) = x then 1 else 0) +
        (if G (.inl (π (.inr i))) (lift π os (.inl (π (.inr i)))) = x then 1 else 0) = 1 := by
      simp only [lift, Equiv.symm_apply_apply, G, starGraph]
      cases os (.inl i) <;> simp [hv]
    simp [hpair]
  have hlift_out_ne (π : Equiv.Perm (Fin k ⊕ Fin k)) (os : Fin k ⊕ R → Bool) (z : V) (hz : z ≠ x) :
      mOut G (lift π os) z = mOut (Gspliced π) os z := by
    unfold mOut
    conv_lhs => rw [Fintype.sum_sum_type]
    conv_rhs => rw [Fintype.sum_sum_type]
    congr 1
    rw [← Equiv.sum_comp π (fun j => if G (.inl j) (lift π os (.inl j)) = z then 1 else 0),
        Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [lift, Equiv.symm_apply_apply, G, Gspliced, starGraph, splicedGraph]
    cases os (.inl i) <;> simp [hz.symm]
  have hsp_out_x (π : Equiv.Perm (Fin k ⊕ Fin k)) (os : Fin k ⊕ R → Bool) :
      mOut (Gspliced π) os x = 0 := by
    unfold mOut
    rw [Fintype.sum_sum_type]
    have h1 : (∑ i : Fin k, if Gspliced π (.inl i) (os (.inl i)) = x then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by cases os (.inl i) <;> simp [Gspliced, splicedGraph, hv]
    have h2 : (∑ r : R, if Gspliced π (.inr r) (os (.inr r)) = x then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun r _ => by simp [Gspliced, splicedGraph, hrest r]
    rw [h1, h2]
  have hcond_iff (π : Equiv.Perm (Fin k ⊕ Fin k)) (os : Fin k ⊕ R → Bool) :
      (∀ z, mOut (Gspliced π) os z = Function.update d x 0 z) ↔
        (∀ z, mOut G (lift π os) z = d z) := by
    constructor <;> intro h z
    · by_cases hz : z = x
      · subst hz; rw [hlift_out_x, hdx]
      · rw [hlift_out_ne π os z hz]; simpa [Function.update_of_ne hz] using h z
    · by_cases hz : z = x
      · subst hz; simp [hsp_out_x]
      · rw [Function.update_of_ne hz, ← hlift_out_ne π os z hz]; exact h z
  -- Now double-count over `o : (Fin k ⊕ Fin k) ⊕ R → Bool`!
  unfold exactOrient
  simp_rw [hcond_iff]
  symm
  trans ∑ p : Equiv.Perm (Fin k ⊕ Fin k) × (Fin k ⊕ R → Bool),
      if ∀ z, mOut G (lift p.1 p.2) z = d z then (1 : ℝ) else 0
  · convert (Fintype.sum_prod_type
      (fun p : Equiv.Perm (Fin k ⊕ Fin k) × (Fin k ⊕ R → Bool) =>
        if ∀ z, mOut G (lift p.1 p.2) z = d z then (1 : ℝ) else 0)).symm
  symm
  -- Group `(π, os)` by `lift π os`!
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
    (g := fun p : Equiv.Perm (Fin k ⊕ Fin k) × (Fin k ⊕ R → Bool) => lift p.1 p.2)
    (fun _ _ => Finset.mem_univ _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr (by ext; simp) fun o _ => ?_
  by_cases ho : ∀ z, mOut G o z = d z
  · simp only [ho, ↓reduceIte, mul_one]
    have hfib_sum :
        (∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin k ⊕ Fin k) × (Fin k ⊕ R → Bool) =>
            lift p.1 p.2 = o),
          if ∀ z, mOut G (lift p.1 p.2) z = d z then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun p : Equiv.Perm (Fin k ⊕ Fin k) × (Fin k ⊕ R → Bool) =>
            lift p.1 p.2 = o).card : ℝ) := by
      calc (∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin k ⊕ Fin k) × (Fin k ⊕ R → Bool) =>
              lift p.1 p.2 = o),
            if ∀ z, mOut G (lift p.1 p.2) z = d z then (1 : ℝ) else 0)
          = ∑ _p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin k ⊕ Fin k) × (Fin k ⊕ R → Bool) =>
              lift p.1 p.2 = o), (1 : ℝ) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [(Finset.mem_filter.mp hp).2, if_pos ho]
        _ = ((Finset.univ.filter fun p : Equiv.Perm (Fin k ⊕ Fin k) × (Fin k ⊕ R → Bool) =>
              lift p.1 p.2 = o).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hfib_sum]
    -- Count the fiber: `(π, os)` satisfies `lift π os = o` iff `∀ i, o (inl (π (inl i))) ≠ o (inl (π (inr i)))`
    -- (and `os` is uniquely determined by `π` and `o`!)
    have hox : (Finset.univ.filter fun j : Fin k ⊕ Fin k => o (.inl j) = true).card = k := by
      have hx := ho x
      rw [hdx] at hx
      unfold mOut at hx
      have hx' : (∑ j : Fin k ⊕ Fin k, if G (.inl j) (o (.inl j)) = x then 1 else 0) +
          (∑ r : R, if G (.inr r) (o (.inr r)) = x then 1 else 0) = k := by
        rw [Fintype.sum_sum_type] at hx; exact hx
      have hR0 : (∑ r : R, if G (.inr r) (o (.inr r)) = x then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun r _ => by simp [G, starGraph, hrest r]
      rw [hR0, add_zero] at hx'
      rw [Finset.card_filter]
      convert hx' using 2 with j
      cases o (.inl j) <;> simp [G, starGraph, hv]
    rw [← validPairings_eq_const k (fun j => o (.inl j)) hox]
    unfold validPairings
    simp only [implies_true, ↓reduceIte, mul_one]
    congr 1
    refine Finset.card_bij (fun (π : Equiv.Perm (Fin k ⊕ Fin k)) _ => (π, (fun e : Fin k ⊕ R => match e with
        | .inl i => o (.inl (π (.inl i)))
        | .inr r => o (.inr r) : Fin k ⊕ R → Bool))) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      funext e
      rcases e with j | r
      · dsimp only [lift]
        cases h : π.symm j with
        | inl i =>
          have hj : j = π (.inl i) := by rw [← h, Equiv.apply_symm_apply]
          rw [hj]
        | inr i =>
          have hj : j = π (.inr i) := by rw [← h, Equiv.apply_symm_apply]
          rw [hj]
          have hi := hπ i
          cases h1 : o (.inl (π (.inl i))) <;> cases h2 : o (.inl (π (.inr i))) <;> simp_all
      · rfl
    · intro π₁ _ π₂ _ heq
      exact (Prod.mk.inj heq).1
    · intro ⟨π, os⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨π, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        have h1 := congrFun hp (.inl (π (.inl i)))
        have h2 := congrFun hp (.inl (π (.inr i)))
        simp only [lift, Equiv.symm_apply_apply] at h1 h2
        rw [← h1, ← h2]
        cases os (.inl i) <;> decide
      · refine Prod.ext rfl (funext fun e => ?_)
        rcases e with i | r
        · have h1 := congrFun hp (.inl (π (.inl i)))
          simpa [lift] using h1.symm
        · exact (congrFun hp (.inr r)).symm
  · simp only [ho, ↓reduceIte, mul_zero]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2, if_neg ho]

set_option maxHeartbeats 600000 in
/-- **Main Multigraph Orientation Theorem (3 Unbalanced Vertices)**:
For ANY finite multigraph `G : MGraph E V` with 3 distinct vertices `v₀, v₁, v₂ : V` and two
target out-degree functions `dL, dR : V → ℕ` such that:
- Every `z ∉ {v₀, v₁, v₂}` is balanced: `2 * dL z = mDeg G z ∧ 2 * dR z = mDeg G z`,
- `dL v₁ = dR v₁` and `2 * dL v₁ ≤ mDeg G v₁`,
- `dL v₂ + dR v₂ = mDeg G v₂` and `dL v₂ ≤ dR v₂`,
- `∑ x, dL x = Fintype.card E` and `∑ x, dR x = Fintype.card E`,
we have `exactOrient G dL ≤ exactOrient G dR`! -/
theorem three_vertex_orientation_ineq {V : Type*} [Fintype V] [DecidableEq V]
    (v₀ v₁ v₂ : V) (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂) :
    ∀ (N : ℕ) {E : Type} [Fintype E] (_hcard : Fintype.card E = N)
      (G : MGraph E V) (dL dR : V → ℕ),
      (∀ z, z ≠ v₀ → z ≠ v₁ → z ≠ v₂ → 2 * dL z = mDeg G z ∧ 2 * dR z = mDeg G z) →
      dL v₁ = dR v₁ → 2 * dL v₁ ≤ mDeg G v₁ →
      dL v₂ + dR v₂ = mDeg G v₂ → dL v₂ ≤ dR v₂ →
      ∑ x, dL x = Fintype.card E → ∑ x, dR x = Fintype.card E →
      exactOrient G dL ≤ exactOrient G dR := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro E _ hcard G dL dR hbal h1eq h1le h2sum h2le hsumL hsumR
    -- Case 1: There is a self-loop `e₀` with `G e₀ false = G e₀ true = x`!
    by_cases hloop : ∃ e₀ : E, G e₀ false = G e₀ true
    · obtain ⟨e₀, he₀⟩ := hloop
      set x := G e₀ false
      have he₀' : G e₀ false = x ∧ G e₀ true = x := ⟨rfl, he₀.symm⟩
      -- If `dL x = 0`, then `exactOrient G dL = 0 ≤ exactOrient G dR`!
      by_cases hdxL : dL x = 0
      · have hzero : exactOrient G dL = 0 := by
          unfold exactOrient
          refine Finset.sum_eq_zero fun o _ => ?_
          rw [if_neg]
          intro h
          have hx := h x
          unfold mOut at hx
          have hge1 : 1 ≤ ∑ e : E, if G e (o e) = x then 1 else 0 := by
            have := Finset.single_le_sum (f := fun e : E => if G e (o e) = x then 1 else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ e₀)
            have h1 : (if G e₀ (o e₀) = x then 1 else 0) = 1 := by
              cases o e₀ <;> simp [he₀'.1, he₀'.2]
            omega
          omega
        rw [hzero]
        unfold exactOrient
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      -- Similarly if `dR x = 0`? Check: since `mDeg G x ≥ 2`, if `x ∉ {v₀, v₁, v₂}` then `dR x ≥ 1`;
      -- if `x = v₁` then `dR v₁ = dL v₁ ≥ 1`; if `x = v₂` then `dR v₂ ≥ dL v₂ ≥ 1`;
      -- if `x = v₀` then `dL v₀ = dR v₀ + (dR v₂ - dL v₂)` — wait: could `dR v₀ = 0` while `dL v₀ ≥ 1`?
      -- Check! `2 * dR v₀ = mDeg G v₀ + (mDeg G v₁ - 2 * dL v₁) - (dR v₂ - dL v₂)`.
      -- Actually if `dR v₀ = 0`, can `dL v₀ ≥ 1` with a loop at `v₀`?
      -- Wait: if there is a loop at `v₀`, EVERY orientation of `G` has `mOut G o v₀ ≥ 1`, so `exactOrient G dR = 0`!
      -- Could `exactOrient G dL > 0` while `dR v₀ = 0`? NO, check:
      -- `dL v₀ + dR v₀ = mDeg G v₀ + (mDeg G v₁ - 2 dL v₁)`!
      -- Since `mDeg G v₀ ≥ 2` and `mDeg G v₁ ≥ 2 dL v₁`, if `dR v₀ = 0` then `dL v₀ ≥ mDeg G v₀`,
      -- wait: if `dL v₀ > mDeg G v₀`, then `exactOrient G dL = 0`!
      -- What if `dL v₀ = mDeg G v₀` and `dR v₀ = 0`? Since there's a loop at `v₀`, `mOut G o v₀ ≤ mDeg G v₀ - 1`
      -- (because the loop contributes 1 to `mOut` and 2 to `mDeg`!!), so `exactOrient G dL = 0` TOO!!
      by_cases hdxR : dR x = 0
      · have hzeroL : exactOrient G dL = 0 := by
          unfold exactOrient
          refine Finset.sum_eq_zero fun o _ => ?_
          rw [if_neg]
          intro h
          have hx := h x
          -- `mOut G o x + 1 ≤ mDeg G x` because `e₀` is a loop at `x` (contributes 1 to `mOut` and 2 to `mDeg`)!
          have hbound : mOut G o x + 1 ≤ mDeg G x := by
            unfold mOut mDeg
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₀),
                ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₀)]
            have he_out : (if G e₀ (o e₀) = x then 1 else 0) = 1 := by
              cases o e₀ <;> simp [he₀'.1, he₀'.2]
            have he_deg : (if G e₀ false = x then 1 else 0) + (if G e₀ true = x then 1 else 0) = 2 := by
              simp [he₀'.1, he₀'.2]
            have hrest : ∑ e ∈ Finset.univ.erase e₀, (if G e (o e) = x then 1 else 0) ≤
                ∑ e ∈ Finset.univ.erase e₀, ((if G e false = x then 1 else 0) + (if G e true = x then 1 else 0)) :=
              Finset.sum_le_sum fun e _ => by cases o e <;> omega
            omega
          -- Meanwhile, if `dR x = 0`, prove `mDeg G x ≤ dL x`!
          have hdeg_le : mDeg G x ≤ dL x := by
            by_cases hx0 : x = v₀
            · subst hx0
              have htot := mDeg_sum_eq_two_card G
              have hsumLR : ∑ z : V, (dL z + dR z) = 2 * Fintype.card E := by
                rw [Finset.sum_add_distrib, hsumL, hsumR, two_mul]
              have hdiff : dL x + dR x + (dL v₁ + dR v₁) + (dL v₂ + dR v₂) =
                  mDeg G x + mDeg G v₁ + mDeg G v₂ := by
                let T : Finset V := {x, v₁, v₂}
                have hT1 : ∑ z ∈ T, (dL z + dR z) = dL x + dR x + (dL v₁ + dR v₁) + (dL v₂ + dR v₂) := by
                  simp [T, h01, h02, h12]; ring
                have hT2 : ∑ z ∈ T, mDeg G z = mDeg G x + mDeg G v₁ + mDeg G v₂ := by
                  simp [T, h01, h02, h12]; ring
                have hcompl : ∑ z ∈ Finset.univ \ T, (dL z + dR z) = ∑ z ∈ Finset.univ \ T, mDeg G z := by
                  refine Finset.sum_congr rfl fun z hz => ?_
                  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, T, Finset.mem_insert,
                    Finset.mem_singleton, not_or] at hz
                  have := hbal z hz.1 hz.2.1 hz.2.2
                  omega
                have h1 := Finset.sum_sdiff (Finset.subset_univ T) (f := fun z => dL z + dR z)
                have h2 := Finset.sum_sdiff (Finset.subset_univ T) (f := fun z => mDeg G z)
                omega
              omega
            · by_cases hx1 : x = v₁
              · subst hx1; omega
              · by_cases hx2 : x = v₂
                · subst hx2; omega
                · have := hbal x hx0 hx1 hx2; omega
          omega
        rw [hzeroL]
        unfold exactOrient
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      -- Now `1 ≤ dL x` and `1 ≤ dR x`! Remove loop `e₀` via `Unit ⊕ {e // e ≠ e₀} ≃ E`!
      let E' := {e : E // e ≠ e₀}
      let eqv : (Unit ⊕ E') ≃ E :=
        { toFun := fun s => match s with | .inl () => e₀ | .inr e => e.1
          invFun := fun e => if h : e = e₀ then .inl () else .inr ⟨e, h⟩
          left_inv := fun s => by
            rcases s with ⟨⟩ | ⟨e, he⟩
            · simp
            · simp [he]
          right_inv := fun e => by by_cases h : e = e₀ <;> simp [h] }
      let G1 : MGraph (Unit ⊕ E') V := fun s b => G (eqv s) b
      let G' : MGraph E' V := fun e b => G e.1 b
      have hcard' : Fintype.card E' < N := by
        have h1 : Fintype.card (Unit ⊕ E') = Fintype.card E := Fintype.card_congr eqv
        simp only [Fintype.card_sum, Fintype.card_unit] at h1
        omega
      rw [← exactOrient_equiv G eqv dL, ← exactOrient_equiv G eqv dR]
      rw [exactOrient_remove_loop G1 x he₀' dL (by omega),
          exactOrient_remove_loop G1 x he₀' dR (by omega)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hdeg' (z : V) : mDeg G' z = if z = x then mDeg G z - 2 else mDeg G z := by
        have h1 := mDeg_equiv G eqv z
        change mDeg G1 z = mDeg G z at h1
        unfold mDeg at h1 ⊢
        rw [Fintype.sum_sum_type, Fintype.sum_unique] at h1
        have hl : (if G1 (.inl ()) false = z then 1 else 0) + (if G1 (.inl ()) true = z then 1 else 0) =
            if z = x then 2 else 0 := by
          simp only [G1, eqv, Equiv.coe_fn_mk, he₀'.1, he₀'.2, eq_comm]
          split_ifs <;> norm_num
        rw [hl] at h1
        change ∑ e : E', ((if G1 (.inr e) false = z then 1 else 0) + (if G1 (.inr e) true = z then 1 else 0)) = _
        split_ifs at h1 ⊢ <;> omega
      have hsum_upd (d : V → ℕ) (hd : 1 ≤ d x) (hs : ∑ z, d z = Fintype.card E) :
          ∑ z, Function.update d x (d x - 1) z = Fintype.card E' := by
        have h1 : Fintype.card E = 1 + Fintype.card E' := by
          have := Fintype.card_congr eqv; simp only [Fintype.card_sum, Fintype.card_unit] at this; omega
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)] at hs ⊢
        have hrest : ∑ z ∈ Finset.univ.erase x, Function.update d x (d x - 1) z =
            ∑ z ∈ Finset.univ.erase x, d z :=
          Finset.sum_congr rfl fun z hz => Function.update_of_ne (Finset.ne_of_mem_erase hz) _ _
        rw [Function.update_self, hrest]; omega
      apply ih (Fintype.card E') hcard' rfl G' (Function.update dL x (dL x - 1))
        (Function.update dR x (dR x - 1))
      · intro z hz0 hz1 hz2
        have hb := hbal z hz0 hz1 hz2
        rw [hdeg' z]
        by_cases hzx : z = x
        · subst hzx; simp only [Function.update_self, ↓reduceIte]; omega
        · simp only [Function.update_of_ne hzx, hzx, ↓reduceIte]; exact hb
      · by_cases hx1 : v₁ = x
        · subst hx1; simp only [Function.update_self, h1eq]
        · simp only [Function.update_of_ne hx1, h1eq]
      · rw [hdeg' v₁]
        by_cases hx1 : v₁ = x
        · subst hx1; simp only [Function.update_self, ↓reduceIte]; omega
        · simp only [Function.update_of_ne hx1, hx1, ↓reduceIte]; exact h1le
      · rw [hdeg' v₂]
        by_cases hx2 : v₂ = x
        · subst hx2; simp only [Function.update_self, ↓reduceIte]; omega
        · simp only [Function.update_of_ne hx2, hx2, ↓reduceIte]; exact h2sum
      · by_cases hx2 : v₂ = x
        · subst hx2; simp only [Function.update_self]; omega
        · simp only [Function.update_of_ne hx2]; exact h2le
      · exact hsum_upd dL (by omega) hsumL
      · exact hsum_upd dR (by omega) hsumR
    -- No self-loops!
    push_neg at hloop
    -- Case 2: There is a balanced vertex `x ∉ {v₀, v₁, v₂}` with `0 < mDeg G x`!
    by_cases hpos_bal : ∃ x : V, x ≠ v₀ ∧ x ≠ v₁ ∧ x ≠ v₂ ∧ 0 < mDeg G x
    · obtain ⟨x, hx0, hx1, hx2, hdeg_pos⟩ := hpos_bal
      have hbx := hbal x hx0 hx1 hx2
      set k := dL x
      have hdeg_2k : mDeg G x = 2 * k := by omega
      have hk_pos : 0 < k := by omega
      have hdxR : dR x = k := by omega
      -- Partition `E` into edges incident to `x` (`I`) and edges not incident to `x` (`R`)!
      let isInc (e : E) : Prop := G e false = x ∨ G e true = x
      let I := {e : E // isInc e}
      let R := {e : E // ¬ isInc e}
      have hIcard : Fintype.card I = 2 * k := by
        rw [Fintype.card_subtype, Finset.card_filter]
        rw [← hdeg_2k]
        unfold mDeg
        refine Finset.sum_congr rfl fun e _ => ?_
        have hnl := hloop e
        by_cases hf : G e false = x <;> by_cases ht : G e true = x
        · exact absurd (hf.trans ht.symm) hnl
        · simp [isInc, hf, ht]
        · simp [isInc, hf, ht]
        · simp [isInc, hf, ht]
      -- Flip each edge in `I` so that `true` points to `x` and `false` points to the opposite endpoint!
      let flip (e : E) : Bool := decide (G e false = x)
      let Gf : MGraph E V := fun e b => G e (if flip e then !b else b)
      have hGf_deg : ∀ z, mDeg Gf z = mDeg G z := fun z => mDeg_flip G flip z
      rw [← exactOrient_flip G flip dL, ← exactOrient_flip G flip dR]
      -- Identify `I ≃ Fin k ⊕ Fin k` and `(Fin k ⊕ Fin k) ⊕ R ≃ E`!
      let eI : (Fin k ⊕ Fin k) ≃ I :=
        (Fintype.equivFinOfCardEq (by simp [two_mul] : Fintype.card (Fin k ⊕ Fin k) = 2 * k)).trans
          (Fintype.equivFinOfCardEq hIcard).symm
      let eqv : ((Fin k ⊕ Fin k) ⊕ R) ≃ E :=
        (Equiv.sumCongr eI (Equiv.refl R)).trans (Equiv.sumCompl isInc)
      let v : Fin k ⊕ Fin k → V := fun i => Gf (eI i).1 false
      have hv : ∀ i, v i ≠ x := by
        intro i
        dsimp only [v, Gf, flip]
        have hinc : isInc (eI i).1 := (eI i).2
        have hnl := hloop (eI i).1
        by_cases hf : G (eI i).1 false = x
        · simp only [hf, decide_true, Bool.false_xor]
          intro hc; exact hnl (hf.trans hc.symm)
        · simp [hf]
      have hI_true : ∀ i, Gf (eI i).1 true = x := by
        intro i
        dsimp only [Gf, flip]
        have hinc : isInc (eI i).1 := (eI i).2
        by_cases hf : G (eI i).1 false = x
        · simp [hf]
        · rcases hinc with h1 | h2
          · exact absurd h1 hf
          · simp [hf, h2]
      let Grest : MGraph R V := fun r b => Gf r.1 b
      have hrest : ∀ r b, Grest r b ≠ x := by
        intro r b
        dsimp only [Grest, Gf, flip]
        have hni : ¬ isInc r.1 := r.2
        have hf : G r.1 false ≠ x := fun h => hni (Or.inl h)
        have ht : G r.1 true ≠ x := fun h => hni (Or.inr h)
        cases b <;> simp [hf, ht]
      have hGeq : (fun s b => Gf (eqv s) b) = starGraph k x v Grest := by
        funext s b
        rcases s with i | r
        · cases b
          · change Gf (eI i).1 false = v i; rfl
          · change Gf (eI i).1 true = x; exact hI_true i
        · rfl
      rw [← exactOrient_equiv Gf eqv dL, ← exactOrient_equiv Gf eqv dR, hGeq]
      -- Apply `balanced_vertex_splicing` to both LHS and RHS!
      set Ck : ℝ := (validPairings k (fun j => match j with | .inl _ => true | .inr _ => false) : ℝ)
      have hCk_pos : 0 < Ck := Nat.cast_pos.mpr (validPairings_pos k)
      refine le_of_mul_le_mul_left ?_ hCk_pos
      rw [balanced_vertex_splicing k x v hv Grest hrest dL rfl,
          balanced_vertex_splicing k x v hv Grest hrest dR hdxR]
      refine Finset.sum_le_sum fun π _ => ?_
      -- Each spliced graph `splicedGraph k v Grest π` has `k + |R| = |E| - k < N` edges and preserves `mDeg` at all `z ≠ x`!
      let Gs : MGraph (Fin k ⊕ R) V := splicedGraph k v Grest π
      have hcard_s : Fintype.card (Fin k ⊕ R) < N := by
        have h1 : Fintype.card ((Fin k ⊕ Fin k) ⊕ R) = Fintype.card E := Fintype.card_congr eqv
        simp only [Fintype.card_sum, Fintype.card_fin] at h1 ⊢
        omega
      have hdeg_s (z : V) : mDeg Gs z = if z = x then 0 else mDeg G z := by
        by_cases hzx : z = x
        · subst hzx
          simp only [↓reduceIte]
          unfold mDeg
          rw [Fintype.sum_sum_type]
          have h1 : (∑ i : Fin k, ((if Gs (.inl i) false = z then 1 else 0) +
              (if Gs (.inl i) true = z then 1 else 0))) = 0 :=
            Finset.sum_eq_zero fun i _ => by simp [Gs, splicedGraph, hv]
          have h2 : (∑ r : R, ((if Gs (.inr r) false = z then 1 else 0) +
              (if Gs (.inr r) true = z then 1 else 0))) = 0 :=
            Finset.sum_eq_zero fun r _ => by simp [Gs, splicedGraph, hrest r]
          rw [h1, h2]
        · simp only [hzx, ↓reduceIte]
          rw [← hGf_deg z, ← mDeg_equiv Gf eqv z, hGeq]
          unfold mDeg
          conv_lhs => rw [Fintype.sum_sum_type]
          conv_rhs => rw [Fintype.sum_sum_type]
          congr 1
          rw [← Equiv.sum_comp π (fun j => (if starGraph k x v Grest (.inl j) false = z then 1 else 0) +
              (if starGraph k x v Grest (.inl j) true = z then 1 else 0))]
          rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Gs, starGraph, splicedGraph, Ne.symm hzx]
      have hsum_upd (d : V → ℕ) (hdx' : d x = k) (hs : ∑ z, d z = Fintype.card E) :
          ∑ z, Function.update d x 0 z = Fintype.card (Fin k ⊕ R) := by
        have h1 : Fintype.card E = k + Fintype.card (Fin k ⊕ R) := by
          have := Fintype.card_congr eqv
          simp only [Fintype.card_sum, Fintype.card_fin] at this ⊢; omega
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)] at hs ⊢
        have hrest_s : ∑ z ∈ Finset.univ.erase x, Function.update d x 0 z =
            ∑ z ∈ Finset.univ.erase x, d z :=
          Finset.sum_congr rfl fun z hz => Function.update_of_ne (Finset.ne_of_mem_erase hz) _ _
        rw [Function.update_self, hrest_s]; omega
      apply ih (Fintype.card (Fin k ⊕ R)) hcard_s rfl Gs
        (Function.update dL x 0) (Function.update dR x 0)
      · intro z hz0 hz1 hz2
        rw [hdeg_s z]
        by_cases hzx : z = x
        · subst hzx; simp
        · simp only [Function.update_of_ne hzx, hzx, ↓reduceIte]; exact hbal z hz0 hz1 hz2
      · simp only [Function.update_of_ne hx1.symm, h1eq]
      · rw [hdeg_s v₁, if_neg hx1.symm, Function.update_of_ne hx1.symm]; exact h1le
      · rw [hdeg_s v₂, if_neg hx2.symm, Function.update_of_ne hx2.symm, Function.update_of_ne hx2.symm]
        exact h2sum
      · simp only [Function.update_of_ne hx2.symm]; exact h2le
      · exact hsum_upd dL rfl hsumL
      · exact hsum_upd dR hdxR hsumR
    -- Case 3 (BASE CASE): No loops, and every vertex `z ∉ {v₀, v₁, v₂}` has `mDeg G z = 0`!
    push_neg at hpos_bal
    have hdeg_zero : ∀ z, z ≠ v₀ → z ≠ v₁ → z ≠ v₂ → mDeg G z = 0 := fun z h0 h1 h2 =>
      Nat.eq_zero_of_le_zero (hpos_bal z h0 h1 h2)
    have hbal_zero : ∀ z, z ≠ v₀ → z ≠ v₁ → z ≠ v₂ → dL z = 0 ∧ dR z = 0 := fun z h0 h1 h2 => by
      have := hbal z h0 h1 h2; have := hdeg_zero z h0 h1 h2; omega
    -- Every edge has both endpoints in `{v₀, v₁, v₂}` and is non-loop!
    have hend (e : E) (b : Bool) : G e b = v₀ ∨ G e b = v₁ ∨ G e b = v₂ := by
      by_contra h
      push_neg at h
      have h0 := hdeg_zero (G e b) h.1 h.2.1 h.2.2
      unfold mDeg at h0
      have hge1 : 1 ≤ ∑ e' : E, ((if G e' false = G e b then 1 else 0) +
          (if G e' true = G e b then 1 else 0)) := by
        have := Finset.single_le_sum
          (f := fun e' : E => (if G e' false = G e b then 1 else 0) + (if G e' true = G e b then 1 else 0))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
        cases b <;> simp at this ⊢ <;> omega
      omega
    -- Flip edges so every `(v₀, v₁)` edge has `(false=v₀, true=v₁)`, every `(v₀, v₂)` has `(v₀, v₂)`,
    -- and every `(v₁, v₂)` has `(v₁, v₂)`!
    let ord (x : V) : ℕ := if x = v₀ then 0 else if x = v₁ then 1 else 2
    let flip (e : E) : Bool := decide (ord (G e true) < ord (G e false))
    let Gf : MGraph E V := fun e b => G e (if flip e then !b else b)
    rw [← exactOrient_flip G flip dL, ← exactOrient_flip G flip dR]
    have hGf_deg : ∀ z, mDeg Gf z = mDeg G z := fun z => mDeg_flip G flip z
    have hGf_types (e : E) :
        (Gf e false = v₀ ∧ Gf e true = v₁) ∨
        (Gf e false = v₀ ∧ Gf e true = v₂) ∨
        (Gf e false = v₁ ∧ Gf e true = v₂) := by
      have hf := hend e false; have ht := hend e true; have hnl := hloop e
      dsimp only [Gf, flip, ord]
      rcases hf with hf | hf | hf <;> rcases ht with ht | ht | ht <;>
        simp [hf, ht, h01, h02, h12, h01.symm, h02.symm, h12.symm] at hnl ⊢
    -- Partition `E` into `EA` (`v₀, v₁`), `EB` (`v₀, v₂`), `EC` (`v₁, v₂`)!
    let EA := {e : E // Gf e false = v₀ ∧ Gf e true = v₁}
    let EB := {e : E // Gf e false = v₀ ∧ Gf e true = v₂}
    let EC := {e : E // Gf e false = v₁ ∧ Gf e true = v₂}
    set A := Fintype.card EA; set B := Fintype.card EB; set C := Fintype.card EC
    let eTri : (Fin A ⊕ Fin B ⊕ Fin C) ≃ E :=
      { toFun := fun s => match s with
          | .inl i => ((Fintype.equivFinOfCardEq (rfl : Fintype.card EA = A)).symm i).1
          | .inr (.inl j) => ((Fintype.equivFinOfCardEq (rfl : Fintype.card EB = B)).symm j).1
          | .inr (.inr k) => ((Fintype.equivFinOfCardEq (rfl : Fintype.card EC = C)).symm k).1
        invFun := fun e =>
          if hA : Gf e false = v₀ ∧ Gf e true = v₁ then
            .inl (Fintype.equivFinOfCardEq (rfl : Fintype.card EA = A) ⟨e, hA⟩)
          else if hB : Gf e false = v₀ ∧ Gf e true = v₂ then
            .inr (.inl (Fintype.equivFinOfCardEq (rfl : Fintype.card EB = B) ⟨e, hB⟩))
          else
            .inr (.inr (Fintype.equivFinOfCardEq (rfl : Fintype.card EC = C)
              ⟨e, by rcases hGf_types e with h | h | h; exact absurd h hA; exact absurd h hB; exact h⟩))
        left_inv := fun s => by
          rcases s with i | j | k
          · dsimp only
            set x := (Fintype.equivFinOfCardEq (rfl : Fintype.card EA = A)).symm i
            rw [dif_pos x.2]
            simp [x]
          · dsimp only
            set x := (Fintype.equivFinOfCardEq (rfl : Fintype.card EB = B)).symm j
            have hnotA : ¬ (Gf x.1 false = v₀ ∧ Gf x.1 true = v₁) := fun h => h12 (h.2.symm.trans x.2.2)
            rw [dif_neg hnotA, dif_pos x.2]
            simp [x]
          · dsimp only
            set x := (Fintype.equivFinOfCardEq (rfl : Fintype.card EC = C)).symm k
            have hnotA : ¬ (Gf x.1 false = v₀ ∧ Gf x.1 true = v₁) := fun h => h01 (h.1.symm.trans x.2.1)
            have hnotB : ¬ (Gf x.1 false = v₀ ∧ Gf x.1 true = v₂) := fun h => h01 (h.1.symm.trans x.2.1)
            rw [dif_neg hnotA, dif_neg hnotB]
            simp [x]
        right_inv := fun e => by
          dsimp only
          by_cases hA : Gf e false = v₀ ∧ Gf e true = v₁
          · rw [dif_pos hA]; simp
          · by_cases hB : Gf e false = v₀ ∧ Gf e true = v₂
            · rw [dif_neg hA, dif_pos hB]; simp
            · rw [dif_neg hA, dif_neg hB]; simp }
    let G3 : MGraph (Fin A ⊕ Fin B ⊕ Fin C) (Fin 3) := fun s b =>
      match s with
      | .inl _ => if b then 1 else 0
      | .inr (.inl _) => if b then 2 else 0
      | .inr (.inr _) => if b then 2 else 1
    have hcardABC : Fintype.card E = A + B + C := by
      have := Fintype.card_congr eTri
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      omega
    have hsum3 (d : V → ℕ) (hd0 : ∀ z, z ≠ v₀ → z ≠ v₁ → z ≠ v₂ → d z = 0)
        (hds : ∑ z, d z = Fintype.card E) : d v₀ + d v₁ + d v₂ = A + B + C := by
      let T : Finset V := {v₀, v₁, v₂}
      have hT : ∑ z ∈ T, d z = d v₀ + d v₁ + d v₂ := by
        simp [T, Finset.sum_insert, h01, h02, h12]; ring
      have hsub : ∑ z ∈ T, d z = ∑ z, d z :=
        Finset.sum_subset (Finset.subset_univ T) fun z _ hz => by
          simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          exact hd0 z hz.1 hz.2.1 hz.2.2
      omega
    have hdeg1 : mDeg G v₁ = A + C := by
      rw [← hGf_deg v₁, ← mDeg_equiv Gf eTri v₁]
      unfold mDeg
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have sA : (∑ i : Fin A, ((if Gf (eTri (.inl i)) false = v₁ then 1 else 0) +
          (if Gf (eTri (.inl i)) true = v₁ then 1 else 0))) = A := by
        have h (i : Fin A) : Gf (eTri (.inl i)) false = v₀ ∧ Gf (eTri (.inl i)) true = v₁ :=
          ((Fintype.equivFinOfCardEq (rfl : Fintype.card EA = A)).symm i).2
        simp [fun i => (h i).1, fun i => (h i).2, h01]
      have sB : (∑ j : Fin B, ((if Gf (eTri (.inr (.inl j))) false = v₁ then 1 else 0) +
          (if Gf (eTri (.inr (.inl j))) true = v₁ then 1 else 0))) = 0 := by
        have h (j : Fin B) : Gf (eTri (.inr (.inl j))) false = v₀ ∧ Gf (eTri (.inr (.inl j))) true = v₂ :=
          ((Fintype.equivFinOfCardEq (rfl : Fintype.card EB = B)).symm j).2
        simp [fun j => (h j).1, fun j => (h j).2, h01, h12.symm]
      have sC : (∑ k : Fin C, ((if Gf (eTri (.inr (.inr k))) false = v₁ then 1 else 0) +
          (if Gf (eTri (.inr (.inr k))) true = v₁ then 1 else 0))) = C := by
        have h (k : Fin C) : Gf (eTri (.inr (.inr k))) false = v₁ ∧ Gf (eTri (.inr (.inr k))) true = v₂ :=
          ((Fintype.equivFinOfCardEq (rfl : Fintype.card EC = C)).symm k).2
        simp [fun k => (h k).1, fun k => (h k).2, h12.symm]
      rw [sA, sB, sC, zero_add]
    have hdeg2 : mDeg G v₂ = B + C := by
      rw [← hGf_deg v₂, ← mDeg_equiv Gf eTri v₂]
      unfold mDeg
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have sA : (∑ i : Fin A, ((if Gf (eTri (.inl i)) false = v₂ then 1 else 0) +
          (if Gf (eTri (.inl i)) true = v₂ then 1 else 0))) = 0 := by
        have h (i : Fin A) : Gf (eTri (.inl i)) false = v₀ ∧ Gf (eTri (.inl i)) true = v₁ :=
          ((Fintype.equivFinOfCardEq (rfl : Fintype.card EA = A)).symm i).2
        simp [fun i => (h i).1, fun i => (h i).2, h02, h12]
      have sB : (∑ j : Fin B, ((if Gf (eTri (.inr (.inl j))) false = v₂ then 1 else 0) +
          (if Gf (eTri (.inr (.inl j))) true = v₂ then 1 else 0))) = B := by
        have h (j : Fin B) : Gf (eTri (.inr (.inl j))) false = v₀ ∧ Gf (eTri (.inr (.inl j))) true = v₂ :=
          ((Fintype.equivFinOfCardEq (rfl : Fintype.card EB = B)).symm j).2
        simp [fun j => (h j).1, fun j => (h j).2, h02]
      have sC : (∑ k : Fin C, ((if Gf (eTri (.inr (.inr k))) false = v₂ then 1 else 0) +
          (if Gf (eTri (.inr (.inr k))) true = v₂ then 1 else 0))) = C := by
        have h (k : Fin C) : Gf (eTri (.inr (.inr k))) false = v₁ ∧ Gf (eTri (.inr (.inr k))) true = v₂ :=
          ((Fintype.equivFinOfCardEq (rfl : Fintype.card EC = C)).symm k).2
        simp [fun k => (h k).1, fun k => (h k).2, h12]
      rw [sA, sB, sC, zero_add]
    have htr (d : V → ℕ) (hd0 : ∀ z, z ≠ v₀ → z ≠ v₁ → z ≠ v₂ → d z = 0) :
        exactOrient Gf d = exactOrient G3 ![d v₀, d v₁, d v₂] := by
      rw [← exactOrient_equiv Gf eTri d]
      unfold exactOrient
      refine Finset.sum_congr rfl fun o _ => ?_
      congr 1; apply propext
      have hout_eq (i : Fin 3) :
          mOut (fun s b => Gf (eTri s) b) o (![v₀, v₁, v₂] i) = mOut G3 o i := by
        unfold mOut
        refine Finset.sum_congr rfl fun s _ => ?_
        rcases s with a | b | c
        · have h := ((Fintype.equivFinOfCardEq (rfl : Fintype.card EA = A)).symm a).2
          fin_cases i <;> cases o (.inl a) <;> simp [G3, eTri, h.1, h.2, h01, h02, h12, h01.symm, h02.symm, h12.symm]
        · have h := ((Fintype.equivFinOfCardEq (rfl : Fintype.card EB = B)).symm b).2
          fin_cases i <;> cases o (.inr (.inl b)) <;> simp [G3, eTri, h.1, h.2, h01, h02, h12, h01.symm, h02.symm, h12.symm]
        · have h := ((Fintype.equivFinOfCardEq (rfl : Fintype.card EC = C)).symm c).2
          fin_cases i <;> cases o (.inr (.inr c)) <;> simp [G3, eTri, h.1, h.2, h01, h02, h12, h01.symm, h02.symm, h12.symm]
      constructor
      · intro h i; rw [← hout_eq i]; fin_cases i <;> exact h _
      · intro h z
        by_cases hz0 : z = v₀
        · subst hz0; simpa using (hout_eq 0).trans (h 0)
        · by_cases hz1 : z = v₁
          · subst hz1; simpa using (hout_eq 1).trans (h 1)
          · by_cases hz2 : z = v₂
            · subst hz2; simpa using (hout_eq 2).trans (h 2)
            · rw [hd0 z hz0 hz1 hz2]
              unfold mOut
              refine Finset.sum_eq_zero fun s _ => ?_
              rcases s with a | b | c
              · have ha := ((Fintype.equivFinOfCardEq (rfl : Fintype.card EA = A)).symm a).2
                cases o (.inl a) <;> simp [eTri, ha.1, ha.2, hz0, hz1, Ne.symm]
              · have hb := ((Fintype.equivFinOfCardEq (rfl : Fintype.card EB = B)).symm b).2
                cases o (.inr (.inl b)) <;> simp [eTri, hb.1, hb.2, hz0, hz2, Ne.symm]
              · have hc := ((Fintype.equivFinOfCardEq (rfl : Fintype.card EC = C)).symm c).2
                cases o (.inr (.inr c)) <;> simp [eTri, hc.1, hc.2, hz1, hz2, Ne.symm]
    rw [htr dL (fun z h0 h1 h2 => (hbal_zero z h0 h1 h2).1),
        htr dR (fun z h0 h1 h2 => (hbal_zero z h0 h1 h2).2), ← h1eq]
    exact triangle_orientation_ineq A B C (dL v₀) (dR v₀) (dL v₁) (dL v₂) (dR v₂)
      (hsum3 dL (fun z h0 h1 h2 => (hbal_zero z h0 h1 h2).1) hsumL)
      (by rw [h1eq]; exact hsum3 dR (fun z h0 h1 h2 => (hbal_zero z h0 h1 h2).2) hsumR)
      (by omega) (by omega) h2le G3
      (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩)

/-! ## Part 3: Arbitrary `R × n` Weighted Fisher–Yates Contingency Tables (`RR2` on Every Row & Column) -/

/-- An `R × n` nonnegative integer contingency table. -/
abbrev Table (R n : ℕ) := Fin R → Fin n → ℕ

/-- Finite box of `R × n` tables bounded cellwise by `B : Table R n`. -/
def tableBox {R n : ℕ} (B : Table R n) : Finset (Table R n) :=
  Fintype.piFinset fun r : Fin R => Fintype.piFinset fun j : Fin n => Finset.range (B r j + 1)

lemma mem_tableBox {R n : ℕ} {B X : Table R n} :
    X ∈ tableBox B ↔ ∀ r j, X r j ≤ B r j := by
  simp [tableBox, Fintype.mem_piFinset, Nat.lt_succ_iff]

/-- Finite set of all `R × n` contingency tables with fixed row totals `m` and column totals `h`. -/
def validTables {R n : ℕ} (m : Fin R → ℕ) (h : Fin n → ℕ) : Finset (Table R n) :=
  (tableBox (fun r _ => m r)).filter fun X =>
    (∀ r : Fin R, ∑ j : Fin n, X r j = m r) ∧ (∀ j : Fin n, ∑ r : Fin R, X r j = h j)

lemma mem_validTables {R n : ℕ} {m : Fin R → ℕ} {h : Fin n → ℕ} {X : Table R n} :
    X ∈ validTables m h ↔
      (∀ r : Fin R, ∑ j : Fin n, X r j = m r) ∧ (∀ j : Fin n, ∑ r : Fin R, X r j = h j) := by
  simp only [validTables, Finset.mem_filter, mem_tableBox, and_iff_right_iff_imp]
  rintro ⟨hrow, _⟩ r j
  have hr := hrow r
  have hle : X r j ≤ ∑ j' : Fin n, X r j' :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- Weighted Fisher–Yates probability mass (unnormalized) of contingency table `X`:
`∏_{r, j} c(r, j)^{X(r, j)} / X(r, j)!`. -/
def fyWeight {R n : ℕ} (c : Fin R → Fin n → ℝ) (X : Table R n) : ℝ :=
  ∏ r : Fin R, ∏ j : Fin n, (c r j) ^ (X r j) / ((X r j).factorial : ℝ)

lemma fyWeight_nonneg {R n : ℕ} {c : Fin R → Fin n → ℝ} (hc : ∀ r j, 0 ≤ c r j) (X : Table R n) :
    0 ≤ fyWeight c X :=
  Finset.prod_nonneg fun r _ => Finset.prod_nonneg fun j _ =>
    div_nonneg (pow_nonneg (hc r j) _) (Nat.cast_nonneg _)

/-- Bipartite multigraph `bipGraph S` on vertex set `Fin R ⊕ Fin n` with `S r j` parallel edges
between row vertex `.inl r` (endpoint `false`) and column vertex `.inr j` (endpoint `true`). -/
abbrev BipEdge {R n : ℕ} (S : Table R n) := Σ p : Fin R × Fin n, Fin (S p.1 p.2)

def bipGraph {R n : ℕ} (S : Table R n) : MGraph (BipEdge S) (Fin R ⊕ Fin n) :=
  fun e b => if b then .inr e.1.2 else .inl e.1.1

lemma card_bipEdge {R n : ℕ} (S : Table R n) :
    Fintype.card (BipEdge S) = ∑ r : Fin R, ∑ j : Fin n, S r j := by
  simp only [BipEdge, Fintype.card_sigma, Fintype.card_fin, Fintype.sum_prod_type]

lemma mDeg_bipGraph_row {R n : ℕ} (S : Table R n) (r : Fin R) :
    mDeg (bipGraph S) (.inl r) = ∑ j : Fin n, S r j := by
  unfold mDeg bipGraph
  simp only [Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq, reduceCtorEq, add_zero]
  rw [Fintype.sum_sigma, Fintype.sum_prod_type]
  refine (Finset.sum_eq_single r (fun r' _ hne => ?_) (fun h => absurd (Finset.mem_univ r) h)).trans ?_
  · refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun _ _ => ?_
    simp [hne]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp

lemma mDeg_bipGraph_col {R n : ℕ} (S : Table R n) (j : Fin n) :
    mDeg (bipGraph S) (.inr j) = ∑ r : Fin R, S r j := by
  unfold mDeg bipGraph
  simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Sum.inr.injEq, zero_add]
  rw [Fintype.sum_sigma, Fintype.sum_prod_type, Finset.sum_comm]
  refine (Finset.sum_eq_single j (fun j' _ hne => ?_) (fun h => absurd (Finset.mem_univ j) h)).trans ?_
  · refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun _ _ => ?_
    simp [hne]
  · refine Finset.sum_congr rfl fun r _ => ?_
    simp

/-- Helper: count of orientations of `Fin m` with exactly `k` `false` bits equals `C(m, k)`. -/
lemma card_orient_fin_false_eq_choose (m k : ℕ) :
    (∑ o : Fin m → Bool, if (∑ i : Fin m, if o i = false then 1 else 0) = k then (1 : ℝ) else 0) =
      (Nat.choose m k : ℝ) := by
  let φ : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun o i => !(o i)
      invFun := fun o i => !(o i)
      left_inv := fun o => by funext i; simp
      right_inv := fun o => by funext i; simp }
  rw [← card_orient_fin_eq_choose m k]
  refine Fintype.sum_equiv φ _ _ fun o => ?_
  have heq : (∑ i : Fin m, if o i = false then 1 else 0) =
      (∑ i : Fin m, if φ o i = true then 1 else 0) :=
    Finset.sum_congr rfl fun i _ => by cases h : o i <;> simp [φ, h]
  rw [heq]

/-- **Bipartite Fiber Orientation Identity**:
Summing `∏_{r, j} C(S r j, X r j)` over all tables `X ≤ S` with row sums `dRow` and
complementary column sums `∑_r (S r j - X r j) = dCol j` equals
`exactOrient (bipGraph S) (Sum.elim dRow dCol)`! -/
lemma bipartiteFiber_eq_exactOrient {R n : ℕ} (S : Table R n)
    (dRow : Fin R → ℕ) (dCol : Fin n → ℕ) :
    (∑ X ∈ tableBox S,
      if (∀ r, ∑ j, X r j = dRow r) ∧ (∀ j, ∑ r, (S r j - X r j) = dCol j) then
        ∏ r : Fin R, ∏ j : Fin n, (Nat.choose (S r j) (X r j) : ℝ)
      else 0) =
    exactOrient (bipGraph S) (Sum.elim dRow dCol) := by
  unfold exactOrient
  -- Group orientations `o : BipEdge S → Bool` by their induced table `tbl o r j = #{e | o ⟨(r,j), e⟩ = false}`!
  let tbl (o : BipEdge S → Bool) : Table R n :=
    fun r j => ∑ e : Fin (S r j), if o ⟨(r, j), e⟩ = false then 1 else 0
  have htbl_mem (o : BipEdge S → Bool) : tbl o ∈ tableBox S := by
    rw [mem_tableBox]; intro r j
    calc tbl o r j ≤ ∑ _e : Fin (S r j), 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = S r j := by simp
  have hout_row (o : BipEdge S → Bool) (r : Fin R) :
      mOut (bipGraph S) o (.inl r) = ∑ j : Fin n, tbl o r j := by
    unfold mOut bipGraph
    rw [Fintype.sum_sigma, Fintype.sum_prod_type]
    refine (Finset.sum_eq_single r (fun r' _ hne => ?_) (fun h => absurd (Finset.mem_univ r) h)).trans ?_
    · refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun e _ => ?_
      cases o ⟨(r', j), e⟩ <;> simp [hne]
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => ?_
      cases o ⟨(r, j), e⟩ <;> simp
  have hout_col (o : BipEdge S → Bool) (j : Fin n) :
      mOut (bipGraph S) o (.inr j) = ∑ r : Fin R, (S r j - tbl o r j) := by
    unfold mOut bipGraph
    rw [Fintype.sum_sigma, Fintype.sum_prod_type, Finset.sum_comm]
    refine (Finset.sum_eq_single j (fun j' _ hne => ?_) (fun h => absurd (Finset.mem_univ j) h)).trans ?_
    · refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun e _ => ?_
      cases o ⟨(r, j'), e⟩ <;> simp [hne]
    · refine Finset.sum_congr rfl fun r _ => ?_
      have hadd : (∑ e : Fin (S r j), if o ⟨(r, j), e⟩ = false then 1 else 0) +
          (∑ e : Fin (S r j), if o ⟨(r, j), e⟩ = true then 1 else 0) = S r j := by
        rw [← Finset.sum_add_distrib]
        have h1 (e : Fin (S r j)) : (if o ⟨(r, j), e⟩ = false then 1 else 0) +
            (if o ⟨(r, j), e⟩ = true then 1 else 0) = 1 := by cases o ⟨(r, j), e⟩ <;> rfl
        simp [h1]
      have hT : (∑ e : Fin (S r j), if (if o ⟨(r, j), e⟩ = true then Sum.inr j else Sum.inl r) = Sum.inr j then 1 else 0) =
          ∑ e : Fin (S r j), if o ⟨(r, j), e⟩ = true then 1 else 0 :=
        Finset.sum_congr rfl fun e _ => by cases o ⟨(r, j), e⟩ <;> simp
      rw [hT]; dsimp only [tbl]; omega
  have hcond (o : BipEdge S → Bool) :
      (∀ z : Fin R ⊕ Fin n, mOut (bipGraph S) o z = Sum.elim dRow dCol z) ↔
        (∀ r, ∑ j, tbl o r j = dRow r) ∧ (∀ j, ∑ r, (S r j - tbl o r j) = dCol j) := by
    constructor
    · intro h; exact ⟨fun r => by simpa [hout_row] using h (.inl r),
                      fun j => by simpa [hout_col] using h (.inr j)⟩
    · rintro ⟨hr, hc⟩ z; rcases z with r | j
      · simpa [hout_row] using hr r
      · simpa [hout_col] using hc j
  simp_rw [hcond]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (t := tableBox S) (g := tbl) (fun o _ => htbl_mem o)]
  refine Finset.sum_congr rfl fun X hX => ?_
  by_cases hcondX : (∀ r, ∑ j, X r j = dRow r) ∧ (∀ j, ∑ r, (S r j - X r j) = dCol j)
  · rw [if_pos hcondX]
    -- Count orientations `o` with `tbl o = X` via the product equivalence `(BipEdge S → Bool) ≃ ∀ p, Fin (S p.1 p.2) → Bool`!
    trans ∑ o : BipEdge S → Bool, if tbl o = X then (1 : ℝ) else 0
    · rw [Finset.sum_filter]
      convert Finset.sum_congr rfl fun o _ => ?_
      by_cases ho : tbl o = X <;> simp [ho, hcondX]
    let ψ : (∀ p : Fin R × Fin n, Fin (S p.1 p.2) → Bool) ≃ (BipEdge S → Bool) :=
      { toFun := fun f ⟨p, e⟩ => f p e
        invFun := fun o p e => o ⟨p, e⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    trans ∑ f : ∀ p : Fin R × Fin n, Fin (S p.1 p.2) → Bool,
        if ∀ p : Fin R × Fin n, (∑ e : Fin (S p.1 p.2), if f p e = false then 1 else 0) = X p.1 p.2
        then (1 : ℝ) else 0
    · convert (Fintype.sum_equiv ψ
        (fun f => if ∀ p : Fin R × Fin n, (∑ e : Fin (S p.1 p.2), if f p e = false then 1 else 0) = X p.1 p.2
                  then (1 : ℝ) else 0)
        (fun o => if tbl o = X then (1 : ℝ) else 0)
        fun f => by
          congr 1; apply propext
          constructor
          · intro h; funext r j; exact h (r, j)
          · intro h ⟨r, j⟩; exact congrFun (congrFun h r) j).symm
    · have hprod :
          (∑ f : ∀ p : Fin R × Fin n, Fin (S p.1 p.2) → Bool,
            if ∀ p : Fin R × Fin n, (∑ e : Fin (S p.1 p.2), if f p e = false then 1 else 0) = X p.1 p.2
            then (1 : ℝ) else 0) =
          ∏ p : Fin R × Fin n,
            ∑ o : Fin (S p.1 p.2) → Bool,
              if (∑ e : Fin (S p.1 p.2), if o e = false then 1 else 0) = X p.1 p.2 then (1 : ℝ) else 0 := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hf : ∀ p : Fin R × Fin n, (∑ e : Fin (S p.1 p.2), if f p e = false then 1 else 0) = X p.1 p.2
        · rw [if_pos hf]; symm; exact Finset.prod_eq_one fun p _ => if_pos (hf p)
        · rw [if_neg hf]; symm
          push Not at hf; obtain ⟨p, hp⟩ := hf
          exact Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp)
      rw [hprod]
      simp_rw [card_orient_fin_false_eq_choose]
      exact Fintype.prod_prod_type (fun p : Fin R × Fin n => (Nat.choose (S p.1 p.2) (X p.1 p.2) : ℝ))
  · rw [if_neg hcondX]
    refine Finset.sum_eq_zero fun o ho => ?_
    rw [(Finset.mem_filter.mp ho).2, if_neg hcondX]

/-- **THEOREM A1 — Row-Wise `RR2` for Arbitrary `R × n` Weighted Fisher–Yates Contingency Tables**:
For ANY `R, n : ℕ`, row totals `m : Fin R → ℕ`, column totals `h : Fin n → ℕ`, nonnegative cell
weights `c : Fin R → Fin n → ℝ` (including arbitrary forbidden cells `c r j = 0`), ANY row `r₀`,
ANY distinct columns `u ≠ v`, and ANY `i₁ ≤ i₂`, `j₁ ≤ j₂`:
`P(X_{r₀, u} = i₁, X_{r₀, v} = j₁) * P(X_{r₀, u} = i₂, X_{r₀, v} = j₂)`
`≤ P(X_{r₀, u} = i₁, X_{r₀, v} = j₂) * P(X_{r₀, u} = i₂, X_{r₀, v} = j₁)`. -/
theorem fisher_yates_row_rr2 {R n : ℕ} (m : Fin R → ℕ) (h : Fin n → ℕ)
    (c : Fin R → Fin n → ℝ) (hc : ∀ r j, 0 ≤ c r j)
    (r₀ : Fin R) (u v : Fin n) (huv : u ≠ v)
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) :
    (∑ X ∈ validTables m h, if X r₀ u = i₁ ∧ X r₀ v = j₁ then fyWeight c X else 0) *
    (∑ Y ∈ validTables m h, if Y r₀ u = i₂ ∧ Y r₀ v = j₂ then fyWeight c Y else 0) ≤
    (∑ X ∈ validTables m h, if X r₀ u = i₁ ∧ X r₀ v = j₂ then fyWeight c X else 0) *
    (∑ Y ∈ validTables m h, if Y r₀ u = i₂ ∧ Y r₀ v = j₁ then fyWeight c Y else 0) := by
  -- Mask `(r₀, u)` and `(r₀, v)` out of the paired cell-sum matrix `S = X + Y`!
  let mask (X Y : Table R n) : Table R n := fun r j =>
    if r = r₀ ∧ (j = u ∨ j = v) then 0 else X r j + Y r j
  let SBox : Finset (Table R n) := tableBox (fun r _ => 2 * m r)
  have hmask_mem : ∀ p ∈ validTables m h ×ˢ validTables m h, mask p.1 p.2 ∈ SBox := by
    intro ⟨X, Y⟩ hp
    rw [Finset.mem_product, mem_validTables, mem_validTables] at hp
    rw [mem_tableBox]; intro r j
    dsimp only [mask]
    split_ifs
    · exact Nat.zero_le _
    · have hX : X r j ≤ m r := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq (hp.1.1 r)
      have hY : Y r j ≤ m r := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq (hp.2.1 r)
      omega
  -- Common fiber weight for a masked cell-sum matrix `S` and corner values `(a, b, a', b')`:
  let fiberConst (S : Table R n) (a b a' b' : ℕ) : ℝ :=
    ((c r₀ u) ^ (a + a') / ((a.factorial : ℝ) * (a'.factorial : ℝ))) *
    ((c r₀ v) ^ (b + b') / ((b.factorial : ℝ) * (b'.factorial : ℝ))) *
    ∏ r : Fin R, ∏ j : Fin n,
      if r = r₀ ∧ (j = u ∨ j = v) then 1 else (c r j) ^ (S r j) / ((S r j).factorial : ℝ)
  have hconst_nn (S : Table R n) (a b a' b' : ℕ) : 0 ≤ fiberConst S a b a' b' := by
    dsimp only [fiberConst]
    refine mul_nonneg (mul_nonneg ?_ ?_) ?_
    · exact div_nonneg (pow_nonneg (hc r₀ u) _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    · exact div_nonneg (pow_nonneg (hc r₀ v) _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    · refine Finset.prod_nonneg fun r _ => Finset.prod_nonneg fun j _ => ?_
      split_ifs
      · norm_num
      · exact div_nonneg (pow_nonneg (hc r j) _) (Nat.cast_nonneg _)
  have hconst_symm (S : Table R n) : fiberConst S i₁ j₁ i₂ j₂ = fiberConst S i₁ j₂ i₂ j₁ := by
    dsimp only [fiberConst]
    have h1 : j₁ + j₂ = j₂ + j₁ := add_comm j₁ j₂
    have h2 : (j₁.factorial : ℝ) * (j₂.factorial : ℝ) = (j₂.factorial : ℝ) * (j₁.factorial : ℝ) := mul_comm _ _
    rw [h1, h2]
  -- Core factorization: for ANY `(a, b, a', b')`, the double sum over `(X, Y)` decomposes over `S ∈ SBox`!
  have hdecomp (a b a' b' : ℕ) :
      (∑ X ∈ validTables m h, if X r₀ u = a ∧ X r₀ v = b then fyWeight c X else 0) *
      (∑ Y ∈ validTables m h, if Y r₀ u = a' ∧ Y r₀ v = b' then fyWeight c Y else 0) =
      ∑ S ∈ SBox,
        if (∀ r : Fin R, ∑ j : Fin n, S r j = if r = r₀ then 2 * m r₀ - (a + a' + b + b') else 2 * m r) ∧
           (∀ j : Fin n, ∑ r : Fin R, S r j = if j = u then 2 * h u - (a + a')
                                              else if j = v then 2 * h v - (b + b') else 2 * h j) ∧
           S r₀ u = 0 ∧ S r₀ v = 0 ∧ a + b ≤ m r₀ ∧ a' + b' ≤ m r₀ ∧
           a ≤ h u ∧ a' ≤ h u ∧ b ≤ h v ∧ b' ≤ h v then
          fiberConst S a b a' b' *
            exactOrient (bipGraph S) (Sum.elim
              (Function.update m r₀ (m r₀ - a - b))
              (Function.update (Function.update h u (h u - a')) v (h v - b')))
        else 0 := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    rw [← Finset.sum_fiberwise_of_maps_to (t := SBox) (g := fun p => mask p.1 p.2) hmask_mem]
    refine Finset.sum_congr rfl fun S hS => ?_
    set P_S : Prop :=
      (∀ r : Fin R, ∑ j : Fin n, S r j = if r = r₀ then 2 * m r₀ - (a + a' + b + b') else 2 * m r) ∧
      (∀ j : Fin n, ∑ r : Fin R, S r j = if j = u then 2 * h u - (a + a')
                                         else if j = v then 2 * h v - (b + b') else 2 * h j) ∧
      S r₀ u = 0 ∧ S r₀ v = 0 ∧ a + b ≤ m r₀ ∧ a' + b' ≤ m r₀ ∧
      a ≤ h u ∧ a' ≤ h u ∧ b ≤ h v ∧ b' ≤ h v
    by_cases hPS : P_S
    · rw [if_pos hPS]
      rcases hPS with ⟨hSrow, hScol, hSu0, hSv0, hab, hab', hau, ha'u, hbv, hb'v⟩
      -- Rewrite `exactOrient` via `bipartiteFiber_eq_exactOrient` and match term-by-term with `X`!
      rw [← bipartiteFiber_eq_exactOrient, Finset.mul_sum]
      let dRow := Function.update m r₀ (m r₀ - a - b)
      let dCol := Function.update (Function.update h u (h u - a')) v (h v - b')
      -- Biject pairs `(X, Y)` in the `S`-fiber with `(X r₀ u = a, X r₀ v = b, Y r₀ u = a', Y r₀ v = b')`
      -- onto masked tables `X0 ∈ tableBox S` with `X0 r₀ u = 0, X0 r₀ v = 0`, row sums `dRow`, col sums `dCol`!
      let unMaskX (X0 : Table R n) : Table R n := fun r j =>
        if r = r₀ ∧ j = u then a else if r = r₀ ∧ j = v then b else X0 r j
      let unMaskY (X0 : Table R n) : Table R n := fun r j =>
        if r = r₀ ∧ j = u then a' else if r = r₀ ∧ j = v then b' else S r j - X0 r j
      let maskX (X : Table R n) : Table R n := fun r j =>
        if r = r₀ ∧ (j = u ∨ j = v) then 0 else X r j
      -- Show the LHS fiber sum equals the RHS `tableBox S` sum!
      have hterm_eq (X Y : Table R n)
          (hXY_mask : mask X Y = S)
          (hXu : X r₀ u = a) (hXv : X r₀ v = b) (hYu : Y r₀ u = a') (hYv : Y r₀ v = b') :
          fyWeight c X * fyWeight c Y =
            fiberConst S a b a' b' *
              ∏ r : Fin R, ∏ j : Fin n, (Nat.choose (S r j) (maskX X r j) : ℝ) := by
        unfold fyWeight
        dsimp only [fiberConst]
        rw [← Finset.prod_mul_distrib]
        have h1 :
            (∏ r : Fin R, (∏ j : Fin n, (c r j) ^ (X r j) / ((X r j).factorial : ℝ)) *
              (∏ j : Fin n, (c r j) ^ (Y r j) / ((Y r j).factorial : ℝ))) =
            ∏ r : Fin R, ∏ j : Fin n,
              ((c r j) ^ (X r j) / ((X r j).factorial : ℝ)) *
              ((c r j) ^ (Y r j) / ((Y r j).factorial : ℝ)) :=
          Finset.prod_congr rfl fun r _ => (Finset.prod_mul_distrib).symm
        rw [h1, mul_assoc, ← Finset.prod_mul_distrib]
        -- Extract `(r₀, u)` and `(r₀, v)` from both sides!
        have hcell (r : Fin R) (j : Fin n) (hnot : ¬ (r = r₀ ∧ (j = u ∨ j = v))) :
            ((c r j) ^ (X r j) / ((X r j).factorial : ℝ)) *
            ((c r j) ^ (Y r j) / ((Y r j).factorial : ℝ)) =
            ((c r j) ^ (S r j) / ((S r j).factorial : ℝ)) * (Nat.choose (S r j) (maskX X r j) : ℝ) := by
          have hSxy : S r j = X r j + Y r j := by
            have := congrFun (congrFun hXY_mask r) j; simpa [mask, hnot] using this.symm
          have hmx : maskX X r j = X r j := by simp [maskX, hnot]
          rw [hmx, hSxy, pow_add]
          have hchoose : (Nat.choose (X r j + Y r j) (X r j) : ℝ) *
              ((X r j).factorial : ℝ) * ((Y r j).factorial : ℝ) =
              ((X r j + Y r j).factorial : ℝ) := by
            have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (X r j) (Y r j))
            rw [Nat.add_sub_cancel_left] at hnat
            exact_mod_cast hnat
          have hfx : ((X r j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hfy : ((Y r j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hfxy : ((X r j + Y r j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp [hfx, hfy, hfxy]
          rw [← hchoose]; ring
        -- Split the outer product at `r₀` and inner product at `u` and `v`!
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
        have hrest_r :
            (∏ r ∈ Finset.univ.erase r₀, ∏ j : Fin n,
              ((c r j) ^ (X r j) / ((X r j).factorial : ℝ)) * ((c r j) ^ (Y r j) / ((Y r j).factorial : ℝ))) =
            ∏ r ∈ Finset.univ.erase r₀,
              (∏ j : Fin n, if r = r₀ ∧ (j = u ∨ j = v) then 1 else (c r j) ^ (S r j) / ((S r j).factorial : ℝ)) *
              (∏ j : Fin n, (Nat.choose (S r j) (maskX X r j) : ℝ)) := by
          refine Finset.prod_congr rfl fun r hr => ?_
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          have hne : r ≠ r₀ := Finset.ne_of_mem_erase hr
          have hnot : ¬ (r = r₀ ∧ (j = u ∨ j = v)) := fun h => hne h.1
          rw [if_neg hnot]
          exact hcell r j hnot
        rw [hrest_r, mul_assoc]
        -- Now match the `r₀` row!
        suffices hr0 :
            (∏ j : Fin n, ((c r₀ j) ^ (X r₀ j) / ((X r₀ j).factorial : ℝ)) *
              ((c r₀ j) ^ (Y r₀ j) / ((Y r₀ j).factorial : ℝ))) =
            ((c r₀ u) ^ (a + a') / ((a.factorial : ℝ) * (a'.factorial : ℝ))) *
            ((c r₀ v) ^ (b + b') / ((b.factorial : ℝ) * (b'.factorial : ℝ))) *
            ((∏ j : Fin n, if r₀ = r₀ ∧ (j = u ∨ j = v) then 1 else (c r₀ j) ^ (S r₀ j) / ((S r₀ j).factorial : ℝ)) *
             (∏ j : Fin n, (Nat.choose (S r₀ j) (maskX X r₀ j) : ℝ))) by
          rw [hr0]; ring
        have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
            ← Finset.mul_prod_erase (Finset.univ.erase u) _ hv_mem]
        rw [← Finset.mul_prod_erase Finset.univ (fun j => if r₀ = r₀ ∧ (j = u ∨ j = v) then 1 else (c r₀ j) ^ (S r₀ j) / ((S r₀ j).factorial : ℝ)) (Finset.mem_univ u),
            ← Finset.mul_prod_erase (Finset.univ.erase u) _ hv_mem]
        rw [← Finset.mul_prod_erase Finset.univ (fun j => (Nat.choose (S r₀ j) (maskX X r₀ j) : ℝ)) (Finset.mem_univ u),
            ← Finset.mul_prod_erase (Finset.univ.erase u) _ hv_mem]
        have hrest_j :
            (∏ j ∈ (Finset.univ.erase u).erase v,
              ((c r₀ j) ^ (X r₀ j) / ((X r₀ j).factorial : ℝ)) * ((c r₀ j) ^ (Y r₀ j) / ((Y r₀ j).factorial : ℝ))) =
            (∏ j ∈ (Finset.univ.erase u).erase v,
              if r₀ = r₀ ∧ (j = u ∨ j = v) then 1 else (c r₀ j) ^ (S r₀ j) / ((S r₀ j).factorial : ℝ)) *
            (∏ j ∈ (Finset.univ.erase u).erase v, (Nat.choose (S r₀ j) (maskX X r₀ j) : ℝ)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j hj => ?_
          have hne_v : j ≠ v := Finset.ne_of_mem_erase hj
          have hne_u : j ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          have hnot : ¬ (r₀ = r₀ ∧ (j = u ∨ j = v)) := by tauto
          rw [if_neg hnot]
          exact hcell r₀ j hnot
        rw [hrest_j, hXu, hXv, hYu, hYv, hSu0, hSv0]
        simp only [maskX, true_and, true_or, or_true, ↓reduceIte, Nat.choose_self, Nat.cast_one,
          one_mul, pow_add]
        ring
      -- Filter both sums to their exact nonzero supports so `maskX` and `(unMaskX, unMaskY)` are exact inverses!
      have hlhs_filt :
          (∑ p ∈ (validTables m h ×ˢ validTables m h).filter (fun p => mask p.1 p.2 = S),
            (if p.1 r₀ u = a ∧ p.1 r₀ v = b then fyWeight c p.1 else 0) *
            (if p.2 r₀ u = a' ∧ p.2 r₀ v = b' then fyWeight c p.2 else 0)) =
          ∑ p ∈ ((validTables m h ×ˢ validTables m h).filter (fun p => mask p.1 p.2 = S)).filter
              (fun p => p.1 r₀ u = a ∧ p.1 r₀ v = b ∧ p.2 r₀ u = a' ∧ p.2 r₀ v = b'),
            fyWeight c p.1 * fyWeight c p.2 := by
        symm
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h1 : p.1 r₀ u = a ∧ p.1 r₀ v = b <;> by_cases h2 : p.2 r₀ u = a' ∧ p.2 r₀ v = b' <;>
          simp [h1, h2]
      have hrhs_filt :
          (∑ X ∈ tableBox S, fiberConst S a b a' b' *
            if (∀ r, ∑ j, X r j = dRow r) ∧ (∀ j, ∑ r, (S r j - X r j) = dCol j) then
              ∏ r : Fin R, ∏ j : Fin n, (Nat.choose (S r j) (X r j) : ℝ)
            else 0) =
          ∑ X ∈ (tableBox S).filter (fun X => (∀ r, ∑ j, X r j = dRow r) ∧ (∀ j, ∑ r, (S r j - X r j) = dCol j)),
            fiberConst S a b a' b' * ∏ r : Fin R, ∏ j : Fin n, (Nat.choose (S r j) (X r j) : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun X _ => ?_
        split_ifs <;> ring
      rw [hlhs_filt, hrhs_filt]
      refine Finset.sum_nbij' (fun p => maskX p.1) (fun X0 => (unMaskX X0, unMaskY X0)) ?_ ?_ ?_ ?_ ?_
      · -- `maskX p.1` lands in the filtered RHS set
        intro ⟨X, Y⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, mem_validTables] at hp
        rcases hp with ⟨⟨⟨⟨hXr, hXc⟩, ⟨hYr, hYc⟩⟩, hmask⟩, hXu, hXv, hYu, hYv⟩
        rw [Finset.mem_filter, mem_tableBox]
        refine ⟨fun r j => ?_, ⟨fun r => ?_, fun j => ?_⟩⟩
        · dsimp only [maskX]
          by_cases hnot : r = r₀ ∧ (j = u ∨ j = v)
          · simp [hnot]
          · simp only [hnot, ↓reduceIte]
            have := congrFun (congrFun hmask r) j
            simp only [mask, hnot, ↓reduceIte] at this
            omega
        · by_cases hr : r = r₀
          · subst r
            simp only [dRow, Function.update_self]
            have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
            have hXr0 := hXr r₀
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
                ← Finset.add_sum_erase (Finset.univ.erase u) _ hv_mem] at hXr0 ⊢
            have hrest : ∑ j ∈ (Finset.univ.erase u).erase v, maskX X r₀ j =
                ∑ j ∈ (Finset.univ.erase u).erase v, X r₀ j := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hne_v : j ≠ v := Finset.ne_of_mem_erase hj
              have hne_u : j ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
              simp [maskX, hne_u, hne_v]
            rw [hrest]; simp only [maskX, true_and, true_or, or_true, ↓reduceIte, zero_add]
            rw [hXu, hXv] at hXr0; omega
          · simp only [dRow, Function.update_of_ne hr]
            have heq : ∑ j : Fin n, maskX X r j = ∑ j : Fin n, X r j :=
              Finset.sum_congr rfl fun j _ => by simp [maskX, hr]
            rw [heq, hXr r]
        · have hsub (r : Fin R) : S r j - maskX X r j = if r = r₀ ∧ (j = u ∨ j = v) then 0 else Y r j := by
            by_cases hnot : r = r₀ ∧ (j = u ∨ j = v)
            · rcases hnot with ⟨rfl, rfl | rfl⟩ <;> simp [hSu0, hSv0, maskX]
            · have := congrFun (congrFun hmask r) j
              simp only [mask, hnot, ↓reduceIte] at this
              simp only [maskX, hnot, ↓reduceIte]; omega
          simp_rw [hsub]
          by_cases hjv : j = v
          · subst j
            simp only [dCol, Function.update_self]
            have hYv0 := hYc v
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)] at hYv0 ⊢
            have hrest : ∑ r ∈ Finset.univ.erase r₀, (if r = r₀ ∧ (v = u ∨ True) then 0 else Y r v) =
                ∑ r ∈ Finset.univ.erase r₀, Y r v :=
              Finset.sum_congr rfl fun r hr => by simp [Finset.ne_of_mem_erase hr]
            rw [hrest]; simp only [true_and, or_true, ↓reduceIte, zero_add]
            rw [hYv] at hYv0; omega
          · by_cases hju : j = u
            · subst j
              simp only [dCol, Function.update_of_ne hjv, Function.update_self]
              have hYu0 := hYc u
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)] at hYu0 ⊢
              have hrest : ∑ r ∈ Finset.univ.erase r₀, (if r = r₀ ∧ (True ∨ u = v) then 0 else Y r u) =
                  ∑ r ∈ Finset.univ.erase r₀, Y r u :=
                Finset.sum_congr rfl fun r hr => by simp [Finset.ne_of_mem_erase hr]
              rw [hrest]; simp only [true_and, true_or, ↓reduceIte, zero_add]
              rw [hYu] at hYu0; omega
            · simp only [dCol, Function.update_of_ne hjv, Function.update_of_ne hju]
              have heq : ∑ r : Fin R, (if r = r₀ ∧ (j = u ∨ j = v) then 0 else Y r j) = ∑ r : Fin R, Y r j :=
                Finset.sum_congr rfl fun r _ => by simp [hju, hjv]
              rw [heq, hYc j]
      · -- `(unMaskX X0, unMaskY X0)` lands in the filtered LHS set
        intro X0 hX0
        simp only [Finset.mem_filter, mem_tableBox] at hX0
        rcases hX0 with ⟨hX0le, hX0row, hX0col⟩
        have hX0u0 : X0 r₀ u = 0 := Nat.eq_zero_of_le_zero (by rw [← hSu0]; exact hX0le r₀ u)
        have hX0v0 : X0 r₀ v = 0 := Nat.eq_zero_of_le_zero (by rw [← hSv0]; exact hX0le r₀ v)
        simp only [Finset.mem_filter, Finset.mem_product, mem_validTables]
        refine ⟨⟨⟨⟨fun r => ?_, fun j => ?_⟩, ⟨fun r => ?_, fun j => ?_⟩⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
        · -- Row sum of `unMaskX X0` equals `m r`
          by_cases hr : r = r₀
          · subst r
            have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
            have h0 := hX0row r₀
            simp only [dRow, Function.update_self] at h0
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
                ← Finset.add_sum_erase (Finset.univ.erase u) _ hv_mem] at h0 ⊢
            have hrest : ∑ j ∈ (Finset.univ.erase u).erase v, unMaskX X0 r₀ j =
                ∑ j ∈ (Finset.univ.erase u).erase v, X0 r₀ j :=
              Finset.sum_congr rfl fun j hj => by
                have hne_v : j ≠ v := Finset.ne_of_mem_erase hj
                have hne_u : j ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
                simp [unMaskX, hne_u, hne_v]
            rw [hrest]; simp only [unMaskX, true_and, huv.symm, ↓reduceIte]
            rw [hX0u0, hX0v0] at h0; omega
          · have h0 := hX0row r
            simp only [dRow, Function.update_of_ne hr] at h0
            have heq : ∑ j : Fin n, unMaskX X0 r j = ∑ j : Fin n, X0 r j :=
              Finset.sum_congr rfl fun j _ => by simp [unMaskX, hr]
            rw [heq, h0]
        · -- Col sum of `unMaskX X0` equals `h j`
          have hSsum := hScol j
          have hYsum := hX0col j
          have hadd : (∑ r : Fin R, X0 r j) + (∑ r : Fin R, (S r j - X0 r j)) = ∑ r : Fin R, S r j := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun r _ => Nat.add_sub_of_le (hX0le r j)
          by_cases hjv : j = v
          · subst j
            simp only [huv.symm, ↓reduceIte] at hSsum
            simp only [dCol, Function.update_self] at hYsum
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)] at hadd ⊢
            have hrest : ∑ r ∈ Finset.univ.erase r₀, unMaskX X0 r v = ∑ r ∈ Finset.univ.erase r₀, X0 r v :=
              Finset.sum_congr rfl fun r hr => by simp [unMaskX, Finset.ne_of_mem_erase hr]
            rw [hrest]; simp only [unMaskX, true_and, huv.symm, ↓reduceIte]
            rw [hX0v0] at hadd; omega
          · by_cases hju : j = u
            · subst j
              simp only [↓reduceIte] at hSsum
              simp only [dCol, Function.update_of_ne hjv, Function.update_self] at hYsum
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)] at hadd ⊢
              have hrest : ∑ r ∈ Finset.univ.erase r₀, unMaskX X0 r u = ∑ r ∈ Finset.univ.erase r₀, X0 r u :=
                Finset.sum_congr rfl fun r hr => by simp [unMaskX, Finset.ne_of_mem_erase hr]
              rw [hrest]; simp only [unMaskX, true_and, ↓reduceIte]
              rw [hX0u0] at hadd; omega
            · simp only [hju, hjv, ↓reduceIte] at hSsum
              simp only [dCol, Function.update_of_ne hjv, Function.update_of_ne hju] at hYsum
              have heq : ∑ r : Fin R, unMaskX X0 r j = ∑ r : Fin R, X0 r j :=
                Finset.sum_congr rfl fun r _ => by simp [unMaskX, hju, hjv]
              rw [heq]; omega
        · -- Row sum of `unMaskY X0` equals `m r`
          have hSsum := hSrow r
          have hXsum := hX0row r
          have hadd : (∑ j : Fin n, X0 r j) + (∑ j : Fin n, (S r j - X0 r j)) = ∑ j : Fin n, S r j := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => Nat.add_sub_of_le (hX0le r j)
          by_cases hr : r = r₀
          · subst r
            simp only [↓reduceIte] at hSsum
            simp only [dRow, Function.update_self] at hXsum
            have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
            rw [← Finset.add_sum_erase Finset.univ (fun j => S r₀ j - X0 r₀ j) (Finset.mem_univ u),
                ← Finset.add_sum_erase (Finset.univ.erase u) (fun j => S r₀ j - X0 r₀ j) hv_mem] at hadd
            rw [← Finset.add_sum_erase Finset.univ (fun j => unMaskY X0 r₀ j) (Finset.mem_univ u),
                ← Finset.add_sum_erase (Finset.univ.erase u) (fun j => unMaskY X0 r₀ j) hv_mem]
            have hrest : ∑ j ∈ (Finset.univ.erase u).erase v, unMaskY X0 r₀ j =
                ∑ j ∈ (Finset.univ.erase u).erase v, (S r₀ j - X0 r₀ j) :=
              Finset.sum_congr rfl fun j hj => by
                have hne_v : j ≠ v := Finset.ne_of_mem_erase hj
                have hne_u : j ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
                simp [unMaskY, hne_u, hne_v]
            rw [hrest]; simp only [unMaskY, true_and, huv.symm, ↓reduceIte]
            rw [hSu0, hSv0] at hadd; simp only [Nat.zero_sub, zero_add] at hadd; omega
          · simp only [hr, ↓reduceIte] at hSsum
            simp only [dRow, Function.update_of_ne hr] at hXsum
            have heq : ∑ j : Fin n, unMaskY X0 r j = ∑ j : Fin n, (S r j - X0 r j) :=
              Finset.sum_congr rfl fun j _ => by simp [unMaskY, hr]
            rw [heq]; omega
        · -- Col sum of `unMaskY X0` equals `h j`
          by_cases hjv : j = v
          · subst j
            have h0 := hX0col v; simp only [dCol, Function.update_self] at h0
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)] at h0 ⊢
            have hrest : ∑ r ∈ Finset.univ.erase r₀, unMaskY X0 r v =
                ∑ r ∈ Finset.univ.erase r₀, (S r v - X0 r v) :=
              Finset.sum_congr rfl fun r hr => by simp [unMaskY, Finset.ne_of_mem_erase hr]
            rw [hrest]; simp only [unMaskY, true_and, huv.symm, ↓reduceIte]
            rw [hSv0] at h0; simp only [Nat.zero_sub, zero_add] at h0; omega
          · by_cases hju : j = u
            · subst j
              have h0 := hX0col u; simp only [dCol, Function.update_of_ne hjv, Function.update_self] at h0
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)] at h0 ⊢
              have hrest : ∑ r ∈ Finset.univ.erase r₀, unMaskY X0 r u =
                  ∑ r ∈ Finset.univ.erase r₀, (S r u - X0 r u) :=
                Finset.sum_congr rfl fun r hr => by simp [unMaskY, Finset.ne_of_mem_erase hr]
              rw [hrest]; simp only [unMaskY, true_and, ↓reduceIte]
              rw [hSu0] at h0; simp only [Nat.zero_sub, zero_add] at h0; omega
            · have h0 := hX0col j; simp only [dCol, Function.update_of_ne hjv, Function.update_of_ne hju] at h0
              have heq : ∑ r : Fin R, unMaskY X0 r j = ∑ r : Fin R, (S r j - X0 r j) :=
                Finset.sum_congr rfl fun r _ => by simp [unMaskY, hju, hjv]
              rw [heq, h0]
        · -- `mask (unMaskX X0) (unMaskY X0) = S`
          funext r j
          dsimp only [mask, unMaskX, unMaskY]
          by_cases hnot : r = r₀ ∧ (j = u ∨ j = v)
          · rcases hnot with ⟨rfl, rfl | rfl⟩ <;> simp [hSu0, hSv0]
          · have h1 : ¬ (r = r₀ ∧ j = u) := fun h => hnot ⟨h.1, Or.inl h.2⟩
            have h2 : ¬ (r = r₀ ∧ j = v) := fun h => hnot ⟨h.1, Or.inr h.2⟩
            simp only [hnot, h1, h2, ↓reduceIte]
            exact Nat.add_sub_of_le (hX0le r j)
        · simp [unMaskX]
        · simp [unMaskX, huv.symm]
        · simp [unMaskY]
        · simp [unMaskY, huv.symm]
      · -- Left inverse: `(unMaskX (maskX X), unMaskY (maskX X)) = (X, Y)`
        intro ⟨X, Y⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        rcases hp with ⟨⟨_, hmask⟩, hXu, hXv, hYu, hYv⟩
        refine Prod.ext (funext fun r => funext fun j => ?_) (funext fun r => funext fun j => ?_)
        · dsimp only [unMaskX, maskX]
          by_cases h1 : r = r₀ ∧ j = u
          · rcases h1 with ⟨rfl, rfl⟩; simp [hXu]
          · by_cases h2 : r = r₀ ∧ j = v
            · rcases h2 with ⟨hr, hj⟩; subst r; subst j; simp [huv.symm, hXv]
            · have hnot : ¬ (r = r₀ ∧ (j = u ∨ j = v)) := by tauto
              simp [h1, h2, hnot]
        · dsimp only [unMaskY, maskX]
          by_cases h1 : r = r₀ ∧ j = u
          · rcases h1 with ⟨rfl, rfl⟩; simp [hYu]
          · by_cases h2 : r = r₀ ∧ j = v
            · rcases h2 with ⟨hr, hj⟩; subst r; subst j; simp [huv.symm, hYv]
            · have hnot : ¬ (r = r₀ ∧ (j = u ∨ j = v)) := by tauto
              have hSxy := congrFun (congrFun hmask r) j
              simp only [mask, hnot, ↓reduceIte] at hSxy
              simp only [h1, h2, hnot, ↓reduceIte]; omega
      · -- Right inverse: `maskX (unMaskX X0) = X0`
        intro X0 hX0
        simp only [Finset.mem_filter, mem_tableBox] at hX0
        funext r j
        dsimp only [maskX, unMaskX]
        by_cases hnot : r = r₀ ∧ (j = u ∨ j = v)
        · rcases hnot with ⟨hr, hj | hj⟩
          · subst r; subst j
            have h0 : X0 r₀ u = 0 := Nat.eq_zero_of_le_zero (by rw [← hSu0]; exact hX0.1 r₀ u)
            simp [h0]
          · subst r; subst j
            have h0 : X0 r₀ v = 0 := Nat.eq_zero_of_le_zero (by rw [← hSv0]; exact hX0.1 r₀ v)
            simp [h0]
        · have h1 : ¬ (r = r₀ ∧ j = u) := fun h => hnot ⟨h.1, Or.inl h.2⟩
          have h2 : ¬ (r = r₀ ∧ j = v) := fun h => hnot ⟨h.1, Or.inr h.2⟩
          simp [hnot, h1, h2]
      · -- Term equality!
        intro ⟨X, Y⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        rcases hp with ⟨⟨_, hmask⟩, hXu, hXv, hYu, hYv⟩
        exact hterm_eq X Y hmask hXu hXv hYu hYv
    · -- `¬ P_S`: every term in the `S`-fiber is 0!
      rw [if_neg hPS]
      refine Finset.sum_eq_zero fun ⟨X, Y⟩ hp => ?_
      simp only [Finset.mem_filter, Finset.mem_product, mem_validTables] at hp
      rcases hp with ⟨⟨⟨hXr, hXc⟩, ⟨hYr, hYc⟩⟩, hmask⟩
      by_cases hcond : (X r₀ u = a ∧ X r₀ v = b) ∧ (Y r₀ u = a' ∧ Y r₀ v = b')
      · exfalso; apply hPS
        rcases hcond with ⟨⟨hXu, hXv⟩, ⟨hYu, hYv⟩⟩
        have hSu0 : S r₀ u = 0 := by have := congrFun (congrFun hmask r₀) u; simpa [mask] using this.symm
        have hSv0 : S r₀ v = 0 := by have := congrFun (congrFun hmask r₀) v; simpa [mask] using this.symm
        have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        have hab : a + b ≤ m r₀ := by
          have h0 := hXr r₀
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
              ← Finset.add_sum_erase (Finset.univ.erase u) _ hv_mem] at h0
          omega
        have hab' : a' + b' ≤ m r₀ := by
          have h0 := hYr r₀
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
              ← Finset.add_sum_erase (Finset.univ.erase u) _ hv_mem] at h0
          omega
        have hau : a ≤ h u := by
          have h0 := hXc u; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)] at h0; omega
        have ha'u : a' ≤ h u := by
          have h0 := hYc u; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)] at h0; omega
        have hbv : b ≤ h v := by
          have h0 := hXc v; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)] at h0; omega
        have hb'v : b' ≤ h v := by
          have h0 := hYc v; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)] at h0; omega
        refine ⟨fun r => ?_, fun j => ?_, hSu0, hSv0, hab, hab', hau, ha'u, hbv, hb'v⟩
        · by_cases hr : r = r₀
          · subst r; rw [if_pos rfl]
            have h0 := hXr r₀; have h1 := hYr r₀
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
                ← Finset.add_sum_erase (Finset.univ.erase u) _ hv_mem] at h0 h1 ⊢
            have hrest : ∑ j ∈ (Finset.univ.erase u).erase v, S r₀ j =
                ∑ j ∈ (Finset.univ.erase u).erase v, (X r₀ j + Y r₀ j) :=
              Finset.sum_congr rfl fun j hj => by
                have hne_v : j ≠ v := Finset.ne_of_mem_erase hj
                have hne_u : j ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
                have := congrFun (congrFun hmask r₀) j; simpa [mask, hne_u, hne_v] using this.symm
            rw [hSu0, hSv0, hrest, Finset.sum_add_distrib]; omega
          · rw [if_neg hr]
            have heq : ∑ j : Fin n, S r j = ∑ j : Fin n, (X r j + Y r j) :=
              Finset.sum_congr rfl fun j _ => by
                have := congrFun (congrFun hmask r) j; simpa [mask, hr] using this.symm
            rw [heq, Finset.sum_add_distrib, hXr r, hYr r]; omega
        · by_cases hju : j = u
          · subst j; rw [if_pos rfl]
            have h0 := hXc u; have h1 := hYc u
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)] at h0 h1 ⊢
            have hrest : ∑ r ∈ Finset.univ.erase r₀, S r u =
                ∑ r ∈ Finset.univ.erase r₀, (X r u + Y r u) :=
              Finset.sum_congr rfl fun r hr => by
                have := congrFun (congrFun hmask r) u; simpa [mask, Finset.ne_of_mem_erase hr] using this.symm
            rw [hSu0, hrest, Finset.sum_add_distrib]; omega
          · by_cases hjv : j = v
            · subst j; rw [if_neg hju, if_pos rfl]
              have h0 := hXc v; have h1 := hYc v
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)] at h0 h1 ⊢
              have hrest : ∑ r ∈ Finset.univ.erase r₀, S r v =
                  ∑ r ∈ Finset.univ.erase r₀, (X r v + Y r v) :=
                Finset.sum_congr rfl fun r hr => by
                  have := congrFun (congrFun hmask r) v; simpa [mask, Finset.ne_of_mem_erase hr] using this.symm
              rw [hSv0, hrest, Finset.sum_add_distrib]; omega
            · rw [if_neg hju, if_neg hjv]
              have heq : ∑ r : Fin R, S r j = ∑ r : Fin R, (X r j + Y r j) :=
                Finset.sum_congr rfl fun r _ => by
                  have := congrFun (congrFun hmask r) j; simpa [mask, hju, hjv] using this.symm
              rw [heq, Finset.sum_add_distrib, hXc j, hYc j]; omega
      · by_cases h1 : X r₀ u = a ∧ X r₀ v = b
        · have h2 : ¬ (Y r₀ u = a' ∧ Y r₀ v = b') := fun h2 => hcond ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
  -- Now compare LHS and RHS fiber-by-fiber using `three_vertex_orientation_ineq`!
  rw [hdecomp i₁ j₁ i₂ j₂, hdecomp i₁ j₂ i₂ j₁]
  refine Finset.sum_le_sum fun S _ => ?_
  have hP_iff :
      ((∀ r : Fin R, ∑ j : Fin n, S r j = if r = r₀ then 2 * m r₀ - (i₁ + i₂ + j₁ + j₂) else 2 * m r) ∧
       (∀ j : Fin n, ∑ r : Fin R, S r j = if j = u then 2 * h u - (i₁ + i₂)
                                          else if j = v then 2 * h v - (j₁ + j₂) else 2 * h j) ∧
       S r₀ u = 0 ∧ S r₀ v = 0 ∧ i₁ + j₁ ≤ m r₀ ∧ i₂ + j₂ ≤ m r₀ ∧
       i₁ ≤ h u ∧ i₂ ≤ h u ∧ j₁ ≤ h v ∧ j₂ ≤ h v) →
      ((∀ r : Fin R, ∑ j : Fin n, S r j = if r = r₀ then 2 * m r₀ - (i₁ + i₂ + j₂ + j₁) else 2 * m r) ∧
       (∀ j : Fin n, ∑ r : Fin R, S r j = if j = u then 2 * h u - (i₁ + i₂)
                                          else if j = v then 2 * h v - (j₂ + j₁) else 2 * h j) ∧
       S r₀ u = 0 ∧ S r₀ v = 0 ∧ i₁ + j₂ ≤ m r₀ ∧ i₂ + j₁ ≤ m r₀ ∧
       i₁ ≤ h u ∧ i₂ ≤ h u ∧ j₂ ≤ h v ∧ j₁ ≤ h v) := by
    rintro ⟨hr, hc', hsu, hsv, h1, h2, h3, h4, h5, h6⟩
    refine ⟨fun r => by rw [hr r]; split_ifs <;> omega,
            fun j => by rw [hc' j]; split_ifs <;> omega,
            hsu, hsv, by omega, by omega, h3, h4, h6, h5⟩
  by_cases hL :
      (∀ r : Fin R, ∑ j : Fin n, S r j = if r = r₀ then 2 * m r₀ - (i₁ + i₂ + j₁ + j₂) else 2 * m r) ∧
      (∀ j : Fin n, ∑ r : Fin R, S r j = if j = u then 2 * h u - (i₁ + i₂)
                                         else if j = v then 2 * h v - (j₁ + j₂) else 2 * h j) ∧
      S r₀ u = 0 ∧ S r₀ v = 0 ∧ i₁ + j₁ ≤ m r₀ ∧ i₂ + j₂ ≤ m r₀ ∧
      i₁ ≤ h u ∧ i₂ ≤ h u ∧ j₁ ≤ h v ∧ j₂ ≤ h v
  · have hR := hP_iff hL
    rw [if_pos hL, if_pos hR, hconst_symm S]
    refine mul_le_mul_of_nonneg_left ?_ (hconst_nn S i₁ j₂ i₂ j₁)
    rcases hL with ⟨hSrow, hScol, _, _, hab, hab', hau, ha'u, hbv, hb'v⟩
    -- Apply `three_vertex_orientation_ineq` to `bipGraph S` with `(v₀, v₁, v₂) = (.inl r₀, .inr u, .inr v)`!
    let dL := Sum.elim (Function.update m r₀ (m r₀ - i₁ - j₁))
      (Function.update (Function.update h u (h u - i₂)) v (h v - j₂))
    let dR := Sum.elim (Function.update m r₀ (m r₀ - i₁ - j₂))
      (Function.update (Function.update h u (h u - i₂)) v (h v - j₁))
    have hsum_mh : ∑ r : Fin R, m r = ∑ j : Fin n, h j := by
      have h1 : 2 * ∑ r : Fin R, m r - (i₁ + i₂ + j₁ + j₂) = ∑ r : Fin R, ∑ j : Fin n, S r j := by
        rw [← Finset.add_sum_erase Finset.univ m (Finset.mem_univ r₀),
            ← Finset.add_sum_erase Finset.univ (fun r => ∑ j, S r j) (Finset.mem_univ r₀)]
        have hrest : ∑ r ∈ Finset.univ.erase r₀, ∑ j : Fin n, S r j =
            2 * ∑ r ∈ Finset.univ.erase r₀, m r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr => by rw [hSrow r, if_neg (Finset.ne_of_mem_erase hr)]
        rw [hSrow r₀, if_pos rfl, hrest]; omega
      have h2 : 2 * ∑ j : Fin n, h j - (i₁ + i₂ + j₁ + j₂) = ∑ r : Fin R, ∑ j : Fin n, S r j := by
        rw [Finset.sum_comm]
        have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        rw [← Finset.add_sum_erase Finset.univ h (Finset.mem_univ u),
            ← Finset.add_sum_erase (Finset.univ.erase u) h hv_mem,
            ← Finset.add_sum_erase Finset.univ (fun j => ∑ r, S r j) (Finset.mem_univ u),
            ← Finset.add_sum_erase (Finset.univ.erase u) (fun j => ∑ r, S r j) hv_mem]
        have hrest : ∑ j ∈ (Finset.univ.erase u).erase v, ∑ r : Fin R, S r j =
            2 * ∑ j ∈ (Finset.univ.erase u).erase v, h j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => by
            have hne_v : j ≠ v := Finset.ne_of_mem_erase hj
            have hne_u : j ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
            rw [hScol j, if_neg hne_u, if_neg hne_v]
        rw [hScol u, if_pos rfl, hScol v, if_neg huv.symm, if_pos rfl, hrest]; omega
      have hge1 : i₁ + i₂ + j₁ + j₂ ≤ 2 * ∑ r : Fin R, m r := by
        have := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r₀); omega
      have hge2 : i₁ + i₂ + j₁ + j₂ ≤ 2 * ∑ j : Fin n, h j := by
        have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        have htot : h u + h v ≤ ∑ j : Fin n, h j := by
          rw [← Finset.add_sum_erase Finset.univ h (Finset.mem_univ u),
              ← Finset.add_sum_erase (Finset.univ.erase u) h hv_mem]; omega
        omega
      omega
    have hsum_d (a b a' b' : ℕ) (h1 : a + b ≤ m r₀) (h2 : a' ≤ h u) (h3 : b' ≤ h v)
        (h4 : a + a' + b + b' = i₁ + i₂ + j₁ + j₂) :
        ∑ z : Fin R ⊕ Fin n, Sum.elim (Function.update m r₀ (m r₀ - a - b))
            (Function.update (Function.update h u (h u - a')) v (h v - b')) z =
          Fintype.card (BipEdge S) := by
      rw [Fintype.sum_sum_type, card_bipEdge]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have hrow_s : ∑ r : Fin R, Function.update m r₀ (m r₀ - a - b) r = (∑ r, m r) - (a + b) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀),
            ← Finset.add_sum_erase Finset.univ m (Finset.mem_univ r₀), Function.update_self]
        have hr : ∑ r ∈ Finset.univ.erase r₀, Function.update m r₀ (m r₀ - a - b) r =
            ∑ r ∈ Finset.univ.erase r₀, m r :=
          Finset.sum_congr rfl fun r hr => Function.update_of_ne (Finset.ne_of_mem_erase hr) _ _
        rw [hr]; omega
      have hcol_s : ∑ j : Fin n, Function.update (Function.update h u (h u - a')) v (h v - b') j =
          (∑ j, h j) - (a' + b') := by
        have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
            ← Finset.add_sum_erase (Finset.univ.erase u) _ hv_mem,
            ← Finset.add_sum_erase Finset.univ h (Finset.mem_univ u),
            ← Finset.add_sum_erase (Finset.univ.erase u) h hv_mem]
        have hrest : ∑ j ∈ (Finset.univ.erase u).erase v,
            Function.update (Function.update h u (h u - a')) v (h v - b') j =
            ∑ j ∈ (Finset.univ.erase u).erase v, h j :=
          Finset.sum_congr rfl fun j hj => by
            have hne_v : j ≠ v := Finset.ne_of_mem_erase hj
            have hne_u : j ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
            simp [Function.update_of_ne hne_v, Function.update_of_ne hne_u]
        simp only [Function.update_of_ne huv, Function.update_self, hrest]; omega
      have hS_tot : ∑ r : Fin R, ∑ j : Fin n, S r j = 2 * (∑ r, m r) - (i₁ + i₂ + j₁ + j₂) := by
        rw [← Finset.add_sum_erase Finset.univ (fun r => ∑ j, S r j) (Finset.mem_univ r₀),
            ← Finset.add_sum_erase Finset.univ m (Finset.mem_univ r₀)]
        have hrest : ∑ r ∈ Finset.univ.erase r₀, ∑ j : Fin n, S r j =
            2 * ∑ r ∈ Finset.univ.erase r₀, m r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr => by rw [hSrow r, if_neg (Finset.ne_of_mem_erase hr)]
        rw [hSrow r₀, if_pos rfl, hrest]; omega
      have hm_ge : a + b ≤ ∑ r, m r :=
        le_trans h1 (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r₀))
      have hh_ge : a' + b' ≤ ∑ j, h j := by
        have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        have htot : h u + h v ≤ ∑ j : Fin n, h j := by
          rw [← Finset.add_sum_erase Finset.univ h (Finset.mem_univ u),
              ← Finset.add_sum_erase (Finset.univ.erase u) h hv_mem]; omega
        omega
      rw [hrow_s, hcol_s, hS_tot]; omega
    exact three_vertex_orientation_ineq (.inl r₀) (.inr u) (.inr v)
      (by simp) (by simp) (by simp [huv]) (Fintype.card (BipEdge S)) rfl (bipGraph S) dL dR
      (fun z hz0 hz1 hz2 => by
        rcases z with r | j
        · have hr : r ≠ r₀ := fun h => hz0 (congrArg Sum.inl h)
          rw [mDeg_bipGraph_row, hSrow r, if_neg hr]
          dsimp only [dL, dR]; simp only [Sum.elim_inl, Function.update_of_ne hr]; exact ⟨trivial, trivial⟩
        · have hju : j ≠ u := fun h => hz1 (congrArg Sum.inr h)
          have hjv : j ≠ v := fun h => hz2 (congrArg Sum.inr h)
          rw [mDeg_bipGraph_col, hScol j, if_neg hju, if_neg hjv]
          dsimp only [dL, dR]; simp only [Sum.elim_inr, Function.update_of_ne hjv, Function.update_of_ne hju]; exact ⟨trivial, trivial⟩)
      (by dsimp only [dL, dR]; simp only [Sum.elim_inr, Function.update_of_ne huv, Function.update_self])
      (by rw [mDeg_bipGraph_col, hScol u, if_pos rfl]; dsimp only [dL]; simp only [Sum.elim_inr, Function.update_of_ne huv, Function.update_self]; omega)
      (by rw [mDeg_bipGraph_col, hScol v, if_neg huv.symm, if_pos rfl]; dsimp only [dL, dR]; simp only [Sum.elim_inr, Function.update_self]; omega)
      (by dsimp only [dL, dR]; simp only [Sum.elim_inr, Function.update_self]; omega)
      (hsum_d i₁ j₁ i₂ j₂ hab ha'u hb'v rfl)
      (hsum_d i₁ j₂ i₂ j₁ (by omega) ha'u hbv (by omega))
  · rw [if_neg hL]
    split_ifs
    · exact mul_nonneg (hconst_nn S i₁ j₂ i₂ j₁) (by
        unfold exactOrient; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    · exact le_rfl

/-- **Corollary A1' — Column-Wise `RR2` for Arbitrary `R × n` Weighted Fisher–Yates Contingency Tables**:
By transposing `X ↦ Xᵀ`, every column `(X_{1, j₀}, ..., X_{R, j₀})` also satisfies full 2-urn `RR2`. -/
theorem fisher_yates_col_rr2 {R n : ℕ} (m : Fin R → ℕ) (h : Fin n → ℕ)
    (c : Fin R → Fin n → ℝ) (hc : ∀ r j, 0 ≤ c r j)
    (j₀ : Fin n) (r₁ r₂ : Fin R) (hr : r₁ ≠ r₂)
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) :
    (∑ X ∈ validTables m h, if X r₁ j₀ = i₁ ∧ X r₂ j₀ = j₁ then fyWeight c X else 0) *
    (∑ Y ∈ validTables m h, if Y r₁ j₀ = i₂ ∧ Y r₂ j₀ = j₂ then fyWeight c Y else 0) ≤
    (∑ X ∈ validTables m h, if X r₁ j₀ = i₁ ∧ X r₂ j₀ = j₂ then fyWeight c X else 0) *
    (∑ Y ∈ validTables m h, if Y r₁ j₀ = i₂ ∧ Y r₂ j₀ = j₁ then fyWeight c Y else 0) := by
  have htr := fisher_yates_row_rr2 h m (fun j r => c r j) (fun j r => hc r j) j₀ r₁ r₂ hr hi hj
  have hsum_eq (a b : ℕ) :
      (∑ X ∈ validTables m h, if X r₁ j₀ = a ∧ X r₂ j₀ = b then fyWeight c X else 0) =
      (∑ X ∈ validTables h m, if X j₀ r₁ = a ∧ X j₀ r₂ = b then fyWeight (fun j r => c r j) X else 0) := by
    refine Finset.sum_nbij' (fun X j r => X r j) (fun X r j => X j r) ?_ ?_ ?_ ?_ ?_
    · intro X hX; rw [mem_validTables] at hX ⊢; exact ⟨hX.2, hX.1⟩
    · intro X hX; rw [mem_validTables] at hX ⊢; exact ⟨hX.2, hX.1⟩
    · intro X _; rfl
    · intro X _; rfl
    · intro X _
      unfold fyWeight
      rw [Finset.prod_comm]
  rw [hsum_eq i₁ j₁, hsum_eq i₂ j₂, hsum_eq i₁ j₂, hsum_eq i₂ j₁]
  exact htr

/-! ## Part 4: Full Row-Wise & Column-Wise CNA for Arbitrary `R × n` Weighted Binary `0/1` Contingency Tables -/

/-- Set of all `R × n` binary (`0/1`) contingency tables with fixed row totals `m`, column totals
`h`, and pinned-to-1 cell set `pin1`. (Cells pinned to `0` are encoded by setting `c r j = 0`.) -/
def validBinTables {R n : ℕ} (m : Fin R → ℕ) (h : Fin n → ℕ)
    (pin1 : Finset (Fin R × Fin n)) : Finset (Table R n) :=
  (validTables m h).filter fun X => (∀ r j, X r j ≤ 1) ∧ (∀ p ∈ pin1, X p.1 p.2 = 1)

/-- Weight of a binary (`0/1`) table `X`: `∏_{r, j} c(r, j)^{X(r, j)}`. -/
def binWeight {R n : ℕ} (c : Fin R → Fin n → ℝ) (X : Table R n) : ℝ :=
  ∏ r : Fin R, ∏ j : Fin n, (c r j) ^ (X r j)

lemma binWeight_nonneg {R n : ℕ} {c : Fin R → Fin n → ℝ} (hc : ∀ r j, 0 ≤ c r j) (X : Table R n) :
    0 ≤ binWeight c X :=
  Finset.prod_nonneg fun r _ => Finset.prod_nonneg fun j _ => pow_nonneg (hc r j) _

/-- Marginal distribution of row `r₀` under the weighted binary `0/1` contingency-table law. -/
def binRowLaw {R n : ℕ} (m : Fin R → ℕ) (h : Fin n → ℕ) (pin1 : Finset (Fin R × Fin n))
    (c : Fin R → Fin n → ℝ) (r₀ : Fin R) (x : Counts n) : ℝ :=
  ∑ X ∈ validBinTables m h pin1, if (fun j => X r₀ j) = x then binWeight c X else 0

/-- **Binary Contingency Table 2-Urn `RR2` (Pairwise Negative Correlation on Every Row)**:
For ANY `R, n : ℕ`, margins `(m, h)`, pinned-to-1 cells `pin1`, nonnegative cell weights `c`,
any row `r₀`, distinct columns `u ≠ v`, and any `i₁ ≤ i₂`, `j₁ ≤ j₂`:
`P(X_{r₀, u} = i₁, X_{r₀, v} = j₁) * P(X_{r₀, u} = i₂, X_{r₀, v} = j₂)`
`≤ P(X_{r₀, u} = i₁, X_{r₀, v} = j₂) * P(X_{r₀, u} = i₂, X_{r₀, v} = j₁)`. -/
theorem binary_contingency_row_rr2 {R n : ℕ} (m : Fin R → ℕ) (h : Fin n → ℕ)
    (pin1 : Finset (Fin R × Fin n)) (c : Fin R → Fin n → ℝ) (hc : ∀ r j, 0 ≤ c r j)
    (r₀ : Fin R) (u v : Fin n) (huv : u ≠ v)
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) :
    (∑ X ∈ validBinTables m h pin1, if X r₀ u = i₁ ∧ X r₀ v = j₁ then binWeight c X else 0) *
    (∑ Y ∈ validBinTables m h pin1, if Y r₀ u = i₂ ∧ Y r₀ v = j₂ then binWeight c Y else 0) ≤
    (∑ X ∈ validBinTables m h pin1, if X r₀ u = i₁ ∧ X r₀ v = j₂ then binWeight c X else 0) *
    (∑ Y ∈ validBinTables m h pin1, if Y r₀ u = i₂ ∧ Y r₀ v = j₁ then binWeight c Y else 0) := by
  -- Notice: if `i₁ = i₂` or `j₁ = j₂`, LHS = RHS! And since `X r₀ u, X r₀ v ∈ {0, 1}`,
  -- the ONLY nontrivial case is `i₁ = 0, i₂ = 1, j₁ = 0, j₂ = 1`!
  by_cases heqi : i₁ = i₂
  · subst heqi; rw [mul_comm]
  by_cases heqj : j₁ = j₂
  · subst heqj; rw [mul_comm]
  by_cases hbin : i₁ = 0 ∧ i₂ = 1 ∧ j₁ = 0 ∧ j₂ = 1
  · rcases hbin with ⟨rfl, rfl, rfl, rfl⟩
    -- If `(r₀, u) ∈ pin1` or `(r₀, v) ∈ pin1`, then LHS = 0 ≤ RHS!
    by_cases hpin_uv : (r₀, u) ∈ pin1 ∨ (r₀, v) ∈ pin1
    · have hzeroL : (∑ X ∈ validBinTables m h pin1, if X r₀ u = 0 ∧ X r₀ v = 0 then binWeight c X else 0) = 0 := by
        refine Finset.sum_eq_zero fun X hX => ?_
        rw [validBinTables, Finset.mem_filter] at hX
        rcases hpin_uv with hpu | hpv
        · have h1 := hX.2.2 (r₀, u) hpu; dsimp at h1; rw [if_neg (by omega)]
        · have h1 := hX.2.2 (r₀, v) hpv; dsimp at h1; rw [if_neg (by omega)]
      rw [hzeroL, zero_mul]
      exact mul_nonneg
        (Finset.sum_nonneg fun X _ => by split_ifs; exact binWeight_nonneg hc X; exact le_rfl)
        (Finset.sum_nonneg fun Y _ => by split_ifs; exact binWeight_nonneg hc Y; exact le_rfl)
    push Not at hpin_uv
    -- Group pairs `(X, Y)` by `(S1, S2)` where on `(r, j) ∉ {(r₀, u), (r₀, v)}`:
    -- `S1 r j = 1` iff `X r j + Y r j = 1`, and `S2 r j = 1` iff `X r j + Y r j = 2`!
    let maskS (X Y : Table R n) : Table R n := fun r j =>
      if r = r₀ ∧ (j = u ∨ j = v) then 0 else X r j + Y r j
    let S1of (S : Table R n) : Table R n := fun r j => if S r j = 1 then 1 else 0
    let S2of (S : Table R n) : Table R n := fun r j => if S r j = 2 then 1 else 0
    let SBox : Finset (Table R n) := tableBox (fun _ _ => 2)
    have hmask_mem : ∀ p ∈ validBinTables m h pin1 ×ˢ validBinTables m h pin1, maskS p.1 p.2 ∈ SBox := by
      intro ⟨X, Y⟩ hp
      simp only [Finset.mem_product, validBinTables, Finset.mem_filter] at hp
      rw [mem_tableBox]; intro r j; dsimp only [maskS]
      split_ifs
      · exact Nat.zero_le _
      · have := hp.1.2.1 r j; have := hp.2.2.1 r j; omega
    -- Fiber weight constant: `c(r₀, u) * c(r₀, v) * ∏_{(r, j) ∉ {(r₀, u), (r₀, v)}} c(r, j)^(S r j)`!
    let fibW (S : Table R n) : ℝ :=
      c r₀ u * c r₀ v *
      ∏ r : Fin R, ∏ j : Fin n, if r = r₀ ∧ (j = u ∨ j = v) then 1 else (c r j) ^ (S r j)
    have hfibW_nn (S : Table R n) : 0 ≤ fibW S := by
      refine mul_nonneg (mul_nonneg (hc r₀ u) (hc r₀ v)) ?_
      refine Finset.prod_nonneg fun r _ => Finset.prod_nonneg fun j _ => ?_
      split_ifs; norm_num; exact pow_nonneg (hc r j) _
    -- For ANY binary corner `(a, b, a', b')` with `a + a' = 1` and `b + b' = 1`:
    have hdecomp (a b a' b' : ℕ) (ha1 : a + a' = 1) (hb1 : b + b' = 1) :
        (∑ X ∈ validBinTables m h pin1, if X r₀ u = a ∧ X r₀ v = b then binWeight c X else 0) *
        (∑ Y ∈ validBinTables m h pin1, if Y r₀ u = a' ∧ Y r₀ v = b' then binWeight c Y else 0) =
        ∑ S ∈ SBox,
          let r2 (r : Fin R) := ∑ j : Fin n, S2of S r j
          let c2 (j : Fin n) := ∑ r : Fin R, S2of S r j
          if (∀ r, ∑ j, S1of S r j = if r = r₀ then 2 * m r₀ - 2 * r2 r₀ - 2 else 2 * m r - 2 * r2 r) ∧
             (∀ j, ∑ r, S1of S r j = if j = u then 2 * h u - 2 * c2 u - 1
                                     else if j = v then 2 * h v - 2 * c2 v - 1 else 2 * h j - 2 * c2 j) ∧
             S r₀ u = 0 ∧ S r₀ v = 0 ∧
             (∀ p ∈ pin1, S p.1 p.2 = 2) ∧
             (∀ r, r2 r + (if r = r₀ then a + b else 0) ≤ m r) ∧
             (∀ r, r2 r + (if r = r₀ then a' + b' else 0) ≤ m r) ∧
             (∀ j, c2 j + (if j = u then a else if j = v then b else 0) ≤ h j) ∧
             (∀ j, c2 j + (if j = u then a' else if j = v then b' else 0) ≤ h j) then
            fibW S *
              exactOrient (bipGraph (S1of S)) (Sum.elim
                (fun r => m r - r2 r - (if r = r₀ then a + b else 0))
                (fun j => h j - c2 j - (if j = u then a' else if j = v then b' else 0)))
          else 0 := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      rw [← Finset.sum_fiberwise_of_maps_to (t := SBox) (g := fun p => maskS p.1 p.2) hmask_mem]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hS_le2 : ∀ r j, S r j ≤ 2 := mem_tableBox.mp hS
      let r2 (r : Fin R) := ∑ j : Fin n, S2of S r j
      let c2 (j : Fin n) := ∑ r : Fin R, S2of S r j
      set P_S : Prop :=
        (∀ r, ∑ j, S1of S r j = if r = r₀ then 2 * m r₀ - 2 * r2 r₀ - 2 else 2 * m r - 2 * r2 r) ∧
        (∀ j, ∑ r, S1of S r j = if j = u then 2 * h u - 2 * c2 u - 1
                                else if j = v then 2 * h v - 2 * c2 v - 1 else 2 * h j - 2 * c2 j) ∧
        S r₀ u = 0 ∧ S r₀ v = 0 ∧
        (∀ p ∈ pin1, S p.1 p.2 = 2) ∧
        (∀ r, r2 r + (if r = r₀ then a + b else 0) ≤ m r) ∧
        (∀ r, r2 r + (if r = r₀ then a' + b' else 0) ≤ m r) ∧
        (∀ j, c2 j + (if j = u then a else if j = v then b else 0) ≤ h j) ∧
        (∀ j, c2 j + (if j = u then a' else if j = v then b' else 0) ≤ h j)
      by_cases hPS : P_S
      · rw [if_pos hPS]
        rcases hPS with ⟨hS1r, hS1c, hSu0, hSv0, hSpin, hr_ab, hr_ab', hc_ab, hc_ab'⟩
        rw [← bipartiteFiber_eq_exactOrient, Finset.mul_sum]
        let dRow : Fin R → ℕ := fun r => m r - r2 r - (if r = r₀ then a + b else 0)
        let dCol : Fin n → ℕ := fun j => h j - c2 j - (if j = u then a' else if j = v then b' else 0)
        -- Every `X0 ∈ tableBox (S1of S)` has `X0 r j ≤ S1of S r j ≤ 1`, so `C(S1of S r j, X0 r j) = 1`!
        have hchoose_one (X0 : Table R n) (hX0 : X0 ∈ tableBox (S1of S)) :
            ∏ r : Fin R, ∏ j : Fin n, (Nat.choose (S1of S r j) (X0 r j) : ℝ) = 1 := by
          refine Finset.prod_eq_one fun r _ => Finset.prod_eq_one fun j _ => ?_
          have hle := mem_tableBox.mp hX0 r j
          dsimp only [S1of] at hle ⊢
          split_ifs at hle ⊢
          · have : X0 r j = 0 ∨ X0 r j = 1 := by omega
            rcases this with h0 | h0 <;> simp [h0]
          · have : X0 r j = 0 := by omega
            simp [this]
        have hlhs_filt :
            (∑ p ∈ (validBinTables m h pin1 ×ˢ validBinTables m h pin1).filter (fun p => maskS p.1 p.2 = S),
              (if p.1 r₀ u = a ∧ p.1 r₀ v = b then binWeight c p.1 else 0) *
              (if p.2 r₀ u = a' ∧ p.2 r₀ v = b' then binWeight c p.2 else 0)) =
            ∑ p ∈ ((validBinTables m h pin1 ×ˢ validBinTables m h pin1).filter (fun p => maskS p.1 p.2 = S)).filter
                (fun p => p.1 r₀ u = a ∧ p.1 r₀ v = b ∧ p.2 r₀ u = a' ∧ p.2 r₀ v = b'),
              binWeight c p.1 * binWeight c p.2 := by
          symm
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases h1 : p.1 r₀ u = a ∧ p.1 r₀ v = b <;> by_cases h2 : p.2 r₀ u = a' ∧ p.2 r₀ v = b' <;>
            simp [h1, h2]
        have hrhs_filt :
            (∑ X ∈ tableBox (S1of S), fibW S *
              if (∀ r, ∑ j, X r j = dRow r) ∧ (∀ j, ∑ r, (S1of S r j - X r j) = dCol j) then
                ∏ r : Fin R, ∏ j : Fin n, (Nat.choose (S1of S r j) (X r j) : ℝ)
              else 0) =
            ∑ _X ∈ (tableBox (S1of S)).filter
                (fun X => (∀ r, ∑ j, X r j = dRow r) ∧ (∀ j, ∑ r, (S1of S r j - X r j) = dCol j)),
              fibW S := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun X hX => ?_
          split_ifs
          · rw [hchoose_one X hX, mul_one]
          · ring
        rw [hlhs_filt, hrhs_filt]
        let toX0 (X : Table R n) : Table R n := fun r j => if S r j = 1 then X r j else 0
        let fromX (X0 : Table R n) : Table R n := fun r j =>
          if r = r₀ ∧ j = u then a else if r = r₀ ∧ j = v then b else S2of S r j + X0 r j
        let fromY (X0 : Table R n) : Table R n := fun r j =>
          if r = r₀ ∧ j = u then a' else if r = r₀ ∧ j = v then b' else S2of S r j + (S1of S r j - X0 r j)
        refine Finset.sum_nbij' (fun p => toX0 p.1) (fun X0 => (fromX X0, fromY X0)) ?_ ?_ ?_ ?_ ?_
        · -- `toX0 p.1` lands in filtered `tableBox (S1of S)`
          intro ⟨X, Y⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product, validBinTables, mem_validTables] at hp
          rcases hp with ⟨⟨⟨⟨⟨hXr, hXc⟩, hX1, _⟩, ⟨⟨hYr, hYc⟩, hY1, _⟩⟩, hmask⟩, hXu, hXv, hYu, hYv⟩
          rw [Finset.mem_filter, mem_tableBox]
          refine ⟨fun r j => ?_, ⟨fun r => ?_, fun j => ?_⟩⟩
          · dsimp only [toX0, S1of]; split_ifs; exact hX1 r j; exact Nat.zero_le _
          · have hsplit (j : Fin n) : X r j = (if r = r₀ ∧ j = u then a else if r = r₀ ∧ j = v then b else 0) +
                S2of S r j + toX0 X r j := by
              by_cases h1 : r = r₀ ∧ j = u
              · rcases h1 with ⟨rfl, rfl⟩; simp [hXu, S2of, toX0, hSu0]
              · by_cases h2 : r = r₀ ∧ j = v
                · rcases h2 with ⟨hr, hj⟩; subst r; subst j; simp [huv.symm, hXv, S2of, toX0, hSv0]
                · have hnot : ¬ (r = r₀ ∧ (j = u ∨ j = v)) := by tauto
                  have hSxy : S r j = X r j + Y r j := by
                    have := congrFun (congrFun hmask r) j; simpa [maskS, hnot] using this.symm
                  have hXle := hX1 r j; have hYle := hY1 r j
                  simp only [h1, h2, ↓reduceIte, zero_add, S2of, toX0]
                  split_ifs <;> omega
            have hsum := hXr r
            simp_rw [hsplit, Finset.sum_add_distrib] at hsum
            have hcorner : (∑ j : Fin n, if r = r₀ ∧ j = u then a else if r = r₀ ∧ j = v then b else 0) =
                if r = r₀ then a + b else 0 := by
              by_cases hr : r = r₀
              · subst r; rw [if_pos rfl]
                have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
                    ← Finset.add_sum_erase (Finset.univ.erase u) _ hv_mem]
                have hz : ∑ j ∈ (Finset.univ.erase u).erase v,
                    (if r₀ = r₀ ∧ j = u then a else if r₀ = r₀ ∧ j = v then b else 0) = 0 :=
                  Finset.sum_eq_zero fun j hj => by
                    simp [Finset.ne_of_mem_erase hj, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)]
                rw [hz]; simp only [true_and, huv.symm, ↓reduceIte, add_zero]
              · rw [if_neg hr]; exact Finset.sum_eq_zero fun j _ => by simp [hr]
            rw [hcorner] at hsum; dsimp only [dRow, r2] at *; omega
          · have hsplit (r : Fin R) : Y r j = (if r = r₀ ∧ j = u then a' else if r = r₀ ∧ j = v then b' else 0) +
                S2of S r j + (S1of S r j - toX0 X r j) := by
              by_cases h1 : r = r₀ ∧ j = u
              · rcases h1 with ⟨rfl, rfl⟩; simp [hYu, S2of, S1of, toX0, hSu0]
              · by_cases h2 : r = r₀ ∧ j = v
                · rcases h2 with ⟨hr, hj⟩; subst r; subst j; simp [huv.symm, hYv, S2of, S1of, toX0, hSv0]
                · have hnot : ¬ (r = r₀ ∧ (j = u ∨ j = v)) := by tauto
                  have hSxy : S r j = X r j + Y r j := by
                    have := congrFun (congrFun hmask r) j; simpa [maskS, hnot] using this.symm
                  have hXle := hX1 r j; have hYle := hY1 r j
                  simp only [h1, h2, ↓reduceIte, zero_add, S2of, S1of, toX0]
                  split_ifs <;> omega
            have hsum := hYc j
            simp_rw [hsplit, Finset.sum_add_distrib] at hsum
            have hcorner : (∑ r : Fin R, if r = r₀ ∧ j = u then a' else if r = r₀ ∧ j = v then b' else 0) =
                if j = u then a' else if j = v then b' else 0 := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
              have hz : ∑ r ∈ Finset.univ.erase r₀,
                  (if r = r₀ ∧ j = u then a' else if r = r₀ ∧ j = v then b' else 0) = 0 :=
                Finset.sum_eq_zero fun r hr => by simp [Finset.ne_of_mem_erase hr]
              rw [hz, add_zero]; simp
            rw [hcorner] at hsum; dsimp only [dCol, c2] at *; omega
        · -- `(fromX X0, fromY X0)` lands in filtered LHS
          intro X0 hX0
          simp only [Finset.mem_filter, mem_tableBox] at hX0
          rcases hX0 with ⟨hX0le, hX0r, hX0c⟩
          simp only [Finset.mem_filter, Finset.mem_product, validBinTables, mem_validTables]
          have hS21 (r : Fin R) (j : Fin n) : S2of S r j + X0 r j ≤ 1 ∧ S2of S r j + (S1of S r j - X0 r j) ≤ 1 := by
            have hle := hX0le r j; dsimp only [S1of, S2of] at hle ⊢; split_ifs at hle ⊢ <;> omega
          have hadd_S (r : Fin R) (j : Fin n) : 2 * S2of S r j + S1of S r j = S r j := by
            have := hS_le2 r j; dsimp only [S1of, S2of]; split_ifs <;> omega
          refine ⟨⟨⟨⟨⟨fun r => ?_, fun j => ?_⟩, fun r j => ?_, fun p hp => ?_⟩,
                    ⟨⟨fun r => ?_, fun j => ?_⟩, fun r j => ?_, fun p hp => ?_⟩⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
          · -- `fromX` row sum
            have h1 : ∀ j, fromX X0 r j = (if r = r₀ ∧ j = u then a else if r = r₀ ∧ j = v then b else 0) +
                S2of S r j + X0 r j := fun j => by
              dsimp only [fromX]
              by_cases hu' : r = r₀ ∧ j = u
              · rcases hu' with ⟨hr, hj⟩; subst r; subst j
                have hx0 : X0 r₀ u = 0 := by have := hX0le r₀ u; simp [S1of, hSu0] at this; omega
                simp [S2of, hSu0, hx0]
              · by_cases hv' : r = r₀ ∧ j = v
                · rcases hv' with ⟨hr, hj⟩; subst r; subst j
                  have hx0 : X0 r₀ v = 0 := by have := hX0le r₀ v; simp [S1of, hSv0] at this; omega
                  simp [huv.symm, S2of, hSv0, hx0]
                · simp [hu', hv']
            simp_rw [h1, Finset.sum_add_distrib]
            have hcorner : (∑ j : Fin n, if r = r₀ ∧ j = u then a else if r = r₀ ∧ j = v then b else 0) =
                if r = r₀ then a + b else 0 := by
              by_cases hr : r = r₀
              · subst r; rw [if_pos rfl]
                have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
                    ← Finset.add_sum_erase (Finset.univ.erase u) _ hv_mem]
                have hz : ∑ j ∈ (Finset.univ.erase u).erase v,
                    (if r₀ = r₀ ∧ j = u then a else if r₀ = r₀ ∧ j = v then b else 0) = 0 :=
                  Finset.sum_eq_zero fun j hj => by
                    simp [Finset.ne_of_mem_erase hj, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)]
                rw [hz]; simp only [true_and, huv.symm, ↓reduceIte, add_zero]
              · rw [if_neg hr]; exact Finset.sum_eq_zero fun j _ => by simp [hr]
            rw [hcorner, hX0r r]; have := hr_ab r; dsimp only [dRow, r2] at *; omega
          · -- `fromX` col sum
            have h1 : ∀ r, fromX X0 r j = (if r = r₀ ∧ j = u then a else if r = r₀ ∧ j = v then b else 0) +
                S2of S r j + X0 r j := fun r => by
              dsimp only [fromX]
              by_cases hu' : r = r₀ ∧ j = u
              · rcases hu' with ⟨hr, hj⟩; subst r; subst j
                have hx0 : X0 r₀ u = 0 := by have := hX0le r₀ u; simp [S1of, hSu0] at this; omega
                simp [S2of, hSu0, hx0]
              · by_cases hv' : r = r₀ ∧ j = v
                · rcases hv' with ⟨hr, hj⟩; subst r; subst j
                  have hx0 : X0 r₀ v = 0 := by have := hX0le r₀ v; simp [S1of, hSv0] at this; omega
                  simp [huv.symm, S2of, hSv0, hx0]
                · simp [hu', hv']
            simp_rw [h1, Finset.sum_add_distrib]
            have hcorner : (∑ r : Fin R, if r = r₀ ∧ j = u then a else if r = r₀ ∧ j = v then b else 0) =
                if j = u then a else if j = v then b else 0 := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
              have hz : ∑ r ∈ Finset.univ.erase r₀,
                  (if r = r₀ ∧ j = u then a else if r = r₀ ∧ j = v then b else 0) = 0 :=
                Finset.sum_eq_zero fun r hr => by simp [Finset.ne_of_mem_erase hr]
              rw [hz, add_zero]; simp
            have hsum1 : (∑ r, X0 r j) + (∑ r, (S1of S r j - X0 r j)) = ∑ r, S1of S r j := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun r _ => Nat.add_sub_of_le (hX0le r j)
            rw [hcorner]
            have hS1 := hS1c j; have hc := hX0c j; have hba := hc_ab j; have hba' := hc_ab' j
            dsimp only [dCol, c2] at *
            by_cases hju : j = u
            · subst j; simp only [↓reduceIte, huv] at hS1 hc hba hba' ⊢; omega
            · by_cases hjv : j = v
              · subst j; simp only [↓reduceIte, huv.symm] at hS1 hc hba hba' ⊢; omega
              · simp only [hju, hjv, ↓reduceIte] at hS1 hc hba hba' ⊢; omega
          · dsimp only [fromX]; split_ifs <;> first | omega | exact (hS21 r j).1
          · have h2 := hSpin p hp
            have hne_u : ¬ (p.1 = r₀ ∧ p.2 = u) := fun h => hpin_uv.1 (by rwa [← h.1, ← h.2])
            have hne_v : ¬ (p.1 = r₀ ∧ p.2 = v) := fun h => hpin_uv.2 (by rwa [← h.1, ← h.2])
            have hx0 : X0 p.1 p.2 = 0 := by have := hX0le p.1 p.2; simp [S1of, h2] at this; omega
            simp [fromX, hne_u, hne_v, S2of, h2, hx0]
          · -- `fromY` row sum
            have h1 : ∀ j, fromY X0 r j = (if r = r₀ ∧ j = u then a' else if r = r₀ ∧ j = v then b' else 0) +
                S2of S r j + (S1of S r j - X0 r j) := fun j => by
              dsimp only [fromY]
              by_cases hu' : r = r₀ ∧ j = u
              · rcases hu' with ⟨rfl, rfl⟩; simp [S2of, S1of, hSu0]
              · by_cases hv' : r = r₀ ∧ j = v
                · rcases hv' with ⟨rfl, rfl⟩; simp [hu', S2of, S1of, hSv0]
                · simp [hu', hv']
            simp_rw [h1, Finset.sum_add_distrib]
            have hcorner : (∑ j : Fin n, if r = r₀ ∧ j = u then a' else if r = r₀ ∧ j = v then b' else 0) =
                if r = r₀ then a' + b' else 0 := by
              by_cases hr : r = r₀
              · subst r; rw [if_pos rfl]
                have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
                    ← Finset.add_sum_erase (Finset.univ.erase u) _ hv_mem]
                have hz : ∑ j ∈ (Finset.univ.erase u).erase v,
                    (if r₀ = r₀ ∧ j = u then a' else if r₀ = r₀ ∧ j = v then b' else 0) = 0 :=
                  Finset.sum_eq_zero fun j hj => by
                    simp [Finset.ne_of_mem_erase hj, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)]
                rw [hz]; simp only [true_and, huv.symm, ↓reduceIte, add_zero]
              · rw [if_neg hr]; exact Finset.sum_eq_zero fun j _ => by simp [hr]
            have hsum1 : (∑ j, X0 r j) + (∑ j, (S1of S r j - X0 r j)) = ∑ j, S1of S r j := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ => Nat.add_sub_of_le (hX0le r j)
            rw [hcorner]
            have hS1 := hS1r r; have hr := hX0r r; have hba := hr_ab r; have hba' := hr_ab' r
            dsimp only [dRow, r2] at *
            by_cases hrr : r = r₀
            · subst r; simp only [↓reduceIte] at hS1 hr hba hba' ⊢; omega
            · simp only [hrr, ↓reduceIte] at hS1 hr hba hba' ⊢; omega
          · -- `fromY` col sum
            have h1 : ∀ r, fromY X0 r j = (if r = r₀ ∧ j = u then a' else if r = r₀ ∧ j = v then b' else 0) +
                S2of S r j + (S1of S r j - X0 r j) := fun r => by
              dsimp only [fromY]
              by_cases hu' : r = r₀ ∧ j = u
              · rcases hu' with ⟨rfl, rfl⟩; simp [S2of, S1of, hSu0]
              · by_cases hv' : r = r₀ ∧ j = v
                · rcases hv' with ⟨rfl, rfl⟩; simp [hu', S2of, S1of, hSv0]
                · simp [hu', hv']
            simp_rw [h1, Finset.sum_add_distrib]
            have hcorner : (∑ r : Fin R, if r = r₀ ∧ j = u then a' else if r = r₀ ∧ j = v then b' else 0) =
                if j = u then a' else if j = v then b' else 0 := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
              have hz : ∑ r ∈ Finset.univ.erase r₀,
                  (if r = r₀ ∧ j = u then a' else if r = r₀ ∧ j = v then b' else 0) = 0 :=
                Finset.sum_eq_zero fun r hr => by simp [Finset.ne_of_mem_erase hr]
              rw [hz, add_zero]; simp
            rw [hcorner, hX0c j]; have := hc_ab' j; dsimp only [dCol, c2] at *; omega
          · dsimp only [fromY]; split_ifs <;> first | omega | exact (hS21 r j).2
          · have h2 := hSpin p hp
            have hne_u : ¬ (p.1 = r₀ ∧ p.2 = u) := fun h => hpin_uv.1 (by rwa [← h.1, ← h.2])
            have hne_v : ¬ (p.1 = r₀ ∧ p.2 = v) := fun h => hpin_uv.2 (by rwa [← h.1, ← h.2])
            simp [fromY, hne_u, hne_v, S2of, S1of, h2]
          · funext r j; dsimp only [maskS, fromX, fromY]
            by_cases hnot : r = r₀ ∧ (j = u ∨ j = v)
            · rcases hnot with ⟨rfl, rfl | rfl⟩ <;> simp [hSu0, hSv0]
            · have h1 : ¬ (r = r₀ ∧ j = u) := fun h => hnot ⟨h.1, Or.inl h.2⟩
              have h2 : ¬ (r = r₀ ∧ j = v) := fun h => hnot ⟨h.1, Or.inr h.2⟩
              simp only [hnot, h1, h2, ↓reduceIte]
              have hle := hX0le r j; have := hadd_S r j; omega
          · simp [fromX]
          · simp [fromX, huv.symm]
          · simp [fromY]
          · simp [fromY, huv.symm]
        · -- Left inverse
          intro ⟨X, Y⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product, validBinTables] at hp
          rcases hp with ⟨⟨⟨⟨_, hX1, _⟩, ⟨_, hY1, _⟩⟩, hmask⟩, hXu, hXv, hYu, hYv⟩
          refine Prod.ext (funext fun r => funext fun j => ?_) (funext fun r => funext fun j => ?_)
          · dsimp only [fromX, toX0, S2of]
            by_cases h1 : r = r₀ ∧ j = u
            · rcases h1 with ⟨rfl, rfl⟩; simp [hXu]
            · by_cases h2 : r = r₀ ∧ j = v
              · rcases h2 with ⟨hr, hj⟩; subst r; subst j; simp [huv.symm, hXv]
              · have hnot : ¬ (r = r₀ ∧ (j = u ∨ j = v)) := by tauto
                have hSxy : S r j = X r j + Y r j := by
                  have := congrFun (congrFun hmask r) j; simpa [maskS, hnot] using this.symm
                have := hX1 r j; have := hY1 r j
                simp only [h1, h2, ↓reduceIte]; split_ifs <;> omega
          · dsimp only [fromY, toX0, S2of, S1of]
            by_cases h1 : r = r₀ ∧ j = u
            · rcases h1 with ⟨rfl, rfl⟩; simp [hYu]
            · by_cases h2 : r = r₀ ∧ j = v
              · rcases h2 with ⟨hr, hj⟩; subst r; subst j; simp [huv.symm, hYv]
              · have hnot : ¬ (r = r₀ ∧ (j = u ∨ j = v)) := by tauto
                have hSxy : S r j = X r j + Y r j := by
                  have := congrFun (congrFun hmask r) j; simpa [maskS, hnot] using this.symm
                have := hX1 r j; have := hY1 r j
                simp only [h1, h2, ↓reduceIte]; split_ifs <;> omega
        · -- Right inverse
          intro X0 hX0
          simp only [Finset.mem_filter, mem_tableBox] at hX0
          funext r j; dsimp only [toX0, fromX, S2of]
          by_cases h1 : S r j = 1
          · have hne_u : ¬ (r = r₀ ∧ j = u) := fun h => by rcases h with ⟨rfl, rfl⟩; omega
            have hne_v : ¬ (r = r₀ ∧ j = v) := fun h => by rcases h with ⟨rfl, rfl⟩; omega
            simp [h1, hne_u, hne_v]
          · have h0 : X0 r j = 0 := by have := hX0.1 r j; simp [S1of, h1] at this; omega
            simp [h1, h0]
        · -- Term equality: `binWeight c X * binWeight c Y = fibW S`!
          intro ⟨X, Y⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product] at hp
          rcases hp with ⟨⟨_, hmask⟩, hXu, hXv, hYu, hYv⟩
          unfold binWeight; dsimp only [fibW]
          rw [← Finset.prod_mul_distrib]
          have h1 : (∏ r : Fin R, (∏ j : Fin n, c r j ^ X r j) * (∏ j : Fin n, c r j ^ Y r j)) =
              ∏ r : Fin R, ∏ j : Fin n, c r j ^ (X r j + Y r j) :=
            Finset.prod_congr rfl fun r _ => by rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ => (pow_add _ _ _).symm
          rw [h1]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
              ← Finset.mul_prod_erase Finset.univ (fun r => ∏ j, if r = r₀ ∧ (j = u ∨ j = v) then 1 else c r j ^ S r j) (Finset.mem_univ r₀)]
          have hrest_r :
              (∏ r ∈ Finset.univ.erase r₀, ∏ j : Fin n, c r j ^ (X r j + Y r j)) =
              ∏ r ∈ Finset.univ.erase r₀, ∏ j : Fin n, if r = r₀ ∧ (j = u ∨ j = v) then 1 else c r j ^ S r j :=
            Finset.prod_congr rfl fun r hr => Finset.prod_congr rfl fun j _ => by
              have hne : r ≠ r₀ := Finset.ne_of_mem_erase hr
              have hSxy := congrFun (congrFun hmask r) j
              simp [maskS, hne] at hSxy ⊢; rw [hSxy]
          rw [hrest_r]
          have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
          rw [← Finset.mul_prod_erase Finset.univ (fun j => c r₀ j ^ (X r₀ j + Y r₀ j)) (Finset.mem_univ u),
              ← Finset.mul_prod_erase (Finset.univ.erase u) (fun j => c r₀ j ^ (X r₀ j + Y r₀ j)) hv_mem]
          rw [← Finset.mul_prod_erase Finset.univ (fun j => if r₀ = r₀ ∧ (j = u ∨ j = v) then 1 else c r₀ j ^ S r₀ j) (Finset.mem_univ u),
              ← Finset.mul_prod_erase (Finset.univ.erase u) (fun j => if r₀ = r₀ ∧ (j = u ∨ j = v) then 1 else c r₀ j ^ S r₀ j) hv_mem]
          have hrest_j :
              (∏ j ∈ (Finset.univ.erase u).erase v, c r₀ j ^ (X r₀ j + Y r₀ j)) =
              ∏ j ∈ (Finset.univ.erase u).erase v, if r₀ = r₀ ∧ (j = u ∨ j = v) then 1 else c r₀ j ^ S r₀ j :=
            Finset.prod_congr rfl fun j hj => by
              have hne_v : j ≠ v := Finset.ne_of_mem_erase hj
              have hne_u : j ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
              have hSxy := congrFun (congrFun hmask r₀) j
              simp [maskS, hne_u, hne_v] at hSxy ⊢; rw [hSxy]
          rw [hrest_j, hXu, hXv, hYu, hYv, ha1, hb1]
          simp only [pow_one, true_and, true_or, or_true, ↓reduceIte, one_mul]
          ring
      · -- `¬ P_S`: every term in the `S`-fiber is 0!
        rw [if_neg hPS]
        refine Finset.sum_eq_zero fun ⟨X, Y⟩ hp => ?_
        simp only [Finset.mem_filter, Finset.mem_product, validBinTables, mem_validTables] at hp
        rcases hp with ⟨⟨⟨⟨hXr, hXc⟩, hX1, hXp⟩, ⟨⟨hYr, hYc⟩, hY1, hYp⟩⟩, hmask⟩
        by_cases hcond : (X r₀ u = a ∧ X r₀ v = b) ∧ (Y r₀ u = a' ∧ Y r₀ v = b')
        · exfalso; apply hPS
          rcases hcond with ⟨⟨hXu, hXv⟩, ⟨hYu, hYv⟩⟩
          have hSu0 : S r₀ u = 0 := by have := congrFun (congrFun hmask r₀) u; simpa [maskS] using this.symm
          have hSv0 : S r₀ v = 0 := by have := congrFun (congrFun hmask r₀) v; simpa [maskS] using this.symm
          have hcell_id (r : Fin R) (j : Fin n) : 2 * S2of S r j + S1of S r j = S r j := by
            have := hS_le2 r j; dsimp only [S1of, S2of]; split_ifs <;> omega
          have hS2_le (r : Fin R) (j : Fin n) : S2of S r j ≤ X r j ∧ S2of S r j ≤ Y r j := by
            by_cases hnot : r = r₀ ∧ (j = u ∨ j = v)
            · rcases hnot with ⟨rfl, rfl | rfl⟩ <;> simp [S2of, hSu0, hSv0]
            · have hSxy : S r j = X r j + Y r j := by
                have := congrFun (congrFun hmask r) j; simpa [maskS, hnot] using this.symm
              have := hX1 r j; have := hY1 r j; dsimp only [S2of]; split_ifs <;> omega
          refine ⟨fun r => ?_, fun j => ?_, hSu0, hSv0, fun p hp => ?_, fun r => ?_, fun r => ?_, fun j => ?_, fun j => ?_⟩
          · have hsum_S : ∑ j, S r j = 2 * r2 r + ∑ j, S1of S r j := by
              dsimp only [r2]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ => (hcell_id r j).symm
            by_cases hr : r = r₀
            · subst r; rw [if_pos rfl]
              have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
              have h0 := hXr r₀; have h1 := hYr r₀
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
                  ← Finset.add_sum_erase (Finset.univ.erase u) _ hv_mem] at h0 h1 hsum_S
              have hrest : ∑ j ∈ (Finset.univ.erase u).erase v, S r₀ j =
                  ∑ j ∈ (Finset.univ.erase u).erase v, (X r₀ j + Y r₀ j) :=
                Finset.sum_congr rfl fun j hj => by
                  have hne_v : j ≠ v := Finset.ne_of_mem_erase hj
                  have hne_u : j ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
                  have := congrFun (congrFun hmask r₀) j; simpa [maskS, hne_u, hne_v] using this.symm
              rw [hSu0, hSv0, hrest, Finset.sum_add_distrib] at hsum_S; omega
            · rw [if_neg hr]
              have heq : ∑ j, S r j = ∑ j, (X r j + Y r j) :=
                Finset.sum_congr rfl fun j _ => by
                  have := congrFun (congrFun hmask r) j; simpa [maskS, hr] using this.symm
              rw [heq, Finset.sum_add_distrib, hXr r, hYr r] at hsum_S; omega
          · have hsum_S : ∑ r, S r j = 2 * c2 j + ∑ r, S1of S r j := by
              dsimp only [c2]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun r _ => (hcell_id r j).symm
            by_cases hju : j = u
            · subst j; rw [if_pos rfl]
              have h0 := hXc u; have h1 := hYc u
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)] at h0 h1 hsum_S
              have hrest : ∑ r ∈ Finset.univ.erase r₀, S r u = ∑ r ∈ Finset.univ.erase r₀, (X r u + Y r u) :=
                Finset.sum_congr rfl fun r hr => by
                  have := congrFun (congrFun hmask r) u; simpa [maskS, Finset.ne_of_mem_erase hr] using this.symm
              rw [hSu0, hrest, Finset.sum_add_distrib] at hsum_S; omega
            · by_cases hjv : j = v
              · subst j; rw [if_neg hju, if_pos rfl]
                have h0 := hXc v; have h1 := hYc v
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)] at h0 h1 hsum_S
                have hrest : ∑ r ∈ Finset.univ.erase r₀, S r v = ∑ r ∈ Finset.univ.erase r₀, (X r v + Y r v) :=
                  Finset.sum_congr rfl fun r hr => by
                    have := congrFun (congrFun hmask r) v; simpa [maskS, Finset.ne_of_mem_erase hr] using this.symm
                rw [hSv0, hrest, Finset.sum_add_distrib] at hsum_S; omega
              · rw [if_neg hju, if_neg hjv]
                have heq : ∑ r, S r j = ∑ r, (X r j + Y r j) :=
                  Finset.sum_congr rfl fun r _ => by
                    have := congrFun (congrFun hmask r) j; simpa [maskS, hju, hjv] using this.symm
                rw [heq, Finset.sum_add_distrib, hXc j, hYc j] at hsum_S; omega
          · have hne : ¬ (p.1 = r₀ ∧ (p.2 = u ∨ p.2 = v)) := by
              rintro ⟨h1, h2 | h2⟩
              · exact hpin_uv.1 (by rwa [← h1, ← h2])
              · exact hpin_uv.2 (by rwa [← h1, ← h2])
            have hSxy := congrFun (congrFun hmask p.1) p.2
            simp only [maskS, hne, ↓reduceIte] at hSxy
            rw [← hSxy, hXp p hp, hYp p hp]
          · by_cases hr : r = r₀
            · subst r; rw [if_pos rfl]
              have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
              have h0 := hXr r₀; dsimp only [r2]
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
                  ← Finset.add_sum_erase (Finset.univ.erase u) _ hv_mem] at h0 ⊢
              have hle : ∑ j ∈ (Finset.univ.erase u).erase v, S2of S r₀ j ≤
                  ∑ j ∈ (Finset.univ.erase u).erase v, X r₀ j :=
                Finset.sum_le_sum fun j _ => (hS2_le r₀ j).1
              simp only [S2of, hSu0, hSv0, OfNat.zero_ne_ofNat, ↓reduceIte, zero_add] at hle ⊢; omega
            · rw [if_neg hr, add_zero, ← hXr r]; exact Finset.sum_le_sum fun j _ => (hS2_le r j).1
          · by_cases hr : r = r₀
            · subst r; rw [if_pos rfl]
              have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
              have h0 := hYr r₀; dsimp only [r2]
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
                  ← Finset.add_sum_erase (Finset.univ.erase u) _ hv_mem] at h0 ⊢
              have hle : ∑ j ∈ (Finset.univ.erase u).erase v, S2of S r₀ j ≤
                  ∑ j ∈ (Finset.univ.erase u).erase v, Y r₀ j :=
                Finset.sum_le_sum fun j _ => (hS2_le r₀ j).2
              simp only [S2of, hSu0, hSv0, OfNat.zero_ne_ofNat, ↓reduceIte, zero_add] at hle ⊢; omega
            · rw [if_neg hr, add_zero, ← hYr r]; exact Finset.sum_le_sum fun j _ => (hS2_le r j).2
          · by_cases hju : j = u
            · subst j; rw [if_pos rfl]; have h0 := hXc u; dsimp only [c2]
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)] at h0 ⊢
              have hle : ∑ r ∈ Finset.univ.erase r₀, S2of S r u ≤ ∑ r ∈ Finset.univ.erase r₀, X r u :=
                Finset.sum_le_sum fun r _ => (hS2_le r u).1
              simp only [S2of, hSu0, OfNat.zero_ne_ofNat, ↓reduceIte, zero_add] at hle ⊢; rw [hXu] at h0; omega
            · by_cases hjv : j = v
              · subst j; rw [if_neg hju, if_pos rfl]; have h0 := hXc v; dsimp only [c2]
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)] at h0 ⊢
                have hle : ∑ r ∈ Finset.univ.erase r₀, S2of S r v ≤ ∑ r ∈ Finset.univ.erase r₀, X r v :=
                  Finset.sum_le_sum fun r _ => (hS2_le r v).1
                simp only [S2of, hSv0, OfNat.zero_ne_ofNat, ↓reduceIte, zero_add] at hle ⊢; rw [hXv] at h0; omega
              · rw [if_neg hju, if_neg hjv, add_zero, ← hXc j]
                exact Finset.sum_le_sum fun r _ => (hS2_le r j).1
          · by_cases hju : j = u
            · subst j; rw [if_pos rfl]; have h0 := hYc u; dsimp only [c2]
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)] at h0 ⊢
              have hle : ∑ r ∈ Finset.univ.erase r₀, S2of S r u ≤ ∑ r ∈ Finset.univ.erase r₀, Y r u :=
                Finset.sum_le_sum fun r _ => (hS2_le r u).2
              simp only [S2of, hSu0, OfNat.zero_ne_ofNat, ↓reduceIte, zero_add] at hle ⊢; rw [hYu] at h0; omega
            · by_cases hjv : j = v
              · subst j; rw [if_neg hju, if_pos rfl]; have h0 := hYc v; dsimp only [c2]
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)] at h0 ⊢
                have hle : ∑ r ∈ Finset.univ.erase r₀, S2of S r v ≤ ∑ r ∈ Finset.univ.erase r₀, Y r v :=
                  Finset.sum_le_sum fun r _ => (hS2_le r v).2
                simp only [S2of, hSv0, OfNat.zero_ne_ofNat, ↓reduceIte, zero_add] at hle ⊢; rw [hYv] at h0; omega
              · rw [if_neg hju, if_neg hjv, add_zero, ← hYc j]
                exact Finset.sum_le_sum fun r _ => (hS2_le r j).2
        · by_cases h1 : X r₀ u = a ∧ X r₀ v = b
          · have h2 : ¬ (Y r₀ u = a' ∧ Y r₀ v = b') := fun h2 => hcond ⟨h1, h2⟩
            simp [h1, h2]
          · simp [h1]
    -- Now compare LHS `(0, 0, 1, 1)` and RHS `(0, 1, 1, 0)` fiber-by-fiber using `three_vertex_orientation_ineq`!
    rw [hdecomp 0 0 1 1 rfl rfl, hdecomp 0 1 1 0 rfl rfl]
    refine Finset.sum_le_sum fun S _ => ?_
    dsimp only
    let r2 (r : Fin R) := ∑ j : Fin n, S2of S r j
    let c2 (j : Fin n) := ∑ r : Fin R, S2of S r j
    by_cases hL :
        (∀ r, ∑ j, S1of S r j = if r = r₀ then 2 * m r₀ - 2 * r2 r₀ - 2 else 2 * m r - 2 * r2 r) ∧
        (∀ j, ∑ r, S1of S r j = if j = u then 2 * h u - 2 * c2 u - 1
                                else if j = v then 2 * h v - 2 * c2 v - 1 else 2 * h j - 2 * c2 j) ∧
        S r₀ u = 0 ∧ S r₀ v = 0 ∧ (∀ p ∈ pin1, S p.1 p.2 = 2) ∧
        (∀ r, r2 r + (if r = r₀ then 0 + 0 else 0) ≤ m r) ∧
        (∀ r, r2 r + (if r = r₀ then 1 + 1 else 0) ≤ m r) ∧
        (∀ j, c2 j + (if j = u then 0 else if j = v then 0 else 0) ≤ h j) ∧
        (∀ j, c2 j + (if j = u then 1 else if j = v then 1 else 0) ≤ h j)
    · have hR :
          (∀ r, ∑ j, S1of S r j = if r = r₀ then 2 * m r₀ - 2 * r2 r₀ - 2 else 2 * m r - 2 * r2 r) ∧
          (∀ j, ∑ r, S1of S r j = if j = u then 2 * h u - 2 * c2 u - 1
                                  else if j = v then 2 * h v - 2 * c2 v - 1 else 2 * h j - 2 * c2 j) ∧
          S r₀ u = 0 ∧ S r₀ v = 0 ∧ (∀ p ∈ pin1, S p.1 p.2 = 2) ∧
          (∀ r, r2 r + (if r = r₀ then 0 + 1 else 0) ≤ m r) ∧
          (∀ r, r2 r + (if r = r₀ then 1 + 0 else 0) ≤ m r) ∧
          (∀ j, c2 j + (if j = u then 0 else if j = v then 1 else 0) ≤ h j) ∧
          (∀ j, c2 j + (if j = u then 1 else if j = v then 0 else 0) ≤ h j) := by
        rcases hL with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        refine ⟨h1, h2, h3, h4, h5,
                fun r => by have := h7 r; split_ifs at this ⊢ <;> omega,
                fun r => by have := h7 r; split_ifs at this ⊢ <;> omega,
                fun j => by have := h9 j; split_ifs at this ⊢ <;> omega,
                fun j => by have := h9 j; split_ifs at this ⊢ <;> omega⟩
      rw [if_pos hL, if_pos hR]
      refine mul_le_mul_of_nonneg_left ?_ (hfibW_nn S)
      rcases hL with ⟨hS1r, hS1c, _, _, _, hr0, hr2, hc0, hc1⟩
      -- Check `∑ r, (m r - r2 r) = ∑ j, (h j - c2 j)` from `∑ r, ∑ j, S1of S r j`!
      have htot_r : ∑ r : Fin R, ∑ j : Fin n, S1of S r j = 2 * (∑ r, (m r - r2 r)) - 2 := by
        have h1 : ∀ r, S1of S r = S1of S r := fun _ => rfl
        rw [← Finset.add_sum_erase Finset.univ (fun r => ∑ j, S1of S r j) (Finset.mem_univ r₀),
            ← Finset.add_sum_erase Finset.univ (fun r => m r - r2 r) (Finset.mem_univ r₀)]
        have hrest : ∑ r ∈ Finset.univ.erase r₀, ∑ j : Fin n, S1of S r j =
            2 * ∑ r ∈ Finset.univ.erase r₀, (m r - r2 r) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr => by
            rw [hS1r r, if_neg (Finset.ne_of_mem_erase hr)]; omega
        have hm0 := hr2 r₀; simp only [↓reduceIte] at hm0
        rw [hS1r r₀, if_pos rfl, hrest]; omega
      have htot_c : ∑ r : Fin R, ∑ j : Fin n, S1of S r j = 2 * (∑ j, (h j - c2 j)) - 2 := by
        rw [Finset.sum_comm]
        have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        rw [← Finset.add_sum_erase Finset.univ (fun j => ∑ r, S1of S r j) (Finset.mem_univ u),
            ← Finset.add_sum_erase (Finset.univ.erase u) (fun j => ∑ r, S1of S r j) hv_mem,
            ← Finset.add_sum_erase Finset.univ (fun j => h j - c2 j) (Finset.mem_univ u),
            ← Finset.add_sum_erase (Finset.univ.erase u) (fun j => h j - c2 j) hv_mem]
        have hrest : ∑ j ∈ (Finset.univ.erase u).erase v, ∑ r : Fin R, S1of S r j =
            2 * ∑ j ∈ (Finset.univ.erase u).erase v, (h j - c2 j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => by
            have hne_v : j ≠ v := Finset.ne_of_mem_erase hj
            have hne_u : j ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
            rw [hS1c j, if_neg hne_u, if_neg hne_v]; omega
        have hcu := hc1 u; simp only [↓reduceIte] at hcu
        have hcv := hc1 v; simp only [huv.symm, ↓reduceIte] at hcv
        rw [hS1c u, if_pos rfl, hS1c v, if_neg huv.symm, if_pos rfl, hrest]; omega
      have hsum_eq : ∑ r : Fin R, (m r - r2 r) = ∑ j : Fin n, (h j - c2 j) := by
        have hm0 := hr2 r₀; simp only [↓reduceIte] at hm0
        have hge1 : 2 ≤ ∑ r, (m r - r2 r) := by
          have := Finset.single_le_sum (f := fun r => m r - r2 r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r₀)
          omega
        have hcu := hc1 u; simp only [↓reduceIte] at hcu
        have hcv := hc1 v; simp only [huv.symm, ↓reduceIte] at hcv
        have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        have hge2 : 2 ≤ ∑ j, (h j - c2 j) := by
          rw [← Finset.add_sum_erase Finset.univ (fun j => h j - c2 j) (Finset.mem_univ u),
              ← Finset.add_sum_erase (Finset.univ.erase u) (fun j => h j - c2 j) hv_mem]; omega
        omega
      have hsum_d (a b a' b' : ℕ) (h1 : r2 r₀ + (a + b) ≤ m r₀)
          (h2 : c2 u + a' ≤ h u) (h3 : c2 v + b' ≤ h v) (h4 : a + b + a' + b' = 2) :
          ∑ z : Fin R ⊕ Fin n, Sum.elim
              (fun r => m r - r2 r - (if r = r₀ then a + b else 0))
              (fun j => h j - c2 j - (if j = u then a' else if j = v then b' else 0)) z =
            Fintype.card (BipEdge (S1of S)) := by
        rw [Fintype.sum_sum_type, card_bipEdge, htot_r]
        simp only [Sum.elim_inl, Sum.elim_inr]
        have hr_s : ∑ r : Fin R, (m r - r2 r - (if r = r₀ then a + b else 0)) =
            (∑ r, (m r - r2 r)) - (a + b) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀),
              ← Finset.add_sum_erase Finset.univ (fun r => m r - r2 r) (Finset.mem_univ r₀)]
          have hrest : ∑ r ∈ Finset.univ.erase r₀, (m r - r2 r - (if r = r₀ then a + b else 0)) =
              ∑ r ∈ Finset.univ.erase r₀, (m r - r2 r) :=
            Finset.sum_congr rfl fun r hr => by simp [Finset.ne_of_mem_erase hr]
          simp only [↓reduceIte, hrest]; omega
        have hc_s : ∑ j : Fin n, (h j - c2 j - (if j = u then a' else if j = v then b' else 0)) =
            (∑ j, (h j - c2 j)) - (a' + b') := by
          have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
              ← Finset.add_sum_erase (Finset.univ.erase u) _ hv_mem,
              ← Finset.add_sum_erase Finset.univ (fun j => h j - c2 j) (Finset.mem_univ u),
              ← Finset.add_sum_erase (Finset.univ.erase u) (fun j => h j - c2 j) hv_mem]
          have hrest : ∑ j ∈ (Finset.univ.erase u).erase v,
              (h j - c2 j - (if j = u then a' else if j = v then b' else 0)) =
              ∑ j ∈ (Finset.univ.erase u).erase v, (h j - c2 j) :=
            Finset.sum_congr rfl fun j hj => by
              simp [Finset.ne_of_mem_erase hj, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)]
          simp only [↓reduceIte, huv.symm, hrest]; omega
        have hge_r : a + b ≤ ∑ r, (m r - r2 r) :=
          le_trans (by omega : a + b ≤ m r₀ - r2 r₀)
            (Finset.single_le_sum (f := fun r => m r - r2 r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r₀))
        have hge_c : a' + b' ≤ ∑ j, (h j - c2 j) := by
          have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
          rw [← Finset.add_sum_erase Finset.univ (fun j => h j - c2 j) (Finset.mem_univ u),
              ← Finset.add_sum_erase (Finset.univ.erase u) (fun j => h j - c2 j) hv_mem]; omega
        rw [hr_s, hc_s]; omega
      exact three_vertex_orientation_ineq (.inl r₀) (.inr u) (.inr v)
        (by simp) (by simp) (by simp [huv]) (Fintype.card (BipEdge (S1of S))) rfl (bipGraph (S1of S)) _ _
        (fun z hz0 hz1 hz2 => by
          rcases z with r | j
          · have hr : r ≠ r₀ := fun h => hz0 (congrArg Sum.inl h)
            rw [mDeg_bipGraph_row, hS1r r, if_neg hr]; simp only [Sum.elim_inl, hr, ↓reduceIte, Nat.sub_zero]
            have := hr0 r; simp only [hr, ↓reduceIte, add_zero] at this; dsimp only [r2] at *; constructor <;> omega
          · have hju : j ≠ u := fun h => hz1 (congrArg Sum.inr h)
            have hjv : j ≠ v := fun h => hz2 (congrArg Sum.inr h)
            rw [mDeg_bipGraph_col, hS1c j, if_neg hju, if_neg hjv]; simp only [Sum.elim_inr, hju, hjv, ↓reduceIte, Nat.sub_zero]
            have := hc0 j; simp only [hju, hjv, ↓reduceIte, add_zero] at this; dsimp only [c2] at *; constructor <;> omega)
        (by simp)
        (by rw [mDeg_bipGraph_col, hS1c u, if_pos rfl]; simp only [Sum.elim_inr, ↓reduceIte]; have := hc1 u; simp only [↓reduceIte] at this; dsimp only [c2] at *; omega)
        (by rw [mDeg_bipGraph_col, hS1c v, if_neg huv.symm, if_pos rfl]; simp only [Sum.elim_inr, huv.symm, ↓reduceIte, Nat.sub_zero]; have := hc1 v; simp only [huv.symm, ↓reduceIte] at this; dsimp only [c2] at *; omega)
        (by simp only [Sum.elim_inr, huv.symm, ↓reduceIte, Nat.sub_zero]; omega)
        (hsum_d 0 0 1 1 (by have := hr0 r₀; simp at this; omega)
          (by have := hc1 u; simp at this; omega) (by have := hc1 v; simp [huv.symm] at this; omega) rfl)
        (hsum_d 0 1 1 0 (by have := hr2 r₀; simp at this; omega)
          (by have := hc1 u; simp at this; omega) (by have := hc0 v; simp at this; omega) rfl)
    · rw [if_neg hL]
      split_ifs
      · exact mul_nonneg (hfibW_nn S) (by
          unfold exactOrient; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      · exact le_rfl
  · -- Outside `(0, 1, 0, 1)`, at least one of `i₂ ≥ 2` or `j₂ ≥ 2`, so the LHS product is `0 ≤ RHS`!
    have hgt : 2 ≤ i₂ ∨ 2 ≤ j₂ := by omega
    have hzeroL : (∑ Y ∈ validBinTables m h pin1, if Y r₀ u = i₂ ∧ Y r₀ v = j₂ then binWeight c Y else 0) = 0 := by
      refine Finset.sum_eq_zero fun Y hY => ?_
      rw [validBinTables, Finset.mem_filter] at hY
      have hu1 := hY.2.1 r₀ u; have hv1 := hY.2.1 r₀ v
      rw [if_neg (by omega)]
    rw [hzeroL, mul_zero]
    exact mul_nonneg
      (Finset.sum_nonneg fun X _ => by split_ifs; exact binWeight_nonneg hc X; exact le_rfl)
      (Finset.sum_nonneg fun Y _ => by split_ifs; exact binWeight_nonneg hc Y; exact le_rfl)

set_option maxHeartbeats 400000 in
/-- **THEOREM A2 — FULL ROW-WISE CONDITIONAL NEGATIVE ASSOCIATION FOR ARBITRARY `R × n` WEIGHTED
BINARY (`0/1`) CONTINGENCY TABLES**:
For ANY `R, n : ℕ`, row totals `m : Fin R → ℕ`, column totals `h : Fin n → ℕ`, pinned-to-1 cell
set `pin1 : Finset (Fin R × Fin n)` (and pinned-to-0 cells encoded via `c r j = 0`), nonnegative
cell weights `c : Fin R → Fin n → ℝ`, ANY row `r₀ : Fin R`, ANY disjoint column subsets `I, J`,
and ANY increasing local tests `f` on `I` and `g` on `J`:
`negCovCounts (m r₀) (binRowLaw m h pin1 c r₀) f g`! -/
theorem binary_contingency_row_cna {R n : ℕ} (m : Fin R → ℕ) (h : Fin n → ℕ)
    (pin1 : Finset (Fin R × Fin n)) (c : Fin R → Fin n → ℝ) (hc : ∀ r j, 0 ≤ c r j)
    (r₀ : Fin R) (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts (m r₀) (binRowLaw m h pin1 c r₀) f g := by
  let C : (Counts n → ℝ) → Prop := fun ν =>
    ∃ (α : ℝ) (pin1' : Finset (Fin R × Fin n)) (c' : Fin R → Fin n → ℝ),
      0 ≤ α ∧ (∀ r j, 0 ≤ c' r j) ∧ ν = fun x => α * binRowLaw m h pin1' c' r₀ x
  apply count_law_NA_of_rr2 C _ _ _ (binRowLaw m h pin1 c r₀)
    ⟨1, pin1, c, by norm_num, hc, by funext x; ring⟩ I J hIJ f g hf hg
  · -- Nonnegativity
    rintro _ ⟨α, pin1', c', hα, hc', rfl⟩ x _
    exact mul_nonneg hα (Finset.sum_nonneg fun X _ => by
      split_ifs; exact binWeight_nonneg hc' X; exact le_rfl)
  · -- Closure under threshold pinning `decide (t.val < x j₀) = bit`!
    rintro _ ⟨α, pin1', c', hα, hc', rfl⟩ j₀ t bit
    by_cases ht0 : t.val = 0
    · cases bit
      · -- `¬ (0 < x j₀)` iff `x j₀ = 0`: set `c' r₀ j₀ := 0` (unless `(r₀, j₀) ∈ pin1'`, in which case `α' = 0`)!
        by_cases hmem : (r₀, j₀) ∈ pin1'
        · refine ⟨0, pin1', c', le_rfl, hc', funext fun x => ?_⟩
          simp only [zero_mul]
          by_cases hcond : decide (t.val < x j₀) = false
          · rw [if_pos hcond]
            have hx0 : x j₀ = 0 := by simp [ht0] at hcond; omega
            have h0 : binRowLaw m h pin1' c' r₀ x = 0 := by
              unfold binRowLaw
              refine Finset.sum_eq_zero fun X hX => ?_
              rw [validBinTables, Finset.mem_filter] at hX
              have h1 := hX.2.2 (r₀, j₀) hmem; dsimp at h1
              rw [if_neg]; intro heq; have := congrFun heq j₀; omega
            rw [h0, mul_zero]
          · rw [if_neg hcond]
        · let c'' : Fin R → Fin n → ℝ := fun r j => if r = r₀ ∧ j = j₀ then 0 else c' r j
          have hc'' : ∀ r j, 0 ≤ c'' r j := fun r j => by dsimp only [c'']; split_ifs; exact le_rfl; exact hc' r j
          refine ⟨α, pin1', c'', hα, hc'', funext fun x => ?_⟩
          by_cases hx0 : x j₀ = 0
          · have hcond : decide (t.val < x j₀) = false := by simp [ht0, hx0]
            rw [if_pos hcond]; dsimp only; congr 1
            unfold binRowLaw
            refine Finset.sum_congr rfl fun X _ => ?_
            by_cases heq : (fun j => X r₀ j) = x
            · rw [if_pos heq, if_pos heq]
              unfold binWeight
              refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun j _ => ?_
              dsimp only [c'']
              by_cases hcell : r = r₀ ∧ j = j₀
              · rcases hcell with ⟨hr, hj⟩; subst r; subst j
                have hX0 : X r₀ j₀ = 0 := by rw [← hx0]; exact congrFun heq j₀
                simp [hX0]
              · simp [hcell]
            · rw [if_neg heq, if_neg heq]
          · have hcond : ¬ (decide (t.val < x j₀) = false) := by simp [ht0]; omega
            rw [if_neg hcond]
            have h0 : binRowLaw m h pin1' c'' r₀ x = 0 := by
              unfold binRowLaw
              refine Finset.sum_eq_zero fun X hX => ?_
              by_cases heq : (fun j => X r₀ j) = x
              · rw [if_pos heq]
                have hXpos : X r₀ j₀ ≠ 0 := by rw [congrFun heq j₀]; exact hx0
                unfold binWeight
                exact Finset.prod_eq_zero (Finset.mem_univ r₀)
                  (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [c'', zero_pow hXpos]))
              · rw [if_neg heq]
            rw [h0, mul_zero]
      · -- `0 < x j₀` iff `x j₀ = 1` (on binary support): insert `(r₀, j₀)` into `pin1'`!
        refine ⟨α, insert (r₀, j₀) pin1', c', hα, hc', funext fun x => ?_⟩
        by_cases hx1 : x j₀ = 1
        · have hcond : decide (t.val < x j₀) = true := by simp [ht0, hx1]
          rw [if_pos hcond]; dsimp only; congr 1
          unfold binRowLaw
          have hsub : validBinTables m h (insert (r₀, j₀) pin1') ⊆ validBinTables m h pin1' := by
            intro X hX; simp only [validBinTables, Finset.mem_filter] at hX ⊢
            exact ⟨hX.1, hX.2.1, fun p hp => hX.2.2 p (Finset.mem_insert_of_mem hp)⟩
          exact (Finset.sum_subset hsub fun X hX hnot => by
            by_cases heq : (fun j => X r₀ j) = x
            · exfalso; apply hnot
              simp only [validBinTables, Finset.mem_filter] at hX ⊢
              refine ⟨hX.1, hX.2.1, fun p hp => ?_⟩
              rcases Finset.mem_insert.mp hp with rfl | hp'
              · rw [congrFun heq j₀, hx1]
              · exact hX.2.2 p hp'
            · rw [if_neg heq]).symm
        · by_cases hx0 : x j₀ = 0
          · have hcond : ¬ (decide (t.val < x j₀) = true) := by simp [ht0, hx0]
            rw [if_neg hcond]
            have h0 : binRowLaw m h (insert (r₀, j₀) pin1') c' r₀ x = 0 := by
              unfold binRowLaw
              refine Finset.sum_eq_zero fun X hX => ?_
              rw [validBinTables, Finset.mem_filter] at hX
              have h1 := hX.2.2 (r₀, j₀) (Finset.mem_insert_self _ _); dsimp at h1
              rw [if_neg]; intro heq; have := congrFun heq j₀; omega
            rw [h0, mul_zero]
          · -- `x j₀ ≥ 2`: both `binRowLaw`s are 0!
            have h0 (P : Finset (Fin R × Fin n)) : binRowLaw m h P c' r₀ x = 0 := by
              unfold binRowLaw
              refine Finset.sum_eq_zero fun X hX => ?_
              rw [validBinTables, Finset.mem_filter] at hX
              have hle := hX.2.1 r₀ j₀
              rw [if_neg]; intro heq; have := congrFun heq j₀; omega
            dsimp only; rw [h0, h0, mul_zero]; split_ifs <;> rfl
    · -- `t.val ≥ 1`: on binary support `x j₀ ≤ 1`, `t.val < x j₀` is ALWAYS false!
      cases bit
      · refine ⟨α, pin1', c', hα, hc', funext fun x => ?_⟩
        by_cases hxle : x j₀ ≤ 1
        · have hcond : decide (t.val < x j₀) = false := by simp; omega
          rw [if_pos hcond]
        · have h0 : binRowLaw m h pin1' c' r₀ x = 0 := by
            unfold binRowLaw
            refine Finset.sum_eq_zero fun X hX => ?_
            rw [validBinTables, Finset.mem_filter] at hX
            have hle := hX.2.1 r₀ j₀
            rw [if_neg]; intro heq; have := congrFun heq j₀; omega
          dsimp only; rw [h0, mul_zero]; split_ifs <;> rfl
      · refine ⟨0, pin1', c', le_rfl, hc', funext fun x => ?_⟩
        simp only [zero_mul]
        by_cases hxle : x j₀ ≤ 1
        · have hcond : ¬ (decide (t.val < x j₀) = true) := by simp; omega
          rw [if_neg hcond]
        · have h0 : binRowLaw m h pin1' c' r₀ x = 0 := by
            unfold binRowLaw
            refine Finset.sum_eq_zero fun X hX => ?_
            rw [validBinTables, Finset.mem_filter] at hX
            have hle := hX.2.1 r₀ j₀
            rw [if_neg]; intro heq; have := congrFun heq j₀; omega
          rw [h0, mul_zero]; split_ifs <;> rfl
  · -- 2-urn `RR2` on `validCounts (m r₀) n` from `binary_contingency_row_rr2`!
    rintro _ ⟨α, pin1', c', hα, hc', rfl⟩ u v huv i₁ i₂ j₁ j₂ hi hj
    have hsum_row (a b : ℕ) :
        (∑ x ∈ validCounts (m r₀) n, if x u = a ∧ x v = b then α * binRowLaw m h pin1' c' r₀ x else 0) =
        α * ∑ X ∈ validBinTables m h pin1', if X r₀ u = a ∧ X r₀ v = b then binWeight c' X else 0 := by
      unfold binRowLaw
      simp_rw [Finset.mul_sum]
      have h1 : ∀ x ∈ validCounts (m r₀) n,
          (if x u = a ∧ x v = b then ∑ X ∈ validBinTables m h pin1', α * if (fun j => X r₀ j) = x then binWeight c' X else 0 else 0) =
          ∑ X ∈ validBinTables m h pin1', if (fun j => X r₀ j) = x ∧ X r₀ u = a ∧ X r₀ v = b then α * binWeight c' X else 0 := by
        intro x _
        by_cases hcond : x u = a ∧ x v = b
        · rw [if_pos hcond]
          refine Finset.sum_congr rfl fun X _ => ?_
          by_cases heq : (fun j => X r₀ j) = x
          · have hu' : X r₀ u = a := by rw [congrFun heq u]; exact hcond.1
            have hv' : X r₀ v = b := by rw [congrFun heq v]; exact hcond.2
            simp [heq, hu', hv']
          · simp [heq]
        · rw [if_neg hcond]; symm
          refine Finset.sum_eq_zero fun X _ => ?_
          rw [if_neg]; rintro ⟨heq, hu', hv'⟩
          exact hcond ⟨by rw [← congrFun heq u]; exact hu', by rw [← congrFun heq v]; exact hv'⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun X hX => ?_
      have hXrow : (fun j => X r₀ j) ∈ validCounts (m r₀) n := by
        rw [validBinTables, Finset.mem_filter, mem_validTables] at hX
        exact mem_validCounts.mpr (hX.1.1 r₀)
      rw [Finset.sum_eq_single (fun j => X r₀ j)]
      · by_cases hcond : X r₀ u = a ∧ X r₀ v = b <;> simp [hcond]
      · intro x _ hne; rw [if_neg]; rintro ⟨heq, _⟩; exact hne heq.symm
      · intro hnot; exact absurd hXrow hnot
    dsimp only
    rw [hsum_row i₁ j₁, hsum_row i₂ j₂, hsum_row i₁ j₂, hsum_row i₂ j₁]
    have hrr2 := binary_contingency_row_rr2 m h pin1' c' hc' r₀ u v huv hi hj
    have hα2 : 0 ≤ α * α := mul_nonneg hα hα
    calc (α * _) * (α * _) = (α * α) * (_ * _) := by ring
      _ ≤ (α * α) * (_ * _) := mul_le_mul_of_nonneg_left hrr2 hα2
      _ = (α * _) * (α * _) := by ring

/-- Marginal unnormalized law of column `j₀` of a weighted binary (`0/1`) contingency table. -/
noncomputable def binColLaw {R n : ℕ} (m : Fin R → ℕ) (h : Fin n → ℕ)
    (pin1 : Finset (Fin R × Fin n)) (c : Fin R → Fin n → ℝ) (j₀ : Fin n) : Counts R → ℝ :=
  fun x => ∑ X ∈ validBinTables m h pin1, if (fun r => X r j₀) = x then binWeight c X else 0

/-- **Corollary A2' — Full Column-Wise Conditional Negative Association for Arbitrary `R × n`
Weighted Binary (`0/1`) Contingency Tables**:
By transposing `X ↦ Xᵀ`, every column `(X_{1, j₀}, ..., X_{R, j₀})` also satisfies full CNA
under arbitrary cell pinnings across the entire table. -/
theorem binary_contingency_col_cna {R n : ℕ} (m : Fin R → ℕ) (h : Fin n → ℕ)
    (pin1 : Finset (Fin R × Fin n)) (c : Fin R → Fin n → ℝ) (hc : ∀ r j, 0 ≤ c r j)
    (j₀ : Fin n) (I J : Finset (Fin R)) (hIJ : Disjoint I J)
    (f g : Counts R → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts (h j₀) (binColLaw m h pin1 c j₀) f g := by
  let pin1T : Finset (Fin n × Fin R) := pin1.image Prod.swap
  let cT : Fin n → Fin R → ℝ := fun j r => c r j
  have hlaw : binColLaw m h pin1 c j₀ = binRowLaw h m pin1T cT j₀ := by
    funext x
    unfold binColLaw binRowLaw
    refine Finset.sum_nbij' (fun X j r => X r j) (fun Y r j => Y j r) ?_ ?_ ?_ ?_ ?_
    · intro X hX
      simp only [validBinTables, Finset.mem_filter, mem_validTables] at hX ⊢
      refine ⟨⟨hX.1.2, hX.1.1⟩, fun j r => hX.2.1 r j, fun p hp => ?_⟩
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      exact hX.2.2 q hq
    · intro Y hY
      simp only [validBinTables, Finset.mem_filter, mem_validTables] at hY ⊢
      refine ⟨⟨hY.1.2, hY.1.1⟩, fun r j => hY.2.1 j r, fun q hq => ?_⟩
      exact hY.2.2 (q.2, q.1) (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
    · intro _ _; rfl
    · intro _ _; rfl
    · intro X _
      by_cases hx : (fun r => X r j₀) = x
      · simp only [hx, ↓reduceIte, binWeight, cT]
        exact Finset.prod_comm
      · simp [hx]
  rw [hlaw]
  exact binary_contingency_row_cna h m pin1T cT (fun j r => hc r j) j₀ I J hIJ f g hf hg

end

end IntervalUrns.ContingencyTableCNA

