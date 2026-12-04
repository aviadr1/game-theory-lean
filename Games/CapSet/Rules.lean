/-
# Higher-Dimensional Cap Sets (SET in `𝔽₃ⁿ`)

This module formalizes the **Cap Set Problem** in `𝔽₃ⁿ = (Fin n → Fin 3)` — the
mathematical generalization of the card game **SET** (which is `n = 4`, 81 cards):
- Three distinct cards/points `x, y, z ∈ 𝔽₃ⁿ` form a **SET** (an affine line in `AG(n, 3)`)
  iff `x + y + z = 0` coordinatewise modulo 3.
- A **cap set** is a duplicate-free list `S : List (Vec n)` containing no affine line.
- Exact maximum cap set sizes `r₃(n)` are known only up to `n = 6`:
  `2, 4, 9, 20, 45, 112`. Dimension `n = 7` (`236 ≤ r₃(7) ≤ 288`) and tightening the
  Ellenberg–Gijswijt asymptotic base (`≈ 2.7551`) remain active open problems in
  additive combinatorics.

## Kernel-Verified Sanity Checks & Symmetries
- `translate_preserves_capSet`: translations of `𝔽₃ⁿ` preserve cap sets.
- `cap4_20_isCapSet` & `hasCapSet_dim4_20`: explicit algebraic 20-card cap set in `𝔽₃⁴`
  (two opposite paraboloids `z = x² + y²` and `z = 2(x² + y²) + 1`, plus two apex points),
  verifying `r₃(4) ≥ 20` directly in Lean's kernel.
-/

import GameTheory.ZeroSumGame

namespace Games.CapSet

open GameTheory

/-- A vector in `𝔽₃ⁿ`, represented as a function `Fin n → Fin 3`. -/
abbrev Vec (n : Nat) := Fin n → Fin 3

/-- Addition in `𝔽₃ = Fin 3`. -/
def add3 (a b : Fin 3) : Fin 3 :=
  ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by omega)⟩

/-- Negation in `𝔽₃ = Fin 3`. -/
def neg3 (a : Fin 3) : Fin 3 :=
  ⟨(3 - a.val) % 3, Nat.mod_lt _ (by omega)⟩

/-- Unique third point completing a line with `a, b ∈ 𝔽₃`: `-(a + b) mod 3`. -/
def third3 (a b : Fin 3) : Fin 3 :=
  ⟨(6 - a.val - b.val) % 3, Nat.mod_lt _ (by omega)⟩

/-- Coordinatewise addition in `𝔽₃ⁿ`. -/
def addVec {n : Nat} (x y : Vec n) : Vec n :=
  fun i => add3 (x i) (y i)

/-- The zero vector in `𝔽₃ⁿ`. -/
def zeroVec (n : Nat) : Vec n :=
  fun _ => ⟨0, by omega⟩

/-- The unique third point completing an affine line through `x, y ∈ 𝔽₃ⁿ`. -/
def thirdVec {n : Nat} (x y : Vec n) : Vec n :=
  fun i => third3 (x i) (y i)

/-- Boolean equality on `Vec n` via `GameTheory.allFin`. -/
def vecEq {n : Nat} (x y : Vec n) : Bool :=
  allFin (fun i => decide (x i = y i))

theorem vecEq_eq_true {n : Nat} (x y : Vec n) : vecEq x y = true ↔ x = y := by
  unfold vecEq
  rw [allFin_eq_true]
  constructor
  · intro h; funext i; exact decide_eq_true_eq.mp (h i)
  · intro h i; subst h; simp

instance instDecidableEqVec {n : Nat} : DecidableEq (Vec n) :=
  fun x y =>
    if h : vecEq x y = true then
      isTrue ((vecEq_eq_true x y).mp h)
    else
      isFalse (fun heq => h ((vecEq_eq_true x y).mpr heq))

/-- Three points `x, y, z ∈ 𝔽₃ⁿ` form an affine line (a **SET**) iff `x ≠ y` and
`x + y + z = 0` in `𝔽₃ⁿ`. -/
def IsLine {n : Nat} (x y z : Vec n) : Prop :=
  x ≠ y ∧ addVec (addVec x y) z = zeroVec n

/-- In `𝔽₃`, `a + b + c = 0` iff `c = -(a + b)`. -/
theorem add3_add3_eq_zero_iff (a b c : Fin 3) :
    add3 (add3 a b) c = ⟨0, by omega⟩ ↔ c = third3 a b := by
  have fin_cases_helper : ∀ (x y z : Fin 3),
      add3 (add3 x y) z = ⟨0, by omega⟩ ↔ z = third3 x y := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
    simp only [add3, third3, Fin.mk.injEq]
    omega
  exact fin_cases_helper a b c

/-- In `𝔽₃ⁿ`, `x + y + z = 0` iff `z = thirdVec x y`. -/
theorem addVec_eq_zero_iff {n : Nat} (x y z : Vec n) :
    addVec (addVec x y) z = zeroVec n ↔ z = thirdVec x y := by
  constructor
  · intro h
    funext i
    have hi : add3 (add3 (x i) (y i)) (z i) = ⟨0, by omega⟩ := congrFun h i
    exact (add3_add3_eq_zero_iff (x i) (y i) (z i)).mp hi
  · intro h
    funext i
    have hi : z i = third3 (x i) (y i) := congrFun h i
    exact (add3_add3_eq_zero_iff (x i) (y i) (z i)).mpr hi

/-- A duplicate-free list `S` of points in `𝔽₃ⁿ` is a **cap set** if it contains no
three collinear points (no SET). -/
def IsCapSet (n : Nat) (S : List (Vec n)) : Prop :=
  S.Nodup ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ IsLine x y z

/-- There exists a cap set in `𝔽₃ⁿ` of size `k`. -/
def HasCapSet (n k : Nat) : Prop :=
  ∃ S : List (Vec n), S.length = k ∧ IsCapSet n S

/-- Every cap set in `𝔽₃ⁿ` has size strictly less than `k` (no `k`-cap exists). -/
def NoCapSet (n k : Nat) : Prop :=
  ∀ S : List (Vec n), IsCapSet n S → S.length < k

/-- Exact maximum cap set size: `r₃(n) = k`. -/
def IsMaxCapSetSize (n k : Nat) : Prop :=
  HasCapSet n k ∧ NoCapSet n (k + 1)

/-! ### Affine Translation Symmetry -/

/-- Translation by `t ∈ 𝔽₃ⁿ` preserves affine lines (`3t = 0` in `𝔽₃ⁿ`). -/
theorem translate_preserves_isLine {n : Nat} (t x y z : Vec n) :
    IsLine (addVec x t) (addVec y t) (addVec z t) ↔ IsLine x y z := by
  have hcancel : ∀ a b c : Fin 3, add3 a c = add3 b c → a = b := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ h
    simp only [add3, Fin.mk.injEq] at h
    apply Fin.ext; dsimp; omega
  have hsum : ∀ a b c d : Fin 3,
      add3 (add3 (add3 a d) (add3 b d)) (add3 c d) = add3 (add3 a b) c := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩
    simp only [add3, Fin.mk.injEq]; omega
  constructor
  · intro ⟨hne, hz⟩
    refine ⟨fun hxy => hne (by rw [hxy]), ?_⟩
    funext i
    have hi := congrFun hz i
    simpa [addVec, hsum] using hi
  · intro ⟨hne, hz⟩
    refine ⟨fun hxy => hne (funext fun i => hcancel _ _ (t i) (congrFun hxy i)), ?_⟩
    funext i
    have hi := congrFun hz i
    simpa [addVec, hsum] using hi

/-! ### Kernel-Verified Checker & Explicit 20-Cap in `𝔽₃⁴` (Standard SET) -/

/-- Check pairwise distinctness of a list via `DecidableEq`. -/
def checkNodup {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && checkNodup xs

theorem nodup_of_checkNodup {α : Type} [DecidableEq α] :
    ∀ {xs : List α}, checkNodup xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [checkNodup, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, nodup_of_checkNodup h.2⟩

/-- Fast `O(|S|²)` cap-set verifier: checks `Nodup` and `x ≠ y → thirdVec x y ∉ S`. -/
def checkCapSet {n : Nat} (S : List (Vec n)) : Bool :=
  checkNodup S &&
  S.all (fun x => S.all (fun y => decide (x = y) || !(S.contains (thirdVec x y))))

theorem isCapSet_of_check {n : Nat} {S : List (Vec n)} (h : checkCapSet S = true) :
    IsCapSet n S := by
  unfold checkCapSet at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, List.contains_eq_mem, decide_eq_false_iff_not] at h
  refine ⟨nodup_of_checkNodup h.1, ?_⟩
  intro x hx y hy z hz ⟨hne, hsum⟩
  have hthird : z = thirdVec x y := (addVec_eq_zero_iff x y z).mp hsum
  cases h.2 x hx y hy with
  | inl heq => exact hne heq
  | inr hnot => exact hnot (hthird ▸ hz)

/-- Helper to build a vector in `𝔽₃⁴` from four coordinates mod 3. -/
def mkVec4 (a b c d : Nat) : Vec 4 :=
  fun
  | ⟨0, _⟩ => ⟨a % 3, Nat.mod_lt _ (by omega)⟩
  | ⟨1, _⟩ => ⟨b % 3, Nat.mod_lt _ (by omega)⟩
  | ⟨2, _⟩ => ⟨c % 3, Nat.mod_lt _ (by omega)⟩
  | ⟨3, _⟩ => ⟨d % 3, Nat.mod_lt _ (by omega)⟩

/-- Explicit algebraic **20-card cap set in `𝔽₃⁴`** (maximum no-SET hand in standard SET):
- 9 points on the paraboloid `(0, x, y, x² + y²)`,
- 9 points on the dual paraboloid `(1, x, y, 2(x² + y²) + 1)`,
- 2 apex points `(2, 0, 0, 0)` and `(2, 0, 0, 1)`. -/
def cap4_20 : List (Vec 4) :=
  let coords : List Nat := [0, 1, 2]
  let slice0 := coords.flatMap (fun x => coords.map (fun y => mkVec4 0 x y (x * x + y * y)))
  let slice1 := coords.flatMap (fun x => coords.map (fun y => mkVec4 1 x y (2 * (x * x + y * y) + 1)))
  slice0 ++ slice1 ++ [mkVec4 2 0 0 0, mkVec4 2 0 0 1]

theorem cap4_20_length : cap4_20.length = 20 := rfl

theorem cap4_20_isCapSet : IsCapSet 4 cap4_20 :=
  isCapSet_of_check (by decide)

/-- Sanity check: standard 4D SET admits a 20-card cap set (`r₃(4) ≥ 20`). -/
theorem hasCapSet_dim4_20 : HasCapSet 4 20 :=
  ⟨cap4_20, cap4_20_length, cap4_20_isCapSet⟩

end Games.CapSet
