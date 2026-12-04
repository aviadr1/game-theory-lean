/-
# Sprouts (John H. Conway & Michael Paterson, 1967)

This module formalizes **Sprouts** using the exact **combinatorial planar-map
(boundary-region) representation** standard in the computational Sprouts literature
(Applegate–Jacobson–Sleator 1991, Lemoine–Viennot 2007, Čížek–Balko–Schmid 2025):
- Every spot `v < lives.length` starts with `3` lives (`3 - degree`).
- Each connected face/region is a list of cyclic boundary corner sequences (`Boundary := List Nat`).
- A legal move draws a curve with a new midpoint spot `w` (`lives[w] = 1`) either:
  1. **Merging** two distinct boundaries in the same region (`SproutsStep.merge`), or
  2. **Splitting** a single boundary into two new sub-regions, partitioning the region's
     other boundaries between the inside and outside (`SproutsStep.splitLoop`, `SproutsStep.splitChord`).

## Kernel-Verified Invariants & Sanity Checks
- `totalLives_initial`: `totalLives (initialState n) = 3 * n`.
- `totalLives_step`: every legal Sprouts move decreases `totalLives` by exactly `1`
  (proving finite termination in at most `3n - 1` moves!).
- `sprouts_n1_second_player_wins`: Player 2 wins 1-spot Sprouts (`1 ≡ 1 mod 6`),
  matching the Sprouts Conjecture!
-/

namespace Games.Sprouts

/-- Cyclic list of vertex IDs representing corners along one boundary component of a face. -/
abbrev Boundary := List Nat

/-- A planar region (face) represented by its list of boundary components. -/
abbrev Region := List Boundary

/-- Complete combinatorial-topological state of a Sprouts game. -/
structure SproutsState where
  lives : List Nat
  regions : List Region
  deriving DecidableEq, Repr

/-- Starting position of `n`-spot Sprouts: `n` isolated spots, each with `3` lives,
all lying in a single unbounded region. -/
def initialState (n : Nat) : SproutsState :=
  { lives := List.replicate n 3
    regions := [(List.range n).map (fun v => [v])] }

/-- Total remaining lives across all spots on the board. -/
def totalLives (s : SproutsState) : Nat :=
  s.lives.sum

/-- Decrement the remaining lives of spot `v` by 1. -/
def decLife (lives : List Nat) (v : Nat) : List Nat :=
  lives.set v (lives.getD v 0 - 1)

/-- Spend 1 life from `u`, 1 life from `v` (2 from `u` if `u = v`), and append a new
midpoint spot with `1` remaining life (`3 - 2 = 1`). -/
def spendLives (lives : List Nat) (u v : Nat) : List Nat :=
  decLife (decLife lives u) v ++ [1]

/-- Whether spots `u` and `v` have sufficient remaining lives to be joined by a curve. -/
def HasLives (lives : List Nat) (u v : Nat) : Prop :=
  u < lives.length ∧ v < lives.length ∧
  if u = v then 2 ≤ lives.getD u 0 else 1 ≤ lives.getD u 0 ∧ 1 ≤ lives.getD v 0

/-- Rotate a cyclic boundary list left by `i` positions. -/
def rotateBoundary (b : Boundary) (i : Nat) : Boundary :=
  b.drop i ++ b.take i

/-- Walk around boundary `u :: r` entering and leaving corner `u` (isolated spot `[u]`
contributes 1 corner; non-isolated `u :: r` splits corner `u` into two corners). -/
def spliceEnd (u : Nat) (r : List Nat) : Boundary :=
  if r.isEmpty then [u] else u :: r ++ [u]

/-- Non-deterministic selection of one element `x` from `xs`, leaving `rest`. -/
inductive PickOne {α : Type} : List α → α → List α → Prop where
  | head (x : α) (xs : List α) : PickOne (x :: xs) x xs
  | tail (y : α) {xs : List α} {x : α} {rest : List α} :
      PickOne xs x rest → PickOne (y :: xs) x (y :: rest)

/-- Partitioning a list `xs` into two sublists `left` and `right` (inside vs. outside a cycle). -/
inductive IsPartition {α : Type} : List α → List α → List α → Prop where
  | nil : IsPartition [] [] []
  | toLeft (x : α) {xs l r : List α} :
      IsPartition xs l r → IsPartition (x :: xs) (x :: l) r
  | toRight (x : α) {xs l r : List α} :
      IsPartition xs l r → IsPartition (x :: xs) l (x :: r)

/-- Exact single-move transition relation of planar Sprouts. -/
inductive SproutsStep : SproutsState → SproutsState → Prop where
  /-- Connect corner `i` of boundary `b1` to corner `j` of a *distinct* boundary `b2`
  in the same region `R`, merging `b1` and `b2` via new spot `w = s.lives.length`. -/
  | merge {s : SproutsState} {R : Region} {otherRegions : List Region}
      {b1 b2 : Boundary} {rest1 restB : List Boundary}
      (i j : Nat) (u v : Nat) (r1 r2 : List Nat) :
      PickOne s.regions R otherRegions →
      PickOne R b1 rest1 →
      PickOne rest1 b2 restB →
      i < b1.length →
      j < b2.length →
      rotateBoundary b1 i = u :: r1 →
      rotateBoundary b2 j = v :: r2 →
      HasLives s.lives u v →
      SproutsStep s
        { lives := spendLives s.lives u v
          regions := ((spliceEnd u r1 ++ [s.lives.length] ++ spliceEnd v r2 ++ [s.lives.length]) :: restB) :: otherRegions }
  /-- Connect corner `i` of boundary `b` to itself (`k = 0`) in region `R`, creating
  a loop that splits `R` into two regions partitioning `restB`. -/
  | splitLoop {s : SproutsState} {R : Region} {otherRegions : List Region}
      {b : Boundary} {restB restIn restOut : List Boundary}
      (i : Nat) (u : Nat) (r : List Nat) :
      PickOne s.regions R otherRegions →
      PickOne R b restB →
      i < b.length →
      rotateBoundary b i = u :: r →
      HasLives s.lives u u →
      IsPartition restB restIn restOut →
      SproutsStep s
        { lives := spendLives s.lives u u
          regions := ([u, s.lives.length] :: restIn) :: ((spliceEnd u r ++ [s.lives.length]) :: restOut) :: otherRegions }
  /-- Connect two distinct corners (`i` and `i + k + 1`) on the *same* boundary `b`
  in region `R`, splitting `b` into two cycles and partitioning `restB` across the two
  resulting regions. -/
  | splitChord {s : SproutsState} {R : Region} {otherRegions : List Region}
      {b : Boundary} {restB restIn restOut : List Boundary}
      (i : Nat) (u v : Nat) (r1 r2 : List Nat) :
      PickOne s.regions R otherRegions →
      PickOne R b restB →
      i < b.length →
      rotateBoundary b i = u :: (r1 ++ v :: r2) →
      HasLives s.lives u v →
      IsPartition restB restIn restOut →
      SproutsStep s
        { lives := spendLives s.lives u v
          regions := ((u :: r1 ++ [v, s.lives.length]) :: restIn) :: ((v :: r2 ++ [u, s.lives.length]) :: restOut) :: otherRegions }

/-- Normal-play forced win for the current player to move in Sprouts (last player to
make a legal move wins). -/
inductive SproutsWins : SproutsState → Prop where
  | mk {s s1 : SproutsState} :
      SproutsStep s s1 →
      (∀ s2 : SproutsState, SproutsStep s1 s2 → SproutsWins s2) →
      SproutsWins s

/-! ### Kernel-Verified Termination Invariant (`totalLives`) -/

private theorem sum_set_sub_one : ∀ (xs : List Nat) (v : Nat),
    v < xs.length → 1 ≤ xs.getD v 0 →
    (xs.set v (xs.getD v 0 - 1)).sum + 1 = xs.sum
  | [], _, hv, _ => by simp at hv
  | x :: xs, 0, _, h1 => by
    simp only [List.set, List.getD, List.getElem?_cons_zero, Option.getD_some, List.sum_cons] at h1 ⊢
    omega
  | x :: xs, v + 1, hv, h1 => by
    have hv' : v < xs.length := by simpa using hv
    have h1' : 1 ≤ xs.getD v 0 := by simpa [List.getD] using h1
    have ih := sum_set_sub_one xs v hv' h1'
    have hstep : ((x :: xs).set (v + 1) ((x :: xs).getD (v + 1) 0 - 1)).sum =
        x + (xs.set v (xs.getD v 0 - 1)).sum := by
      simp [List.set, List.getD, List.sum_cons]
    rw [hstep, List.sum_cons]
    omega

private theorem getD_set_eq : ∀ (xs : List Nat) (u : Nat) (val : Nat),
    u < xs.length → (xs.set u val).getD u 0 = val
  | [], _, _, hu => by simp at hu
  | _ :: _, 0, _, _ => by simp [List.set, List.getD]
  | _ :: xs, u + 1, val, hu => by
    simp only [List.length_cons] at hu
    simpa [List.set, List.getD] using getD_set_eq xs u val (by omega)

private theorem getD_set_ne : ∀ (xs : List Nat) (u v : Nat) (val : Nat),
    u ≠ v → (xs.set u val).getD v 0 = xs.getD v 0
  | [], _, _, _, _ => by simp [List.set, List.getD]
  | _ :: _, 0, 0, _, hne => absurd rfl hne
  | _ :: _, 0, _ + 1, _, _ => by simp [List.set, List.getD]
  | _ :: _, _ + 1, 0, _, _ => by simp [List.set, List.getD]
  | _ :: xs, u + 1, v + 1, val, hne => by
    simpa [List.set, List.getD] using getD_set_ne xs u v val (by omega)

private theorem sum_spendLives {lives : List Nat} {u v : Nat} (h : HasLives lives u v) :
    (spendLives lives u v).sum + 1 = lives.sum := by
  rcases h with ⟨hu, hv, hval⟩
  unfold spendLives decLife
  rw [List.sum_append]
  have h1u : 1 ≤ lives.getD u 0 := by
    by_cases heq : u = v
    · simp only [heq, ↓reduceIte] at hval
      rw [heq]; omega
    · simp only [heq, ↓reduceIte] at hval; exact hval.1
  have hstep1 := sum_set_sub_one lives u hu h1u
  have hv' : v < (lives.set u (lives.getD u 0 - 1)).length := by simpa using hv
  have h1v : 1 ≤ (lives.set u (lives.getD u 0 - 1)).getD v 0 := by
    by_cases heq : u = v
    · subst heq
      simp only [↓reduceIte] at hval
      rw [getD_set_eq lives u _ hu]
      omega
    · simp only [heq, ↓reduceIte] at hval
      rw [getD_set_ne lives u v _ heq]
      exact hval.2
  have hstep2 := sum_set_sub_one (lives.set u (lives.getD u 0 - 1)) v hv' h1v
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

/-- Initial `n`-spot Sprouts has `3n` total lives. -/
theorem totalLives_initial (n : Nat) : totalLives (initialState n) = 3 * n := by
  unfold totalLives initialState
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.sum_cons]
    rw [ih]
    omega

/-- **Termination Invariant**: every legal Sprouts move reduces `totalLives` by exactly `1`.
Consequently, every `n`-spot game terminates in at most `3n - 1` plies. -/
theorem totalLives_step {s s' : SproutsState} (h : SproutsStep s s') :
    totalLives s' + 1 = totalLives s := by
  cases h with
  | merge _ _ _ _ _ _ _ _ _ _ _ _ _ hL => exact sum_spendLives hL
  | splitLoop _ _ _ _ _ _ _ hL _ => exact sum_spendLives hL
  | splitChord _ _ _ _ _ _ _ _ _ hL _ => exact sum_spendLives hL

/-! ### Kernel-Verified Sanity Check: `n = 1` Spot (Second Player Wins, `1 ≡ 1 mod 6`) -/

private theorem no_hasLives_001 {u v : Nat} : ¬ HasLives [0, 0, 1] u v := by
  intro ⟨hu, hv, hval⟩
  simp only [List.length_cons, List.length_nil] at hu hv
  match u, v with
  | 0, _ => split at hval <;> simp [List.getD] at hval
  | 1, _ => split at hval <;> simp [List.getD] at hval
  | 2, 0 => simp [List.getD] at hval
  | 2, 1 => simp [List.getD] at hval
  | 2, 2 => simp [List.getD] at hval
  | _ + 3, _ => omega
  | _, _ + 3 => omega

private theorem no_step_from_001 {regs : List Region} {s' : SproutsState} :
    ¬ SproutsStep { lives := [0, 0, 1], regions := regs } s' := by
  intro h
  cases h with
  | merge _ _ _ _ _ _ _ _ _ _ _ _ _ hL => exact no_hasLives_001 hL
  | splitLoop _ _ _ _ _ _ _ hL _ => exact no_hasLives_001 hL
  | splitChord _ _ _ _ _ _ _ _ _ hL _ => exact no_hasLives_001 hL

/-- **Sanity Check (`n = 1`)**: In 1-spot Sprouts, Player 2 forces a win in 2 plies
(`1 ≡ 1 mod 6`, consistent with the Sprouts Conjecture). -/
theorem sprouts_n1_second_player_wins : ¬ SproutsWins (initialState 1) := by
  intro hw
  cases hw with
  | @mk _ s1 hstep1 hreply =>
    cases hstep1 with
    | merge _ _ _ _ _ _ hR hB1 hB2 _ _ _ _ _ =>
      cases hR with
      | head =>
        cases hB1 with
        | head => cases hB2
        | tail _ hB1' => cases hB1'
      | tail _ hR' => cases hR'
    | splitChord i _ _ r1 _ hR hB hi hrot _ _ =>
      cases hR with
      | head =>
        cases hB with
        | head =>
          simp only [List.length_cons, List.length_nil] at hi
          have hi0 : i = 0 := by omega
          subst hi0
          simp only [rotateBoundary, List.drop_zero, List.take_zero, List.append_nil,
            List.cons.injEq] at hrot
          cases r1 <;> simp at hrot
        | tail _ hB' => cases hB'
      | tail _ hR' => cases hR'
    | splitLoop i u r hR hB hi hrot _ hPart =>
      cases hR with
      | head =>
        cases hB with
        | head =>
          cases hPart with
          | nil =>
            simp only [List.length_cons, List.length_nil] at hi
            have hi0 : i = 0 := by omega
            subst hi0
            simp only [rotateBoundary, List.drop_zero, List.take_zero, List.append_nil,
              List.cons.injEq] at hrot
            rcases hrot with ⟨rfl, rfl⟩
            have hstep2 : SproutsStep
                { lives := spendLives [3] 0 0
                  regions := [[0, 1]] :: [[spliceEnd 0 [] ++ [1]]] }
                { lives := spendLives (spendLives [3] 0 0) 0 1
                  regions := [[0, 1, 2]] :: [[1, 0, 2]] :: [[[0, 1]]] } := by
              refine SproutsStep.splitChord 0 0 1 [] []
                (PickOne.head _ _) (PickOne.head _ _) (by decide) rfl
                (by simp [HasLives, spendLives, decLife, List.getD]) IsPartition.nil
            have hw2 := hreply _ hstep2
            cases hw2 with
            | @mk _ _ hstep3 _ =>
              exact no_step_from_001 hstep3
        | tail _ hB' => cases hB'
      | tail _ hR' => cases hR'

end Games.Sprouts
