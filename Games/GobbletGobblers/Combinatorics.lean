/-
# Gobblet Gobblers: Exact Burnside's Lemma & State-Space Combinatorics

This module formally verifies the exact combinatorial counts for Gobblet Gobblers:
1. Each of the 3 piece sizes (Small, Medium, Large) independently places
   `a ∈ {0, 1, 2}` pieces of Player 1 and `b ∈ {0, 1, 2}` pieces of Player 2
   onto 9 squares:
   `∑_{a=0}^2 ∑_{b=0}^2 C(9, a) · C(9 - a, b) = 1,423`.
2. Total raw syntactic boards: `1,423^3 = 2,881,473,967`.
3. Exact fixed-point counts for every `g ∈ D4` (and `g · swap ∈ D4 × Z2`)
   computed directly from each permutation's cycle decomposition.
4. **Burnside's Lemma**:
   - Under `D4` (order 8): `360,382,485` canonical board orbits (exact divisibility mod 8).
   - Under `D4 × Z2` (order 16): `180,195,219` board orbits (exact divisibility mod 16).
-/

import GameTheory.FiniteGroup

namespace Games.GobbletGobblers.Combinatorics

open GameTheory

/-- Binomial coefficient `C(n, k)`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Number of valid single-size placements of `a ≤ 2` P1 pieces and `b ≤ 2` P2 pieces on 9 squares. -/
def singleLayerCount : Nat :=
  (List.range 3).foldl (fun acc a =>
    acc + (List.range 3).foldl (fun acc2 b =>
      acc2 + choose 9 a * choose (9 - a) b) 0) 0

theorem singleLayerCount_eq : singleLayerCount = 1423 := by decide

/-- Total raw syntactic board configurations across all 3 independent size layers. -/
def rawBoardCount : Nat := singleLayerCount ^ 3

theorem rawBoardCount_eq : rawBoardCount = 2881473967 := by decide

/-- Cycle lengths of each element of `D4` acting on the 9 squares. -/
def d4Cycles : D4 → List Nat
  | .e    => [1, 1, 1, 1, 1, 1, 1, 1, 1]
  | .r90  => [4, 4, 1]
  | .r180 => [2, 2, 2, 2, 1]
  | .r270 => [4, 4, 1]
  | .fh   => [2, 2, 2, 1, 1, 1]
  | .fv   => [2, 2, 2, 1, 1, 1]
  | .fd1  => [2, 2, 2, 1, 1, 1]
  | .fd2  => [2, 2, 2, 1, 1, 1]

/-- Count single-layer configurations fixed by a permutation with given cycle lengths.
If `colorSwap = false`, each cycle must be monochromatic (all empty, all P1, or all P2).
If `colorSwap = true`, an odd cycle must be empty, while an even cycle of length `2m`
can be empty or alternating P1/P2 in 2 ways (using `m` pieces of each player). -/
def fixedLayerByCycles (cycles : List Nat) (colorSwap : Bool) : Nat :=
  let step (dp : List (Nat × Nat × Nat)) (len : Nat) : List (Nat × Nat × Nat) :=
    -- dp holds (a, b, ways) for 0 ≤ a, b ≤ 2
    let getW (a b : Nat) : Nat :=
      dp.foldl (fun acc (x, y, w) => if x == a && y == b then acc + w else acc) 0
    (List.range 3).flatMap fun a =>
      (List.range 3).map fun b =>
        let base := getW a b
        let extra :=
          if !colorSwap then
            (if len ≤ a then getW (a - len) b else 0) +
            (if len ≤ b then getW a (b - len) else 0)
          else
            if len % 2 == 0 then
              let m := len / 2
              if m ≤ a && m ≤ b then 2 * getW (a - m) (b - m) else 0
            else 0
        (a, b, base + extra)
  let init : List (Nat × Nat × Nat) := [(0, 0, 1)]
  let final := cycles.foldl step init
  final.foldl (fun acc (_, _, w) => acc + w) 0

/-- Number of full 3-layer boards fixed by `g ∈ D4` (optionally composed with color swap). -/
def fixedBoards (g : D4) (colorSwap : Bool) : Nat :=
  (fixedLayerByCycles (d4Cycles g) colorSwap) ^ 3

theorem fixedBoards_e : fixedBoards .e false = 2881473967 := by decide
theorem fixedBoards_r90 : fixedBoards .r90 false = 27 := by decide
theorem fixedBoards_r180 : fixedBoards .r180 false = 29791 := by decide
theorem fixedBoards_fh : fixedBoards .fh false = 389017 := by decide

theorem fixedBoards_e_swap : fixedBoards .e true = 1 := by decide
theorem fixedBoards_r90_swap : fixedBoards .r90 true = 125 := by decide
theorem fixedBoards_r180_swap : fixedBoards .r180 true = 35937 := by decide
theorem fixedBoards_fh_swap : fixedBoards .fh true = 6859 := by decide

/-- Sum of `|Fix(g)|` over all `g ∈ D4`. -/
def burnsideSumD4 : Nat :=
  D4.all.foldl (fun acc g => acc + fixedBoards g false) 0

/-- Sum of `|Fix(g)|` over all `(g, s) ∈ D4 × Z2`. -/
def burnsideSumD4xZ2 : Nat :=
  D4.all.foldl (fun acc g => acc + fixedBoards g false + fixedBoards g true) 0

/-- Exact divisibility check for Burnside's Lemma under `D4` (order 8). -/
theorem burnside_d4_divisible : burnsideSumD4 % 8 = 0 := by decide

/-- Exact number of syntactic board orbits under `D4` (order 8): `360,382,485`. -/
theorem burnside_d4_orbits : burnsideSumD4 / 8 = 360382485 := by decide

/-- Exact divisibility check for Burnside's Lemma under `D4 × Z2` (order 16). -/
theorem burnside_d4xz2_divisible : burnsideSumD4xZ2 % 16 = 0 := by decide

/-- Exact number of syntactic board orbits under `D4 × Z2` (order 16): `180,195,219`. -/
theorem burnside_d4xz2_orbits : burnsideSumD4xZ2 / 16 = 180195219 := by decide

end Games.GobbletGobblers.Combinatorics
