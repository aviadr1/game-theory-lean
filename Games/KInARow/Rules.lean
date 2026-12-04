/-
# Maker–Breaker `k`-in-a-Row on the Infinite Grid `ℤ²`

This module formalizes the infinite-board **Maker–Breaker `k`-in-a-row** positional game
on `ℤ²` using `GameTheory.MakerBreaker`:
- Maker and Breaker alternate claiming previously unclaimed lattice points `(x, y) ∈ ℤ²`.
- Maker wins by claiming `k` consecutive cells horizontally, vertically, or diagonally.
- Breaker wins by preventing Maker from ever completing a `k`-line.

## Known Thresholds & Open Research Frontier
- `k ≤ 5`: Maker wins (`k = 5` via Allis et al. 1994 on a `15 × 15` sub-board).
- **`k = 6, 7`: OPEN PROBLEMS** (widely conjectured to be Breaker wins).
- `k = 8`: Breaker wins via Zetters' / Brouwer's 12-cell Z-tiling (1980; no pairing strategy exists).
- `k ≥ 9`: Breaker wins via Hales–Jewett's explicit pairing strategy (1963; directly compatible
  with `GameTheory.breaker_wins_of_pairing`).

## Kernel-Verified Sanity Checks
- `maker_wins_1_in_a_row`: Maker wins 1-in-a-row on move 1 at `(0, 0)`.
- `maker_wins_2_in_a_row`: Maker wins 2-in-a-row in 2 moves (`(0, 0)` then `(1, 0)` or `(0, 1)`).
-/

import GameTheory.MakerBreaker

namespace Games.KInARow

open GameTheory

/-- A cell on the infinite square lattice `ℤ²`. -/
abbrev Cell := Int × Int

/-- The four line directions on `ℤ²` (horizontal, vertical, and two diagonals). -/
inductive Dir where
  | horiz
  | vert
  | diagUp
  | diagDown
  deriving DecidableEq, Repr

def Dir.dx : Dir → Int
  | .horiz => 1
  | .vert => 0
  | .diagUp => 1
  | .diagDown => 1

def Dir.dy : Dir → Int
  | .horiz => 0
  | .vert => 1
  | .diagUp => 1
  | .diagDown => -1

/-- The `k` consecutive cells starting at `(x, y)` in direction `d`. -/
def lineCells (k : Nat) (x y : Int) (d : Dir) : List Cell :=
  (List.range k).map (fun i => (x + Int.ofNat i * d.dx, y + Int.ofNat i * d.dy))

/-- The infinite hypergraph of all `k`-in-a-row winning lines on `ℤ²`. -/
def kInARowHypergraph (k : Nat) : Hypergraph Cell where
  Edge := Int × Int × Dir
  vertices := fun (x, y, d) => lineCells k x y d

/-! ### Kernel-Verified Small Cases (`k = 1` and `k = 2`) -/

/-- Maker wins 1-in-a-row on `ℤ²` immediately by claiming `(0, 0)`. -/
theorem maker_wins_1_in_a_row : MakerWins (kInARowHypergraph 1) := by
  refine MakerWinsFrom.immediate (0, 0) (by simp [IsClaimed]) ?_
  refine ⟨(0, 0, .horiz), ?_⟩
  intro v hv
  have hv0 : v = (0, 0) := by simpa [kInARowHypergraph, lineCells, Dir.dx, Dir.dy] using hv
  subst hv0
  exact List.mem_cons_self

/-- Maker wins 2-in-a-row on `ℤ²`: play `(0, 0)`, then complete `[(0, 0), (1, 0)]` or
`[(0, 0), (0, 1)]` depending on Breaker's reply. -/
theorem maker_wins_2_in_a_row : MakerWins (kInARowHypergraph 2) := by
  refine MakerWinsFrom.step (0, 0) (by simp [IsClaimed]) ⟨(1, 0), by simp [IsClaimed]⟩ ?_
  intro w _
  by_cases hw : w = (1, 0)
  · subst hw
    refine MakerWinsFrom.immediate (0, 1) (by simp [IsClaimed]) ?_
    refine ⟨(0, 0, .vert), ?_⟩
    intro v hv
    have hv' : v = (0, 0) ∨ v = (0, 1) := by
      simpa [kInARowHypergraph, lineCells, Dir.dx, Dir.dy, List.range_succ] using hv
    rcases hv' with rfl | rfl <;> simp
  · refine MakerWinsFrom.immediate (1, 0) (by simp [IsClaimed, Ne.symm hw]) ?_
    refine ⟨(0, 0, .horiz), ?_⟩
    intro v hv
    have hv' : v = (0, 0) ∨ v = (1, 0) := by
      simpa [kInARowHypergraph, lineCells, Dir.dx, Dir.dy, List.range_succ] using hv
    rcases hv' with rfl | rfl <;> simp

end Games.KInARow
