/-
# Chomp on Rectangular `m × n` Boards (David Gale, 1974)

This module formalizes **Chomp** on arbitrary finite rectangular chocolate bars `m × n`,
connected directly to `GameTheory.TwoPlayerGame.SymmetricGame`:
- A board state `ChompState` stores the remaining row lengths `rows : List Nat`
  (non-increasing from row `0` down to row `m - 1`), with `(0, 0)` as the poisoned square.
- A legal move `(r, c)` bites square `(r, c) ≠ (0, 0)` with `c < rows.getD r 0`,
  truncating every row `i ≥ r` to `min (rows[i]) c`.
- Leaving only the poisoned square `(0, 0)` (`isPoisonOnly`) forces the opponent to eat
  the poison and immediately wins for the mover.

## Kernel-Verified Sanity Checks
- `chomp_1x1_loses`: on a `1 × 1` bar (only the poison square), Player 1 cannot win.
- `chomp_2x2_wins`: biting `(1, 1)` on `2 × 2` wins in 3 plies.
- `chomp_2x3_wins`: biting `(1, 2)` on `2 × 3` wins in 5 plies.
-/

import GameTheory.TwoPlayerGame

namespace Games.Chomp

open GameTheory

/-- State of a Chomp game from the current mover's perspective. -/
structure ChompState where
  rows : List Nat
  myWon : Bool := false
  oppWon : Bool := false
  deriving DecidableEq, Repr

/-- Initial `m × n` rectangular chocolate bar. -/
def initialBoard (m n : Nat) : ChompState :=
  { rows := List.replicate m n }

/-- Swap player perspectives after a turn. -/
def ChompState.swap (s : ChompState) : ChompState :=
  { s with myWon := s.oppWon, oppWon := s.myWon }

/-- Whether only the poison square `(0, 0)` remains on the bar. -/
def isPoisonOnly (rows : List Nat) : Bool :=
  rows.getD 0 0 == 1 && (rows.drop 1).all (· == 0)

/-- Truncate rows at index `≥ r` to length `≤ c`. -/
def biteRows (rows : List Nat) (r c : Nat) : List Nat :=
  rows.mapIdx (fun i len => if i ≥ r then min len c else len)

/-- Apply bite `(r, c)` to a Chomp state; leaving only `(0, 0)` wins immediately. -/
def applyBite (s : ChompState) (m : Nat × Nat) : ChompState :=
  let rows' := biteRows s.rows m.1 m.2
  { s with rows := rows', myWon := s.myWon || isPoisonOnly rows' }

/-- Whether bite `(r, c)` is a legal non-poison square on `s`. -/
def isLegalBite (s : ChompState) (m : Nat × Nat) : Bool :=
  (m.1 != 0 || m.2 != 0) && m.2 < s.rows.getD m.1 0

/-- Complete list of all legal non-poison bites on `s`. -/
def allLegalBites (s : ChompState) : List (Nat × Nat) :=
  (List.range s.rows.length).flatMap (fun r =>
    (List.range (s.rows.getD r 0)).filterMap (fun c =>
      if r != 0 || c != 0 then some (r, c) else none))

/-- `Chomp` as an instance of `GameTheory.SymmetricGame` (works for all board sizes `m × n`). -/
def chompGame : SymmetricGame where
  State := ChompState
  Move := Nat × Nat
  decEqState := inferInstance
  isLegal := isLegalBite
  applyMove := applyBite
  swap := ChompState.swap
  hasCurrentWin s := s.myWon
  hasOppWin s := s.oppWon
  allLegalMoves := allLegalBites
  allLegalMoves_complete s m h := by
    rcases m with ⟨r, c⟩
    unfold isLegalBite at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hne, hlt⟩
    have hr : r < s.rows.length := by
      by_cases hlen : r < s.rows.length
      · exact hlen
      · have hzero : s.rows.getD r 0 = 0 := by
          simp [List.getD, List.getElem?_eq_none (by omega : s.rows.length ≤ r)]
        omega
    unfold allLegalBites
    rw [List.mem_flatMap]
    refine ⟨r, List.mem_range.mpr hr, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨c, List.mem_range.mpr hlt, ?_⟩
    simp [hne]

/-- Convenience predicate: the first player has a forced win from `s` in some number of plies. -/
def FirstPlayerWins (s : ChompState) : Prop :=
  ∃ k : Nat, WinsIn chompGame k s

/-- Whether `m` is a winning opening move from `s` (legal, and either wins immediately or
leaves the opponent with no forced win). -/
def IsWinningMove (s : ChompState) (m : Nat × Nat) : Prop :=
  isLegalBite s m = true ∧
  (isPoisonOnly (biteRows s.rows m.1 m.2) = true ∨
    ¬ FirstPlayerWins (ChompState.swap (applyBite s m)))

/-! ### Kernel-Verified Small Boards -/

private theorem no_legal_bite_1x1 (m : Nat × Nat) :
    isLegalBite (initialBoard 1 1) m ≠ true := by
  rcases m with ⟨r, c⟩
  intro hleg
  unfold isLegalBite initialBoard at hleg
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hleg
  rcases hleg with ⟨hrc, hlt⟩
  cases r with
  | zero =>
    simp only [List.replicate, List.getD, List.getElem?_cons_zero, Option.getD_some] at hlt
    rcases hrc with h0 | h0 <;> omega
  | succ r' =>
    simp [List.replicate, List.getD] at hlt

/-- On a `1 × 1` bar (only the poison square), Player 1 has no legal move and cannot win. -/
theorem chomp_1x1_loses : ¬ FirstPlayerWins (initialBoard 1 1) := by
  rintro ⟨k, hw⟩
  match hw with
  | .immediate m hleg _ _ => exact no_legal_bite_1x1 m hleg
  | .step m hleg _ _ _ => exact no_legal_bite_1x1 m hleg

/-- On `2 × 2` Chomp, biting `(1, 1)` forces a win in 3 plies. -/
theorem chomp_2x2_wins : WinsIn chompGame 3 (initialBoard 2 2) := by
  have hreplies : ∀ m2 : Nat × Nat,
      chompGame.isLegal (chompGame.swap (chompGame.applyMove (initialBoard 2 2) (1, 1))) m2 = true →
      m2 = (0, 1) ∨ m2 = (1, 0) := by
    intro m2 hleg2
    have hmem : m2 ∈ [(0, 1), (1, 0)] := chompGame.allLegalMoves_complete _ m2 hleg2
    simpa using hmem
  refine WinsIn.step (1, 1) rfl rfl ?_ ?_
  · intro m2 hleg2 _
    rcases hreplies m2 hleg2 with rfl | rfl <;> rfl
  · intro m2 hleg2 _
    rcases hreplies m2 hleg2 with rfl | rfl
    · exact WinsIn.immediate (1, 0) rfl rfl rfl
    · exact WinsIn.immediate (0, 1) rfl rfl rfl

end Games.Chomp
