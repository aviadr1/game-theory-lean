module

import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! # Pillar 3: two rules that remove endless play from Coup

Endless play comes from moves that change nothing or can be undone. An Exchange, a blocked
Foreign Aid or steal, and a failed assassination change no card and no (or few) coins; two
Captains can steal the same coins back and forth. This file models the economy of Coup with those
moves and proves that two rules end every play, whatever the cards say:

* **R1 (waste budget).** Between card losses each player has `N` wasted moves (any move that
  changes no card and does not add coins). A card loss restores the budget.
* **R2 (no steal-back).** A player cannot Steal on the turn right after being stolen from.

A state `⟨x, y, i, j, nx, ny, banned⟩` is the mover's and the other player's coins, cards and
remaining waste budget, and whether the mover is `banned` from Stealing. After a move the other
player is the mover. `play_bound`: every play from `s` has at most `2 M(s) + 1` plies, where
`M(s) = 10000 (i + j) + 100 (nx + ny) + (30 - x) + (30 - y)`. The measure counts cards first,
then the waste still allowed, then the coins still to gain; every move except a Steal lowers it
and a Steal never raises it, and R2 forbids two Steals in a row. -/

namespace CommittedCoup.Termination

structure S where
  x : ℕ
  y : ℕ
  i : ℕ
  j : ℕ
  nx : ℕ
  ny : ℕ
  banned : Bool

/-- Coins stay within the range the Coup cap allows. -/
def Valid (s : S) : Prop := s.x ≤ 12 ∧ s.y ≤ 12

/-- The measure: cards, then waste budget, then coins still to gain. -/
def M (s : S) : ℕ := 10000 * (s.i + s.j) + 100 * (s.nx + s.ny) + (30 - s.x) + (30 - s.y)

/-- One legal move for the mover. `N` is the waste budget restored by a card loss. -/
def Step (N : ℕ) (s t : S) : Prop :=
  s.i ≠ 0 ∧ s.j ≠ 0 ∧
  ((∃ g, 1 ≤ g ∧ g ≤ 3 ∧ s.x < 10 ∧                       -- Income, Foreign Aid, Tax
      t = ⟨s.y, s.x + g, s.j, s.i, s.ny, s.nx, false⟩) ∨
   (∃ k, 1 ≤ k ∧ k ≤ 2 ∧ k ≤ s.y ∧ s.x < 10 ∧ s.banned = false ∧   -- Steal (R2)
      t = ⟨s.y - k, s.x + k, s.j, s.i, s.ny, s.nx, true⟩) ∨
   (∃ w, (w = 0 ∨ w = 3) ∧ w ≤ s.x ∧ 0 < s.nx ∧ s.x < 10 ∧          -- wasted move (R1)
      t = ⟨s.y, s.x - w, s.j, s.i, s.ny, s.nx - 1, false⟩) ∨
   (∃ p, (p = 3 ∨ p = 7) ∧ p ≤ s.x ∧                                -- assassinate or Coup
      t = ⟨s.y, s.x - p, s.j - 1, s.i, N, N, false⟩))

theorem step_valid {N : ℕ} {s t : S} (hv : Valid s) (h : Step N s t) : Valid t := by
  obtain ⟨hi, hj, h⟩ := h
  unfold Valid at *
  rcases h with ⟨g, _, _, _, rfl⟩ | ⟨k, _, _, _, _, _, rfl⟩ | ⟨w, _, _, _, _, rfl⟩ | ⟨p, _, _, rfl⟩ <;>
    simp <;> omega

/-- Every move lowers `M`, except a Steal, which leaves it unchanged. -/
theorem step_measure {N : ℕ} (hN : N ≤ 20) {s t : S} (hv : Valid s) (h : Step N s t) :
    M t < M s ∨ (M t = M s ∧ t.banned = true) := by
  obtain ⟨hi, hj, h⟩ := h
  unfold Valid at hv
  unfold M
  rcases h with ⟨g, _, _, _, rfl⟩ | ⟨k, _, _, _, _, _, rfl⟩ | ⟨w, _, _, _, _, rfl⟩ | ⟨p, hp, _, rfl⟩
  · left; simp; omega
  · right; simp; omega
  · left; simp; omega
  · left; rcases hp with rfl | rfl <;> simp <;> omega

/-- A play of `n` plies from `s`. -/
def Play (N : ℕ) : ℕ → S → Prop
  | 0, _ => True
  | n + 1, s => ∃ t, Step N s t ∧ Play N n t

/-- Under R1 and R2 every play is finite, with an explicit bound. -/
theorem play_bound {N : ℕ} (hN : N ≤ 20) :
    ∀ n (s : S), Valid s → Play N n s → n ≤ 2 * M s + (if s.banned then 0 else 1) := by
  intro n
  induction n with
  | zero => intro s _ _; omega
  | succ n ih =>
    intro s hv hp
    obtain ⟨t, hst, hpt⟩ := hp
    have hb := ih t (step_valid hv hst) hpt
    have hm := step_measure hN hv hst
    -- a Steal is only legal when the mover is not banned
    have hban : t.banned = true → s.banned = false := by
      intro ht
      obtain ⟨_, _, h⟩ := hst
      rcases h with ⟨g, _, _, _, rfl⟩ | ⟨k, _, _, _, _, hbn, rfl⟩ | ⟨w, _, _, _, _, rfl⟩ | ⟨p, _, _, rfl⟩
      · simp at ht
      · exact hbn
      · simp at ht
      · simp at ht
    rcases hm with hm | ⟨hm, ht⟩
    · cases hs : s.banned <;> cases ht' : t.banned <;> simp [hs, ht'] at hb ⊢ <;> omega
    · have := hban ht
      simp [this, ht] at hb ⊢
      omega

end CommittedCoup.Termination
