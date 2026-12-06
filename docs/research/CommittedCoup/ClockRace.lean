module

import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! # Pillar 3: the clock of Coup is a tempo race

Two players alternate. Each has coins and influence (cards). A player's economic move gains
`1` (Income) or `a + 1` (their best action: Tax, Foreign Aid, or Income itself), a Coup costs
`7` and removes one of the other player's cards, and a player holding `10` or more coins cannot
take an economic move (the forced Coup). The player who removes the other's last card wins.

When every card is public (so every claim is correctly challenged), the winner is decided
by a count of turns. A player who needs `j` more Coups from `c` coins at income `r` needs
`turns r c j = ⌈(7 j - c) / r⌉ + j` turns, `⌈·⌉` truncated at `0`: the coins needed for
`j` Coups, divided by income, plus the `j` turns spent on the Coups. The mover wins exactly
when this does not exceed the other player's count. No search is involved: the clock is
the only thing that matters.

`win_iff` holds for every income pair `r, s ∈ {1, 2, 3}` and every coin count that can arise.
Its consequence for the staircase: for a fixed `c` the set of winning `o` is an initial
segment whose steps have the width of the other player's income. -/

namespace CommittedCoup.ClockRace

/-- Turns needed to remove `j` cards from `c` coins at income `r`. -/
def turns (r c j : ℕ) : ℕ := if j = 0 then 0 else (7 * j - c + r - 1) / r + j

/-- The mover (`c` coins, `i` cards, best action gaining `a + 1`, `na` wasted moves left) wins
against the other (`o` coins, `j` cards, best action gaining `b + 1`, `nb` wasted moves left)
in the public-card game. A wasted move changes nothing (an Exchange, a blocked action); each
player has `N` (at most 20) of them between card losses, which is the anti-repetition rule R1 of
`CoupTermination.lean`. -/
def win (N : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | a, b, c, o, i, j, na, nb =>
    if j = 0 then true
    else if i = 0 then false
    else
      (if c < 10 then
        !(win N b a o (c + (a + 1)) j i nb na) || !(win N b a o (c + 1) j i nb na) ||
          (if 0 < na then !(win N b a o c j i nb (na - 1)) else false)
       else false) ||
      (if 7 ≤ c then !(win N b a o (c - 7) (j - 1) i (min N 20) (min N 20)) else false)
termination_by a b c o i j na nb => 10000 * (i + j) + 100 * (na + nb) + (30 - c) + (30 - o)
decreasing_by all_goals omega

theorem turns_zero (r c : ℕ) : turns r c 0 = 0 := by simp [turns]

theorem turns_pos {r c j : ℕ} (hj : j ≠ 0) : 1 ≤ turns r c j := by
  unfold turns
  simp only [hj, ite_false]
  exact Nat.le_trans (Nat.pos_of_ne_zero hj) (Nat.le_add_left _ _)

/-- Income or the best action lowers the count by at most `1`. -/
theorem turns_gain_ge (a c j g : ℕ) (ha : a ≤ 2) (hg : g = 1 ∨ g = a + 1) (hj : j ≠ 0) :
    turns (a + 1) c j ≤ turns (a + 1) (c + g) j + 1 := by
  unfold turns
  simp only [hj, ite_false]
  interval_cases a <;> rcases hg with rfl | rfl <;> omega

/-- The best action lowers the count by exactly `1` while Coups are still needed. -/
theorem turns_best (a c j : ℕ) (ha : a ≤ 2) (hj : j ≠ 0) (hc : c < 7 * j) :
    turns (a + 1) (c + (a + 1)) j + 1 = turns (a + 1) c j := by
  unfold turns
  simp only [hj, ite_false]
  interval_cases a <;> omega

/-- A Coup lowers the count by exactly `1`. -/
theorem turns_coup (a c j : ℕ) (ha : a ≤ 2) (hj : j ≠ 0) (hc : 7 ≤ c) :
    turns (a + 1) (c - 7) (j - 1) + 1 = turns (a + 1) c j := by
  unfold turns
  by_cases h1 : j - 1 = 0
  · simp only [hj, h1, ite_true, ite_false]
    interval_cases a <;> omega
  · simp only [hj, h1, ite_false]
    interval_cases a <;> omega

/-- The mover wins exactly when their turn count does not exceed the other player's, whatever
the waste budgets: a wasted move never helps, since it gives the other player a free turn. -/
theorem win_iff (N : ℕ) (hN : N ≤ 20) : ∀ n a b c o i j na nb : ℕ,
    10000 * (i + j) + 100 * (na + nb) + (30 - c) + (30 - o) = n →
    a ≤ 2 → b ≤ 2 → c ≤ 12 → o ≤ 12 →
    (win N a b c o i j na nb = true ↔ turns (a + 1) c j ≤ turns (b + 1) o i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c o i j na nb hn ha hb hc ho
    rw [win]
    by_cases hj : j = 0
    · simp [hj, turns_zero]
    by_cases hi : i = 0
    · have := turns_pos (r := a + 1) (c := c) hj
      simp [hj, hi, turns_zero]; omega
    simp only [hj, hi, ite_false]
    have hT := turns_pos (r := a + 1) (c := c) hj
    have g1 : c < 10 → (win N b a o (c + (a + 1)) j i nb na = true ↔
        turns (b + 1) o i ≤ turns (a + 1) (c + (a + 1)) j) := fun h =>
      ih _ (by omega) b a o (c + (a + 1)) j i nb na rfl hb ha ho (by omega)
    have g2 : c < 10 → (win N b a o (c + 1) j i nb na = true ↔
        turns (b + 1) o i ≤ turns (a + 1) (c + 1) j) := fun h =>
      ih _ (by omega) b a o (c + 1) j i nb na rfl hb ha ho (by omega)
    have g3 : 7 ≤ c → (win N b a o (c - 7) (j - 1) i (min N 20) (min N 20) = true ↔
        turns (b + 1) o i ≤ turns (a + 1) (c - 7) (j - 1)) := fun h =>
      ih _ (by omega) b a o (c - 7) (j - 1) i (min N 20) (min N 20) rfl hb ha ho (by omega)
    have g4 : 0 < na → (win N b a o c j i nb (na - 1) = true ↔
        turns (b + 1) o i ≤ turns (a + 1) c j) := fun h =>
      ih _ (by omega) b a o c j i nb (na - 1) rfl hb ha ho hc
    have l1 := turns_gain_ge a c j (a + 1) ha (Or.inr rfl) hj
    have l2 := turns_gain_ge a c j 1 ha (Or.inl rfl) hj
    have l3 : 7 ≤ c → turns (a + 1) (c - 7) (j - 1) + 1 = turns (a + 1) c j := fun h =>
      turns_coup a c j ha hj h
    have l4 : c < 7 * j → turns (a + 1) (c + (a + 1)) j + 1 = turns (a + 1) c j := fun h =>
      turns_best a c j ha hj h
    by_cases h10 : c < 10
    · have e1 := g1 h10
      have e2 := g2 h10
      by_cases hna : 0 < na
      · have e4 := g4 hna
        by_cases h7 : 7 ≤ c
        · have e3 := g3 h7
          have f3 := l3 h7
          simp only [h10, h7, hna, ite_true, Bool.or_eq_true, Bool.not_eq_true',
            ← Bool.not_eq_true, e1, e2, e3, e4]
          by_cases hcj : c < 7 * j
          · have f4 := l4 hcj; omega
          · omega
        · have hcj : c < 7 * j := by omega
          have f4 := l4 hcj
          simp only [h10, h7, hna, ite_true, ite_false, Bool.or_false, Bool.or_eq_true,
            Bool.not_eq_true', ← Bool.not_eq_true, e1, e2, e4]
          omega
      · by_cases h7 : 7 ≤ c
        · have e3 := g3 h7
          have f3 := l3 h7
          simp only [h10, h7, hna, ite_true, ite_false, Bool.or_false, Bool.or_eq_true,
            Bool.not_eq_true', ← Bool.not_eq_true, e1, e2, e3]
          by_cases hcj : c < 7 * j
          · have f4 := l4 hcj; omega
          · omega
        · have hcj : c < 7 * j := by omega
          have f4 := l4 hcj
          simp only [h10, h7, hna, ite_true, ite_false, Bool.or_false, Bool.or_eq_true,
            Bool.not_eq_true', ← Bool.not_eq_true, e1, e2]
          omega
    · have h7 : 7 ≤ c := by omega
      have e3 := g3 h7
      have f3 := l3 h7
      simp only [h10, h7, ite_true, ite_false, Bool.false_or, Bool.not_eq_true',
        ← Bool.not_eq_true, e3]
      omega

/-! ## The staircase

With both players holding two cards and the same income `r`, the mover wins from `(c, o)`
exactly when `⌈(14 - c) / r⌉ ≤ ⌈(14 - o) / r⌉`, which is a staircase in `(c, o)`: the boundary
`o ≤ f(c)` rises by `r` every `r` coins. For `r = 3` (both players hold a Duke) it is
`o ≤ 3 ⌊(c + 1) / 3⌋ + 1`, a floor function of the coin count, with a jump of 3 every 3 coins. -/

/-- The symmetric two-card Duke race: the winning set is the staircase `o ≤ 3 ⌊(c+1)/3⌋ + 1`
(for `c, o ≤ 10`, where the cap does not bind). -/
theorem duke_staircase (N na nb c o : ℕ) (hN : N ≤ 20) (hc : c ≤ 10) (ho : o ≤ 10) :
    win N 2 2 c o 2 2 na nb = true ↔ o ≤ min 10 (3 * ((c + 1) / 3) + 1) := by
  rw [win_iff N hN _ 2 2 c o 2 2 na nb rfl (by omega) (by omega) (by omega) (by omega)]
  unfold turns
  simp only [show (2 : ℕ) ≠ 0 by omega, ite_false]
  omega

/-- One card each: the first to reach 7 coins and Coup wins: `⌈(7 - c)/3⌉ ≤ ⌈(7 - o)/3⌉`. -/
theorem duke_one_card (N na nb c o : ℕ) (hN : N ≤ 20) (hc : c ≤ 10) (ho : o ≤ 10) :
    win N 2 2 c o 1 1 na nb = true ↔ (7 - o + 2) / 3 ≥ (7 - c + 2) / 3 := by
  rw [win_iff N hN _ 2 2 c o 1 1 na nb rfl (by omega) (by omega) (by omega) (by omega)]
  unfold turns
  simp only [show (1 : ℕ) ≠ 0 by omega, ite_false]
  omega

/-- A card is worth tempo: with two cards against one and equal coins the mover always wins. -/
theorem two_cards_beat_one_when_equal (N na nb c : ℕ) (hN : N ≤ 20) (hc : c ≤ 10) :
    win N 2 2 c c 2 1 na nb = true := by
  rw [win_iff N hN _ 2 2 c c 2 1 na nb rfl (by omega) (by omega) (by omega) (by omega)]
  unfold turns
  simp only [show (2 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 0 by omega, ite_false]
  omega

/-! ## The phases: a period-3 tempo quantum

A Tax gains 2 coins more than an Income, but coins matter only in whole turns. With
`x = 7j - c` coins still needed, the extra two coins save exactly one turn unless
`x ≡ 1 (mod 3)`, when they save none. So the value of the Duke's Tax over Income alternates
with the coin count with period 3, instead of changing at a few thresholds. -/

/-- Tax (rate 3) against Income: the turns saved are `1` unless `7 j - c ≡ 1 (mod 3)`. -/
theorem tax_quantum (c j : ℕ) (hj : j ≠ 0) (hc : c < 7 * j) :
    turns 3 (c + 1) j = turns 3 (c + 3) j + (if (7 * j - c) % 3 = 1 then 0 else 1) := by
  unfold turns
  simp only [hj, ite_false]
  split_ifs with h <;> omega

/-- Over a full period of three coin counts, the Tax's advantage appears in exactly two. -/
theorem tax_quantum_count (c j : ℕ) (hj : j ≠ 0) (hc : c + 2 < 7 * j) :
    ((if (7 * j - c) % 3 = 1 then 0 else 1) + (if (7 * j - (c + 1)) % 3 = 1 then 0 else 1) +
      (if (7 * j - (c + 2)) % 3 = 1 then 0 else 1)) = 2 := by
  split_ifs <;> omega

/-- The turns a Tax saves over an Income. -/
def tempoGain (c j : ℕ) : ℕ := turns 3 (c + 1) j - turns 3 (c + 3) j

/-- The tempo gain is `0` or `1`, by the coin residue (`tax_quantum`). -/
theorem tempoGain_eq (c j : ℕ) (hj : j ≠ 0) (hc : c < 7 * j) :
    tempoGain c j = if (7 * j - c) % 3 = 1 then 0 else 1 := by
  have := tax_quantum c j hj hc
  unfold tempoGain
  split_ifs at this ⊢ <;> omega

/-- The turns a card is worth to the player who needs to remove it: the second of two cards
costs three turns, four when the owner's coin count is `1 (mod 3)`. Rate 3, for `o ≤ 9`. -/
theorem card_quantum (o : ℕ) (ho : o ≤ 9) :
    turns 3 o 2 = turns 3 o 1 + 3 + (if o % 3 = 1 then 1 else 0) := by
  unfold turns
  simp only [show (2 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 0 by omega, ite_false]
  split_ifs <;> omega

end CommittedCoup.ClockRace
