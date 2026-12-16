/-
# Bachet's subtraction game

Following the position classification in `SubtractionGame/Mod4`, play to a
multiple of `m + 1`. The gap between successive multiples exceeds every legal
move. From any other pile the remainder is a legal move to a multiple.
-/

import Problems.SubtractionGame.Bachet

namespace Solutions.SubtractionGame.Bachet

open GameTheory Games.SubtractionGame

variable {m n₀ n : Nat} {t : Player}

/-- A move removes a positive number of stones bounded by both the limit and the pile. -/
theorem mem_moves {q : Pos} :
    q ∈ (game (List.range' 1 m) n₀).moves (n, t) ↔
      ∃ k, 0 < k ∧ k ≤ m ∧ k ≤ n ∧ q = (n - k, t.other) := by
  change q ∈ moves (List.range' 1 m) (n, t) ↔ _
  rw [moves, List.mem_filterMap]
  simp only [List.mem_range'_1]
  constructor
  · rintro ⟨k, hk, hq⟩
    split at hq
    · cases hq
      exact ⟨k, by omega, by omega, by omega, rfl⟩
    · contradiction
  · rintro ⟨k, hk, hm, hn, rfl⟩
    exact ⟨k, by omega, by rw [ite_eq_left ⟨hk, hn⟩]⟩

/-- Classify every position, independently of the starting pile and whose turn it is. -/
theorem classify (n : Nat) (t : Player) :
    (n % (m + 1) = 0 → (game (List.range' 1 m) n₀).Wins t.other (n, t)) ∧
    (n % (m + 1) ≠ 0 → (game (List.range' 1 m) n₀).Wins t (n, t)) := by
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    constructor
    · intro h
      by_cases empty : (game (List.range' 1 m) n₀).moves (n, t) = []
      · cases t
        · exact .terminal (r := -1) (ite_eq_left empty) (by simp [Player.other, Player.winGoal])
        · exact .terminal (r := 1) (ite_eq_left empty) (by simp [Player.other, Player.winGoal])
      refine .opponent (ite_eq_right empty) ?_ empty ?_
      · change t ≠ t.other
        cases t <;> decide
      intro q hq
      obtain ⟨k, hk, hkm, hkn, rfl⟩ := mem_moves.mp hq
      apply (ih (n - k) (by omega) t.other).2
      intro h'
      -- If both piles were multiples, the move itself would be a multiple.
      have hd := Nat.dvd_sub (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_of_mod_eq_zero h')
      rw [Nat.sub_sub_self hkn] at hd
      exact Nat.not_lt_of_ge (Nat.le_of_dvd hk hd) (Nat.lt_succ_of_le hkm)
    · intro h
      let k := n % (m + 1)
      have hk : 0 < k := Nat.pos_of_ne_zero h
      have hkn : k ≤ n := Nat.mod_le n _
      have move : (n - k, t.other) ∈ (game (List.range' 1 m) n₀).moves (n, t) :=
        mem_moves.mpr ⟨k, hk, Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos m)), hkn, rfl⟩
      refine .choose (ite_eq_right (List.ne_nil_of_mem move)) rfl move ?_
      have hd : m + 1 ∣ n - k :=
        ⟨n / (m + 1), Nat.sub_eq_of_eq_add' (Nat.mod_add_div n (m + 1)).symm⟩
      have win := (ih (n - k) (by omega) t.other).1 (Nat.mod_eq_zero_of_dvd hd)
      rwa [Player.other_other] at win

theorem proof : Problems.SubtractionGame.Bachet.statement := by
  intro m n _
  have h := classify (m := m) (n₀ := n) n .first
  exact ⟨fun h₂ => Classical.byContradiction fun hn => Game.Wins.not_both (h.2 hn) h₂, h.1⟩

end Solutions.SubtractionGame.Bachet
