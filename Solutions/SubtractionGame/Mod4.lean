/-
# Solution to `SubtractionGame/Mod4` — a worked example

Proves `Problems.SubtractionGame.Mod4.statement`: in the `{1, 2, 3}` subtraction
game the second player wins exactly when the pile size is a multiple of 4.

The idea every Nim-like proof uses: classify positions into *P-positions*
(previous player wins) and *N-positions* (next player wins), then check
1. from a P-position every move leads to an N-position, and
2. from an N-position some move leads to a P-position.
Here P-positions are the multiples of 4, and the winning move from `n` is to
take `n % 4` stones.

Read this file side by side with `GameTheory/Forcing.lean`.
-/

import Problems.SubtractionGame.Mod4

namespace Solutions.SubtractionGame.Mod4

open GameTheory Games.SubtractionGame

/-- The game started from `n₀` stones. Its rules do not depend on `n₀`, so all the
lemmas below are about arbitrary positions `(n, t)` and hold for every `n₀`. -/
abbrev G (n₀ : Nat) : Game := game [1, 2, 3] n₀

variable {n₀ : Nat}

/-- Successors of `(n, t)`: piles `n - k` for `k ∈ {1,2,3}`, `k ≤ n`, other player to move. -/
theorem mem_moves {n : Nat} {t : Player} {q : Pos} :
    q ∈ (G n₀).moves (n, t) ↔ ∃ k, (k = 1 ∨ k = 2 ∨ k = 3) ∧ k ≤ n ∧ q = (n - k, t.other) := by
  show q ∈ moves [1, 2, 3] (n, t) ↔ _
  rw [moves, List.mem_filterMap]
  constructor
  · rintro ⟨k, hk, hsome⟩
    split at hsome
    · cases hsome
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      exact ⟨k, hk, by omega, rfl⟩
    · cases hsome
  · rintro ⟨k, hk, hle, rfl⟩
    refine ⟨k, by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hk, ?_⟩
    split
    · rfl
    · omega

theorem moves_eq_nil {n : Nat} {t : Player} : (G n₀).moves (n, t) = [] ↔ n = 0 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have : ((n - 1, t.other) : Pos) ∈ (G n₀).moves (n, t) := mem_moves.mpr ⟨1, by omega, by omega, rfl⟩
    rw [h] at this; cases this
  · rintro rfl; rfl

theorem result_eq {n : Nat} {t : Player} :
    (G n₀).result (n, t) = if n = 0 then some (match t with | .first => -1 | .second => 1) else none := by
  show (if (G n₀).moves (n, t) = [] then _ else _) = _
  by_cases h : n = 0
  · subst h; rfl
  · simp only [mt moves_eq_nil.mp h, h, ↓reduceIte]

/-- The heart of the proof, by strong induction on the pile size. -/
theorem key : ∀ (n : Nat) (t : Player),
    (n % 4 = 0 → (G n₀).Wins t.other (n, t)) ∧ (n % 4 ≠ 0 → (G n₀).Wins t (n, t))
  | n, t => by
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · -- P-position: the mover loses.
      by_cases hn : n = 0
      · subst hn
        refine .terminal (r := match t with | .first => -1 | .second => 1) ?_ ?_
        · rw [result_eq]; rfl
        · cases t <;> simp [Player.other, Player.winGoal]
      · refine .opponent ?_ ?_ ?_ ?_
        · simp only [result_eq, hn, ↓reduceIte]
        · cases t <;> simp [G, game, Game.normalPlay, Player.other]
        · exact mt moves_eq_nil.mp hn
        · intro q hq
          obtain ⟨k, hk, hle, rfl⟩ := mem_moves.mp hq
          have := (key (n - k) t.other).2 (by omega)
          exact this
    · -- N-position: take `n % 4` stones.
      have hn : n ≠ 0 := by omega
      refine .choose (t := (n - n % 4, t.other)) ?_ rfl ?_ ?_
      · simp only [result_eq, hn, ↓reduceIte]
      · exact mem_moves.mpr ⟨n % 4, by omega, Nat.mod_le n 4, rfl⟩
      · have := (key (n - n % 4) t.other).1 (by omega)
        rw [Player.other_other] at this
        exact this
  termination_by n => n
  decreasing_by all_goals omega

theorem proof : Problems.SubtractionGame.Mod4.statement := by
  intro n
  constructor
  · intro h2
    apply Classical.byContradiction
    intro hn
    exact Game.Wins.not_both ((key (n₀ := n) n .first).2 hn) h2
  · intro h0
    exact (key (n₀ := n) n .first).1 h0

end Solutions.SubtractionGame.Mod4
