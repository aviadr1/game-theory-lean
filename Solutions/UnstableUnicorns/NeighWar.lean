/-
# Solution to `UnstableUnicorns/NeighWar`

Who wins a Neigh war? Track the player who must answer. With `a` Neighs for the
card's owner and `b` for the opponent:

* if the **opponent** must answer, the owner wins iff `b ≤ a`;
* if the **owner** must answer, the owner wins iff `b < a`.

Each claim follows from the other one with one fewer Neigh on the table, so we prove
all four directions together by induction on `a + b`. The winning strategy is the
obvious one: when you are losing the exchange, Neigh if you still can.
-/

import Problems.UnstableUnicorns.NeighWar

namespace Solutions.UnstableUnicorns.NeighWar

open GameTheory Games.UnstableUnicorns

variable {a₀ b₀ : Nat}

/-- The rules don't depend on the starting hands, so we reason about positions of a
fixed game `neighWar a₀ b₀`. -/
abbrev G (a₀ b₀ : Nat) : Game := neighWar a₀ b₀

theorem live (a b : Nat) (t : Player) : (G a₀ b₀).result ⟨a, b, 0, 0, t, none⟩ = none := rfl

theorem owner_wins_pass_by_opponent (a b : Nat) :
    (G a₀ b₀).Wins .first ⟨a, b, 0, 0, .second, some true⟩ :=
  .terminal (r := 1) rfl (by simp [Player.winGoal])

theorem opponent_wins_pass_by_owner (a b : Nat) :
    (G a₀ b₀).Wins .second ⟨a, b, 0, 0, .first, some false⟩ :=
  .terminal (r := -1) rfl (by simp [Player.winGoal])

/-- The moves of a live position without Super Neighs: pass, or Neigh if the
responder still holds one. -/
theorem mem_moves {s : NeighPos} (h : s.over = none) (hs : s.mySuper = 0) {t : NeighPos} :
    t ∈ (G a₀ b₀).moves s ↔ t = s.pass ∨ (s.mine > 0 ∧ t = s.neigh) := by
  show t ∈ moves s ↔ _
  unfold moves
  rw [h]
  by_cases hm : s.mine > 0 <;> simp [hm, hs]

theorem moves_ne_nil {s : NeighPos} (h : s.over = none) : (G a₀ b₀).moves s ≠ [] := by
  show moves s ≠ []
  unfold moves
  rw [h]
  simp

/-- All four claims at once, by strong induction on the number of Neighs left. -/
theorem key : ∀ a b : Nat,
    (b ≤ a → (G a₀ b₀).Wins .first ⟨a, b, 0, 0, .second, none⟩) ∧
    (a < b → (G a₀ b₀).Wins .second ⟨a, b, 0, 0, .second, none⟩) ∧
    (b < a → (G a₀ b₀).Wins .first ⟨a, b, 0, 0, .first, none⟩) ∧
    (a ≤ b → (G a₀ b₀).Wins .second ⟨a, b, 0, 0, .first, none⟩)
  | a, b => by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · -- the opponent must answer and is out-Neighed: whatever they do, the owner wins
      refine .opponent (live a b _) (by show Player.second ≠ Player.first; decide) (moves_ne_nil rfl) ?_
      intro t ht
      rcases (mem_moves rfl rfl).mp ht with rfl | ⟨hb, rfl⟩
      · exact owner_wins_pass_by_opponent a b
      · change b > 0 at hb
        exact (key a (b - 1)).2.2.1 (by omega)
    · -- the opponent must answer and has more Neighs: Neigh back
      refine .choose (t := ⟨a, b - 1, 0, 0, .first, none⟩) (live a b _) rfl ?_ ?_
      · exact (mem_moves rfl rfl).mpr (Or.inr ⟨by simp [NeighPos.mine]; omega, rfl⟩)
      · exact (key a (b - 1)).2.2.2 (by omega)
    · -- the owner must answer and has more Neighs: Neigh back
      refine .choose (t := ⟨a - 1, b, 0, 0, .second, none⟩) (live a b _) rfl ?_ ?_
      · exact (mem_moves rfl rfl).mpr (Or.inr ⟨by simp [NeighPos.mine]; omega, rfl⟩)
      · exact (key (a - 1) b).1 (by omega)
    · -- the owner must answer and is out-Neighed: whatever they do, the opponent wins
      refine .opponent (live a b _) (by show Player.first ≠ Player.second; decide) (moves_ne_nil rfl) ?_
      intro t ht
      rcases (mem_moves rfl rfl).mp ht with rfl | ⟨ha, rfl⟩
      · exact opponent_wins_pass_by_owner a b
      · change a > 0 at ha
        exact (key (a - 1) b).2.1 (by omega)
  termination_by a b => a + b
  decreasing_by all_goals omega

theorem proof : Problems.UnstableUnicorns.NeighWar.statement := by
  intro a b
  constructor
  · intro hw
    apply Classical.byContradiction
    intro hlt
    exact Game.Wins.not_both hw ((key (a₀ := a) (b₀ := b) a b).2.1 (by omega))
  · intro h
    exact (key (a₀ := a) (b₀ := b) a b).1 h

end Solutions.UnstableUnicorns.NeighWar
