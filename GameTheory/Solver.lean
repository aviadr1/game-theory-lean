/-
# A kernel-checkable minimax solver (proof-carrying play, level 0)

`Game.solve G fuel s` is plain fuel-bounded minimax. Its soundness theorem

    solve_sound : G.solve fuel s = some v → G.ValueAt s v

means that, for a small enough game, the statement `G.ValueIs v` can be proved by
*running the solver inside the kernel*:

    theorem tiny_value : tinyGame.ValueIs 0 :=
      Game.valueIs_of_solve (fuel := 20) (by decide)

No `native_decide` is needed (and none is allowed in solutions; see
`CONTRIBUTING.md`). For larger games this brute force is too slow and you will
want a certificate format with a cheaper checker (transposition tables, symmetry
reduction, proof-number DAGs, ...). Building such checkers, with soundness proofs,
is one of the catalog's open infrastructure goals.
-/

import GameTheory.Forcing

namespace GameTheory

/-- Best value for the player to move: `max` for the first player, `min` for the second. -/
def Player.better : Player → Int → Int → Int
  | .first, a, b => max a b
  | .second, a, b => min a b

namespace Game

variable (G : Game)

/-- Fuel-bounded minimax value of a position (`none` = ran out of fuel, or a
non-terminal position without moves). -/
def solve : Nat → G.Pos → Option Int
  | 0, _ => none
  | n + 1, s =>
    match G.result s with
    | some r => some r
    | none =>
      match G.moves s with
      | [] => none
      | t :: ts =>
        match (t :: ts).mapM (solve n) with
        | none => none
        | some [] => none
        | some (v :: vs) => some (vs.foldl (G.turn s).better v)

end Game

/-! ### Lemmas about `foldl` with `max` / `min`, and `Option`-valued `mapM` -/

private theorem foldl_better_mem (p : Player) (acc : Int) (l : List Int) :
    l.foldl p.better acc = acc ∨ l.foldl p.better acc ∈ l := by
  induction l generalizing acc with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (p.better acc x) with h | h
    · rw [h]
      cases p <;> simp only [Player.better] <;> omega
    · exact Or.inr (Or.inr h)

private theorem foldl_better_bound (p : Player) (acc : Int) (l : List Int) :
    (match p with
      | .first => acc ≤ l.foldl p.better acc ∧ ∀ y ∈ l, y ≤ l.foldl p.better acc
      | .second => l.foldl p.better acc ≤ acc ∧ ∀ y ∈ l, l.foldl p.better acc ≤ y) := by
  induction l generalizing acc with
  | nil => cases p <;> simp
  | cons x xs ih =>
    have := ih (p.better acc x)
    cases p <;> simp only [List.foldl_cons, List.mem_cons, Player.better] at this ⊢ <;>
      refine ⟨by omega, ?_⟩ <;> intro y hy <;> rcases hy with rfl | hy <;>
      first | omega | exact this.2 y hy

private theorem mapM_some {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (vs : List β), l.mapM f = some vs →
      (∀ x ∈ l, ∃ y ∈ vs, f x = some y) ∧ (∀ y ∈ vs, ∃ x ∈ l, f x = some y)
  | [], vs, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; simp
  | x :: xs, vs, h => by
    simp only [List.mapM_cons, bind, pure] at h
    cases hx : f x with
    | none => simp [hx, Option.bind] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs, Option.bind] at h
      | some ys =>
        simp only [hx, hxs, Option.bind, Option.some.injEq] at h
        subst h
        obtain ⟨ih1, ih2⟩ := mapM_some f xs ys hxs
        refine ⟨?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨y, List.mem_cons_self .., hx⟩
          · obtain ⟨w, hw, hfw⟩ := ih1 z hz
            exact ⟨w, List.mem_cons_of_mem _ hw, hfw⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact ⟨x, List.mem_cons_self .., hx⟩
          · obtain ⟨z, hz, hfz⟩ := ih2 w hw
            exact ⟨z, List.mem_cons_of_mem _ hz, hfz⟩

namespace Game

/-- **Solver soundness.** If fuel-bounded minimax returns `v`, then `v` is the
exact game-theoretic value of the position. -/
theorem solve_sound {G : Game} : ∀ (n : Nat) (s : G.Pos) (v : Int),
    G.solve n s = some v → G.ValueAt s v
  | 0, _, _, h => by simp [solve] at h
  | n + 1, s, v, h => by
    unfold solve at h
    cases hr : G.result s with
    | some r =>
      rw [hr] at h
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨.terminal hr (Int.le_refl _), .terminal hr (Int.le_refl _)⟩
    | none =>
      rw [hr] at h
      simp only at h
      cases hm : G.moves s with
      | nil => rw [hm] at h; simp at h
      | cons t ts =>
        rw [hm] at h
        simp only at h
        cases hmap : (t :: ts).mapM (solve G n) with
        | none => rw [hmap] at h; simp at h
        | some vs =>
          rw [hmap] at h
          cases vs with
          | nil => simp at h
          | cons v0 vs =>
            simp only [Option.some.injEq] at h
            obtain ⟨hchild, hvals⟩ := mapM_some _ _ _ hmap
            -- every child has a certified value
            have hval : ∀ c ∈ G.moves s, ∃ w ∈ v0 :: vs, G.ValueAt c w := by
              intro c hc
              rw [hm] at hc
              obtain ⟨w, hw, hsw⟩ := hchild c hc
              exact ⟨w, hw, solve_sound n c w hsw⟩
            -- the chosen value is attained by some child
            have hatt : ∃ c ∈ G.moves s, G.solve n c = some v := by
              rcases foldl_better_mem (G.turn s) v0 vs with he | he
              · obtain ⟨c, hc, hsc⟩ := hvals v0 (List.mem_cons_self ..)
                exact ⟨c, hm ▸ hc, by rw [hsc, ← h, he]⟩
              · obtain ⟨c, hc, hsc⟩ := hvals _ (List.mem_cons_of_mem _ he)
                exact ⟨c, hm ▸ hc, by rw [hsc, h]⟩
            obtain ⟨c, hc, hsc⟩ := hatt
            have hcv := solve_sound n c v hsc
            have hne : G.moves s ≠ [] := by rw [hm]; simp
            have hb := foldl_better_bound (G.turn s) v0 vs
            cases hturn : G.turn s with
            | first =>
              rw [hturn] at hb h
              simp only at hb
              refine ⟨.choose hr hturn hc hcv.1, .opponent hr (by simp [hturn]) hne ?_⟩
              intro c' hc'
              obtain ⟨w, hw, hcw⟩ := hval c' hc'
              have : w ≤ v := by
                rcases List.mem_cons.mp hw with rfl | hw
                · rw [← h]; exact hb.1
                · rw [← h]; exact hb.2 w hw
              exact hcw.2.mono (fun r hr' => Int.le_trans hr' this)
            | second =>
              rw [hturn] at hb h
              simp only at hb
              refine ⟨.opponent hr (by simp [hturn]) hne ?_, .choose hr hturn hc hcv.2⟩
              intro c' hc'
              obtain ⟨w, hw, hcw⟩ := hval c' hc'
              have : v ≤ w := by
                rcases List.mem_cons.mp hw with rfl | hw
                · rw [← h]; exact hb.1
                · rw [← h]; exact hb.2 w hw
              exact hcw.1.mono (fun r hr' => Int.le_trans this hr')

/-- Prove a game's value by running the solver in the kernel. -/
theorem valueIs_of_solve {G : Game} {v : Int} (fuel : Nat)
    (h : G.solve fuel G.start = some v) : G.ValueIs v :=
  solve_sound fuel G.start v h

/-- A positive value means the first player wins. -/
theorem ValueAt.firstWins {G : Game} {s : G.Pos} {v : Int} (h : G.ValueAt s v) (hv : v > 0) :
    G.Forces .first (fun r => r > 0) s :=
  h.1.mono (fun _ hr => Int.lt_of_lt_of_le hv hr)

/-- A negative value means the second player wins. -/
theorem ValueAt.secondWins {G : Game} {s : G.Pos} {v : Int} (h : G.ValueAt s v) (hv : v < 0) :
    G.Forces .second (fun r => r < 0) s :=
  h.2.mono (fun _ hr => Int.lt_of_le_of_lt hr hv)

/-- Value `0` means a draw. -/
theorem ValueIs.isDraw {G : Game} (h : G.ValueIs 0) : G.IsDraw := h

end Game

end GameTheory
