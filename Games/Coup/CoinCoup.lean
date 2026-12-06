/-
# Coup! — Finite-Cap n-Player Coin-Coup Elimination Game

Formalizes the finite deterministic turn-based $n$-player elimination game
`E(n, kappa, Cmax)` (Coin-Coup) in pure Lean 4 (zero external dependencies),
and proves two general theorems for all $n \ge 3$ and all parameter pairs:

1. **Wealth Monotonicity of Guaranteed Pure-SPE Wins** (`guaranteed_spe_coin_monotone`
   and `guaranteed_spe_opponent_antimonotone`):
   For all `1 ≤ kappa ≤ Cmax`, if player `p` wins in *every* pure subgame-perfect
   equilibrium from state `s` (`OnlyWin kappa Cmax s p`), then:
   - decreasing any opponent `q ≠ p`'s coins preserves `OnlyWin` (`s - e_q`);
   - increasing `p`'s coins preserves `OnlyWin` (`s + e_p`), despite the mandatory
     attack cap `Cmax` causing `income` to become illegal at `c(p) = Cmax` (which
     breaks best-case and symmetric-SPE monotonicity).

2. **Existence of a Pure Hoard-Until-Forced MPE** (`hoard_until_forced_pure_spe_exists`):
   For all `n ≥ 3` and `1 ≤ kappa < Cmax`, from the all-zero starting state there exists
   a pure subgame-perfect (Markov perfect) equilibrium in which, at every on-path state
   with at least `3` living players and active-player coins `< Cmax`, the active player
   chooses `income` (avoiding voluntary early attacks). The key engine is the
   **Punishability Lemma** (`not_onlyWin_of_turnInvariant`), showing that any player who
   trails all opponents in turn-adjusted coins can be held to payoff `0` in a pure SPE.
-/

namespace Games.Coup.CoinCoup

/-- A living player entry `(id, coins)` in the cyclic turn queue. -/
structure PlayerState where
  id : Nat
  coins : Nat
deriving DecidableEq, Repr

/-- A game state is the cyclic queue of living players starting from the active player
(the head of the list). Terminal states have length `1`. -/
abbrev State := List PlayerState

/-- Total remaining coin deficit below `Cmax`, used for well-founded recursion. -/
def deficit (Cmax : Nat) : State → Nat
  | [] => 0
  | p :: ps => (Cmax - p.coins) + deficit Cmax ps

/-- Distinct player identifiers in a state. -/
def ValidIds (s : State) : Prop :=
  (s.map (·.id)).Nodup

/-- Every player's coin count is at most `Cmax`. -/
def Bounded (Cmax : Nat) (s : State) : Prop :=
  ∀ p ∈ s, p.coins ≤ Cmax

/-- One legal move in `E(kappa, Cmax)` from a non-terminal state `a :: b :: rest`. -/
inductive Step (kappa Cmax : Nat) : State → State → Prop where
  | income {a b : PlayerState} {rest : State} (h : a.coins < Cmax) :
      Step kappa Cmax (a :: b :: rest) (b :: rest ++ [{ a with coins := a.coins + 1 }])
  | coup {a b : PlayerState} {rest : State} (h : kappa ≤ a.coins)
      (k : Nat) (hk : k < (b :: rest).length) :
      Step kappa Cmax (a :: b :: rest)
        ((b :: rest).eraseIdx k ++ [{ a with coins := a.coins - kappa }])

theorem deficit_append (Cmax : Nat) (xs ys : State) :
    deficit Cmax (xs ++ ys) = deficit Cmax xs + deficit Cmax ys := by
  induction xs with
  | nil => simp [deficit]
  | cons x xs ih => simp [deficit, ih, Nat.add_assoc]

theorem map_eraseIdx {α β : Type} (f : α → β) (l : List α) (k : Nat) :
    (l.eraseIdx k).map f = (l.map f).eraseIdx k := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k' => simp [ih]

theorem step_measure_lt {kappa Cmax : Nat} {s s' : State} (h : Step kappa Cmax s s') :
    Prod.Lex (· < ·) (· < ·) (s'.length, deficit Cmax s') (s.length, deficit Cmax s) := by
  cases h with
  | @income a b rest hlt =>
    have hlen : (b :: rest ++ [{ a with coins := a.coins + 1 }]).length = (a :: b :: rest).length := by
      simp
    rw [hlen]
    exact Prod.Lex.right _ (by simp only [deficit, deficit_append]; omega)
  | @coup a b rest hge k hk =>
    apply Prod.Lex.left
    simp only [List.length_append, List.length_eraseIdx, List.length_cons, List.length_nil]
    simp only [List.length_cons] at hk
    split <;> omega

theorem step_validIds {kappa Cmax : Nat} {s s' : State}
    (hv : ValidIds s) (h : Step kappa Cmax s s') : ValidIds s' := by
  unfold ValidIds at *
  cases h with
  | @income a b rest hlt =>
    simp only [List.map_cons, List.nodup_cons] at hv
    have h1 : (b :: rest ++ [{ a with coins := a.coins + 1 }]).map PlayerState.id =
        (b :: rest).map PlayerState.id ++ [a.id] := by simp
    rw [h1, List.nodup_append]
    refine ⟨by simpa using hv.2, by simp, ?_⟩
    intro x hx y hy heq
    simp only [List.mem_singleton] at hy
    subst hy; subst heq
    exact hv.1 (by simpa using hx)
  | @coup a b rest hge k hk =>
    simp only [List.map_cons, List.nodup_cons] at hv
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    have hsub : List.Sublist (((b :: rest).eraseIdx k).map PlayerState.id) ((b :: rest).map PlayerState.id) := by
      rw [map_eraseIdx]
      exact List.eraseIdx_sublist _ _
    have hv2 : ((b :: rest).map PlayerState.id).Nodup := by simpa using hv.2
    refine ⟨hv2.sublist hsub, by simp, ?_⟩
    intro x hx y hy heq
    simp only [List.mem_singleton] at hy
    subst hy; subst heq
    exact hv.1 (by simpa using hsub.subset hx)

theorem step_bounded {kappa Cmax : Nat} {s s' : State}
    (hb : Bounded Cmax s) (h : Step kappa Cmax s s') : Bounded Cmax s' := by
  intro p hp
  cases h with
  | income hlt =>
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hrest | rfl
    · exact hb _ (by simp)
    · exact hb _ (by simp [hrest])
    · dsimp; omega
  | coup hge k hk =>
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with h1 | rfl
    · exact hb p (List.mem_cons_of_mem _ (List.mem_of_mem_eraseIdx h1))
    · have ha := hb _ List.mem_cons_self
      dsimp; omega

theorem step_nonempty {kappa Cmax : Nat} {s s' : State} (h : Step kappa Cmax s s') :
    s' ≠ [] := by
  cases h <;> simp

theorem step_exists {kappa Cmax : Nat} (hle : kappa ≤ Cmax)
    (a b : PlayerState) (rest : State) :
    ∃ s', Step kappa Cmax (a :: b :: rest) s' := by
  by_cases h : a.coins < Cmax
  · exact ⟨_, Step.income h⟩
  · have hge : kappa ≤ a.coins := by omega
    exact ⟨_, Step.coup hge 0 (by simp)⟩

/-- Well-founded relation on states via `(s.length, deficit Cmax s)`. -/
def StateLt (Cmax : Nat) (s' s : State) : Prop :=
  Prod.Lex (· < ·) (· < ·) (s'.length, deficit Cmax s') (s.length, deficit Cmax s)

theorem stateLt_wf (Cmax : Nat) : WellFounded (StateLt Cmax) :=
  InvImage.wf (r := (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).rel)
    (fun s : State => (s.length, deficit Cmax s))
    (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

/-- Recursive characterization of the set `W(s)` of pure-SPE winners from state `s`. -/
def SpeWin (kappa Cmax : Nat) (s : State) (w : Nat) : Prop :=
  match s with
  | [] => False
  | [a] => w = a.id
  | a :: b :: rest =>
    ∃ s₀, ∃ (_h₀ : Step kappa Cmax (a :: b :: rest) s₀),
      SpeWin kappa Cmax s₀ w ∧
      ∀ s', (h' : Step kappa Cmax (a :: b :: rest) s') →
        ∃ w', SpeWin kappa Cmax s' w' ∧ (w' = a.id → w = a.id)
termination_by (s.length, deficit Cmax s)
decreasing_by
  all_goals exact step_measure_lt (by assumption)

/-- Player `p` is the *unique* pure-SPE winner from state `s` (`W(s) = {p}`). -/
def OnlyWin (kappa Cmax : Nat) (s : State) (p : Nat) : Prop :=
  ∀ w, SpeWin kappa Cmax s w ↔ w = p

/-- Every nonempty state admits at least one pure-SPE winner whenever `kappa ≤ Cmax`. -/
theorem speWin_exists {kappa Cmax : Nat} (hle : kappa ≤ Cmax) :
    ∀ s : State, s ≠ [] → ∃ w, SpeWin kappa Cmax s w := by
  intro s
  induction s using (stateLt_wf Cmax).induction with
  | h s ih =>
    intro hne
    match s with
    | [] => contradiction
    | [a] => exact ⟨a.id, by simp [SpeWin]⟩
    | a :: b :: rest =>
      by_cases hwin : ∃ s₀, Step kappa Cmax (a :: b :: rest) s₀ ∧ SpeWin kappa Cmax s₀ a.id
      · rcases hwin with ⟨s₀, hstep₀, hw₀⟩
        refine ⟨a.id, ?_⟩
        rw [SpeWin]
        refine ⟨s₀, hstep₀, hw₀, ?_⟩
        intro s' hstep'
        rcases ih s' (step_measure_lt hstep') (step_nonempty hstep') with ⟨w', hw'⟩
        exact ⟨w', hw', fun _ => rfl⟩
      · rcases step_exists hle a b rest with ⟨s₀, hstep₀⟩
        rcases ih s₀ (step_measure_lt hstep₀) (step_nonempty hstep₀) with ⟨w₀, hw₀⟩
        refine ⟨w₀, ?_⟩
        rw [SpeWin]
        refine ⟨s₀, hstep₀, hw₀, ?_⟩
        intro s' hstep'
        rcases ih s' (step_measure_lt hstep') (step_nonempty hstep') with ⟨w', hw'⟩
        refine ⟨w', hw', fun hwa => ?_⟩
        exfalso
        exact hwin ⟨s', hstep', hwa ▸ hw'⟩

/-- Every pure-SPE winner is a living player in `s`. -/
theorem speWin_mem {kappa Cmax : Nat} :
    ∀ s : State, ∀ w, SpeWin kappa Cmax s w → ∃ p ∈ s, p.id = w := by
  intro s
  induction s using (stateLt_wf Cmax).induction with
  | h s ih =>
    intro w hw
    match s with
    | [] => simp [SpeWin] at hw
    | [a] =>
      simp [SpeWin] at hw
      exact ⟨a, List.mem_cons_self, hw.symm⟩
    | a :: b :: rest =>
      rw [SpeWin] at hw
      rcases hw with ⟨s₀, hstep₀, hw₀, _⟩
      rcases ih s₀ (step_measure_lt hstep₀) w hw₀ with ⟨p, hp, hpid⟩
      cases hstep₀ with
      | income _ =>
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | hrest | rfl
        · exact ⟨p, by simp, hpid⟩
        · exact ⟨p, by simp [hrest], hpid⟩
        · exact ⟨a, List.mem_cons_self, hpid⟩
      | coup _ k hk =>
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with h1 | rfl
        · exact ⟨p, List.mem_cons_of_mem _ (List.mem_of_mem_eraseIdx h1), hpid⟩
        · exact ⟨a, List.mem_cons_self, hpid⟩

/-- Helper: in a `Nodup` list, erasing index `k` removes the value at index `k`. -/
theorem not_mem_eraseIdx_of_nodup {α : Type} :
    ∀ (l : List α) (k : Nat) (hk : k < l.length), l.Nodup → l[k] ∉ l.eraseIdx k := by
  intro l
  induction l with
  | nil => intro k hk; simp at hk
  | cons x xs ih =>
    intro k hk hnd
    rw [List.nodup_cons] at hnd
    cases k with
    | zero =>
      simpa using hnd.1
    | succ k' =>
      simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ, List.mem_cons, not_or]
      have hk' : k' < xs.length := by simpa using hk
      refine ⟨?_, ih k' hk' hnd.2⟩
      intro heq
      exact hnd.1 (heq ▸ List.getElem_mem hk')

/-- Helper: if `a.id ≠ p` and `OnlyWin (a :: b :: rest) p`, then `a.coins < kappa`,
because otherwise `a` could legally eliminate `p`. -/
theorem onlyWin_other_lt_kappa {kappa Cmax : Nat} (hle : kappa ≤ Cmax)
    {a b : PlayerState} {rest : State} {p : Nat}
    (hv : ValidIds (a :: b :: rest))
    (how : OnlyWin kappa Cmax (a :: b :: rest) p)
    (hne : a.id ≠ p) : a.coins < kappa := by
  refine Classical.byContradiction fun hge => ?_
  have hge' : kappa ≤ a.coins := Nat.le_of_not_lt hge
  have hp_win : SpeWin kappa Cmax (a :: b :: rest) p := (how p).2 rfl
  rcases speWin_mem _ _ hp_win with ⟨q, hq_mem, hq_id⟩
  have hq_tail : q ∈ b :: rest := by
    cases hq_mem with
    | head => exact absurd hq_id hne
    | tail _ h => exact h
  rcases List.getElem_of_mem hq_tail with ⟨k, hk, hqk⟩
  let s_elim := (b :: rest).eraseIdx k ++ [{ a with coins := a.coins - kappa }]
  have hstep_elim : Step kappa Cmax (a :: b :: rest) s_elim := Step.coup hge' k hk
  rcases speWin_exists hle s_elim (step_nonempty hstep_elim) with ⟨w_elim, hw_elim⟩
  have hw_ne_p : w_elim ≠ p := by
    intro hwp
    rcases speWin_mem _ _ (hwp ▸ hw_elim) with ⟨r, hr_mem, hr_id⟩
    simp only [s_elim, List.mem_append, List.mem_singleton] at hr_mem
    rcases hr_mem with h1 | rfl
    · unfold ValidIds at hv
      simp only [List.map_cons, List.nodup_cons] at hv
      have hv2 : ((b :: rest).map (·.id)).Nodup := by simpa using hv.2
      have hnot := not_mem_eraseIdx_of_nodup ((b :: rest).map (·.id)) k (by simpa using hk) hv2
      rw [List.getElem_map, hqk, hq_id, ← map_eraseIdx] at hnot
      exact hnot (hr_id ▸ List.mem_map_of_mem h1)
    · exact hne hr_id
  by_cases ha_win : ∃ s₀, Step kappa Cmax (a :: b :: rest) s₀ ∧ SpeWin kappa Cmax s₀ a.id
  · rcases ha_win with ⟨s₀, hstep₀, hw₀⟩
    have hspe_a : SpeWin kappa Cmax (a :: b :: rest) a.id := by
      rw [SpeWin]
      refine ⟨s₀, hstep₀, hw₀, fun s' hstep' => ?_⟩
      rcases speWin_exists hle s' (step_nonempty hstep') with ⟨w', hw'⟩
      exact ⟨w', hw', fun _ => rfl⟩
    exact hne ((how a.id).1 hspe_a)
  · have hspe_elim : SpeWin kappa Cmax (a :: b :: rest) w_elim := by
      rw [SpeWin]
      refine ⟨s_elim, hstep_elim, hw_elim, fun s' hstep' => ?_⟩
      rcases speWin_exists hle s' (step_nonempty hstep') with ⟨w', hw'⟩
      exact ⟨w', hw', fun hwa => absurd ⟨s', hstep', hwa ▸ hw'⟩ ha_win⟩
    exact hw_ne_p ((how w_elim).1 hspe_elim)

/-- When `a.coins < kappa ≤ Cmax`, `income` is the unique legal move at `a :: b :: rest`,
so `OnlyWin` passes directly to the `income` successor. -/
theorem onlyWin_iff_income_of_lt_kappa {kappa Cmax : Nat} (hle : kappa ≤ Cmax)
    {a b : PlayerState} {rest : State} {p : Nat} (hlt : a.coins < kappa) :
    OnlyWin kappa Cmax (a :: b :: rest) p ↔
      OnlyWin kappa Cmax (b :: rest ++ [{ a with coins := a.coins + 1 }]) p := by
  have hltC : a.coins < Cmax := Nat.lt_of_lt_of_le hlt hle
  have hstep_inc : Step kappa Cmax (a :: b :: rest) (b :: rest ++ [{ a with coins := a.coins + 1 }]) :=
    Step.income hltC
  have huniq : ∀ s', Step kappa Cmax (a :: b :: rest) s' →
      s' = b :: rest ++ [{ a with coins := a.coins + 1 }] := by
    intro s' hs'
    cases hs' with
    | income _ => rfl
    | coup hge _ _ => omega
  have hspe_iff : ∀ w, SpeWin kappa Cmax (a :: b :: rest) w ↔
      SpeWin kappa Cmax (b :: rest ++ [{ a with coins := a.coins + 1 }]) w := by
    intro w
    constructor
    · intro hw
      rw [SpeWin] at hw
      rcases hw with ⟨s₀, hs₀, hw₀, _⟩
      rwa [huniq s₀ hs₀] at hw₀
    · intro hw
      rw [SpeWin]
      refine ⟨_, hstep_inc, hw, fun s' hs' => ?_⟩
      rw [huniq s' hs']
      exact ⟨w, hw, fun h => h⟩
  constructor
  · intro h w; rw [← hspe_iff]; exact h w
  · intro h w; rw [hspe_iff]; exact h w

/-- When the active player IS `p`, `OnlyWin s p` iff some legal move guarantees `OnlyWin s₀ p`. -/
theorem onlyWin_self_iff {kappa Cmax : Nat} (hle : kappa ≤ Cmax)
    {a b : PlayerState} {rest : State} {p : Nat} (heq : a.id = p) :
    OnlyWin kappa Cmax (a :: b :: rest) p ↔
      ∃ s₀, Step kappa Cmax (a :: b :: rest) s₀ ∧ OnlyWin kappa Cmax s₀ p := by
  constructor
  · intro how
    refine Classical.byContradiction fun hno => ?_
    have hall : ∀ s', Step kappa Cmax (a :: b :: rest) s' →
        ∃ w', SpeWin kappa Cmax s' w' ∧ w' ≠ p := by
      intro s' hs'
      refine Classical.byContradiction fun hnone => ?_
      apply hno
      refine ⟨s', hs', fun w => ⟨?_, ?_⟩⟩
      · intro hw
        exact Classical.byContradiction fun hwp => hnone ⟨w, hw, hwp⟩
      · intro hwp; subst hwp
        rcases speWin_exists hle s' (step_nonempty hs') with ⟨w', hw'⟩
        have hw'p : w' = w := Classical.byContradiction fun hne => hnone ⟨w', hw', hne⟩
        exact hw'p ▸ hw'
    rcases step_exists hle a b rest with ⟨s₀, hs₀⟩
    rcases hall s₀ hs₀ with ⟨w₀, hw₀, hw₀_ne⟩
    have hspe : SpeWin kappa Cmax (a :: b :: rest) w₀ := by
      rw [SpeWin]
      refine ⟨s₀, hs₀, hw₀, fun s' hs' => ?_⟩
      rcases hall s' hs' with ⟨w', hw', hw'_ne⟩
      exact ⟨w', hw', fun hwa => absurd (heq ▸ hwa) hw'_ne⟩
    exact hw₀_ne ((how w₀).1 hspe)
  · rintro ⟨s₀, hs₀, how₀⟩ w
    constructor
    · intro hw
      rw [SpeWin] at hw
      rcases hw with ⟨_, _, _, hall⟩
      rcases hall s₀ hs₀ with ⟨w', hw', himp⟩
      have hw'p : w' = p := (how₀ w').1 hw'
      exact (himp (hw'p.trans heq.symm)).trans heq
    · intro hwp; subst hwp
      rw [SpeWin]
      refine ⟨s₀, hs₀, (how₀ w).2 rfl, fun s' hs' => ?_⟩
      rcases speWin_exists hle s' (step_nonempty hs') with ⟨w', hw'⟩
      exact ⟨w', hw', fun _ => heq.symm⟩

/-!
## Part 1: Wealth Monotonicity of Guaranteed Pure-SPE Wins (Problem 5)
-/

/-- Decrement player `q`'s coin count by `1` (clamped at `0`, leaving all other players unchanged). -/
def decCoin (q : Nat) (s : State) : State :=
  s.map fun x => if x.id = q then { x with coins := x.coins - 1 } else x

/-- Increment player `p`'s coin count by `1` (leaving all other players unchanged). -/
def incCoin (p : Nat) (s : State) : State :=
  s.map fun x => if x.id = p then { x with coins := x.coins + 1 } else x

theorem decCoin_map_id (q : Nat) (s : State) :
    (decCoin q s).map (·.id) = s.map (·.id) := by
  unfold decCoin
  induction s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons]
    by_cases hxq : x.id = q <;> simp [hxq, ih]

theorem decCoin_validIds (q : Nat) {s : State} (hv : ValidIds s) : ValidIds (decCoin q s) := by
  unfold ValidIds at *
  rw [decCoin_map_id]
  exact hv

theorem decCoin_eraseIdx (q : Nat) (xs : State) (k : Nat) :
    (decCoin q xs).eraseIdx k = decCoin q (xs.eraseIdx k) := by
  unfold decCoin
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k' => simp [ih]

theorem decCoin_id_of_not_mem (q : Nat) {xs : State} (h : ∀ x ∈ xs, x.id ≠ q) :
    decCoin q xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x.id ≠ q := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y.id ≠ q := fun y hy => h y (List.mem_cons_of_mem _ hy)
    change (if x.id = q then { x with coins := x.coins - 1 } else x) :: decCoin q xs = x :: xs
    simp [hx, ih hxs]

theorem incCoin_id_of_not_mem (p : Nat) {xs : State} (h : ∀ x ∈ xs, x.id ≠ p) :
    incCoin p xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x.id ≠ p := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y.id ≠ p := fun y hy => h y (List.mem_cons_of_mem _ hy)
    change (if x.id = p then { x with coins := x.coins + 1 } else x) :: incCoin p xs = x :: xs
    simp [hx, ih hxs]

/-- **Opponent Anti-Monotonicity Theorem:**
If player `p` wins in every pure SPE from state `s`, then decreasing any opponent `q ≠ p`'s
coins by `1` preserves `OnlyWin kappa Cmax (decCoin q s) p`. -/
theorem guaranteed_spe_opponent_antimonotone {kappa Cmax : Nat} (hle : kappa ≤ Cmax) :
    ∀ s : State, ValidIds s → ∀ {p q : Nat}, q ≠ p →
      OnlyWin kappa Cmax s p → OnlyWin kappa Cmax (decCoin q s) p := by
  intro s
  induction s using (stateLt_wf Cmax).induction with
  | h s ih =>
    intro hv p q hqp how
    match s with
    | [] =>
      exfalso
      have := (how p).2 rfl
      simp [SpeWin] at this
    | [a] =>
      intro w
      simp only [decCoin, List.map_cons, List.map_nil]
      split
      · simpa [SpeWin] using how w
      · exact how w
    | a :: b :: rest =>
      by_cases hap : a.id = p
      · have haq : a.id ≠ q := hap ▸ hqp.symm
        rcases (onlyWin_self_iff hle hap).1 how with ⟨s₀, hs₀, how₀⟩
        have hdec_eq : decCoin q (a :: b :: rest) =
            a :: (if b.id = q then { b with coins := b.coins - 1 } else b) :: decCoin q rest := by
          simp [decCoin, haq]
        rw [hdec_eq]
        refine (onlyWin_self_iff hle hap).2 ?_
        cases hs₀ with
        | income hlt =>
          have hstep' : Step kappa Cmax
              (a :: (if b.id = q then { b with coins := b.coins - 1 } else b) :: decCoin q rest)
              (decCoin q (b :: rest ++ [{ a with coins := a.coins + 1 }])) := by
            have hrewrite :
                decCoin q (b :: rest ++ [{ a with coins := a.coins + 1 }]) =
                (if b.id = q then { b with coins := b.coins - 1 } else b) :: decCoin q rest ++
                  [{ a with coins := a.coins + 1 }] := by
              simp [decCoin, haq]
            rw [hrewrite]
            exact Step.income hlt
          exact ⟨_, hstep', ih _ (step_measure_lt (Step.income (kappa := kappa) hlt))
            (step_validIds hv (Step.income (kappa := kappa) hlt)) hqp how₀⟩
        | coup hge k hk =>
          have hk' : k < ((if b.id = q then { b with coins := b.coins - 1 } else b) :: decCoin q rest).length := by
            simpa [decCoin] using hk
          have hstep' : Step kappa Cmax
              (a :: (if b.id = q then { b with coins := b.coins - 1 } else b) :: decCoin q rest)
              (decCoin q ((b :: rest).eraseIdx k ++ [{ a with coins := a.coins - kappa }])) := by
            have hrewrite :
                decCoin q ((b :: rest).eraseIdx k ++ [{ a with coins := a.coins - kappa }]) =
                ((if b.id = q then { b with coins := b.coins - 1 } else b) :: decCoin q rest).eraseIdx k ++
                  [{ a with coins := a.coins - kappa }] := by
              have h1 : (if b.id = q then { b with coins := b.coins - 1 } else b) :: decCoin q rest =
                  decCoin q (b :: rest) := by simp [decCoin]
              rw [h1, decCoin_eraseIdx]
              simp [decCoin, haq]
            rw [hrewrite]
            exact Step.coup hge k hk'
          exact ⟨_, hstep', ih _ (step_measure_lt (Step.coup (Cmax := Cmax) hge k hk))
            (step_validIds hv (Step.coup (Cmax := Cmax) hge k hk)) hqp how₀⟩
      · have hlt : a.coins < kappa := onlyWin_other_lt_kappa hle hv how hap
        have how_next := (onlyWin_iff_income_of_lt_kappa hle hlt).1 how
        have hltC : a.coins < Cmax := Nat.lt_of_lt_of_le hlt hle
        have hstep_inc : Step kappa Cmax (a :: b :: rest) (b :: rest ++ [{ a with coins := a.coins + 1 }]) :=
          Step.income hltC
        have ih_next := ih _ (step_measure_lt hstep_inc) (step_validIds hv hstep_inc) hqp how_next
        by_cases haq : a.id = q
        · have hlt' : ({ a with coins := a.coins - 1 }).coins < kappa := by dsimp; omega
          have hdec_eq : decCoin q (a :: b :: rest) =
              { a with coins := a.coins - 1 } ::
              (if b.id = q then { b with coins := b.coins - 1 } else b) :: decCoin q rest := by
            simp [decCoin, haq]
          rw [hdec_eq, onlyWin_iff_income_of_lt_kappa hle hlt']
          by_cases ha0 : a.coins = 0
          · have hnot_tail : ∀ x ∈ b :: rest, x.id ≠ q := by
              intro x hx hxq
              unfold ValidIds at hv
              simp only [List.map_cons, List.nodup_cons] at hv
              apply hv.1
              rw [haq, ← hxq]
              exact List.mem_map_of_mem hx
            have hb_ne : b.id ≠ q := hnot_tail b List.mem_cons_self
            have hrest_eq : decCoin q rest = rest :=
              decCoin_id_of_not_mem q (fun x hx => hnot_tail x (List.mem_cons_of_mem _ hx))
            simp only [ha0, Nat.zero_sub, hb_ne, ↓reduceIte, hrest_eq]
            simpa [ha0] using how_next
          · have hsub_add : a.coins - 1 + 1 = (a.coins + 1) - 1 := by omega
            have htarget :
                (if b.id = q then { b with coins := b.coins - 1 } else b) :: decCoin q rest ++
                  [{ a with coins := a.coins - 1 + 1 }] =
                decCoin q (b :: rest ++ [{ a with coins := a.coins + 1 }]) := by
              simp [decCoin, haq, hsub_add]
            rw [htarget]
            exact ih_next
        · have hdec_eq : decCoin q (a :: b :: rest) =
              a :: (if b.id = q then { b with coins := b.coins - 1 } else b) :: decCoin q rest := by
            simp [decCoin, haq]
          rw [hdec_eq, onlyWin_iff_income_of_lt_kappa hle hlt]
          have htarget :
              (if b.id = q then { b with coins := b.coins - 1 } else b) :: decCoin q rest ++
                [{ a with coins := a.coins + 1 }] =
              decCoin q (b :: rest ++ [{ a with coins := a.coins + 1 }]) := by
            simp [decCoin, haq]
          rw [htarget]
          exact ih_next

/-- Decrementing a list of distinct opponents `qs` (none equal to `p`) preserves `OnlyWin`. -/
theorem onlyWin_decCoins_list {kappa Cmax : Nat} (hle : kappa ≤ Cmax) :
    ∀ (qs : List Nat) (s : State) (p : Nat),
      ValidIds s → (∀ q ∈ qs, q ≠ p) →
      OnlyWin kappa Cmax s p →
      OnlyWin kappa Cmax (qs.foldl (fun st q => decCoin q st) s) p := by
  intro qs
  induction qs with
  | nil => intro s p _ _ how; exact how
  | cons q qs ih =>
    intro s p hv hne how
    simp only [List.foldl_cons]
    have hq : q ≠ p := hne q List.mem_cons_self
    have hqs : ∀ r ∈ qs, r ≠ p := fun r hr => hne r (List.mem_cons_of_mem _ hr)
    exact ih (decCoin q s) p (decCoin_validIds q hv) hqs
      (guaranteed_spe_opponent_antimonotone hle s hv hq how)

/-- Helper for the `c(p) = Cmax - 1` boundary: unroll `xs.length` consecutive forced-`income`
turns by opponents `xs` before player `a` (`a.id = p`) acts again. -/
theorem unroll_forced_incomes {kappa Cmax : Nat} (hle : kappa ≤ Cmax) :
    ∀ (xs ys : State) (a : PlayerState),
      ValidIds (xs ++ a :: ys) →
      OnlyWin kappa Cmax (xs ++ a :: ys) a.id →
      OnlyWin kappa Cmax (a :: ys ++ xs.map (fun x => { x with coins := x.coins + 1 })) a.id := by
  intro xs
  induction xs with
  | nil =>
    intro ys a _ how
    simpa using how
  | cons x xs ih =>
    intro ys a hv how
    have hne : x.id ≠ a.id := by
      unfold ValidIds at hv
      simp only [List.cons_append, List.map_cons, List.nodup_cons] at hv
      intro heq
      apply hv.1
      rw [heq]
      exact List.mem_map_of_mem (by simp)
    have hnonempty : xs ++ a :: ys ≠ [] := by simp
    match hsplit : xs ++ a :: ys with
    | [] => exact absurd hsplit hnonempty
    | b :: rest =>
      have hv' : ValidIds (x :: b :: rest) := by simpa [hsplit] using hv
      have how' : OnlyWin kappa Cmax (x :: b :: rest) a.id := by simpa [hsplit] using how
      have hlt : x.coins < kappa := onlyWin_other_lt_kappa hle hv' how' hne
      have how_next := (onlyWin_iff_income_of_lt_kappa hle hlt).1 how'
      have hltC : x.coins < Cmax := Nat.lt_of_lt_of_le hlt hle
      have hv_next : ValidIds (b :: rest ++ [{ x with coins := x.coins + 1 }]) :=
        step_validIds hv' (Step.income (kappa := kappa) hltC)
      rw [← hsplit] at hv_next how_next
      have hassoc : (xs ++ a :: ys) ++ [{ x with coins := x.coins + 1 }] =
          xs ++ a :: (ys ++ [{ x with coins := x.coins + 1 }]) := by
        simp [List.append_assoc]
      rw [hassoc] at hv_next how_next
      have hres := ih (ys ++ [{ x with coins := x.coins + 1 }]) a hv_next how_next
      simpa [List.append_assoc] using hres

/-- Applying `decCoin` once for every `q ∈ xs.map (·.id)` undoes `+ 1` on `xs` when ids are nodup. -/
theorem foldl_decCoin_cancel :
    ∀ (xs : State) (a : PlayerState),
      ValidIds (a :: xs) →
      (xs.map (·.id)).foldl (fun st q => decCoin q st)
        (a :: xs.map (fun x => { x with coins := x.coins + 1 })) = a :: xs := by
  intro xs
  induction xs with
  | nil => intro a _; rfl
  | cons x xs ih =>
    intro a hv
    unfold ValidIds at hv
    simp only [List.map_cons, List.nodup_cons] at hv
    have hax : a.id ≠ x.id := by
      intro h; exact hv.1 (by simp [h])
    have hx_not_in_xs : x.id ∉ xs.map (·.id) := hv.2.1
    simp only [List.map_cons, List.foldl_cons]
    have hdec_step :
        decCoin x.id (a :: { x with coins := x.coins + 1 } :: xs.map (fun y => { y with coins := y.coins + 1 })) =
        a :: x :: xs.map (fun y => { y with coins := y.coins + 1 }) := by
      have hrest_unchanged : decCoin x.id (xs.map (fun y => { y with coins := y.coins + 1 })) =
          xs.map (fun y => { y with coins := y.coins + 1 }) := by
        apply decCoin_id_of_not_mem
        intro y hy
        rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
        intro hzx
        exact hx_not_in_xs (List.mem_map.mpr ⟨z, hz, hzx⟩)
      have hx_eq : ({ x with coins := x.coins + 1 - 1 } : PlayerState) = x := by
        cases x; simp
      change (if a.id = x.id then { a with coins := a.coins - 1 } else a) ::
          (if x.id = x.id then { x with coins := x.coins + 1 - 1 } else { x with coins := x.coins + 1 }) ::
          decCoin x.id (xs.map (fun y => { y with coins := y.coins + 1 })) = _
      simp only [hax, ↓reduceIte, hx_eq, hrest_unchanged]
    rw [hdec_step]
    have hpull : ∀ (qs : List Nat) (u : PlayerState) (s : State),
        u.id ∉ qs →
        qs.foldl (fun st q => decCoin q st) (u :: s) =
        u :: qs.foldl (fun st q => decCoin q st) s := by
      intro qs
      induction qs with
      | nil => intro u s _; rfl
      | cons q qs ihq =>
        intro u s hu
        have huq : u.id ≠ q := fun h => hu (by simp [h])
        have huqs : u.id ∉ qs := fun h => hu (by simp [h])
        simp only [List.foldl_cons]
        have h1 : decCoin q (u :: s) = u :: decCoin q s := by simp [decCoin, huq]
        rw [h1]
        exact ihq u (decCoin q s) huqs
    have ha_not_in_xs : a.id ∉ xs.map (·.id) := fun h => hv.1 (List.mem_cons_of_mem _ h)
    rw [hpull _ a _ ha_not_in_xs]
    have hvalid_x : ValidIds (x :: xs) := by
      unfold ValidIds
      simp [hv.2.1, hv.2.2]
    rw [ih x hvalid_x]

/-- **Main Theorem 1 (Problem 5 — Guaranteed Pure-SPE Wealth Monotonicity):**
For every `1 ≤ kappa ≤ Cmax`, every valid state `s`, and every player `p` with
`c(p) < Cmax`, if player `p` wins in every pure SPE from `s` (`OnlyWin kappa Cmax s p`),
then player `p` still wins in every pure SPE from `incCoin p s` (`s + e_p`). -/
theorem guaranteed_spe_coin_monotone {kappa Cmax : Nat} (hle : kappa ≤ Cmax) :
    ∀ s : State, ValidIds s → ∀ {p : Nat},
      (∀ x ∈ s, x.id = p → x.coins < Cmax) →
      OnlyWin kappa Cmax s p → OnlyWin kappa Cmax (incCoin p s) p := by
  intro s
  induction s using (stateLt_wf Cmax).induction with
  | h s ih =>
    intro hv p hlt_p how
    match s with
    | [] =>
      exfalso
      have := (how p).2 rfl
      simp [SpeWin] at this
    | [a] =>
      intro w
      simp only [incCoin, List.map_cons, List.map_nil]
      split
      · simpa [SpeWin] using how w
      · exact how w
    | a :: b :: rest =>
      by_cases hap : a.id = p
      · have hnot_tail : ∀ x ∈ b :: rest, x.id ≠ p := by
          intro x hx hxp
          unfold ValidIds at hv
          simp only [List.map_cons, List.nodup_cons] at hv
          exact hv.1 (hap ▸ hxp ▸ List.mem_map_of_mem hx)
        have htail_eq : incCoin p (b :: rest) = b :: rest := incCoin_id_of_not_mem p hnot_tail
        let a' : PlayerState := { a with coins := a.coins + 1 }
        have ha'p : a'.id = p := hap
        have hinc_eq : incCoin p (a :: b :: rest) = a' :: b :: rest := by
          have : incCoin p (a :: b :: rest) = a' :: incCoin p (b :: rest) := by
            simp [incCoin, a', hap]
          rw [this, htail_eq]
        rw [hinc_eq]
        rcases (onlyWin_self_iff hle hap).1 how with ⟨s₀, hs₀, how₀⟩
        cases hs₀ with
        | coup hge k hk =>
          refine (onlyWin_self_iff hle ha'p).2 ?_
          have hge' : kappa ≤ a'.coins := by dsimp [a']; omega
          have hstep' : Step kappa Cmax (a' :: b :: rest)
              (incCoin p ((b :: rest).eraseIdx k ++ [{ a with coins := a.coins - kappa }])) := by
            have hsub : a'.coins - kappa = (a.coins - kappa) + 1 := by dsimp [a']; omega
            have her_eq : incCoin p ((b :: rest).eraseIdx k) = (b :: rest).eraseIdx k :=
              incCoin_id_of_not_mem p (fun x hx => hnot_tail x (List.mem_of_mem_eraseIdx hx))
            have hrewrite :
                incCoin p ((b :: rest).eraseIdx k ++ [{ a with coins := a.coins - kappa }]) =
                (b :: rest).eraseIdx k ++ [{ a' with coins := a'.coins - kappa }] := by
              unfold incCoin at her_eq ⊢
              rw [List.map_append, her_eq]
              simp [a', hap, hsub]
            rw [hrewrite]
            exact Step.coup hge' k hk
          have hlt_s₀ : ∀ x ∈ (b :: rest).eraseIdx k ++ [{ a with coins := a.coins - kappa }],
              x.id = p → x.coins < Cmax := by
            intro x hx hxp
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with h1 | rfl
            · exact absurd hxp (hnot_tail x (List.mem_of_mem_eraseIdx h1))
            · have ha_lt := hlt_p a List.mem_cons_self hap
              dsimp; omega
          exact ⟨_, hstep', ih _ (step_measure_lt (Step.coup (Cmax := Cmax) hge k hk))
            (step_validIds hv (Step.coup (Cmax := Cmax) hge k hk)) hlt_s₀ how₀⟩
        | income hlt =>
          by_cases hlt2 : a'.coins < Cmax
          · refine (onlyWin_self_iff hle ha'p).2 ?_
            have hstep' : Step kappa Cmax (a' :: b :: rest)
                (incCoin p (b :: rest ++ [{ a with coins := a.coins + 1 }])) := by
              have hrewrite :
                  incCoin p (b :: rest ++ [{ a with coins := a.coins + 1 }]) =
                  b :: rest ++ [{ a' with coins := a'.coins + 1 }] := by
                unfold incCoin at htail_eq ⊢
                rw [List.map_append, htail_eq]
                simp [a', hap]
              rw [hrewrite]
              exact Step.income hlt2
            have hlt_s₀ : ∀ x ∈ b :: rest ++ [{ a with coins := a.coins + 1 }],
                x.id = p → x.coins < Cmax := by
              intro x hx hxp
              simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | hrest | rfl
              · exact absurd hxp (hnot_tail x List.mem_cons_self)
              · exact absurd hxp (hnot_tail x (List.mem_cons_of_mem _ hrest))
              · exact hlt2
            exact ⟨_, hstep', ih _ (step_measure_lt (Step.income (kappa := kappa) hlt))
              (step_validIds hv (Step.income (kappa := kappa) hlt)) hlt_s₀ how₀⟩
          · -- Boundary case `a.coins + 1 = Cmax`: unroll one full forced-`income` cycle,
            -- then cancel opponents' `+ 1` coins via `guaranteed_spe_opponent_antimonotone`!
            have hv_s₀ : ValidIds ((b :: rest) ++ a' :: []) :=
              step_validIds hv (Step.income (kappa := kappa) hlt)
            have how_s₀ : OnlyWin kappa Cmax ((b :: rest) ++ a' :: []) a'.id := by
              simpa [a', hap] using how₀
            have how_cycle := unroll_forced_incomes hle (b :: rest) [] a' hv_s₀ how_s₀
            simp only [List.cons_append, List.nil_append] at how_cycle
            have hv_cycle : ValidIds (a' :: (b :: rest).map (fun x => { x with coins := x.coins + 1 })) := by
              unfold ValidIds at hv ⊢
              have hmap : ((b :: rest).map (fun x => { x with coins := x.coins + 1 })).map (·.id) =
                  (b :: rest).map (·.id) := by
                induction (b :: rest) with
                | nil => rfl
                | cons y ys ihy => simp [ihy]
              rw [List.map_cons, hmap]
              exact hv
            have hqs_ne : ∀ q ∈ (b :: rest).map (·.id), q ≠ a'.id := by
              intro q hq
              rcases List.mem_map.mp hq with ⟨x, hx, rfl⟩
              simpa [a', hap] using hnot_tail x hx
            have how_dec := onlyWin_decCoins_list hle ((b :: rest).map (·.id))
              (a' :: (b :: rest).map (fun x => { x with coins := x.coins + 1 })) a'.id
              hv_cycle hqs_ne how_cycle
            have hv_a' : ValidIds (a' :: b :: rest) := hv
            rw [foldl_decCoin_cancel (b :: rest) a' hv_a'] at how_dec
            simpa [a', hap] using how_dec
      · have hlt : a.coins < kappa := onlyWin_other_lt_kappa hle hv how hap
        have how_next := (onlyWin_iff_income_of_lt_kappa hle hlt).1 how
        have hltC : a.coins < Cmax := Nat.lt_of_lt_of_le hlt hle
        have hstep_inc : Step kappa Cmax (a :: b :: rest) (b :: rest ++ [{ a with coins := a.coins + 1 }]) :=
          Step.income hltC
        have hlt_next : ∀ x ∈ b :: rest ++ [{ a with coins := a.coins + 1 }],
            x.id = p → x.coins < Cmax := by
          intro x hx hxp
          simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | hrest | rfl
          · exact hlt_p x (by simp) hxp
          · exact hlt_p x (by simp [hrest]) hxp
          · exact absurd hxp hap
        have ih_next := ih _ (step_measure_lt hstep_inc) (step_validIds hv hstep_inc) hlt_next how_next
        have hinc_eq : incCoin p (a :: b :: rest) =
            a :: (if b.id = p then { b with coins := b.coins + 1 } else b) :: incCoin p rest := by
          simp [incCoin, hap]
        rw [hinc_eq, onlyWin_iff_income_of_lt_kappa hle hlt]
        have htarget :
            (if b.id = p then { b with coins := b.coins + 1 } else b) :: incCoin p rest ++
              [{ a with coins := a.coins + 1 }] =
            incCoin p (b :: rest ++ [{ a with coins := a.coins + 1 }]) := by
          simp [incCoin, hap]
        rw [htarget]
        exact ih_next

/-!
## Part 2: Pure Hoard-Until-Forced MPE for All `n ≥ 3, 1 ≤ kappa < Cmax` (Problem 3)
-/

/-- Turn-adjusted trailing invariant for player `p`:
splitting `s = before ++ u :: after` with `u.id = p`, every player acting before `p`
has `≥ u.coins`, every player acting after `p` has `≥ u.coins + 1`, and if `p` is
currently active (`before = []`) then `u.coins < kappa`. -/
def TurnInvariant (kappa : Nat) (s : State) (p : Nat) : Prop :=
  ∃ (before after : State) (u : PlayerState),
    s = before ++ u :: after ∧
    u.id = p ∧
    (∀ q ∈ before, u.coins ≤ q.coins) ∧
    (∀ q ∈ after, u.coins + 1 ≤ q.coins) ∧
    (before = [] → u.coins < kappa)

/-- **Punishability Lemma:**
If `1 ≤ kappa < Cmax`, `s.length ≥ 2`, `ValidIds s`, and `TurnInvariant kappa s p`,
then `p` is NOT the unique pure-SPE winner (`¬ OnlyWin kappa Cmax s p`), i.e.,
there exists a pure SPE of the subgame from `s` in which `p` loses (`w ≠ p`). -/
theorem not_onlyWin_of_turnInvariant {kappa Cmax : Nat} (hltKC : kappa < Cmax) :
    ∀ s : State, s.length ≥ 2 → ValidIds s → ∀ p : Nat,
      TurnInvariant kappa s p → ¬ OnlyWin kappa Cmax s p := by
  have hle : kappa ≤ Cmax := Nat.le_of_lt hltKC
  intro s
  induction s using (stateLt_wf Cmax).induction with
  | h s ih =>
    intro hlen hv p ⟨before, after, u, hs, huid, hbef, haft, hact⟩ how
    cases before with
    | nil =>
      have hu_lt : u.coins < kappa := hact rfl
      have hu_ltC : u.coins < Cmax := Nat.lt_trans hu_lt hltKC
      cases after with
      | nil => simp [hs] at hlen
      | cons b rest =>
        simp only [List.nil_append] at hs
        subst hs
        have how_next := (onlyWin_iff_income_of_lt_kappa hle hu_lt).1 how
        have hstep : Step kappa Cmax (u :: b :: rest) (b :: rest ++ [{ u with coins := u.coins + 1 }]) :=
          Step.income hu_ltC
        have hinv' : TurnInvariant kappa (b :: rest ++ [{ u with coins := u.coins + 1 }]) p :=
          ⟨b :: rest, [], { u with coins := u.coins + 1 }, rfl, huid,
            fun q hq => haft q hq, fun _ hq => absurd hq List.not_mem_nil,
            fun h => by simp at h⟩
        have hlen' : (b :: rest ++ [{ u with coins := u.coins + 1 }]).length ≥ 2 := by simp
        exact ih _ (step_measure_lt hstep) hlen' (step_validIds hv hstep) p hinv' how_next
    | cons a brest =>
      simp only [List.cons_append] at hs
      have hne : a.id ≠ p := by
        unfold ValidIds at hv
        rw [hs] at hv
        simp only [List.map_cons, List.nodup_cons] at hv
        intro heq
        apply hv.1
        rw [heq, ← huid]
        exact List.mem_map_of_mem (by simp)
      have hnonempty : brest ++ u :: after ≠ [] := by simp
      match hsplit : brest ++ u :: after with
      | [] => exact absurd hsplit hnonempty
      | b :: rest =>
        have hs' : s = a :: b :: rest := by rw [hs, hsplit]
        subst hs'
        have ha_lt : a.coins < kappa := onlyWin_other_lt_kappa hle hv how hne
        have ha_ltC : a.coins < Cmax := Nat.lt_trans ha_lt hltKC
        have how_next := (onlyWin_iff_income_of_lt_kappa hle ha_lt).1 how
        have hstep : Step kappa Cmax (a :: b :: rest) (b :: rest ++ [{ a with coins := a.coins + 1 }]) :=
          Step.income ha_ltC
        have hnext_eq : b :: rest ++ [{ a with coins := a.coins + 1 }] =
            brest ++ u :: (after ++ [{ a with coins := a.coins + 1 }]) := by
          rw [← hsplit]; simp [List.append_assoc]
        have ha_ge : u.coins ≤ a.coins := hbef a List.mem_cons_self
        have hinv' : TurnInvariant kappa (b :: rest ++ [{ a with coins := a.coins + 1 }]) p := by
          refine ⟨brest, after ++ [{ a with coins := a.coins + 1 }], u, hnext_eq, huid, ?_, ?_, ?_⟩
          · intro q hq; exact hbef q (List.mem_cons_of_mem _ hq)
          · intro q hq
            simp only [List.mem_append, List.mem_singleton] at hq
            rcases hq with h1 | rfl
            · exact haft q h1
            · dsimp; omega
          · intro _; omega
        have hlen' : (b :: rest ++ [{ a with coins := a.coins + 1 }]).length ≥ 2 := by
          rw [hnext_eq]; simp; omega
        exact ih _ (step_measure_lt hstep) hlen' (step_validIds hv hstep) p hinv' how_next

/-- Corollary of the Punishability Lemma: whenever `TurnInvariant kappa s p` holds,
there exists a pure-SPE winner `w ≠ p` from `s`. -/
theorem exists_punishing_spe {kappa Cmax : Nat} (hltKC : kappa < Cmax)
    {s : State} (hlen : s.length ≥ 2) (hv : ValidIds s) {p : Nat}
    (hinv : TurnInvariant kappa s p) :
    ∃ w, SpeWin kappa Cmax s w ∧ w ≠ p := by
  have hnot := not_onlyWin_of_turnInvariant hltKC s hlen hv p hinv
  refine Classical.byContradiction fun hno => ?_
  apply hnot
  intro w
  constructor
  · intro hw
    exact Classical.byContradiction fun hwp => hno ⟨w, hw, hwp⟩
  · intro hwp; subst hwp
    rcases speWin_exists (Nat.le_of_lt hltKC) s (by intro h; simp [h] at hlen) with ⟨w', hw'⟩
    have hw'w : w' = w := Classical.byContradiction fun hne => hno ⟨w', hw', hne⟩
    exact hw'w ▸ hw'

/-- Predicate witnessing that a state `s` admits a pure **hoard-until-forced** SPE with
terminal winner `w`: at every on-path state with `s.length ≥ 3` and `a.coins < Cmax`,
the active player chooses `income`, and every deviation admits a pure-SPE punishment. -/
def HoardSpeWin (kappa Cmax : Nat) (s : State) (w : Nat) : Prop :=
  match s with
  | [] => False
  | [a] => w = a.id
  | [a, b] => SpeWin kappa Cmax [a, b] w
  | a :: b :: c :: rest =>
    if hlt : a.coins < Cmax then
      HoardSpeWin kappa Cmax (b :: c :: rest ++ [{ a with coins := a.coins + 1 }]) w ∧
      ∀ s', Step kappa Cmax (a :: b :: c :: rest) s' →
        ∃ w', SpeWin kappa Cmax s' w' ∧ (w' = a.id → w = a.id)
    else
      ∃ s₀, ∃ (_h₀ : Step kappa Cmax (a :: b :: c :: rest) s₀),
        HoardSpeWin kappa Cmax s₀ w ∧
        ∀ s', Step kappa Cmax (a :: b :: c :: rest) s' →
          ∃ w', SpeWin kappa Cmax s' w' ∧ (w' = a.id → w = a.id)
termination_by (s.length, deficit Cmax s)
decreasing_by
  · exact step_measure_lt (Step.income (kappa := 0) hlt)
  · exact step_measure_lt _h₀

/-- Every pure hoard-until-forced SPE is in particular a pure SPE (`HoardSpeWin → SpeWin`). -/
theorem hoardSpeWin_imp_speWin {kappa Cmax : Nat} :
    ∀ s : State, ∀ w, HoardSpeWin kappa Cmax s w → SpeWin kappa Cmax s w := by
  intro s
  induction s using (stateLt_wf Cmax).induction with
  | h s ih =>
    intro w h
    match s with
    | [] => simp [HoardSpeWin] at h
    | [a] => simpa [HoardSpeWin, SpeWin] using h
    | [a, b] => simpa [HoardSpeWin] using h
    | a :: b :: c :: rest =>
      rw [HoardSpeWin] at h
      rw [SpeWin]
      by_cases hlt : a.coins < Cmax
      · simp only [hlt, ↓reduceDIte] at h
        refine ⟨b :: c :: rest ++ [{ a with coins := a.coins + 1 }], Step.income hlt,
          ih _ (step_measure_lt (Step.income (kappa := kappa) hlt)) w h.1, h.2⟩
      · simp only [hlt, ↓reduceDIte] at h
        rcases h with ⟨s₀, hstep₀, hw₀, hall⟩
        exact ⟨s₀, hstep₀, ih s₀ (step_measure_lt hstep₀) w hw₀, hall⟩

/-- Pre-first-coup hoarding invariant: players yet to move this round have `a.coins`;
players who already moved this round have `a.coins + 1`. -/
def PreCoup (s : State) : Prop :=
  match s with
  | [] => True
  | a :: rest =>
    ∃ (xs ys : State), rest = xs ++ ys ∧
      (∀ q ∈ xs, q.coins = a.coins) ∧
      (∀ q ∈ ys, q.coins = a.coins + 1)

/-- Post-first-coup hoarding invariant: every surviving player has at least `Cmax - kappa` coins. -/
def PostCoup (kappa Cmax : Nat) (s : State) : Prop :=
  ∀ q ∈ s, Cmax - kappa ≤ q.coins

/-- Combined invariant maintained along the entire hoard-until-forced path from `(0, ..., 0)`. -/
def HoardInv (kappa Cmax : Nat) (s : State) : Prop :=
  Bounded Cmax s ∧ (PreCoup s ∨ PostCoup kappa Cmax s)

theorem hoardInv_min_after_coup {kappa Cmax : Nat} (hpos : 1 ≤ kappa)
    {a : PlayerState} {rest : State}
    (hi : HoardInv kappa Cmax (a :: rest)) :
    ∀ q ∈ rest, a.coins - kappa ≤ q.coins := by
  rcases hi with ⟨hb, hpre | hpost⟩
  · rcases hpre with ⟨xs, ys, hrest, hxs, hys⟩
    intro q hq
    rw [hrest, List.mem_append] at hq
    rcases hq with h1 | h2
    · have := hxs q h1; omega
    · have := hys q h2; omega
  · intro q hq
    have ha := hb a List.mem_cons_self
    have hq' := hpost q (List.mem_cons_of_mem _ hq)
    omega

theorem hoardInv_income {kappa Cmax : Nat} {a b : PlayerState} {rest : State}
    (hlt : a.coins < Cmax) (hi : HoardInv kappa Cmax (a :: b :: rest)) :
    HoardInv kappa Cmax (b :: rest ++ [{ a with coins := a.coins + 1 }]) := by
  refine ⟨step_bounded hi.1 (Step.income (kappa := kappa) hlt), ?_⟩
  rcases hi.2 with hpre | hpost
  · left
    rcases hpre with ⟨xs, ys, hrest, hxs, hys⟩
    cases xs with
    | nil =>
      simp only [List.nil_append] at hrest
      have hb : b.coins = a.coins + 1 := hys b (by rw [← hrest]; exact List.mem_cons_self)
      refine ⟨rest ++ [{ a with coins := a.coins + 1 }], [], by simp, ?_, fun _ h => absurd h List.not_mem_nil⟩
      intro q hq
      simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with h1 | rfl
      · have hq' := hys q (by rw [← hrest]; exact List.mem_cons_of_mem _ h1)
        omega
      · dsimp; omega
    | cons x xs' =>
      simp only [List.cons_append] at hrest
      cases hrest
      have hb : b.coins = a.coins := hxs b List.mem_cons_self
      refine ⟨xs', ys ++ [{ a with coins := a.coins + 1 }], by simp [List.append_assoc], ?_, ?_⟩
      · intro q hq; have := hxs q (List.mem_cons_of_mem _ hq); omega
      · intro q hq
        simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with h1 | rfl
        · have := hys q h1; omega
        · dsimp; omega
  · right
    intro q hq
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | hrest | rfl
    · exact hpost _ (by simp)
    · exact hpost _ (by simp [hrest])
    · have ha := hpost a List.mem_cons_self
      dsimp; omega

theorem hoardInv_forced_coup {kappa Cmax : Nat} (hpos : 1 ≤ kappa)
    {a b : PlayerState} {rest : State}
    (ha_max : a.coins = Cmax) (hi : HoardInv kappa Cmax (a :: b :: rest))
    (k : Nat) (_hk : k < (b :: rest).length) :
    HoardInv kappa Cmax ((b :: rest).eraseIdx k ++ [{ a with coins := a.coins - kappa }]) := by
  refine ⟨?_, Or.inr ?_⟩
  · intro q hq
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with h1 | rfl
    · exact hi.1 q (List.mem_cons_of_mem _ (List.mem_of_mem_eraseIdx h1))
    · dsimp; omega
  · intro q hq
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with h1 | rfl
    · have hmin := hoardInv_min_after_coup hpos hi q (List.mem_of_mem_eraseIdx h1)
      omega
    · dsimp; omega

/-- Any hoard-invariant state of length `≥ 2` admits a pure hoard-until-forced SPE. -/
theorem hoardSpeWin_of_inv {kappa Cmax : Nat} (hpos : 1 ≤ kappa) (hltKC : kappa < Cmax) :
    ∀ s : State, s.length ≥ 2 → ValidIds s → HoardInv kappa Cmax s →
      ∃ w, HoardSpeWin kappa Cmax s w := by
  have hle : kappa ≤ Cmax := Nat.le_of_lt hltKC
  intro s
  induction s using (stateLt_wf Cmax).induction with
  | h s ih =>
    intro hlen hv hi
    match s with
    | [] => simp at hlen
    | [_] => simp at hlen
    | [a, b] =>
      rcases speWin_exists hle [a, b] (by simp) with ⟨w, hw⟩
      exact ⟨w, by simpa [HoardSpeWin] using hw⟩
    | a :: b :: c :: rest =>
      have hpuni : ∀ (k : Nat) (hk : k < (b :: c :: rest).length) (hge : kappa ≤ a.coins),
          ∃ w', SpeWin kappa Cmax
            ((b :: c :: rest).eraseIdx k ++ [{ a with coins := a.coins - kappa }]) w' ∧ w' ≠ a.id := by
        intro k hk hge
        let s' := (b :: c :: rest).eraseIdx k ++ [{ a with coins := a.coins - kappa }]
        have hstep : Step kappa Cmax (a :: b :: c :: rest) s' := Step.coup hge k hk
        have hlen' : s'.length ≥ 2 := by
          simp only [s', List.length_append, List.length_eraseIdx, List.length_cons, List.length_nil]
          split <;> omega
        have hinv : TurnInvariant kappa s' a.id := by
          refine ⟨(b :: c :: rest).eraseIdx k, [], { a with coins := a.coins - kappa }, rfl, rfl, ?_,
            fun _ h => absurd h List.not_mem_nil, ?_⟩
          · intro q hq
            exact hoardInv_min_after_coup hpos hi q (List.mem_of_mem_eraseIdx hq)
          · intro hnil
            have h0 : ((b :: c :: rest).eraseIdx k).length = 0 := by simp [hnil]
            rw [List.length_eraseIdx] at h0
            simp only [List.length_cons] at hk h0
            split at h0 <;> omega
        exact exists_punishing_spe hltKC hlen' (step_validIds hv hstep) hinv
      by_cases hlt : a.coins < Cmax
      · let s_inc := b :: c :: rest ++ [{ a with coins := a.coins + 1 }]
        have hstep_inc : Step kappa Cmax (a :: b :: c :: rest) s_inc := Step.income hlt
        have hlen_inc : s_inc.length ≥ 2 := by simp [s_inc]
        rcases ih s_inc (step_measure_lt hstep_inc) hlen_inc
          (step_validIds hv hstep_inc) (hoardInv_income hlt hi) with ⟨w, hw⟩
        refine ⟨w, ?_⟩
        rw [HoardSpeWin]
        simp only [hlt, ↓reduceDIte]
        refine ⟨hw, fun s' hs' => ?_⟩
        cases hs' with
        | income _ =>
          exact ⟨w, hoardSpeWin_imp_speWin s_inc w hw, fun h => h⟩
        | coup hge k hk =>
          rcases hpuni k hk hge with ⟨w', hw', hne⟩
          exact ⟨w', hw', fun h => absurd h hne⟩
      · have ha_max : a.coins = Cmax := by
          have := hi.1 a List.mem_cons_self
          omega
        have hge : kappa ≤ a.coins := by omega
        let s₀ := (b :: c :: rest).eraseIdx 0 ++ [{ a with coins := a.coins - kappa }]
        have hstep₀ : Step kappa Cmax (a :: b :: c :: rest) s₀ := Step.coup hge 0 (by simp)
        have hlen₀ : s₀.length ≥ 2 := by simp [s₀]
        rcases ih s₀ (step_measure_lt hstep₀) hlen₀
          (step_validIds hv hstep₀) (hoardInv_forced_coup hpos ha_max hi 0 (by simp)) with ⟨w, hw⟩
        refine ⟨w, ?_⟩
        rw [HoardSpeWin]
        simp only [hlt, ↓reduceDIte]
        refine ⟨s₀, hstep₀, hw, fun s' hs' => ?_⟩
        cases hs' with
        | income hlt' => exact absurd hlt' hlt
        | coup hge' k hk =>
          rcases hpuni k hk hge' with ⟨w', hw', hne⟩
          exact ⟨w', hw', fun h => absurd h hne⟩

/-- Initial state of `E(n, kappa, Cmax)`: `n` players `0, ..., n-1` all starting at `0` coins. -/
def initState (n : Nat) : State :=
  (List.range n).map fun i => { id := i, coins := 0 }

theorem initState_length (n : Nat) : (initState n).length = n := by
  simp [initState]

theorem initState_validIds (n : Nat) : ValidIds (initState n) := by
  unfold ValidIds initState
  have hmap : ((List.range n).map fun i => { id := i, coins := 0 : PlayerState }).map (·.id) =
      List.range n := by
    induction (List.range n) with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [hmap]
  exact List.nodup_range

theorem initState_hoardInv (kappa Cmax n : Nat) : HoardInv kappa Cmax (initState n) := by
  refine ⟨?_, Or.inl ?_⟩
  · intro p hp
    rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
    exact Nat.zero_le Cmax
  · cases n with
    | zero => simp [initState, PreCoup]
    | succ m =>
      unfold initState
      rw [List.range_succ_eq_map]
      simp only [List.map_cons, PreCoup]
      refine ⟨(List.map Nat.succ (List.range m)).map fun i => { id := i, coins := 0 }, [],
        by simp, ?_, fun _ h => absurd h List.not_mem_nil⟩
      intro q hq
      rcases List.mem_map.mp hq with ⟨i, _, rfl⟩
      rfl

/-- **Main Theorem 2 (Problem 3 — Voluntary Early-Attack Avoidance):**
For every `n ≥ 3` and every `1 ≤ kappa < Cmax`, the `n`-player finite-cap Coin-Coup
game `E(n, kappa, Cmax)` starting from `(0, ..., 0)` admits a pure hoard-until-forced
Markov/subgame-perfect equilibrium. -/
theorem hoard_until_forced_pure_spe_exists {n kappa Cmax : Nat}
    (hn : n ≥ 3) (hpos : 1 ≤ kappa) (hltKC : kappa < Cmax) :
    ∃ w, HoardSpeWin kappa Cmax (initState n) w :=
  hoardSpeWin_of_inv hpos hltKC (initState n) (by rw [initState_length]; omega)
    (initState_validIds n) (initState_hoardInv kappa Cmax n)

end Games.Coup.CoinCoup
