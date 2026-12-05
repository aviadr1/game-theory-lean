import Mathlib

open scoped Classical BigOperators

namespace CoinCoupEarlyAttackAvoidance

noncomputable section

structure State (n Cmax : ℕ) where
  alive : Finset (Fin n)
  coins : Fin n → Fin (Cmax + 1)
  turn : Fin n
  turn_mem : turn ∈ alive

abbrev Move (n : ℕ) := Option (Fin n)

def isLegal {n : ℕ} (κ Cmax : ℕ) (s : State n Cmax) (m : Move n) : Prop :=
  2 ≤ s.alive.card ∧
  match m with
  | none => (s.coins s.turn).1 < Cmax
  | some j => j ∈ s.alive ∧ j ≠ s.turn ∧ κ ≤ (s.coins s.turn).1

def nextAliveExists {n : ℕ} (hn : 0 < n) (A : Finset (Fin n)) (hA : A.Nonempty)
    (i : Fin n) : ∃ d : ℕ, 1 ≤ d ∧ ⟨(i.1 + d) % n, Nat.mod_lt _ hn⟩ ∈ A := by
  rcases hA with ⟨j, hj⟩
  have hi : i.1 < n := i.2
  have hj2 : j.1 < n := j.2
  refine ⟨if i.1 < j.1 then j.1 - i.1 else n + j.1 - i.1, ?_, ?_⟩
  · split_ifs <;> omega
  · have hmod : (i.1 + if i.1 < j.1 then j.1 - i.1 else n + j.1 - i.1) % n = j.1 := by
      split_ifs
      · rw [Nat.add_sub_of_le (by omega), Nat.mod_eq_of_lt hj2]
      · have hsum : i.1 + (n + j.1 - i.1) = j.1 + n := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj2]
    convert hj using 1
    exact Fin.ext hmod

noncomputable def nextAliveAfter {n : ℕ} (hn : 0 < n) (A : Finset (Fin n)) (hA : A.Nonempty)
    (i : Fin n) : Fin n :=
  ⟨(i.1 + Nat.find (nextAliveExists hn A hA i)) % n, Nat.mod_lt _ hn⟩

def nextAliveAfter_mem {n : ℕ} (hn : 0 < n) (A : Finset (Fin n)) (hA : A.Nonempty)
    (i : Fin n) : nextAliveAfter hn A hA i ∈ A :=
  (Nat.find_spec (nextAliveExists hn A hA i)).2

noncomputable def step {n : ℕ} (hn : 0 < n) (κ Cmax : ℕ) (s : State n Cmax) (m : Move n) :
    State n Cmax :=
  if h : isLegal κ Cmax s m then
    match m with
    | none =>
      let coins' : Fin n → Fin (Cmax + 1) := fun p =>
        if hp : p = s.turn then
          ⟨(s.coins p).1 + 1, by
            have hlt : (s.coins s.turn).1 < Cmax := h.2
            rw [hp]
            omega⟩
        else s.coins p
      let hA : s.alive.Nonempty := ⟨s.turn, s.turn_mem⟩
      ⟨s.alive, coins', nextAliveAfter hn s.alive hA s.turn,
        nextAliveAfter_mem hn s.alive hA s.turn⟩
    | some j =>
      let A' := s.alive.erase j
      let hA' : A'.Nonempty := ⟨s.turn, Finset.mem_erase.mpr ⟨h.2.2.1.symm, s.turn_mem⟩⟩
      let coins' : Fin n → Fin (Cmax + 1) := fun p =>
        if p = s.turn then
          ⟨(s.coins p).1 - κ, by
            have hlt : (s.coins p).1 < Cmax + 1 := (s.coins p).2
            omega⟩
        else s.coins p
      ⟨A', coins', nextAliveAfter hn A' hA' s.turn,
        nextAliveAfter_mem hn A' hA' s.turn⟩
  else
    s

abbrev Strategy (n Cmax : ℕ) := State n Cmax → Move n → ℝ

def IsValidStrategy {n : ℕ} (κ Cmax : ℕ) (σ : Strategy n Cmax) : Prop :=
  ∀ s : State n Cmax, 2 ≤ s.alive.card →
    (∀ m, 0 ≤ σ s m) ∧
    (∀ m, ¬ isLegal κ Cmax s m → σ s m = 0) ∧
    (∑ m : Move n, σ s m) = 1

def IsPayoffFunc {n : ℕ} (hn : 0 < n) (κ Cmax : ℕ)
    (σ : Strategy n Cmax) (V : State n Cmax → Fin n → ℝ) : Prop :=
  ∀ s : State n Cmax, ∀ p : Fin n,
    if s.alive.card = 1 then
      V s p = if p ∈ s.alive then 1 else 0
    else
      V s p = ∑ m : Move n, σ s m * V (step hn κ Cmax s m) p

def IsMPE {n : ℕ} (hn : 0 < n) (κ Cmax : ℕ) (σ : Strategy n Cmax) : Prop :=
  IsValidStrategy κ Cmax σ ∧
  ∃ V : State n Cmax → Fin n → ℝ,
    IsPayoffFunc hn κ Cmax σ V ∧
    ∀ s : State n Cmax, 2 ≤ s.alive.card →
      ∀ m : Move n, 0 < σ s m →
      ∀ m' : Move n, isLegal κ Cmax s m' →
        V (step hn κ Cmax s m') s.turn ≤ V (step hn κ Cmax s m) s.turn

def initState {n : ℕ} (hn : 0 < n) (Cmax : ℕ) : State n Cmax :=
  ⟨Finset.univ, fun _ => ⟨0, Nat.zero_lt_succ Cmax⟩, ⟨0, hn⟩, Finset.mem_univ _⟩

inductive Reachable {n : ℕ} (hn : 0 < n) (κ Cmax : ℕ)
    (σ : Strategy n Cmax) : State n Cmax → Prop
  | init : Reachable hn κ Cmax σ (initState hn Cmax)
  | step {s : State n Cmax} {m : Move n} :
      Reachable hn κ Cmax σ s →
      2 ≤ s.alive.card →
      0 < σ s m →
      Reachable hn κ Cmax σ (step hn κ Cmax s m)

def HoardUntilForced {n : ℕ} (hn : 0 < n) (κ Cmax : ℕ)
    (σ : Strategy n Cmax) : Prop :=
  ∀ s : State n Cmax,
    Reachable hn κ Cmax σ s →
    3 ≤ s.alive.card →
    (s.coins s.turn).1 < Cmax →
    σ s none = 1

end

end CoinCoupEarlyAttackAvoidance

open CoinCoupEarlyAttackAvoidance

theorem main :
    ∀ (n κ Cmax : ℕ) (hn : 3 ≤ n),
      1 ≤ κ → κ < Cmax →
      ∃ σ : Strategy n Cmax,
        IsMPE (by omega : 0 < n) κ Cmax σ ∧
        HoardUntilForced (by omega : 0 < n) κ Cmax σ := by
  sorry
