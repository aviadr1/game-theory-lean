import Mathlib

open scoped Classical BigOperators

namespace CoinCoupGuaranteedSPEMonotonicity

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

inductive IsPureSPEWinner {n : ℕ} (hn : 0 < n) (κ Cmax : ℕ) :
    State n Cmax → Fin n → Prop
  | terminal {s : State n Cmax} {w : Fin n} :
      s.alive.card = 1 →
      w ∈ s.alive →
      IsPureSPEWinner hn κ Cmax s w
  | branch {s : State n Cmax} {w : Fin n} {m₀ : Move n} :
      2 ≤ s.alive.card →
      isLegal κ Cmax s m₀ →
      IsPureSPEWinner hn κ Cmax (step hn κ Cmax s m₀) w →
      (∀ m' : Move n, isLegal κ Cmax s m' →
        ∃ w' : Fin n, IsPureSPEWinner hn κ Cmax (step hn κ Cmax s m') w' ∧
          (w' = s.turn → w = s.turn)) →
      IsPureSPEWinner hn κ Cmax s w

def GuaranteedWin {n : ℕ} (hn : 0 < n) (κ Cmax : ℕ) (s : State n Cmax) (p : Fin n) : Prop :=
  (∀ w : Fin n, IsPureSPEWinner hn κ Cmax s w ↔ w = p)

def addCoin {n Cmax : ℕ} (s : State n Cmax) (p : Fin n)
    (hp : (s.coins p).1 < Cmax) : State n Cmax :=
  ⟨s.alive,
   fun q => if hq : q = p then ⟨(s.coins q).1 + 1, by rw [hq]; omega⟩ else s.coins q,
   s.turn,
   s.turn_mem⟩

end

end CoinCoupGuaranteedSPEMonotonicity

open CoinCoupGuaranteedSPEMonotonicity

theorem main :
    ∀ (n κ Cmax : ℕ) (hn : 3 ≤ n),
      1 ≤ κ → κ ≤ Cmax →
      ∀ (s : State n Cmax) (p : Fin n) (hp : (s.coins p).1 < Cmax),
        3 ≤ s.alive.card →
        p ∈ s.alive →
        GuaranteedWin (by omega : 0 < n) κ Cmax s p →
        GuaranteedWin (by omega : 0 < n) κ Cmax (addCoin s p hp) p := by
  sorry
