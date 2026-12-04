/-
# Abstract Maker–Breaker Positional Games on Hypergraphs

This module provides a reusable formalization of **Maker–Breaker positional games**
on arbitrary (finite or infinite) hypergraphs `(V, E)`:
- Two players — **Maker** (moving first) and **Breaker** — alternate claiming previously
  unclaimed vertices of `V`.
- **Maker** wins (`MakerWins`) if Maker claims all vertices of some winning edge `e : H.Edge`
  in finitely many moves.
- **Breaker** wins (`BreakerWins`) if Breaker has a strategy (represented via a closed
  invariant) preventing Maker from ever completing any winning edge.

## Reusable Theorems (Zero `sorry`, Pure Lean 4 Core)
- `maker_wins_not_breaker_wins`: Maker and Breaker cannot both have winning strategies.
- `breaker_wins_of_pairing`: **Pairing Strategy Soundness Theorem** — if `V` admits a
  fixed-point-free involution `partner : V → V` such that every winning edge contains a
  matched pair `{u, partner u}`, then **Breaker wins** (`BreakerWins H`).
  (Used for Hales–Jewett 9-in-a-row on `ℤ²` and general positional games.)
-/

namespace GameTheory

/-- A hypergraph with vertex type `V` and an arbitrary (possibly infinite) family of
finite winning edges `vertices : Edge → List V`. -/
structure Hypergraph (V : Type) where
  Edge : Type
  vertices : Edge → List V

/-- Whether vertex `v` has already been claimed by either Maker or Breaker. -/
def IsClaimed {V : Type} (maker breaker : List V) (v : V) : Prop :=
  v ∈ maker ∨ v ∈ breaker

/-- Maker has completed a winning edge of `H`. -/
def MakerWon {V : Type} (H : Hypergraph V) (maker : List V) : Prop :=
  ∃ e : H.Edge, ∀ v, v ∈ H.vertices e → v ∈ maker

/-- Maker has a forced finite-move win from position `(maker, breaker)` (Maker to move). -/
inductive MakerWinsFrom {V : Type} (H : Hypergraph V) : List V → List V → Prop
  | won {maker breaker} :
      MakerWon H maker →
      MakerWinsFrom H maker breaker
  | immediate {maker breaker} (v : V) :
      ¬ IsClaimed maker breaker v →
      MakerWon H (v :: maker) →
      MakerWinsFrom H maker breaker
  | step {maker breaker} (v : V) :
      ¬ IsClaimed maker breaker v →
      (∃ w : V, ¬ IsClaimed (v :: maker) breaker w) →
      (∀ w : V, ¬ IsClaimed (v :: maker) breaker w → MakerWinsFrom H (v :: maker) (w :: breaker)) →
      MakerWinsFrom H maker breaker

/-- Maker wins the Maker–Breaker game on `H` from the empty board. -/
def MakerWins {V : Type} (H : Hypergraph V) : Prop :=
  MakerWinsFrom H [] []

/-- Breaker has a winning (blocking) strategy from `(maker, breaker)` (Maker to move),
witnessed by a strategy invariant `Inv` closed under every legal Maker move and a chosen
legal Breaker reply. -/
def BreakerWinsFrom {V : Type} (H : Hypergraph V) (maker breaker : List V) : Prop :=
  ∃ Inv : List V → List V → Prop,
    Inv maker breaker ∧
    ∀ m b, Inv m b →
      ¬ MakerWon H m ∧
      ∀ v, ¬ IsClaimed m b v →
        ¬ MakerWon H (v :: m) ∧
        ((∃ w, ¬ IsClaimed (v :: m) b w) →
          ∃ w, ¬ IsClaimed (v :: m) b w ∧ Inv (v :: m) (w :: b))

/-- Breaker wins the Maker–Breaker game on `H` from the empty board. -/
def BreakerWins {V : Type} (H : Hypergraph V) : Prop :=
  BreakerWinsFrom H [] []

/-- Maker and Breaker cannot both have winning strategies from the same position. -/
theorem maker_wins_not_breaker_wins_from {V : Type} {H : Hypergraph V}
    {m b : List V} (hm : MakerWinsFrom H m b) : ¬ BreakerWinsFrom H m b := by
  intro ⟨Inv, hInv, hClosed⟩
  induction hm with
  | won hWon =>
    exact (hClosed _ _ hInv).1 hWon
  | immediate v hFree hWon =>
    exact ((hClosed _ _ hInv).2 v hFree).1 hWon
  | step v hFree hEx _ ih =>
    have hStep := ((hClosed _ _ hInv).2 v hFree).2 hEx
    rcases hStep with ⟨w, hFreeW, hInvW⟩
    exact ih w hFreeW hInvW

/-- Maker and Breaker cannot both win `H` from the empty board. -/
theorem maker_wins_not_breaker_wins {V : Type} {H : Hypergraph V}
    (hm : MakerWins H) : ¬ BreakerWins H :=
  maker_wins_not_breaker_wins_from hm

/-- A valid **pairing (paving) strategy** for Breaker on hypergraph `H`:
a fixed-point-free involution `partner : V → V` such that every winning edge contains
at least one complete pair `{u, partner u}`. -/
structure PairingStrategy {V : Type} (H : Hypergraph V) where
  partner : V → V
  involutive : ∀ v, partner (partner v) = v
  no_fixed : ∀ v, partner v ≠ v
  covers : ∀ e : H.Edge, ∃ u : V, u ∈ H.vertices e ∧ partner u ∈ H.vertices e

/-- **Pairing Strategy Soundness Theorem**:
If a hypergraph `H` (finite or infinite) admits a `PairingStrategy`, then **Breaker wins**
the Maker–Breaker game on `H`. -/
theorem breaker_wins_of_pairing {V : Type} {H : Hypergraph V}
    (P : PairingStrategy H) : BreakerWins H := by
  let Inv : List V → List V → Prop := fun m b =>
    (∀ x, x ∈ m → x ∉ b) ∧
    (∀ x, x ∈ m → P.partner x ∈ b) ∧
    (∀ x, x ∈ b → P.partner x ∈ m)
  refine ⟨Inv, ⟨by simp, by simp, by simp⟩, ?_⟩
  intro m b ⟨hDisj, hMB, hBM⟩
  refine ⟨?_, ?_⟩
  · -- Maker has not won at (m, b)
    rintro ⟨e, he⟩
    rcases P.covers e with ⟨u, hu, hpu⟩
    exact hDisj (P.partner u) (he _ hpu) (hMB u (he _ hu))
  · -- Maker plays any unclaimed vertex v
    intro v hFree
    have hvM : v ∉ m := fun h => hFree (Or.inl h)
    have hvB : v ∉ b := fun h => hFree (Or.inr h)
    have hpvM : P.partner v ∉ m := fun h => hvB (by simpa [P.involutive] using hMB _ h)
    have hpvB : P.partner v ∉ b := fun h => hvM (by simpa [P.involutive] using hBM _ h)
    refine ⟨?_, ?_⟩
    · -- Maker still has not won at (v :: m)
      rintro ⟨e, he⟩
      rcases P.covers e with ⟨u, hu, hpu⟩
      have hu' : u = v ∨ u ∈ m := List.mem_cons.mp (he _ hu)
      have hpu' : P.partner u = v ∨ P.partner u ∈ m := List.mem_cons.mp (he _ hpu)
      rcases hu' with rfl | hum
      · rcases hpu' with hEq | hpm
        · exact P.no_fixed u hEq
        · exact hpvM hpm
      · rcases hpu' with hEq | hpm
        · have : u = P.partner v := by rw [← hEq, P.involutive]
          exact hpvM (this ▸ hum)
        · exact hDisj (P.partner u) hpm (hMB u hum)
    · -- Breaker replies with P.partner v
      intro _
      refine ⟨P.partner v, ?_, ?_, ?_, ?_⟩
      · rintro (hIn | hIn)
        · rcases List.mem_cons.mp hIn with hEq | hInM
          · exact P.no_fixed v hEq
          · exact hpvM hInM
        · exact hpvB hIn
      · intro x hxM hxB
        rcases List.mem_cons.mp hxM with rfl | hxM'
        · rcases List.mem_cons.mp hxB with hEq | hxB'
          · exact P.no_fixed x hEq.symm
          · exact hvB hxB'
        · rcases List.mem_cons.mp hxB with rfl | hxB'
          · exact hpvM hxM'
          · exact hDisj x hxM' hxB'
      · intro x hxM
        rcases List.mem_cons.mp hxM with rfl | hxM'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hMB x hxM')
      · intro x hxB
        rcases List.mem_cons.mp hxB with rfl | hxB'
        · rw [P.involutive]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hBM x hxB')

end GameTheory
