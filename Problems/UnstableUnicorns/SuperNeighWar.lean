/-
# Problem `UnstableUnicorns/SuperNeighWar`

Metadata, references and status: `catalog/UnstableUnicorns/SuperNeighWar.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.UnstableUnicorns.SuperNeighWar.statement` (see `CONTRIBUTING.md`).
-/

import Games.UnstableUnicorns.NeighWar

namespace Problems.UnstableUnicorns.SuperNeighWar

open GameTheory Games.UnstableUnicorns

/-- With Super Neighs in play: the card's owner (holding `a` Neighs and `sa` Super
Neighs) gets the card through against an opponent holding `b` and `sb` exactly when
the opponent has no Super Neigh, and the owner either has one or at least matches the
opponent's Neighs. -/
def statement : Prop :=
  ∀ a b sa sb : Nat, (superNeighWar a b sa sb).FirstPlayerWins ↔ sb = 0 ∧ (0 < sa ∨ b ≤ a)

end Problems.UnstableUnicorns.SuperNeighWar
