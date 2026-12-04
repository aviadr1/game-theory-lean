/-
# Problem `UnstableUnicorns/NeighWar`

Metadata, references and status: `catalog/UnstableUnicorns/NeighWar.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.UnstableUnicorns.NeighWar.statement` (see `CONTRIBUTING.md`).
-/

import Games.UnstableUnicorns.NeighWar

namespace Problems.UnstableUnicorns.NeighWar

open GameTheory Games.UnstableUnicorns

/-- In a two-player Neigh war, the card resolves (its owner can force it through)
exactly when the owner holds at least as many Neighs as the opponent. Ties go to
the card's owner. -/
def statement : Prop :=
  ∀ a b : Nat, (neighWar a b).FirstPlayerWins ↔ b ≤ a

end Problems.UnstableUnicorns.NeighWar
