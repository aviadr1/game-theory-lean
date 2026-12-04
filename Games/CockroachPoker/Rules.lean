/-
# Cockroach Poker: one pass, as a zero-sum game

A player slides a face-down bug card to a neighbour and names a bug ("this is a stink
bug"). The claim may be true or a lie. The receiver either calls it ("true" / "false")
or, in the full game, peeks and passes it on. If the receiver calls correctly the
**passer** takes the card face up; if not, the **receiver** does. Collecting cards is bad.

Here we model one pass where the receiver must call:

* rows (passer): `0` tell the truth, `1` lie;
* columns (receiver): `0` call "true", `1` call "false";
* payoff to the passer: `+1` if the receiver takes the card, `-1` if the passer does.

The full game, where the card can be passed along a chain of players with fresh
claims, is the open problem `CockroachPoker/Cascade` in the catalog.
-/

import GameTheory.ZeroSumGame

namespace Games.CockroachPoker

open GameTheory

/-- One pass of Cockroach Poker, from the passer's point of view. -/
def singlePass : MatrixGame 2 2 where
  payoff
    | ⟨0, _⟩, ⟨0, _⟩ => -1   -- truth, called "true": right call, passer takes the card
    | ⟨0, _⟩, ⟨1, _⟩ => 1    -- truth, called "false": wrong call, receiver takes it
    | ⟨1, _⟩, ⟨0, _⟩ => 1    -- lie, called "true": wrong call, receiver takes it
    | ⟨1, _⟩, ⟨1, _⟩ => -1   -- lie, called "false": right call, passer takes the card

/-- Mix the two options evenly (for either player). -/
def coinFlip : MixedStrat 2 where
  weights
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 1
  denom := 2
  denom_pos := by omega
  nonneg
    | ⟨0, _⟩ => by dsimp; omega
    | ⟨1, _⟩ => by dsimp; omega
  sum_eq := by decide

end Games.CockroachPoker
