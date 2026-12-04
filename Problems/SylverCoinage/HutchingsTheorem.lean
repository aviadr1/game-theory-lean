import Games.SylverCoinage.Rules

namespace Problems.SylverCoinage.HutchingsTheorem

open Games.SylverCoinage

/-- **Hutchings's Theorem (Sylver Coinage)**:
Opening with any prime `p ≥ 5` is a winning first move for Player 1.
The classical proof uses non-constructive strategy stealing via the Frobenius number
`p * q - p - q`; finding a constructive winning strategy remains open. -/
def statement : Prop :=
  ∀ p : Nat, IsPrime p → 5 ≤ p → OpeningWins p

end Problems.SylverCoinage.HutchingsTheorem
