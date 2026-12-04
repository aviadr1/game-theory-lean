/-
# Problem `MatrixClassics/PenaltyKickEquilibrium`

Metadata, references and status: `catalog/MatrixClassics/PenaltyKickEquilibrium.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.MatrixClassics.PenaltyKickEquilibrium.statement` (see `CONTRIBUTING.md`).
-/

import Games.MatrixClassics.Rules

namespace Problems.MatrixClassics.PenaltyKickEquilibrium

open GameTheory Games.MatrixClassics

/-- The Asymmetric Penalty Kick game has minimax value `2 / 3` (achieved by the
non-uniform mixed Nash equilibrium `(2/3, 1/3)` vs `(1/3, 2/3)`). -/
def statement : Prop :=
  penaltyKick.ValueIs 2 3

end Problems.MatrixClassics.PenaltyKickEquilibrium
