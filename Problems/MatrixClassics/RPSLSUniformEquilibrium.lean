/-
# Problem `MatrixClassics/RPSLSUniformEquilibrium`

Metadata, references and status: `catalog/MatrixClassics/RPSLSUniformEquilibrium.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.MatrixClassics.RPSLSUniformEquilibrium.statement` (see `CONTRIBUTING.md`).
-/

import Games.MatrixClassics.Rules

namespace Problems.MatrixClassics.RPSLSUniformEquilibrium

open GameTheory Games.MatrixClassics

/-- Uniform mixing `(1/5, 1/5, 1/5, 1/5, 1/5)` is the unique Nash equilibrium of
5×5 Rock–Paper–Scissors–Lizard–Spock. -/
def statement : Prop :=
  rpsls.IsEquilibrium (Mixed.uniform 5) (Mixed.uniform 5) ∧
  ∀ x y, rpsls.IsEquilibrium x y →
    (∀ i : Fin 5, x i * 5 = x.total) ∧ (∀ j : Fin 5, y j * 5 = y.total)

end Problems.MatrixClassics.RPSLSUniformEquilibrium
