/-
# Problem `ConnectFour/FirstPlayerWins`

Metadata, references and status: `catalog/ConnectFour/FirstPlayerWins.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.ConnectFour.FirstPlayerWins.statement` (see `CONTRIBUTING.md`).
-/

import Games.ConnectFour.Rules

namespace Problems.ConnectFour.FirstPlayerWins

open GameTheory Games.ConnectFour

/-- Standard 7×6 Connect Four is a first-player win (Allen; Allis 1988). -/
def statement : Prop :=
  standard.FirstPlayerWins

end Problems.ConnectFour.FirstPlayerWins
