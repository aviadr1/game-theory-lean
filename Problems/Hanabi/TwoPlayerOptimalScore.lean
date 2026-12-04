/-
# Problem `Hanabi/TwoPlayerOptimalScore`

Metadata, references and status: `catalog/Hanabi/TwoPlayerOptimalScore.toml`.
This statement is **frozen** once merged: a solution must prove exactly
`Problems.Hanabi.TwoPlayerOptimalScore.statement` (see `CONTRIBUTING.md`).
-/

import Games.Hanabi.Rules

namespace Problems.Hanabi.TwoPlayerOptimalScore

open Games.Hanabi

/-- Open decentralized epistemic coordination frontier: does there exist a legal
2-player Hanabi policy (using only private observations `Obs`, never seeing own cards
or unseen deck order) achieving expected score `≥ 24.8` (`248 / 10`) uniformly across
all `50!` shuffles of the standard 50-card deck?
(As of 2026, the best legal AI reaches ~24.78 while open-hand cheating reaches ~24.91;
a proof constructs a stronger policy with an exact guarantee, while a disproof establishes
an information-theoretic upper bound `< 24.8`.) -/
def statement : Prop :=
  ∃ policy : Policy, ExpectedScoreAtLeast policy 248 10

end Problems.Hanabi.TwoPlayerOptimalScore
