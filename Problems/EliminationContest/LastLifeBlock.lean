import Games.EliminationContest.Rules

namespace Problems.EliminationContest.LastLifeBlock

open GameTheory Games.EliminationContest

/-- Limited liability on the last life. -/
def statement : Prop :=
  ∀ (value : Nat → Rat), value 0 = 0 → 0 < value 1 → ∀ accept : Rat, 0 ≤ accept → ∀ penalty : Nat,
    let concede := value (1 - 1)
    let block := accept * value 1 + (1 - accept) * value (1 - (1 + penalty))
    concede ≤ block ∧ (concede < block ↔ 0 < accept)

end Problems.EliminationContest.LastLifeBlock
