import Games.GobbletGobblers.Symmetry

namespace Problems.GobbletGobblers.OpeningSymmetry
open GameTheory Games.GobbletGobblers

/-- Count openings before and after turning or reflecting the board. The list
must consist of legal, distinct representatives and cover every legal opening. -/
def statement : Prop :=
  (allLegalMoves initialBoard).length = 27 ∧ canonicalOpenings.length = 9 ∧
  canonicalOpenings.Nodup ∧ (∀ c ∈ canonicalOpenings, isLegal initialBoard c = true) ∧
  (∀ m, isLegal initialBoard m = true →
    ∃ g : D4, ∃ c ∈ canonicalOpenings, actMove g c = m) ∧
  ∀ c ∈ canonicalOpenings, ∀ d ∈ canonicalOpenings, ∀ g : D4, actMove g c = d → c = d

end Problems.GobbletGobblers.OpeningSymmetry
