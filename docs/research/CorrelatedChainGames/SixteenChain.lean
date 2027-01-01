import research.CorrelatedChainGames.Definitions

/-! # The sixteen-state chain

A correlated Markov chain with sixteen states, two for each of four private bits, and its payoff table.
`SixteenNoUniformValue.lean` proves that the infinite game has no uniform value, and `SixteenConvergence.lean`
that the values of the finite games converge. -/

open Finset
namespace CorrelatedChainGames
namespace Sixteen

/-! ## The example
A state of a player is a number below 4, read as two bits: the main bit `x / 2` and the
side bit `x % 2`.  Player 1's side bit says whether Player 2's main bit has just flipped, and
the other way round.  With `k = (k1, k2)` and `l = (l2, l1)` this is two independent copies of the
four-state chain, `(k1, l1) → (1 - k1, 0) or (k1, 1)` and `(l2, k2) → (1 - l2, 0) or (l2, 1)`,
each move having probability `1/2`. -/

def main (x : Fin 4) : Fin 2 := ⟨x.val / 2, by omega⟩
def side (x : Fin 4) : Fin 2 := ⟨x.val % 2, by omega⟩

/-- One copy: main bit `a` becomes `a'` and the other player sees the side bit `s`. -/
noncomputable def move (a a' s : Fin 2) : ℝ := if (a' = a ↔ s = 1) then 1 / 2 else 0

/-- The transition kernel on the sixteen states. -/
noncomputable def Q (z w : Fin 4 × Fin 4) : ℝ :=
  move (main z.1) (main w.1) (side w.2) * move (main z.2) (main w.2) (side w.1)

/-- The uniform initial law. -/
noncomputable def start (_z : Fin 4 × Fin 4) : ℝ := 1 / 16

/-- The four payoff matrices, indexed by the two main bits. -/
def G (a b : Fin 2) : Fin 2 → Fin 2 → ℝ :=
  if a = 0 then (if b = 0 then ![![0, -1], ![1, 1]] else ![![-1, -1], ![1, -1]])
  else (if b = 0 then ![![1, -1], ![-1, 1]] else ![![-1, -1], ![1, 1]])

/-- The stage payoff to Player 1. -/
def g (k l : Fin 4) (i j : Fin 2) : ℝ := G (main k) (main l) i j

/-- The state with main bit `a` and side bit `s`. -/
def pack (a s : Fin 2) : Fin 4 := ⟨2 * a.val + s.val, by omega⟩

lemma main_pack (a s : Fin 2) : main (pack a s) = a := by revert a s; decide
lemma side_pack (a s : Fin 2) : side (pack a s) = s := by revert a s; decide
lemma pack_main (x : Fin 4) : pack (main x) (side x) = x := by revert x; decide

lemma sum_pack (f : Fin 4 → ℝ) : ∑ x, f x = ∑ a, ∑ s, f (pack a s) := by
  simp only [Fin.sum_univ_two, Fin.sum_univ_four]
  have h : pack 0 0 = 0 ∧ pack 0 1 = 1 ∧ pack 1 0 = 2 ∧ pack 1 1 = 3 := by decide
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]; ring

end Sixteen

end CorrelatedChainGames
