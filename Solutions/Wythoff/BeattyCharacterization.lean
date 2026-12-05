import Problems.Wythoff.BeattyCharacterization
import Games.Wythoff.GoldenPairs

namespace Solutions.Wythoff.BeattyCharacterization
open GameTheory Games.Wythoff Games.Wythoff.GoldenPairs
open Problems.Wythoff.BeattyCharacterization (IsWythoffCold)

/-!
## Can two piles hide a golden ratio?

Use one axis for each heap. A move goes left, down, or diagonally down-left
by equal amounts. Mark (0,0) blue: the player to move there has already lost.
Mark every square that can reach blue orange. Repeat in order of increasing
total stones. The next blue pairs, in either order, are (1,2), (3,5), (4,7)
and (6,10). Ask two questions. Can a move join two blue squares? Does every
orange square have a move to blue? If so, a player who always hands back blue
eventually takes the last stone.

Where does the number come from? Each positive heap size needs one partner.
If the smaller heap in pair k grows like r·k, the larger grows like (r+1)·k.
Among the first N numbers we would expect roughly N/r smaller heaps and N/(r+1)
larger heaps. Dividing by N predicts 1/r + 1/(r+1) = 1. Multiply by r(r+1)
to get 2r+1 = r²+r. The positive solution of r² = r+1 is (1+√5)/2.

To go from a prediction to a proof, round down the two predicted heap sizes.
For example, the small heaps up to six are 1,3,4,6 and the large heaps are 2,5.
The companion proof `Games.Wythoff.GoldenPairs.partition` checks this exact
counting idea for every cutoff. Below we explain why the rules of the game
make precisely these pairs lose.
-/

private def Blue (a b : Nat) : Prop :=
  ∃ k, (a = lower k ∧ b = upper k) ∨ (a = upper k ∧ b = lower k)

private theorem blue_swap (h : Blue a b) : Blue b a := by
  obtain ⟨k, h | h⟩ := h
  · exact ⟨k, Or.inr h.symm⟩
  · exact ⟨k, Or.inl h.symm⟩

private def Step (a b x y : Nat) : Prop :=
  (x < a ∧ y = b) ∨ (x = a ∧ y < b) ∨ (x < a ∧ y < b ∧ a-x = b-y)

private theorem step_swap (h : Step a b x y) : Step b a y x := by
  unfold Step at *; omega

private theorem legal (a b x y : Nat) (t u : Player) :
    (x,y,u) ∈ moves (a,b,t) ↔ Step a b x y ∧ u = t.other := by
  simp only [moves, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq]
  unfold Step
  constructor
  · rintro ((⟨v,hv,h⟩ | ⟨v,hv,h⟩) | ⟨v,hv,h⟩) <;> grind
  · rintro ⟨h, rfl⟩
    rcases h with ⟨hx,rfl⟩ | ⟨rfl,hy⟩ | ⟨hx,hy,hd⟩
    · exact Or.inl (Or.inl ⟨x,hx,rfl,rfl,rfl⟩)
    · exact Or.inl (Or.inr ⟨y,hy,rfl,rfl,rfl⟩)
    · exact Or.inr ⟨a-x-1, by omega, by omega, by omega, rfl⟩

private theorem lower_inj (h : lower i = lower j) : i = j := by
  by_cases hij : i < j
  · have := strict hij; omega
  by_cases hji : j < i
  · have := strict hji; omega
  omega

private theorem upper_inj (h : upper i = upper j) : i = j := by
  unfold upper at h
  by_cases hij : i < j
  · have := strict hij; omega
  by_cases hji : j < i
  · have := strict hji; omega
  omega

private theorem overlap (h : lower i = upper j) : i = 0 ∧ j = 0 := by
  by_cases ht : 0 < lower i
  · have hi : 0 < i := by cases i with
      | zero => change 0 < 0 at ht; omega
      | succ => omega
    have hj : 0 < j := by cases j with
      | zero => rw [h] at ht; change 0 < 0 at ht; omega
      | succ => omega
    exact False.elim ((partition _ ht).mp ⟨i,hi,rfl⟩ ⟨j,hj,h.symm⟩)
  · have := (lower_bounds i).1
    unfold upper at h
    omega

/-- If you keep one heap unchanged, its size picks out a unique partner.
Zero pairs with zero. Every positive number occurs in exactly one list. -/
private theorem partner (hab : Blue a b) (hac : Blue a c) : b = c := by
  obtain ⟨i, hi | hi⟩ := hab <;> obtain ⟨j, hj | hj⟩ := hac
  · have := lower_inj (hi.1.symm.trans hj.1); grind
  · obtain ⟨rfl,rfl⟩ := overlap (hi.1.symm.trans hj.1); simp_all
  · obtain ⟨rfl,rfl⟩ := overlap (hj.1.symm.trans hi.1); simp_all
  · have := upper_inj (hi.1.symm.trans hj.1); grind

private theorem blue_iff (a b : Nat) :
    Blue a b ↔ min a b = lower (max a b - min a b) := by
  constructor
  · rintro ⟨k, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;> simp [upper]
  · intro h
    refine ⟨max a b - min a b, ?_⟩
    unfold upper
    omega

/-- A one-heap move would change the unique partner. A diagonal move keeps
the gap, which is the index k, so it cannot lead to a different blue pair. -/
private theorem leave_blue (hab : Blue a b) (s : Step a b x y) : ¬ Blue x y := by
  intro hxy
  rcases s with ⟨hx,rfl⟩ | ⟨rfl,hy⟩ | ⟨hx,hy,hd⟩
  · have := partner (blue_swap hab) (blue_swap hxy); omega
  · have := partner hab hxy; omega
  · have h := (blue_iff _ _).mp hab
    have h' := (blue_iff _ _).mp hxy
    have gap : max a b - min a b = max x y - min x y := by omega
    rw [gap] at h
    omega

/-- Find a move to blue. Look along the diagonal first. If its blue square is
behind us, slide both heaps down to it. Otherwise keep the smaller heap and
find its unique partner, which must be within reach on the other axis. -/
private theorem reach_sorted (hab : a ≤ b) (h : ¬ Blue a b) :
    ∃ x y, Step a b x y ∧ Blue x y := by
  let k := b-a
  have gap : b = a+k := by dsimp [k]; omega
  have ne : a ≠ lower k := by
    intro eq
    exact h ⟨k, Or.inl ⟨eq, by unfold upper; omega⟩⟩
  by_cases diag : lower k < a
  · exact ⟨lower k, upper k, Or.inr (Or.inr (by unfold upper; omega)), k, Or.inl ⟨rfl,rfl⟩⟩
  by_cases zero : a = 0
  · subst a
    have hb : 0 < b := by
      cases b with
      | zero => exact False.elim (h ⟨0, Or.inl ⟨rfl,rfl⟩⟩)
      | succ => omega
    exact ⟨0,0, Or.inr (Or.inl ⟨rfl,hb⟩), 0, Or.inl ⟨rfl,rfl⟩⟩
  by_cases small : ∃ i, 0 < i ∧ lower i = a
  · obtain ⟨i, _, hi⟩ := small
    have earlier : i < k := by
      apply Classical.byContradiction; intro hn
      have := mono (by omega : k ≤ i); omega
    exact ⟨a,upper i, Or.inr (Or.inl ⟨rfl, by unfold upper; omega⟩), i, Or.inl ⟨hi.symm,rfl⟩⟩
  · have both := partition a (by omega)
    obtain ⟨i, hi, eq⟩ := Classical.byContradiction (mt both.mpr small)
    exact ⟨a,lower i, Or.inr (Or.inl ⟨rfl, by unfold upper at eq; omega⟩), i,
      Or.inr ⟨eq.symm,rfl⟩⟩

private theorem reach_blue (h : ¬ Blue a b) : ∃ x y, Step a b x y ∧ Blue x y := by
  by_cases sorted : a ≤ b
  · exact reach_sorted sorted h
  · obtain ⟨y,x,s,c⟩ := reach_sorted (by omega : b ≤ a) (mt blue_swap h)
    exact ⟨x,y,step_swap s,blue_swap c⟩

/-- Each move shrinks the sum of the heaps. At blue, all moves hand the next
player an orange position. At orange, choose the move to blue. This induction
proves those colours predict a forced win even if the opponent plays perfectly. -/
private theorem strategy (startA startB a b : Nat) (t : Player) :
    (Blue a b → (game startA startB).Wins t.other (a,b,t)) ∧
    (¬ Blue a b → (game startA startB).Wins t (a,b,t)) := by
  by_cases nil : moves (a,b,t) = []
  · have az : a = 0 := by
      apply Classical.byContradiction; intro hn
      have := (legal a b 0 b t t.other).mpr ⟨Or.inl ⟨by omega,rfl⟩,rfl⟩
      simp [nil] at this
    have bz : b = 0 := by
      apply Classical.byContradiction; intro hn
      have := (legal a b a 0 t t.other).mpr ⟨Or.inr (Or.inl ⟨rfl,by omega⟩),rfl⟩
      simp [nil] at this
    subst a; subst b
    have blue : Blue 0 0 := ⟨0,Or.inl ⟨rfl,rfl⟩⟩
    refine ⟨fun _ => ?_, fun h => False.elim (h blue)⟩
    cases t <;> exact .terminal rfl (by simp [Player.other, Player.winGoal])
  · have live : (game startA startB).result (a,b,t) = none := by
      simp [game, Game.normalPlay, nil]
    constructor
    · intro blue
      refine .opponent live (by change t ≠ t.other; cases t <;> decide) nil ?_
      rintro ⟨x,y,u⟩ hm
      obtain ⟨s,rfl⟩ := (legal _ _ _ _ _ _).mp hm
      exact (strategy startA startB x y t.other).2 (leave_blue blue s)
    · intro orange
      obtain ⟨x,y,s,blue⟩ := reach_blue orange
      refine .choose live rfl ((legal _ _ _ _ _ _).mpr ⟨s,rfl⟩) ?_
      simpa only [Game.Wins, Player.other_other] using (strategy startA startB x y t.other).1 blue
termination_by a+b
decreasing_by all_goals unfold Step at s; omega

/-- Try (6,8): its gap is two, so the diagonal target is (3,5). Removing three
from each heap reaches it. The same test applies to heaps of any size. -/
theorem proof : Problems.Wythoff.BeattyCharacterization.statement := by
  intro a b
  have classification := strategy a b a b .first
  have exactTest : IsWythoffCold a b ↔ Blue a b :=
    (floor_test _ _).trans (blue_iff _ _).symm
  constructor
  · intro win
    apply exactTest.mpr
    apply Classical.byContradiction
    intro orange
    exact Game.Wins.not_both (classification.2 orange) win
  · intro h
    exact classification.1 (exactTest.mp h)

end Solutions.Wythoff.BeattyCharacterization
