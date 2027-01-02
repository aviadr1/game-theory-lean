import Problems.KuhnPoker.Value

namespace Solutions.KuhnPoker.Value
open GameTheory Games.KuhnPoker

/-!
## How often should you bluff?

The first player always checks. The second player bets every King and bluffs with one
Jack in three. Facing a bet, both fold the Jack, call with the King, and call with one
Queen in three. Over the six deals the first player loses `1/3`, or `1/18` per deal.

`first_cost` and `second_cost` give the exact price of any other strategy. No term is
negative, so neither player can gain by changing.

You can play Kuhn poker against a bot at https://nanopoker.app.
-/

private def val (a : RatVal) : Rat := a.num / a.den

private theorem den_pos (a : RatVal) : (0 : Rat) < a.den := Rat.intCast_pos.mpr a.den_pos

private theorem val_ofInt (z : Int) : val (.ofInt z) = z := by
  simp only [val, RatVal.ofInt]; grind

private theorem val_zero : val .zero = 0 := val_ofInt 0

private theorem val_add (a b : RatVal) : val (a.add b) = val a + val b := by
  have := den_pos a
  have := den_pos b
  simp only [val, RatVal.add, Rat.intCast_add, Rat.intCast_mul]; grind

private theorem val_mul (a b : RatVal) : val (a.mul b) = val a * val b := by
  have := den_pos a
  have := den_pos b
  simp only [val, RatVal.mul, Rat.intCast_mul]; grind

private theorem num_eq (a : RatVal) : (a.num : Rat) = val a * a.den := by
  have := den_pos a
  simp only [val]; grind

private theorem le_of_val {a b : RatVal} (h : val a ≤ val b) : a.le b := by
  have := Rat.mul_le_mul_of_nonneg_right h
    (Rat.le_of_lt (Rat.mul_pos (den_pos a) (den_pos b)))
  apply Rat.intCast_le_intCast.mp
  rw [Rat.intCast_mul, Rat.intCast_mul, num_eq a, num_eq b]; grind

private def chance (p : Prob) : Rat := val p.toRat

private theorem chance_nonneg (p : Prob) : 0 ≤ chance p :=
  Rat.mul_nonneg (Rat.intCast_nonneg.mpr p.ge_zero)
    (Rat.le_of_lt (Rat.inv_pos.mpr (den_pos p.toRat)))

private theorem chance_comp (p : Prob) : val p.comp.toRat = 1 - chance p := by
  have := den_pos p.toRat
  simp only [chance, val, Prob.comp, Prob.toRat, Rat.intCast_sub] at this ⊢; grind

private theorem chance_le_one (p : Prob) : 0 ≤ 1 - chance p :=
  chance_comp p ▸ chance_nonneg p.comp

private theorem val_mix (p : Prob) (x y : RatVal) :
    val (p.mix x y) = (1 - chance p) * val x + chance p * val y := by
  rw [Prob.mix, val_add, val_mul, val_mul, chance_comp, chance]

private def third : Prob := ⟨1, 3, by omega, by omega, by omega⟩

private def call : Card → Prob
  | .jack => .zero
  | .queen => third
  | .king => .one

private def bluff : Card → Prob
  | .jack => third
  | .queen => .zero
  | .king => .one

private def first : Strat1 := ⟨fun _ => .zero, call⟩
private def second : Strat2 := ⟨bluff, call⟩

private theorem chance_zero : chance .zero = 0 := val_ofInt 0
private theorem chance_one : chance .one = 1 := val_ofInt 1
private theorem chance_third : chance third = 1 / 3 := rfl

private theorem deals : allDeals =
    [(.jack, .queen), (.jack, .king), (.queen, .jack),
     (.queen, .king), (.king, .jack), (.king, .queen)] := rfl

attribute [local simp] sumDealsPayoff deals RatVal.sumList evalDeal showdown Card.rank
  val_zero val_ofInt val_add val_mix chance_zero chance_one chance_third first second call bluff

private theorem first_cost (s : Strat1) : val (sumDealsPayoff s second) = -1 / 3 -
    ((1 - chance (s.betInit .jack)) * chance (s.callAfterCheckBet .jack) +
      chance (s.betInit .queen) / 3 +
      (1 - chance (s.betInit .king)) * (1 - chance (s.callAfterCheckBet .king))) := by
  simp; grind

private theorem second_cost (s : Strat2) : val (sumDealsPayoff first s) = -1 / 3 +
    (chance (s.betAfterCheck .queen) + (1 - chance (s.betAfterCheck .king)) / 3) := by
  simp; grind

theorem proof : Problems.KuhnPoker.Value.statement := by
  have value : val (sumDealsPayoff first second) = -1 / 3 := by
    simp; grind
  refine ⟨by decide, first, second, ⟨fun s => le_of_val ?_, fun s => le_of_val ?_⟩, rfl⟩
  · have := Rat.mul_nonneg (chance_le_one (s.betInit .jack))
      (chance_nonneg (s.callAfterCheckBet .jack))
    have := chance_nonneg (s.betInit .queen)
    have := Rat.mul_nonneg (chance_le_one (s.betInit .king))
      (chance_le_one (s.callAfterCheckBet .king))
    grind [first_cost]
  · have := chance_nonneg (s.betAfterCheck .queen)
    have := chance_le_one (s.betAfterCheck .king)
    grind [second_cost]

end Solutions.KuhnPoker.Value
