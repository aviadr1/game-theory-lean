import GameTheory.Rational
import Std

/-!
# Challenges and voluntary attacks for a shared prize

A unit prize is split equally among survivors if play stalls. Against rivals
who always pass, a player can eliminate up to `k < n` rivals at a private
utility cost per attack. Moves are undiscounted and each survivor gets
repeated turns. A pure unilateral deviation is valued by its attack count;
target identity and waiting time do not affect its payoff.
-/

namespace GameTheory.EliminationContest

/-- Utility after eliminating `j` rivals, including the cost already paid. -/
def payoff (n j : Nat) (cost : Rat) : Rat :=
  1 / ((n : Rat) - j) - j * cost

/-- Average gain in prize share per elimination, before costs, for `0 < j < n`. -/
def averageGain (n j : Nat) : Rat := 1 / ((n : Rat) * (n - (j : Rat)))

/-- The survivor prize makes later eliminations more valuable. -/
theorem gain_identity {n j : Nat} (hj : j < n) (cost : Rat) :
    payoff n j cost = 1 / (n : Rat) + j * (averageGain n j - cost) := by
  have hn := Rat.natCast_pos.mpr (show 0 < n by omega)
  have h := Rat.natCast_lt_natCast.mpr hj
  have hp : 0 < (n : Rat) * (n - (j : Rat)) := Rat.mul_pos hn (by grind)
  unfold payoff averageGain
  grind

private theorem reciprocal_antitone {a b : Rat} (ha : 0 < a) (hab : a ≤ b) :
    1 / b ≤ 1 / a := by
  have hb : 0 < b := by grind
  have h := Rat.mul_le_mul_of_nonneg_right hab
    (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr ha)) (Rat.le_of_lt (Rat.inv_pos.mpr hb)))
  grind

theorem averageGain_mono {n j k : Nat} (hjk : j ≤ k) (hk : k < n) :
    averageGain n j ≤ averageGain n k := by
  have hn := Rat.natCast_pos.mpr (show 0 < n by omega)
  have h := Rat.natCast_lt_natCast.mpr hk
  have h' := Rat.natCast_le_natCast.mpr hjk
  apply reciprocal_antitone (Rat.mul_pos hn (by grind))
  exact Rat.mul_le_mul_of_nonneg_left (by grind) (Rat.le_of_lt hn)

/-- No deviation is profitable precisely when even spending the whole budget
cannot pay for itself. Equality permits indifference. -/
theorem all_pass_iff {n k : Nat} (hk : 0 < k) (hn : k < n) (cost : Rat) :
    (∀ j ≤ k, payoff n j cost ≤ 1 / (n : Rat)) ↔ averageGain n k ≤ cost := by
  constructor
  · intro h
    have hfull := h k (Nat.le_refl k)
    rw [gain_identity hn] at hfull
    have hk' := Rat.natCast_pos.mpr hk
    apply Rat.not_lt.mp
    intro hcost
    have : 0 < (k : Rat) * (averageGain n k - cost) := Rat.mul_pos hk' (by grind)
    grind
  · intro hc j hj
    have h := averageGain_mono hj hn
    have hprod := Rat.mul_le_mul_of_nonneg_left
      (show averageGain n j - cost ≤ 0 by grind) (Rat.natCast_nonneg (a := j))
    rw [gain_identity (by omega)]
    grind

/-- The best payoff is attained by passing forever or using every attack. -/
def bestPayoff (n k : Nat) (cost : Rat) : Rat := max (1 / (n : Rat)) (payoff n k cost)

theorem payoff_le_best {n j k : Nat} (hj : j ≤ k) (hk : k < n) (cost : Rat) :
    payoff n j cost ≤ bestPayoff n k cost := by
  have hmono := averageGain_mono hj hk
  rw [bestPayoff, gain_identity (j := k) hk, gain_identity (j := j) (by omega)]
  by_cases h : averageGain n j ≤ cost
  · have := Rat.mul_le_mul_of_nonneg_left
      (show averageGain n j - cost ≤ 0 by grind) (Rat.natCast_nonneg (a := j))
    grind
  · have h₁ := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hj)
      (show 0 ≤ averageGain n j - cost by grind)
    have h₂ := Rat.mul_le_mul_of_nonneg_left
      (show averageGain n j - cost ≤ averageGain n k - cost by grind) (Rat.natCast_nonneg (a := k))
    grind

theorem best_attained (n k : Nat) (cost : Rat) :
    ∃ j ≤ k, payoff n j cost = bestPayoff n k cost := by
  unfold bestPayoff
  rw [Rat.max_def]
  split
  · exact ⟨k, Nat.le_refl _, rfl⟩
  · exact ⟨0, Nat.zero_le _, by unfold payoff; grind⟩

/-- A pivotal checker gets the survivor share and a bounty on a bluff,
and zero on a truthful claim. Passing preserves the equal prize share.
There are `m` rivals of the checker, including the claimant. -/
theorem pivotal_challenge_iff {m : Nat} (hm : 0 < m) (p : Prob) (b : Rat) :
    let bluff : Rat := (p.num : Rat) / p.den
    1 / ((m : Rat) + 1) ≤ bluff * (1 / (m : Rat) + b) ↔
      (m : Rat) ≤ bluff * (m + 1) * (1 + m * b) := by
  dsimp only
  have h := Rat.natCast_pos.mpr hm
  have scale : 0 < (m : Rat) * (m + 1) := Rat.mul_pos h (by grind)
  rw [← Lean.Grind.Field.IsOrdered.mul_le_mul_iff_of_pos_right scale]
  have hnext : (m : Rat) + 1 ≠ 0 := by grind
  grind

/-- The extra penalty is paid out of remaining lives. With one life, conceding
and being caught both give the eliminated player's value. Relative to this
baseline, blocking is strictly better exactly when acceptance has positive
probability, provided survival has positive continuation value. -/
theorem last_life_block (value : Nat → Rat) (hdead : value 0 = 0)
    (hlive : 0 < value 1) (accept : Rat) (haccept : 0 ≤ accept) (penalty : Nat) :
    let concede := value (1 - 1)
    let block := accept * value 1 + (1 - accept) * value (1 - (1 + penalty))
    concede ≤ block ∧ (concede < block ↔ 0 < accept) := by
  have hc : 1 - (1 + penalty) = 0 := by omega
  dsimp only
  rw [hc, Nat.sub_self, hdead]
  have hw := Rat.mul_nonneg haccept (Rat.le_of_lt hlive)
  have hs := Rat.mul_pos_iff_of_pos_right (a := accept) hlive
  grind

/-- If a pivotal challenge consumes no attack budget, success unlocks a new
continuation with one fewer rival. Failure eliminates the checker immediately. -/
theorem challenge_with_attacks_iff {n k : Nat} (hk : k < n - 1) (cost p : Rat)
    (hp : 0 ≤ p) :
    (∃ j ≤ k, ∀ i ≤ k, payoff n i cost < p * payoff (n - 1) j cost) ↔
      bestPayoff n k cost < p * bestPayoff (n - 1) k cost := by
  obtain ⟨i, hi, hbest⟩ := best_attained n k cost
  constructor
  · rintro ⟨j, hj, h⟩
    have hpass := h i hi
    have := Rat.mul_le_mul_of_nonneg_left (payoff_le_best hj hk cost) hp
    grind
  · intro h
    obtain ⟨j, hj, heq⟩ := best_attained (n - 1) k cost
    refine ⟨j, hj, ?_⟩
    intro l hl
    have := payoff_le_best (n := n) hl (by omega) cost
    grind

/-- The extra continuation value obtained by removing the claimant is at most
the change in prize share after exhausting the attack budget. At cost
`1/(n(n-k))` this bound is attained and passing pays exactly `1/n`. -/
theorem marginal_elimination_bound {m k : Nat} (hk : k < m) (cost : Rat) :
    let n : Rat := m + 1
    let r : Rat := n - k
    let bonus := 1 / (r * (r-1))
    let critical := 1 / (n*r)
    bestPayoff m k cost ≤ bestPayoff (m+1) k cost + bonus ∧
    bestPayoff (m+1) k critical = 1/n ∧ bestPayoff m k critical = 1/n + bonus := by
  dsimp only
  let n : Rat := m + 1
  let r : Rat := n - k
  have hmk := Rat.natCast_lt_natCast.mpr hk
  have hkn := Rat.natCast_nonneg (a := k)
  have hr : 1 < r := by dsimp [r, n]; grind
  have hn : 1 < n := by dsimp [n]; grind
  have hrn : r ≤ n := by dsimp [r]; grind
  have hprod : r*(r-1) ≤ n*(n-1) := by
    have h₁ := Rat.mul_le_mul_of_nonneg_right hrn (show 0 ≤ r-1 by grind)
    have h₂ := Rat.mul_le_mul_of_nonneg_left (show r-1 ≤ n-1 by grind) (show 0 ≤ n by grind)
    grind
  have hbonus := reciprocal_antitone (Rat.mul_pos (show 0 < r by grind)
    (show 0 < r-1 by grind)) hprod
  have initial : 1/(n-1) = 1/n + 1/(n*(n-1)) := by grind
  have finalShare : 1/(r-1) = 1/r + 1/(r*(r-1)) := by grind
  have atCost : 1/r - (k : Rat)*(1/(n*r)) = 1/n := by dsimp [r, n] at *; grind
  unfold bestPayoff payoff
  simp only [Rat.natCast_add, Rat.natCast_ofNat]
  change max (1/(m : Rat)) (1/((m : Rat)-k)-k*cost) ≤
      max (1/n) (1/r-k*cost) + 1/(r*(r-1)) ∧
    max (1/n) (1/r-k*(1/(n*r))) = 1/n ∧
    max (1/(m : Rat)) (1/((m : Rat)-k)-k*(1/(n*r))) = 1/n + 1/(r*(r-1))
  rw [show (m : Rat)-k = r-1 by dsimp [r, n]; grind,
      show (m : Rat) = n-1 by dsimp [n]; grind, initial, finalShare, atCost]
  grind

/-- Sharp posterior bound over all nonnegative attack costs. Here `n = m+1`
and `r = n-k ≥ 2` is the minimum number of survivors without a challenge.
Some cost makes checking strictly optimal exactly above this cutoff. -/
theorem attainable_challenge_iff {m k : Nat} (hk : k < m) (p : Rat)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    let n : Rat := m + 1
    let r := n - k
    (∃ c : Rat, 0 ≤ c ∧ bestPayoff (m+1) k c < p * bestPayoff m k c) ↔
      r*(r-1)/(n+r*(r-1)) < p := by
  dsimp only
  let n : Rat := m + 1
  let r : Rat := n - k
  let d : Rat := r*(r-1)
  have hmk := Rat.natCast_lt_natCast.mpr hk
  have hkn := Rat.natCast_nonneg (a := k)
  have hn : 0 < n := by dsimp [n]; grind
  have hr : 1 < r := by dsimp [r, n]; grind
  have hd : 0 < d := Rat.mul_pos (by grind) (by grind)
  have hnd := Rat.mul_pos hn hd
  have cutoff : 1/n < p*(1/n + 1/d) ↔ d/(n+d) < p := by
    rw [Rat.div_lt_iff (show 0 < n+d by grind), ← Rat.mul_lt_mul_right hnd]
    rw [show 1/n*(n*d) = d by grind, show p*(1/n+1/d)*(n*d) = p*(n+d) by grind]
  change _ ↔ d/(n+d) < p
  rw [← cutoff]
  constructor
  · rintro ⟨c, _, h⟩
    have hgap : bestPayoff m k c ≤ bestPayoff (m+1) k c + 1/d :=
      (marginal_elimination_bound hk c).1
    have hbase : 1/n ≤ bestPayoff (m+1) k c := by
      unfold bestPayoff
      simp only [Rat.natCast_add, Rat.natCast_ofNat]
      dsimp [n]
      grind
    have h₁ := Rat.mul_le_mul_of_nonneg_left hgap hp
    have h₂ := Rat.mul_le_mul_of_nonneg_left hbase (show 0 ≤ 1-p by grind)
    grind
  · intro h
    let c : Rat := 1/(n*r)
    have hpos := Rat.mul_pos hn (show 0 < r by grind)
    refine ⟨c, Rat.le_of_lt ((Rat.lt_div_iff hpos).mpr (by grind)), ?_⟩
    obtain ⟨hpass, hwin⟩ := (marginal_elimination_bound hk c).2
    change bestPayoff (m+1) k c = 1/n at hpass
    change bestPayoff m k c = 1/n + 1/d at hwin
    rwa [hpass, hwin]

/-- With capacity `k = n - 2` and cost `1/(2(n-1))`, passing leaves the
checker with the original fair share. Eliminating the claimant for free makes
the best subsequent attack plan worth `n/(2(n-1))`. -/
theorem reversal_values (k : Nat) :
    let c : Rat := 1 / (2 * (k + 1 : Rat))
    bestPayoff (k + 2) k c = 1 / (k + 2 : Rat) ∧
    bestPayoff (k + 1) k c = (k + 2 : Rat) / (2 * (k + 1)) := by
  dsimp only
  have hk := Rat.natCast_nonneg (a := k)
  have hden : 0 < 2 * ((k : Rat) + 1) := by grind
  have hbase : 0 < (k : Rat) + 2 := by grind
  have hnext : 0 < (k : Rat) + 1 := by grind
  have hlow := reciprocal_antitone hbase (b := 2 * ((k : Rat) + 1)) (by grind)
  have hhigh := Rat.mul_le_mul_of_nonneg_right
    (show (2 : Rat) ≤ k + 2 by grind) (Rat.le_of_lt (Rat.inv_pos.mpr hden))
  unfold bestPayoff payoff
  simp only [Rat.natCast_add, Rat.natCast_ofNat]
  constructor <;> grind

/-- Written with `n = k + 2`, the strict challenge cutoff in this family is
`2(n-1)/n²`. An isolated zero-bounty challenge has cutoff `(n-1)/n`. -/
theorem reversal_threshold (k : Nat) (p : Rat) :
    let c : Rat := 1 / (2 * (k + 1 : Rat))
    bestPayoff (k + 2) k c < p * bestPayoff (k + 1) k c ↔
      (2 * (k + 1 : Rat)) / ((k + 2) * (k + 2)) < p := by
  dsimp only
  rw [(reversal_values k).1, (reversal_values k).2]
  have hk := Rat.natCast_nonneg (a := k)
  have hn : 0 < (k : Rat) + 2 := by grind
  have hd : 0 < 2 * ((k : Rat) + 1) := by grind
  rw [Rat.div_lt_iff hn, Rat.div_lt_iff (Rat.mul_pos hn hn)]
  rw [← Rat.mul_lt_mul_right hd]
  grind

/-- Equal prior weights for a genuine and a false claimant. A genuine claimant
always claims. A false type gains one unit from an accepted claim and loses one
from a detected claim, relative to silence. The checker gets `passValue` on
acceptance, `winValue` on detection and zero on a mistaken challenge.

`x` is the false type's claim probability and `y` is the check probability
on seeing a claim. The checker's payoff difference is multiplied by `1+x`
to remove the Bayes denominator. Each action used must be a best reply. -/
structure ClaimEquilibrium (passValue winValue x y : Rat) : Prop where
  bluff_nonneg : 0 ≤ x
  bluff_le_one : x ≤ 1
  check_nonneg : 0 ≤ y
  check_le_one : y ≤ 1
  bluff_used : 0 < x → 0 ≤ 1 - 2*y
  silence_used : x < 1 → 1 - 2*y ≤ 0
  check_used : 0 < y → 0 ≤ x*winValue - (1+x)*passValue
  accept_used : y < 1 → x*winValue - (1+x)*passValue ≤ 0

/-- A detection worth less than twice acceptance yields pooling. A detection
worth more yields a unique interior equilibrium. The equality case is excluded. -/
theorem claim_equilibrium {v w x y : Rat} (hv : 0 < v) (hw : v ≤ w) :
    (w < 2*v → (ClaimEquilibrium v w x y ↔ x = 1 ∧ y = 0)) ∧
    (2*v < w → (ClaimEquilibrium v w x y ↔ x = v / (w-v) ∧ y = 1/2)) := by
  constructor
  · intro h
    constructor
    · intro e
      obtain ⟨_, hx, hy, _, _, hs, hc, _⟩ := e
      have := Rat.mul_le_mul_of_nonneg_right hx (show 0 ≤ w-v by grind)
      grind
    · rintro ⟨rfl, rfl⟩
      constructor <;> grind
  · intro h
    have hd : 0 < w-v := by grind
    have hxpos : 0 < v/(w-v) := (Rat.lt_div_iff hd).mpr (by grind)
    have hxlt : v/(w-v) < 1 := (Rat.div_lt_iff hd).mpr (by grind)
    have heq := Rat.div_mul_cancel (a := v) (Rat.ne_of_lt hd |>.symm)
    constructor
    · intro e
      obtain ⟨hx0, hx1, hy0, hy1, hb, hs, hc, ha⟩ := e
      have hx : 0 < x ∧ x < 1 := by
        constructor
        · by_cases hzero : x = 0
          · subst x; grind
          · grind
        · by_cases hone : x = 1
          · subst x; grind
          · grind
      have hy : y = 1/2 := by grind
      have ht : x * (w-v) = v := by grind
      have : x * (w-v) / (w-v) = x := Rat.mul_div_cancel (Rat.ne_of_lt hd |>.symm)
      exact ⟨by rw [ht] at this; exact this.symm, hy⟩
    · rintro ⟨rfl, rfl⟩
      constructor <;> grind

/-- For at least three players, adding the attack continuation changes the
unique equilibrium from universal false claims to a false-claim probability
of `2(n-1)/(n²-2(n-1))`, with half the claims checked. -/
theorem equilibrium_reversal {k : Nat} (hk : 0 < k) (x y : Rat) :
    let n : Rat := k + 2
    let c : Rat := 1 / (2 * (k + 1 : Rat))
    (ClaimEquilibrium (1/n) (1/(n-1)) x y ↔ x = 1 ∧ y = 0) ∧
    (ClaimEquilibrium (bestPayoff (k+2) k c) (bestPayoff (k+1) k c) x y ↔
      x = 2*(n-1)/(n*n-2*(n-1)) ∧ y = 1/2) := by
  dsimp only
  rw [(reversal_values k).1, (reversal_values k).2]
  let n : Rat := k + 2
  have hk' := Rat.natCast_pos.mpr hk
  have hn : 2 < n := by dsimp [n]; grind
  change (ClaimEquilibrium (1/n) (1/(n-1)) x y ↔ _) ∧
    (ClaimEquilibrium (1/n) (n/(2*((k : Rat)+1))) x y ↔ _)
  have he : (k : Rat) + 1 = n-1 := by dsimp [n]; grind
  rw [he]
  have hv : 0 < 1/n := (Rat.lt_div_iff (by grind)).mpr (by grind)
  have hden : 0 < 2*(n-1) := by grind
  have hs : 1/(n-1) < 2*(1/n) := by
    rw [Rat.div_lt_iff (by grind), ← Rat.mul_lt_mul_right (show 0 < n by grind)]
    rw [show 2*(1/n)*(n-1)*n = 2*(n-1) by grind]
    grind
  have hs' := reciprocal_antitone (show 0 < n-1 by grind) (show n-1 ≤ n by grind)
  have hsq := Rat.mul_pos (show 0 < n-2 by grind) (show 0 < n-2 by grind)
  have hd : 2*(1/n) < n/(2*(n-1)) := by
    rw [Rat.lt_div_iff hden, ← Rat.mul_lt_mul_right (show 0 < n by grind)]
    rw [show 2*(1/n)*(2*(n-1))*n = 4*(n-1) by grind]
    have eq : n*n - 4*(n-1) = (n-2)*(n-2) := by grind
    grind
  refine ⟨(claim_equilibrium hv hs').1 hs, ?_⟩
  rw [(claim_equilibrium hv (show 1/n ≤ n/(2*(n-1)) by grind)).2 hd]
  have hd' : n/(2*(n-1)) - 1/n ≠ 0 := by grind
  have hfinal : n*n-2*(n-1) ≠ 0 := by grind
  change (_ = _ ∧ _) ↔ (_ = 2*(n-1)/(n*n-2*(n-1)) ∧ _)
  grind

/-- Five players, two attacks, cost 1/12 and a 70% bluff posterior. Passing
beats an isolated check, but checking beats every pass plan with follow-up play. -/
theorem five_player_reversal :
    (7/10 : Rat) * (1/4) < 1/5 ∧
    bestPayoff 5 2 (1/12) = 1/5 ∧ bestPayoff 4 2 (1/12) = 1/3 ∧
    bestPayoff 5 2 (1/12) < (7/10) * bestPayoff 4 2 (1/12) := by decide +kernel

end GameTheory.EliminationContest
