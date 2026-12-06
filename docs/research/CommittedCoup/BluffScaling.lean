module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Pillar 3A: what the Coup bluff equilibrium depends on

`coup_bluff_calc.py` computes the equilibrium of a repeated Duke Tax in which a claimant with
no Duke bluffs with probability `β`. These theorems state the structure behind its output.

A rival who holds `i` Dukes sees a history `k` whose likelihood is `lf` for a false claim and
`lt` for a true one. Let `F` be the chance that the claim is false and the rival holds `i`
Dukes (given the claimant's own count) and `T` the same for a true claim. A rival who
challenges wins 1 when the claim is false and pays `L` when it is true. If the rival passes, a
true or standing claim costs `K`, and a false one is caught by the other rival with
probability `qC`, which pays the free-ride value 1. So the gain from challenging over passing
is `D`.

* `challenge_gain_eq`: `D` is `(L - K) lt` times `(1 - qC) z F - T` where
  `z = (1 + K) β (lf / lt) / (L - K)`. So the decision depends on `β`, `K`, `L` and the tell
  only through `z`: the same `z` gives the same decisions (`same_decision`), which is why the
  challenge probabilities did not move when `L` changed while the bluff frequency did.
* `bluff_cutoff_scale`: the bluff frequency at which a rival is indifferent is `β = z* (L - K) /
  ((1 + K) λ)`, so it scales exactly with `(L - K) / (1 + K)`.
* `claimant_indifferent_iff`: a claimant with no Duke who nets `g` when the bluff stands and
  `-1` when caught is indifferent exactly when the average survival probability over the
  histories, weighted by the chance of each history under a false claim, is `1 / (1 + g)`.
-/

namespace CommittedCoup.BluffScaling

/-- Gain from challenging over passing for a rival, with the other rival challenging with
probability `qC` (so the false claim is caught by the other with probability `qC`). -/
def gain (β lf lt K L F T qC : ℚ) : ℚ :=
  (1 - qC) * (1 + K) * β * lf * F - (L - K) * lt * T

/-- The single odds scalar the decision depends on. -/
noncomputable def z (β lf lt K L : ℚ) : ℚ := (1 + K) * β * (lf / lt) / (L - K)

theorem challenge_gain_eq (β lf lt K L F T qC : ℚ) (hL : K < L) (hlt : 0 < lt) :
    gain β lf lt K L F T qC = (L - K) * lt * ((1 - qC) * z β lf lt K L * F - T) := by
  have h1 : L - K ≠ 0 := by linarith
  have h2 : lt ≠ 0 := hlt.ne'
  unfold gain z
  field_simp

/-- Challenging beats passing exactly when `(1 - qC) z F > T`. -/
theorem challenge_iff (β lf lt K L F T qC : ℚ) (hL : K < L) (hlt : 0 < lt) :
    0 < gain β lf lt K L F T qC ↔ T < (1 - qC) * z β lf lt K L * F := by
  rw [challenge_gain_eq β lf lt K L F T qC hL hlt]
  have : 0 < (L - K) * lt := mul_pos (by linarith) hlt
  constructor
  · intro h; have := (pos_iff_pos_of_mul_pos h).1 this; linarith
  · intro h; exact mul_pos this (by linarith)

/-- Two parameter sets with the same odds scalar make the same decision, whatever the
stakes. -/
theorem same_decision {β lf lt K L β' lf' lt' K' L' F T qC : ℚ} (hL : K < L) (hL' : K' < L')
    (hlt : 0 < lt) (hlt' : 0 < lt') (h : z β lf lt K L = z β' lf' lt' K' L') :
    0 < gain β lf lt K L F T qC ↔ 0 < gain β' lf' lt' K' L' F T qC := by
  rw [challenge_iff _ _ _ _ _ _ _ _ hL hlt, challenge_iff _ _ _ _ _ _ _ _ hL' hlt', h]

/-- The bluff frequency that gives odds scalar `z₀`. -/
theorem bluff_cutoff_scale (z₀ lf lt K L : ℚ) (hL : K < L) (hK : 0 < 1 + K) (hlf : 0 < lf)
    (hlt : 0 < lt) :
    z (z₀ * (L - K) / ((1 + K) * (lf / lt))) lf lt K L = z₀ := by
  have h1 : L - K ≠ 0 := by linarith
  have h2 : lt ≠ 0 := hlt.ne'
  have h3 : 1 + K ≠ 0 := hK.ne'
  have h4 : lf ≠ 0 := hlf.ne'
  unfold z
  field_simp

section claimant

variable {ι : Type*} (s : Finset ι)

/-- A claimant with no Duke nets `g` if the bluff stands and `-1` if caught. `P k` is the
chance of history `k` under a false claim, `S k` the chance the bluff stands then. -/
def claimantPayoff (P S : ι → ℚ) (g : ℚ) : ℚ := ∑ k ∈ s, P k * (g * S k - (1 - S k))

theorem claimant_indifferent_iff (P S : ι → ℚ) (g : ℚ) (hg : 0 < 1 + g) :
    claimantPayoff s P S g = 0 ↔ ∑ k ∈ s, P k * S k = (∑ k ∈ s, P k) / (1 + g) := by
  have e : claimantPayoff s P S g = (1 + g) * ∑ k ∈ s, P k * S k - ∑ k ∈ s, P k := by
    unfold claimantPayoff
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e, eq_div_iff hg.ne']
  constructor <;> intro h <;> linarith

/-- With no gain when the bluff stands, bluffing never pays. -/
theorem bluff_no_gain (P S : ι → ℚ) (hP : ∀ k ∈ s, 0 ≤ P k) (hS : ∀ k ∈ s, S k ≤ 1) :
    claimantPayoff s P S 0 ≤ 0 := by
  unfold claimantPayoff
  apply Finset.sum_nonpos
  intro k hk
  have := hP k hk
  have := hS k hk
  nlinarith

/-- With the history probabilities summing to one, the average chance the bluff is caught is
`g / (1 + g)`. -/
theorem caught_average (P S : ι → ℚ) (g : ℚ) (hg : 0 < 1 + g) (hP : ∑ k ∈ s, P k = 1)
    (h : claimantPayoff s P S g = 0) : ∑ k ∈ s, P k * (1 - S k) = g / (1 + g) := by
  have h' := (claimant_indifferent_iff s P S g hg).1 h
  rw [hP] at h'
  have : ∑ k ∈ s, P k * (1 - S k) = 1 - ∑ k ∈ s, P k * S k := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hP]
  rw [this, h']
  field_simp
  ring

end claimant

/-! ## Switch points and the mixed solution

A rival's decision at a history of likelihood ratio `λ = lf / lt` and a count with pass-side
weights `F` (false claims) and `T` (true claims) switches at the bluff frequency
`(L - K) T / ((1 + K) λ F)`. Two decisions flip at the same bluff frequency only when their
cross-ratios `T / (λ F)` coincide, so at a generic input exactly one decision flips. At that
decision the solved mixing probabilities are explicit. -/

/-- Bluff frequency at which a rival's decision switches. -/
noncomputable def switchPoint (K L lam F T : ℚ) : ℚ := (L - K) * T / ((1 + K) * lam * F)

/-- Challenging beats passing exactly above the switch point. -/
theorem challenge_iff_switch (β lam K L F T : ℚ) (hL : K < L) (hK : 0 < 1 + K) (hlam : 0 < lam)
    (hF : 0 < F) : T < (1 + K) * β * lam / (L - K) * F ↔ switchPoint K L lam F T < β := by
  have hd : 0 < (1 + K) * lam * F := by positivity
  have hLK : 0 < L - K := by linarith
  unfold switchPoint
  rw [div_lt_iff₀ hd, div_mul_eq_mul_div, lt_div_iff₀ hLK]
  constructor <;> intro h <;> nlinarith

/-- Two decisions flip at the same bluff frequency exactly when their cross-ratios coincide. -/
theorem switchPoint_eq_iff (K L lam F T lam' F' T' : ℚ) (hL : K < L) (hK : 0 < 1 + K)
    (hlam : 0 < lam) (hF : 0 < F) (hlam' : 0 < lam') (hF' : 0 < F') :
    switchPoint K L lam F T = switchPoint K L lam' F' T' ↔ T * (lam' * F') = T' * (lam * F) := by
  have h1 : (1 + K) * lam * F ≠ 0 := by positivity
  have h2 : (1 + K) * lam' * F' ≠ 0 := by positivity
  have h3 : L - K ≠ 0 := by linarith
  unfold switchPoint
  rw [div_eq_div_iff h1 h2]
  constructor
  · intro h
    have : (L - K) * (1 + K) * (T * (lam' * F') - T' * (lam * F)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h h3
      · linarith
    · linarith
  · intro h
    have : (L - K) * T * ((1 + K) * lam' * F') = (L - K) * (1 + K) * (T * (lam' * F')) := by ring
    have h' : (L - K) * T' * ((1 + K) * lam * F) = (L - K) * (1 + K) * (T' * (lam * F)) := by ring
    rw [this, h', h]

/-- First rival: with pass-side weights `a` (other rival passes) and `m` (other rival mixes)
and a true-claim weight `t`, indifference `z (a + (1 - y) m) = t` solves to `y`. -/
theorem mix_first (z a m t y : ℚ) (hm : z * m ≠ 0) (h : z * (a + (1 - y) * m) = t) :
    y = 1 + (z * a - t) / (z * m) := by
  have e : z * a - t = z * m * (y - 1) := by linear_combination h
  rw [e, mul_div_cancel_left₀ _ hm]; ring

/-- Second rival, whose true-claim weight is also cut by the first rival's mixing `x`. -/
theorem mix_second (z a m t u x : ℚ) (hm : z * m - u ≠ 0)
    (h : z * (a + (1 - x) * m) = t + (1 - x) * u) : x = 1 + (z * a - t) / (z * m - u) := by
  have e : z * a - t = (z * m - u) * (x - 1) := by linear_combination h
  rw [e, mul_div_cancel_left₀ _ hm]; ring

/-! ## Cognitive load on the observers

Under load an observer reads the tell with readability `ρ ∈ [0,1]`: with probability `ρ` they
see the true tell and otherwise a coin of bias `q`. A bluffer who is nervous at rate `b` and a
true claimant at rate `a` then look nervous at rates `ρ b + (1 - ρ) q` and `ρ a + (1 - ρ) q`.
Less readable tells carry less odds, and less odds raise the bluff frequency the observers
tolerate. -/

/-- The likelihood ratio an observer with readability `ρ` acts on. -/
noncomputable def seenRatio (ρ b a q : ℚ) : ℚ := (ρ * b + (1 - ρ) * q) / (ρ * a + (1 - ρ) * q)

/-- Noise alone carries no odds. -/
theorem seenRatio_zero (b a q : ℚ) (hq : 0 < q) : seenRatio 0 b a q = 1 := by
  unfold seenRatio; simp [hq.ne']

/-- Full readability is the true ratio. -/
theorem seenRatio_one (b a q : ℚ) : seenRatio 1 b a q = b / a := by
  unfold seenRatio; simp

/-- When bluffers look nervous at least as often as true claimants, readability raises the ratio. -/
theorem seenRatio_mono {ρ ρ' b a q : ℚ} (hρ : 0 ≤ ρ) (hρρ : ρ ≤ ρ') (hρ' : ρ' ≤ 1)
    (hab : a ≤ b) (ha : 0 < a) (hq : 0 < q) : seenRatio ρ b a q ≤ seenRatio ρ' b a q := by
  have h1 : 0 < ρ * a + (1 - ρ) * q := by
    have : 0 ≤ ρ * a := mul_nonneg hρ ha.le
    rcases hρ.lt_or_eq with h | h
    · nlinarith [mul_pos h ha, mul_nonneg (sub_nonneg.2 (hρρ.trans hρ')) hq.le]
    · subst h; nlinarith
  have h2 : 0 < ρ' * a + (1 - ρ') * q := by
    rcases (hρ.trans hρρ).lt_or_eq with h | h
    · nlinarith [mul_pos h ha, mul_nonneg (sub_nonneg.2 hρ') hq.le]
    · rw [← h]; nlinarith
  unfold seenRatio
  rw [div_le_div_iff₀ h1 h2]
  nlinarith [mul_nonneg (sub_nonneg.2 hρρ) (mul_nonneg hq.le (sub_nonneg.2 hab))]

/-- A larger likelihood ratio lowers the bluff frequency at which a rival switches to
challenging. -/
theorem switchPoint_antitone {K L lam lam' F T : ℚ} (hK : 0 < 1 + K) (hKL : K ≤ L)
    (hlam : 0 < lam) (hle : lam ≤ lam') (hF : 0 < F) (hT : 0 ≤ T) :
    switchPoint K L lam' F T ≤ switchPoint K L lam F T := by
  unfold switchPoint
  have hnum : 0 ≤ (L - K) * T := mul_nonneg (by linarith) hT
  apply div_le_div_of_nonneg_left hnum (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hK.le) hF.le

/-- Cognitive load on the observers (lower readability) raises the bluff frequency they
tolerate before challenging. -/
theorem load_raises_switch {ρ ρ' b a q K L F T : ℚ} (hρ : 0 ≤ ρ) (hρρ : ρ ≤ ρ') (hρ' : ρ' ≤ 1)
    (hab : a ≤ b) (ha : 0 < a) (hq : 0 < q) (hK : 0 < 1 + K) (hKL : K ≤ L) (hF : 0 < F)
    (hT : 0 ≤ T) (hpos : 0 < seenRatio ρ b a q) :
    switchPoint K L (seenRatio ρ' b a q) F T ≤ switchPoint K L (seenRatio ρ b a q) F T :=
  switchPoint_antitone hK hKL hpos (seenRatio_mono hρ hρρ hρ' hab ha hq) hF hT

end CommittedCoup.BluffScaling
