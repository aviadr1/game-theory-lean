module

public import research.IntervalUrns.LaminarAndConjectures
public import research.IntervalUrns.CoupConjectures
public import research.IntervalUrns.SlotProof
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Statements of the interval-urn paper which had no single formal counterpart

`docs/research/IntervalUrns/paper.tex` states its results for weights on
assignments. This file records, in that language, the statements whose formal
proofs were previously spread over several declarations or were missing:

* `criterion_slice_compare`: part (b) of the criterion "from two urns to all
  urns", for an arbitrary class of laws;
* `criterion_pinned_bit_compare`: pinning a threshold bit of another urn, for
  an arbitrary class of laws;
* `two_urn_rr2`, `two_urn_cov_nonpos` and `tilted_slice_compare`: the two-urn
  inequality, its covariance corollary and stochastic monotonicity in one
  count, for the tilted urn law itself;
* `occupation_fields_CNA` and `occupation_fields_positive_cov`: external fields
  on the occupation indicators;
* `internal_zero_positive_cov`: conditioning on a set of counts which is not an
  interval;
* `not_ordered_positive_cov_indicators`: every nonnegative weight which is not
  log-concave without internal zeros destroys negative association.

The slot theorem is `IntervalUrns.tilted_slot_CNA` in `SlotProof.lean`, and
part (a) of the criterion is `IntervalUrns.Conjectures.count_NA_of_cross_urn_rr2`.
-/

namespace IntervalUrns.PaperStatements

open IntervalUrns FederMihail

/-- **From two urns to all urns, part (b).** Let `C` be a class of nonnegative
laws on assignments which is closed under threshold restrictions of single urns
and whose two-urn tables are `RR2`. Then for every law `w` in `C`, every urn `u`,
every increasing test `f` of the other urns and all `l ≤ k`,
`w(B_u = l) * w[f; B_u = k] ≤ w(B_u = k) * w[f; B_u = l]`. -/
theorem criterion_slice_compare {m n : ℕ} (C : ((Fin m → Fin n) → ℝ) → Prop)
    (nn : ∀ w, C w → ∀ a, 0 ≤ w a)
    (closed : ∀ w, C w → ∀ i : CountBit m n, ∀ b : Bool, C (pin reaches w i b))
    (hrr2 : ∀ w, C w → ∀ u v : Fin n, u ≠ v →
      Conjectures.RR2
        (fun i j => ∑ a : Fin m → Fin n, if occupancy a u = i ∧ occupancy a v = j then w a else 0))
    (w : (Fin m → Fin n) → ℝ) (hw : C w) (u : Fin n) (I : Finset (Fin n)) (hu : u ∉ I)
    (f : Counts n → ℝ) (hf : localTest I f) {l k : ℕ} (hlk : l ≤ k) :
    (∑ a, if occupancy a u = l then w a else 0) *
        (∑ a, if occupancy a u = k then w a * f (occupancy a) else 0) ≤
      (∑ a, if occupancy a u = k then w a else 0) *
        (∑ a, if occupancy a u = l then w a * f (occupancy a) else 0) :=
  exact_count_compare_of_cells C nn closed
    (fun q hq u v huv i₁ i₂ j₁ j₂ hi hj => hrr2 q hq u v huv i₁ i₂ j₁ j₂ hi hj)
    w hw u I hu f hf hlk

/-- **Comparison of two slices.** Let `C` be a class of nonnegative laws on
assignments which is closed under threshold restrictions of single urns and
whose two-urn tables are `RR2`. Let `w` be in `C`, let `u` be an urn and `l ≤ k`,
and let `F` be a function of assignments which is increasing from the slice
`B_u = k` to the slice `B_u = l` in the threshold bits of the other urns:
`F x ≤ F y` whenever `w x > 0`, `B_u(x) = k`, `w y > 0`, `B_u(y) = l` and every
threshold bit of another urn set by `x` is set by `y`. Then
`w(B_u = l) * w[F; B_u = k] ≤ w(B_u = k) * w[F; B_u = l]`. Part (b) of the
criterion, `criterion_slice_compare`, is the case of an increasing function of
the counts of the other urns. -/
theorem criterion_slice_compare_bits {m n : ℕ} (C : ((Fin m → Fin n) → ℝ) → Prop)
    (nn : ∀ w, C w → ∀ a, 0 ≤ w a)
    (closed : ∀ w, C w → ∀ i : CountBit m n, ∀ b : Bool, C (pin reaches w i b))
    (hrr2 : ∀ w, C w → ∀ u v : Fin n, u ≠ v →
      Conjectures.RR2
        (fun i j => ∑ a : Fin m → Fin n, if occupancy a u = i ∧ occupancy a v = j then w a else 0))
    (w : (Fin m → Fin n) → ℝ) (hw : C w) (u : Fin n) {l k : ℕ} (hlk : l ≤ k)
    (F : (Fin m → Fin n) → ℝ)
    (mono : ∀ x y, 0 < w x → occupancy x u = k → 0 < w y → occupancy y u = l →
      (∀ j : CountBit m n, j.1 ≠ u → reaches x j ≤ reaches y j) → F x ≤ F y) :
    (∑ a, if occupancy a u = l then w a else 0) *
        (∑ a, if occupancy a u = k then w a * F a else 0) ≤
      (∑ a, if occupancy a u = k then w a else 0) *
        (∑ a, if occupancy a u = l then w a * F a else 0) :=
  exact_bits_compare_of_cells C nn closed
    (fun q hq u v huv i₁ i₂ j₁ j₂ hi hj => hrr2 q hq u v huv i₁ i₂ j₁ j₂ hi hj)
    w hw u hlk F mono

/-- **Pinning a bit of another urn.** Let `C` be a class of nonnegative laws on
assignments which is closed under threshold restrictions of single urns and
whose two-urn tables are `RR2`. Let `q` be in `C`, let `i = (u, t)` be a
threshold bit of urn `u` (the bit `1{B_u > t}`), and let `F` be a function of
assignments which is increasing in a set `L` of threshold bits of urns other
than `u`: whenever `q x > 0`, `q y > 0` and every bit of `L` set by `x` is set by
`y`, `F x ≤ F y`. Then the weight pinned to `B_u > t` has the smaller mean of
`F`, and the weight pinned to `B_u ≤ t` has the larger one. In cross-multiplied
form, which needs no assumption on the masses of the two pinned weights,
`q(B_u ≤ t) * q[F; B_u > t] ≤ q(B_u > t) * q[F; B_u ≤ t]`; this is what
`below (pin reaches q i true) (pin reaches q i false) F` unfolds to. -/
theorem criterion_pinned_bit_compare {m n : ℕ} (C : ((Fin m → Fin n) → ℝ) → Prop)
    (nn : ∀ w, C w → ∀ a, 0 ≤ w a)
    (closed : ∀ w, C w → ∀ i : CountBit m n, ∀ b : Bool, C (pin reaches w i b))
    (hrr2 : ∀ w, C w → ∀ u v : Fin n, u ≠ v →
      Conjectures.RR2
        (fun i j => ∑ a : Fin m → Fin n, if occupancy a u = i ∧ occupancy a v = j then w a else 0))
    (q : (Fin m → Fin n) → ℝ) (hq : C q) (i : CountBit m n) (L : Finset (CountBit m n))
    (hL : ∀ j ∈ L, j.1 ≠ i.1) (F : (Fin m → Fin n) → ℝ) (hF : across reaches L q q F) :
    below (pin reaches q i true) (pin reaches q i false) F :=
  pinned_bit_compare_of_cells C nn closed
    (fun q hq u v huv i₁ i₂ j₁ j₂ hi hj => hrr2 q hq u v huv i₁ i₂ j₁ j₂ hi hj)
    q hq i L hL F hF

/-- **The two-urn inequality.** For independent balls with nonnegative
probabilities `p` and nonnegative log-concave occupancy weights without internal
zeros, the joint table `M x y = w(B_u = x, B_v = y)` of the counts of two
distinct urns satisfies the reverse `2 × 2` inequality
`M i j * M k l ≤ M i l * M k j` for all `k ≤ i` and `l ≤ j`. -/
theorem two_urn_rr2 {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ e j, 0 ≤ p e j)
    (w : Fin n → ℕ → ℝ) (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (u v : Fin n) (huv : u ≠ v) {i j k l : ℕ} (hi : k ≤ i) (hj : l ≤ j) :
    (∑ a, if occupancy a u = i ∧ occupancy a v = j then mass p w a else 0) *
        (∑ a, if occupancy a u = k ∧ occupancy a v = l then mass p w a else 0) ≤
      (∑ a, if occupancy a u = i ∧ occupancy a v = l then mass p w a else 0) *
        (∑ a, if occupancy a u = k ∧ occupancy a v = j then mass p w a else 0) :=
  count_minors_of_orientation_bounds orientation_bound p hp w hw hn u v huv i j k l hi hj

/-- **Two urns are negatively correlated.** Under the hypotheses of the two-urn
inequality, increasing functions of the counts of two distinct urns have
nonpositive covariance. -/
theorem two_urn_cov_nonpos {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ e j, 0 ≤ p e j)
    (w : Fin n → ℕ → ℝ) (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (u v : Fin n) (huv : u ≠ v) (α β : ℕ → ℝ) (hα : Monotone α) (hβ : Monotone β) :
    negCov (mass p w) (fun a => α (occupancy a u)) (fun a => β (occupancy a v)) :=
  tilted_count_NA m n p hp w hn hw {u} {v} (Finset.disjoint_singleton.mpr huv)
    (fun x => α (x u)) (fun x => β (x v))
    ⟨fun _ _ h => hα (h u), fun _ _ h => congrArg α (h u (Finset.mem_singleton_self u))⟩
    ⟨fun _ _ h => hβ (h v), fun _ _ h => congrArg β (h v (Finset.mem_singleton_self v))⟩

/-- **Stochastic monotonicity in one count.** For independent balls with
nonnegative probabilities `p` and nonnegative log-concave occupancy weights
without internal zeros, every urn `u`, every increasing test `f` of urns other
than `u` and all `l ≤ k`,
`w(B_u = l) * w[f; B_u = k] ≤ w(B_u = k) * w[f; B_u = l]`: the conditional mean of
`f` given `B_u = k` is nonincreasing in `k`. This is `criterion_slice_compare`
for the class of all tilted laws with the same `p`, whose two-urn tables are
`RR2` by `two_urn_rr2`. -/
theorem tilted_slice_compare {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ e j, 0 ≤ p e j)
    (w : Fin n → ℕ → ℝ) (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (u : Fin n) (I : Finset (Fin n)) (hu : u ∉ I)
    (f : Counts n → ℝ) (hf : localTest I f) {l k : ℕ} (hlk : l ≤ k) :
    (∑ a, if occupancy a u = l then mass p w a else 0) *
        (∑ a, if occupancy a u = k then mass p w a * f (occupancy a) else 0) ≤
      (∑ a, if occupancy a u = k then mass p w a else 0) *
        (∑ a, if occupancy a u = l then mass p w a * f (occupancy a) else 0) := by
  let C : ((Fin m → Fin n) → ℝ) → Prop := fun law =>
    ∃ q : Fin n → ℕ → ℝ, (∀ j k, 0 ≤ q j k) ∧ (∀ j, Ordered (q j)) ∧ law = mass p q
  refine criterion_slice_compare C ?_ ?_ ?_ (mass p w) ⟨w, hn, hw, rfl⟩ u I hu f hf hlk
  · rintro _ ⟨q, hq, _, rfl⟩ a
    exact mul_nonneg (Finset.prod_nonneg fun z _ => hp ..) (Finset.prod_nonneg fun z _ => hq ..)
  · rintro _ ⟨q, hq, hc, rfl⟩ i b
    exact pin_tilt p q hq hc i b
  · rintro _ ⟨q, hq, hc, rfl⟩ u v huv i₁ i₂ j₁ j₂ hi hj
    exact (mul_comm _ _).trans_le ((two_urn_rr2 p hp q hq hc u v huv hi hj).trans_eq (mul_comm _ _))

/-- The tilt of one urn by an external field `W` on its occupation indicator. -/
def fieldTilt (W : ℝ) (k : ℕ) : ℝ := if k = 0 then 1 else W

theorem fieldTilt_nonneg {W : ℝ} (hW : 0 ≤ W) (k : ℕ) : 0 ≤ fieldTilt W k := by
  unfold fieldTilt; split_ifs <;> simp [hW]

/-- The field tilt is log-concave with no internal zeros exactly in the range
`W = 0` or `1 ≤ W`. -/
theorem fieldTilt_ordered {W : ℝ} (hW : W = 0 ∨ 1 ≤ W) : Ordered (fieldTilt W) := by
  intro i j hij
  have succ (k : ℕ) : fieldTilt W (k + 1) = W := by simp [fieldTilt]
  rw [succ, succ]
  unfold fieldTilt
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · simp [hi, hj, mul_comm]
  · simp only [hi, hj, ite_true, ite_false, one_mul]
    rcases hW with rfl | hW
    · simp
    · nlinarith
  · omega
  · simp [hi, hj]

/-- The occupation indicator of an urn, as a report. -/
def occupied01 (k : ℕ) : ℕ := min k 1

theorem occupied01_monotone : Monotone occupied01 := fun _ _ h => min_le_min_right 1 h

/-- **External fields on occupation indicators.** If every field `W j` is `0` or
at least `1`, the occupation indicators `1{B_j ≥ 1}` are conditionally negatively
associated under the law with weight `∏_e p_{e,σ(e)} ∏_j W_j^{1{B_j ≥ 1}}`:
after conditioning on the indicators of any set `C` of urns, increasing tests of
disjoint sets of indicators have nonpositive covariance. -/
theorem occupation_fields_CNA {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ e j, 0 ≤ p e j)
    (W : Fin n → ℝ) (hW : ∀ j, W j = 0 ∨ 1 ≤ W j)
    (C I J : Finset (Fin n)) (v : Counts n) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCov (mass p (restrictBins (fun j => fieldTilt (W j)) (fun _ => occupied01) C v))
      (f ∘ report (fun _ => occupied01) ∘ occupancy)
      (g ∘ report (fun _ => occupied01) ∘ occupancy) := by
  have hW0 : ∀ j, 0 ≤ W j := fun j => by
    rcases hW j with h | h
    · simp [h]
    · linarith
  exact interval_report_CNA m n p hp (fun j => fieldTilt (W j))
    (fun j k => fieldTilt_nonneg (hW0 j) k) (fun j => fieldTilt_ordered (hW j))
    (fun _ => occupied01) (fun _ => occupied01_monotone) C I J v hIJ f g hf hg

/-- **Fields in `(0, 1)` can destroy negative association.** Two balls and three
urns: ball `0` is uniform on urns `{0, 1}` and ball `1` is uniform on urns
`{0, 2}`. With a field `0 < W < 1` on the occupation indicator of urn `0` and no
field on the other urns, the occupation indicators of urns `1` and `2` are
strictly positively correlated. -/
theorem occupation_fields_positive_cov (W : ℝ) (h0 : 0 < W) (h1 : W < 1) :
    ∃ p : Fin 2 → Fin 3 → ℝ, (∀ e j, 0 ≤ p e j) ∧
      ¬ negCov (mass p (fun j => fieldTilt (if j = 0 then W else 1)))
        (fun a => if 1 ≤ occupancy a 1 then (1 : ℝ) else 0)
        (fun a => if 1 ≤ occupancy a 2 then (1 : ℝ) else 0) := by
  let p : Fin 2 → Fin 3 → ℝ := fun e j =>
    if e = 0 then (if j = 0 ∨ j = 1 then 1 else 0)
    else (if j = 0 ∨ j = 2 then 1 else 0)
  refine ⟨p, fun e j => by dsimp only [p]; split_ifs <;> norm_num, ?_⟩
  intro hnc
  unfold negCov at hnc
  let e : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 :=
    { toFun := fun a => (a 0, a 1)
      invFun := fun xy u => if u = 0 then xy.1 else xy.2
      left_inv := fun a => by funext u; fin_cases u <;> simp
      right_inv := fun ⟨x, y⟩ => by simp }
  have hocc (x y : Fin 3) (j : Fin 3) :
      occupancy (e.symm (x, y)) j = (if x = j then 1 else 0) + (if y = j then 1 else 0) := by
    unfold occupancy
    rw [Finset.card_filter, Fin.sum_univ_two]
    simp [e]
  have hmass (x y : Fin 3) :
      mass p (fun j => fieldTilt (if j = 0 then W else 1)) (e.symm (x, y)) =
        if x = 0 ∧ y = 0 then W else if x = 0 ∧ y = 2 then W
        else if x = 1 ∧ y = 0 then W else if x = 1 ∧ y = 2 then 1 else 0 := by
    unfold mass
    simp only [hocc, Fin.prod_univ_two, Fin.prod_univ_three]
    fin_cases x <;> fin_cases y <;> norm_num [e, p, fieldTilt]
  rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm,
      ← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm] at hnc
  simp only [Fintype.sum_prod_type, hmass, hocc, Fin.sum_univ_three] at hnc
  norm_num at hnc
  nlinarith [mul_pos h0 (sub_pos.mpr h1)]

/-- **Internal zeros can destroy negative association.** Three balls, uniform on
three urns, conditioned on urn `0` being empty or containing all three balls
(a set of counts which is not an interval): the occupation indicators of urns
`1` and `2` are strictly positively correlated. -/
theorem internal_zero_positive_cov :
    ¬ negCov (mass (fun (_ : Fin 3) (_ : Fin 3) => (1 : ℝ))
        (fun j k => if j = 0 then (if k = 0 ∨ k = 3 then 1 else 0) else 1))
      (fun a => if 1 ≤ occupancy a 1 then (1 : ℝ) else 0)
      (fun a => if 1 ≤ occupancy a 2 then (1 : ℝ) else 0) := by
  intro hnc
  unfold negCov at hnc
  let e : (Fin 3 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 :=
    { toFun := fun a => (a 0, a 1, a 2)
      invFun := fun xyz u => if u = 0 then xyz.1 else if u = 1 then xyz.2.1 else xyz.2.2
      left_inv := fun a => by funext u; fin_cases u <;> simp
      right_inv := fun ⟨x, y, z⟩ => by simp }
  have hocc (x y z : Fin 3) (j : Fin 3) :
      occupancy (e.symm (x, y, z)) j =
        (if x = j then 1 else 0) + (if y = j then 1 else 0) + (if z = j then 1 else 0) := by
    unfold occupancy
    rw [Finset.card_filter, Fin.sum_univ_three]
    simp [e]
  rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm,
      ← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm] at hnc
  simp only [Fintype.sum_prod_type, mass, hocc, Fin.sum_univ_three, Fin.prod_univ_three] at hnc
  norm_num at hnc

/-- **Admissibility is necessary.** Let `w` be a nonnegative sequence which is
not log-concave without internal zeros (not `Ordered`). Then there are a number
`m` of balls and nonnegative `p : Fin m → Fin 3 → ℝ` such that, with weight `w`
on the count of urn `0` and weight `1` on urns `1` and `2`, the law has positive
total mass and the occupation indicators `1{B_1 ≥ 1}` and `1{B_2 ≥ 1}` are
strictly positively correlated. -/
theorem not_ordered_positive_cov_indicators (w : ℕ → ℝ) (hw0 : ∀ k, 0 ≤ w k)
    (hw : ¬ Ordered w) :
    ∃ (m : ℕ) (p : Fin m → Fin 3 → ℝ), (∀ e j, 0 ≤ p e j) ∧
      0 < ∑ a, mass p (fun j => if j = 0 then w else fun _ => 1) a ∧
      ¬ negCov (mass p (fun j => if j = 0 then w else fun _ => 1))
        (fun a => if 1 ≤ occupancy a 1 then (1 : ℝ) else 0)
        (fun a => if 1 ≤ occupancy a 2 then (1 : ℝ) else 0) := by
  have hW : (fun j : Fin 3 => if j = 0 then w else fun _ => 1) =
      Function.update (fun _ _ => 1) (0 : Fin 3) w := by
    funext j
    by_cases h : j = 0 <;> simp [h]
  rw [hW]
  rcases CoupConjectures.not_ordered_cases hw0 hw with
    ⟨k, hk⟩ | ⟨a, c, hac, ha, hc, hzero⟩
  · -- `w (k + 1) ^ 2 < w k * w (k + 2)`: four assignments, indexed by the two indicators.
    obtain ⟨p, hp, A, h1, h2, hsum⟩ := CoupConjectures.convexity_witness w k
    have hZ : (∑ x, mass p (Function.update (fun _ _ => 1) (0 : Fin 3) w) x) =
        w (k + 2) + 2 * w (k + 1) + w k := by
      have h := hsum (fun _ => 1)
      simp only [mul_one] at h
      rw [h]
      simp [Fintype.sum_prod_type]
      ring
    have hS1 : (∑ x, mass p (Function.update (fun _ _ => 1) (0 : Fin 3) w) x *
        (if 1 ≤ occupancy x 1 then (1 : ℝ) else 0)) = w (k + 1) + w k := by
      rw [hsum]
      simp [Fintype.sum_prod_type, h1]
      ring
    have hS2 : (∑ x, mass p (Function.update (fun _ _ => 1) (0 : Fin 3) w) x *
        (if 1 ≤ occupancy x 2 then (1 : ℝ) else 0)) = w (k + 1) + w k := by
      rw [hsum]
      simp [Fintype.sum_prod_type, h2]
      ring
    have hS12 : (∑ x, mass p (Function.update (fun _ _ => 1) (0 : Fin 3) w) x *
        ((if 1 ≤ occupancy x 1 then (1 : ℝ) else 0) *
          (if 1 ≤ occupancy x 2 then (1 : ℝ) else 0))) = w k := by
      rw [hsum]
      simp [Fintype.sum_prod_type, h1, h2]
    have hk0 : 0 < w k := by
      rcases (hw0 k).eq_or_lt with h | h
      · rw [← h, zero_mul] at hk
        exact absurd hk (not_lt.mpr (mul_self_nonneg _))
      · exact h
    refine ⟨k + 2, p, hp, ?_, ?_⟩
    · rw [hZ]
      linarith [hw0 (k + 1), hw0 (k + 2)]
    · intro hnc
      unfold negCov at hnc
      rw [hZ, hS1, hS2, hS12] at hnc
      nlinarith
  · -- An internal zero between `a` and `c`: two assignments.
    obtain ⟨p, hp, x₀, x₁, h01, h02, h11, h12, hsum⟩ :=
      CoupConjectures.gap_witness w a c hac hzero
    have hfree : 1 ≤ c - a - 1 := by omega
    have hZ : (∑ x, mass p (Function.update (fun _ _ => 1) (0 : Fin 3) w) x) = w c + w a := by
      have h := hsum (fun _ => 1)
      simpa only [mul_one] using h
    have hS1 : (∑ x, mass p (Function.update (fun _ _ => 1) (0 : Fin 3) w) x *
        (if 1 ≤ occupancy x 1 then (1 : ℝ) else 0)) = w a := by
      rw [hsum]
      simp [h01, h11]
    have hS2 : (∑ x, mass p (Function.update (fun _ _ => 1) (0 : Fin 3) w) x *
        (if 1 ≤ occupancy x 2 then (1 : ℝ) else 0)) = w a := by
      rw [hsum]
      simp [h02, h12, hfree]
    have hS12 : (∑ x, mass p (Function.update (fun _ _ => 1) (0 : Fin 3) w) x *
        ((if 1 ≤ occupancy x 1 then (1 : ℝ) else 0) *
          (if 1 ≤ occupancy x 2 then (1 : ℝ) else 0))) = w a := by
      rw [hsum]
      simp [h01, h02, h11, h12, hfree]
    refine ⟨c, p, hp, ?_, ?_⟩
    · rw [hZ]
      linarith
    · intro hnc
      unfold negCov at hnc
      rw [hZ, hS1, hS2, hS12] at hnc
      nlinarith [mul_pos ha hc]

end IntervalUrns.PaperStatements
