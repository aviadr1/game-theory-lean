module

public import research.IntervalUrns.LaminarAndConjectures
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
* `occupation_fields_CNA` and `occupation_fields_positive_cov`: external fields
  on the occupation indicators;
* `internal_zero_positive_cov`: conditioning on a set of counts which is not an
  interval.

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

end IntervalUrns.PaperStatements
