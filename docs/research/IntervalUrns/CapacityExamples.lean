module

public import research.IntervalUrns.CapacityBasics
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# What fails for bins with capacities (Example `ex:eight` of the interval-urn paper)

Four balls and four bins of capacity one. Ball `e` is uniform on the two bins
`{0, 2}`, `{0, 3}`, `{1, 3}`, `{1, 2}` for `e = 0, 1, 2, 3` (the paper counts from
one). Exactly two assignments respect the capacities. The edge indicators
`1{σ(0) = 0}` and `1{σ(2) = 1}` agree and are fair coins, so they are positively
correlated. If balls `0`, `2` have size one and balls `1`, `3` have size zero, the
total sizes in bins `0` and `1` are positively correlated as well.
-/

namespace IntervalUrns.Capacity.Eight

open IntervalUrns

/-- Ball `e` may go to bin `j`: the edges of a cycle of length eight. -/
def allowed (e j : Fin 4) : Prop :=
  (e = 0 ∧ (j = 0 ∨ j = 2)) ∨ (e = 1 ∧ (j = 0 ∨ j = 3)) ∨
    (e = 2 ∧ (j = 1 ∨ j = 3)) ∨ (e = 3 ∧ (j = 1 ∨ j = 2))

instance : DecidableRel allowed := fun _ _ => by unfold allowed; infer_instance

/-- Each ball is uniform on its two bins. -/
noncomputable def p (e j : Fin 4) : ℝ := if allowed e j then 1 / 2 else 0

/-- Every bin has capacity one. -/
noncomputable def w (_ : Fin 4) (k : ℕ) : ℝ := if k ≤ 1 then 1 else 0

/-- The assignment `(1, 4, 2, 3)` of the paper. -/
def first : Fin 4 → Fin 4 := ![0, 3, 1, 2]

/-- The assignment `(3, 1, 4, 2)` of the paper. -/
def second : Fin 4 → Fin 4 := ![2, 0, 3, 1]

/-- Total size of the balls in bin `j` if ball `e` has size `s e`. -/
def sizedLoad (s : Fin 4 → ℝ) (a : Fin 4 → Fin 4) (j : Fin 4) : ℝ :=
  ∑ e, if a e = j then s e else 0

/-- Balls `0` and `2` have size one, balls `1` and `3` have size zero. -/
def size (e : Fin 4) : ℝ := if e = 0 ∨ e = 2 then 1 else 0

theorem respects_iff : ∀ a : Fin 4 → Fin 4,
    ((∀ e, allowed e (a e)) ∧ ∀ j, occupancy a j ≤ 1) ↔ a = first ∨ a = second := by
  unfold occupancy
  decide +kernel

theorem first_ne_second : first ≠ second := by decide

/-- Exactly two assignments have positive weight, and their weights are equal. -/
theorem mass_eq (a : Fin 4 → Fin 4) :
    mass p w a = if a = first ∨ a = second then 1 / 16 else 0 := by
  rw [← if_congr (respects_iff a) rfl rfl]
  unfold mass p w
  split_ifs with h
  · simp only [h.1, h.2, ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · rcases not_and_or.mp h with h | h
    · obtain ⟨e, he⟩ := not_forall.mp h
      rw [Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he), zero_mul]
    · obtain ⟨j, hj⟩ := not_forall.mp h
      have : ∏ j, (if occupancy a j ≤ 1 then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
      rw [this, mul_zero]

theorem sum_mass_mul (F : (Fin 4 → Fin 4) → ℝ) :
    ∑ a, mass p w a * F a = (F first + F second) / 16 := by
  have h (a : Fin 4 → Fin 4) : mass p w a * F a =
      (if a = first then F a / 16 else 0) + (if a = second then F a / 16 else 0) := by
    rw [mass_eq]
    by_cases h1 : a = first
    · simp only [h1, first_ne_second, true_or, ite_true, ite_false]
      ring
    · by_cases h2 : a = second
      · simp only [h2, first_ne_second.symm, or_true, ite_true, ite_false]
        ring
      · simp only [h1, h2, or_self, ite_false]
        ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem total_mass : ∑ a, mass p w a = 1 / 8 := by
  have h := sum_mass_mul fun _ => 1
  simp only [mul_one] at h
  rw [h]
  norm_num

/-- Every load is one on the two assignments of positive weight. -/
theorem load_eq_one (a : Fin 4 → Fin 4) (ha : 0 < mass p w a) (j : Fin 4) :
    occupancy a j = 1 := by
  have h : a = first ∨ a = second := by
    by_contra h
    rw [mass_eq, ite_eq_right h] at ha
    exact ha.false
  rcases h with rfl | rfl <;> revert j <;> unfold occupancy <;> decide

theorem values : first 0 = 0 ∧ first 1 = 3 ∧ first 2 = 1 ∧ first 3 = 2 ∧
    second 0 = 2 ∧ second 1 = 0 ∧ second 2 = 3 ∧ second 3 = 1 := by decide

/-- **Edges can be positively correlated.** The indicators of the edges `(0, 0)` and
`(2, 1)`, which share neither ball nor bin, each have probability `1/2`, and so has
their product. -/
theorem edge_means :
    mean (mass p w) (fun a => if a 0 = 0 then 1 else 0) = 1 / 2 ∧
    mean (mass p w) (fun a => if a 2 = 1 then 1 else 0) = 1 / 2 ∧
    mean (mass p w) (fun a => (if a 0 = 0 then 1 else 0) * (if a 2 = 1 then 1 else 0)) =
      1 / 2 := by
  obtain ⟨h0, h1, h2, h3, k0, k1, k2, k3⟩ := values
  unfold mean
  refine ⟨?_, ?_, ?_⟩ <;> rw [sum_mass_mul, total_mass] <;> simp only [h0, h2, k0, k2] <;>
    norm_num [show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide]

/-- The edge indicators are not negatively correlated, hence not NA. -/
theorem edges_positive_cov :
    ¬ negCov (mass p w) (fun a => if a 0 = 0 then 1 else 0) (fun a => if a 2 = 1 then 1 else 0) := by
  obtain ⟨h0, h1, h2, h3, k0, k1, k2, k3⟩ := values
  unfold negCov
  rw [sum_mass_mul, sum_mass_mul, sum_mass_mul, total_mass]
  simp only [h0, h2, k0, k2]
  norm_num [show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide]

theorem sizedLoad_values : sizedLoad size first 0 = 1 ∧ sizedLoad size first 1 = 1 ∧
    sizedLoad size second 0 = 0 ∧ sizedLoad size second 1 = 0 := by
  obtain ⟨h0, h1, h2, h3, k0, k1, k2, k3⟩ := values
  unfold sizedLoad size
  simp only [Fin.sum_univ_four, h0, h1, h2, h3, k0, k1, k2, k3]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [show (3 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 0 by decide, show (0 : Fin 4) ≠ 1 by decide,
      show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 1 by decide,
      show (1 : Fin 4) ≠ 2 by decide, show (3 : Fin 4) ≠ 2 by decide]

/-- **Loads of balls with sizes can be positively correlated.** With balls `0`, `2` of
size one and balls `1`, `3` of size zero, the total sizes in bins `0` and `1` are not
negatively correlated. -/
theorem sized_loads_positive_cov :
    ¬ negCov (mass p w) (fun a => sizedLoad size a 0) (fun a => sizedLoad size a 1) := by
  obtain ⟨h0, h1, k0, k1⟩ := sizedLoad_values
  unfold negCov
  rw [sum_mass_mul, sum_mass_mul, sum_mass_mul, total_mass]
  simp only [h0, h1, k0, k1]
  norm_num

end IntervalUrns.Capacity.Eight
