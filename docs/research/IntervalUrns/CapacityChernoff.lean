module

public import research.IntervalUrns.CapacityBasics
public import MathlibSolutions.CompetingUrns.TiltedCountNA
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

/-!
# Chernoff bounds for bins with capacities (Corollary `cor:chernoff`)

For admissible weights and functions `h_j : ℕ → [0, 1]`, all nondecreasing or all
nonincreasing, the sum `S = ∑_j h_j(B_j)` has a moment generating function bounded by
the product of those of its terms, and it satisfies the bounds of Chernoff and
Hoeffding with the constants known for independent variables.
-/

namespace IntervalUrns.Capacity

open IntervalUrns

section Finite

variable {Ω : Type*} [Fintype Ω]

/-- Hoeffding's lemma for a finite weight: a function with values in `[0, 1]`. -/
theorem mean_exp_centered_le {μ : Ω → ℝ} (hμ : ∀ a, 0 ≤ μ a) (hpos : 0 < ∑ a, μ a)
    (g : Ω → ℝ) (hg : ∀ a, g a ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mean μ (fun a => Real.exp (t * (g a - mean μ g))) ≤ Real.exp (t ^ 2 / 8) := by
  classical
  let _ : MeasurableSpace Ω := ⊤
  let Z := ∑ a, μ a
  have hq (a : Ω) : 0 ≤ μ a / Z := div_nonneg (hμ a) hpos.le
  let P : PMF Ω := PMF.ofFintype (fun a => ENNReal.ofReal (μ a / Z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => hq a, ← Finset.sum_div, div_self hpos.ne',
      ENNReal.ofReal_one])
  have int (f : Ω → ℝ) : ∫ a, f a ∂P.toMeasure = mean μ f := by
    rw [PMF.integral_eq_sum]
    unfold mean
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [P, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq a), smul_eq_mul, Z]
    ring
  have H := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := P.toMeasure) (X := g)
    (a := 0) (b := 1) (measurable_of_finite g).aemeasurable (Filter.Eventually.of_forall hg)
  have H' := H.mgf_le t
  unfold ProbabilityTheory.mgf at H'
  rw [int, int] at H'
  refine H'.trans_eq (congrArg Real.exp ?_)
  norm_num
  ring

/-- The convexity bound behind Chernoff's inequality. -/
theorem mean_exp_le {μ : Ω → ℝ} (hμ : ∀ a, 0 ≤ μ a) (hpos : 0 < ∑ a, μ a)
    (g : Ω → ℝ) (hg : ∀ a, g a ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mean μ (fun a => Real.exp (t * g a)) ≤ Real.exp (mean μ g * (Real.exp t - 1)) := by
  have h (a : Ω) : Real.exp (t * g a) ≤ 1 + (Real.exp t - 1) * g a := by
    have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ t)
      (sub_nonneg.mpr (hg a).2) (hg a).1 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
    rw [mul_comm t]
    linarith
  calc _ ≤ mean μ (fun a => 1 + (Real.exp t - 1) * g a) := mean_mono hμ h
    _ = mean μ g * (Real.exp t - 1) + 1 := by
      rw [mean_add μ (fun _ => 1), mean_const hpos, mean_const_mul]; ring
    _ ≤ _ := Real.add_one_le_exp _

end Finite

theorem mean_mul_le {Ω : Type*} [Fintype Ω] {μ f g : Ω → ℝ} (hpos : 0 < ∑ a, μ a)
    (h : negCov μ f g) : mean μ (fun a => f a * g a) ≤ mean μ f * mean μ g := by
  unfold mean
  rw [div_mul_div_comm, div_le_div_iff₀ hpos (mul_pos hpos hpos)]
  unfold negCov at h
  nlinarith [mul_le_mul_of_nonneg_left h hpos.le]

/-- **Products of functions of single loads.** Nonnegative functions `g_j`, all
nondecreasing or all nonincreasing, of the loads of admissible bins satisfy
`𝔼 ∏_j g_j(B_j) ≤ ∏_j 𝔼 g_j(B_j)`. -/
theorem mean_prod_le {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ e j, 0 ≤ p e j)
    (w : Fin n → ℕ → ℝ) (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (hpos : 0 < ∑ a, mass p w a) (g : Fin n → ℕ → ℝ) (hg0 : ∀ j k, 0 ≤ g j k)
    (hg : (∀ j, Monotone (g j)) ∨ ∀ j, Antitone (g j)) (s : Finset (Fin n)) :
    mean (mass p w) (fun a => ∏ j ∈ s, g j (occupancy a j)) ≤
      ∏ j ∈ s, mean (mass p w) (fun a => g j (occupancy a j)) := by
  classical
  have NA := MathlibSolutions.CompetingUrns.TiltedCountNA.proof m n p hp w hn hw
  induction s using Finset.induction_on with
  | empty => simp [mean_const hpos]
  | insert u s hu ih =>
    simp only [Finset.prod_insert hu]
    refine le_trans (mean_mul_le hpos ?_) (mul_le_mul_of_nonneg_left ih
      (mean_nonneg (mass_nonneg hp hn) fun a => hg0 ..))
    have disj : Disjoint {u} s := Finset.disjoint_singleton_left.mpr hu
    rcases hg with hg | hg
    · exact NA {u} s disj (fun x => g u (x u)) (fun x => ∏ j ∈ s, g j (x j))
        ⟨fun x y h => hg u (h u), fun x y h => by dsimp only; rw [h u (by simp)]⟩
        ⟨fun x y h => Finset.prod_le_prod₀ (fun j _ => hg0 ..) fun j _ => hg j (h j),
          fun x y h => Finset.prod_congr rfl fun j hj => by rw [h j hj]⟩
    · have := NA {u} s disj (fun x => -g u (x u)) (fun x => -∏ j ∈ s, g j (x j))
        ⟨fun x y h => neg_le_neg (hg u (h u)), fun x y h => by dsimp only; rw [h u (by simp)]⟩
        ⟨fun x y h => neg_le_neg
            (Finset.prod_le_prod₀ (fun j _ => hg0 ..) fun j _ => hg j (h j)),
          fun x y h => congrArg Neg.neg (Finset.prod_congr rfl fun j hj => by rw [h j hj])⟩
      unfold negCov at this ⊢
      simp only [Function.comp_apply, neg_mul_neg] at this
      simpa only [mul_neg, Finset.sum_neg_distrib, neg_mul, neg_neg] using this

/-- **The product bound** (`eq:mgf` of Corollary `cor:chernoff`): for every real `t`,
`𝔼 exp(t ∑_j h_j(B_j)) ≤ ∏_j 𝔼 exp(t h_j(B_j))` if the `h_j` are all nondecreasing or
all nonincreasing. The range of the `h_j` does not matter here. -/
theorem mgf_le_prod {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ e j, 0 ≤ p e j)
    (w : Fin n → ℕ → ℝ) (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (hpos : 0 < ∑ a, mass p w a) (h : Fin n → ℕ → ℝ)
    (hh : (∀ j, Monotone (h j)) ∨ ∀ j, Antitone (h j)) (t : ℝ) :
    mean (mass p w) (fun a => Real.exp (t * ∑ j, h j (occupancy a j))) ≤
      ∏ j, mean (mass p w) (fun a => Real.exp (t * h j (occupancy a j))) := by
  have key := mean_prod_le p hp w hn hw hpos (fun j k => Real.exp (t * h j k))
    (fun _ _ => (Real.exp_pos _).le) ?_ Finset.univ
  · simpa only [← Real.exp_sum, ← Finset.mul_sum] using key
  · rcases le_total 0 t with ht | ht <;> rcases hh with hh | hh
    · exact .inl fun j x y hxy => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hh j hxy) ht)
    · exact .inr fun j x y hxy => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hh j hxy) ht)
    · exact .inr fun j x y hxy => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hh j hxy) ht)
    · exact .inl fun j x y hxy => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hh j hxy) ht)

section Tails

variable {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ e j, 0 ≤ p e j)
  (w : Fin n → ℕ → ℝ) (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
  (hpos : 0 < ∑ a, mass p w a) (h : Fin n → ℕ → ℝ) (h01 : ∀ j k, h j k ∈ Set.Icc (0 : ℝ) 1)
  (hh : (∀ j, Monotone (h j)) ∨ ∀ j, Antitone (h j))

include hp hn hw hpos h01 hh

/-- Poisson-type bound on the moment generating function. -/
theorem mgf_le_poisson (t : ℝ) :
    mean (mass p w) (fun a => Real.exp (t * ∑ j, h j (occupancy a j))) ≤
      Real.exp (mean (mass p w) (fun a => ∑ j, h j (occupancy a j)) * (Real.exp t - 1)) := by
  refine (mgf_le_prod p hp w hn hw hpos h hh t).trans ?_
  rw [mean_sum, Finset.sum_mul, Real.exp_sum]
  exact Finset.prod_le_prod₀
    (fun j _ => mean_nonneg (mass_nonneg hp hn) fun _ => (Real.exp_pos _).le)
    fun j _ => mean_exp_le (mass_nonneg hp hn) hpos _ (fun a => h01 ..) t

/-- Gaussian bound on the centered moment generating function. -/
theorem mgf_centered_le (t : ℝ) :
    mean (mass p w) (fun a => Real.exp (t * ((∑ j, h j (occupancy a j)) -
      mean (mass p w) fun a => ∑ j, h j (occupancy a j)))) ≤ Real.exp (n * t ^ 2 / 8) := by
  have key := mgf_le_prod p hp w hn hw hpos
    (fun j k => h j k - mean (mass p w) fun a => h j (occupancy a j))
    (hh.imp (fun H j x y hxy => sub_le_sub_right (H j hxy) _)
      fun H j x y hxy => sub_le_sub_right (H j hxy) _) t
  simp only [Finset.sum_sub_distrib] at key
  rw [mean_sum]
  refine key.trans ((Finset.prod_le_prod₀
    (fun j _ => mean_nonneg (mass_nonneg hp hn) fun _ => (Real.exp_pos _).le)
    fun j _ => mean_exp_centered_le (mass_nonneg hp hn) hpos _ (fun a => h01 ..) t).trans_eq ?_)
  rw [Finset.prod_const, ← Real.exp_nat_mul, Finset.card_univ, Fintype.card_fin]
  exact congrArg Real.exp (by ring)

/-- **Chernoff's upper tail** (Corollary `cor:chernoff`):
`ℙ(S ≥ (1 + δ) λ) ≤ exp(-δ² λ / 3)` for `0 < δ < 1`, where `λ = 𝔼 S`. -/
theorem chernoff_upper (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    prob (mass p w) {a | (1 + δ) * mean (mass p w) (fun a => ∑ j, h j (occupancy a j)) ≤
      ∑ j, h j (occupancy a j)} ≤
    Real.exp (-(δ ^ 2 * mean (mass p w) (fun a => ∑ j, h j (occupancy a j)) / 3)) := by
  set l := mean (mass p w) (fun a => ∑ j, h j (occupancy a j)) with hl
  have l0 : 0 ≤ l := mean_nonneg (mass_nonneg hp hn) fun a =>
    Finset.sum_nonneg fun j _ => (h01 ..).1
  let t := Real.log (1 + δ)
  have t0 : 0 ≤ t := Real.log_nonneg (by linarith)
  have ht : Real.exp t = 1 + δ := Real.exp_log (by linarith)
  have hlog : 2 * δ / (δ + 2) ≤ t := Real.le_log_one_add_of_nonneg hδ0.le
  have hnum : δ + δ ^ 2 / 3 ≤ (1 + δ) * t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlog (by linarith))
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
    nlinarith [mul_pos (mul_pos hδ0 hδ0) (sub_pos.mpr hδ1)]
  refine (prob_le_mean (mass_nonneg hp hn) _
    (fun a => Real.exp (-(t * ((1 + δ) * l))) * Real.exp (t * ∑ j, h j (occupancy a j)))
    (fun a => by positivity) fun a ha => ?_).trans ?_
  · rw [← Real.exp_add]
    have ha' : (1 + δ) * l ≤ ∑ j, h j (occupancy a j) := ha
    exact Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left ha' t0])
  · rw [mean_const_mul]
    refine (mul_le_mul_of_nonneg_left (mgf_le_poisson p hp w hn hw hpos h h01 hh t)
      (Real.exp_pos _).le).trans ?_
    rw [← hl, ← Real.exp_add, ht]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hnum l0])

/-- **Chernoff's lower tail** (Corollary `cor:chernoff`):
`ℙ(S ≤ (1 - δ) λ) ≤ exp(-δ² λ / 2)` for `0 < δ < 1`, where `λ = 𝔼 S`. -/
theorem chernoff_lower (δ : ℝ) (hδ0 : 0 < δ) (_hδ1 : δ < 1) :
    prob (mass p w) {a | ∑ j, h j (occupancy a j) ≤
      (1 - δ) * mean (mass p w) (fun a => ∑ j, h j (occupancy a j))} ≤
    Real.exp (-(δ ^ 2 * mean (mass p w) (fun a => ∑ j, h j (occupancy a j)) / 2)) := by
  set l := mean (mass p w) (fun a => ∑ j, h j (occupancy a j)) with hl
  have l0 : 0 ≤ l := mean_nonneg (mass_nonneg hp hn) fun a =>
    Finset.sum_nonneg fun j _ => (h01 ..).1
  have hexp : Real.exp (-δ) ≤ 1 - δ + δ ^ 2 / 2 := by
    have q := Real.quadratic_le_exp_of_nonneg hδ0.le
    have q0 : 0 < 1 + δ + δ ^ 2 / 2 := by positivity
    rw [Real.exp_neg]
    refine (inv_anti₀ q0 q).trans ?_
    rw [inv_le_iff_one_le_mul₀ q0]
    nlinarith [sq_nonneg (δ ^ 2)]
  refine (prob_le_mean (mass_nonneg hp hn) _
    (fun a => Real.exp (δ * ((1 - δ) * l)) * Real.exp (-δ * ∑ j, h j (occupancy a j)))
    (fun a => by positivity) fun a ha => ?_).trans ?_
  · rw [← Real.exp_add]
    have ha' : ∑ j, h j (occupancy a j) ≤ (1 - δ) * l := ha
    exact Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left ha' hδ0.le])
  · rw [mean_const_mul]
    refine (mul_le_mul_of_nonneg_left (mgf_le_poisson p hp w hn hw hpos h h01 hh (-δ))
      (Real.exp_pos _).le).trans ?_
    rw [← hl, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hexp l0])

/-- **Hoeffding's bound** (Corollary `cor:chernoff`):
`ℙ(|S - λ| ≥ a) ≤ 2 exp(-2 a² / n)` for `a ≥ 0`, where `λ = 𝔼 S`. -/
theorem hoeffding (a : ℝ) (ha : 0 ≤ a) :
    prob (mass p w) {σ | a ≤ |(∑ j, h j (occupancy σ j)) -
      mean (mass p w) (fun σ => ∑ j, h j (occupancy σ j))|} ≤
    2 * Real.exp (-(2 * a ^ 2 / n)) := by
  set l := mean (mass p w) (fun a => ∑ j, h j (occupancy a j)) with hl
  let t : ℝ := 4 * a / n
  have t0 : 0 ≤ t := by positivity
  have hE : -(t * a) + n * t ^ 2 / 8 = -(2 * a ^ 2 / n) := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · have : (n : ℝ) = 0 := by exact_mod_cast h0
      simp [t, this]
    · have : (n : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      simp only [t]
      field_simp
      ring
  refine (prob_le_mean (mass_nonneg hp hn) _
    (fun σ => Real.exp (-(t * a)) * Real.exp (t * ((∑ j, h j (occupancy σ j)) - l)) +
      Real.exp (-(t * a)) * Real.exp (-t * ((∑ j, h j (occupancy σ j)) - l)))
    (fun a => by positivity) fun σ hσ => ?_).trans ?_
  · have hσ' : a ≤ |(∑ j, h j (occupancy σ j)) - l| := hσ
    rw [← Real.exp_add, ← Real.exp_add]
    rcases le_abs.mp hσ' with H | H
    · exact (Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left H t0])).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    · exact (Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left H t0])).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
  · rw [mean_add, mean_const_mul, mean_const_mul]
    have H1 := mul_le_mul_of_nonneg_left
      (mgf_centered_le p hp w hn hw hpos h h01 hh t) (Real.exp_pos (-(t * a))).le
    have H2 := mul_le_mul_of_nonneg_left
      (mgf_centered_le p hp w hn hw hpos h h01 hh (-t)) (Real.exp_pos (-(t * a))).le
    rw [← Real.exp_add] at H1 H2
    rw [neg_sq] at H2
    rw [hE] at H1 H2
    rw [two_mul]
    exact add_le_add H1 H2

end Tails

end IntervalUrns.Capacity
