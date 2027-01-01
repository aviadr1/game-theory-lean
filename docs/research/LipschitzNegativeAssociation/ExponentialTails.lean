import research.LipschitzNegativeAssociation.ThreeBits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Exponential moments and tails for mixture trees

With `S(U) = E e^U · E e^{-U}`, `S_le_mul` proves `S(f(X, Y)) ≤ S(X) S(Y)` for nondecreasing
1-Lipschitz `f` under negative quadrant dependence. Iterating it gives `exp(-a² / n)` for both tails
of a `MixTree` function of `n` negatively associated bits.
-/

open Finset

namespace NqdVariance

variable {ι : Type*} [Fintype ι] {κ : Type*} [DecidableEq κ]

/-! ### Exponential moments -/

open Real in
theorem cosh_mid (u v : ℝ) : cosh ((u + v) / 2) ≤ (cosh u + cosh v) / 2 := by
  have h1 : cosh u = cosh ((u + v) / 2 + (u - v) / 2) := by congr 1; ring
  have h2 : cosh v = cosh ((u + v) / 2 - (u - v) / 2) := by congr 1; ring
  rw [h1, h2, cosh_add, cosh_sub]
  nlinarith [one_le_cosh ((u - v) / 2), cosh_pos ((u + v) / 2)]

open Real in
theorem cosh_opp {a b c h : ℝ} (h0 : 0 ≤ h) (ha : h ≤ a) :
    cosh (a + b - c - h) ≤
      cosh (b - h) - cosh b + (cosh (a + b) + cosh (a + b - 2 * c)) / 2 := by
  have h1 := cosh_mid (a + b - 2 * c) (a + b - 2 * h)
  rw [show (a + b - 2 * c + (a + b - 2 * h)) / 2 = a + b - c - h by ring] at h1
  have h2 : cosh (a + b - 2 * h) - cosh (a + b) = -2 * sinh (a + b - h) * sinh h := by
    rw [show a + b - 2 * h = (a + b - h) - h by ring, show a + b = (a + b - h) + h by ring,
      cosh_add, cosh_sub]; ring_nf
  have h3 : sinh b ≤ sinh (a + b - h) := sinh_le_sinh.2 (by linarith)
  have h4 : 0 ≤ sinh h := sinh_nonneg_iff.2 h0
  have h5 : cosh (b - h) = cosh b * cosh h - sinh b * sinh h := cosh_sub b h
  nlinarith [mul_nonneg (sub_nonneg.2 h3) h4, mul_nonneg (cosh_pos b).le
    (sub_nonneg.2 (one_le_cosh h))]

/-- Positive part of `cosh - 1`. -/
noncomputable def Cp (z : ℝ) : ℝ := Real.cosh (max z 0) - 1
/-- Negative part of `cosh - 1`. -/
noncomputable def Cm (z : ℝ) : ℝ := Real.cosh (min z 0) - 1

theorem Cp_nonneg (z : ℝ) : 0 ≤ Cp z := sub_nonneg.2 (Real.one_le_cosh _)
theorem Cm_nonneg (z : ℝ) : 0 ≤ Cm z := sub_nonneg.2 (Real.one_le_cosh _)
theorem Cp_add_Cm (z : ℝ) : Cp z + Cm z = Real.cosh z - 1 := by
  rcases le_total z 0 with h | h <;> simp [Cp, Cm, h]
theorem Cp_of_nonneg {z : ℝ} (h : 0 ≤ z) : Cp z = Real.cosh z - 1 := by simp [Cp, h]
theorem Cp_of_nonpos {z : ℝ} (h : z ≤ 0) : Cp z = 0 := by simp [Cp, h]
theorem Cm_of_nonneg {z : ℝ} (h : 0 ≤ z) : Cm z = 0 := by simp [Cm, h]
theorem Cm_of_nonpos {z : ℝ} (h : z ≤ 0) : Cm z = Real.cosh z - 1 := by simp [Cm, h]
theorem Cm_eq (z : ℝ) : Cm z = Cp (-z) := by
  rcases le_total z 0 with h | h
  · rw [Cm_of_nonpos h, Cp_of_nonneg (by linarith), Real.cosh_neg]
  · rw [Cm_of_nonneg h, Cp_of_nonpos (by linarith)]

open Real in
theorem cosh_mono {u v : ℝ} (h0 : 0 ≤ u) (h : u ≤ v) : cosh u ≤ cosh v :=
  cosh_le_cosh.2 (by rwa [abs_of_nonneg h0, abs_of_nonneg (h0.trans h)])

open Real in
theorem cosh_anti {u v : ℝ} (h0 : v ≤ 0) (h : u ≤ v) : cosh v ≤ cosh u := by
  rw [← cosh_neg v, ← cosh_neg u]; exact cosh_mono (by linarith) (by linarith)

/-- Increments of `cosh` on `[0, ∞)` grow with the base point and the step. -/
theorem cosh_incr {a a' x x' : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ a') (h2 : a ≤ x)
    (h3 : a' - a ≤ x' - x) : Real.cosh a' - Real.cosh a ≤ Real.cosh x' - Real.cosh x := by
  set d := a' - a with hd
  have hd0 : 0 ≤ d := by linarith
  have e1 : Real.cosh a' = Real.cosh a * Real.cosh d + Real.sinh a * Real.sinh d := by
    rw [← Real.cosh_add]; congr 1; linarith
  have e2 : Real.cosh (x + d) = Real.cosh x * Real.cosh d + Real.sinh x * Real.sinh d :=
    Real.cosh_add x d
  have e3 : Real.cosh (x + d) ≤ Real.cosh x' := cosh_mono (by linarith) (by linarith)
  have m1 := cosh_mono h0 h2
  have m2 : Real.sinh a ≤ Real.sinh x := Real.sinh_le_sinh.2 h2
  have m3 : 0 ≤ Real.sinh d := Real.sinh_nonneg_iff.2 hd0
  nlinarith [mul_nonneg (sub_nonneg.2 m1) (sub_nonneg.2 (Real.one_le_cosh d)),
    mul_nonneg (sub_nonneg.2 m2) m3]

/-- The pointwise bound on the right-hand side of `key_cosh`. -/
noncomputable def Rhs (x y a b c : ℝ) : ℝ :=
  Real.cosh x + Real.cosh y - 1 +
    ((Real.cosh (a + b) + Real.cosh (a + b - 2 * c)) / 2 - Real.cosh a - Real.cosh b + 1) +
    (Cp x * Cp y - Cp a * Cp b) + (Cm x * Cm y - Cm a * Cm b)

open Real in
/-- Exponential version of `key_real`, for every centre `c`. -/
theorem key_cosh {x y a b F : ℝ} (c : ℝ)
    (hx : (0 ≤ x ∧ 0 ≤ a ∧ a ≤ x ∧ b ≤ F ∧ F ≤ b + x) ∨
          (x ≤ 0 ∧ a ≤ 0 ∧ x ≤ a ∧ F ≤ b ∧ b + x ≤ F))
    (hy : (0 ≤ y ∧ 0 ≤ b ∧ b ≤ y ∧ a ≤ F ∧ F ≤ a + y) ∨
          (y ≤ 0 ∧ b ≤ 0 ∧ y ≤ b ∧ F ≤ a ∧ a + y ≤ F)) :
    cosh (F - c) ≤ Rhs x y a b c := by
  unfold Rhs
  -- same signs: `F - c` is the midpoint of `m - 2c` and `m + 2g`
  have mid := cosh_mid (a + b - 2 * c) (a + b + 2 * (F - a - b))
  rw [show (a + b - 2 * c + (a + b + 2 * (F - a - b))) / 2 = F - c by ring] at mid
  rcases hx with ⟨x0, a0, hax, h1, h2⟩ | ⟨x0, a0, hax, h1, h2⟩ <;>
  rcases hy with ⟨y0, b0, hby, h3, h4⟩ | ⟨y0, b0, hby, h3, h4⟩
  · rw [Cp_of_nonneg x0, Cp_of_nonneg y0, Cp_of_nonneg a0, Cp_of_nonneg b0, Cm_of_nonneg x0,
      Cm_of_nonneg a0]
    rcases le_total 0 (F - a - b) with hg | hg
    · have e : cosh (a + b + 2 * (F - a - b)) + cosh (a - b) =
          2 * (cosh (a + (F - a - b)) * cosh (b + (F - a - b))) := by
        rw [show a + b + 2 * (F - a - b) = (a + (F - a - b)) + (b + (F - a - b)) by ring,
          show a - b = (a + (F - a - b)) - (b + (F - a - b)) by ring, cosh_add, cosh_sub]; ring
      have e' : cosh (a + b) + cosh (a - b) = 2 * (cosh a * cosh b) := by
        rw [cosh_add, cosh_sub]; ring
      have := mul_le_mul (cosh_mono (by linarith) (by linarith : a + (F - a - b) ≤ x))
        (cosh_mono (by linarith) (by linarith : b + (F - a - b) ≤ y)) (cosh_pos _).le (cosh_pos x).le
      linarith
    · have : cosh (a + b + 2 * (F - a - b)) ≤ cosh (a + b) := cosh_mono (by linarith) (by linarith)
      have := mul_le_mul (cosh_mono a0 hax) (cosh_mono b0 hby) (cosh_pos _).le (cosh_pos x).le
      linarith
  · rw [Cp_of_nonpos y0, Cp_of_nonpos b0, Cm_of_nonneg x0, Cm_of_nonneg a0]
    rcases le_total 0 (F - a - b) with hg | hg
    · have h := cosh_opp (a := -b) (b := -a) (c := -c) hg (by linarith)
      rw [show -b + -a - -c - (F - a - b) = -(F - c) by ring, cosh_neg,
        show -a - (F - a - b) = -(a + (F - a - b)) by ring, cosh_neg, cosh_neg,
        show -b + -a = -(a + b) by ring, cosh_neg,
        show -(a + b) - 2 * -c = -(a + b - 2 * c) by ring, cosh_neg] at h
      have := cosh_mono (by linarith) (by linarith : a + (F - a - b) ≤ x)
      have := cosh_anti b0 hby
      linarith
    · have h := cosh_opp (a := a) (b := b) (c := c) (neg_nonneg.2 hg) (by linarith)
      rw [show a + b - c - -(F - a - b) = F - c by ring] at h
      have := cosh_anti (by linarith) (by linarith : y ≤ b - -(F - a - b))
      have := cosh_mono a0 hax
      linarith
  · rw [Cp_of_nonpos x0, Cp_of_nonpos a0, Cm_of_nonneg y0, Cm_of_nonneg b0]
    rcases le_total 0 (F - a - b) with hg | hg
    · have h := cosh_opp (a := -a) (b := -b) (c := -c) hg (by linarith)
      rw [show -a + -b - -c - (F - a - b) = -(F - c) by ring, cosh_neg,
        show -b - (F - a - b) = -(b + (F - a - b)) by ring, cosh_neg, cosh_neg,
        show -a + -b = -(a + b) by ring, cosh_neg,
        show -(a + b) - 2 * -c = -(a + b - 2 * c) by ring, cosh_neg] at h
      have := cosh_mono (by linarith) (by linarith : b + (F - a - b) ≤ y)
      have := cosh_anti a0 hax
      linarith
    · have h := cosh_opp (a := b) (b := a) (c := c) (neg_nonneg.2 hg) (by linarith)
      rw [show b + a - c - -(F - a - b) = F - c by ring, show b + a = a + b by ring] at h
      have := cosh_anti (by linarith) (by linarith : x ≤ a - -(F - a - b))
      have := cosh_mono b0 hby
      linarith
  · rw [Cp_of_nonpos x0, Cp_of_nonpos a0, Cm_of_nonpos x0, Cm_of_nonpos y0, Cm_of_nonpos a0,
      Cm_of_nonpos b0]
    rcases le_total (F - a - b) 0 with hg | hg
    · have e : cosh (a + b + 2 * (F - a - b)) + cosh (a - b) =
          2 * (cosh (a + (F - a - b)) * cosh (b + (F - a - b))) := by
        rw [show a + b + 2 * (F - a - b) = (a + (F - a - b)) + (b + (F - a - b)) by ring,
          show a - b = (a + (F - a - b)) - (b + (F - a - b)) by ring, cosh_add, cosh_sub]; ring
      have e' : cosh (a + b) + cosh (a - b) = 2 * (cosh a * cosh b) := by
        rw [cosh_add, cosh_sub]; ring
      have := mul_le_mul (cosh_anti (by linarith) (by linarith : x ≤ a + (F - a - b)))
        (cosh_anti (by linarith) (by linarith : y ≤ b + (F - a - b))) (cosh_pos _).le (cosh_pos x).le
      linarith
    · have : cosh (a + b + 2 * (F - a - b)) ≤ cosh (a + b) := cosh_anti (by linarith) (by linarith)
      have := mul_le_mul (cosh_anti a0 hax) (cosh_anti b0 hby) (cosh_pos _).le (cosh_pos x).le
      linarith

/-- `S(U) = E e^U · E e^{-U}`; it does not change when a constant is added to `U`. -/
noncomputable def S (p U : ι → ℝ) : ℝ := E p (fun i => Real.exp (U i)) * E p (fun i => Real.exp (-U i))

theorem E_exp_pos {p : ι → ℝ} (hp : IsProb p) (U : ι → ℝ) : 0 < E p (fun i => Real.exp (U i)) := by
  obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, 0 < p i := by
    by_contra h; push Not at h
    have := sum_nonpos h; rw [hp.2] at this; linarith
  exact sum_pos' (fun j _ => mul_nonneg (hp.1 j) (Real.exp_pos _).le)
    ⟨i, mem_univ i, mul_pos hi (Real.exp_pos _)⟩

theorem S_pos {p : ι → ℝ} (hp : IsProb p) (U : ι → ℝ) : 0 < S p U :=
  mul_pos (E_exp_pos hp U) (E_exp_pos hp fun i => -U i)

theorem E_cosh (p U : ι → ℝ) (c : ℝ) : E p (fun i => Real.cosh (U i - c)) =
    (Real.exp (-c) * E p (fun i => Real.exp (U i)) +
      Real.exp c * E p (fun i => Real.exp (-U i))) / 2 := by
  have : ∀ i, Real.cosh (U i - c) = (Real.exp (-c) / 2) * Real.exp (U i) +
      (Real.exp c / 2) * Real.exp (-U i) := fun i => by
    rw [Real.cosh_eq, show U i - c = -c + U i by ring, Real.exp_add,
      show -(-c + U i) = c + -U i by ring, Real.exp_add]; ring
  simp only [this]; rw [E_add, E_smul, E_smul]; ring

theorem E_sinh (p U : ι → ℝ) (c : ℝ) : E p (fun i => Real.sinh (U i - c)) =
    (Real.exp (-c) * E p (fun i => Real.exp (U i)) -
      Real.exp c * E p (fun i => Real.exp (-U i))) / 2 := by
  have : ∀ i, Real.sinh (U i - c) = (Real.exp (-c) / 2) * Real.exp (U i) +
      (-(Real.exp c / 2)) * Real.exp (-U i) := fun i => by
    rw [Real.sinh_eq, show U i - c = -c + U i by ring, Real.exp_add,
      show -(-c + U i) = c + -U i by ring, Real.exp_add]; ring
  simp only [this]; rw [E_add, E_smul, E_smul]; ring

/-- `S(U) ≤ (E cosh(U - c))²` for every `c`. -/
theorem S_le_sq (p U : ι → ℝ) (c : ℝ) : S p U ≤ E p (fun i => Real.cosh (U i - c)) ^ 2 := by
  rw [E_cosh, S]
  have h : Real.exp (-c) * Real.exp c = 1 := by rw [← Real.exp_add]; simp
  set P := E p (fun i => Real.exp (U i)); set Q := E p (fun i => Real.exp (-U i))
  have : P * Q = (Real.exp (-c) * P) * (Real.exp c * Q) := by linear_combination (-(P * Q)) * h
  rw [this]; nlinarith [sq_nonneg (Real.exp (-c) * P - Real.exp c * Q)]

/-- There is a centre with `E sinh(U - c) = 0`, and there `(E cosh(U - c))² = S(U)`. -/
theorem exists_centre {p : ι → ℝ} (hp : IsProb p) (U : ι → ℝ) :
    ∃ c, E p (fun i => Real.sinh (U i - c)) = 0 ∧ E p (fun i => Real.cosh (U i - c)) ^ 2 = S p U := by
  have hP := E_exp_pos hp U
  have hQ := E_exp_pos hp fun i => -U i
  set P := E p (fun i => Real.exp (U i)) with hPd
  set Q := E p (fun i => Real.exp (-U i)) with hQd
  refine ⟨(Real.log P - Real.log Q) / 2, ?_, ?_⟩
  all_goals
    set c := (Real.log P - Real.log Q) / 2 with hc
    have e : Real.exp (-c) * P = Real.exp c * Q := by
      calc Real.exp (-c) * P = Real.exp (-c) * Real.exp (Real.log P) := by rw [Real.exp_log hP]
        _ = Real.exp c * Real.exp (Real.log Q) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hc]; ring
        _ = _ := by rw [Real.exp_log hQ]
  · rw [E_sinh, ← hPd, ← hQd, e]; ring
  · rw [E_cosh, ← hPd, ← hQd, e, S, ← hPd, ← hQd]
    have h : Real.exp (-c) * Real.exp c = 1 := by rw [← Real.exp_add]; simp
    have : (Real.exp c * Q) ^ 2 = (Real.exp (-c) * P) * (Real.exp c * Q) := by rw [e]; ring
    linear_combination this + (P * Q) * h

/-- `a` is the value at `x` of a nondecreasing 1-Lipschitz function vanishing at `0`. -/
def Dom (x a : ℝ) : Prop := (0 ≤ x ∧ 0 ≤ a ∧ a ≤ x) ∨ (x ≤ 0 ∧ a ≤ 0 ∧ x ≤ a)

theorem Dom.neg {x a : ℝ} (h : Dom x a) : Dom (-x) (-a) := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · right; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · left; refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem Cp_incr {x x' a a' : ℝ} (h : Dom x a) (h' : Dom x' a') (h1 : a ≤ a')
    (h2 : a' - a ≤ x' - x) : Cp a' - Cp a ≤ Cp x' - Cp x := by
  have := cosh_incr (a := max a 0) (a' := max a' 0) (x := max x 0) (x' := max x' 0)
    (le_max_right _ _) (max_le_max_right 0 h1) (by
      rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact max_le_max_right 0 h3
      · rw [max_eq_right h2]; exact le_max_right _ _) (by
      rcases h with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ <;> rcases h' with ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩
      · rw [max_eq_left p1, max_eq_left p2, max_eq_left q1, max_eq_left q2]; linarith
      · rw [max_eq_left p1, max_eq_left p2, max_eq_right q1, max_eq_right q2]; linarith
      · rw [max_eq_right p1, max_eq_right p2, max_eq_left q1, max_eq_left q2]; linarith
      · rw [max_eq_right p1, max_eq_right p2, max_eq_right q1, max_eq_right q2])
  unfold Cp; linarith

theorem Cp_mono {z z' : ℝ} (h : z ≤ z') : Cp z ≤ Cp z' :=
  sub_le_sub_right (cosh_mono (le_max_right _ _) (max_le_max_right 0 h)) 1

theorem Cp_dom {x a : ℝ} (h : Dom x a) : Cp a ≤ Cp x := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Cp_mono h3
  · rw [Cp_of_nonpos h2]; exact Cp_nonneg x

/-- The covariance condition supplied by NQD or negative association. -/
def CovLe (p U V : ι → ℝ) : Prop := ∀ φ ψ : ℝ → ℝ, Monotone φ → Monotone ψ →
  E p (fun i => φ (U i) * ψ (V i)) ≤ E p (fun i => φ (U i)) * E p (fun i => ψ (V i))

theorem E_neg (p U : ι → ℝ) : E p (fun i => -U i) = -E p U := by
  have := E_smul p U (-1); simpa using this

theorem CovLe.anti {p U V : ι → ℝ} (h : CovLe p U V) {φ ψ : ℝ → ℝ} (hφ : Antitone φ)
    (hψ : Antitone ψ) :
    E p (fun i => φ (U i) * ψ (V i)) ≤ E p (fun i => φ (U i)) * E p (fun i => ψ (V i)) := by
  have := h (fun x => -φ x) (fun y => -ψ y) hφ.neg hψ.neg
  simpa only [neg_mul_neg, E_neg] using this

set_option maxHeartbeats 1000000 in
/-- **Exponential version of the main theorem.** With `S(U) = E e^U · E e^{-U}`:
`S(f(X, Y)) ≤ S(X) S(Y)`. -/
theorem S_le_mul {p : ι → ℝ} (hp : IsProb p) (X Y : ι → ℝ) {f : ℝ → ℝ → ℝ} (hf : IncLip f)
    (hcov : CovLe p X Y) : S p (fun i => f (X i) (Y i)) ≤ S p X * S p Y := by
  obtain ⟨u, hu0, hu⟩ := exists_centre hp X
  obtain ⟨v, hv0, hv⟩ := exists_centre hp Y
  obtain ⟨c, hc0, -⟩ := exists_centre hp (fun i => f (X i) v - f u v)
  obtain ⟨mx, my, hl⟩ := hf
  have Lx : ∀ z x₁ x₂, x₁ ≤ x₂ → f x₁ z ≤ f x₂ z ∧ f x₂ z ≤ f x₁ z + (x₂ - x₁) := by
    intro z x₁ x₂ h
    have := hl x₂ z x₁ z
    rw [sub_self, abs_zero, add_zero, abs_of_nonneg (sub_nonneg.2 h)] at this
    exact ⟨mx z h, by linarith [le_abs_self (f x₂ z - f x₁ z)]⟩
  have Ly : ∀ z y₁ y₂, y₁ ≤ y₂ → f z y₁ ≤ f z y₂ ∧ f z y₂ ≤ f z y₁ + (y₂ - y₁) := by
    intro z y₁ y₂ h
    have := hl z y₂ z y₁
    rw [sub_self, abs_zero, zero_add, abs_of_nonneg (sub_nonneg.2 h)] at this
    exact ⟨my z h, by linarith [le_abs_self (f z y₂ - f z y₁)]⟩
  set α : ℝ → ℝ := fun x => f x v - f u v with hα
  set β : ℝ → ℝ := fun y => f u y - f u v with hβ
  have mα : Monotone α := fun x x' h => sub_le_sub_right (mx v h) _
  have mβ : Monotone β := fun y y' h => sub_le_sub_right (my u h) _
  have dα : ∀ x, Dom (x - u) (α x) := by
    intro x
    rcases le_total u x with h | h
    · left; have := Lx v u x h; refine ⟨?_, ?_, ?_⟩ <;> (try simp only [hα]) <;> linarith [this.1, this.2]
    · right; have := Lx v x u h; refine ⟨?_, ?_, ?_⟩ <;> (try simp only [hα]) <;> linarith [this.1, this.2]
  have dβ : ∀ y, Dom (y - v) (β y) := by
    intro y
    rcases le_total v y with h | h
    · left; have := Ly u v y h; refine ⟨?_, ?_, ?_⟩ <;> (try simp only [hβ]) <;> linarith [this.1, this.2]
    · right; have := Ly u y v h; refine ⟨?_, ?_, ?_⟩ <;> (try simp only [hβ]) <;> linarith [this.1, this.2]
  have pw : ∀ x y, Real.cosh (f x y - (f u v + c)) ≤ Rhs (x - u) (y - v) (α x) (β y) c := by
    intro x y
    rw [show f x y - (f u v + c) = (f x y - f u v) - c by ring]
    apply key_cosh
    · rcases le_total u x with h | h
      · left; have h1 := Lx v u x h; have h2 := Lx y u x h
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [hα, hβ]) <;> linarith [h1.1, h1.2, h2.1, h2.2]
      · right; have h1 := Lx v x u h; have h2 := Lx y x u h
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [hα, hβ]) <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · rcases le_total v y with h | h
      · left; have h1 := Ly u v y h; have h2 := Ly x v y h
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [hα, hβ]) <;> linarith [h1.1, h1.2, h2.1, h2.2]
      · right; have h1 := Ly u y v h; have h2 := Ly x y v h
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [hα, hβ]) <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- the six products
  have t1 := hcov (fun x => Real.exp (α x)) (fun y => Real.exp (β y))
    (Real.exp_monotone.comp mα) (Real.exp_monotone.comp mβ)
  have t2 := hcov.anti (φ := fun x => Real.exp (-α x)) (ψ := fun y => Real.exp (-β y))
    (fun x x' h => Real.exp_le_exp.2 (neg_le_neg (mα h)))
    (fun y y' h => Real.exp_le_exp.2 (neg_le_neg (mβ h)))
  have t3 := hcov (fun x => Cp (x - u) - Cp (α x)) (fun y => Cp (y - v))
    (fun x x' h => by
      have := Cp_incr (dα x) (dα x') (mα h)
        (by simp only [hα]; linarith [(Lx v x x' h).2])
      show _ - _ ≤ _ - _; linarith)
    (fun y y' h => Cp_mono (by linarith))
  have t4 := hcov (fun x => Cp (α x)) (fun y => Cp (y - v) - Cp (β y))
    (fun x x' h => Cp_mono (mα h))
    (fun y y' h => by
      have := Cp_incr (dβ y) (dβ y') (mβ h)
        (by simp only [hβ]; linarith [(Ly u y y' h).2])
      show _ - _ ≤ _ - _; linarith)
  have t5 := hcov.anti (φ := fun x => Cp (-(x - u)) - Cp (-α x)) (ψ := fun y => Cp (-(y - v)))
    (fun x x' h => by
      have := Cp_incr (dα x').neg (dα x).neg (neg_le_neg (mα h))
        (by simp only [hα]; linarith [(Lx v x x' h).2])
      show _ - _ ≤ _ - _; linarith)
    (fun y y' h => Cp_mono (by linarith))
  have t6 := hcov.anti (φ := fun x => Cp (-α x)) (ψ := fun y => Cp (-(y - v)) - Cp (-β y))
    (fun x x' h => Cp_mono (neg_le_neg (mα h)))
    (fun y y' h => by
      have := Cp_incr (dβ y').neg (dβ y).neg (neg_le_neg (mβ h))
        (by simp only [hβ]; linarith [(Ly u y y' h).2])
      show _ - _ ≤ _ - _; linarith)
  -- expectation of a difference
  have Es : ∀ U V : ι → ℝ, E p (fun i => U i - V i) = E p U - E p V := by
    intro U V
    have := E_add p U (fun i => -V i)
    rw [E_neg] at this; simpa [sub_eq_add_neg] using this
  -- names
  have hsinh := hc0
  rw [E_sinh] at hsinh
  set P := E p (fun i => Real.exp (α (X i))) with hP
  set P' := E p (fun i => Real.exp (-α (X i))) with hP'
  set Q := E p (fun i => Real.exp (β (Y i))) with hQ
  set Q' := E p (fun i => Real.exp (-β (Y i))) with hQ'
  set xp := E p (fun i => Cp (X i - u)) with hxp
  set xm := E p (fun i => Cp (-(X i - u))) with hxm
  set yp := E p (fun i => Cp (Y i - v)) with hyp
  set ym := E p (fun i => Cp (-(Y i - v))) with hym
  set ap := E p (fun i => Cp (α (X i))) with hap
  set am := E p (fun i => Cp (-α (X i))) with ham
  set bp := E p (fun i => Cp (β (Y i))) with hbp
  set bm := E p (fun i => Cp (-β (Y i))) with hbm
  rw [Es] at t3 t4 t5 t6
  -- cosh in terms of parts
  have parts : ∀ U : ι → ℝ, E p (fun i => Real.cosh (U i)) =
      E p (fun i => Cp (U i)) + E p (fun i => Cp (-U i)) + 1 := by
    intro U
    have : ∀ i, Real.cosh (U i) = (Cp (U i) + Cp (-U i)) + 1 := fun i => by
      rw [← Cm_eq]; linarith [Cp_add_Cm (U i)]
    simp only [this]; rw [E_add, E_add, E_const hp]
  have cx := parts (fun i => X i - u)
  have cy := parts (fun i => Y i - v)
  have ca := parts (fun i => α (X i))
  have cb := parts (fun i => β (Y i))
  have ca' := E_cosh p (fun i => α (X i)) 0
  have cb' := E_cosh p (fun i => β (Y i)) 0
  simp only [sub_zero, neg_zero, Real.exp_zero, one_mul] at ca' cb'
  -- the expectation of the right-hand side
  have hR : E p (fun i => Rhs (X i - u) (Y i - v) (α (X i)) (β (Y i)) c) =
      E p (fun i => Real.cosh (X i - u)) + E p (fun i => Real.cosh (Y i - v)) - 1 +
      ((1 + Real.exp (-c) ^ 2) / 4 * E p (fun i => Real.exp (α (X i)) * Real.exp (β (Y i))) +
       (1 + Real.exp c ^ 2) / 4 * E p (fun i => Real.exp (-α (X i)) * Real.exp (-β (Y i))) -
       E p (fun i => Real.cosh (α (X i))) - E p (fun i => Real.cosh (β (Y i))) + 1) +
      (E p (fun i => (Cp (X i - u) - Cp (α (X i))) * Cp (Y i - v)) +
       E p (fun i => Cp (α (X i)) * (Cp (Y i - v) - Cp (β (Y i))))) +
      (E p (fun i => (Cp (-(X i - u)) - Cp (-α (X i))) * Cp (-(Y i - v))) +
       E p (fun i => Cp (-α (X i)) * (Cp (-(Y i - v)) - Cp (-β (Y i))))) := by
    have e : ∀ i, Rhs (X i - u) (Y i - v) (α (X i)) (β (Y i)) c =
        (((((((((Real.cosh (X i - u) + Real.cosh (Y i - v)) +
        (1 + Real.exp (-c) ^ 2) / 4 * (Real.exp (α (X i)) * Real.exp (β (Y i)))) +
        (1 + Real.exp c ^ 2) / 4 * (Real.exp (-α (X i)) * Real.exp (-β (Y i)))) +
        (-1) * Real.cosh (α (X i))) + (-1) * Real.cosh (β (Y i))) +
        (Cp (X i - u) - Cp (α (X i))) * Cp (Y i - v)) +
        Cp (α (X i)) * (Cp (Y i - v) - Cp (β (Y i)))) +
        (Cp (-(X i - u)) - Cp (-α (X i))) * Cp (-(Y i - v))) +
        Cp (-α (X i)) * (Cp (-(Y i - v)) - Cp (-β (Y i)))) := by
      intro i
      unfold Rhs
      rw [Cm_eq, Cm_eq, Cm_eq, Cm_eq, Real.cosh_eq (α (X i) + β (Y i)),
        Real.cosh_eq (α (X i) + β (Y i) - 2 * c),
        show α (X i) + β (Y i) - 2 * c = -c + -c + (α (X i) + β (Y i)) by ring,
        show -(-c + -c + (α (X i) + β (Y i))) = c + c + (-α (X i) + -β (Y i)) by ring,
        show -(α (X i) + β (Y i)) = -α (X i) + -β (Y i) by ring]
      simp only [Real.exp_add]; ring
    simp only [e]
    rw [E_add, E_add, E_add, E_add, E_add, E_add, E_add, E_add, E_add, E_smul, E_smul, E_smul,
      E_smul]
    ring
  have h1 := E_mono hp fun i => pw (X i) (Y i)
  rw [hR, cx, cy, ca, cb] at h1
  have n1 : ap ≤ xp := E_mono hp fun i => Cp_dom (dα (X i))
  have n2 : am ≤ xm := E_mono hp fun i => Cp_dom (dα (X i)).neg
  have n3 : bp ≤ yp := E_mono hp fun i => Cp_dom (dβ (Y i))
  have n4 : bm ≤ ym := E_mono hp fun i => Cp_dom (dβ (Y i)).neg
  have E0 : ∀ U : ι → ℝ, (∀ i, 0 ≤ U i) → 0 ≤ E p U := fun U h =>
    sum_nonneg fun i _ => mul_nonneg (hp.1 i) (h i)
  have z1 : 0 ≤ ap := E0 _ fun i => Cp_nonneg _
  have z2 : 0 ≤ am := E0 _ fun i => Cp_nonneg _
  have z3 : 0 ≤ bp := E0 _ fun i => Cp_nonneg _
  have z4 : 0 ≤ bm := E0 _ fun i => Cp_nonneg _
  have s1 := mul_le_mul_of_nonneg_left t1 (by positivity : 0 ≤ (1 + Real.exp (-c) ^ 2) / 4)
  have s2 := mul_le_mul_of_nonneg_left t2 (by positivity : 0 ≤ (1 + Real.exp c ^ 2) / 4)
  have ee : Real.exp (-c) * Real.exp c = 1 := by rw [← Real.exp_add]; simp
  have id1 : (1 + Real.exp (-c) ^ 2) / 4 * (P * Q) + (1 + Real.exp c ^ 2) / 4 * (P' * Q') =
      ((P + P') / 2) * ((Q + Q') / 2) := by
    linear_combination (1 / 2) * (Real.exp (-c) * Q - Real.exp c * Q') * hsinh +
      (1 / 4) * (P * Q' + P' * Q) * ee
  have ka : (P + P') / 2 = ap + am + 1 := by rw [← ca', ca]
  have kb : (Q + Q') / 2 = bp + bm + 1 := by rw [← cb', cb]
  rw [ka, kb] at id1
  have m1 := mul_le_mul n1 n4 z4 (z1.trans n1)
  have m2 := mul_le_mul n2 n3 z3 (z2.trans n2)
  have h2 : E p (fun i => Real.cosh (f (X i) (Y i) - (f u v + c))) ≤
      (xp + xm + 1) * (yp + ym + 1) := by linarith
  rw [← cx, ← cy] at h2
  have h3 : 0 ≤ E p (fun i => Real.cosh (f (X i) (Y i) - (f u v + c))) :=
    E0 _ fun i => (Real.cosh_pos _).le
  calc S p (fun i => f (X i) (Y i)) ≤ _ := S_le_sq p _ (f u v + c)
    _ ≤ (E p (fun i => Real.cosh (X i - u)) * E p (fun i => Real.cosh (Y i - v))) ^ 2 :=
      pow_le_pow_left₀ h3 h2 2
    _ = S p X * S p Y := by rw [mul_pow, hu, hv]

theorem one_le_S {p : ι → ℝ} (hp : IsProb p) (U : ι → ℝ) : 1 ≤ S p U := by
  obtain ⟨c, -, h⟩ := exists_centre hp U
  rw [← h]
  have := E_mono hp (U := fun _ => 1) (V := fun i => Real.cosh (U i - c)) fun i => Real.one_le_cosh _
  rw [E_const hp] at this
  nlinarith

/-- Convex combinations. -/
theorem S_mix_le {p : ι → ℝ} (hp : IsProb p) (U V : ι → ℝ) {s B : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (hU : S p U ≤ B) (hV : S p V ≤ B) : S p (fun i => s * U i + (1 - s) * V i) ≤ B := by
  obtain ⟨c, -, hc⟩ := exists_centre hp U
  obtain ⟨d, -, hd⟩ := exists_centre hp V
  have conv : ∀ x y : ℝ, Real.cosh (s * x + (1 - s) * y) ≤ s * Real.cosh x + (1 - s) * Real.cosh y := by
    intro x y
    have e1 := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y) h0 (sub_nonneg.2 h1) (by ring)
    have e2 := convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) h0 (sub_nonneg.2 h1) (by ring)
    simp only [smul_eq_mul] at e1 e2
    rw [Real.cosh_eq, Real.cosh_eq, Real.cosh_eq,
      show -(s * x + (1 - s) * y) = s * -x + (1 - s) * -y by ring]
    linarith
  have h2 : E p (fun i => Real.cosh ((s * U i + (1 - s) * V i) - (s * c + (1 - s) * d))) ≤
      s * E p (fun i => Real.cosh (U i - c)) + (1 - s) * E p (fun i => Real.cosh (V i - d)) := by
    rw [← E_smul, ← E_smul, ← E_add]
    refine E_mono hp fun i => ?_
    have := conv (U i - c) (V i - d)
    rwa [show s * (U i - c) + (1 - s) * (V i - d) =
      (s * U i + (1 - s) * V i) - (s * c + (1 - s) * d) by ring] at this
  have h3 : 0 ≤ E p (fun i => Real.cosh ((s * U i + (1 - s) * V i) - (s * c + (1 - s) * d))) :=
    sum_nonneg fun i _ => mul_nonneg (hp.1 i) (Real.cosh_pos _).le
  refine (S_le_sq p _ (s * c + (1 - s) * d)).trans ((pow_le_pow_left₀ h3 h2 2).trans ?_)
  rw [← hc] at hU; rw [← hd] at hV
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg
    (E p (fun i => Real.cosh (U i - c)) - E p (fun i => Real.cosh (V i - d)))),
    mul_le_mul_of_nonneg_left hU h0, mul_le_mul_of_nonneg_left hV (sub_nonneg.2 h1)]

/-- Exponential moments of functions in the closure class. -/
theorem MixTree.S_le {p : ι → ℝ} (hp : IsProb p) {Z : κ → ι → ℝ} (hZ : NA p Z) {t : ℝ}
    (ht : 0 < t) {A : Finset κ} {F : (κ → ℝ) → ℝ} (h : MixTree A F) :
    S p (fun i => t * F (fun k => Z k i)) ≤ ∏ k ∈ A, S p (fun i => t * Z k i) := by
  induction h with
  | leaf k => simp
  | const c => simp [S, E_const hp, ← Real.exp_add]
  | enlarge _ hsub ih =>
    rw [← prod_sdiff hsub]
    refine ih.trans (le_mul_of_one_le_left (prod_nonneg fun k _ => (S_pos hp _).le) ?_)
    exact prod_induction _ (fun x => (1 : ℝ) ≤ x)
      (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun k _ => one_le_S hp _
  | @node A B F G f hS hT hST hf ih1 ih2 =>
    rw [prod_union hST]
    have hf' : IncLip (fun x y => t * f (x / t) (y / t)) := by
      refine ⟨fun y x x' h => ?_, fun x y y' h => ?_, fun x y x' y' => ?_⟩
      · exact mul_le_mul_of_nonneg_left (hf.1 _ (div_le_div_of_nonneg_right h ht.le)) ht.le
      · exact mul_le_mul_of_nonneg_left (hf.2.1 _ (div_le_div_of_nonneg_right h ht.le)) ht.le
      · have := mul_le_mul_of_nonneg_left (hf.2.2 (x / t) (y / t) (x' / t) (y' / t)) ht.le
        rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos ht, mul_add, mul_div_cancel₀ _ ht.ne',
          mul_div_cancel₀ _ ht.ne'] at this
        rwa [← mul_sub, abs_mul, abs_of_pos ht]
    have hc : CovLe p (fun i => t * F (fun k => Z k i)) (fun i => t * G (fun k => Z k i)) :=
      fun φ ψ hφ hψ => hZ A B hST (fun z => φ (t * F z)) (fun z => ψ (t * G z))
        (fun z z' h => hφ (mul_le_mul_of_nonneg_left (hS.monotone h) ht.le))
        (fun z z' h => hψ (mul_le_mul_of_nonneg_left (hT.monotone h) ht.le))
        (fun z z' h => by simp only [hS.dependsOnly z z' h])
        (fun z z' h => by simp only [hT.dependsOnly z z' h])
    have := S_le_mul hp _ _ hf' hc
    simp only [mul_div_cancel_left₀ _ ht.ne'] at this
    exact this.trans (mul_le_mul ih1 ih2 (S_pos hp _).le ((S_pos hp _).le.trans ih1))
  | @mix A F G s _ _ h0 h1 ih1 ih2 =>
    have := S_mix_le hp _ _ h0 h1 ih1 ih2
    refine le_of_eq_of_le ?_ this
    congr 1; funext i; ring

theorem S_bit_le {p : ι → ℝ} (hp : IsProb p) {U : ι → ℝ} (hU : ∀ i, U i = 0 ∨ U i = 1) (t : ℝ) :
    S p (fun i => t * U i) ≤ Real.exp (t ^ 2 / 4) := by
  refine (S_le_sq p _ (t / 2)).trans ?_
  have : ∀ i, Real.cosh (t * U i - t / 2) = Real.cosh (t / 2) := fun i => by
    rcases hU i with h | h <;> rw [h]
    · rw [← Real.cosh_neg]; congr 1; ring
    · congr 1; ring
  simp only [this]
  rw [E_const hp]
  refine (pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) 2).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- Jensen: the centred moment generating function is at most `S`. -/
theorem mgf_le_S {p : ι → ℝ} (hp : IsProb p) (U : ι → ℝ) :
    E p (fun i => Real.exp (U i - E p U)) ≤ S p U := by
  set m := E p U with hm
  have h1 : 1 ≤ Real.exp m * E p (fun i => Real.exp (-U i)) := by
    rw [← E_smul]
    have := E_mono hp (U := fun i => 1 + -(U i - m)) (V := fun i => Real.exp m * Real.exp (-U i))
      fun i => by
        rw [← Real.exp_add]
        have := Real.add_one_le_exp (m + -U i); linarith
    rw [E_add, E_const hp, E_neg, E_sub_const hp, ← hm] at this
    linarith
  have h2 : E p (fun i => Real.exp (U i - m)) = Real.exp (-m) * E p (fun i => Real.exp (U i)) := by
    rw [← E_smul]; congr 1; funext i; rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-m) * Real.exp m = 1 := by rw [← Real.exp_add]; simp
  have h4 : 0 ≤ Real.exp (-m) * E p (fun i => Real.exp (U i)) :=
    mul_nonneg (Real.exp_pos _).le (E_exp_pos hp U).le
  rw [h2, S]
  calc _ ≤ (Real.exp (-m) * E p (fun i => Real.exp (U i))) *
        (Real.exp m * E p (fun i => Real.exp (-U i))) := le_mul_of_one_le_right h4 h1
    _ = _ := by linear_combination (E p (fun i => Real.exp (U i)) *
        E p (fun i => Real.exp (-U i))) * h3

/-- Moment generating function bound for negatively associated bits. -/
theorem MixTree.mgf_bits_le {p : ι → ℝ} (hp : IsProb p) {Z : κ → ι → ℝ} (hZ : NA p Z)
    (hbit : ∀ k i, Z k i = 0 ∨ Z k i = 1) {A : Finset κ} {F : (κ → ℝ) → ℝ} (h : MixTree A F)
    {t : ℝ} (ht : 0 < t) :
    E p (fun i => Real.exp (t * F (fun k => Z k i) - E p (fun i => t * F (fun k => Z k i)))) ≤
      Real.exp (A.card * (t ^ 2 / 4)) := by
  refine (mgf_le_S hp _).trans ((h.S_le hp hZ ht).trans ?_)
  have h1 : ∏ k ∈ A, S p (fun i => t * Z k i) ≤ ∏ _k ∈ A, Real.exp (t ^ 2 / 4) := by
    gcongr with k _
    · exact fun _ _ => (S_pos hp _).le
    · exact S_bit_le hp (hbit k) t
  refine h1.trans (le_of_eq ?_)
  rw [prod_const, ← Real.exp_nat_mul]

/-- **Upper tail.** For negatively associated bits and `F` in the class on a block of `n ≥ 1` bits,
`P(F - E F ≥ a) ≤ exp(-a² / n)`. -/
theorem MixTree.tail {p : ι → ℝ} (hp : IsProb p) {Z : κ → ι → ℝ} (hZ : NA p Z)
    (hbit : ∀ k i, Z k i = 0 ∨ Z k i = 1) {A : Finset κ} (hA : A.Nonempty) {F : (κ → ℝ) → ℝ}
    (h : MixTree A F) {a : ℝ} (ha : 0 ≤ a) :
    Pr p (fun i => a ≤ F (fun k => Z k i) - E p (fun i => F (fun k => Z k i))) ≤
      Real.exp (-(a ^ 2) / A.card) := by
  classical
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  rcases ha.eq_or_lt with rfl | ha
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero]
    rw [← hp.2]
    exact sum_le_sum fun i _ => by split_ifs <;> simp [hp.1 i]
  set t := 2 * a / A.card with htd
  have ht : 0 < t := by positivity
  have h1 := h.mgf_bits_le hp hZ hbit ht
  rw [E_smul] at h1
  set m := E p (fun i => F (fun k => Z k i)) with hm
  have h2 : Real.exp (t * a) * Pr p (fun i => a ≤ F (fun k => Z k i) - m) ≤
      E p (fun i => Real.exp (t * F (fun k => Z k i) - t * m)) := by
    rw [Pr, mul_sum, E]
    refine sum_le_sum fun i _ => ?_
    split_ifs with hi
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hp.1 i)
      nlinarith
    · rw [mul_zero]; exact mul_nonneg (hp.1 i) (Real.exp_pos _).le
  have h3 : Pr p (fun i => a ≤ F (fun k => Z k i) - m) ≤
      Real.exp (-(t * a)) * Real.exp (A.card * (t ^ 2 / 4)) := by
    have e : Real.exp (-(t * a)) * Real.exp (t * a) = 1 := by rw [← Real.exp_add]; simp
    calc _ = Real.exp (-(t * a)) * (Real.exp (t * a) * Pr p (fun i => a ≤ F (fun k => Z k i) - m)) := by
          rw [← mul_assoc, e, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans h1) (Real.exp_pos _).le
  refine h3.trans (le_of_eq ?_)
  rw [← Real.exp_add]; congr 1
  rw [htd]; field_simp; ring

/-- Tail for `f = K F + b` with `F` in the class: the exponent is divided by `K²`. -/
theorem MixTree.tail_scaled {p : ι → ℝ} (hp : IsProb p) {Z : κ → ι → ℝ} (hZ : NA p Z)
    (hbit : ∀ k i, Z k i = 0 ∨ Z k i = 1) {A : Finset κ} (hA : A.Nonempty) {F f : (κ → ℝ) → ℝ}
    (h : MixTree A F) {K b : ℝ} (hK : 0 < K) (hf : ∀ z, f z = K * F z + b) {a : ℝ} (ha : 0 ≤ a) :
    Pr p (fun i => a ≤ f (fun k => Z k i) - E p (fun i => f (fun k => Z k i))) ≤
      Real.exp (-(1 / K ^ 2) * a ^ 2 / A.card) := by
  have h1 := h.tail hp hZ hbit hA (a := a / K) (by positivity)
  have e : ∀ i, (a / K ≤ F (fun k => Z k i) - E p (fun i => F (fun k => Z k i))) ↔
      (a ≤ f (fun k => Z k i) - E p (fun i => f (fun k => Z k i))) := by
    intro i
    simp only [hf]
    rw [E_add, E_smul, E_const hp, div_le_iff₀ hK]
    constructor <;> intro h <;> linarith
  simp only [e] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1; field_simp

theorem S_neg (p U : ι → ℝ) : S p (fun i => -U i) = S p U := by
  simp only [S, neg_neg]; ring

/-- Chernoff: a bound on `S(tU)` for all `t > 0` gives the upper tail of `U`. -/
theorem tail_of_S {p : ι → ℝ} (hp : IsProb p) (U : ι → ℝ) {n : ℝ} (hn : 0 < n)
    (hS : ∀ t : ℝ, 0 < t → S p (fun i => t * U i) ≤ Real.exp (n * (t ^ 2 / 4))) {a : ℝ}
    (ha : 0 < a) : Pr p (fun i => a ≤ U i - E p U) ≤ Real.exp (-(a ^ 2) / n) := by
  classical
  set t := 2 * a / n with htd
  have ht : 0 < t := by positivity
  have h1 := (mgf_le_S hp (fun i => t * U i)).trans (hS t ht)
  rw [E_smul] at h1
  have h2 : Real.exp (t * a) * Pr p (fun i => a ≤ U i - E p U) ≤
      E p (fun i => Real.exp (t * U i - t * E p U)) := by
    rw [Pr, mul_sum]
    refine sum_le_sum fun i _ => ?_
    split_ifs with hi
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hp.1 i)
      nlinarith
    · rw [mul_zero]; exact mul_nonneg (hp.1 i) (Real.exp_pos _).le
  have e : Real.exp (-(t * a)) * Real.exp (t * a) = 1 := by rw [← Real.exp_add]; simp
  calc Pr p (fun i => a ≤ U i - E p U)
      = Real.exp (-(t * a)) * (Real.exp (t * a) * Pr p (fun i => a ≤ U i - E p U)) := by
        rw [← mul_assoc, e, one_mul]
    _ ≤ Real.exp (-(t * a)) * Real.exp (n * (t ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left (h2.trans h1) (Real.exp_pos _).le
    _ = Real.exp (-(a ^ 2) / n) := by
        rw [← Real.exp_add]; congr 1; rw [htd]; field_simp; ring

/-- **Lower tail**: `P(F - E F ≤ -a) ≤ exp(-a² / n)`. -/
theorem MixTree.lower_tail {p : ι → ℝ} (hp : IsProb p) {Z : κ → ι → ℝ} (hZ : NA p Z)
    (hbit : ∀ k i, Z k i = 0 ∨ Z k i = 1) {A : Finset κ} (hA : A.Nonempty) {F : (κ → ℝ) → ℝ}
    (h : MixTree A F) {a : ℝ} (ha : 0 < a) :
    Pr p (fun i => F (fun k => Z k i) - E p (fun i => F (fun k => Z k i)) ≤ -a) ≤
      Real.exp (-(a ^ 2) / A.card) := by
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have h1 := tail_of_S hp (fun i => -F (fun k => Z k i)) hn (fun t ht => by
    have e : (fun i => t * -F (fun k => Z k i)) = fun i => -(t * F (fun k => Z k i)) := by
      funext i; ring
    rw [e, S_neg]
    refine (h.S_le hp hZ ht).trans ?_
    have h1 : ∏ k ∈ A, S p (fun i => t * Z k i) ≤ ∏ _k ∈ A, Real.exp (t ^ 2 / 4) := by
      gcongr with k _
      · exact fun _ _ => (S_pos hp _).le
      · exact S_bit_le hp (hbit k) t
    refine h1.trans (le_of_eq ?_)
    rw [prod_const, ← Real.exp_nat_mul]) ha
  rw [E_neg] at h1
  have e : ∀ i, (a ≤ -F (fun k => Z k i) - -E p (fun i => F (fun k => Z k i))) ↔
      (F (fun k => Z k i) - E p (fun i => F (fun k => Z k i)) ≤ -a) := fun i => by
    constructor <;> intro h <;> linarith
  simpa only [e] using h1

end NqdVariance
