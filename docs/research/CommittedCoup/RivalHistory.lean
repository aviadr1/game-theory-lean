module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace CommittedCoup.RivalHistory

/-! Winning equity in independently restarted Captain/Contessa endgames. All
scores in the two-match certificate below are for the claimant. The companion
note derives the payoff table and the observable feedback from Coup actions. -/

inductive Skill | low | high
inductive Reply | pass | challenge | nervous | steady
inductive Feedback | captainN | captainS | contessaN | contessaS

def falseRate : Skill → ℚ
  | .low => 3/10
  | .high => 9/10

/-- Guaranteed by always stealing, delivering true Steals at rate 2/5, and
taking the winning continuation when available. -/
def win (s : Skill) : Reply → ℚ
  | .pass => 2/5
  | .challenge => 3/5
  | .nervous => (3/5)*(2/5) + (2/5)*(1-falseRate s)
  | .steady => (3/5)*(1-2/5) + (2/5)*falseRate s

def stage (low high : ℚ) (r : Reply) : ℚ := low*win .low r + high*win .high r

/-- Unnormalized mass of (skill, first-round feedback) under the lower strategy. -/
def mass (s : Skill) : Feedback → ℚ
  | .captainN => (1/2)*(3/5)*(2/5)
  | .captainS => (1/2)*(3/5)*(1-2/5)
  | .contessaN => (1/2)*(2/5)*falseRate s
  | .contessaS => (1/2)*(2/5)*(1-falseRate s)

def secondReply : Feedback → Reply
  | .contessaN => .nervous
  | _ => .pass

def after (h : Feedback) (r : Reply) : ℚ := stage (mass .low h) (mass .high h) r

theorem first_best (r : Reply) : stage (1/2) (1/2) .pass ≤ stage (1/2) (1/2) r := by
  cases r <;> norm_num [stage, win, falseRate]

theorem second_best (h : Feedback) (r : Reply) : after h (secondReply h) ≤ after h r := by
  cases h <;> cases r <;> norm_num [after, secondReply, stage, mass, win, falseRate]

def two (r : Reply) (next : Feedback → Reply) : ℚ :=
  (stage (1/2) (1/2) r + after .captainN (next .captainN) + after .captainS (next .captainS)
    + after .contessaN (next .contessaN) + after .contessaS (next .contessaS))/2

theorem lower_certificate (r : Reply) (next : Feedback → Reply) : 491/1250 ≤ two r next := by
  have v : two .pass secondReply = 491/1250 := by
    norm_num [two, after, secondReply, stage, mass, win, falseRate]
  unfold two at *
  linarith [first_best r, second_best .captainN (next .captainN),
    second_best .captainS (next .captainS), second_best .contessaN (next .contessaN),
    second_best .contessaS (next .contessaS)]

/-- Responding with pass or challenge-only-on-nervous in the last match.
x is true nervous Steal mass, q is attempted false Steal mass. -/
theorem last_bounds (s : Skill) (x q : ℚ) (hx : x ≤ (3/5)*(2/5)) (hq : q ≤ 2/5) :
    q ≤ win s .pass ∧ x + q*(1-falseRate s) ≤ win s .nervous := by
  cases s <;> norm_num [win, falseRate] at * <;> constructor <;> linarith

/-- A false claimant can withhold the first Steal. The maximum retains that
option. All histories other than an attempted nervous bluff lead to pass. -/
def upperTotal (s : Skill) : ℚ :=
  (3/5)*win s .pass +
  (2/5)*max (win s .pass) (1 + falseRate s*win s .nervous + (1-falseRate s)*win s .pass)

theorem upper_certificate : (upperTotal .low + upperTotal .high)/4 = 491/1250 := by
  norm_num [upperTotal, win, falseRate]

/-- At threshold r = p*h/F, the low-skill-index case here means the *lower
false nervous rate* b. Even strategic withholding (q ≤ F) costs the learner
at most (r-b) per attempted bluff when it uses nervous instead of pass. -/
theorem charge_nervous (F q r b : ℝ) (hq : q ≤ F) (hr : r ≤ 1) :
    F*r + q*(1-b) - F ≤ q*(r-b) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hr)]

theorem charge_pass (F q r b : ℝ) (hq : q ≤ F) (hr : 0 ≤ r) (hb : b ≤ 1) :
    q - F*(r+1-b) ≤ q*(b-r) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ r+1-b by linarith)]

/-- Total weighted classification error on all binary tell strings of length n.
x,y are square roots of incoming masses. Each pair of factors consists of
the square roots of the two models' likelihoods for the same tell. -/
def errorMass (a b c d : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, x, y => min (x*x) (y*y)
  | n+1, x, y => errorMass a b c d n (a*x) (b*y) + errorMass a b c d n (c*x) (d*y)

theorem overlap_bound {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    errorMass a b c d n x y ≤ x*y*(a*b+c*d)^n := by
  induction n generalizing x y with
  | zero =>
    simp only [errorMass, pow_zero, mul_one]
    rcases le_total x y with h | h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h hx)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right h hy)
  | succ n ih =>
    unfold errorMass
    calc
      _ ≤ (a*x)*(b*y)*(a*b+c*d)^n + (c*x)*(d*y)*(a*b+c*d)^n :=
        add_le_add (ih (mul_nonneg ha hx) (mul_nonneg hb hy))
          (ih (mul_nonneg hc hx) (mul_nonneg hd hy))
      _ = _ := by rw [pow_succ]; ring

/-- Cumulative cost of a wrong response before each successive diagnostic tell. -/
def budget (a b c d x y : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => budget a b c d x y n + errorMass a b c d n x y

theorem budget_bound {a b c d x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : a*b+c*d ≤ 1) (n : ℕ) :
    (1-(a*b+c*d))*budget a b c d x y n ≤ x*y*(1-(a*b+c*d)^n) := by
  induction n with
  | zero => simp [budget]
  | succ n ih =>
    have step := mul_le_mul_of_nonneg_left (overlap_bound ha hb hc hd n hx hy) (sub_nonneg.mpr hr)
    simp only [budget, mul_add, pow_succ]
    linarith only [ih, step]

/-- Applied with x = √(j-1), y = √j to sum the empirical-rate error bound. -/
theorem root_increment (x y : ℝ) (h : y^2 - x^2 = 1) :
    1 ≤ (2*y)*(y-x) := by
  nlinarith [sq_nonneg (y-x)]

/-- Bernoulli bound on loss of squared affinity after n independent samples. -/
theorem product_affinity_loss (u : ℝ) (hu : u ≤ 1) (n : ℕ) :
    1 - (1-u)^n ≤ n*u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu)
    rw [pow_succ, Nat.cast_succ]
    nlinarith only [step, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg u)]

end CommittedCoup.RivalHistory
