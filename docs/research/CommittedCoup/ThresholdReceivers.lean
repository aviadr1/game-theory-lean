module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Pillar 1: which priors does an `r`-of-`t` threshold receiver reward?

A receiver sees `t` conditionally independent binary tells from a persistent rate
`x` and rejects when at least `r` are nervous.  The sender's pass probability is
the binomial lower tail `cdf t r x = P(Bin(t, x) < r)`.  Its derivative is
`-t * C(t-1, r-1) * x^(r-1) * (1-x)^(t-r)`, which is a single-peaked function of
`x` with its peak at `(r-1)/(t-1)`.  Hence the pass probability is **concave below
that point and convex above it**.  A spread of the hidden rate hurts the sender
below the inflection point and helps above it, for every `1 ≤ r ≤ t`, `t ≥ 2`.
`r = t` (tolerant) gives inflection `1`, `r = 1` (strict) gives `0`, recovering the
dichotomy of `PersistenceMoments.lean`. -/

namespace CommittedCoup.ThresholdReceivers

/-- One binomial mass `P(Bin(t,x) = j)`. -/
noncomputable def bern (t j : ℕ) (x : ℝ) : ℝ := (t.choose j : ℝ) * x ^ j * (1 - x) ^ (t - j)

/-- Lower tail `P(Bin(t,x) < r)`. -/
noncomputable def cdf (t r : ℕ) (x : ℝ) : ℝ := ∑ j ∈ Finset.range r, bern t j x

/-- Unnormalised peak density `x^a (1-x)^b`. -/
noncomputable def dens (a b : ℕ) (x : ℝ) : ℝ := x ^ a * (1 - x) ^ b

theorem hasDerivAt_one_sub_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (1 - y) ^ (n + 1)) (-((n + 1 : ℝ) * (1 - x) ^ n)) x := by
  have := ((hasDerivAt_id x).const_sub 1).pow (n + 1)
  convert this using 1
  · funext y; simp [Pi.pow_apply]
  · simp

theorem hasDerivAt_bern (a b : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ (a + 1) * (1 - y) ^ (b + 1))
      (((a + 1 : ℝ)) * x ^ a * (1 - x) ^ (b + 1) - (b + 1 : ℝ) * x ^ (a + 1) * (1 - x) ^ b) x := by
  have hp := hasDerivAt_pow (a + 1) x
  have hq := hasDerivAt_one_sub_pow b x
  have := hp.mul hq
  convert this using 1
  · push_cast; simp; ring

theorem hasDerivAt_cdf (a : ℕ) : ∀ (b : ℕ) (x : ℝ),
    HasDerivAt (cdf (a + b + 1) (a + 1))
      (-(((a + b + 1 : ℕ) : ℝ) * ((a + b).choose a : ℝ)) * dens a b x) x := by
  induction a with
  | zero =>
    intro b x
    have h : cdf (0 + b + 1) (0 + 1) = fun x => (1 - x) ^ (b + 1) := by
      funext y; simp [cdf, bern]
    rw [h]
    convert hasDerivAt_one_sub_pow b x using 1
    simp [dens]
    ring
  | succ a ih =>
    intro b x
    have h1 := ih (b + 1) x
    have e : a + (b + 1) + 1 = a + 1 + b + 1 := by ring
    rw [e] at h1
    have h2 := (hasDerivAt_bern a b x).const_mul ((a + 1 + b + 1).choose (a + 1) : ℝ)
    have hb : bern (a + 1 + b + 1) (a + 1) =
        fun y => ((a + 1 + b + 1).choose (a + 1) : ℝ) * (y ^ (a + 1) * (1 - y) ^ (b + 1)) := by
      funext y
      have ee : a + 1 + b + 1 - (a + 1) = b + 1 := by omega
      simp only [bern, ee]; ring
    have hsum : cdf (a + 1 + b + 1) (a + 1 + 1) =
        fun y => cdf (a + 1 + b + 1) (a + 1) y + bern (a + 1 + b + 1) (a + 1) y := by
      funext y; simp [cdf, Finset.sum_range_succ]
    rw [hsum, hb]
    refine (h1.add h2).congr_deriv ?_
    have c1 : ((a + b + 1 + 1 : ℕ) : ℝ) * ((a + b + 1).choose a : ℝ) =
        ((a + b + 1 + 1).choose (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (a + b + 1) a
    have c2 : ((a + b + 1 + 1).choose (a + 1) : ℝ) * (b + 1 : ℝ) =
        ((a + b + 1 + 1 : ℕ) : ℝ) * ((a + b + 1).choose (a + 1) : ℝ) := by
      have := Nat.choose_mul_succ_eq (a + b + 1) (a + 1)
      have e3 : a + b + 1 + 1 - (a + 1) = b + 1 := by omega
      rw [e3] at this
      have := congrArg (fun n : ℕ => (n : ℝ)) this
      push_cast at this ⊢
      linarith
    have e5 : a + 1 + b + 1 = a + b + 1 + 1 := by ring
    have e6 : a + 1 + b = a + b + 1 := by ring
    have e7 : a + (b + 1) = a + b + 1 := by ring
    simp only [dens, e6, e7]
    push_cast at c1 c2 ⊢
    linear_combination (-(x ^ a * (1 - x) ^ (b + 1))) * c1 + (-(x ^ (a + 1) * (1 - x) ^ b)) * c2

theorem hasDerivAt_dens (a b : ℕ) (x : ℝ) :
    HasDerivAt (dens a b)
      ((a : ℝ) * x ^ (a - 1) * (1 - x) ^ b + x ^ a * ((b : ℝ) * (1 - x) ^ (b - 1) * -1)) x := by
  have hp := hasDerivAt_pow a x
  have hq := ((hasDerivAt_id x).const_sub 1).pow b
  have := hp.mul hq
  convert this using 1
  · funext y; simp [dens, Pi.pow_apply]
  · simp

/-- Slope times `x (1-x)` factors as the density times a linear form. -/
theorem dens_slope (a b : ℕ) (x : ℝ) :
    x * (1 - x) * ((a : ℝ) * x ^ (a - 1) * (1 - x) ^ b +
        x ^ a * ((b : ℝ) * (1 - x) ^ (b - 1) * -1)) =
      dens a b x * ((a : ℝ) * (1 - x) - (b : ℝ) * x) := by
  unfold dens
  rcases a with _ | a <;> rcases b with _ | b <;> simp [pow_succ] <;> ring

theorem deriv_dens_nonneg {a b : ℕ} {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (h : 0 ≤ (a : ℝ) * (1 - x) - (b : ℝ) * x) : 0 ≤ deriv (dens a b) x := by
  rw [(hasDerivAt_dens a b x).deriv]
  have hd : 0 ≤ dens a b x := by unfold dens; have : 0 < 1 - x := by linarith
                                 positivity
  have := dens_slope a b x
  have hp : 0 < x * (1 - x) := mul_pos hx0 (by linarith)
  have h2 : 0 ≤ x * (1 - x) * ((a : ℝ) * x ^ (a - 1) * (1 - x) ^ b +
        x ^ a * ((b : ℝ) * (1 - x) ^ (b - 1) * -1)) := by rw [this]; exact mul_nonneg hd h
  exact nonneg_of_mul_nonneg_right h2 hp

theorem deriv_dens_nonpos {a b : ℕ} {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (h : (a : ℝ) * (1 - x) - (b : ℝ) * x ≤ 0) : deriv (dens a b) x ≤ 0 := by
  rw [(hasDerivAt_dens a b x).deriv]
  have hd : 0 ≤ dens a b x := by unfold dens; have : 0 < 1 - x := by linarith
                                 positivity
  have := dens_slope a b x
  have hp : 0 < x * (1 - x) := mul_pos hx0 (by linarith)
  have h2 : x * (1 - x) * ((a : ℝ) * x ^ (a - 1) * (1 - x) ^ b +
        x ^ a * ((b : ℝ) * (1 - x) ^ (b - 1) * -1)) ≤ 0 := by
    rw [this]; exact mul_nonpos_of_nonneg_of_nonpos hd h
  by_contra hc
  rw [not_le] at hc
  linarith [mul_pos hp hc]

/-- The peak of the density, `(r-1)/(t-1)` for `a = r-1`, `a + b = t-1`. -/
noncomputable def peak (a b : ℕ) : ℝ := (a : ℝ) / ((a : ℝ) + b)

theorem dens_continuous (a b : ℕ) : Continuous (dens a b) := by
  unfold dens; fun_prop

theorem dens_monotoneOn {a b : ℕ} (hab : 1 ≤ a + b) : MonotoneOn (dens a b) (Set.Icc 0 (peak a b)) := by
  have hpos : (0:ℝ) < (a:ℝ) + b := by exact_mod_cast hab
  have hpk1 : peak a b ≤ 1 := by
    unfold peak; rw [div_le_one hpos]; have : (0:ℝ) ≤ b := Nat.cast_nonneg _; linarith
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (dens_continuous a b).continuousOn
    (fun x _ => (hasDerivAt_dens a b x).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [interior_Icc] at hx
  have hxs : x < peak a b := hx.2
  refine deriv_dens_nonneg hx.1 (lt_of_lt_of_le hxs hpk1) ?_
  unfold peak at hxs
  rw [lt_div_iff₀ hpos] at hxs
  nlinarith

theorem dens_antitoneOn {a b : ℕ} (hab : 1 ≤ a + b) : AntitoneOn (dens a b) (Set.Icc (peak a b) 1) := by
  have hpos : (0:ℝ) < (a:ℝ) + b := by exact_mod_cast hab
  have hpk0 : 0 ≤ peak a b := by unfold peak; positivity
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (dens_continuous a b).continuousOn
    (fun x _ => (hasDerivAt_dens a b x).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [interior_Icc] at hx
  have hxs : peak a b < x := hx.1
  refine deriv_dens_nonpos (lt_of_le_of_lt hpk0 hxs) hx.2 ?_
  unfold peak at hxs
  rw [div_lt_iff₀ hpos] at hxs
  nlinarith

theorem deriv_cdf (a b : ℕ) (x : ℝ) :
    deriv (cdf (a + b + 1) (a + 1)) x =
      -(((a + b + 1 : ℕ) : ℝ) * ((a + b).choose a : ℝ)) * dens a b x :=
  (hasDerivAt_cdf a b x).deriv

theorem cdf_continuous (a b : ℕ) : Continuous (cdf (a + b + 1) (a + 1)) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_cdf a b x).continuousAt

/-- The pass probability of an `r`-of-`t` threshold receiver is convex above the
peak `(r-1)/(t-1)` (here `a = r-1`, `a+b = t-1`). -/
theorem convexOn_cdf {a b : ℕ} (hab : 1 ≤ a + b) :
    ConvexOn ℝ (Set.Icc (peak a b) 1) (cdf (a + b + 1) (a + 1)) := by
  refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _) (cdf_continuous a b).continuousOn
    (fun x _ => (hasDerivAt_cdf a b x).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy hxy
  rw [interior_Icc] at hx hy
  simp only [deriv_cdf]
  have hK : 0 ≤ ((a + b + 1 : ℕ) : ℝ) * ((a + b).choose a : ℝ) := by positivity
  have := dens_antitoneOn hab (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy) hxy
  nlinarith [mul_le_mul_of_nonneg_left this hK]

/-- ... and concave below the peak. -/
theorem concaveOn_cdf {a b : ℕ} (hab : 1 ≤ a + b) :
    ConcaveOn ℝ (Set.Icc 0 (peak a b)) (cdf (a + b + 1) (a + 1)) := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) (cdf_continuous a b).continuousOn
    (fun x _ => (hasDerivAt_cdf a b x).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy hxy
  rw [interior_Icc] at hx hy
  simp only [deriv_cdf]
  have hK : 0 ≤ ((a + b + 1 : ℕ) : ℝ) * ((a + b).choose a : ℝ) := by positivity
  have := dens_monotoneOn hab (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy) hxy
  nlinarith [mul_le_mul_of_nonneg_left this hK]

/-! ### Consequences for a persistent hidden rate -/

variable {ι : Type*} {s : Finset ι} {w q : ι → ℝ}

/-- Pass probability of the `r`-of-`t` receiver (`a = r-1`, `a+b = t-1`) against a
persistent prior with weights `w` on rates `q`. -/
noncomputable def passProb (a b : ℕ) (s : Finset ι) (w q : ι → ℝ) : ℝ :=
  ∑ i ∈ s, w i * cdf (a + b + 1) (a + 1) (q i)

/-- If every possible rate lies above the peak, persistence (any dispersion at all)
weakly raises the sender's pass probability over a fresh draw at the mean rate. -/
theorem persistence_helps_above {a b : ℕ} (hab : 1 ≤ a + b)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw : ∑ i ∈ s, w i = 1)
    (hq : ∀ i ∈ s, q i ∈ Set.Icc (peak a b) 1) :
    cdf (a + b + 1) (a + 1) (∑ i ∈ s, w i * q i) ≤ passProb a b s w q := by
  have := (convexOn_cdf hab).map_sum_le hw0 hw hq
  simpa [passProb, smul_eq_mul] using this

/-- If every possible rate lies below the peak, persistence weakly lowers it. -/
theorem persistence_hurts_below {a b : ℕ} (hab : 1 ≤ a + b)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw : ∑ i ∈ s, w i = 1)
    (hq : ∀ i ∈ s, q i ∈ Set.Icc 0 (peak a b)) :
    passProb a b s w q ≤ cdf (a + b + 1) (a + 1) (∑ i ∈ s, w i * q i) := by
  have := (concaveOn_cdf hab).le_map_sum hw0 hw hq
  simpa [passProb, smul_eq_mul] using this

/-- Two-of-three (`a = 1`, `b = 1`): peak `1/2`, pass probability `1 - 3x² + 2x³`. -/
theorem two_of_three : peak 1 1 = 1 / 2 ∧
    ∀ x, cdf (1 + 1 + 1) (1 + 1) x = 1 - 3 * x ^ 2 + 2 * x ^ 3 := by
  refine ⟨by norm_num [peak], fun x => ?_⟩
  simp [cdf, bern, Finset.sum_range_succ, Nat.choose]
  ring

/-- Its exact second difference is `6 δ² (2c - 1)`: a symmetric spread helps the
sender exactly when the centre exceeds the peak. -/
theorem two_of_three_spread (c δ : ℝ) :
    cdf 3 2 (c - δ) + cdf 3 2 (c + δ) - 2 * cdf 3 2 c = 6 * δ ^ 2 * (2 * c - 1) := by
  have h := two_of_three.2
  have h3 : ∀ x, cdf 3 2 x = 1 - 3 * x ^ 2 + 2 * x ^ 3 := h
  simp only [h3]; ring

/-! ### The optimal persistent load against a two-of-three receiver

The sender may choose any prior on rates in `[0,1]` with a given mean `m`.  The
pass probability `φ(x) = 1 - 3x² + 2x³` is concave on `[0,1/2]` and convex on
`[1/2,1]`, so its concave envelope is `φ` up to the tangency point `1/4` and the
chord to `(1, 0)` afterwards.  Hence a pure load is optimal for `m ≤ 1/4` and a
barbell of the rates `1/4` and `1` is optimal for `m ≥ 1/4`. -/

/-- Tangent-line remainder: `φ(x) - φ(m) - φ'(m)(x-m) = (x-m)²(2x+4m-3)`. -/
theorem tangent_remainder (x m : ℝ) :
    (1 - 3 * x ^ 2 + 2 * x ^ 3) - ((1 - 3 * m ^ 2 + 2 * m ^ 3) + (-6 * m + 6 * m ^ 2) * (x - m))
      = (x - m) ^ 2 * (2 * x + 4 * m - 3) := by ring

/-- Chord remainder: `φ(x) - (9/8)(1-x) = -2 (1-x)(x - 1/4)²`. -/
theorem chord_remainder (x : ℝ) :
    (1 - 3 * x ^ 2 + 2 * x ^ 3) - 9 / 8 * (1 - x) = -2 * (1 - x) * (x - 1 / 4) ^ 2 := by ring

private theorem sum_affine (A B : ℝ) (hw : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * (A + B * q i) = A + B * ∑ i ∈ s, w i * q i := by
  have : ∀ i, w i * (A + B * q i) = A * w i + B * (w i * q i) := fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hw]
  ring

/-- **Barbell upper bound.**  Every prior on `[0,1]` with mean `m` passes a
two-of-three receiver with probability at most `(9/8)(1-m)`. -/
theorem pass_le_chord (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw : ∑ i ∈ s, w i = 1)
    (hq : ∀ i ∈ s, q i ∈ Set.Icc (0:ℝ) 1) :
    ∑ i ∈ s, w i * (1 - 3 * q i ^ 2 + 2 * q i ^ 3) ≤ 9 / 8 * (1 - ∑ i ∈ s, w i * q i) := by
  have h := sum_affine (s := s) (w := w) (q := q) (9 / 8) (-(9 / 8)) hw
  have : ∑ i ∈ s, w i * (1 - 3 * q i ^ 2 + 2 * q i ^ 3) ≤
      ∑ i ∈ s, w i * (9 / 8 + -(9 / 8) * q i) :=
    Finset.sum_le_sum fun i hi => by
      have hqi := hq i hi
      have := chord_remainder (q i)
      have h1 : -2 * (1 - q i) * (q i - 1 / 4) ^ 2 ≤ 0 := by
        have : 0 ≤ 1 - q i := by linarith [hqi.2]
        nlinarith [sq_nonneg (q i - 1 / 4), mul_nonneg this (sq_nonneg (q i - 1 / 4))]
      exact mul_le_mul_of_nonneg_left (by linarith) (hw0 i hi)
  rw [h] at this
  linarith

/-- **Pure upper bound for small means.**  If `m ≤ 1/4` every prior on `[0,1]` with
mean `m` passes with probability at most `φ(m)`. -/
theorem pass_le_pure (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw : ∑ i ∈ s, w i = 1)
    (hq : ∀ i ∈ s, q i ∈ Set.Icc (0:ℝ) 1) (hm : ∑ i ∈ s, w i * q i ≤ 1 / 4) :
    ∑ i ∈ s, w i * (1 - 3 * q i ^ 2 + 2 * q i ^ 3) ≤
      1 - 3 * (∑ i ∈ s, w i * q i) ^ 2 + 2 * (∑ i ∈ s, w i * q i) ^ 3 := by
  set m := ∑ i ∈ s, w i * q i with hmdef
  have h := sum_affine (s := s) (w := w) (q := q)
    ((1 - 3 * m ^ 2 + 2 * m ^ 3) - (-6 * m + 6 * m ^ 2) * m) (-6 * m + 6 * m ^ 2) hw
  have : ∑ i ∈ s, w i * (1 - 3 * q i ^ 2 + 2 * q i ^ 3) ≤
      ∑ i ∈ s, w i * (((1 - 3 * m ^ 2 + 2 * m ^ 3) - (-6 * m + 6 * m ^ 2) * m) +
        (-6 * m + 6 * m ^ 2) * q i) :=
    Finset.sum_le_sum fun i hi => by
      have hqi := hq i hi
      have hm0 : 0 ≤ m := Finset.sum_nonneg fun j hj => mul_nonneg (hw0 j hj) (hq j hj).1
      have := tangent_remainder (q i) m
      have h1 : (q i - m) ^ 2 * (2 * q i + 4 * m - 3) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith [hqi.2])
      exact mul_le_mul_of_nonneg_left (by nlinarith) (hw0 i hi)
  rw [h] at this
  nlinarith [this]

/-- The bound is attained: weights `4(1-m)/3` on rate `1/4` and the rest on rate `1`
give mean `m` and pass probability exactly `(9/8)(1-m)`, for `1/4 ≤ m ≤ 1`. -/
theorem barbell_attains (m : ℝ) :
    (4 * (1 - m) / 3) * (1 - 3 * (1 / 4 : ℝ) ^ 2 + 2 * (1 / 4 : ℝ) ^ 3) +
      (1 - 4 * (1 - m) / 3) * (1 - 3 * (1 : ℝ) ^ 2 + 2 * (1 : ℝ) ^ 3) = 9 / 8 * (1 - m) ∧
    (4 * (1 - m) / 3) * (1 / 4) + (1 - 4 * (1 - m) / 3) * 1 = m := by
  constructor <;> ring

end CommittedCoup.ThresholdReceivers
