import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic

/-!
# `Var f(X, Y) ≤ Var X + Var Y` for negatively quadrant dependent `X, Y`

A finitely supported law is given by weights `p : ι → ℝ` on a finite type and `X Y : ι → ℝ`.
-/

open Finset

namespace NqdVariance

variable {ι : Type*} [Fintype ι]

/-- `p` is a probability vector. -/
def IsProb (p : ι → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- Expectation. -/
def E (p : ι → ℝ) (U : ι → ℝ) : ℝ := ∑ i, p i * U i

/-- Variance. -/
def Var (p : ι → ℝ) (U : ι → ℝ) : ℝ := E p (fun i => (U i - E p U) ^ 2)

open Classical in
/-- Probability of an event. -/
noncomputable def Pr (p : ι → ℝ) (A : ι → Prop) : ℝ := ∑ i, if A i then p i else 0

/-- Negative quadrant dependence. -/
def NQD (p : ι → ℝ) (X Y : ι → ℝ) : Prop :=
  ∀ a b : ℝ, Pr p (fun i => a ≤ X i ∧ b ≤ Y i) ≤ Pr p (fun i => a ≤ X i) * Pr p (fun i => b ≤ Y i)

/-- Nondecreasing in each argument and 1-Lipschitz for the `ℓ¹` distance. -/
def IncLip (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ y, Monotone fun x => f x y) ∧ (∀ x, Monotone fun y => f x y) ∧
    ∀ x y x' y', |f x y - f x' y'| ≤ |x - x'| + |y - y'|

/-! ### The pointwise inequality -/

/-- The key inequality in abstract form: `F` is the centred value, `a`, `b` the values on the
two axes. -/
theorem key_real {x y a b F : ℝ}
    (hx : (0 ≤ x ∧ 0 ≤ a ∧ a ≤ x ∧ b ≤ F ∧ F ≤ b + x) ∨
          (x ≤ 0 ∧ a ≤ 0 ∧ x ≤ a ∧ F ≤ b ∧ b + x ≤ F))
    (hy : (0 ≤ y ∧ 0 ≤ b ∧ b ≤ y ∧ a ≤ F ∧ F ≤ a + y) ∨
          (y ≤ 0 ∧ b ≤ 0 ∧ y ≤ b ∧ F ≤ a ∧ a + y ≤ F)) :
    F ^ 2 + (F - a - b) ^ 2 ≤ x ^ 2 + y ^ 2 + 2 * (a * b) := by
  obtain ⟨g, rfl⟩ : ∃ g, F = a + b + g := ⟨F - a - b, by ring⟩
  obtain ⟨s, rfl⟩ : ∃ s, x = a + s := ⟨x - a, by ring⟩
  obtain ⟨t, rfl⟩ : ∃ t, y = b + t := ⟨y - b, by ring⟩
  have goal' : 0 ≤ s ^ 2 + t ^ 2 + 2 * a * (s - g) + 2 * b * (t - g) - 2 * g ^ 2 := by
    rcases hx with ⟨_, ha, hs, h1, h2⟩ | ⟨_, ha, hs, h1, h2⟩ <;>
    rcases hy with ⟨_, hb, ht, h3, h4⟩ | ⟨_, hb, ht, h3, h4⟩ <;>
    rcases le_total 0 g with hg | hg
    · nlinarith [mul_nonneg ha (by linarith : 0 ≤ s - g), mul_nonneg hb (by linarith : 0 ≤ t - g),
        mul_nonneg hg (by linarith : 0 ≤ s - g), mul_nonneg hg (by linarith : 0 ≤ t - g),
        sq_nonneg (s - g), sq_nonneg (t - g)]
    · nlinarith [mul_nonneg ha (by linarith : 0 ≤ s), mul_nonneg hb (by linarith : 0 ≤ t),
        mul_nonneg (neg_nonneg.2 hg) (by linarith : 0 ≤ a + g),
        mul_nonneg (neg_nonneg.2 hg) (by linarith : 0 ≤ b + g), sq_nonneg s, sq_nonneg t]
    · nlinarith [mul_nonneg ha (by linarith : 0 ≤ s - g),
        mul_nonneg (neg_nonneg.2 hb) (by linarith : 0 ≤ -t),
        mul_nonneg hg (by linarith : 0 ≤ -b - g), sq_nonneg s, sq_nonneg t]
    · nlinarith [mul_nonneg (neg_nonneg.2 hb) (by linarith : 0 ≤ g - t),
        mul_nonneg ha (by linarith : 0 ≤ s),
        mul_nonneg (neg_nonneg.2 hg) (by linarith : 0 ≤ a + g), sq_nonneg s, sq_nonneg t]
    · nlinarith [mul_nonneg hb (by linarith : 0 ≤ t - g),
        mul_nonneg (neg_nonneg.2 ha) (by linarith : 0 ≤ -s),
        mul_nonneg hg (by linarith : 0 ≤ -a - g), sq_nonneg s, sq_nonneg t]
    · nlinarith [mul_nonneg (neg_nonneg.2 ha) (by linarith : 0 ≤ g - s),
        mul_nonneg hb (by linarith : 0 ≤ t),
        mul_nonneg (neg_nonneg.2 hg) (by linarith : 0 ≤ b + g), sq_nonneg s, sq_nonneg t]
    · nlinarith [mul_nonneg (neg_nonneg.2 ha) (by linarith : 0 ≤ -s),
        mul_nonneg (neg_nonneg.2 hb) (by linarith : 0 ≤ -t),
        mul_nonneg hg (by linarith : 0 ≤ -a - g), mul_nonneg hg (by linarith : 0 ≤ -b - g),
        sq_nonneg s, sq_nonneg t]
    · nlinarith [mul_nonneg (neg_nonneg.2 ha) (by linarith : 0 ≤ g - s),
        mul_nonneg (neg_nonneg.2 hb) (by linarith : 0 ≤ g - t),
        mul_nonneg (neg_nonneg.2 hg) (by linarith : 0 ≤ g - s),
        mul_nonneg (neg_nonneg.2 hg) (by linarith : 0 ≤ g - t),
        sq_nonneg (s - g), sq_nonneg (t - g)]
  nlinarith [goal']

/-- The key inequality for an increasing 1-Lipschitz `f` and any base point `(u, v)`. -/
theorem key {f : ℝ → ℝ → ℝ} (hf : IncLip f) (u v x y : ℝ) :
    (f x y - f u v) ^ 2 + (f x y - f x v - f u y + f u v) ^ 2 ≤
      (x - u) ^ 2 + (y - v) ^ 2 + 2 * ((f x v - f u v) * (f u y - f u v)) := by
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
  have h := key_real (x := x - u) (y := y - v) (a := f x v - f u v) (b := f u y - f u v)
    (F := f x y - f u v) ?_ ?_
  · convert h using 2; ring
  · rcases le_total u x with h | h
    · left; have h1 := Lx v u x h; have h2 := Lx y u x h
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · right; have h1 := Lx v x u h; have h2 := Lx y x u h
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rcases le_total v y with h | h
    · left; have h1 := Ly u v y h; have h2 := Ly x v y h
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · right; have h1 := Ly u y v h; have h2 := Ly x y v h
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ### Expectations -/

theorem E_add (p U V : ι → ℝ) : E p (fun i => U i + V i) = E p U + E p V := by
  simp [E, mul_add, sum_add_distrib]

theorem E_smul (p U : ι → ℝ) (c : ℝ) : E p (fun i => c * U i) = c * E p U := by
  simp only [E, mul_sum]; exact sum_congr rfl fun i _ => by ring

theorem E_const {p : ι → ℝ} (hp : IsProb p) (c : ℝ) : E p (fun _ => c) = c := by
  simp [E, ← sum_mul, hp.2]

theorem E_sub_const {p : ι → ℝ} (hp : IsProb p) (U : ι → ℝ) (c : ℝ) :
    E p (fun i => U i - c) = E p U - c := by
  have := E_add p U (fun _ => -c)
  rw [E_const hp] at this
  simpa [sub_eq_add_neg] using this

theorem E_mono {p : ι → ℝ} (hp : IsProb p) {U V : ι → ℝ} (h : ∀ i, U i ≤ V i) :
    E p U ≤ E p V := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)

/-- Second moment about any point. -/
theorem E_sq_sub {p : ι → ℝ} (hp : IsProb p) (U : ι → ℝ) (c : ℝ) :
    E p (fun i => (U i - c) ^ 2) = Var p U + (E p U - c) ^ 2 := by
  have h : ∀ i, (U i - c) ^ 2 =
      ((U i - E p U) ^ 2 + (2 * (E p U - c)) * (U i - E p U)) + (E p U - c) ^ 2 :=
    fun i => by ring
  simp only [h]
  rw [E_add, E_add, E_smul, E_sub_const hp, E_const hp, Var]; ring

theorem Var_nonneg {p : ι → ℝ} (hp : IsProb p) (U : ι → ℝ) : 0 ≤ Var p U :=
  sum_nonneg fun i _ => mul_nonneg (hp.1 i) (sq_nonneg _)

/-- The inequality from the single covariance bound that the proof uses. -/
theorem var_le_of_cov {p : ι → ℝ} (hp : IsProb p) (X Y : ι → ℝ) {f : ℝ → ℝ → ℝ} (hf : IncLip f)
    (hcov : E p (fun i => f (X i) (E p Y) * f (E p X) (Y i)) ≤
      E p (fun i => f (X i) (E p Y)) * E p (fun i => f (E p X) (Y i))) :
    Var p (fun i => f (X i) (Y i)) ≤ Var p X + Var p Y := by
  set u := E p X with hu
  set v := E p Y with hv
  set c := f u v with hc
  set A := E p (fun i => f (X i) v) with hA
  set B := E p (fun i => f u (Y i)) with hB
  set M := E p (fun i => f (X i) (Y i)) with hM
  have h1 := E_mono hp fun i => key hf u v (X i) (Y i)
  rw [E_add, E_add, E_add, E_smul, E_sq_sub hp, E_sq_sub hp X, E_sq_sub hp Y] at h1
  rw [← hu, ← hv, ← hc, ← hM] at h1
  -- second moment of the interaction term
  have h2 : (M - A - B + c) ^ 2 ≤
      E p (fun i => (f (X i) (Y i) - f (X i) v - f u (Y i) + c) ^ 2) := by
    have e := E_sq_sub hp (fun i => f (X i) (Y i) - f (X i) v - f u (Y i) + c) 0
    have m : E p (fun i => f (X i) (Y i) - f (X i) v - f u (Y i) + c) = M - A - B + c := by
      have : ∀ i, f (X i) (Y i) - f (X i) v - f u (Y i) + c =
          ((f (X i) (Y i) + (-1) * f (X i) v) + (-1) * f u (Y i)) + c := fun i => by ring
      simp only [this]
      rw [E_add, E_add, E_add, E_smul, E_smul, E_const hp]; ring
    simp only [sub_zero] at e
    rw [e, m]
    linarith [Var_nonneg hp (fun i => f (X i) (Y i) - f (X i) v - f u (Y i) + c)]
  -- the cross term
  have h3 : E p (fun i => (f (X i) v - c) * (f u (Y i) - c)) ≤ (A - c) * (B - c) := by
    have : ∀ i, (f (X i) v - c) * (f u (Y i) - c) =
        ((f (X i) v * f u (Y i) + (-c) * f (X i) v) + (-c) * f u (Y i)) + c * c :=
      fun i => by ring
    simp only [this]
    rw [E_add, E_add, E_add, E_smul, E_smul, E_const hp]
    nlinarith [hcov]
  nlinarith [h1, h2, h3, sq_nonneg (2 * (M - c) - (A - c) - (B - c)),
    sq_nonneg ((A - c) - (B - c))]

/-! ### NQD gives the covariance bound -/

omit [Fintype ι] in
/-- Finite Abel summation: if all upper sums of `w` are `≤ 0`, so is `∑ w φ(X)`, `φ ≥ 0` monotone. -/
theorem upper_sum_nonpos (X w : ι → ℝ) {φ : ℝ → ℝ} (hφ : Monotone φ) (s : Finset ι) :
    ∀ c : ℝ, (∀ i ∈ s, c ≤ φ (X i)) →
      (∀ j ∈ s, ∑ i ∈ s with X j ≤ X i, w i ≤ 0) → ∑ i ∈ s, w i * (φ (X i) - c) ≤ 0 := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    intro c hc hw
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨m, hm, hmin⟩ := s.exists_min_image X hne
    set s' := s.filter (fun i => X m < X i) with hs'
    have hss : s' ⊂ s := (filter_ssubset).2 ⟨m, hm, lt_irrefl _⟩
    have h1 := ih s' hss (φ (X m)) (fun i hi => hφ (mem_filter.1 hi).2.le) (by
      intro j hj
      have hj' := mem_filter.1 hj
      have : s'.filter (fun i => X j ≤ X i) = s.filter (fun i => X j ≤ X i) := by
        ext i; simp only [hs', mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hj'.2.trans_le h.2⟩, h.2⟩⟩
      rw [this]; exact hw j hj'.1)
    have h2 : ∑ i ∈ s, w i ≤ 0 := by
      have := hw m hm
      rwa [filter_true_of_mem hmin] at this
    have h3 : ∑ i ∈ s, w i * (φ (X i) - φ (X m)) = ∑ i ∈ s', w i * (φ (X i) - φ (X m)) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro i hi hni
      have : X i = X m := le_antisymm
        (not_lt.1 fun h => hni (mem_filter.2 ⟨hi, h⟩)) (hmin i hi)
      rw [this]; ring
    have h4 : ∑ i ∈ s, w i * (φ (X i) - c) =
        ∑ i ∈ s, w i * (φ (X i) - φ (X m)) + (∑ i ∈ s, w i) * (φ (X m) - c) := by
      rw [sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [h4, h3]
    have := mul_nonpos_of_nonpos_of_nonneg h2 (sub_nonneg.2 (hc m hm))
    linarith

/-- With total weight zero no lower bound on `φ` is needed. -/
theorem sum_mul_nonpos (X w : ι → ℝ) {φ : ℝ → ℝ} (hφ : Monotone φ) (h0 : ∑ i, w i = 0)
    (hw : ∀ a : ℝ, ∑ i with a ≤ X i, w i ≤ 0) : ∑ i, w i * φ (X i) ≤ 0 := by
  classical
  rcases (univ : Finset ι).eq_empty_or_nonempty with h | hne
  · rw [h]; simp
  obtain ⟨m, -, hmin⟩ := (univ : Finset ι).exists_min_image X hne
  have := upper_sum_nonpos X w hφ univ (φ (X m)) (fun i hi => hφ (hmin i hi)) (fun j _ => hw (X j))
  have e : ∑ i, w i * (φ (X i) - φ (X m)) = ∑ i, w i * φ (X i) - (∑ i, w i) * φ (X m) := by
    rw [sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e, h0] at this; linarith

/-- Hoeffding/Lehmann: NQD gives `E φ(X)ψ(Y) ≤ E φ(X) E ψ(Y)` for nondecreasing `φ, ψ`. -/
theorem NQD.cov_le {p X Y : ι → ℝ} (hp : IsProb p) (h : NQD p X Y) {φ ψ : ℝ → ℝ}
    (hφ : Monotone φ) (hψ : Monotone ψ) :
    E p (fun i => φ (X i) * ψ (Y i)) ≤ E p (fun i => φ (X i)) * E p (fun i => ψ (Y i)) := by
  classical
  have step1 : ∀ b : ℝ,
      ∑ i, (p i * ((if b ≤ Y i then 1 else 0) - Pr p (fun i => b ≤ Y i))) * φ (X i) ≤ 0 := by
    intro b
    apply sum_mul_nonpos X _ hφ
    · simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp.2, Pr]; simp
    · intro a
      have := h a b
      have e : ∑ i with a ≤ X i, p i * ((if b ≤ Y i then 1 else 0) - Pr p (fun i => b ≤ Y i)) =
          Pr p (fun i => a ≤ X i ∧ b ≤ Y i) - Pr p (fun i => a ≤ X i) * Pr p (fun i => b ≤ Y i) := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul]
        congr 1
        · rw [sum_filter, Pr]
          refine sum_congr rfl fun i _ => ?_
          by_cases h1 : a ≤ X i <;> by_cases h2 : b ≤ Y i <;> simp [h1, h2]
        · rw [sum_filter]; congr 1
      rw [e]; linarith
  have step2 := sum_mul_nonpos Y (fun i => p i * (φ (X i) - E p (fun i => φ (X i)))) hψ
    (by simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp.2, E]; ring)
    (by
      intro b
      have e : ∑ i with b ≤ Y i, p i * (φ (X i) - E p (fun i => φ (X i))) =
          ∑ i, (p i * ((if b ≤ Y i then 1 else 0) - Pr p (fun i => b ≤ Y i))) * φ (X i) := by
        have e1 : ∑ i, (p i * ((if b ≤ Y i then 1 else 0) - Pr p (fun i => b ≤ Y i))) * φ (X i) =
            ∑ i, (if b ≤ Y i then p i * φ (X i) else 0) -
              Pr p (fun i => b ≤ Y i) * E p (fun i => φ (X i)) := by
          rw [E, mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
        have e2 : ∑ i with b ≤ Y i, p i * (φ (X i) - E p (fun i => φ (X i))) =
            ∑ i, (if b ≤ Y i then p i * φ (X i) else 0) -
              Pr p (fun i => b ≤ Y i) * E p (fun i => φ (X i)) := by
          rw [sum_filter, Pr, sum_mul, ← sum_sub_distrib]
          refine sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
        rw [e1, e2]
      rw [e]; exact step1 b)
  have e : ∑ i, p i * (φ (X i) - E p (fun i => φ (X i))) * ψ (Y i) =
      E p (fun i => φ (X i) * ψ (Y i)) - E p (fun i => φ (X i)) * E p (fun i => ψ (Y i)) := by
    have : ∀ i, p i * (φ (X i) - E p (fun i => φ (X i))) * ψ (Y i) =
      p i * (φ (X i) * ψ (Y i)) - E p (fun i => φ (X i)) * (p i * ψ (Y i)) := fun i => by ring
    simp only [this, sum_sub_distrib, ← mul_sum]; rfl
  rw [e] at step2; linarith

/-- **Main theorem.** For a finitely supported NQD pair and `f` nondecreasing in each argument and
1-Lipschitz for `ℓ¹`, `Var f(X, Y) ≤ Var X + Var Y`. -/
theorem var_le_of_nqd {p X Y : ι → ℝ} (hp : IsProb p) (h : NQD p X Y) {f : ℝ → ℝ → ℝ}
    (hf : IncLip f) : Var p (fun i => f (X i) (Y i)) ≤ Var p X + Var p Y :=
  var_le_of_cov hp X Y hf (h.cov_le hp (hf.1 _) (hf.2.1 _))

open Classical in
/-- The main theorem with every definition unfolded, for a law `p` on a finite set `s ⊆ ℝ × ℝ`. -/
theorem var_le_law (s : Finset (ℝ × ℝ)) (p : ℝ × ℝ → ℝ) (hp0 : ∀ z ∈ s, 0 ≤ p z)
    (hp1 : ∑ z ∈ s, p z = 1)
    (hnqd : ∀ a b : ℝ, ∑ z ∈ s with a ≤ z.1 ∧ b ≤ z.2, p z ≤
      (∑ z ∈ s with a ≤ z.1, p z) * ∑ z ∈ s with b ≤ z.2, p z)
    (f : ℝ → ℝ → ℝ) (hx : ∀ y x x', x ≤ x' → f x y ≤ f x' y)
    (hy : ∀ x y y', y ≤ y' → f x y ≤ f x y')
    (hl : ∀ x y x' y', |f x y - f x' y'| ≤ |x - x'| + |y - y'|) :
    ∑ z ∈ s, p z * (f z.1 z.2 - ∑ w ∈ s, p w * f w.1 w.2) ^ 2 ≤
      ∑ z ∈ s, p z * (z.1 - ∑ w ∈ s, p w * w.1) ^ 2 +
      ∑ z ∈ s, p z * (z.2 - ∑ w ∈ s, p w * w.2) ^ 2 := by
  have h := var_le_of_nqd (p := fun z : s => p z) (X := fun z => z.1.1) (Y := fun z => z.1.2)
    ⟨fun z => hp0 z z.2, by rw [← hp1]; exact sum_coe_sort s p⟩ (fun a b => by
      have h := hnqd a b
      simp only [sum_filter] at h
      rw [← sum_coe_sort s, ← sum_coe_sort s, ← sum_coe_sort s] at h
      simpa only [Pr] using h) (f := f) ⟨fun y x x' h => hx y x x' h, fun x y y' h => hy x y y' h, hl⟩
  simp only [Var, E] at h
  rw [sum_coe_sort s (fun z => p z * f z.1 z.2), sum_coe_sort s (fun z => p z * z.1),
    sum_coe_sort s (fun z => p z * z.2),
    sum_coe_sort s (fun z => p z * (f z.1 z.2 - ∑ w ∈ s, p w * f w.1 w.2) ^ 2),
    sum_coe_sort s (fun z => p z * (z.1 - ∑ w ∈ s, p w * w.1) ^ 2),
    sum_coe_sort s (fun z => p z * (z.2 - ∑ w ∈ s, p w * w.2) ^ 2)] at h
  exact h

/-! ### Corollary: read-once compositions under negative association -/

variable {κ : Type*} [DecidableEq κ]

/-- `F` depends only on the coordinates in `S`. -/
def DependsOnly (F : (κ → ℝ) → ℝ) (S : Finset κ) : Prop :=
  ∀ z z' : κ → ℝ, (∀ k ∈ S, z k = z' k) → F z = F z'

/-- Negative association of the family `Z k`, `k : κ`. -/
def NA (p : ι → ℝ) (Z : κ → ι → ℝ) : Prop :=
  ∀ (S T : Finset κ), Disjoint S T → ∀ F G : (κ → ℝ) → ℝ, Monotone F → Monotone G →
    DependsOnly F S → DependsOnly G T →
    E p (fun i => F (fun k => Z k i) * G (fun k => Z k i)) ≤
      E p (fun i => F (fun k => Z k i)) * E p (fun i => G (fun k => Z k i))

/-- Functions built from single coordinates by repeatedly combining values of disjoint blocks, two
at a time, with nondecreasing 1-Lipschitz maps. -/
inductive ReadOnce : Finset κ → ((κ → ℝ) → ℝ) → Prop
  | leaf (k : κ) : ReadOnce {k} (fun z => z k)
  | node {S T : Finset κ} {F G : (κ → ℝ) → ℝ} {f : ℝ → ℝ → ℝ} (hS : ReadOnce S F)
      (hT : ReadOnce T G) (hST : Disjoint S T) (hf : IncLip f) :
      ReadOnce (S ∪ T) (fun z => f (F z) (G z))

theorem ReadOnce.dependsOnly {S : Finset κ} {F : (κ → ℝ) → ℝ} (h : ReadOnce S F) :
    DependsOnly F S := by
  induction h with
  | leaf k => intro z z' h; exact h k (mem_singleton_self k)
  | node _ _ _ _ ih1 ih2 =>
    intro z z' h
    simp only [ih1 z z' fun k hk => h k (mem_union_left _ hk),
      ih2 z z' fun k hk => h k (mem_union_right _ hk)]

theorem ReadOnce.monotone {S : Finset κ} {F : (κ → ℝ) → ℝ} (h : ReadOnce S F) : Monotone F := by
  induction h with
  | leaf k => exact fun z z' h => h k
  | node _ _ _ hf ih1 ih2 => exact fun z z' h => (hf.1 _ (ih1 h)).trans (hf.2.1 _ (ih2 h))

/-- Under negative association the values of read-once functions of disjoint blocks are NQD. -/
theorem ReadOnce.nqd {p : ι → ℝ} {Z : κ → ι → ℝ} (hZ : NA p Z) {S T : Finset κ}
    {F G : (κ → ℝ) → ℝ} (hF : ReadOnce S F) (hG : ReadOnce T G) (hST : Disjoint S T) :
    NQD p (fun i => F (fun k => Z k i)) (fun i => G (fun k => Z k i)) := by
  classical
  intro a b
  have ind : ∀ c : ℝ, Monotone fun t : ℝ => if c ≤ t then (1 : ℝ) else 0 := by
    intro c t t' h
    by_cases h1 : c ≤ t
    · simp [h1, h1.trans h]
    · simp only [h1, ite_false]; split_ifs <;> norm_num
  have h := hZ S T hST (fun z => if a ≤ F z then 1 else 0) (fun z => if b ≤ G z then 1 else 0)
    ((ind a).comp hF.monotone) ((ind b).comp hG.monotone)
    (fun z z' h => by simp only [hF.dependsOnly z z' h])
    (fun z z' h => by simp only [hG.dependsOnly z z' h])
  have e : ∀ A : ι → Prop, Pr p A = E p (fun i => if A i then 1 else 0) := fun A => by
    simp [Pr, E]
  rw [e, e, e]
  convert h using 3 with i
  by_cases h1 : a ≤ F (fun k => Z k i) <;> by_cases h2 : b ≤ G (fun k => Z k i) <;> simp [h1, h2]

/-- Read-once compositions under negative association: `Var F ≤ ∑ Var Z_k` over the block. -/
theorem ReadOnce.var_le {p : ι → ℝ} (hp : IsProb p) {Z : κ → ι → ℝ} (hZ : NA p Z)
    {S : Finset κ} {F : (κ → ℝ) → ℝ} (h : ReadOnce S F) :
    Var p (fun i => F (fun k => Z k i)) ≤ ∑ k ∈ S, Var p (Z k) := by
  induction h with
  | leaf k => simp
  | @node S T F G f hS hT hST hf ih1 ih2 =>
    rw [sum_union hST]
    refine le_trans (var_le_of_cov hp (fun i => F (fun k => Z k i)) (fun i => G (fun k => Z k i))
      hf ?_) (add_le_add ih1 ih2)
    exact hZ S T hST (fun z => f (F z) _) (fun z => f _ (G z))
      (fun z z' h => hf.1 _ (hS.monotone h)) (fun z z' h => hf.2.1 _ (hT.monotone h))
      (fun z z' h => by simp only [hS.dependsOnly z z' h])
      (fun z z' h => by simp only [hT.dependsOnly z z' h])

/-- A `{0,1}`-valued variable has variance at most `1/4`. -/
theorem var_bit_le {p : ι → ℝ} (hp : IsProb p) {U : ι → ℝ} (hU : ∀ i, U i = 0 ∨ U i = 1) :
    Var p U ≤ 1 / 4 := by
  have h := E_sq_sub hp U (1 / 2)
  have : ∀ i, (U i - 1 / 2) ^ 2 = 1 / 4 := fun i => by rcases hU i with h | h <;> rw [h] <;> norm_num
  simp only [this] at h
  rw [E_const hp] at h
  nlinarith [sq_nonneg (E p U - 1 / 2)]

/-- For negatively associated bits, a read-once composition using the block `S` has variance at
most `|S| / 4`, hence at most `n / 4`. -/
theorem ReadOnce.var_bits_le {p : ι → ℝ} (hp : IsProb p) {Z : κ → ι → ℝ} (hZ : NA p Z)
    (hbit : ∀ k i, Z k i = 0 ∨ Z k i = 1) {S : Finset κ} {F : (κ → ℝ) → ℝ} (h : ReadOnce S F) :
    Var p (fun i => F (fun k => Z k i)) ≤ (S.card : ℝ) / 4 := by
  refine (h.var_le hp hZ).trans ((sum_le_sum fun k _ => var_bit_le hp (hbit k)).trans ?_)
  rw [sum_const, nsmul_eq_mul]; linarith

end NqdVariance
