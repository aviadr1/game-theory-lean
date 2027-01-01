import research.LipschitzNegativeAssociation.ThreeBits
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Two-point certificates

Compare two independent copies of the law. A pointwise inequality on pairs of points, whose error
terms are products of increments of increasing functions on disjoint sets of bits, gives a bound on
the variance (`var_le_of_twoPoint`) or on the exponential moment (`mgf_le_of_twoPoint`) of `F`,
for any number of bits. These theorems do not say that a certificate exists.
-/

open Finset

namespace NqdVariance

variable {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ]

/-- Two independent copies: the average of `(U i - U j) (V i - V j)` is twice the covariance. -/
theorem two_copies {p : ι → ℝ} (hp : IsProb p) (U V : ι → ℝ) :
    ∑ i, ∑ j, p i * p j * ((U i - U j) * (V i - V j)) =
      2 * (E p (fun i => U i * V i) - E p U * E p V) := by
  have e : ∀ i j, p i * p j * ((U i - U j) * (V i - V j)) =
      p i * (U i * V i) * p j + p i * (p j * (U j * V j)) - p i * U i * (p j * V j) -
        p i * V i * (p j * U j) := fun i j => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hp.2]
  simp only [E]; ring

theorem two_copies_sq {p : ι → ℝ} (hp : IsProb p) (U : ι → ℝ) :
    ∑ i, ∑ j, p i * p j * (U i - U j) ^ 2 = 2 * Var p U := by
  have h := two_copies hp U U
  have h2 := E_sq_sub hp U 0
  simp only [pow_two] at h2 ⊢
  rw [h]
  simp only [sub_zero] at h2
  linarith

/-- **Two-point certificates, general kernel.** If `K x y ≤ M x y + ∑ w (A x - A y) (B x - B y)` for all
pairs, with increasing `A`, `B` on disjoint sets of bits, then the average of `K` over two independent
copies is at most the average of `M`. -/
theorem avg_le_of_twoPoint {p : ι → ℝ} (hp : IsProb p) {X : ι → κ → Bool} (hX : NABits p X)
    {K M : (κ → Bool) → (κ → Bool) → ℝ} {τ : Type*} (s : Finset τ) (w : τ → ℝ)
    (hw : ∀ t ∈ s, 0 ≤ w t) (S T : τ → Finset κ) (hST : ∀ t ∈ s, Disjoint (S t) (T t))
    (A B : τ → (κ → Bool) → ℝ) (hA : ∀ t ∈ s, Monotone (A t)) (hB : ∀ t ∈ s, Monotone (B t))
    (hAS : ∀ t ∈ s, DependsOnBits (A t) (S t)) (hBT : ∀ t ∈ s, DependsOnBits (B t) (T t))
    (hT : ∀ x y, K x y ≤ M x y + ∑ t ∈ s, w t * ((A t x - A t y) * (B t x - B t y))) :
    ∑ i, ∑ j, p i * p j * K (X i) (X j) ≤ ∑ i, ∑ j, p i * p j * M (X i) (X j) := by
  have h1 : ∑ i, ∑ j, p i * p j * K (X i) (X j) ≤ ∑ i, ∑ j, p i * p j * (M (X i) (X j) +
        ∑ t ∈ s, w t * ((A t (X i) - A t (X j)) * (B t (X i) - B t (X j)))) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hT _ _) (mul_nonneg (hp.1 i) (hp.1 j))
  have h2 : ∑ i, ∑ j, p i * p j * (M (X i) (X j) +
        ∑ t ∈ s, w t * ((A t (X i) - A t (X j)) * (B t (X i) - B t (X j)))) =
      ∑ i, ∑ j, p i * p j * M (X i) (X j) + ∑ t ∈ s, w t * ∑ i, ∑ j, p i * p j *
          ((A t (X i) - A t (X j)) * (B t (X i) - B t (X j))) := by
    simp only [mul_add, sum_add_distrib, mul_sum]
    congr 1
    refine (sum_congr rfl fun i _ => sum_comm).trans (sum_comm.trans ?_)
    exact sum_congr rfl fun t _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h4 : ∑ t ∈ s, w t * ∑ i, ∑ j, p i * p j *
      ((A t (X i) - A t (X j)) * (B t (X i) - B t (X j))) ≤ 0 :=
    sum_nonpos fun t ht => by
      rw [two_copies hp (fun i => A t (X i)) (fun i => B t (X i))]
      have := hX (S t) (T t) (hST t ht) (A t) (B t) (hA t ht) (hB t ht) (hAS t ht) (hBT t ht)
      exact mul_nonpos_of_nonneg_of_nonpos (hw t ht) (by linarith)
  linarith

/-- **Two-point certificates.** If the squared increments of `F` are bounded, for all pairs of points,
by the number of bits that differ plus a nonnegative combination of products of increments of increasing
functions on disjoint sets of bits, then `Var F ≤ ∑ Var X_k` for every negatively associated law.
Any number of bits. -/
theorem var_le_of_twoPoint {p : ι → ℝ} (hp : IsProb p) {X : ι → κ → Bool} (hX : NABits p X)
    {F : (κ → Bool) → ℝ} {τ : Type*} (s : Finset τ) (w : τ → ℝ) (hw : ∀ t ∈ s, 0 ≤ w t)
    (S T : τ → Finset κ) (hST : ∀ t ∈ s, Disjoint (S t) (T t)) (A B : τ → (κ → Bool) → ℝ)
    (hA : ∀ t ∈ s, Monotone (A t)) (hB : ∀ t ∈ s, Monotone (B t))
    (hAS : ∀ t ∈ s, DependsOnBits (A t) (S t)) (hBT : ∀ t ∈ s, DependsOnBits (B t) (T t))
    (hT : ∀ x y, (F x - F y) ^ 2 ≤ ∑ k, (b2r (x k) - b2r (y k)) ^ 2 +
      ∑ t ∈ s, w t * ((A t x - A t y) * (B t x - B t y))) :
    Var p (fun i => F (X i)) ≤ ∑ k, Var p (fun i => b2r (X i k)) := by
  have h1 := avg_le_of_twoPoint hp hX (K := fun x y => (F x - F y) ^ 2)
    (M := fun x y => ∑ k, (b2r (x k) - b2r (y k)) ^ 2) s w hw S T hST A B hA hB hAS hBT hT
  rw [two_copies_sq hp fun i => F (X i)] at h1
  have h2 : ∑ i, ∑ j, p i * p j * ∑ k, (b2r (X i k) - b2r (X j k)) ^ 2 =
      2 * ∑ k, Var p (fun i => b2r (X i k)) := by
    simp only [mul_sum]
    rw [(sum_congr rfl fun i _ => sum_comm).trans sum_comm]
    exact sum_congr rfl fun k _ => two_copies_sq hp fun i => b2r (X i k)
  linarith

/-- Jensen: the centred exponential moment is at most the two-copy average of `cosh`. -/
theorem mgf_le_two_copies {p : ι → ℝ} (hp : IsProb p) (U : ι → ℝ) (t : ℝ) :
    E p (fun i => Real.exp (t * (U i - E p U))) ≤
      ∑ i, ∑ j, p i * p j * Real.cosh (t * (U i - U j)) := by
  have hJ : ∀ i, Real.exp (t * (U i - E p U)) ≤ ∑ j, p j * Real.exp (t * (U i - U j)) := by
    intro i
    have h := convexOn_exp.map_sum_le (t := univ) (w := p) (p := fun j => t * (U i - U j))
      (fun j _ => hp.1 j) hp.2 (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    have : ∀ j, p j * (t * (U i - U j)) = t * U i * p j - t * (p j * U j) := fun j => by ring
    simp only [this, sum_sub_distrib, ← mul_sum, hp.2, E]; ring
  have h1 : E p (fun i => Real.exp (t * (U i - E p U))) ≤
      ∑ i, ∑ j, p i * p j * Real.exp (t * (U i - U j)) := by
    refine sum_le_sum fun i _ => ?_
    refine (mul_le_mul_of_nonneg_left (hJ i) (hp.1 i)).trans (le_of_eq ?_)
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, ∑ j, p i * p j * Real.exp (t * (U i - U j)) =
      ∑ i, ∑ j, p i * p j * Real.exp (-(t * (U i - U j))) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [show t * (U j - U i) = -(t * (U i - U j)) by ring]; ring
  have h3 : ∑ i, ∑ j, p i * p j * Real.cosh (t * (U i - U j)) =
      (∑ i, ∑ j, p i * p j * Real.exp (t * (U i - U j)) +
        ∑ i, ∑ j, p i * p j * Real.exp (-(t * (U i - U j)))) / 2 := by
    simp only [← sum_add_distrib, sum_div]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [Real.cosh_eq]; ring
  rw [h3, ← h2]; linarith

/-- **Exponential certificates**: a certificate for `cosh (t (F x - F y)) ≤ L + ∑ …` gives
`E exp (t (F - E F)) ≤ L` for every negatively associated law, any number of bits. -/
theorem mgf_le_of_twoPoint {p : ι → ℝ} (hp : IsProb p) {X : ι → κ → Bool} (hX : NABits p X)
    {F : (κ → Bool) → ℝ} {t L : ℝ} {τ : Type*} (s : Finset τ) (w : τ → ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (S T : τ → Finset κ) (hST : ∀ k ∈ s, Disjoint (S k) (T k))
    (A B : τ → (κ → Bool) → ℝ) (hA : ∀ k ∈ s, Monotone (A k)) (hB : ∀ k ∈ s, Monotone (B k))
    (hAS : ∀ k ∈ s, DependsOnBits (A k) (S k)) (hBT : ∀ k ∈ s, DependsOnBits (B k) (T k))
    (hT : ∀ x y, Real.cosh (t * (F x - F y)) ≤
      L + ∑ k ∈ s, w k * ((A k x - A k y) * (B k x - B k y))) :
    E p (fun i => Real.exp (t * (F (X i) - E p (fun i => F (X i))))) ≤ L := by
  refine (mgf_le_two_copies hp (fun i => F (X i)) t).trans ?_
  refine (avg_le_of_twoPoint hp hX (K := fun x y => Real.cosh (t * (F x - F y)))
    (M := fun _ _ => L) s w hw S T hST A B hA hB hAS hBT hT).trans (le_of_eq ?_)
  simp only [← sum_mul, ← mul_sum, hp.2, mul_one, one_mul]

end NqdVariance
