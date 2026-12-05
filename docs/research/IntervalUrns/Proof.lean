module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace IntervalUrns

/-- Ratio-free log-concavity, including endpoints with mass zero. -/
def Ordered (q : ℕ → ℝ) : Prop :=
  ∀ i j, i ≤ j → q i * q (j+1) ≤ q (i+1) * q j

theorem ordered_shift {q : ℕ → ℝ} (h : Ordered q) (a : ℕ) :
    Ordered (fun k => q (a+k)) := by
  intro i j hij
  simpa only [← Nat.add_assoc] using h (a+i) (a+j) (by omega)

/-- Marginalizing one exchangeable bit adds neighboring configuration masses. -/
theorem ordered_delete {q : ℕ → ℝ} (h : Ordered q) :
    Ordered (fun k => q k + q (k+1)) := by
  intro i j hij
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_of_eq (mul_comm ..)
  · nlinarith only [h i j hij, h (i+1) j hlt, h i (j+1) (by omega),
      h (i+1) (j+1) (by omega)]

def marginal (q : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => q
  | n+1 => fun k => marginal q n k + marginal q n (k+1)

/-- The determinant for two free slots after fixing ones and deleting free bits. -/
theorem pinned_pair {q : ℕ → ℝ} (h : Ordered q) (ones deleted : ℕ) :
    let r := marginal (fun k => q (ones+k)) deleted
    r 0 * r 2 ≤ r 1 * r 1 := by
  have H (n : ℕ) : Ordered (marginal (fun k => q (ones+k)) n) := by
    induction n with
    | zero => exact ordered_shift h ones
    | succ n ih => exact ordered_delete ih
  exact H deleted 0 1 (by decide)

theorem centered_product {w : ℕ → ℝ} (h : Ordered w) (offset degree k : ℕ)
    (hk : 2*k < degree) :
    w (offset+k) * w (offset+(degree-k)) ≤
      w (offset+(k+1)) * w (offset+(degree-(k+1))) := by
  have step := h (offset+k) (offset+(degree-(k+1))) (by omega)
  have last : offset+(degree-(k+1))+1 = offset+(degree-k) := by omega
  simpa only [last, Nat.add_assoc] using step

/-- Lift an orientation-count comparison at every vector of lower degree bounds
to a comparison with products of centered nonnegative layer increments.
In the manuscript, depth is the minimum of in- and outdegree. -/
theorem weighted_orientation_comparison {Ω V : Type*} [Fintype V] {M : ℕ}
    (A B : Finset Ω) (depth : Ω → V → ℕ) (Δ : V → Fin (M+1) → ℝ)
    (hΔ : ∀ v k, 0 ≤ Δ v k)
    (bounds : ∀ k : V → Fin (M+1),
      (∑ o ∈ A, ∏ v, (if (k v : ℕ) ≤ depth o v then (1:ℝ) else 0)) ≤
       ∑ o ∈ B, ∏ v, (if (k v : ℕ) ≤ depth o v then (1:ℝ) else 0)) :
    (∑ o ∈ A, ∏ v, ∑ k : Fin (M+1), if (k : ℕ) ≤ depth o v then Δ v k else 0) ≤
     ∑ o ∈ B, ∏ v, ∑ k : Fin (M+1), if (k : ℕ) ≤ depth o v then Δ v k else 0 := by
  classical
  let hit (o : Ω) (v : V) (k : Fin (M+1)) : ℝ := if (k : ℕ) ≤ depth o v then 1 else 0
  have expand (S : Finset Ω) :
      (∑ o ∈ S, ∏ v, ∑ k : Fin (M+1), if (k : ℕ) ≤ depth o v then Δ v k else 0) =
      ∑ k : V → Fin (M+1), (∏ v, Δ v (k v)) * ∑ o ∈ S, ∏ v, hit o v (k v) := by
    have entry (o : Ω) (v : V) (k : Fin (M+1)) :
        (if (k : ℕ) ≤ depth o v then Δ v k else 0) = Δ v k * hit o v k := by
      by_cases h : (k : ℕ) ≤ depth o v <;> simp [hit, h]
    simp_rw [entry, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum]
    exact Finset.sum_comm
  rw [expand A, expand B]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (bounds k)
    (Finset.prod_nonneg fun v _ => hΔ v (k v))

/-- An ordered two-by-two mass comparison controls the expectation of every increasing
test. The conclusion uses unnormalized masses, so zero cells are allowed. -/
theorem weighted_test {n : ℕ} (p q g : Fin n → ℝ) (hg : Monotone g)
    (h : ∀ i j, i ≤ j → p i * q j ≤ p j * q i) :
    (∑ i, g i * q i) * (∑ j, p j) ≤ (∑ i, g i * p i) * (∑ j, q j) := by
  let D := fun i j => g i * p i * q j - g i * q i * p j
  have pair (i j : Fin n) : 0 ≤ D i j + D j i := by
    have eqn : D i j + D j i = (g j - g i) * (p j * q i - p i * q j) := by
      dsimp [D]
      ring
    rw [eqn]
    rcases le_total i j with hij | hji
    · exact mul_nonneg (sub_nonneg.mpr (hg hij)) (sub_nonneg.mpr (h i j hij))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hg hji)) (sub_nonpos.mpr (h j i hji))
  have hs : 0 ≤ ∑ i, ∑ j, (D i j + D j i) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => pair i j
  simp_rw [Finset.sum_add_distrib] at hs
  have swap : (∑ i, ∑ j, D j i) = ∑ i, ∑ j, D i j := Finset.sum_comm
  rw [swap] at hs
  have nonneg : 0 ≤ ∑ i, ∑ j, D i j := by linarith
  dsimp [D] at nonneg
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at nonneg
  linarith

/-- Reverse two-by-two minors imply negative covariance of any two increasing
one-coordinate tests. First compare weighted column means between two rows,
then apply the same comparison to the row totals. No division at empty rows. -/
theorem negCov_of_minors {m n : ℕ} (w : Fin m → Fin n → ℝ)
    (h : ∀ i j, i ≤ j → ∀ a b, a ≤ b → w i a * w j b ≤ w i b * w j a)
    (f : Fin m → ℝ) (g : Fin n → ℝ) (hf : Monotone f) (hg : Monotone g) :
    (∑ i, f i * ∑ a, g a * w i a) * (∑ i, ∑ a, w i a) ≤
    (∑ i, f i * ∑ a, w i a) * (∑ i, ∑ a, g a * w i a) := by
  apply weighted_test (fun i => ∑ a, w i a) (fun i => ∑ a, g a * w i a) f hf
  intro i j hij
  simpa only [mul_comm] using weighted_test (w i) (w j) g hg (h i j hij)

abbrev Counts (n : ℕ) := Fin n → ℕ

def occupancy {m n : ℕ} (a : Fin m → Fin n) : Counts n :=
  fun j => (Finset.univ.filter fun u => a u = j).card

def mass {m n : ℕ} (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ)
    (a : Fin m → Fin n) : ℝ := (∏ u, p u (a u)) * ∏ j, w j (occupancy a j)

def localTest {n : ℕ} (I : Finset (Fin n)) (f : Counts n → ℝ) : Prop :=
  Monotone f ∧ ∀ x y, (∀ j ∈ I, x j = y j) → f x = f y

/-- Cross-multiplied covariance for an unnormalized finite law. -/
def negCov {α : Type*} [Fintype α] (μ f g : α → ℝ) : Prop :=
  (∑ a, μ a) * (∑ a, μ a * (f a * g a)) ≤ (∑ a, μ a * f a) * (∑ a, μ a * g a)

def report {n : ℕ} (b : Fin n → ℕ → ℕ) (x : Counts n) : Counts n := fun j => b j (x j)

theorem localTest_report {n} {I : Finset (Fin n)} {f : Counts n → ℝ}
    (hf : localTest I f) {b : Fin n → ℕ → ℕ} (hb : ∀ j, Monotone (b j)) :
    localTest I (f ∘ report b) :=
  ⟨fun _ _ h => hf.1 (fun j => hb j (h j)), fun _ _ h =>
    hf.2 _ _ fun j hj => congrArg (b j) (h j hj)⟩

/-- Fixing one bin preserves ordered log-concavity of its occupancy weight. -/
theorem ordered_bin {w : ℕ → ℝ} (hw : Ordered w) (hn : ∀ k, 0 ≤ w k)
    {b : ℕ → ℕ} (hb : Monotone b) (v : ℕ) :
    Ordered (fun k => if b k = v then w k else 0) := by
  intro i j hij
  by_cases hi : b i = v <;> by_cases hj : b (j+1) = v
  · have H (k) (a : i ≤ k) (c : k ≤ j+1) : b k = v :=
      le_antisymm (hj ▸ hb c) (hi ▸ hb a)
    simpa only [hi, hj, H (i+1) (by omega) (by omega), H j hij (by omega), ite_true]
      using hw i j hij
  all_goals
    simp only [hi, hj, ite_true, ite_false, zero_mul, mul_zero]
    exact mul_nonneg (by split <;> simp [hn]) (by split <;> simp [hn])

/-- The count NA claim, universally quantified over additional allowed tilts. -/
def TiltNA {m n} (p : Fin m → Fin n → ℝ) : Prop :=
  ∀ (w : Fin n → ℕ → ℝ), (∀ j k, 0 ≤ w j k) → (∀ j, Ordered (w j)) →
  ∀ (I J : Finset (Fin n)), Disjoint I J → ∀ f g,
    localTest I f → localTest J g →
    negCov (mass p w) (f ∘ occupancy) (g ∘ occupancy)

/-- Precise target for the assignment-to-CNA part of the manuscript. Row scales
cancel, so arbitrary nonnegative row weights include stochastic rows. -/
def tiltedCountStatement : Prop :=
  ∀ (m n : ℕ) (p : Fin m → Fin n → ℝ), (∀ u j, 0 ≤ p u j) → TiltNA p

def restrictBins {n : ℕ} (w : Fin n → ℕ → ℝ) (b : Fin n → ℕ → ℕ)
    (C : Finset (Fin n)) (v : Counts n) (j : Fin n) (k : ℕ) : ℝ :=
  if j ∈ C then if b j k = v j then w j k else 0 else w j k

/-- CNA for arbitrary, possibly different, interval reports. The restricted weights
zero precisely those assignments inconsistent with the reports at C. -/
def intervalCNAStatement : Prop :=
  ∀ (m n : ℕ) (p : Fin m → Fin n → ℝ), (∀ u j, 0 ≤ p u j) →
  ∀ (w : Fin n → ℕ → ℝ), (∀ j k, 0 ≤ w j k) → (∀ j, Ordered (w j)) →
  ∀ (b : Fin n → ℕ → ℕ), (∀ j, Monotone (b j)) →
  ∀ (C I J : Finset (Fin n)) (v : Counts n), Disjoint I J →
  ∀ f g, localTest I f → localTest J g →
    negCov (mass p (restrictBins w b C v))
      (f ∘ report b ∘ occupancy) (g ∘ report b ∘ occupancy)

theorem intervalCNA_of_tiltedCount (h : tiltedCountStatement) : intervalCNAStatement := by
  intro m n p hp w hw hc b hb C I J v hij f g hf hg
  apply h m n p hp (restrictBins w b C v) _ _ I J hij (f ∘ report b) (g ∘ report b)
      (localTest_report hf hb) (localTest_report hg hb)
  · intro j k
    by_cases hj : j ∈ C <;> by_cases he : b j k = v j <;> simp [restrictBins, hj, he, hw]
  · intro j
    change Ordered (fun k => restrictBins w b C v j k)
    by_cases hj : j ∈ C
    · simpa only [restrictBins, hj, ite_true] using ordered_bin (hc j) (hw j) (hb j) (v j)
    · simpa only [restrictBins, hj, ite_false] using hc j

end IntervalUrns
