module

public import research.IntervalUrns.CapacityBasics
public import research.IntervalUrns.SlotProof
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

/-!
# Concentration of Lipschitz functions of the loads (Theorem `thm:conc`)

Let `f` change by at most `D` when one ball changes its bin. Then, for admissible bin
weights, `Var f(B) ≤ D² m` and `ℙ(f(B) - 𝔼 f(B) ≥ a) ≤ exp(-a² / (2 D² m))`. No
monotonicity of `f` is assumed.

The proof is that of the paper with two finite replacements.

The argument is carried out once, for homogeneous binary vectors
(`homogeneous_concentration`), and used here for the slots and in `CapacityTwoLoads` for
the bins.

* Instead of a Strassen coupling, the slot theorem `tilted_slot_CNA` is applied to the
  test `F + D (1 - Y_s)`. It is nondecreasing in the slots other than `s` on
  configurations with `m` occupied slots, although `F` itself is not.
* Instead of a martingale, the exponential moment and the second moment under the slot
  law conditioned on a set `A` of occupied slots are bounded by induction on `m - |A|`,
  by averaging over the next occupied slot.
-/

namespace IntervalUrns.Capacity

open IntervalUrns FederMihail

/-! ### Revealing the occupied sites one at a time -/

section Reveal

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]

/-- The weight `μ` restricted to the configurations in which all sites of `A` are
occupied. -/
def occupiedLaw (X : Ω → ι → Bool) (μ : Ω → ℝ) (A : Finset ι) (x : Ω) : ℝ :=
  if ∀ i ∈ A, X x i = true then μ x else 0

variable {X : Ω → ι → Bool} {μ : Ω → ℝ}

omit [Fintype Ω] in
theorem occupiedLaw_nonneg (hμ : ∀ x, 0 ≤ μ x) (A : Finset ι) (x : Ω) :
    0 ≤ occupiedLaw X μ A x := by
  unfold occupiedLaw; split_ifs <;> simp [hμ]

omit [Fintype Ω] in
theorem occupiedLaw_insert (A : Finset ι) (s : ι) (x : Ω) :
    occupiedLaw X μ (insert s A) x = occupiedLaw X μ A x * bit X s x := by
  unfold occupiedLaw bit
  by_cases h : X x s = true <;> simp [h]

omit [Fintype Ω] in
/-- Summing over the next occupied site. -/
theorem sum_insert (r : ℕ) (rank : ∀ x, μ x ≠ 0 → ∑ i, bit X i x = r) {A : Finset ι} {k : ℕ}
    (hA : A.card + k = r) (x : Ω) :
    ∑ s ∈ Aᶜ, occupiedLaw X μ (insert s A) x = k * occupiedLaw X μ A x := by
  simp only [occupiedLaw_insert, ← Finset.mul_sum]
  by_cases h0 : μ x = 0
  · simp [occupiedLaw, h0]
  by_cases h : ∀ i ∈ A, X x i = true
  · have h1 : ∑ i ∈ A, bit X i x = A.card := by
      rw [Finset.sum_congr rfl (fun i hi => show bit X i x = 1 by simp [bit, h i hi])]
      simp
    have h2 := Finset.sum_add_sum_compl A (fun i => bit X i x)
    rw [h1, rank x h0, ← hA] at h2
    push_cast at h2
    rw [show ∑ i ∈ Aᶜ, bit X i x = k by linarith, mul_comm]
  · simp [occupiedLaw, h]

theorem sum_insert_moment (r : ℕ) (rank : ∀ x, μ x ≠ 0 → ∑ i, bit X i x = r) {A : Finset ι}
    {k : ℕ} (hA : A.card + k = r) (G : Ω → ℝ) :
    ∑ s ∈ Aᶜ, ∑ x, occupiedLaw X μ (insert s A) x * G x =
      k * ∑ x, occupiedLaw X μ A x * G x := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul, sum_insert r rank hA, mul_assoc]

theorem mean_mul_total {ν : Ω → ℝ} (hν : ∀ x, 0 ≤ ν x) (F : Ω → ℝ) :
    mean ν F * ∑ x, ν x = ∑ x, ν x * F x := by
  unfold mean
  by_cases h : ∑ x, ν x = 0
  · have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hν x).mp h
    rw [h, mul_zero, Finset.sum_eq_zero fun x hx => by rw [this x hx, zero_mul]]
  · exact div_mul_cancel₀ _ h

omit [Fintype Ω] in
theorem of_occupiedLaw_ne {A : Finset ι} {x : Ω} (h : occupiedLaw X μ A x ≠ 0) :
    (∀ i ∈ A, X x i = true) ∧ μ x ≠ 0 := by
  unfold occupiedLaw at h
  split_ifs at h with h'
  · exact ⟨h', h⟩
  · exact absurd rfl h

/-- When all occupied sites are revealed, a function of the occupied set is constant. -/
theorem revealed (hμ : ∀ x, 0 ≤ μ x) (r : ℕ) (rank : ∀ x, μ x ≠ 0 → ∑ i, bit X i x = r)
    (F : Ω → ℝ) (hF : ∀ x y, μ x ≠ 0 → μ y ≠ 0 → (∀ i, X x i = X y i) → F x = F y)
    {A : Finset ι} (hA : A.card = r) (x : Ω) (hx : occupiedLaw X μ A x ≠ 0) :
    F x = mean (occupiedLaw X μ A) F := by
  have only (y : Ω) (hy : occupiedLaw X μ A y ≠ 0) (i : ι) : X y i = decide (i ∈ A) := by
    obtain ⟨hy', hy0⟩ := of_occupiedLaw_ne hy
    by_cases hi : i ∈ A
    · simp [hi, hy' i hi]
    · have h0 := sum_insert (μ := μ) r rank (k := 0) (by simpa using hA) y
      rw [Nat.cast_zero, zero_mul] at h0
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
        occupiedLaw_nonneg hμ _ y).mp h0 i (Finset.mem_compl.mpr hi)
      rw [occupiedLaw_insert] at h1
      have h3 := (mul_eq_zero.mp h1).resolve_left hy
      cases h : X y i
      · simp [hi]
      · simp [bit, h] at h3
  have hpos : 0 < ∑ y, occupiedLaw X μ A y :=
    Finset.sum_pos' (fun y _ => occupiedLaw_nonneg hμ A y)
      ⟨x, Finset.mem_univ x, lt_of_le_of_ne (occupiedLaw_nonneg hμ A x) hx.symm⟩
  unfold mean
  rw [eq_div_iff hpos.ne', Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : occupiedLaw X μ A y = 0
  · simp [hy]
  · rw [hF x y (of_occupiedLaw_ne hx).2 (of_occupiedLaw_ne hy).2
      fun i => by rw [only x hx, only y hy], mul_comm]

/-- The two-point bound behind the Azuma–Hoeffding inequality. -/
theorem exp_le_chord {D y : ℝ} (hD : 0 < D) (hy : |y| ≤ D) (t : ℝ) :
    Real.exp (t * y) ≤ Real.exp (t ^ 2 * D ^ 2 / 2) + y * (Real.sinh (t * D) / D) := by
  obtain ⟨h1, h2⟩ := abs_le.mp hy
  have hc := convexOn_exp.2 (Set.mem_univ (t * D)) (Set.mem_univ (-(t * D)))
    (show 0 ≤ (D + y) / (2 * D) by apply div_nonneg <;> linarith)
    (show 0 ≤ (D - y) / (2 * D) by apply div_nonneg <;> linarith) (by field_simp; ring)
  simp only [smul_eq_mul] at hc
  have e1 : (D + y) / (2 * D) * (t * D) + (D - y) / (2 * D) * -(t * D) = t * y := by
    field_simp; ring
  have e2 : (D + y) / (2 * D) * Real.exp (t * D) + (D - y) / (2 * D) * Real.exp (-(t * D)) =
      Real.cosh (t * D) + y * (Real.sinh (t * D) / D) := by
    rw [Real.cosh_eq, Real.sinh_eq]; field_simp; ring
  rw [e1, e2] at hc
  have := Real.cosh_le_exp_half_sq (t * D)
  rw [mul_pow] at this
  linarith

section Induction

variable (hμ : ∀ x, 0 ≤ μ x) (r : ℕ) (rank : ∀ x, μ x ≠ 0 → ∑ i, bit X i x = r)
  (F : Ω → ℝ) (hF : ∀ x y, μ x ≠ 0 → μ y ≠ 0 → (∀ i, X x i = X y i) → F x = F y) (D : ℝ) (hD : 0 < D)
  (one : ∀ A : Finset ι, ∀ s ∉ A,
    |(∑ x, occupiedLaw X μ A x) * (∑ x, occupiedLaw X μ (insert s A) x * F x) -
      (∑ x, occupiedLaw X μ (insert s A) x) * ∑ x, occupiedLaw X μ A x * F x| ≤
    D * ((∑ x, occupiedLaw X μ (insert s A) x) * ∑ x, occupiedLaw X μ A x))

include hμ one

/-- Occupying one more site changes the mean of `F` by at most `D`. -/
theorem mean_step (A : Finset ι) (s : ι) (hs : s ∉ A)
    (h : 0 < ∑ x, occupiedLaw X μ (insert s A) x) :
    |mean (occupiedLaw X μ (insert s A)) F - mean (occupiedLaw X μ A) F| ≤ D := by
  have h0 : 0 < ∑ x, occupiedLaw X μ A x := by
    refine h.trans_le (Finset.sum_le_sum fun x _ => ?_)
    rw [occupiedLaw_insert]
    refine mul_le_of_le_one_right (occupiedLaw_nonneg hμ A x) ?_
    unfold bit; split_ifs <;> norm_num
  have key := one A s hs
  unfold mean
  rw [div_sub_div _ _ h.ne' h0.ne', abs_div, abs_of_pos (mul_pos h h0),
    div_le_iff₀ (mul_pos h h0)]
  rwa [mul_comm (∑ x, occupiedLaw X μ (insert s A) x * F x)]

include rank

omit one in
/-- The increments of the mean average to zero. -/
theorem sum_increments {A : Finset ι} {k : ℕ} (hA : A.card + k = r) :
    ∑ s ∈ Aᶜ, (∑ x, occupiedLaw X μ (insert s A) x) *
      (mean (occupiedLaw X μ (insert s A)) F - mean (occupiedLaw X μ A) F) = 0 := by
  have h1 := sum_insert_moment (μ := μ) r rank hA F
  have h2 := sum_insert_moment (μ := μ) r rank hA fun _ => mean (occupiedLaw X μ A) F
  simp only [← Finset.sum_mul] at h2
  have h3 := mean_mul_total (occupiedLaw_nonneg (X := X) hμ A) F
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_mul] at h2
  rw [h2, Finset.sum_congr rfl fun s _ => (mul_comm _ _).trans
    (mean_mul_total (occupiedLaw_nonneg (X := X) hμ (insert s A)) F), h1, ← h3]
  ring

include hF hD

theorem exp_moment (t : ℝ) (k : ℕ) : ∀ A : Finset ι, A.card + k = r →
    ∑ x, occupiedLaw X μ A x * Real.exp (t * (F x - mean (occupiedLaw X μ A) F)) ≤
      (∑ x, occupiedLaw X μ A x) * Real.exp (k * (t ^ 2 * D ^ 2 / 2)) := by
  induction k with
  | zero =>
    intro A hA
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : occupiedLaw X μ A x = 0
    · simp [hx]
    · rw [← revealed hμ r rank F hF (by simpa using hA) x hx]
      simp
  | succ k ih =>
    intro A hA
    set M := mean (occupiedLaw X μ A) F with hM
    set c := t ^ 2 * D ^ 2 / 2 with hc
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    refine le_of_mul_le_mul_left ?_ hk
    rw [← sum_insert_moment r rank hA]
    have term (s : ι) (hs : s ∈ Aᶜ) :
        ∑ x, occupiedLaw X μ (insert s A) x * Real.exp (t * (F x - M)) ≤
        Real.exp (k * c) * ((∑ x, occupiedLaw X μ (insert s A) x) * Real.exp c +
          ((∑ x, occupiedLaw X μ (insert s A) x) *
            (mean (occupiedLaw X μ (insert s A)) F - M)) * (Real.sinh (t * D) / D)) := by
      have hs' := Finset.mem_compl.mp hs
      set M' := mean (occupiedLaw X μ (insert s A)) F with hM'
      set Z' := ∑ x, occupiedLaw X μ (insert s A) x with hZ'
      have IH := ih (insert s A) (by rw [Finset.card_insert_of_notMem hs']; omega)
      have split : ∑ x, occupiedLaw X μ (insert s A) x * Real.exp (t * (F x - M)) =
          Real.exp (t * (M' - M)) *
            ∑ x, occupiedLaw X μ (insert s A) x * Real.exp (t * (F x - M')) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
      have Z0 : 0 ≤ Z' := Finset.sum_nonneg fun x _ => occupiedLaw_nonneg hμ _ x
      have step : Z' * Real.exp (t * (M' - M)) ≤
          Z' * Real.exp c + Z' * (M' - M) * (Real.sinh (t * D) / D) := by
        rcases Z0.eq_or_lt with h | h
        · simp [← h]
        · have := exp_le_chord hD (mean_step hμ F D one A s hs' h) t
          nlinarith [mul_le_mul_of_nonneg_left this h.le]
      rw [split]
      calc _ ≤ Real.exp (t * (M' - M)) * (Z' * Real.exp (k * c)) :=
            mul_le_mul_of_nonneg_left IH (Real.exp_pos _).le
        _ = Real.exp (k * c) * (Z' * Real.exp (t * (M' - M))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left step (Real.exp_pos _).le
    refine (Finset.sum_le_sum term).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      sum_increments hμ r rank F hA]
    have h1 := sum_insert_moment (μ := μ) r rank hA fun _ => 1
    simp only [mul_one] at h1
    rw [h1, Nat.cast_add, Nat.cast_one, add_mul (k : ℝ) 1 c, one_mul, Real.exp_add]
    ring

omit hD in
theorem second_moment (k : ℕ) : ∀ A : Finset ι, A.card + k = r →
    ∑ x, occupiedLaw X μ A x * (F x - mean (occupiedLaw X μ A) F) ^ 2 ≤
      (∑ x, occupiedLaw X μ A x) * (k * D ^ 2) := by
  induction k with
  | zero =>
    intro A hA
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : occupiedLaw X μ A x = 0
    · simp [hx]
    · rw [← revealed hμ r rank F hF (by simpa using hA) x hx]
      simp
  | succ k ih =>
    intro A hA
    set M := mean (occupiedLaw X μ A) F with hM
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    refine le_of_mul_le_mul_left ?_ hk
    rw [← sum_insert_moment r rank hA]
    have term (s : ι) (hs : s ∈ Aᶜ) :
        ∑ x, occupiedLaw X μ (insert s A) x * (F x - M) ^ 2 ≤
        (∑ x, occupiedLaw X μ (insert s A) x) * ((k + 1) * D ^ 2) := by
      have hs' := Finset.mem_compl.mp hs
      set M' := mean (occupiedLaw X μ (insert s A)) F with hM'
      set Z' := ∑ x, occupiedLaw X μ (insert s A) x with hZ'
      have IH := ih (insert s A) (by rw [Finset.card_insert_of_notMem hs']; omega)
      have tot := mean_mul_total (occupiedLaw_nonneg (X := X) hμ (insert s A)) F
      have split : ∑ x, occupiedLaw X μ (insert s A) x * (F x - M) ^ 2 =
          (∑ x, occupiedLaw X μ (insert s A) x * (F x - M') ^ 2) + Z' * (M' - M) ^ 2 := by
        have e (x : Ω) : occupiedLaw X μ (insert s A) x * (F x - M) ^ 2 =
            occupiedLaw X μ (insert s A) x * (F x - M') ^ 2 +
            (occupiedLaw X μ (insert s A) x * F x * (2 * (M' - M)) +
              occupiedLaw X μ (insert s A) x * (M ^ 2 - M' ^ 2)) := by ring
        rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, ← Finset.sum_mul, ← tot]
        ring
      have Z0 : 0 ≤ Z' := Finset.sum_nonneg fun x _ => occupiedLaw_nonneg hμ _ x
      have step : Z' * (M' - M) ^ 2 ≤ Z' * D ^ 2 := by
        rcases Z0.eq_or_lt with h | h
        · simp [← h]
        · exact mul_le_mul_of_nonneg_left
            (sq_le_sq' (abs_le.mp (mean_step hμ F D one A s hs' h)).1
              (abs_le.mp (mean_step hμ F D one A s hs' h)).2) h.le
      rw [split]
      linarith
    refine (Finset.sum_le_sum term).trans_eq ?_
    have h1 := sum_insert_moment (μ := μ) r rank hA fun _ => 1
    simp only [mul_one] at h1
    rw [← Finset.sum_mul, h1]
    push_cast
    ring

omit hμ hF hD one rank in
/-- One half of the one-site estimate, cross-multiplied. The test `F + D (1 - X_s)` is
nondecreasing in the sites other than `s`; this replaces Strassen's coupling. -/
theorem one_site_upper (hD0 : 0 ≤ D)
    (cna : ∀ A : Finset ι, ∀ s ∉ A, ∀ G : Ω → ℝ,
      across X (Aᶜ.erase s) (occupiedLaw X μ A) (occupiedLaw X μ A) G →
        negCov (occupiedLaw X μ A) G (bit X s))
    (cmp : ∀ s x y, μ x ≠ 0 → μ y ≠ 0 → (∀ i, i ≠ s → X x i ≤ X y i) →
      |F x - F y| ≤ D * (bit X s x - bit X s y))
    (A : Finset ι) (s : ι) (hs : s ∉ A) :
    (∑ x, occupiedLaw X μ A x) * (∑ x, occupiedLaw X μ (insert s A) x * F x) -
      (∑ x, occupiedLaw X μ (insert s A) x) * (∑ x, occupiedLaw X μ A x * F x) ≤
    D * ((∑ x, occupiedLaw X μ (insert s A) x) * ∑ x, occupiedLaw X μ A x) := by
  have cov := cna A s hs (fun x => F x + D * (1 - bit X s x)) fun x y hx hy h => by
    have hx' := of_occupiedLaw_ne hx.ne'
    have hy' := of_occupiedLaw_ne hy.ne'
    have := (abs_le.mp (cmp s x y hx'.2 hy'.2 fun i hi => by
      by_cases hA : i ∈ A
      · rw [hy'.1 i hA]
        exact Bool.le_true _
      · exact h i (Finset.mem_erase.mpr ⟨hi, Finset.mem_compl.mpr hA⟩))).2
    dsimp only
    linarith
  unfold negCov at cov
  simp only [occupiedLaw_insert]
  set L := occupiedLaw X μ A
  have sq (x : Ω) : bit X s x * bit X s x = bit X s x := by
    unfold bit; split_ifs <;> norm_num
  have e1 : ∑ x, L x * ((F x + D * (1 - bit X s x)) * bit X s x) =
      ∑ x, L x * bit X s x * F x :=
    Finset.sum_congr rfl fun x _ => by linear_combination (-(L x * D)) * sq x
  have e2 : ∑ x, L x * (F x + D * (1 - bit X s x)) =
      (∑ x, L x * F x) + D * ((∑ x, L x) - ∑ x, L x * bit X s x) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e1, e2] at cov
  nlinarith [mul_nonneg hD0 (mul_self_nonneg (∑ x, L x * bit X s x))]

omit hμ hF hD one rank in
/-- **One site** (`eq:one-slot`), cross-multiplied. -/
theorem one_site (hD0 : 0 ≤ D)
    (cna : ∀ A : Finset ι, ∀ s ∉ A, ∀ G : Ω → ℝ,
      across X (Aᶜ.erase s) (occupiedLaw X μ A) (occupiedLaw X μ A) G →
        negCov (occupiedLaw X μ A) G (bit X s))
    (cmp : ∀ s x y, μ x ≠ 0 → μ y ≠ 0 → (∀ i, i ≠ s → X x i ≤ X y i) →
      |F x - F y| ≤ D * (bit X s x - bit X s y))
    (A : Finset ι) (s : ι) (hs : s ∉ A) :
    |(∑ x, occupiedLaw X μ A x) * (∑ x, occupiedLaw X μ (insert s A) x * F x) -
      (∑ x, occupiedLaw X μ (insert s A) x) * ∑ x, occupiedLaw X μ A x * F x| ≤
    D * ((∑ x, occupiedLaw X μ (insert s A) x) * ∑ x, occupiedLaw X μ A x) := by
  have h1 := one_site_upper F D hD0 cna cmp A s hs
  have h2 := one_site_upper (fun x => -F x) D hD0 cna
    (fun s x y hx hy h => by rw [neg_sub_neg, abs_sub_comm]; exact cmp s x y hx hy h) A s hs
  simp only [mul_neg, Finset.sum_neg_distrib] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

end Induction

/-- **Concentration for homogeneous conditionally negatively associated bits.** Let `μ` be
a weight on configurations `x` with binary coordinates `X x i`, of which exactly `r ≥ 1`
are occupied on the support of `μ`. Suppose that under `μ` conditioned on any set `A` of
occupied sites, the bit of any further site `s` is nonpositively correlated with every
function which is nondecreasing in the other sites (`cna`). Let `F` change by at most
`D > 0` when one occupied site is moved (`cmp`). Then `Var F ≤ D² r` and
`ℙ(F - 𝔼 F ≥ a) ≤ exp(-a² / (2 D² r))` for all `a ≥ 0`. -/
theorem homogeneous_concentration (hμ : ∀ x, 0 ≤ μ x) (hpos : 0 < ∑ x, μ x)
    (r : ℕ) (hr : 1 ≤ r) (rank : ∀ x, μ x ≠ 0 → ∑ i, bit X i x = r)
    (cna : ∀ A : Finset ι, ∀ s ∉ A, ∀ G : Ω → ℝ,
      across X (Aᶜ.erase s) (occupiedLaw X μ A) (occupiedLaw X μ A) G →
        negCov (occupiedLaw X μ A) G (bit X s))
    (F : Ω → ℝ) (D : ℝ) (hD : 0 < D)
    (hF : ∀ x y, μ x ≠ 0 → μ y ≠ 0 → (∀ i, X x i = X y i) → F x = F y)
    (cmp : ∀ s x y, μ x ≠ 0 → μ y ≠ 0 → (∀ i, i ≠ s → X x i ≤ X y i) →
      |F x - F y| ≤ D * (bit X s x - bit X s y)) :
    variance μ F ≤ D ^ 2 * r ∧
    ∀ a : ℝ, 0 ≤ a → prob μ {x | a ≤ F x - mean μ F} ≤ Real.exp (-(a ^ 2 / (2 * D ^ 2 * r))) := by
  have one := one_site F D hD.le cna cmp
  have h0 : occupiedLaw X μ ∅ = μ := by funext x; simp [occupiedLaw]
  constructor
  · have key := second_moment hμ r rank F hF D one r ∅ (by simp)
    rw [h0] at key
    unfold variance
    rw [mean, div_le_iff₀ hpos]
    linarith
  · intro a ha
    have r0 : (0 : ℝ) < r := by exact_mod_cast hr
    let t := a / (D ^ 2 * r)
    have t0 : 0 ≤ t := by positivity
    have key := exp_moment hμ r rank F hF D hD one t r ∅ (by simp)
    rw [h0] at key
    refine (prob_le_mean hμ _
      (fun x => Real.exp (-(t * a)) * Real.exp (t * (F x - mean μ F)))
      (fun x => by positivity) fun x hx => ?_).trans ?_
    · have hx' : a ≤ F x - mean μ F := hx
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left hx' t0])
    · rw [mean_const_mul]
      refine (mul_le_mul_of_nonneg_left (show mean μ (fun x => Real.exp (t * (F x - mean μ F))) ≤
        Real.exp (r * (t ^ 2 * D ^ 2 / 2)) from ?_) (Real.exp_pos _).le).trans_eq ?_
      · rw [mean, div_le_iff₀ hpos]
        linarith
      · rw [← Real.exp_add]
        refine congrArg Real.exp ?_
        simp only [t]
        field_simp
        ring


end Reveal

/-! ### One slot -/

/-- `f` changes by at most `D` when one of `m` balls changes its bin. -/
def MoveLipschitz {n : ℕ} (m : ℕ) (D : ℝ) (f : Counts n → ℝ) : Prop :=
  ∀ (b : Counts n) (i j : Fin n), ∑ k, b k = m - 1 →
    |f (b + Pi.single i 1) - f (b + Pi.single j 1)| ≤ D

theorem slot_rank_total {m n : ℕ} (x : SlotSample m n) :
    ∑ i : Slots m n, bit occupied i x = m := by
  rw [Fintype.sum_prod_type]
  simp only [sum_block, ← Nat.cast_sum, total_occupancy]

theorem bit_le_of_le {m n : ℕ} {x y : SlotSample m n} {i : Slots m n}
    (h : occupied x i ≤ occupied y i) : bit occupied i x ≤ bit occupied i y := by
  unfold bit
  cases hx : occupied x i <;> cases hy : occupied y i
  · simp
  · simp
  · rw [hx, hy] at h
    exact absurd h (by decide)
  · simp

/-- A vector of naturals with sum one is a unit vector. -/
theorem eq_single_of_sum_eq_one {n : ℕ} (c : Fin n → ℕ) (h : ∑ j, c j = 1) :
    ∃ j, c = Pi.single j 1 := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  refine ⟨j, funext fun i => ?_⟩
  have h1 := Finset.add_sum_erase Finset.univ c (Finset.mem_univ j)
  by_cases hi : i = j
  · subst hi
    rw [Pi.single_eq_same]
    omega
  · rw [Pi.single_eq_of_ne hi]
    have := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    omega

/-- Two load vectors of `m` balls, the first of which is at most the second up to one ball
in bin `u`, are equal or differ by one move. The bits `α`, `β` say whether that ball is
present in the first and in the second configuration. -/
theorem compare_loads {n m : ℕ} (hm : 1 ≤ m) {D : ℝ} {f : Counts n → ℝ}
    (hf : MoveLipschitz m D f) (b c : Counts n) (hb : ∑ j, b j = m) (hc : ∑ j, c j = m)
    (u : Fin n) (α β : Bool)
    (le : ∀ j, (b j : ℝ) ≤ c j +
      if j = u then (if α then (1 : ℝ) else 0) - (if β then 1 else 0) else 0)
    (one : α = true → 1 ≤ b u) :
    |f b - f c| ≤ D * ((if α then (1 : ℝ) else 0) - (if β then 1 else 0)) := by
  have same (h : ∀ j, b j ≤ c j) : b = c := funext fun j =>
    (Finset.sum_eq_sum_iff_of_le fun j _ => h j).mp (hb.trans hc.symm) j (Finset.mem_univ j)
  cases α <;> cases β
  · have := same fun j => by have := le j; simp at this; exact_mod_cast this
    simp [this]
  · exfalso
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => le j
    simp only [Bool.false_eq_true, ite_false, ite_true, zero_sub, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ← Nat.cast_sum, hb, hc] at this
    linarith
  · have le' (j : Fin n) : b j ≤ c j + if j = u then 1 else 0 := by
      have := le j
      simp only [Bool.false_eq_true, ite_false, ite_true, sub_zero] at this
      exact_mod_cast this
    have hu := one rfl
    let d : Counts n := fun j => b j - (Pi.single u 1 : Counts n) j
    have hbd : b = d + Pi.single u 1 := by
      funext j
      by_cases hj : j = u
      · subst hj; simp [d, hu]
      · simp [d, hj]
    have hdc (j : Fin n) : d j ≤ c j := by
      have := le' j
      by_cases hj : j = u
      · subst hj; simp [d] at this ⊢; omega
      · simpa [d, hj] using this
    have sd : ∑ j, d j = m - 1 := by
      have := congrArg (fun c : Counts n => ∑ j, c j) hbd
      simp only [Pi.add_apply, Finset.sum_add_distrib, hb, Finset.sum_pi_single',
        Finset.mem_univ, ite_true] at this
      omega
    obtain ⟨j, hj⟩ := eq_single_of_sum_eq_one (fun j => c j - d j) (by
      have : ∑ j, (d j + (c j - d j)) = m :=
        (Finset.sum_congr rfl fun j _ => by have := hdc j; omega).trans hc
      rw [Finset.sum_add_distrib, sd] at this
      omega)
    have hcd : c = d + Pi.single j 1 := by
      rw [← hj]
      funext i
      have := hdc i
      simp only [Pi.add_apply]
      omega
    rw [hbd, hcd]
    simpa using hf d u j sd
  · have := same fun j => by have := le j; simp at this; exact_mod_cast this
    simp [this]

/-- If `x` lies below `y` in all slots except `s`, then `x` and `y` have the same loads,
or `s` is occupied in `x` only and the loads differ by at most one move. -/
theorem compare_slots {m n : ℕ} (hm : 1 ≤ m) {D : ℝ} {f : Counts n → ℝ}
    (hf : MoveLipschitz m D f) (s : Slots m n) (x y : SlotSample m n)
    (h : ∀ i, i ≠ s → occupied x i ≤ occupied y i) :
    |f (occupancy x.1) - f (occupancy y.1)| ≤ D * (bit occupied s x - bit occupied s y) := by
  classical
  refine compare_loads hm hf _ _ (total_occupancy x.1) (total_occupancy y.1) s.1
    (occupied x s) (occupied y s) (fun j => ?_) fun hx => ?_
  · change _ ≤ _ + if j = s.1 then bit occupied s x - bit occupied s y else 0
    rw [← sum_block x j, ← sum_block y j]
    by_cases hj : j = s.1
    · subst hj
      rw [ite_eq_left rfl, ← Finset.add_sum_erase _ _ (Finset.mem_univ s.2),
        ← Finset.add_sum_erase _ (fun t => bit occupied (s.1, t) y) (Finset.mem_univ s.2)]
      have := Finset.sum_le_sum (s := Finset.univ.erase s.2)
        (f := fun t => bit occupied (s.1, t) x) (g := fun t => bit occupied (s.1, t) y)
        fun t ht => bit_le_of_le (h (s.1, t) fun e =>
          (Finset.mem_erase.mp ht).1 (congrArg Prod.snd e))
      simp only [Prod.mk.eta] at this ⊢
      linarith
    · rw [ite_eq_right hj, add_zero]
      exact Finset.sum_le_sum fun t _ => bit_le_of_le (h (j, t) fun e => hj (congrArg Prod.fst e))
  · have : (1 : ℝ) ≤ occupancy x.1 s.1 := by
      rw [← sum_block x s.1]
      have := Finset.single_le_sum (f := fun t => bit occupied (s.1, t) x)
        (fun t _ => by unfold bit; split_ifs <;> norm_num) (Finset.mem_univ s.2)
      simpa [bit, hx] using this
    exact_mod_cast this

/-- The slot weight projects to the urn weight, up to the number of shuffles. -/
theorem mean_slots {m n : ℕ} (μ G : (Fin m → Fin n) → ℝ) :
    mean (fun x : SlotSample m n => μ x.1) (fun x => G x.1) = mean μ G := by
  have H (g : (Fin m → Fin n) → ℝ) :
      ∑ x : SlotSample m n, g x.1 = Fintype.card (Shuffles m n) * ∑ a, g a := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    simp [nsmul_eq_mul]
  unfold mean
  rw [H fun a => μ a * G a, H μ]
  exact mul_div_mul_left _ _ (by exact_mod_cast Fintype.card_ne_zero)

/-- **Concentration** (Theorem `thm:conc`). Let `p` be a nonnegative matrix, `w`
nonnegative admissible bin weights with `|μ_w| > 0`, and `m ≥ 1`. Let `D > 0` and let
`f : ℕⁿ → ℝ` satisfy `|f(b + e_i) - f(b + e_j)| ≤ D` for all bins `i, j` and all `b` with
`∑ b = m - 1`. Then `Var_w f(B) ≤ D² m`, and
`ℙ_w(f(B) - 𝔼_w f(B) ≥ a) ≤ exp(-a² / (2 D² m))` for all `a ≥ 0`. -/
theorem concentration {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ e j, 0 ≤ p e j)
    (w : Fin n → ℕ → ℝ) (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (hpos : 0 < ∑ a, mass p w a) (hm : 1 ≤ m) (D : ℝ) (hD : 0 < D) (f : Counts n → ℝ)
    (hf : ∀ (b : Counts n) (i j : Fin n), ∑ k, b k = m - 1 →
      |f (b + Pi.single i 1) - f (b + Pi.single j 1)| ≤ D) :
    variance (mass p w) (fun a => f (occupancy a)) ≤ D ^ 2 * m ∧
    ∀ a : ℝ, 0 ≤ a →
      prob (mass p w) {σ | a ≤ f (occupancy σ) - mean (mass p w) fun σ => f (occupancy σ)} ≤
        Real.exp (-(a ^ 2 / (2 * D ^ 2 * m))) := by
  classical
  let μ : SlotSample m n → ℝ := fun x => mass p w x.1
  have hμ (x) : 0 ≤ μ x := mass_nonneg hp hn x.1
  have hpos' : 0 < ∑ x, μ x := by
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    exact Finset.sum_pos' (fun x _ => hμ x)
      ⟨(a, fun _ => 1), Finset.mem_univ _, lt_of_le_of_ne (hμ _) ha.symm⟩
  have key := homogeneous_concentration (X := occupied) (μ := μ) hμ hpos' m hm
    (fun x _ => slot_rank_total x) (fun A s hs G hG => ?_) (fun x => f (occupancy x.1)) D hD
    (fun x y _ _ h => congrArg f (funext fun j => by
      have : (occupancy x.1 j : ℝ) = occupancy y.1 j := by
        rw [← sum_block x j, ← sum_block y j]
        exact Finset.sum_congr rfl fun t _ => by simp only [bit, h]
      exact_mod_cast this))
    (fun s x y _ _ h => compare_slots hm hf s x y h)
  · have hM : mean μ (fun x => f (occupancy x.1)) = mean (mass p w) fun a => f (occupancy a) :=
      mean_slots (mass p w) fun a => f (occupancy a)
    rw [variance, hM] at key
    refine ⟨(mean_slots (mass p w) fun a => (f (occupancy a) - _) ^ 2).symm.trans_le key.1,
      fun a ha => ?_⟩
    exact (mean_slots (mass p w) (Set.indicator
      {σ | a ≤ f (occupancy σ) - mean (mass p w) fun σ => f (occupancy σ)}
      fun _ => 1)).symm.trans_le (key.2 a ha)
  · have law : pinnedMass (mass p w) Aᶜ (fun _ => true) = occupiedLaw occupied μ A := by
      funext x
      simp only [pinnedMass, occupiedLaw, Finset.mem_compl, not_not, μ]
    rw [← law] at hG ⊢
    exact tilted_slot_CNA p hp w hn hw Aᶜ (fun _ => true) (Aᶜ.erase s) {s}
      (Finset.erase_subset _ _) (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hs))
      (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase s _)) G (bit occupied s) hG
      (fun x y _ _ h => bit_le_of_le (h s (Finset.mem_singleton_self s)))

end IntervalUrns.Capacity
