module

public import research.IntervalUrns.CapacityRounding
public import research.IntervalUrns.LaminarAndConjectures
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-!
# Numbered lemmas of the interval-urn paper stated in the paper's form

Weights, `|a|`, `a[f]` and the relation `a ≤_f b` of the paper are `total a`,
`moment a f` and `below a b f` of `HomogeneousAssociation.lean`.
-/

namespace IntervalUrns.PaperLemmas

open IntervalUrns FederMihail

/-! ### Weights on a finite set -/

theorem total_sum {Ω τ : Type*} [Fintype Ω] (S : Finset τ) (c : τ → Ω → ℝ) :
    total (fun x => ∑ k ∈ S, c k x) = ∑ k ∈ S, total (c k) := Finset.sum_comm

theorem moment_sum {Ω τ : Type*} [Fintype Ω] (S : Finset τ) (c : τ → Ω → ℝ) (f : Ω → ℝ) :
    moment (fun x => ∑ k ∈ S, c k x) f = ∑ k ∈ S, moment (c k) f := by
  unfold moment
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

/-- **Mixtures** (Lemma `lem:mixture`): if `a_k ≤_f b_l` for all `k ∈ K`, `l ∈ L`, then
`∑ a_k ≤_f ∑ b_l`. -/
theorem mixture {Ω κ ℓ : Type*} [Fintype Ω] (K : Finset κ) (L : Finset ℓ) (a : κ → Ω → ℝ)
    (b : ℓ → Ω → ℝ) (f : Ω → ℝ) (h : ∀ k ∈ K, ∀ l ∈ L, below (a k) (b l) f) :
    below (fun x => ∑ k ∈ K, a k x) (fun x => ∑ l ∈ L, b l x) f := by
  unfold below
  rw [total_sum, total_sum, moment_sum, moment_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
  exact Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => h k hk l hl

/-- `f` is nondecreasing and depends only on the coordinates in `I`. For `ι = Fin n` and
values in `ℕ` this is `localTest`. -/
def LocalOn {ι α : Type*} [Preorder α] (I : Set ι) (f : (ι → α) → ℝ) : Prop :=
  Monotone f ∧ ∀ x y, (∀ j ∈ I, x j = y j) → f x = f y

/-- **Local monotonicity** (Lemma `lem:local-monotone`), for an arbitrary index set and
values in any preorder: `ℤ` as in the paper, or `ℕ`. -/
theorem local_monotone {ι α : Type*} [Preorder α] {I : Set ι} {f : (ι → α) → ℝ}
    (hf : LocalOn I f) {x y : ι → α} (h : ∀ j ∈ I, x j ≤ y j) : f x ≤ f y := by
  classical
  let x' : ι → α := fun j => if j ∈ I then x j else y j
  rw [hf.2 x x' fun j hj => (ite_eq_left hj).symm]
  refine hf.1 fun j => ?_
  by_cases hj : j ∈ I
  · simpa only [x', hj, ite_true] using h j hj
  · simp only [x', hj, ite_false, le_refl]

/-- `lem:local-monotone` for the predicate `localTest` of the main statements. -/
theorem localTest_monotone {n : ℕ} {I : Finset (Fin n)} {f : Counts n → ℝ}
    (hf : localTest I f) {x y : Counts n} (h : ∀ j ∈ I, x j ≤ y j) : f x ≤ f y :=
  local_monotone (I := (I : Set (Fin n))) ⟨hf.1, fun x y h => hf.2 x y h⟩ h

/-- `C_a(f, g) = |a| a[fg] - a[f] a[g]`, equation `eq:C`. -/
def cov {Ω : Type*} [Fintype Ω] (a f g : Ω → ℝ) : ℝ :=
  total a * moment a (fun x => f x * g x) - moment a f * moment a g

/-- `negCov` is `C_a(f, g) ≤ 0`. -/
theorem negCov_iff_cov {Ω : Type*} [Fintype Ω] (a f g : Ω → ℝ) :
    negCov a f g ↔ cov a f g ≤ 0 := sub_nonpos.symm

/-- `D_i^a(f) = |a^{i,0}| a^{i,1}[f] - |a^{i,1}| a^{i,0}[f]`. -/
def influence {Ω ι : Type*} [Fintype Ω] (X : Ω → ι → Bool) (a : Ω → ℝ) (i : ι) (f : Ω → ℝ) : ℝ :=
  total (pin X a i false) * moment (pin X a i true) f -
    total (pin X a i true) * moment (pin X a i false) f

/-- **Law of total covariance** (Lemma `lem:total-cov`), as an exact identity. -/
theorem total_cov {Ω ι : Type*} [Fintype Ω] (X : Ω → ι → Bool) (a : Ω → ℝ) (i : ι)
    (f g : Ω → ℝ) :
    total (pin X a i false) * total (pin X a i true) * cov a f g =
      total a * total (pin X a i true) * cov (pin X a i false) f g +
        total a * total (pin X a i false) * cov (pin X a i true) f g +
        influence X a i f * influence X a i g := by
  have split (F : Ω → ℝ) :
      moment a F = moment (pin X a i false) F + moment (pin X a i true) F := by
    unfold moment
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by cases h : X x i <;> simp [pin, h]
  unfold cov influence
  rw [split f, split g, split fun x => f x * g x, split_total X a i]
  ring

/-! ### Admissible sequences -/

/-- Definition `def:admissible-intro`: nonnegative, log-concave, no internal zeros. -/
structure Admissible (w : ℕ → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ w k
  logconcave : ∀ k, 1 ≤ k → w (k - 1) * w (k + 1) ≤ w k ^ 2
  no_internal_zeros : ∀ i j k, i < j → j < k → 0 < w i → 0 < w k → 0 < w j

/-- **Lemma `lem:ordered`**: a sequence `w : ℕ → [0, ∞)` is admissible if and only if
`w(i) w(j+1) ≤ w(i+1) w(j)` for all `i ≤ j`. -/
theorem admissible_iff_ordered {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) : Admissible w ↔ Ordered w := by
  constructor
  · intro h
    refine Conjectures.ordered_of_adj_and_interval_support hw (fun k => ?_) ?_
    · have := h.logconcave (k + 1) (by omega)
      rwa [sq, Nat.add_sub_cancel] at this
    · intro a b k ha hb hak hkb
      rcases hak.eq_or_lt with rfl | hak
      · exact ha
      rcases hkb.eq_or_lt with rfl | hkb
      · exact hb
      exact h.no_internal_zeros a k b hak hkb ha hb
  · intro h
    refine ⟨hw, fun k hk => ?_, fun i j k hij hjk hi hk =>
      Extensions.ordered_interval_support hw h hi hk hij.le hjk.le⟩
    have := h (k - 1) k (by omega)
    rwa [Nat.sub_add_cancel hk, ← sq] at this

theorem Admissible.ordered {w : ℕ → ℝ} (h : Admissible w) : Ordered w :=
  (admissible_iff_ordered h.nonneg).mp h

/-- **Lemma `lem:closure`(a)**: products. -/
theorem closure_mul {w w' : ℕ → ℝ} (h : Admissible w) (h' : Admissible w') :
    Admissible fun k => w k * w' k :=
  (admissible_iff_ordered fun k => mul_nonneg (h.nonneg k) (h'.nonneg k)).mpr
    (Capacity.ordered_mul h.nonneg h'.nonneg h.ordered h'.ordered)

/-- **Lemma `lem:closure`(b)**: shifts. -/
theorem closure_shift {w : ℕ → ℝ} (h : Admissible w) (c : ℕ) : Admissible fun k => w (c + k) :=
  (admissible_iff_ordered fun _ => h.nonneg _).mpr (ordered_shift h.ordered c)

/-- **Lemma `lem:closure`(c)**: indicators of order-convex sets, possibly empty or
unbounded. -/
theorem closure_indicator (A : Set ℕ) (hA : ∀ i ∈ A, ∀ k ∈ A, ∀ j, i < j → j < k → j ∈ A) :
    Admissible (A.indicator fun _ => 1) := by
  have h0 (k : ℕ) : 0 ≤ A.indicator (fun _ => (1 : ℝ)) k := by
    by_cases h : k ∈ A <;> simp [h]
  have h1 (k : ℕ) : 0 < A.indicator (fun _ => (1 : ℝ)) k ↔ k ∈ A := by
    by_cases h : k ∈ A <;> simp [h]
  refine ⟨h0, fun k hk => ?_, fun i j k hij hjk hi hk =>
    (h1 j).mpr (hA i ((h1 i).mp hi) k ((h1 k).mp hk) j hij hjk)⟩
  by_cases ha : k - 1 ∈ A
  · by_cases hb : k + 1 ∈ A
    · have := hA _ ha _ hb k (by omega) (by omega)
      simp [ha, hb, this]
    · rw [Set.indicator_of_notMem hb, mul_zero]
      exact sq_nonneg _
  · rw [Set.indicator_of_notMem ha, zero_mul]
    exact sq_nonneg _

/-- **Lemma `lem:closure`(d)**, first sequence: `k ↦ max(k - c, 0)` for `c ∈ ℤ`. -/
theorem closure_ramp_up (c : ℤ) : Admissible fun k => max ((k : ℝ) - c) 0 := by
  refine (admissible_iff_ordered fun _ => le_max_right _ _).mpr fun i j hij => ?_
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  dsimp only
  push_cast
  rcases le_total ((i : ℝ) - c) 0 with h | h
  · rw [max_eq_right h, zero_mul]
    exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
  · rw [max_eq_left h, max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith)]
    nlinarith

/-- **Lemma `lem:closure`(d)**, second sequence: `k ↦ max(c - k, 0)` for `c ∈ ℤ`. -/
theorem closure_ramp_down (c : ℤ) : Admissible fun k => max ((c : ℝ) - k) 0 := by
  refine (admissible_iff_ordered fun _ => le_max_right _ _).mpr fun i j hij => ?_
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  dsimp only
  push_cast
  rcases le_total ((c : ℝ) - (j + 1)) 0 with h | h
  · rw [max_eq_right h, mul_zero]
    exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
  · rw [max_eq_left h, max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith)]
    nlinarith

/-- **Lemma `lem:closure`(e)**: `(S w)(k) = w(k) + w(k + 1)`. -/
theorem closure_add_succ {w : ℕ → ℝ} (h : Admissible w) : Admissible fun k => w k + w (k + 1) :=
  (admissible_iff_ordered fun _ => add_nonneg (h.nonneg _) (h.nonneg _)).mpr
    (ordered_delete h.ordered)

/-- **Lemma `lem:layers`**: for admissible `w` and `h, D ∈ ℕ` there are `δ(ℓ) ≥ 0` with
`w(h+c) w(h+c') = ∑_{ℓ ≤ D/2} δ(ℓ) 1{ℓ ≤ c} 1{ℓ ≤ c'}` whenever `c + c' = D`. -/
theorem layers {w : ℕ → ℝ} (hw : Admissible w) (h D : ℕ) :
    ∃ δ : ℕ → ℝ, (∀ ℓ, 0 ≤ δ ℓ) ∧ ∀ c c' : ℕ, c + c' = D →
      w (h + c) * w (h + c') = ∑ ℓ ∈ Finset.range (D / 2 + 1),
        δ ℓ * (if ℓ ≤ c then 1 else 0) * (if ℓ ≤ c' then 1 else 0) := by
  obtain ⟨Δ, h0, h1⟩ := Conjectures.centered_layer_decomp (w := fun k => w (h + k))
    (fun _ => hw.nonneg _) (ordered_shift hw.ordered h) D
  refine ⟨fun ℓ => if hl : ℓ < D / 2 + 1 then Δ ⟨ℓ, hl⟩ else 0, fun ℓ => ?_, fun c c' hc => ?_⟩
  · dsimp only
    split_ifs
    · exact h0 _
    · exact le_rfl
  · have := h1 c (by omega)
    rw [show D - c = c' by omega] at this
    rw [this, Finset.sum_range]
    refine Finset.sum_congr rfl fun L _ => ?_
    have hL := L.isLt
    dsimp only
    rw [dite_eq_left hL]
    by_cases h2 : (L : ℕ) ≤ c <;> by_cases h3 : (L : ℕ) ≤ c'
    · rw [ite_eq_left ⟨h2, by omega⟩, ite_eq_left h2, ite_eq_left h3]; ring
    · rw [ite_eq_right (by omega), ite_eq_right h3]; ring
    · rw [ite_eq_right (by omega), ite_eq_right h2]; ring
    · rw [ite_eq_right (by omega), ite_eq_right h2]; ring

/-! ### Pinning slots is tilting -/

section Pinning

variable {m n : ℕ}

/-- `|y_j|`, the number of occupied slots of urn `j`. -/
def blockSize (y : Slots m n → Bool) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun t => y (j, t) = true).card

/-- `μ(B = k)`. -/
def countMass (μ : (Fin m → Fin n) → ℝ) (k : Counts n) : ℝ :=
  ∑ a, if occupancy a = k then μ a else 0

/-- The slot weight `ν_w` of `eq:nu`. -/
noncomputable def slotWeight (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ)
    (y : Slots m n → Bool) : ℝ :=
  countMass (mass p w) (blockSize y) / ∏ j, (m.choose (blockSize y j) : ℝ)

/-- The number of slots of urn `j` pinned to `b`: `a_j` for `b = true` and `d_j` for
`b = false`. The pinning is `(A, η)`; only the values of `η` on `A` matter. -/
def pinned (A : Finset (Slots m n)) (η : Slots m n → Bool) (b : Bool) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun t => (j, t) ∈ A ∧ η (j, t) = b).card

/-- The number `F_j` of free slots of urn `j`. -/
def free (A : Finset (Slots m n)) (η : Slots m n → Bool) (j : Fin n) : ℕ :=
  m - pinned A η true j - pinned A η false j

/-- The tilt `w^η`. -/
noncomputable def pinTilt (w : Fin n → ℕ → ℝ) (A : Finset (Slots m n)) (η : Slots m n → Bool)
    (j : Fin n) (s : ℕ) : ℝ :=
  w j s * (∏ i ∈ Finset.range (pinned A η true j), max ((s : ℝ) - i) 0) *
    ∏ i ∈ Finset.range (pinned A η false j), max ((m : ℝ) - i - s) 0

/-- The constant `κ_η = ∏_j F_j! / m!`. -/
noncomputable def pinConst (A : Finset (Slots m n)) (η : Slots m n → Bool) : ℝ :=
  ∏ j, ((free A η j).factorial : ℝ) / m.factorial

theorem pinConst_pos (A : Finset (Slots m n)) (η : Slots m n → Bool) : 0 < pinConst A η :=
  Finset.prod_pos fun _ _ => div_pos (by exact_mod_cast Nat.factorial_pos _)
    (by exact_mod_cast Nat.factorial_pos _)

theorem closure_prod {κ : Type*} (S : Finset κ) (q : κ → ℕ → ℝ) (h : ∀ i, Admissible (q i)) :
    Admissible fun k => ∏ i ∈ S, q i k := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun k => by simp, fun k _ => by simp, fun i j k _ _ _ _ => by simp⟩
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact closure_mul (h i) ih

/-- `w^η` is a tilt. -/
theorem pinTilt_admissible {w : Fin n → ℕ → ℝ} (hw : ∀ j, Admissible (w j))
    (A : Finset (Slots m n)) (η : Slots m n → Bool) (j : Fin n) :
    Admissible (pinTilt w A η j) := by
  refine closure_mul (closure_mul (hw j) (closure_prod _ _ fun i => ?_))
    (closure_prod _ _ fun i => ?_)
  · simpa using closure_ramp_up (i : ℤ)
  · simpa using closure_ramp_down ((m : ℤ) - i)

theorem prod_ramp (s r : ℕ) :
    ∏ i ∈ Finset.range r, max ((s : ℝ) - i) 0 = (s.descFactorial r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
    congr 1
    rcases le_total r s with h | h
    · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero,
        max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]

/-- `w^η_j(s) = w_j(s) (s)_{a_j} (m - s)_{d_j}` for `s ≤ m`, with falling factorials. -/
theorem pinTilt_eq (w : Fin n → ℕ → ℝ) (A : Finset (Slots m n)) (η : Slots m n → Bool)
    (j : Fin n) {s : ℕ} (hs : s ≤ m) :
    pinTilt w A η j s = w j s * (s.descFactorial (pinned A η true j) : ℝ) *
      ((m - s).descFactorial (pinned A η false j) : ℝ) := by
  unfold pinTilt
  rw [prod_ramp, ← prod_ramp (m - s)]
  refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  rw [Nat.cast_sub hs]
  congr 1
  ring

theorem countMass_pinTilt (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ)
    (A : Finset (Slots m n)) (η : Slots m n → Bool) (k : Counts n) :
    countMass (mass p (pinTilt w A η)) k = countMass (mass p w) k *
      ∏ j, ((k j).descFactorial (pinned A η true j) : ℝ) *
        ((m - k j).descFactorial (pinned A η false j) : ℝ) := by
  unfold countMass
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · subst h
    unfold mass
    rw [Finset.prod_congr rfl fun j _ => pinTilt_eq w A η j (Capacity.occupancy_le a j)]
    simp only [Finset.prod_mul_distrib]
    ring
  · rw [zero_mul]

/-- The factorial identity for one urn. -/
theorem choose_pin {s a d : ℕ} (ha : a ≤ s) (hs : s ≤ m) (hd : d ≤ m - s) :
    ((m.choose s : ℝ))⁻¹ = ((m - a - d).factorial : ℝ) / m.factorial *
      ((s.descFactorial a : ℝ) * ((m - s).descFactorial d : ℝ)) *
        (((m - a - d).choose (s - a) : ℝ))⁻¹ := by
  have e1 := Nat.factorial_mul_descFactorial ha
  have e2 := Nat.factorial_mul_descFactorial hd
  have e3 := Nat.choose_mul_factorial_mul_factorial hs
  have e4 := Nat.choose_mul_factorial_mul_factorial (show s - a ≤ m - a - d by omega)
  rw [show m - a - d - (s - a) = m - s - d by omega] at e4
  have c1 : (m.choose s : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hs).ne'
  have c2 : ((m - a - d).choose (s - a) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show s - a ≤ m - a - d by omega)).ne'
  have c3 : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have c4 : ((s - a).factorial : ℝ) ≠ 0 := by exact_mod_cast (s - a).factorial_ne_zero
  have c5 : ((m - s - d).factorial : ℝ) ≠ 0 := by exact_mod_cast (m - s - d).factorial_ne_zero
  have e1' : ((s - a).factorial : ℝ) * s.descFactorial a = s.factorial := by exact_mod_cast e1
  have e2' : ((m - s - d).factorial : ℝ) * (m - s).descFactorial d = (m - s).factorial := by
    exact_mod_cast e2
  have e3' : (m.choose s : ℝ) * s.factorial * (m - s).factorial = m.factorial := by
    exact_mod_cast e3
  have e4' : ((m - a - d).choose (s - a) : ℝ) * (s - a).factorial * (m - s - d).factorial =
      (m - a - d).factorial := by exact_mod_cast e4
  have key : (m.factorial : ℝ) * (m - a - d).choose (s - a) =
      m.choose s * ((m - a - d).factorial * (s.descFactorial a * (m - s).descFactorial d)) := by
    refine mul_right_cancel₀ (mul_ne_zero c4 c5) ?_
    calc _ = (m.factorial : ℝ) *
          ((m - a - d).choose (s - a) * (s - a).factorial * (m - s - d).factorial) := by ring
      _ = (m.choose s * s.factorial * (m - s).factorial : ℝ) * (m - a - d).factorial := by
        rw [e4', e3']
      _ = _ := by rw [← e1', ← e2']; ring
  field_simp
  linarith

theorem pinned_true_le {A : Finset (Slots m n)} {η y : Slots m n → Bool}
    (hy : ∀ i ∈ A, y i = η i) (j : Fin n) : pinned A η true j ≤ blockSize y j :=
  Finset.card_le_card fun t ht => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rw [hy _ ht.1, ht.2]

theorem blockSize_le (y : Slots m n → Bool) (j : Fin n) : blockSize y j ≤ m := by
  simpa [blockSize] using Finset.card_filter_le Finset.univ fun t => y (j, t) = true

theorem pinned_false_le {A : Finset (Slots m n)} {η y : Slots m n → Bool}
    (hy : ∀ i ∈ A, y i = η i) (j : Fin n) : pinned A η false j ≤ m - blockSize y j := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (p := fun t => y (j, t) = true)
  have h' : pinned A η false j ≤ (Finset.univ.filter fun t => ¬y (j, t) = true).card :=
    Finset.card_le_card fun t ht => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      rw [hy _ ht.1, ht.2]
      decide
  simp only [Finset.card_univ, Fintype.card_fin] at h
  unfold blockSize
  omega

/-- **Pinning is tilting**, equation `eq:pin-tilt` of Lemma `lem:pin-tilt`: for every slot
configuration `y` which agrees with `η` on `A`,
`ν_w(y) = κ_η μ_{w^η}(B = |y|) / ∏_j C(F_j, |y_j| - a_j)`. -/
theorem slotWeight_eq (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ) (A : Finset (Slots m n))
    (η y : Slots m n → Bool) (hy : ∀ i ∈ A, y i = η i) :
    slotWeight p w y = pinConst A η * countMass (mass p (pinTilt w A η)) (blockSize y) /
      ∏ j, ((free A η j).choose (blockSize y j - pinned A η true j) : ℝ) := by
  unfold slotWeight
  rw [countMass_pinTilt, div_eq_mul_inv, div_eq_mul_inv, ← Finset.prod_inv_distrib,
    ← Finset.prod_inv_distrib,
    Finset.prod_congr rfl fun j _ => choose_pin (pinned_true_le hy j) (blockSize_le y j)
      (pinned_false_le hy j)]
  unfold pinConst free
  simp only [Finset.prod_mul_distrib]
  ring

/-- The slot sets of one urn of size `k` which agree with a pinning. -/
theorem card_block (A : Finset (Slots m n)) (η : Slots m n → Bool) (j : Fin n) (k : ℕ)
    (hk : pinned A η true j ≤ k) :
    (Finset.univ.filter fun z : Fin m → Bool => (∀ t, (j, t) ∈ A → z t = η (j, t)) ∧
      (Finset.univ.filter fun t => z t = true).card = k).card =
    (free A η j).choose (k - pinned A η true j) := by
  classical
  let Fr : Finset (Fin m) := Finset.univ.filter fun t => (j, t) ∉ A
  let A1 : Finset (Fin m) := Finset.univ.filter fun t => (j, t) ∈ A ∧ η (j, t) = true
  have hFr : Fr.card = free A η j := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun t => (j, t) ∈ A)
    have h2 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun t : Fin m => (j, t) ∈ A) (p := fun t => η (j, t) = true)
    simp only [Finset.filter_filter, Bool.not_eq_true, Finset.card_univ, Fintype.card_fin]
      at h1 h2
    change _ + Fr.card = m at h1
    change pinned A η true j + pinned A η false j = _ at h2
    unfold free
    omega
  have split (z : Fin m → Bool) (hz : ∀ t, (j, t) ∈ A → z t = η (j, t)) :
      (Finset.univ.filter fun t => z t = true).card =
        pinned A η true j + (Fr.filter fun t => z t = true).card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun t => z t = true) (p := fun t => (j, t) ∈ A)
    rw [← h]
    congr 1
    · refine congrArg Finset.card (Finset.ext fun t => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h.2, (hz t h.2).symm.trans h.1⟩, fun h => ⟨(hz t h.1).trans h.2, h.1⟩⟩
    · refine congrArg Finset.card (Finset.ext fun t => ?_)
      simp only [Fr, Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_comm
  rw [← hFr, ← Finset.card_powersetCard]
  refine Finset.card_bij' (fun z _ => Fr.filter fun t => z t = true)
    (fun U _ t => if (j, t) ∈ A then η (j, t) else decide (t ∈ U)) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, ?_⟩
    have := split z hz.1
    omega
  · intro U hU
    obtain ⟨hU1, hU2⟩ := Finset.mem_powersetCard.mp hU
    have hz : ∀ t, (j, t) ∈ A → (if (j, t) ∈ A then η (j, t) else decide (t ∈ U)) = η (j, t) :=
      fun t ht => ite_eq_left ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, ?_⟩
    rw [split _ hz]
    have : (Fr.filter fun t => (if (j, t) ∈ A then η (j, t) else decide (t ∈ U)) = true) = U := by
      ext t
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
        rw [ite_eq_right (Finset.mem_filter.mp h1).2] at h2
        exact of_decide_eq_true h2
      · intro h
        refine Finset.mem_filter.mpr ⟨hU1 h, ?_⟩
        rw [ite_eq_right (Finset.mem_filter.mp (hU1 h)).2]
        exact decide_eq_true h
    rw [this, hU2]
    omega
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    funext t
    by_cases ht : (j, t) ∈ A
    · simp only [ht, ite_true]
      exact (hz.1 t ht).symm
    · simp [Fr, ht]
  · intro U hU
    obtain ⟨hU1, hU2⟩ := Finset.mem_powersetCard.mp hU
    ext t
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
      dsimp only at h2
      rw [ite_eq_right (Finset.mem_filter.mp h1).2] at h2
      exact of_decide_eq_true h2
    · intro h
      refine Finset.mem_filter.mpr ⟨hU1 h, ?_⟩
      dsimp only
      rw [ite_eq_right (Finset.mem_filter.mp (hU1 h)).2]
      exact decide_eq_true h

/-- Slot configurations with block sizes `k` which agree with a pinning. -/
theorem card_configurations (A : Finset (Slots m n)) (η : Slots m n → Bool) (k : Counts n)
    (hk : ∀ j, pinned A η true j ≤ k j) :
    (Finset.univ.filter fun y : Slots m n → Bool =>
      (∀ i ∈ A, y i = η i) ∧ blockSize y = k).card =
    ∏ j, (free A η j).choose (k j - pinned A η true j) := by
  classical
  rw [← Finset.prod_congr rfl fun j _ => card_block A η j (k j) (hk j), ← Fintype.card_piFinset]
  refine Finset.card_bij' (fun y _ j t => y (j, t)) (fun z _ i => z i.1 i.2) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl)
  · intro y hy
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hy
    exact Fintype.mem_piFinset.mpr fun j => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun t ht => h1 (j, t) ht, congrFun h2 j⟩
  · intro z hz
    have h := fun j => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hz j)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => (h i.1).1 i.2 hi,
      funext fun j => (h j).2⟩

/-- **Pinning is tilting**, equation `eq:pin-counts` of Lemma `lem:pin-tilt`: for every
`k ∈ ℕⁿ`, `ν_w^η(|y| = k) = κ_η μ_{w^η}(B = k)`. -/
theorem pinned_counts (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ) (A : Finset (Slots m n))
    (η : Slots m n → Bool) (k : Counts n) :
    (∑ y : Slots m n → Bool,
      if (∀ i ∈ A, y i = η i) ∧ blockSize y = k then slotWeight p w y else 0) =
      pinConst A η * countMass (mass p (pinTilt w A η)) k := by
  classical
  by_cases good : ∀ j, pinned A η true j ≤ k j ∧ k j - pinned A η true j ≤ free A η j
  · rw [← Finset.sum_filter, Finset.sum_congr rfl fun y hy => by
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hy
      rw [slotWeight_eq p w A η y h1, h2]]
    rw [Finset.sum_const, card_configurations A η k fun j => (good j).1, nsmul_eq_mul]
    push_cast
    refine mul_div_cancel₀ _ (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    exact_mod_cast (Nat.choose_pos (good j).2).ne'
  · obtain ⟨j, hj⟩ := not_forall.mp good
    have hz : countMass (mass p (pinTilt w A η)) k = 0 := by
      by_cases hkm : k j ≤ m
      · rw [countMass_pinTilt, Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
        by_cases h : pinned A η true j ≤ k j
        · have : m - k j < pinned A η false j := by unfold free at hj; omega
          rw [Nat.descFactorial_eq_zero_iff_lt.mpr this, Nat.cast_zero, mul_zero]
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp h), Nat.cast_zero, zero_mul]
      · refine Finset.sum_eq_zero fun a _ => ite_eq_right fun h => hkm ?_
        rw [← h]
        exact Capacity.occupancy_le a j
    rw [hz, mul_zero]
    refine Finset.sum_eq_zero fun y _ => ite_eq_right fun ⟨h1, h2⟩ => hj ?_
    have a1 := pinned_true_le h1 j
    have a2 := pinned_false_le h1 j
    have a3 := blockSize_le y j
    rw [h2] at a1 a2 a3
    unfold free
    omega

/-- **Lemma `lem:pin-tilt`**, all assertions together. -/
theorem pin_tilt_lemma (p : Fin m → Fin n → ℝ) {w : Fin n → ℕ → ℝ} (hw : ∀ j, Admissible (w j))
    (A : Finset (Slots m n)) (η : Slots m n → Bool) :
    (∀ j, Admissible (pinTilt w A η j)) ∧
    (∀ j, ∀ s ≤ m, pinTilt w A η j s = w j s * (s.descFactorial (pinned A η true j) : ℝ) *
      ((m - s).descFactorial (pinned A η false j) : ℝ)) ∧
    0 < pinConst A η ∧
    (∀ y : Slots m n → Bool, (∀ i ∈ A, y i = η i) →
      slotWeight p w y = pinConst A η * countMass (mass p (pinTilt w A η)) (blockSize y) /
        ∏ j, ((free A η j).choose (blockSize y j - pinned A η true j) : ℝ)) ∧
    ∀ k : Counts n, (∑ y : Slots m n → Bool,
      if (∀ i ∈ A, y i = η i) ∧ blockSize y = k then slotWeight p w y else 0) =
        pinConst A η * countMass (mass p (pinTilt w A η)) k :=
  ⟨pinTilt_admissible hw A η, fun j _ hs => pinTilt_eq w A η j hs, pinConst_pos A η,
    slotWeight_eq p w A η, pinned_counts p w A η⟩

end Pinning

/-! ### Edge indicators of independent balls -/

section Edges

variable {m n : ℕ}

/-- The bit of the edge `(e, j)`: ball `e` is in urn `j`. -/
def edgeBit (a : Fin m → Fin n) (i : Fin m × Fin n) : Bool := decide (a i.1 = i.2)

/-- The vector of edge indicators `1{σ(e) = j}`, with values in `ℤ`. -/
def edgeVector (a : Fin m → Fin n) (i : Fin m × Fin n) : ℤ := if a i.1 = i.2 then 1 else 0

theorem sum_product (q : Fin m → Fin n → ℝ) :
    ∑ a : Fin m → Fin n, ∏ e, q e (a e) = ∏ e, ∑ j, q e j := (Fintype.prod_sum q).symm

/-- Independence of two balls, unnormalized. -/
theorem two_balls (q : Fin m → Fin n → ℝ) (e e' : Fin m) (he : e ≠ e') (u v : Fin n → ℝ) :
    ∑ a : Fin m → Fin n, (∏ d, q d (a d)) * u (a e) * v (a e') =
      (∑ j, q e j * u j) * (∑ j, q e' j * v j) *
        ∏ d ∈ (Finset.univ.erase e).erase e', ∑ j, q d j := by
  classical
  let q' : Fin m → Fin n → ℝ := fun d j =>
    q d j * (if d = e then u j else 1) * (if d = e' then v j else 1)
  have h (a : Fin m → Fin n) :
      (∏ d, q d (a d)) * u (a e) * v (a e') = ∏ d, q' d (a d) := by
    simp only [q', Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_congr rfl fun a _ => h a, sum_product,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨he.symm, Finset.mem_univ e'⟩), ← mul_assoc]
  congr 1
  · simp [q', he, he.symm]
  · refine Finset.prod_congr rfl fun d hd => ?_
    have h1 := (Finset.mem_erase.mp hd).1
    have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
    simp [q', h1, h2]

/-- Product weights in which the edge bits outside `S` are determined. -/
def EdgeClass (S : Finset (Fin m × Fin n)) (μ : (Fin m → Fin n) → ℝ) : Prop :=
  (∃ q : Fin m → Fin n → ℝ, (∀ e j, 0 ≤ q e j) ∧ μ = fun a => ∏ e, q e (a e)) ∧
    ∀ i ∉ S, ∃ b, ∀ a, 0 < μ a → edgeBit a i = b

theorem edge_family : HomogeneousFamily (edgeBit (m := m) (n := n)) EdgeClass where
  nonneg := by
    rintro S _ ⟨⟨q, hq, rfl⟩, -⟩ a
    exact Finset.prod_nonneg fun e _ => hq _ _
  fixedRank := by
    rintro S μ ⟨-, hS⟩
    choose! b hb using hS
    refine ⟨m - ∑ i ∈ Sᶜ, (if b i then (1 : ℝ) else 0), fun a ha => ?_⟩
    have h1 : ∑ i, bit edgeBit i a = m := by
      rw [Fintype.sum_prod_type]
      simp [bit, edgeBit]
    have h2 : ∑ i ∈ Sᶜ, bit edgeBit i a = ∑ i ∈ Sᶜ, (if b i then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun i hi => by
        unfold bit
        rw [hb i (Finset.mem_compl.mp hi) a ha]
    have h3 := Finset.sum_add_sum_compl S fun i => bit edgeBit i a
    rw [h1, h2] at h3
    linarith
  condition := by
    rintro S _ ⟨⟨q, hq, rfl⟩, hS⟩ ⟨e, j⟩ hi t
    refine ⟨⟨fun d k => q d k * if d = e then (if decide (k = j) = t then 1 else 0) else 1,
      fun d k => mul_nonneg (hq d k) (by split_ifs <;> norm_num), ?_⟩, fun i hi' => ?_⟩
    · funext a
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ e)]
      simp only [pin, edgeBit, mul_ite, mul_one, mul_zero]
      congr
    · by_cases h : i = (e, j)
      · subst h
        exact ⟨t, fun a ha => (pin_pos ha).1⟩
      · obtain ⟨b, hb⟩ := hS i fun h' => hi' (Finset.mem_erase.mpr ⟨h, h'⟩)
        exact ⟨b, fun a ha => hb a (pin_pos ha).2⟩
  pairwise := by
    rintro S _ ⟨⟨q, hq, rfl⟩, -⟩ ⟨e, j⟩ - ⟨e', j'⟩ - hne
    by_cases he : e = e'
    · subst he
      have hj : j ≠ j' := fun h => hne (by rw [h])
      have h0 : moment (pin edgeBit (fun a => ∏ d, q d (a d)) (e, j) true)
          (bit edgeBit (e, j')) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases h : a e = j
        · simp [bit, edgeBit, h, hj]
        · simp [pin, edgeBit, h]
      unfold below
      rw [h0, mul_zero]
      refine mul_nonneg (Finset.sum_nonneg fun a _ => pin_nn ?_ _ _ a)
        (Finset.sum_nonneg fun a _ => mul_nonneg (pin_nn ?_ _ _ a) ?_)
      · exact fun a => Finset.prod_nonneg fun d _ => hq _ _
      · exact fun a => Finset.prod_nonneg fun d _ => hq _ _
      · unfold bit; split_ifs <;> norm_num
    · have ht (b : Bool) : total (pin edgeBit (fun a => ∏ d, q d (a d)) (e, j) b) = _ :=
        (Finset.sum_congr rfl fun a _ => by
          simp only [pin, edgeBit, mul_ite, mul_one, mul_zero]
          congr).trans
          (two_balls q e e' he (fun k => if decide (k = j) = b then 1 else 0) fun _ => 1)
      have hm (b : Bool) : moment (pin edgeBit (fun a => ∏ d, q d (a d)) (e, j) b)
          (bit edgeBit (e', j')) = _ :=
        (Finset.sum_congr rfl fun a _ => by
          simp only [pin, bit, edgeBit, decide_eq_true_eq, mul_ite, mul_one, mul_zero]
          congr).trans
          (two_balls q e e' he (fun k => if decide (k = j) = b then 1 else 0)
            fun k => if k = j' then 1 else 0)
      unfold below
      rw [ht, ht, hm, hm]
      exact le_of_eq (by ring)

/-- **Example `ex:eight`, last sentence**: without capacities, the edge indicators
`1{σ(e) = j}` of independent balls are negatively associated, for every nonnegative `p`:
nondecreasing functions `f`, `g` on `ℤ^{[m] × [n]}` which depend on disjoint sets of edges
have nonpositive covariance. -/
theorem edge_indicators_NA (p : Fin m → Fin n → ℝ) (hp : ∀ e j, 0 ≤ p e j)
    (I J : Finset (Fin m × Fin n)) (hIJ : Disjoint I J) (f g : (Fin m × Fin n → ℤ) → ℝ)
    (hf : LocalOn (I : Set (Fin m × Fin n)) f) (hg : LocalOn (J : Set (Fin m × Fin n)) g) :
    negCov (mass p fun _ _ => 1) (f ∘ edgeVector) (g ∘ edgeVector) := by
  have mono {K : Finset (Fin m × Fin n)} {h : (Fin m × Fin n → ℤ) → ℝ}
      (hh : LocalOn (K : Set (Fin m × Fin n)) h) (μ : (Fin m → Fin n) → ℝ) :
      across edgeBit K μ μ (h ∘ edgeVector) := fun a b _ _ hab =>
    local_monotone hh fun i hi => by
      have := hab i hi
      unfold edgeBit at this
      unfold edgeVector
      by_cases h1 : a i.1 = i.2 <;> by_cases h2 : b i.1 = i.2
      · simp [h1, h2]
      · rw [decide_eq_true h1, decide_eq_false h2] at this
        exact absurd this (by decide)
      · simp [h1, h2]
      · simp [h1, h2]
  refine homogeneous_CNA edge_family Finset.univ _ ⟨⟨p, hp, ?_⟩, fun i hi =>
    absurd (Finset.mem_univ i) hi⟩ I J (Finset.subset_univ _) (Finset.subset_univ _) hIJ _ _
    (mono hf _) (mono hg _)
  funext a
  simp [mass]

/-- Consequently the loads of balls with nonnegative sizes are NA without capacities: `f`,
`g` nondecreasing functions of the total sizes in disjoint sets of bins. -/
theorem sized_loads_NA (p : Fin m → Fin n → ℝ) (hp : ∀ e j, 0 ≤ p e j) (s : Fin m → ℝ)
    (hs : ∀ e, 0 ≤ s e) (I J : Finset (Fin n)) (hIJ : Disjoint I J) (f g : (Fin n → ℝ) → ℝ)
    (hf : LocalOn (I : Set (Fin n)) f) (hg : LocalOn (J : Set (Fin n)) g) :
    negCov (mass p fun _ _ => 1) (fun a => f fun j => ∑ e, if a e = j then s e else 0)
      (fun a => g fun j => ∑ e, if a e = j then s e else 0) := by
  classical
  let load : (Fin m × Fin n → ℤ) → Fin n → ℝ := fun x j => ∑ e, s e * (x (e, j) : ℝ)
  have hl (a : Fin m → Fin n) :
      load (edgeVector a) = fun j => ∑ e, if a e = j then s e else 0 := by
    funext j
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold edgeVector
    split_ifs <;> simp
  have lift {K : Finset (Fin n)} {h : (Fin n → ℝ) → ℝ} (hh : LocalOn (K : Set (Fin n)) h) :
      LocalOn ((Finset.univ ×ˢ K : Finset (Fin m × Fin n)) : Set (Fin m × Fin n))
        (fun x => h (load x)) := by
    refine ⟨fun x y hxy => hh.1 fun j => Finset.sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast hxy (e, j)) (hs e), fun x y hxy =>
      hh.2 _ _ fun j hj => Finset.sum_congr rfl fun e _ => ?_⟩
    rw [hxy (e, j) (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ e, hj⟩))]
  have key := edge_indicators_NA p hp (Finset.univ ×ˢ I) (Finset.univ ×ˢ J)
    (Finset.disjoint_left.mpr fun i hi hj => Finset.disjoint_left.mp hIJ
      (Finset.mem_product.mp hi).2 (Finset.mem_product.mp hj).2) _ _ (lift hf) (lift hg)
  simpa only [Function.comp_def, hl] using key

end Edges

/-! ### Rounding to the nearest integers -/

/-- **Remark after Theorem `thm:round`**: a nonnegative matrix with row sums one is
fractional for the bounds `l_j = ⌊∑_e x_{ej}⌋` and `u_j = ⌈∑_e x_{ej}⌉`. -/
theorem isFractional_floor_ceil {m n : ℕ} (x : Fin m → Fin n → ℝ) (hx : ∀ e j, 0 ≤ x e j)
    (hrow : ∀ e, ∑ j, x e j = 1) :
    Capacity.IsFractional x (fun j => ⌊∑ e, x e j⌋₊) (fun j => (⌈∑ e, x e j⌉₊ : ℕ∞)) where
  nonneg := hx
  row := hrow
  lower j := Nat.floor_le (Finset.sum_nonneg fun e _ => hx e j)
  upper j c hc := (Nat.le_ceil _).trans (by exact_mod_cast Capacity.enat_cast_le.mp hc)

/-- **Remark after Theorem `thm:round`**: for those bounds every feasible law, in particular
the law of maximum entropy, has all loads within one of their means `∑_e x_{ej}`, almost
surely, and even strictly so. The second part says that `∑_e x_{ej}` is the mean load. -/
theorem load_within_one {m n : ℕ} (x : Fin m → Fin n → ℝ) (hx : ∀ e j, 0 ≤ x e j)
    {P : (Fin m → Fin n) → ℝ}
    (hP : Capacity.IsRounding x (fun j => ⌊∑ e, x e j⌋₊) (fun j => (⌈∑ e, x e j⌉₊ : ℕ∞)) P)
    (j : Fin n) :
    (∀ a, P a ≠ 0 → |(occupancy a j : ℝ) - ∑ e, x e j| < 1) ∧
      Capacity.mean P (fun a => (occupancy a j : ℝ)) = ∑ e, x e j := by
  refine ⟨fun a ha => ?_, ?_⟩
  · have h := hP.within a ha j
    have h1 : (⌊∑ e, x e j⌋₊ : ℝ) ≤ occupancy a j := by exact_mod_cast h.1
    have h2 : (occupancy a j : ℝ) ≤ ⌈∑ e, x e j⌉₊ := by
      exact_mod_cast Capacity.enat_cast_le.mp h.2
    have h3 := Nat.lt_floor_add_one (∑ e, x e j)
    have h4 := Nat.ceil_lt_add_one (Finset.sum_nonneg fun e _ => hx e j : 0 ≤ ∑ e, x e j)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · unfold Capacity.mean
    rw [hP.mean_load, hP.total, div_one]

end IntervalUrns.PaperLemmas
