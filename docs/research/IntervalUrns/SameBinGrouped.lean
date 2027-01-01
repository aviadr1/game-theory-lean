module

public import research.IntervalUrns.HomogeneousAssociation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Negative association of groups of threshold bits from their level slices

An abstract form of the argument of `CountThresholds.lean`. Each group `g` of
bits has a count `N g`, each bit is a threshold of the count of its group, and
the total of all bits is constant. If fixing the count of one group orders
every single bit of the other groups, for every law of a class closed under
fixing bits, then functions of disjoint groups are negatively correlated.
-/

namespace IntervalUrns.SameBin

open FederMihail Finset

variable {Ω ι κ : Type*} [Fintype Ω]

/-- Restriction of a law to `N = k`. -/
def lev (μ : Ω → ℝ) (N : Ω → ℕ) (k : ℕ) (x : Ω) : ℝ := if N x = k then μ x else 0

/-- `f` is nondecreasing and depends only on the coordinates in `I`. -/
def LocalOn (I : Finset κ) (f : (κ → ℕ) → ℝ) : Prop :=
  Monotone f ∧ ∀ x y, (∀ j ∈ I, x j = y j) → f x = f y

omit [Fintype Ω] in
theorem lev_nonneg {μ : Ω → ℝ} (h : ∀ x, 0 ≤ μ x) (N : Ω → ℕ) (k : ℕ) (x : Ω) :
    0 ≤ lev μ N k x := by unfold lev; split_ifs <;> simp [h]

omit [Fintype Ω] in
theorem lev_pos {μ : Ω → ℝ} {N : Ω → ℕ} {k : ℕ} {x : Ω} (h : 0 < lev μ N k x) :
    N x = k ∧ 0 < μ x := by
  unfold lev at h
  split_ifs at h with e
  · exact ⟨e, h⟩
  · exact absurd h (lt_irrefl _)

omit [Fintype Ω] in
theorem pin_lev (X : Ω → ι → Bool) (μ : Ω → ℝ) (N : Ω → ℕ) (k : ℕ) (i : ι) (b : Bool) :
    pin X (lev μ N k) i b = lev (pin X μ i b) N k := by
  funext x
  by_cases h1 : N x = k <;> by_cases h2 : X x i = b <;> simp [pin, lev, h1, h2]

omit [Fintype Ω] in
theorem rank_pin [DecidableEq ι] {X : Ω → ι → Bool} {S : Finset ι} {μ : Ω → ℝ}
    (h : homogeneous X S μ) {i : ι} (hi : i ∈ S) (b : Bool) :
    homogeneous X (S.erase i) (pin X μ i b) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r - (if b then 1 else 0), fun x hx => ?_⟩
  obtain ⟨hb, hw⟩ := pin_pos hx
  have H := sum_erase_add (s := S) (fun j => bit X j x) hi
  rw [hr x hw] at H
  simpa only [bit, hb] using eq_sub_of_add_eq H

theorem below_mix {α β : Type*} (A : Finset α) (B : Finset β)
    (U : α → Ω → ℝ) (V : β → Ω → ℝ) (f : Ω → ℝ)
    (h : ∀ i ∈ A, ∀ j ∈ B, below (U i) (V j) f) :
    below (∑ i ∈ A, U i) (∑ j ∈ B, V j) f := by
  have t1 : total (∑ k ∈ A, U k) = ∑ k ∈ A, total (U k) := by
    unfold total; simp only [Finset.sum_apply]; rw [sum_comm]
  have t2 : total (∑ k ∈ B, V k) = ∑ k ∈ B, total (V k) := by
    unfold total; simp only [Finset.sum_apply]; rw [sum_comm]
  have s1 : moment (∑ k ∈ A, U k) f = ∑ k ∈ A, moment (U k) f := by
    unfold moment; simp only [Finset.sum_apply, sum_mul]; rw [sum_comm]
  have s2 : moment (∑ k ∈ B, V k) f = ∑ k ∈ B, moment (V k) f := by
    unfold moment; simp only [Finset.sum_apply, sum_mul]; rw [sum_comm]
  unfold below
  rw [t1, t2, s1, s2, sum_mul_sum, sum_mul_sum, sum_comm]
  exact sum_le_sum fun i hi => sum_le_sum fun j hj => h i hi j hj

theorem split_levels (μ : Ω → ℝ) (N : Ω → ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (fun x => if P (N x) then μ x else 0) =
      ∑ k ∈ (univ.image N).filter P, lev μ N k := by
  funext x
  rw [Finset.sum_apply]
  unfold lev
  rw [sum_ite_eq]
  simp

/-- Order of the slices gives order of the two halves cut by a threshold. -/
theorem below_halves {μ : Ω → ℝ} {N : Ω → ℕ} {f : Ω → ℝ}
    (h : ∀ l k, l ≤ k → below (lev μ N k) (lev μ N l) f) (c : ℕ) :
    below (fun x => if c < N x then μ x else 0) (fun x => if ¬ c < N x then μ x else 0) f := by
  rw [split_levels μ N (fun k => c < k), split_levels μ N (fun k => ¬ c < k)]
  refine below_mix _ _ _ _ _ fun k hk l hl => h l k ?_
  have := (mem_filter.mp hk).2
  have := (mem_filter.mp hl).2
  omega

/-- Order of the slices gives a nonpositive covariance with a threshold. -/
theorem negCov_of_levels {μ : Ω → ℝ} {N : Ω → ℕ} {f : Ω → ℝ}
    (h : ∀ l k, l ≤ k → below (lev μ N k) (lev μ N l) f) (c : ℕ) :
    negCov μ f (fun x => if c < N x then 1 else 0) := by
  have H := below_halves h c
  have e1 : ∑ x, μ x = total (fun x => if c < N x then μ x else 0) +
      total (fun x => if ¬ c < N x then μ x else 0) := by
    unfold total; rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by by_cases h : c < N x <;> simp [h]
  have e2 : ∑ x, μ x * f x = moment (fun x => if c < N x then μ x else 0) f +
      moment (fun x => if ¬ c < N x then μ x else 0) f := by
    unfold moment; rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by by_cases h : c < N x <;> simp [h]
  have e3 : ∑ x, μ x * (f x * if c < N x then 1 else 0) =
      moment (fun x => if c < N x then μ x else 0) f :=
    sum_congr rfl fun x _ => by by_cases h : c < N x <;> simp [h]
  have e4 : ∑ x, μ x * (if c < N x then (1 : ℝ) else 0) =
      total (fun x => if c < N x then μ x else 0) :=
    sum_congr rfl fun x _ => by by_cases h : c < N x <;> simp [h]
  unfold negCov
  unfold below at H
  rw [e1, e2, e3, e4]
  linarith

/-- For a count with values in `{0, 1}`, a nonpositive covariance orders the slices. -/
theorem levels_of_negCov {μ : Ω → ℝ} {N : Ω → ℕ} {f : Ω → ℝ} (hN : ∀ x, N x ≤ 1)
    (h : negCov μ (fun x => (N x : ℝ)) f) (l k : ℕ) (hlk : l ≤ k) :
    below (lev μ N k) (lev μ N l) f := by
  rcases Nat.lt_or_ge 1 k with hk | hk
  · have : lev μ N k = 0 := by
      funext x; have := hN x
      simp only [lev, Pi.zero_apply]; rw [ite_eq_right (by omega)]
    rw [this]; simp [below, total, moment]
  rcases hlk.eq_or_lt with rfl | hlt
  · exact le_rfl
  obtain ⟨rfl, rfl⟩ : l = 0 ∧ k = 1 := by omega
  have c (x) : N x = 0 ∨ N x = 1 := by have := hN x; omega
  have e1 : ∑ x, μ x = total (lev μ N 0) + total (lev μ N 1) := by
    unfold total lev; rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rcases c x with h | h <;> simp [h]
  have e2 : ∑ x, μ x * f x = moment (lev μ N 0) f + moment (lev μ N 1) f := by
    unfold moment lev; rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rcases c x with h | h <;> simp [h]
  have e3 : ∑ x, μ x * ((N x : ℝ) * f x) = moment (lev μ N 1) f := by
    unfold moment lev
    exact sum_congr rfl fun x _ => by rcases c x with h | h <;> simp [h]
  have e4 : ∑ x, μ x * (N x : ℝ) = total (lev μ N 1) := by
    unfold total lev
    exact sum_congr rfl fun x _ => by rcases c x with h | h <;> simp [h]
  unfold negCov at h
  rw [e1, e2, e3, e4] at h
  unfold below
  linarith

/-- Groups of threshold bits with constant total, and a class of laws in which the
slices of each group count order every bit of the other groups. -/
structure LevelFamily [DecidableEq ι] [DecidableEq κ] (X : Ω → ι → Bool) (group : ι → κ)
    (N : κ → Ω → ℕ) (c : ι → ℕ) (U : Finset ι) (V : Finset κ) (C : (Ω → ℝ) → Prop) : Prop where
  thr : ∀ i ∈ U, ∀ x, X x i = decide (c i < N (group i) x)
  mem : ∀ i ∈ U, group i ∈ V
  count : ∀ g ∈ V, ∀ x, ∑ j ∈ U.filter (fun j => group j = g), bit X j x = N g x
  rank : ∃ r : ℝ, ∀ x, ∑ i ∈ U, bit X i x = r
  nonneg : ∀ μ, C μ → ∀ x, 0 ≤ μ x
  closed : ∀ μ, C μ → ∀ i ∈ U, ∀ b, C (pin X μ i b)
  pair : ∀ μ, C μ → ∀ i ∈ U, ∀ j ∈ U, group j ≠ group i → ∀ l k, l ≤ k →
    below (lev μ (N (group i)) k) (lev μ (N (group i)) l) (bit X j)

namespace LevelFamily

variable [DecidableEq ι] [DecidableEq κ] {X : Ω → ι → Bool} {group : ι → κ}
  {N : κ → Ω → ℕ} {c : ι → ℕ} {U : Finset ι} {V : Finset κ} {C : (Ω → ℝ) → Prop}

/-- The bits of the groups other than `g`. -/
def rest (group : ι → κ) (U : Finset ι) (g : κ) : Finset ι := U.filter fun j => group j ≠ g

theorem rest_rank (H : LevelFamily X group N c U V C) {g : κ} (hg : g ∈ V) (μ : Ω → ℝ) (k : ℕ) :
    homogeneous X (rest group U g) (lev μ (N g) k) := by
  obtain ⟨r, hr⟩ := H.rank
  refine ⟨r - k, fun x hx => ?_⟩
  have h := sum_filter_add_sum_filter_not U (fun j => group j = g) (fun j => bit X j x)
  rw [H.count g hg, hr, (lev_pos hx).1] at h
  unfold rest
  linarith

/-- **Slices of one group count are ordered on all increasing functions of the
other bits.** -/
theorem slices (H : LevelFamily X group N c U V C) {μ : Ω → ℝ} (hμ : C μ) {i : ι} (hi : i ∈ U)
    {l k : ℕ} (hlk : l ≤ k) (f : Ω → ℝ)
    (mono : across X (rest group U (group i)) (lev μ (N (group i)) k)
      (lev μ (N (group i)) l) f) :
    below (lev μ (N (group i)) k) (lev μ (N (group i)) l) f := by
  let D := fun (T : Finset ι) (a b : Ω → ℝ) => T ⊆ rest group U (group i) ∧
    homogeneous X T a ∧
    ∃ q, C q ∧ a = lev q (N (group i)) k ∧ b = lev q (N (group i)) l
  refine compare_family X D ?_ (fun _ _ _ h => h.2.1) ?_ ?_ _ _ _ f
    ⟨Subset.rfl, H.rest_rank (H.mem i hi) μ k, μ, hμ, rfl, rfl⟩ mono
  · rintro T _ _ ⟨_, _, q, hq, rfl, rfl⟩
    exact ⟨lev_nonneg (H.nonneg q hq) _ _, lev_nonneg (H.nonneg q hq) _ _⟩
  · rintro T _ _ ⟨hT, _, q, hq, rfl, rfl⟩ j hj
    obtain ⟨h1, h2⟩ := mem_filter.mp (hT hj)
    exact H.pair q hq i hi j h1 h2 l k hlk
  · rintro T _ _ ⟨hT, hr, q, hq, rfl, rfl⟩ j hj b
    exact ⟨(erase_subset ..).trans hT, rank_pin hr hj b, _,
      H.closed q hq j (mem_filter.mp (hT hj)).1 b, pin_lev .., pin_lev ..⟩

theorem pin_true (H : LevelFamily X group N c U V C) (μ : Ω → ℝ) {i : ι} (hi : i ∈ U) :
    pin X μ i true = fun x => if c i < N (group i) x then μ x else 0 := by
  funext x; unfold pin; rw [H.thr i hi]; simp

theorem pin_false (H : LevelFamily X group N c U V C) (μ : Ω → ℝ) {i : ι} (hi : i ∈ U) :
    pin X μ i false = fun x => if ¬ c i < N (group i) x then μ x else 0 := by
  funext x; unfold pin; rw [H.thr i hi]; simp

/-- Order of the bits of a group gives order of its count. -/
theorem count_le (H : LevelFamily X group N c U V C) {g : κ} (hg : g ∈ V) {x y : Ω}
    (h : ∀ j ∈ U, group j = g → X x j ≤ X y j) : N g x ≤ N g y := by
  have : (N g x : ℝ) ≤ N g y := by
    rw [← H.count g hg, ← H.count g hg]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨h1, h2⟩ := mem_filter.mp hj
    have := h j h1 h2
    unfold bit
    revert this
    cases X x j <;> cases X y j <;> intro h' <;> first | exact absurd h' (by decide) | simp
  exact_mod_cast this

theorem local_across (H : LevelFamily X group N c U V C) {I : Finset κ} (hI : I ⊆ V)
    {f : (κ → ℕ) → ℝ} (hf : LocalOn I f) (a b : Ω → ℝ) :
    across X (U.filter fun j => group j ∈ I) a b (fun x => f fun g => N g x) := by
  intro x y _ _ h
  have le (g) (hg : g ∈ I) : N g x ≤ N g y :=
    H.count_le (hI hg) fun j hj e => h j (mem_filter.mpr ⟨hj, e ▸ hg⟩)
  calc _ = f (fun g => min (N g x) (N g y)) :=
        hf.2 _ _ fun g hg => (min_eq_left (le g hg)).symm
    _ ≤ _ := hf.1 fun g => min_le_right _ _

/-- **Negative association of the group counts.** -/
theorem association (H : LevelFamily X group N c U V C) {μ : Ω → ℝ} (hμ : C μ)
    {I J : Finset κ} (hI : I ⊆ V) (hJ : J ⊆ V) (hIJ : Disjoint I J)
    {f g : (κ → ℕ) → ℝ} (hf : LocalOn I f) (hg : LocalOn J g) :
    negCov μ (fun x => f fun a => N a x) (fun x => g fun a => N a x) := by
  let D := fun (S : Finset ι) q => S ⊆ U ∧ C q ∧ homogeneous X S q
  have full : homogeneous X U μ := by
    obtain ⟨r, hr⟩ := H.rank
    exact ⟨r, fun x _ => hr x⟩
  refine grouped_association group D (fun _ q h => H.nonneg q h.2.1) (fun _ _ h => h.2.2)
    (fun S q h i hi b => ⟨(erase_subset ..).trans h.1, H.closed q h.2.1 i (h.1 hi) b,
      rank_pin h.2.2 hi b⟩) ?_ U μ ⟨Subset.rfl, hμ, full⟩
    (U.filter fun j => group j ∈ I) (U.filter fun j => group j ∈ J)
    (filter_subset ..) (filter_subset ..) ?_ _ _
    (H.local_across hI hf _ _) (H.local_across hJ hg _ _)
  · rintro S q ⟨hS, hq, _⟩ i hi L hL out F hF
    have hiU := hS hi
    rw [H.pin_true q hiU, H.pin_false q hiU]
    refine below_halves (fun l k hlk => H.slices hq hiU hlk F ?_) (c i)
    intro x y hx hy h
    exact hF x y (lev_pos hx).2 (lev_pos hy).2 fun j hj =>
      h j (mem_filter.mpr ⟨hS (hL hj), (out j hj).symm⟩)
  · intro i hi j hj e
    exact disjoint_left.mp hIJ (mem_filter.mp hi).2 (e ▸ (mem_filter.mp hj).2)

end LevelFamily

end IntervalUrns.SameBin
