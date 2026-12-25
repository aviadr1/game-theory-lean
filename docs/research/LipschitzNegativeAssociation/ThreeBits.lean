import research.LipschitzNegativeAssociation.NqdVariance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Mixture trees, and all functions of at most three bits

`MixTree` closes the read-once functions under convex combinations; the variance bound survives.
`var_le_of_le_three` and `na_var_le_three` give `Var f ≤ ∑ Var X_k` for every nondecreasing
1-Lipschitz function of at most three negatively associated bits.
-/

open Finset

namespace NqdVariance

variable {ι : Type*} [Fintype ι] {κ : Type*} [DecidableEq κ]

/-! ### Beyond read-once: convex combinations -/

/-- Variance is convex. -/
theorem Var_mix_le {p : ι → ℝ} (hp : IsProb p) (U V : ι → ℝ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Var p (fun i => t * U i + (1 - t) * V i) ≤ t * Var p U + (1 - t) * Var p V := by
  have m : E p (fun i => t * U i + (1 - t) * V i) = t * E p U + (1 - t) * E p V := by
    rw [E_add, E_smul, E_smul]
  have : t * Var p U + (1 - t) * Var p V =
      E p (fun i => t * (U i - E p U) ^ 2 + (1 - t) * (V i - E p V) ^ 2) := by
    rw [E_add, E_smul, E_smul]; rfl
  rw [this, Var, m]
  refine E_mono hp fun i => ?_
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1))
    (sq_nonneg ((U i - E p U) - (V i - E p V)))]

/-- The closure of single coordinates and constants under: enlarging the block, two-block nodes
with nondecreasing 1-Lipschitz maps, and convex combinations (over the same block, so a variable
may be used many times). -/
inductive MixTree : Finset κ → ((κ → ℝ) → ℝ) → Prop
  | leaf (k : κ) : MixTree {k} (fun z => z k)
  | const (c : ℝ) : MixTree ∅ (fun _ => c)
  | enlarge {S T : Finset κ} {F : (κ → ℝ) → ℝ} (hS : MixTree S F) (h : S ⊆ T) : MixTree T F
  | node {S T : Finset κ} {F G : (κ → ℝ) → ℝ} {f : ℝ → ℝ → ℝ} (hS : MixTree S F)
      (hT : MixTree T G) (hST : Disjoint S T) (hf : IncLip f) :
      MixTree (S ∪ T) (fun z => f (F z) (G z))
  | mix {S : Finset κ} {F G : (κ → ℝ) → ℝ} {t : ℝ} (hF : MixTree S F) (hG : MixTree S G)
      (h0 : 0 ≤ t) (h1 : t ≤ 1) : MixTree S (fun z => t * F z + (1 - t) * G z)

theorem MixTree.dependsOnly {S : Finset κ} {F : (κ → ℝ) → ℝ} (h : MixTree S F) :
    DependsOnly F S := by
  induction h with
  | leaf k => intro z z' h; exact h k (mem_singleton_self k)
  | const c => intro z z' _; rfl
  | enlarge _ hsub ih => exact fun z z' h => ih z z' fun k hk => h k (hsub hk)
  | node _ _ _ _ ih1 ih2 =>
    intro z z' h
    simp only [ih1 z z' fun k hk => h k (mem_union_left _ hk),
      ih2 z z' fun k hk => h k (mem_union_right _ hk)]
  | mix _ _ _ _ ih1 ih2 => intro z z' h; simp only [ih1 z z' h, ih2 z z' h]

theorem MixTree.monotone {S : Finset κ} {F : (κ → ℝ) → ℝ} (h : MixTree S F) : Monotone F := by
  induction h with
  | leaf k => exact fun z z' h => h k
  | const c => exact fun _ _ _ => le_rfl
  | enlarge _ _ ih => exact ih
  | node _ _ _ hf ih1 ih2 => exact fun z z' h => (hf.1 _ (ih1 h)).trans (hf.2.1 _ (ih2 h))
  | mix _ _ h0 h1 ih1 ih2 =>
    exact fun z z' h => add_le_add (mul_le_mul_of_nonneg_left (ih1 h) h0)
      (mul_le_mul_of_nonneg_left (ih2 h) (sub_nonneg.2 h1))

/-- The variance bound for the larger class. -/
theorem MixTree.var_le {p : ι → ℝ} (hp : IsProb p) {Z : κ → ι → ℝ} (hZ : NA p Z)
    {S : Finset κ} {F : (κ → ℝ) → ℝ} (h : MixTree S F) :
    Var p (fun i => F (fun k => Z k i)) ≤ ∑ k ∈ S, Var p (Z k) := by
  induction h with
  | leaf k => simp
  | const c => simp [Var, E_const hp]
  | enlarge _ hsub ih =>
    exact ih.trans (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => Var_nonneg hp _)
  | @node S T F G f hS hT hST hf ih1 ih2 =>
    rw [sum_union hST]
    refine le_trans (var_le_of_cov hp (fun i => F (fun k => Z k i)) (fun i => G (fun k => Z k i))
      hf ?_) (add_le_add ih1 ih2)
    exact hZ S T hST (fun z => f (F z) _) (fun z => f _ (G z))
      (fun z z' h => hf.1 _ (hS.monotone h)) (fun z z' h => hf.2.1 _ (hT.monotone h))
      (fun z z' h => by simp only [hS.dependsOnly z z' h])
      (fun z z' h => by simp only [hT.dependsOnly z z' h])
  | @mix S F G t _ _ h0 h1 ih1 ih2 =>
    refine (Var_mix_le hp _ _ h0 h1).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left ih1 h0, mul_le_mul_of_nonneg_left ih2 (sub_nonneg.2 h1)]

/-- For negatively associated bits the larger class also has variance at most `|S| / 4`. -/
theorem MixTree.var_bits_le {p : ι → ℝ} (hp : IsProb p) {Z : κ → ι → ℝ} (hZ : NA p Z)
    (hbit : ∀ k i, Z k i = 0 ∨ Z k i = 1) {S : Finset κ} {F : (κ → ℝ) → ℝ} (h : MixTree S F) :
    Var p (fun i => F (fun k => Z k i)) ≤ (S.card : ℝ) / 4 := by
  refine (h.var_le hp hZ).trans ((sum_le_sum fun k _ => var_bit_le hp (hbit k)).trans ?_)
  rw [sum_const, nsmul_eq_mul]; linarith

/-! ### Functions given only on the support -/

/-- The variance bound when `W` is only known on the sample space: it is enough that
`W i - W j ≤ (U i - U j)⁺ + (V i - V j)⁺`. The function is extended to the plane. -/
theorem var_le_of_pos_part {p : ι → ℝ} (hp : IsProb p) (U V W : ι → ℝ)
    (hW : ∀ i j, W i - W j ≤ max (U i - U j) 0 + max (V i - V j) 0)
    (hcov : ∀ φ ψ : ℝ → ℝ, Monotone φ → Monotone ψ →
      E p (fun i => φ (U i) * ψ (V i)) ≤ E p (fun i => φ (U i)) * E p (fun i => ψ (V i))) :
    Var p W ≤ Var p U + Var p V := by
  have hne : (univ : Finset ι).Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h; have := hp.2; rw [h] at this; simp at this
  let f : ℝ → ℝ → ℝ := fun x y =>
    univ.sup' hne fun j => W j - max (U j - x) 0 - max (V j - y) 0
  have hle : ∀ x y x' y', f x y ≤ f x' y' + (max (x - x') 0 + max (y - y') 0) := by
    intro x y x' y'
    refine sup'_le hne _ fun j _ => ?_
    have h1 : W j - max (U j - x') 0 - max (V j - y') 0 ≤ f x' y' :=
      le_sup' (fun j => W j - max (U j - x') 0 - max (V j - y') 0) (mem_univ j)
    have h2 : max (U j - x') 0 ≤ max (U j - x) 0 + max (x - x') 0 :=
      max_le (by linarith [le_max_left (U j - x) 0, le_max_left (x - x') 0])
        (add_nonneg (le_max_right _ _) (le_max_right _ _))
    have h3 : max (V j - y') 0 ≤ max (V j - y) 0 + max (y - y') 0 :=
      max_le (by linarith [le_max_left (V j - y) 0, le_max_left (y - y') 0])
        (add_nonneg (le_max_right _ _) (le_max_right _ _))
    linarith
  have hf : IncLip f := by
    refine ⟨fun y x x' h => ?_, fun x y y' h => ?_, fun x y x' y' => ?_⟩
    · have := hle x y x' y
      rwa [max_eq_right (sub_nonpos.2 h), sub_self, max_self, add_zero, add_zero] at this
    · have := hle x y x y'
      rwa [max_eq_right (sub_nonpos.2 h), sub_self, max_self, add_zero, add_zero] at this
    · have h1 := hle x y x' y'
      have h2 := hle x' y' x y
      have a1 : max (x - x') 0 ≤ |x - x'| := max_le (le_abs_self _) (abs_nonneg _)
      have a2 : max (y - y') 0 ≤ |y - y'| := max_le (le_abs_self _) (abs_nonneg _)
      have a3 : max (x' - x) 0 ≤ |x - x'| := max_le (by rw [abs_sub_comm]; exact le_abs_self _) (abs_nonneg _)
      have a4 : max (y' - y) 0 ≤ |y - y'| := max_le (by rw [abs_sub_comm]; exact le_abs_self _) (abs_nonneg _)
      rw [abs_le]; constructor <;> linarith
  have hfW : ∀ i, f (U i) (V i) = W i := by
    intro i
    apply le_antisymm
    · exact sup'_le hne _ fun j _ => by linarith [hW j i]
    · have := le_sup' (fun j => W j - max (U j - U i) 0 - max (V j - V i) 0) (mem_univ i)
      simpa using this
  have := var_le_of_cov hp U V hf (hcov _ _ (hf.1 _) (hf.2.1 _))
  simpa only [hfW] using this

/-! ### Integer rounding -/

theorem integral_floor_add (a : ℝ) : ∫ u in (0 : ℝ)..1, (⌊a + u⌋ : ℝ) = a := by
  have hm : ∀ b c : ℝ, IntervalIntegrable (fun u : ℝ => (⌊a + u⌋ : ℝ)) MeasureTheory.volume b c :=
    fun b c => Monotone.intervalIntegrable fun u v h =>
      Int.cast_le.2 (Int.floor_mono (by linarith))
  set c := 1 - Int.fract a with hc
  have hf0 := Int.fract_nonneg a
  have hf1 := Int.fract_lt_one a
  have hfl := Int.floor_add_fract a
  have hae : ∀ᵐ x : ℝ, x ≠ c ∧ x ≠ 1 := by
    have h1 : ∀ᵐ x : ℝ, x ≠ c := by simp [MeasureTheory.ae_iff]
    have h2 : ∀ᵐ x : ℝ, x ≠ 1 := by simp [MeasureTheory.ae_iff]
    filter_upwards [h1, h2] with x a b using ⟨a, b⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hm 0 c) (hm c 1)]
  have e1 : ∫ u in (0 : ℝ)..c, (⌊a + u⌋ : ℝ) = ∫ u in (0 : ℝ)..c, (⌊a⌋ : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hae] with x hx hxm
    rw [Set.uIoc_of_le (by linarith)] at hxm
    have : x < c := lt_of_le_of_ne hxm.2 hx.1
    congr 1
    rw [Int.floor_eq_iff]
    constructor <;> linarith [hxm.1]
  have e2 : ∫ u in c..(1 : ℝ), (⌊a + u⌋ : ℝ) = ∫ u in c..(1 : ℝ), ((⌊a⌋ : ℝ) + 1) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hae] with x hx hxm
    rw [Set.uIoc_of_le (by linarith)] at hxm
    have : x < 1 := lt_of_le_of_ne hxm.2 hx.2
    have h : ⌊a + x⌋ = ⌊a⌋ + 1 := by
      rw [Int.floor_eq_iff]; push_cast
      constructor <;> linarith [hxm.1]
    rw [h]; push_cast; ring
  rw [e1, e2, intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul,
    smul_eq_mul]
  linarith

/-- Average a linear bound over the shift `u ∈ [0, 1]`. -/
theorem linear_le_of_floor (c U : ι → ℝ) {K : ℝ}
    (key : ∀ u : ℝ, ∑ i, c i * (⌊U i + u⌋ : ℝ) ≤ K) : ∑ i, c i * U i ≤ K := by
  have hint : ∀ i ∈ (univ : Finset ι), IntervalIntegrable (fun u : ℝ => c i * (⌊U i + u⌋ : ℝ))
      MeasureTheory.volume 0 1 := by
    intro i _
    have hm : Monotone fun u : ℝ => (⌊U i + u⌋ : ℝ) := fun u v h =>
      Int.cast_le.2 (Int.floor_mono (by linarith))
    have hi : IntervalIntegrable (fun u : ℝ => (⌊U i + u⌋ : ℝ)) MeasureTheory.volume 0 1 :=
      hm.intervalIntegrable
    exact hi.const_mul (c i)
  have hsum : IntervalIntegrable (fun u : ℝ => ∑ i, c i * (⌊U i + u⌋ : ℝ))
      MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact MeasureTheory.integrable_finsetSum univ fun i hi =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (hint i hi)
  have h3 : ∫ u in (0 : ℝ)..1, ∑ i, c i * (⌊U i + u⌋ : ℝ) ≤ ∫ _u in (0 : ℝ)..1, K :=
    intervalIntegral.integral_mono_on zero_le_one hsum intervalIntegrable_const fun u _ => key u
  rw [intervalIntegral.integral_finsetSum hint, intervalIntegral.integral_const] at h3
  simp only [intervalIntegral.integral_const_mul, integral_floor_add] at h3
  simpa using h3

/-- A variance bound for all integer roundings `⌊U + u⌋` passes to `U`. -/
theorem var_le_of_floor {p : ι → ℝ} (hp : IsProb p) (U : ι → ℝ) {B : ℝ}
    (h : ∀ u : ℝ, Var p (fun i => (⌊U i + u⌋ : ℝ)) ≤ B) : Var p U ≤ B := by
  have key : ∀ u : ℝ, ∑ i, (p i * (U i - E p U)) * (⌊U i + u⌋ : ℝ) ≤ (B + Var p U) / 2 := by
    intro u
    set V : ι → ℝ := fun i => (⌊U i + u⌋ : ℝ) with hV
    have h1 : 0 ≤ E p (fun i => ((V i - E p V) - (U i - E p U)) ^ 2) :=
      sum_nonneg fun i _ => mul_nonneg (hp.1 i) (sq_nonneg _)
    have h2 : E p (fun i => ((V i - E p V) - (U i - E p U)) ^ 2) =
        Var p V + Var p U - 2 * ∑ i, (p i * (U i - E p U)) * V i := by
      have e : ∀ i, ((V i - E p V) - (U i - E p U)) ^ 2 =
          (((V i - E p V) ^ 2 + (U i - E p U) ^ 2) + (-2) * ((U i - E p U) * V i)) +
            (2 * E p V) * (U i - E p U) := fun i => by ring
      simp only [e]
      rw [E_add, E_add, E_add, E_smul, E_smul, E_sub_const hp]
      have : E p (fun i => (U i - E p U) * V i) = ∑ i, (p i * (U i - E p U)) * V i :=
        sum_congr rfl fun i _ => by ring
      rw [this, Var, Var]; ring
    have := h u
    linarith
  have h3 := linear_le_of_floor (fun i => p i * (U i - E p U)) U key
  have h4 : ∑ i, p i * (U i - E p U) * U i = Var p U := by
    have : ∀ i, p i * (U i - E p U) * U i =
        p i * (U i - E p U) ^ 2 + E p U * (p i * (U i - E p U)) := fun i => by ring
    simp only [this, sum_add_distrib, ← mul_sum]
    have z : ∑ i, p i * (U i - E p U) = 0 := by
      have := E_sub_const hp U (E p U); rw [sub_self] at this; exact this
    rw [z]; simp [Var, E]
  rw [h4] at h3
  linarith

/-! ### Bits -/

/-- A bit as a real number. -/
def b2r (b : Bool) : ℝ := if b then 1 else 0

omit [DecidableEq κ] in
/-- `F` depends only on the bits in `S`. -/
def DependsOnBits (F : (κ → Bool) → ℝ) (S : Finset κ) : Prop :=
  ∀ x x' : κ → Bool, (∀ k ∈ S, x k = x' k) → F x = F x'

/-- Negative association of random bits `X i k`, `k : κ`, on the probability space `(ι, p)`. -/
def NABits (p : ι → ℝ) (X : ι → κ → Bool) : Prop :=
  ∀ S T : Finset κ, Disjoint S T → ∀ F G : (κ → Bool) → ℝ, Monotone F → Monotone G →
    DependsOnBits F S → DependsOnBits G T →
    E p (fun i => F (X i) * G (X i)) ≤ E p (fun i => F (X i)) * E p (fun i => G (X i))

/-- Raising one bit does not decrease `f` and increases it by at most 1. -/
def IncLipBits (f : (κ → Bool) → ℝ) : Prop :=
  ∀ x k, x k = false → f x ≤ f (Function.update x k true) ∧ f (Function.update x k true) ≤ f x + 1

/-- Integer positive part of a difference of bits. -/
def bp (a b : Bool) : ℤ := if a && !b then 1 else 0

theorem bp_cast (a b : Bool) : ((bp a b : ℤ) : ℝ) = max (b2r a - b2r b) 0 := by
  cases a <;> cases b <;> simp [bp, b2r]

/-- The table of `F` on two bits. -/
def tab2 (v : ℤ × ℤ × ℤ) (a b : Bool) : ℤ :=
  match a, b with
  | false, false => 0
  | true, false => v.1
  | false, true => v.2.1
  | true, true => v.2.2

/-- Certificate that `H a b c = h (F a b) c`. -/
def Cert (H : Bool → Bool → Bool → ℤ) (v : ℤ × ℤ × ℤ) : Prop :=
  (∀ a b a' b' : Bool, tab2 v a b - tab2 v a' b' ≤ bp a a' + bp b b') ∧
  (∀ a b c a' b' c' : Bool, H a b c - H a' b' c' ≤ max (tab2 v a b - tab2 v a' b') 0 + bp c c')

instance (H v) : Decidable (Cert H v) := by unfold Cert; infer_instance

/-- The candidate tables. -/
def cands : List (ℤ × ℤ × ℤ) :=
  [(0,0,0),(0,0,1),(0,1,1),(1,0,1),(1,1,1),(1,1,2)]

/-- An integer table on three bits, zero at the origin. -/
def tab3 (a₁ a₂ a₃ b₁₂ b₁₃ b₂₃ t : ℤ) (x y z : Bool) : ℤ :=
  match x, y, z with
  | false, false, false => 0
  | true, false, false => a₁
  | false, true, false => a₂
  | false, false, true => a₃
  | true, true, false => b₁₂
  | true, false, true => b₁₃
  | false, true, true => b₂₃
  | true, true, true => t

/-- All integer tables with one-bit increments in `{0, 1}` split off one bit. -/
theorem three_split : ∀ a₁ ∈ [(0 : ℤ), 1], ∀ a₂ ∈ [(0 : ℤ), 1], ∀ a₃ ∈ [(0 : ℤ), 1],
    ∀ d₁₂ ∈ [(0 : ℤ), 1], ∀ d₁₃ ∈ [(0 : ℤ), 1], ∀ d₂₃ ∈ [(0 : ℤ), 1], ∀ e ∈ [(0 : ℤ), 1],
    (0 ≤ a₁ + d₁₂ - a₂ ∧ a₁ + d₁₂ - a₂ ≤ 1 ∧ 0 ≤ a₁ + d₁₃ - a₃ ∧ a₁ + d₁₃ - a₃ ≤ 1 ∧
      0 ≤ a₂ + d₂₃ - a₃ ∧ a₂ + d₂₃ - a₃ ≤ 1 ∧
      0 ≤ a₁ + d₁₂ + e - (a₁ + d₁₃) ∧ a₁ + d₁₂ + e - (a₁ + d₁₃) ≤ 1 ∧
      0 ≤ a₁ + d₁₂ + e - (a₂ + d₂₃) ∧ a₁ + d₁₂ + e - (a₂ + d₂₃) ≤ 1) →
    ∃ v ∈ cands,
      Cert (fun x y z => tab3 a₁ a₂ a₃ (a₁+d₁₂) (a₁+d₁₃) (a₂+d₂₃) (a₁+d₁₂+e) x y z) v ∨
      Cert (fun x z y => tab3 a₁ a₂ a₃ (a₁+d₁₂) (a₁+d₁₃) (a₂+d₂₃) (a₁+d₁₂+e) x y z) v ∨
      Cert (fun y z x => tab3 a₁ a₂ a₃ (a₁+d₁₂) (a₁+d₁₃) (a₂+d₂₃) (a₁+d₁₂+e) x y z) v := by
  decide +kernel

/-- A certified split gives the variance bound. -/
theorem var_le_of_cert {p : ι → ℝ} (hp : IsProb p) {X : ι → κ → Bool} (hX : NABits p X)
    {a b c : κ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {H : Bool → Bool → Bool → ℤ}
    {v : ℤ × ℤ × ℤ} (h : Cert H v) :
    Var p (fun i => (H (X i a) (X i b) (X i c) : ℝ)) ≤
      Var p (fun i => b2r (X i a)) + Var p (fun i => b2r (X i b)) + Var p (fun i => b2r (X i c)) := by
  have mb : ∀ k : κ, Monotone fun x : κ → Bool => b2r (x k) := by
    intro k x x' h
    have := h k
    change b2r (x k) ≤ b2r (x' k)
    revert this
    generalize x k = s
    generalize x' k = t
    cases s <;> cases t <;> simp [b2r]
  have mF : Monotone fun x : κ → Bool => (tab2 v (x a) (x b) : ℝ) := by
    intro x x' hx
    have h1 := h.1 (x a) (x b) (x' a) (x' b)
    have z : ∀ k, bp (x k) (x' k) = 0 := by
      intro k; have := hx k; revert this
      cases h1 : x k <;> cases h2 : x' k <;> simp [bp]
    rw [z, z] at h1
    exact Int.cast_le.2 (by linarith)
  have s1 := var_le_of_pos_part hp (fun i => (tab2 v (X i a) (X i b) : ℝ)) (fun i => b2r (X i c))
    (fun i => (H (X i a) (X i b) (X i c) : ℝ))
    (fun i j => by
      have := h.2 (X i a) (X i b) (X i c) (X j a) (X j b) (X j c)
      rw [← bp_cast]; exact_mod_cast this)
    (fun φ ψ hφ hψ => hX {a, b} {c} (by simp [hac.symm, hbc.symm])
      (fun x => φ (tab2 v (x a) (x b))) (fun x => ψ (b2r (x c))) (hφ.comp mF) (hψ.comp (mb c))
      (fun x x' h => by simp only [h a (by simp), h b (by simp)])
      (fun x x' h => by simp only [h c (by simp)]))
  have s2 := var_le_of_pos_part hp (fun i => b2r (X i a)) (fun i => b2r (X i b))
    (fun i => (tab2 v (X i a) (X i b) : ℝ))
    (fun i j => by
      have := h.1 (X i a) (X i b) (X j a) (X j b)
      rw [← bp_cast, ← bp_cast]; exact_mod_cast this)
    (fun φ ψ hφ hψ => hX {a} {b} (by simp [hab])
      (fun x => φ (b2r (x a))) (fun x => ψ (b2r (x b))) (hφ.comp (mb a)) (hψ.comp (mb b))
      (fun x x' h => by simp only [h a (by simp)])
      (fun x x' h => by simp only [h b (by simp)]))
  linarith

theorem Var_sub_const {p : ι → ℝ} (hp : IsProb p) (U : ι → ℝ) (c : ℝ) :
    Var p (fun i => U i - c) = Var p U := by
  simp only [Var, E_sub_const hp]
  congr 1; funext i; ring

/-- Three bits, integer values. -/
theorem three_int {p : ι → ℝ} (hp : IsProb p) {X : ι → Fin 3 → Bool} (hX : NABits p X)
    (g : (Fin 3 → Bool) → ℤ)
    (hg : ∀ x k, x k = false →
      g x ≤ g (Function.update x k true) ∧ g (Function.update x k true) ≤ g x + 1) :
    Var p (fun i => (g (X i) : ℝ)) ≤ ∑ k, Var p (fun i => b2r (X i k)) := by
  have u0 : ∀ y z, Function.update ![false, y, z] 0 true = ![true, y, z] := by decide
  have u1 : ∀ x z, Function.update ![x, false, z] 1 true = ![x, true, z] := by decide
  have u2 : ∀ x y, Function.update ![x, y, false] 2 true = ![x, y, true] := by decide
  have g0 : ∀ y z, g ![false, y, z] ≤ g ![true, y, z] ∧ g ![true, y, z] ≤ g ![false, y, z] + 1 :=
    fun y z => by have := hg ![false, y, z] 0 rfl; rwa [u0] at this
  have g1 : ∀ x z, g ![x, false, z] ≤ g ![x, true, z] ∧ g ![x, true, z] ≤ g ![x, false, z] + 1 :=
    fun x z => by have := hg ![x, false, z] 1 rfl; rwa [u1] at this
  have g2 : ∀ x y, g ![x, y, false] ≤ g ![x, y, true] ∧ g ![x, y, true] ≤ g ![x, y, false] + 1 :=
    fun x y => by have := hg ![x, y, false] 2 rfl; rwa [u2] at this
  have m2 : ∀ d : ℤ, 0 ≤ d → d ≤ 1 → d ∈ [(0 : ℤ), 1] := fun d h1 h2 => by
    have : d = 0 ∨ d = 1 := by omega
    simpa using this
  set o := g ![false, false, false] with ho
  have k1 := g0 false false; have k2 := g0 true false; have k3 := g0 false true
  have k4 := g0 true true; have k5 := g1 false false; have k6 := g1 true false
  have k7 := g1 false true; have k8 := g1 true true; have k9 := g2 false false
  have k10 := g2 true false; have k11 := g2 false true; have k12 := g2 true true
  rw [← ho] at k1 k5 k9
  obtain ⟨v, -, hv⟩ := three_split
    (g ![true, false, false] - o) (m2 _ (by omega) (by omega))
    (g ![false, true, false] - o) (m2 _ (by omega) (by omega))
    (g ![false, false, true] - o) (m2 _ (by omega) (by omega))
    (g ![true, true, false] - g ![true, false, false]) (m2 _ (by omega) (by omega))
    (g ![true, false, true] - g ![true, false, false]) (m2 _ (by omega) (by omega))
    (g ![false, true, true] - g ![false, true, false]) (m2 _ (by omega) (by omega))
    (g ![true, true, true] - g ![true, true, false]) (m2 _ (by omega) (by omega))
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)
  obtain ⟨T, hT⟩ : ∃ T, T = tab3 (g ![true, false, false] - o) (g ![false, true, false] - o)
      (g ![false, false, true] - o)
      (g ![true, false, false] - o + (g ![true, true, false] - g ![true, false, false]))
      (g ![true, false, false] - o + (g ![true, false, true] - g ![true, false, false]))
      (g ![false, true, false] - o + (g ![false, true, true] - g ![false, true, false]))
      (g ![true, false, false] - o + (g ![true, true, false] - g ![true, false, false]) +
        (g ![true, true, true] - g ![true, true, false])) := ⟨_, rfl⟩
  rw [← hT] at hv
  have ht : ∀ x : Fin 3 → Bool, T (x 0) (x 1) (x 2) = g x - o := by
    rw [hT]
    intro x
    have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
    rw [show g x = g ![x 0, x 1, x 2] from congrArg g hx]
    generalize x 0 = r
    generalize x 1 = s
    generalize x 2 = t
    cases r <;> cases s <;> cases t <;> dsimp only [tab3] <;> omega
  have hV : Var p (fun i => (g (X i) : ℝ)) = Var p (fun i => ((g (X i) - o : ℤ) : ℝ)) := by
    push_cast; exact (Var_sub_const hp _ _).symm
  have hV' : (fun i => ((g (X i) - o : ℤ) : ℝ)) = fun i => (T (X i 0) (X i 1) (X i 2) : ℝ) :=
    funext fun i => by rw [ht]
  rw [hV, hV', Fin.sum_univ_three]
  rcases hv with hv | hv | hv
  · exact var_le_of_cert hp hX (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) hv
  · linarith [var_le_of_cert hp hX (a := 0) (b := 2) (c := 1) (by decide) (by decide) (by decide) hv]
  · linarith [var_le_of_cert hp hX (a := 1) (b := 2) (c := 0) (by decide) (by decide) (by decide) hv]

/-- Three bits, real values. -/
theorem three_real {p : ι → ℝ} (hp : IsProb p) {X : ι → Fin 3 → Bool} (hX : NABits p X)
    {f : (Fin 3 → Bool) → ℝ} (hf : IncLipBits f) :
    Var p (fun i => f (X i)) ≤ ∑ k, Var p (fun i => b2r (X i k)) := by
  refine var_le_of_floor hp _ fun u => three_int hp hX (fun x => ⌊f x + u⌋) fun x k hk => ?_
  obtain ⟨h1, h2⟩ := hf x k hk
  refine ⟨Int.floor_mono (by linarith), ?_⟩
  rw [← Int.floor_add_one]
  exact Int.floor_mono (by linarith)

/-- **At most three bits.** For every negatively associated family of `n ≤ 3` bits and every real
`f` that is nondecreasing and 1-Lipschitz, `Var f ≤ ∑ Var X_k`. -/
theorem var_le_of_le_three {n : ℕ} (hn : n ≤ 3) {p : ι → ℝ} (hp : IsProb p)
    {X : ι → Fin n → Bool} (hX : NABits p X) {f : (Fin n → Bool) → ℝ} (hf : IncLipBits f) :
    Var p (fun i => f (X i)) ≤ ∑ k, Var p (fun i => b2r (X i k)) := by
  -- pad with bits that are always 0
  let pad : (Fin n → Bool) → Fin 3 → Bool := fun x k => if h : k.1 < n then x ⟨k, h⟩ else false
  let res : (Fin 3 → Bool) → Fin n → Bool := fun y k => y (Fin.castLE hn k)
  have hrp : ∀ x, res (pad x) = x := fun x => by
    funext k; simp [res, pad]
  have padmono : Monotone pad := by
    intro x x' h k
    by_cases hk : k.1 < n
    · simpa [pad, hk] using h ⟨k, hk⟩
    · simp [pad, hk]
  have hX' : NABits p (fun i => pad (X i)) := by
    intro S T hST F G hF hG hFS hGT
    refine hX (univ.filter fun k => Fin.castLE hn k ∈ S) (univ.filter fun k => Fin.castLE hn k ∈ T)
      ?_ (fun x => F (pad x)) (fun x => G (pad x)) (hF.comp padmono) (hG.comp padmono) ?_ ?_
    · rw [disjoint_left]; intro k h1 h2
      exact disjoint_left.1 hST (mem_filter.1 h1).2 (mem_filter.1 h2).2
    · intro x x' h
      refine hFS _ _ fun k hk => ?_
      by_cases hkn : k.1 < n
      · simpa [pad, hkn] using h ⟨k, hkn⟩ (by simpa using hk)
      · simp [pad, hkn]
    · intro x x' h
      refine hGT _ _ fun k hk => ?_
      by_cases hkn : k.1 < n
      · simpa [pad, hkn] using h ⟨k, hkn⟩ (by simpa using hk)
      · simp [pad, hkn]
  have hf' : IncLipBits fun y => f (res y) := by
    intro y k hk
    by_cases hkn : k.1 < n
    · have e : res (Function.update y k true) = Function.update (res y) ⟨k, hkn⟩ true := by
        funext j
        by_cases hj : j = ⟨k, hkn⟩
        · subst hj; simp [res]
        · have : Fin.castLE hn j ≠ k := fun h => hj (Fin.ext (by simp [← h]))
          simp [res, Function.update_of_ne hj, Function.update_of_ne this]
      have := hf (res y) ⟨k, hkn⟩ (by simpa [res] using hk)
      simpa only [e] using this
    · have e : res (Function.update y k true) = res y := by
        funext j
        have : Fin.castLE hn j ≠ k := fun h => hkn (by rw [← h]; exact j.2)
        simp [res, Function.update_of_ne this]
      simp only [e]; constructor <;> linarith
  have h := three_real hp hX' hf'
  simp only [hrp] at h
  refine h.trans (le_of_eq ?_)
  symm
  refine sum_of_injOn (Fin.castLE hn) (Fin.castLE_injective hn).injOn (by simp) ?_ ?_
  · intro k _ hk
    have hkn : ¬ k.1 < n := fun h => hk ⟨⟨k, h⟩, by simp, Fin.ext rfl⟩
    have : ∀ i, b2r (pad (X i) k) = 0 := fun i => by simp [pad, hkn, b2r]
    simp only [this, Var, E_const hp]; simp
  · intro k _
    congr 1; funext i; simp [pad]

/-- Statement for a law `μ` on `{0,1}^n`, `n ≤ 3`, with all definitions of expectation and variance
unfolded: `Var f ≤ ∑ q_k (1 - q_k)` with `q_k = P(x_k = 1)`, and `Var f ≤ n / 4`. -/
theorem na_var_le_three (n : ℕ) (hn : n ≤ 3) (μ : (Fin n → Bool) → ℝ) (h0 : ∀ x, 0 ≤ μ x)
    (h1 : ∑ x, μ x = 1)
    (hNA : ∀ S T : Finset (Fin n), Disjoint S T → ∀ F G : (Fin n → Bool) → ℝ,
      Monotone F → Monotone G → (∀ x y, (∀ k ∈ S, x k = y k) → F x = F y) →
      (∀ x y, (∀ k ∈ T, x k = y k) → G x = G y) →
      ∑ x, μ x * (F x * G x) ≤ (∑ x, μ x * F x) * ∑ x, μ x * G x)
    (f : (Fin n → Bool) → ℝ)
    (hf : ∀ x k, x k = false →
      f x ≤ f (Function.update x k true) ∧ f (Function.update x k true) ≤ f x + 1) :
    ∑ x, μ x * (f x - ∑ y, μ y * f y) ^ 2 ≤
        ∑ k, (∑ x, if x k then μ x else 0) * (1 - ∑ x, if x k then μ x else 0) ∧
      ∑ x, μ x * (f x - ∑ y, μ y * f y) ^ 2 ≤ (n : ℝ) / 4 := by
  have hp : IsProb μ := ⟨h0, h1⟩
  have h := var_le_of_le_three hn hp (X := fun x => x) hNA hf
  have hq : ∀ k, Var μ (fun x : Fin n → Bool => b2r (x k)) =
      (∑ x, if x k then μ x else 0) * (1 - ∑ x, if x k then μ x else 0) := by
    intro k
    have e : E μ (fun x : Fin n → Bool => b2r (x k)) = ∑ x, if x k then μ x else 0 :=
      sum_congr rfl fun x _ => by cases h : x k <;> simp [b2r, h]
    have s := E_sq_sub hp (fun x : Fin n → Bool => b2r (x k)) 0
    have sq : ∀ x : Fin n → Bool, (b2r (x k) - 0) ^ 2 = b2r (x k) := fun x => by
      cases x k <;> simp [b2r]
    simp only [sq] at s
    rw [e] at s
    linarith
  refine ⟨h.trans (le_of_eq (sum_congr rfl fun k _ => hq k)), h.trans ?_⟩
  refine (sum_le_sum fun k _ => var_bit_le hp (U := fun x : Fin n → Bool => b2r (x k))
    fun x => by cases x k <;> simp [b2r]).trans (le_of_eq ?_)
  simp; ring

end NqdVariance
