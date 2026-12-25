module

public import research.IntervalUrns.SameBinPair
public import research.IntervalUrns.SameBinGrouped
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The balls in a fixed urn are conditionally negatively associated

Independent balls, nonnegative `p`, and nonnegative log-concave occupancy
weights without internal zeros. Fix an urn `u` and let `marks u a e` be `1` if
ball `e` is in `u` and `0` otherwise.

* `same_bin_NA`: the marks are negatively associated.
* `same_bin_CNA`: they stay so after fixing any of the marks.
* `matching`: given `B_u = k`, the marks increase stochastically with `k`.
* `marks_and_loads_NA`: if the weight of `u` is `a * c ^ k`, the marks together
  with the counts of all other urns are negatively associated.

`SameBinSharp.lean` shows that the condition in the last result is necessary.
-/

namespace IntervalUrns.SameBin

open IntervalUrns FederMihail Finset
open _root_.IntervalUrns.Extensions (marginalMass)

variable {m n : ℕ}

/-- Which balls are in `u`. -/
def marks (u : Fin n) (a : Fin m → Fin n) : Counts m := fun e => if a e = u then 1 else 0

theorem marks_le (u : Fin n) (a : Fin m → Fin n) (e : Fin m) : marks u a e ≤ 1 := by
  unfold marks; split_ifs <;> norm_num

theorem sum_marks (u : Fin n) (a : Fin m → Fin n) :
    ∑ e, (marks u a e : ℝ) = (occupancy a u : ℝ) := by
  unfold marks occupancy
  rw [card_filter]
  push_cast
  rfl

/-- Fix the marks of the balls in `K`. -/
def fixp (p : Fin m → Fin n → ℝ) (u : Fin n) (K : Finset (Fin m)) (x : Fin m → Bool) :
    Fin m → Fin n → ℝ :=
  fun e j => if e ∈ K ∧ decide (j = u) ≠ x e then 0 else p e j

theorem fixp_nonneg {p : Fin m → Fin n → ℝ} (hp : ∀ e j, 0 ≤ p e j) (u K x) :
    ∀ e j, 0 ≤ fixp p u K x e j := by
  intro e j; unfold fixp; split_ifs
  · exact le_rfl
  · exact hp e j

theorem mass_fixp (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ) (u : Fin n) (K : Finset (Fin m))
    (x : Fin m → Bool) (a : Fin m → Fin n) :
    mass (fixp p u K x) w a = if ∀ e ∈ K, decide (a e = u) = x e then mass p w a else 0 := by
  unfold mass
  split_ifs with h
  · congr 1
    refine prod_congr rfl fun e _ => ?_
    unfold fixp
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    exact h2 (h e h1)
  · push Not at h
    obtain ⟨e, he, hne⟩ := h
    rw [prod_eq_zero (mem_univ e) (by unfold fixp; rw [ite_eq_left ⟨he, hne⟩]), zero_mul]

/-- Cut the weight of `v` to one side of a threshold. -/
def cutw (w : Fin n → ℕ → ℝ) (v : Fin n) (c : ℕ) (b : Bool) : Fin n → ℕ → ℝ :=
  setw v (fun k => if decide (c < k) = b then w v k else 0) w

theorem cutw_nonneg {w : Fin n → ℕ → ℝ} (hw : ∀ j k, 0 ≤ w j k) (v c b) :
    ∀ j k, 0 ≤ cutw w v c b j k :=
  setw_nonneg hw v fun k => by split_ifs <;> simp [hw]

theorem cutw_ordered {w : Fin n → ℕ → ℝ} (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (v c b) : ∀ j, Ordered (cutw w v c b j) := by
  refine setw_ordered hw v fun i j hij => ?_
  by_cases h1 : decide (c < i) = b <;> by_cases h2 : decide (c < j + 1) = b
  · have h3 : decide (c < i + 1) = b := by cases b <;> simp at * <;> omega
    have h4 : decide (c < j) = b := by cases b <;> simp at * <;> omega
    simp only [h1, h2, h3, h4, ite_true]
    exact hw v i j hij
  all_goals
    simp only [h1, h2, ite_false, zero_mul, mul_zero]
    refine mul_nonneg ?_ ?_ <;> split_ifs <;> simp [hn]

theorem mass_cutw (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ) (v : Fin n) (c : ℕ) (b : Bool)
    (a : Fin m → Fin n) :
    mass p (cutw w v c b) a = if decide (c < occupancy a v) = b then mass p w a else 0 := by
  have := mass_scale p (w := cutw w v c b) (w' := w) (z := v)
    (fun j hj => by funext k; simp [cutw, setw, hj]) a
    (c := if decide (c < occupancy a v) = b then 1 else 0)
    (by simp [cutw, setw])
  rw [this]; split_ifs <;> simp

/-- The laws of tilted independent balls. -/
def Tilted (μ : (Fin m → Fin n) → ℝ) : Prop :=
  ∃ (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ), (∀ e j, 0 ≤ p e j) ∧ (∀ j k, 0 ≤ w j k) ∧
    (∀ j, Ordered (w j)) ∧ μ = mass p w

theorem thr_sum {s : ℕ} (hs : s ≤ m) :
    ∑ t : Fin m, (if t.val < s then (1 : ℝ) else 0) = s := by
  rw [Fin.sum_univ_eq_sum_range (fun t => if t < s then (1 : ℝ) else 0), ← sum_filter]
  have h : (range m).filter (fun t => t < s) = range s := by
    ext t; simp; omega
  simp [h]

theorem occ_le (a : Fin m → Fin n) (z : Fin n) : occupancy a z ≤ m :=
  Nat.lt_succ_iff.mp (occ_lt a z)

/-- A one-ball mark as a real test. -/
theorem marks_test (u : Fin n) (e : Fin m) :
    (fun a : Fin m → Fin n => (marks u a e : ℝ)) = inU u e := by
  funext a; unfold marks inU; split_ifs <;> simp

/-! ### Marks and the number of balls outside `u` -/

/-- Bits: the marks, and the thresholds `B_u ≤ t`. -/
def bitsA (u : Fin n) (a : Fin m → Fin n) : Fin m ⊕ Fin m → Bool
  | .inl e => decide (a e = u)
  | .inr t => decide (occupancy a u ≤ t.val)

def groupA : Fin m ⊕ Fin m → Option (Fin m)
  | .inl e => some e
  | .inr _ => none

/-- The marks and the number of balls outside `u`. -/
def countA (u : Fin n) : Option (Fin m) → (Fin m → Fin n) → ℕ
  | some e, a => marks u a e
  | none, a => m - occupancy a u

def cutA : Fin m ⊕ Fin m → ℕ
  | .inl _ => 0
  | .inr t => m - 1 - t.val

theorem bit_inl (u : Fin n) (e : Fin m) : bit (bitsA u) (.inl e) = inU u e := by
  funext a; simp [bit, bitsA, inU]

theorem outside_matching {p : Fin m → Fin n → ℝ} (hp : ∀ e j, 0 ≤ p e j)
    {w : Fin n → ℕ → ℝ} (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (f : Fin m) (u : Fin n) (l k : ℕ) (hlk : l ≤ k) :
    below (lev (mass p w) (countA u none) k) (lev (mass p w) (countA u none) l) (inU u f) := by
  by_cases hk : k ≤ m
  · have e1 (s : ℕ) (hs : s ≤ m) : total (lev (mass p w) (countA u none) s) =
        marginalMass p w u (m - s) := by
      unfold total lev marginalMass
      refine sum_congr rfl fun a _ => ?_
      have := occ_le a u
      have : (countA u none a = s) ↔ occupancy a u = m - s := by simp only [countA]; omega
      simp only [this]
    have e2 (s : ℕ) (hs : s ≤ m) : moment (lev (mass p w) (countA u none) s) (inU u f) =
        PsiAt p w f u u (m - s) := by
      unfold moment lev PsiAt inU
      refine sum_congr rfl fun a _ => ?_
      have := occ_le a u
      have : (countA u none a = s) ↔ occupancy a u = m - s := by simp only [countA]; omega
      simp only [this]
      split_ifs <;> simp
    unfold below
    rw [e1 k hk, e1 l (by omega), e2 k hk, e2 l (by omega)]
    have := matching_one_ball hp hn hw f u (show m - k ≤ m - l by omega)
    linarith
  · have : lev (mass p w) (countA u none) k = 0 := by
      funext a
      have h : ¬ countA u none a = k := by simp only [countA]; omega
      simp [lev, h]
    rw [this]; simp [below, total, moment]

theorem familyA (u : Fin n) :
    LevelFamily (bitsA (m := m) u) groupA (countA u) cutA univ univ Tilted where
  thr := by
    rintro (e | t) _ a
    · simp only [bitsA, cutA, groupA, countA, marks]
      by_cases h : a e = u <;> simp [h]
    · simp only [bitsA, cutA, groupA, countA]
      have := occ_le a u
      have := t.isLt
      exact decide_eq_decide.mpr (by omega)
  mem := fun _ _ => mem_univ _
  count := by
    rintro (_ | e) _ a
    · rw [sum_filter, Fintype.sum_sum_type]
      have h := thr_sum (occ_le a u)
      have h1 : ∑ t : Fin m, bit (bitsA u) (.inr t) a =
          ∑ t : Fin m, (1 - if t.val < occupancy a u then (1 : ℝ) else 0) := by
        refine sum_congr rfl fun t _ => ?_
        simp only [bit, bitsA, decide_eq_true_eq]
        by_cases ht : t.val < occupancy a u
        · simp [ht]
        · simp [ht, not_lt.mp ht]
      simp only [groupA, reduceCtorEq, ite_false, sum_const_zero, zero_add, ite_true]
      rw [h1, sum_sub_distrib, h]
      simp only [countA, Nat.cast_sub (occ_le a u)]
      simp
    · rw [sum_filter, Fintype.sum_sum_type]
      simp only [groupA, reduceCtorEq, ite_false, sum_const_zero, add_zero, Option.some.injEq]
      rw [sum_ite_eq' univ e]
      simp only [mem_univ, ite_true, bit_inl, countA]
      exact (congrFun (marks_test u e) a).symm
  rank := by
    refine ⟨m, fun a => ?_⟩
    rw [Fintype.sum_sum_type]
    have h := thr_sum (occ_le a u)
    have h1 : ∑ t : Fin m, bit (bitsA u) (.inr t) a =
        ∑ t : Fin m, (1 - if t.val < occupancy a u then (1 : ℝ) else 0) := by
      refine sum_congr rfl fun t _ => ?_
      simp only [bit, bitsA, decide_eq_true_eq]
      by_cases ht : t.val < occupancy a u
      · simp [ht]
      · simp [ht, not_lt.mp ht]
    rw [h1, sum_sub_distrib, h]
    simp only [bit_inl]
    have h2 := sum_marks u a
    have h3 : ∑ e, inU u e a = ∑ e, (marks u a e : ℝ) :=
      sum_congr rfl fun e _ => (congrFun (marks_test u e) a).symm
    rw [h3, h2]; simp
  nonneg := by
    rintro _ ⟨p, w, hp, hn, _, rfl⟩ a
    exact mass_nonneg hp hn a
  closed := by
    rintro _ ⟨p, w, hp, hn, hw, rfl⟩ (e | t) _ b
    · refine ⟨fixp p u {e} (fun _ => b), w, fixp_nonneg hp u {e} _, hn, hw, ?_⟩
      funext a
      rw [mass_fixp]
      by_cases h : decide (a e = u) = b <;> simp [pin, bitsA, h]
    · refine ⟨p, cutw w u t.val (!b), hp, cutw_nonneg hn _ _ _, cutw_ordered hn hw _ _ _, ?_⟩
      funext a
      rw [mass_cutw]
      simp only [pin, bitsA]
      have : (decide (occupancy a u ≤ t.val) = b) ↔ (decide (t.val < occupancy a u) = !b) := by
        cases b <;> simp
      simp only [this]
  pair := by
    rintro _ ⟨p, w, hp, hn, hw, rfl⟩ (e | t) _ (f | s) _ hne l k hlk
    · have hfe : f ≠ e := fun h => hne (by rw [h])
      rw [bit_inl]
      refine levels_of_negCov (N := countA u (some e)) (fun a => marks_le u a e) ?_ l k hlk
      change negCov (mass p w) (fun a => (marks u a e : ℝ)) (inU u f)
      rw [marks_test]
      exact same_bin_cov_nonpos hp hn hw u hfe
    · refine levels_of_negCov (N := countA u (some e)) (fun a => marks_le u a e) ?_ l k hlk
      change negCov (mass p w) (fun a => (marks u a e : ℝ)) _
      rw [marks_test]
      have H := negCov_of_levels (outside_matching hp hn hw e u) (m - 1 - s.val)
      convert H using 1
      funext a
      have := occ_le a u
      have := s.isLt
      by_cases h : occupancy a u ≤ s.val
      · have h' : m - 1 - s.val < countA u none a := by simp only [countA]; omega
        simp [bit, bitsA, h, h']
      · have h' : ¬ m - 1 - s.val < countA u none a := by simp only [countA]; omega
        simp [bit, bitsA, h, h']
    · rw [bit_inl]
      exact outside_matching hp hn hw f u l k hlk
    · exact absurd rfl hne

/-- **The balls in a fixed urn are negatively associated**, for every nonnegative `p` and all
nonnegative log-concave weights, the weight of `u` included. -/
theorem same_bin_NA {p : Fin m → Fin n → ℝ} (hp : ∀ e j, 0 ≤ p e j)
    {w : Fin n → ℕ → ℝ} (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j)) (u : Fin n)
    {I J : Finset (Fin m)} (hIJ : Disjoint I J) {f g : Counts m → ℝ}
    (hf : localTest I f) (hg : localTest J g) :
    negCov (mass p w) (f ∘ marks u) (g ∘ marks u) := by
  have lift {K : Finset (Fin m)} {h : Counts m → ℝ} (hh : localTest K h) :
      LocalOn (K.map Function.Embedding.some) (fun x => h fun e => x (some e)) :=
    ⟨fun x y hxy => hh.1 fun e => hxy (some e), fun x y hxy => hh.2 _ _ fun e he =>
      hxy _ (mem_map_of_mem _ he)⟩
  exact (familyA u).association ⟨p, w, hp, hn, hw, rfl⟩ (subset_univ _) (subset_univ _)
    ((disjoint_map _).mpr hIJ) (lift hf) (lift hg)

/-- **Conditional negative association**: the marks of the balls in `K` are fixed to `x`. -/
theorem same_bin_CNA {p : Fin m → Fin n → ℝ} (hp : ∀ e j, 0 ≤ p e j)
    {w : Fin n → ℕ → ℝ} (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j)) (u : Fin n)
    (K : Finset (Fin m)) (x : Fin m → Bool)
    {I J : Finset (Fin m)} (hIJ : Disjoint I J) {f g : Counts m → ℝ}
    (hf : localTest I f) (hg : localTest J g) :
    negCov (fun a => if ∀ e ∈ K, decide (a e = u) = x e then mass p w a else 0)
      (f ∘ marks u) (g ∘ marks u) := by
  have := same_bin_NA (fixp_nonneg hp u K x) hn hw u hIJ hf hg
  rwa [show mass (fixp p u K x) w = _ from funext (mass_fixp p w u K x)] at this

/-- **Normalized matching.** The set of balls in `u` increases stochastically with their
number: for `l ≤ k` and nondecreasing `f`,
`E[f; B_u = l] P(B_u = k) ≤ E[f; B_u = k] P(B_u = l)`. -/
theorem matching {p : Fin m → Fin n → ℝ} (hp : ∀ e j, 0 ≤ p e j)
    {w : Fin n → ℕ → ℝ} (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j)) (u : Fin n)
    {l k : ℕ} (hlk : l ≤ k) {f : Counts m → ℝ} (hf : Monotone f) :
    (∑ a, if occupancy a u = l then mass p w a * f (marks u a) else 0) *
        (∑ a, if occupancy a u = k then mass p w a else 0) ≤
      (∑ a, if occupancy a u = k then mass p w a * f (marks u a) else 0) *
        (∑ a, if occupancy a u = l then mass p w a else 0) := by
  rcases hlk.eq_or_lt with rfl | hlt
  · exact le_rfl
  by_cases hk : k ≤ m
  · have H := (familyA (m := m) u).slices (μ := mass p w) ⟨p, w, hp, hn, hw, rfl⟩
      (i := .inr ⟨0, by omega⟩) (mem_univ _) (l := m - k) (k := m - l) (by omega)
      (f ∘ marks u) (by
        intro x y _ _ h
        refine hf fun e => ?_
        exact (familyA (m := m) u).count_le (g := some e) (mem_univ _) (x := x) (y := y)
          fun j _ hj => h j (mem_filter.mpr ⟨mem_univ _, by rw [hj]; simp [groupA]⟩))
    have q (s : ℕ) (hs : s ≤ m) (a : Fin m → Fin n) :
        (countA u none a = m - s) ↔ occupancy a u = s := by
      have := occ_le a u
      simp only [countA]; omega
    have e1 (s : ℕ) (hs : s ≤ m) : total (lev (mass p w) (countA u none) (m - s)) =
        ∑ a, if occupancy a u = s then mass p w a else 0 := by
      unfold total lev; simp only [q s hs]
    have e2 (s : ℕ) (hs : s ≤ m) : moment (lev (mass p w) (countA u none) (m - s)) (f ∘ marks u) =
        ∑ a, if occupancy a u = s then mass p w a * f (marks u a) else 0 := by
      unfold moment lev; simp only [q s hs]
      exact sum_congr rfl fun a _ => by split_ifs <;> simp
    unfold below at H
    simp only [groupA] at H
    rw [e1 k hk, e1 l (by omega), e2 k hk, e2 l (by omega)] at H
    linarith
  · have z (F : (Fin m → Fin n) → ℝ) : (∑ a, if occupancy a u = k then F a else 0) = 0 :=
      sum_eq_zero fun a _ => by
        have := occ_le a u
        rw [ite_eq_right (by omega)]
    rw [z, z]; simp

/-! ### Marks together with the counts of the other urns -/

/-- With no weight on `u`, a mark orders the count of another urn. -/
theorem load_matching {p : Fin m → Fin n → ℝ} (hp : ∀ e j, 0 ≤ p e j)
    {w : Fin n → ℕ → ℝ} (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    {u v : Fin n} (hvu : v ≠ u) (hu : ∀ k, w u k = 1) (e : Fin m) {l k : ℕ} (hlk : l ≤ k) :
    PsiAt p w e u v k * marginalMass p w v l ≤ PsiAt p w e u v l * marginalMass p w v k := by
  cases m with
  | zero => exact e.elim0
  | succ m =>
    have hs : shift u w = w := by
      funext j k; unfold shift; split_ifs with h
      · rw [h, hu, hu]
      · rfl
    set q := drop e p with hq
    have hqn : ∀ e j, 0 ≤ q e j := fun _ _ => hp ..
    have mn (w' : Fin n → ℕ → ℝ) (h : ∀ j k, 0 ≤ w' j k) (t) : 0 ≤ marginalMass q w' v t :=
      sum_nonneg fun a _ => by
        have := mass_nonneg hqn h a
        split_ifs <;> simp [this]
    rw [psiAt_split_self, psiAt_split_self, marg_split p w e, marg_split p w e,
      extra_ne _ _ hvu, extra_ne _ _ hvu, hs, mul_sum, mul_sum]
    refine sum_le_sum fun z _ => ?_
    have key : marginalMass q w v k * extra q w v z l ≤
        marginalMass q w v l * extra q w v z k := by
      by_cases hz : z = v
      · subst hz
        cases l with
        | zero =>
          rw [extra_zero, mul_zero]
          refine mul_nonneg (mn w hn _) (sum_nonneg fun a _ => ?_)
          have := mass_nonneg hqn (shift_nonneg hn z) a
          split_ifs <;> simp [this]
        | succ l =>
          obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have hlk' : l ≤ k := by omega
          set O := setw z (fun _ => 1) w with hO
          have e1 (s) : marginalMass q w z s = w z s * marginalMass q O z s :=
            marg_scale q (fun j hj => by funext k; simp [hO, setw, hj]) (by simp [hO, setw])
          have e2 (s) : marginalMass q (shift z w) z s = w z (s + 1) * marginalMass q O z s :=
            marg_scale q (fun j hj => by funext k; simp [shift, hO, setw, hj])
              (by simp [shift, hO, setw])
          rw [extra_succ, extra_succ, e1, e1, e2, e2]
          have on := setw_nonneg hn z (g := fun _ => 1) fun _ => zero_le_one
          have U := Extensions.marginal_poiss_ulc q hqn O on
            (setw_ordered hw z one_ordered) z l k hlk'
          simp only [Nat.factorial_succ] at U
          push_cast at U
          have fl : (0 : ℝ) < l.factorial := by exact_mod_cast l.factorial_pos
          have fk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
          have U' : ((k : ℝ) + 1) * (marginalMass q O z l * marginalMass q O z (k + 1)) ≤
              ((l : ℝ) + 1) * (marginalMass q O z (l + 1) * marginalMass q O z k) := by
            refine le_of_mul_le_mul_left ?_ (mul_pos fl fk)
            linarith
          have hc : ((l : ℝ) + 1) ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ hlk'
          have U2 : marginalMass q O z l * marginalMass q O z (k + 1) ≤
              marginalMass q O z (l + 1) * marginalMass q O z k := by
            refine le_of_mul_le_mul_left (U'.trans (mul_le_mul_of_nonneg_right hc
              (mul_nonneg (mn O on _) (mn O on _)))) (by positivity)
          have := mul_le_mul_of_nonneg_left U2 (mul_nonneg (hn z (l + 1)) (hn z (k + 1)))
          linarith
      · by_cases hzu : z = u
        · subst hzu
          rw [extra_ne _ _ hvu, extra_ne _ _ hvu, hs]
          exact le_of_eq (mul_comm _ _)
        · have hvz : v ≠ z := Ne.symm hz
          rw [extra_ne _ _ hvz, extra_ne _ _ hvz]
          have := shift_ratio hqn hn hw (u := z) (z := v) hz hlk
          linarith
    have := mul_le_mul_of_nonneg_left key (mul_nonneg (hp e u) (hp e z))
    linarith

def bitsB (u : Fin n) (a : Fin m → Fin n) : Fin m ⊕ CountBit m n → Bool
  | .inl e => decide (a e = u)
  | .inr i => reaches a i

def groupB : Fin m ⊕ CountBit m n → Fin m ⊕ Fin n
  | .inl e => .inl e
  | .inr i => .inr i.1

/-- The marks of `u` and all counts. -/
def countB (u : Fin n) (g : Fin m ⊕ Fin n) (a : Fin m → Fin n) : ℕ :=
  Sum.elim (marks u a) (occupancy a) g

def cutB : Fin m ⊕ CountBit m n → ℕ
  | .inl _ => 0
  | .inr i => i.2.val

/-- Tilted laws with no weight on `u`. -/
def TiltedOff (u : Fin n) (μ : (Fin m → Fin n) → ℝ) : Prop :=
  ∃ (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ), (∀ e j, 0 ≤ p e j) ∧ (∀ j k, 0 ≤ w j k) ∧
    (∀ j, Ordered (w j)) ∧ (∀ k, w u k = 1) ∧ μ = mass p w

theorem bitB_inl (u : Fin n) (e : Fin m) : bit (bitsB u) (.inl e) = inU u e := by
  funext a; simp [bit, bitsB, inU]

theorem bitB_sum (u v : Fin n) (a : Fin m → Fin n) :
    ∑ t, bit (bitsB u) (.inr (v, t)) a = (occupancy a v : ℝ) := by
  rw [← thr_sum (occ_le a v)]
  exact sum_congr rfl fun t _ => by simp [bit, bitsB, reaches]

theorem load_levels {p : Fin m → Fin n → ℝ} (hp : ∀ e j, 0 ≤ p e j)
    {w : Fin n → ℕ → ℝ} (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    {u v : Fin n} (hvu : v ≠ u) (hu : ∀ k, w u k = 1) (e : Fin m) (l k : ℕ) (hlk : l ≤ k) :
    below (lev (mass p w) (countB u (.inr v)) k) (lev (mass p w) (countB u (.inr v)) l)
      (inU u e) := by
  have e1 (s) : total (lev (mass p w) (countB u (.inr v)) s) = marginalMass p w v s := rfl
  have e2 (s) : moment (lev (mass p w) (countB u (.inr v)) s) (inU u e) = PsiAt p w e u v s := by
    unfold moment lev PsiAt inU countB
    refine sum_congr rfl fun a _ => ?_
    by_cases h1 : occupancy a v = s <;> by_cases h2 : a e = u <;> simp [h1, h2]
  unfold below
  rw [e1, e1, e2, e2]
  have := load_matching hp hn hw hvu hu e hlk
  linarith

theorem familyB (u : Fin n) :
    LevelFamily (bitsB (m := m) u) groupB (countB u) cutB
      (univ.filter fun i => groupB i ≠ .inr u) (univ.filter fun g => g ≠ .inr u)
      (TiltedOff u) where
  thr := by
    rintro (e | i) _ a
    · simp only [bitsB, cutB, groupB, countB, marks, Sum.elim_inl]
      by_cases h : a e = u <;> simp [h]
    · rfl
  mem := fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  count := by
    rintro (e | v) hg a
    · rw [filter_filter, sum_filter, Fintype.sum_sum_type]
      simp only [groupB, reduceCtorEq, ne_eq, not_false_eq_true, true_and, and_false, ite_false,
        sum_const_zero, add_zero, Sum.inl.injEq]
      rw [sum_ite_eq' univ e]
      simp only [mem_univ, ite_true, bitB_inl, countB, Sum.elim_inl]
      exact (congrFun (marks_test u e) a).symm
    · have hv : v ≠ u := fun h => (mem_filter.mp hg).2 (by rw [h])
      rw [filter_filter, sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [groupB, reduceCtorEq, and_false, ite_false, sum_const_zero, zero_add]
      rw [sum_eq_single v]
      · simp only [ne_eq, Sum.inr.injEq, hv, not_false_eq_true, and_self, ite_true, countB,
          Sum.elim_inr]
        exact bitB_sum u v a
      · intro z _ hz; simp [hz]
      · simp
  rank := by
    refine ⟨m, fun a => ?_⟩
    rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h1 : ∑ e : Fin m, (if groupB (n := n) (m := m) (.inl e) ≠ .inr u
        then bit (bitsB u) (.inl e) a else 0) = (occupancy a u : ℝ) := by
      rw [← sum_marks]
      refine sum_congr rfl fun e _ => ?_
      simp only [groupB, ne_eq, reduceCtorEq, not_false_eq_true, ite_true, bitB_inl]
      exact (congrFun (marks_test u e) a).symm
    have h2 : ∑ v : Fin n, ∑ t : Fin m, (if groupB (n := n) (m := m) (.inr (v, t)) ≠ .inr u
        then bit (bitsB u) (.inr (v, t)) a else 0) =
        ∑ v ∈ univ.erase u, (occupancy a v : ℝ) := by
      rw [← add_sum_erase univ _ (mem_univ u)]
      simp only [groupB, ne_eq, not_true_eq_false, ite_false, sum_const_zero, zero_add]
      refine sum_congr rfl fun v hv => ?_
      have hv := ne_of_mem_erase hv
      simp only [Sum.inr.injEq, hv, not_false_eq_true, ite_true]
      exact bitB_sum u v a
    rw [h1, h2, add_sum_erase univ (fun v => (occupancy a v : ℝ)) (mem_univ u)]
    exact_mod_cast total_occupancy a
  nonneg := by
    rintro _ ⟨p, w, hp, hn, _, _, rfl⟩ a
    exact mass_nonneg hp hn a
  closed := by
    rintro _ ⟨p, w, hp, hn, hw, hu, rfl⟩ (e | ⟨v, t⟩) hi b
    · refine ⟨fixp p u {e} (fun _ => b), w, fixp_nonneg hp u {e} _, hn, hw, hu, ?_⟩
      funext a
      rw [mass_fixp]
      by_cases h : decide (a e = u) = b <;> simp [pin, bitsB, h]
    · have hv : v ≠ u := fun h => (mem_filter.mp hi).2 (by rw [h]; rfl)
      refine ⟨p, cutw w v t.val b, hp, cutw_nonneg hn _ _ _, cutw_ordered hn hw _ _ _, ?_, ?_⟩
      · intro k; simp [cutw, setw, hv.symm, hu]
      · funext a
        rw [mass_cutw]; rfl
  pair := by
    rintro _ ⟨p, w, hp, hn, hw, hu, rfl⟩ (e | ⟨v, t⟩) hi (f | ⟨v', s⟩) hj hne l k hlk
    · have hfe : f ≠ e := fun h => hne (by rw [h])
      rw [bitB_inl]
      refine levels_of_negCov (N := countB u (.inl e)) (fun a => marks_le u a e) ?_ l k hlk
      change negCov (mass p w) (fun a => (marks u a e : ℝ)) (inU u f)
      rw [marks_test]
      exact same_bin_cov_nonpos hp hn hw u hfe
    · have hv : v' ≠ u := fun h => (mem_filter.mp hj).2 (by rw [h]; rfl)
      refine levels_of_negCov (N := countB u (.inl e)) (fun a => marks_le u a e) ?_ l k hlk
      change negCov (mass p w) (fun a => (marks u a e : ℝ)) _
      rw [marks_test]
      have H := negCov_of_levels (load_levels hp hn hw hv hu e) s.val
      convert H using 1
      funext a
      by_cases h : s.val < occupancy a v' <;> simp [bit, bitsB, reaches, countB, h]
    · have hv : v ≠ u := fun h => (mem_filter.mp hi).2 (by rw [h]; rfl)
      rw [bitB_inl]
      exact load_levels hp hn hw hv hu f l k hlk
    · have hvv : v' ≠ v := fun h => hne (by rw [h]; rfl)
      have H := PaperStatements.tilted_slice_compare p hp w hn hw v {v'}
        (by simpa using hvv.symm) (fun c => if s.val < c v' then (1 : ℝ) else 0)
        ⟨fun x y hxy => by
          have : x v' ≤ y v' := hxy v'
          dsimp only
          split_ifs <;> first | omega | norm_num,
        fun x y hxy => by simp only [hxy v' (mem_singleton_self v')]⟩ hlk
      have e2 (r) : moment (lev (mass p w) (countB u (.inr v)) r)
          (bit (bitsB u) (.inr (v', s))) = ∑ a, if occupancy a v = r then
            mass p w a * (if s.val < occupancy a v' then (1 : ℝ) else 0) else 0 := by
        unfold moment lev countB
        refine sum_congr rfl fun a _ => ?_
        by_cases h1 : occupancy a v = r <;> by_cases h2 : s.val < occupancy a v' <;>
          simp [bit, bitsB, reaches, h1, h2]
      unfold below
      simp only [groupB]
      rw [e2, e2]
      exact H

/-- The marks of `u` and the other counts, when `u` has no weight. -/
theorem marks_and_loads_NA_one {p : Fin m → Fin n → ℝ} (hp : ∀ e j, 0 ≤ p e j)
    {w : Fin n → ℕ → ℝ} (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j)) (u : Fin n)
    (hu : ∀ k, w u k = 1) {I J : Finset (Fin m ⊕ Fin n)} (hI : .inr u ∉ I) (hJ : .inr u ∉ J)
    (hIJ : Disjoint I J) {f g : (Fin m ⊕ Fin n → ℕ) → ℝ} (hf : LocalOn I f) (hg : LocalOn J g) :
    negCov (mass p w) (fun a => f (Sum.elim (marks u a) (occupancy a)))
      (fun a => g (Sum.elim (marks u a) (occupancy a))) :=
  (familyB u).association ⟨p, w, hp, hn, hw, hu, rfl⟩
    (fun _ hx => mem_filter.mpr ⟨mem_univ _, fun h => hI (h ▸ hx)⟩)
    (fun _ hx => mem_filter.mpr ⟨mem_univ _, fun h => hJ (h ▸ hx)⟩) hIJ hf hg

theorem mass_geometric (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ) (u : Fin n) {α c : ℝ}
    (hu : ∀ k, w u k = α * c ^ k) (a : Fin m → Fin n) :
    mass p w a = α * mass (fun e j => if j = u then c * p e j else p e j)
      (setw u (fun _ => 1) w) a := by
  have h1 := mass_scale p (w := w) (w' := setw u (fun _ => 1) w) (z := u)
    (fun j hj => by funext k; simp [setw, hj]) a (c := α * c ^ occupancy a u)
    (by simp [setw, hu])
  have h2 : ∏ e, (if a e = u then c * p e (a e) else p e (a e)) =
      c ^ occupancy a u * ∏ e, p e (a e) := by
    have : ∀ e, (if a e = u then c * p e (a e) else p e (a e)) =
        (if a e = u then c else 1) * p e (a e) := fun e => by split_ifs <;> simp
    simp_rw [this]
    rw [prod_mul_distrib, prod_ite, prod_const, prod_const_one, mul_one]
    rfl
  rw [h1]
  unfold mass
  rw [h2]; ring

/-- **Marks and loads together.** If the weight of `u` is `α * c ^ k`, the marks of `u` and the
counts of all other urns are jointly negatively associated. -/
theorem marks_and_loads_NA {p : Fin m → Fin n → ℝ} (hp : ∀ e j, 0 ≤ p e j)
    {w : Fin n → ℕ → ℝ} (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j)) (u : Fin n)
    {α c : ℝ} (hc : 0 ≤ c) (hu : ∀ k, w u k = α * c ^ k)
    {I J : Finset (Fin m ⊕ Fin n)} (hI : .inr u ∉ I) (hJ : .inr u ∉ J)
    (hIJ : Disjoint I J) {f g : (Fin m ⊕ Fin n → ℕ) → ℝ} (hf : LocalOn I f) (hg : LocalOn J g) :
    negCov (mass p w) (fun a => f (Sum.elim (marks u a) (occupancy a)))
      (fun a => g (Sum.elim (marks u a) (occupancy a))) := by
  have H := marks_and_loads_NA_one
    (p := fun e j => if j = u then c * p e j else p e j)
    (fun e j => by split_ifs <;> simp [hp, hc, mul_nonneg])
    (setw_nonneg hn u fun _ => zero_le_one) (setw_ordered hw u one_ordered) u
    (fun k => by simp [setw]) hI hJ hIJ hf hg
  unfold negCov at H ⊢
  simp_rw [mass_geometric p w u hu, mul_assoc, ← mul_sum]
  have := mul_le_mul_of_nonneg_left H (mul_self_nonneg α)
  linarith

end IntervalUrns.SameBin
