module

public import research.IntervalUrns.CapacityLead
public import research.IntervalUrns.CapacityConcentration
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# Rounding with maximum entropy (Theorem `thm:round` of the interval-urn paper)

Let `x` be a fractional assignment of `m` balls to `n` bins: a nonnegative matrix with row
sums one and column sums in `[l_j, u_j]`, with `l_j ∈ ℕ` and `u_j ∈ ℕ ∪ {∞}`. Among the
laws of random assignments with marginals `x` and all loads in `[l_j, u_j]` there is
exactly one of maximum entropy (`rounding_existsUnique`). It is `μ_w / |μ_w|` for a
nonnegative matrix `p` and indicators `w_j` of intervals (`rounding_product_form`), so its
loads are CNA (`rounding_CNA`) and Lipschitz functions of them are concentrated
(`rounding_concentration`).

Feasibility is derived from Birkhoff's theorem, by splitting bins into slots and adding
dummy balls. Instead of the smallest face containing `x`, every admissible assignment `a`
is charged directly, by rounding `(x - ε 1_a) / (1 - ε)` for a small `ε > 0`.
-/

namespace IntervalUrns.Capacity

open IntervalUrns

/-- `x` is a fractional assignment with column sums in `[l_j, u_j]`. -/
structure IsFractional {m n : ℕ} (x : Fin m → Fin n → ℝ) (l : Fin n → ℕ) (u : Fin n → ℕ∞) :
    Prop where
  nonneg : ∀ e j, 0 ≤ x e j
  row : ∀ e, ∑ j, x e j = 1
  lower : ∀ j, (l j : ℝ) ≤ ∑ e, x e j
  /-- The column sum is at most `u j`; there is no condition if `u j = ∞`. -/
  upper : ∀ j, ∀ c : ℕ, u j ≤ c → ∑ e, x e j ≤ c

/-- `P` is the law of a random assignment with marginals `x` and loads in `[l_j, u_j]`. -/
structure IsRounding {m n : ℕ} (x : Fin m → Fin n → ℝ) (l : Fin n → ℕ) (u : Fin n → ℕ∞)
    (P : (Fin m → Fin n) → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ P a
  total : ∑ a, P a = 1
  marginal : ∀ e j, ∑ a, (if a e = j then P a else 0) = x e j
  within : ∀ a, P a ≠ 0 → a ∈ withinCapacities l u

/-- Shannon entropy, `-∑ P(a) log P(a)`. -/
noncomputable def entropy {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) : ℝ := ∑ a, Real.negMulLog (P a)

/-- `P` has maximum entropy among the laws with marginals `x` and loads in `[l_j, u_j]`. -/
def IsMaxEntropy {m n : ℕ} (x : Fin m → Fin n → ℝ) (l : Fin n → ℕ) (u : Fin n → ℕ∞)
    (P : (Fin m → Fin n) → ℝ) : Prop :=
  IsRounding x l u P ∧ ∀ Q, IsRounding x l u Q → entropy Q ≤ entropy P

/-! ### Feasibility -/

theorem sum_fill (l c : ℕ) (h : l ≤ c) (q : ℝ) :
    ∑ t : Fin c, (if (t : ℕ) < l then (1 : ℝ) else q) = l + (c - l) * q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < l then (1 : ℝ) else q) (l + d),
    Finset.sum_range_add,
    Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.mp hk),
    Finset.sum_congr (s₁ := Finset.range d) rfl fun k _ => ite_eq_right (by omega)]
  simp

/-- **Feasibility.** With integer bounds, every fractional assignment is the matrix of
marginals of a law on assignments within the bounds. -/
theorem exists_rounding_nat {m n : ℕ} (x : Fin m → Fin n → ℝ) (l c : Fin n → ℕ)
    (hx : ∀ e j, 0 ≤ x e j) (hrow : ∀ e, ∑ j, x e j = 1)
    (hl : ∀ j, (l j : ℝ) ≤ ∑ e, x e j) (hc : ∀ j, ∑ e, x e j ≤ c j) :
    ∃ P, IsRounding x l (fun j => (c j : ℕ∞)) P := by
  classical
  set s : Fin n → ℝ := fun j => ∑ e, x e j with hs
  have hlc (j : Fin n) : l j ≤ c j := by exact_mod_cast (hl j).trans (hc j)
  let T := Σ j : Fin n, Fin (c j)
  let q : Fin n → ℝ := fun j => (s j - l j) / (c j - l j)
  let C : T → ℝ := fun t => if (t.2 : ℕ) < l t.1 then 1 else q t.1
  have q0 (j : Fin n) : 0 ≤ q j :=
    div_nonneg (sub_nonneg.mpr (hl j)) (sub_nonneg.mpr (by exact_mod_cast hlc j))
  have q1 (j : Fin n) : q j ≤ 1 :=
    div_le_one_of_le₀ (sub_le_sub_right (hc j) _) (sub_nonneg.mpr (by exact_mod_cast hlc j))
  have C0 (t : T) : 0 ≤ C t := by
    change 0 ≤ if (t.2 : ℕ) < l t.1 then 1 else q t.1
    split_ifs
    · exact zero_le_one
    · exact q0 _
  have C1 (t : T) : C t ≤ 1 := by
    change (if (t.2 : ℕ) < l t.1 then 1 else q t.1) ≤ 1
    split_ifs
    · exact le_rfl
    · exact q1 _
  have sumC (j : Fin n) : ∑ t : Fin (c j), C ⟨j, t⟩ = s j := by
    refine (sum_fill (l j) (c j) (hlc j) (q j)).trans ?_
    rcases eq_or_ne (c j : ℝ) (l j) with h | h
    · have h1 := hl j
      have h2 := hc j
      rw [h] at h2 ⊢
      simp only [sub_self, zero_mul, add_zero]
      exact le_antisymm h1 h2
    · rw [mul_div_cancel₀ _ (sub_ne_zero.mpr h)]
      ring
  have totalC : ∑ t : T, C t = m := by
    rw [Fintype.sum_sigma, Finset.sum_congr rfl fun j _ => sumC j, hs, Finset.sum_comm,
      Finset.sum_congr rfl fun e _ => hrow e]
    simp
  have hmN : m ≤ Fintype.card T := by
    have : (m : ℝ) ≤ Fintype.card T := by
      rw [← totalC]
      exact (Finset.sum_le_sum fun t _ => C1 t).trans_eq (by simp)
    exact_mod_cast this
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hmN
  have sumD : ∑ t : T, (1 - C t) = k := by
    rw [Finset.sum_sub_distrib, totalC]
    simp [hk]
  let e : Fin m ⊕ Fin k ≃ T := Fintype.equivOfCardEq (by simp [hk])
  let Y : Fin m ⊕ Fin k → T → ℝ :=
    Sum.elim (fun b t => x b t.1 * (C t / s t.1)) (fun _ t => (1 - C t) / k)
  have s0 (j : Fin n) : 0 ≤ s j := Finset.sum_nonneg fun e _ => hx e j
  have xz (b : Fin m) (j : Fin n) (h : s j = 0) : x b j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun e _ => hx e j).mp h b (Finset.mem_univ b)
  have xcancel (b : Fin m) (j : Fin n) : ∑ t : Fin (c j), x b j * (C ⟨j, t⟩ / s j) = x b j := by
    rw [← Finset.mul_sum, ← Finset.sum_div, sumC]
    by_cases h : s j = 0
    · simp [xz b j h]
    · rw [div_self h, mul_one]
  have Y0 (z : Fin m ⊕ Fin k) (t : T) : 0 ≤ Y z t := by
    rcases z with b | d
    · exact mul_nonneg (hx _ _) (div_nonneg (C0 t) (s0 _))
    · exact div_nonneg (sub_nonneg.mpr (C1 t)) (Nat.cast_nonneg k)
  have Yrow (z : Fin m ⊕ Fin k) : ∑ t, Y z t = 1 := by
    rcases z with b | d
    · change ∑ t : T, x b t.1 * (C t / s t.1) = 1
      rw [Fintype.sum_sigma, Finset.sum_congr rfl fun j _ => xcancel b j, hrow b]
    · change ∑ t : T, (1 - C t) / k = 1
      have : (k : ℝ) ≠ 0 := by
        have := d.pos
        exact_mod_cast this.ne'
      rw [← Finset.sum_div, sumD, div_self this]
  have Ycol (t : T) : ∑ z, Y z t = 1 := by
    rw [Fintype.sum_sum_type]
    change ∑ b, x b t.1 * (C t / s t.1) + ∑ _d : Fin k, (1 - C t) / k = 1
    have h1 : ∑ b, x b t.1 * (C t / s t.1) = C t := by
      rw [← Finset.sum_mul]
      change s t.1 * (C t / s t.1) = C t
      by_cases h : s t.1 = 0
      · have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => C0 ⟨t.1, i⟩).mp
          ((sumC t.1).trans h) t.2 (Finset.mem_univ _)
        rw [h, zero_mul]
        exact this.symm
      · rw [mul_div_cancel₀ _ h]
    have h2 : ∑ _d : Fin k, (1 - C t) / k = 1 - C t := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      by_cases h : (k : ℝ) = 0
      · have := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => sub_nonneg.mpr (C1 t)).mp
          (sumD.trans h) t (Finset.mem_univ _)
        rw [this, zero_div, mul_zero]
      · rw [mul_div_cancel₀ _ h]
    rw [h1, h2]
    ring
  let A : Matrix T T ℝ := fun r t => Y (e.symm r) t
  have hA : A ∈ doublyStochastic ℝ T := mem_doublyStochastic_iff_sum.mpr
    ⟨fun r t => Y0 _ t, fun r => Yrow _, fun t =>
      (Equiv.sum_comp e.symm fun z => Y z t).trans (Ycol t)⟩
  obtain ⟨ω, ω0, ω1, ωA⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hA
  have hω (z : Fin m ⊕ Fin k) (t : T) : ∑ σ, ω σ * (if σ (e z) = t then 1 else 0) = Y z t := by
    have := congrFun (congrFun ωA (e z)) t
    simp only [Matrix.sum_apply, Matrix.smul_apply, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
      smul_eq_mul, A, Equiv.symm_apply_apply] at this
    exact this
  let asg : Equiv.Perm T → Fin m → Fin n := fun σ b => (σ (e (.inl b))).1
  let P : (Fin m → Fin n) → ℝ := fun a => ∑ σ, if asg σ = a then ω σ else 0
  have push (G : (Fin m → Fin n) → ℝ) : ∑ a, P a * G a = ∑ σ, ω σ * G (asg σ) := by
    simp only [P, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine ⟨P, ⟨fun a => Finset.sum_nonneg fun σ _ => ?_, ?_, fun b j => ?_, fun a ha => ?_⟩⟩
  · split_ifs
    · exact ω0 σ
    · exact le_rfl
  · have := push fun _ => 1
    simp only [mul_one] at this
    rw [this, ω1]
  · have h := push fun a => if a b = j then 1 else 0
    simp only [mul_ite, mul_one, mul_zero] at h
    rw [h]
    have split (z : T) : (if z.1 = j then (1 : ℝ) else 0) =
        ∑ t : Fin (c j), if z = ⟨j, t⟩ then 1 else 0 := by
      obtain ⟨i, r⟩ := z
      by_cases hi : i = j
      · subst hi
        rw [ite_eq_left rfl, Finset.sum_eq_single r]
        · rw [ite_eq_left rfl]
        · exact fun t _ ht => ite_eq_right fun h : (⟨i, r⟩ : T) = ⟨i, t⟩ => ht (eq_of_heq (Sigma.mk.inj h).2).symm
        · exact fun h => absurd (Finset.mem_univ r) h
      · rw [ite_eq_right hi]
        exact (Finset.sum_eq_zero fun t _ =>
          ite_eq_right fun h => hi (congrArg Sigma.fst h)).symm
    calc ∑ σ, (if asg σ b = j then ω σ else 0)
        = ∑ σ, ∑ t : Fin (c j), ω σ * (if σ (e (.inl b)) = ⟨j, t⟩ then 1 else 0) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [← Finset.mul_sum, ← split]
          simp [asg]
      _ = ∑ t : Fin (c j), Y (.inl b) ⟨j, t⟩ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ => hω _ _
      _ = x b j := xcancel b j
  · obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    have hσa : asg σ = a := by
      by_contra h; exact hσ (ite_eq_right h)
    rw [ite_eq_left hσa] at hσ
    have inj {b b' : Fin m} (h : σ (e (.inl b)) = σ (e (.inl b'))) : b = b' :=
      Sum.inl_injective (e.injective (σ.injective h))
    intro j
    constructor
    · have ex (t : Fin (l j)) : ∃ b, σ (e (.inl b)) = ⟨j, Fin.castLE (hlc j) t⟩ := by
        obtain ⟨z, hz⟩ : ∃ z, σ (e z) = ⟨j, Fin.castLE (hlc j) t⟩ :=
          ⟨e.symm (σ.symm ⟨j, Fin.castLE (hlc j) t⟩), by simp⟩
        rcases z with b | d
        · exact ⟨b, hz⟩
        · exfalso
          have h0 : Y (.inr d) ⟨j, Fin.castLE (hlc j) t⟩ = 0 := by
            change (1 - C ⟨j, Fin.castLE (hlc j) t⟩) / k = 0
            have : C ⟨j, Fin.castLE (hlc j) t⟩ = 1 := ite_eq_left (by simp)
            rw [this, sub_self, zero_div]
          rw [← hω] at h0
          have := (Finset.sum_eq_zero_iff_of_nonneg fun τ _ =>
            mul_nonneg (ω0 τ) (by split_ifs <;> norm_num)).mp h0 σ (Finset.mem_univ σ)
          rw [ite_eq_left hz, mul_one] at this
          exact hσ this
      choose g hg using ex
      have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (l j))))
        (t := Finset.univ.filter fun b => a b = j) g
        (fun t _ => by
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
          rw [← hσa]
          exact congrArg Sigma.fst (hg t))
        (fun t _ t' _ h => by
          have : (⟨j, Fin.castLE (hlc j) t⟩ : T) = ⟨j, Fin.castLE (hlc j) t'⟩ := by
            rw [← hg t, ← hg t', h]
          have := eq_of_heq (Sigma.mk.inj this).2
          exact Fin.castLE_injective _ this)
      simpa [occupancy] using this
    · refine enat_cast_le.mpr ?_
      have := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun b => a b = j)
        (t := (Finset.univ : Finset (Fin (c j))).image fun t => (⟨j, t⟩ : T))
        (fun b => σ (e (.inl b)))
        (fun b hb => by
          have hb' : (σ (e (.inl b))).1 = j := by
            have : a b = j := by simpa using hb
            rw [← hσa] at this
            exact this
          simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
          generalize σ (e (.inl b)) = z at hb' ⊢
          obtain ⟨i, r⟩ := z
          obtain rfl : i = j := hb'
          exact ⟨r, rfl⟩)
        (fun b _ b' _ h => inj h)
      refine this.trans (Finset.card_image_le.trans ?_)
      simp

/-! ### The support -/

section Support

variable {m n : ℕ} {x : Fin m → Fin n → ℝ} {l c : Fin n → ℕ}

/-- The assignments charged by the maximum entropy law (the set `Σ` of the paper). -/
def Charged (x : Fin m → Fin n → ℝ) (l c : Fin n → ℕ) (a : Fin m → Fin n) : Prop :=
  (∀ e, 0 < x e (a e)) ∧ ∀ j, (l j ≤ occupancy a j ∧ occupancy a j ≤ c j) ∧
    (∑ e, x e j = l j → occupancy a j = l j) ∧ (∑ e, x e j = c j → occupancy a j = c j)

theorem occupancy_cast (a : Fin m → Fin n) (j : Fin n) :
    (occupancy a j : ℝ) = ∑ e, if a e = j then 1 else 0 := by
  unfold occupancy
  rw [Finset.card_filter]
  push_cast
  rfl

/-- The mean load of a bin is the column sum. -/
theorem IsRounding.mean_load {u : Fin n → ℕ∞} {P : (Fin m → Fin n) → ℝ}
    (hP : IsRounding x l u P) (j : Fin n) : ∑ a, P a * occupancy a j = ∑ e, x e j := by
  simp only [occupancy_cast, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => hP.marginal e j

/-- Every feasible law is supported on the charged assignments. -/
theorem IsRounding.charged {P : (Fin m → Fin n) → ℝ}
    (hP : IsRounding x l (fun j => (c j : ℕ∞)) P) (a : Fin m → Fin n) (ha : P a ≠ 0) :
    Charged x l c a := by
  have pos : 0 < P a := lt_of_le_of_ne (hP.nonneg a) ha.symm
  have hin (b : Fin m → Fin n) (hb : P b ≠ 0) (j : Fin n) :
      l j ≤ occupancy b j ∧ occupancy b j ≤ c j :=
    ⟨(hP.within b hb j).1, enat_cast_le.mp (hP.within b hb j).2⟩
  refine ⟨fun e => ?_, fun j => ⟨hin a ha j, fun h => ?_, fun h => ?_⟩⟩
  · rw [← hP.marginal e (a e)]
    refine Finset.sum_pos' (fun b _ => ?_) ⟨a, Finset.mem_univ a, by simpa using pos⟩
    split_ifs
    · exact hP.nonneg b
    · exact le_rfl
  · have h0 : ∑ b, P b * ((occupancy b j : ℝ) - l j) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP.mean_load, hP.total, h]
      ring
    have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => by
      by_cases hb : P b = 0
      · simp [hb]
      · exact mul_nonneg (hP.nonneg b) (sub_nonneg.mpr (by exact_mod_cast (hin b hb j).1))).mp
        h0 a (Finset.mem_univ a)
    have := (mul_eq_zero.mp this).resolve_left ha
    exact_mod_cast sub_eq_zero.mp this
  · have h0 : ∑ b, P b * ((c j : ℝ) - occupancy b j) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP.mean_load, hP.total, h]
      ring
    have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => by
      by_cases hb : P b = 0
      · simp [hb]
      · exact mul_nonneg (hP.nonneg b) (sub_nonneg.mpr (by exact_mod_cast (hin b hb j).2))).mp
        h0 a (Finset.mem_univ a)
    have := (mul_eq_zero.mp this).resolve_left ha
    exact_mod_cast (sub_eq_zero.mp this).symm

open Filter Topology in
theorem eventually_mul_le {A B : ℝ} (hB : 0 ≤ B) (h : B = 0 → A ≤ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * A ≤ B := by
  rcases hB.eq_or_lt with h0 | h0
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [← h0]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hε) (h h0.symm)
  · have : Tendsto (fun ε : ℝ => ε * A) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    exact (this.eventually (gt_mem_nhds h0)).mono fun ε h => h.le

open Filter Topology in
/-- Every charged assignment has positive probability under some feasible law. -/
theorem Charged.exists_rounding {a : Fin m → Fin n} (ha : Charged x l c a)
    (hx : ∀ e j, 0 ≤ x e j) (hrow : ∀ e, ∑ j, x e j = 1)
    (hl : ∀ j, (l j : ℝ) ≤ ∑ e, x e j) (hc : ∀ j, ∑ e, x e j ≤ c j) :
    ∃ P, IsRounding x l (fun j => (c j : ℕ∞)) P ∧ 0 < P a := by
  classical
  have e1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ e, ε * 1 ≤ x e (a e) :=
    eventually_all.mpr fun e => eventually_mul_le (hx ..) fun h => absurd h (ha.1 e).ne'
  have e2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, ε * ((occupancy a j : ℝ) - l j) ≤ ∑ e, x e j - l j :=
    eventually_all.mpr fun j => eventually_mul_le (sub_nonneg.mpr (hl j)) fun h => by
      rw [(ha.2 j).2.1 (sub_eq_zero.mp h), sub_self]
  have e3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, ε * ((c j : ℝ) - occupancy a j) ≤ c j - ∑ e, x e j :=
    eventually_all.mpr fun j => eventually_mul_le (sub_nonneg.mpr (hc j)) fun h => by
      rw [(ha.2 j).2.2 (sub_eq_zero.mp h).symm, sub_self]
  have e4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 := nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨ε, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h0⟩ :=
    ((((e1.and e2).and e3).and e4).and self_mem_nhdsWithin).exists
  have h0 : 0 < ε := h0
  have h5 : 0 < 1 - ε := sub_pos.mpr h4
  have col (j : Fin n) : ∑ e, (x e j - ε * if a e = j then 1 else 0) / (1 - ε) =
      (∑ e, x e j - ε * occupancy a j) / (1 - ε) := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, occupancy_cast]
  obtain ⟨Q, hQ⟩ := exists_rounding_nat
    (fun e j => (x e j - ε * if a e = j then 1 else 0) / (1 - ε)) l c
    (fun e j => div_nonneg (by
      split_ifs with h
      · subst h; linarith [h1 e]
      · linarith [hx e j]) h5.le)
    (fun e => by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one]
      exact div_self h5.ne')
    (fun j => by rw [col, le_div_iff₀ h5]; linarith [h2 j])
    (fun j => by rw [col, div_le_iff₀ h5]; linarith [h3 j])
  refine ⟨fun b => ε * (if b = a then 1 else 0) + (1 - ε) * Q b, ⟨fun b => ?_, ?_, fun e j => ?_,
    fun b hb => ?_⟩, ?_⟩
  · exact add_nonneg (mul_nonneg h0.le (by split_ifs <;> norm_num))
      (mul_nonneg h5.le (hQ.nonneg b))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hQ.total]
    simp
  · have split (b : Fin m → Fin n) :
        (if b e = j then ε * (if b = a then 1 else 0) + (1 - ε) * Q b else 0) =
          (if b = a then (ε * if a e = j then 1 else 0) else 0) +
            (1 - ε) * (if b e = j then Q b else 0) := by
      by_cases hb : b = a
      · subst hb
        by_cases h : b e = j <;> simp [h]
      · by_cases h : b e = j <;> simp [h, hb]
    rw [Finset.sum_congr rfl fun b _ => split b, Finset.sum_add_distrib, ← Finset.mul_sum,
      hQ.marginal, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ a), mul_div_cancel₀ _ h5.ne']
    ring
  · by_cases h : b = a
    · subst h
      exact fun j => ⟨(ha.2 j).1.1, enat_cast_le.mpr (ha.2 j).1.2⟩
    · refine hQ.within b fun hq => hb ?_
      simp [h, hq]
  · simp only [ite_true, mul_one]
    exact add_pos_of_pos_of_nonneg h0 (mul_nonneg h5.le (hQ.nonneg a))

end Support

/-! ### The maximizer -/

section Maximizer

variable {m n : ℕ} {x : Fin m → Fin n → ℝ} {l : Fin n → ℕ} {u : Fin n → ℕ∞}

/-- Feasible laws form a convex set. -/
theorem IsRounding.mix {P Q : (Fin m → Fin n) → ℝ} (hP : IsRounding x l u P)
    (hQ : IsRounding x l u Q) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    IsRounding x l u fun a => s * P a + t * Q a := by
  refine ⟨fun a => add_nonneg (mul_nonneg hs (hP.nonneg a)) (mul_nonneg ht (hQ.nonneg a)), ?_,
    fun e j => ?_, fun a ha => ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP.total, hQ.total]
    linarith
  · have (a : Fin m → Fin n) : (if a e = j then s * P a + t * Q a else 0) =
        s * (if a e = j then P a else 0) + t * (if a e = j then Q a else 0) := by
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun a _ => this a, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hP.marginal, hQ.marginal, ← add_mul, hst, one_mul]
  · by_cases h : P a = 0
    · refine hQ.within a fun h' => ha ?_
      simp [h, h']
    · exact hP.within a h

theorem isCompact_roundings : IsCompact {P | IsRounding x l u P} := by
  classical
  have e : {P | IsRounding x l u P} = Set.Icc 0 1 ∩
      ({P : (Fin m → Fin n) → ℝ | ∑ a, P a = 1} ∩
        ((⋂ e, ⋂ j, {P | ∑ a, (if a e = j then P a else 0) = x e j}) ∩
          ⋂ a, {P | a ∉ withinCapacities l u → P a = 0})) := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro h
      refine ⟨⟨h.nonneg, fun a => ?_⟩, h.total, h.marginal, fun a ha => ?_⟩
      · rw [Pi.one_apply, ← h.total]
        exact Finset.single_le_sum (fun b _ => h.nonneg b) (Finset.mem_univ a)
      · by_contra h'
        exact ha (h.within a h')
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1.1, h2, h3, fun a ha => by by_contra h'; exact ha (h4 a h')⟩
  rw [e]
  refine isCompact_Icc.inter_right (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const
  · refine isClosed_iInter fun e => isClosed_iInter fun j => isClosed_eq
      (continuous_finsetSum _ fun a _ => ?_) continuous_const
    split_ifs
    · exact continuous_apply a
    · exact continuous_const
  · refine isClosed_iInter fun a => ?_
    by_cases h : a ∈ withinCapacities l u
    · simp [h]
    · simpa [h] using isClosed_eq (continuous_apply a) continuous_const

theorem continuous_entropy {Ω : Type*} [Fintype Ω] : Continuous (entropy : (Ω → ℝ) → ℝ) :=
  continuous_finsetSum _ fun a _ => Real.continuous_negMulLog.comp (continuous_apply a)

/-- Two laws of maximum entropy are equal. -/
theorem IsMaxEntropy.unique {P Q : (Fin m → Fin n) → ℝ} (hP : IsMaxEntropy x l u P)
    (hQ : IsMaxEntropy x l u Q) : P = Q := by
  by_contra hne
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
  have hR := hP.2 _ (hP.1.mix hQ.1 (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num))
  have hPQ := hP.2 Q hQ.1
  have hQP := hQ.2 P hP.1
  have : ∑ b, (1 / 2 * Real.negMulLog (P b) + 1 / 2 * Real.negMulLog (Q b)) <
      ∑ b, Real.negMulLog (1 / 2 * P b + 1 / 2 * Q b) := by
    refine Finset.sum_lt_sum (fun b _ => ?_) ⟨a, Finset.mem_univ a, ?_⟩
    · exact Real.concaveOn_negMulLog.2 (hP.1.nonneg b) (hQ.1.nonneg b) (by norm_num)
        (by norm_num) (by norm_num)
    · exact Real.strictConcaveOn_negMulLog.2 (hP.1.nonneg a) (hQ.1.nonneg a) ha (by norm_num)
        (by norm_num) (by norm_num)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
  unfold entropy at hR hPQ hQP
  linarith

/-- A law of maximum entropy charges every assignment charged by some feasible law, since
the entropy has infinite slope at the boundary. -/
theorem IsMaxEntropy.pos {P Q : (Fin m → Fin n) → ℝ} (hP : IsMaxEntropy x l u P)
    (hQ : IsRounding x l u Q) (a : Fin m → Fin n) (ha : 0 < Q a) : 0 < P a := by
  classical
  by_contra h0
  have h0 : P a = 0 := le_antisymm (not_lt.mp h0) (hP.1.nonneg a)
  let K := (entropy P - entropy Q) / Q a
  let ε := Real.exp (-(|K| + 1))
  have ε0 : 0 < ε := Real.exp_pos _
  have ε1 : ε ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg K])
  have hlog : Real.negMulLog ε = ε * (|K| + 1) := by
    unfold Real.negMulLog
    rw [Real.log_exp]
    ring
  have hmax := hP.2 _ (hP.1.mix hQ (sub_nonneg.mpr ε1) ε0.le (by ring))
  have hsum : ∑ b, ((1 - ε) * Real.negMulLog (P b) + ε * Real.negMulLog (Q b) +
      if b = a then Q a * Real.negMulLog ε else 0) ≤
      ∑ b, Real.negMulLog ((1 - ε) * P b + ε * Q b) := by
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hb : b = a
    · subst hb
      rw [ite_eq_left rfl, h0, mul_zero, zero_add, Real.negMulLog_mul, Real.negMulLog_zero,
        mul_zero, zero_add, add_comm]
    · rw [ite_eq_right hb, add_zero]
      exact Real.concaveOn_negMulLog.2 (hP.1.nonneg b) (hQ.nonneg b) (sub_nonneg.mpr ε1) ε0.le
        (by ring)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ a), hlog] at hsum
  unfold entropy at hmax
  have h1 : ε * (Q a * (|K| + 1)) ≤ ε * (entropy P - entropy Q) := by
    unfold entropy
    linarith
  have h2 := le_of_mul_le_mul_left h1 ε0
  have h3 : |K| + 1 ≤ K := by
    rw [le_div_iff₀ ha]
    linarith
  linarith [le_abs_self K]

end Maximizer

section ProductForm

variable {m n : ℕ} {x : Fin m → Fin n → ℝ} {l c : Fin n → ℕ}

open Filter Topology in
/-- The first-order condition: `log P` is orthogonal to every direction which preserves the
total mass and the marginals and is supported on the charged assignments. -/
theorem IsMaxEntropy.stationary {P : (Fin m → Fin n) → ℝ}
    (hP : IsMaxEntropy x l (fun j => (c j : ℕ∞)) P)
    (pos : ∀ a, Charged x l c a → 0 < P a) (d : (Fin m → Fin n) → ℝ)
    (hd : ∀ a, ¬Charged x l c a → d a = 0) (hd0 : ∑ a, d a = 0)
    (hdm : ∀ e j, ∑ a, (if a e = j then d a else 0) = 0) :
    ∑ a, Real.log (P a) * d a = 0 := by
  classical
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a, 0 ≤ P a + t * d a := by
    refine eventually_all.mpr fun a => ?_
    by_cases ha : Charged x l c a
    · have : Tendsto (fun t : ℝ => P a + t * d a) (𝓝 0) (𝓝 (P a)) :=
        (continuous_const.add (continuous_id.mul continuous_const)).tendsto' 0 _ (by simp)
      exact (this.eventually (lt_mem_nhds (pos a ha))).mono fun t h => h.le
    · exact Eventually.of_forall fun t => by
        rw [hd a ha, mul_zero, add_zero]; exact hP.1.nonneg a
  have hmax : IsLocalMax (fun t : ℝ => ∑ a, Real.negMulLog (P a + t * d a)) 0 := by
    filter_upwards [near] with t ht
    have := hP.2 (fun a => P a + t * d a) ⟨ht, ?_, fun e j => ?_, fun a ha => ?_⟩
    · simpa [entropy] using this
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hd0, hP.1.total]
      ring
    · have (a : Fin m → Fin n) : (if a e = j then P a + t * d a else 0) =
          (if a e = j then P a else 0) + t * (if a e = j then d a else 0) := by
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun a _ => this a, Finset.sum_add_distrib, ← Finset.mul_sum, hdm,
        hP.1.marginal]
      ring
    · by_cases h : P a = 0
      · have hc : Charged x l c a := by
          by_contra hc
          exact ha (by rw [h, hd a hc]; ring)
        exact fun j => ⟨(hc.2 j).1.1, enat_cast_le.mpr (hc.2 j).1.2⟩
      · exact hP.1.within a h
  have hder : HasDerivAt (fun t : ℝ => ∑ a, Real.negMulLog (P a + t * d a))
      (∑ a, (-Real.log (P a) - 1) * d a) 0 := by
    refine HasDerivAt.fun_sum fun a _ => ?_
    by_cases ha : Charged x l c a
    · have h1 : HasDerivAt (fun t : ℝ => P a + t * d a) (d a) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d a)).const_add (P a)
      have h2 : HasDerivAt Real.negMulLog (-Real.log (P a) - 1) (P a + 0 * d a) := by
        rw [zero_mul, add_zero]
        exact Real.hasDerivAt_negMulLog (pos a ha).ne'
      exact h2.comp 0 h1
    · simpa [hd a ha] using hasDerivAt_const (0 : ℝ) (Real.negMulLog (P a))
  have h := hmax.hasDerivAt_eq_zero hder
  have e : ∑ a, (-Real.log (P a) - 1) * d a = -(∑ a, Real.log (P a) * d a) - ∑ a, d a := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e, hd0] at h
  linarith

/-- The linear functional with coefficients `g`. -/
noncomputable def lin {Ω : Type*} [Fintype Ω] (g : Ω → ℝ) : (Ω → ℝ) →ₗ[ℝ] ℝ :=
  ∑ a, g a • LinearMap.proj a

theorem lin_apply {Ω : Type*} [Fintype Ω] (g d : Ω → ℝ) : lin g d = ∑ a, g a * d a := by
  simp [lin, LinearMap.sum_apply]

/-- **Lagrange multipliers**: `log P(a) = θ₀ + ∑_e θ_{e, a(e)}` on the charged
assignments. -/
theorem IsMaxEntropy.log_linear {P : (Fin m → Fin n) → ℝ}
    (hP : IsMaxEntropy x l (fun j => (c j : ℕ∞)) P)
    (pos : ∀ a, Charged x l c a → 0 < P a) :
    ∃ (θ₀ : ℝ) (θ : Fin m → Fin n → ℝ), ∀ a, Charged x l c a →
      Real.log (P a) = θ₀ + ∑ e, θ e (a e) := by
  classical
  let L : (Fin m × Fin n) ⊕ Option (Fin m → Fin n) → (((Fin m → Fin n) → ℝ) →ₗ[ℝ] ℝ) :=
    Sum.elim (fun ej => lin fun a => if a ej.1 = ej.2 then 1 else 0) fun o =>
      o.elim (lin fun _ => 1) fun b => lin fun a => if a = b ∧ ¬Charged x l c b then 1 else 0
  have hK : lin (fun a => Real.log (P a)) ∈ Submodule.span ℝ (Set.range L) := by
    refine mem_span_of_iInf_ker_le_ker fun d hd => ?_
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hd ⊢
    rw [lin_apply]
    refine hP.stationary pos d (fun b hb => ?_) ?_ fun e j => ?_
    · have := hd (.inr (some b))
      change lin _ d = 0 at this
      rw [lin_apply] at this
      simpa [hb] using this
    · have := hd (.inr none)
      change lin _ d = 0 at this
      rw [lin_apply] at this
      simpa using this
    · have := hd (.inl (e, j))
      change lin _ d = 0 at this
      rw [lin_apply] at this
      simpa using this
  obtain ⟨θ, hθ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hK
  refine ⟨θ (.inr none), fun e j => θ (.inl (e, j)), fun a ha => ?_⟩
  have h : (∑ i, θ i • L i) (Pi.single a 1) = lin (fun a => Real.log (P a)) (Pi.single a 1) := by
    rw [hθ]
  have ev (g : (Fin m → Fin n) → ℝ) : lin g (Pi.single a 1) = g a := by
    rw [lin_apply]
    simp [Pi.single_apply]
  rw [ev, LinearMap.sum_apply, Fintype.sum_sum_type, Fintype.sum_option,
    Fintype.sum_prod_type] at h
  rw [← h]
  change (∑ e, ∑ j, θ (.inl (e, j)) * lin (fun a => if a e = j then 1 else 0) (Pi.single a 1)) +
    (θ (.inr none) * lin (fun _ => 1) (Pi.single a 1) + ∑ b, θ (.inr (some b)) *
      lin (fun a => if a = b ∧ ¬Charged x l c b then 1 else 0) (Pi.single a 1)) = _
  simp only [ev]
  have z : ∑ b, θ (.inr (some b)) * (if a = b ∧ ¬Charged x l c b then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right, mul_zero]
    rintro ⟨rfl, hb⟩
    exact hb ha
  rw [z]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, add_zero]
  ring

/-- **Product form** for natural-number capacities. -/
theorem product_form_nat (hx : ∀ e j, 0 ≤ x e j) (hrow : ∀ e, ∑ j, x e j = 1)
    (hl : ∀ j, (l j : ℝ) ≤ ∑ e, x e j) (hc : ∀ j, ∑ e, x e j ≤ c j)
    {P : (Fin m → Fin n) → ℝ} (hP : IsMaxEntropy x l (fun j => (c j : ℕ∞)) P) :
    ∃ (p : Fin m → Fin n → ℝ) (l' c' : Fin n → ℕ), (∀ e j, 0 ≤ p e j) ∧
      (∀ j, l j ≤ l' j ∧ l' j ≤ c' j ∧ c' j ≤ c j) ∧
      ∃ z : ℝ, 0 < z ∧ ∀ a, mass p (fun j => intervalWeight (l' j) (c' j)) a = z * P a := by
  classical
  have pos (a : Fin m → Fin n) (ha : Charged x l c a) : 0 < P a := by
    obtain ⟨Q, hQ, hQa⟩ := ha.exists_rounding hx hrow hl hc
    exact hP.pos hQ a hQa
  obtain ⟨θ₀, θ, hθ⟩ := hP.log_linear pos
  have hlc (j : Fin n) : l j ≤ c j := by exact_mod_cast (hl j).trans (hc j)
  let l' : Fin n → ℕ := fun j => if ∑ e, x e j = c j then c j else l j
  let c' : Fin n → ℕ := fun j => if ∑ e, x e j = l j then l j else c j
  have interval (j : Fin n) (k : ℕ) : (l' j ≤ k ∧ (k : ℕ∞) ≤ (c' j : ℕ∞)) ↔
      (l j ≤ k ∧ k ≤ c j) ∧ (∑ e, x e j = l j → k = l j) ∧ (∑ e, x e j = c j → k = c j) := by
    have := hlc j
    rw [enat_cast_le]
    by_cases h1 : ∑ e, x e j = c j <;> by_cases h2 : ∑ e, x e j = l j <;>
      simp only [l', c', h1, h2, ite_true, ite_false, true_imp_iff, false_imp_iff, and_true]
    · have : c j = l j := by exact_mod_cast h1.symm.trans h2
      simp only [this, ite_true, true_imp_iff]
      omega
    · have h3 : ¬((c j : ℝ) = l j) := fun h => h2 (h1.trans h)
      simp only [h3, ite_false, false_imp_iff, true_and]
      omega
    · have h3 : ¬((l j : ℝ) = c j) := fun h => h1 (h2.trans h)
      simp only [h3, ite_false, false_imp_iff, and_true]
      omega
  refine ⟨fun e j => if 0 < x e j then Real.exp (θ e j) else 0, l', c',
    fun e j => by dsimp only; split_ifs <;> positivity, fun j => ?_, Real.exp (-θ₀),
    Real.exp_pos _, fun a => ?_⟩
  · have := hlc j
    by_cases h1 : ∑ e, x e j = c j <;> by_cases h2 : ∑ e, x e j = l j
    · have h3 : c j = l j := by exact_mod_cast h1.symm.trans h2
      have a1 : l' j = c j := ite_eq_left h1
      have a2 : c' j = l j := ite_eq_left h2
      omega
    · have a1 : l' j = c j := ite_eq_left h1
      have a2 : c' j = c j := ite_eq_right h2
      omega
    · have a1 : l' j = l j := ite_eq_right h1
      have a2 : c' j = l j := ite_eq_left h2
      omega
    · have a1 : l' j = l j := ite_eq_right h1
      have a2 : c' j = c j := ite_eq_right h2
      omega
  · unfold mass
    by_cases ha : Charged x l c a
    · rw [Finset.prod_eq_one fun j _ => intervalWeight_of_mem ((interval j _).mpr (ha.2 j)),
        mul_one, Finset.prod_congr rfl fun e _ => ite_eq_left (ha.1 e), ← Real.exp_sum,
        ← Real.exp_log (pos a ha), ← Real.exp_add, hθ a ha]
      congr 1
      ring
    · have h0 : P a = 0 := by
        by_contra h
        exact ha (hP.1.charged a h)
      rw [h0, mul_zero]
      rcases not_and_or.mp ha with h | h
      · obtain ⟨e, he⟩ := not_forall.mp h
        rw [Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he), zero_mul]
      · obtain ⟨j, hj⟩ := not_forall.mp h
        rw [Finset.prod_eq_zero (Finset.mem_univ j)
          (intervalWeight_of_notMem (mt (interval j _).mp hj)), mul_zero]

end ProductForm

/-! ### Infinite capacities, and the theorem -/

section Theorem

variable {m n : ℕ} {x : Fin m → Fin n → ℝ} {l : Fin n → ℕ} {u : Fin n → ℕ∞}

/-- The capacity `min(u_j, m)`. -/
noncomputable def finiteCap (m : ℕ) (u : Fin n → ℕ∞) (j : Fin n) : ℕ := (min (u j) m).toNat

theorem coe_finiteCap (j : Fin n) : (finiteCap m u j : ℕ∞) = min (u j) m :=
  ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top m) (min_le_right _ _))

theorem occupancy_le (a : Fin m → Fin n) (j : Fin n) : occupancy a j ≤ m := by
  simpa [occupancy] using Finset.card_filter_le Finset.univ fun e => a e = j

theorem within_finiteCap : withinCapacities (m := m) l (fun j => (finiteCap m u j : ℕ∞)) =
    withinCapacities l u := by
  ext a
  refine forall_congr' fun j => and_congr_right fun _ => ?_
  change (occupancy a j : ℕ∞) ≤ (finiteCap m u j : ℕ∞) ↔ _
  rw [coe_finiteCap, le_min_iff]
  exact and_iff_left (enat_cast_le.mpr (occupancy_le a j))

theorem isRounding_finiteCap {P : (Fin m → Fin n) → ℝ} :
    IsRounding x l (fun j => (finiteCap m u j : ℕ∞)) P ↔ IsRounding x l u P :=
  ⟨fun h => ⟨h.nonneg, h.total, h.marginal, by simpa only [within_finiteCap] using h.within⟩,
    fun h => ⟨h.nonneg, h.total, h.marginal, by simpa only [within_finiteCap] using h.within⟩⟩

theorem IsFractional.le_finiteCap (hx : IsFractional x l u) (j : Fin n) :
    ∑ e, x e j ≤ finiteCap m u j := by
  rcases le_total (u j) m with h | h
  · refine hx.upper j _ ?_
    rw [coe_finiteCap, min_eq_left h]
  · have : finiteCap m u j = m := by
      unfold finiteCap
      rw [min_eq_right h, ENat.toNat_natCast]
    rw [this]
    have h1 (e : Fin m) : x e j ≤ 1 := by
      rw [← hx.row e]
      exact Finset.single_le_sum (fun i _ => hx.nonneg e i) (Finset.mem_univ j)
    exact (Finset.sum_le_sum fun e _ => h1 e).trans_eq (by simp)

/-- **Rounding, existence and uniqueness** (Theorem `thm:round`): among the laws of random
assignments with marginals `x` and all loads in `[l_j, u_j]`, exactly one has maximum
entropy. -/
theorem rounding_existsUnique (hx : IsFractional x l u) : ∃! P, IsMaxEntropy x l u P := by
  obtain ⟨P₀, h₀⟩ := exists_rounding_nat x l (finiteCap m u) hx.nonneg hx.row hx.lower
    hx.le_finiteCap
  obtain ⟨P, hP, hmax⟩ := isCompact_roundings.exists_isMaxOn
    ⟨P₀, isRounding_finiteCap.mp h₀⟩ (continuous_entropy.continuousOn)
  exact ⟨P, ⟨hP, fun Q hQ => hmax hQ⟩, fun Q hQ => hQ.unique ⟨hP, fun Q hQ => hmax hQ⟩⟩

/-- **Rounding, product form** (Theorem `thm:round`): the law of maximum entropy is `ℙ_w`
for a nonnegative matrix `p` and indicators `w_j` of intervals `[l'_j, u'_j]`, which are
contained in `[l_j, u_j]`. -/
theorem rounding_product_form (hx : IsFractional x l u) {P : (Fin m → Fin n) → ℝ}
    (hP : IsMaxEntropy x l u P) :
    ∃ (p : Fin m → Fin n → ℝ) (l' u' : Fin n → ℕ), (∀ e j, 0 ≤ p e j) ∧
      (∀ j, l j ≤ l' j ∧ l' j ≤ u' j ∧ (u' j : ℕ∞) ≤ u j) ∧
      0 < ∑ a, mass p (fun j => intervalWeight (l' j) (u' j)) a ∧
      ∀ a, P a = mass p (fun j => intervalWeight (l' j) (u' j)) a /
        ∑ b, mass p (fun j => intervalWeight (l' j) (u' j)) b := by
  have hP' : IsMaxEntropy x l (fun j => (finiteCap m u j : ℕ∞)) P :=
    ⟨isRounding_finiteCap.mpr hP.1, fun Q hQ => hP.2 Q (isRounding_finiteCap.mp hQ)⟩
  obtain ⟨p, l', c', hp, hlc, z, hz, h⟩ :=
    product_form_nat hx.nonneg hx.row hx.lower hx.le_finiteCap hP'
  have total : ∑ a, mass p (fun j => intervalWeight (l' j) (c' j)) a = z := by
    rw [Finset.sum_congr rfl fun a _ => h a, ← Finset.mul_sum, hP.1.total, mul_one]
  refine ⟨p, l', c', hp, fun j => ⟨(hlc j).1, (hlc j).2.1, ?_⟩, total ▸ hz, fun a => ?_⟩
  · refine (enat_cast_le.mpr (hlc j).2.2).trans ?_
    rw [coe_finiteCap]
    exact min_le_left _ _
  · rw [total, h, mul_div_cancel_left₀ _ hz.ne']

/-- **Rounding, negative association** (Theorem `thm:round`): under the law of maximum
entropy the loads are CNA. After fixing the loads of any set `C` of bins, nondecreasing
functions of disjoint sets of loads have nonpositive covariance. -/
theorem rounding_CNA (hx : IsFractional x l u) {P : (Fin m → Fin n) → ℝ}
    (hP : IsMaxEntropy x l u P) (C : Finset (Fin n)) (v : Counts n) (I J : Finset (Fin n))
    (hIJ : Disjoint I J) (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCov (fixLoads P C v) (f ∘ occupancy) (g ∘ occupancy) := by
  obtain ⟨p, l', u', hp, -, hpos, h⟩ := rounding_product_form hx hP
  have key := tilted_loads_CNA p hp (fun j => intervalWeight (l' j) (u' j))
    (fun j => intervalWeight_nonneg _ _) (fun j => intervalWeight_ordered _ _) C v I J hIJ f g
    hf hg
  set Z := ∑ b, mass p (fun j => intervalWeight (l' j) (u' j)) b
  have e (a : Fin m → Fin n) : fixLoads P C v a =
      Z⁻¹ * fixLoads (mass p fun j => intervalWeight (l' j) (u' j)) C v a := by
    unfold fixLoads
    split_ifs
    · rw [h, div_eq_inv_mul]
    · rw [mul_zero]
  unfold negCov at key ⊢
  simp only [e, mul_assoc, ← Finset.mul_sum]
  have := mul_le_mul_of_nonneg_left key (mul_self_nonneg Z⁻¹)
  linarith

/-- **Rounding, concentration** (Theorem `thm:round`): Theorem `thm:conc` holds for the law
of maximum entropy. -/
theorem rounding_concentration (hx : IsFractional x l u) {P : (Fin m → Fin n) → ℝ}
    (hP : IsMaxEntropy x l u P) (hm : 1 ≤ m) (D : ℝ) (hD : 0 < D) (f : Counts n → ℝ)
    (hf : ∀ (b : Counts n) (i j : Fin n), ∑ k, b k = m - 1 →
      |f (b + Pi.single i 1) - f (b + Pi.single j 1)| ≤ D) :
    variance P (fun a => f (occupancy a)) ≤ D ^ 2 * m ∧
    ∀ a : ℝ, 0 ≤ a →
      prob P {σ | a ≤ f (occupancy σ) - mean P fun σ => f (occupancy σ)} ≤
        Real.exp (-(a ^ 2 / (2 * D ^ 2 * m))) := by
  obtain ⟨p, l', u', hp, -, hpos, h⟩ := rounding_product_form hx hP
  have key := concentration p hp (fun j => intervalWeight (l' j) (u' j))
    (fun j => intervalWeight_nonneg _ _) (fun j => intervalWeight_ordered _ _) hpos hm D hD f hf
  have e : mean P = mean (mass p fun j => intervalWeight (l' j) (u' j)) := by
    funext g
    rw [← mean_scale (mass p fun j => intervalWeight (l' j) (u' j)) g (inv_ne_zero hpos.ne')]
    exact congrArg (mean · g) (funext fun a => by rw [h, div_eq_inv_mul])
  unfold variance prob at key ⊢
  rw [e]
  exact key

end Theorem

end IntervalUrns.Capacity
