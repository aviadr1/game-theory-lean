import research.LipschitzNegativeAssociation.Definitions

/-!
# A covering bound

An event whose points exceed every point of a covering set `A` in many coordinates has small
probability, unless `A` is exponentially large.
-/

namespace LipschitzNA

open Finset Classical

variable {n k : ℕ}

/-- `x` is above no point of `A` inside block `j`: no `a ∈ A` has `x ≤ a` on `{i | lab i = j}`. -/
def Esc (A : Finset (Fin n → Bool)) (lab : Fin n → Fin k) (j : Fin k) (x : Fin n → Bool) : Prop :=
  ∀ a ∈ A, ∃ i, lab i = j ∧ x i = true ∧ a i = false

noncomputable def ind (E : (Fin n → Bool) → Prop) (x : Fin n → Bool) : ℝ := if E x then 1 else 0

lemma ind_nonneg (E : (Fin n → Bool) → Prop) (x) : 0 ≤ ind E x := by
  unfold ind; split_ifs <;> norm_num

lemma esc_mono (A : Finset (Fin n → Bool)) (lab : Fin n → Fin k) (j : Fin k) :
    Monotone (ind (Esc A lab j)) := by
  intro x y h
  unfold ind
  by_cases hx : Esc A lab j x
  · have hy : Esc A lab j y := fun a ha => by
      obtain ⟨i, h1, h2, h3⟩ := hx a ha
      refine ⟨i, h1, ?_, h3⟩
      have := h i
      rw [h2] at this
      revert this
      cases y i <;> simp
    simp [hx, hy]
  · rw [if_neg hx]; split_ifs <;> norm_num

lemma esc_dep (A : Finset (Fin n → Bool)) (lab : Fin n → Fin k) (j : Fin k) :
    DependsOn (ind (Esc A lab j)) {i | lab i = j} := by
  intro x y h
  have : Esc A lab j x ↔ Esc A lab j y := by
    unfold Esc
    refine forall₂_congr fun a _ => exists_congr fun i => ?_
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, (h i h1) ▸ h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, (h i h1).symm ▸ h2, h3⟩
  simp only [ind, this]

/-- NA for increasing nonnegative functions of several disjoint blocks. -/
lemma blocks_le (μ : (Fin n → Bool) → ℝ) (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (hNA : NegativelyAssociated μ) (lab : Fin n → Fin k) (g : Fin k → (Fin n → Bool) → ℝ)
    (hg : ∀ j, Monotone (g j)) (g0 : ∀ j x, 0 ≤ g j x) (hd : ∀ j, DependsOn (g j) {i | lab i = j})
    (J : Finset (Fin k)) : expect μ (fun x => ∏ j ∈ J, g j x) ≤ ∏ j ∈ J, expect μ (g j) := by
  induction J using Finset.induction_on with
  | empty => simp [expect, h1]
  | insert l J hl ih =>
    have pm : ∀ B : Finset (Fin k), Monotone fun x => ∏ j ∈ B, g j x := by
      intro B x y h
      show ∏ j ∈ B, g j x ≤ ∏ j ∈ B, g j y
      induction B using Finset.induction_on with
      | empty => simp
      | insert a B ha hB =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hg a h) hB (Finset.prod_nonneg fun j _ => g0 j x) (g0 a y)
    have T := hNA {i | lab i = l} (g l) (fun x => ∏ j ∈ J, g j x) (hg l) (pm J) (hd l)
      (fun x y h => Finset.prod_congr rfl fun j hj => hd j fun i hi => h i (by
        intro hil
        exact hl ((show lab i = l from hil).symm.trans hi ▸ hj)))
    simp only [Finset.prod_insert hl]
    exact T.trans (mul_le_mul_of_nonneg_left ih
      (Finset.sum_nonneg fun x _ => mul_nonneg (h0 x) (g0 l x)))

/-- Number of labelings that avoid colour `j` on `E`. -/
lemma card_avoid (E : Finset (Fin n)) (j : Fin k) :
    ((univ.filter fun lab : Fin n → Fin k => ∀ i ∈ E, lab i ≠ j).card : ℝ) * (k : ℝ) ^ E.card =
      (k : ℝ) ^ n * ((k : ℝ) - 1) ^ E.card := by
  have e : (univ.filter fun lab : Fin n → Fin k => ∀ i ∈ E, lab i ≠ j) =
      Fintype.piFinset fun i => if i ∈ E then univ.erase j else univ := by
    ext lab
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ E <;> simp [h]
  have hk : 1 ≤ k := (Nat.zero_le _).trans_lt j.isLt
  have c : ∀ i : Fin n, ((if i ∈ E then univ.erase j else univ : Finset (Fin k)).card : ℝ) =
      if i ∈ E then (k : ℝ) - 1 else k := by
    intro i
    split_ifs
    · rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, Nat.cast_sub hk, Nat.cast_one]
    · simp
  rw [e, Fintype.card_piFinset, Nat.cast_prod]
  simp only [c]
  rw [Finset.prod_ite, prod_const, prod_const]
  have f1 : (univ.filter fun i => i ∈ E) = E := by ext; simp
  have f2 : (univ.filter fun i => i ∉ E).card + E.card = n := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => i ∈ E)
    rw [f1, card_univ, Fintype.card_fin] at this
    omega
  rw [f1]
  calc _ = ((k : ℝ) - 1) ^ E.card * (k : ℝ) ^ ((univ.filter fun i => i ∉ E).card + E.card) := by
        rw [pow_add]; ring
    _ = _ := by rw [f2]; ring

/-- **Covering bound.** `μ` negatively associated; `A` a finite set of points; every point of the
event `B` exceeds every `a ∈ A` in at least `D` coordinates; `δ ≤ P(X ≤ a for some a ∈ A)`. Then for
every number `k ≥ 1` of blocks `P(B) ≤ (1 - δ)^k + k |A| (1 - 1/k)^D`. -/
theorem covering_bound (μ : (Fin n → Bool) → ℝ) (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (hNA : NegativelyAssociated μ) (A : Finset (Fin n → Bool)) (B : (Fin n → Bool) → Prop) (D : ℕ)
    (hB : ∀ x, B x → ∀ a ∈ A, D ≤ (univ.filter fun i => x i = true ∧ a i = false).card)
    {δ : ℝ} (hδ : δ ≤ expect μ (ind fun x => ∃ a ∈ A, x ≤ a)) (hk : 1 ≤ k) :
    expect μ (ind B) ≤ (1 - δ) ^ k + k * A.card * (1 - 1 / (k : ℝ)) ^ D := by
  have kpos : (0 : ℝ) < k := by exact_mod_cast hk
  have one : expect μ (fun _ => (1 : ℝ)) = 1 := by simp [expect, h1]
  -- the bad event for a labeling
  let bad : (Fin n → Fin k) → Fin k → (Fin n → Bool) → (Fin n → Bool) → ℝ := fun lab j a x =>
    if ∀ i ∈ univ.filter (fun i => x i = true ∧ a i = false), lab i ≠ j then 1 else 0
  have esc1 : ∀ (lab : Fin n → Fin k) j, expect μ (ind (Esc A lab j)) ≤ 1 - δ := by
    intro lab j
    have : expect μ (ind (Esc A lab j)) + expect μ (ind fun x => ∃ a ∈ A, x ≤ a) ≤ 1 := by
      rw [← one]
      simp only [expect, ← Finset.sum_add_distrib, ← mul_add]
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (h0 x)
      unfold ind
      by_cases hx : ∃ a ∈ A, x ≤ a
      · have : ¬ Esc A lab j x := by
          intro he
          obtain ⟨a, ha, hle⟩ := hx
          obtain ⟨i, -, h2, h3⟩ := he a ha
          have := hle i
          rw [h2, h3] at this
          exact absurd this (by simp)
        simp [hx, this]
      · rw [if_neg hx]; split_ifs <;> norm_num
    linarith
  have perlab : ∀ lab : Fin n → Fin k, expect μ (ind B) ≤ (1 - δ) ^ k +
      ∑ j, ∑ a ∈ A, expect μ (fun x => ind B x * bad lab j a x) := by
    intro lab
    have pt : ∀ x, ind B x ≤ ∏ j, ind (Esc A lab j) x + ∑ j, ∑ a ∈ A, ind B x * bad lab j a x := by
      intro x
      have nn : 0 ≤ ∑ j, ∑ a ∈ A, ind B x * bad lab j a x :=
        Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun a _ =>
          mul_nonneg (ind_nonneg B x) (by simp only [bad]; split_ifs <;> norm_num)
      by_cases hx : ∀ j, Esc A lab j x
      · have : ∏ j, ind (Esc A lab j) x = 1 :=
          Finset.prod_eq_one fun j _ => by simp [ind, hx j]
        rw [this]
        have : ind B x ≤ 1 := by unfold ind; split_ifs <;> norm_num
        linarith
      · push_neg at hx
        obtain ⟨j, hj⟩ := hx
        unfold Esc at hj
        push_neg at hj
        obtain ⟨a, ha, hj⟩ := hj
        have hb : bad lab j a x = 1 := by
          simp only [bad]
          rw [if_pos]
          intro i hi hl
          simp only [mem_filter, mem_univ, true_and] at hi
          exact hj i hl hi.1 hi.2
        have t1 : ind B x * bad lab j a x ≤ ∑ a ∈ A, ind B x * bad lab j a x :=
          Finset.single_le_sum (f := fun a => ind B x * bad lab j a x) (fun a _ =>
            mul_nonneg (ind_nonneg B x) (by simp only [bad]; split_ifs <;> norm_num)) ha
        have t2 : ∑ a ∈ A, ind B x * bad lab j a x ≤ ∑ j, ∑ a ∈ A, ind B x * bad lab j a x :=
          Finset.single_le_sum (f := fun j => ∑ a ∈ A, ind B x * bad lab j a x) (fun j _ =>
            Finset.sum_nonneg fun a _ =>
              mul_nonneg (ind_nonneg B x) (by simp only [bad]; split_ifs <;> norm_num)) (mem_univ j)
        rw [hb, mul_one] at t1
        have : 0 ≤ ∏ j, ind (Esc A lab j) x := Finset.prod_nonneg fun j _ => ind_nonneg _ x
        linarith
    have M := expect_mono h0 pt
    have s : expect μ (fun x => ∏ j, ind (Esc A lab j) x + ∑ j, ∑ a ∈ A, ind B x * bad lab j a x) =
        expect μ (fun x => ∏ j, ind (Esc A lab j) x) +
          ∑ j, ∑ a ∈ A, expect μ (fun x => ind B x * bad lab j a x) := by
      simp only [expect, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    rw [s] at M
    have P := blocks_le μ h0 h1 hNA lab (fun j => ind (Esc A lab j)) (esc_mono A lab)
      (fun j x => ind_nonneg _ x) (esc_dep A lab) univ
    have Q : ∏ j : Fin k, expect μ (ind (Esc A lab j)) ≤ (1 - δ) ^ k := by
      calc _ ≤ ∏ _j : Fin k, (1 - δ) := Finset.prod_le_prod₀ (fun j _ =>
            Finset.sum_nonneg fun x _ => mul_nonneg (h0 x) (ind_nonneg _ x)) fun j _ => esc1 lab j
        _ = _ := by simp
    linarith
  -- average over labelings
  have avg : ∀ j, ∀ a ∈ A, ∑ lab : Fin n → Fin k, expect μ (fun x => ind B x * bad lab j a x) ≤
      (k : ℝ) ^ n * (1 - 1 / (k : ℝ)) ^ D := by
    intro j a ha
    have q0 : 0 ≤ 1 - 1 / (k : ℝ) := by
      rw [sub_nonneg, div_le_one kpos]; exact_mod_cast hk
    have q1 : 1 - 1 / (k : ℝ) ≤ 1 := by
      have : 0 ≤ 1 / (k : ℝ) := by positivity
      linarith
    have key : ∀ x, ∑ lab : Fin n → Fin k, ind B x * bad lab j a x ≤
        (k : ℝ) ^ n * (1 - 1 / (k : ℝ)) ^ D := by
      intro x
      rw [← Finset.mul_sum]
      by_cases hx : B x
      · have hD := hB x hx a ha
        set E := univ.filter fun i => x i = true ∧ a i = false with hE
        have c := card_avoid (k := k) E j
        have s : ∑ lab : Fin n → Fin k, bad lab j a x =
            ((univ.filter fun lab : Fin n → Fin k => ∀ i ∈ E, lab i ≠ j).card : ℝ) := by
          simp only [bad]
          rw [Finset.sum_boole]
        have e : ((univ.filter fun lab : Fin n → Fin k => ∀ i ∈ E, lab i ≠ j).card : ℝ) =
            (k : ℝ) ^ n * (1 - 1 / (k : ℝ)) ^ E.card := by
          have : (1 - 1 / (k : ℝ)) ^ E.card * (k : ℝ) ^ E.card = ((k : ℝ) - 1) ^ E.card := by
            rw [← mul_pow]; congr 1; field_simp
          have kp : (k : ℝ) ^ E.card ≠ 0 := by positivity
          apply mul_right_cancel₀ kp
          rw [c, ← this]; ring
        rw [s, e]
        have : ind B x = 1 := by simp [ind, hx]
        rw [this, one_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one q0 q1 hD) (by positivity)
      · have : ind B x = 0 := by simp [ind, hx]
        rw [this, zero_mul]; positivity
    calc _ = expect μ (fun x => ∑ lab : Fin n → Fin k, ind B x * bad lab j a x) := by
          simp only [expect, Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ expect μ (fun _ => (k : ℝ) ^ n * (1 - 1 / (k : ℝ)) ^ D) := expect_mono h0 key
      _ = _ := by simp only [expect, ← Finset.sum_mul, h1, one_mul]
  have S := Finset.sum_le_sum fun (lab : Fin n → Fin k) (_ : lab ∈ univ) => perlab lab
  rw [Finset.sum_add_distrib, sum_const, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow] at S
  have S2 : ∑ lab : Fin n → Fin k, ∑ j, ∑ a ∈ A, expect μ (fun x => ind B x * bad lab j a x) ≤
      (k : ℝ) ^ n * (k * A.card * (1 - 1 / (k : ℝ)) ^ D) := by
    rw [Finset.sum_comm]
    calc _ = ∑ j : Fin k, ∑ a ∈ A, ∑ lab : Fin n → Fin k,
          expect μ (fun x => ind B x * bad lab j a x) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ ≤ ∑ _j : Fin k, ∑ _a ∈ A, (k : ℝ) ^ n * (1 - 1 / (k : ℝ)) ^ D :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a ha => avg j a ha
      _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have kn : (0 : ℝ) < (k : ℝ) ^ n := by positivity
  refine le_of_mul_le_mul_left ?_ kn
  linarith

end LipschitzNA
