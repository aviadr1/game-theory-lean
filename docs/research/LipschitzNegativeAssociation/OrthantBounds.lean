import research.LipschitzNegativeAssociation.Definitions

/-!
# Orthant bounds, and a hand proof for some functions of four bits

`ones_le`, `zeros_le`: the probability that all bits of a set are one (zero) is at most the product.
The two `variance_le_one_core` theorems use only these bounds. `FourBits.lean` proves the sharper
bound for all increasing 1-Lipschitz functions of four bits, by certificates.
-/

namespace LipschitzNA

variable {n : ℕ}

/-- Orthant bound for ones: `P(X_i = 1 for i ∈ A) ≤ ∏ p_i`. -/
lemma ones_le (μ : (Fin n → Bool) → ℝ) (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (hNA : NegativelyAssociated μ) (A : Finset (Fin n)) :
    expect μ (fun x => ∏ i ∈ A, bit i x) ≤ ∏ i ∈ A, expect μ (bit i) := by
  induction A using Finset.induction_on with
  | empty => simp [expect, h1]
  | insert i A hi ih =>
    have T := hNA {i} (bit i) (fun x => ∏ j ∈ A, bit j x) (bit_mono i)
      (fun x y h => by
        show ∏ j ∈ A, bit j x ≤ ∏ j ∈ A, bit j y
        clear ih hi
        induction A using Finset.induction_on with
        | empty => simp
        | insert a B ha hB =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (bit_mono a h) hB (Finset.prod_nonneg fun j _ => (bit_mem j x).1)
            (bit_mem a y).1)
      (fun x y h => by simp only [bit, h i rfl])
      (fun x y h => Finset.prod_congr rfl fun j hj => by
        simp only [bit, h j (by rintro rfl; exact hi hj)])
    simp only [Finset.prod_insert hi]
    exact T.trans (mul_le_mul_of_nonneg_left ih
      (Finset.sum_nonneg fun x _ => mul_nonneg (h0 x) (bit_mem i x).1))

/-- Bitwise complement; this definition and the lemmas on it follow @SirMacke, see `na_flip`. -/
def flip (x : Fin n → Bool) : Fin n → Bool := fun i => !(x i)

lemma flip_flip (x : Fin n → Bool) : flip (flip x) = x := by funext i; simp [flip]

def flipE : (Fin n → Bool) ≃ (Fin n → Bool) := ⟨flip, flip, flip_flip, flip_flip⟩

lemma flip_anti {x y : Fin n → Bool} (h : x ≤ y) : flip y ≤ flip x := by
  intro i
  have := h i
  revert this
  simp only [flip]
  cases x i <;> cases y i <;> simp

lemma expect_flip (μ f : (Fin n → Bool) → ℝ) :
    expect (fun x => μ (flip x)) f = expect μ (fun x => f (flip x)) := by
  unfold expect
  refine Fintype.sum_equiv flipE _ _ fun x => ?_
  show μ (flip x) * f x = μ (flip x) * f (flip (flip x))
  rw [flip_flip]

lemma sum_flip (μ : (Fin n → Bool) → ℝ) : ∑ x, μ (flip x) = ∑ x, μ x :=
  Fintype.sum_equiv flipE _ _ fun _ => rfl

lemma bit_flip (i : Fin n) (x) : bit i (flip x) = 1 - bit i x := by
  cases h : x i <;> simp [bit, flip, h]

/-- NA is preserved by the bitwise complement (@SirMacke). The lemmas on `flip` follow the Lean code
of @SirMacke in the notes on the problem page. -/
lemma na_flip (μ : (Fin n → Bool) → ℝ) (h : NegativelyAssociated μ) :
    NegativelyAssociated fun x => μ (flip x) := by
  intro S f g hf hg df dg
  rw [expect_flip, expect_flip, expect_flip]
  have T := h S (fun x => (-1) * f (flip x)) (fun x => (-1) * g (flip x))
    (fun x y e => by have := hf (flip_anti e); simp only; linarith)
    (fun x y e => by have := hg (flip_anti e); simp only; linarith)
    (fun x y e => by
      simp only; rw [df (x := flip x) (y := flip y) fun i hi => by simp only [flip, e i hi]])
    (fun x y e => by
      simp only; rw [dg (x := flip x) (y := flip y) fun i hi => by simp only [flip, e i hi]])
  rw [expect_smul, expect_smul] at T
  have e : (fun x => (-1) * f (flip x) * ((-1) * g (flip x))) =
      fun x => f (flip x) * g (flip x) := by funext x; ring
  rw [e] at T
  linarith

/-- Orthant bound for zeros. -/
lemma zeros_le (μ : (Fin n → Bool) → ℝ) (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (hNA : NegativelyAssociated μ) (A : Finset (Fin n)) :
    expect μ (fun x => ∏ i ∈ A, (1 - bit i x)) ≤ ∏ i ∈ A, (1 - expect μ (bit i)) := by
  have T := ones_le (fun x => μ (flip x)) (fun x => h0 _) ((sum_flip μ).trans h1) (na_flip μ hNA) A
  simp only [expect_flip, bit_flip] at T
  have one : expect μ (fun _ => (1 : ℝ)) = 1 := by simp [expect, h1]
  have e : ∀ i, expect μ (fun x => 1 - bit i x) = 1 - expect μ (bit i) := fun i => by
    rw [expect_sub, one]
  simpa only [e] using T

lemma amgm3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ ((a + b + c) / 3) ^ 3 := by
  nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (a - c)),
    mul_nonneg hc (sq_nonneg (a - b)), mul_nonneg (add_nonneg (add_nonneg ha hb) hc)
      (add_nonneg (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (b - c))) (sq_nonneg (a - c)))]

/-- One zero: `t` is the mean of the four marginals. -/
lemma numeric4 {t m a b : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (ha : a ≤ t ^ 4) (hb : b ≤ (1 - t) ^ 4)
    (m1 : 4 * t - 1 ≤ m) (m2 : m ≤ 4 * t) : 1 / 4 + 2 * (a + b) - (m - 3 / 2) ^ 2 ≤ 1 := by
  rcases le_total t (3 / 8) with h | h
  · have h1 : (3 / 2 - 4 * t) ^ 2 ≤ (m - 3 / 2) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (t - 1 / 2), mul_nonneg (pow_nonneg t0 3) (by linarith : (0:ℝ) ≤ 2 - t)]
  · rcases le_total t (5 / 8) with h2 | h2
    · have e1 : t ^ 4 ≤ (5 / 8) ^ 4 := pow_le_pow_left₀ t0 h2 4
      have e2 : (1 - t) ^ 4 ≤ (5 / 8) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      nlinarith [sq_nonneg (m - 3 / 2)]
    · have h1 : (4 * t - 5 / 2) ^ 2 ≤ (m - 3 / 2) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (t - 1 / 2),
        mul_nonneg (pow_nonneg (sub_nonneg.mpr t1) 3) (by linarith : (0:ℝ) ≤ 1 + t)]

lemma amgm4 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a * b * (c * d) ≤ ((a + b + c + d) / 4) ^ 4 := by
  have e1 : a * b ≤ ((a + b) / 2) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have e2 : c * d ≤ ((c + d) / 2) ^ 2 := by nlinarith [sq_nonneg (c - d)]
  have e3 : (a + b) / 2 * ((c + d) / 2) ≤ ((a + b + c + d) / 4) ^ 2 := by
    nlinarith [sq_nonneg ((a + b) - (c + d))]
  calc a * b * (c * d) ≤ ((a + b) / 2) ^ 2 * ((c + d) / 2) ^ 2 :=
        mul_le_mul e1 e2 (mul_nonneg hc hd) (sq_nonneg _)
    _ = ((a + b) / 2 * ((c + d) / 2)) ^ 2 := by ring
    _ ≤ (((a + b + c + d) / 4) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) e3 2
    _ = _ := by ring

/-- The numerical inequality: `t` is the mean of three marginals, `p` the fourth one. -/
lemma numeric {p t m a b : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (ha : a ≤ p * t ^ 3) (hb : b ≤ (1 - t) ^ 3) (m1 : 3 * t + p - 1 ≤ m) (m2 : m ≤ 3 * t) :
    1 / 4 + 2 * (a + b) - (m - 3 / 2) ^ 2 ≤ 1 := by
  have t3 : 0 ≤ t ^ 3 := by positivity
  rcases le_total t (1 / 2) with h | h
  · have h1 : (3 / 2 - 3 * t) ^ 2 ≤ (m - 3 / 2) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right p1 t3, sq_nonneg (t - 1 / 2)]
  · rcases le_total (3 * t + p) (5 / 2) with h2 | h2
    · have b1 : (1 - t) ^ 3 ≤ 1 / 8 := by
        have := pow_le_pow_left₀ (sub_nonneg.mpr t1) (by linarith : 1 - t ≤ 1 / 2) 3
        linarith
      have a1 : p * t ^ 3 ≤ 1 / 4 := by
        rcases le_total t (5 / 8) with h3 | h3
        · have : t ^ 3 ≤ 1 / 4 := (pow_le_pow_left₀ t0 h3 3).trans (by norm_num)
          nlinarith
        · have q : p * t ^ 3 ≤ (5 / 2 - 3 * t) * t ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith) t3
          have : (5 / 2 - 3 * t) * t ^ 3 ≤ 1 / 4 := by
            have e : 1 / 4 - (5 / 2 - 3 * t) * t ^ 3 =
                3 * (t ^ 2 - 5 / 12 * t - 1 / 5) ^ 2 + (163 / 240) * (t - 60 / 163) ^ 2 +
                  (1 / 4 - 3 / 25 - (163 / 240) * (60 / 163) ^ 2) := by ring
            nlinarith [sq_nonneg (t ^ 2 - 5 / 12 * t - 1 / 5), sq_nonneg (t - 60 / 163),
              sq_nonneg (t ^ 2 - 5 / 8 * t), sq_nonneg (t - 5 / 8), sq_nonneg (t ^ 2 - 25 / 64)]
          linarith
      nlinarith [sq_nonneg (m - 3 / 2)]
    · have h1 : (3 * t + p - 5 / 2) ^ 2 ≤ (m - 3 / 2) ^ 2 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr p1) t3, mul_nonneg (sub_nonneg.mpr p1) (sub_nonneg.mpr h2),
        sq_nonneg (t - 1 / 2), mul_nonneg (sub_nonneg.mpr t1) (sub_nonneg.mpr h),
        mul_nonneg (sub_nonneg.mpr p1) (sub_nonneg.mpr t1),
        mul_nonneg (mul_nonneg (sub_nonneg.mpr p1) (sub_nonneg.mpr t1)) t0,
        mul_nonneg (mul_nonneg (sub_nonneg.mpr p1) (sub_nonneg.mpr t1)) (sq_nonneg t)]

/-- Core: only the values of `f` in the form of pointwise inequalities are used. -/
theorem variance_le_one_core (μ : (Fin 4 → Bool) → ℝ) (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (hNA : NegativelyAssociated μ) (f : (Fin 4 → Bool) → ℝ)
    (hsq : ∀ x, (f x - 3 / 2) * (f x - 3 / 2) ≤ 1 / 4 * 1 + 2 * (∏ i, bit i x +
      ∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), (1 - bit i x)))
    (hlo : ∀ x, bit 0 x + (bit 1 x + (bit 2 x + bit 3 x)) ≤ f x + 1)
    (hhi : ∀ x, f x ≤ bit 1 x + (bit 2 x + bit 3 x)) : variance μ f ≤ 1 := by
  have one : expect μ (fun _ => (1 : ℝ)) = 1 := by simp [expect, h1]
  have p0 : ∀ i, 0 ≤ expect μ (bit i) := fun i =>
    Finset.sum_nonneg fun x _ => mul_nonneg (h0 x) (bit_mem i x).1
  have p1 : ∀ i, expect μ (bit i) ≤ 1 := fun i => by
    rw [← one]; exact expect_mono h0 fun x => (bit_mem i x).2
  have A := ones_le μ h0 h1 hNA Finset.univ
  have B := zeros_le μ h0 h1 hNA {1, 2, 3}
  have S := expect_mono h0 hsq
  have L := expect_mono h0 hlo
  have H := expect_mono h0 hhi
  rw [expect_add, expect_smul μ (fun _ => (1 : ℝ)), expect_smul, expect_add, one] at S
  rw [expect_add, expect_add, expect_add, expect_add, one] at L
  rw [expect_add, expect_add] at H
  have C : expect μ (fun x => (f x - 3 / 2) * (f x - 3 / 2)) =
      expect μ (fun x => f x * f x) - 3 * expect μ f + 9 / 4 := by
    have : (fun x => (f x - 3 / 2) * (f x - 3 / 2)) =
        fun x => (f x * f x - 3 * f x) + 9 / 4 * 1 := by funext x; ring
    rw [this, expect_add, expect_sub, expect_smul, expect_smul μ (fun _ => (1 : ℝ)), one]; ring
  have eA : ∏ i, expect μ (bit i) =
      expect μ (bit 0) * (expect μ (bit 1) * expect μ (bit 2) * expect μ (bit 3)) := by
    simp only [Fin.prod_univ_four]; ring
  have eB : ∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), (1 - expect μ (bit i)) =
      (1 - expect μ (bit 1)) * (1 - expect μ (bit 2)) * (1 - expect μ (bit 3)) := by
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; ring
  rw [eA] at A
  rw [eB] at B
  have g1 := amgm3 (p0 1) (p0 2) (p0 3)
  have g2 := amgm3 (sub_nonneg.mpr (p1 1)) (sub_nonneg.mpr (p1 2)) (sub_nonneg.mpr (p1 3))
  have N := numeric (p := expect μ (bit 0))
    (t := (expect μ (bit 1) + expect μ (bit 2) + expect μ (bit 3)) / 3) (m := expect μ f)
    (p0 0) (p1 0) (by linarith [p0 1, p0 2, p0 3]) (by linarith [p1 1, p1 2, p1 3])
    (A.trans (mul_le_mul_of_nonneg_left g1 (p0 0)))
    (B.trans (g2.trans_eq (by ring))) (by linarith) (by linarith)
  unfold variance
  rw [C] at S
  nlinarith

/-- Core: only the values of `f` in the form of pointwise inequalities are used. -/
theorem variance_le_one_core4 (μ : (Fin 4 → Bool) → ℝ) (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (hNA : NegativelyAssociated μ) (f : (Fin 4 → Bool) → ℝ)
    (hsq : ∀ x, (f x - 3 / 2) * (f x - 3 / 2) ≤ 1 / 4 * 1 + 2 * (∏ i, bit i x +
      ∏ i, (1 - bit i x)))
    (hlo : ∀ x, bit 0 x + (bit 1 x + (bit 2 x + bit 3 x)) ≤ f x + 1)
    (hhi : ∀ x, f x ≤ bit 0 x + (bit 1 x + (bit 2 x + bit 3 x))) : variance μ f ≤ 1 := by
  have one : expect μ (fun _ => (1 : ℝ)) = 1 := by simp [expect, h1]
  have p0 : ∀ i, 0 ≤ expect μ (bit i) := fun i =>
    Finset.sum_nonneg fun x _ => mul_nonneg (h0 x) (bit_mem i x).1
  have p1 : ∀ i, expect μ (bit i) ≤ 1 := fun i => by
    rw [← one]; exact expect_mono h0 fun x => (bit_mem i x).2
  have A := ones_le μ h0 h1 hNA Finset.univ
  have B := zeros_le μ h0 h1 hNA Finset.univ
  have S := expect_mono h0 hsq
  have L := expect_mono h0 hlo
  have H := expect_mono h0 hhi
  rw [expect_add, expect_smul μ (fun _ => (1 : ℝ)), expect_smul, expect_add, one] at S
  rw [expect_add, expect_add, expect_add, expect_add, one] at L
  rw [expect_add, expect_add, expect_add] at H
  have C : expect μ (fun x => (f x - 3 / 2) * (f x - 3 / 2)) =
      expect μ (fun x => f x * f x) - 3 * expect μ f + 9 / 4 := by
    have : (fun x => (f x - 3 / 2) * (f x - 3 / 2)) =
        fun x => (f x * f x - 3 * f x) + 9 / 4 * 1 := by funext x; ring
    rw [this, expect_add, expect_sub, expect_smul, expect_smul μ (fun _ => (1 : ℝ)), one]; ring
  have eA : ∏ i, expect μ (bit i) = expect μ (bit 0) * expect μ (bit 1) *
      (expect μ (bit 2) * expect μ (bit 3)) := by
    simp only [Fin.prod_univ_four]; ring
  have eB : ∏ i, (1 - expect μ (bit i)) = (1 - expect μ (bit 0)) * (1 - expect μ (bit 1)) *
      ((1 - expect μ (bit 2)) * (1 - expect μ (bit 3))) := by
    simp only [Fin.prod_univ_four]; ring
  rw [eA] at A
  rw [eB] at B
  have g1 := amgm4 (p0 0) (p0 1) (p0 2) (p0 3)
  have g2 := amgm4 (sub_nonneg.mpr (p1 0)) (sub_nonneg.mpr (p1 1)) (sub_nonneg.mpr (p1 2))
    (sub_nonneg.mpr (p1 3))
  have N := numeric4 (m := expect μ f)
    (t := (expect μ (bit 0) + expect μ (bit 1) + expect μ (bit 2) + expect μ (bit 3)) / 4)
    (by linarith [p0 0, p0 1, p0 2, p0 3]) (by linarith [p1 0, p1 1, p1 2, p1 3])
    (A.trans g1) (B.trans (g2.trans_eq (by ring))) (by linarith) (by linarith)
  unfold variance
  rw [C] at S
  nlinarith

end LipschitzNA
