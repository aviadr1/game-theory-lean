import research.LipschitzNegativeAssociation.Definitions

/-!
# Covariance of one bit with an increasing function

`Cov(X_i, g) ≤ p_i (1 - p_i) E[D_i g]` for an increasing `g` of all the bits.
-/

namespace LipschitzNA

variable {n : ℕ}

/-- For a negatively associated law and an increasing `g` of ALL coordinates,
`Cov(X_i, g) ≤ p_i (1 - p_i) E[D_i g]`. -/
theorem cov_bit_le (μ : (Fin n → Bool) → ℝ) (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (hNA : NegativelyAssociated μ) (g : (Fin n → Bool) → ℝ) (hg : Monotone g) (i : Fin n) :
    expect μ (fun x => bit i x * g x) - expect μ (bit i) * expect μ g ≤
      expect μ (bit i) * (1 - expect μ (bit i)) * expect μ (disc i g) := by
  have mb : Monotone (bit i) := by
    intro x y h
    have := h i
    unfold bit
    revert this
    cases x i <;> cases y i <;> simp
  have db : DependsOn (bit i) ({i} : Set (Fin n)) := by
    intro x y h
    simp only [bit, h i rfl]
  have T := hNA {i} _ _ mb (mono_section g hg i true) db (dep_section g i true)
  have F := hNA {i} _ _ mb (mono_section g hg i false) db (dep_section g i false)
  have up : ∀ x : Fin n → Bool, ∀ b, x i = b → Function.update x i b = x := by
    intro x b h; subst h; exact Function.update_eq_self i x
  have e1 : (fun x => bit i x * g x) = fun x => bit i x * g (Function.update x i true) := by
    funext x
    cases h : x i
    · simp [bit, h]
    · rw [up x true h]
  have e2 : g = fun x => g (Function.update x i true) -
      (disc i g x - bit i x * disc i g x) := by
    funext x
    cases h : x i
    · simp only [bit, h, disc]; rw [up x false h]; simp
    · simp only [bit, h, disc]; rw [up x true h]; simp
  have e3 : expect μ (fun x => bit i x * disc i g x) =
      expect μ (fun x => bit i x * g (Function.update x i true)) -
        expect μ (fun x => bit i x * g (Function.update x i false)) := by
    rw [← expect_sub]; congr 1; funext x; simp only [disc]; ring
  have e4 : expect μ (disc i g) = expect μ (fun x => g (Function.update x i true)) -
      expect μ (fun x => g (Function.update x i false)) := by
    rw [← expect_sub]; rfl
  have e5 : expect μ g = expect μ (fun x => g (Function.update x i true)) -
      (expect μ (disc i g) - expect μ (fun x => bit i x * disc i g x)) := by
    rw [← expect_sub, ← expect_sub]; exact congrArg _ e2
  have p0 : 0 ≤ expect μ (bit i) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (h0 x) (bit_mem i x).1
  have p1 : expect μ (bit i) ≤ 1 := by
    rw [← h1]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (h0 x) (bit_mem i x).2
  rw [e1, e5, e4, e3]
  nlinarith [mul_le_mul_of_nonneg_left T (sub_nonneg.mpr p1), mul_le_mul_of_nonneg_left F p0]

/-- The same for `f = ∑ a_i X_i` with `a_i ≥ 0`. -/
theorem cov_linear_le (μ : (Fin n → Bool) → ℝ) (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (hNA : NegativelyAssociated μ) (g : (Fin n → Bool) → ℝ) (hg : Monotone g)
    (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    expect μ (fun x => (∑ i, a i * bit i x) * g x) -
        expect μ (fun x => ∑ i, a i * bit i x) * expect μ g ≤
      ∑ i, a i * (expect μ (bit i) * (1 - expect μ (bit i)) * expect μ (disc i g)) := by
  have s1 : expect μ (fun x => (∑ i, a i * bit i x) * g x) =
      ∑ i, a i * expect μ (fun x => bit i x * g x) := by
    simp only [expect, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have s2 : expect μ (fun x => ∑ i, a i * bit i x) = ∑ i, a i * expect μ (bit i) := by
    simp only [expect, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [s1, s2, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have := mul_le_mul_of_nonneg_left (cov_bit_le μ h0 h1 hNA g hg i) (ha i)
  linarith

end LipschitzNA
