module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

namespace CommittedCoup.TellComparison

/-- Probability of nervous output when the postprocessor emits it with
probability u on steady input and v on nervous input. -/
def channel (u v p : ℝ) : ℝ := u + (v-u)*p

/-- Two distinct unchanged performances force a binary channel to be the identity. -/
theorem rigidity (u v a c : ℝ) (hne : a ≠ c)
    (ha : channel u v a = a) (hc : channel u v c = c) :
    u = 0 ∧ v = 1 := by
  unfold channel at *
  have eq : ((v-u)-1)*(a-c) = 0 := by linarith
  have slope := (mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr hne)
  have one : v-u = 1 := by linarith
  rw [one] at ha
  constructor <;> linarith

/-- Keep the input with probability s and otherwise emit a fresh tell of rate h. -/
def thin (s h p : ℝ) : ℝ := s*p + (1-s)*h

theorem retuned_truth {s l h a : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hl : l ≤ a) (ha : a ≤ h) :
    l ≤ thin s h a ∧ thin s h a ≤ h := by
  unfold thin
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr ha)]
  · nlinarith [mul_nonneg hs (sub_nonneg.mpr ha)]

/-- An interpolation parameter that simulates the smaller false-claim rate. -/
theorem retuned_bluff {h b₁ b₂ : ℝ} (hb : h ≤ b₁) (hle : b₁ ≤ b₂) :
    ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ thin s h b₂ = b₁ := by
  rcases eq_or_lt_of_le (hb.trans hle) with heq | hlt
  · exact ⟨0, by norm_num, by norm_num, by simp [thin]; linarith⟩
  · have hd : 0 < b₂-h := sub_pos.mpr hlt
    let s := (b₁-h)/(b₂-h)
    have he : s*(b₂-h) = b₁-h := div_mul_cancel₀ _ (ne_of_gt hd)
    exact ⟨s, div_nonneg (sub_nonneg.mpr hb) hd.le,
      (div_le_one hd).mpr (by linarith), by unfold thin; nlinarith [he]⟩

end CommittedCoup.TellComparison
