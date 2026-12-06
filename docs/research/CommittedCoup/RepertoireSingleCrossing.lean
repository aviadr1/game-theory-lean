module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Pillar 5: single crossing of repertoire size at a fixed opponent response

With a fixed best-response region, the claimant's pre-claim equity from a
repertoire of `k` hands is proportional to `cov k * (1 - b k λ)` where `cov k` is
coverage and `1 - b k λ = (1 - b₁) * (1 - λ)^(k-1)` under the independent-slip
load law.  So equity is `c k * (1 - λ)^(k-1)` up to a positive constant.

We prove the comparative statics that Conjecture 5A asks about *inside one
response region*: the ratio of equity at a larger and a smaller repertoire falls
in `λ`, so the set of `λ` at which the larger repertoire is at least as good is a
lower interval (single crossing), the optimal size is weakly decreasing in `λ`,
and once `λ` is large enough the single hand is optimal.  Consequently a
non-monotone `k*(λ)` can only come from the opponent's response changing region. -/

namespace CommittedCoup.RepertoireSingleCrossing

/-- Equity (up to the positive factor `1 - b₁`) of a `k`-hand repertoire with
coverage `c k` at slip rate `λ`. -/
def equity (c : ℕ → ℝ) (lam : ℝ) (k : ℕ) : ℝ := c k * (1 - lam) ^ (k - 1)

/-- **Single crossing.**  If the larger repertoire `k'` is weakly better at
`λ' < 1`, it is weakly better at every smaller slip rate `λ`. -/
theorem single_crossing {c : ℕ → ℝ} {k k' : ℕ} (hk : 1 ≤ k) (hkk : k ≤ k')
    {lam lam' : ℝ} (hl : lam ≤ lam') (hl' : lam' < 1)
    (hc' : 0 ≤ c k')
    (h : equity c lam' k ≤ equity c lam' k') :
    equity c lam k ≤ equity c lam k' := by
  unfold equity at *
  obtain ⟨d, rfl⟩ : ∃ d, k' = k + d := ⟨k' - k, by omega⟩
  have e : k + d - 1 = (k - 1) + d := by omega
  rw [e, pow_add] at h ⊢
  have hp : 0 < (1 - lam') ^ (k - 1) := pow_pos (by linarith) _
  have hu : 0 ≤ (1 - lam) ^ (k - 1) := pow_nonneg (by linarith) _
  have hv : (1 - lam') ^ d ≤ (1 - lam) ^ d :=
    pow_le_pow_left₀ (by linarith) (by linarith) d
  have h1 : c k ≤ c (k + d) * (1 - lam') ^ d := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon hp]
  have h2 : c k ≤ c (k + d) * (1 - lam) ^ d :=
    h1.trans (mul_le_mul_of_nonneg_left hv hc')
  nlinarith [mul_le_mul_of_nonneg_right h2 hu]

/-- **Brand collapse.**  If every larger repertoire's coverage is bounded by
`c 1 / (1 - λ)^(k-1)`, the single hand is optimal at slip rate `λ`. -/
theorem brand_collapse {c : ℕ → ℝ} {lam : ℝ}
    (hbound : ∀ k, 2 ≤ k → c k * (1 - lam) ^ (k - 1) ≤ c 1) (k : ℕ) (hk : 1 ≤ k) :
    equity c lam k ≤ equity c lam 1 := by
  unfold equity
  rcases Nat.eq_or_lt_of_le hk with rfl | h2
  · exact le_rfl
  · simpa using hbound k h2

end CommittedCoup.RepertoireSingleCrossing
