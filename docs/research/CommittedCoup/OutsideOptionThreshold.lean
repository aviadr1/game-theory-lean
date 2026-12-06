module

public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Pillar 3B: a two-supplier outside option and the switching threshold

A buyer holds an incumbent A, whose defect has prior probability `π`, and can switch to a
rival C. C defects with probability `a` if A defects and `b` otherwise, so the dependence is
`δ = b - a` (negative association of defects when `δ > 0`) and C's marginal defect rate is
`c = π a + (1 - π) b`. After data that leaves A defective with probability `q`, switching is
better exactly when `q > q a + (1 - q) b`, that is when `q > θ`, `θ = b / (1 + δ)`.
With `δ = 0` the threshold is the independent benchmark `c`.

The threshold moves from the benchmark by `δ (π - θ)`: negative dependence raises the
threshold only when the incumbent's prior defect rate exceeds the threshold, and lowers it
otherwise. So "stronger negative dependence strictly raises the threshold" holds only on that
side of `π = θ`. -/

namespace CommittedCoup.OutsideOption

/-- Switching beats staying exactly when `q` exceeds `b / (1 + b - a)`. -/
theorem switch_iff (a b q : ℚ) (h : 0 < 1 + b - a) :
    q * a + (1 - q) * b < q ↔ b / (1 + b - a) < q := by
  have e : q * (1 + b - a) - b = q - (q * a + (1 - q) * b) := by ring
  rw [div_lt_iff₀ h]; constructor <;> intro h' <;> linarith

/-- The shift of the threshold from the independent benchmark. -/
theorem threshold_shift (π a b : ℚ) (h : 0 < 1 + b - a) :
    b / (1 + b - a) - (π * a + (1 - π) * b) =
      (b - a) * (π - b / (1 + b - a)) := by
  field_simp
  ring

end CommittedCoup.OutsideOption
