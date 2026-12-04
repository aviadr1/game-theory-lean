import Games.CapSet.Rules

namespace Problems.CapSet.AsymptoticBelowEG

open Games.CapSet

/-- **Open Research Problem — Tightening Ellenberg–Gijswijt's Asymptotic Base**:
Ellenberg and Gijswijt (2017) proved `r₃(n) = O(c^n)` with asymptotic base
`c = min_{x > 0} (1 + x + x²) / x^(2/3) ≈ 2.7551046`.
Proving an upper bound with exponential base `2.755` (`1000^n * |S| ≤ C * 2755^n`)
strictly improves Ellenberg–Gijswijt's breakthrough. -/
def statement : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ (n : Nat) (S : List (Vec n)),
    IsCapSet n S → 1000 ^ n * S.length ≤ C * 2755 ^ n

end Problems.CapSet.AsymptoticBelowEG
