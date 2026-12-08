# Exact Counterexamples to Scalar Root-Endpoint Monotonicity for Two-Sided Intervals `[1, 3]`

**Lean module**: `IntervalRootMonoCounterexamples.lean`
**Main theorems**:
- `counterexample_a1_interval_13`: exact 7-element 4-particle SEP where adding `v = 6` to `B = ∅` moves the smaller root `a₁` strictly right (`-2 < -1 - √2 / 2`).
- `counterexample_b1_interval_13`: exact 8-element 4-particle SEP where adding `v = 7` to `B = {6}` moves the larger root `b₁` strictly right (`-1 < -4 + √10`).

## Why this matters

In `StronglyRayleighGoldmanTwoBlocks.lean` (PR #217), Goldman's Theorem 3 and the full `[0, 1]²` `PF₂` square for all Strongly Rayleigh measures are proved via **scalar root monotonicity** `a₁(B ∪ {v}) ≤ a₁(B)` for one-sided lower cutoffs `|ω ∩ R₁| ≥ 1` (and by complementation, `b₁(B ∪ {v}) ≤ b₁(B)` holds for one-sided upper cutoffs).

These two exact, machine-checked counterexamples prove that once `R₁` carries the non-stability-preserving **two-sided interval** `[1, 3]` on 4 elements, **neither** endpoint `a₁` **nor** `b₁` is monotone in `B`:

| Counterexample | Ground set | Measure (4-particle SEP, `p = 1/2` swaps) | `B` vs `B ∪ {v}` | Exact quadratics | Root violation |
|---|---|---|---|---|---|
| `counterexample_a1_interval_13` | `n = 7`, `R₁ = {2,3,4,5}` | `T₀ = {1,3,4,5}`, swaps `(6,0), (1,2), (6,4), (0,3)` | `∅` vs `{6}` | `F₁(∅) = (1/4)t + (1/8)t²`, `F₁({6}) = 1/8 + (1/2)t + (1/4)t²` | `a₁(∅) = -2 < -1 - √2/2 = a₁({6})` (inward nesting) |
| `counterexample_b1_interval_13` | `n = 8`, `R₁ = {2,3,4,5}` | `T₀ = {2,3,4,6}`, swaps `(7,0), (7,3), (0,2), (0,5), (4,1)` | `{6}` vs `{6,7}` | `F₁({6}) = 3/16 + (1/4)t + (1/16)t²`, `F₁({6,7}) = 3/8 + (1/2)t + (1/16)t²` | `b₁({6}) = -1 < -4 + √10 = b₁({6,7})` (outward nesting) |

Consequently, proving full two-sided interval `RR₂` (`[L₁, U₁] × [L₂, U₂]`) for general Strongly Rayleigh measures requires a **non-endpoint** invariant (such as the Lagrange–Cauchy–Binet / exterior-square mechanism proved for determinantal measures in `DetAllDegTwoBlockPF2.lean`, PR #218, or a polynomial/total-positivity analogue for non-determinantal measures).
