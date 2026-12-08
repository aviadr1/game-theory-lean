# Frontier B: Multi-Block Simultaneous Arbitrary-Interval & `PF₂` CNA for Strongly Rayleigh Measures

This note accompanies [StronglyRayleighMultiInterval.lean](StronglyRayleighMultiInterval.lean),
which advances **Frontier B** (`PF2TiltRR2 d n k` for `k ≥ 2`, introduced in PR #203
`StronglyRayleighLadder.lean`), breaking through the `n = 3` (`k = 1`) barrier of PR #203 using
an elementary **Exponential Tangent Upper Envelope** that plugs directly into the existing
`count_law_NA_of_rr2` catapult (`CoupConjectures.lean`) and `StronglyRayleighLadder.lean`.

## 1. Main Proved Theorems

| Theorem | Scope | Statement |
|---|---|---|
| `top_diag_adjacent_rr2_all_k` | All `d`, all `n`, all `k = n - 2` | Under arbitrary `PF₂` weights on **all `n` blocks simultaneously**, every top-diagonal adjacent `2 × 2` minor (`i₁ + j₁ + 2 = d`) of the `(u, v)` marginal table satisfies `RR₂`. |
| `pf2TiltRR2_deg2_all_n` | `d = 2`, all `n`, `k = n - 2` | Proves `PF2TiltRR2 2 n (n - 2)` unconditionally. |
| `stronglyRayleigh_deg2_all_n_pf2_cna` / `stronglyRayleigh_deg2_all_n_interval_cna` | `d = 2`, all `n`, all `N` | **Unconditional all-`n`-block simultaneous `PF₂` / arbitrary-interval full CNA** (`negCovCounts 2`) for every degree-2 homogeneous Strongly Rayleigh measure (plugging `pf2TiltRR2_deg2_all_n` directly into PR #203's `srBlockLaw_pf2_cna_of_pf2TiltRR2`). |
| `tensor_deg3_4block_interval_rr2` | `d = 3`, `n = 4` (`k = 2`) | Every `2 × 2` minor of the `(u, v)` marginal table under **any four simultaneous arbitrary intervals** `L r ≤ x r ≤ U r` (`r : Fin 4`) satisfies `RR₂` for every nonnegative `RealStable` `T : SymTensor 3 4`. |
| `stronglyRayleigh_deg3_4block_simultaneous_interval_cna` | `d = 3`, `n = 4`, all `N` | **Unconditional 4-block simultaneous arbitrary-interval full CNA** (`negCovCounts 3`) for every degree-3 homogeneous Strongly Rayleigh measure (determinantal and non-determinantal alike, e.g. SEP), wired directly into `count_law_NA_of_rr2`. |

## 2. Mechanism and Scope Boundary (Where the Current Field Stops)

- **Why no new external field was needed here:**
  For any `PF₂` weight `w` with `w(0) > 0`, the exponential tangent `w̃(m) = w(0) (w(1)/w(0))^m`
  is a Pólya–Schur multiplier (`isPSMult_exp`) that agrees *exactly* with `w` on `{0, 1}` and
  *upper-bounds* `w(2)` by log-concavity (`w(0) w(2) ≤ w(1)²`). On any top-diagonal adjacent minor
  (`i₁ + j₁ + 2 = d`), the remaining blocks have total count `0` at `(i₁+1, j₁+1)`, `1` at
  `(i₁, j₁+1)` and `(i₁+1, j₁)`, and `2` at `(i₁, j₁)`. Thus replacing every `w_r` (`r ∉ {u, v}`)
  by `w̃_r` leaves three corners unchanged, only increases the negative corner `(i₁, j₁)`, and
  reduces immediately to rung `k = 0` (`pf2TiltRR2_zero`, PR #203).
- **For `d = 3, n = 4` with arbitrary intervals:**
  Every non-trivial minor is either top-diagonal (handled by `top_diag_adjacent_rr2_all_k`) or
  reduces by exact case analysis on the four corners to either a vanishing corner (`M 0 0 = 0` or
  `M i₂ j₂ = 0`) or replacing one of the two intervals by constant `1` (reducing directly to rung
  `k = 1`, `pf2TiltRR2_one 3 4`).
- **Sharp boundary (what remains open on Frontier B):**
  1. **`d = 3, n = 4` with general (non-indicator) `PF₂` weights (`PF2TiltRR2 3 4 2`)**:
     All pairs `(w₁, w₂)` reduce to the 2-parameter square `w₁ = (a, 1, 1, 1)`, `w₂ = (b, 1, 1, 1)`
     with `(a, b) ∈ [0, 1]²`. Our method proves all four edges (`a ∈ {0, 1}` or `b ∈ {0, 1}`), and
     adversarial hill-climbing (15,000+ steps across real/Hermitian PSD and SEP) found 0 violations
     on `[0, 1]²`, while also confirming that `f(a, b)` can dip slightly below boundary midpoints
     (`-7.9e-3`), so a pure boundary-minimum argument does not close the interior `(0, 1)²`.
  2. **`d ≥ 4, n = 4` with two simultaneous two-sided intervals (e.g. `[1, 2] × [1, 2]`)**:
     0 violations across 1,600+ SEP and determinantal tests; requires a new mechanism beyond
     exponential tangent envelopes and second-order `2 × 2` Rayleigh-matrix identities.
