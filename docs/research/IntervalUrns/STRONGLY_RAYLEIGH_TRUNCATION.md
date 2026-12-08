# Strongly Rayleigh Conditioning, Truncation Stability, and Contravariant Fiber Domination

This note accompanies [StronglyRayleighTruncation.lean](StronglyRayleighTruncation.lean), which
proves elementary, zero-Hurwitz conditioning closure, Borcea–Brändén–Liggett (BBL) 2-slice
truncation stability, single-slice stability, and contravariant fiber domination for all
homogeneous Strongly Rayleigh measures (`IsHomogeneousSR d μ`).

## 1. Architecture and Main Theorems

| Theorem / Lemma | Statement | Role |
|---|---|---|
| `deriv_uhp_no_zero`, `iterate_deriv_uhp_no_zero` | If `f : Polynomial ℂ` is nonzero, `m ≤ f.natDegree`, and `f` has no zeros in `ℍ`, then `f^(m)` is nonzero and has no zeros in `ℍ`. | Gauss–Lucas on `ℍ`. |
| `poly_family_eval_zero_ne_zero` | For any polynomial family `p_t(u)` with no zeros in `ℍ` for `‖t‖ < δ`, if `p_0 ≠ 0` and `p_t(0) ≢ 0`, then `p_0(0) ≠ 0`. | **Zero-Hurwitz Constant-Term Stability**: uses only Gauss–Lucas, Vieta identities for `∑ 1/ρ` and `∑ 1/ρ²`, and `IsAlgClosed.exists_root`. |
| `isHomogeneousSR_condZero`, `isHomogeneousSR_condOne` | Pinning any coordinate `e` to `0` or `1` preserves `IsHomogeneousSR` (whenever conditioned total mass is positive). | Elementary conditioning closure on `Finset (Fin N)`. |
| `truncationPair_isHomogeneousSR` | For any block `B` and `k < d`, the 2-slice coupling `(d - k) P_k(z_B) h + (k + 1) P_{k+1}(z_B)` is `IsHomogeneousSR (k + 1)` on `Fin (N + 1)`. | **6-line BBL Truncation Stability** via Gauss–Lucas + UHP inversion (`y ↦ -1/u`). |
| `homogeneousSR_cna1` | Every `IsHomogeneousSR d μ` satisfies `HasCNA1 (subsetToBool d μ)`. | Direct wrapper around `stronglyRayleigh_cna` (`RealStablePolyaSchur.lean`). |
| `homogeneousSR_truncation_mono` | `(μ \| \|T ∩ B\| = k) ⪯_st (μ \| \|T ∩ B\| = k + 1)` on `B` for every increasing `g` on `B`. | Pure SR truncation monotonicity (applying `homogeneousSR_cna1` to `truncationPair_isHomogeneousSR`). |
| `homogeneousSR_slice_isHomogeneousSR` | For every `k ≤ d` with positive slice mass, `(μ \| \|T ∩ B\| = k)` is `IsHomogeneousSR k`. | Conditioning `truncationPair_isHomogeneousSR` on `Fin.last N = 0`. |
| `homogeneousSR_fiber_dom` | `(μ \| \|T ∩ R\| = r + 1) ⪯_st (μ \| \|T ∩ R\| = r)` on `Rᶜ`. | **Contravariant Fiber Domination**, plugging directly into `quotient_monotonicity_of_fiber_dom` (PR #200). |

## 2. How This Connects to Prior PRs

- **Builds on `RealStablePolyaSchur.lean` & `StronglyRayleighGlobalCNA.lean` (PRs #182, #193):**
  Uses `IsHomogeneousSR` and `stronglyRayleigh_cna` directly without re-proving classical Feder–Mihail.
- **Supplies the fiber-domination hypothesis of `QuotientFederMihail.lean` (PR #200) and `FederMihailEfronBridge.lean` (PR #201):**
  `homogeneousSR_fiber_dom` proves the contravariant fiber-domination hypothesis of
  `quotient_monotonicity_of_fiber_dom` universally for all homogeneous Strongly Rayleigh measures
  and all report blocks `R`, yielding `HasQuotientMonotonicity d` for any nonnegative weight `w_R`.
- **Complements open PRs #202 (`StronglyRayleighIntervalNA.lean`) and #203 (`StronglyRayleighLadder.lean`):**
  Provides independent, reusable polynomial-stability and rank-truncation primitives
  (`poly_family_eval_zero_ne_zero`, `truncationPair_isHomogeneousSR`,
  `homogeneousSR_slice_isHomogeneousSR`, `homogeneousSR_fiber_dom`).

## 3. Followup: Frontier A (General Non-Homogeneous Strongly Rayleigh Measures)

The next natural step is **Frontier A**: lifting these results (and the 1-block arbitrary-interval
full NA / 3-block simultaneous interval CNA theorems from homogeneous SR) to **all general
(non-homogeneous) Strongly Rayleigh measures** (`IsStronglyRayleigh`, unified with
`IsHomogeneousSR` in PR #198) via Borcea–Brändén–Liggett symmetric homogenization.
