# All-`n` General-`PF₂` `RR₂` and Simultaneous Negative Association for Degree-3 Determinantal Measures

**Lean module**: `DetDeg3AllNPF2.lean`
**Main theorems**:
- `adj3_weighted_psd_of_sum_eq_one`: exact $3 \times 3$ adjugate–Loewner matrix inequality for any finite partition of the identity `∑ r ∈ s, A r = 1` and any `0 ≤ γ r ≤ α r ≤ 1`
- `det3_allN_pf2_minor0011`: unconditional all-`n` general-`PF₂` `(0, 0) < (1, 1)` minor for all degree-3 determinantal measures (`detTensor 3 X`)
- `det3_allN_pf2RR2`: full `PF2RR2 3 n` (all minors `(i₁, j₁) < (i₂, j₂)` and all general `PF₂` weights on all `n` blocks simultaneously) for all degree-3 determinantal measures
- `det3_allN_pf2_cna`: full simultaneous general-`PF₂` conditional negative association (`negCovCounts 3`) for all degree-3 determinantal measures

## What is proved

For **every** `n : ℕ`, **every** tuple of $3 \times 3$ real matrices `X : Fin n → Matrix (Fin 3) (Fin 3) ℝ` (non-commuting, arbitrary ranks, no non-degeneracy assumption), **every** pair of distinct blocks `u ≠ v`, and **every** `n`-tuple of arbitrary `PF₂` weight sequences `w : Fin n → ℕ → ℝ`:
1. **Full `RR₂` of the `(u, v)` marginal table (`det3_allN_pf2RR2`)**:
   $$M(i_1, j_1) M(i_2, j_2) \;\le\; M(i_1, j_2) M(i_2, j_1) \qquad \forall i_1 \le i_2,\; j_1 \le j_2.$$
2. **Full simultaneous general-`PF₂` CNA (`det3_allN_pf2_cna`)**: for any disjoint `I, J ⊆ Fin n`, any monotone increasing `f, g`, and any `n`-tuple of `PF₂` weights `w` (including arbitrary intervals `[L_r, U_r]`, truncated Gaussians, binomials, and general non-indicator log-concave sequences simultaneously on all `k = n - 2` background blocks),
   $$\operatorname{Cov}_{\mu_w}\bigl(f(c|_I),\, g(c|_J)\bigr) \;\le\; 0.$$

Previously, `DetAllDegTwoBlockPF2.lean` (PR #218) proved full `PF2RR2` and full CNA at degree 3 only for `n = 4` (`k = 2` background blocks) via simultaneous congruence diagonalization of two PSD matrices. For `n ≥ 5` (`k ≥ 3` non-commuting background blocks), simultaneous diagonalization is impossible. Here we remove the `n = 4` restriction completely using a basis-free $3 \times 3$ adjugate–Loewner matrix inequality.

## Proof architecture

1. **Basis-free $3 \times 3$ adjugate–Loewner inequality (`adj3_weighted_psd_of_sum_eq_one`)**:
   After congruence normalizing `B := ∑_{r ∈ S} A_r = I_3` (where `A_r = X_rᵀ X_r ⪰ 0` and `S = univ \ {u, v}`) and rescaling positive `PF₂` weights to `w_r = (1, 1, α_r, α_r γ_r)` with `0 ≤ γ_r ≤ α_r ≤ 1` (`c_r := 1 - α_r ∈ [0, 1]`):
   - Let `E := ∑_{r ∈ S} c_r adj(A_r) ⪰ 0` and `G := I_3 - E`.
   - Exact $3 \times 3$ adjugate expansion (`adj3_one_sub`):
     $$\operatorname{adj}(I_3 - E) \;=\; (1 - \operatorname{tr} E)\, I_3 + E + \operatorname{adj}(E).$$
   - Superadditivity of `adj` on $3 \times 3$ PSD matrices (`adj3_add_gram_sos`, `adj3_sum_psd_ge`):
     $$v^T\bigl(\operatorname{adj}(P^T P + Q^T Q) - \operatorname{adj}(P^T P) - \operatorname{adj}(Q^T Q)\bigr) v \;=\; \sum_{a, b = 0}^2 \det[P_a, Q_b, v]^2 \;\ge\; 0,$$
     giving $\operatorname{adj}(E) \succeq \sum_{r \in S} c_r^2 \det(A_r) A_r$.
   - Single-matrix cubic Loewner bound (`adj3_single_psd_bound`): for any $0 \preceq A \preceq I_3$ and $c \in [0, 1]$,
     $$c \operatorname{adj}(A) + c^2 \det(A)\, A - (c + c^2)\det(A)\, I_3 \;=\; c \operatorname{adj}(A)(I_3 - A)(I_3 - c A) \;\succeq\; 0.$$
   - Summing over `r ∈ S` and using `3 c_r - (1 - α_r γ_r) ≤ c_r + c_r^2` (since `γ_r ≤ α_r`) gives
     $$\operatorname{adj}(G) \;\succeq\; Z \cdot I_3,$$
     where `Z = 1 - ∑ c_r tr(adj(A_r)(I_3 - A_r)) - ∑ (1 - α_r γ_r) det(A_r)`.
2. **3D Lagrange–Adjugate bridge (`lagrange_adj3`, `det3_bivar_gram_coeffs`, `det3_allN_normalized_minor`)**:
   Using `(xᵀ G x)(yᵀ G y) - (xᵀ G y)² = (x × y)ᵀ adj(G) (x × y) ≥ Z ‖x × y‖²` and summing over the rows of `X_u` and `X_v` yields `M(0, 0) M(1, 1) ≤ M(1, 0) M(0, 1)` for all nonsingular `B`, and for all `X` by continuity as `X_{r₀} + ε I_3 → X_{r₀}`.
3. **Full `PF₂` weight cases & upgrade to all minors (`det3_allN_pf2_minor0011`, `det3_allN_pf2RR2`, `det3_allN_pf2_cna`)**:
   - Let `L := {r ∈ S | w r 0 = 0}`.
     - `|L| = 0`: rescale `X_r ↦ √(w_r(1)/w_r(0)) X_r` and apply `det3_allN_normalized_minor`.
     - `|L| = 1`: replace all `r ∈ S \ {r₀}` by their exponential tangents `w_r(0)(w_r(1)/w_r(0))^k` (`IsPSMult 3`) and apply rung `k = 1` (`pf2TiltRR2_one 3 n`).
     - `|L| ≥ 2`: `M(1, 1) = 0` by degree counting.
   - The remaining adjacent minors `(1,0)<(2,1)` and `(0,1)<(1,2)` are degree-2 unit-box reductions (`pf2TiltRR2_zero`), and the non-adjacent `(0,0)<(2,1)` and `(0,0)<(1,2)` minors follow by chaining with exact zero-entry handling via nonsingular perturbation `X_r + ε I_3 → X_r`.
   - `negCovCounts_of_pf2RR2` lifts `det3_allN_pf2RR2` to `det3_allN_pf2_cna`.
