# Goldman's Theorem 3 and the Full Two-Block `PF₂` Square for All Strongly Rayleigh Measures

**Lean module**: [`StronglyRayleighGoldmanTwoBlocks.lean`](StronglyRayleighGoldmanTwoBlocks.lean)
**Main theorems**:
- `stronglyRayleigh_two_blocks_pf2_rr2`: full `[0, 1]²` `PF₂` square for all Strongly Rayleigh measures
- `stronglyRayleigh_goldman_theorem3`: Goldman's Theorem 3 for all Strongly Rayleigh measures (corollary at `α₁ = α₂ = 0`)
- `srA1Root_mono_insert` / `srA1Root_mono_union`: the root-monotonicity engine on general Strongly Rayleigh measures

## What is proved

For **every** Strongly Rayleigh measure `μ : (Fin n → Bool) → ℝ` (homogeneous or non-homogeneous — including non-determinantal Strongly Rayleigh measures such as symmetric exclusion processes), **every** pair of distinct elements `e ≠ f`, **every** pair of disjoint blocks `R₁, R₂ ⊆ [n] \ {e, f}`, and **every** pair of `PF₂` lower-cutoff weights `α₁, α₂ ∈ [0, 1]`:
$$
p_{00}(\alpha_1, \alpha_2)\, p_{11}(\alpha_1, \alpha_2) \;\le\; p_{10}(\alpha_1, \alpha_2)\, p_{01}(\alpha_1, \alpha_2),
$$
where
$$
p_{b_e b_f}(\alpha_1, \alpha_2) \;=\; \sum_{\substack{\omega \in \{0, 1\}^n \\ \omega_e = b_e,\, \omega_f = b_f}}
\mu(\omega)\, \mathbf{1}_{\omega \cap R_1 \ne \emptyset}^{(\alpha_1)}\, \mathbf{1}_{\omega \cap R_2 \ne \emptyset}^{(\alpha_2)},
\qquad
\mathbf{1}_{E}^{(\alpha)} := \begin{cases} 1 & \text{if } E, \\ \alpha & \text{otherwise.} \end{cases}
$$

Setting `α₁ = α₂ = 0` yields **Goldman's Theorem 3 for all Strongly Rayleigh measures**: conditioning on the two simultaneous non-Pólya–Schur events `|ω ∩ R₁| ≥ 1` and `|ω ∩ R₂| ≥ 1` preserves negative correlation between `e` and `f`.

Previously, Goldman (arXiv:2005.12824, Theorem 3) proved this only for determinantal point processes (via the CS decomposition for two subspaces), and [`DetGoldmanTwoBlocks.lean`](DetGoldmanTwoBlocks.lean) (PR #216) gave a matrix root-monotonicity proof for all determinantal measures. The proof here removes matrices, determinants, and homogeneity entirely: the root-monotonicity mechanism lives natively on real-stable multilinear generating polynomials.

## Proof architecture (5 steps, zero matrices)

Let `B := ([n] \ {e, f}) \ (R₁ ∪ R₂)` and `c₁ := 1 - α₁`, `c₂ := 1 - α₂`. For any subset `S ⊆ [n] \ {e, f}`, define the diagonal quadratic
$$
Q_S(t) := g_\mu(z)\big|_{z_e = z_f = t,\; z_k = \mathbf{1}_{k \in S}},
$$
and the `k = 1` difference quadratic `F₁(t; B, R₁, c₁) := Q_{B ∪ R₁}(t) - c₁ Q_B(t)`.

1. **All-real multilinear Rayleigh (`srRayleigh_all_real`)**: For any Strongly Rayleigh measure `μ`, any `i ≠ j`, and **any** real point `x : Fin n → ℝ` (including negative coordinates `t < 0`), the Rayleigh inequality `a d ≤ b c` holds. Proved directly from HPP stability by taking `u = i`, `v_ε = -(a_ε + i b_ε)/(c_ε + i d_ε) ∈ ℍ` along `x_k + i ε`.
2. **Wronskian & single-element root shift (`diagQuad_wronskian_nonneg`, `diagRoot_mono_insert`)**: Summing `srRayleigh_all_real` on `(e, j)` and `(f, j)` gives `Q_S'(t)(Q_{S ∪ {j}}(t) - Q_S(t)) - Q_S(t)(Q_{S ∪ {j}}'(t) - Q_S'(t)) ≥ 0` for all `t ∈ ℝ`. Consequently the smaller root `r(S)` of `Q_S` satisfies `r(S ∪ {j}) ≤ r(S)` (handling double roots by taking `t → r(S)⁻`).
3. **Telescoped Rayleigh ratio (`rayleigh_ratio_antitone`)**: For any `t < r(B ∪ R₁)`, every intermediate `Q_{B ∪ S}(t)` is strictly positive (`S ⊆ R₁`). Applying `srRayleigh_all_real` on `(j, v)` and telescoping over `j ∈ R₁` gives
   $$
   \frac{Q_{B \cup R_1 \cup \{v\}}(t) - Q_{B \cup R_1}(t)}{Q_{B \cup R_1}(t)}
   \;\le\;
   \frac{Q_{B \cup \{v\}}(t) - Q_B(t)}{Q_B(t)}.
   $$
4. **Core root monotonicity & univariate ULC (`srA1Root_mono_insert`, `F2_disc_nonneg_sr`)**: Since `a₁(B) ≤ r(B ∪ R₁)`, letting `t → a₁(B)⁻` yields `F₁(a₁(B); B ∪ {v}, R₁, c₁) ≤ 0`, hence `a₁(B ∪ {v}) ≤ a₁(B)` and by induction `a₁(B ∪ R₂) ≤ a₁(B)`. Evaluating `F₂(t) := F₁(t; B ∪ R₂, R₁, c₁) - c₂ F₁(t; B, R₁, c₁)` at `t = a₁(B ∪ R₂)` gives `F₂(t₀) ≤ 0`, hence the univariate discriminant inequality `4 p₀₀ p₁₁ ≤ (p₁₀ + p₀₁)²`.
5. **External-field lift & Möbius perturbation (`isStronglyRayleigh_extFieldEF`, `isStronglyRayleigh_mobiusEF`, `stronglyRayleigh_two_blocks_pf2_rr2`)**: Rescaling `(z_e, z_f) ↦ (λ z_e, λ⁻¹ z_f)` with `λ = √(p₀₁ / p₁₀)` preserves Strong Rayleigh and lifts `4 p₀₀ p₁₁ ≤ (p₁₀ + p₀₁)²` to `p₀₀ p₁₁ ≤ p₁₀ p₀₁`. Degenerate cases (`p₂(B) = 0` or `α₁ ∈ {0, 1}`) are handled by the Strong-Rayleigh-preserving perturbation `srMobiusEF ε e f (srShift n ε μ)` as `ε → 0⁺`.

## Scope and open frontier toward Chan's Question 7.1

- **What this closes**: The `k = 2` rung of the Strongly Rayleigh `PF₂` ladder for two single-element probes `e, f` and two disjoint lower-cutoff (`|ω ∩ R_r| ≥ 1`, weighted by `α_r ∈ [0, 1]`) blocks `R₁, R₂`, for **all** Strongly Rayleigh measures without any determinantal or homogeneity assumption.
- **What remains open**:
  1. `k ≥ 3` simultaneous blocks (Goldman's Conjecture for `k = 3`, and general `k` toward the full ladder).
  2. Multi-element probe blocks `(A, B)` with higher-rank minors `(i₁, j₁) < (i₂, j₂)` and general two-sided intervals `[L_r, U_r]`.
