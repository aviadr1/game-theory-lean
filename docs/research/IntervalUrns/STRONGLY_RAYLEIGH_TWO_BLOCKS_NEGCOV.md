# Multi-Probe Two-Block `PF₂` Negative Covariance & Goldman's Theorem 3 for All Strongly Rayleigh Measures

**Lean module**: `StronglyRayleighTwoBlocksNegCov.lean`
**Main theorems**:
- `negCov_of_rr2_table`: exact 2D `RR₂` → negative covariance bridge for any finite table `M` and monotone functions `f, g : ℕ → ℝ`
- `stronglyRayleigh_two_blocks_pf2_negCov`: unconditional multi-probe two-block `PF₂` negative covariance for **every** Strongly Rayleigh measure `μ : (Fin n → Bool) → ℝ`
- `stronglyRayleigh_goldman_theorem3_negCov`: Goldman's Theorem 3 multi-probe negative association (`|ω ∩ R₁| ≥ 1`, `|ω ∩ R₂| ≥ 1`) for **every** Strongly Rayleigh measure and **every** pair of monotone functions `f, g : ℕ → ℝ`

## What is proved

For **every** Strongly Rayleigh measure `μ : (Fin n → Bool) → ℝ` (homogeneous or non-homogeneous, determinantal or non-determinantal — including symmetric exclusion processes), **every** tuple of pairwise disjoint subsets `A, B, R₁, R₂ ⊆ Fin n`, **every** `α₁, α₂ ∈ [0, 1]`, and **every** pair of monotone increasing functions `f, g : ℕ → ℝ`:
$$\operatorname{Cov}_{\mu_{\alpha_1, \alpha_2}}\!\bigl(f(|\omega \cap A|),\, g(|\omega \cap B|)\bigr) \;\le\; 0,$$
where $\mu_{\alpha_1, \alpha_2}(\omega) = \mu(\omega)\, \mathbf{1}_{\omega \cap R_1 \ne \emptyset}^{(\alpha_1)}\, \mathbf{1}_{\omega \cap R_2 \ne \emptyset}^{(\alpha_2)}$.

The proof combines `stronglyRayleigh_two_blocks_pf2_multiProbe_rr2` (PR #221) with the exact 4-fold symmetrized `RR₂` covariance identity (`negCov_of_rr2_table`):
$$4\bigl(E[f]E[g] - E[fg]Z\bigr) = \sum_{i_1, i_2}\sum_{j_1, j_2} (f(i_2) - f(i_1))(g(j_2) - g(j_1))\bigl(M(i_1, j_2) M(i_2, j_1) - M(i_1, j_1) M(i_2, j_2)\bigr) \ge 0.$$
