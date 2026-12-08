# All-Degree ($d \ge 2$) Two-Background-Block General-$\mathrm{PF}_2$ $\mathrm{RR}_2$ Minor & Goldman's Theorem 3

Companion note to `DetAllDegTwoBlockPF2.lean` (`IntervalUrns.DetAllDegTwoBlockPF2`).

## 1. Main Proved Theorems

All results compile in Lean 4 with **zero errors, zero warnings, zero `sorry`**, and depend only on standard axioms `[propext, Classical.choice, Quot.sound]`:

| Theorem | Scope | Statement |
| --- | --- | --- |
| `det_4block_allDeg_pf2_minor0011` | All $d \ge 2$, $n = 4$ ($k = 2$ non-commuting background blocks), **all** $\mathrm{PF}_2$ weights $w_2, w_3$ | For **every** 4-tuple of $d \times d$ real matrices $X : \mathrm{Fin}\,4 \to M_d(\mathbb{R})$ (forming arbitrary non-commuting PSD matrices $A_j = X_j^T X_j$), every distinct $u, v, r_0, r_1$, and every pair of $\mathrm{PF}_2$ weights $w_2, w_3 : \mathbb{N} \to \mathbb{R}$, the $(u, v)$ marginal table $M$ of `tensorCountLaw (detTensor d X)` weighted by $w_2$ on $r_0$ and $w_3$ on $r_1$ satisfies $M(0, 0) M(1, 1) \le M(1, 0) M(0, 1)$. |
| `goldman_thm3_allDeg` | All $d \ge 2$, $n = 4$ ($k = 2$), **all** simultaneous boxes $[L_2, U_2] \times [L_3, U_3]$ (including $[1, d] \times [1, d]$) | Explicit specialization resolving Goldman's Theorem 3 for all degrees $d \ge 2$ and arbitrary non-commuting PSD matrices $A_0, A_1, A_2, A_3$. |
| `det3_4block_pf2RR2` | $d = 3$, $n = 4$ ($k = 2$), **all** simultaneous general $\mathrm{PF}_2$ weights | Proves `PF2RR2 3 4 (tensorCountLaw (detTensor 3 X))` for every $X : \mathrm{Fin}\,4 \to M_3(\mathbb{R})$ (combining `det_4block_allDeg_pf2_minor0011` at $d = 3$ with `top_diag_adjacent_rr2_all_k` from PR #207). |
| `det3_4block_pf2_cna` | $d = 3$, $n = 4$ ($k = 2$), **all** simultaneous general $\mathrm{PF}_2$ weights | Plugs `det3_4block_pf2RR2` directly into `negCovCounts_of_pf2RR2` (`IntervalRR2.lean`) to prove full simultaneous general-$\mathrm{PF}_2$ negative association (`negCovCounts 3`) for every degree-3, 4-block determinantal measure. |

## 2. Proof Architecture: Simultaneous Diagonalization + Exact Lagrange–Cauchy–Binet SOS Identity

1. **Simultaneous congruence diagonalization of two PSD matrices ($A_{r_0}, A_{r_1}$)**:
   Perturbing $X_{r_0} \mapsto X_{r_0} + \varepsilon I$ (avoiding the finitely many roots of $\det(X_{r_0} + \varepsilon I) = 0$) makes $Y_{r_0}$ invertible. Congruence by $Q = Y_{r_0}^{-1} U$ (where $U$ orthogonally diagonalizes $(Y_{r_1} Y_{r_0}^{-1})^T (Y_{r_1} Y_{r_0}^{-1})$ via Mathlib's Spectral Theorem) simultaneously transforms
   $$A_{r_0} \mapsto I_d, \qquad A_{r_1} \mapsto \operatorname{diag}(p_0, \dots, p_{d-1}) \quad (p_k \ge 0),$$
   scaling every tensor coefficient by $(\det Q)^2 > 0$.
2. **Exact bivariate-in-$(z_u, z_v)$ and univariate-in-$t$ expansion (`det_4block_diag_pf2_minor0011`)**:
   Applying `det_diag_bivar_expansion` (`DetAllDegLowerCutoff.lean`) to $x A_u + y A_v + \operatorname{diag}(1 + p_k t)$ expresses the four weighted corners directly in terms of $Z = \Lambda_W(\prod_k (z_2 + p_k z_3))$, $g_i = \Lambda_W(\prod_{k \neq i} (z_2 + p_k z_3))$, and $h_{ij} = \Lambda_W(\prod_{k \notin \{i, j\}} (z_2 + p_k z_3))$:
   - $M(0, 0) = Z$,
   - $M(1, 0) = \sum_i g_i (A_u)_{ii}$,
   - $M(0, 1) = \sum_j g_j (A_v)_{jj}$,
   - $M(1, 1) = \sum_{i \neq j} h_{ij} ((A_u)_{ii} (A_v)_{jj} - (A_u)_{ji} (A_v)_{ij})$.
3. **Exact Lagrange / Cauchy–Binet Sum-of-Squares Identity (`lagrange_sos_identity`, `det_diag_lagrange_psd`)**:
   Expanding $A_u = \sum_r x_r x_r^T$ and $A_v = \sum_s y_s y_s^T$ into rows, for every pair $(r, s)$:
   $$\left(\sum_i g_i x_{r,i}^2\right)\left(\sum_j g_j y_{s,j}^2\right) - Z \sum_{i \neq j} h_{ij}\big(x_{r,i}^2 y_{s,j}^2 - x_{r,i} x_{r,j} y_{s,i} y_{s,j}\big)$$
   $$= \left(\sum_i g_i x_{r,i} y_{s,i}\right)^2 + \frac{1}{2} \sum_{i \neq j} \big(g_i g_j - Z h_{ij}\big) \big(x_{r,i} y_{s,j} - x_{r,j} y_{s,i}\big)^2.$$
4. **Self-contained independent-balls $\mathrm{PF}_2$ inequality (`independent_balls_gg_ge_Zh`)**:
   For every $i \neq j$, expanding $Z, g_i, g_j, h_{ij}$ over the remaining factors $c_r = \mathrm{elemSymm}(S, p, r)$ (proved $\mathrm{PF}_2$ by induction via `isPF2Seq_step`) splits $g_i g_j - Z h_{ij}$ into three nonnegative $\mathrm{PF}_2$ correlation / cross minors (`pf2_corr_sq_ge`, `pf2_cross_ge`), giving $Z h_{ij} \le g_i g_j$ and hence $M(0, 0) M(1, 1) \le M(1, 0) M(0, 1)$.

## 3. What Remains for Fully Generalized Question 7.1

This module closes **both** of the previously listed $k = 2$ determinantal open targets (Goldman's Theorem 3 for all $d \ge 2$ on $(0, 0) < (1, 1)$, and full `PF2RR2` + CNA for $d = 3, n = 4$ general non-indicator $\mathrm{PF}_2$ weights). The remaining frontier for **fully generalized Question 7.1** across all Strongly Rayleigh measures is now sharply narrowed to:

1. **Higher minors $(i_1, j_1) < (i_2, j_2)$ at $d \ge 4, n = 4$ ($k = 2$)** (e.g., $M(1, 0) M(2, 1) \le M(2, 0) M(1, 1)$ for wider intervals $U_r - L_r \ge 2$, where numerically $(G^{(v_1)})^{\wedge 2} - Z^{(v_1)} H^{(v_1)} \succeq 0$ passed 200/200 tests at $d = 4$).
2. **$k \ge 3$ ($n \ge 5$) non-commuting background blocks on wider intervals**: the basis-free exterior-square matrix inequality $\Lambda_W(\operatorname{adj} B)^{\wedge 2} - \Lambda_W(\det B) \Lambda_W(\operatorname{adj}_2 B) \succeq 0$ on decomposable 2-vectors $x \wedge y$ passed 500/500 tests at $d = 3, n = 5$ (even as a full $3 \times 3$ PSD matrix inequality $\operatorname{adj}(\Lambda_W(\operatorname{adj} B)) \succeq \Lambda_W(\det B) \Lambda_W(B)$) and 2,000/2,000 tests on decomposable 2-vectors at $d = 4, n = 5$.
3. **Non-determinantal Strongly Rayleigh measures** at $d \ge 4, n \ge 4$ on wider intervals (and $d = 3, n \ge 4$ non-determinantal general $\mathrm{PF}_2$).
