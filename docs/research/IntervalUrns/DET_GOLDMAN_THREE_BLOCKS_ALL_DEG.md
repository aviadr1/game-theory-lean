# Basis-Free All-Degree Proof of Three-Set Determinantal Lower-Cutoff $\mathrm{RR}_2$ (Jacobi Defect)

Companion note to `DetGoldmanThreeBlocksAllDeg.lean`.

## 1. What Is Proved

For **every** degree $d \ge 0$, **every** $n$, **arbitrary non-commuting** $d \times d$ PSD matrices $A_u = X_u^\top X_u$, $A_v = X_v^\top X_v$, $E_1 = X_{r_1}^\top X_{r_1}$, $E_2 = X_{r_2}^\top X_{r_2}$, $E_3 = X_{r_3}^\top X_{r_3}$, **arbitrary full-rank background** $B = \sum_{k \in S} X_k^\top X_k$, and **every** triple of weights $(\alpha_1, \alpha_2, \alpha_3) \in [0, 1]^3$ (with $c_i = 1 - \alpha_i$), the three-block non-Pólya–Schur bivariate generating polynomial
$$P_{\alpha_1, \alpha_2, \alpha_3}(x, y) := \sum_{I \subseteq \{1, 2, 3\}} \Bigl(\prod_{i \notin I} (-c_i)\Bigr) \det\!\Bigl(x A_u + y A_v + B + \sum_{i \in I} E_i\Bigr)$$
satisfies:

1. **Main Theorem (`det_all_deg_three_blocks_lower_cutoff_rr2`)**:
   $$[x^0 y^0] P_{\alpha_1, \alpha_2, \alpha_3} \cdot [x^1 y^1] P_{\alpha_1, \alpha_2, \alpha_3} \le [x^1 y^0] P_{\alpha_1, \alpha_2, \alpha_3} \cdot [x^0 y^1] P_{\alpha_1, \alpha_2, \alpha_3}.$$
   No path-positivity or regularity hypotheses are left for the caller; degenerate/boundary cases and small degrees ($d \le 2$) are discharged unconditionally via $\varepsilon$-regularization and $3 \times 3$ identity block padding (`detBivar_pad3`).
2. **Determinantal Three-Set Lower-Cutoff Negative Correlation (`dpp_goldman_three_sets`)**:
   Setting $\alpha_1 = \alpha_2 = \alpha_3 = 0$ gives the exact three-set counterpart of `dpp_goldman_theorem3` (`DetGoldmanTwoBlocks.lean`, PR #216): pairwise negative correlation for determinantal point processes (and arbitrary-rank block counts at $(0, 0) < (1, 1)$) conditioned on **three simultaneous non-Pólya–Schur lower cutoffs** $|T \cap R_1| \ge 1 \wedge |T \cap R_2| \ge 1 \wedge |T \cap R_3| \ge 1$ with arbitrary background $B$.
3. **Three-Block Jacobi Defect Inequality (`det_three_blocks_detW3_strict`)**:
   For $d \ge 3$, $B, E_1, E_2 \succ 0$, $E_3 \succeq 0$, $c_1, c_2, c_3 \in (0, 1)$, and all $x, y \in \mathbb{R}^d$,
   $$p_{00} p_{11} \le \det G(W_3; x, y) \le (x^\top W_3 x)(y^\top W_3 y),$$
   extending the Jacobi defect inequality from PR #185 (`DetAllDegJacobiDefect.lean`, one cutoff) and PR #216 (`det_two_blocks_detW2_strict`, two cutoffs) to three simultaneous cutoffs.

## 2. Proof Architecture (Basis-Free, Zero Calculus, All Dimensions)

The proof avoids the Cosine–Sine decomposition, the spectral theorem, and contour/integral representations, working instead by finite-step algebraic identities on indefinite matrices:

1. **Exact finite-step rank-1 Riccati / Jacobi-defect identity (`riccati_rank1_step`, `riccati_sum_rank1`)**:
   At any symmetric (possibly indefinite) matrix $K_0$ where all partial sums $K_0 + S_k$ and $K_0 + S_k + T_l$ along $E_1 = \sum v_j v_j^\top \succ 0$ and $E_2 = \sum w_i w_i^\top \succ 0$ have strictly positive determinant, telescoping Sherman–Morrison gives $K_0^{-1} - K_2^{-1} \succeq 0$ (`inv_sub_inv_psd_sum_rank1`, upgraded to strict PD in `inv_sub_inv_pd_sum_rank1`), and each rank-1 step satisfies an exact sum-of-squares plus $2 \times 2$ Gram determinant identity.
2. **Full $3m \times 3m$ Schur-complement inequality in every dimension $m \ge 1$ (`pure_all_dim_H_psd`)**:
   Applying the exact $m$-dimensional kernel shift $z := E_2^{-1} w_2$ to `riccati_sum_rank1` proves the $3m$-vector Schur-complement inequality on the zero locus $d_{12} - c_1 d_2 - c_2 d_1 + c_1 c_2 d_0 = 0$ (the Jacobi defect on indefinite matrices).
3. **Indefinite grid positivity & $F_2(a_G; B_0) \ge 0$ (`det_add_smul_rank2_pos_of_neg_gram`, `a2Root_props_all_dim`, `F2_at_aG_nonneg_all_dim`)**:
   By Loewner monotonicity of the $2 \times 2$ Gram matrix on $B \preceq M \preceq B + E_1 + E_2$, the smaller root $a_2(B)$ of $F_2(t; B, E_1, E_2)$ lies strictly below both one-block roots $a_1(B + E_2; E_1)$ and $a_1(B + E_1; E_2)$, which in turn lie strictly below the smaller root $r_1$ of $\det(B + E_1 + E_2 + t \Pi) = 0$. Hence $-(I_2 + a_2 G(M^{-1}; x, y)) \succ 0$ and $\det(M + a_2 \Pi) > 0$ at every grid point, discharging all hypotheses of `pure_all_dim_H_psd` and proving $F_2(a_G; B_0) \ge 0$ in every dimension $m + 1$.
4. **Basis-free rank-1 congruence & all-order $\det$ differences (`congr_rank1_ker`, `iterDiff_nonneg`)**:
   Isolating a rank-1 direction $w$ via a basis of $\ker(w \cdot)$ plus $B^{-1} w$ reduces $\Delta_{w w^\top}$ to a dimension drop (`det_add_eLast`). Induction on the order of differences proves $\Delta_{v_1 v_1^\top} \cdots \Delta_{v_r v_r^\top} \det(M) \ge 0$ for all $d$, all $r$, and all $M \succ 0$, simultaneously giving the positive leading coefficient of $F_2$ ($r = 4$), $p_{00} \ge 0$ ($r = 3$), and $W_3 \succ 0$ ($r = 4$).
5. **Quadratic pencil root monotonicity (`quad_pencil_smallRoot_mono`, `a2Root_mono_rank1_all_dim`, `a2Root_mono_sum_rank1_all_dim`)**:
   Combining $F_2(a_G; B_0) \ge 0$ with strict real-rootedness of the pencil $F_2(B_0 + s e_m e_m^\top; t) = p(t) + s g(t)$ for all $s \ge 0$ forces $a_G \le a_2(B_0) \le b_G$, hence $a_2(B + w w^\top) \le a_2(B)$ (with degenerate probe positions handled by an $\varepsilon \to 0^+$ perturbation in $d \ge 3$).
6. **$F_3$ real-rootedness, $2 \times 2$ Cholesky lift, $\varepsilon$-regularization, and $3$-padding (`F3_disc_nonneg_all_dim`, `det_three_blocks_detW3_strict`, `det_all_deg_three_blocks_lower_cutoff_rr2`, `dpp_goldman_three_sets`)**:
   Evaluating $F_3$ at $t_0 := a_2(B + E_3) \le a_2(B)$ gives $4 p_{00} p_{11} \le (\operatorname{tr} W_3)^2$; the $2 \times 2$ Cholesky lift upgrades this to $p_{00} p_{11} \le \det(W_3) \le p_{10} p_{01}$; summing over rows of $X_u, X_v$, taking $\varepsilon \to 0^+$, and padding $d \le 2$ into $d + 3$ completes the proof for all $d \ge 0$.

## 3. Honest Scope & Remaining Frontier

- **Proved here**: All degrees $d \ge 0$, all $n$, arbitrary non-commuting PSD matrices $A_u, A_v, E_1, E_2, E_3, B$, full $(\alpha_1, \alpha_2, \alpha_3) \in [0, 1]^3$, at the $(0, 0) < (1, 1)$ minor (including the three-set determinantal lower-cutoff case $\alpha_1 = \alpha_2 = \alpha_3 = 0$).
- **Still open**:
  - $k \ge 4$ simultaneous non-commuting lower cutoffs (the general case of Goldman's conjecture for determinantal point processes, where the inductive closure step reduces to the reverse-triangle inequality $\sqrt{J_{\mathrm{hard}}} \ge |\sqrt{J_1} - \sqrt{J_0}|$ for the Jacobi defect at $c = 1$);
  - non-determinantal Strongly Rayleigh measures for $k \ge 3$ simultaneous lower cutoffs;
  - higher minors $(i_1, j_1) < (i_2, j_2)$ and two-sided intervals $[L_r, U_r]$ with $U_r < d$ for $d \ge 4$ non-commuting blocks.
