# Basis-Free All-Degree Proof of Goldman's Theorem 3 & Two-Block Non-Pólya–Schur $\mathrm{RR}_2$

Companion note to [`DetGoldmanTwoBlocks.lean`](DetGoldmanTwoBlocks.lean).

## 1. What Is Proved

For **every** degree $d \ge 1$, **every** $n$, **arbitrary non-commuting** $d \times d$ PSD matrices $A_u = X_u^\top X_u$, $A_v = X_v^\top X_v$, $E_1 = X_{r_1}^\top X_{r_1}$, $E_2 = X_{r_2}^\top X_{r_2}$, **arbitrary full-rank background** $B = \sum_{k \in S} X_k^\top X_k$, and **every** pair of weights $(\alpha_1, \alpha_2) \in [0, 1]^2$ (with $c_1 = 1 - \alpha_1$, $c_2 = 1 - \alpha_2$), the two-block non-Pólya–Schur bivariate generating polynomial
$$P_{\alpha_1, \alpha_2}(x, y) := \det(x A_u + y A_v + E_1 + E_2 + B) - c_1 \det(x A_u + y A_v + E_2 + B) - c_2 \det(x A_u + y A_v + E_1 + B) + c_1 c_2 \det(x A_u + y A_v + B)$$
satisfies:

1. **Main Theorem (`det_all_deg_two_blocks_lower_cutoff_rr2`)**:
   $$[x^0 y^0] P_{\alpha_1, \alpha_2} \cdot [x^1 y^1] P_{\alpha_1, \alpha_2} \le [x^1 y^0] P_{\alpha_1, \alpha_2} \cdot [x^0 y^1] P_{\alpha_1, \alpha_2}.$$
2. **Goldman's Theorem 3 (`dpp_goldman_theorem3`)**:
   Setting $\alpha_1 = \alpha_2 = 0$ gives exact pairwise negative correlation for determinantal point processes (and arbitrary-rank block counts at $(0,0) < (1,1)$) conditioned on **two simultaneous non-Pólya–Schur lower cutoffs** $|T \cap R_1| \ge 1 \wedge |T \cap R_2| \ge 1$ with arbitrary full-rank background $B$.
3. **Stronger $2 \times 2$ Determinant Inequality (`det_two_blocks_detW2_strict`)**:
   For all $x, y \in \mathbb{R}^d$, $p_{00} p_{11} \le \det G(W_2; x, y) \le (x^\top W_2 x)(y^\top W_2 y)$, proving $(x \wedge y)^\top \mathcal{J}_2 (x \wedge y) \ge 0$ on all **decomposable** 2-vectors $x \wedge y$ even though the $\binom{d}{2} \times \binom{d}{2}$ compound matrix $\mathcal{J}_2$ on $\Lambda^2 \mathbb{R}^d$ is **not** globally PSD for $d \ge 4$.

## 2. The Non-Commuting Mechanism (No CS Decomposition, No Spectral Theorem, No Integrals)

Goldman's original proof of Theorem 3 ([arXiv:2005.12824](https://arxiv.org/abs/2005.12824)) uses the Cosine–Sine (CS) decomposition and principal angles between subspaces. Here we replace that entirely with a 6-step elementary algebraic mechanism:

Let $B \succ 0$, $E_1 = \sum u_i u_i^\top \succ 0$, $E_2 = \sum v_j v_j^\top \succeq 0$, $c_1, c_2 \in (0, 1)$, and linearly independent $x, y \in \mathbb{R}^d$. Put $\Pi := x x^\top + y y^\top$ and
$$F_1(t; B, E_1) := \det(B + E_1 + t \Pi) - c_1 \det(B + t \Pi), \qquad F_2(t) := F_1(t; B + E_2, E_1) - c_2 F_1(t; B, E_1).$$

1. **Rank-2 Sylvester identity (`det_add_smul_rank2`)**:
   $$\det(M + t \Pi) = \det(M) \cdot \det\bigl(I_2 + t \cdot G(M^{-1}; x, y)\bigr).$$
2. **Root localization (`quad2_pos_of_loewner`)**:
   Let $r_1 < 0$ be the smaller root of $\det(I_2 + t \cdot G((B + E_1)^{-1}; x, y)) = 0$. By basis-free Loewner inversion (`posDef_inv_sub_inv_psd`), $G(M^{-1}; x, y) \succeq G((B + E_1)^{-1}; x, y)$ for every $B \preceq M \preceq B + E_1$, so $I_2 + t G(M^{-1}; x, y) \prec 0$ for all $t < r_1$. Thus $\det(M + t \Pi) > 0$ for all $B \preceq M \preceq B + E_1$ and $t < r_1$, and $F_1(r_1; B, E_1) < 0$. Hence the smaller root $a_1(B)$ of $F_1(\cdot; B, E_1)$ satisfies $a_1(B) < r_1$.
3. **Telescoped Sherman–Morrison (`inv_sub_sum_rank1_le`)**:
   Every partial sum $B + \sum_{j < k} u_j u_j^\top + a_1(B) \Pi$ has strictly positive determinant, so Sherman–Morrison applies at every rank-1 step (even though these matrices are indefinite of inertia $(d - 2, 2)$!), yielding
   $$(B + E_1 + a_1(B) \Pi)^{-1} \preceq (B + a_1(B) \Pi)^{-1}.$$
   Multiplying by $\Delta := \det(B + E_1 + a_1(B) \Pi) = c_1 \det(B + a_1(B) \Pi) > 0$ gives
   $$\operatorname{adj}(B + E_1 + a_1(B) \Pi) - c_1 \operatorname{adj}(B + a_1(B) \Pi) \preceq 0.$$
4. **Monotonicity of the smaller root (`a1Root_mono_rank1`, `a1Root_mono_sum_rank1`)**:
   For any $v \in \mathbb{R}^d$, the matrix determinant lemma gives
   $$F_1(a_1(B); B + v v^\top, E_1) = v^\top \bigl(\operatorname{adj}(B + E_1 + a_1(B) \Pi) - c_1 \operatorname{adj}(B + a_1(B) \Pi)\bigr) v \le 0,$$
   so $a_1(B + v v^\top) \le a_1(B)$, and by finite induction $a_1(B + E_2) \le a_1(B)$.
5. **Real-rootedness of $F_2$ (`F2_disc_nonneg`)**:
   At $t_0 := a_1(B + E_2) \le a_1(B)$, we have $F_1(t_0; B + E_2, E_1) = 0$ and $F_1(t_0; B, E_1) \ge 0$, so $F_2(t_0) = -c_2 F_1(t_0; B, E_1) \le 0$, giving $4 p_{00} p_{11} \le (\operatorname{tr} W_2)^2$.
6. **$2 \times 2$ Cholesky lift (`det_two_blocks_detW2_strict`)**:
   For $W_2 = \begin{pmatrix} a & b \\ b & c \end{pmatrix} \succ 0$ with $D = a c - b^2 > 0$, applying Step 5 to $(x', y') := (\sqrt{D}\,x, -b\,x + a\,y)$ diagonalizes $W_2$ to $(a D) I_2$ without eigenvalues and yields $p_{00} p_{11} \le \det(W_2) \le p_{10} p_{01}$.

Summing over the rows of $X_u, X_v$ and taking the perturbation limit $\varepsilon \to 0^+$ completes `det_all_deg_two_blocks_lower_cutoff_rr2`.

## 3. Honest Scope & Remaining Frontier

- **Proved here**: All $d \ge 1$, all $n$, arbitrary non-commuting PSD matrices $A_u, A_v, E_1, E_2, B$, full $(\alpha_1, \alpha_2) \in [0, 1]^2$, at the $(0, 0) < (1, 1)$ minor (including Goldman's Theorem 3 for DPPs).
- **Still open**:
  - $k \ge 3$ simultaneous non-commuting lower cutoffs (Goldman's conjecture; note that numerical evidence indicates the same root-monotonicity $a_2(B + v v^\top) \le a_2(B)$ holds for $k = 2 \to 3$, via $\operatorname{adj}(B + E_1 + E_2 + a_2 \Pi) - \operatorname{adj}(B + E_1 + a_2 \Pi) - \operatorname{adj}(B + E_2 + a_2 \Pi) + \operatorname{adj}(B + a_2 \Pi) \preceq 0$);
  - two-sided intervals $[L_r, U_r]$ with $U_r < d$ and higher minors $(i_1, j_1) < (i_2, j_2)$ for $d \ge 4$ non-commuting blocks;
  - non-determinantal Strongly Rayleigh measures for $k \ge 2$ simultaneous non-Pólya–Schur weights.
