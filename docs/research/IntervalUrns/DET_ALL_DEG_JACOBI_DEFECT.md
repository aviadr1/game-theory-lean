# Generalized All-Degree, All-$n$ Basis-Free Lower-Cutoff Theorem via the $2 \times 2$ Jacobi-Defect Identity

Companion note to [`DetAllDegJacobiDefect.lean`](DetAllDegJacobiDefect.lean).

## 1. Motivation & Prior Art

In [`DetDeg3IntervalCNA.lean`](DetDeg3IntervalCNA.lean), we proved two separate lower-cutoff Sum-of-Squares results for PSD determinantal polynomials $\det(\sum_{j=1}^n z_j A_j)$ ($A_j = X_j^\top X_j \succeq 0$):
1. At degree $d = 3$ (arbitrary $3 \times 3$ PSD matrices, basis-free), via the $3 \times 3$ adjugate identity $\mathrm{adj}((1 + \mathrm{tr}\,D)I_3 - D) = (1 + \mathrm{tr}\,D + e_2(D))I_3 + D + D^2$;
2. At all degrees $d \ge 2$ (diagonal $D = \mathrm{diag}(d_1, \dots, d_d)$), via $w_i(\alpha) w_j(\alpha) - M_\alpha(0,0)\,w_{ij}(\alpha) = (1 - \alpha)\prod_{k \ne i,j} d_k(1 + d_k) \ge 0$.

**Prior art (Goldman 2020/2023):** In its single-element probabilistic form ($\alpha = 0$, rank-1 $A_e, A_f$), the conditioned negative correlation inequality proved here is due to **André Goldman**, *The CS decomposition and conditional negative correlation inequalities for determinantal processes*, [arXiv:2005.12824](https://arxiv.org/abs/2005.12824) (v1 May 2020, v3 December 2023; *J. Theor. Probab.*):
- **Goldman Theorem 1** proves that for a basic determinantal process $\phi$ and a subset $A$, the conditional process $(\phi \mid A \not\subset \phi)$ satisfies pairwise negative correlation for $i, j \notin A$; by complementation ($\Omega \setminus \phi$ is again determinantal, and $A \not\subset \phi \iff |(\Omega \setminus \phi) \cap A| \ge 1$), this is equivalent to `dpp_lower_cutoff_neg_corr` at $\alpha = 0$.
- **Goldman Theorem 3** proves the corresponding pairwise negative correlation for **two** disjoint conditioning sets $A_1, A_2$, while three or more sets remain an open conjecture.
- For measures, the weighted case $0 < \alpha < 1$ reduces to $\alpha = 0$ one dimension up (by adding one coordinate carrying one free element and one element of $R$).

**What this module adds:** another proof, by a 3-line $2 \times 2$ determinant identity and a 3-line matrix-inversion identity, and a Lean 4 kernel-verified formalization. The comparison in [`../DeterminantalCutoff/`](../DeterminantalCutoff/README.md) shows that the additions are limited to these. Goldman's own proof of his Theorem 1 takes about a page (principal angles enter only in his two-set Theorem 3). The two terms of the gap formula $(x^\top W_\alpha y)^2 + (1-\alpha)(\det A)(\det B)\det G(B^{-1} - A^{-1}; x, y)$ are, at $\alpha = 0$, the two terms of his formula in other notation. The arbitrary-rank block form for every $\alpha \le 1$ also follows from his formula, by linearity in the two blocks and because the defect is a quadratic polynomial in $1 - \alpha$.

## 2. Main Results Proved in `DetAllDegJacobiDefect.lean`

All 68 declarations pass full Lean 4 kernel replay and axiom audit (`Kernel replay and axiom audit passed for 68 declarations across 1 module(s)`), with zero `sorry`, zero custom axioms, and zero `native_decide`.

### 2.1. Universal $2 \times 2$ Jacobi-Defect Identity (`det2_jacobi_defect`)

For any scalars $a, b, c$ in any commutative ring and any $2 \times 2$ matrices $U, V$:
$$\det\bigl(a U - c b V\bigr) - (a - c b)\bigl(a \det U - c b \det V\bigr) = c\, a\, b\, \det(V - U).$$

### 2.2. Basis-Free Loewner Inversion Monotonicity (`inv_sub_add_inv_eq`, `posDef_inv_sub_inv_psd`)

For any invertible $B$ and $A = B + E$,
$$B^{-1} - (B + E)^{-1} = (B + E)^{-1}\bigl(E + E B^{-1} E\bigr)(B + E)^{-1}.$$
Hence whenever $B \succ 0$ is symmetric positive definite and $E \succeq 0$ is symmetric PSD, $B^{-1} - (B + E)^{-1} \succeq 0$ is symmetric PSD — proved directly without eigenvalues or matrix square roots. By Cauchy–Schwarz (`det_gram2_nonneg_of_psd`), every $2 \times 2$ Gram determinant $\det G(B^{-1} - A^{-1}; x, y) \ge 0$.

### 2.3. Generalized Basis-Free All-Degree SOS Identity (`det_all_deg_basis_free_sos_id`, `det_all_deg_basis_free_sos`)

For any $d$, any symmetric $B \succ 0$, any symmetric $E \succeq 0$ ($A = B + E$), any $\alpha \in \mathbb{R}$ ($c = 1 - \alpha$), and any $x, y \in \mathbb{R}^d$, letting $W_\alpha := (\det A) A^{-1} - c (\det B) B^{-1}$:
$$(x^\top W_\alpha x)(y^\top W_\alpha y) - (\det A - c\det B)\bigl(\det A \det G(A^{-1}; x, y) - c\det B \det G(B^{-1}; x, y)\bigr)$$
$$= (x^\top W_\alpha y)^2 + (1 - \alpha)(\det A)(\det B)\,\det G(B^{-1} - A^{-1}; x, y).$$
For every $\alpha \le 1$ (in particular all $\alpha \in [0, 1]$, including the non-Pólya–Schur lower cutoff $\alpha = 0$, i.e. $B_{r_0} \ge 1$), both terms on the right-hand side are manifestly nonnegative.

### 2.4. Exact Bivariate Determinant Expansion & All-$d$, All-$n$ Lower-Cutoff $\mathrm{RR}_2$ (`detBivar_coeffs_of_isUnit`, `det_all_deg_lower_cutoff_rr2`)

For any $d \ge 1$, any invertible $M \in M_{d \times d}(\mathbb{R})$, and any $A, B \in M_{d \times d}(\mathbb{R})$, the bivariate polynomial `detBivar M A B` $= \det(M + x A + y B) \in \mathbb{R}[y][x]$ has exact coefficients:
- $[x^0 y^0] = \det M$,
- $[x^1 y^0] = \det M \cdot \mathrm{tr}(M^{-1} A)$,
- $[x^0 y^1] = \det M \cdot \mathrm{tr}(M^{-1} B)$,
- $[x^1 y^1] = \det M \cdot \bigl(\mathrm{tr}(M^{-1} A)\,\mathrm{tr}(M^{-1} B) - \mathrm{tr}(M^{-1} A M^{-1} B)\bigr)$.

Summing `det_all_deg_basis_free_sos` over the rows of $X_u, X_v$ (`det_all_deg_matrix_rr2`) and taking the perturbation limit $B + \varepsilon I_d$ as $\varepsilon \to 0^+$ yields **`det_all_deg_lower_cutoff_rr2`**: for **every** $d$, **every** $n$, **every** $X : \mathrm{Fin}\,n \to M_{d \times d}(\mathbb{R})$ ($A_j = X_j^\top X_j$), **every** $u, v, r_0$, **every** surviving background subset $S$, and **every** $\alpha \le 1$,
$$P_\alpha(x, y) := \det\!\Bigl(x A_u + y A_v + A_{r_0} + \sum_{k \in S} A_k\Bigr) - (1 - \alpha)\det\!\Bigl(x A_u + y A_v + \sum_{k \in S} A_k\Bigr)$$
satisfies the non-Pólya–Schur $\mathrm{RR}_2$ inequality
$$[x^0 y^0] P_\alpha \cdot [x^1 y^1] P_\alpha \le [x^1 y^0] P_\alpha \cdot [x^0 y^1] P_\alpha.$$

## 3. Corollaries, Concrete Examples & Applications (`DetAllDegApplications.lean`)

All results below are formalized in [`DetAllDegApplications.lean`](DetAllDegApplications.lean) (86 kernel-replayed declarations across both modules, zero `sorry`, zero custom axioms).

### 3.1. $2 \times 2$ Inverse-Gram Determinant Identity (`gram2_inv_det_eq_sq` / `burton_pemantle_transfer_current`)

Setting $\alpha = 1$ ($c = 0$) kills the Loewner-defect term and yields the $2 \times 2$ Gram determinant expansion for symmetric PD $B \succ 0$:
$$(x^\top B^{-1} x)(y^\top B^{-1} y) - \det G(B^{-1}; x, y) = (x^\top B^{-1} y)^2 \ge 0.$$
(Combined with the Burton–Pemantle (1993) transfer-current theorem — which identifies the spanning-tree measure as determinantal with kernel $B^{-1}$ — this is the algebraic step behind unconditioned negative correlation.)

### 3.2. Non-Pólya–Schur Subset-Conditioned Negative Correlation for Linear Matroids, Spanning Trees & DPPs (`dpp_lower_cutoff_neg_corr`)

Let $v_1, \dots, v_m \in \mathbb{R}^d$ be any representation of a linear matroid $\mathcal{M}$ (in particular, weighted edge-incidence vectors $\sqrt{w_e}\,b_e$ of any connected graph $G$ on $d + 1$ vertices via Kirchhoff's Matrix-Tree Theorem, or feature vectors of any $L$-ensemble determinantal point process). Fix any two elements $e, f$, any conditioning subset $R$ (e.g., an arbitrary cutset or edge-block), and any $\alpha \le 1$.

At $\alpha = 0$, the conditioned measure weights random bases / spanning trees $T$ on the **non-Pólya–Schur event $|T \cap R| \ge 1$** (which by complementation is Goldman's Theorem 1, [arXiv:2005.12824](https://arxiv.org/abs/2005.12824); for measures, $0 < \alpha < 1$ reduces to $\alpha = 0$ one dimension up). Because $A_e = v_e v_e^\top$ and $A_f = v_f v_f^\top$ have rank $1$, the four coefficients $p_{00}, p_{10}, p_{01}, p_{11}$ of $P_\alpha(x, y)$ are the **complete** $2 \times 2$ unnormalized joint law of $(\mathbf{1}_{e \in T}, \mathbf{1}_{f \in T})$, and `dpp_lower_cutoff_neg_corr` gives a new basis-free proof of both $\mathrm{RR}_2$ ($p_{00} p_{11} \le p_{10} p_{01}$) and **exact pairwise negative correlation**:
$$\mathbb{P}\bigl(e \in T,\; f \in T \;\big|\; |T \cap R| \ge 1\bigr) \le \mathbb{P}\bigl(e \in T \;\big|\; |T \cap R| \ge 1\bigr)\,\mathbb{P}\bigl(f \in T \;\big|\; |T \cap R| \ge 1\bigr),$$
with an explicit closed-form gap $(x^\top W_\alpha y)^2 + (1-\alpha)(\det A)(\det B)\det G(B^{-1} - A^{-1}; x, y)$.

### 3.3. Sharp Phase Transition at $\alpha = 1$ in Every Dimension $d \ge 2$ (`det_all_deg_phase_transition_exact`, `det_all_deg_phase_transition_counterexample`)

Taking $B = E = I_d$ ($A = 2 I_d$) and orthogonal probes $e_0, e_1 \in \mathbb{R}^d$ annihilates $(e_0^\top W_\alpha e_1)^2$ identically and yields the exact closed form
$$(e_0^\top W_\alpha e_0)(e_1^\top W_\alpha e_1) - M_\alpha(0,0)\,M_\alpha^{e_0, e_1}(1,1) = (1 - \alpha)\cdot 2^{d-2}.$$
Hence the condition $\alpha \le 1$ is **sharp in every dimension $d \ge 2$**: negative correlation holds universally for $\alpha \le 1$ and fails strictly for every $\alpha > 1$.

### 3.4. Explicit Non-Pólya–Schur Barrier Witness (`non_polya_schur_lower_cutoff_witness`)

Even for the rank-full real-stable PSD determinantal cubic $P(x, y, z) = (x + y + z)^3 = \det(x I_3 + y I_3 + z I_3)$, conditioning on $B_2 \ge 1$ yields $Q(x, y, z) = (x + y + z)^3 - (x + y)^3$, which vanishes at the explicit upper-half-plane point
$$(x, y, z) = \Bigl(1 + \tfrac{i}{2},\; 1 + \tfrac{i}{2},\; \bigl(1 + \tfrac{i}{2}\bigr)(-3 + i\sqrt{3})\Bigr) \in \mathbb{H}^3$$
($\mathrm{Im}\,x = \mathrm{Im}\,y = \frac{1}{2} > 0$, $\mathrm{Im}\,z = \sqrt{3} - \frac{3}{2} > 0$). Thus $B_2 \ge 1$ genuinely destroys real stability, demonstrating that `det_all_deg_lower_cutoff_rr2` and `dpp_lower_cutoff_neg_corr` operate strictly outside the Borcea–Brändén Pólya–Schur stability-preserver framework.

### 3.5. Universal All-Degree $2$-nd Compound-Matrix Identity (`det_all_deg_compound2_id`)

For any $d$, any $A, B \in M_{d \times d}(\mathbb{R})$, any $c \in \mathbb{R}$, and any $i_1, i_2, j_1, j_2 \in \mathrm{Fin}\,d$,
$$\Lambda^2_{i_1, i_2; j_1, j_2}\bigl(\mathrm{adj}(A) - c\,\mathrm{adj}(B)\bigr) - (\det A - c\det B)\bigl(\det A\,\Lambda^2(A^{-1}) - c\det B\,\Lambda^2(B^{-1})\bigr) = c\,(\det A)(\det B)\,\Lambda^2_{i_1, i_2; j_1, j_2}(B^{-1} - A^{-1}).$$

## 4. Connections to Open Problems

1. **Swee Hong Chan's Question 7.1 ($n \ge 4$ blocks, general degree $d \ge 4$)**: `DetDeg3IntervalCNA.lean` settles full all-$n$ interval-report CNA for all $3 \times 3$ PSD determinantal polynomials; `DetAllDegJacobiDefect.lean` resolves the $(0,0),(1,1) \le (1,0),(0,1)$ non-Pólya–Schur lower-cutoff minor for **all** $d \ge 2$ and **all** $n \ge 3$. Higher minors $(i_1, j_1) < (i_2, j_2)$ for blocks of rank $> 1$ (e.g., $M_\alpha(0,0) M_\alpha(2,1) \le M_\alpha(2,0) M_\alpha(0,1)$ at $d \ge 4$) remain open.
2. **Simultaneous Multiple Non-Pólya–Schur Cutoffs**: For **two** disjoint conditioning sets $R_1, R_2$ and single-element probes $e, f$, pairwise negative correlation is **already proved** by Goldman's Theorem 3 ([arXiv:2005.12824](https://arxiv.org/abs/2005.12824)). What remains open is **three or more** simultaneous conditioning sets $R_1, \dots, R_k$ ($k \ge 3$, Goldman's conjecture) as well as arbitrary-rank block-count $\mathrm{RR}_2$ with nonzero background $B$ for $k \ge 2$ sets. (Note that for $k \ge 2$ and $d \ge k + 2$, the $\binom{d}{2} \times \binom{d}{2}$ compound matrix $\mathcal{J}_k$ is no longer globally PSD on $\Lambda^2 \mathbb{R}^d$, though numerical evidence strongly supports $(x \wedge y)^\top \mathcal{J}_k (x \wedge y) \ge 0$ on decomposable 2-vectors.)
3. **Beyond Linear Matroids / Determinantal Polynomials**: Resolved for 1-set lower-cutoff $\mathrm{RR}_2$ in [`StronglyRayleighLowerCutoff.lean`](StronglyRayleighLowerCutoff.lean), which extends `det_all_deg_lower_cutoff_rr2` and `dpp_lower_cutoff_neg_corr` from determinantal polynomials to **all homogeneous Strongly Rayleigh / real-stable polynomials** of every degree $d \ge 1$ and every $n \ge 3$ (including non-determinantal Strongly Rayleigh measures such as symmetric exclusion processes, weighted $e_d$, and non-representable HPP matroids).

