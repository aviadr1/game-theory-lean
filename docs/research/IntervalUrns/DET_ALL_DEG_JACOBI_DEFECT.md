# Generalized All-Degree, All-$n$ Basis-Free Lower-Cutoff Theorem via the $2 \times 2$ Jacobi-Defect Identity

Companion note to [`DetAllDegJacobiDefect.lean`](DetAllDegJacobiDefect.lean).

## 1. Motivation: Unifying Degree 3 and All Degrees Without Spectral Diagonalization

In [`DetDeg3IntervalCNA.lean`](DetDeg3IntervalCNA.lean), we proved two separate lower-cutoff Sum-of-Squares results for PSD determinantal polynomials $\det(\sum_{j=1}^n z_j A_j)$ ($A_j = X_j^\top X_j \succeq 0$):
1. At degree $d = 3$ (arbitrary $3 \times 3$ PSD matrices, basis-free), via the $3 \times 3$ adjugate identity $\mathrm{adj}((1 + \mathrm{tr}\,D)I_3 - D) = (1 + \mathrm{tr}\,D + e_2(D))I_3 + D + D^2$;
2. At all degrees $d \ge 2$ (diagonal $D = \mathrm{diag}(d_1, \dots, d_d)$), via $w_i(\alpha) w_j(\alpha) - M_\alpha(0,0)\,w_{ij}(\alpha) = (1 - \alpha)\prod_{k \ne i,j} d_k(1 + d_k) \ge 0$.

Here we unify and generalize **both** into a single **basis-free, all-degree ($d \ge 1$), all-$n$ ($n \ge 3$) theorem** whose proof uses **no spectral theorem and no eigenbasis diagonalization** — only a 3-line $2 \times 2$ determinant identity, a 3-line noncommutative matrix-inversion identity, and the exact bivariate determinant expansion of $\det(M + x A_u + y A_v)$.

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
