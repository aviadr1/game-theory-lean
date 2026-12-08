# Simultaneous Non-Pólya–Schur Cutoffs & Complex Hermitian Determinantal Polynomials in All Degrees

This note documents two new kernel-verified Lean 4 modules extending the basis-free Jacobi-defect sum-of-squares framework of [`DetAllDegJacobiDefect.lean`](DetAllDegJacobiDefect.lean) in two orthogonal frontier directions:

1. **[`DetAllDegTwoCutoffs.lean`](DetAllDegTwoCutoffs.lean)**: Breaking through the **simultaneous two-cutoff non-Pólya–Schur barrier** for 4-block $d \times d$ PSD determinantal polynomials in **every degree $d \ge 3$** (conditioning on both $B_1 \ge 1$ and $B_2 \ge 1$ simultaneously, or general lower-cutoff weights $\alpha_1, \alpha_2 \in [0, 1]$).
2. **[`DetAllDegHermitian.lean`](DetAllDegHermitian.lean)**: Extending the entire all-degree basis-free Jacobi-defect SOS theorem from real symmetric PSD matrices to **complex Hermitian PSD matrices** $A_j = X_j^* X_j \in M_{d \times d}(\mathbb{C})$ in **every dimension $d \ge 1$** — covering both the full 20-dimensional generic locus of smooth 4-variable hyperbolic/real-stable cubics (via Buckley–Košir / Vinnikov) and all complex Hermitian Determinantal Point Processes (GUE eigenvalues, magnetic spanning trees, complex $L$-ensembles).

Both modules are **100% basis-free** (zero `Matrix.Spectrum`, zero eigenvalue decompositions), contain zero `sorry`s, and pass full Lean kernel replay and axiom audit (`propext`, `Classical.choice`, `Quot.sound` only).

---

## 1. Simultaneous Two Non-Pólya–Schur Cutoffs (`DetAllDegTwoCutoffs.lean`)

### Mathematical Statement

Let $d \ge 3$, let $A_u = X_u^\top X_u$, $A_v = X_v^\top X_v$, $E_1 = X_1^\top X_1$, $E_2 = X_2^\top X_2 \in M_{d \times d}(\mathbb{R})$ be symmetric PSD matrices of arbitrary ranks, and let $\alpha_1, \alpha_2 \in [0, 1]$ ($c_i := 1 - \alpha_i \in [0, 1]$). Consider the 4-term inclusion–exclusion bivariate polynomial encoding two simultaneous non-Pólya–Schur lower cutoffs ($B_1 \ge 1 \land B_2 \ge 1$ at $\alpha_1 = \alpha_2 = 0$):
$$P_{\alpha_1, \alpha_2}(x, y) := \det(E_1 + E_2 + x A_u + y A_v) - c_2 \det(E_1 + x A_u + y A_v) - c_1 \det(E_2 + x A_u + y A_v) + c_1 c_2 \det(x A_u + y A_v).$$

**Theorem (`det_all_deg_two_cutoffs_rr2`).** For every $d \ge 3$ and every $\alpha_1, \alpha_2 \in [0, 1]$,
$$[x^0 y^0]\,P_{\alpha_1, \alpha_2} \cdot [x^1 y^1]\,P_{\alpha_1, \alpha_2} \;\le\; [x^1 y^0]\,P_{\alpha_1, \alpha_2} \cdot [x^0 y^1]\,P_{\alpha_1, \alpha_2}.$$

**Corollary (`dpp_two_cutoffs_neg_corr`).** For any real rank-1 frame $\{v_i \in \mathbb{R}^d\}$ ($d \ge 3$) partitioned as $\{e, f\} \sqcup R_1 \sqcup R_2$, conditioning the associated linear matroid / spanning tree / $L$-ensemble DPP on the **simultaneous** non-Pólya–Schur event $|T \cap R_1| \ge 1 \land |T \cap R_2| \ge 1$ preserves exact pairwise negative correlation:
$$\mathbb{P}(e, f \mid |T \cap R_1| \ge 1 \land |T \cap R_2| \ge 1) \;\le\; \mathbb{P}(e \mid |T \cap R_1| \ge 1 \land |T \cap R_2| \ge 1)\,\mathbb{P}(f \mid |T \cap R_1| \ge 1 \land |T \cap R_2| \ge 1).$$

### Basis-Free 4-Term SOS Architecture

Because $d \ge 3$, the fourth term $\det(x A_u + y A_v)$ has zero coefficients at all $(k, l)$ with $k + l \le 2$ (`bivarCoeff_detBivar_zero_eq_zero`), reducing the $(0,0)$–$(1,1)$ $\mathrm{RR}_2$ defect to the **universal 3-term $2 \times 2$ Jacobi-defect ring identity** (`det2_jacobi_defect_three`):
$$\begin{aligned}
\det(a_{11} U_{11} - c_2 a_{10} U_{10} - c_1 a_{01} U_{01}) &- (a_{11} - c_2 a_{10} - c_1 a_{01})(a_{11} \det U_{11} - c_2 a_{10} \det U_{10} - c_1 a_{01} \det U_{01}) \\
&= c_2 a_{10}(a_{11} - c_1 a_{01})\det(U_{10} - U_{11}) \\
&\quad + c_1 a_{01}(a_{11} - c_2 a_{10})\det(U_{01} - U_{11}) \\
&\quad + c_1 c_2 a_{10} a_{01}\bigl(\det(U_{10} - U_{11}) + \det(U_{01} - U_{11}) - \det(U_{10} - U_{01})\bigr).
\end{aligned}$$
Each of the three summands is manifestly nonnegative by:
- **Determinant monotonicity (`det_le_det_add_transpose_mul_self`)**: $a_{11} = \det(E_1 + E_2) \ge \det E_1, \det E_2$, proved basis-free via Weinstein–Aronszajn (`Matrix.det_one_add_mul_comm`), so $a_{11} - c_1 a_{01} \ge 0$ and $a_{11} - c_2 a_{10} \ge 0$.
- **Loewner inversion monotonicity**: $U_{10} - U_{11} \succeq 0$ and $U_{01} - U_{11} \succeq 0$.
- **$2 \times 2$ mixed-determinant SOS (`det_sub_mixed_nonneg_of_psd`)**: for any $2 \times 2$ symmetric PSD $X, Y$,
  $$X_{00} Y_{00}\bigl(\det X + \det Y - \det(X - Y)\bigr) = X_{00}^2 \det Y + Y_{00}^2 \det X + (X_{00} Y_{01} - X_{01} Y_{00})^2 \ge 0.$$

---

## 2. Complex Hermitian PSD Determinantal Polynomials (`DetAllDegHermitian.lean`)

### Why Complex Hermitian Matters

Real symmetric $3 \times 3$ determinantal cubics in 4 variables have $4 \cdot 6 - 7 = 17$ parameters, forming a codimension-3 subvariety of the 20-dimensional space of 4-variable homogeneous cubics. By **Buckley–Košir (2007)** and **Vinnikov**, **complex Hermitian** $3 \times 3$ determinantal cubics have $4 \cdot 9 - 16 = 20 = \binom{6}{3}$ parameters and represent *every* smooth 4-variable hyperbolic / real-stable cubic. Moreover, complex Hermitian PSD matrices define complex Determinantal Point Processes (GUE eigenvalues, magnetic spanning trees, Bergman/Ginibre kernels).

### Main Formalized Theorems

- **`isHermPD_det_pos`**: Every $d \times d$ complex Hermitian positive definite matrix has real, strictly positive determinant (`(M.det).im = 0 ∧ 0 < (M.det).re`), proved **100% basis-free** by Schur-complement induction (`Matrix.det_fromBlocks₁₁`).
- **`herm_inv_sub_add_inv_psd`**: Basis-free complex Hermitian Loewner inversion monotonicity: $B^{-1} - (B + E)^{-1} = (B + E)^{-1}(E + E B^{-1} E)(B + E)^{-1} \succeq 0$.
- **`det_herm_all_deg_basis_free_sos_id` / `det_herm_all_deg_basis_free_sos`**: Exact all-degree complex Hermitian SOS identity:
  $$\mathrm{Re}\Bigl(\langle x, W x\rangle \langle y, W y\rangle - (\det A - c \det B)\bigl(\det A \det U_A - c \det B \det U_B\bigr)\Bigr) = |\langle x, W y\rangle|^2 + (1 - \alpha)(\det A)(\det B)\det(U_B - U_A) \ge 0$$
  for all $\alpha \le 1$, where $A = B + E$, $c = 1 - \alpha$, and $W = (\det A) A^{-1} - c (\det B) B^{-1}$.
- **`det_herm_all_deg_lower_cutoff_rr2`**: Full all-$d$ ($d \ge 1$), all-$n$ ($n \ge 3$) complex Hermitian PSD determinantal lower-cutoff $\mathrm{RR}_2$ for arbitrary ranks $r_B, r_E, r_u, r_v$ and every $\alpha \le 1$.
- **`herm_dpp_lower_cutoff_neg_corr`**: Exact pairwise negative correlation under $|T \cap R| \ge 1$ for every complex Hermitian rank-1 frame / $L$-ensemble DPP.

---

## 3. Open Frontier Directions

1. **5+ blocks ($B \succ 0$) with two simultaneous lower cutoffs**: Numerical experiments (5,000 random trials across $d \in \{2, \dots, 5\}$) show **0 violations** of the 4-term Jacobi defect even before adding $(x^\top W y)^2$, whereas the decoupled $2 \times 2$ diamond inequality fails — showing that the coupling between $\det(B + E_S)$ and $(B + E_S)^{-1}$ via Schur complements / $\log\det$ submodularity is essential.
2. **Higher-degree $(k_1, l_1) < (k_2, l_2)$ $\mathrm{RR}_2$ for $d \ge 4$**: Our all-degree theorem proves the fundamental $(0,0)$–$(1,1)$ $\mathrm{RR}_2$ inequality (which is exact pairwise negative correlation for all DPPs and linear matroids, and suffices for full degree-3 interval-report CNA). Understanding the exact scope of higher-order $(k_1, l_1)$–$(k_2, l_2)$ $\mathrm{RR}_2$ under non-Pólya–Schur cutoffs in degree $d \ge 4$ remains open.
