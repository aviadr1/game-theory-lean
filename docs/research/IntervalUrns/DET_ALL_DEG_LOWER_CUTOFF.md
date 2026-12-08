# All-Degree ($d \ge 2$), All-Block ($n \ge 3$) Non-Pólya–Schur Lower-Cutoff $\mathrm{RR}_2$ for PSD Determinantal Polynomials

Companion note to [`DetAllDegLowerCutoff.lean`](DetAllDegLowerCutoff.lean), lifting the degree-3 determinantal lower-cutoff theorem of [`DetDeg3IntervalCNA.lean`](DetDeg3IntervalCNA.lean) to **arbitrary degree $d \ge 2$** and **arbitrary block count $n \ge 3$**.

All theorems below are kernel-verified in Lean 4 with zero `sorry` and zero custom axioms (`python3 tools/mathlib/verify.py`).

## 1. Context: Crossing the Non-Pólya–Schur Barrier in Every Degree $d \ge 2$

In [`NonPolyaSchur.lean`](NonPolyaSchur.lean) (`upperCutoff_symbol_not_realRooted`), we proved that for every degree $d \ge 3$, the length-$d$ interval cutoffs $B_r \le d - 1$ and (by reversal) $B_r \ge 1$ lie strictly outside the Borcea–Brändén / Pólya–Schur real-stability-preserving class. While [`NonPolyaSchur.lean`](NonPolyaSchur.lean) established the all-$n$, all-$d$ upper cutoff $B_r \le d - 1$ (`realStable_all_deg_upper_cutoff_rr2`), the lower cutoff $B_{r_0} \ge 1$ was previously proved only for $3 \times 3$ determinantal cubics (`det3_lower_cutoff_rr2` in [`DetDeg3IntervalCNA.lean`](DetDeg3IntervalCNA.lean)) and for diagonal $D$ (`det_all_deg_lower_cutoff_sos`).

## 2. Main Results in `DetAllDegLowerCutoff.lean`

### 2.1. General-Degree $d \times d$ PSD Determinantal Tensor & Real Stability
For **any** degree $d$, **any** block count $n$, and **any** $X : \mathrm{Fin}\,n \to M_{d \times d}(\mathbb{R})$ encoding $d \times d$ PSD matrices $A_j = X_j^\top X_j$:
- **`detTensor` & `detTensor_coeff_nonneg`**: defines the symmetric $d$-tensor via general-$d$ Cauchy–Binet,
  $$(\mathrm{detTensor}\,d\,X).\mathrm{coeff}(a) = \frac{1}{d!} \sum_{p : \mathrm{Fin}\,d \to \mathrm{Fin}\,d} \det\bigl(X_{a(i),\, p(i),\, j}\bigr)^2 \ge 0.$$
- **`evalC_detTensor`**: proves the exact complex determinant evaluation for all $d, n$:
  $$\mathrm{evalC}(\mathrm{detTensor}\,d\,X)(z) = \det\!\Bigl(\sum_{j=1}^n z_j\, X_j^\top X_j\Bigr).$$
- **`realStable_detTensor`**: proves `RealStable (detTensor d X)` whenever at least one $X_{j_0}$ is nonsingular (via the Hermitian quadratic form $\mathrm{Im}\,\langle v, M v \rangle = \sum_j \mathrm{Im}(z_j) \|X_j v\|^2$).

### 2.2. Congruence, Bivariate Determinant Expansion, and Spectral Diagonalization
- **`detTensor_mul_right`**: right multiplication $X_j \mapsto X_j Q$ scales every tensor coefficient by $(\det Q)^2$.
- **`det_diag_bivar_expansion`**: extracts the exact $(0,0)$, $(1,0)$, $(0,1)$, and $(1,1)$ bivariate coefficients of $\det(x A + y B + \mathrm{diag}(g))$ for arbitrary $d$ directly from the Leibniz expansion.
- For nonsingular $X_{r_0}$, congruence by $Q = X_{r_0}^{-1} U$ — where $U$ is the orthogonal eigenvector matrix of $D = \sum_{k \in S} (X_k X_{r_0}^{-1})^\top (X_k X_{r_0}^{-1}) \succeq 0$ from Mathlib's Spectral Theorem (`Matrix.IsHermitian.conjStarAlgAut_star_eigenvectorUnitary`) — simultaneously sends $X_{r_0}^\top X_{r_0} \mapsto I_d$ and $\sum_{k \in S} X_k^\top X_k \mapsto \mathrm{diag}(d_1, \dots, d_d)$ with $d_k \ge 0$.

### 2.3. Main Theorem (`det_all_deg_lower_cutoff_rr2`)
For **every** degree $d \ge 2$, **every** block count $n \ge 3$, **every** $X : \mathrm{Fin}\,n \to M_{d \times d}(\mathbb{R})$, **every** distinct $u, v, r_0 \in \mathrm{Fin}\,n$, **every** background subset $S$ disjoint from $\{u, v, r_0\}$, and **every** lower-cutoff weight $\alpha \in [0, 1]$ on $B_{r_0} = 0$ (including the non-Pólya–Schur length-$d$ interval $B_{r_0} \ge 1$ at $\alpha = 0$),
$$M_\alpha(0, 0)\, M_\alpha(1, 1) \le M_\alpha(1, 0)\, M_\alpha(0, 1).$$
Nonsingular $X_{r_0}$ reduces via spectral congruence to `det_all_deg_lower_cutoff_sos`, and singular $X_{r_0}$ follows by perturbing $X_{r_0} \mapsto X_{r_0} + \varepsilon I_d$ (using finiteness of roots of $\det(X_{r_0} + \varepsilon I_d) = (-X_{r_0}).\mathrm{charpoly}(\varepsilon)$) and letting $\varepsilon \to 0^+$.

## 3. Remaining Open Frontier
- **Higher minors $M_\alpha(i_1, j_1) M_\alpha(i_2, j_2) \le M_\alpha(i_1, j_2) M_\alpha(i_2, j_1)$ for $d \ge 4$** and **simultaneous multi-block non-Pólya–Schur intervals** (e.g. $B_{r_1} \ge 1$ and $B_{r_2} \ge 1$ for $d \ge 4$).
- **Non-determinantal homogeneous real-stable polynomials** for $n \ge 4, d \ge 3$ under length-$\ge 3$ intervals.
