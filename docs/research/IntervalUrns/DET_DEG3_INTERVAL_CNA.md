# Breaking the Non-Pólya–Schur Barrier: Full All-$n$ Degree-3 Interval-Report CNA for PSD Determinantal Polynomials

Companion note to [`DetDeg3IntervalCNA.lean`](DetDeg3IntervalCNA.lean) (and [`RealStablePolyaSchur.lean`](RealStablePolyaSchur.lean)).

## 1. The Non-Pólya–Schur Barrier for $n \ge 4$ Blocks

In [`RealStablePolyaSchur.lean`](RealStablePolyaSchur.lean), we proved that arbitrary nonnegative Pólya–Schur multipliers (`factorMult`) preserve real stability for all $n$ and all degrees $d$, yielding global $\mathrm{RR}_2$ (`realStable_polyaSchur_rr2`) for exact pins and length-2 intervals, as well as full Borcea–Brändén–Liggett CNA for homogeneous Strongly Rayleigh measures (`stronglyRayleigh_block_cna`).

However, **interval reports of length $\ge 3$ break real stability**. Specifically, at degree $d = 3$, conditioning a background block on the length-3 interval $B_{r_0} \in \{1, 2, 3\}$ (i.e., the lower cutoff $B_{r_0} \ge 1$, weight sequence $w_{r_0} = (0, 1, 1, 1)$) or $B_{r_0} \in \{0, 1, 2\}$ (upper cutoff $B_{r_0} \le 2$, weight sequence $w_{r_0} = (1, 1, 1, 0)$) has binomial symbol
$$1 + 3t + 3t^2 \quad \text{or} \quad 3t + 3t^2 + t^3,$$
whose discriminant is $9 - 12 = -3 < 0$. By the Borcea–Brändén characterization of stability preservers, these diagonal operators **do not preserve real stability** (nor even Lorentzianity of the reduced generating polynomial). Thus, proving Swee Hong Chan's Question 7.1 (`IntervalReportsCNA`) for $n \ge 4$ blocks in the real-stable / determinantal setting requires genuinely **non-Pólya–Schur** techniques.

## 2. Main Results Proved in `DetDeg3IntervalCNA.lean`

All results below are formalized in Lean 4 with zero `sorry`, zero custom axioms, and full kernel replay (`Kernel replay and axiom audit passed for 279 declarations across 2 module(s)` jointly with `RealStablePolyaSchur.lean`).

### 2.1. Universal $3 \times 3$ Adjugate Identity and Exact 3-Term SOS Certificate

For any $3 \times 3$ PSD matrix $D = \sum_{k=1}^K w_k w_k^\top \succeq 0$, let $W := (1 + \mathrm{tr}\,D)\, I_3 - D$.

- **`adj3_one_add_tr_sub`**: Basis-free $3 \times 3$ adjugate identity:
  $$\mathrm{adj}\bigl((1 + \mathrm{tr}\,D)\,I_3 - D\bigr) = (1 + \mathrm{tr}\,D + e_2(D))\,I_3 + D + D^2.$$
- **`det3_rank1_lower_cutoff_sos`**: For any vectors $u, v \in \mathbb{R}^3$ and any $D = \sum_{k=1}^K w_k w_k^\top$,
  $$(1 + \mathrm{tr}\,D + e_2(D))\|u \times v\|^2 \le \langle u, W u \rangle \langle v, W v \rangle,$$
  proved via the exact 3-term Sum-of-Squares identity (via Cauchy–Binet `bil3_cauchy_binet`):
  $$\langle u, W u \rangle \langle v, W v \rangle - (1 + \mathrm{tr}\,D + e_2(D))\|u \times v\|^2 = \langle u, W v \rangle^2 + \langle u \times v, D(u \times v) \rangle + \|D(u \times v)\|^2 \ge 0.$$

### 2.2. All-Degree ($d \ge 2$) Exact Lower-Cutoff Identity

To understand why the lower cutoff $w_{r_0} = (\alpha, 1, \dots, 1)$ with $\alpha \in [0, 1]$ (`Ordered` weight) works in **every** degree $d \ge 2$ — and why $\alpha > 1$ fails — we prove the exact all-degree identity on $\det(x A + y B + z I_d + w\,\mathrm{diag}(d_1, \dots, d_d))$:

- **`all_deg_lower_cutoff_exact_id`** & **`det_all_deg_lower_cutoff_sos`**: For every $d \ge 2$, every $d_1, \dots, d_d \ge 0$, every $\alpha \in [0, 1]$, and every pair of indices $i \ne j \in \{1, \dots, d\}$,
  $$w_i(\alpha)\, w_j(\alpha) - M_\alpha(0, 0)\, w_{ij}(\alpha) = (1 - \alpha) \prod_{k \ne i, j} d_k(1 + d_k) \ge 0,$$
  giving an exact Sum-of-Squares certificate for $M_\alpha(0,0) M_\alpha(1,1) \le M_\alpha(1,0) M_\alpha(0,1)$ for all $d \ge 2$ and all $\alpha \in [0, 1]$, with exact sign flip at $\alpha > 1$.

### 2.3. All-$n$ ($n \ge 2$) Degree-3 Interval-Report $\mathrm{RR}_2$ and Full CNA

For any $n \ge 2$ and any $X : \mathrm{Fin}\,n \to M_{3 \times 3}(\mathbb{R})$ encoding arbitrary $3 \times 3$ PSD matrices $A_j = X_j^\top X_j$:

- **`evalC_det3Tensor`** & **`realStable_det3Tensor`**: The symmetric degree-3 tensor `det3Tensor X` satisfies
  $$\mathrm{evalC}(\mathrm{det3Tensor}\,X)(z) = \det\!\Bigl(\sum_{j=1}^n z_j X_j^\top X_j\Bigr),$$
  has nonnegative coefficients (`det3Tensor_coeff_nonneg`), strictly positive coefficients when every $X_j$ is nonsingular (`det3Tensor_coeff_pos`), and is real-stable whenever at least one $X_{j_0}$ is nonsingular (`realStable_det3Tensor`).
- **`det3_lower_cutoff_rr2`**: For any $n$, any $X$, any three distinct blocks $u, v, r_0$, and any surviving background subset $S \subseteq \mathrm{Fin}\,n \setminus \{u, v, r_0\}$, conditioning on the non-Pólya–Schur lower cutoff $B_{r_0} \ge 1$ (and $B_k = 0$ for $k \notin \{u, v, r_0\} \cup S$) satisfies $\mathrm{RR}_2$:
  $$M(0, 0) M(1, 1) \le M(1, 0) M(0, 1).$$
  The proof reduces nonsingular $X_{r_0}$ to $Z_{r_0} = I_3$ via congruence $Z_j := X_j X_{r_0}^{-1}$, applies `det3_rank1_lower_cutoff_sos` summed over row pairs $(p, q) \in (\mathrm{Fin}\,3)^2$, and handles singular $X_{r_0}$ by perturbation $X_j + \varepsilon I_3$ as $\varepsilon \to 0^+$.
- **`det3_interval_rr2`**: For **any** $n$ and **any** interval bounds $a, b : \mathrm{Fin}\,n \to \mathbb{N}$ on all $n$ blocks simultaneously, the interval-conditioned count law `det3IntervalLaw X a b` satisfies global $\mathrm{RR}_2$ on every pair of distinct blocks $(u, v)$ and every $i_1 \le i_2$, $j_1 \le j_2$. The proof exhaustively decomposes the background lower cutoffs $L := \{r \notin \{u,v\} : a_r \ge 1\}$ into four cases:
  1. Some $a_r \ge 2$ or $b_r < a_r$ or $|L| \ge 2$: $M(i_2, j_2) = 0$.
  2. $|L| = 0$: apply `realStable_polyaSchur_rr2` to blocks with $b_r \in \{0, 1\}$; upper cutoffs $b_r = 2$ only shrink $M(0, 0)$ while leaving $M(i, j)$ unchanged for $i + j \ge 1$.
  3. $|L| = 1$ with $L = \{r_0\}$ and $b_{r_0} = 1$: exact pin $B_{r_0} = 1$ via `realStable_polyaSchur_rr2` + upper-cutoff shrinking of $M(0, 0)$.
  4. $|L| = 1$ with $L = \{r_0\}$ and $b_{r_0} \ge 2$: non-Pólya–Schur lower cutoff `det3_lower_cutoff_rr2` + upper-cutoff shrinking of $M(0, 0)$.
- **`det3_interval_cna`** (**Main Theorem**): Upgrading `det3_interval_rr2` via `count_law_NA_of_rr2` (since interval constraints are closed under threshold pinning on any disjoint block subset), for **every** $n$, **every** $X : \mathrm{Fin}\,n \to M_{3 \times 3}(\mathbb{R})$, **every** simultaneous interval report $B_j \in [a_j, b_j]$, and **every** pair of disjoint block subsets $I, J$, increasing local tests on $I$ and $J$ are negatively correlated:
  $$\mathrm{negCovCounts}\,3\,(\mathrm{det3IntervalLaw}\,X\,a\,b)\,f\,g.$$

## 3. Scope and Open Frontier

What is **proved** here:
- Full all-$n$ ($n \ge 2$) degree-3 interval-report CNA for **all** $3 \times 3$ PSD determinantal polynomials $\det(\sum_{j=1}^n z_j A_j)$ ($A_j = X_j^\top X_j \succeq 0$).
- Exact all-degree ($d \ge 2$) lower-cutoff SOS certificate (`det_all_deg_lower_cutoff_sos`) on $\det(x A + y B + z I_d + w\,\mathrm{diag}(d_1, \dots, d_d))$ for all $\alpha \in [0, 1]$.

What remains **open**:
- General (non-determinantal) degree-3 homogeneous real-stable polynomials for $n \ge 4$ under length-3 intervals (determinantal polynomials are a strict subset of hyperbolic/real-stable cubics for $n \ge 4$).
- Degree $d \ge 4$ general multi-block interval-report CNA (where both $B_r \in [1, d-1]$ and arbitrary products of non-Pólya–Schur `Ordered` weights appear simultaneously).
