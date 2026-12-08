# Non-Commuting All-$k$ Unit-Box $\mathrm{RR}_2$ Minors via Derivative-Rescaling Reduction to Degree 2

Companion note to `StronglyRayleighAllKBoxes.lean` (`IntervalUrns.StronglyRayleighAllKBoxes`).

## 1. Main Proved Theorems

All results compile in Lean 4 with **zero errors, zero warnings, zero `sorry`**, and depend only on standard axioms `[propext, Classical.choice, Quot.sound]`:

| Theorem | Scope | Statement |
| --- | --- | --- |
| `tensor_allK_unitBox_rr2_minor` | All $d = m + 2 \ge 2$, all $n$, all $k = n - 2$ background blocks | For **every** nonnegative homogeneous real-stable tensor $T \in \mathrm{SymTensor}(m+2, n)$ (no strict-positivity, no commutativity, no determinantal assumption), every $u \neq v$, and every $i_1, j_1, L_r$ with $i_1 + j_1 + \sum_{r \notin \{u, v\}} L_r = m$, the $(u, v)$ marginal table $M$ of `tensorCountLaw T` restricted to $\prod_{r \notin \{u, v\}} [L_r, L_r + 1]$ satisfies $M(i_1, j_1) M(i_1 + 1, j_1 + 1) \le M(i_1 + 1, j_1) M(i_1, j_1 + 1)$. |
| `stronglyRayleigh_allK_unitBox_rr2_minor` | All $d = m + 2 \ge 2$, all $n$, all $N$, all $k = n - 2$ | Lifts `tensor_allK_unitBox_rr2_minor` via `srBlockLaw_tensor_encoding` to **every** homogeneous Strongly Rayleigh measure `IsHomogeneousSR (m + 2) μ` and **every** $n$-block partition `block : Fin N → Fin n`. |
| `stronglyRayleigh_deg4_4block_12_12_minor` | $d = 4$, $n = 4$ ($k = 2$), all $N$ | Explicit specialization resolving the non-commuting $d = 4, n = 4$ $(0, 0) < (1, 1)$ minor under simultaneous $[1, 2] \times [1, 2]$ background intervals: $M(0, 0) M(1, 1) \le M(1, 0) M(0, 1)$. |

This breaks through the **non-commuting $k \ge 2$ barrier** for all degrees $d \ge 4$ and all numbers of background blocks $k = n - 2$ simultaneously on every unit-width box $\prod_{r \notin \{u, v\}} [L_r, L_r + 1]$ touching the $(i_1, j_1)$ simplex hyperplane $i_1 + j_1 + \sum_{r \notin \{u, v\}} L_r = d - 2$.

## 2. Proof Mechanism: Derivative-Rescaling Reduction to Degree 2

1. **Positive linear perturbation (`perturbTensor`)**: For $\varepsilon > 0$, define $P_\varepsilon(z) = P(z + \varepsilon \sum_i z_i)$. Because $\operatorname{Im}(z_j + \varepsilon \sum_i z_i) = \operatorname{Im}(z_j) + \varepsilon \sum_i \operatorname{Im}(z_i) > 0$ on $\mathbb{H}^n$, `perturbTensor ε T` preserves `RealStable` in one line, makes every tensor entry strictly positive (since $P(i, \dots, i) \neq 0$ forces at least one strictly positive entry), and converges entrywise to $T$ as $\varepsilon \to 0^+$.
2. **Iterated Gauss–Lucas differentiation (`derivIter`)**: Choose any tuple $b : \mathrm{Fin}\, m \to \mathrm{Fin}\, n$ with occupancy $x_0(u) = i_1$, $x_0(v) = j_1$, and $x_0(r) = L_r$ for $r \notin \{u, v\}$. Iterating `realStable_deriv` along $b$ produces a strictly positive degree-2 real-stable tensor `derivIter b T_ε : SymTensor 2 n`.
3. **Coordinate rescaling (`scaleTensor`)**: Rescale each background coordinate $r \notin \{u, v\}$ by $\lambda_r = \frac{1}{L_r + 1} > 0$ (leaving $u, v$ unscaled) to form $T_2 = \mathrm{scaleTensor}\,\lambda\,(\mathrm{derivIter}\,b\,T_\varepsilon)$. Positive coordinate rescaling preserves `RealStable` and nonnegativity.
4. **Degree-2 all-$n$ engine (`pf2TiltRR2_deg2_all_n`)**: Apply the unconditional degree-2 all-$n$ theorem (PR #207) to $T_2$ with $w_2(r) = \mathbf{1}_{[0, 1]}$ on every $r \notin \{u, v\}$.
5. **Exact factorial cancellation**: For every $y \in \mathrm{validCounts}(2, n)$ with $y_r \le 1$ for all $r$, setting $x = x_0 + y \in \mathrm{validCounts}(m + 2, n)$ gives
   $$\prod_{r \notin \{u, v\}} \frac{(x_0(r) + y_r)!}{x_0(r)!} = \prod_{r \notin \{u, v\}} (L_r + 1)^{y_r} = \prod_{r \notin \{u, v\}} \lambda_r^{-y_r},$$
   which cancels the rescaling factor $\prod_r \lambda_r^{y_r}$ **identically** on the entire $k$-dimensional unit box $\prod_{r \notin \{u, v\}} [L_r, L_r + 1]$! The remaining $(u, v)$ factors are $(i_1 + 1)^{y_u} (j_1 + 1)^{y_v}$, which factor out of the four corners $(a, b') \in \{0, 1\}^2$ and cancel identically between $M(i_1, j_1) M(i_1+1, j_1+1)$ and $M(i_1+1, j_1) M(i_1, j_1+1)$.
6. **Limit $\varepsilon = 1 / (k + 1) \to 0^+$**: Transfers the closed inequality from strictly positive `perturbTensor ε T` to every nonnegative real-stable tensor $T$.

## 3. Why Alternative Mechanisms Were Ruled Out

Before arriving at the derivative-rescaling reduction, we systematically tested candidate mechanisms from outside the Pólya–Schur / exponential-envelope toolkit (guided by `docs/lefttosolve` and `lefttosolve.com`):

| Candidate Mechanism | Source | Experimental Result | Structural Reason for Failure / Block |
| --- | --- | --- | --- |
| **Witten 1-Form Laplacian / Helffer–Sjöstrand** | `mo-423253` | Continuous Gaussian diagonal perturbation $(\Sigma^{-1}+D)^{-1}_{01} \le \Sigma_{01} \le 0$ passed 1,000/1,000 tests; **failed monotonicity** on discrete SR ($d=4, n=4$ non-commuting `detGram`, $[1,2]\times[1,2]$: `Cov_tilted > Cov_untilted` in 7/200 cases, though `Cov_tilted > 0` in 0/200). | On discrete SR measures, $\operatorname{Hess}(-\log \nu)$ is state-dependent, so diagonal tilting does not monotone-decrease covariance uniformly even when the tilted covariance stays $\le 0$. |
| **Strong Stochastic Coupling / SCP** | `strongly-rayleigh-sequential-truncation-monotonicity.lean` | Fails immediately at $r = 1$ downward truncation on $(z_0 + z_3)(z_1 + z_2)$: $\mathbb{P}(2 \in S \mid 0 \in S, X_R \le 1) = 1.0 > 0.5$ (Barrier 2). | Full-configuration downward coupling is strictly false under upper-threshold conditioning; only block-count level (or sequential truncation) monotonicity can hold (0/4,050 violations at $m=3, h=2, r=2$). |
| **Marcus–de Oliveira Commuting Hull** | `DeterminantalConjecture` | 0/300 violations on non-commuting $d=4, n=4$ $[1,2]\times[1,2]$ (min rel diff $+0.0494$). | `IntervalRR2` is a quadratic minor inequality and is **not closed under convex mixtures**, so writing a non-commuting determinant as a convex combination of commuting ones does not transfer $\mathrm{RR}_2$. |
| **Lorentzian / Higher-Degree Hodge–Riemann & Tropical M-Convexity** | Brändén–Huh / Murota | Fano matroid $F_7$ (0/2,000 `PF2RR2` violations) and Vámos matroid $V_8$ (0/500 4-block `IntervalRR2` violations) both pass despite being **non-SR**; Murota's box-restriction theorem proves the tropical ($\beta \to \infty$) limit for all $d, n, k$. | Suggests the true general mechanism is Lorentzian / Hodge–Riemann rather than strictly stability-based, and motivated our derivative-rescaling reduction (which uses only differentiation + positive rescaling + degree-2 Lorentzianity/stability). |

## 4. Exact Remaining Frontier B Boundary

For wider background intervals $[L_r, U_r]$ with $U_r \ge L_r + 2$ (such as Goldman's Theorem 3 on $[1, d] \times [1, d]$ at $d = 4, n = 4$), a point with $y_r = 2$ (i.e., $x_r = L_r + 2$) contributes a factorial ratio
$$\frac{x_0(r)! \cdot 2!}{(x_0(r) + 2)!} \cdot \lambda_r^{-2} = \frac{2 (L_r + 1)^2}{(L_r + 1)(L_r + 2)} = \frac{2(L_r + 1)}{L_r + 2},$$
so the inverse weight on $y_r = 2$ relative to `tensorCountLaw T₂` is $\frac{L_r + 2}{2(L_r + 1)}$. This equals $1$ at $L_r = 0$ (recovering the top-diagonal case) and drops to $\frac{3}{4} < 1$ at $L_r = 1$ — meaning the $y_r = 2$ diagonal entry in the negative corner $M(0, 0)$ gets *under-weighted* by $\frac{3}{4}$ if one simply plugs $w_2 = \mathbf{1}_{[0, 2]}$ into degree 2.

Thus the exact remaining Frontier B open targets are:
1. **Wider non-commuting intervals ($U_r - L_r \ge 2$ with $L_r \ge 1$)**: e.g., Goldman's Theorem 3 ($d = 4, n = 4$, $[1, 4] \times [1, 4]$ at $(0, 0) < (1, 1)$), where the $\frac{L_r + 2}{2(L_r + 1)} < 1$ diagonal defect must be absorbed by a genuinely higher-degree ($d \ge 4$) mechanism.
2. **General non-indicator $\mathrm{PF}_2$ weights at $d = 3, n \ge 4$**: interior $(0, 1)^2$ minors where $w_r(0) w_r(2) = w_r(1)^2$ is not tight and $k \ge 2$ background blocks carry general $\mathrm{PF}_2$ weights.
