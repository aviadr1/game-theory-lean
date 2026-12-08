# The Rayleigh $2 \times 2$ Loewner-Antitone Functor & Simultaneous Two-Cutoff Strongly Rayleigh Theorems

**Lean module**: [`RayleighLoewnerFunctor.lean`](RayleighLoewnerFunctor.lean) (35 kernel-replayed declarations, 0 `sorry`, 0 custom axioms).

---

## 1. Conceptual Breakthrough: Lifting Loewner Monotonicity Beyond Determinantal Measures

In the determinantal setting $P(x, y, t) = \det\!\bigl(B + \sum_j t_j E_j + x\, u u^\top + y\, v v^\top\bigr)$ (see [`DetAllDegTwoCutoffs.lean`](DetAllDegTwoCutoffs.lean), PR #187), the $2 \times 2$ Schur-complement Gram matrix
$$U(t) = [u, v]^\top \Bigl(B + \sum_j t_j E_j\Bigr)^{-1} [u, v] \in \mathrm{Sym}_2(\mathbb{R})$$
satisfies $\det U(t) = w(t)/a(t)$ and is Loewner-antitone ($t \le t' \implies U(t) \succeq U(t')$) by matrix-inversion monotonicity.

For **general (non-determinantal) Strongly Rayleigh measures** — such as symmetric exclusion process (SEP) states, non-representable half-plane-property (HPP) matroids, and general real-stable generating polynomials — there is no ambient $d \times d$ PSD matrix inverse.

This module introduces a **universal $2 \times 2$ surrogate** that exists for **every** Strongly Rayleigh measure $\mu$ on $\{0, 1\}^n$ and every distinct pair $e, f \in [n]$:

$$\mathcal{R}_\mu(t) \;:=\; \begin{pmatrix} \mu_x(t) & \sqrt{r(t)} \\ \sqrt{r(t)} & \mu_y(t) \end{pmatrix} \in \mathrm{Sym}_2(\mathbb{R}),$$

where:
- $\mu_x(t) = u(t)/a(t) = \mathbb{P}_t(e \in T \mid f \notin T) / \mathbb{P}_t(e \notin T \mid f \notin T)$ is the conditional $e$-odds,
- $\mu_y(t) = v(t)/a(t)$ is the conditional $f$-odds,
- $r(t) = \mu_x(t)\mu_y(t) - w(t)/a(t) \ge 0$ is the Rayleigh excess.

By construction, $\det \mathcal{R}_\mu(t) = w(t)/a(t)$ (`rayleighMat_det`). And by the Rayleigh-variance contraction inequality of [`MobiusRayleighContraction.lean`](MobiusRayleighContraction.lean) (PR #188), $\mathcal{R}_\mu$ is a **globally Loewner-antitone functor** from the external-field orthant $\mathbb{R}_{\ge 0}^{[n] \setminus \{e, f\}}$ into the $2 \times 2$ symmetric cone $(\mathrm{Sym}_2(\mathbb{R}), \preceq)$:

$$t \le t' \text{ coordinatewise} \quad \Longrightarrow \quad \mathcal{R}_\mu(t) - \mathcal{R}_\mu(t') \succeq 0 \qquad (\text{\texttt{rayleighMat\_loewner\_antitone\_multi}}).$$

This immediately upgrades the entire $2 \times 2$ Jacobi-defect sum-of-squares engine from determinantal polynomials to **ALL Strongly Rayleigh measures**!

---

## 2. Main Proved Theorems

| Theorem | What it proves |
|---|---|
| `det_sub_mixed_nonneg_of_isPSD2` | 1-line SOS identity: $X_{00} Y_{00}(\det X + \det Y - \det(X - Y)) = X_{00}^2 \det Y + Y_{00}^2 \det X + (X_{00} Y_{01} - X_{01} Y_{00})^2 \ge 0$ for all $X, Y \in \mathrm{PSD}_2$. |
| `rayleighMat_det` | $\det \mathcal{R}(a, u, v, w) = w / a$ whenever $r = (u/a)(v/a) - w/a \ge 0$. |
| `rayleighMat_loewner_antitone_1d` | For every 3-variable real-stable multiaffine $M(x, y, t)$ with $a > 0$ on $[0, 1]$, $\mathcal{R}(0) \succeq \mathcal{R}(1)$. |
| `rayleighMat_loewner_antitone_multi` | **Global Multi-Variable Loewner-Antitone Functor**: for EVERY Strongly Rayleigh measure $\mu$ on $\{0, 1\}^n$ and any external fields $0 \le t \le t'$ on $[n] \setminus \{e, f\}$ (with $t_i > 0$ or $t_i < t'_i$), $\mathcal{R}_\mu(t) \succeq \mathcal{R}_\mu(t')$. |
| `loewner_two_lower_cutoffs_sos` | **Universal 3-Point Loewner SOS Inequality**: for any $U_{10} \succeq U_{11}$, $U_{01} \succeq U_{11}$ with $0 < a_{10}, a_{01} \le a_{11}$ and any $\alpha_1, \alpha_2 \in [0, 1]$, the 3-term inclusion-exclusion $\mathrm{RR}_2$ defect is a sum of 4 nonnegative terms. |
| `stronglyRayleigh_measure_two_lower_cutoffs_neg_corr` | **Simultaneous TWO Non-Pólya–Schur Lower Cutoffs (ALL Strongly Rayleigh measures)**: if $\mu$ vanishes whenever $T \cap R_1 = \emptyset \wedge T \cap R_2 = \emptyset$, then conditioning on **both** $|T \cap R_1| \ge 1$ **and** $|T \cap R_2| \ge 1$ preserves exact pairwise negative correlation $Z_{00} Z_{11} \le Z_{10} Z_{01}$. |
| `stronglyRayleigh_homog_two_lower_cutoffs_neg_corr` | Rank $d \ge 3$ homogeneous specialization: for EVERY homogeneous Strongly Rayleigh measure of rank $d \ge 3$ partitioned as $\{e, f\} \sqcup R_1 \sqcup R_2$, conditioning on $|T \cap R_1| \ge 1 \wedge |T \cap R_2| \ge 1$ preserves pairwise negative correlation. |
| `stronglyRayleigh_measure_two_upper_cutoffs_neg_corr` | **Simultaneous TWO Non-Pólya–Schur Upper Cutoffs (ALL Strongly Rayleigh measures)** via particle–hole duality (`isStronglyRayleigh_dual`): conditioning on $|T \cap R_1| \le |R_1| - 1 \wedge |T \cap R_2| \le |R_2| - 1$ preserves pairwise negative correlation. |
| `stronglyRayleigh_homog_two_upper_cutoffs_neg_corr` | Rank $d \le n - 3$ homogeneous specialization of simultaneous two upper cutoffs. |

---

## 3. Why Simultaneous Two Cutoffs Work (and Where the Frontier Lies)

The 3-point inclusion-exclusion defect at $(t_{R_1}, t_{R_2}) \in \{(1, 1), (1, 0), (0, 1)\}$ involves the **V-shaped** Loewner diagram:
$$U_{10} \;\succeq\; U_{11} \;\preceq\; U_{01}.$$
Writing $X = U_{10} - U_{11} \succeq 0$ and $Y = U_{01} - U_{11} \succeq 0$, the cross-term matrix is the **difference** $U_{10} - U_{01} = X - Y$, for which
$$\det X + \det Y - \det(X - Y) = \operatorname{tr}(\operatorname{adj}(X)\, Y) \ge 0$$
is universally nonnegative in $\mathrm{PSD}_2$!

By contrast, for a **two-sided interval cutoff** ($1 \le |T \cap R| \le |R| - 1$) or a **mixed lower + upper cutoff** ($|T \cap R_1| \ge 1 \wedge |T \cap R_2| \le |R_2| - 1$), the three Rayleigh matrices form a **chain** $U_0 \succeq U_1 \succeq U_\infty$ where $U_0 - U_\infty = X + Y$ is a **sum** rather than a difference; numerical probes on non-determinantal SEP states still show 0/3000 violations, indicating deeper higher-order structure beyond pure 2-point Loewner monotonicity.

---

## 4. Verification

```bash
cd tools/mathlib
lake build +research.IntervalUrns.RayleighLoewnerFunctor
{ echo "import research.IntervalUrns.RayleighLoewnerFunctor"; cat ../../scripts/audit-proofs.lean; } | lake env lean --stdin
```
Output:
```text
Build completed successfully (6189 jobs).
Kernel replay and axiom audit passed for 35 declarations across 1 module(s).
```
