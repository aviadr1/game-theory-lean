# General Strongly Rayleigh Non-Pólya–Schur Lower-Cutoff Theorem (All Degrees, All $n$)

This note documents [`MobiusRayleighContraction.lean`](MobiusRayleighContraction.lean), which removes **all determinantal, matroidal, distinct-roots, and degree assumptions** and proves the non-Pólya–Schur lower-cutoff $\mathrm{RR}_2$ and pairwise negative correlation theorems for **arbitrary** Strongly Rayleigh distributions on $\{0, 1\}^n$ and **arbitrary** 3-variable real-stable polynomials multiaffine in $(x, y)$.

In particular, the theorem covers **non-determinantal** Strongly Rayleigh distributions (such as states of the Symmetric Exclusion Process, Borcea–Brändén–Liggett measures, and non-representable half-plane property matroids), as well as repeated-root cases without any perturbation argument.

---

## 1. Main Theorems

Let $M(x, y, t) = a(t) + x\,u(t) + y\,v(t) + x y\,w(t) \in \mathbb{R}[x, y, t]$ be **any** 3-variable real-stable polynomial (no zeros in $\mathbb{H}^3$) with $a(t) > 0$ on $[0, 1]$. Define the conditional means and normalized Rayleigh difference:
$$\mu_x(t) := \frac{u(t)}{a(t)}, \qquad \mu_y(t) := \frac{v(t)}{a(t)}, \qquad r(t) := \mu_x(t)\mu_y(t) - \frac{w(t)}{a(t)}.$$

### Theorem 1 — Rayleigh-Variance Contraction (`stronglyRayleigh_rayleigh_contraction`)
Under the above hypotheses:
1. $\mu_x(1) \le \mu_x(0)$ and $\mu_y(1) \le \mu_y(0)$,
2. $r(0) \ge 0$ and $r(1) \ge 0$, and
3. **Rayleigh-variance contraction inequality**:
   $$\Bigl(\sqrt{r(0)} - \sqrt{r(1)}\Bigr)^2 \;\le\; \bigl(\mu_x(0) - \mu_x(1)\bigr)\bigl(\mu_y(0) - \mu_y(1)\bigr).$$

### Theorem 2 — General Strongly Rayleigh Non-Pólya–Schur Lower-Cutoff $\mathrm{RR}_2$ (`stronglyRayleigh_lower_cutoff_rr2`)
For **every** $\alpha \le 1$ ($c := 1 - \alpha \ge 0$),
$$\bigl(u(1) - c\,u(0)\bigr)\bigl(v(1) - c\,v(0)\bigr) - \bigl(a(1) - c\,a(0)\bigr)\bigl(w(1) - c\,w(0)\bigr) \;\ge\; 0.$$

### Corollary — Strongly Rayleigh Pairwise Negative Correlation under $|T \cap R| \ge 1$ (`stronglyRayleigh_measure_lower_cutoff_neg_corr`)
For **every** $n \in \mathbb{N}$, **every** Strongly Rayleigh distribution $\mu$ on $\{0, 1\}^n$, **every** subset $R \subseteq [n]$, and **every** distinct $e, f \notin R$ with $\mathbb{P}(e \notin T, f \notin T, T \cap R = \emptyset) > 0$:
$$\mathbb{P}(e \in T, f \in T \mid |T \cap R| \ge 1) \;\le\; \mathbb{P}(e \in T \mid |T \cap R| \ge 1)\,\mathbb{P}(f \in T \mid |T \cap R| \ge 1).$$

---

## 2. Proof Overview (Completely Self-Contained, Zero Determinantal / Spectral Machinery)

1. **Möbius shift invariance (`mobius_shift_realStable3`)**:
   For any $s_1, s_2 \in \mathbb{R}$, the Möbius map $x \mapsto \frac{x}{1 + s_1 x}$ preserves $\mathbb{H}$, so
   $$\tilde{M}(x, y, t) := (1 + s_1 x)(1 + s_2 y)\,M\!\left(\frac{x}{1 + s_1 x},\,\frac{y}{1 + s_2 y},\,t\right)$$
   is real-stable, shifts $(\mu_x(t), \mu_y(t)) \mapsto (\mu_x(t) + s_1, \mu_y(t) + s_2)$, and leaves $r(t)$ **invariant**.
2. **Diagonal specialization (`diag_spec_realStable2Quad`)**:
   Choosing $s_1 = -\mu_x(0)$, $s_2 = -\mu_y(0)$ and substituting $x = -\alpha/\zeta$, $y = -\beta/\zeta$ ($\alpha, \beta > 0$) produces a 2-variable real-stable quadratic $G(\zeta, t) = a(t)\zeta^2 - b(t)\zeta + d(t)$ in $(\zeta, t)$.
3. **Real-stable quadratic root monotonicity (`realStable2Quad_roots_antitone`)**:
   Both real root branches $\zeta_+(t), \zeta_-(t)$ are antitone on $[0, 1]$, proved directly from vertical-line derivatives along $t_0 + i\varepsilon$ ($\varepsilon \to 0^+$) using an explicit right-half-plane square root `csqrtRHP` and a finite-exceptional-set Mean Value Theorem (`antitone_endpoints_of_hasDerivAt_nonpos_compl_finite`).
4. **Optimal scaling ($\alpha = q, \beta = p$)**:
   Setting $p = \mu_x(0) - \mu_x(1) \ge 0$ and $q = \mu_y(0) - \mu_y(1) \ge 0$, taking $\alpha = q, \beta = p$ (with $\varepsilon \to 0^+$ in the boundary cases $p = 0$ or $q = 0$) makes the discriminant at $t = 1$ collapse to $4 p q\,r(1)$, yielding
   $$\zeta_\pm(1) \le \zeta_\pm(0) \;\Longrightarrow\; \bigl|\sqrt{r(0)} - \sqrt{r(1)}\bigr| \le \sqrt{p q}.$$
5. **Exact perfect-square reduction**:
   Setting $s := a(1)/a(0) \ge 1$ and $c = 1 - \alpha \ge 0$,
   $$\begin{aligned}
   \frac{\Phi(c)}{a(1) a(0)} &= (s - c)\,r(1) - c\left(1 - \frac{c}{s}\right) r(0) + c\,p q \\
   &\ge (s - c)\,r(1) - c\left(1 - \frac{c}{s}\right) r(0) + c\bigl(\sqrt{r(0)} - \sqrt{r(1)}\bigr)^2 \\
   &= \frac{1}{s}\bigl(s\sqrt{r(1)} - c\sqrt{r(0)}\bigr)^2 \;\ge\; 0.
   \end{aligned}$$
