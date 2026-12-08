# Applications, Dualities, and Covariance-Contraction Inequalities for Strongly Rayleigh Measures

This note documents [`StronglyRayleighApplications.lean`](StronglyRayleighApplications.lean), which builds directly on the unconditional Möbius-shift / Rayleigh-variance contraction theorem of [`MobiusRayleighContraction.lean`](MobiusRayleighContraction.lean) (PR #188) to derive particle–hole duality, non-Pólya–Schur upper-cutoff negative correlation, external-field closure, a new probabilistic covariance-contraction inequality, and a worked 2-particle Symmetric Exclusion Process example.

---

## 1. Closure & Symmetry Laws (`IsStronglyRayleigh`)

- **Particle–hole duality (`isStronglyRayleigh_dual`)**: If $\mu$ is Strongly Rayleigh on $\{0, 1\}^n$, then its complement $\bar{\mu}(\omega) := \mu(\text{fun } i \Rightarrow !\omega_i)$ is Strongly Rayleigh.
- **External-field closure (`isStronglyRayleigh_externalField`)**: Tilting any Strongly Rayleigh measure $\mu$ by any positive weights $\lambda \in \mathbb{R}_{>0}^n$ preserves `IsStronglyRayleigh`.
- **Product Bernoulli measures (`isStronglyRayleigh_product_bernoulli`)**: Every independent Bernoulli product measure with $p_i \in (0, 1)$ is Strongly Rayleigh.

---

## 2. Non-Pólya–Schur Upper-Cutoff & External-Field Negative Correlation

By particle–hole duality (`isStronglyRayleigh_dual`) applied to `stronglyRayleigh_measure_lower_cutoff_neg_corr`:

- **Upper-Cutoff Negative Correlation (`stronglyRayleigh_measure_upper_cutoff_neg_corr`)**: For **every** Strongly Rayleigh distribution $\mu$ on $\{0, 1\}^n$, **every** subset $R \subseteq [n]$, and **every** distinct $e, f \notin R$ with $\mathbb{P}(e \in T, f \in T, R \subseteq T) > 0$, conditioning on the non-Pólya–Schur upper-cutoff event $|T \cap R| \le |R| - 1$ preserves exact pairwise negative correlation:
  $$\mathbb{P}(e \in T, f \in T \mid |T \cap R| \le |R| - 1) \;\le\; \mathbb{P}(e \in T \mid |T \cap R| \le |R| - 1)\,\mathbb{P}(f \in T \mid |T \cap R| \le |R| - 1).$$
- **External-Field Lower & Upper Cutoffs (`stronglyRayleigh_externalField_lower_cutoff_neg_corr`, `stronglyRayleigh_externalField_upper_cutoff_neg_corr`)**: Both non-Pólya–Schur negative correlation laws persist under arbitrary positive external fields $\lambda \in \mathbb{R}_{>0}^n$.

---

## 3. Probabilistic Covariance-Contraction Inequality & Zero-Shift Rigidity

Shifting $(x, y) \mapsto (x + 1, y + 1)$ (`shift_one_realStable3`) converts the normalized Rayleigh difference $r(t)$ into the exact negative covariance $-\mathrm{Cov}_t(X_e, X_f)$, yielding:

- **Covariance-Contraction Inequality (`stronglyRayleigh_covariance_contraction`)**: For **every** Strongly Rayleigh distribution $\mu$ on $\{0, 1\}^n$, every $R \subseteq [n]$ with $\mathbb{P}(T \cap R = \emptyset) > 0$, and every distinct $e, f \notin R$:
  $$\Bigl(\sqrt{-\mathrm{Cov}(X_e, X_f \mid T \cap R = \emptyset)} - \sqrt{-\mathrm{Cov}(X_e, X_f)}\Bigr)^2 \;\le\; \bigl(\mathbb{P}(e \mid T \cap R = \emptyset) - \mathbb{P}(e)\bigr)\bigl(\mathbb{P}(f \mid T \cap R = \emptyset) - \mathbb{P}(f)\bigr).$$
- **Zero-Shift Covariance Rigidity (`stronglyRayleigh_zero_shift_cov_invariance`)**: If conditioning on $T \cap R = \emptyset$ does not change the marginal probability of $e$ (or $f$), then it **cannot change $\mathrm{Cov}(X_e, X_f)$ at all**:
  $$\mathbb{P}(e \mid T \cap R = \emptyset) = \mathbb{P}(e) \;\Longrightarrow\; \mathrm{Cov}(X_e, X_f \mid T \cap R = \emptyset) = \mathrm{Cov}(X_e, X_f).$$
- **Arbitrary-Interval External-Field Contraction (`stronglyRayleigh_contraction_on_interval`)**: Rescaling $t \mapsto t_0 + (t_1 - t_0) s$ extends the contraction inequality to **any** two external-field strengths $t_0 < t_1$ on block $R$.

---

## 4. Concrete Worked Example & Literature Connections

- **2-Particle SEP Stationary State on 4 Sites (`uniform_2_of_4_lower_cutoff_worked_example`)**: For the uniform 2-out-of-4 measure with $e = 0, f = 1, R = \{2, 3\}$, conditioning on $|T \cap R| \ge 1$ gives counts $(Z_{00}, Z_{10}, Z_{01}, Z_{11}) = (1, 2, 2, 0)$ (strict $\mathrm{RR}_2$: $1 \cdot 0 < 2 \cdot 2$), and the covariance-contraction inequality is $(\sqrt{0} - \sqrt{1/12})^2 = 1/12 < 1/4 = (1 - 1/2)^2$.
- **Relation to prior work**:
  - **Borcea–Brändén–Liggett (2009)**: Proved Negative Association (NA) and Conditional Negative Association (CNA) under single-coordinate pinnings ($X_i = 0$ or $X_i = 1$) and external fields for all Strongly Rayleigh measures. Our theorems extend pairwise negative correlation to **non-Pólya–Schur block cutoffs** ($|T \cap R| \ge 1$ and $|T \cap R| \le |R| - 1$), which destroy real stability.
  - **Goldman (2020/2023)**: Proved negative correlation under $|T \cap R| \ge 1$ for determinantal point processes via CS-decomposition of projection kernels. Our Möbius-shift / Rayleigh-variance contraction proof removes the determinantal hypothesis completely, covering all Strongly Rayleigh measures (including SEP states and non-representable half-plane property matroids).
  - **Chan (2025)**: Raised the question of interval-report CNA beyond independent balls into urns. Our results settle the $(0,0)$–$(1,1)$ lower- and upper-cutoff $\mathrm{RR}_2$ inequalities unconditionally for all Strongly Rayleigh measures of arbitrary degree and arbitrary block count.
