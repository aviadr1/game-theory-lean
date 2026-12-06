# Coup-Driven Conjectures on Negative Dependence, Contingency Tables, and Dynamic Card Operators

This note records a family of mathematical conjectures and sharp boundaries motivated directly by Bayesian inference and strategic play in the hidden-role card game **Coup**. It builds on [Extensions.lean](Extensions.lean), [LaminarAndConjectures.lean](LaminarAndConjectures.lean), and [EXTENSIONS_AND_CONJECTURES.md](EXTENSIONS_AND_CONJECTURES.md).

---

## 0. Exact Bridge: Single-Role Coup Deals Are Tilted I.I.D. Competing Urns

In Coup, a 15-card deck (5 roles $\times$ 3 copies) is dealt without replacement into hands of sizes $h_1, \dots, h_{n-1} \in \{1, 2\}$ plus the Court deck of size $h_n = 15 - \sum_{j<n} h_j$. Fix any single role (e.g., the $m = 3$ Dukes) or union of roles (e.g., the $m = 6$ Captain-blockers). The exact multivariate hypergeometric law of the role counts $(D_1, \dots, D_n)$ is
$$\mathbb{P}(D_1 = d_1, \dots, D_n = d_n) = \frac{\prod_{j=1}^n \binom{h_j}{d_j}}{\binom{15}{m}} \propto \frac{m!}{d_1!\cdots d_n!} \prod_{j=1}^n (h_j)_{d_j},$$
where $(h_j)_k = h_j(h_j - 1)\cdots(h_j - k + 1)$ (supported on $0 \le k \le h_j$). Because $(h_j)_{k+1}/(h_j)_k = h_j - k$ is decreasing in $k$, every hand-capacity tilt $(h_j)_k$ is nonnegative and `Ordered` (log-concave with interval support).

Consequently, **every single-role Coup deal is an exact instance of `Ordered`-tilted i.i.d. competing urns** — so `IntervalReportsCNA`, `soft_observation_cna`, `laminar_iid_multinomial_cna`, `iid_exact_finite_m_ulc`, and `multi_urn_mlr_ordered_antitone` all apply verbatim to single-role Bayesian updating in Coup.

The conjectures below ask what happens when we move from static single-role inference to the real mechanics of Coup: **multiple roles competing for the same hand slots**, **dynamic card-replacement moves**, **slow-playing / non-log-concave passes**, and **overlapping group claims**.

---

## 1. Conjecture A — Multi-Role Coup (Row-Wise $\mathrm{RR}_2$ and CNA for Tilted Contingency Tables)

### Game motivation
At a real Coup table, players simultaneously make claims about **multiple roles** (Alice claims Duke, Bob claims Contessa, Carol reveals Assassin, Dave claims Captain), all competing for the same fixed hand capacities $h_j$.

### Mathematical model
Let $X = (X_{r, j}) \in \mathbb{N}^{R \times n}$ be drawn from the $R \times n$ **Fisher–Yates / hypergeometric contingency-table distribution** with fixed row totals $\sum_{j=1}^n X_{r, j} = m_r$ (copies of role $r$) and fixed column totals $\sum_{r=1}^R X_{r, j} = h_j$ (hand size of player $j$, with $\sum_r m_r = \sum_j h_j$):
$$\mathbb{P}_W(X) \propto \left(\prod_{r=1}^R \prod_{j=1}^n \frac{1}{X_{r,j}!}\right) \prod_{r=1}^R \prod_{j=1}^n w_{r, j}(X_{r, j}),$$
where each cell weight $w_{r, j} : \mathbb{N} \to \mathbb{R}_{\ge 0}$ is nonnegative and `Ordered` (in particular, arbitrary cellwise interval claims $a_{r, j} \le X_{r, j} \le b_{r, j}$).

### What fails across roles
Cross-role covariances $\mathrm{Cov}(X_{r, u}, X_{r', v})$ ($r \ne r'$, $u \ne v$) do **not** have a definite sign: in exact-rational tests on $3 \times 4$ Coup tables (`hs = [2, 2, 2, 3], m = (3, 3, 3)`), interval conditioning flips $\mathrm{Cov}(D_u, C_v)$ negative (e.g., $-6/961$ on 24/150 trials) as well as positive.

### Conjecture A
> **Conjecture A (Row-Wise $\mathrm{RR}_2$ & CNA for Tilted Contingency Tables).**
> For any $R \ge 2$, $n \ge 2$, row sums $(m_r)$, column sums $(h_j)$, and cellwise nonnegative `Ordered` weights $w_{r, j}$, every individual row $(X_{r, 1}, \dots, X_{r, n})$ satisfies:
> 1. **2-urn $\mathrm{RR}_2$ minor:** for every pair of columns $u \ne v$ and every $i_1 \le i_2$, $j_1 \le j_2$,
>    $$\mathbb{P}_W(X_{r, u} = i_1, X_{r, v} = j_1)\,\mathbb{P}_W(X_{r, u} = i_2, X_{r, v} = j_2) \le \mathbb{P}_W(X_{r, u} = i_1, X_{r, v} = j_2)\,\mathbb{P}_W(X_{r, u} = i_2, X_{r, v} = j_1).$$
> 2. **Full row-wise CNA:** $(X_{r, 1}, \dots, X_{r, n})$ is negatively associated (which follows automatically from (1) via threshold-pinning closure, as in `count_NA_of_cross_urn_rr2`).
>
> **Variant A' (Uniform contingency tables):** Does the same hold without the $1/X_{r, j}!$ Fisher–Yates factor (i.e., uniform integer contingency tables in a box $a_{r, j} \le X_{r, j} \le b_{r, j}$)?

### Empirical status & why it is non-trivial
- **Exact-rational tests:** **0 / 1,184 failures** across:
  - 327 trials of $3 \times n$ Fisher–Yates tables with arbitrary cellwise `Ordered` weights,
  - 561 trials of $3 \times n$ Fisher–Yates tables with arbitrary interval claims,
  - 70 trials of $4 \times 3$ Fisher–Yates tables with arbitrary interval claims,
  - 226 trials of $3 \times 5$ binary ($0/1$) tables with forbidden cells,
  - 92 trials of $3 \times n$ uniform contingency tables with interval boxes.
- **Why it is hard:** For $R = 2$ it reduces to single-role `TiltedCountNA`. For $R \ge 3$, conditioning on the remaining rows couples the residual capacities $h_j - \sum_{r' \ne r} X_{r', j}$ globally across columns, so one cannot prove it by conditioning on the other rows and averaging (mixtures of NA laws are generally not NA).

---

## 2. Conjectures B1 & B2 — Dynamic Coup Card-Replacement Operators

### Game motivation
Coup is dynamic: cards move between hands and the Court deck via two distinct mechanisms:
1. **Challenge–Reveal–Replace ($T_{p \leftrightarrow d}$):** Player $p$ defends a challenge on role $R$ (conditioning on $X_p \ge 1$), returns 1 copy of $R$ to the Court deck $d$ ($(X_p, X_d) \mapsto (X_p - 1, X_d + 1)$), and draws 1 uniformly random replacement card from the $h_d + 1$ cards now in the deck (receiving a copy of $R$ with probability $(X_d + 1)/(h_d + 1)$).
2. **Tilted Ambassador Exchange ($A_{p \leftrightarrow d}^{(\lambda, r)}$):** Player $p$ draws $r$ cards uniformly without replacement from the Court deck $d$ (size $h_d$), pools them with their $h_p$ cards ($h_p + r$ cards total, $D_{\text{pool}}$ copies of $R$), and chooses $h_p$ cards to keep with probability proportional to $\binom{D_{\text{pool}}}{k}\binom{h_p + r - D_{\text{pool}}}{h_p - k}\lambda^k$ ($\lambda = 1$: blind uniform swap; $\lambda = \infty$: greedy hoarding, keeping $\min(h_p, D_{\text{pool}})$ copies).

### Observed split in exact-rational tests
- **Greedy Ambassador ($\lambda = \infty$) FAILS NA:** On $h = (2, 2, 4)$ with $m = 5$ copies and prior $D_{\text{deck}} \ge 3$, greedy hoarding by Player 0 produces $\mathrm{Cov}(D_0, D_{\text{deck}}) = +1/98 > 0$ (and post-conditioned indicator covariance $+12/625 > 0$ on $h = (2, 2, 3), m = 4$). Intuitively, hand saturation at $h_0 = 2$ lets excess copies overflow back to the deck, positively coupling $D_0$ and $D_{\text{deck}}$.
- **Tilted Ambassador phase transition:** For $h = (2, 2, h_{\text{deck}})$, $r = 2$: $\lambda \in \{1, 2, 5\}$ gave **0 / 242** $\mathrm{RR}_2$ failures, whereas $\lambda = 100$ gave **9 / 242** failures.
- **Challenge–Reveal–Replace ($T_{p \leftrightarrow d}$) SUCCEEDED in every test:** **0 / 534** failures for both covariance and 2-urn $\mathrm{RR}_2$, across arbitrary `Ordered` priors, two sequential players applying $T_{0 \leftrightarrow d}$ then $T_{1 \leftrightarrow d}$, and arbitrary subsequent interval conditioning.

### Conjectures B1 & B2
> **Conjecture B1 (Dynamic CNA Closure of Challenge–Reveal–Replace).**
> Starting from any `Ordered`-tilted single-role Coup (multivariate hypergeometric) law, applying any finite sequence of Challenge–Reveal–Replace operators $T_{p_1 \leftrightarrow d}, T_{p_2 \leftrightarrow d}, \dots$ interleaved with arbitrary product `Ordered` observations (claims, intervals, soft likelihoods) preserves both the 2-urn $\mathrm{RR}_2$ minor and full negative association.

> **Conjecture B2 (Ambassador Preference Threshold $\lambda_c$).**
> 1. **Uniform Ambassador ($\lambda = 1$):** Does blind uniform exchange $A_{p \leftrightarrow d}^{(1, r)}$ preserve 2-urn $\mathrm{RR}_2$ and full CNA under arbitrary product `Ordered` priors and subsequent conditioning?
> 2. **Critical hoarding threshold:** For fixed $(h_p, r)$, characterize the supremum $\lambda_c(h_p, r)$ of preference weights $\lambda \ge 1$ for which $A_{p \leftrightarrow d}^{(\lambda, r)}$ preserves NA (or $\mathrm{RR}_2$) across all `Ordered`-tilted priors — specifically, whether $\lambda_c(h_p, r) = 1$ or $\lambda_c(h_p, r) > 1$.

---

## 3. Conjecture C — Slow-Play Phase Transition, Converse Characterization, and Poisson-Log-Concave Slack

### Game motivation
Suppose Alice holds $h_A = 2$ cards and **slow-plays** Foreign Aid: she passes with probability $1$ when holding $0$ Dukes, and passes with small probability $\epsilon \in (0, 1)$ when holding $1$ or $2$ Dukes. Her pass likelihood $\ell_A = (1, \epsilon, \epsilon)$ is **monotone decreasing**, yet strictly **log-convex** ($\epsilon^2 < 1 \cdot \epsilon$).

### Exact Coup slow-play phase transition
On the endgame $h = (2, 1, 1)$ with $m = 2$ remaining Dukes, Alice passing with likelihood $(1, \epsilon, \epsilon)$ gives exact weights:
- $(2, 0, 0) \mapsto \epsilon$, $(1, 1, 0) \mapsto 2\epsilon$, $(1, 0, 1) \mapsto 2\epsilon$, $(0, 1, 1) \mapsto 1$,

yielding $\mathrm{Cov}(D_{\text{Bob}}, D_{\text{Carol}}) = \frac{\epsilon(1 - 4\epsilon)}{(1 + 5\epsilon)^2}$:
- $\epsilon > 1/4$ (blocking $< 75\%$): $\mathrm{Cov} < 0$;
- $\epsilon = 1/4$ (blocking $= 75\%$): $\mathrm{Cov} = 0$;
- $\epsilon < 1/4$ (blocking $> 75\%$): $\mathrm{Cov} > 0$!

The critical constant $1/4$ comes from the 2-card binomial factor $\binom{2}{k} = (1, 2, 1)$: the effective urn weight $g_A(k) = \binom{2}{k}\ell_A(k) = (1, 2\epsilon, \epsilon)$ is log-concave if and only if $(2\epsilon)^2 \ge 1 \cdot \epsilon \iff \epsilon \ge 1/4$.

### Conjecture C
> **Conjecture C (Converse & Exact Poisson-Log-Concave Slack).**
> 1. **Exact Converse for Non-Identical Competing Urns:** A nonnegative weight $w : \mathbb{N} \to \mathbb{R}_{\ge 0}$ preserves negative association across all non-identical competing-urn laws $(p, m, n)$ and interval restrictions **if and only if** $w$ is `Ordered`.
> 2. **Poisson-Log-Concave Laminar CNA (I.I.D. Slack):** For i.i.d. balls ($p_{u,j} = p_j$), does `laminar_iid_multinomial_cna` extend strictly from `Ordered w_j` to the strictly larger class where only $k \mapsto w_j(k) / k!$ is `Ordered` at every leaf (and internal node weights $h$ are `Ordered`)? In Coup, this says every slow-play likelihood satisfying `Ordered (k ↦ C(h_j, k) * ℓ_j(k))` (in particular, $\epsilon \ge 1/4$ for 2-card hands) preserves full laminar CNA.
> 3. **Multi-Role Slack:** Does Conjecture A similarly extend to cellwise weights satisfying `Ordered (k ↦ w_{r,j}(k) / k!)`?

---

## 4. Sharp Boundary — Non-Laminar Disjunctive Claims ("Somebody Blocked!")

### Game motivation
In Coup, you frequently learn overlapping group facts: *"at least one of Alice or Bob has a Duke"* ($D_A + D_B \ge 1$) AND *"at least one of Bob or Carol has a Duke"* ($D_B + D_C \ge 1$). Because `{Alice, Bob}` and `{Bob, Carol}` cross on Bob, they are **not laminar**.

### Exact counterexample (sharpness of `laminar_iid_multinomial_cna`)
Even for **i.i.d. uniform balls** ($m = 2, n = 4$) and **one-sided lower thresholds only**, conditioning on $B_0 + B_1 \ge 1$ and $B_1 + B_2 \ge 1$ produces strictly positive correlation:
$$\mathrm{Cov}(B_0, B_2 \mid B_0 + B_1 \ge 1,\; B_1 + B_2 \ge 1) = +\frac{2}{81} > 0.$$
Thus `laminar_iid_multinomial_cna` in [LaminarAndConjectures.lean](LaminarAndConjectures.lean) is combinatorially sharp: as soon as two conditioned group sums overlap nontrivially, even one-sided "at least one" events break negative association.
