# Coup-Driven Conjectures on Negative Dependence, Contingency Tables, and Dynamic Card Operators

This note records a family of mathematical conjectures, proved theorems, and sharp boundaries motivated directly by Bayesian inference and strategic play in the hidden-role card game **Coup**. It builds on [Extensions.lean](Extensions.lean), [LaminarAndConjectures.lean](LaminarAndConjectures.lean), and [EXTENSIONS_AND_CONJECTURES.md](EXTENSIONS_AND_CONJECTURES.md), with machine-checked Lean 4 proofs in [CoupConjectures.lean](CoupConjectures.lean).

## Summary of Machine-Checked Status ([CoupConjectures.lean](CoupConjectures.lean))

| Problem | Status | Formalization |
|---|---|---|
| **Conjecture C1** (Exact `Ordered` converse for non-identical competing urns) | **PROVED** | `ordered_iff_preserves_competing_urn_na` |
| **Conjecture C2** (Poisson-log-concave laminar CNA & Coup slow-play slack) | **PROVED** | `ordered_conv`, `laminar_poisson_lc_cna`, `coup_laminar_slow_play_cna`, `coup_slow_play_phase_transition` |
| **Conjecture B1 — 1-Round** (Challenge–Reveal–Replace $T_{p \leftrightarrow d}$ preserves 2-urn $\mathrm{RR}_2$ & full CNA under arbitrary product `Ordered` pre- and post-conditioning) | **PROVED** | `count_law_NA_of_rr2`, `ordered_cr_sum`, `crKernel_rr2`, `crKernel_kp_tp2`, `crKernel_kd_tp2`, `challenge_replace_cna` |
| **Sharp Boundary: Non-Laminar Lower Thresholds** ($B_0 + B_1 \ge 1, B_1 + B_2 \ge 1$ gives $\mathrm{Cov} = +2/81 > 0$) | **PROVED** | `nonlaminar_lower_threshold_counterexample` |
| **Sharp Boundary: Greedy Ambassador** ($\lambda = \infty$ gives $\mathrm{Cov} = +1/98 > 0$) | **PROVED** | `greedy_ambassador_counterexample` |
| **Conjecture B1 — Multi-Round** (Iterated $T_{p_1 \leftrightarrow d}, T_{p_2 \leftrightarrow d}, \dots$) | **OPEN** | 0/534 failures in exact-rational tests |
| **Conjecture B2** (Uniform Ambassador $\lambda = 1$ & critical threshold $\lambda_c$) | **OPEN** | $\lambda \in \{1,2,5\}$: 0/242; $\lambda = 100$: 9/242; $\lambda = \infty$: disproved |
| **Conjecture A** (Multi-Role Coup row-wise $\mathrm{RR}_2$ & CNA for tilted contingency tables) | **OPEN** | 0/1,184 failures; row polynomials are Lorentzian (see Section 1) |
| **Conjecture C3** (Multi-role Poisson-log-concave slack) | **OPEN** | Depends on Conjecture A |

---

## 0. Exact Bridge: Single-Role Coup Deals Are Tilted I.I.D. Competing Urns

In Coup, a 15-card deck (5 roles $\times$ 3 copies) is dealt without replacement into hands of sizes $h_1, \dots, h_{n-1} \in \{1, 2\}$ plus the Court deck of size $h_n = 15 - \sum_{j<n} h_j$. Fix any single role (e.g., the $m = 3$ Dukes) or union of roles (e.g., the $m = 6$ Captain-blockers). The exact multivariate hypergeometric law of the role counts $(D_1, \dots, D_n)$ is
$$\mathbb{P}(D_1 = d_1, \dots, D_n = d_n) = \frac{\prod_{j=1}^n \binom{h_j}{d_j}}{\binom{15}{m}} \propto \frac{m!}{d_1!\cdots d_n!} \prod_{j=1}^n (h_j)_{d_j},$$
where $(h_j)_k = h_j(h_j - 1)\cdots(h_j - k + 1)$ (supported on $0 \le k \le h_j$). Because $(h_j)_{k+1}/(h_j)_k = h_j - k$ is decreasing in $k$, every hand-capacity tilt $(h_j)_k$ is nonnegative and `Ordered` (log-concave with interval support).

Consequently, **every single-role Coup deal is an exact instance of `Ordered`-tilted i.i.d. competing urns** — so `IntervalReportsCNA`, `soft_observation_cna`, `laminar_iid_multinomial_cna`, `iid_exact_finite_m_ulc`, and `multi_urn_mlr_ordered_antitone` all apply verbatim to single-role Bayesian updating in Coup.

The conjectures and theorems below address what happens when we move from static single-role inference to the real mechanics of Coup: **multiple roles competing for the same hand slots**, **dynamic card-replacement moves**, **slow-playing / non-log-concave passes**, and **overlapping group claims**.

---

## 1. Conjecture A — Multi-Role Coup (Row-Wise $\mathrm{RR}_2$ and CNA for Tilted Contingency Tables) *(OPEN)*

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
> 2. **Full row-wise CNA:** $(X_{r, 1}, \dots, X_{r, n})$ is negatively associated (which follows automatically from (1) via `count_law_NA_of_rr2` in [CoupConjectures.lean](CoupConjectures.lean)).
>
> **Variant A' (Uniform contingency tables):** Does the same hold without the $1/X_{r, j}!$ Fisher–Yates factor (i.e., uniform integer contingency tables in a box $a_{r, j} \le X_{r, j} \le b_{r, j}$)?

### Empirical status, Lorentzian structure, and why it is non-trivial
- **Exact-rational tests:** **0 / 1,184 failures** across:
  - 327 trials of $3 \times n$ Fisher–Yates tables with arbitrary cellwise `Ordered` weights,
  - 561 trials of $3 \times n$ Fisher–Yates tables with arbitrary interval claims,
  - 70 trials of $4 \times 3$ Fisher–Yates tables with arbitrary interval claims,
  - 226 trials of $3 \times 5$ binary ($0/1$) tables with forbidden cells,
  - 92 trials of $3 \times n$ uniform contingency tables with interval boxes.
- **Lorentzian polynomial observation:** For every column $j$, the homogeneous degree-$h_j$ column polynomial $P_j(x_1, \dots, x_R) = \sum_{\sum_r c_r = h_j} \prod_r \frac{w_{r,j}(c_r)}{c_r!} x_r^{c_r}$ has Hessian congruent to $\mathbf{1}\mathbf{1}^\top - D$ ($D \succeq 0$) when each $w_{r, j}$ is `Ordered`, so $P_j$ is Lorentzian, and hence each row's generating polynomial is Lorentzian (giving strongly log-concave / ultra-log-concave marginals). However, Lorentzianity alone implies pairwise negative correlation (`Cov ≤ 0`) for binary variables, not yet 2-urn $\mathrm{RR}_2$ or full CNA for general integer counts; closing that gap for $R \ge 3$ remains open.
- **Why it is hard:** For $R = 2$ it reduces to single-role `TiltedCountNA`. For $R \ge 3$, conditioning on the remaining rows couples the residual capacities $h_j - \sum_{r' \ne r} X_{r', j}$ globally across columns, so one cannot prove it by conditioning on the other rows and averaging (mixtures of NA laws are generally not NA).

---

## 2. Conjectures B1 & B2 — Dynamic Coup Card-Replacement Operators

### Game motivation
Coup is dynamic: cards move between hands and the Court deck via two distinct mechanisms:
1. **Challenge–Reveal–Replace ($T_{p \leftrightarrow d}$):** Player $p$ defends a challenge on role $R$ (conditioning on $X_p \ge 1$), returns 1 copy of $R$ to the Court deck $d$ ($(X_p, X_d) \mapsto (X_p - 1, X_d + 1)$), and draws 1 uniformly random replacement card from the $h_d + 1$ cards now in the deck (receiving a copy of $R$ with probability $(X_d + 1)/(h_d + 1)$).
2. **Tilted Ambassador Exchange ($A_{p \leftrightarrow d}^{(\lambda, r)}$):** Player $p$ draws $r$ cards uniformly without replacement from the Court deck $d$ (size $h_d$), pools them with their $h_p$ cards ($h_p + r$ cards total, $D_{\text{pool}}$ copies of $R$), and chooses $h_p$ cards to keep with probability proportional to $\binom{D_{\text{pool}}}{k}\binom{h_p + r - D_{\text{pool}}}{h_p - k}\lambda^k$ ($\lambda = 1$: blind uniform swap; $\lambda = \infty$: greedy hoarding, keeping $\min(h_p, D_{\text{pool}})$ copies).

### Proved results in [CoupConjectures.lean](CoupConjectures.lean)
- **Conjecture B1 — 1-Round Full Theorem (PROVED: `challenge_replace_cna`):** Starting from ANY `Ordered`-tilted single-role Coup law (arbitrary $n, m$, hand capacities $h_j$, prior `Ordered` weights $w_j$), applying Challenge–Reveal–Replace $T_{p \leftrightarrow d}$ ($p \ne d$) followed by ANY product `Ordered` post-challenge weights $u_j$ (claims, intervals, soft likelihoods) satisfies full negative association (`negCovCounts`).
  - **Proof architecture:**
    1. Universal count-law NA bridge (`count_law_NA_of_rr2`): any count-law family closed under single-urn threshold pinning whose 2-urn marginals are $\mathrm{RR}_2$ is negatively associated.
    2. Binomial-absorption factorization (`crKernel_factored`): using $\binom{h_d}{b-1}(h_d + 1 - b) = b \binom{h_d}{b}$, the 2-urn kernel factors as $F(a, b) = \binom{h_d}{b}\bigl(\tilde{g}(a)q(b) + \mathbf{1}_{a \ge 1}\tilde{g}(a-1)q(b+1)\bigr)$ with `Ordered` $\tilde{g}, q$.
    3. Three kernel total-positivity properties: `crKernel_rr2` (direct $(p, d)$ minor via `tp2_mul_rr2`), `crKernel_kp_tp2` and `crKernel_kd_tp2` (mixed $(p, v)$ and $(d, v)$ minors via `tp2_mul_tp2` + `tp2_hadamard`).
    4. Four-`Ordered` combined-sum theorem (`ordered_cr_sum`): proves $S \mapsto \sum_a u(a)v(S-a)\bigl(\tilde{g}(a)q(S-a) + \mathbf{1}_{a \ge 1}\tilde{g}(a-1)q(S-a+1)\bigr)$ is `Ordered` via `centered_layer_decomp` and closed-form centered/reflected rectangle slices (`card_rect_slice`), yielding the fourth case (bystander pairs $(u_1, u_2)$ disjoint from $\{p, d\}$).
- **Greedy Ambassador ($\lambda = \infty$) Counterexample (PROVED: `greedy_ambassador_counterexample`):** On $h = (2, 2, 4)$ with $m = 5$ copies and prior $D_{\text{deck}} \ge 3$, greedy hoarding by Player 0 produces exact $\mathrm{Cov}(D_0, D_{\text{deck}}) = +1/98 > 0$ (`168 * 576 > 312 * 308`). Hand saturation at $h_0 = 2$ lets excess copies overflow back to the deck, positively coupling $D_0$ and $D_{\text{deck}}$.

### Remaining open parts of Conjectures B1 & B2
- **Conjecture B1 — Multi-Round *(OPEN)*:** Does iterating $T_{p_1 \leftrightarrow d}, T_{p_2 \leftrightarrow d}, \dots$ (interleaved with arbitrary product `Ordered` observations) preserve 2-urn $\mathrm{RR}_2$ and full CNA? Exact-rational tests gave **0 / 534** failures across two sequential players $T_{0 \leftrightarrow d}$ then $T_{1 \leftrightarrow d}$ with arbitrary `Ordered` priors and subsequent conditioning.
- **Conjecture B2 (Ambassador Preference Threshold $\lambda_c$) *(OPEN)*:**
  1. **Uniform Ambassador ($\lambda = 1$):** Does blind uniform exchange $A_{p \leftrightarrow d}^{(1, r)}$ preserve 2-urn $\mathrm{RR}_2$ and full CNA under arbitrary product `Ordered` priors and subsequent conditioning?
  2. **Critical hoarding threshold:** For fixed $(h_p, r)$, characterize the supremum $\lambda_c(h_p, r)$ of preference weights $\lambda \ge 1$ for which $A_{p \leftrightarrow d}^{(\lambda, r)}$ preserves NA (or $\mathrm{RR}_2$) across all `Ordered`-tilted priors — specifically, whether $\lambda_c(h_p, r) = 1$ or $\lambda_c(h_p, r) > 1$. (On $h = (2, 2, h_{\text{deck}}), r = 2$: $\lambda \in \{1, 2, 5\}$ gave 0/242 $\mathrm{RR}_2$ failures, $\lambda = 100$ gave 9/242 failures, and $\lambda = \infty$ fails covariance.)

---

## 3. Conjecture C — Slow-Play Phase Transition, Converse Characterization, and Poisson-Log-Concave Slack

### Game motivation
Suppose Alice holds $h_A = 2$ cards and **slow-plays** Foreign Aid: she passes with probability $1$ when holding $0$ Dukes, and passes with small probability $\epsilon \in (0, 1)$ when holding $1$ or $2$ Dukes. Her pass likelihood $\ell_A = (1, \epsilon, \epsilon)$ is **monotone decreasing**, yet strictly **log-convex** ($\epsilon^2 < 1 \cdot \epsilon$).

### Proved results in [CoupConjectures.lean](CoupConjectures.lean)
- **Conjecture C1 — Exact `Ordered` Converse (PROVED: `ordered_iff_preserves_competing_urn_na`):** For every nonnegative weight $w : \mathbb{N} \to \mathbb{R}_{\ge 0}$, $w$ preserves negative association across all non-identical competing-urn laws $(p, m, n)$ and single-urn tilts **if and only if** $w$ is `Ordered`. Both obstructions (local log-convexity $w(k) w(k+2) > w(k+1)^2$ and internal support gaps $w(a) > 0, w(b) = 0, w(c) > 0$ for $a < b < c$) are realized by explicit 3-urn ball-assignment constructions.
- **Conjecture C2 — Poisson-Log-Concave Laminar CNA & Coup Slow-Play Slack (PROVED):**
  - `ordered_conv`: ordinary discrete convolution `discConv` preserves `Ordered` (proved via `tp2_mul_tp2` and `tp2_sub_ordered`).
  - `laminar_poisson_lc_cna`: for i.i.d. balls ($p_{u, j} = p_j$), laminar CNA extends strictly from `Ordered w_j` to `ValidPLC` — requiring only **`Ordered (k ↦ w_j k / k!)`** at every leaf (and `Ordered` internal node weights $h$).
  - `coup_laminar_slow_play_cna` & `coup_leaf_validPLC`: for single-role Coup deals, every slow-play likelihood $\ell_j$ whose effective hand weight $k \mapsto \binom{h_j}{k}\ell_j(k)$ is `Ordered` preserves full laminar CNA (even when $\ell_j$ itself is strictly log-convex).
  - `coup_slow_play_phase_transition`: exact phase transition on the $h = (2, 1, 1), m = 2$ Coup endgame with Alice pass likelihood $(1, \epsilon, \epsilon)$:
    $$\mathrm{Cov}(D_{\text{Bob}}, D_{\text{Carol}}) \le 0 \iff \frac{1}{4} \le \epsilon,$$
    matching the exact boundary $\binom{2}{1}^2 \epsilon^2 \ge \binom{2}{0}\binom{2}{2}\epsilon \iff \epsilon \ge 1/4$ where $k \mapsto \binom{2}{k}\ell_A(k)$ is `Ordered`.
- **Conjecture C3 — Multi-Role Slack *(OPEN)*:** Does Conjecture A similarly extend to cellwise weights satisfying `Ordered (k ↦ w_{r,j}(k) / k!)`?

---

## 4. Sharp Boundary — Non-Laminar Disjunctive Claims ("Somebody Blocked!") *(PROVED)*

### Game motivation
In Coup, you frequently learn overlapping group facts: *"at least one of Alice or Bob has a Duke"* ($D_A + D_B \ge 1$) AND *"at least one of Bob or Carol has a Duke"* ($D_B + D_C \ge 1$). Because `{Alice, Bob}` and `{Bob, Carol}` cross on Bob, they are **not laminar**.

### Proved counterexample (`nonlaminar_lower_threshold_counterexample` in [CoupConjectures.lean](CoupConjectures.lean))
Even for **i.i.d. uniform balls** ($m = 2, n = 4$) and **one-sided lower thresholds only**, conditioning on $B_0 + B_1 \ge 1$ and $B_1 + B_2 \ge 1$ produces strictly positive correlation:
$$\mathrm{Cov}(B_0, B_2 \mid B_0 + B_1 \ge 1,\; B_1 + B_2 \ge 1) = +\frac{2}{81} > 0 \quad (9 \cdot 2 > 4 \cdot 4).$$
Thus `laminar_iid_multinomial_cna` in [LaminarAndConjectures.lean](LaminarAndConjectures.lean) and `laminar_poisson_lc_cna` in [CoupConjectures.lean](CoupConjectures.lean) are combinatorially sharp: as soon as two conditioned group sums overlap nontrivially, even one-sided "at least one" events break negative association.
