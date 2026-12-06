# Extensions, Corollaries, Sharp Boundary, and Open Conjectures for Interval-Urn CNA

This note accompanies [Extensions.lean](Extensions.lean), which builds directly on the merged unconditional Lean 4 proofs of `CompetingUrns/TiltedCountNA` (PR `#135`), `CompetingUrns/IntervalReportsCNA` (PR `#136`), and `IntervalTheorem.lean` (PR `#134`).

All theorems and the counterexample below are machine-checked in Lean 4.36 with zero `sorry`, zero custom axioms, and full kernel replay via `python3 tools/mathlib/verify.py`.

The exponential field acts on each **underlying ball count** before the reports are formed. Chan’s §7.4 discusses fields on the binary occupancy report itself and gives a counterexample there. The block-total result below proves negative association for the aggregated vector. Conditioning on a block total is a further operation, illustrated by the two-ball counterexample. [Chan, §7.4](https://arxiv.org/html/2509.06273v1#S7.SS4)

---

## 1. Machine-Checked Extensions, Generalizations & Corollaries (`Extensions.lean`)

| Result | Lean Theorem | Highlight |
| --- | --- | --- |
| **Chan's Question 7.1** | `chan_question_7_1` | Unit-weight specialization of `IntervalReportsCNA`. |
| **Exponential tilts of the counts** | `cna_with_external_fields` | Arbitrary nonnegative exponential tilts $c_j^{B_j}$ preserve interval-report CNA. |
| **Soft Bayesian Observations** | `soft_observation_cna` | Conditioning on arbitrary product `Ordered` likelihoods $\ell_j(B_j)$ preserves NA of $(B_1,\dots,B_n)$. |
| **Binomial Thinning CNA** | `binomial_thinning_cna` | Observing independent thinned counts $Y_j \sim \mathrm{Bin}(B_j, r_j)$ ($r_j \in [0, 1]$) preserves full NA of $(B_1,\dots,B_n)$ (via `ordered_binomial_likelihood`). |
| **Antitone & Mixed Covariance** | `tiltedCountNA_antitone`, `tiltedCount_posCov_monotone_antitone` | Decreasing tests on disjoint sets have $\mathrm{Cov} \le 0$; increasing vs. decreasing tests have $\mathrm{Cov} \ge 0$. |
| **Multi-Block Product Bounds** | `multi_block_prod_le`, `multi_block_antitone_prod_le` | $Z^r \sum \mu \prod_{t=0}^r f_t \le \prod_{t=0}^r \sum \mu f_t$ for pairwise disjoint urn blocks and nonnegative monotone (or antitone) local tests. |
| **NUOD & NLOD** | `upper_orthant_le`, `lower_orthant_le` | Negative Upper and Lower Orthant Dependence for arbitrary nonempty urn subsets and thresholds. |
| **MGF Sub-Independence & Chernoff Tails** | `mgf_sum_le_prod`, `chernoff_upper_tail`, `chernoff_lower_tail` | Holds for **all** $\theta \in \mathbb{R}$ (both $\theta \ge 0$ and $\theta \le 0$), yielding two-sided exponential tail bounds under arbitrary interval conditioning. |
| **Random / Log-Concave Ball Count CNA** | `random_ball_count_cna` | Balls may be independently dropped; weighting the total active ball count $N = \sum_j B_j$ by **any** nonnegative `Ordered` sequence $h(N)$ (e.g., $N \in [L, U]$) preserves full NA via a single dummy urn (`ordered_rev_trunc`). |
| **Negative association of block totals** | `block_sum_na` | Grouping urns along any partition $\pi : \mathrm{Fin}\;n \to \mathrm{Fin}\;r$ preserves NA of the aggregated block totals. |
| **Clone-Urn Marginal Poisson-ULC** | `marginal_poiss_ulc` | Cloning urn $v$ into an $(n+1)$-st urn with unit weight and applying `count_minors_of_orientation_bounds` at $(0 < 1, i < j)$ proves `Ordered (k ↦ k! * P_w(B_v = k))` **without Lorentzian polynomials**. |
| **Marginal Support Convexity** | `marginal_interval_support` | Every urn's marginal occupancy distribution under arbitrary product `Ordered` tilts has contiguous interval support. |
| **Exact-Count Regression Monotonicity** | `exact_count_regression_antitone` | The manuscript’s regression corollary gives $\mathbb{E}[f(B_I) \mid B_q = k]$ is weakly decreasing in $k$ for $q \notin I$. The proof applies `TiltedCountNA` on 2-point intervals $\{k, k+1\}$ and chains the comparisons using `marginal_interval_support`. |
| **Monotone likelihood-ratio comparison** | `mlr_tilt_regression_antitone` | For real multipliers satisfying $u_j v_i \le u_i v_j$ whenever $i\le j$, Lean proves a cross-multiplied inequality. For nonnegative multipliers giving positive total masses, shifting from $u$ to $v$ on urn $q$ weakly lowers the mean of increasing tests on the other urns. |
| **Sharp Boundary Counterexample** | `laminar_nonidentical_counterexample` | With $m = 2, n = 4$ non-identical balls ($0 \to \{0,2\}$, $1 \to \{1,3\}$), conditioning on the proper block sum $B_0 + B_1 = 1$ forces $B_0 = B_3$, giving $\mathrm{Cov}(B_0, B_3 \mid B_0 + B_1 = 1) = +1/4 > 0$. This proves `random_ball_count_cna` cannot extend to proper subsets $S$ with $|S|, |S^c| \ge 2$ for non-identical balls. |

---

## 2. Two Proof Ideas of Independent Interest

1. **Clone-Urn Poisson-ULC (`marginal_poiss_ulc`):**
   Given $(p, w)$ and urn $v$, add a cloned urn $v' = \mathrm{last}\;n$ with $p'_{u, v'} = p_{u, v}$ and $w'_{v'} \equiv 1$ (after factoring out $w_v$). Summing the assignment weights gives $\mathrm{cellMass}(0, k) = p_k$ and $\mathrm{cellMass}(1, k) = (k + 1) p_{k+1}$. Applying `count_minors_of_orientation_bounds` at $(0 < 1, i < j)$ immediately gives
   $$(i + 1)\, p_{i+1}\, p_j \ge (j + 1)\, p_i\, p_{j+1} \iff \text{Ordered}\bigl(k \mapsto k!\, p_k\bigr).$$
   In particular, `marginal_interval_support` follows purely from Kahn–Neiman Lemma 8—without Lorentzian polynomials.

2. **Two-Point Interval Chaining for Regression Monotonicity (`exact_count_regression_antitone` → `mlr_tilt_regression_antitone`):**
   Because $\{k, k+1\}$ is an interval of length $2$, applying `TiltedCountNA` to $w'_q = w_q \cdot \mathbf{1}_{\{k, k+1\}}$ against $g(x) = \mathbf{1}_{x_q \ge k+1}$ yields adjacent-level monotonicity $S(k+1) Z(k) \le S(k) Z(k+1)$ in a few lines. Contiguous support (`marginal_interval_support`) chains this to all $k_1 \le k_2$, and pairwise symmetrization immediately upgrades it to arbitrary MLR comparisons $u \preceq_{\mathrm{lr}} v$ with no log-concavity requirement on $u, v$.

---

## 3. Open Conjectures & Next Directions

1. **Conjecture 1 (Elementary Finite-$m$ ULC Without Lorentzianity).**
   Does $k \mapsto \mathbb{P}_w(B_v = k) / \binom{m}{k}$ admit a purely combinatorial/elementary proof at fixed $M = m$ without Lorentzian polynomials? Already at $m = 2, n = 2$, $p_1^2 - 4 p_0 p_2 = (ad - bc)^2$ mixes loop fibers ($a^2 d^2 + b^2 c^2$) with nonloop fibers ($2abcd$), whereas single-fiber orientation comparisons only yield Poisson-ULC ($p_1^2 - 2 p_0 p_2 = a^2 d^2 + b^2 c^2 \ge 0$).

2. **Conjecture 2 (Laminar Block-Sum Interval Conditioning for i.i.d. Multinomials).**
   While `laminar_nonidentical_counterexample` rules out proper block-sum conditioning for non-identical balls, we conjecture that for **i.i.d. balls** ($p_{u,j} = p_j$), conditioning on a **laminar family** $\mathcal{L}$ of block-sum intervals $\sum_{j \in S} B_j \in [a_S, b_S]$ preserves full negative association of $(B_1, \dots, B_n)$.

3. **Conjecture 3 (Interval-Report CNA for Strongly Rayleigh Ball-Urn Laws & Spanning Tree Degrees).**
   Generalized competing urns form a partition matroid on $\{0, 1\}^{m \times n}$. Does `IntervalReportsCNA` extend to all homogeneous Strongly Rayleigh measures on $\{0, 1\}^{m \times n}$? A sharp test case is the **degree sequence $(d_1, \dots, d_n)$ of a weighted uniform spanning tree**: does conditioning on degree intervals $d_v \in [a_v, b_v]$ preserve negative association of $(d_1, \dots, d_n)$?

4. **Conjecture 4 (Hypergraph / $k$-Subset Competing Urns with SR Draws).**
   If each ball $u$ independently draws a $k$-subset of urns from a $k$-homogeneous Strongly Rayleigh law $\mu_u$ on $\binom{[n]}{k}$, does the occupancy count vector $B_j = \sum_u \mathbf{1}_{j \in S_u}$ satisfy `TiltedCountNA` under arbitrary product `Ordered` tilts?

5. **Conjecture 5 (Spectral Independence & Rapid Mixing of Ball-Swap / Kawasaki Dynamics).**
   Under arbitrary product `Ordered` tilts (including tight interval reports where single-ball Glauber moves disconnect), does ball-swap (Kawasaki) dynamics satisfy $O(1)$-spectral / entropic independence and mix in $\mathrm{poly}(m, n)$ steps?

6. **Conjecture 6 (Exact Multi-Urn MLR Stochastic Dominance).**
   Does `mlr_tilt_regression_antitone` generalize to simultaneous MLR shifts across a set $C$ of urns (comparing product tilts $\prod_{q \in C} u_q(B_q)$ vs. $\prod_{q \in C} v_q(B_q)$ with $u_q \preceq_{\mathrm{lr}} v_q$)? Note that chaining coordinate-by-coordinate immediately proves this whenever all intermediate tilts remain `Ordered` (e.g., simultaneous upward interval shifts, external-field increases, or Binomial-thinning increases across $C$); whether non-log-concave simultaneous shifts also preserve monotonicity is open.
