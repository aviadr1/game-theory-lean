# Extensions, Corollaries, Sharp Boundaries, and Conjecture Resolutions for Interval-Urn CNA

This note accompanies [Extensions.lean](Extensions.lean) and [LaminarAndConjectures.lean](LaminarAndConjectures.lean), which build directly on the merged unconditional Lean 4 proofs of `CompetingUrns/TiltedCountNA` (PR `#135`), `CompetingUrns/IntervalReportsCNA` (PR `#136`), and `IntervalTheorem.lean` (PR `#134`).

All theorems and counterexamples below are machine-checked in Lean 4.36 with zero `sorry`, zero custom axioms, and full kernel replay via `python3 tools/mathlib/verify.py`.

The exponential field acts on each **underlying ball count** before the reports are formed. Chan’s §7.4 discusses fields on the binary occupancy report itself and gives a counterexample there. The block-total result below proves negative association for the aggregated vector. Conditioning on a block total is a further operation: for non-identical balls it fails (illustrated by `laminar_nonidentical_counterexample`), while for i.i.d. balls arbitrary laminar block-sum conditioning succeeds (`laminar_iid_multinomial_cna`). [Chan, §7.4](https://arxiv.org/html/2509.06273v1#S7.SS4)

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
| **Exact-Count Regression Monotonicity** | `exact_count_regression_antitone` | Gives $\mathbb{E}[f(B_I) \mid B_q = k]$ is weakly decreasing in $k$ for $q \notin I$. The proof applies `TiltedCountNA` on 2-point intervals $\{k, k+1\}$ and chains the comparisons using `marginal_interval_support`. |
| **Monotone likelihood-ratio comparison** | `mlr_tilt_regression_antitone` | For real multipliers satisfying $u_j v_i \le u_i v_j$ whenever $i\le j$, shifting from $u$ to $v$ on urn $q$ weakly lowers the mean of increasing tests on the other urns. |
| **Sharp Boundary Counterexample** | `laminar_nonidentical_counterexample` | With $m = 2, n = 4$ non-identical balls ($0 \to \{0,2\}$, $1 \to \{1,3\}$), conditioning on the proper block sum $B_0 + B_1 = 1$ forces $B_0 = B_3$, giving $\mathrm{Cov}(B_0, B_3 \mid B_0 + B_1 = 1) = +1/4 > 0$. This proves `random_ball_count_cna` cannot extend to proper subsets $S$ with $|S|, |S^c| \ge 2$ for non-identical balls. |

---

## 2. Machine-Checked Conjecture Resolutions (`LaminarAndConjectures.lean`)

| Result | Lean Theorem | Status / Highlight |
| --- | --- | --- |
| **Walkup's Theorem (1976)** | `ordered_binom_conv` | First-principles proof that binomial convolution $(u \star_{\mathrm{bin}} v)_k = \sum_{r=0}^k \binom{k}{r} u_r v_{k-r}$ preserves `Ordered`, via an exact telescoping Pascal's-triangle identity and centered layer decomposition. |
| **Conjecture 1 (i.i.d. case)** | `iid_exact_finite_m_ulc` | **Proved for all i.i.d. tilted competing urns**: exact finite-$m$ ULC `Ordered (k ↦ marginalMass / C(m, k))` proved directly from Walkup's Theorem — zero Lorentzian polynomials, zero $M \to \infty$ limit. |
| **Universal 2-Urn RR$_2$ → NA Meta-Theorem** | `count_NA_of_cross_urn_rr2` | Any threshold-pinning-closed family of nonnegative count laws on $\mathrm{Fin}\;m \to \mathrm{Fin}\;n$ whose distinct-urn pair tables $(i, j) \mapsto \mu(B_u = i, B_v = j)$ are $\mathrm{RR}_2$ automatically satisfies full negative association — bypassing single-urn ULC, $M$-slot lifts, and $t \to 1^-$ limits. |
| **Conjecture 2 (Laminar I.I.D. Multinomial CNA)** | `laminar_iid_multinomial_cna` | **Completely proved in full generality**: for i.i.d. balls ($p_{u,j} = p_j$) and any arbitrary-depth laminar tree `LaminarTree n` carrying nonnegative `Ordered` weights at every leaf and every internal node (in particular, arbitrary laminar block-sum interval conditioning $\sum_{j \in S} B_j \in [a_S, b_S]$), $(B_1,\dots,B_n)$ satisfies full negative association. |
| **Conjecture 3 (Spanning-Tree Degrees)** | `spanning_tree_degree_counterexample` | **Disproved**: on the 4-vertex, 5-edge diamond graph $K_4 \setminus \{(0, 2)\}$ with integer edge weights `(1, 2, 3, 1, 1)`, weighted uniform spanning-tree degrees violate negative correlation **even with zero conditioning**: $Z = 29$, $\sum w d_2 = 38$, $\sum w d_3 = 48$, $\sum w d_2 d_3 = 63$, so $\mathrm{Cov}(d_2, d_3) = +3/841 > 0$. |
| **Conjecture 6 (Multi-Urn MLR — Positive)** | `multi_urn_mlr_ordered_antitone`, `multi_urn_external_field_antitone`, `multi_urn_interval_shift_antitone` | **Proved**: simultaneous MLR shifts $u_q \preceq_{\mathrm{lr}} v_q$ across any subset $C$ disjoint from $I$ preserve antitone regression whenever intermediate weights remain nonnegative and `Ordered` (with positive mass along the coordinate path). Specializes cleanly to simultaneous external-field increases (requiring only $Z > 0$) and simultaneous upward interval shifts. |
| **Conjecture 6 (Multi-Urn MLR — Sharp Counterexample)** | `multi_urn_non_lc_mlr_counterexample` | **Disproved without log-concavity**: for $m = 2, n = 3$ uniform balls, non-log-concave weight $u_0 = v_0 = [1, 0, 10]$ and interval shift $u_1 = [1, 1, 0] \preceq_{\mathrm{lr}} [0, 1, 0] = v_1$ give $\mathbb{E}_u[B_2] = 4/13 < 1 = \mathbb{E}_v[B_2]$. |

---

## 3. Proof Techniques of Independent Interest

1. **Clone-Urn Poisson-ULC (`marginal_poiss_ulc`):**
   Given $(p, w)$ and urn $v$, add a cloned urn $v' = \mathrm{last}\;n$ with $p'_{u, v'} = p_{u, v}$ and $w'_{v'} \equiv 1$ (after factoring out $w_v$). Summing the assignment weights gives $\mathrm{cellMass}(0, k) = p_k$ and $\mathrm{cellMass}(1, k) = (k + 1) p_{k+1}$. Applying `count_minors_of_orientation_bounds` at $(0 < 1, i < j)$ immediately gives
   $$(i + 1)\, p_{i+1}\, p_j \ge (j + 1)\, p_i\, p_{j+1} \iff \text{Ordered}\bigl(k \mapsto k!\, p_k\bigr).$$
   In particular, `marginal_interval_support` follows purely from Kahn–Neiman Lemma 8—without Lorentzian polynomials.

2. **Two-Point Interval Chaining (`exact_count_regression_antitone` → `mlr_tilt_regression_antitone` → `multi_urn_mlr_ordered_antitone`):**
   Because $\{k, k+1\}$ is an interval of length $2$, applying `TiltedCountNA` to $w'_q = w_q \cdot \mathbf{1}_{\{k, k+1\}}$ against $g(x) = \mathbf{1}_{x_q \ge k+1}$ yields adjacent-level monotonicity $S(k+1) Z(k) \le S(k) Z(k+1)$ in a few lines. Contiguous support (`marginal_interval_support`) chains this to all $k_1 \le k_2$, pairwise symmetrization upgrades it to arbitrary single-urn MLR comparisons $u \preceq_{\mathrm{lr}} v$, and induction on $|C|$ yields simultaneous multi-urn MLR monotonicity whenever intermediate weights stay `Ordered`.

3. **Telescoping Walkup's Theorem + Cauchy–Binet Tree Induction (`ordered_binom_conv` → `laminar_iid_multinomial_cna`):**
   - For $T(r) = \binom{k-1}{r-1}\binom{k}{N-r}$, the exact Pascal identity $\binom{k}{r}\binom{k}{N-r} - \binom{k-1}{r}\binom{k+1}{N-r} = T(r) - T(r+1)$ telescopes cleanly across centered symmetric layers, giving a self-contained elementary proof of Walkup's Theorem (`ordered_binom_conv`).
   - On any `LaminarTree n`, `ordered_binom_conv` proves that every subtree's assignment sum $A_T(k)$ is `Ordered` (`treeAssignSum_ordered`), whence $A_T(k) / k!$ is `Ordered` and every normalized leaf kernel $K_v(k, i) / k!$ is $\mathrm{TP}_2$ by Cauchy–Binet composition (`treeLeafKernel_tp2`).
   - At the lowest common ancestor of two distinct leaves $u \neq v$, the weighted pair table factors as $K_u^\top \cdot H_{\mathrm{add}} \cdot K_v$, where $H_{\mathrm{add}}(s, t) = H(s + t)$ is $\mathrm{RR}_2$ because $H$ is `Ordered`. Cauchy–Binet (`tp2_mul_rr2`, `rr2_mul_tp2`) yields the 2-urn $\mathrm{RR}_2$ minor (`laminar_cross_urn_rr2`), and `count_NA_of_cross_urn_rr2` upgrades it directly to full NA via `HomogeneousAssociation.grouped_association`—with zero $M$-slot lift, zero $t \to 1^-$ limit, zero Lorentzianity, and zero Kahn–Neiman.

---

## 4. Remaining Open Conjectures

1. **Conjecture 1' (Elementary Finite-$m$ ULC for Non-Identical Balls).**
   While `iid_exact_finite_m_ulc` completely resolves Conjecture 1 for i.i.d. balls via Walkup's Theorem, does $k \mapsto \mathbb{P}_w(B_v = k) / \binom{m}{k}$ admit a purely combinatorial/elementary proof at fixed $M = m$ for **non-identical** balls without Lorentzian polynomials? Already at $m = 2, n = 2$, $p_1^2 - 4 p_0 p_2 = (ad - bc)^2$ mixes loop fibers ($a^2 d^2 + b^2 c^2$) with nonloop fibers ($2abcd$), whereas single-fiber orientation comparisons only yield Poisson-ULC ($p_1^2 - 2 p_0 p_2 = a^2 d^2 + b^2 c^2 \ge 0$).

2. **Conjecture 3' (Disjoint Block-Sum $\mathrm{RR}_2$ Minor & CNA for Homogeneous Strongly Rayleigh Measures).**
   `spanning_tree_degree_counterexample` shows that overlapping block sums (such as spanning-tree vertex degrees, where adjacent vertices share an edge) can be positively correlated even without conditioning. What if the ground set $E$ of a homogeneous Strongly Rayleigh measure $\mu$ on $\{0, 1\}^E$ is partitioned into **disjoint** urns $E = E_1 \sqcup \dots \sqcup E_n$ with $B_j = \sum_{e \in E_j} X_e$? Exact-rational tests across random weighted spanning trees ($K_4, K_5$) and determinantal/SR laws showed **0 violations out of 900 trials** even for the stronger 2-urn $\mathrm{RR}_2$ minor under arbitrary product `Ordered` tilts on $(B_1,\dots,B_n)$—which, by the exact same mechanism as `count_NA_of_cross_urn_rr2`, would immediately imply full interval-report CNA.

3. **Conjecture 4 (Hypergraph / $k$-Subset Competing Urns with SR Draws).**
   As a prominent special case of Conjecture 3', if each ball $u$ independently draws a $k$-subset of urns from a $k$-homogeneous Strongly Rayleigh law $\mu_u$ on $\binom{[n]}{k}$, does the occupancy count vector $B_j = \sum_u \mathbf{1}_{j \in S_u}$ satisfy the 2-urn $\mathrm{RR}_2$ minor (and hence `TiltedCountNA`) under arbitrary product `Ordered` tilts? Exact-rational stress tests at $k = 2$ found 0 violations.

4. **Conjecture 5 (Spectral Independence & Rapid Mixing of Ball-Swap / Kawasaki Dynamics).**
   Under arbitrary product `Ordered` tilts (including tight interval reports where single-ball Glauber moves disconnect), does ball-swap (Kawasaki) dynamics satisfy $O(1)$-spectral / entropic independence and mix in $\mathrm{poly}(m, n)$ steps?

See also [COUP_CONJECTURES.md](COUP_CONJECTURES.md) for a companion set of Coup-driven conjectures on multi-role contingency tables, dynamic card-replacement operators (Challenge–Reveal–Replace vs. Ambassador), the exact slow-play log-concavity threshold, and sharpness of laminarity.
