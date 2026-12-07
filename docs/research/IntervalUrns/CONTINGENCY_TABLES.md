# Three-Vertex Multigraph Orientations and Negative Association for $R \times n$ Contingency Tables

This note accompanies [`ContingencyTableCNA.lean`](ContingencyTableCNA.lean), which extends the multigraph-orientation splicing method behind Swee Hong Chan's Question 7.1 (`CompetingUrns` / `IntervalReportsCNA` / `TiltedCountNA`, arXiv:2509.06273v1) from two-row / competing-urn models to **arbitrary $R \times n$ weighted contingency tables** and **fixed-degree-sequence random bipartite graphs**.

All theorems below are formalized in Lean 4 with zero `sorry`, zero custom axioms, and zero `native_decide`, and pass full kernel replay via `python3 tools/mathlib/verify.py`.

---

## 1. Main Theorems

### Theorem 1 — Three-Unbalanced-Vertex Multigraph Orientation Inequality (`three_vertex_orientation_ineq`)

Let $G = (V, E)$ be a finite multigraph (with possible parallel edges and self-loops), and let $N(G, d)$ denote the number of orientations of $G$ whose out-degree sequence equals $d : V \to \mathbb{N}$. Let $v_0, v_1, v_2 \in V$ be three distinct vertices, and let $d_L, d_R : V \to \mathbb{N}$ satisfy:

1. **Balance outside $\{v_0, v_1, v_2\}$**: for every $z \notin \{v_0, v_1, v_2\}$,
   $$2 d_L(z) = \deg_G(z) \quad\text{and}\quad 2 d_R(z) = \deg_G(z).$$
2. **Equal non-positive imbalance at $v_1$**: $d_L(v_1) = d_R(v_1)$ and $2 d_L(v_1) \le \deg_G(v_1)$.
3. **Sign-flipped imbalance at $v_2$**: $d_L(v_2) + d_R(v_2) = \deg_G(v_2)$ and $d_L(v_2) \le d_R(v_2)$.
4. **Total edge conservation**: $\sum_{z \in V} d_L(z) = |E|$ and $\sum_{z \in V} d_R(z) = |E|$.

Then
$$N(G, d_L) \;\le\; N(G, d_R).$$

#### Proof Structure
- **Balanced-vertex splicing (`balanced_vertex_splicing`)**: Following Kahn–Neiman (2010), any balanced vertex $x \notin \{v_0, v_1, v_2\}$ of degree $2k$ (after stripping self-loops, which contribute a constant factor) can be spliced out by summing over all $(2k)!$ pairings of its incident half-edges into $k$ new edges. Each valid orientation of $G$ lifts from exactly $k!^2 \cdot 2^k$ pairs $(\pi, o_{\mathrm{spliced}})$, preserving exact out-degrees at all other vertices and reducing the number of edges by $k$.
- **Three-vertex triangle base case (`triangle_orientation_ineq`)**: Inducting on $|E|$ eliminates every vertex outside $\{v_0, v_1, v_2\}$, leaving a loopless multigraph on $\{v_0, v_1, v_2\}$ with edge multiplicities $A$ (between $v_0, v_1$), $B$ (between $v_0, v_2$), and $C$ (between $v_1, v_2$). Writing the imbalances as $p = \deg(v_1) - 2 d_L(v_1) \ge 0$ and $q = \deg(v_2) - 2 d_L(v_2) \ge 0$, the difference $N(T, d_R) - N(T, d_L)$ factors directly as
  $$N(T, d_R) - N(T, d_L) \;=\; \sum_{t > 0} \binom{C}{\tfrac{C+t}{2}} \left[\binom{A}{\tfrac{A+p-t}{2}} - \binom{A}{\tfrac{A+p+t}{2}}\right] \left[\binom{B}{\tfrac{B+q-t}{2}} - \binom{B}{\tfrac{B+q+t}{2}}\right] \;\ge\; 0,$$
  where each bracketed difference is nonnegative by central unimodality of binomial coefficients (`choose_le_of_closer`, `triangle_binomial_sum_le`).

> **Remark (Why three unbalanced vertices is sharp).** The naïve generalization "$|2 d_R(z) - \deg(z)| \le |2 d_L(z) - \deg(z)|$ for all $z$ implies $N(G, d_L) \le N(G, d_R)$" is **false** in general when multiple vertices flip sign simultaneously. Restricting to three unbalanced vertices with the specific signature $(+p+q, -p, -q)$ versus $(+p-q, -p, +q)$ is both unconditionally true and exactly what $R \times n$ contingency-table $\mathrm{RR}_2$ requires.

---

### Theorem 2 — Row-Wise and Column-Wise $\mathrm{RR}_2$ for Weighted Fisher–Yates Contingency Tables (`fisher_yates_row_rr2`, `fisher_yates_col_rr2`)

Fix arbitrary dimensions $R, n \in \mathbb{N}$, row sums $m : \mathrm{Fin}\,R \to \mathbb{N}$, column sums $h : \mathrm{Fin}\,n \to \mathbb{N}$, and nonnegative cell weights $c : \mathrm{Fin}\,R \to \mathrm{Fin}\,n \to \mathbb{R}_{\ge 0}$. Define the **Fisher–Yates (hypergeometric / Poisson-conditioned) weight** on $R \times n$ nonnegative integer contingency tables $X$ with row sums $m$ and column sums $h$:
$$w_{\mathrm{FY}}(X) \;=\; \prod_{r=1}^{R} \prod_{j=1}^{n} \frac{c_{r,j}^{X_{r,j}}}{X_{r,j}!}.$$

Then for every row $r_0$, every pair of distinct columns $u \ne v$, and all integers $i_1 \le i_2$ and $j_1 \le j_2$:
$$\Pr\bigl(X_{r_0, u} = i_1,\; X_{r_0, v} = j_1\bigr)\,\Pr\bigl(X_{r_0, u} = i_2,\; X_{r_0, v} = j_2\bigr) \;\le\; \Pr\bigl(X_{r_0, u} = i_1,\; X_{r_0, v} = j_2\bigr)\,\Pr\bigl(X_{r_0, u} = i_2,\; X_{r_0, v} = j_1\bigr).$$

By transposing $X \mapsto X^\top$, the exact same full 2-coordinate $\mathrm{RR}_2$ inequality holds for every column $j_0$ and every pair of distinct rows $r_1 \ne r_2$ (`fisher_yates_col_rr2`).

#### Proof Idea
Condition pairs of independent tables $(X, Y)$ on their masked cell-sum matrix $S_{r,j} = X_{r,j} + Y_{r,j}$ (set to $0$ at $(r_0, u)$ and $(r_0, v)$). On each $S$-fiber,
$$\frac{c_{r,j}^{X_{r,j}}}{X_{r,j}!}\,\frac{c_{r,j}^{Y_{r,j}}}{Y_{r,j}!} \;=\; \frac{c_{r,j}^{S_{r,j}}}{S_{r,j}!} \binom{S_{r,j}}{X_{r,j}},$$
so the fiber sum equals a symmetric nonnegative prefactor times the exact orientation count $N(G_S, d)$ of the bipartite multigraph $G_S$ on $\mathrm{Fin}\,R \sqcup \mathrm{Fin}\,n$ with $S_{r,j}$ parallel edges between row $r$ and column $j$ (`bipartiteFiber_eq_exactOrient`). Only the three vertices $v_0 = \mathrm{inl}(r_0)$, $v_1 = \mathrm{inr}(u)$, $v_2 = \mathrm{inr}(v)$ are unbalanced, with $p = i_2 - i_1 \ge 0$ and $q = j_2 - j_1 \ge 0$. Applying `three_vertex_orientation_ineq` closes every fiber simultaneously.

---

### Theorem 3 — Full Row-Wise and Column-Wise Conditional Negative Association for Weighted Binary ($0/1$) Contingency Tables (`binary_contingency_row_cna`, `binary_contingency_col_cna`)

Fix arbitrary $R, n \in \mathbb{N}$, row sums $m : \mathrm{Fin}\,R \to \mathbb{N}$, column sums $h : \mathrm{Fin}\,n \to \mathbb{N}$, an arbitrary set of forced-$1$ cells $\mathrm{pin}_1 \subseteq \mathrm{Fin}\,R \times \mathrm{Fin}\,n$, and nonnegative cell weights $c : \mathrm{Fin}\,R \to \mathrm{Fin}\,n \to \mathbb{R}_{\ge 0}$ (which simultaneously encode arbitrary forced-$0$ cells via $c_{r,j} = 0$). On the space of $0/1$ contingency tables $X \in \{0,1\}^{R \times n}$ with row sums $m$, column sums $h$, and $X_{r,j} = 1$ for $(r,j) \in \mathrm{pin}_1$, assign the exponential / Rasch weight
$$w_{\mathrm{bin}}(X) \;=\; \prod_{r=1}^{R} \prod_{j=1}^{n} c_{r,j}^{X_{r,j}}.$$

Equivalently, $X$ is a **weighted random bipartite graph with prescribed degree sequence $(m, h)$**, conditioned on arbitrary edges being forced present or absent anywhere in the graph.

Then:
1. **Pairwise $\mathrm{RR}_2$ (`binary_contingency_row_rr2`)**: Every row (and by transpose, every column) satisfies full 2-coordinate $\mathrm{RR}_2$. On each masked cell-sum fiber $S \in \{0,1,2\}^{R \times n}$, cells with $S_{r,j} = 2$ are forced to $X_{r,j} = Y_{r,j} = 1$, leaving a simple bipartite graph on the $S_{r,j} = 1$ edges where `three_vertex_orientation_ineq` applies directly.
2. **Full Conditional Negative Association (`binary_contingency_row_cna`, `binary_contingency_col_cna`)**: For every row $r_0$, every pair of disjoint column subsets $I, J \subseteq \mathrm{Fin}\,n$, and all increasing local functions $f$ on $I$ and $g$ on $J$,
   $$\mathrm{Cov}\bigl(f(X_{r_0,\cdot}),\; g(X_{r_0,\cdot})\bigr) \;\le\; 0,$$
   and symmetrically for every column $j_0$ and all disjoint row subsets $I, J \subseteq \mathrm{Fin}\,R$.

Because the family of weighted $0/1$ contingency tables with arbitrary forced-$1$ and forced-$0$ cells is **closed under single-coordinate threshold pinning** ($X_{r_0, j_0} = 0$ sets $c_{r_0, j_0} \leftarrow 0$; $X_{r_0, j_0} = 1$ inserts $(r_0, j_0)$ into $\mathrm{pin}_1$), the general $\mathrm{RR}_2 \Rightarrow \mathrm{NA}$ induction (`count_law_NA_of_rr2`) upgrades `binary_contingency_row_rr2` directly to full Conditional Negative Association.

---

## 2. Relation to Chan's Question 7.1 and Open Directions

- **From competing urns to multi-row contingency tables**: In Chan's competing-urns problem (`IntervalReportsCNA` / `TiltedCountNA`), balls are placed into $n$ urns with a single total-ball constraint; the orientation reduction involves only two unbalanced vertices (two urns). Moving to $R \times n$ contingency tables couples $R$ rows through shared column totals $h_1, \dots, h_n$, which naturally produces the **three-unbalanced-vertex** comparison of Theorem 1.
- **Open Frontier 1 (Full CNA for general integer Fisher–Yates tables, $R \ge 3$)**: Theorem 2 establishes full pairwise $\mathrm{RR}_2$ for arbitrary integer Fisher–Yates tables, but threshold pinning $X_{r_0, j_0} \ge t$ (for $t \ge 2$) restricts the support of a single cell to $[t, \infty)$ rather than multiplying by a pure exponential $c^{X}/X!$. Proving $\mathrm{RR}_2$ for interval-truncated Fisher–Yates tables would immediately upgrade Theorem 2 to full CNA via `count_law_NA_of_rr2`.
- **Open Frontier 2 (General `Ordered` / $\mathrm{PF}_2$ cell weights for $R \ge 3$)**: Replacing $c_{r,j}^{X_{r,j}}/X_{r,j}!$ with arbitrary log-concave / $\mathrm{PF}_2$ cell weights (such as uniform $0/1/\dots/k$ tables) breaks the exact binomial fiber factorization, though numerical experiments on $3 \times n$ tables show no $\mathrm{RR}_2$ violations.
