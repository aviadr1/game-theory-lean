# Strongly Rayleigh / Real-Stable Interval-Report CNA for $n \ge 4$ Blocks

This note accompanies [`RealStableMultiBlock.lean`](RealStableMultiBlock.lean), which advances the $n \ge 4$-block Strongly Rayleigh generalization of Swee Hong Chan's Question 7.1 (`arXiv:2509.06273`). All theorems below are kernel-verified in Lean 4 with zero `sorry` and zero custom axioms (`python3 tools/mathlib/verify.py`).

## Context: Why $n \ge 4$ is the Real Frontier

For $n = 3$ blocks (`BoldAdvances.lean`), the third count $x_3 = d - x_1 - x_2$ is determined by $(x_1, x_2)$, so the 2-block $\mathrm{RR}_2$ table under any `Ordered` tilt reduces directly to the classical 3-variable Rayleigh inequality.

For $n \ge 4$ blocks, marginalizing over the $n - 2 \ge 2$ remaining blocks sums over a weighted slice $\sum_{x_3 + \dots + x_n = d - i - j} p(x) \prod_{r \notin \{u, v\}} w_r(x_r)$. Two naive approaches fail at $n \ge 4$:

1. **Fiberwise $(K, L)$-decomposition fails**: fixing the non-$\{u, v\}$ counts $(x_r)_{r \notin \{u,v\}}$ does not preserve $\mathrm{RR}_2$ fiberwise (empirical violations occur even without weights).
2. **Marginal real-stability fails**: the 2-block tilted generating polynomial $Q(x, y) = \sum_{i, j} M(i, j) x^i y^j$ is *not* real-stable in general (e.g., for $(x + u)^4$ with $w_3 = (0, 1, 1, 1, 0)$, the resulting polynomial $2x(2x^2 + 3x + 2)$ has non-real roots).

Even so, extensive numerical stress-testing across 300+ degree-3 and 80+ degree-4 determinantal real-stable polynomials under all interval pairs and continuous hill-climbing over extreme `Ordered` tilts found **zero violations** of the 2-block $\mathrm{RR}_2$ inequality for $n \ge 4$.

## Kernel-Verified Results in `RealStableMultiBlock.lean`

### 1. All-$n$, All-$d$ Variable Scaling & Block Merging (`realStable_merged_rr2`)
For any $n \ge 3$, any degree $d$, any positive homogeneous real-stable tensor `T : SymTensor d n`, and any positive external fields `c : Fin n → ℝ`:
- Scaling $z_j \mapsto c_j z_j$ (`scaleTensor`) and merging all blocks $r \notin \{u, v\}$ into a single 3rd variable (`mergeTensor (mergePairMap u v)`) preserve `RealStable` and positivity.
- Pulling back `realStable3_global_rr2` gives global $\mathrm{RR}_2$ for the 2-block marginal table on every distinct pair $(u, v)$.

### 2. Theorem 1 — All-$n$ Degree-2 Homogeneous Real-Stable Full `Ordered`-Tilted CNA (`realStable_deg2_tilted_rr2`, `realStable_deg2_tilted_cna`)
For **every** $n \ge 2$ (including all $n \ge 4$), every positive degree-2 homogeneous real-stable tensor `T : SymTensor 2 n`, and **every** product of nonnegative `Ordered` weights `w : Fin n → ℕ → ℝ`:
- The 2-block marginal table on every distinct pair $(u, v)$ is globally $\mathrm{RR}_2$ (`realStable_deg2_tilted_rr2`).
- Feeding this into `count_law_NA_of_rr2` proves full negative association `negCovCounts` — and hence full interval-report conditional negative association — for all $n$ (`realStable_deg2_tilted_cna`).

**Proof idea:** For $d = 2$, the only nontrivial $\mathrm{RR}_2$ minor is $M(0,0) M(1,1) \le M(1,0) M(0,1)$. If some $r \notin \{u,v\}$ has $w_r(0) = 0$, then $M(1,1) = 0$. Otherwise $w_r(0) > 0$ for all $r \notin \{u,v\}$, and `Ordered (w r)` implies $w_r(2)/w_r(0) \le (w_r(1)/w_r(0))^2$. Rescaling $z_r \mapsto (w_r(1)/w_r(0) + \varepsilon) z_r$ for $\varepsilon > 0$ preserves positivity and real stability, dominates $M(0,0)$ while matching $M(1,1)$ exactly, and shifts $M(1,0)$ and $M(0,1)$ linearly by $O(\varepsilon)$; letting $\varepsilon \to 0^+$ yields $M(0,0) M(1,1) \le M(1,0) M(0,1)$.

### 3. Theorem 2 — 4-Block Degree-2 Ptolemy / Plücker Inequality (`realStable_deg2_ptolemy`)
Specializing Theorem 1 to $w_r = (1, \lambda, 0)$, $w_s = (1, 1, 0)$, and $w_j = (1, 0, 0)$ for $j \notin \{u, v, r, s\}$ proves that for any positive degree-2 homogeneous real-stable tensor $T$, any four distinct blocks $u, v, r, s$, and any $\lambda > 0$:
$$\lambda \, c_{u,v} \, c_{r,s} \le (\lambda \, c_{u,r} + c_{u,s})(\lambda \, c_{v,r} + c_{v,s}),$$
whose optimal $\lambda > 0$ recovers the Ptolemy/Plücker inequality $\sqrt{c_{u,v} c_{r,s}} \le \sqrt{c_{u,r} c_{v,s}} + \sqrt{c_{u,s} c_{v,r}}$.

### 4. Theorem 3 — All-$n$ Degree-3 Global $\mathrm{RR}_2$ Beyond Real-Stability Preservers (`realStable_deg3_upper_cutoff_rr2`)
For **every** $n \ge 3$, every positive degree-3 homogeneous real-stable tensor `T : SymTensor 3 n`, any positive external fields $c : \mathrm{Fin}\, n \to \mathbb{R}_{>0}$, and any upper-cutoff factors $\beta_r \in [0, 1]$ on $r \notin \{u, v\}$ (setting $w_r(3) = \beta_r c_r^3$ and $w_r(k) = c_r^k$ for $k \le 2$), the 2-block marginal table on $(u, v)$ is globally $\mathrm{RR}_2$.

**Why this is notable:** Setting $\beta_r = 0$ corresponds to conditioning on the interval event $B_r \le 2$ (weights $(1, 1, 1, 0)$). By Borcea–Brändén's characterization of linear stability preservers, the diagonal operator $z^k \mapsto w_r(k) z^k$ has symbol $1 + 3z + 3z^2$, whose discriminant is $-3 < 0$, so it **does not preserve real stability**. Yet global $\mathrm{RR}_2$ still holds for all $n \ge 3$ because the upper cutoff only decreases $M(0,0)$ while leaving $M(i,j)$ unchanged whenever $i + j \ge 1$.

## Open Frontier
The general case — arbitrary degree $d \ge 3$, $n \ge 4$ blocks, and arbitrary `Ordered` tilts (including lower cutoffs $B_r \ge 1$ and simultaneous non-constant `Ordered` weights on multiple blocks) — remains open and is the target of ongoing work.
