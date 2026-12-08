# Pólya–Schur Multipliers, Szegő Composition, and Borcea–Brändén–Liggett CNA for Arbitrary Degree $d$ and Block Count $n$

This note accompanies [`RealStablePolyaSchur.lean`](RealStablePolyaSchur.lean), which establishes the **all-degree ($d \ge 0$), all-block ($n \ge 2$)** real-stability and Strongly Rayleigh theorems complementing `RealStableMultiBlock.lean` (which studies non-real-stability-preserving `Ordered` tilts at $d = 2, 3$).

All theorems are machine-checked in Lean 4 with zero `sorry`, zero custom axioms, and zero `native_decide`, and pass full kernel replay and axiom audit via `scripts/audit-proofs.lean`.

---

## 1. Main Theorems

### Part 1 — Laguerre's Polar Derivative Theorem & Szegő Composition Theorem

- **`laguerre_polar_deriv_uhp`**: If $d \ge 1$, $f \in \mathbb{C}[X]$ is nonzero of degree $\le d$ with no zeros in the upper half-plane $\mathbb{H}$, and $\alpha, \beta > 0$, $\zeta \in \mathbb{H}$, then the Laguerre polar derivative
  $$P_{\alpha, \beta, \zeta}(f)(w) \;=\; \alpha\bigl(d\,f(w) - w\,f'(w)\bigr) + \beta\,\zeta\,f'(w)$$
  has no zeros in $\mathbb{H}$.
  *Proof*: For $w \in \mathbb{H}$, the quadratic functional $\Phi_w(s) = \mathrm{Im}(w)\,|s|^2 + \mathrm{Im}(s)$ satisfies $\Phi_w((w - r)^{-1}) = \mathrm{Im}(r) / |w - r|^2$ and is convex by Cauchy–Schwarz (`normSq_multiset_sum_le`). Every root $r$ of $f$ has $\mathrm{Im}(r) \le 0$, so the average $\frac{1}{d} \sum_r (w - r)^{-1}$ satisfies $\Phi_w \le 0$, contradicting $\Phi_w((w - u)^{-1}) > 0$ at $u = (\beta/\alpha)\zeta \in \mathbb{H}$.

- **`szego_pos_factors_uhp`**: By induction on $d$, for any $f \in \mathbb{C}[X]$ of degree $\le d$ with no zeros in $\mathbb{H}$ and any real-rooted polynomial $Q(t) = \prod_{i=1}^d (\alpha_i + \beta_i t)$ with $\alpha_i, \beta_i > 0$, the binomial-scaled Szegő composition
  $$(f * Q)(\zeta) \;=\; \sum_{k=0}^d f_k \cdot \frac{[t^k]Q(t)}{\binom{d}{k}} \zeta^k$$
  has no zeros in $\mathbb{H}$.

---

### Part 2 — Borcea–Brändén / Pólya–Schur Multiplier Preservation & All-$n$, All-$d$ $\mathrm{RR}_2$

- **`realStable_tiltVar_factorMult` & `realStable_tiltVars_factorMult`**: For **any** $n \ge 1$, **any** degree $d \ge 0$, **any** homogeneous real-stable tensor `T : SymTensor d n`, and **any** product of positive-factor Pólya–Schur multipliers $w_j(k) = ([t^k] \prod_{i=1}^d (\alpha_{j,i} + \beta_{j,i} t)) / \binom{d}{k}$ ($\alpha_{j,i}, \beta_{j,i} > 0$), the tilted tensor `tiltVars w T` remains homogeneous real-stable.

- **`realStable_polyaSchur_rr2`**: For **any** $n \ge 3$, **any** degree $d \ge 0$, **any** positive homogeneous real-stable `T : SymTensor d n`, and **any** nonnegative factor pairs $\alpha_{j,i} \ge 0, \beta_{j,i} \ge 0$ across all $n$ blocks simultaneously (obtained via $\varepsilon \to 0^+$ continuity from `realStable_polyaSchur_pos_rr2`), every pair of distinct blocks $(u, v)$ satisfies global 2-coordinate $\mathrm{RR}_2$.

- **Immediate specializations (all $n \ge 3$, all $d \ge 0$)**:
  - `factorMult_exact_pin`: Exact count pinnings $B_r = c_r$ on arbitrary subsets of blocks.
  - `factorMult_len2_interval`: **Length-2 interval reports** $B_r \in \{c_r, c_r + 1\}$ with arbitrary nonnegative weights $(\gamma_0, \gamma_1)$ on arbitrary subsets of blocks.
  - Arbitrary exponential tilts $c_r^{B_r}$, falling/rising-factorial tilts, and all Pólya–Schur real-rooted multipliers.

---

### Part 3 — Borcea–Brändén–Liggett (2009) Full CNA for All Homogeneous Strongly Rayleigh Measures & Arbitrary $n$-Block Partitions

- **`stronglyRayleigh_pinned_rr2`**: For **any** homogeneous Strongly Rayleigh measure $\mu$ of degree $d$ on $\{0, 1\}^N$ (`IsHomogeneousSR d μ`), **any** forced-1 set `pin1`, **any** nonnegative external fields $c : \mathrm{Fin}\,N \to \mathbb{R}_{\ge 0}$ (which simultaneously encode arbitrary forced-0 coordinates via $c_i = 0$), and **any** distinct $u \ne v$, the pinned pair marginal satisfies the Rayleigh inequality $c_{00} c_{11} \le c_{10} c_{01}$.
  *Proof*: Elementary quadratic stability (`quad_disc_nonneg_of_uhp`) applied to $z_u = \alpha (c_u + \varepsilon) w$, $z_v = (c_v + \varepsilon) w$, $z_i = ((c_i + \varepsilon)/\varepsilon) z$ ($i \in \mathrm{pin}_1$), and $z_i = (c_i + \varepsilon) z$ ($i \notin \mathrm{pin}_1$), followed by $\varepsilon \to 0^+$ and optimization over $\alpha > 0$ (`rayleigh_of_forall_alpha`).

- **`stronglyRayleigh_cna`** (Borcea–Brändén–Liggett, Theorem 4.9): Applying `count_law_NA_of_rr2` to the threshold-closed class of pinned, externally tilted Strongly Rayleigh laws proves **full Conditional Negative Association** for all $N$, all $d$, all disjoint $I, J \subseteq \mathrm{Fin}\,N$, and all increasing local tests $f$ on $I$, $g$ on $J$.

- **`stronglyRayleigh_block_cna`**: For **any** partition `block : Fin N → Fin n` into $n \ge 2$ disjoint blocks (arbitrary $n$, arbitrary $d$), the block-count vector $(B_1, \dots, B_n)$ satisfies **full Negative Association** under arbitrary coordinate pinnings and external fields.
