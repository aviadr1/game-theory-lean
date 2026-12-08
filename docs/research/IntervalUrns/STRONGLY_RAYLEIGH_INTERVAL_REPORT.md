# Arbitrary Interval Reports (`L ≤ |T ∩ R| ≤ U`) and `PF₂` Weights for All Homogeneous Strongly Rayleigh Measures

> **Status**: Fully formalized and kernel-verified in Lean 4.36 + Mathlib in
> [`StronglyRayleighIntervalReport.lean`](StronglyRayleighIntervalReport.lean) — zero
> `sorry`, zero custom axioms.

## 1. The Breakthrough

PRs #188, #189, and #193 established global all-pairs $\mathrm{RR}_2$ and full block-count
Conditional Negative Association for all homogeneous Strongly Rayleigh measures under a
**single lower cutoff** $|T \cap R| \ge 1$ (or by particle–hole duality, an upper cutoff
$|T \cap R| \le |R| - 1$, i.e. $R \not\subset T$).

**This module removes the threshold-1 restriction completely.** We prove that global
all-pairs $\mathrm{RR}_2$ and full block-count Conditional Negative Association hold for
**EVERY homogeneous Strongly Rayleigh measure** under **ANY arbitrary interval report**
$$L \le |T \cap R| \le U \qquad (0 \le L \le U \le d)$$
and, more generally, under **ANY Pólya frequency of order 2 ($\mathrm{PF}_2$, i.e.
log-concave with no internal zeros) weight** $w_R : \mathbb{N} \to \mathbb{R}_{\ge 0}$ on
block $R$, combined **simultaneously** with **arbitrary nonnegative Pólya–Schur tilts**
(exact count pinnings $B_k = c_k$, length-2 interval reports $B_k \in \{c_k, c_k+1\}$,
external fields, etc.) on all other blocks!

This resolves the single-non-Pólya–Schur-interval frontier of the Interval Urns program for
**all homogeneous Strongly Rayleigh measures** (including non-determinantal families such as
the Symmetric Exclusion Process and weighted $k$-subset / conditional Bernoulli sampling)
and **all degrees $d \ge 1$ and block counts $n \ge 3$**.

## 2. Main Theorems Formalized in Lean

All theorems live in `IntervalUrns.StronglyRayleighIntervalReport` in
[`StronglyRayleighIntervalReport.lean`](StronglyRayleighIntervalReport.lean):

1. **`diag_complex_pf2_rr2`**:
   For any diagonal complex Hermitian pencil $\det(\mathrm{diag}(b_k + e_k t) + x u u^* + y v v^*)$
   ($b_k, e_k \ge 0$, $u, v \in \mathbb{C}^d$) and any $\mathrm{PF}_2$ weight $w : \mathbb{N} \to \mathbb{R}_{\ge 0}$,
   the weighted marginals $M_w(P) = \sum_{m=0}^d w(m)\,[t^m] P(t)$ satisfy the exact SOS
   identity
   $$M_w(b)\, M_w(c) - M_w(a)\, M_w(d_2) = \left|\sum_{i=1}^d A_i \overline{u_i} v_i\right|^2 + \frac{1}{2} \sum_{i \ne j} e_i e_j \big(S_1^2 - S_0 S_2\big)\, |u_i v_j - u_j v_i|^2 \ge 0,$$
   where $S_r := M_{w(\cdot + r)}(P_{ij})$ and $P_{ij}(t) = \prod_{k \notin \{i, j\}} (b_k + e_k t)$.
   Nonnegativity of $S_1^2 - S_0 S_2$ follows by an **8-line induction** (`isPF2Seq_linear_step`)
   showing that $w \mapsto (k \mapsto b\, w(k) + e\, w(k+1))$ preserves `IsPF2Seq`!

2. **`realStable_bivar_pf2_rr2`**:
   For any bivariate real-stable 4-tuple $(a, b, c, d_2)$ and any `IsPF2Seq w`,
   $M_w(a)\, M_w(d_2) \le M_w(b)\, M_w(c)$ (via Rayleigh factorization, diagonal complex
   Hermitian realization, and Nuij root separation).

3. **`stronglyRayleigh_pf2_global_rr2`**:
   **Global all-pairs $\mathrm{RR}_2$** (`M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁` for all
   $i_1 \le i_2$, $j_1 \le j_2$) for every homogeneous nonnegative `RealStable` tensor $T$,
   any `IsPF2Seq wr` on block $r_0$, and arbitrary simultaneous nonnegative Pólya–Schur tilts
   on all other blocks (via simplex perturbation + two-sided $\mathrm{PF}_2$ smoothing
   `smoothPF2` + positive-grid telescoping).

4. **`stronglyRayleigh_interval_block_cna`**:
   For every homogeneous Strongly Rayleigh measure $\mu$ on $\binom{[N]}{d}$, any pairwise
   disjoint blocks $U, V, R, S \subseteq [N]$, any interval $[L, U_{\mathrm{hi}}]$, and any
   nondecreasing $f, g : \mathbb{N} \to \mathbb{R}$:
   $$\mathrm{Cov}\!\left(f(|T \cap U|),\ g(|T \cap V|) \ \middle|\ L \le |T \cap R| \le U_{\mathrm{hi}},\ T \subseteq U \cup V \cup R \cup S\right) \le 0.$$

5. **Non-Determinantal Corollaries**:
   - **`sep_interval_block_cna`**: Full block-count CNA for any finite-time **Symmetric
     Exclusion Process (SEP)** conditioned on any interval report $L \le |T \cap R| \le U_{\mathrm{hi}}$.
   - **`weightedSubset_interval_block_cna`**: Full block-count CNA for **weighted $k$-subset /
     conditional Bernoulli** sampling conditioned on any interval report $L \le |T \cap R| \le U_{\mathrm{hi}}$.
