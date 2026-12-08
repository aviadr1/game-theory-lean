# Global All-Pairs `RR₂`, Block-Count Conditional Negative Association, Particle–Hole Duality, and Non-Determinantal Applications for Homogeneous Strongly Rayleigh Measures

> **Status**: Fully formalized and kernel-verified in Lean 4.36 + Mathlib in
> [`StronglyRayleighGlobalCNA.lean`](StronglyRayleighGlobalCNA.lean) — zero `sorry`,
> zero custom axioms.

## 1. Summary

PRs #188 (`MobiusRayleighContraction.lean`) and #189 (`StronglyRayleighLowerCutoff.lean`)
proved the $(0, 1) \times (0, 1)$ lower-cutoff $\mathrm{RR}_2$ and single-element pairwise
negative correlation inequality for Strongly Rayleigh measures conditioned on $T \cap R \neq \emptyset$.

This module lifts that result to the **full global block-count theory** and connects it to
the canonical **non-determinantal Strongly Rayleigh families** in probability and
combinatorics:

1. **Global All-Pairs $\mathrm{RR}_2$ with Simultaneous Pólya–Schur Tilts**
   (`stronglyRayleigh_lower_cutoff_global_rr2`):
   For **every** homogeneous real-stable tensor $T : \mathrm{SymTensor}\ d\ n$ with
   nonnegative coefficients, **every** distinct $u, v, r_0$, **every** lower-cutoff weight
   $0 \le \alpha \le 1$ on $B_{r_0} = 0$ (including the non-Pólya–Schur lower cutoff
   $B_{r_0} \ge 1$ at $\alpha = 0$), **every** simultaneous choice of nonnegative
   Pólya–Schur tilts $(\alpha_k, \beta_k)$ on all background blocks $k \notin \{u, v, r_0\}$
   (covering exact count pinnings $B_k = c_k$, length-2 interval reports
   $B_k \in \{c_k, c_k + 1\}$, external fields, etc.), and **all** pairs $i_1 \le i_2$,
   $j_1 \le j_2$:
   $$M(i_1, j_1)\, M(i_2, j_2) \le M(i_1, j_2)\, M(i_2, j_1).$$
   The proof combines adjacent-pair truncation (`stronglyRayleigh_lower_cutoff_tilted_adj_rr2`),
   a stability-preserving strictly-positive simplex perturbation
   $z_k \mapsto z_k + \varepsilon \sum_j z_j$ (`simplexPerturb`), and telescoping on positive
   triangular grids (`rr2_global_of_adj_pos`).

2. **Full Block-Count Conditional Negative Association & First-Order Stochastic Dominance**
   (`stronglyRayleigh_lower_cutoff_block_cna`, `stronglyRayleigh_lower_cutoff_stoch_dom`):
   For **every** homogeneous Strongly Rayleigh measure $\mu$ on $\binom{[N]}{d}$, **any**
   pairwise disjoint blocks $U, V, R, S \subseteq [N]$ of arbitrary sizes, **any**
   $0 \le \alpha \le 1$, and **any** two nondecreasing functions $f, g : \mathbb{N} \to \mathbb{R}$:
   $$\mathrm{Cov}\!\left(f(|T \cap U|),\ g(|T \cap V|) \ \middle|\ T \cap R \neq \emptyset,\ T \subseteq U \cup V \cup R \cup S\right) \le 0,$$
   and for all $i_1 \le i_2$,
   $$\mathbb{E}\!\left[g(|T \cap V|) \ \middle|\ |T \cap U| = i_2,\ T \cap R \neq \emptyset\right] \le \mathbb{E}\!\left[g(|T \cap V|) \ \middle|\ |T \cap U| = i_1,\ T \cap R \neq \emptyset\right].$$

3. **Particle–Hole Duality & Upper-Cutoff Block-Count CNA for $R \not\subset T$**
   (`isHomogeneousSR_complement`, `stronglyRayleigh_upper_cutoff_block_cna`):
   We prove that $\mu^c(T) := \mu([N] \setminus T)$ is `IsHomogeneousSR (N - d)`. Applying
   block-count CNA to $\mu^c$ yields
   $$\mathrm{Cov}\!\left(f(|T \cap U|),\ g(|T \cap V|) \ \middle|\ R \not\subset T\right) \le 0$$
   for all monotone $f, g$ and arbitrary disjoint blocks $U, V, R$ — strictly generalizing
   André Goldman's Theorem 1 ([arXiv:2005.12824](https://arxiv.org/abs/2005.12824),
   2020/2023) from single-element determinantal point processes to arbitrary block counts
   and all homogeneous Strongly Rayleigh measures.

4. **Concrete Non-Determinantal Strongly Rayleigh Families** (proved `IsHomogeneousSR` from
   first principles in Lean):
   - **Symmetric Exclusion Process (SEP)** (`sep_step_preserves_isHomogeneousSR`,
     `sepChain_preserves_isHomogeneousSR`, `sep_lower_cutoff_block_cna`):
     We give a **3-line elementary proof** of Borcea–Brändén–Liggett's transposition
     stability theorem (JAMS 2009, Theorem 4.2) without Grace–Walsh–Szegő or the symbol
     theorem. Using the exact characterization
     $$(x - a)(y - b) - c \ne 0 \text{ on } \mathbb{H}^2 \iff A := -\operatorname{Im}(a) \ge 0,\ B := -\operatorname{Im}(b) \ge 0,\ |c| - \operatorname{Re}(c) \le 2AB,$$
     the transposition step $(1-p)g(x,y) + p g(y,x)$ maps $c \mapsto c_p = c + p(1-p)(a-b)^2$,
     and the triangle inequality gives
     $$|c_p| - \operatorname{Re}(c_p) \le (|c| - \operatorname{Re}(c)) + p(1-p)\big(|(a-b)^2| - \operatorname{Re}((a-b)^2)\big) \le 2AB + 2p(1-p)(A-B)^2 = 2A_p B_p.$$
     Iterating from any deterministic configuration $\delta_{T_0}$ yields full block-count
     CNA under $T \cap R \neq \emptyset$ and $R \not\subset T$ for every finite-time SEP
     distribution.
   - **Weighted $k$-Subset / Conditional Bernoulli / Poisson-Binomial Sampling**
     (`weightedSubset_isHomogeneousSR`, `weightedSubset_lower_cutoff_block_cna`):
     Proved via an elementary complex Gauss–Lucas lemma (`deriv_ne_zero_of_roots_lhp`)
     applied to $Q(t) = \prod_{i=1}^N (t + w_i z_i)$.
   - **Independent Superposition / Disjoint Union** (`prod_isHomogeneousSR`) and
     **External-Field / Exponential Tilting** (`externalField_isHomogeneousSR`).

## 2. Connections to the Broader Research Program

- **Interval Urns (`CompetingUrns`)**: Previously, global $\mathrm{RR}_2$ and block-count
  CNA were known for independent balls under interval reports and for Strongly Rayleigh
  measures under Pólya–Schur tilts (exact pinnings + length-2 intervals, PR #182). This
  module proves global $\mathrm{RR}_2$ and block-count CNA for **all homogeneous Strongly
  Rayleigh measures** under a **non-Pólya–Schur lower cutoff $B_{r_0} \ge 1$** (or upper
  cutoff $B_{r_0} \le |R| - 1$) **combined simultaneously** with arbitrary Pólya–Schur tilts
  on all other blocks.
- **Open Frontier**: Extending from one lower cutoff ($k = 1$) to $k \ge 2$ simultaneous
  lower cutoffs ($T \cap R_1 \neq \emptyset \land \cdots \land T \cap R_k \neq \emptyset$)
  or higher thresholds ($|T \cap R| \ge 2$) for general Strongly Rayleigh measures remains
  open (for determinantal processes, $k = 2$ single-element negative correlation is
  Goldman Theorem 3 / PR #187, while $k \ge 3$ is Goldman's open conjecture).
