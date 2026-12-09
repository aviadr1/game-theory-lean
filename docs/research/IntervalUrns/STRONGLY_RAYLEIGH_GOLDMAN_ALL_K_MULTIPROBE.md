# Multi-Probe All-Minor All-$k$ `PF₂` Cube & Negative Covariance for All Strongly Rayleigh Measures

**Lean module**: `StronglyRayleighGoldmanAllKMultiProbe.lean` (namespace `IntervalUrns.StronglyRayleighGoldmanAllKMultiProbe`).

## Main Theorems (Kernel-Verified, Standard Axioms Only)

1. **`stronglyRayleigh_all_k_pf2_multiProbe_rr2`**:
   For every $n, k \in \mathbb{N}$, every Strongly Rayleigh measure $\mu : (\mathrm{Fin}\, n \to \mathrm{Bool}) \to \mathbb{R}$ (homogeneous or non-homogeneous, determinantal or non-determinantal), every disjoint pair of multi-element probe blocks $A, B \subseteq \mathrm{Fin}\, n$, every $k$ pairwise-disjoint blocks $R_0, \dots, R_{k-1}$ disjoint from $A \cup B$ (with arbitrary unconstrained background elements), and every $\alpha \in [0, 1]^k$, the $(A, B)$ count-marginal table
   $$M(i, j) := \sum_{\substack{\omega \in \{0, 1\}^n \\ |\omega \cap A| = i,\; |\omega \cap B| = j}} \mu(\omega) \prod_{r=0}^{k-1} \Bigl(\mathbf{1}_{|\omega \cap R_r| \ge 1} + \alpha_r\,\mathbf{1}_{|\omega \cap R_r| = 0}\Bigr)$$
   satisfies the full $\mathrm{RR}_2$ inequality $M(i_1, j_1) M(i_2, j_2) \le M(i_1, j_2) M(i_2, j_1)$ for all $i_1 \le i_2, j_1 \le j_2$.
2. **`stronglyRayleigh_goldman_all_k_multiProbe_rr2`**:
   Specializing $\alpha = 0$: conditioning on $k$ simultaneous non-Pólya–Schur lower-cutoff events $\bigwedge_{r=0}^{k-1}(|\omega \cap R_r| \ge 1)$ yields full all-minor $\mathrm{RR}_2$ on $(|\omega \cap A|, |\omega \cap B|)$.
3. **`stronglyRayleigh_all_k_pf2_negCov`** & **`stronglyRayleigh_goldman_all_k_negCov`**:
   Unconditional monotone negative covariance
   $$\operatorname{Cov}_{\mu_\alpha}\!\bigl(f(|\omega \cap A|),\, g(|\omega \cap B|)\bigr) \;\le\; 0$$
   for every pair of monotone functions $f, g : \mathbb{N} \to \mathbb{R}$.

## Proof Architecture

Plugs `stronglyRayleigh_all_k_pf2_rr2` (PR #226) into the block-symmetrization + external-field pinning + 2D positive telescoping pipeline of `StronglyRayleighTwoBlocksMultiProbe.lean` (PR #221) and the 4-fold symmetrized `RR₂` covariance bridge `negCov_of_rr2_table` of `StronglyRayleighTwoBlocksNegCov.lean` (PR #222).

## Verification

- `cd tools/mathlib && lake build research.IntervalUrns.StronglyRayleighGoldmanAllKMultiProbe`: passes with 0 errors, 0 lint warnings, 0 `sorry`s.
- `#print axioms` on `stronglyRayleigh_all_k_pf2_multiProbe_rr2` and `stronglyRayleigh_all_k_pf2_negCov`: `[propext, Classical.choice, Quot.sound]` only.
