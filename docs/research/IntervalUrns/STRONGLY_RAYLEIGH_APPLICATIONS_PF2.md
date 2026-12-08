# Applications of the Grand Unified `PF₂` & Arbitrary-Interval Strongly Rayleigh Theorem

This note accompanies [StronglyRayleighApplicationsPF2.lean](StronglyRayleighApplicationsPF2.lean),
which extends the Grand Unified `PF₂` & Arbitrary-Interval Strongly Rayleigh Theorem
([StronglyRayleighIntervalReport.lean](StronglyRayleighIntervalReport.lean), PR #196) in three
major directions:

## 1. General `PF₂` Block-Count CNA & First-Order Stochastic Dominance

- **`stronglyRayleigh_pf2_block_cna`**: Lifts global all-pairs `RR₂` (`stronglyRayleigh_pf2_block_rr2`)
  to full monotone-function negative covariance
  $$\operatorname{Cov}\!\left(f(|T \cap U|),\, g(|T \cap V|) \;\middle|\; w_R(|T \cap R|)\right) \le 0$$
  for **every homogeneous Strongly Rayleigh measure** $\mu$ on $\{0, 1\}^N$, **every** `IsPF2Seq`
  weight $w_R : \mathbb{N} \to \mathbb{R}_{\ge 0}$, and **every** pair of monotone functions
  $f, g : \mathbb{N} \to \mathbb{R}$.
- **`stronglyRayleigh_pf2_stoch_dom`** & **`stronglyRayleigh_interval_stoch_dom`**:
  Proves **first-order stochastic dominance** (monotone likelihood ratio ordering): for every
  $i_1 \le i_2$ and every nondecreasing $g : \mathbb{N} \to \mathbb{R}$,
  $$\mathbb{E}\!\left[g(|T \cap V|) \;\middle|\; |T \cap U| = i_2,\; L \le |T \cap R| \le U_{\mathrm{hi}}\right]
    \le \mathbb{E}\!\left[g(|T \cap V|) \;\middle|\; |T \cap U| = i_1,\; L \le |T \cap R| \le U_{\mathrm{hi}}\right]$$
  (cleared of denominators).
- **Immediate corollaries**: `sep_interval_stoch_dom` (Symmetric Exclusion Process) and
  `externalField_interval_block_cna` (arbitrary external-field tilting).

## 2. Determinantal / Linear Matroid / Uniform Spanning Tree Bridge (`detGram_isHomogeneousSR`)

- **`cauchyBinet_diag`**: Self-contained proof of the Cauchy–Binet identity over $\mathbb{C}$,
  $$\det\!\left(B\,\mathrm{diag}(z)\,B^{\mathsf{T}}\right)
    = \sum_{T \in \binom{[N]}{d}} \left(\det B_{:, T}\right)^2 \prod_{k \in T} z_k.$$
- **`detGram_isHomogeneousSR`**: For every $d \times N$ real matrix $B$ with at least one
  nonsingular $d \times d$ minor (covering all projection DPPs, linear matroids over $\mathbb{R}$,
  and uniform spanning trees via Kirchhoff's Matrix-Tree Theorem), the Gram determinantal measure
  $\mu(T) = (\det B_{:, T})^2$ is `IsHomogeneousSR d μ`.
  The proof is 100% elementary linear algebra: if $(B\,\mathrm{diag}(z)\,B^{\mathsf{T}}) v = 0$
  with $\operatorname{Im}(z_k) > 0$, then
  $$0 = \operatorname{Im}\!\left(v^* B\,\mathrm{diag}(z)\,B^{\mathsf{T}} v\right)
      = \sum_{k=1}^N \operatorname{Im}(z_k) \left|(B^{\mathsf{T}} v)_k\right|^2
      \implies B^{\mathsf{T}} v = 0 \implies v = 0.$$
- **Corollaries**: `detGram_interval_block_cna` and `detGram_interval_stoch_dom` yield full
  block-count CNA and first-order stochastic dominance under **any arbitrary interval report**
  $L \le |T \cap R| \le U_{\mathrm{hi}}$ for every projection DPP, linear matroid, and uniform
  spanning tree.

## 3. Schoenberg / Karlin–Proschan Discrete `PF₂` Convolution Closure & All-`m` Simultaneous Arbitrary-Interval Theorem

For **weighted $k$-subsets / conditional Bernoulli measures** (Competing Urns / Poisson–Binomial
conditioned on total cardinality $|T| = d$), we prove **simultaneous conditioning on arbitrarily
many ($m \ge 1$) disjoint blocks** $R_1, \dots, R_m$ with **arbitrary `PF₂` weights** $w_1, \dots, w_m$
— in particular **arbitrarily many simultaneous arbitrary interval reports**
$L_r \le |T \cap R_r| \le U_r$:

- **`isPF2Seq_mul`**: Pointwise products preserve `IsPF2Seq`.
- **`isPF2Seq_conv`**: Discrete convolution $(a * b)(n) = \sum_{k=0}^n a(k)\, b(n - k)$
  preserves `IsPF2Seq`, proved in ~15 lines via the $2 \times 2$ Cauchy–Binet identity on Toeplitz
  minors.
- **`elemSym_isPF2Seq`**: Elementary symmetric polynomials $k \mapsto \sum_{S \in \binom{B}{k}} \prod_{i \in S} w_i$
  are `IsPF2Seq` for all $w \ge 0$ (by induction via `isPF2Seq_backward_step`).
- **`weightedSubset_multi_pf2_global_rr2`**: Exact factorization
  $$M(i, j) = e_i(w_U)\, e_j(w_V)\, H(d - i - j),
    \qquad H := \bigast_{r=1}^m \left(e_\bullet(w_{R_r}) \cdot w_r\right),$$
  immediately implies global all-pairs $\mathrm{RR}_2$ from `IsPF2Seq H`.
- **`weightedSubset_multi_interval_block_cna`** & **`weightedSubset_multi_interval_stoch_dom`**:
  Full block-count CNA and first-order stochastic dominance under **arbitrarily many simultaneous
  arbitrary interval reports** $L_1 \le |T \cap R_1| \le U_1, \dots, L_m \le |T \cap R_m| \le U_m$.
