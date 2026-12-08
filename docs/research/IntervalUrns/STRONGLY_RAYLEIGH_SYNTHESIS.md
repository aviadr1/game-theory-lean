# Grand Synthesis: Techniques, Structures, Cross-Field Connections, and Unified Theorems for Strongly Rayleigh Interval Reports

This document accompanies [StronglyRayleighSynthesis.lean](StronglyRayleighSynthesis.lean) and synthesizes the entire Strongly Rayleigh / Interval Urns research arc (PRs #179–#198), unifying the two independent Lean 4 engines into a single equivalence and cataloging the standalone algebraic/analytic primitives, mathematical connections, and concrete applications exposed along the way.

---

## 1. The Two Engines — Now Formally Unified

The repository developed two complementary formalizations of Strongly Rayleigh measures:

| Engine | Core Type & Predicate | Key Modules | Flagship Theorems |
| :--- | :--- | :--- | :--- |
| **Engine A (Subset-Measure / $\mathrm{PF}_2$ / Global Block-Count CNA)** | `IsHomogeneousSR d μ` on `Finset (Fin N) → ℝ` | `RealStablePolyaSchur.lean`, `StronglyRayleighLowerCutoff.lean`, `StronglyRayleighGlobalCNA.lean`, `StronglyRayleighIntervalReport.lean`, `StronglyRayleighApplicationsPF2.lean` | Global all-pairs $\mathrm{RR}_2$, full block-count CNA & first-order stochastic dominance under **any $\mathrm{PF}_2$ weight / arbitrary interval report** $L \le \|T \cap R\| \le U_{\mathrm{hi}}$ + arbitrary Pólya–Schur background tilts; all-$m$ simultaneous arbitrary intervals for conditional Bernoulli |
| **Engine B (Boolean-Measure / Rayleigh $2 \times 2$ Loewner Functor / Differential Flow)** | `IsStronglyRayleigh N ν` on `(Fin N → Bool) → ℝ` | `MobiusRayleighContraction.lean`, `RayleighLoewnerFunctor.lean`, `RayleighDifferentialFlow.lean`, `RayleighKCutoffs.lean` | Möbius Rayleigh-variance contraction, Loewner-antitone $2 \times 2$ Rayleigh matrix functor, **sharp $S_3$-symmetric third-cumulant inequality**, and **arbitrary-$k$ simultaneous lower & upper cutoffs** |

In [StronglyRayleighSynthesis.lean](StronglyRayleighSynthesis.lean), we prove their **exact equivalence** (`isStronglyRayleigh_of_isHomogeneousSR` and `isHomogeneousSR_of_isStronglyRayleigh`) via an elementary 10-line `(1 + ε · I)` upper-half-plane rotation (zero Hurwitz theorem required), immediately transferring all of Engine B's arbitrary-$k$ cutoff and sharp third-cumulant theorems to every concrete family proved `IsHomogeneousSR` in Engine A (projection DPPs, linear matroids, uniform spanning trees, Symmetric Exclusion Processes, weighted $k$-subsets, and external-field tilts).

---

## 2. Standalone Techniques & Primitives Interesting in Their Own Right

Each of the following proof primitives is self-contained, elementary, and reusable far beyond interval reports:

1. **The 8-Line Forward & Backward $\mathrm{PF}_2$ Linear-Step Lemma** (`isPF2Seq_linear_step`, `isPF2Seq_backward_step`):
   For any $\mathrm{PF}_2$ (log-concave) sequence $w : \mathbb{N} \to \mathbb{R}_{\ge 0}$ and $b, e \ge 0$, both $k \mapsto b w_k + e w_{k+1}$ and $k \mapsto b w_k + e w_{k-1}$ are $\mathrm{PF}_2$. Iterating yields **Newton's $\mathrm{PF}_2$ inequality** for elementary symmetric polynomials (`elemSym_isPF2Seq`) and **two-sided $\mathrm{PF}_2$-preserving smoothing** (`smoothPF2`) making any nonzero $\mathrm{PF}_2$ weight strictly positive on $\{0, \dots, d\}$.
2. **The Complex Diagonal Hermitian $\mathrm{PF}_2$ Sum-of-Squares Identity** (`diag_complex_pf2_rr2`):
   For $f(x, y, t) = \det(\mathrm{diag}(b_k + e_k t) + x u u^* + y v v^*)$ and any weighted evaluation $M_w(P) = \sum_{m=0}^d w(m)[t^m] P(t)$, the Jacobi defect factors explicitly as
   $$M_w(b) M_w(c) - M_w(a) M_w(d_2) = \left|\sum_i A_i \overline{u_i} v_i\right|^2 + \frac{1}{2}\sum_{i \neq j} e_i e_j (S_1^2 - S_0 S_2)\, |u_i v_j - u_j v_i|^2 \ge 0.$$
   This is an exact algebraic bridge between **real stability** (via Helton–Vinnikov / Cauchy interlacing) and **total positivity ($\mathrm{PF}_2$)**.
3. **The 3-Line Elementary Proof of Borcea–Brändén–Liggett (JAMS 2009, Thm 4.2) for SEP** (`sep_step_preserves_isHomogeneousSR`):
   A quadratic $(x - a)(y - b) - c$ is real-stable on $\mathbb{H}^2$ iff $A = -\operatorname{Im}(a) \ge 0$, $B = -\operatorname{Im}(b) \ge 0$, and $\|c\| - \operatorname{Re}(c) \le 2AB$. Under a swap step $(1 - p)g(x,y) + p g(y,x)$, $c_p = c + p(1 - p)(a - b)^2$, and the triangle inequality gives
   $$\|c_p\| - \operatorname{Re}(c_p) \le (\|c\| - \operatorname{Re}(c)) + p(1 - p)\big(\|(a-b)^2\| - \operatorname{Re}((a-b)^2)\big) \le 2AB + 2p(1-p)(A-B)^2 = 2A_p B_p.$$
   No Grace–Walsh–Szegő theorem and no symbol theorem needed.
4. **The Rayleigh $2 \times 2$ Loewner-Antitone Functor & Infinitesimal Flow** (`RayleighLoewnerFunctor.lean`, `RayleighDifferentialFlow.lean`):
   Assigning $\mathcal{R}_M(t) = \begin{pmatrix} \mu_x(t) & \sqrt{r(t)} \\ \sqrt{r(t)} & \mu_y(t) \end{pmatrix} \in \mathrm{Sym}_2(\mathbb{R})$ to any Strongly Rayleigh measure gives a **coordinatewise Loewner-antitone functor** ($t \le t' \implies \mathcal{R}_M(t) \succeq \mathcal{R}_M(t')$) even when no ambient $d \times d$ matrix inverse exists. Differentiating yields the **sharp $S_3$-symmetric third-cumulant inequality** $\kappa_3(X_e, X_f, X_g)^2 \le 4(-\mathrm{Cov}(X_e, X_f))(-\mathrm{Cov}(X_e, X_g))(-\mathrm{Cov}(X_f, X_g))$.
5. **Bilinear Polarization of $\det_2$ for Arbitrary-$k$ Simultaneous Cutoffs** (`det2_jacobi_defect_multi`):
   Using $\mathrm{det2Bilin}(A, B) = \operatorname{tr}(\operatorname{adj}(A) B) \ge 0$ on $\mathrm{PSD}_2$, the $(k + 1)$-point Jacobi defect is an explicit sum of nonnegative terms, resolving simultaneous $k$-block lower and upper cutoffs.
6. **15-Line $2 \times 2$ Cauchy–Binet Proof of Schoenberg / Karlin–Proschan $\mathrm{PF}_2$ Convolution Closure** (`isPF2Seq_conv`):
   Viewing $(a * b)(p - q) = (T_a T_b)_{p, q}$ as a product of Toeplitz matrices, $2 \times 2$ Cauchy–Binet proves in 15 lines that discrete convolution preserves `IsPF2Seq`.
7. **Elementary Linear-Algebra Cauchy–Binet & Gram Stability** (`cauchyBinet_diag`, `detGram_isHomogeneousSR`):
   $\operatorname{Im}(v^* B\,\mathrm{diag}(z)\,B^{\mathsf{T}} v) = \sum_k \operatorname{Im}(z_k) |(B^{\mathsf{T}} v)_k|^2 > 0$ proves in ~50 lines that every real $d \times N$ matrix $B$ with a nonsingular $d \times d$ minor defines a homogeneous Strongly Rayleigh measure.

---

## 3. Connections to Other Fields & Classical Theorems

| Field | Classical Result / Object | Connection Exposed Here |
| :--- | :--- | :--- |
| **Real Algebraic Geometry** | Helton–Vinnikov determinantal representation; Laguerre polar derivatives; Szegő composition | Explicit diagonal Hermitian $\mathrm{PF}_2$ SOS + elementary 15-line convexity proof of Laguerre–Szegő (`RealStablePolyaSchur.lean`) |
| **Total Positivity** | Schoenberg / Karlin–Proschan $\mathrm{PF}_2$ (Pólya Frequency) sequences & $\mathrm{RR}_2$ (Reverse Rule of Order 2) | Exact interface between $\mathrm{PF}_2$ weights and real-stable polynomials; $2 \times 2$ Cauchy–Binet convolution closure (`isPF2Seq_conv`) |
| **Determinantal Point Processes** | Goldman (arXiv:2005.12824) conditioning on $R_1 \not\subset T, \dots, R_k \not\subset T$ | Generalizes Goldman Thm 1 to all homogeneous Strongly Rayleigh measures, all arbitrary intervals $L \le \|T \cap R\| \le U$, and full block-count CNA + stochastic dominance; extends $k$-set cutoffs to all Strongly Rayleigh measures (`detGram_k_upper_cutoffs_neg_corr`) |
| **Interacting Particle Systems** | Borcea–Brändén–Liggett (JAMS 2009) Symmetric Exclusion Process (SEP) | 3-line elementary proof of SEP stability preservation; arbitrary-interval CNA, stochastic dominance, $k$-cutoffs, and sharp third-cumulant bound for every finite-time SEP |
| **Matroid Theory & Combinatorics** | Regular / linear matroids, Kirchhoff's Matrix-Tree Theorem (uniform spanning trees), Brändén–Huh Lorentzian polynomials | `detGram_isHomogeneousSR` connects all linear matroids and spanning trees directly to arbitrary-interval CNA, stochastic dominance, $k$-cutoffs, and sharp 3-point cumulant bounds |
| **Statistical Physics** | Lee–Yang / Heilmann–Lieb zeros, hard-core & external-field tilting, cumulant hierarchies | Sharp $S_3$-symmetric third-cumulant bound (`detGram_three_point_cumulant_bound`, `sep_three_point_cumulant_bound`) with exact equality on uniform 1-of-3 |
| **Game Theory & Information Economics** | Competing Urns / interval-report signaling, Monotone Likelihood Ratio (MLR) & first-order stochastic dominance | `weightedSubset_multi_interval_block_cna` & `weightedSubset_multi_interval_stoch_dom` settle arbitrary-$m$ simultaneous interval reports for Competing Urns / conditional Bernoulli |

---

## 4. Unified Theorem Matrix & Sharp Open Frontier

| Family | 1 Arbitrary Interval / $\mathrm{PF}_2$ Weight (Global $\mathrm{RR}_2$ + Block CNA + Stoch Dom) | Arbitrary-$k$ Lower & Upper Cutoffs (Pairwise Neg Corr) | Sharp $S_3$-Symmetric $\kappa_3$ Bound | All-$m$ Simultaneous Arbitrary Intervals (Global $\mathrm{RR}_2$ + Block CNA + Stoch Dom) |
| :--- | :---: | :---: | :---: | :---: |
| **All Homogeneous Strongly Rayleigh** | **Proved** (PR #196, #197) | **Proved** (PR #195, #198) | **Proved** (PR #194, #198) | Open (0 numerical counterexamples) |
| **Projection DPPs / Linear Matroids / Spanning Trees** | **Proved** (PR #197) | **Proved** (PR #198) | **Proved** (PR #198) | Open (0 numerical counterexamples) |
| **Symmetric Exclusion Process (SEP)** | **Proved** (PR #196, #197) | **Proved** (PR #198) | **Proved** (PR #198) | Open (0 numerical counterexamples) |
| **Weighted $k$-Subsets / Conditional Bernoulli (Competing Urns)** | **Proved** (PR #196, #197) | **Proved** (PR #198) | **Proved** (PR #198) | **Proved** (PR #197) |
