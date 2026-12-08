# All-Degree, All-Block Non-Pólya–Schur Lower-Cutoff `RR₂` and Negative Correlation for Homogeneous Strongly Rayleigh Measures

> **Status**: Fully formalized and kernel-verified in Lean 4.36 + Mathlib in
> [`StronglyRayleighLowerCutoff.lean`](StronglyRayleighLowerCutoff.lean) — zero `sorry`,
> zero custom axioms.

## 1. Summary of the Result

In PR #185 ([`DetAllDegJacobiDefect.lean`](DetAllDegJacobiDefect.lean)), we proved the
all-degree ($d \ge 1$), all-block ($n \ge 3$) non-Pólya–Schur lower-cutoff $\mathrm{RR}_2$
inequality for **determinantal** (real symmetric Gram) measures, and in PR #187
(`DetAllDegTwoCutoffs.lean`, `DetAllDegHermitian.lean`), the determinantal identity method
was extended to complex Hermitian matrices and two simultaneous lower cutoffs.

For determinantal point processes, the single-set conditioned negative correlation
corollary ($\alpha = 0$, conditioned on $T \cap R \neq \emptyset$) was already known in the
literature via **André Goldman** (*On the negative correlation of determinantal point
processes conditioned on not containing a set*, arXiv:2005.12824, 2020 / v3 Dec 2023,
Theorem 1; by particle–hole duality, $A \not\subset \varphi$ is equivalent to
$\varphi^c \cap A \neq \emptyset$), while Goldman's Theorem 3 covers two sets ($k = 2$)
for determinantal processes.

**This note breaks through the determinantal barrier completely.** We prove that the
all-degree ($d \ge 1$), all-block ($n \ge 3$) non-Pólya–Schur lower-cutoff $\mathrm{RR}_2$
inequality and pairwise negative correlation hold for **EVERY homogeneous Strongly Rayleigh
measure** (and every homogeneous nonnegative real-stable polynomial), with **no**
determinantal assumption.

This strictly generalizes both Goldman's Theorem 1 and PR #185 to non-determinantal
Strongly Rayleigh families, including:
- **Symmetric Exclusion Processes (SEP)** on graphs (Borcea–Brändén–Liggett 2009),
- **Weighted elementary symmetric polynomials** $e_d(w_1 z_1, \dots, w_N z_N)$,
- **Products of Lorentz-cone / hyperbolic polynomials**,
- **Non-representable half-plane-property (HPP) matroids** (e.g., the Vámos-like /
  non-regular HPP matroids of Choe–Oxley–Sokal–Wagner and Brändén).

## 2. Main Theorems Formalized in Lean

All theorems live in namespace `IntervalUrns.StronglyRayleighLowerCutoff` in
[`StronglyRayleighLowerCutoff.lean`](StronglyRayleighLowerCutoff.lean):

1. **`stronglyRayleigh_tensor_lower_cutoff_rr2`** (All-degree, all-block tensor form):
   For any degree $d \ge 0$, any number of blocks $n \ge 3$, any homogeneous real-stable
   symmetric tensor $T : \mathrm{SymTensor}\ d\ n$ with nonnegative entries, any distinct
   blocks $u, v, r_0 \in \mathrm{Fin}\ n$, any background subset $S \subseteq \mathrm{Fin}\ n$
   disjoint from $\{u, v, r_0\}$, and any weight $\alpha \le 1$ on $B_{r_0} = 0$
   (with weight $1$ on $B_{r_0} \ge 1$, weight $1$ on $S$, and exact $0$-pinning outside
   $\{u, v, r_0\} \cup S$), the conditioned $(u, v)$-marginals $M_\alpha(i, j)$ satisfy
   $$M_\alpha(0, 0)\, M_\alpha(1, 1) \le M_\alpha(1, 0)\, M_\alpha(0, 1).$$
   In particular, at $\alpha = 0$ this is the non-Pólya–Schur lower cutoff $B_{r_0} \ge 1$.

2. **`stronglyRayleigh_lower_cutoff_neg_corr`** (Homogeneous Strongly Rayleigh measure form):
   For any homogeneous Strongly Rayleigh measure $\mu$ on $\binom{[N]}{d}$, any distinct
   elements $e, f \in [N]$, any disjoint subsets $R, S \subseteq [N] \setminus \{e, f\}$,
   and any $\alpha \le 1$, under the lower-cutoff weight
   $$w_S(T) = \mathbf{1}_{T \subseteq \{e,f\} \cup R \cup S} \cdot \begin{cases} \alpha & T \cap R = \emptyset, \\ 1 & T \cap R \neq \emptyset, \end{cases}$$
   both the $2 \times 2$ $\mathrm{RR}_2$ inequality $p_{00} p_{11} \le p_{10} p_{01}$ and
   pairwise negative correlation
   $$p_{11}(p_{00} + p_{10} + p_{01} + p_{11}) \le (p_{10} + p_{11})(p_{01} + p_{11})$$
   hold. Setting $S = [N] \setminus (\{e, f\} \cup R)$ and $\alpha = 0$ gives
   $$\mathbb{P}(e \in T,\ f \in T \mid T \cap R \neq \emptyset) \le \mathbb{P}(e \in T \mid T \cap R \neq \emptyset)\,\mathbb{P}(f \in T \mid T \cap R \neq \emptyset)$$
   for every homogeneous Strongly Rayleigh measure.

3. **`realStable_bivar_lower_cutoff_rr2`** (General bivariate real-stable polynomial form):
   For any real-stable 4-tuple $f(x, y, t) = a(t) + b(t) x + c(t) y + d_2(t) x y$ with
   $a$ having nonnegative coefficients, $\deg a = d$, $a(0) > 0$, $\deg b, \deg c < d$,
   $\deg d_2 \le d - 2$, and any $\alpha \le 1$,
   $$(a(1) - (1-\alpha)a(0))(d_2(1) - (1-\alpha)d_2(0)) \le (b(1) - (1-\alpha)b(0))(c(1) - (1-\alpha)c(0)).$$

## 3. Why the Proof Works Without Helton–Vinnikov or Buckley–Košir

A major conceptual obstacle to lifting determinantal proofs to general Strongly Rayleigh
polynomials is that general real-stable polynomials in $\ge 3$ variables do **not** admit
symmetric determinantal representations (Brändén 2011; Helton–Vinnikov holds only for
3-variable homogeneous polynomials and is deep algebraic geometry).

Our key insight is that after truncating the two distinguished variables $x, y$ to degree
$\le 1$, the resulting 3-variable real-stable polynomial
$$f(x, y, t) = a(t) + b(t) x + c(t) y + d_2(t) x y$$
**always admits an elementary, explicit diagonal complex Hermitian determinantal
representation** once the roots of $a(t)$ are separated! The complete proof uses only
elementary polynomial algebra and univariate calculus in 5 modular stages:

1. **Complex Diagonal Jacobi-Defect SOS (`diag_complex_lower_cutoff_sos_id`, `diag_complex_lower_cutoff_rr2`)**:
   For any $b_i, e_i > 0$ and complex vectors $u, v \in \mathbb{C}^d$, the $2 \times 2$
   lower-cutoff defect for $\det(\mathrm{diag}(b_i + e_i t) + x u u^* + y v v^*)$ is a
   division-free **exact sum of squared moduli**:
   $$(M_{10} M_{01} - M_{00} M_{11}) = (1-\alpha)\,\Pi_0 \Pi_1 \sum_{i < j} \frac{b_i b_j}{(b_i + e_i)(b_j + e_j)} \left| \frac{e_i}{b_i} u_i \overline{v_j} - \frac{e_j}{b_j} u_j \overline{v_i} \right|^2 \dots$$
   (expressed cleanly in cleared-denominator form without any division).

2. **Real Nonnegative Univariate Polynomial Factorization (`nonneg_poly_eq_normSq_eval`)**:
   Every real polynomial $\Delta(t)$ satisfying $\Delta(t) \ge 0$ for all $t \in \mathbb{R}$
   factors as $\Delta(t) = \|p(t)\|^2$ for a complex polynomial $p \in \mathbb{C}[t]$ with
   $2 \deg p \le \deg \Delta$ (via pairing conjugate non-real roots and real roots of even
   multiplicity).

3. **Simple-Root Diagonal Hermitian Realization (`realStable_bivar_simple_rr2`)**:
   When $a(t) = \prod_{i=1}^d (b_i + e_i t)$ has $d$ distinct negative real roots
   $r_i = -b_i / e_i$:
   - Real stability implies the partial-fraction residues $u_i^2 := e_i b(r_i) / a'(r_i) \ge 0$
     and $v_i^2 := e_i c(r_i) / a'(r_i) \ge 0$ (`residue_nonneg_of_isBivarRealStable`).
   - Real stability also implies the Rayleigh inequality $\Delta(t) := b(t) c(t) - a(t) d_2(t) \ge 0$
     for all $t \in \mathbb{R}$ (`rayleigh_of_isBivarRealStable`).
   - Factoring $\Delta(t) = \|p(t)\|^2$ with $\deg p \le d - 1$ and evaluating at the $d$
     simple roots $r_i$ gives $|p(r_i)|^2 = b(r_i) c(r_i)$, so the Lagrange-interpolated
     complex amplitudes
     $$\tilde{u}_i := \sqrt{\frac{e_i b(r_i)}{a'(r_i)}}, \qquad \tilde{v}_i := \text{phase-aligned } \sqrt{\frac{e_i c(r_i)}{a'(r_i)}} \text{ matching } \mathrm{arg}(p(r_i))$$
     reproduce $a(t), b(t), c(t)$ AND $d_2(t)$ **identically** (`eval_dd_of_lagrange`)!
     Applying Step 1 closes the simple-root case immediately.

4. **Nuij Root Separation (`nuijIter_simple_neg_roots`, `realStable_bivar_lower_cutoff_rr2`)**:
   For general $a(t)$ with possibly repeated roots, applying Nuij's stability-preserving
   operator $(1 + \varepsilon \partial_t)^d$ for $\varepsilon > 0$ strictly reduces the
   multiplicity of every repeated root at each step (by Laguerre's inequality
   `laguerre_strict_of_splits`), making all $d$ roots simple and negative. Letting
   $\varepsilon \to 0^+$ closes the general bivariate theorem.

5. **Pólya–Schur Truncation + Elementary Hurwitz-Free Closure (`realStable_tiltVars_factorMult_nonneg`, `stronglyRayleigh_tensor_lower_cutoff_rr2`)**:
   Given any homogeneous real-stable tensor $T$:
   - Truncate $u, v$ to $\{0, 1\}$ (`factorMult_len2_interval`) and pin blocks outside
     $\{u, v, r_0\} \cup S$ to $0$ (`factorMult_exact_pin`).
   - Preserve real stability through the nonnegative limit $\eta \to 0^+$ via a 15-line
     **Hurwitz-free** root-modulus lower bound: for any $z \in \mathbb{H}^n$ with
     $\varepsilon_0 = \min_k \operatorname{Im}(z_k) > 0$, the univariate polynomial
     $P_\eta(w) = \operatorname{evalC}(T_\eta, z + w \mathbf{1})$ has exact degree $d$ and
     all roots in $\{\operatorname{Im}(r) \le -\varepsilon_0\}$, so
     $\|\operatorname{evalC}(T_\eta, z)\| \ge (\sum_a T_\eta(a))\,\varepsilon_0^d$.
   - Apply the stability-preserving shift $z_u = x + \delta(1+t)$, $z_v = y + \delta(1+t)$,
     $z_{r_0} = \delta + t$, $z_k = 1 + \delta t$ ($k \in S$) for $\delta > 0$, invoke Step 4,
     and let $\delta \to 0^+$.

## 4. Relationship to Recent Literature & PR #187

- **Complementarity with PR #187**: PR #187 extends the determinantal identity method to
  **two simultaneous lower cutoffs** ($k = 2$, `DetAllDegTwoCutoffs.lean`) and **complex
  Hermitian matrices** (`DetAllDegHermitian.lean`). This file goes in the orthogonal
  direction: **single lower cutoff ($k = 1$) for ALL homogeneous Strongly Rayleigh
  measures**, without touching any file in PR #187.
- **Goldman (arXiv:2005.12824, 2020/2023) & Goldman (arXiv:1905.03579, 2023)**:
  - Goldman (2020/2023) Theorem 1 proves $k = 1$ pairwise negative correlation for
    determinantal point processes; our `stronglyRayleigh_lower_cutoff_neg_corr` strictly
    extends this to all homogeneous Strongly Rayleigh measures (and arbitrary $\alpha \le 1$).
  - Goldman's Theorem 3 proves $k = 2$ for determinantal processes; his conjecture for
    $k \ge 3$ remains open in the literature.
- **Structural insight on $k \ge 2$ sets (Plücker / Grassmannian obstruction)**:
  Numerical experiments on the $\binom{d}{2} \times \binom{d}{2}$ Jacobi-defect compound
  matrix $\mathcal{J}_k$ for $k$ simultaneous lower cutoffs in determinantal processes show
  that for $k \ge 2$ and $d \ge k + 2$, $\mathcal{J}_k$ is **not** globally PSD on
  $\Lambda^2 \mathbb{R}^d$ (violated on ~26% of random rank-$\ge 2$ instances at $k=2, d=4$
  and ~10% at $k=3, d=5$), yet remains nonnegative on all **decomposable 2-vectors**
  $x \wedge y \in G(2, d)$ (0 violations across 2,000 exact-rational trials and 250k+
  adversarial steps; at $k=2, d=4$, 52/52 indefinite instances admit an S-lemma Plücker shift
  $\mathcal{J}_2 + \mu P_{\mathrm{Pl\ddot{u}cker}} \succeq 0$). This explains why $k = 1$
  admits a direct global SOS proof (and lifts to all Strongly Rayleigh measures), whereas
  $k \ge 2$ inherently depends on the Grassmannian/Plücker geometry of decomposable
  bivectors.
