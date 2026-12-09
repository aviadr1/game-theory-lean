# Proof of Goldman's Conjecture for All $k$ Blocks and All Strongly Rayleigh Measures

This note summarizes the Lean 4 / Mathlib formalization in
`StronglyRayleighGoldmanAllK.lean` proving **Goldman's Conjecture for every
number of conditioning blocks $k \in \mathbb{N}$ and every Strongly Rayleigh
measure** $\mu$ on $\{0, 1\}^n$ (homogeneous or non-homogeneous, determinantal
or non-determinantal), across the full $k$-dimensional soft lower-cutoff cube
$\alpha \in [0, 1]^k$ with arbitrary background elements.
(Here $\alpha_i \in [0, 1]$ is the 2-level soft lower-cutoff weight assigning
weight $1$ when $|\omega \cap R_i| \ge 1$ and $\alpha_i$ when $|\omega \cap R_i| = 0$,
not an arbitrary log-concave / `PF₂` weight sequence on $|\omega \cap R_i|$.)

## Main Theorems

All theorems are in namespace `IntervalUrns.StronglyRayleighGoldmanAllK`,
kernel-verified with zero `sorry`, zero custom `axiom`, and zero
`native_decide` (axioms: `[propext, Classical.choice, Quot.sound]`):

- **`stronglyRayleigh_all_k_soft_lower_cutoff_rr2`**: For every $n, k \in \mathbb{N}$, every
  Strongly Rayleigh measure `μ : (Fin n → Bool) → ℝ` (`IsStronglyRayleigh n μ`),
  every distinct probe pair $e \neq f$, every $k$ pairwise-disjoint blocks
  $R_0, \dots, R_{k-1} \subseteq \mathrm{Fin}\, n \setminus \{e, f\}$, and every
  parameter vector $\alpha \in [0, 1]^k$, the $2 \times 2$ weighted table
  $$p_{b_e, b_f} := \sum_{\omega : \omega(e)=b_e,\, \omega(f)=b_f}
    \mu(\omega) \prod_{i=0}^{k-1} \mathbf{1}_{|\omega \cap R_i| \ge 1} + \alpha_i \mathbf{1}_{|\omega \cap R_i| = 0}$$
  is reverse-regular of order 2 ($\mathrm{RR}_2$):
  $$p_{00} \, p_{11} \le p_{10} \, p_{01}.$$
- **`stronglyRayleigh_goldman_conjecture_all_k`**: Specializing
  $\alpha_0 = \cdots = \alpha_{k-1} = 0$ gives pairwise negative correlation
  between $e$ and $f$ conditioned on the $k$ simultaneous non-Pólya–Schur
  lower-cutoff events $\bigwedge_{i=0}^{k-1} (|\omega \cap R_i| \ge 1)$, with
  arbitrary unconstrained background elements outside $\{e, f\} \cup \bigcup_i R_i$.
  By complementation ($\omega \mapsto \neg\omega$, which preserves the Strongly
  Rayleigh property), this is identically Goldman's Conjecture (Goldman 2020/2023,
  arXiv:2005.12824) for any $k$ upper-cutoff events $\bigwedge_{i=0}^{k-1} (R_i \not\subseteq \omega)$,
  and strictly generalizes it from determinantal point processes to all Strongly
  Rayleigh measures.

## Why the Induction Closes for All $k$

Prior partial results handled $k = 2$ for DPPs (`DetGoldmanTwoBlocks.lean`),
$k = 2$ for all Strongly Rayleigh measures (`StronglyRayleighGoldmanTwoBlocks.lean`,
PR #217), $k = 3$ for DPPs (`DetGoldmanThreeBlocksAllDeg.lean`, PR #223), and
$k = 3$ for all Strongly Rayleigh measures (`StronglyRayleighGoldmanThreeBlocks.lean`,
PR #224).

The obstacle to iterating past $k = 2$ or $k = 3$ naively is that specializing
the probe pair $(z_e, z_f) \mapsto (t, t)$ at a negative real $t < 0$ preserves
real stability (zero-Hurwitz specialization), but destroys nonnegativity of the
coefficients: the next-level diagonal quadratic $Q_S(s)$ becomes concave
($p_{11} < 0$) and its off-diagonal entries $p_{10}, p_{01}$ can have opposite
signs ($p_{10} p_{01} < 0$), breaking standard positive external-field scaling
$(z_e, z_f) \mapsto (\lambda z_e, \lambda^{-1} z_f)$.

`StronglyRayleighGoldmanAllK.lean` resolves all three obstacles simultaneously
in a single strong induction (`all_k_sr_induction`) over **sign-indefinite
multiaffine real-stable polynomials** (`IsRealStableMA μ`):

1. **Inverted diagonal quadratic (`altQStar`)**:
   Instead of $Q_S(t) = p_{00} + (p_{10} + p_{01}) t + p_{11} t^2$ (whose
   leading coefficient $p_{11}$ can be negative), work with the inverted
   quadratic
   $$Q_S^*(u) := p_{11} + (p_{10} + p_{01}) u + p_{00} u^2 = u^2 Q_S(1/u).$$
   Its leading coefficient is $p_{00} > 0$ (always strictly positive under the
   inductive positivity condition `PosCond`), and its **larger root**
   $u_2^{(I)}(S) = \frac{-b + \sqrt{b^2 - 4 a d}}{2 a}$ moves monotonically
   **right** under background insertion ($u_2^{(I)}(B) \le u_2^{(I)}(B \cup \{v\})$)
   and dominates every sub-level root ($u_2^{(J)}(S) \le u_2^{(I)}(B)$ for all
   $J \subseteq I$ and $B \subseteq S \subseteq B \cup (I \setminus J).\mathrm{biUnion}\, R$).

2. **Origin-fixing Möbius shear (`shearMA`)**:
   The coordinate-wise Möbius transform $z_e \mapsto \frac{z_e}{1 + \alpha z_e}$
   preserves `IsRealStableMA` for every $\alpha \in \mathbb{R}$ (via
   `im_mobius_pos` from `MobiusRayleighContraction.lean`, PR #188), leaves
   $P(z[e \mapsto 0])$ identically unchanged (hence preserves `PosCond`
   verbatim), leaves $p_{00} p_{11} - p_{10} p_{01}$ identically invariant, and
   shifts $p_{10} \mapsto p_{10} + \alpha p_{00}$. Setting
   $\alpha = (p_{01} - p_{10}) / p_{00}$ forces $\tilde{p}_{10} = \tilde{p}_{01}$
   with **no sign assumptions** on $p_{10}, p_{01}, p_{11}$, lifting the
   discriminant bound $4 \tilde{p}_{00} \tilde{p}_{11} \le (\tilde{p}_{10} + \tilde{p}_{01})^2$
   directly to $p_{00} p_{11} \le p_{10} p_{01}$ at every level $m$.

3. **Self-reproducing `PosCond` under diagonal specialization (`spec2DiagMA`)**:
   At level $m + 1$ with $I = \mathrm{insert}\, a\, I'$, to prove
   $u_2^{(I)}(B) \le u_2^{(I)}(\mathrm{insert}\, v\, B)$:
   - If $u_2^{(I)}(B) \le u_2^{(I')}(\mathrm{insert}\, v\, B \cup R_a)$, the
     bound follows immediately from the level-$(m+1)$ dominance bound on
     $\mathrm{insert}\, v\, B$.
   - Otherwise, for every $u > u_* := u_2^{(I)}(B)$ ($u \neq 0$), the
     diagonally specialized polynomial `spec2DiagMA μ e f u` (evaluating
     $(z_e, z_f) \mapsto (u^{-1}, u^{-1})$ and multiplying by $u^2$) is
     `IsRealStableMA` and satisfies `PosCond` on $I'$ for every intermediate
     $B \cup D'$ ($D' \subseteq R_a$). Telescoping level-$m$ $\mathrm{RR}_2$
     over $j \in R_a$ and taking $u \to u_*^+$ yields
     $Q_I^*(\mathrm{insert}\, v\, B; u_*) \le 0$, hence
     $u_* \le u_2^{(I)}(\mathrm{insert}\, v\, B)$.

4. **Strict-positivity regularization (`srShiftList`, `srShearList`)**:
   For any `IsStronglyRayleigh n μ` ($\mu \ge 0$, $\mu \not\equiv 0$) and
   $\varepsilon \in (0, 1)$, applying `shift1MA` ($z_i \mapsto z_i + \varepsilon$)
   followed by `shearMA` ($z_i \mapsto z_i / (1 + \varepsilon z_i)$) across all
   coordinates $i \in \mathrm{Fin}\, n$ yields a strictly positive real-stable
   measure $\mu_\varepsilon > 0$ converging continuously to $\mu$ as
   $\varepsilon \to 0^+$. Applying `all_k_sr_induction k` to
   $(\mu_\varepsilon, \alpha_\varepsilon)$ with
   $\alpha_\varepsilon = (1 - \varepsilon)\alpha + \varepsilon/2 \in (0, 1)^k$
   and taking $\varepsilon \to 0^+$ proves `stronglyRayleigh_all_k_soft_lower_cutoff_rr2`.

## Verification

- Built with `cd tools/mathlib && lake build +research.IntervalUrns.StronglyRayleighGoldmanAllK` (4709 jobs, exit code 0).
- `#print axioms` on `all_k_sr_induction`, `stronglyRayleigh_all_k_soft_lower_cutoff_rr2`, and
  `stronglyRayleigh_goldman_conjecture_all_k` reports only
  `[propext, Classical.choice, Quot.sound]`.
- Zero occurrences of `sorry`, `axiom`, `native_decide`, or `skipKernelTC`.
