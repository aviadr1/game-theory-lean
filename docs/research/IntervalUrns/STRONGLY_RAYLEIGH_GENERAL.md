# General (Non-Homogeneous) Strongly Rayleigh Measures via BBL Symmetric Homogenization

## Summary

[StronglyRayleighGeneral.lean](StronglyRayleighGeneral.lean) proves **Borcea–Brändén–Liggett Theorem 4.2 (Symmetric Homogenization)** from first principles and lifts the repository's homogeneous Strongly Rayleigh results (`IsHomogeneousSR`) to **all general (non-homogeneous) Strongly Rayleigh measures** (`IsStronglyRayleigh N μ` on `{0, 1}^N`).

## Proof Architecture (Zero Complex Analysis / Zero Rouché–Hurwitz)

1. **Part 1 — Single-Variable Homogenization (`homogPoly_ne_zero_uhp`, BBL Proposition 4.1)**:
   - Let $d = \max\{|\omega| : \mu(\omega) > 0\} \le N$ and $F_d(z, y) = \sum_\omega \mu(\omega) z^\omega y^{d - |\omega|}$.
   - $F_d$ is hyperbolic in direction $e = (1, \dots, 1, 0)$ (direct for $a_0 \ne 0$; at $a_0 = 0$ by letting $a_0' = 1/(n+1) \to 0^+$) and strictly positive on $\mathbb{R}_{>0}^N \times \mathbb{R}_{\ge 0}$, so for every $b \in \mathbb{R}_{>0}^{N+1}$ all roots of $t \mapsto F_d(b + t e)$ are strictly negative.
   - **Gårding Hyperbolicity Transfer** along $P_\alpha(s) = F_d(\alpha a + i\varepsilon e + s b, \alpha a_0 + s b_0)$ ($\alpha \in [0, 1]$):
     - At $\alpha = 0$, all $d$ roots lie in the open lower half-plane $\mathbb{H}^-$.
     - For every $\alpha \in [0, 1]$, $P_\alpha$ has constant leading coefficient $F_d(b, b_0) \ne 0$ and no real roots (by hyperbolicity w.r.t. $e$).
     - Both closedness and openness of $U = \{\alpha \in [0, 1] : \text{all roots of } P_\alpha \text{ lie in } \mathbb{H}^-\}$ follow directly from **Cauchy's root bound** (`cauchy_root_bound`) and **Bolzano–Weierstrass on closed balls** (`root_limit_im_nonpos`, `root_limit_exists_im_nonneg`), using only the Fundamental Theorem of Algebra (`IsAlgClosed.splits`).
     - By `isPreconnected_Icc`, $1 \in U$; letting $\varepsilon = 1/(n+1) \to 0^+$ yields $F_d(z, y) \ne 0$ on $\mathbb{H}^{N+1}$, and multiplying by $y^{N - d} \ne 0$ gives $F_N(z, y) \ne 0$ on $\mathbb{H}^{N+1}$.

2. **Part 2 — Grace–Walsh–Szegő Polarization on $\mathbb{H}$ (`grace_walsh_szego_uhp`)**:
   - Proved in 15 lines of pure algebra via the closed-disk identity (`disk_im_ge_iff`):
     $$h \le \operatorname{Im} z \iff \left\|z^{-1} + \frac{i}{2h}\right\| \le \frac{1}{2h}.$$
   - Walsh's one-step derivative operator $q(y) = (N + 1) p(y) + (w - y) p'(y)$ (`walsh_one_step`) preserves nonvanishing on $\mathbb{H}$ because the average of $u_j = (y - r_j)^{-1}$ and $0$ remains inside the closed convex disk $D(-i/(2\operatorname{Im} y), 1/(2\operatorname{Im} y))$.
   - Induction on $N$ yields `polarize N p w ≠ 0` on $\mathbb{H}^N$.

3. **Part 3 — BBL Theorem 4.2 (`symHomog_isHomogeneousSR`)**:
   - For every `IsStronglyRayleigh N μ`, its symmetric homogenization
     $$\mathrm{symHomog}\ \mu\ T = \frac{\mu(\mathrm{boolOfFinset}(\mathrm{leftProj}\ T))}{\binom{N}{N - |\mathrm{leftProj}\ T|}}$$
     on $\mathrm{Fin}\ (N + N)$ satisfies `IsHomogeneousSR N (symHomog μ)`.

4. **Part 4 — Lifts to All General Non-Homogeneous Strongly Rayleigh Measures** (via the universal marginalization identity `sum_symHomog_left`):
   - **`generalSR_pf2_full_NA`**: Arbitrary $\mathrm{PF}_2$ weight on any block $R \subseteq \mathrm{Fin}\ N$ implies full negative association on $\mathrm{Fin}\ N \setminus R$.
   - **`generalSR_interval_full_NA`**: Arbitrary interval report $L \le |S \cap R| \le U$ implies full negative association on $\mathrm{Fin}\ N \setminus R$.
   - **`generalSR_unconditional_NA` (BBL Theorem 4.9)**: Every general Strongly Rayleigh measure on $\{0, 1\}^N$ is negatively associated.
   - **`generalSR_slice_isHomogeneousSR` (BBL Corollary 4.18)**: Conditioning any general Strongly Rayleigh measure on a single cardinality $|S| = k$ (with positive mass) yields `IsHomogeneousSR k`.
   - **`generalSR_2block_pf2RR2` / `generalSR_2block_intervalRR2`**: For every $2$-block partition $(B_0, B_1)$ of $\mathrm{Fin}\ N$, the $3$-coordinate count law $(|S \cap B_0|, |S \cap B_1|, N - |S|)$ on $\mathrm{validCounts}\ N\ 3$ is `PF2RR2 N 3` (and hence `IntervalRR2 N 3`), plugging directly into `negCovCounts_of_pf2RR2` / `negCovCounts_of_intervalRR2` from [IntervalRR2.lean](IntervalRR2.lean).

## Verification

- `lake build +research.IntervalUrns.StronglyRayleighGeneral` succeeds with **0 errors and 0 warnings**.
- `#print axioms` confirms all 9 exported theorems depend only on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero custom axioms, zero `native_decide`).
