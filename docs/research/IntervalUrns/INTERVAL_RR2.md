# `IntervalRR2` and `PF2RR2`: A Single-Law Interface for Interval-Report Negative Association

## Motivation & Naming Discipline

In the interval-report negative association program, `count_law_NA_of_rr2` (the Feder–Mihail / Joag-Dev–Proschan meta-theorem) is already called across eight files, yet every strongly Rayleigh file since PR #189 restated the two-block minor inequality inline with ad-hoc parameters.

Following the **Rule of Three** for naming (no new predicate without $\ge 2$ proved instances, $\ge 1$ closure lemma, and $\ge 1$ theorem consuming it, using standard literature terminology wherever it exists), [IntervalRR2.lean](IntervalRR2.lean) introduces two single-law predicates on a count law $\nu : \mathrm{Counts}\ n \to \mathbb{R}$ supported on $\mathrm{validCounts}\ d\ n$:

1. **`IntervalRR2 d n ν`**: $\nu \ge 0$ on $\mathrm{validCounts}\ d\ n$, and for every box of intervals $L_r \le x_r \le U_r$ ($r \in \mathrm{Fin}\ n$) and every pair $u \ne v$, the $(u, v)$ marginal table of the box-restricted law satisfies $\mathrm{RR}_2$.
2. **`PF2RR2 d n ν`**: $\nu \ge 0$ on $\mathrm{validCounts}\ d\ n$, and for every tuple of coordinatewise $\mathrm{PF}_2$ (log-concave, nonnegative, no internal zeros) weights $w_r : \mathbb{N} \to \mathbb{R}$ and every $u \ne v$, the $(u, v)$ marginal table of the $w$-tilted law satisfies $\mathrm{RR}_2$. This is the discrete analogue of **Karlin–Rinott strongly $\mathrm{MRR}_2$** under coordinatewise $\mathrm{PF}_2$ tilts.

Every `PF2RR2` law is `IntervalRR2` (`PF2RR2.toIntervalRR2`).

## One-Line Consumer (Full Negative Association)

Both predicates plug directly into the existing `count_law_NA_of_rr2` meta-theorem:

- **`negCovCounts_of_intervalRR2`**: `IntervalRR2 d n ν` $\implies$ full negative association (`negCovCounts`) for every box restriction of $\nu$ (zero extra hypotheses; closure under threshold pinning is automatic from `IntervalRR2.restrict`).
- **`negCovCounts_of_pf2RR2`**: `PF2RR2 d n ν` $\implies$ full negative association (`negCovCounts`) for every coordinatewise $\mathrm{PF}_2$ tilt of $\nu$.

## Closure Operations (Including Generative Product Closure)

| Operation | Theorem | Class |
|---|---|---|
| Box restriction $L_r \le x_r \le U_r$ | `IntervalRR2.restrict` | `IntervalRR2` |
| Coordinatewise $\mathrm{PF}_2$ tilting | `PF2RR2.tilt` | `PF2RR2` |
| External fields $\prod_r \lambda_r^{x_r}$ ($\lambda_r \ge 0$) | `PF2RR2.externalField` | `PF2RR2` |
| Nonnegative scalar multiplication | `IntervalRR2.smul`, `PF2RR2.smul` | Both |
| Coordinate permutation (`Equiv.Perm`) | `IntervalRR2.reindex`, `PF2RR2.reindex` | Both |
| **Independent disjoint product** (`prodCountLaw`) | **`PF2RR2.prod`** | `PF2RR2` |

`PF2RR2.prod` is a genuine **generative** closure operation: given independent count laws $\nu_1$ on $\mathrm{validCounts}\ d_1\ n_1$ and $\nu_2$ on $\mathrm{validCounts}\ d_2\ n_2$, their disjoint product $\nu_1 \otimes \nu_2$ on $\mathrm{validCounts}\ (d_1 + d_2)\ (n_1 + n_2)$ is `PF2RR2`. Proof: within-block pairs $(u, v)$ factor out the nonnegative partition function $Z_2$ or $Z_1$ of the other block (preserving $\mathrm{RR}_2$ by `rr2_mul_row_col`), while cross-block pairs yield a rank-$1$ outer product $a_i b_j$ whose $2 \times 2$ minors vanish identically.

## Proved Instances Wired in [IntervalRR2.lean](IntervalRR2.lean)

1. **`deg1_pf2RR2`**: Every nonnegative degree-$1$ count law on $\mathrm{validCounts}\ 1\ n$ is `PF2RR2` (and hence `IntervalRR2`).
2. **`tensor_pf2RR2_of_ladder`** / **`srBlockLaw_pf2RR2_of_tensor`**: Generic adapter wiring any proved `PF2TiltRR2 d n (n - 2)` theorem into `PF2RR2` for `srBlockLaw`.
3. **`srBlockLaw_3block_pf2RR2` / `srBlockLaw_3block_intervalRR2`**: Every $3$-block partition of any homogeneous Strongly Rayleigh measure of arbitrary degree $d$ (via PR #203).
4. **`srBlockLaw_deg2_pf2RR2` / `srBlockLaw_deg2_intervalRR2`**: Every $n$-block partition of any degree-$2$ homogeneous Strongly Rayleigh measure (via PR #207).
5. **`srBlockLaw_deg3_4block_intervalRR2`**: Every $4$-block partition of any degree-$3$ homogeneous Strongly Rayleigh measure (via PR #207).

Together with `PF2RR2.prod`, these immediately generate arbitrary independent disjoint products of $3$-block SR laws, degree-$2$ SR laws, and degree-$1$ laws in `PF2RR2` (and hence full NA via `negCovCounts_of_pf2RR2`).

## The Remaining Open Problem in One Sentence

With `IntervalRR2` in place, the general homogeneous Strongly Rayleigh interval-report conjecture states simply:

> For every homogeneous Strongly Rayleigh measure $\mu$ of degree $d$ on $\mathrm{Fin}\ N$ and every block assignment $\mathrm{block} : \mathrm{Fin}\ N \to \mathrm{Fin}\ n$, is `srBlockLaw d μ ∅ 1 block` in `IntervalRR2 d n` (or `PF2RR2 d n`)?

Because `IntervalRR2` does not mention stable polynomials, it also separates the property from the mechanism that produces it. As a first empirical probe of where the truth stops, we tested the uniform basis measure of the **Fano matroid $F_7$** ($N = 7$, $d = 3$, which is **Rayleigh** by Choe–Wagner 2006 and **Lorentzian** by Brändén–Huh 2020, but **not Strongly Rayleigh**) across 2,000 random external-field + $\mathrm{PF}_2$-tilt trials on $3$- and $4$-block partitions and observed **0 violations** of `PF2RR2`. Whether `IntervalRR2` / `PF2RR2` holds for all homogeneous Lorentzian measures—or fails for non-Lorentzian Rayleigh measures—remains an open experimental and theoretical question.

## Verification

- `lake build +research.IntervalUrns.IntervalRR2` succeeds with **0 errors and 0 warnings**.
- `#print axioms` confirms all exported theorems depend only on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero custom axioms, zero `native_decide`).
