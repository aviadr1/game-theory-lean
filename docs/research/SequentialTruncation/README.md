# Sequential truncation of strongly Rayleigh block sums

The answer to [Left to Solve proposal 194765](https://github.com/lefttosolve2/open-math-agents/pull/194765)
is yes. The proof is complete in Lean.

## What it says

Put 0/1 marks on `m + 1` blocks of `h` sites each, with a strongly Rayleigh law. Let `X_j` be the number
of marks in block `j`. Condition on `X_1 ≤ τ_1, …, X_r ≤ τ_r`. Take another block `i`, and an increasing
function `f` of the counts of all the remaining blocks. Then the conditional expectation of `f` given
`X_i = c` does not increase when `c` increases, as long as both levels have positive probability.

The theorem is `StronglyRayleighSequentialTruncation.main_full` in [`MainTheorem.lean`](MainTheorem.lean).
It covers all `m ≥ 2`, `h ≥ 2`, `1 ≤ r ≤ m - 1`, all caps and all pairs of levels, with no added hypothesis. Its
definitions and its type are word for word those of the
[statement file](../../lefttosolve/statements/strongly-rayleigh-sequential-truncation-monotonicity.lean).

## What was known

The key step also follows from Fang and Ma, [arXiv:2604.27755](https://arxiv.org/abs/2604.27755), Theorem 7.2 and
Example 13.4. With the reduction in
[TwoIndicatorReduction.md](https://github.com/aviadr1/open-math-agents/blob/853e2d11745658f3ee821bf37ba67f3b4df78060/research/strongly-rayleigh-sequential-truncation-monotonicity/TwoIndicatorReduction.md)
this gives the full statement on paper. We give a different, direct proof of the key step and a complete Lean
proof. We have not found the full statement stated in the literature.

The reduction to two sites is from the proposer's research notebook, dated 5 December 2026 and written with AI assistance.
The mathematics behind the proof is due to Borcea, Brändén and Liggett (strongly Rayleigh measures), Feder and
Mihail (negative association by induction), Goldman (the case of forbidden full blocks), and Grace, Walsh and Szegő
(symmetrisation).

## How the proof goes

Call a multiaffine polynomial with positive coefficients *good* if, at every real point where one of its
partial derivatives is positive and all further ones are nonnegative, all of those are positive. Real
stable polynomials are good, and goodness gives the Rayleigh inequality at such points.

1. **Key step.** If a good polynomial is symmetric in a block, keeping only the terms with at most `τ`
   marks in that block leaves a good polynomial. Real stability itself can be lost here. The paper proof is in
   [`proof.md`](proof.md); in Lean it is `Trunc.Cone.Good.cap`.
2. **Any number of caps.** The key step needs only goodness, so the blocks can be cut one after another.
3. **Two counts.** This gives the 2 × 2 inequalities for the counts of two blocks under any caps. Laws
   without full support follow by a limit.
4. **Negative association.** Conditioning on sites and on counts is added, two sites of one capped block are
   handled by log-concavity, and Feder–Mihail induction gives all increasing functions.
5. **The statement.** The last file translates to the definitions of the proposal and goes from
   neighbouring levels to any two levels.

## Files

| Files | Content |
| --- | --- |
| `WindowTables`, `ExclusionTables`, `WindowAssociation` | counts restricted to short intervals, and full blocks excluded |
| `Symmetrization`, `ProbeAssociation` | symmetrising blocks; joint negative association |
| `ProblemStatement`, `ChargedLevels` | the definitions of the proposal; caps in `{0, 1, h - 1, h}` |
| `ConeProperty`, `SignChanges`, `StableCone` | good polynomials; one cap on a stable polynomial |
| `OneCapTables`, `OneCapWindows`, `OneCapAssociation`, `OneCapStatement` | one arbitrary cap |
| `CapStep`, `ManyCapTables`, `ManyCapAssociation`, `MainTheorem` | the key step, any caps, the full theorem |

The proof uses the theorems of [`../IntervalUrns`](../IntervalUrns).

## Check

```bash
cd tools/mathlib && lake build +research.SequentialTruncation.MainTheorem
python3 docs/research/SequentialTruncation/check_statement.py   # from the repository root
```

The second command compares the definitions and the theorem with the statement file as text. The theorem
depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

The Lean files and this note were written by AI agents (Claude). No mathematician has refereed the paper proof.
