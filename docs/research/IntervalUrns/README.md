# Interval reports in generalized competing urns

[Read the paper (PDF)](paper.pdf) · [Read the exact Lean statement](IntervalTheorem.lean#L64-L73)

Each ball independently chooses an urn according to its own distribution. Each urn reports which interval contains its count. The main theorem proves that after fixing any positive-probability collection of reports, increasing functions of the reports on disjoint sets of urns have nonpositive conditional covariance. It covers thresholds, bins of any width, and zero destination probabilities. The theorem also allows a product of nonnegative log-concave weights on the underlying counts, each with interval support. Setting every weight to one gives [Chan’s Question 7.1](https://arxiv.org/html/2509.06273v1#S7.SS1).

## The paper

The paper is a draft prepared by Aviad Rozenhek. Lead authors may be invited to join it; none has reviewed or approved it. It writes out every step of both proofs below, so that the argument can be checked without the Lean code. Its appendix maps each numbered statement to its Lean declaration. It is not approved for posting. [PDF](paper.pdf) · [LaTeX source](paper.tex)

| Paper section | Content |
| --- | --- |
| 2–3 | Unnormalized measures, log-concave weights, and the reduction from conditioning on intervals to reweighting the counts. |
| 4 | The comparison of opposite corners of the joint count table of two urns, from Kahn–Neiman’s orientation inequality. |
| 5 | The Feder–Mihail pivot argument, in a form that compares two measures and a form for blocks of bits. |
| 6 | First proof, with threshold indicators. It works for any class of measures that is closed under interval restrictions and satisfies the two-urn comparison. It also shows that the other urns are stochastically decreasing in one urn’s exact count. |
| 7 | Second proof, with shuffled slots, and ultra-log-concavity of each urn’s marginal. |
| 8 | Bins with capacities: concentration of Lipschitz functions of the loads, the effect of changing a capacity, and rounding with maximum entropy. |
| 9 | The balls in one bin: their indicators are conditionally negatively associated for every log-concave weight, and the set of balls grows stochastically with the load. |
| 10 | Two examples, a proof that the log-concavity condition on the weights cannot be weakened, and an application to the rows and columns of weighted contingency tables with fixed margins. |
| 11 | The relation to strongly Rayleigh and Lorentzian measures, and open problems. |
| Appendix A | The formalization: what the Lean statements say, and a table from each numbered statement to its declaration. |

## Reading the Lean statement

In `IntervalUrns.chan_interval_reports`, choose the rows of `p` to be the balls’ probability distributions and `bins j` to be urn `j`’s interval index. The condition on `C` selects assignments whose reports agree with the observations `v`. The hypotheses `localTest I f` and `localTest J g` say that the tests are increasing and depend only on their indicated urns. Let $Z$ be the sum of the selected assignment weights. For $Z>0$, dividing the inequality `negCov` by $Z^2$ gives the usual conditional covariance inequality. [Definitions of the assignment weights, local tests and covariance](../../../tools/mathlib/MathlibProblems/CompetingUrns/TiltedCountNA.lean#L15-L28)

## Two proofs of the main theorem

Both proofs pair independent assignments and group them by the unordered pair of destinations of each ball. In each group, Kahn–Neiman’s orientation inequality compares opposite corners of the joint count table for two distinct urns. The formalization proves the orientation inequality by edge splicing and induction. [Count comparison](CountMinors.lean) · [Graph induction](GraphInduction.lean) · [Splicing identity](SplicedGraph.lean) · [Kahn–Neiman, Lemma 8](https://arxiv.org/pdf/1001.0610#page=9)

1. **Shuffled slots** (the paper’s second proof, Section 7). Represent an urn of count $k$ by a uniformly chosen $k$-subset of its slots. The count comparison controls slots in distinct urns. Ultra-log-concavity of a single urn’s marginal controls pairs in the same urn. These inequalities survive slot conditioning, so the homogeneous Feder–Mihail criterion gives negative association of the slots and hence of their disjoint block sums. Lean finishes this route with `IntervalUrns.interval_report_CNA_via_slots`. [Marginal ultra-log-concavity](LorentzianULC.lean) · [Slot conditioning](SlotPinning.lean) · [From slots to counts](SlotLift.lean) · [Final proof](SlotProof.lean#L1038-L1083)
2. **Deterministic thresholds** (the paper’s first proof, Sections 5–6). Write each count as the sum of its threshold indicators. Fixing an exact count in one urn fixes the total in the other urns. A Feder–Mihail pivot induction compares increasing tests on those other urns across exact-count slices. A second induction applies the comparison to tests on disjoint groups of urns. This route proves `IntervalUrns.interval_report_CNA` without Lorentzian polynomials. [Threshold comparison](CountThresholds.lean) · [Grouped induction](HomogeneousAssociation.lean#L301) · [Final proof](IntervalTheorem.lean#L55-L76)

Both routes use independence of the balls. Extending the result to general strongly Rayleigh laws remains a separate research question.

## Catalog results

| Claim | Lean status |
| --- | --- |
| [Conditional negative association of interval reports](https://aviadr1.github.io/game-theory-lean/c/CompetingUrns/IntervalReportsCNA/) | Proved in Lean. Unit occupancy weights give Chan’s Question 7.1. |
| [Negative association for tilted counts](https://aviadr1.github.io/game-theory-lean/c/CompetingUrns/TiltedCountNA/) | Proved in Lean for every admissible tilt. |
| [Tilted counts imply conditional association bounds for interval reports](https://aviadr1.github.io/game-theory-lean/c/CompetingUrns/IntervalReportsFromTiltedCounts/) | Proved. A fixed bin restricts a weight to an interval, and composing an increasing test with the report preserves its support. |
| [From graph orientations to urn assignments](https://aviadr1.github.io/game-theory-lean/c/CompetingUrns/OrientationComparison/) | Proved. A comparison on each endpoint graph lifts to the full paired assignment sum, including zero-probability destinations. |
| [Covariance from reverse minors](https://aviadr1.github.io/game-theory-lean/c/FiniteOrder/CovarianceFromMinors/) | Proved. The proof applies the [ordered-weight comparison](https://aviadr1.github.io/game-theory-lean/c/FiniteOrder/WeightedTest/) first within rows and then across rows. |

## Reproducing the proof

From the repository root, run `python3 tools/mathlib/verify.py` to build the optional Mathlib project, replay its declarations in the Lean kernel, and audit their axioms. From this directory, run `tectonic paper.tex` to rebuild the PDF. Run `python3 check_paper.py` to test every numbered statement of the paper on small random models in exact arithmetic, including Kahn–Neiman’s inequality on random multigraphs the examples and counterexamples in Section 10, and the product form for identical balls with the nonidentical example in Section 11.3. It takes a few seconds. Run `python3 check_capacities.py` to test the statements on capacities, concentration and rounding and on the balls in one bin (Sections 1.3, 8 and 9) in the same way, except the existence of the maximum entropy law. Run `python3 check_intervals.py` to reproduce the conditional-event counts below. The manuscript and formalization used AI assistance. [LaTeX source](paper.tex) · [Statement checks](check_paper.py)

The original proof notebook and exact enumeration include 35,589 same-urn and 61,491 cross-urn pair comparisons in two nonidentical examples. An additional seeded check exercised sparse rows, deterministic destinations and bins of width at least three. In 5,547 conditional event comparisons, 488 had both events nonconstant. All comparisons used integer arithmetic. [Original notebook and slot enumerator](https://github.com/aviadr1/open-math-agents/blob/2f0fe07e805215cea3c68dc234e79455337fbe61/research/strongly-rayleigh-sequential-truncation-monotonicity/CompetingUrnIntervals.md) · [Conditional-event check](check_intervals.py)
