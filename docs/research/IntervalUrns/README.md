# Interval reports in generalized competing urns

After independent balls choose urns with ball-specific probabilities, observing interval reports in some urns preserves negative association of the reports. Increasing tests on disjoint sets of urns have nonpositive conditional covariance. The Lean proof also allows arbitrary products of nonnegative log-concave occupancy weights with interval support. [Unconditional theorems](IntervalTheorem.lean) · [Frozen statement](../../../tools/mathlib/MathlibProblems/CompetingUrns/IntervalReportsCNA.lean)

Setting the weights to one gives Chan’s Question 7.1, including threshold reports and bins of any width. The theorem `chan_interval_reports` writes the conditioning event and the product of the ball-specific weights explicitly. The cross-multiplied inequality also holds at zero event mass. [Chan, Section 7.1](https://arxiv.org/html/2509.06273v1#S7.SS1) · [Paper](paper.pdf) · [LaTeX source](paper.tex)

## Catalog results

| Claim | Lean status |
| --- | --- |
| [Conditional negative association of interval reports](https://aviadr1.github.io/game-theory-lean/c/CompetingUrns/IntervalReportsCNA/) | Proved in Lean. Unit occupancy weights give Chan’s Question 7.1. |
| [Negative association for tilted counts](https://aviadr1.github.io/game-theory-lean/c/CompetingUrns/TiltedCountNA/) | Proved in Lean for every admissible tilt. |
| [Tilted counts imply conditional association bounds for interval reports](https://aviadr1.github.io/game-theory-lean/c/CompetingUrns/IntervalReportsFromTiltedCounts/) | Proved. A fixed bin restricts a weight to an interval, and composing an increasing test with the report preserves its support. |
| [From graph orientations to urn assignments](https://aviadr1.github.io/game-theory-lean/c/CompetingUrns/OrientationComparison/) | Proved. A comparison on each endpoint graph lifts to the full paired assignment sum, including zero-probability destinations. |
| [Covariance from reverse minors](https://aviadr1.github.io/game-theory-lean/c/FiniteOrder/CovarianceFromMinors/) | Proved. The proof applies the [ordered-weight comparison](https://aviadr1.github.io/game-theory-lean/c/FiniteOrder/WeightedTest/) first within rows and then across rows. |

## How the kernel proof works

1. **Compare orientations.** Kahn–Neiman’s Lemma 8 compares simultaneous in- and outdegree requirements on a labeled multigraph. Splitting a slack degree interval reduces to an exact degree at a vertex. There the proof averages over permutations of incident edges, splices pairs through the vertex, and applies induction on the number of edges. Parallel edges, loops and impossible bounds are included. [Graph induction](GraphInduction.lean) · [Splicing identity](SplicedGraph.lean) · [Original Lemma 8](https://arxiv.org/pdf/1001.0610#page=9)
2. **Compare two urns.** Pair two copies of each assignment and group them by the unordered destinations of each ball. Expanding centered log-concave weights into nonnegative layers lets the orientation inequality compare opposite corners of the two-count table. The comparison survives every further threshold restriction. [Count minors](CountMinors.lean)
3. **Pass from pairs to all disjoint tests.** Write each urn count as a sum of deterministic threshold bits. Fixing an exact count in one urn fixes the total count in the others. A Feder–Mihail pivot induction compares increasing tests on these other urns between exact slices. Mixing the slices and applying a second pivot induction to disjoint groups of urns proves negative association. Conditioning on a report restricts its occupancy weight to an interval. [Threshold argument](CountThresholds.lean) · [Grouped pivot theorem](HomogeneousAssociation.lean) · [Final theorems](IntervalTheorem.lean)

The manuscript’s second argument using uniformly shuffled slots is also completely kernel-checked end-to-end (`tilted_count_NA_via_slots`, `interval_report_CNA_via_slots`): an elementary Mathlib proof of Brändén–Huh’s Lorentzian ultra-log-concavity (`tilted_marginal_ulc`, proved via symmetric multilinear forms, Gauss–Lucas real stability, diagonal Hessian tilting, a clopen homotopy on `[0, 1]`, and a geometric-tail + Gaussian strictifier limit) supplies same-urn pairwise slot negative correlation, while Kahn–Neiman’s orientation bound supplies cross-urn pairs, feeding directly into `SlotLift.count_NA_of_slot_NC` and `SlotLift.interval_CNA_of_slot_NC`. The broader question for arbitrary strongly Rayleigh measures remains open here. [Lorentzian ULC](LorentzianULC.lean) · [Shuffled-slots proof](SlotProof.lean) · [Shuffled slots](SlotLift.lean) · [Slot pinning](SlotPinning.lean) · [Two free counts](TwoFreeCounts.lean)

The original proof notebook and exact enumeration include 35,589 same-urn and 61,491 cross-urn pair comparisons in two nonidentical examples. An additional seeded check exercised sparse rows, deterministic destinations and bins of width at least three. In 5,547 conditional event comparisons, 488 had both events nonconstant. All comparisons used integer arithmetic. [Original notebook and slot enumerator](https://github.com/aviadr1/open-math-agents/blob/2f0fe07e805215cea3c68dc234e79455337fbe61/research/strongly-rayleigh-sequential-truncation-monotonicity/CompetingUrnIntervals.md) · [Conditional-event check](check_intervals.py)

From this directory, compile the PDF with `tectonic paper.tex`. Run
`python3 check_intervals.py` to reproduce the conditional-event counts. From the
repository root, `python3 tools/mathlib/verify.py` builds and kernel-replays the
Lean companion using the optional Mathlib project. AI-assisted research draft.
