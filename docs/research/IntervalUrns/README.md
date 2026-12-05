# Interval reports in generalized competing urns

Can learning a coarse count in several urns induce positive dependence between
increasing events in the remaining urns? This research draft proposes a proof for independently assigned balls with
arbitrary ball-specific laws, including product log-concave occupancy weights.
The two unconditional targets are open in the Lean catalog.
[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Chan, Question 7.1](https://arxiv.org/html/2509.06273v1#S7.SS1)

**Shortest Lean proof to date.** The theorem `interval_CNA_of_orientation_bounds` derives the frozen interval-report statement from Kahn–Neiman’s Lemma 8 alone. Write each urn count as a sum of threshold bits. On a slice with one urn’s count fixed, the other counts have fixed total. A Feder–Mihail pivot then lifts comparisons of individual tails to comparisons of arbitrary increasing tests on the other urns. Mixing exact slices and applying the pivot argument to disjoint groups gives negative association. The kernel checks the entire implication, including impossible conditioning events. Lean also proves the full unsaturated-vertex reduction in Lemma 8. The remaining graph case has equal combined bounds and a positive-degree vertex whose in- and outdegree are prescribed exactly. [Graph induction](OrientationBounds.lean) · [Double count over incident-edge relabelings](StarContraction.lean) [Threshold proof](CountThresholds.lean) · [Graph comparison used as input](https://arxiv.org/pdf/1001.0610#page=9)

## Catalog results

| Claim | Lean status |
| --- | --- |
| [Conditional negative association of interval reports](https://aviadr1.github.io/game-theory-lean/c/CompetingUrns/IntervalReportsCNA/) | Open. With unit occupancy weights this includes Chan’s Question 7.1. |
| [Negative association for tilted counts](https://aviadr1.github.io/game-theory-lean/c/CompetingUrns/TiltedCountNA/) | Open. This is the main sufficient condition proved in the manuscript. |
| [Tilted counts imply conditional association bounds for interval reports](https://aviadr1.github.io/game-theory-lean/c/CompetingUrns/IntervalReportsFromTiltedCounts/) | Proved. A fixed bin restricts a weight to an interval, and composing an increasing test with the report preserves its support. |
| [From graph orientations to urn assignments](https://aviadr1.github.io/game-theory-lean/c/CompetingUrns/OrientationComparison/) | Proved. A comparison on each endpoint graph lifts to the full paired assignment sum, including zero-probability destinations. |
| [Covariance from reverse minors](https://aviadr1.github.io/game-theory-lean/c/FiniteOrder/CovarianceFromMinors/) | Proved. The proof applies the [ordered-weight comparison](https://aviadr1.github.io/game-theory-lean/c/FiniteOrder/WeightedTest/) first within rows and then across rows. |

## What is checked

| Step | Evidence |
| --- | --- |
| Weighted comparison across two urns | The manuscript pairs assignments ball by ball, removes common destinations and applies Lemma 8 with exact degree bounds. Parallel edges and zero destination probabilities are allowed. [Kahn and Neiman, p. 9](https://arxiv.org/pdf/1001.0610#page=9) |
| Count masses at one urn | The symbol of the weight multiplier factors into bivariate Lorentzian polynomials, including singleton and truncated supports. [Brändén and Huh, Example 2.26 and Theorem 3.2](https://arxiv.org/abs/1902.03719) |
| From pair comparisons to association | All feasible slot pinnings preserve homogeneity on the remaining bits. Pairwise negative correlation on that conditioning-closed family suffices. [Borcea, Brändén and Liggett, Theorem 4.8](https://arxiv.org/pdf/0707.2340#page=24) |
| Machine verification | Lean pairs assignments with orientations, factors out their common weight and identifies the two counts with loop offsets plus degrees. It also checks the weighted extension of simultaneous degree bounds and the two-free-slot determinant. The companion imports the catalog proofs above. [Lean companion](Proof.lean) |

Lean now proves the reverse minor inequality for every pair of urns **assuming Kahn–Neiman’s orientation inequality**. The hypothesis counts orientations of the labeled nonloop graph satisfying integer in- and outdegree bounds. The proof subtracts common destinations, expands the centered product of each occupancy weight into nonnegative layers, and swaps the exact tested degrees. Zero weights and incompatible count totals are included. [Count-minor proof](CountMinors.lean)

There is an unconditional proof of the interval-report inequality for any number of balls when the observed bins determine all but at most two urn counts. In particular this covers every two-urn instance. Conservation of the total count forces any increase in one free count to come at the expense of the other. The proof allows arbitrary nonnegative assignment masses. [Two free counts](TwoFreeCounts.lean)

Lean also proves the homogeneous Feder–Mihail theorem, including zero-mass slices, and applies it to the actual urn law. Independent permutations fill exactly the required number of slots in each urn. After any pinning the remaining slots still have fixed total rank. The theorem `interval_CNA_of_slot_NC` has the frozen interval-report statement as its conclusion. Its hypothesis is pairwise negative correlation of free slots in every pinning for every admissible tilted urn law. [Homogeneous association](HomogeneousAssociation.lean) · [Slot construction and reduction](SlotLift.lean)

For any pattern of revealed slots, Lean identifies the assignment marginal as a positive constant times a new product of nonnegative log-concave count weights. Impossible patterns give zero mass. The proof uses a transposition of two free slots to obtain the exact sampling-without-replacement likelihood. [Pinning proof](SlotPinning.lean)

On the manuscript’s slot route, the remaining obligation is the pinned pair inequality. The threshold proof above bypasses it. End-to-end Lean verification and independent mathematical review remain open. The argument uses the product law of ball assignments. The broader question for arbitrary strongly Rayleigh measures remains open here.

The original proof notebook and exact enumeration include 35,589 same-urn and 61,491 cross-urn pair comparisons in two nonidentical examples. An additional seeded check exercised sparse rows, deterministic destinations and bins of width at least three. In 5,547 conditional event comparisons, 488 had both events nonconstant. All comparisons used integer arithmetic. [Original notebook and slot enumerator](https://github.com/aviadr1/open-math-agents/blob/2f0fe07e805215cea3c68dc234e79455337fbe61/research/strongly-rayleigh-sequential-truncation-monotonicity/CompetingUrnIntervals.md) · [Conditional-event check](check_intervals.py)

From this directory, compile the PDF with `tectonic paper.tex`. Run
`python3 check_intervals.py` to reproduce the conditional-event counts. From the
repository root, `python3 tools/mathlib/verify.py` builds and kernel-replays the
Lean companion using the optional Mathlib project. AI-assisted research draft.
