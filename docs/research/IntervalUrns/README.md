# Interval reports in generalized competing urns

Can learning a coarse count in several urns induce positive dependence between
increasing events in the remaining urns? This manuscript gives a negative
answer for independently assigned balls with arbitrary ball-specific laws.
The proof also permits a product of log-concave occupancy weights.
[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Chan, Question 7.1](https://arxiv.org/html/2509.06273v1#S7.SS1)

## What is checked

| Step | Evidence |
| --- | --- |
| Weighted comparison across two urns | The manuscript pairs assignments ball by ball, removes common destinations and applies Lemma 8 with exact degree bounds. Parallel edges and zero destination probabilities are allowed. [Kahn and Neiman, p. 9](https://arxiv.org/pdf/1001.0610#page=9) |
| Count masses at one urn | The symbol of the weight multiplier factors into bivariate Lorentzian polynomials, including singleton and truncated supports. [Brändén and Huh, Example 2.26 and Theorem 3.2](https://arxiv.org/abs/1902.03719) |
| From pair comparisons to association | All feasible slot pinnings preserve homogeneity on the remaining bits. Pairwise negative correlation on that conditioning-closed family suffices. [Borcea, Brändén and Liggett, Theorem 4.8](https://arxiv.org/pdf/0707.2340#page=24) |
| Machine verification | Lean states the finite weighted assignment model and interval CNA target. It proves that tilted count NA implies interval CNA, lifts simultaneous degree-bound comparisons to products of nonnegative layer increments, derives covariance from reverse minors, and checks the centered product and the two-free-slot determinant under marginalization. [Lean companion](Proof.lean) |

The implication's hypothesis `tiltedCountStatement` is the part proved on paper using the three published results. End-to-end Lean verification and independent mathematical review remain open. The argument uses the product law of ball assignments. The broader question for arbitrary strongly Rayleigh measures remains open here.

The original proof notebook and exact enumeration include 35,589 same-urn and 61,491 cross-urn pair comparisons in two nonidentical examples. An additional seeded check exercised sparse rows, deterministic destinations and bins of width at least three. In 5,547 conditional event comparisons, 488 had both events nonconstant. All comparisons used integer arithmetic. [Original notebook and slot enumerator](https://github.com/aviadr1/open-math-agents/blob/2f0fe07e805215cea3c68dc234e79455337fbe61/research/strongly-rayleigh-sequential-truncation-monotonicity/CompetingUrnIntervals.md) · [Conditional-event check](check_intervals.py)

From this directory, compile the PDF with `tectonic paper.tex`. Run
`python3 check_intervals.py` to reproduce the conditional-event counts. From the
repository root, `python3 tools/mathlib/verify.py` builds and kernel-replays the
Lean companion using the optional Mathlib project. AI-assisted research draft.
