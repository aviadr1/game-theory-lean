# What the literature already says about the open pillars

One web search per topic (summaries of search results, not a reading of the papers) and a search of DeepMind's formalized-papers library `PaperLib`. Read each source before relying on it. A "gap" means this search found nothing, not that nothing exists.

## Pillar 2: dominance between controlled channels

- **Fixed experiments are settled, in Lean.** `PaperLib/Probability/Decision/BlackwellComparison.lean` proves the finite Blackwell–Sherman–Stein equivalence (`tfae_isBlackwellSufficient_finite`): a Markov garbling exists iff Bayes risk is dominated in every decision problem. This is the fixed-experiment case of Conjecture 2A, with a sender who has a single truthful law.
- **Sender-chosen experiments.** `PaperLib/Optimization/GameTheory/BayesianPersuasion.lean` formalizes Kamenica–Gentzkow splitting and the simplex convexification of the sender's value. It does not compare two feasible *sets* of experiments.
- **Dominance between feasible sets: gap.** The search found constrained-persuasion work ([Duke dissertation](https://dukespace.lib.duke.edu/server/api/core/bitstreams/955a0dcc-8651-4428-bbb1-19b42970a910/content)) and a notion of flexible feasible sets in [Robust Predictions in Games with Rational Inattention](https://arxiv.org/pdf/2306.09964), but no characterization of when one constrained set dominates another. So the per-law form of 2A may be new. Its one-shot converse, which needs a quantifier exchange over the sender's truthful law that the fixed-experiment theorem does not give, is proved in `ControlledChannelConverse.lean` by a separating-hyperplane argument. That is a hypothesis to test by reading these, not a finding.
- The existing `tools/paperlib/PaperLibResearch/BlackwellSmokeTest.lean` states dominance with a single kernel for the whole truthful set. Its theorems are true, since they use only the sufficiency direction, but the single-kernel condition is not necessary (see ProgramProgress.md).

## Pillar 3, auditing (3A.2)

- Dekel and Piccione, [Sequential Voting Procedures in Symmetric Binary Elections](https://cet.econ.northwestern.edu/dekel/pdf/sequential-voting-procedures.pdf): per the search summary, the symmetric informative equilibria of simultaneous voting remain equilibria in any sequential structure, and sequential voting does no better at aggregating information in several instances. This matches what `coupled_audit.py` found: equilibrium multiplicity decides the sign, and under pre-emption sealed and sequential play coincide.
- Alon et al., [herding in sequential voting](https://web.math.princeton.edu/~nalon/PDFS/herding.pdf): herding starts after a lead of a size independent of the number of voters.
- **Gap:** nothing was found on Pólya or hypergeometric (without replacement) signals, or on a monotone-likelihood condition for public passes. The open lemma in 3A.2 may be new, or may sit in a literature under other names.

## Pillar 3, outside options (3B)

Not searched.

## Pillar 4: finite memory (4A)

- Hellman and Cover, [Learning with finite memory](https://isl.stanford.edu/~cover/papers/transIT/0496cove.pdf): in a static two-hypothesis problem the optimal automaton randomizes at its extreme states. The program's persistent hidden load is a static world, so this is the right precedent for 4A's randomization claim.
- Monte, [Bounded Memory](https://microsoft.com/en-us/research/wp-content/uploads/2010/06/BoundedMemory.pdf) (see also the [Bocconi working paper](https://igier.unibocconi.eu/sites/default/files/media/attach/Monte_160207.pdf)): per the search summary, randomization is not optimal for a two-state agent when the world changes, so the Hellman–Cover result does not carry over to changing environments.
- [Strategic Learning with Asymmetric Rationality](https://arxiv.org/html/2510.23951v2) (2025): per the search summary, a receiver modelled as a finite automaton facing a rational, biased sender; the parsimonious protocol has two absorbing memory states and the receiver does as well as against a non-strategic sender with one fewer state. This is the closest prior work to 4A found, and its conclusion on the value of memory against a strategic sender should be checked against 4A's statement before a build.

## What this changes

1. 2A: the fixed-experiment case is available in Lean; the new content would be the set case.
2. 3A.2: the coupled finding has a published analogue (Dekel–Piccione), which strengthens the equilibrium-selection reading.
3. 4A: a published strategic-automaton result exists and must be reconciled before building.
4. 3B and the Pólya lemma: no literature found, so they remain candidates for original work.
