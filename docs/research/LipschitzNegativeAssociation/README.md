# Lipschitz functions of negatively associated bits: partial results

**Question** ([Left to Solve proposal 247280](https://github.com/lefttosolve2/open-math-agents/pull/247280), asked by E. Mossel, Conjecture 1.2 of Pemantle and Peres). Do 1-Lipschitz functions of negatively associated bits have sub-Gaussian tails: P(f − E f ≥ a) ≤ c₀ exp(−c a²/n) with absolute constants?

**Answer: the general question stays open.** This folder neither proves nor refutes it. Even Var f ≤ C n is not proved here for all increasing 1-Lipschitz f. The Lean files prove the tail bound for a class of functions built up in steps, the variance bound for at most four bits, and some general inequalities.

A law μ on {0,1}ⁿ is *negatively associated* (NA) if E[f g] ≤ E[f] E[g] for all increasing f, g that depend on disjoint sets of coordinates. *1-Lipschitz* means that changing one bit changes f by at most 1. We write pₖ = P(xₖ = 1).

## Proved in Lean

| Result | Lean name | File |
|---|---|---|
| **Two variables.** X, Y real, finitely supported, negatively quadrant dependent; f nondecreasing in each variable and 1-Lipschitz. Then Var f(X,Y) ≤ Var X + Var Y | `var_le_of_nqd`, `var_le_law` | [NqdVariance](NqdVariance.lean) |
| **Read-once functions** of NA variables: Var F ≤ Σ Var Zₖ | `ReadOnce.var_le` | [NqdVariance](NqdVariance.lean) |
| **Mixture trees** of NA variables: Var F ≤ Σ Var Zₖ | `MixTree.var_le` | [ThreeBits](ThreeBits.lean) |
| **Tails for mixture trees** of n NA bits: P(F − EF ≥ a) ≤ exp(−a²/n), and the same for the lower tail | `MixTree.tail`, `MixTree.lower_tail` | [ExponentialTails](ExponentialTails.lean) |
| The upper tail bound again, with the definitions of the proposal | `LipschitzNA.upperTail_le_of_mixTree` | [NegativeAssociationForms](NegativeAssociationForms.lean) |
| **At most three bits.** Every increasing 1-Lipschitz f: Var f ≤ Σ pₖ(1−pₖ) | `LipschitzNA.var_le_of_le_three` | [NegativeAssociationForms](NegativeAssociationForms.lean), proof in [ThreeBits](ThreeBits.lean) |
| **Four bits.** The same bound for every increasing 1-Lipschitz f | `LipschitzNA.var_le_four` | [FourBits](FourBits.lean) |
| **Two-point certificates**, any n. If (F(x)−F(y))² is at most the Hamming distance plus Σ wₜ (Aₜ(x)−Aₜ(y))(Bₜ(x)−Bₜ(y)), with wₜ ≥ 0 and Aₜ, Bₜ increasing on complementary sets, then Var F ≤ Σ pₖ(1−pₖ) | `LipschitzNA.var_le_of_twoPoint` | [NegativeAssociationForms](NegativeAssociationForms.lean) |
| The same method for averages E H(X,Y) over two independent copies and for exponential moments | `avg_le_of_twoPoint`, `mgf_le_of_twoPoint` | [TwoPointCertificates](TwoPointCertificates.lean) |
| **One bit against a function.** g increasing: Cov(xᵢ, g) ≤ pᵢ(1−pᵢ) E[Dᵢg], with Dᵢg(x) = g(x, xᵢ=1) − g(x, xᵢ=0). Also for sums Σ aᵢxᵢ, aᵢ ≥ 0 | `cov_bit_le`, `cov_linear_le` | [OneBitCovariance](OneBitCovariance.lean) |
| **Sums over blocks.** φⱼ increasing on disjoint blocks: Var Σφⱼ ≤ Σ Var φⱼ | `variance_block_sum_le` | [BlockSums](BlockSums.lean) |
| **Second differences.** f 1-Lipschitz, monotone or not, all mixed second differences at most κ in absolute value: Var f ≤ n/2 + κn²/4 | `variance_le_of_second_diff` | [SecondDifferences](SecondDifferences.lean) |
| **Two disjoint blocks.** b, d 1-Lipschitz, monotone or not, on S and its complement: abs Cov(b,d) ≤ −Cov(N_S, N_Sᶜ), where N counts ones | `abs_cov_lipschitz_le` | [CrossCovariance](CrossCovariance.lean) |
| **Covering bound.** Every point of B exceeds every point of A in at least D coordinates, and P(X ≤ a for some a in A) ≥ δ. Then P(B) ≤ (1−δ)ᵏ + k·card(A)·(1−1/k)ᴰ for every k ≥ 1 | `covering_bound` | [CoveringBound](CoveringBound.lean) |
| **Orthants.** P(all bits of A are 1) ≤ Π pᵢ and P(all are 0) ≤ Π (1−pᵢ). These alone give Var f ≤ 1 for some functions of four bits | `ones_le`, `zeros_le`, `variance_le_one_core`, `variance_le_one_core4` | [OrthantBounds](OrthantBounds.lean) |
| **Bessel's inequality for pairwise obtuse vectors** in a real inner product space | `ObtuseBessel.bessel` | [ObtuseBessel](ObtuseBessel.lean) |

*Read-once functions* are the coordinates, closed under (F,G) ↦ f(F,G) for F, G on disjoint sets of coordinates and f nondecreasing and 1-Lipschitz. *Mixture trees* also allow constants and convex combinations, so a coordinate can be used many times. We do not claim that they include all increasing 1-Lipschitz functions, even up to a constant factor.

[Definitions](Definitions.lean) has the definitions of the proposal. The files use negative association in three forms; [NegativeAssociationForms](NegativeAssociationForms.lean) proves that they agree for bits (`negativelyAssociated_iff_naBits`, `naBits_iff_na`).

## Main ideas

**Two variables.** Let u = EX, v = EY, F = f(X,Y) − f(u,v), a = f(X,v) − f(u,v), b = f(u,Y) − f(u,v). A check of signs gives, at every point,

    F² + (F−a−b)² ≤ (X−u)² + (Y−v)² + 2ab.

Here a and b are nondecreasing functions of X and of Y, so E[ab] ≤ E[a] E[b]. Taking expectations gives the variance bound. For exponential moments the quantity S(U) = E eᵁ · E e⁻ᵁ has the same behaviour: S(f(X,Y)) ≤ S(X) S(Y) (`S_le_mul`).

**Read-once functions.** The values of F and G on disjoint blocks are negatively quadrant dependent directly by the definition of NA. So the two-variable bound can be used at each step. Nothing is conditioned on.

**Three and four bits.** Averaging over the rounding ⌊f + u⌋, u uniform in [0,1], reduces real f to integer f. The rest is a finite check by the Lean kernel (`decide +kernel`). For four bits it uses two-point certificates that were found by linear programming.

## Only on paper, only computed, open

- **Only on paper**, in [OPEN_QUESTIONS.md](OPEN_QUESTIONS.md): a reduction of the question to a statement about two sets; the tail bound for deviations beyond Σ pₖ(1−pₖ) ≤ n/4; bounds for maxima over families of small VC dimension and for laws of small support; five approaches that cannot work as they stand.
- **Only computed**: for n ≤ 4, linear programs in floating point agree with the hypothesis of the reduction. [`two_set_lp.py`](two_set_lp.py) reproduces this in under a minute.
- **Open**: the question itself; Var f ≤ C n for all increasing 1-Lipschitz f; Var f ≤ Σ pₖ(1−pₖ) for n ≥ 5; the hypothesis of the reduction.
- For functions that are not increasing, Var f ≤ Σ pₖ(1−pₖ) is false. Let n be even and let the bits form independent pairs (z, 1−z) with z fair. The number of ones among the z minus the number among the 1−z has variance n/2, and Σ pₖ(1−pₖ) = n/4.

## What was known

- Pemantle and Peres ([arXiv:1108.0687](https://arxiv.org/abs/1108.0687)) proved the tail bound for strongly Rayleigh laws, and for homogeneous laws with the stochastic covering property.
- Garbe and Vondrák ([arXiv:1804.10084](https://arxiv.org/abs/1804.10084)) proved it under negative regression, and corrected an earlier argument of Dubhashi and Ranjan.
- For sums of NA variables the variance and exponential bounds are classical (Joag-Dev and Proschan; see also [D. Wajc's notes](https://www.cs.cmu.edu/~dwajc/notes/Negative%20Association.pdf)).

We have not found the two-variable inequality or the bounds for three and four bits in the literature. The search was limited, and no paywalled papers were read.

## Check it

From `tools/mathlib` (Lean and Mathlib 4.36.0):

    lake build +research.LipschitzNegativeAssociation.FourBits

builds the files that lead to the four-bit theorem. Use the same command with the other file names. All theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. The files were not built with the toolchain of the Left to Solve site.

    uv run --no-project --with numpy --with scipy python two_set_lp.py

## Credit

- The question is due to E. Mossel and to R. Pemantle and Y. Peres. The proposal is by @aviadr1. Its Lean statement, and with it the definitions of `expect`, `NegativelyAssociated`, `LipschitzOne` and `upperTail`, was formalized by @cenyejinxi.
- Notes on the problem page: @SirMacke proved in Lean that increasing functions suffice, and that flipping all bits preserves NA; the lemmas on `flip` in OrthantBounds follow that code. @Loungeless treated affine functions, and gave an exact NA law without negative regression.
- Classical tools: Hoeffding's covariance formula, Lehmann's quadrant dependence, Ginibre's duplicated variables, Haussler's packing bound, Dudley's chaining bound.

The Lean files and texts were written by AI agents (Claude, Gemini) under the direction of Aviad Rozenhek; no mathematician has refereed the paper proofs.
