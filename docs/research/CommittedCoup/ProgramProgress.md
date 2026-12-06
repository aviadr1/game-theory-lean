# Progress on the bounded-rationality program

Status of the five pillars in [BoundedRationalityProgram.md](BoundedRationalityProgram.md). **Proved** means a Lean theorem that passes `python3 tools/mathlib/verify.py` (kernel replay, no `sorry`/axioms). **Evidence** means an exact-rational computation that suggests but does not prove a statement. Every model here is a deliberately small instance of the corresponding conjecture, and each section says what it does not cover.

| Pillar | Result | Status | Where |
| --- | --- | --- | --- |
| 1 | Exact two-signal law of a persistent load, any finite prior | Proved | [PersistenceVariance.lean](PersistenceVariance.lean) |
| 1 | Persistence raises both streak probabilities for any streak length $t$ (Jensen) | Proved | [PersistenceMoments.lean](PersistenceMoments.lean) |
| 1 | Mean-preserving spread raises streaks, strictly for $t\ge2$; tolerance/strict dichotomy for every $t$ | Proved (single-atom spreads) | same |
| 1 | An $r$-of-$t$ threshold receiver's pass probability is concave below $(r-1)/(t-1)$ and convex above it; for a two-of-three receiver the optimal persistent load is pure up to mean $1/4$ and a barbell of rates $1/4$ and $1$ beyond | Proved | [ThresholdReceivers.lean](ThresholdReceivers.lean) |
| 2 | One-shot controlled-channel dominance: a kernel with $G f_2=f_1$ and $G\mathcal T_2\subseteq\mathcal T_1$ lets technology 1 secure whatever technology 2 secures, for every finite decision problem | Proved (the "if" direction of 2A, one shot, pointwise kernels). The single-kernel "only if" is refuted by an exact binary example | [ControlledChannel.lean](ControlledChannel.lean) |
| 3 | A bluff survives two disjoint blocks of observers with probability at most the product of the marginals; strict example $42/143<(15/26)^2$ | Proved (3A.1) | [ScarcityAudit.lean](ScarcityAudit.lean) |
| 3 | Sequential public auditing never lowered fraud survival below simultaneous auditing | Evidence: 0 reversals in 5343 settings, strict in 795 | [sweep_sequential_audit.py](sweep_sequential_audit.py) |
| 4 | Equilibrium price of correlation neglect exceeds the fixed-policy loss and the seller raises dispersion | Evidence in a two-tell model | [price_of_correlation_neglect.py](price_of_correlation_neglect.py) |
| 5 | Within one opponent-response region, repertoire size is single-crossing in the slip rate, so non-monotonicity needs a region change | Proved | [RepertoireSingleCrossing.lean](RepertoireSingleCrossing.lean) |

The [three-seat Coup model](ThreeSeatHistory.md) gives the within-deal benchmark. The [rival-history theorem](RivalHistory.md) changes the unit of observation to successive encounters with the same rival. The [market research plan](MarketRelationships.md) asks which records survive a transaction and who can verify them. Comparing these settings requires specifying who observes the tell, whether the hidden type persists, and who chooses which observations enter the record.

## Pillar 1: persistence is a convexity effect

For $t$ transactions from one persistent rate, $\mathbb{P}(1^t)=\mathbb{E}[B^t]$ and $\mathbb{P}(0^t)=\mathbb{E}[(1-B)^t]$. Both are expectations of convex functions on $[0,1]$.

- `ones_ge_fresh`, `zeros_ge_fresh`: persistence is at least the fresh-draw value $m^t$ and $(1-m)^t$ for every $t$.
- `split_ones`, `split_zeros`, `split_ones_strict`: replacing an atom $c$ by $c\pm\delta$ raises both streak probabilities, strictly for $t\ge2$ and $\delta\ne0$.
- `dichotomy_split`: the same spread lowers a tolerance receiver's pass probability $1-\mathbb{P}(1^t)$ and raises a strict receiver's $\mathbb{P}(0^t)$.

This extends the two-transaction dichotomy of the previous note to every streak length. It settles the streak-threshold receivers of Conjecture 1A. A repeated application of the split lemma gives monotonicity along any chain of single-atom spreads. It does not characterize the full convex order, receivers with other decision rules, or Conjecture 1B.

### Pillar 1, deeper: threshold receivers and the shape of the optimal load

A receiver who sees $t$ tells and rejects at $r$ or more nervous ones passes the sender with probability $\varphi_{t,r}(x)=\mathbb{P}(\mathrm{Bin}(t,x)<r)$ against a rate $x$. `hasDerivAt_cdf` proves $\varphi_{t,r}'(x)=-t\binom{t-1}{r-1}x^{r-1}(1-x)^{t-r}$. The right side has a single peak at $x^*=(r-1)/(t-1)$, so `concaveOn_cdf` and `convexOn_cdf` show that $\varphi_{t,r}$ is concave on $[0,x^*]$ and convex on $[x^*,1]$, for every $1\le r\le t$, $t\ge2$. The earlier streak results are the endpoint cases $r=t$ ($x^*=1$, always concave) and $r=1$ ($x^*=0$, always convex).

Consequences for a persistent hidden rate: `persistence_helps_above` says that when every possible rate exceeds $x^*$, any dispersion weakly raises the sender's pass probability over a fresh draw at the mean. `persistence_hurts_below` says the reverse when every rate is below $x^*$. This is the exact form of the specialization versus barbell split for threshold receivers. It also shows that 1A has no single answer for $r$-of-$t$ receivers: the sign of the spread effect depends on where the support sits relative to $x^*$.

For the two-of-three receiver, $\varphi(x)=1-3x^2+2x^3$ with $x^*=1/2$ and exact second difference $6\delta^2(2c-1)$ (`two_of_three_spread`). Maximizing over all priors on $[0,1]$ with mean $m$: `pass_le_pure` shows that for $m\le1/4$ no prior beats the pure load, and `pass_le_chord` with `barbell_attains` shows that for $m\ge1/4$ the best prior puts mass $4(1-m)/3$ on rate $1/4$ and the rest on rate $1$, for pass probability $\tfrac98(1-m)$. So the optimal load is pure below the tangency point and a barbell with an always-nervous atom above it. This is a worked case of Conjecture 1B's purity-versus-mixing question for a fixed receiver. It restricts the sender to the full interval $[0,1]$ and does not treat a receiver who chooses $r$ in response, which is the equilibrium question.

## Pillar 2: the "if" direction of the controlled-channel theorem

A technology is $(\Sigma,\mathcal T,f)$. `dominance` proves: if a Markov kernel $G$ satisfies $G f_2=f_1$ and $G\tau\in\mathcal T_1$ for all $\tau\in\mathcal T_2$, then for every truthful law the sender could use in technology 2 there is one in technology 1 such that every receiver rule in technology 1 earns the sender exactly what some rule in technology 2 earns. `secures` turns this into the statement about guaranteed payoffs, for any finite action set, payoff and prior. `binary_result_two` recovers Result 2 of [ResearchProgram.md](ResearchProgram.md) for all such one-shot problems.

**Correction to Conjecture 2A as stated.** The "only if" with a *single* kernel $G$ for the whole truthful set is false, already in one shot with binary signals. Take technology 2 with truthful rates $[111/200,\,237/250]$ and bluff rate $53/500$, and technology 1 with truthful rates $[14/25,\,367/500]$ and bluff rate $277/1000$. For every truthful rate of technology 2 there is a binary kernel sending the bluff law to $277/1000$ and that rate into technology 1's interval (`pointwise_kernel`), so by `secures_pointwise` technology 1 secures at least what technology 2 does in every finite decision problem. But no one kernel does it for the whole interval (`no_single_kernel`). The sufficient condition that is actually needed, and that the proof of `dominance` uses, lets the kernel depend on the truthful law: for each $\tau\in\mathcal T_2$ there is a kernel with $Gf_2=f_1$ and $G\tau\in\mathcal T_1$. A numerical search over random binary interval pairs (exact maxima over all binary two-state decision problems, 2000 directions) flagged 5627 pairs as dominating. For all but 6 the per-law condition held. Re-testing those 6 with 400,000 directions gave a negative dominance margin (between $-6\times10^{-6}$ and $-4\times10^{-4}$) in every case, so they were false positives of the 2000-direction grid. No pair was found that dominates without a per-law kernel. So the one-shot binary "iff" is supported, but not proved, in its pointwise form, and the open part of 2A is the dynamic game, where the kernel would have to depend on the sender's strategy at each history while the receiver's pulled-back rule stays a function of public history.

The proof is the same coupling idea as the dynamic simulation in Result 2, specialized to one decision. Open: the converse ("only if"), the extension to dynamic zero-sum games with public signals, and Conjecture 2B.

## Pillar 3: scarcity

`surv_submul` shows that for $N$ cards with $m$ claim cards, the probability that two disjoint blocks of $k_1,k_2$ cards both avoid them is at most the product of the marginal probabilities, whenever $m+k_1+k_2\le N$. This is Conjecture 3A.1 in the urn model of [ThreeSeatHistory.md](ThreeSeatHistory.md). `coup_survival` and `coup_submul` recover $42/143<(15/26)^2$. The statement is about drawing without replacement. It is not the general negative-association theorem for arbitrary monotone threshold rules, which [IntervalUrns](../IntervalUrns/EXTENSIONS_AND_CONJECTURES.md) is the natural route to.

For 3A.2, [sweep_sequential_audit.py](sweep_sequential_audit.py) computes exactly, with `Fraction`, the probability that every observer passes a false claim. Observers hold $r$ cards each, see one public tell and challenge when their posterior bluff probability exceeds one half. In the simultaneous protocol they ignore each other. In the sequential protocol each conditions on the earlier passes. Over $N\le18$, $1\le m<N-3$, $r\in\{1,2\}$, two or three observers and 12 tell-law pairs (5343 settings) the sequential fraud-survival probability was never below the simultaneous one, and was strictly larger in 795. The committed script runs a 40-setting sample, with 10 strict increases and 30 ties. One example is $N=13$, $m=3$, $r=2$, two observers, false and true nervous rates $3/5$ and $3/8$, where survival rises from $14/165$ to $14/75$. This supports a monotone form of the conjecture, namely that public passes can only help a fraudster here. It does not prove it, and the sweep does not yet locate a pass cascade threshold $k^*$.

**3A.2, what the dependence structure must be.** [public_pass_dependence.py](public_pass_dependence.py) separates three claims that the first sweep blurred.

1. *It is not true of arbitrary beliefs.* Take three players holding one card each, with a symmetric (exchangeable) law that puts weights $1,0,6,3$ on $0,1,2,3$ claim cards among the three hands, tell rates $1/2$ (false) and $1/5$ (true), and challenge threshold $1/2$. Simultaneous auditing lets a false claim survive with probability $2/3$. Sequential auditing lets it survive with probability $0$. So the weak inequality of 3A.2 fails for exchangeable priors in general. In random exchangeable joint laws of three players' counts it failed in about 1.4% of draws (544 of 40000 for counts in $0$–$2$ with `part_random`, floating point; an earlier run with the same method gave 660, 579 and 400 of 40000 for counts in $0$–$1$, $0$–$2$, $0$–$3$). For arbitrary joint laws of a claimant bit and two observer signals it failed in 1824 of 60000 draws, none of them among the joint laws that passed a log-supermodularity (MTP2) check; that search is not in the script.
2. *It holds, with no violation found, in the urn family.* For card-by-card Pólya urns with reinforcement $d$, covering sampling without replacement ($d=-1$), i.i.d. draws ($d=0$) and positively dependent draws ($d>0$), sequential survival was never below simultaneous: 0 reversals in about 590 exact settings for each $d\in\{-1,0,1,2,4\}$, with strict gains at $d=-1,1,2,4$ and exact equality at $d=0$. The equality at $d=0$ is the expected boundary: with independent draws a pass carries no information about the claimant. The earlier hypergeometric sweeps (5343 and 4752 settings, several thresholds) and a further 1755 settings with three-card hands and up to four observers agree.
3. *Negative association is not the driver.* I expected positive dependence to reverse the inequality and was wrong. In both directions a pass lowers the later observer's belief that the claim is false, because the pass rule is monotone in the observer's own count in the direction of the dependence. In every setting checked, the sequential pass sets contain the simultaneous ones and are monotone in own count.

So the conjecture needs a hypothesis that urns satisfy and general exchangeable laws do not. A natural candidate is the Dirichlet-multinomial (Pólya) family, or a monotone-likelihood condition between the claimant's count and each observer's count. Neither is proved. The proof route is: if pass sets are monotone in own count and $P(E\mid\text{claimant count})$ is monotone for monotone events $E$, then conditioning on earlier passes lowers the bluff posterior, so pass sets can only grow. The monotonicity of the pass sets under the conditioning is the unproved step, and the exchangeable counterexample shows it can fail without further structure.

Separately, the sweep model gives each observer a payoff that depends only on their own call. It therefore tests the information content of a pass, not the strategic coupling between B and C in [ThreeSeatHistory.md](ThreeSeatHistory.md). A model in which one observer's challenge changes another's incentive has not been run.

## Pillar 4: price of correlation neglect, numerically

[price_of_correlation_neglect.py](price_of_correlation_neglect.py) uses two tells per claim. A false claim draws a persistent rate $m\pm d$ once. A true claim shows i.i.d. tells at rate $a$. The seller chooses $d$ to minimize the buyer's correct-call probability. A Bayesian buyer best-responds to the true $d$. A naive buyer best-responds to $d=0$ and keeps that rule. In 18 parameter settings with prior false-claim probability in $\{2/5,1/2,3/5\}$, truthful rate in $\{3/10,1/2\}$ and mean in $\{1/2,3/5,7/10\}$:

- In 11 settings the seller gains nothing from dispersion and the price is 0.
- In the other 7 the seller against the naive buyer chooses strictly larger dispersion than against the Bayesian buyer, and the equilibrium price is between 0.012 and 0.105. The loss from the naive rule at the Bayesian seller's own dispersion is at most about 0.002 in the same settings.

So in this model the endogenous exploitation is far larger than the fixed-policy loss, as Conjecture 4B predicts. This is a Stackelberg computation on a grid with a pure naive rule. It is not a proof, and it says nothing about finite-state memory (Conjecture 4A).

## Pillar 5: single crossing inside a response region

Under the independent-slip load law the claimant's equity from $k$ hands at a fixed opponent response is proportional to $c_k(1-\lambda)^{k-1}$, where $c_k$ is coverage. `single_crossing` proves that if the larger repertoire is weakly better at $\lambda'<1$ it is weakly better at every smaller $\lambda$. So the set of slip rates favouring a larger repertoire is a lower interval. `brand_collapse` gives the sufficient condition $c_k(1-\lambda)^{k-1}\le c_1$ for all $k\ge2$ under which a single hand is optimal.

The consequence for Conjecture 5A is structural. In this model no non-monotone $k^*(\lambda)$ arises while the opponent's best-response region stays fixed. A counterexample must come from the rival switching response region as $\lambda$ varies. That is the object Result 3 of [ResearchProgram.md](ResearchProgram.md) says can be searched exactly. The model above does not include that switching.

## What to attack next

1. Prove the full 1A order for all receivers, by combining `split_ones` with a convex-order decomposition of finite priors.
2. Prove or refute that sequential auditing weakly helps the fraudster (3A.2). A proof would likely track how a pass tilts the later observer's posterior. A refutation needs a model outside the sweep, for instance larger hands or asymmetric stakes.
3. Extend `dominance` to a two-period game with public signals (2A) and look for a necessary condition.
4. Build the response-switching model for 5A and test it with the exact method of Result 3.
