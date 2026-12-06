# The strategic value of holding a role that anyone can claim

The six [challenge-enforced game problems](challenge-enforced-games-open-problems.md) isolate inference, verification protocols, redraws, coin accumulation and retaliation. Here the common outcome is a player's chance of winning. The first proposed paper would ask when possession changes that chance, when a nonholder should imitate the holder, and how much the history of verification matters. A second would ask how much a verifier's identity must matter for a known lie to survive. The benchmarks below have short proofs. The targets for the game families remain research questions.

## Game, hand value and bluff advantage

Use a finite perfect-recall extensive game. Chance deals private credentials. A public role claim is available to every type. A protocol specifies observers, order, verification, any redraw and subsequent moves. Terminal payoffs in an elimination game are probabilities of receiving a single prize. Use sequential equilibrium, including consistent beliefs at unreached information sets. In a finite-horizon benchmark give surviving players equal shares at the cutoff. Specify the horizon in the result. A team model in which all rivals minimize one player's payoff would answer a different question.

For a fixed sequential equilibrium assessment $e$, seat $i$ and supported opening hand $h$, set
$$
V_i^e(h)=\mathbb E_e[u_i\mid H_i=h].
$$
The deal, seat and public setup are the same in comparisons across hands. This *interim* difference includes the card-removal effect on rivals' deals. To measure the causal value of possessing a credential, use a separate experiment in which possession is an independent private draw and the opponents' type distribution stays fixed.

At an information set $I$, let $Q_i^e(I,a)$ be the expected payoff from choosing $a$ and subsequently playing an optimal continuation against $e_{-i}$, using the assessment at $I$. If $a$ makes a false claim, define
$$
B_i^e(I,a)=Q_i^e(I,a)-\max_{b\ne a}Q_i^e(I,b).
$$
A positive gap makes the bluff uniquely optimal. A zero gap allows mixing and does not determine the mixing probability. Comparing to the best truthful alternative alone answers whether bluffing improves on honesty, even when some *other* bluff is better. For a hand comparison report the range of $V_i^e(h)-V_i^e(h')$ over equilibria of the **same** game, taking both values in the same assessment. An equilibrium-specific estimate, a ranking shared by all equilibria, and a best response against an observed table are three different deliverables.

## A. When does holding the role pay?

**Benchmark lemma (first verification).** Give a player a private binary credential independent of the other initial data. Suppose the two types have identical action menus and can imitate each other. Under imitation the observations and payoffs in the two plays can be coupled identically until the first role test, with no possible payoff difference on paths that end before a test. Fix the opponents' strategies. For either type's optimal policy $\pi_h$, let $p_h$ be the probability of reaching a first test under that policy. With payoffs in $[0,1]$, the two optimal interim payoffs satisfy
$$
-p_0\le V(1)-V(0)\le p_1.
$$
For the upper bound the nonholder imitates the holder's optimal policy up to the test. The two payoffs agree when no test occurs and can differ by at most one otherwise. Interchange types for the other bound. The independence and coupling hypotheses matter in a shared deck. In particular a genuine Coup hand can change both rivals' cards and legal verification outcomes.

For a specific false Tax at a fixed information set, let $q$ be the probability *someone* challenges, $U$ its continuation win probability if unchallenged, $F$ its continuation win probability if caught, and $W$ the best alternative. When $F<W<U$, lying beats the alternative exactly when $q<(U-W)/(U-F)$. This is an accounting identity. The research problem is to derive $q,U,F,W$ from equilibrium, including how the claim changes future beliefs. The posterior probability that a claimant is lying, the probability of challenging, and the equilibrium frequency of bluffing are distinct quantities.

**Target A (ranking reversal produced by verification).** Use the base five-role deck with three copies per role, four seats, two influence and two coins per seat, uniform dealing and seat 0 moving first. Use the printed actions and costs. Resolve responses clockwise, challenging the action before blocks, taking the first eligible block and allowing a challenge to it. A final unchallenged block stops the action. Count a turn after its responses finish. Break a horizon tie by equal shares among survivors. Vary one public rule: before voluntary challenges to a role claim or block, make an independent automatic check with probability $q$. On an automatic check a false claimant loses one influence and the claim fails; a truthful claimant shows and replaces the card and the verified claim proceeds without another challenge to it. Nobody else loses influence at this automatic check. Counteractions against a verified action remain legal.

For a predeclared benchmark, compare Duke–Captain and Duke–Assassin in seat 3 over horizons $H\in\{8,12,16\}$ turns. **Question:** do some common $H$, two rates $0\le q_1<q_2\le1$, and $\eta>0$ give opposite rankings by at least $\eta$ in every sequential equilibrium at the respective rates? Permit either orientation, and report both extrema if equilibrium selection accounts for the apparent reversal. The unmodified benchmark is $q=0$. Alongside the hand comparison, compute the range of $B_i^e(I,\mathrm{Tax})$ for Captain–Contessa at each reachable first-turn information set for that seat, including earlier claims and responses. Report separately histories at which Tax ties another move.

**General program:** characterize ranking reversals for pairs of capabilities that respectively transfer resources from a rival and purchase a targeted elimination. The mathematical target is a sufficient condition in the primitives (cost, attack priority, verification consequences and deck supply) for a strict reversal on an interval of parameters, or an ordering theorem that excludes it. The finite benchmark supplies a falsifiable application. Neither holding a Duke nor increasing $q$ is assumed to raise the holder's payoff. Existing exact hand counts provide input checks. [Opening hands](../../Games/Coup/OpeningHands.lean) · [Price of honesty](../../catalog/Coup/PriceOfHonesty.toml) · [Opening Tax across seats](../../catalog/Coup/OpeningDukeAcrossSeats.toml)

## B. What does history add once the card odds are known?

**Separation theorem (a remembered inspection).** Deal a binary credential, valid with probability $2/3$. Independently toss a public fair coin. On heads a verifier privately sees the credential; on tails the verifier learns nothing. The claimant sees their own credential and knows whether the inspection occurred. In both branches the current card, actions, future rules and public prior about the card are identical in distribution. The claimant may pass for $1/2$ or claim. An accepted or verified true claim pays one; a caught false claim pays zero. A verifier who challenges receives $+1$ if right and $-1$ if wrong, versus zero for passing.

In every sequential equilibrium a holder claims. Without inspection the posterior probability of a false claim is at most $1/3$, even if every nonholder claims. The verifier strictly passes and a nonholder strictly claims. After inspection the verifier knows the answer, including after an off-path false claim, so a nonholder strictly passes. The holder's advantage over the nonholder is consequently zero in the first branch and $1/2$ in the second.

Conditional on being a nonholder, the same posterior on the physical card (certainty) requires opposite actions, each with a gap of $1/2$. Against the specified equilibrium responses, any policy that discards the inspection history and claims with probability $x$ loses $x/2$ when inspection occurred and $(1-x)/2$ otherwise. Its minimum worst-history loss is $1/4$. The optimal ex ante loss from forgetting is $1/12$, weighting by the fair coin and the $1/3$ chance of holding an invalid credential. This example uses an externally supplied inspection opportunity. It demonstrates the distinction between beliefs about a card and beliefs about a rival's information.

**Conjecture B (endogenous history separation).** In a finite, two- to four-seat, standard-role claim-and-redraw game there is a sequential equilibrium with two on-path, equally long histories for the *same* nonholder such that (i) public coins, influences, revealed cards, mover, response rights and remaining horizon coincide; (ii) the focal player's posterior on the entire current physical deal, including the deck as a multiset, coincides; and (iii) Tax is strictly optimal at one history and strictly worse than a truthful alternative at the other. Require positive reach at each history, a positive payoff gap, and a difference in the conditional law of a rival's private information. Use only deals, exchanges, challenges and redraws under the game rules to generate the information difference. Exclude an exogenous inspector, persistent personality types and a public coin used just to select different equilibria. For witnesses specify rules, equilibrium and gap exactly. An impossibility theorem under these restrictions would also answer the question.

**Sufficiency program:** for a specified family of opponent strategies $\mathcal P$, find an observable summary $S(I)$ and a bound on the loss from using it. One precise best-response metric, when the opponent policy is known, is
$$
R(S,\mathcal P)=\sup_{\pi\in\mathcal P}\ \inf_{\tau:\,S\text{-measurable}}\
\sup_{I\in\mathcal I_\pi}
[V_i^{\mathrm{BR}(\pi)}(I)-V_i^{\tau,\pi}(I)].
$$
Specify consistent conditional beliefs in $\mathcal I_\pi$, for example at supported private histories under a fixed full-support exploration policy of the focal player. Use the same beliefs for both values. The responder may know $\pi$; learning an unknown table is the separate regret problem already in the catalog. A meaningful upper bound would use a smaller statistic than the full history, hold uniformly in the horizon under stated hypotheses and match a lower bound for omitting a component. Candidate additions to current card beliefs are the conditional law of rival private records or a compressed statistic predicting their responses. Physical redraw mixing alone says nothing about a player's memory of a public claim. [Loss from forgetting position](../../catalog/Coup/LossFromForgettingPosition.toml) · [History-dependent tells](../../catalog/Coup/HistoryDependentTells.toml) · [Common-information equilibrium framework](https://arxiv.org/abs/1510.07001)

## C. How much does it matter who challenges?

**Bound for a known false claim.** At a public node a known false claimant faces $m\ge2$ verifiers in order. The first challenge stops the response round. Let $A$ be the expected payoff vector after all pass and $C^k$ the vector after verifier $k$ first challenges. Fix continuation strategies; the vectors are common knowledge and sum to one. The verifier stage itself has no private signals. Define
$$
\bar C=m^{-1}\sum_k C^k,\quad L=A_0-\bar C_0,\quad
d_j=\max_k C^k_j-\min_k C^k_j,\quad D=\sum_{j=1}^m d_j .
$$
Here $L$ measures the claimant's benefit from acceptance relative to a uniformly designated verifier. The $d_j$ measure how strongly a rival cares about the challenger's identity. The uniform reference is a counterfactual, independent of how often the players volunteer.

If a sequentially rational profile lets the claim pass with probability $P>0$, then
$$
P L\le(1-P/m)D.
$$
In particular, identity-independent challenge outcomes and $L>0$ imply certain verification. If everyone passes with certainty, the sharper-looking specialization $L\le(1-1/m)D$ is sharp.

*Proof.* At verifier $j$'s node, passing is used with positive probability. Conditional on passing there, the probability $t_j$ of no later challenge satisfies $t_j\ge P$. Optimality of passing gives $t_j(C^j_j-A_j)\le(1-t_j)d_j$ by comparing with challenging immediately. Also $\bar C_j-C^j_j\le(1-1/m)d_j$. Add, multiply by $P$, and sum over rivals, using $\sum_{j>0}(\bar C_j-A_j)=L$. For sharpness at $P=1$ start from an interior acceptance lottery. Upon a challenge lower the claimant's share by a small $L>0$, leave the challenger's share fixed and distribute $L$ equally among the other $m-1$ rivals. All passing is sequentially rational and attains equality. Charging the challenger a small additional amount and distributing it among the others gives strict passing arbitrarily close to equality.

A Coup consequence is especially simple in a public one-influence endgame. Suppose a successful challenge always removes the same claimant, leaves the same coins and next mover, and supplies no further payoff-relevant signal. If the continuation strategies depend only on that resulting position, all $C^k$ coincide. Whenever accepting gives the claimant strictly more than removal, someone challenges with probability one in equilibrium. Any example of a known profitable lie passing must explain exactly which hypothesis breaks. Hidden information about the volunteer, history-dependent targeting and different physical transitions give different explanations.

**Target C (endogenous verification failure).** Realize or rule out an open parameter family of at least four-seat elimination contests with public coin balances, cyclic moves, costly attacks and *free* challenges to a certainly false claim. Require every eligible rival to have the opportunity to volunteer. Seek an on-path claim that beats abstaining by a positive win-probability gap while every verifier strictly prefers to pass at their node. The vectors $A,C^k$ must arise from equilibrium continuations under the same underlying targeting rules. Specify how learning the challenger's identity affects those continuations. A stronger objective is to approach the sharp bound through such contests or prove a strictly stronger bound for them. The abstract sharpness lottery alone does not establish this realization. [Protocol deterrence](proposals/challenge-enforced-protocol-deterrence.json) · [Third-party retaliation](proposals/third-party-retaliation-suppression-characterization.json)

## Relation to the two paused investigations

The [finite-deck conjecture](proposals/strongly-rayleigh-sequential-truncation-monotonicity.json) concerns conditioning on actual count bounds. Applying it to a strategic pass requires deriving the pass likelihood from a strategy. A mixed response usually supplies a likelihood weight rather than a hard count bound. The [resampling conjecture](proposals/endogenous-resampling-uniform-value.json) asks for convergence of normalized discounted values. Passing from finite-horizon hand comparisons or memory certificates to a horizon-independent policy requires additional arguments. The [early-attack](proposals/n-player-coin-coup-early-attack-avoidance.json) and [wealth](proposals/coin-coup-guaranteed-spe-coin-monotonicity.json) models supply continuation games for Target C.

The [three-seat benchmark](../research/CommittedCoup/ThreeSeatHistory.md) gives Target B a within-deal example where two histories lead to opposite challenge decisions at the same current tell. The [rival-history result](../research/CommittedCoup/RivalHistory.md) studies learning across repeated encounters. Target A still asks for equilibrium hand rankings in its specified four-seat game.

The publication target for A and B together is a structural condition for when possession or remembered evidence changes the **optimal action**, with a certified hand or history comparison exhibiting the change. For C it is an attainable verification bound under strategic elimination. The short proofs above serve as benchmarks. Priority and novelty of the proposed general results require a dedicated literature comparison.
