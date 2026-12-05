# Verification and elimination challenges

A challenge can cost the checker a life, remove a rival, and change who can attack next. These problems ask which of those consequences drives a decision. A policy for a particular Coup table also depends on the information available at that seat and the other players’ strategies.

## Survivor-contest definitions

There are n survivors and one unit prize. Survivors split it equally when play stops or stalls. A designated player can remove at most k distinct rivals at cost c per removal, paid in utility units. Opponents always pass in this continuation. There is no discount and the player has repeated opportunities to act. A plan with j attacks pays U(n,j) = 1/(n−j) − jc. Zero attacks and k attacks are feasible. Their better payoff is called V(n).

A pivotal check costs no attack capacity. At bluff posterior p its expected payoff is pV(n−1), since a mistaken checker is eliminated. Passing pays V(n). For the signaling game, a genuine claimant always claims, a false claimant gets +1 on acceptance and −1 on detection relative to silence, and the two types have equal prior probability. If a false type claims with probability x, the posterior on a claim is x/(1+x).

## Derivations behind the Lean targets

Subtracting the no-attack payoff gives U(n,j)−1/n = j(1/[n(n−j)]−c). The term in parentheses increases with j. If positive, both factors weakly increase as the player uses their remaining attacks. This proves the endpoint bound and the all-pass criterion. For r=n−k≥2, removing a rival for free increases the prize of any fixed plan by at most 1/[r(r−1)]. At c=1/(nr), the zero- and full-budget plans tie before the check, and the full-budget plan attains the upper bound afterwards. Comparing pV(n−1) with V(n) gives the sharp posterior cutoff and its three limits.

For k=n−2 and c=1/[2(n−1)], V(n)=1/n and V(n−1)=n/[2(n−1)]. A false claimant mixes only when the check rate is 1/2. A checker mixes only when xV(n−1)=(1+x)V(n). The challenge asks for both directions of the equilibrium characterization, including boundary strategies. The five-player exercise instead fixes the posterior and cost externally.

## Challenge index

### Elimination contests

- [Can a third player suppress a challenge to a certain bluff?](../../catalog/EliminationContest/PreemptingTheChecker.toml)
- [When does gaining from the bank beat taking from one rival?](../../catalog/EliminationContest/TaxVersusTransfer.toml)
- [Which forcing rules actually guarantee that play ends?](../../catalog/EliminationContest/ForcingProgress.toml)
- [The bounty threshold for a pivotal checker](../../catalog/EliminationContest/PivotalBounty.toml) · [Lean statement](../../Problems/EliminationContest/PivotalBounty.lean)
- [Limited liability on the last life](../../catalog/EliminationContest/LastLifeBlock.toml) · [Lean statement](../../Problems/EliminationContest/LastLifeBlock.lean)
- [The exact cost that sustains perpetual passing](../../catalog/EliminationContest/AllPassThreshold.toml) · [Lean statement](../../Problems/EliminationContest/AllPassThreshold.lean)
- [How much continuation value can a free elimination add?](../../catalog/EliminationContest/MarginalEliminationGain.toml) · [Lean statement](../../Problems/EliminationContest/MarginalEliminationGain.lean)
- [The sharp posterior cutoff over all attack costs](../../catalog/EliminationContest/AttainableChallengeCutoff.toml) · [Lean statement](../../Problems/EliminationContest/AttainableChallengeCutoff.lean)
- [Future attacks change the equilibrium bluff rate](../../catalog/EliminationContest/EquilibriumReversal.toml) · [Lean statement](../../Problems/EliminationContest/EquilibriumReversal.lean)
- [A five-seat decision at seventy percent confidence](../../catalog/EliminationContest/FivePlayerReversal.toml) · [Lean statement](../../Problems/EliminationContest/FivePlayerReversal.lean)
- [Either zero or all attacks attain a best response](../../catalog/EliminationContest/BestAttackCount.toml) · [Lean statement](../../Problems/EliminationContest/BestAttackCount.lean)
- [Three limits for the sharp challenge threshold](../../catalog/EliminationContest/SquareRootThreshold.toml)
- [Voluntary early-attack avoidance in finite-cap n-player coin-and-coup elimination games](../../catalog/EliminationContest/HoardUntilForced.toml)
- [When do stationary targeting equilibria exist?](../../catalog/EliminationContest/StationaryTargeting.toml)

### Decentralized claim verification

- [Who volunteers under simultaneous and clockwise challenges?](../../catalog/ClaimVerification/FiniteDeckChallengePriority.toml)
- [Which bounties sustain checking and when do all types claim?](../../catalog/ClaimVerification/BountyAndOpeningPooling.toml)
- [When can peer challenges implement a referee's action rules?](../../catalog/ClaimVerification/ImplementingTheReferee.toml)
- [Can a designated challenger improve detection in equilibrium?](../../catalog/ClaimVerification/MediatedAndCoalitionalChallenges.toml)
- [Stochastic monotonicity of block-sum strongly Rayleigh measures under sequential threshold truncation](../../catalog/ClaimVerification/BlockCountMonotonicity.toml)
- [Simultaneous versus sequential deterrence in n-player hypergeometric claim-challenge games](../../catalog/ClaimVerification/ProtocolBluffInfimum.toml)
- [When does stronger private evidence induce a threshold strategy?](../../catalog/ClaimVerification/MonotoneVerifierEquilibrium.toml)

### Coup and Micro-Coup

- [When does the last influence make a defensive bluff free?](../../catalog/Coup/DefensiveBluffAtLastInfluence.toml)
- [Certify the value and first-player advantage of a cyclic duel](../../catalog/Coup/CertifiedTwoSeatValue.toml)
- [Certify who bluffs, checks and targets whom with three survivors](../../catalog/Coup/ThreeSeatPolicyCertificate.toml)
- [Where does computing the value become intractable?](../../catalog/Coup/EquilibriumDecisionComplexity.toml)
- [Can another coin or a public display of strength lower win equity?](../../catalog/Coup/TargetingPublicStrength.toml)
- [How much of bluffing's value comes from concealing your hand?](../../catalog/Coup/PriceOfHonesty.toml)
- [Which facts about the position can a player safely forget?](../../catalog/Coup/LossFromForgettingPosition.toml)
- [What does learning a profitable bluff cost against a table that remembers?](../../catalog/Coup/HistoryDependentTells.toml)
- [The full equilibrium set of a small bluffing game](../../catalog/Coup/MicroCoupEquilibriumSet.toml)
- [Can every surviving seat open with Tax?](../../catalog/Coup/OpeningDukeAcrossSeats.toml)
- [Certified first-seat equity with two influences](../../catalog/Coup/FullGameMinimax.toml)

### Deck resampling

- [When does a redraw give a certified finite-memory solver?](../../catalog/DeckResampling/FiniteMemoryCertificate.toml)
- [Can concealment alone pay for an Exchange?](../../catalog/DeckResampling/ExchangeAndInspection.toml)
- [Existence of the limit value in zero-sum cyclic stochastic games with Dobrushin-contracting endogenous type resampling](../../catalog/DeckResampling/PatientLimitValue.toml)

## Existing Coup benchmarks

- The [single-claim equilibrium](../../Problems/Coup/ChallengeEquilibrium.lean) fixes the prior, action gain and challenge penalty. The [three-seat standoff](../../Problems/Coup/ThreePlayerCorrelatedEq.lean) asks for a correlated strategy.
- The [endgame module](../Coup/Endgame.lean) gives Assassin–Contessa, Duke Tax and coin-race benchmarks under their own payoff and action assumptions.
- The [opening-hand counts](../Coup/OpeningHands.lean) compare available blocks and the value of choosing a target after a private peek. The [guide](../Coup/README.md) explains the deal and turn-order assumptions.
- The [honest-play proposal](../../catalog/Coup/HonestPlayIsExploitable.toml) asks about exploitation of an honest player. The four-game disclosure experiment in this index quantifies the interaction between honesty and private information.
