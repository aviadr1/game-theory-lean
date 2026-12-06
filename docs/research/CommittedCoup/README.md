# How many hands should you rehearse in hidden Coup?

You hold Duke and Captain. A second imagined hand might let you claim Assassin, block with Contessa or explain a change of story after Exchange. It can also make your original performance less convincing. Which stories are worth maintaining when a rival can watch you and challenge?

The [research program](ResearchProgram.md) gives the eighteen-turn opening benchmark, the unequal-prior endgame formula, a comparison of rehearsal loads and testable hypotheses about player-specific tells.

The [clock of Coup](ClockPhases.md) (coins, the 7-coin Coup, the forced Coup at 10) is a tempo race: with public cards the mover wins exactly when `⌈(7j−c)/r⌉+j ≤ ⌈(7i−o)/s⌉+i`, proved in Lean for all incomes; the phases come from the number of kill prices, not the coin count.

The [three-seat, single-deal extension](ThreeSeatHistory.md) gives exact beliefs with all six cards hidden and a later position where the same current tell calls for opposite challenges depending on the first Tax.

The [bounded-rationality economic research program](BoundedRationalityProgram.md) connects these mechanisms to the literature on bounded memory, correlation neglect, relational loyalty, controlled-channel Blackwell orders, and scarcity-driven observational learning, and states five pillars of open conjectures. See [Methodology.md](Methodology.md) for the five-stage game-to-conjecture method used to derive the models and generate open problems.

The [joint roadmap](BoundedRationalityProgram.md#6-joint-roadmap-from-a-coup-deal-to-a-market-relationship) maps the five pillars to the [market benchmarks and experiments](MarketRelationships.md). Its first comparison asks when two observers can assemble a record that neither could verify alone.

The [persistence–variance note](PersistenceVariance.md) proves the two-transaction identities behind Pillar 1 for any finite prior, with a [Lean companion](PersistenceVariance.lean).

[Program progress](ProgramProgress.md) lists which pillar results are now Lean theorems and which are exact computations. What earlier work says about the open pillars is in [Literature.md](Literature.md).

## The game

Play base Coup with hidden hands and the usual win condition. Each player receives two real cards. A coup costs seven and is compulsory when the actor starts a turn with ten or more coins. For the two-player benchmark the first player starts with one coin, the second with two, and perpetual play earns half a point each. [Base rulebook](https://artofthegame.github.io/coup/rulebook.pdf)

After the deal, player $i$ privately chooses $k_i$ imagined two-card hands. The choice may depend on the real hand and the seat. The player remembers those hands throughout the game. A role action or block must belong to a live real card or to one of the rehearsed hands. Only a live real card wins a challenge. Influence loss and Exchange change the real cards. Imagined cards take no physical cards out of the court. The original one-imaginary-hand variant sets $k_i=1$.

After a role claim and before anyone chooses whether to challenge it, rivals observe a behavioral signal. A minimal model has two signals, nervous and steady. Conditional on a false claim, let $b_k$ be the probability of looking nervous when maintaining $k$ imagined hands, with $b_{k+1}\ge b_k$. On a truthful claim the player can choose a performance that looks nervous with probability $a\in[\ell,h]$, for example by privately mixing natural and deliberately hesitant delivery. These are parameters a table could estimate. Different players, roles, actions and public histories can have different parameters. The formulas below use one such decision point. The repertoire, its size and the performance choice stay private. A rival knows their own cards, sees actions, outcomes and tells, and chooses challenges to maximize their own chance of winning.

One possible player-specific load law is $b_k=1-(1-b_1)(1-\lambda)^{k-1}$ for $k\ge1$. Each additional hand independently causes a slip with probability $\lambda$ if delivery would otherwise look steady. A practiced player can have small $\lambda$. The endgame theorem also works with a measured sequence of rates.

For an empirical version, privately record commitments and the real card at each claim. Compare the same player at assigned rehearsal loads, and record tells before the challenge decision. Logging unchallenged claims as well makes it possible to estimate the tell law separately from how often rivals act on the tell.

## An exact win probability in a Coup endgame

Both players have one influence. You have **five coins** and the other player has **seven**. Consider a continuation where the rival holds Assassin, has no Captain or Ambassador in their repertoire, and assigns equal prior probability to your real card being Captain or Contessa. You can claim Captain in either case. The prior and the rival’s repertoire are assumptions of this endgame. Both cards remain face down.

Declare **Steal**. If your rival challenges, a real Captain wins immediately and a bluffing Contessa loses immediately. If they let the theft stand, the balances become seven and five. You will coup on your next turn. Their only way to stop it is assassination. Against a real Captain they can assassinate and challenge any Contessa block. Against a real Contessa you can block and win, whether they challenge or let the block stand.

| Your hidden card | Rival challenges Steal | Rival lets Steal stand and plays optimally |
| --- | ---: | ---: |
| Captain | You win | You lose |
| Contessa with Captain rehearsed | You lose | You win |

This gives the value at the Steal claim for the stated equal type weights. It also gives a pooling opening at this position: either type may Steal. Quiet alternatives leave the rival seven coins for an immediate coup, and they can challenge an assassination since neither possible real card is Assassin. With real Contessa and no rehearsed Captain the rival can force a win here. A rehearsed Captain gives Contessa a chance whenever its Steal can pass. For the real Captain, acting suspicious can induce a fatal challenge.

**Theorem.** Fix the nervous-tell probability $b$ on a false Steal. With truthful nervousness available in $[\ell,h]$, the greatest win probability the claimant can guarantee here, averaged over the two equally likely real cards, is

$$
V(b)=\frac{1-\operatorname{dist}(b,[\ell,h])}{2}.
$$

**Proof.** With truthful nervousness $a$, the rival can challenge always, never, only on nervous, or only on steady. The claimant’s corresponding chances of winning are $1/2,1/2,(a+1-b)/2,(1-a+b)/2$. The smallest is $(1-|a-b|)/2$. Mixing response rules cannot do better for the rival against fixed $a$. The best truthful performance is the point of $[\ell,h]$ closest to $b$. For the matching upper bound, when $b>h$ the rival challenges nervous claims, when $b<\ell$ they challenge steady claims, and inside the interval they can challenge with probability one half independently of the tell. These strategies work without observing the private choice of $a$.

At this decision, if the posterior bluff probability is $p$, challenging wins with probability $p$ and letting Steal stand wins with probability $1-p$. Challenge is strictly preferable exactly when $p>1/2$. If $b>h$, the rival challenges a nervous Steal and accepts a steady one. At optimal performance the real Captain therefore wins with probability $h$ and the bluffing Contessa wins with probability $1-b$. Once false nervousness exceeds the strongest credible truthful performance, every ten-percentage-point increase in $b$ costs the claimant five percentage points of equity at these prior odds. As an illustration, $[\ell,h]=[0.10,0.40]$, $b_1=0.30$ and $b_2=0.60$ give 50% equity with one rehearsed hand and 40% with two, holding Captain availability fixed. These rates are illustrative.

The [Lean proof](CaptainTell.lean) checks the finite payoff calculation and the optimizing truthful performance for common-denominator probabilities. From the repository root run `lean docs/research/CommittedCoup/CaptainTell.lean`. The table’s derivation from Coup moves is given above.

## From this position to the opening hand

The full-game target is a policy assigning a distribution over rehearsed hands and their number to each of the fifteen real starting hands in each seat. Optimize final win equity jointly with actions, challenges, blocks, discards, exchanges and deliberate tells. In a finite-horizon first benchmark, fix the horizon and timeout payoff, specify the tell law, and bound the advantage of an unrestricted unilateral deviation within the model. Challenge probabilities are outputs. A rival may see a more informative tell and still pass because the stake or the posterior probability of a lie has changed.

A useful comparison is to increase the **permitted maximum** from one imagined hand to two while allowing the player to keep using one. A player's security value weakly increases when only their permitted maximum increases, since they can copy the old strategy. Actually **using** two can lower win equity, as the endgame demonstrates under a load-dependent tell. If two choices give the same distribution of observations and one contains every role available under the other on every future history, the larger repertoire can imitate the smaller one. Losing or exchanging a real role matters when checking that inclusion.

For general games, let each hidden type choose a private repertoire with a load-dependent signal law before a sequence of costly challenges. When does adding a useful action outweigh the information it leaks about all the other claims? Is there a critical load beyond which a player rationally leaves some available roles unrehearsed? How does that change when repeated play lets opponents learn a particular player’s baseline? These are questions about bounded rationality, comparison of statistical experiments and dynamic games of incomplete information. Rubinstein’s finite automata restrict the strategies a player can implement. Here a larger strategy set additionally affects the evidence available to an opponent. Blackwell’s ordering compares signals by whether a less informative one can be simulated from the more informative one. The two effects can pull in opposite directions. [Rubinstein, *Finite Automata Play the Repeated Prisoner’s Dilemma*](https://doi.org/10.1016/0022-0531(86)90021-9) · [Blackwell, *Comparison of Experiments*](https://projecteuclid.org/euclid.bsmsp/1200500222) · [Aumann and Maschler, *Repeated Games with Incomplete Information*](https://mitpress.mit.edu/9780262011471/repeated-games-with-incomplete-information/)

The opening policy depends on the tell law and the opponent model. The endgame theorem supplies a test case for a solver that claims to rank opening repertoires.
