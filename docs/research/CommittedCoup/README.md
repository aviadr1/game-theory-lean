# Which imaginary hand should you commit to in hidden Coup?

Deal the usual two **hidden** cards. After seeing their own starting hand, each player privately chooses two imaginary role labels. The labels stay fixed through losses, successful challenges and Exchange. On any role action or block a player may claim a role on a current live card or one of their imaginary labels. Only a current live card can prove a challenged claim. General actions, costs, optional challenges and truthful blocks or permitted bluff blocks follow the base rules. Coup is compulsory at the start of a turn with ten or more coins. Imaginary labels consume no court cards. A player can privately randomize once when choosing them. [Base rulebook](https://artofthegame.github.io/coup/rulebook.pdf)

Two questions use this rule. Which commitment best conceals the real opening hand if a rival learns the entire set of roles one could claim? Which commitment maximizes the probability of winning from each hand and seat as claims, challenges and losses unfold? The guessing game below solves the first question. The last section specifies the second.

## Exact opening concealment

Let $H$ be the unordered real hand, $F$ the imaginary pair, $U$ the set of distinct roles in their union, and $B$ one rival’s real hand. The deal is uniform without replacement from the fifteen physical cards. At this opening snapshot a rival learns $U$ and knows $B$ and the commitment policy. They make one guess at $H$. You minimize their ex ante probability of guessing the exact hand. The observer sees the role set without any sequence of actions or challenge outcomes.

| Your real hand | One optimal private commitment rule |
| --- | --- |
| Two copies of one role | Choose two distinct missing roles uniformly. |
| Two different roles | With probability $5/6$, choose two distinct missing roles uniformly. With probability $1/6$, choose one missing role uniformly and repeat one of your real roles. Either real role may be repeated. |

The rival’s optimal success probability is **35/156**, compared with **10/39** if both kinds of hands always add two new roles uniformly. A public observer without private cards succeeds with probability **1/6** under the optimal rule. With Duke and Captain, for instance, the five-sixths branch chooses uniformly among Assassin–Ambassador, Assassin–Contessa and Ambassador–Contessa. The overlap branch sometimes makes an ordinary mixed hand look like a double. Four distinct claimable roles would disclose immediately that the two real cards were different.

### Proof including the rival’s private hand

For any commitment policy the guesser’s success is the sum over observations $(B,U)$ of the largest joint mass $P(H,B,U)$ over $H$. This is convex in the policy. Randomly relabeling the five roles and averaging the relabeled policies cannot increase this sum. Role symmetry holds for this guessing payoff. Real Coup gives the roles different powers.

We may enlarge any menu of size one or two to a uniformly chosen three-role superset. This is feasible because the real hand already contributes at least one role, leaving at most two labels to add. The guesser could simulate this randomized enlargement from the old observation, so it cannot make guessing easier. In the resulting symmetric policy a double always produces a three-role menu. A mixed hand produces three roles with some probability $x$ and four otherwise. Given its size, the menu is a uniform superset of the real roles.

There are $105\cdot78=8190$ ordered physical deals. Fix a three-role menu. Each compatible double contributes a factor $3/6=1/2$ before counting rival hands. Each compatible mixed hand contributes $9x/3=3x$. The best double can always avoid both of the rival’s roles. So can the best mixed hand unless the rival holds two distinct roles inside the menu. Such rival hands have $3\cdot9=27$ physical realizations on the full deck, and the best mixed hand reduces their available realizations from nine to six per role pair. The other rival hands have total weight 78. For a four-role menu only mixed real hands qualify, and one can always avoid both rival roles. There are ten three-role menus and five four-role menus. Thus the guesser’s probability is

$$
G(x)=\frac{10\big[78\max(1/2,3x)+27\max(1/2,2x)\big]+1575(1-x)}{8190}.
$$

It decreases up to $x=1/6$ and increases thereafter. Substitution gives $G(1/6)=35/156$. The physical-deal enumeration checks all breakpoints exactly. [Run with Python 3](check.py)

### What generalizes beyond Coup

A public observer seeing a three-role menu can list six real hands (three doubles and three mixed hands). A four-role menu also permits six (all mixed). Smaller menus permit fewer. Any public guessing strategy that selects a most likely hand therefore succeeds with probability at least $1/6$. Under the policy above, for any three-role menu each of its six candidates contributes the same mass, since $3/6=9(1/6)/3$. Symmetry gives equal masses for all six candidates at each four-role menu too.

More generally, let a secret have prior $p$ and let $S_u$ be the set of secrets allowed to emit signal $u$. Put $M=\max_u |S_u|$. A public observer’s success probability is at least $1/M$. **Equality is achievable exactly when $p$ is a convex combination of the uniform distributions on the size-$M$ sets $S_u$.** For the forward direction, equality forces a uniform posterior on $M$ secrets at every used signal. Averaging the posteriors gives the prior. Conversely, use the coefficients as signal probabilities and those uniform laws as posteriors. Their joint distribution yields a feasible signal policy by conditioning on each positive-prior secret. This connects the guessing result to the convex geometry of information design and to posterior Bayes vulnerability. [Smith, *On the Foundations of Quantitative Information Flow*](https://cs.au.dk/~askarov/lbs-course/2025/reading/qif.pdf) · [Kamenica and Gentzkow, *Bayesian Persuasion*](https://www.aeaweb.org/articles?id=10.1257%2Faer.101.6.2590)

## Open game-theoretic question

For a two-player benchmark take starting coins $(1,2)$, one point for sole survival and half a point for perpetual play. For each of the 15 real hands and each seat, seek a possibly mixed, equilibrium choice of imaginary pair, together with a play policy and an exploitability bound. Fake doubles add only one permission and can be enlarged to two distinct labels while retaining all future choices. Thus ten pure imaginary pairs per real hand suffice. Overlap with a real role can preserve a claim after losing or exchanging that real card.

There is a strategic distinction between disclosing the complete repertoire and keeping it secret during play. If the real roles stay fixed throughout a game and only actual claims are observed, replacing an overlapping imaginary role by a fresh role weakly expands the player’s strategy set. They can imitate every old claim and ignore the extra permission, with exactly the same observations for the opponent. Thus overlap is dispensable for maximizing the win payoff in that fixed-real-hand variant. In full Coup the simulation can fail after a card leaves the hand. For example, an imaginary Captain remains available to block theft after the real Captain is discarded, though a challenge now beats the block.

The rival learns from which claim you make, who challenges, what gets proved and which card is lost. For example, suspected Contessa blocks have a direct survival value on the last influence. A commitment distribution that makes such blocks common also changes the rival’s incentive to challenge. The full-game comparison must account for both effects. A two-player equilibrium benchmark and a best response to an observed table can give different distributions.

A general research target is the **minimum number of privately committed role labels needed to reproduce unrestricted bluffing value**. For a finite-horizon, two-player zero-sum benchmark, give just one player a budget of $k$ labels and leave the opponent unrestricted. The restricted player’s value is nondecreasing in $k$ by strategy inclusion. At five labels all role claims are available even after redraws. The substantive question is to characterize the least sufficient budget from the information sets and the histories that can be reached after deviations. A single initial choice must support contingent claims on mutually exclusive future branches. This links the problem to extensive-form strategy representation and strategic information revelation. [Koller, Megiddo and von Stengel, *Efficient Computation of Equilibria for Extensive Two-Person Games*](https://www.robotics.stanford.edu/~koller/papers/pubs.html) · [Aumann and Maschler, *Repeated Games with Incomplete Information*](https://mitpress.mit.edu/9780262011471/repeated-games-with-incomplete-information/)

One useful win-value bound holds in any finite version with payoffs in $[0,1]$. Start with an unrestricted strategy guaranteeing $v$. Couple it with a private opening menu of size $k$, allowing correlation with its private strategy randomization and starting hand. Suppose that against every opposing strategy the probability it ever calls for a role outside its current real hand and menu is at most $\delta$. Then a menu-restricted strategy guarantees at least $v-\delta$. Follow the coupled strategy until its first forbidden claim, then switch to any legal continuation. The two plays agree up to that event, which can cost at most one point. The bound includes opponent deviations, so estimating this frequency against just one equilibrium opponent would give a weaker certificate.

Checking the number of lies used on each realized path can miss a loss of value. In a one-round example, a uniform random event selects one of three absent roles, and the player earns one point if able to claim the selected role. Every play uses at most one lie. Committing to two roles before the event earns at most $2/3$, whereas unrestricted choice earns one. The menu couples decisions across mutually exclusive futures.

The concealment proof is mathematical prose with an exact rational computation. The full hidden-game commitment policy remains open.
