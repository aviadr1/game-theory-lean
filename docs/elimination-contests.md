# When does catching a bluff make further attacks worthwhile?

A successful challenge can do more than eliminate a rival. It can put outright victory within reach of a player who previously had too few attacks to eliminate everyone. The number of rivals left beyond their reach determines how large this effect can be. [Lean proofs](../GameTheory/EliminationContest.lean)

## The contest

There are $n$ survivors, one unit prize, and one pivotal checker. If everyone passes forever, each remaining survivor has the same chance of winning. A challenge to a bluff eliminates the claimant. A challenge to a truthful claim eliminates the checker, who receives zero. Passing on the claim eliminates nobody. Each check is free and uses no attack capacity.

In the continuation, the checker can voluntarily eliminate up to $k$ distinct rivals, one per turn, at a cost $c\geq 0$ in units of prize utility per elimination. Opponents pass, survivors get repeated turns, and there is no discounting. This continuation also describes a game in which only the checker has attack rights and opponents cannot acquire them. The case $0\leq k\leq n-2$ permits the checker to spend the same budget after either outcome. The prize allocation sums to one. Attack costs are paid separately.

## Which deviations can break perpetual passing?

A deviation with $j$ attacks pays $U_n(j)=1/(n-j)-jc$. Its improvement over passing is

$$
U_n(j)-U_n(0)=j\left(\frac{1}{n(n-j)}-c\right).
$$

The average gain per attack increases with $j$. Once this expression is positive, spending the rest of the budget improves it further. The maximum is therefore $V_n=\max\{1/n,\,1/(n-k)-kc\}$. Randomizing the number or timing of attacks cannot improve on the best attainable count.

For $1\leq k<n$, perpetual passing withstands every unilateral deviation exactly when $c\geq 1/[n(n-k)]$. In the symmetric version where each player initially has this budget and everyone else always passes at every history, this is the exact Nash condition for the all-pass profile from the initial state. For $k>1$, checking only the deviation that attacks once and then passes gives a weaker condition. This result leaves open which other equilibria terminate. [Lean, `all_pass_iff` and `payoff_le_best`](../GameTheory/EliminationContest.lean)

## How low can the challenge cutoff go?

Write $p$ for the checker's posterior probability of a bluff. Passing pays $V_n$ and challenging pays $pV_{n-1}$. With zero attack capacity, checking strictly improves the payoff exactly when $p>(n-1)/n$. A successful check alone gains $1/[n(n-1)]$, while a mistaken check loses $1/n$.

For arbitrary capacity, put $r=n-k$, the number of survivors if the checker passes and then uses every attack. The sharp bound over all nonnegative costs is

$$
\exists c\geq 0:\quad pV_{n-1}>V_n
\quad\Longleftrightarrow\quad
p>\frac{r(r-1)}{n+r(r-1)}.
$$

To see why, compare the same $j$-attack plan before and after a successful check. Its costs cancel. Its prize gain is $1/[(n-j)(n-j-1)]$, largest at $j=k$. Hence $V_{n-1}\leq V_n+1/[r(r-1)]$, while $V_n\geq 1/n$. At $c=1/(nr)$ both bounds hold with equality. The strict inequality matters at the cutoff, where the best cost gives indifference. [Lean, `marginal_elimination_bound` and `attainable_challenge_iff`](../GameTheory/EliminationContest.lean)

The formula gives three scaling regimes. When $r/\sqrt n\to\infty$, even the lowest attainable posterior cutoff tends to one. When $r/\sqrt n\to a$ for $0<a<\infty$, it tends to $a^2/(1+a^2)$. When $r/\sqrt n\to0$, it tends to zero. This last regime requires enough capacity to eliminate almost the whole field. A fixed budget as $n$ grows lands in the first regime. These limits follow directly from the checked finite formula.

## Does the claimant change their behavior?

Take a single claim opportunity. The two claimant types are equally likely. The genuine type always claims. Relative to silence, a false type gains one utility unit on acceptance and loses one on detection. These are normalized claimant preferences, separate from the checker's prize and costs. Let $x$ be the false type's probability of claiming and $y$ the probability of checking on a claim. Bayes' rule gives posterior $x/(1+x)$.

With $n\geq 3$, $k=n-2$ and $c=1/[2(n-1)]$, the unique equilibrium of this two-decision game changes as follows.

| Checker continuation | False type's claim probability $x$ | Check probability $y$ |
| --- | ---: | ---: |
| No follow-up attacks | $1$ | $0$ |
| Follow-up attacks available | $2(n-1)/(n^2-2(n-1))$ | $1/2$ |

In the second row, $V_n=1/n$ and $V_{n-1}=n/[2(n-1)]$. A mixing false type requires $y=1/2$, and the checker mixes precisely when the posterior equals $V_n/V_{n-1}$. The formal proof also rules out boundary equilibria in each row. This is a designated-checker game. It does not derive participation by several strategic volunteers. [Lean, `claim_equilibrium` and `equilibrium_reversal`](../GameTheory/EliminationContest.lean)

## What transfers to Coup?

The last-influence Contessa block is a direct example of limited liability. Given a genuine assassination at the block decision, a defender without Contessa loses by conceding or by being caught. An accepted block with positive continuation value strictly improves on conceding whenever it has positive probability. If every block is checked, the defender is indifferent. The repo already contains the game-specific argument. [Coup endgame](../Games/Coup/Endgame.lean) · [Rulebook](https://bghub.org/r/coup.pdf)

The survivor lottery, exclusive attack capacity and per-attack utility cost are abstractions. In Coup, turn order, coins, hands and future targeting can give survivors different continuation values. The ten-coin rule forces an individual action at the start of a funded turn. Players can keep requesting Foreign Aid below ten while rivals block and everyone declines to challenge. This legal path disproves a guarantee of termination for every play. Whether such a path can be sustained in equilibrium is a separate incentive question. [Coup rules in Lean](../Games/Coup/Rules.lean) · [Rulebook](https://bghub.org/r/coup.pdf)

## Publication assessment

The one-shot payoff ratio and the last-life dominance argument are supporting lemmas. Decentralized volunteering, limits on collectible penalties and incentives to harm rival contestants all have established literatures. Strategic abstention already appears in work on duels. [Diekmann on volunteering](https://www.mimuw.edu.pl/~tplatk/game2019/Project1/VD0.pdf) · [Shavell on limited liability](https://laweconcenter.law.harvard.edu/wp-content/uploads/2024/11/Shavell_12.pdf) · [Chowdhury and Gürtler on sabotage in contests](https://link.springer.com/article/10.1007/s11127-015-0264-9) · [Kehagias on duels](https://www.mdpi.com/2073-4336/14/5/62)

Berentsen, Brügger and Loertscher already show how letting one competitor accuse another changes equilibrium cheating. Their two-agent model gives a controller the testing decision. Here the number of remaining competitors changes the private return to a successful check. [On cheating, doping and whistleblowing](https://doi.org/10.1016/j.ejpoleco.2007.12.002)

The sharp bound is a candidate for a short research note. Its dependence on remaining attack capacity is falsifiable, and its proof identifies the assumption that matters most. A successful checker retains attack rights that competitors cannot or will not use against them. A stronger theory paper would determine whether the bound survives credible retaliation and voluntary checker selection. If every survivor again has the same continuation value after a challenge and the full prize is distributed with no further costs, symmetry already restores the one-shot threshold. A claim of priority for the sharp bound needs a closer comparison with models of dynamic elimination contests. [Two-stage elimination games](https://www.sciencedirect.com/science/article/abs/pii/S0304406823001040)
