# What does a second match tell you about a Coup rival?

Suppose a rival claims Captain, looks nervous, and you let the Steal stand. If the rest of the hand exposes a Contessa, you have learned something about **how this rival delivers a bluff**. Can a strategic rival protect that information by passing up profitable bluffs? In the endgame below the first such observation changes optimal play in the very next match. For two fixed skills on opposite sides of the challenge threshold, the rival earns only a bounded total advantage from keeping their skill private. Across arbitrarily close skill levels, the worst-case total advantage grows as the square root of the number of matches.

## The repeated position

Play the [last-influence Steal position](README.md#an-exact-win-probability-in-a-coup-endgame) repeatedly, keeping seats fixed. The claimant acts first with five coins and one hidden card. This is Captain with probability $p$ and Contessa with probability $F=1-p$. In either case their committed repertoire permits Captain. The defender holds Assassin with seven coins and has neither Captain nor Ambassador available to claim. Each match starts from a fresh independent draw from this specified endgame prior. Ordinary coups cost seven and are compulsory from ten. For definiteness score an unfinished match after 18 turns as half a win for each player. Both security strategies below force a terminal outcome well within that limit against any deviation.

The claimant privately knows a persistent parameter $\theta\in\{-,+\}$ with public prior $\pi_-,\pi_+>0$ summing to one. **After** a false Steal is declared, its public tell is nervous with probability $b_\theta$, otherwise steady. Conditional on skill, each such draw is fresh. On a true Steal the claimant chooses any nervous rate in $[\ell,h]$. They may use their entire history to choose the action and truthful delivery. The defender sees public actions, tells, proofs and face-up losses, remembers the matches, and maximizes expected wins. Write $V_T$ for the claimant’s zero-sum value in mean wins over $T$ matches. Every match counts, including one thrown to conceal skill.

The two-match example uses $p=3/5$, $[\ell,h]=[1/10,2/5]$, $b_-=3/10$, $b_+=9/10$, and equal skill odds. These are illustrative parameters. They can come from the [two-script delivery law](ResearchProgram.md) at the same rehearsal load with respective skill parameters $\lambda=0$ and $6/7$. Fix the scripts within each match and make Captain available to every Contessa. Other physical randomness is independent of skill. This isolates learning across opponents’ repeated appearances in the same position. Choosing an opening repertoire for a full Coup deal remains open.

### Why the defender can observe a bluff after passing

| Claimant’s hidden card | Challenge Steal | Pass, then assassinate and challenge any Contessa block |
| --- | --- | --- |
| Captain | Proves Captain and wins | Loses last influence |
| Contessa | Loses last influence | Can prove Contessa and win |

After a successful Steal the claimant has seven coins and the defender five. If the defender leaves the claimant alive and spends the turn on anything other than assassination, the claimant can coup. After an alternative opening the defender can coup immediately, or challenge a false assassination. This proves an upper bound even if a player chooses a losing continuation. Against the displayed defense, **every attempted Steal exposes the claimant’s original card** through a proof or a last-influence loss. A Contessa who concedes assassination still turns face up. The argument uses the exposed card and the earlier tell. It does not infer a card just from who won.

For the converse bound take the following claimant strategy in every match. Always Steal, use $h$ for true delivery, block a passed Steal’s ensuing assassination only with real Contessa, and take an available winning coup. Use the same truthful delivery at both skill levels on every later claim. Against this strategy the joint observation (card, Steal tell) contains all the skill information obtainable in that match. Conditional on the pair, one can simulate the remaining play using the opponent’s strategy and skill-independent randomness. Thus giving the defender this pair after *every* match is a valid lower-bound test even for alternative defenses that reveal less. The physical comparison and the control of extra tells are needed for interpreting a calculation on four feedback labels as a Coup result.

## One match with and without skill information

Put $U=ph$ and $r=U/F$. Assume $0<F<1$, $b_-<r<b_+$, and $p(1-h)\ge F(1-b_-)$. The last condition makes a steady Steal at least as likely to be true as false under the always-Steal strategy, at both skills. Write $P$ for passing on every Steal and $N$ for challenging just nervous Steals, both followed by the defense above.

If the false rate is known to be $b\in[b_-,b_+]$, the value is
$$
v(b)=\min\{F,\, U+F(1-b)\}=F-F(b-r)_+ .
$$
Indeed, against the stated claimant strategy the defender can minimize separately at each tell. Passing concedes the false mass and challenging concedes the true mass. Passing on steady minimizes there. On nervous the defender chooses the smaller of $Fb$ and $U$. Conversely, against *any* claimant, $P$ concedes at most $F$, and $N$ concedes at most $U+F(1-b)$. These bounds allow either type to skip the Steal. The same proof with prior-weighted masses gives $V_1=v(\pi_-b_-+\pi_+b_+)$. Write $\bar v=\pi_-v(b_-)+\pi_+v(b_+)$ for the value if both players knew the skill. In the example $v(b_-)=0.40$, $v(b_+)=0.28$, $V_1=0.40$, and $\bar v=0.34$.

## An exact saddle for two matches

**Theorem 1.** With the example parameters, $V_2=491/1250=39.28\%$. The defender passes in match one. In match two they challenge nervous Steals precisely if the first Steal was a **verified nervous bluff**. On every other first-match history they pass. The always-Steal claimant strategy above is optimal against this defense and secures the value against arbitrary defenses.

**Lower bound.** Under this claimant strategy the first match gives at least $0.40$. The defender can use even the full card-and-tell feedback allowed above. A real Captain’s tell has the same distribution at either skill. A verified nervous bluff has probability $0.24$ and changes the odds of the higher false nervous rate to $3:1$. Another bluff then looks nervous with probability $0.75$, so $v(0.75)=0.34$. A verified steady bluff gives higher-rate probability $1/8$ and predictive rate $0.375$. After that observation or a Captain, the next match gives at least $0.40$. Hence the two-match mean is at least $(0.40+0.40-0.24\cdot0.06)/2$.

**Upper bound.** In match one the displayed defender always defeats a Captain and subsequently uses $P$. A Contessa who skips the Steal loses and faces $P$ next. A Contessa who attempts can earn at most one win, with $N$ next exactly on a nervous tell. Conditional on each skill the upper bound on **total** wins is therefore
$$
pF+F\max\{F,\ 1+b_\theta[U+F(1-b_\theta)]+(1-b_\theta)F\}.
$$
Averaging over the two skills and dividing by two matches gives $491/1250$. This maximum allows intentional withholding, and the proof-or-discard rule covers deliberately losing after a false Steal. If the defender must ignore previous matches, always passing and always stealing certify exactly $40\%$ for every horizon. The gain from memory in the two-match example is **0.72 percentage points** for the defender.

## Long series with strategically missing observations

**Theorem 2.** For the two-rate family above let $d_\theta=|b_\theta-r|$ and
$$
\rho=\sqrt{b_-b_+}+\sqrt{(1-b_-)(1-b_+)}.
$$
For every $T\ge1$,
$$
\frac{V_1-\bar v}{T}\ \le\ V_T-\bar v\ \le\
\frac{\sqrt{\pi_-d_-\,\pi_+d_+}\,(1-\rho^T)}{T(1-\rho)}.
$$
The strict crossing and positive priors give $V_1>\bar v$ by the kink in $v$. The two distinct square-root Bernoulli probability vectors have unit norm, so their inner product $\rho$ is strictly less than one. Thus the mean advantage of private skill is of exact order $1/T$. In the example the limiting mean is **34%**, compared with **40%** if the defender cannot use previous matches.

**Proof.** The same claimant strategy secures $V_1$ in the first match and at least $v(b_\theta)$ conditional on skill in every subsequent match, even if the defender has identified the skill. This gives the lower bound.

For the upper bound, keep the string $w$ of tells on verified false Steals. Let $L_\theta(w)$ be its likelihood under independent Bernoulli draws of rate $b_\theta$, with nervous coded as one. Before each match compare the scores $\pi_\theta d_\theta L_\theta(w)$. Use $P$ if the lower-rate score is larger or tied, otherwise use $N$. Afterward append the tell if a false Steal occurred. These rules ignore elapsed time and work at every horizon. The scores need not equal posterior odds from the actual game. A strategic claimant can select when to bluff.

Fix a skill and a pre-match history; write $q\le F$ for the conditional probability of an attempted false Steal. A fresh card and the bound on truthful delivery imply that the claimant can earn at most $q$ against $P$, or $Fr+q(1-b_\theta)$ against $N$. Using the correct response for the skill costs at most $v(b_\theta)$. For the wrong response the respective *excess* win bounds satisfy
$$
Fr+q(1-b_-)-F\le q(r-b_-),\qquad
q-F(r+1-b_+)\le q(b_+-r).
$$
The slacks are $(F-q)(1-r)$ and $(F-q)(r+1-b_+)$ respectively. In expectation a wrong choice can therefore be charged $d_\theta$ **per attempted bluff**. A long stretch with no attempts cannot accumulate positive excess through the lack of observations alone.

Pre-generate the independent diagnostic bits at each skill and consume the next one only after a bluff is attempted. For the $(j+1)$st attempt to incur a charge, that attempt must occur by $T$ and the rule must misclassify the skill on the first $j$ bits. Dropping the occurrence condition gives an upper bound even if the claimant withheld attempts strategically. Averaged over the prior, the expected charge at that index is at most
$$
\sum_{|w|=j}\min\{\pi_-d_-L_-(w),\,\pi_+d_+L_+(w)\}
\ \le\ \sqrt{\pi_-d_-\,\pi_+d_+}\,\rho^j.
$$
The inequality uses $\min(x,y)\le\sqrt{xy}$ and factors the sum over independent binary coordinates. Sum over $j=0,\ldots,T-1$ and divide by $T$. This comparison uses likelihoods on the pre-generated sequences; conditioning them on the claimant having supplied $j$ samples could bias the calculation.

## Without a known separation between bluff rates

What if the defender only knows that a rival has some persistent rate, with plausible rates arbitrarily close to the challenge threshold? The rate of learning changes. The following upper bound uses a single policy even when the list of rates and their prior are unavailable to the defender.

**Theorem 3.** Fix $0<r=ph/F<1$. Allow any finite prior on rates $b$ satisfying $p(1-h)\ge F(1-b)$ throughout its support, and put $\bar v=\mathbb E[v(b)]$. For every $T\ge1$,
$$
0\le V_T-\bar v\le\frac{1+\sqrt{T-1}}{T}.
$$
For the *fixed physical endgame* with $p=3/5$ and $h=1/3$, for each $T$ there is an equally weighted two-rate prior such that
$$
V_T-\bar v\ge\frac{F}{16\sqrt T}.
$$
Consequently the worst-case gap over priors has order $1/\sqrt T$. The prior in the lower bound is allowed to vary with the horizon. Each fixed pair strictly straddling the threshold still satisfies Theorem 2.

**Upper bound.** Challenge nervous Steals when the sample mean on verified bluffs exceeds $r$, otherwise pass. Pass with an empty sample. With true rate $b$ write $d=|b-r|$. On the pre-generated string of length $j\ge1$, a wrong decision implies $d\le|\widehat b_j-b|$. Dropping the occurrence condition as in Theorem 2, the expected charge on attempt $j+1$ is at most
$$
d\,\Pr_b(\text{wrong at }j)\le\mathbb E_b|\widehat b_j-b|
\le\sqrt{b(1-b)/j}\le 1/(2\sqrt j).
$$
The empty string costs at most one. Since $1/(2\sqrt j)\le\sqrt j-\sqrt{j-1}$, the sum is at most $1+\sqrt{T-1}$. The usual always-Steal claimant guarantees the oracle benchmark. The estimator can take many attempts to identify the side of the threshold. When it does so slowly the cost per error is proportionally small.

**Lower bound.** Here $r=1/2$. Take $b_\pm=1/2\pm\varepsilon$ with $\varepsilon=1/(4\sqrt T)$ and use the same always-Steal claimant. Give the defender one independent sample from the skill's Bernoulli law **after every match**, even a match with a real Captain. This augmented observation can simulate the original histories: draw the card independently, use that sample as the Steal tell on a bluff, and generate all other tells and actions as under the fixed claimant. Include the card in the augmented feedback. Independent cards and randomization add no ability to distinguish the skills.

Before match $j+1$, the defender's intended response *if the next tell is nervous* is a randomized test on at most $j$ independent samples. Passing on a nervous tell at $b_+$, or challenging one at $b_-$, concedes exactly $F\varepsilon$ more **unconditional match equity** than the oracle’s response on that tell. Any departure from passing on steady can only add to this excess. The mean error probability of any binary test with equal priors is at least $(1-\mathrm{TV})/2$, by summing the smaller likelihood at each possible history.

For probability masses $P,Q$, writing $A=\sum_w\sqrt{P(w)Q(w)}$, Cauchy–Schwarz on $|\sqrt P-\sqrt Q|(\sqrt P+\sqrt Q)$ gives $\mathrm{TV}(P,Q)\le\sqrt{1-A^2}$. The affinity of the two $j$-sample laws is $(\sqrt{1-4\varepsilon^2})^j$ by independence. Therefore
$$
\mathrm{TV}\le\sqrt{1-(1-4\varepsilon^2)^j}\le2\varepsilon\sqrt j\le1/2\qquad(0\le j<T),
$$
using Bernoulli's inequality. Even this better-informed defender guesses the wrong nervous response with probability at least $1/4$ at every index, costing at least $F\varepsilon/4$ in mean win equity. This proves the claimed lower bound against all defenses.

## Scope and verification

The repeated-game framework and the square-root likelihood bound have classical precedents. The game-specific step is the charge per attempted bluff. It is what permits payoff learning from strategically censored tells. If the defender cannot verify the card after passing, or if the claimant can draw a tell *before* deciding to claim, that step and the sample-string argument require a new proof. Variable rehearsal loads across matches and skill-dependent choice of an opening repertoire remain open. [Aumann & Maschler, *Repeated Games with Incomplete Information*](https://mitpress.mit.edu/9780262011471/repeated-games-with-incomplete-information/) · [Kailath, *The Divergence and Bhattacharyya Distance Measures in Signal Selection*](https://doi.org/10.1109/TCOM.1967.1089532)

The [Lean companion](RivalHistory.lean) checks both rational certificates for the two-match calculation, the two real-valued charging inequalities, the likelihood-overlap induction, its finite geometric sum, the telescoping inequality and the product-affinity loss bound. The sampling and testing arguments of Theorem 3 are given above. The reduction from physical Coup play, the strategy coupling at selective attempt times, and the game-value conclusions from those ingredients are proved in this note. Run `python3 tools/mathlib/verify.py` from the repository root to replay the companion.
