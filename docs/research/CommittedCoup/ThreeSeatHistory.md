# Reading a rehearsed bluff in one three-player game of Coup

A player takes Tax twice. They look nervous the second time. Should you challenge? Even while all six influence cards are hidden, two rivals can reasonably disagree on whether the claim is probably false. Later in the same kind of game there are positions where remembering the first tell changes the move that maximizes your guaranteed chance of winning. The third player matters because catching the bluff and letting the Tax stand leave you facing different opponents.

## One deal, three private stories

Fix clockwise seats A, B and C, with A first. Shuffle the fifteen-card base deck (three of each of the five roles), deal two hidden cards and two coins per player, and put the other nine cards in the court. Each player wants to be the sole survivor. Use Income, Foreign Aid, Tax, Steal, Assassinate, Exchange and Coup, with their usual costs, targets and counteractions. A coup costs seven and is compulsory starting a turn with ten or more. On a loss, the owner chooses a live card to turn face up. A claimant who proves a role returns it to the court, shuffles and takes a replacement. Exchange lets the player choose privately among their live cards and two draws. Follow the cited edition for challenge resolution and fee refunds. [Rikki Tahta, *Coup* rulebook, pp. 2–6](https://officialgamerules.org/wp-content/uploads/2025/02/Coup-Rulebook.pdf)

Use three conventions to make a mathematical game out of table play.

- **Rehearsal.** Immediately after the deal each seat privately chooses a set of up to three distinct imaginary two-card hands. They can randomize based on their actual hand and seat. A role they can play or claim as a block must occur in their *current* live hand or in an imagined hand. Only a live real card can prove a claim. Imagined hands occupy no cards in the deck, and stay fixed when their owner loses influence, exchanges, or redraws. One imaginary hand per player is the special case with cap one. These are restrictions on what players can sustain in their heads.
- **Delivery.** Every role declaration, including a block, produces one public nervous or steady tell before any challenge. A true claimant can choose the nervous probability in $[1/10,2/5]$, including by private mixing. A bluff with $k\ge1$ stories looks nervous with probability $b_k(\lambda)=1-(7/10)(1-\lambda)^{k-1}$. Draw fresh signal noise on every claim conditional on truth, load, and delivery. A nervous display can therefore come from a truthful player acting the part. Set $\lambda=6/7$ in the examples, giving $b_1=3/10$ and $b_2=9/10$. The rates model rehearsal difficulty; actual challenge or bluff success is determined by the other players' decisions. [Underlying rehearsal model](ResearchProgram.md)
- **Challenge timing and memory.** For definiteness, offer each other live player a public challenge opportunity clockwise from the claimant, stopping at the first challenge. On an unchallenged or proved action, offer the usual eligible blocks in clockwise order. A block has its own tell and challenge window; resume the pending action according to the rules, skipping eliminated seats. This is a fixed table protocol for a rulebook that lets any rival challenge. There is no separate talk signal. Players remember the public history from this deal and all their own cards, court observations, and private choices. There are no earlier matches. For indefinite play define utility as the indicator of eventual sole victory.

At a decision by seat $i$, a belief is a distribution over **compatible private histories**: who was dealt what, the private scripts, how real cards moved, and private choices still relevant to future play. Under a specified strategy profile, weight each compatible history by its without-replacement deal probability, subsequent draw probabilities, probabilities of the observed strategic choices (including passes), and the tell likelihoods. Normalize after conditioning on $i$'s private information. This also handles a player who chooses to Tax more often when bluffing. Multiplying tell likelihoods for a fixed hand across an Exchange or dropping the likelihood of an informative pass would generally give the wrong answer.

## With all six cards still hidden

Consider a pooled opening policy. A privately chooses one or two scripts with equal probabilities independently of the deal, including Duke in both cases; for example, use the imagined pair Duke–Ambassador and optionally add Assassin–Contessa. A takes Tax on their first two turns regardless of hand or first tell. A true Tax looks nervous at rate $a=3/8$. The others take Income and pass the first Tax regardless of cards or tells. These policies specify a reachable experiment inside the game. They are assumptions for inference, not an opening equilibrium.

Suppose the first Tax was steady and the second is nervous. If A holds Duke, the likelihood is $(1-a)a=15/64$. If A is bluffing twice, the likelihood is
$$
\tfrac12(1-b_1)b_1+\tfrac12(1-b_2)b_2=3/20 .
$$
The average is outside the product because A rehearsed once. For an observer holding $x$ Dukes, the number of possible unordered physical hands for A is $\binom{13}{2}=78$, of which $\binom{10+x}{2}$ contain no Duke. The other observer's cards are unknown and have already been averaged out.

| Observer’s own Dukes | Prior hands with no Duke | Posterior that second Tax is false |
| ---: | ---: | ---: |
| 0 | 45 of 78 | $48/103$, about 47% |
| 1 | 55 of 78 | $176/291$, about 60% |

Both private views can occur at the same table. This answers a question about truth while the players still hold their two opening cards. To turn the belief into a challenge decision one also needs the value of passing, including what the third player can do.

**How often does this bluff actually get through two opponents?** To give the success rate a precise meaning, suppose each observer challenges this second Tax exactly when they believe it more likely false than true. This is a specified response policy for the opening; the next section instead derives the challenge decision from winning the game. With steady then nervous, B challenges exactly when holding at least one Duke. C therefore learns from a public pass by B that two further non-Dukes are accounted for. If C holds $x$ Dukes, the prior no-Duke count for A becomes $\binom{8+x}{2}$ out of $\binom{11}{2}=55$. Weighting by $f=3/20$ and $t=15/64$ still makes C challenge exactly for $x\ge1$ ($28$ no-Duke pairs for $x=0$, $36$ for $x=1$, $45$ for $x=2$).

Consequently, conditional on an **actual bluff** and these two tells, the second Tax succeeds exactly when neither rival holds a Duke. There are three Dukes in the thirteen cards outside A's hand. Ignoring the ordering of the rivals' four cards gives
$$
\Pr(\text{Tax succeeds}\mid\text{false, steady then nervous})
=\frac{\binom{10}{4}}{\binom{13}{4}}=\frac{42}{143}\approx29.4\%.
$$
Change just the first tell to nervous. Even B with **zero** Dukes now assigns bluff probability $48/59$; holding one or two raises it further. Under the same policy the first observer always challenges, so an actual second bluff succeeds **0%** of the time. This is a within-deal reversal in bluff success while all six influence cards remain hidden.

Multiplying the two marginal no-Duke probabilities would give $(15/26)^2\approx33.3\%$. The four cards come from one deck. For another challenge policy, the success rate changes: one must average the probability B passes times C's probability of passing *given B's pass* over their joint private hands and the public tell. Tax has no block, so surviving both challenge opportunities suffices.

**Is that policy an equilibrium?** Only for some payoffs. Let a caught bluff cost the claimant a card and be worth one card to the challenger, let a wrong challenge cost the challenger $L$ cards, and let a Tax that stands cost each rival $K$ cards (three coins expressed in cards). [coup_challenge_instance.py](coup_challenge_instance.py) lists every pure equilibrium of this two-rival game for the history above. With $L=1$ the policy "challenge exactly when you hold a Duke" is the unique equilibrium, with survival $42/143$, only for $K$ below about $0.07$. Above that, equilibria appear in which one rival challenges whatever it holds and the bluff never survives, and beyond $K\approx0.21$ the Duke-holders-only policy is no longer an equilibrium at all. The thresholds are not stable: they are $0.61$ and $0.81$ when a wrong challenge costs 2, $0.29$ and $0.48$ in a 12-card pool, and $0$ with a stronger tell, so only the qualitative form is a result. Which rival volunteers is not fixed by the model.

**How often can a Duke-less claimant bluff it?** That depends on numbers this model does not know, so it is a calculator, not a number. [coup_bluff_calc.py](coup_bluff_calc.py) takes the deck, the number of Dukes, the hand size, the number of consecutive Tax claims, the rate at which a *true* claimant looks nervous, the rates and weights of a bluffer's persistent scripts, and the stakes (what a Tax that stands costs a rival, what a wrong challenge costs), and returns the equilibrium bluff frequency and the rivals' challenge probabilities. It also reports the largest regret over every history, rival and count, so a printed equilibrium is checked, and `--sensitivity` repeats it for other tell rates. A claimant with no Duke repeats the Tax with probability $\beta$; she is indifferent at the equilibrium, and the rivals mix only where a decision flips.

The tell rates are the assumption that matters, and the rates in the opening example ($3/10$, $9/10$, $3/8$) are placeholders from this note, not measurements. With them, at $K=1/10$ and a wrong-challenge cost of 1, the break-even bluff frequency is about $0.11$, and a rival holding one Duke challenges with probability about $0.23$ (first seat) and $0.11$ (second seat). Moving only the tell rates, the same deck gives $0.06$ when true claimants look nervous $27.5\%$ of the time, $0.18$ at $47.5\%$, $0.19$ when the bluffer's rates sit halfway to the true rate, $0.35$ when the tell carries no information, and $0.14$ when the bluffer has one script with the same mean rate (so persistence of the load lowers the sustainable bluff frequency). Other decks, hand sizes and numbers of claims all run, and the structure of which decision flips changes with the inputs; the script says when it can only report the cutoff. To use it at a real table, estimate the true-claimant rate and the bluffer rates from observed claims that were later revealed, and read off the output. Limits: three players, a caught bluff costs exactly one card, later play is ignored, a Duke-holder always takes the Tax, and nothing here has been compared with how people actually play.

**The structure behind the calculator.** Two laws hold for any deck and any tell rates, when the free-ride value of a caught bluff equals the capture value (1 card), and [BluffScaling.lean](BluffScaling.lean) proves them: (1) a rival's gain from challenging over passing is $(L-K)\,\ell_t\,[(1-q_C)\,z\,F - T]$ with the single odds scalar $z=(1+K)\,\beta\,(\ell_f/\ell_t)/(L-K)$, where $\ell_f,\ell_t$ are the history's likelihoods under a false and a true claim, $F,T$ the chances of the rival's holding and the claim being false or true, and $q_C$ the other rival's challenge probability. So the bluff frequency, the stakes and the tell enter every rival's decision only through $z$: the break-even bluff frequency scales exactly as $(L-K)/(1+K)$ (the $0.1331$ invariant is the same at every $K,L$ tried), and the challenge probabilities do not change with $L$. (2) A claimant who nets $g$ when a bluff stands and $-1$ when caught is indifferent exactly when the history-weighted chance of being caught is $g/(1+g)$; this pins the rivals' mixing, which is why raising $g$ raises both the bluff frequency and the challenge probabilities. [coup_bluff_laws.py](coup_bluff_laws.py) confirms both on the calculator. What is not yet a theorem: which decision flips at the cutoff (single rival or the two-rival volunteer's dilemma) and the ratio of the two rivals' mixing probabilities, which is near 2 but not exactly.

## A history that reverses a challenge

Here is a second example, again starting with an ordinary uniform opening deal. The policies in the prefix are public knowledge and exhibit two positive-probability histories. They allow exact calculation from the deck without assigning a convenient posterior by hand.

1. On the first turn around the table A and C take Income exactly with Captain plus either Duke or Assassin, and B takes Income exactly with Captain plus Assassin. Otherwise take Foreign Aid. Follow the branch with three Incomes. Everyone takes Income on each of the next four turns around the table. The coin counts are now $(7,7,7)$.
2. A coups B, B coups C, and C coups A. Each loses their Captain. All three are still alive, each now with one influence and zero coins. No card has been replaced. B holds Assassin. A and C each hold Duke or Assassin.
3. For five turns around the table, B takes unblocked Foreign Aid and C takes Income. A takes Income on the first four, then Tax on the fifth. Everyone passes that Tax irrespective of the tell. A uses the same fixed hidden load and truthful delivery policy as in the opening example, chosen independently at the deal. The coins are now $(7,10,5)$.
4. A takes Tax again, with all three seats alive. **B now decides first whether to challenge.** A can legally Tax at seven coins. If the action stands A reaches ten. B will have to coup on the very next turn. No action, pass, or discard in the specified prefix selects on A's load or on the first tell.

Write $D$ for Duke and $S$ for Assassin. Given the prefix before tells, the ordered live cards of (A,C) have relative weights $DD:DS:SD:SS=6:6:6:2$. Once the three Captains and B's Assassin are accounted for, the two ordered draws are from three Dukes and two Assassins, conditional on drawing those roles. The factors for the Captain positions and the undealt cards cancel.

### What can B actually win?

| B's decision on A's Tax | Condition under which B can force sole victory |
| --- | --- |
| Challenge | A holds Assassin |
| Pass, then coup A if both opponents remain | C holds Duke |

**Proof.** On a false Tax, a challenge eliminates A and B immediately coups C. On a true Tax, A can prove Duke and eliminate B. If B passes and C challenges, one opponent falls and B can coup the other; C can always decline to intervene. With no challenge, B must coup. Targeting C leaves A with ten coins and a compulsory winning coup against B. Targeting A leaves B, a real Assassin with three coins, against C, who acts next with five coins.

If C is Assassin, C can assassinate B and challenge any Contessa block. If C is Duke, B passes on Tax, challenges any Steal, Exchange or Assassinate, and assassinates C on B's next turn if C survives. C cannot coup with five or prove a Contessa block; B challenges such a block. General income actions also leave B able to assassinate. These responses give B one policy that wins throughout the Duke case. C can force B's loss in the Assassin case, and A can prove a true Tax throughout. Thus the table gives exact conditional **security payoffs** against arbitrary opposing continuations. C passing on Tax is individually rational too: intervening has no chance of beating B's forced coup. A rival deliberately throwing a game could of course give B more.

Let $w_{xy}$ be the unnormalized posterior mass of the world with A holding $x$ and C holding $y$. Challenge wins on $SD,SS$ and pass wins on $DD,SD$. The worlds with different roles cancel in the comparison. The exact decision is therefore
$$
\text{challenge strictly improves B's guaranteed win probability}
\quad\Longleftrightarrow\quad w_{SS}>w_{DD}.
$$
Equivalently, compare the probability A is bluffing to the probability **C is Duke**. There is no universal one-half bluff threshold here.

### Two tells, one fixed rehearsal choice

Let $t$ and $f$ be the likelihoods of the tell history on two true and two false Taxes respectively. The four masses become $(6t,6t,6f,2f)$, so the criterion is $f>3t$. The following are probabilities of **B winning the whole deal**, conditional on reaching the decision and observing the stated history.

| First Tax → current Tax | Challenge | Pass | B's strict choice |
| --- | ---: | ---: | --- |
| Steady → nervous | $32/107$ | $123/214$ | Pass |
| Nervous → nervous | $32/47$ | $63/94$ | Challenge |
| Only current nervous tell retained | $16/31$ | $39/62$ | Pass |

For two nervous tells $t=9/64$ and $f=(b_1^2+b_2^2)/2=9/20$. For steady then nervous, $t=15/64$ and $f=3/20$. In the last row $t=3/8$, $f=3/5$, because the first tell is forgotten. Notice that even a **greater than 50%** chance of catching the bluff in that row is insufficient. Passing leaves B an even better chance. Conditioning only on reaching this example before seeing either tell, remembering the earlier tell gains $9/3200$ in expected win probability: only nervous–nervous switches the optimal decision, with probability $423/1600$ and gain $1/94$.

**How much does the revealing opening policy matter?** The late-game example knows the two remaining roles exactly from the prefix. The decision reversal survives small errors in that inference. At a fixed B information set, changing the posterior over compatible hidden histories by total variation $\delta$ changes each of B's two security payoffs by at most $\delta$. For every fixed continuation profile this follows because the victory indicator lies in $[0,1]$; taking infima over rival plans and suprema over B's plans preserves the bound. Thus the difference of the two security payoffs moves by at most $2\delta$. The smaller strict margin in the table is $1/94$, so any perturbation of **each conditional posterior** by less than $1/188$ preserves both choices. In particular all otherwise legal prefix actions can be assigned sufficiently small positive tremble probabilities: each displayed history has positive probability before perturbation, and its finite-history Bayes numerator and denominator vary continuously. This tolerance concerns beliefs *at the decision*. It gives no uniform bound on the effect of an opening mistake after conditioning on a rare history.

**Why a fixed internal story matters.** A model drawing a fresh rehearsal load on every bluff has the same one-claim nervous probability $m=3/5$. But on nervous–nervous it predicts $f=m^2=9/25$. It recommends **passing** ($267/406$ versus $128/203$ for challenging), the opposite of the correct decision for a fixed private load. In general, with truthful rate $a$ constant and random persistent false rate $b$, the two-nervous likelihood is $m^2+\operatorname{Var}(b)$. Thus whenever
$$
m^2 < 3a^2 < m^2+\operatorname{Var}(b),
$$
the two models give opposite strict recommendations despite identical one-claim tell frequencies. This uses the specified pooling policies and unchanged private card between the Taxes. Strategic selection and redraws enter through the full history likelihood above.

## What remains open

The game specification starts at the deal. The first calculation concerns all six live cards; the security theorem concerns a later reachable information set. A natural full-game problem is to compute, for each of the 15 unordered opening hand types and each seat, which private repertoires can have positive probability in a sequential equilibrium, and which are required across equilibria. For a finite computational target one can settle surviving seats equally after 60 completed turns and report this convention separately from ordinary indefinite Coup. Even on that target, the prefix policies used here would need sequential incentive checks before calling any of them an equilibrium opening.

For the broader economic research program lifted from these examples — covering bounded memory, correlation neglect, brand adherence, strategic opacity, and scarcity-driven pass cascades — see [BoundedRationalityProgram.md](BoundedRationalityProgram.md), and for the standalone five-stage game-to-conjecture methodology note see [Methodology.md](Methodology.md).

The [Lean companion](ThreeSeatHistory.lean) checks the two observers' posteriors, the second observer’s decision after a pass and the six-card bluff success rate, the cancellation of the mixed-role worlds, the strict decision reversal, and the persistence correction. Reachability and the winning continuations are proved above. Run `python3 tools/mathlib/verify.py` from the repository root to replay the companion.
