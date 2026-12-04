# Which opening hand would you choose in three-player Coup?

**Duke + Captain or Duke + Assassin?** Both can open with Tax and go from two coins to five. Captain protects that money from theft and can take coins from a rival. Assassin can threaten an influence on the next turn. Compare these hands by asking first what a target can block, then how often each hand can win a specified game.

For a proof project that also applies to poker, Battleship or Liar’s Dice, see [five questions about hidden information](#five-questions-about-hidden-information).

## Warm-up · Can your target block?

Pick a rival before the first action. You see your two cards and have no other evidence. Of the 78 equally likely two-card hands that rival could hold, how many give them no truthful block?

| Your hand | Action you might later take | Target hands with no blocker |
|---|---|---|
| Duke + Captain | Steal | 28 of 78. Five cards among the remaining thirteen can block theft (two Captains and three Ambassadors). Choose both target cards from the other eight. |
| Duke + Assassin | Assassinate | 45 of 78. Three Contessas remain, so choose both target cards from the other ten. |

These are opening-deal probabilities. You still need three coins to assassinate. A later exchange, a challenge, or choosing a target because of something they said changes the calculation. Lean checks both counts. **Challenge:** prove `BlockCountFormula` for every pair of distinct observer cards and every action in the rules. A proof should also cover actions with no blocking role. [Statement and worked cases](OpeningHands.lean)

## Open question · Which hand wins most against two honest rivals?

Here is one reproducible benchmark. Play classic Coup with three seats in clockwise order, two starting coins apiece, and a uniform deal conditional on your starting hand. All three players know the policies below. All action and block claims are honest. Nobody challenges.

- On their turns the rivals choose Coup if they have at least seven coins, Tax if they hold Duke, and Income otherwise. They target the next living seat clockwise. Each rival takes every truthful block available. Resolve competing blocks clockwise from the actor. A rival that can block Steal with either role uses Captain.
- When losing influence, a rival keeps the first available role in this order: Duke, Captain, Contessa, Assassin, Ambassador. Your choices of actions, targets, blocks, discards and exchange returns may depend on everything you personally observed. Private court draws use uniform sampling without replacement.
- Stop after 18 completed player turns, counting a blocked action as a turn and skipping eliminated seats. Score one if you are the sole survivor by then and zero otherwise.

**Submission:** for each of the 15 unordered hands and each of the three seats, compute the maximum expected score over your honest strategies. Report ties and give a checkable upper bound as well as a strategy attaining it. Does Duke + Captain ever strictly outperform Duke + Assassin? Which hands share first place? A solver must make the same choice at histories that look identical to the player. A different opponent or timeout policy defines a new benchmark.

## Counterexample · Can a hand win against every honest table?

**Duke and Assassin can lose before their owner gets a second turn.** Sit third. Give each rival an Assassin and an Ambassador. Both take Income, going from two coins to three. You can collect Tax on your turn. Your starting two coins cannot pay for an assassination (three) or a coup (seven). Both rivals now pay three to assassinate you. You have no Contessa.

Even if you alone may lie, this deal can beat you. Give the rivals a public policy anyone could follow: block theft with Ambassador, challenge your Exchange and Contessa claims, and let your other claims stand. You cannot steal their assassination money or acquire a Contessa by Exchange. Calling a real Assassin costs you influence. Neither rival needs to see your cards to follow this policy. These examples use the classic 15-card deck and the ordinary sequential turn order. [Coup rulebook, pp. 3–7](https://bghub.org/r/coup.pdf)

### A counterdeal for each hand

Call a hand *perfect in a seat* if its holder has a strategy that wins from that seat against every legal rival deal and every pair of rival strategies, with probability one over shuffles. In the honest game every claimed action and block requires the actual role. Players may still challenge, choose targets, or decline to block. Assume everyone starts with two coins and two influence.

**Under this definition, all 15 opening hands fail in each of the three seats.** The rivals can choose the same target. They need no communication and have no obligation to help that target win. A single legal deal and a positive-probability losing branch suffice against a claimed guarantee.

| Your hand | Give each rival | Their plan |
|---|---|---|
| Duke–Duke, Captain–Captain, or Assassin–Captain | Assassin and Ambassador | Income, then assassinate you. Block theft with Ambassador. |
| Any of the other 12 hands | Duke and Captain | Tax twice, then coup you. Block theft with Captain while available. |

In the first row you have neither Contessa nor Ambassador. The rivals never challenge your claims, so you cannot change cards by proving one. You have at most two turns before the second assassination, even moving first. You cannot pay for an attack on your first turn. If you assassinate on your second, a rival still has two influence and keeps Assassin. If you steal instead, the rival can block. Thus both strikes can land.

In the second row each rival can go from two coins to five to eight. A coup needs seven and has no defense. Even moving first, you have at most three actions before the second coup. You cannot attack on the first. To attack on both remaining turns would require at least six coins, while one funding action gets you to at most five. One hit leaves its target alive. A rival hit early keeps Duke until the second Tax.

Could you take away the coup money? Until you hit a rival, both can block Steal. The only possible sequence in time is to fund on your first turn, assassinate on your second to make a rival discard Captain, then steal on your third. That takes both Assassin and Captain. This hand is already in the first row. Exchanging to acquire either role would take a fourth action. The rivals never challenge your claims. If you challenge theirs, consider the legal shuffle that redraws the role just shown each time. This finite sequence has positive probability and each failed challenge costs you influence.

The Lean module checks that every counterdeal in the table fits the three-copy limit for every role. The turn-by-turn argument above is a paper proof. Certifying the whole argument requires a sequential model that processes blocks, challenges, redraws and influence loss. The repository's existing three-player standoff uses simultaneous choices in a specific endgame. [Opening-hand checks](OpeningHands.lean) · [Three-player standoff](ThreePlayer.lean)

## If only you bluff, what should you claim?

Consider a genuine assassination that reached the block decision. You have one influence and no Contessa. Passing eliminates you. A false Contessa block eliminates you if challenged and lets you continue if everyone accepts. For the objective of winning this game, bluffing weakly dominates passing. It strictly improves your win probability whenever the block can stand and you can subsequently win. With two influence, passing normally costs one card, while a caught false block can cost both. [Repository endgame calculation](Endgame.lean) · [Coup rulebook, pp. 6–7](https://bghub.org/r/coup.pdf)

For an opening lie, honesty alone leaves a crucial input unspecified. How often do the two rivals challenge *you*? Against two rivals who always accept Tax, a false Duke gets you from two coins to five. Against two who challenge every opening Tax, the same lie loses influence and earns nothing. A study can specify who knows you may lie, each rival's challenge and targeting policy, and whether the utility is winning the game or simply gaining coins. These choices give distinct, reproducible best-response questions.

## When do you learn something without tells?

| What you observe | What follows |
|---|---|
| Between your hand and the face-up dead cards, you can account for all three Dukes. | A different player's Duke claim is certainly false at that moment. |
| A known-honest player takes Tax. | They hold Duke at the time of the claim. A player who sometimes bluffs requires a model of how often each hand claims Tax. |
| A player shows Duke to win a challenge and returns it to the court for a replacement. | You know their **old** hand held Duke. If you hold the other two Dukes, they have one live card and there are nine cards in the court before the return, their replacement is Duke with probability **1/10**. |
| An Ambassador exchange goes through. | The exchanger privately sees two court cards. Other players see neither the choices nor whether the original hand changed. |

For a numerical example, suppose you look down at Duke and Assassin. A named rival has 78 equally likely physical hands drawn from the remaining 13 cards. Exactly 23 contain a Duke. Suppose at their first opportunity they always take Tax with a Duke and do so one quarter of the time without one. On seeing Tax, your probability that they hold Duke rises from **23/78** to **92/147**, since the likelihood weights are 23 and 55/4. If they claim Tax equally often with either kind of hand, that same utterance leaves the prior unchanged. [Lean check of the counts](OpeningHands.lean)

## What has been studied?

| Work | What it contributes to these questions |
|---|---|
| Yang, Shi & Han, *Player Psychology and Decision-Making in Card Game COUP* (2026) | In eight human play sessions, roughly three quarters of early Duke bluffs succeeded. A useful hypothesis for testing against a larger sample, with success measured as getting the Tax through. [Study](https://escholarship.org/uc/item/0p3904t5) |
| Keane, Keyser & Kedziora, *Strategy Masking* (2025) | Direct three-player Coup evidence. In their trained league, suppressing lying to near zero had little effect on win rate, while rewarding more lying hurt it. This is measured against a particular population of agents. [Experiments and limitations](https://arxiv.org/html/2501.05501v2#S5) |
| Huynh, *CoupVisor* (2026 preprint) | Combines remaining role counts, claimant hand size and public action history to advise a challenge. Useful as a benchmark for how well predicted probabilities match revealed cards. [Paper](https://arxiv.org/abs/2608.15868) |
| Starcheus, University of Cincinnati master's thesis (2023) | Uses NFSP and Deep CFR for two-player Coup and evaluates the resulting strategies. The third player introduces an independent challenger and a choice of target. [Thesis](https://etd.ohiolink.edu/acprod/odb_etd/ws/send_file/send?accession=ucin169530846280987&disposition=inline) |
| Ganzfried, Wang & Chiswick, *Opponent Modeling in Multiplayer Imperfect-Information Games* | Uses three-player Kuhn poker to test what agents gain by learning individual opponents' behavior. A model for comparing a Coup strategy across different tables. [Paper](https://arxiv.org/abs/2212.06027) |

These studies leave the exact three-player ranking in the benchmark above open. To ask which hand *wins most often*, specify the seat, the distribution of remaining cards, and how all players act. An adversarial guarantee, a best response to two known opponents, and an empirical win rate for a table of friends are three different quantities.

## Five questions about hidden information

### When is a private peek valuable?

You hold Duke + Captain and must choose whom to steal from, before either rival acts. Both have two coins and always block truthfully when able. Of **4,290** equally likely ordered pairs of rival hands, a preselected rival cannot block in **1,540**. At least one rival cannot block in **2,660**. A free private signal identifying the vulnerable targets would therefore raise your chance of a successful Steal from **35.9% to 62.0%**. The signal is a hypothetical experiment. An actual Ambassador exchange costs a turn and reveals court cards. [Checked counts in `peek_before_steal`](OpeningHands.lean)

**Prove the general rule.** In a finite decision problem with a fixed prior, payoff table and nonempty set of available actions, a costless private signal weakly increases the best expected payoff. Prove that the gain is zero exactly when one action maximizes conditional expected payoff for **every** signal value of positive probability. Apply it to choosing a square in Battleship. Can two different signals about the fleet leave the same square optimal?

### When is a bluff free to try?

**Prove a dominance criterion.** Suppose passing gives a fixed payoff `L`, getting caught gives the same `L`, and every outcome after acceptance pays at least `L`. Show the bluff weakly dominates passing against every response, and strictly improves the expectation against a fixed opponent policy exactly when the chance of an accepted outcome paying more than `L` is positive. The last-influence Contessa block is a worked application. Give a counterexample after relaxing one hypothesis, such as a poker bluff that risks additional chips.

### Can a claim make its own content less likely?

**Prove the three directions of a Bayesian update.** Let `H` mean the speaker holds the role and `C` mean they make the claim. Assume `0 < P(H) < 1` and `P(C) > 0`. Show that the sign of `P(H | C) − P(H)` equals the sign of `P(C | H) − P(C | ¬H)`. Produce three policies for taking Tax that give a positive, zero and negative update from the same prior. Transfer the example to a bid in Liar’s Dice by stating which fact about the bidder’s private dice the listener is trying to infer.

### Can two hidden positions rule out a guaranteed win?

**Build a certificate a solver can check.** Supply two positive-probability positions at the same decision that give the acting player identical observations, including their own past choices. For each, list the first moves from which some continuation could still guarantee a win, even if the player knew which position they were in. Prove that disjoint lists rule out any observation-based strategy winning almost surely from both positions, including randomized strategies. Try Battleship with one shot left and a one-cell ship in either of two squares. Then seek a pair of legal Coup histories with incompatible winning replies.

### Can two honest tables reverse the ranking of two hands?

**Open Coup question.** Keep the seat, conditional dealing rule, 18-turn horizon and win payoff from the [opening-hand benchmark](#open-question--which-hand-wins-most-against-two-honest-rivals) fixed. Allow the two rivals to use any publicly specified, observation-based honest policies, with nobody challenging. Does one pair of rival policies strictly favor Duke + Captain and another strictly favor Duke + Assassin? Within each comparison, use the same rival policies for both hands and optimize the holder’s honest strategy separately. Give four exact values, or certified bounds tight enough to establish both strict inequalities.

The general notion is a partial order on **value profiles**. For each hand, record its best achievable expected payoff against each permitted table. Prove that two profiles are incomparable exactly when the ranking reverses between two tables. The same test can compare two starting hands in poker by changing only the rules and the permitted opponent policies.

## Further Coup challenges

| Question | A result someone could submit |
|---|---|
| Can we certify every counterplay above? | A bounded game tree with the rivals' policies fixed. Enumerate every honest response in each seat and exhibit a positive-probability losing branch for each strategy. Check the witness against the rules in Lean. |
| What do I know after this transcript? | Enumerate deals and private draws compatible with my observations. Prove a fact is known exactly when it holds in every compatible history. Use the revealed-and-replaced Duke as a regression example. |
| Who should challenge when someone else is the target? | At a specified three-player position, derive when paying the risk of a challenge improves *my* win probability. Compare it with letting the other eligible player decide. Specify who gets priority when both would call. |
| What is the value of an Exchange if I keep both cards? | Construct two otherwise identical decisions where seeing the two court cards changes the best target or challenge. Bound the gain in win probability from that private observation. |
| How much does permission to bluff help? | Repeat the 18-turn benchmark with only your claims unrestricted. First keep both rivals' challenge probability at zero. Then have each eligible rival challenge your action or block with independent probability ¼, in clockwise order from the claimant until the first challenge. Compare optimal win probabilities by hand and seat. When challenged, rivals always show the role they claimed. |

For all five problems, a player's strategy must choose the same action distribution in histories that look identical to that player. Otherwise a solver can quietly use the contents of an opponent's hand to decide whether to challenge.
