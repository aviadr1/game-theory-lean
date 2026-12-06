# Which hand wins at face-up Coup?

**In a randomly dealt duel, Duke + Captain has the highest opening equity in first seat (78.11%). Assassin + Captain has the highest in second seat (89.43%).** These figures use the two-player starting coins of one and two. If both start with two coins, either hand can force a win from first seat against every legal opposing hand, including every possible Exchange draw.

## The rules being solved

Use three copies each of Duke, Assassin, Captain, Ambassador and Contessa. Deal each player two cards uniformly without replacement, then reveal all hands. Every action and block requires its actual role. Blocks are optional. A player losing influence chooses the card to discard. The Ambassador draws two uniformly random cards from the remaining court, keeps the original number of live cards, and mixes the two returns into the court. Hands and discards stay public. The order of future draws is unknown.

Income gives one coin, Foreign Aid two and Tax three. Steal takes up to two coins. Duke may block Aid, Captain or Ambassador may block Steal, and Contessa may block assassination. An assassination costs three even when blocked. A coup costs seven and removes one influence. At **10 or more coins at the start of your turn**, Coup is compulsory. Tax from nine therefore reaches twelve legally. A sole survivor earns one point. For the duel, perpetual play earns half a point each. [Base rulebook, including two-player starting coins](https://artofthegame.github.io/coup/rulebook.pdf) · [Repository action and block rules](../../../Games/Coup/Rules.lean)

## How much do cards and seat matter?

For each physical deal, keep the same two hands and swap the players’ seats, including their starting coins. In each ordering, the favorite is the player whose minimax equity exceeds one half. There are 8,190 equally likely ordered deals of physical cards, since the first hand has 105 possibilities and the second has 78. None of the computed intervals straddles one half.

| Effect under optimal play | First has 1 coin, second has 2 | Both have 2 coins |
| --- | ---: | ---: |
| First seat’s equity on a fresh deal | 46.6213–46.6214% | 67.5036–67.5037% |
| Same hand favored in either seat | 6,210 / 8,190 (75.82%) | 5,094 / 8,190 (62.20%) |
| First seat favored with either hand | 864 / 8,190 (10.55%) | 3,096 / 8,190 (37.80%) |
| Second seat favored with either hand | 1,116 / 8,190 (13.63%) | 0 / 8,190 |
| One player can force a win from this deal and seat assignment | 5,238 / 8,190 (63.96%) | 5,859 / 8,190 (71.54%) |

The middle three rows partition the deals. The last row answers a different question about certainty once both hands and the order are fixed. In every remaining case the value is strictly between zero and one. Exchange can introduce fresh randomness even when everybody sees every live card.

### Your hand before seeing the opponent

Both players see the full deal before choosing a move. Each entry below averages the corresponding matchup values over the 78 equally likely opposing physical hands, conditional on your own hand. Values are percentages rounded to two decimal places. The program prints outward-rounded bounds in millionths.

| Your cards | First (1 coin) | Second (2 coins) | First (2 each) | Second (2 each) |
| --- | ---: | ---: | ---: | ---: |
| Duke + Captain | 78.11 | 81.59 | 100.00 | 60.26 |
| Assassin + Captain | 74.97 | 89.43 | 100.00 | 54.59 |
| Duke + Ambassador | 73.74 | 75.39 | 83.46 | 50.89 |
| Captain + Ambassador | 59.44 | 58.71 | 71.07 | 43.16 |
| Duke + Assassin | 58.60 | 42.91 | 80.77 | 24.59 |
| Assassin + Ambassador | 57.63 | 70.13 | 88.32 | 36.01 |
| Captain + Captain | 46.15 | 40.24 | 53.50 | 34.62 |
| Ambassador + Ambassador | 46.00 | 46.53 | 54.80 | 28.27 |
| Ambassador + Contessa | 43.73 | 53.29 | 67.84 | 27.47 |
| Captain + Contessa | 35.90 | 57.97 | 65.66 | 35.90 |
| Duke + Contessa | 24.57 | 29.01 | 51.40 | 21.20 |
| Duke + Duke | 10.29 | 29.47 | 36.26 | 6.53 |
| Assassin + Contessa | 2.95 | 20.34 | 24.72 | 1.89 |
| Assassin + Assassin | 0.37 | 7.96 | 10.59 | 0.06 |
| Contessa + Contessa | 0.00 | 7.70 | 7.72 | 0.00 |

### How to play a revealed hand

- **Duke + Captain against Duke + Captain, starting with one coin.** Open with Tax and you can force a win. Income, Aid and Steal each give the opponent a forced win with best replies. Opening Tax gets you to four, and another Tax reaches seven on your second turn. Your Captain protects those coins. The opponent starts with two and cannot coup you before your third turn. The solver includes the subsequent influence choices.
- **Same hand, different opponent.** Starting with one coin against Assassin + Captain, Duke + Captain loses by force after every opening action. Against Duke + Ambassador, Tax is the unique best opening and gives about 65.45% equity. The other three openings lose by force.
- **Equal coins, Assassin + Captain moving first.** Against Duke + Captain, only Income preserves the forced win. Against Captain + Contessa, only Foreign Aid does. Income reaches the assassination price against the first opponent, while the second opponent can block both assassination and theft. Even a hand guaranteed to win needs a policy that reads the opposing cards.
- **Equal coins, Duke + Captain moving first.** Tax preserves the forced win against every opposing hand. Later choices can be looked up by live cards, discards and balances.

## Three through six players

If “winning hand” means a hand that can guarantee survival to the end **against every deal and every targeting policy**, there is none in any seat for three through six players. The three-seat counterdeals extend to larger tables. Assign two rivals the indicated cards, deal the remaining seats any legal leftover cards and have the additional rivals take Income. Each designated rival takes as many turns per round as the focal player. [Original three-seat counterdeals](../../../Games/Coup/README.md#a-counterdeal-for-each-hand)

| Focal hand | Each designated rival holds | How they remove the focal player |
| --- | --- | --- |
| Double Duke, double Captain, or Assassin + Captain | Assassin + Ambassador | Each takes Income, then assassinates. Ambassador blocks theft. One early hit leaves the target rival alive to keep Assassin. The focal player has neither Contessa nor Exchange. |
| Any other hand | Duke + Captain | Each takes Tax twice, then coups. Both start with two influence and block theft. A rival hit early can retain Duke to finish funding. |

In the second row, even the first mover has at most three actions before both coups. The first action cannot attack. One funding action raises the focal player's balance to at most five, too little for two assassinations. To prevent a coup by theft, the focal player must first remove the rival's Captain and then steal before the coup. The only possible schedule is funding, assassination, theft, requiring the initial Assassin + Captain handled in the first row. Spending a turn on Exchange leaves too few actions. Additional targets cannot increase the maximum three-coin gain on a funding turn. Each designated rival attacks at three or eight coins, below the compulsory threshold. This is a worst-case guarantee; average multiplayer wins require a model of rivals’ targeting and equilibrium selection.

**A reachable three-way tie in cards and wealth shows the role of targeting.** Deal each player Duke + Contessa and two coins. All Tax twice (two to five to eight), then each coups the next seat clockwise, discarding Contessa when hit. All three are left with one Duke and one coin. All Tax three more times, reaching ten apiece. The first player must coup either rival. The surviving rival must then coup the first player and wins. The mover loses whichever target they choose, yet that choice decides which rival wins. Both continuations are optimal in this endgame.

## Reproduce the duel calculation

From this directory run

```sh
c++ -O3 -std=c++17 -Wall -Wextra -pedantic solve.cpp -o /tmp/faceup-coup
/tmp/faceup-coup 48
/tmp/faceup-coup 48 --deals
/tmp/faceup-coup 48 --position Duke+Captain Duke+Captain - 1 2
```

The position query lists each legal action and its lower and upper equity in millionths for the mover. Enter your hand, the rival hand, all dead cards (a dash for none), then the two balances. Use canonical role order Duke, Assassin, Captain, Ambassador, Contessa within each card list. A query evaluates the next action followed by up to the requested number of additional turns. To compare discards or retained Exchange hands, query each resulting position from the next mover’s perspective and reverse the equity for the other player.

### Why the bounds apply to indefinite play

A state records the mover’s and rival’s live hands, the dead cards and both balances. Those cards determine the remaining eleven-card court. Balances range from zero to twelve. In a duel nobody gains coins on the opponent’s turn. The largest gain on a voluntary turn is three, from at most nine coins. Blocked actions consume a turn.

At the cutoff assign every undecided state the interval [0,1]. An elimination is [1,1] for the winner. Back up one turn through every legal action. Take the coordinatewise maximum for the actor’s choices and the minimum for the defender’s blocks and loss choices. When the mover changes, replace [L,U] with [1−U,1−L]. For Exchange, first maximize over hands that can actually be retained **for each draw**, then average using the multiplicities of the 55 possible physical pairs. This order lets a player choose after seeing their draw. All bounds use integer arithmetic with outward rounding. Induction encloses every continuation with terminal payoffs in [0,1], including the half-point convention on infinite play. A lower endpoint of one certifies a forced finite win. For such a win, choose a move whose lower bound is one and decrease the remaining turn budget after each move. At an Exchange or discard, choose a continuation with the same guarantee. This yields a policy even when some legal moves can repeat positions. Using 48 turns leaves at most three millionths of uncertainty on any legal initial matchup under either coin rule. [Solver source](solve.cpp)

The numerical bounds are computational results. A Lean verification of the full transition model and bounds is an open challenge. The multiplayer counterdeals above are a paper argument.
