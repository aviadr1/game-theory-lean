# The clock of Coup: a tempo race, and where the phases come from

Coins only go up (Income, Foreign Aid, Tax), a Coup costs 7, and ten coins force a Coup. So the
game has a clock. This note asks how many phases it has and how the value of a hand moves
along it, starting from the pole where every card is public, so every claim is correctly
challenged and nobody ever bluffs.

## The model (public cards)

Two players alternate. Each has coins and cards. A turn is an economic move, a Coup (7 coins,
the other player loses a card), or, with a Duke, a Tax. Only a holder of an Assassin can
assassinate (3 coins, blocked by a Contessa). A player holding a Duke gains 3 a turn, a player
without one gains 2 by Foreign Aid unless the other holds a Duke, and then 1. The player who
removes the last card wins. Blocked actions are left out: with public cards nobody tries them.
[coup_public_clock.py](coup_public_clock.py) solves this exactly.

## Theorem (ClockRace.lean, `win_iff`)

Without an Assassin, let the mover have `c` coins and the other player `j` cards, and the other
player `o` coins and the mover `i` cards, with best incomes `r` and `s` per turn. Put
`turns r c j = ⌈(7j − c)/r⌉ + j`: the coins `j` Coups need, divided by income, plus the `j`
turns spent on the Coups. Then the mover wins **exactly when `turns r c j ≤ turns s o i`**, for
all incomes in `{1,2,3}` and every reachable coin count, including the cap at 10.

The proof is a single induction. Every sensible move lowers the mover's count by at most 1, and
some move (the best economic action, or a Coup) lowers it by exactly 1; so the outcome is a pure
comparison of counts. The Lean statement is checked by the kernel; the Python solver agrees on
all 3025 states over every pair of non-Assassin hands.

## What it says about phases

- **No Assassin: there is no phase structure at all.** The value of a hand is its income:
  Tax 3, Foreign Aid 2, Income 1. The winning set from a fixed `c` is an initial segment of `o`,
  a staircase with steps the width of the *other* player's income. For two cards each and both
  holding a Duke, the mover wins iff `o ≤ 3⌊(c+1)/3⌋ + 1` (`duke_staircase`); with one card each
  it is first to 7 (`duke_one_card`). The staircase has a period equal to the income, so the
  structure is arithmetic (floors and ceilings), not a sequence of regimes.
- **The Assassin is the second clock.** Once an Assassin is allowed, 1230 of 6776 states
  involving one disagree with the race formula. The 3-coin assassination is a second, cheaper
  kill with its own threshold, so the phases come from the *number of different kill prices*,
  not from the coin count alone: the 7-coin Coup, the 3-coin assassination, and the one-card
  endgame where a lost challenge is fatal. That is the sharp break, and it is a property of the
  card set, not of the clock.
- **A Duke is worth a tempo rate, and it is also a denial card.** A holder gains 3, and it
  lowers a Duke-less opponent's income from 2 to 1. The race formula prices both.

## All five cards

[coup_public_full.py](coup_public_full.py) solves the public-card game with all five roles
(Duke, Assassin, Contessa, Captain, Ambassador; steals blocked by a Captain or Ambassador;
assassinations blocked by a Contessa; a player cannot steal on the turn right after being stolen
from). Results, exact over every pair of one- and two-card hands and coins up to 10:

- **The Contessa and the Ambassador have no race value of their own.** When neither player has an
  Assassin or Captain, the exact winner equals the proved race law on all 9801 states. They matter
  only as counters to the two cards that attack.
- **The Assassin and the Captain change the clock.** The race law is wrong on 20.6% of states when
  an Assassin is present and 18.6% when a Captain is.
- **A static kill price explains most of the Assassin.** Pricing a kill at 3 coins for a player
  holding an Assassin against a Contessa-less hand, and 7 otherwise, leaves 403 of 13915
  disagreements (2.9%); the rest is dynamic: a kill can remove the victim's Duke (their income) or
  Contessa (their price) in the middle of the race. There is no closed form yet.

## Where the phases actually are: a period-3 tempo quantum

Coins matter only in whole turns. With `x = 7j − c` coins still needed, a Tax saves exactly one
turn over an Income unless `x ≡ 1 (mod 3)`, when it saves none (`tax_quantum`, and
`tax_quantum_count`: two of every three coin counts). So the value of the Duke does not move at a
few thresholds; it **alternates with period 3** in the coin count. For two cards each that is
`c = 1, 4, 7`: at those counts a Tax over an Income gains nothing, and a Tax claim is not worth
bluffing.

## Stakes from the clock, and cognitive load

[coup_clock_bluff.py](coup_clock_bluff.py) turns the clock into the stakes of the bluff calculator.
A caught bluff costs the claimant a card, which saves the other player `κ = turns(s,o,i) −
turns(s,o,i−1)` turns (3 turns for two cards each); a Tax over an Income saves the claimant
`Δ ∈ {0,1}` turns. So `K = Δ/κ` in cards: `K = 1/3` at two of every three coin counts and `K = 0`
at the third. With `K = 1/3` and the same placeholder tell rates as before, the break-even bluff
frequency is about 0.10; at `K = 0` it is 0.

Cognitive load on the observers is a lower readability `ρ`: they see the true tell with
probability `ρ` and a fair coin otherwise, so both rates move toward 1/2 and the likelihood ratio
toward 1 (`seenRatio_mono`). Each rival's switch point is decreasing in that ratio
(`switchPoint_antitone`), so load raises the bluff frequency a rival tolerates
(`load_raises_switch`, all in `BluffScaling.lean`). The calculator's break-even bluff frequency
rises from 0.10 at `ρ = 1` to 0.14, 0.19 and 0.23 at `ρ = 0.75, 0.5, 0.25`. At `ρ = 0` the structure
changes and only the cutoff is solved (0.21), slightly below the value at `ρ = 0.25`: the theorem
is about each rival's switch point, not the claimant's whole payoff, and the two need not move together
at the extreme. Load on the *bluffer* (more tells, not fewer) is not modelled here.

## The bluff map

[coup_clock_map.py](coup_clock_map.py) gives every public state its own equilibrium of the Duke claim:
the clock supplies the stakes `K = Δ/κ`, and the calculator supplies the rivals, the tells and the
bluff frequency. Both factors are period-3 staircases, one in each player's coin count:

- `Δ` (turns a Tax saves) is `0` when the claimant's coins still needed are `≡ 1 (mod 3)`, else `1`
  (`tempoGain_eq`).
- `κ` (turns a card is worth) is `3` or `4` for two cards, `4` when the card's owner has `o ≡ 1 (mod 3)`
  coins (`card_quantum`); for a last card it falls with the owner's coins: `4, 3, 2, 1` at `o = 0`,
  `1–3`, `4–6`, `7–9`.

Over the 340 public states with at most 9 coins, **there are 5 distinct stakes, so 5 phases**:

| `K` | meaning | states | bluff frequency (placeholder tell rates) | chance a true claim is challenged | value of a true Duke claim, in cards |
|---|---|---|---|---|---|
| 0 | Tax gains no turn | 120 | 0 | | 0 |
| 1/4 | Tax gains a turn, the card is worth 4 | 44 | 0.091 | 0.042 | 0.292 |
| 1/3 | the card is worth 3 | 110 | 0.100 | 0.054 | 0.388 |
| 1/2 | a last card, the owner has 4–6 coins | 33 | 0.076 (cutoff only) | | |
| 1 | a last card, the owner has 7–9 coins | 33 | 0 | | |

At `K = 0` bluffing never pays (`bluff_no_gain`). At `K = 1` a Tax and a card are worth the same, so
a wrong challenge costs nothing relative to a Tax that stands, and the rivals challenge every claim.
The values in the last column are the stake `K` plus the chance of a wrong challenge times one card
(the challenger loses it): a real Duke is worth more than its tempo, because a bluffer's existence
makes rivals challenge true claims too.

The equilibrium sits where the claimant is indifferent between bluffing and an Income, so a
Duke-less hand is worth the Income value. All numbers use the placeholder tell rates, so the table
shows the *structure*: five phases, the zeros at one coin count in three, the pooled values.

## Rules against endless play

Real players do not play forever, but the rules as written allow it: an Exchange changes no coin, a
blocked Foreign Aid or steal changes nothing, a failed assassination only loses coins, and two
Captains can steal the same coins back and forth. [coup_endless_play.py](coup_endless_play.py) finds the
cycles exactly (a state that returns to itself), and two rules remove them all:

- **R1, a waste budget.** Between card losses each player may make at most `N` wasted moves (any move
  that changes no card and adds no coins: an Exchange, a blocked action, a failed assassination). A card
  loss restores the budget.
- **R2, no steal-back.** A player cannot Steal on the turn right after being stolen from.

[CoupTermination.lean](CoupTermination.lean) proves they are enough (`play_bound`): every play from `s`
has at most `2 M(s) + 1` plies, with `M(s) = 10000 (cards) + 100 (waste still allowed) + (coins still
to gain)`. The measure falls in every move except a Steal, which leaves it alone, and R2 forbids two
Steals in a row. The bound is loose; the exact longest game from the start (two cards and two coins each)
is 62, 105, 152 and 195 plies at a waste budget of 0, 1, 2 and 3, found by exhaustive search.

**The rules do not change who wins.** With a waste budget added to the race game, `win_iff` still holds
for every budget: the mover wins exactly when their turn count is no larger than the other's. A wasted
move gives the opponent a free turn, so it is never better than the best economic move. So R1 removes
stalling without changing the clock, the phases, or the stakes of the bluff map.

## Connections

- **Race and subtraction games.** `turns` is the usual race-to-a-target count with step sets
  `{1, r}`, the structure behind the subtraction game solved in the catalog
  (`Solutions/SubtractionGame/Mod4.lean`): positions are decided by residues of the coin count
  modulo the step.
- **Floors, ceilings and Beatty-type staircases.** The winning boundary is a lattice staircase
  with slope set by the ratio of incomes. For unequal incomes `r ≠ s` it is the boundary of a
  pair of floor functions, which is the shape of a Beatty or Sturmian sequence. I have not
  proved a Beatty correspondence here; I only note the form.
- **Tempo as a game value.** Combinatorial game theory measures a position by the number of free
  moves it is worth. `turns` is exactly this for the race, and `turns r c j` is the integer
  value; the price of an extra card is one more kill, three more coins' worth of turns.

## What is not done

- A closed form with an Assassin or Captain: the exact winning sets are computed, the static kill price
  explains 97% of the Assassin states, and the dynamic part (a kill that removes the victim's Duke or
  Contessa) is not yet a theorem. The Captain is not priced at all.
- Hidden cards and bluffing. The public game is one pole; the other is "claims are free". The
  value of a real card is the difference between the two, and the equilibrium sits between them
  as a function of the challenge probability. The Tax-bluff calculator is the first step there.
- The hidden-card game with the clock inside it: the stakes here are derived from the public game, and
  a bluff in the full game also changes the other player's beliefs and later play.
- Cognitive load on the bluffer, and tells that depend on the clock (people are more nervous when a
  card is at stake).
