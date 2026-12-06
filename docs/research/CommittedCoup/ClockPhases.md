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

- Hands with an Assassin: the exact winning sets are computed by the solver but there is no
  closed form yet. Prove which states agree with the race formula, and find the second formula.
- Hidden cards and bluffing. The public game is one pole; the other is "claims are free". The
  value of a real card is the difference between the two, and the equilibrium sits between them
  as a function of the challenge probability. The Tax-bluff calculator is the first step there.
- Steals (Captain) are excluded, since without a rule against repetition they allow stalling.
