# Coup!: bluffing equilibria and endgames

For hidden hands, tells and challenges, see [how many hands to rehearse](../research/CommittedCoup/README.md). A last-influence Steal gives an exact tradeoff between rehearsing more roles and being easier to read.

For the public-hand variant with compulsory Coup at ten, see [which hand wins at face-up Coup](../research/FaceUpCoup/README.md). It gives both seat rankings, opening moves and a three-player targeting example.

Explore the [deck model](../../Games/Coup/Rules.lean) and the [endgame proofs](../../Games/Coup/Endgame.lean).

[Is there a perfect opening hand in three-player Coup?](coup-opening-hands.md) covers honest counterplays, what you learn from a challenge, and research on bluffing.

## Rules, Symmetries & Exact Court Deck Combinatorics (`Games/Coup/Rules.lean`)
* **Court Deck:** 5 roles (`Duke`, `Assassin`, `Captain`, `Ambassador`, `Contessa`) × 3 copies = **15 cards** (`deckSize_eq`).
* **Symmetry group:** $(S_3)^5$ of order $6^5 = \mathbf{7{,}776}$ (`deckCopySymmetryOrder_eq`) from permuting the 3 identical copies of each role, plus seat symmetry $S_n$.
* **Starting 2-card hands:** $\binom{15}{2} = \mathbf{105}$ unordered deals (`total_two_card_deals`), collapsing modulo $(S_3)^5$ to **15 canonical hand types** (`canonicalHandsCount_eq`: 5 pairs + 10 mixed pairs).
* **Exact prior probabilities (kernel-verified):**
  * Holding at least one copy of a fixed role in a 2-card starting hand: $39 / 105 = \mathbf{13 / 35} \approx 37.14\%$ (`dealsWithRole_eq`, `two_card_role_prob_reduced`).
  * Holding a fixed role when down to 1 hidden card: $3 / 15 = \mathbf{1 / 5} = 20\%$ (`countInDeck_eq`, `one_card_role_prob_reduced`).
* **Rule invariants:** mandatory `Coup` at $\ge 10$ coins (`must_coup_at_ten`), `Income` & `Coup` unstoppable (`income_and_coup_unstoppable`), `Contessa` purely defensive (`contessa_purely_defensive`).

## Verified Bluffing Equilibria & Endgame Theorems (`Games/Coup/Endgame.lean`)
| Subgame / Theorem | Formalized Result | Lean Theorem |
| :--- | :--- | :--- |
| **1-Influence Contessa Bluff** | Bluffing Contessa without holding it dominates meekly passing; Attacker should challenge iff $p_C < \frac{1-c}{2}$ (fresh deck $p_C = 1/5 \implies +3/5 > 0$ EV!) | `contessa_bluff_dominates_pass`, `contessa_challenge_iff`, `contessa_blind_challenge_positive_ev` |
| **Assassin "Double-Kill" Bluffing** | No pure Nash equilibrium; `Passive` is strictly dominated (weight `0` in every Nash equilibrium); unique mixed Nash equilibrium: **Attacker bluffs $1/4$** of non-Assassin hands (exact **1:1 value-to-bluff ratio**), **Defender challenges $1/2$**, exact game value **$V^* = -3/10$** (beating honest play's $-4/10$!) | `assassinBluff_no_pure_nash`, `assassinBluff_passive_zero_weight`, `assassinBluff_nash`, `assassinBluff_value_unique` |
| **Turn-1 Duke Tax Bluffing** | Wired to exact $13/35$ starting-hand Duke probability; no pure Nash equilibrium; unique mixed Nash equilibrium: **Player 1 bluffs $26/77 \approx 33.8\%$** of non-Duke hands, **Player 2 challenges $2/7 \approx 28.6\%$**, exact value **$286/245 \approx +1.17$ coins** above safe Income | `dukeTax_no_pure_nash`, `dukeTax_nash` |
| **1v1 Coin-Race Endgames** | Exact closed-form `WinsIn` & all-$k$ impossibility theorems for **all** `(c1, c2 : Nat)`: Duke-blocked race wins iff $c_1 \ge 7 \lor c_1 \ge c_2$; open-table race (`Foreign Aid` $+2$) wins iff $\lceil(7-c_1)/2\rceil \le \lceil(7-c_2)/2\rceil$ | `coinRaceDuke_wins`, `coinRaceDuke_cannot_win`, `coinRaceOpen_wins`, `coinRaceOpen_cannot_win` |
