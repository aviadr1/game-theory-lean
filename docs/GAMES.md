# Verified Games — Complete Mathematical Reference

Every theorem listed below is **100% kernel-verified in pure Lean 4 core** (`v4.36.0`) with zero external dependencies, zero `sorry`, zero `native_decide`, and standard axioms (`propext`, `Quot.sound`) only.

---

## Game #1: Gobblet Gobblers (`✓ Kernel-Verified`)

Modules: [`Games/GobbletGobblers/`](../Games/GobbletGobblers/) (`Rules.lean`, `Symmetry.lean`, `Combinatorics.lean`, `Strategy.lean`, `LowerBound.lean` + 10 parallel `LowerBound/Layer*.lean` submodules).

### 1. Algebraic Groups & Symmetries
| Symmetry | Group | Order | Formalized in Lean |
| :--- | :--- | :---: | :--- |
| Board rotations & reflections | $D_4$ | 8 | `GameTheory.D4`, `gobbletD4Symmetry` |
| Winning-line hypergraph automorphisms | $\mathrm{Aut}(\mathcal{L}) \cong D_4$ | 8 | `lineAut_eq_d4` (no hidden non-geometric symmetries) |
| Player / color swap | $\mathbb{Z}/2\mathbb{Z}$ | 2 | `Board.swap`, `actBoard_swap` ($D_4 \times \mathbb{Z}/2\mathbb{Z}$, order 16) |
| Indistinguishable twin pieces per size | $(S_2)^6 \cong (\mathbb{Z}/2\mathbb{Z})^6$ | 64 | Quotiented directly into 3 independent size layers |
| Size reversal ($S \leftrightarrow L$) | *None* | 1 | Forbidden — sizes obey strict order $S < M < L$ |

### 2. State Space, Moves & Games (Modulo Symmetries)
- **Single size layer:** $\sum_{a=0}^{2}\sum_{b=0}^{2} \binom{9}{a}\binom{9-a}{b} = \mathbf{1{,}423}$ (`singleLayerCount_eq`).
- **Raw syntactic boards:** $1{,}423^3 = \mathbf{2{,}881{,}473{,}967}$ (`rawBoardCount_eq`).
- **Exact Burnside's Lemma (`Combinatorics.lean`):**
  - Modulo $D_4$ (order 8): $\frac{1423^3 + 2\cdot 3^3 + 31^3 + 4\cdot 73^3}{8} = \mathbf{360{,}382{,}485}$ orbits (`burnside_d4_orbits`).
  - Modulo $D_4 \times \mathbb{Z}/2\mathbb{Z}$ (order 16): $\mathbf{180{,}195{,}219}$ orbits (`burnside_d4xz2_orbits`).
  - Reachable canonical `(board, turn)` states (retrograde literature): **341,024,631** (vs. 765 for Tic-Tac-Toe).
- **Maximum legal moves from a single position:** **42** (1 Large, 1 Medium, 1 Small visible on 3 distinct squares, 6 empty squares: $6+7+8 = 21$ drops plus $6+7+8 = 21$ slides).
- **Distinct games:** Sliding creates cycles, so without a repetition cap there are infinitely many games. Early-ply exact counts (`scripts/analyze_game.mjs`):

| Ply | Raw Move Sequences | $D_4$-Distinct Game Histories | $D_4$-Distinct Positions |
| :-: | -----------------: | ----------------------------: | -----------------------: |
| 1 | 27 | **9** (`opening_raw_count`, `canonicalOpenings_length`) | 9 |
| 2 | 675 | **117** | 117 |
| 3 | 20,313 | **2,739** | 1,380 |
| 4 | 572,472 | **72,516** | 16,329 |

### 3. Exact Optimal Game Length
`optimal_win_ply : WinsIn gobbletGame 13 initialBoard ∧ ¬ WinsIn gobbletGame 11 initialBoard`

- **Upper bound (`first_player_wins`):** Player 1 forces a win in **13 plies** (7 Player 1 moves, 6 Player 2 moves). Opening **`Large → Center (b2)`** preserves the full $D_4$ group, collapsing Player 2's replies to only **6 distinct moves** modulo $D_4$ and Player 1's entire winning strategy DAG to **55 canonical positions** (plus direct mate-in-1 moves).
- **Lower bound (`no_win_in_11`):** Player 2 defends against *all 9* canonical openings through ply 11, verified by a **1,671-node** $D_4$-quotiented defense DAG stored in balanced `BinTree`s. Because there are only 12 pieces total, winning necessarily requires sliding a piece already on the board.

**Human-Readable Winning Opening Rule (`Large → Center`):**
1. **Ply 1 (Player 1):** Place a **Large** Gobbler in the **center** (`b2`).
2. **Ply 3 (Player 1's reply to EVERY Player 2 move):**
   - Player 2 placed **Small** anywhere → **gobble it immediately** with your second **Large** (wins in ≤ 11 plies).
   - Player 2 placed **Medium** anywhere → **gobble it immediately** with your second **Large** (wins in ≤ 9 plies).
   - Player 2 placed **Large** on a **corner** (e.g. `a1`) → drop your second **Large** on an **adjacent corner** (`c1`) (wins in ≤ 13 plies).
   - Player 2 placed **Large** on an **edge** (e.g. `b1`) → drop your second **Large** on an **adjacent corner** (`a1`) (wins in ≤ 13 plies).

---

## Game #2: Coup! (`◒ Core Verified · Multiplayer & Full-Tree Open`)

Modules: [`Games/Coup/Rules.lean`](../Games/Coup/Rules.lean) and [`Games/Coup/Endgame.lean`](../Games/Coup/Endgame.lean), powered by [`GameTheory/ZeroSumGame.lean`](../GameTheory/ZeroSumGame.lean) and [`GameTheory/TwoPlayerGame.lean`](../GameTheory/TwoPlayerGame.lean).

### 1. Rules, Symmetries & Exact Court Deck Combinatorics (`Games/Coup/Rules.lean`)
- **Court Deck:** 5 roles (`Duke`, `Assassin`, `Captain`, `Ambassador`, `Contessa`) × 3 copies = **15 cards** (`deckSize_eq`).
- **Symmetry group:** $(S_3)^5$ of order $6^5 = \mathbf{7{,}776}$ (`deckCopySymmetryOrder_eq`) from permuting the 3 identical copies of each role, plus seat symmetry $S_n$.
- **Starting 2-card hands:** $\binom{15}{2} = \mathbf{105}$ unordered deals (`total_two_card_deals`), collapsing modulo $(S_3)^5$ to **15 canonical hand types** (`canonicalHandsCount_eq`: 5 pairs + 10 mixed pairs).
- **Exact prior probabilities (kernel-verified):**
  - Holding at least one copy of a fixed role in a 2-card starting hand: $39 / 105 = \mathbf{13 / 35} \approx 37.14\%$ (`dealsWithRole_eq`, `two_card_role_prob_reduced`).
  - Holding a fixed role when down to 1 hidden card: $3 / 15 = \mathbf{1 / 5} = 20\%$ (`countInDeck_eq`, `one_card_role_prob_reduced`).
- **Rule invariants:** mandatory `Coup` at $\ge 10$ coins (`must_coup_at_ten`), `Income` & `Coup` unstoppable (`income_and_coup_unstoppable`), `Contessa` purely defensive (`contessa_purely_defensive`).

### 2. Verified Bluffing Equilibria & Endgame Theorems (`Games/Coup/Endgame.lean`)
| Subgame / Theorem | Formalized Result | Lean Theorem |
| :--- | :--- | :--- |
| **1-Influence Contessa Bluff** | Bluffing Contessa without holding it dominates meekly passing; Attacker should challenge iff $p_C < \frac{1-c}{2}$ (fresh deck $p_C = 1/5 \implies +3/5 > 0$ EV) | `contessa_bluff_dominates_pass`, `contessa_challenge_iff`, `contessa_blind_challenge_positive_ev` |
| **Assassin "Double-Kill" Bluffing** | No pure Nash equilibrium; `Passive` is strictly dominated (weight `0` in every Nash equilibrium); unique mixed Nash equilibrium: **Attacker bluffs $1/4$** of non-Assassin hands (exact **1:1 value-to-bluff ratio**), **Defender challenges $1/2$**, exact game value **$V^* = -3/10$** (beating honest play's $-4/10$) | `assassinBluff_no_pure_nash`, `assassinBluff_passive_zero_weight`, `assassinBluff_nash`, `assassinBluff_value_unique` |
| **Turn-1 Duke Tax Bluffing** | Wired to exact $13/35$ starting-hand Duke probability; no pure Nash equilibrium; unique mixed Nash equilibrium: **Player 1 bluffs $26/77 \approx 33.8\%$** of non-Duke hands, **Player 2 challenges $2/7 \approx 28.6\%$**, exact value **$286/245 \approx +1.17$ coins** above safe Income | `dukeTax_no_pure_nash`, `dukeTax_nash` |
| **1v1 Coin-Race Endgames** | Exact closed-form `WinsIn` & all-$k$ impossibility theorems for **all** `(c1, c2 : Nat)`: Duke-blocked race wins iff $c_1 \ge 7 \lor c_1 \ge c_2$; open-table race (`Foreign Aid` $+2$) wins iff $\lceil(7-c_1)/2\rceil \le \lceil(7-c_2)/2\rceil$ | `coinRaceDuke_wins`, `coinRaceDuke_cannot_win`, `coinRaceOpen_wins`, `coinRaceOpen_cannot_win` |
