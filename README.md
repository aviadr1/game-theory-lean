# game-theory-lean

A growing repository of tabletop & combinatorial games, their algebraic symmetry groups, state-space combinatorics, and **100% kernel-verified winning strategies** in **Lean 4** — built for learning Lean 4, game theory, group theory, and proof engineering.

- **Zero external Lean dependencies** (pure Lean 4 core — builds fast out of the box!)
- **Zero `sorry`, zero `native_decide`, zero extra axioms** — every theorem is checked directly by Lean's kernel (CI permits `propext`, `Classical.choice`, and `Quot.sound`).
- **Contributions welcome.** Propose a game, an open problem, a proof, or a smaller or clearer solution. [Contribution guide](CONTRIBUTING.md)

---

## Repository Layout

```text
GameTheory/
  FiniteGroup.lean        # Square (3×3), dihedral group D4 (order 8), cyclic group Z2 (order 2)
  TwoPlayerGame.lean      # Abstract SymmetricGame, WinsIn k s, Symmetry Invariance (WinsIn.act),
                          # BinTree O(log n) tables, & verified upper/lower-bound DAG checkers
  ZeroSumGame.lean        # Finite zero-sum matrix games, exact rational MixedStrat, Minimax/Nash
                          # soundness, value uniqueness, strict dominance elimination, & checkNash
Games/
  GobbletGobblers/
    Rules.lean            # Exact 3×3 rules: gobbling, sliding, perspective swap, uncover-opponent-win priority
    Symmetry.lean         # D4 equivariance, D4 × Z2 commutation, 27 → 9 opening orbits, |Aut(lines)| = 8
    Combinatorics.lean    # Exact Burnside's Lemma (D4 & D4 × Z2) verified in Lean
    Strategy.lean         # Upper bound: first_player_wins : WinsIn gobbletGame 13 initialBoard (55 nodes)
    LowerBound.lean       # Lower bound: no_win_in_11 : ¬ WinsIn gobbletGame 11 initialBoard (1,671 nodes)
                          # & exact optimality: optimal_win_ply : WinsIn 13 ∧ ¬ WinsIn 11
  Coup/
    Rules.lean            # 5 roles, 7 actions, mandatory Coup ≥ 10, (S_3)^5 deck symmetries, 13/35 & 1/5 probs
    Endgame.lean          # Contessa dominance & challenge threshold, Assassin & Duke mixed Nash equilibria,
                          # and closed-form 1v1 coin-race WinsIn theorems for all (c1, c2 : Nat)
scripts/
  combinatorics.mjs       # Independent Burnside's Lemma & 9! hypergraph automorphism check
  analyze_game.mjs        # Max legal moves (42) & ply-by-ply raw vs D4-distinct game history counts
  gen_lean_strategy.mjs   # Fast solver & 55-node D4-quotiented winning-strategy certificate generator
  gen_lean_lower_bound.mjs # Parallel BinTree defense-DAG generator for ¬ WinsIn 11 initialBoard
```

---

## Game #1: Gobblet Gobblers

### 1. Algebraic Groups & Symmetries
| Symmetry | Group | Order | Formalized in Lean |
| :--- | :--- | :---: | :--- |
| Board rotations & reflections | $D_4$ | 8 | `GameTheory.D4`, `gobbletD4Symmetry` |
| Winning-line hypergraph automorphisms | $\mathrm{Aut}(\mathcal{L}) \cong D_4$ | 8 | `lineAut_eq_d4` (no hidden non-geometric symmetries) |
| Player / color swap | $\mathbb{Z}/2\mathbb{Z}$ | 2 | `Board.swap`, `actBoard_swap` ($D_4 \times \mathbb{Z}/2\mathbb{Z}$, order 16) |
| Indistinguishable twin pieces per size | $(S_2)^6 \cong (\mathbb{Z}/2\mathbb{Z})^6$ | 64 | Quotiented directly into 3 independent size layers |
| Size reversal ($S \leftrightarrow L$) | *None* | 1 | Forbidden — sizes obey strict order $S < M < L$ |

### 2. State Space, Moves & Games (Modulo Symmetries)
* **Single size layer:** $\sum_{a=0}^{2}\sum_{b=0}^{2} \binom{9}{a}\binom{9-a}{b} = \mathbf{1{,}423}$ (`singleLayerCount_eq`).
* **Raw syntactic boards:** $1{,}423^3 = \mathbf{2{,}881{,}473{,}967}$ (`rawBoardCount_eq`).
* **Exact Burnside's Lemma (`Combinatorics.lean`):**
  * Modulo $D_4$ (order 8): $\frac{1423^3 + 2\cdot 3^3 + 31^3 + 4\cdot 73^3}{8} = \mathbf{360{,}382{,}485}$ orbits (`burnside_d4_orbits`).
  * Modulo $D_4 \times \mathbb{Z}/2\mathbb{Z}$ (order 16): $\mathbf{180{,}195{,}219}$ orbits (`burnside_d4xz2_orbits`).
  * Reachable canonical `(board, turn)` states (retrograde literature): **341,024,631** (vs. 765 for Tic-Tac-Toe).
* **Maximum legal moves from a single position:** **42** (when the mover has 1 Large, 1 Medium, and 1 Small visible on 3 distinct squares and the other 6 squares are empty: $6+7+8 = 21$ drops plus $6+7+8 = 21$ slides).
* **Distinct games:** Because on-board Gobblers can slide back and forth, the state graph has **cycles** — so without a repetition cap there are **infinitely many** games. Early-ply exact counts (`scripts/analyze_game.mjs`):

| Ply | Raw Move Sequences | $D_4$-Distinct Game Histories | $D_4$-Distinct Positions |
| :-: | -----------------: | ----------------------------: | -----------------------: |
| 1 | 27 | **9** (`opening_raw_count`, `canonicalOpenings_length`) | 9 |
| 2 | 675 | **117** | 117 |
| 3 | 20,313 | **2,739** | 1,380 |
| 4 | 572,472 | **72,516** | 16,329 |

### 3. Exact Optimal Game Length (`optimal_win_ply : WinsIn gobbletGame 13 initialBoard ∧ ¬ WinsIn gobbletGame 11 initialBoard`)
Under standard rules, **Player 1 has a forced win in 13 plies** (7 Player 1 moves, 6 Player 2 moves) — and **13 plies is exact**: Player 2 can defend against *all 9* canonical openings through ply 11 (`no_win_in_11 : ¬ WinsIn gobbletGame 11 initialBoard`, verified by a 1,671-node $D_4$-quotiented defense DAG stored in balanced `BinTree`s). Because there are only 12 pieces total, winning necessarily requires sliding a piece already on the board.

Opening with **`Large → Center (b2)`** preserves the full $D_4$ symmetry group, reducing Player 2's replies to only **6 distinct moves** modulo $D_4$, and collapsing Player 1's entire winning strategy DAG to just **55 non-trivial canonical positions** (plus direct mate-in-1 moves)!

**Human-Readable Opening Rule (`Large → Center`):**
1. **Ply 1 (Player 1):** Place a **Large** Gobbler in the **center** (`b2`).
2. **Ply 3 (Player 1's response to EVERY possible Player 2 move):**
   * If Player 2 placed a **Small** or **Medium** piece *anywhere* (corner or edge): **gobble it immediately** with your second **Large**! (Wins in ≤ 11 plies vs Small, ≤ 9 plies vs Medium.)
   * If Player 2 placed a **Large** on a **corner** (e.g. `a1`): drop your second **Large** on an **adjacent corner** (`c1`). (Wins in ≤ 13 plies.)
   * If Player 2 placed a **Large** on an **edge** (e.g. `b1`): drop your second **Large** on an **adjacent corner** (`a1`). (Wins in ≤ 13 plies.)

---

## Game #2: Coup!

Whereas Gobblet Gobblers is a **perfect-information deterministic** game (solved via Zermelo's theorem & finite symmetry groups), **Coup!** introduces **hidden information, bluffing, counteractions, and mixed-strategy Nash equilibria** (`GameTheory/ZeroSumGame.lean`).

### 1. Rules, Symmetries & Exact Court Deck Combinatorics (`Games/Coup/Rules.lean`)
* **Court Deck:** 5 roles (`Duke`, `Assassin`, `Captain`, `Ambassador`, `Contessa`) × 3 copies = **15 cards** (`deckSize_eq`).
* **Symmetry group:** $(S_3)^5$ of order $6^5 = \mathbf{7{,}776}$ (`deckCopySymmetryOrder_eq`) from permuting the 3 identical copies of each role, plus seat symmetry $S_n$.
* **Starting 2-card hands:** $\binom{15}{2} = \mathbf{105}$ unordered deals (`total_two_card_deals`), collapsing modulo $(S_3)^5$ to **15 canonical hand types** (`canonicalHandsCount_eq`: 5 pairs + 10 mixed pairs).
* **Exact prior probabilities (kernel-verified):**
  * Holding at least one copy of a fixed role in a 2-card starting hand: $39 / 105 = \mathbf{13 / 35} \approx 37.14\%$ (`dealsWithRole_eq`, `two_card_role_prob_reduced`).
  * Holding a fixed role when down to 1 hidden card: $3 / 15 = \mathbf{1 / 5} = 20\%$ (`countInDeck_eq`, `one_card_role_prob_reduced`).
* **Rule invariants:** mandatory `Coup` at $\ge 10$ coins (`must_coup_at_ten`), `Income` & `Coup` unstoppable (`income_and_coup_unstoppable`), `Contessa` purely defensive (`contessa_purely_defensive`).

### 2. Verified Bluffing Equilibria & Endgame Theorems (`Games/Coup/Endgame.lean`)
| Subgame / Theorem | Formalized Result | Lean Theorem |
| :--- | :--- | :--- |
| **1-Influence Contessa Bluff** | Bluffing Contessa without holding it dominates meekly passing; Attacker should challenge iff $p_C < \frac{1-c}{2}$ (fresh deck $p_C = 1/5 \implies +3/5 > 0$ EV!) | `contessa_bluff_dominates_pass`, `contessa_challenge_iff`, `contessa_blind_challenge_positive_ev` |
| **Assassin "Double-Kill" Bluffing** | No pure Nash equilibrium; `Passive` is strictly dominated (weight `0` in every Nash equilibrium); unique mixed Nash equilibrium: **Attacker bluffs $1/4$** of non-Assassin hands (exact **1:1 value-to-bluff ratio**), **Defender challenges $1/2$**, exact game value **$V^* = -3/10$** (beating honest play's $-4/10$!) | `assassinBluff_no_pure_nash`, `assassinBluff_passive_zero_weight`, `assassinBluff_nash`, `assassinBluff_value_unique` |
| **Turn-1 Duke Tax Bluffing** | Wired to exact $13/35$ starting-hand Duke probability; no pure Nash equilibrium; unique mixed Nash equilibrium: **Player 1 bluffs $26/77 \approx 33.8\%$** of non-Duke hands, **Player 2 challenges $2/7 \approx 28.6\%$**, exact value **$286/245 \approx +1.17$ coins** above safe Income | `dukeTax_no_pure_nash`, `dukeTax_nash` |
| **1v1 Coin-Race Endgames** | Exact closed-form `WinsIn` & all-$k$ impossibility theorems for **all** `(c1, c2 : Nat)`: Duke-blocked race wins iff $c_1 \ge 7 \lor c_1 \ge c_2$; open-table race (`Foreign Aid` $+2$) wins iff $\lceil(7-c_1)/2\rceil \le \lceil(7-c_2)/2\rceil$ | `coinRaceDuke_wins`, `coinRaceDuke_cannot_win`, `coinRaceOpen_wins`, `coinRaceOpen_cannot_win` |

---

## Building & Verifying Locally

To run the pull request proof check from the repository root:

```bash
python3 scripts/verify-proofs.py
```

Verify that the main theorems rely on **zero** `sorry` or non-standard axioms:

```bash
lake env lean --stdin << 'EOF'
import Games.GobbletGobblers.LowerBound
import Games.Coup.Endgame
#print axioms Games.GobbletGobblers.optimal_win_ply
#print axioms Games.Coup.assassinBluff_nash
#print axioms Games.Coup.dukeTax_nash
#print axioms Games.Coup.coinRaceOpen_wins
EOF
```

---

## Roadmap

- [x] **Core framework** (`GameTheory.FiniteGroup`, `GameTheory.TwoPlayerGame`, `GameTheory.ZeroSumGame`)
- [x] **Gobblet Gobblers** — rules, $D_4$ & $D_4 \times \mathbb{Z}/2\mathbb{Z}$ symmetries, Burnside's Lemma, kernel-checked 13-ply winning strategy & exact depth-11 lower bound (`optimal_win_ply`)
- [x] **Coup!** — official rules, $(S_3)^5$ deck combinatorics, Contessa bluff dominance, Assassin & Duke mixed-strategy Nash equilibria, and closed-form 1v1 coin-race solutions
- [ ] More combinatorial & imperfect-information games (Kuhn Poker, Liar's Dice, Nim / Sprague-Grundy, ...)
