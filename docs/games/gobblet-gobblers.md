# Gobblet Gobblers: first player wins in exactly 13 plies

Play the [match](https://aviadr1.github.io/game-theory-lean/games.html?game=gobblers), then trace the [winning strategy](../../Games/GobbletGobblers/Strategy.lean) and [optimal-length proof](../../Games/GobbletGobblers/LowerBound.lean).

## Algebraic Groups & Symmetries
| Symmetry | Group | Order | Formalized in Lean |
| :--- | :--- | :---: | :--- |
| Board rotations & reflections | $D_4$ | 8 | `GameTheory.D4`, `gobbletD4Symmetry` |
| Winning-line hypergraph automorphisms | $\mathrm{Aut}(\mathcal{L}) \cong D_4$ | 8 | `lineAut_eq_d4` (no hidden non-geometric symmetries) |
| Player / color swap | $\mathbb{Z}/2\mathbb{Z}$ | 2 | `Board.swap`, `actBoard_swap` ($D_4 \times \mathbb{Z}/2\mathbb{Z}$, order 16) |
| Indistinguishable twin pieces per size | $(S_2)^6 \cong (\mathbb{Z}/2\mathbb{Z})^6$ | 64 | Quotiented directly into 3 independent size layers |
| Size reversal ($S \leftrightarrow L$) | *None* | 1 | Forbidden — sizes obey strict order $S < M < L$ |

## State Space, Moves & Games (Modulo Symmetries)
* **Single size layer:** $\sum_{a=0}^{2}\sum_{b=0}^{2} \binom{9}{a}\binom{9-a}{b} = \mathbf{1{,}423}$ (`singleLayerCount_eq`).
* **Raw syntactic boards:** $1{,}423^3 = \mathbf{2{,}881{,}473{,}967}$ (`rawBoardCount_eq`).
* **Exact Burnside's Lemma (`Combinatorics.lean`):**
  * Modulo $D_4$ (order 8): $\frac{1423^3 + 2\cdot 3^3 + 31^3 + 4\cdot 73^3}{8} = \mathbf{360{,}382{,}485}$ orbits (`burnside_d4_orbits`).
  * Modulo $D_4 \times \mathbb{Z}/2\mathbb{Z}$ (order 16): $\mathbf{180{,}195{,}219}$ orbits (`burnside_d4xz2_orbits`).
  * Reachable canonical `(board, turn)` states (retrograde literature): **341,024,631** (vs. 765 for Tic-Tac-Toe).
* **Maximum legal moves from a single position:** **42** (when the mover has 1 Large, 1 Medium, and 1 Small visible on 3 distinct squares and the other 6 squares are empty: $6+7+8 = 21$ drops plus $6+7+8 = 21$ slides).
* **Distinct games:** Because on-board Gobblers can slide back and forth, the state graph has **cycles** — so without a repetition cap there are **infinitely many** games. Early-ply exact counts (`scripts/gobblet/analyze_game.mjs`):

| Ply | Raw Move Sequences | $D_4$-Distinct Game Histories | $D_4$-Distinct Positions |
| :-: | -----------------: | ----------------------------: | -----------------------: |
| 1 | 27 | **9** (`opening_raw_count`, `canonicalOpenings_length`) | 9 |
| 2 | 675 | **117** | 117 |
| 3 | 20,313 | **2,739** | 1,380 |
| 4 | 572,472 | **72,516** | 16,329 |

## Exact Optimal Game Length (`optimal_win_ply : WinsIn gobbletGame 13 initialBoard ∧ ¬ WinsIn gobbletGame 11 initialBoard`)
Under standard rules, **Player 1 has a forced win in 13 plies** (7 Player 1 moves, 6 Player 2 moves) — and **13 plies is exact**: Player 2 can defend against *all 9* canonical openings through ply 11 (`no_win_in_11 : ¬ WinsIn gobbletGame 11 initialBoard`, verified by a 1,671-node $D_4$-quotiented defense DAG stored in balanced `BinTree`s). On a line that lasts all 13 turns, the opener must slide at least once: they take seven turns and have six pieces.

Opening with **`Large → Center (b2)`** preserves the full $D_4$ symmetry group, reducing Player 2's replies to only **6 distinct moves** modulo $D_4$, and collapsing Player 1's entire winning strategy DAG to just **55 non-trivial canonical positions** (plus direct mate-in-1 moves)!

**Human-Readable Opening Rule (`Large → Center`):**
1. **Ply 1 (Player 1):** Place a **Large** Gobbler in the **center** (`b2`).
2. **Ply 3 (Player 1's response to EVERY possible Player 2 move):**
   * If Player 2 placed a **Small** or **Medium** piece *anywhere* (corner or edge): **gobble it immediately** with your second **Large**! (Wins in ≤ 11 plies vs Small, ≤ 9 plies vs Medium.)
   * If Player 2 placed a **Large** on a **corner** (e.g. `a1`): drop your second **Large** on an **adjacent corner** (`c1`). (Wins in ≤ 13 plies.)
   * If Player 2 placed a **Large** on an **edge** (e.g. `b1`): drop your second **Large** on an **adjacent corner** (`a1`). (Wins in ≤ 13 plies.)
