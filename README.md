# Beat real games. Prove it in Lean 4.

Can you force a draw in tic-tac-toe? Can you tell whether someone flipped a single edge on your Rubik’s Cube? **Game Theory Lean** is a community for people who bring game questions like these to the table. Play a position, propose a puzzle, or submit a proof that anyone can check.

**[Play a game](https://aviadr1.github.io/game-theory-lean/games.html)** · **[Pick a challenge](PROBLEMS.md)** · **[Propose a game or puzzle](https://github.com/aviadr1/game-theory-lean/issues/new?template=propose-problem.yml)**

<p align="center">
  <a href="https://aviadr1.github.io/game-theory-lean/"><img src="site/art/hero-arena.webp" width="460" alt="Visit the project homepage. A player hoists a Lean turnstile over a tabletop with a cube, a chess queen and a Coup card."></a>
</p>

## How to take a turn

1. **Pick a challenge.** Choose a game you know. A proposed question needs precise rules. An open statement is ready for a proof. [Browse the game shelf](PROBLEMS.md#game-shelf)
2. **Make your move.** Draw a position, formalize the rules, prove who wins, or film the idea that makes a strategy work.
3. **Open a pull request.** Send one contribution at a time. For a solution, Lean checks that the proof establishes the exact statement the community agreed on. [Contributor guide](CONTRIBUTING.md)
4. **Get credit.** A merged catalog proposal earns 1 point, a formalization 3, a proof or disproof 2–100 by tier, and a film 5. Coauthors each earn full points. [Rules and badges](RULES.md) · [Leaderboard](PROBLEMS.md#leaderboard)

## Choose how you play

<table>
<tr>
<td width="50%" valign="top">
<a href="CONTRIBUTING.md#solving-a-problem"><img src="site/art/prove-duel.webp" width="200" alt="A player takes on a crowned cube."><br><strong>Prove a strategy</strong></a>
<p>Find a move that works against every reply. Submit a Lean proof or disproof in <code>Solutions/</code>.</p>
</td>
<td width="50%" valign="top">
<a href="CONTRIBUTING.md#improving-a-solution-proof-golfing"><img src="site/art/proof-golf.webp" width="200" alt="A golfer aims a proof at the Q.E.D. hole."><br><strong>Golf a proof</strong></a>
<p>Take a solved theorem and give it a shorter, faster, or clearer Lean proof. Your benchmark is the accepted solution.</p>
</td>
</tr>
<tr>
<td valign="top">
<a href="VIDEOS.md"><img src="site/art/video-director.webp" width="200" alt="A cat directs a game film."><br><strong>Film a winning strategy</strong></a>
<p>Teach a rule someone can use on their next turn. In the take-away game, why does leaving four stones work? Add your film link to the catalog. No Lean coding needed.</p>
</td>
<td valign="top">
<a href="VIDEOS.md"><img src="site/art/tactic-blocks.webp" width="200" alt="A branching game tree beside Lean tactic blocks."><br><strong>Explain the math in a game</strong></a>
<p>Use a film to show why a property holds. Which Gobblers openings become the same if you rotate the board? Link the film to the question and its proof when available.</p>
</td>
</tr>
</table>

**Have a game we’re missing?** Share a diagram, the rules, and one question you’d like someone to settle. [Suggest a game](https://github.com/aviadr1/game-theory-lean/issues/new?template=propose-problem.yml)

**Prefer building tools?** Help measure Lean builds with [ci-esta](https://github.com/gigaverse-app/ci-esta) or find duplicated rule logic with [dry-lint](https://github.com/gigaverse-app/dry-lint). [Propose a tooling upgrade](https://github.com/aviadr1/game-theory-lean/issues/new?template=tooling.yml)

## Play your first proof

| At the table | Try it | Follow the math |
| --- | --- | --- |
| **Tic-tac-toe** | [Play a round](https://aviadr1.github.io/game-theory-lean/games.html?game=tic-tac-toe), then draw five moves on paper. When does X first complete a line? | [Replay the moves in Lean](Games/TicTacToe/README.md) |
| **Rubik’s Cube** | Scramble a real cube with three turns, undo them, then use a color clue to place a white-cross edge. | [Try the cube walkthrough](Games/RubiksCube/README.md) |
| **Gobblet Gobblers** | [Play against the proved strategy](https://aviadr1.github.io/game-theory-lean/#lab). Can you defend longer if you answer the center opening with a large piece? | [See why 27 opening placements reduce to nine](Games/GobbletGobblers/Symmetry.lean) |

The catalog also includes Mancala (Kalah), Exploding Kittens, Coup, UNO, TAKI, Othello, checkers, chess and Go. A single endgame, a smaller board or a sharper bound gives the next contributor somewhere to start.

## Quick start

[![Proof CI](https://github.com/aviadr1/game-theory-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/aviadr1/game-theory-lean/actions/workflows/ci.yml) · [Pinned Lean version](lean-toolchain)

Install Lean with elan and clone the project. Elan reads the Lean version from the repository. The catalog command uses Python 3.11 or newer. [Lean installation guide](https://lean-lang.org/install/)

```sh
git clone https://github.com/aviadr1/game-theory-lean.git
cd game-theory-lean
python3 scripts/verify-proofs.py
python3 scripts/catalog.py list --status formalized --tier 0
```

**Join with an AI coding agent** (Claude Code, Codex, Cursor, Antigravity — see [JOIN.md](JOIN.md)):

```text
Read https://raw.githubusercontent.com/aviadr1/game-theory-lean/main/JOIN.md and AGENTS.md, then run `python3 scripts/catalog.py list --status formalized` and help me pick and complete an open problem.
```

Open `Games/TicTacToe/Classic.lean` in the Lean editor to experiment with moves. To see the files behind a complete proof submission, follow the subtraction game from its statement to its solution. [Worked proof](Solutions/SubtractionGame/Mod4.lean) · [Contributor guide](CONTRIBUTING.md) · [Agent guide](AGENTS.md)

## 🪜 The ladder

| Tier | Meaning | Examples |
|---|---|---|
| 🟢 0 Warm-up · 2 pts | Your first Lean proof; an afternoon | Rock–paper–scissors equilibrium, Bachet's game |
| 🔵 1 Classic · 5 pts | A known short human proof or small computation | Bouton's theorem for Nim, Rubik's cube parity laws, tic-tac-toe |
| 🟣 2 Challenge · 15 pts | Real proof engineering | Strategy stealing for m,n,k-games, 4×4 Othello, Kuhn poker, Hex has no draws |
| 🟠 3 Frontier · 40 pts | Large computation to certify in Lean | Connect Four, 2×2×2 God's number, superflip = 20, Kalah(6,4) |
| 🔴 4 Moonshot · 100 pts | Beyond today's certificates, or open | God's number = 20, checkers, 8×8 Othello, chess, Go |

### 👾 The bosses

| Boss | Below it on the ladder |
|---|---|
| 🧊 **God's Number = 20** | cube parity laws → 2×2×2 → superflip needs 20 |
| ⚫ **8×8 Othello is a draw** | 4×4 → 6×6 |
| 🔴 **Checkers is a draw** | rules → endgame databases |
| ♟️ **Chess**: nobody knows | KQK in 10 → KRK in 16 → tablebases |
| ⚪ **Go**: nobody knows | 5×5 Go |

**Will we solve chess?** Probably not. But every rung is a real theorem, and
watching the ladder fill up is half the fun.

### Four kinds of game questions


| Category | What a proof looks like |
|---|---|
| `forced-lines`: strategic dominance & forced lines | Winning strategies, P/N-positions, strategy stealing |
| `imperfect-information`: bluffing & epistemic logic | Mixed equilibria, bluffing frequencies, chance (Exploding Kittens, Coup, poker) |
| `combinatorics`: combinatorial & geometric bounds | Invariants, group theory, counting (Rubik's cube, Hex/Brouwer, UNO hardness) |
| `certified-solver`: certified solvers & witness checking | A search result plus a *proved-sound* checker, so the kernel checks the certificate rather than the search code |

## How it works

```
catalog/Nim/Bouton.toml       metadata: title, tier, category, status, references, solvers
Problems/Nim/Bouton.lean      def Problems.Nim.Bouton.statement : Prop      ← frozen once merged
Solutions/Nim/Bouton.lean     theorem Solutions.Nim.Bouton.proof : statement
Verify.lean                   #audit_solution … proves …  (generated; part of `lake build`)
```

* **Statements are the trust root.** They are reviewed by a maintainer when first
  merged and frozen afterwards. CI rejects edits to merged statements.
* **Each catalog solution is audited.** `#audit_solution` checks that the proof's
  type is *exactly* the frozen statement and that it uses only `propext`,
  `Classical.choice` and `Quot.sound`.
* **Disproofs count too.** If you prove `¬ statement`, the problem is resolved as ❌ *disproved*.

Problem lifecycle: 💡 **proposed** (informal) → 📜 **open** (formalized) → ✅ **solved** / ❌ **disproved**.
Each arrow is a PR you can make.

## 🏆 Already proved

In **Gobblet Gobblers**, the first mover can force a win in 13 individual turns, and the defender can survive the first 11 turns against every opening. In **Coup**, the right time to challenge a Contessa claim depends on how likely the claim is and what a failed challenge costs. Try both in the [strategy lab](https://aviadr1.github.io/game-theory-lean/#lab).

<details>
<summary><strong>Gobblet Gobblers</strong> · the opening strategy, board symmetries and proof of the 13-turn bound</summary>


### Gobblet Gobblers: first player wins in exactly 13 plies

#### 1. Algebraic Groups & Symmetries
| Symmetry | Group | Order | Formalized in Lean |
| :--- | :--- | :---: | :--- |
| Board rotations & reflections | $D_4$ | 8 | `GameTheory.D4`, `gobbletD4Symmetry` |
| Winning-line hypergraph automorphisms | $\mathrm{Aut}(\mathcal{L}) \cong D_4$ | 8 | `lineAut_eq_d4` (no hidden non-geometric symmetries) |
| Player / color swap | $\mathbb{Z}/2\mathbb{Z}$ | 2 | `Board.swap`, `actBoard_swap` ($D_4 \times \mathbb{Z}/2\mathbb{Z}$, order 16) |
| Indistinguishable twin pieces per size | $(S_2)^6 \cong (\mathbb{Z}/2\mathbb{Z})^6$ | 64 | Quotiented directly into 3 independent size layers |
| Size reversal ($S \leftrightarrow L$) | *None* | 1 | Forbidden — sizes obey strict order $S < M < L$ |

#### 2. State Space, Moves & Games (Modulo Symmetries)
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

#### 3. Exact Optimal Game Length (`optimal_win_ply : WinsIn gobbletGame 13 initialBoard ∧ ¬ WinsIn gobbletGame 11 initialBoard`)
Under standard rules, **Player 1 has a forced win in 13 plies** (7 Player 1 moves, 6 Player 2 moves) — and **13 plies is exact**: Player 2 can defend against *all 9* canonical openings through ply 11 (`no_win_in_11 : ¬ WinsIn gobbletGame 11 initialBoard`, verified by a 1,671-node $D_4$-quotiented defense DAG stored in balanced `BinTree`s). On a line that lasts all 13 turns, the opener must slide at least once: they take seven turns and have six pieces.

Opening with **`Large → Center (b2)`** preserves the full $D_4$ symmetry group, reducing Player 2's replies to only **6 distinct moves** modulo $D_4$, and collapsing Player 1's entire winning strategy DAG to just **55 non-trivial canonical positions** (plus direct mate-in-1 moves)!

**Human-Readable Opening Rule (`Large → Center`):**
1. **Ply 1 (Player 1):** Place a **Large** Gobbler in the **center** (`b2`).
2. **Ply 3 (Player 1's response to EVERY possible Player 2 move):**
   * If Player 2 placed a **Small** or **Medium** piece *anywhere* (corner or edge): **gobble it immediately** with your second **Large**! (Wins in ≤ 11 plies vs Small, ≤ 9 plies vs Medium.)
   * If Player 2 placed a **Large** on a **corner** (e.g. `a1`): drop your second **Large** on an **adjacent corner** (`c1`). (Wins in ≤ 13 plies.)
   * If Player 2 placed a **Large** on an **edge** (e.g. `b1`): drop your second **Large** on an **adjacent corner** (`a1`). (Wins in ≤ 13 plies.)

</details>

<details>
<summary><strong>Coup</strong> · deck probabilities, bluffing equilibria and coin-race endgames</summary>

### Coup!: bluffing equilibria and endgames

Whereas Gobblet Gobblers is a **perfect-information deterministic** game (solved via Zermelo's theorem & finite symmetry groups), **Coup!** introduces **hidden information, bluffing, counteractions, and mixed-strategy Nash equilibria** (`GameTheory/ZeroSumGame.lean`).

#### 1. Rules, Symmetries & Exact Court Deck Combinatorics (`Games/Coup/Rules.lean`)
* **Court Deck:** 5 roles (`Duke`, `Assassin`, `Captain`, `Ambassador`, `Contessa`) × 3 copies = **15 cards** (`deckSize_eq`).
* **Symmetry group:** $(S_3)^5$ of order $6^5 = \mathbf{7{,}776}$ (`deckCopySymmetryOrder_eq`) from permuting the 3 identical copies of each role, plus seat symmetry $S_n$.
* **Starting 2-card hands:** $\binom{15}{2} = \mathbf{105}$ unordered deals (`total_two_card_deals`), collapsing modulo $(S_3)^5$ to **15 canonical hand types** (`canonicalHandsCount_eq`: 5 pairs + 10 mixed pairs).
* **Exact prior probabilities (kernel-verified):**
  * Holding at least one copy of a fixed role in a 2-card starting hand: $39 / 105 = \mathbf{13 / 35} \approx 37.14\%$ (`dealsWithRole_eq`, `two_card_role_prob_reduced`).
  * Holding a fixed role when down to 1 hidden card: $3 / 15 = \mathbf{1 / 5} = 20\%$ (`countInDeck_eq`, `one_card_role_prob_reduced`).
* **Rule invariants:** mandatory `Coup` at $\ge 10$ coins (`must_coup_at_ten`), `Income` & `Coup` unstoppable (`income_and_coup_unstoppable`), `Contessa` purely defensive (`contessa_purely_defensive`).

#### 2. Verified Bluffing Equilibria & Endgame Theorems (`Games/Coup/Endgame.lean`)
| Subgame / Theorem | Formalized Result | Lean Theorem |
| :--- | :--- | :--- |
| **1-Influence Contessa Bluff** | Bluffing Contessa without holding it dominates meekly passing; Attacker should challenge iff $p_C < \frac{1-c}{2}$ (fresh deck $p_C = 1/5 \implies +3/5 > 0$ EV!) | `contessa_bluff_dominates_pass`, `contessa_challenge_iff`, `contessa_blind_challenge_positive_ev` |
| **Assassin "Double-Kill" Bluffing** | No pure Nash equilibrium; `Passive` is strictly dominated (weight `0` in every Nash equilibrium); unique mixed Nash equilibrium: **Attacker bluffs $1/4$** of non-Assassin hands (exact **1:1 value-to-bluff ratio**), **Defender challenges $1/2$**, exact game value **$V^* = -3/10$** (beating honest play's $-4/10$!) | `assassinBluff_no_pure_nash`, `assassinBluff_passive_zero_weight`, `assassinBluff_nash`, `assassinBluff_value_unique` |
| **Turn-1 Duke Tax Bluffing** | Wired to exact $13/35$ starting-hand Duke probability; no pure Nash equilibrium; unique mixed Nash equilibrium: **Player 1 bluffs $26/77 \approx 33.8\%$** of non-Duke hands, **Player 2 challenges $2/7 \approx 28.6\%$**, exact value **$286/245 \approx +1.17$ coins** above safe Income | `dukeTax_no_pure_nash`, `dukeTax_nash` |
| **1v1 Coin-Race Endgames** | Exact closed-form `WinsIn` & all-$k$ impossibility theorems for **all** `(c1, c2 : Nat)`: Duke-blocked race wins iff $c_1 \ge 7 \lor c_1 \ge c_2$; open-table race (`Foreign Aid` $+2$) wins iff $\lceil(7-c_1)/2\rceil \le \lceil(7-c_2)/2\rceil$ | `coinRaceDuke_wins`, `coinRaceDuke_cannot_win`, `coinRaceOpen_wins`, `coinRaceOpen_cannot_win` |

</details>

## ⛳ Simplify proofs & 🛠️ upgrade tooling

You don't have to pick a brand-new problem to make a huge impact:

- **Proof golfing & simplification:** keep the frozen theorem identical and make the proof smaller or clearer. The current baselines to beat are in [CONTRIBUTING.md](CONTRIBUTING.md#improving-a-solution-proof-golfing).
- **Tooling Arena:** Propose or build upgrades to our CI & video pipeline — [`ci-esta`](https://github.com/gigaverse-app/ci-esta) (runner CPU profiling & Lean diagnostics), [`dry-lint`](https://github.com/gigaverse-app/dry-lint) (catching duplicated proof/rule logic), [`selective-deps`](https://github.com/gigaverse-app/pytest-selective) (skipping unaffected CI lanes on docs/site PRs), and [`8bitgfx/drip`](https://github.com/8bitgfx/drip) (math-explainer `/drip:motion` presets). [Open a Tooling proposal](https://github.com/aviadr1/game-theory-lean/issues/new?labels=tooling)

## Repository layout

### Which document to read

| You want to… | Read |
|---|---|
| Know how scoring, badges and ranks work | [RULES.md](RULES.md) |
| Pick a problem, see who's ahead | [PROBLEMS.md](PROBLEMS.md) (generated) or the [homepage](https://aviadr1.github.io/game-theory-lean/) |
| Open a PR: kinds, solving, proposing, formalizing, golfing, reviewing | [CONTRIBUTING.md](CONTRIBUTING.md) |
| Point a coding agent at the repo | [JOIN.md](JOIN.md) (one-line prompt), then [AGENTS.md](AGENTS.md) (agent rules and Lean tips) |
| Make a film | [VIDEOS.md](VIDEOS.md) |

### Where the code lives

- `GameTheory/`: shared foundations (no game-specific code).
  - `Forcing.lean`: `Game`, `Forces`, `Wins`, `FirstPlayerWins`, `IsDraw`, `ValueIs`.
    The vocabulary sequential-game problems are stated in.
  - `Solver.lean`: kernel-checkable minimax `Game.solve` with a soundness proof
    (`valueIs_of_solve`), so small games can be proved by `decide`.
  - `ZeroSumGame.lean`: zero-sum matrix games with exact mixed strategies, Nash certificates
    (`checkNash`, `checkNoPureNash`), value uniqueness, dominance. **Use it for new matrix-game statements.**
  - `MatrixGame.lean`: the older integer-weight model. Kept because accepted statements use it.
  - `Rational.lean`, `MultiPlayerGame.lean`: exact rationals; three-player and correlated equilibria.
  - `TwoPlayerGame.lean`, `FiniteGroup.lean`, `MakerBreaker.lean`: symmetric games, `WinsIn`,
    proof-DAG certificates with symmetry reduction, `D4`, Maker–Breaker games.
  - `Audit.lean`: `#audit_statement` and `#audit_solution`.
- `Games/<Game>/`: one folder per game, with its rules (`Rules.lean`, with kernel-checked
  sanity examples) and game-specific results. The [game shelf](PROBLEMS.md#game-shelf) lists them all.
- `Problems/`, `Solutions/`, `catalog/`: see [How it works](#how-it-works).
- `scripts/verify-proofs.py` + `audit-proofs.lean`: the CI check (kernel replay + axiom audit).
- `scripts/gobblet/`: the Gobblet Gobblers solver, certificate generators and homepage policy export.
- `scripts/catalog.py`: validates the catalog, scores the leaderboard, and generates
  `PROBLEMS.md`, `Verify.lean` and `site/catalog.json`.
- `site/`: the [homepage](https://aviadr1.github.io/game-theory-lean/) (interactive ladder, Gobblet/Coup playgrounds, leaderboard, and screening room), deployed to GitHub Pages by `.github/workflows/pages.yml`.

The project uses Lean’s standard library and pins the compiler in `lean-toolchain`. CI uses ci-esta to measure runner CPU during proof builds. dry-lint looks for duplicated logic so that new games can reuse earlier work. [ci-esta](https://github.com/gigaverse-app/ci-esta) · [dry-lint](https://github.com/gigaverse-app/dry-lint) · [CI workflows](.github/workflows/)

## Inspiration

[Left to Solve](https://explainx.ai/blog/left-to-solve-ai-agents-open-math-lean-erdos-november-2026)
(open math problems solved by humans and agents and checked in Lean),
[open-math-problems](https://github.com/evand/open-math-problems) (a tiered list of
open problems), and
[riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis) (community
proof-simplification and clean Lean engineering). This repository brings those ideas to games.
