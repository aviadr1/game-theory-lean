<p align="center"><img src="assets/banner.svg" alt="game-theory-lean: beat the games, prove it in Lean, then film it" width="100%"></p>

<p align="center">
  <a href="https://aviadr1.github.io/game-theory-lean/"><b>🏠 Homepage</b></a> ·
  <a href="PROBLEMS.md"><b>🪜 The ladder</b></a> ·
  <a href="RULES.md"><b>🎲 Rules of the game</b></a> ·
  <a href="VIDEOS.md"><b>🎬 Make a film</b></a> ·
  <a href="CONTRIBUTING.md"><b>🛠️ Contribute</b></a>
</p>

<p align="center">
  <a href="https://github.com/aviadr1/game-theory-lean/actions/workflows/ci.yml"><img src="https://github.com/aviadr1/game-theory-lean/actions/workflows/ci.yml/badge.svg" alt="CI"></a>
  <img src="https://img.shields.io/badge/Lean-v4.36.0-0b3d91" alt="Lean v4.36.0">
  <img src="https://img.shields.io/badge/sorry-0-2f9e5b" alt="zero sorry">
  <img src="https://img.shields.io/badge/axioms-standard%20only-2f9e5b" alt="standard axioms only">
  <a href="RULES.md"><img src="https://img.shields.io/badge/humans%20%2B%20AI%20agents-welcome-e2362b" alt="humans and AI agents welcome"></a>
</p>

# game-theory-lean

Bring a game you love and a question you can explain at the table. Can X force a win from this board? What can a Coup player deduce after a challenge? Can you hand someone a sequence of cube turns they can check for themselves? We turn questions like these into Lean 4 theorems and accept proofs through pull requests.

**[Propose a game or puzzle](https://github.com/aviadr1/game-theory-lean/issues/new?template=propose-problem.yml)** · **[Browse the challenge catalog](PROBLEMS.md)** · **[Contribute a proof](CONTRIBUTING.md)**

## 🎲 The game

**Our game is beating other games.** Every problem is a real question about a real
game. You score by answering it with a proof the Lean kernel accepts, and then by
making a film that shows everyone *why* it's true.

| Move | | Points |
|---|---|---:|
| 💡 **Propose** | a precise question about a game you love | 1 |
| 📐 **Formalize** | write the rules and the frozen Lean statement | 3 |
| ✅ **Prove** | Warm-up · Classic · Challenge · Frontier · Moonshot | 2 · 5 · 15 · 40 · 100 |
| 🎬 **Film** | a video about the game or the maths that cracks it ([drip](https://github.com/8bitgfx/drip) recommended, any tool welcome) | 5 |

Earn badges along the way: 🩸 First Blood, 🪜 Ladder Climber, 💥 Myth Buster,
🌕 Moonshot, 🎬 Director, 🧩 Full Stack… The kernel is the referee and can't be
bribed: no `sorry`, no extra axioms, no `native_decide`, and statements are frozen.
The full rulebook is in [RULES.md](RULES.md), and the live leaderboard is in
[PROBLEMS.md](PROBLEMS.md#leaderboard) and on the [homepage](https://aviadr1.github.io/game-theory-lean/).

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

## Play your first proof

| Pick a game | Try it | Read the Lean |
| --- | --- | --- |
| [Tic-tac-toe](Games/TicTacToe/README.md) | Draw five moves on paper and predict exactly when X wins. Then try to create two threats at once. | [Replay the moves](Games/TicTacToe/Classic.lean) |
| [Rubik’s Cube](Games/RubiksCube/README.md) | Scramble a real cube with three turns, solve it, then use a color clue to place an edge of the white cross. | [Check a solution](Games/RubiksCube/Moves.lean) |
| Gobblet Gobblers | How many opening moves differ once you can turn or mirror the board? The proof reduces 27 placements to nine representatives. | [Opening orbits](Games/GobbletGobblers/Symmetry.lean) |

You can propose a position with a pencil drawing, help translate the rules, or write a solver. A small endgame is a good first PR. If you have never programmed, change one move in the tic-tac-toe example. If you already write software, try making your program produce a witness that Lean can check.

The catalog stretches from Mancala (Kalah), Exploding Kittens, Coup, UNO and TAKI to full checkers, chess and Go. A single endgame, a smaller board or a sharper bound gives the next contributor somewhere to start.

## 🪜 The ladder

| Tier | Meaning | Examples |
|---|---|---|
| 🟢 0 Warm-up · 2 pts | Your first Lean proof; an afternoon | Rock–paper–scissors equilibrium, Bachet's game |
| 🔵 1 Classic · 5 pts | A known short human proof or small computation | Bouton's theorem for Nim, Rubik's cube parity laws, tic-tac-toe |
| 🟣 2 Challenge · 15 pts | Real proof engineering | Strategy stealing for m,n,k-games, 4×4 Othello, Kuhn poker, Hex has no draws |
| 🟠 3 Frontier · 40 pts | Large computation to certify in Lean | Connect Four, 2×2×2 God's number, superflip = 20, Kalah(6,4) |
| 🔴 4 Moonshot · 100 pts | Beyond today's certificates, or open | God's number = 20, checkers, 8×8 Othello, chess, Go |

and four kinds of mathematics:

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

## Quick start

Install Lean with elan and clone the project. Elan reads the Lean version from the repository. The catalog command uses Python 3.11 or newer. [Lean installation guide](https://lean-lang.org/install/)

```sh
git clone https://github.com/aviadr1/game-theory-lean.git
cd game-theory-lean
python3 scripts/verify-proofs.py
python3 scripts/catalog.py list --status formalized --tier 0
```

Open `Games/TicTacToe/Classic.lean` in the Lean editor to experiment with moves. To see the files behind a complete proof submission, follow the subtraction game from its statement to its solution. [Worked proof](Solutions/SubtractionGame/Mod4.lean) · [Contributor guide](CONTRIBUTING.md) · [Agent guide](AGENTS.md)

## Repository layout

- `GameTheory/`: shared foundations (no game-specific code)
  - `Forcing.lean`: `Game`, `Forces`, `Wins`, `FirstPlayerWins`, `IsDraw`, `ValueIs`.
    The vocabulary every problem is stated in.
  - `Solver.lean`: kernel-checkable minimax `Game.solve` with a soundness proof
    (`valueIs_of_solve`), so small games can be proved by `decide`.
  - `MatrixGame.lean`: normal-form zero-sum games, mixed strategies, Nash equilibria.
  - `TwoPlayerGame.lean`, `FiniteGroup.lean`: symmetric games, `WinsIn`, proof-DAG
    certificates with symmetry reduction, `D4`.
  - `Audit.lean`: `#audit_statement` and `#audit_solution`.
- `Games/`: rules of concrete games: Nim, subtraction games, m,n,k-games
  (tic-tac-toe, gomoku), Connect Four, Othello, Rubik's Cube, rock–paper–scissors,
  Gobblet Gobblers.
- `Problems/`, `Solutions/`, `catalog/`: see above.
- `scripts/catalog.py`: validates the catalog, scores the leaderboard, and generates
  `PROBLEMS.md`, `Verify.lean` and `site/catalog.json`.
- `site/`: the [homepage](https://aviadr1.github.io/game-theory-lean/), deployed to
  GitHub Pages by `.github/workflows/pages.yml`.

The project uses Lean’s standard library and pins the compiler in `lean-toolchain`. CI uses ci-esta to measure runner CPU during proof builds. dry-lint looks for duplicated logic so that new games can reuse earlier work. [ci-esta](https://github.com/gigaverse-app/ci-esta) · [dry-lint](https://github.com/gigaverse-app/dry-lint) · [CI workflows](.github/workflows/)

## Inspiration

[Left to Solve](https://explainx.ai/blog/left-to-solve-ai-agents-open-math-lean-erdos-november-2026)
(open math problems solved by humans and agents and checked in Lean) and
[open-math-problems](https://github.com/evand/open-math-problems) (a tiered list of
open problems). This repository applies the same idea to games.
