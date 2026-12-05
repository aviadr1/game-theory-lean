# The rules of the game

Our game is **beating other games**. Each problem in the [catalog](PROBLEMS.md) is a
question about a real game: who wins, is it a draw, can that cube position be
reached, how often should you bluff. The community scores by answering these
questions with a Lean proof the kernel accepts, and then by showing the world why
the answer is true.

The opponents get harder as you go up: rock–paper–scissors, then Nim, tic-tac-toe,
Othello, Connect Four, the Rubik's Cube, and finally the bosses: checkers, chess
and Go.

## How you score

There are four moves. Each one is a pull request, and each one scores points.

| Move | What you do | Points |
|---|---|---:|
| 💡 **Propose** | Add a precise question about a game to `catalog/` (credited in `proposed_by`) | **1** |
| 📐 **Formalize** | Turn a proposed question into a frozen Lean statement (credited in `formalized_by`) | **3** |
| ✅ **Prove** | Prove the statement, or disprove it (credited in `solved_by`) | **2 · 5 · 15 · 40 · 100** by tier |
| 🎬 **Film** | Make a video about a problem: the game, the question, and the idea that cracks it (a `[[videos]]` entry) | **5** |

Proof points depend on the problem's tier:

| Tier | | Points | What it feels like |
|---|---|---:|---|
| 0 | 🟢 Warm-up | 2 | Your first Lean proof. An afternoon. |
| 1 | 🔵 Classic | 5 | A known proof or small computation, made airtight. |
| 2 | 🟣 Challenge | 15 | Real proof engineering. You'll learn something. |
| 3 | 🟠 Frontier | 40 | Known by computer and **never machine-checked**. Nobody has done this. |
| 4 | 🔴 Moonshot | 100 | A boss. Beyond today's certificates, or open. |

Points are counted by [`scripts/catalog.py`](scripts/catalog.py) from the catalog,
so the leaderboard in [PROBLEMS.md](PROBLEMS.md) and on the homepage is always
up to date. Co-authors each get the full points: teaming up is encouraged.

Research challenges also earn the ordinary proposal, formalization and solve points.
The catalog lists cross-game theory topics on their own shelf. Board Cleared, Game
Hopper and Hat Trick count contributions to game prefixes. A theorem can appear
in several research programs under its single catalog ID.

### Other ways to play

Some contributions don't score points but earn public credit in the PR and its
review: **golfing** a proof (same theorem, smaller or clearer proof), **tooling**
(CI, checkers, the homepage), and **reviewing** other people's PRs. Each kind of
PR and its title prefix is described in
[CONTRIBUTING.md](CONTRIBUTING.md#one-contribution-per-pull-request).

## Achievements

| Badge | How to earn it |
|---|---|
| 🩸 First Blood | Solve your first problem |
| 🪜 Ladder Climber | Solve problems in three different tiers |
| 💥 Myth Buster | Disprove a statement (yes, even one we seeded) |
| 🏔️ Frontier | Solve a Tier 3 problem |
| 🌕 Moonshot | Solve a Tier 4 problem |
| 📐 Rule Maker | Formalize three problems |
| 🎬 Director | Make a video for a problem |
| 🧩 Full Stack | Propose, formalize, solve **and** film the same problem |
| 🎓 Polymath | Solve problems in all four categories |
| 🃏 Bluff Master | Solve three imperfect-information problems |
| 🎩 Hat Trick | Solve three problems about the same game |
| 🧭 Pioneer | Solve a problem whose answer was not known before (❓ in the catalog) |
| 🏁 Board Cleared | Help settle the last open problem of a game (one with at least two formalized problems) |
| 🎲 Game Hopper | Contribute to problems about five different games |
| 🔭 Scout | Propose five problems |

### Ranks

Your points set your rank on the leaderboard:

| Rank | Points |
|---|---:|
| ♟️ Pawn | 0 |
| ♞ Knight | 10 |
| ♝ Bishop | 30 |
| ♜ Rook | 75 |
| ♛ Queen | 150 |
| ♚ King | 400 |

### The game shelf

[PROBLEMS.md](PROBLEMS.md#game-shelf) shows a progress bar for every game: how much of
it has been settled. Pick a game you love and clear its board.

## The bosses

These are the Tier 4 problems. Nobody expects them to fall soon, and that's what
makes them bosses. Each one has smaller problems below it that you can solve on the
way up.

- 🧊 **God's Number** (`RubiksCube/GodsNumber`): every cube position solves in
  ≤ 20 moves. Below it: the parity laws, the 2×2×2 cube, the superflip.
- ⚫ **8×8 Othello is a draw** (`Othello/Othello8`). Below it: 4×4, then 6×6.
- 🔴 **Checkers is a draw** (`Checkers/Draw`). Below it: the rules, then endgame databases.
- ♟️ **Chess** (`Chess/Value`): nobody knows. Below it: KQK, KRK, tablebases.
- ⚪ **Go** (`Go/Go19`): nobody knows. Below it: 5×5 Go.

## Fair play

The Lean kernel is the referee, and it can't be bribed.

1. **No `sorry`, no new axioms, no `native_decide`.** `#audit_solution` checks every
   proof, and CI fails if any of these appear.
2. **Statements are frozen.** You score by proving the question as it was asked,
   not by changing it. If you find a bug in a statement, report it: a good
   statement-bug report can turn into a 💥 disproof.
3. **Credit is public and honest.** List every human co-author. If an AI helped,
   name it in `ai_assisted`. That's for transparency, not a penalty (see [AGENTS.md](AGENTS.md)).
4. **Videos must tell the truth.** Anything a video presents as proved must be the
   Lean theorem in this repo, and the video should name it. Conjectures and
   folklore are welcome, but call them that.
5. **Play nice.** Claim a problem by opening a draft PR, and don't take over
   someone else's draft without asking. One scored video per person per problem.

## Winning

There's no final whistle. The community wins every time a game moves up from
💡 to 📜 to ✅ and gets a video explaining why. Watching the ladder fill up
is the fun of it. Will we ever reach chess? Probably not. Let's find out how far we get.
