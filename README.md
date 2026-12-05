<h1 align="center">Beat real games. Prove it in Lean 4.</h1>

<p align="center"><strong><a href="https://aviadr1.github.io/game-theory-lean/">Visit the interactive homepage</a> · <a href="#technical-quick-start">Technical quick start</a> · <a href="#proof-deep-dives">Proof deep dives</a></strong></p>

<p align="center">
  <a href="https://aviadr1.github.io/game-theory-lean/"><img src="site/art/hero-arena.webp" width="210" alt="Play and explore Game Theory Lean on the homepage."></a>
</p>

<p align="center"><strong>Game Theory Lean</strong> is a community for engineers and mathematicians who learn by playing games.<br>
Bring a question from your table, turn an argument into code, or build a faster way to check a proof.</p>

<p align="center">
  <strong><a href="PROBLEMS.md">Challenge ladder</a> ·
  <a href="RULES.md">Rules &amp; scoring</a> ·
  <a href="https://aviadr1.github.io/game-theory-lean/#film">Watch the films</a> ·
  <a href="VIDEOS.md">Make a film</a> ·
  <a href="JOIN.md">Join with an agent</a> ·
  <a href="CONTRIBUTING.md">Contribute</a></strong>
</p>

<p align="center">Every challenge has a page, a playable game where one fits, and a brief for AI agents:
<a href="https://aviadr1.github.io/game-theory-lean/c/">browse every challenge</a> ·
<a href="https://aviadr1.github.io/game-theory-lean/llms.txt">llms.txt</a> ·
<a href="https://aviadr1.github.io/game-theory-lean/api/index.json">JSON API</a></p>

<p align="center">
  <a href="https://github.com/aviadr1/game-theory-lean/actions/workflows/ci.yml?query=branch%3Amain"><img src="https://github.com/aviadr1/game-theory-lean/actions/workflows/ci.yml/badge.svg?branch=main" alt="CI on main"></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean-v4.36.0-0b3d91" alt="Lean v4.36.0"></a>
  <a href="CONTRIBUTING.md#the-rules-for-proofs"><img src="https://img.shields.io/badge/sorry-0-2f7051" alt="Accepted proofs contain zero sorry placeholders"></a>
  <a href="scripts/audit-proofs.lean"><img src="https://img.shields.io/badge/axioms-standard%20only-2f7051" alt="Only standard Lean axioms are allowed"></a>
  <a href="JOIN.md"><img src="https://img.shields.io/badge/humans%20%2B%20agents-welcome-a14425" alt="Humans and AI agents welcome"></a>
</p>

## Technical quick start

Install [elan](https://lean-lang.org/install/), Git, and Python 3.11 or newer. Elan selects the [pinned Lean version](lean-toolchain). To build and replay one complete proof locally:

```sh
git clone https://github.com/aviadr1/game-theory-lean.git
cd game-theory-lean
python3 scripts/verify-proofs.py --modules Solutions.SubtractionGame.Mod4
```

Open the [take-away game statement](Problems/SubtractionGame/Mod4.lean). It says the second player wins exactly when the starting pile is a multiple of four:

```lean
def statement : Prop :=
  ∀ n : Nat, (game [1, 2, 3] n).SecondPlayerWins ↔ n % 4 = 0
```

The [rules](Games/SubtractionGame/Rules.lean) define legal moves. The [solution](Solutions/SubtractionGame/Mod4.lean) uses strong induction on the pile size to cover every legal reply. The [audit](scripts/audit-proofs.lean) checks that the theorem has exactly the frozen statement as its type, checks its axiom dependencies, and replays its declarations in the Lean kernel.

To find a first contribution, run `python3 scripts/catalog.py list --status formalized --tier 0`. Run `python3 scripts/verify-proofs.py` for the full repository check. [How to submit a proof](CONTRIBUTING.md#solving-a-problem)

## Pick a project

<table>
<tr>
<td width="50%" valign="top">
<a href="Games/RubiksCube/Moves.lean"><img src="site/art/prove-duel.webp" width="145" alt=""><br><strong>From code to proof</strong></a>
<p>Start with a Boolean Rubik’s Cube checker. Follow <code>checkSolution_sound</code> to see why <code>true</code> guarantees legal turns and a solved cube.</p>
</td>
<td width="50%" valign="top">
<a href="Games/GobbletGobblers/Symmetry.lean"><img src="site/art/tactic-blocks.webp" width="145" alt=""><br><strong>From mathematics to Lean</strong></a>
<p>Reduce 27 Gobblers openings to nine by symmetry. Follow the Lean proofs that these representatives cover every opening and belong to distinct orbits.</p>
</td>
</tr>
<tr>
<td valign="top">
<a href="https://aviadr1.github.io/game-theory-lean/games.html?game=takeaway"><img src="site/art/video-director.webp" width="145" alt=""><br><strong>Teach at the kitchen table</strong></a>
<p>Play with 12 counters. Take one, two, or three each turn. The last counter wins. Ask your child who should go first with 16. <a href="Solutions/SubtractionGame/Mod4.lean">See the induction.</a></p>
</td>
<td valign="top">
<a href="CONTRIBUTING.md#improving-a-solution-proof-golfing"><img src="site/art/proof-golf.webp" width="145" alt=""><br><strong>Engineer a better proof</strong></a>
<p>Can you shrink the Gobblers defense certificate below 1,671 nodes? Try proof golf, profile replay time in CI with <a href="https://github.com/gigaverse-app/ci-esta">ci-esta</a>, or find repeated logic with <a href="https://github.com/gigaverse-app/dry-lint">dry-lint</a>.</p>
</td>
</tr>
<tr>
<td colspan="2">
<a href="JOIN.md"><strong>Experiment with an agent</strong></a>
<p>Try this with your coding agent: “Pick an open game problem with me. You try to break my conjecture. If it survives, let’s write a Lean proof and run it.”</p>
</td>
</tr>
</table>

## Proof deep dives

**Gobblet Gobblers.** The opener can force a win in 13 individual turns, and the defender can hold out through turn 11 against every opening. The winning certificate covers 55 positions up to symmetry, plus direct wins in one move. The lower-bound certificate checks every opening. [Walkthrough](docs/games/gobblet-gobblers.md) · [Winning strategy](Games/GobbletGobblers/Strategy.lean) · [Lower bound](Games/GobbletGobblers/LowerBound.lean) · [Play the match](https://aviadr1.github.io/game-theory-lean/games.html?game=gobblers)

**Tic-tac-toe.** Start after X plays A1 and B2 and O plays B1 and C3. Find a move that threatens two lines, let the computer block one, and finish the other. [Play the corner fork](https://aviadr1.github.io/game-theory-lean/games.html?game=corner-fork) · [Lean statement](Problems/MNK/CornerFork.lean)

The [game shelf](PROBLEMS.md#game-shelf) ranges from Nim, Mancala, and Exploding Kittens to checkers, chess, and Go. Pick a position from a game you love and ask one question someone could settle with a proof. [Play a game](https://aviadr1.github.io/game-theory-lean/games.html) · [Propose a question](https://github.com/aviadr1/game-theory-lean/issues/new?template=propose-problem.yml) · [Leaderboard](PROBLEMS.md#leaderboard)

## Inspiration

| Project | What we borrowed for games |
| --- | --- |
| [Left to Solve](https://explainx.ai/blog/left-to-solve-ai-agents-open-math-lean-erdos-november-2026) | Humans and agents can work on the same open question. Lean checks the proof whoever wrote it. |
| [open-math-problems](https://github.com/evand/open-math-problems) | A tiered catalog lets a first proof about a handful of stones sit on the same ladder as a chess endgame. |
| [Riemann Hypothesis in Lean](https://github.com/leanprover-community/riemann-hypothesis) | An accepted proof gives the next contributor something to improve. Our proof-golf challenges credit shorter arguments and smaller certificates. |

## License

[Apache License 2.0](LICENSE). Each author keeps the copyright in their work: challenges belong
to the people who issued them, proofs to their provers, films to their makers, and the site
and tooling to the Game Theory Lean authors. [NOTICE](NOTICE) has the details, including
third-party fonts and icons.
