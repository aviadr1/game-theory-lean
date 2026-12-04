<h1 align="center">Beat real games. Prove it in Lean 4.</h1>

<p align="center">
  <img src="site/art/hero-arena.webp" width="320" alt="A player lifts a Lean turnstile over a tabletop with a cube, a chess queen and a Coup card.">
</p>

<p align="center"><strong>Game Theory Lean</strong> is a community for engineers and mathematicians who learn by playing games.<br>
Bring a question from your table, turn an argument into code, or build a faster way to check a proof.</p>

<p align="center">
  <strong><a href="PROBLEMS.md">Browse challenges</a> ·
  <a href="https://aviadr1.github.io/game-theory-lean/games.html">Play a game</a> ·
  <a href="https://github.com/aviadr1/game-theory-lean/issues/new?template=propose-problem.yml">Propose a question</a></strong>
</p>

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
<a href="https://aviadr1.github.io/game-theory-lean/#stone-table"><img src="site/art/video-director.webp" width="145" alt=""><br><strong>Teach at the kitchen table</strong></a>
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

## What has the community proved?

**Gobblet Gobblers.** The opener can force a win in 13 individual turns, and the defender can hold out through turn 11 against every opening. Play against the strategy, then follow the 55 positions in its winning certificate and the direct wins that finish its branches. [Play the match](https://aviadr1.github.io/game-theory-lean/#lab) · [Explore the proof](docs/games/gobblet-gobblers.md)

**Coup.** Someone blocks your assassination by claiming Contessa. Should you challenge? The endgame proof gives an exact threshold that depends on the chance they hold the card and the cost of a failed challenge. [Explore the bluffing and endgame results](docs/games/coup.md)

The [game shelf](PROBLEMS.md#game-shelf) ranges from Nim, Mancala, and Exploding Kittens to checkers, chess, and Go. A contribution can be a new question, a formalization, a proof or disproof, or a [film](VIDEOS.md) teaching the strategy or the math. [Contributor guide](CONTRIBUTING.md) · [Scoring](RULES.md) · [Leaderboard](PROBLEMS.md#leaderboard)

## Run the proofs

Install [Lean with elan](https://lean-lang.org/install/) and Python 3.11 or newer. These commands list open warm-ups and run the proof checks used in CI.

```sh
git clone https://github.com/aviadr1/game-theory-lean.git
cd game-theory-lean
python3 scripts/catalog.py list --status formalized --tier 0
python3 scripts/verify-proofs.py
```

Inspired by [Left to Solve](https://explainx.ai/blog/left-to-solve-ai-agents-open-math-lean-erdos-november-2026), [open-math-problems](https://github.com/evand/open-math-problems), and the [Lean community’s Riemann hypothesis project](https://github.com/leanprover-community/riemann-hypothesis).
