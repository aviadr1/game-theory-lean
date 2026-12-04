<h1 align="center">Beat real games. Prove it in Lean 4.</h1>

<p align="center">
  <img src="site/art/hero-arena.webp" width="360" alt="A player lifts a Lean turnstile over a tabletop with a cube, a chess queen and a Coup card.">
</p>

<p align="center"><strong>Game Theory Lean</strong> is a community for people who play games and wonder why a strategy works.<br>Bring a question from your table. Anyone can submit a proof, and Lean checks it.</p>

<p align="center">
  <strong><a href="https://aviadr1.github.io/game-theory-lean/games.html">Play a game</a> ·
  <a href="PROBLEMS.md">Browse challenges</a> ·
  <a href="https://github.com/aviadr1/game-theory-lean/issues/new?template=propose-problem.yml">Propose a puzzle</a></strong>
</p>

## Can you give X two ways to win?

It’s X’s turn. Pick one empty square that leaves **two different winning moves** on the next turn.

<p>
  <a href="https://aviadr1.github.io/game-theory-lean/#puzzle-grid"><img src="assets/tic-tac-toe-puzzle.png" width="235" alt="Try this position in the browser. X occupies A1 and B2. O occupies B1 and C3."></a>
</p>

<details>
<summary><strong>Reveal one solution</strong></summary>

Play **A3**, the bottom-left corner. If O blocks the left column at **A2**, X wins along the diagonal at **C1**. If O blocks C1, X wins at A2. Any other reply leaves both available.

<img src="assets/tic-tac-toe-fork.png" width="235" alt="After X takes A3, A2 and C1 are marked as winning squares.">

That “for every reply” is what the [Lean challenge](Problems/MNK/CornerFork.lean) asks you to prove. New to Lean? [Replay five moves on paper and in code.](Games/TicTacToe/README.md)

</details>

## Find a question at your table

| Game | What can you figure out? |
| --- | --- |
| **Rubik’s Cube** | Undo a three-turn scramble, then place a white-cross edge. [Try it with a cube](Games/RubiksCube/README.md) |
| **Gobblet Gobblers** | The opener can force a win in 13 turns, counting both players. How long can you defend? [Play the strategy](https://aviadr1.github.io/game-theory-lean/#lab) · [Study the proof](docs/games/gobblet-gobblers.md) |
| **Coup** | Someone claims Contessa. How likely must the bluff be before a challenge pays? [Explore the odds and endgames](docs/games/coup.md) |

The [game shelf](PROBLEMS.md#game-shelf) ranges from Nim and Mancala to Exploding Kittens, UNO, and TAKI. Want a longer project? Try a checkers endgame, a chess tablebase, or a smaller Go board.

## Make a contribution

<table>
<tr>
<td width="50%" align="center" valign="top">
<a href="CONTRIBUTING.md#formalizing-a-problem-writing-a-statement"><img src="site/art/tactic-blocks.webp" width="170" alt=""><br><strong>Formalize a question</strong></a><br>
Turn a proposed puzzle into precise rules and a Lean statement.
</td>
<td width="50%" align="center" valign="top">
<a href="CONTRIBUTING.md#solving-a-problem"><img src="site/art/prove-duel.webp" width="170" alt=""><br><strong>Prove a result</strong></a><br>
Submit a Lean proof or disproof of an open statement.
</td>
</tr>
<tr>
<td align="center" valign="top">
<a href="VIDEOS.md"><img src="site/art/video-director.webp" width="170" alt=""><br><strong>Make a film</strong></a><br>
Teach a winning strategy, a useful property, or the math behind it. No Lean coding needed.
</td>
<td align="center" valign="top">
<a href="CONTRIBUTING.md#improving-a-solution-proof-golfing"><img src="site/art/proof-golf.webp" width="170" alt=""><br><strong>Golf a proof</strong></a><br>
Find a shorter or clearer proof of a theorem we’ve already checked.
</td>
</tr>
</table>

Open one pull request per contribution. The rules explain which moves score points, from a one-point proposal to a 100-point moonshot. [Contribution guide](CONTRIBUTING.md) · [Scoring and badges](RULES.md) · [Leaderboard](PROBLEMS.md#leaderboard)

## Quick start

Install [Lean with elan](https://lean-lang.org/install/) and Python 3.11 or newer. To find an open warm-up and check the proofs locally, run:

```sh
git clone https://github.com/aviadr1/game-theory-lean.git
cd game-theory-lean
python3 scripts/catalog.py list --status formalized --tier 0
python3 scripts/verify-proofs.py
```

For a worked example, open the [take-away game statement](Problems/SubtractionGame/Mod4.lean) beside its [proof](Solutions/SubtractionGame/Mod4.lean). The verifier checks the proof against the frozen statement and audits the axioms it uses. If you’re pairing with an AI coding agent, start with the [agent guide](JOIN.md).

**Tooling.** [ci-esta](https://github.com/gigaverse-app/ci-esta) measures CPU use during proof builds. [dry-lint](https://github.com/gigaverse-app/dry-lint) flags duplicated logic across games. [Suggest a tooling improvement](https://github.com/aviadr1/game-theory-lean/issues/new?template=tooling.yml)

Inspired by [Left to Solve](https://explainx.ai/blog/left-to-solve-ai-agents-open-math-lean-erdos-november-2026), [open-math-problems](https://github.com/evand/open-math-problems), and the [Lean community’s Riemann hypothesis project](https://github.com/leanprover-community/riemann-hypothesis).
