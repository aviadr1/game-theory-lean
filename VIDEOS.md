# Making the videos 🎬

A game film teaches something a viewer can use in a fresh position. Pick a question
you can put on the table and let the viewer work out the answer with you.

- **Teach a winning strategy.** In the take-away game, the last stone wins and each
  player takes 1, 2, or 3. Give your opponent eight stones. If they take one, take
  three. If they take two, take two. If they take three, take one. Ask the viewer
  to explain why the same rule works from twelve. [Read the checked proof](Solutions/SubtractionGame/Mod4.lean).
- **Explain a property a player can use.** Hand someone a solved Rubik’s Cube
  with just one edge flipped. Can ordinary turns fix it? Track the parity of the
  flipped edges through the legal turns, then use it to diagnose the puzzle.
  The catalog has a Lean statement and invites a proof. [Single-edge flip challenge](Problems/RubiksCube/SingleEdgeFlip.lean).
- **Teach math through a game.** Lay out Nim heaps of 1, 2, and 3 counters. Write
  their sizes in binary and pair up the ones in each column. Taking a counter
  breaks that balance. Can the next player restore it? This gives viewers a reason
  to learn XOR and a way into the proof. [Bouton’s theorem challenge](Problems/Nim/Bouton.lean).

Each video scores **5 points** and the 🎬 Director badge (see [RULES.md](RULES.md)).

## What makes a great video

Aim for **60 seconds to 5 minutes**, built around one idea. A structure that works:

| Beat | Length | What's on screen |
|---|---|---|
| **The hook** | 5–10 s | The question, at the table. *"Can the second player ever win Nim?"* |
| **The game** | 10–20 s | The rules, played out with a real board or animated pieces. |
| **The twist** | 10–30 s | Why it's hard or surprising: the obvious move loses, there are 4·10¹⁹ cube positions, the bluff has to be random. |
| **The key idea** | 30 s–3 min | The invariant, the strategy steal, the XOR trick, the certificate. One idea, shown visually. |
| **The proof moment** | 5–15 s | State exactly what the argument establishes. Link the checked Lean proof when one exists. For an open challenge, identify what remains to prove. |
| **The ladder** | 5 s | What's next: the open problem one rung up, and a link to the catalog. |

Other questions to film

- **Strategy stealing.** Animate the first player "borrowing" the second player's
  strategy plus one extra stone (`MNK/StrategyStealing`).
- **Bluffing.** Show why any bias in rock–paper–scissors, or in a Coup challenge, can be exploited.
- **Certificates.** A huge game tree collapsing into a small proof DAG through
  symmetry, as `GameTheory/TwoPlayerGame.lean` does for Gobblet Gobblers.

## Ready-to-film episode briefs

Pick one of these verified results and [claim it via an issue](https://github.com/aviadr1/game-theory-lean/issues/new?labels=video):

| Episode | Math concept taught | Lean theorems to show | Ready-to-paste `/drip:motion` starter |
|---|---|---|---|
| **Why `Large → Center` wins Gobblet Gobblers in 13 plies** | $D_4$ dihedral symmetry & 55-node winning DAG | `Solutions.GobbletGobblers.OptimalWinPly.proof`, `gobbletD4Symmetry` | `/drip:motion 90s explainer: animate a 3×3 Gobblet Gobblers board, rotate/mirror by D4 to collapse 27 openings into 9 and 6 replies after Large→b2, show the Ply-3 rule, end on Solutions.GobbletGobblers.OptimalWinPly.proof` |
| **Why you should blindly challenge Contessa in Coup!** | Bayes' rule, expected value & strict dominance | `Games.Coup.contessa_bluff_dominates_pass`, `Games.Coup.contessa_challenge_iff` | `/drip:motion 75s explainer: Coup 1-influence endgame; animate the 15-card deck (3 Contessas = 20%), draw the threshold p_C < (1-c)/2 showing +3/5 EV on a blind challenge, end on Games.Coup.contessa_blind_challenge_positive_ev` |
| **Why optimal Assassin bluffing is an exact 1:1 ratio** | Mixed-strategy Nash equilibria & indifference | `Games.Coup.assassinBluff_nash`, `Games.Coup.assassinBluff_value_unique` | `/drip:motion 90s explainer: Coup Assassin payoff matrix; show why honest play loses (-4/10) while bluffing 1/4 of non-Assassin hands hits exact 1:1 value-to-bluff ratio and improves EV to -3/10` |
| **Burnside's Lemma on a tabletop board** | Group actions & orbit-counting ($27 \to 9$) | `Games.GobbletGobblers.opening_raw_count`, `canonicalOpenings_length` | `/drip:motion 60s visual proof of Burnside's Lemma using Gobblet Gobblers openings: 3 sizes × 9 squares = 27 moves collapsing under 8 D4 symmetries into exactly 9 canonical openings` |

## Tools

Use any tool you like. A phone camera pointed at a real board and a whiteboard
counts. Some options:

### Recommended: drip

[**drip**](https://github.com/8bitgfx/drip) is a design plugin for coding agents
(Claude Code, Codex, Cursor and other MCP hosts). Its `/drip:motion` command makes
films in code and renders them to MP4 on your machine. You describe the scene, and
your agent writes and renders it. That suits this repo well, since the game rules
are already code.

```bash
# any agent (needs Node 22+, and Chrome or Edge)
npx -y github:8bitgfx/drip install

# or inside Claude Code
/plugin marketplace add 8bitgfx/drip
/plugin install drip@drip-design
```

Then ask, for example:

```text
/drip:motion a 60-second film: two players take 1–3 stones from a pile of 21;
take one, then show all three possible replies and how to leave 16 each time.
Ask why this keeps working down to zero. End on Solutions.SubtractionGame.Mod4.proof.
```

Read the drip README before installing anything; it's a third-party project.

### Other good options

| Tool | Good for |
|---|---|
| [Manim](https://www.manim.community/) | Mathematical animation in Python (the 3Blue1Brown style): equations, graphs, trees |
| [Motion Canvas](https://motioncanvas.io/) | Code-driven animation in TypeScript, with a live editor |
| [Remotion](https://www.remotion.dev/) | Videos as React components; reuse web game boards |
| Screen recording + Lean | Step through a proof in VS Code with the infoview open |
| A camera and a real board | Often the most convincing option |

## Submitting your video

1. Upload it somewhere public that will stay up (YouTube, Vimeo, PeerTube, or a
   GitHub release asset). Don't commit video files to the repo.
2. Add a `[[videos]]` entry to the problem's catalog file:

   ```toml
   [[videos]]
   url = "https://www.youtube.com/watch?v=…"
   title = "Why you can't flip one edge of a Rubik's cube"
   by = ["your-github-handle"]
   tool = "drip"            # or "manim", "motion-canvas", "remotion", "camera", …
   ```

3. Run `python3 scripts/catalog.py generate` and open a PR. Your video shows up in
   [PROBLEMS.md](PROBLEMS.md) (🎬) and on the homepage.

Videos can cover open problems too, not only solved ones: explaining the question
well is how new solvers find it. Just be clear about what's proved and what isn't
(fair-play rule 4).
