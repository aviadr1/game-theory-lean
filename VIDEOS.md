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

## Release your first film

**Start at the table.** A phone and a handful of coins are enough for the [twelve-counter brief](https://github.com/aviadr1/game-theory-lean/issues/64). For other episodes, [browse the film board](https://github.com/aviadr1/game-theory-lean/issues?q=is%3Aissue+is%3Aopen+label%3Avideo). Comment on a brief or [pitch your own episode](https://github.com/aviadr1/game-theory-lean/issues/new?template=film.yml). Claiming a brief is optional.

**See a finished pair.** One filmmaker used the same Gobblers opening to answer two questions. The first film teaches what to play. The second shows how the proof covers all replies. Each was a separate PR, and either works on its own. [Watch the opening](https://www.youtube.com/watch?v=MICsSXwhC8g) · [Watch the proof](https://www.youtube.com/watch?v=mUtnqniAH6c) · [Try the opening](https://aviadr1.github.io/game-theory-lean/games.html?game=gobblers&challenge=GobbletGobblers/OptimalWinPly)

**Put the board in the description.** Copy the challenge’s “Play this position” link from the catalog. If the catalog only offers a related game, say so. Add the checked proof or open statement, the companion episode if there is one, and credits for collaborators and music. Captions or legible on-screen explanations let viewers follow with the sound off. Keep the master and caption file with the creator. Share a watch link that works when signed out. Public YouTube uploads can also appear on your channel and in search. You can use Vimeo, PeerTube or another durable HTTPS host.

For a series, use a public playlist that can include uploads from different creators. Put the strategy episode first and the proof breakdown second. The site collects all accepted hosts. [YouTube playlist instructions](https://support.google.com/youtube/answer/57792)

**Submit without Git.** Post the finished link, challenge ID, title, tool and creator handles on the brief or [send a finished film](https://github.com/aviadr1/game-theory-lean/issues/new?template=film.yml). A contributor can open the catalog PR from your submission. Your handles in `videos.by` receive the credit, even when someone else prepares the PR.

### Open the catalog PR yourself

1. On a branch from current `main`, append one entry to the existing `catalog/<Game>/<Name>.toml`. Here is the entry from the [winning-opening PR](https://github.com/aviadr1/game-theory-lean/pull/60). Replace the four values with yours.

   ```toml
   [[videos]]
   url = "https://www.youtube.com/watch?v=MICsSXwhC8g"
   title = "Gobblet Gobblers: the opening that always wins"
   by = ["aviadr1"]
   tool = "drip"
   ```

2. Use Python 3.11 or later to regenerate the catalog. This is the complete local check for a film-only submission.

   ```sh
   python3 scripts/catalog.py generate
   python3 scripts/catalog.py check
   ```

3. Include the catalog TOML and changed generated files in one PR to `main`. A title that passes scope is `[video] SubtractionGame/Mod4 win from twelve counters`. In the body, give the watch link, the decision the viewer learns, and the proof or open question. Mention AI assistance there. If the PR completes a film issue, include `Closes #<issue number>`. As a first-time contributor, you can copy the structure of [PR #60](https://github.com/aviadr1/game-theory-lean/pull/60) or [PR #61](https://github.com/aviadr1/game-theory-lean/pull/61).
4. The reviewer watches signed out, tries the position, checks the claim against its source and confirms the credits. A maintainer signs off the exact PR commit. For concurrent films on one challenge, keep both TOML entries when updating from main and regenerate the outputs.

**After merge**, GitHub Pages publishes the catalog. Open the screening, follow its play link and use the game’s film control to get back. Share “Link to this screening” with your audience. The leaderboard credits each listed creator with five points and the Director badge. [Screening room](https://aviadr1.github.io/game-theory-lean/#film) · [Leaderboard](https://aviadr1.github.io/game-theory-lean/#board)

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

## Good next episodes

- **Can you beat me from twelve counters?** Let a friend take one, two or three. Pause before showing the complementary move. Hand the viewer the eight-counter position to try the rule again. [Film brief](https://github.com/aviadr1/game-theory-lean/issues/64)
- **Which tic-tac-toe move creates two threats?** Show the four-move opening, pause for X’s decision, then play both threatened lines. Invite viewers to contribute the open Lean proof. [Play the fork](https://aviadr1.github.io/game-theory-lean/games.html?game=fork&challenge=MNK/CornerFork) · [Open statement](Problems/MNK/CornerFork.lean)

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
