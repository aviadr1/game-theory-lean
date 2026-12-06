# Contributing

## One contribution per pull request

Choose one title prefix and one target. Submit a game, its problem, its solution,
a proof simplification, and a film as separate PRs when they are separate deliverables.

| Title example | What belongs together |
| --- | --- |
| `[formalization] Nim define legal moves` | One game’s rules, examples, and imports. For one problem or proposal instead, use its ID, e.g. `[formalization] Nim/Bouton state the winning condition`. |
| `[solution] Nim/Bouton prove the winning condition` | One new proof or refutation of an existing statement, its solver credit and status, and proof-specific helpers. |
| `[golf] Nim/Bouton replace the case split with a lemma` | Simplify one existing solution or its certificate. Identify the size reduction or explain the clearer argument. |
| `[tooling] Show the last proof run on the homepage` | One repository-tooling improvement with its implementation, tests, and usage docs. Submit website features separately from changes to issue intake or review automation. |
| `[video] Nim/Bouton explain the XOR strategy` | Add or revise one film in one existing catalog entry. |
| `[seed] Party games: Neigh wars and Cockroach Poker` | Maintainer-approved batch of **new** games, statements, solutions and proposals that would otherwise be a chain of dependent PRs. It may only add files under `Games/`, `Problems/`, `Solutions/` and `catalog/`, plus import lines in `Games.lean`; it cannot touch existing statements, rules, credits, videos, tooling or docs. Every statement still needs the same review as a `[formalization]`. |

Regenerate the catalog when a contribution changes its source. Its three generated
outputs (`PROBLEMS.md`, `Verify.lean`) travel with the change. `site/catalog.json` is built
during deployment and is not committed.
If they conflict after you merge `main`, take either side and run
`python3 scripts/catalog.py generate` again. The catalog check verifies their contents. Shared
infrastructure improvements can go first as tooling. A solution can include a
game-specific helper it imports, while the accepted statement and rules stay fixed.

**Before approval**, inspect the whole diff and ask whether each change is needed for
the one result in the title. Ask for a split if a second feature could ship on its
own. For golf, compare the argument or certificate as well as line counts. A repository
maintainer (maintain or admin role) confirms this review by commenting
`/scope-ok <full PR head SHA>` on its own line as the entire comment. The failing
`one-contribution` status supplies the exact command. Each new commit needs a new
sign-off. A PR opened by a maintainer needs no comment: the check signs it off once the scope rules pass, so the sole maintainer's own PRs (and an agent working through their account) are not held up. Anyone else's PR still waits for the comment. The check independently
rejects mixed targets and categories even when someone signs off.

You can start with a drawing or a question in plain English. [Propose a game](https://github.com/aviadr1/game-theory-lean/issues/new?template=propose-problem.yml) · [Claim a film](https://github.com/aviadr1/game-theory-lean/issues/new?template=film.yml) · [Propose a tooling upgrade](https://github.com/aviadr1/game-theory-lean/issues/new?labels=tooling) · [Report a statement bug](https://github.com/aviadr1/game-theory-lean/issues/new?template=statement-bug.yml) · [1-line agent onboarding (`JOIN.md`)](JOIN.md)

For a first encounter with Lean, play the five-move paper exercise or try the white cross with a cube in hand. Both walkthroughs include a small proof to contribute. [Tic-tac-toe](Games/TicTacToe/README.md) · [Rubik’s Cube](Games/RubiksCube/README.md)

## Solving a problem

1. Pick one: `python3 scripts/catalog.py list --status formalized` or [PROBLEMS.md](PROBLEMS.md).
   Open a **draft PR** early so others can see it's being worked on.
2. Create `Solutions/<Game>/<Name>.lean`:

   ```lean
   import Problems.Nim.Bouton

   namespace Solutions.Nim.Bouton

   -- helper lemmas …

   theorem proof : Problems.Nim.Bouton.statement := by
     …

   end Solutions.Nim.Bouton
   ```

   To **disprove** a statement, name the theorem `disproof : ¬ Problems.….statement`
   and use `status = "disproved"`.
3. In `catalog/<Game>/<Name>.toml` set `status = "solved"`, add your GitHub handle to
   `solved_by`, and name any AI systems you used in `ai_assisted`.
4. `python3 scripts/catalog.py generate && python3 scripts/verify-proofs.py`. The build output should include
   `✔ Solutions.….proof proves Problems.….statement`.

For a larger example, compare the Gobblet Gobblers
[problem](Problems/GobbletGobblers/OptimalWinPly.lean) and
[solution](Solutions/GobbletGobblers/OptimalWinPly.lean): the statement is two lines,
and the certificate behind it is thousands.

### Optional Mathlib proofs

Run `lake build` in the repository root for the standard Lean track. Its manifest has no
external packages. The second Lake project in `tools/mathlib/` uses the same Lean
toolchain and can import the core project. Its dependencies download only when you
work in that project. Open that directory as your editor workspace for a Mathlib proof.

| What needs Mathlib? | Catalog TOML | Source directories |
| --- | --- | --- |
| Neither file | Omit both fields | `Problems/`, `Solutions/` |
| The proof alone | `proof_track = "mathlib"` | `Problems/`, `tools/mathlib/MathlibSolutions/` |
| The statement and its proof | `statement_track = "mathlib"` | `tools/mathlib/MathlibProblems/`, `tools/mathlib/MathlibSolutions/` |

Keep the usual `Game/Name.lean` suffix. The optional module namespaces begin with
`MathlibProblems` and `MathlibSolutions`. A Mathlib proof of a core challenge imports
the original frozen `Problems.Game.Name` and proves its `statement` directly.
Run `python3 scripts/catalog.py generate` from the root after catalog changes.
To install the optional dependencies and check the proofs:

```sh
cd tools/mathlib
lake exe cache get
python3 verify.py
```

For a theorem another proof can import or a contributor can golf independently,
give it a catalog ID with a frozen statement and matching solution.
[Publishing reusable research results](docs/research-results.md) walks through two
composable results and how a manuscript cites them.

Research notes can keep an unscored Lean companion beside the manuscript in
`docs/research/Topic/Proof.lean`. Use Lean identifiers for the directory and file
names so that Lake can import `research.Topic.Proof`. The same verifier builds and
kernel-replays those modules.

The optional verifier checks the generated statement and solution declarations and
kernel-replays project modules. CI runs it for changes to this project, shared audit
code and toolchain updates, and core Lean changes whenever optional consumers exist.

### The rules for proofs

- No `sorry`, no new `axiom`, **no `native_decide`**. The audit allows only
  `propext`, `Classical.choice` and `Quot.sound`. Use `decide` / `decide +kernel`
  instead: the kernel does the computing, which is exactly the point.
- The proof must have exactly the type `Problems.<Game>.<Name>.statement`.
  Don't restate it.
- Don't edit `Problems/`. CI blocks changes to merged statements.
- Reusable lemmas are welcome in `GameTheory/` or `Games/<Game>/`. Look for shared rules and lemmas before adding another copy. The dry-lint workflow checks same-repository PRs and pushes to main.
- A proof that takes minutes in the kernel is acceptable; tens of minutes is not. Use
  a certificate with a cheap, proved-sound checker (see `GameTheory/Solver.lean` and
  `GameTheory/TwoPlayerGame.lean`).

## Publish a guide or research question

Edit a game’s `Games/<Game>/README.md`, add a Markdown file beside it, or write a cross-game guide under `docs/`. GitHub’s web editor works too. Give each page a title and each question a heading, for example:

```markdown
# Information in three-player Coup

## What does a successful challenge reveal?

State what each player saw, then ask what they can deduce after the replacement draw.
```

Open a PR such as `[formalization] Coup explain challenge observations` for one game’s guide. The Pages build renders the Markdown with MkDocs, indexes it for search, and adds headings ending in a question mark to the homepage ladder. After merge, Pages publishes the update automatically. Links to other published guides stay on the site, and links to Lean source open on GitHub. [Read or edit the guides](https://aviadr1.github.io/game-theory-lean/guides/)

For a film, add the watch URL, title and creator credit to the challenge’s existing `[[videos]]` list. The same record publishes to the screening room and searchable guide library. [Film submission instructions](VIDEOS.md#open-the-catalog-pr-yourself)

For a scored problem with a status, proof target and solver credit, use the catalog workflow below. For a live local guide preview, install `scripts/guides/requirements.txt` in a Python virtual environment and run `mkdocs serve -f scripts/guides/mkdocs.yml`.

## Proposing a problem

Give the player or solver a reason to care about the answer. A full match can stand on its rules.
For a strategy, name the replies it handles. For a principle, show two reachable positions in
which the same idea changes a decision. For a puzzle or research challenge, state the goal and
how to check an answer. A small board earns its place when it makes a tactic, counterexample,
or proof accessible.

When a challenge has a playable position, add a `[setup]` table to its catalog entry
(a `[seed]` PR may do this for an existing challenge). `play` names the Game room game,
`prompt` is the decision the player faces, and the other keys are the position that game
reads (heaps, moves, hands, …):

```toml
play = "nim"

[setup]
prompt = "Heaps of 3, 5 and 6. Find the move that leaves a nim-sum of 0."
heaps = [3, 5, 6]
```

Use the game's opening when it matches
the statement, or specify the required setup (for example, two equal heaps for
`Nim/TwoEqualHeaps`). For a theorem about a family of positions, name the
instance the player will try. Run `python3 scripts/catalog.py generate` to
update the ladder and the GitHub problem list.

Show what the player can observe before asking for a decision. Derive odds and payoffs from
the rules, a deal, public history, or a stated opponent policy. If several hidden hands fit the
evidence, let “the evidence leaves both possible” be an answer. Describe what a simplified
model leaves out and where its conclusion still applies. Before publishing, try a plausible
wrong answer and check that the feedback explains its consequence.

Add `catalog/<Game>/<Name>.toml` (`UpperCamelCase` for both parts):

```toml
title = "Hex cannot end in a draw"
category = "combinatorics"      # forced-lines | imperfect-information | combinatorics | certified-solver
tier = 2                        # 0 warm-up · 1 classic · 2 challenge · 3 frontier · 4 moonshot
status = "proposed"             # proposed | formalized | solved | disproved
literature = "known"            # known (answer in the literature) | open (nobody knows)
references = ["D. Gale, 'The game of Hex and the Brouwer fixed-point theorem', 1979."]
needs = ["rules formalization"] # infrastructure this problem is waiting on
solved_by = []                  # GitHub handles, no '@'
ai_assisted = ""                # AI systems used (models/agents), if any
proposed_by = ["your-handle"]   # optional credit fields: proposed_by, formalized_by
                                # (and [[videos]] entries, see VIDEOS.md)
purpose = "Trace the boundary on a filled board to explain why one color connects its sides."
description = """
What the question is, why it's interesting, and hints or milestones.
"""
```

Fill the [guide fields](#explain-and-link-the-challenge) for a playable or math-only
challenge. For playable challenges, add [card art](#card-art) beside the entry.
Then run `python3 scripts/catalog.py generate`.

What makes a good problem:

- It's a precise question with a yes/no or numeric answer. "Analyse Coup" is
  too vague; "the honest strategy in 2-player Coup is strictly dominated" works.
- It's interesting: it teaches something, connects to real mathematics, or is a
  stepping stone towards a bigger game.
- It's sourced: cite where a known result comes from. If you computed it yourself,
  say so and set `literature = "open"`.
- It's split into milestones. A moonshot is better as several rungs (rules →
  endgames → small boards → the real thing).

## Explain and link the challenge

For a research challenge, set `math_only = true`. Define the model, state a
checkable mathematical question in `math`, and explain its significance in
`plain` and `purpose`. Omit `play` and `[setup]`. Card art is optional.
The catalog publishes the challenge page and agent brief from the same entry.

A playable challenge carries three guide fields:

```toml
play = "hex-7"          # the game that plays it: games.html?game=hex-7 (or "index.html#lab")
plain = "Two players take turns filling cells of a 7 by 7 diamond board..."
math = "For every n ≥ 1, Hex on the n×n board is a first-player win..."
```

- **`play`** names a game in the [game room](https://aviadr1.github.io/game-theory-lean/games.html).
  Reuse an existing game if it plays this exact position or size. Otherwise add one: a
  plug-in in `site/rooms/` (see `site/rooms/kit.mjs` and `site/rooms/grundy.mjs`), sent
  as its own `[tooling]` PR first. A test checks that every `play` link opens a real game.
  For a commercial game, build a small original game around the mechanic the challenge is
  about, with generic names and look. Don't recreate the product.
- **`plain`** is 2–4 short sentences for a curious newcomer: the situation, the claim, and
  why it is interesting. No symbols or jargon.
- **`math`** is the precise statement in 1–3 sentences with Unicode math. For a formalized
  challenge it must say exactly what the Lean `statement` says: who moves first, board
  sizes, quantifiers, strict or non-strict bounds. Start a proposed one with "Proposed: ",
  and call an open question open.

A `[seed]` may fill or revise these three fields on existing entries without touching
anything else.

## Card art

Each playable challenge has a card illustration, `catalog/<Game>/<Name>.svg`, shown beside it
in [PROBLEMS.md](PROBLEMS.md) and on the homepage. Draw what makes *this* challenge
interesting (the position, the flipped edge, the bluff), not just the game's logo.

- **Start from the generator:** `python3 scripts/challenge_art.py <Game>/<Name>` draws
  the card. For a new game, add a scene function to `SCENES` in
  `scripts/challenge_art.py`, reusing its board, piece, card, cube and tag helpers.
  Hand-drawn SVGs are welcome too.
- **Match the tabletop look** of the homepage (`site/drip-base.css`): card stock
  `#fffaf3`, a wooden board `#f6e4d1`, orange `#c9441b` and blue `#2a8fd6` pieces,
  ink `#34211a`, gold `#ffc83d` labels, with a darker "pressed" edge under each piece.
  Keep labels short (`4 × 4 · 2nd wins`) and leave status and points off the card, so it
  doesn't go stale when the problem is solved.
- **Format, checked by `catalog.py check`:** `viewBox="0 0 200 200"`, a `<title>` with
  the challenge title, at most 32 KB, and self-contained: no `<script>`, `<image>`,
  `<use>`, `<style>`, `foreignObject`, event handlers or external links.
- Preview every card at once: `python3 scripts/challenge_art.py --sheet sheet.html`.

Better art for an existing challenge is welcome as `[formalization] <Game>/<Name> redraw its card`.

## Formalizing a problem (writing a statement)

Statements are the only part of the repository that isn't checked by a machine, so
they need care:

- State it with the shared vocabulary, not ad-hoc definitions:
  `GameTheory/Forcing.lean` (`FirstPlayerWins`, `IsDraw`, `ValueIs`, …) for sequential
  games, and `GameTheory/ZeroSumGame.lean` (`IsNashEquilibrium`, `PayoffEqRat`, …) for
  matrix games. `GameTheory/MatrixGame.lean` is the older matrix model, kept only
  because accepted statements use it.
- Put the rules in `Games/<Game>/Rules.lean` with kernel-checked sanity examples:
  move counts, known positions, known move orders. The Rubik's cube model, for
  example, checks that `R U` has order 105.
- `Problems/<Game>/<Name>.lean` must define `def statement : Prop` inside
  `namespace Problems.<Game>.<Name>`, with a docstring giving the informal statement.
- Make sure the statement is not *trivially* true or false because of a modelling bug.
  For example, an opponent with no legal moves must not count as a forced win; `Forces`
  already rules this out.
- A maintainer reviews it (see `.github/CODEOWNERS`). After merge it's frozen. If a
  bug is found later, file a *statement bug*. The fix is a new problem (`…V2`), or a
  maintainer-approved `statement-change` PR if nobody has a solution yet.

## Improving a solution (proof golfing)

Open a PR against the existing theorem. Keep its statement, rules, and public
theorem name fixed so that the same check runs on both proofs. Show the old and
new line or certificate-node count if size is the improvement. For elegance,
explain the proof idea, such as a symmetry lemma that replaces a case split.
Reviewers judge that explanation. CI checks the mathematics.

Current baselines to beat:
- `Games/GobbletGobblers/Strategy.lean`: **55 canonical nodes** / **1,493 lines**
- `Games/GobbletGobblers/LowerBound.lean` (+ `LowerBound/*.lean`): **1,671 canonical nodes** / **11,001 lines**
- `Games/Coup/Endgame.lean`: **510 lines**

Run `python3 scripts/catalog.py check` and `python3 scripts/verify-proofs.py`
from the repository root to reproduce the catalog and proof checks.

## Making a video

Teach a winning strategy, a property players can use at the table, or the math a game brings to life. Give viewers a new position where they can try the idea. Each film scores 5 points and the 🎬 Director badge.
[VIDEOS.md](VIDEOS.md) covers what makes a great one, ready-to-film episode briefs,
the recommended engine ([drip](https://github.com/8bitgfx/drip)) and other tools,
and how to add a `[[videos]]` entry to a catalog file.

## Tooling & CI improvements

Not every contribution is a Lean proof! You can propose or ship improvements to the
machinery that powers the community ([open a Tooling issue](https://github.com/aviadr1/game-theory-lean/issues/new?labels=tooling)):

- **[`ci-esta`](https://github.com/gigaverse-app/ci-esta)** — CI runner CPU profiling, caching, and Lean build diagnostics.
- **[`dry-lint`](https://github.com/gigaverse-app/dry-lint)** — catching duplicated game-theory definitions and proof boilerplate across PRs.
- **[`selective-deps`](https://github.com/gigaverse-app/pytest-selective)** — declarative dependency manifests so docs-, video-, or site-only PRs skip expensive proof rebuilds.
- **[`8bitgfx/drip`](https://github.com/8bitgfx/drip)** — reusable `/drip:motion` presets and `/drip:adapt` math-explainer packs for game boards and Lean theorem cards.

## Credit

Credit goes to the GitHub handles in `proposed_by`, `formalized_by`, `solved_by` and
`[[videos]]`. Points and badges ([RULES.md](RULES.md)) show up on the leaderboard in
`PROBLEMS.md` and on the homepage. Co-authors are welcome: list everyone. If AI helped, say which
system in `ai_assisted`. That's for transparency, not a penalty.

## License and ownership

The project is published under the [Apache License 2.0](LICENSE). By opening a pull request
you agree that your contribution is published under it and confirm that you have the right
to publish it. Nobody transfers copyright to the project. [NOTICE](NOTICE) says who owns what:

- **A challenge** belongs to whoever issued it: the question and explanations to
  `proposed_by`, the Lean statement to `formalized_by`.
- **A proof** belongs to its provers in `solved_by`. When the result was already known
  (`literature = "known"`), the provers own their Lean proof, but the theorem stays credited
  to the authors cited in `references`. The entry records a formalization, not a discovery.
- **A film** belongs to its makers in `videos.by`.
- **The site, tooling and game libraries** belong to the Game Theory Lean authors who wrote
  them. The name and logo are not licensed beyond describing the project.

## Finding a PR to review

Start with the green PRs waiting for a first review. When you need the author to
revise something, submit a “Request changes” review and identify the claim,
position, or proof step to revisit. The author can push a fix and re-request
review. [Ready for first review](https://github.com/aviadr1/game-theory-lean/pulls?q=is%3Apr+is%3Aopen+draft%3Afalse+status%3Asuccess+review%3Anone) · [Changes requested](https://github.com/aviadr1/game-theory-lean/pulls?q=is%3Apr+is%3Aopen+review%3Achanges_requested)

The review bot labels the parts of the diff that need attention and keeps one
brief up to date as the author pushes. Several labels may point to files supporting
one deliverable. The one-contribution check governs scope, and the separate
`statement-change` exception covers corrections to accepted statements. [Problem reviews](https://github.com/aviadr1/game-theory-lean/pulls?q=is%3Apr+is%3Aopen+label%3A%22review%3A+problem%22)

For solution revisions, the brief reports lines added and removed in solution
files. Check whether work moved to a helper, whether a certificate shrank, or
whether a lemma explains several cases at once. A longer proof can be clearer.
The reviewer makes that judgment and the proof check verifies the claim.
[Solution revisions](https://github.com/aviadr1/game-theory-lean/pulls?q=is%3Apr+is%3Aopen+label%3A%22review%3A+solution+revision%22)
