# Contributing

Choose the contribution that fits your idea.

| You want to… | You change | Review |
|---|---|---|
| **Solve** an open problem | add `Solutions/<Game>/<Name>.lean`, set `status = "solved"` | CI only |
| **Improve / golf** a solution | simplify its existing proof, shrink certificate nodes, or cut kernel time | CI checks correctness; reviewers assess clarity |
| **Propose** a problem | add `catalog/<Game>/<Name>.toml` with `status = "proposed"` | light |
| **Formalize** a proposed problem | add `Problems/<Game>/<Name>.lean`, set `status = "formalized"` | **careful**: statements are frozen |
| Add a **game** | add `Games/<Game>/Rules.lean` (+ sanity checks) | careful |
| Build **infrastructure** | `GameTheory/` (chance nodes, information sets, certificate checkers, …) | careful |
| **Make a film** | upload a 1–5 min explainer and add `[[videos]]` to `catalog/` ([VIDEOS.md](VIDEOS.md)) | light |
| **Upgrade tooling** | improve CI (`ci-esta`, `dry-lint`, `selective-deps`), verification scripts, homepage, or `drip` video packs | review |

You can start with a drawing or a question in plain English. [Propose a game](https://github.com/aviadr1/game-theory-lean/issues/new?template=propose-problem.yml) · [Claim a film](https://github.com/aviadr1/game-theory-lean/issues/new?template=video-explainer.yml) · [Propose a tooling upgrade](https://github.com/aviadr1/game-theory-lean/issues/new?template=tooling-improvement.yml) · [Report a statement bug](https://github.com/aviadr1/game-theory-lean/issues/new?template=statement-bug.yml) · [1-line agent onboarding (`JOIN.md`)](JOIN.md)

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

## Proposing a problem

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
description = """
What the question is, why it's interesting, and hints or milestones.
"""
```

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

## Formalizing a problem (writing a statement)

Statements are the only part of the repository that isn't checked by a machine, so
they need care:

- State it with the shared vocabulary in `GameTheory/Forcing.lean`
  (`FirstPlayerWins`, `IsDraw`, `ValueIs`, …) or `GameTheory/MatrixGame.lean`, not
  ad-hoc definitions.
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

Films are part of the game. Each one scores 5 points and the 🎬 Director badge.
[VIDEOS.md](VIDEOS.md) covers what makes a great one, ready-to-film episode briefs,
the recommended engine ([drip](https://github.com/8bitgfx/drip)) and other tools,
and how to add a `[[videos]]` entry to a catalog file.

## Tooling & CI improvements

Not every contribution is a Lean proof! You can propose or ship improvements to the
machinery that powers the community ([open a Tooling issue](https://github.com/aviadr1/game-theory-lean/issues/new?template=tooling-improvement.yml)):

- **[`ci-esta`](https://github.com/gigaverse-app/ci-esta)** — CI runner CPU profiling, caching, and Lean build diagnostics.
- **[`dry-lint`](https://github.com/gigaverse-app/dry-lint)** — catching duplicated game-theory definitions and proof boilerplate across PRs.
- **[`selective-deps`](https://github.com/gigaverse-app/pytest-selective)** — declarative dependency manifests so docs-, video-, or site-only PRs skip expensive proof rebuilds.
- **[`8bitgfx/drip`](https://github.com/8bitgfx/drip)** — reusable `/drip:motion` presets and `/drip:adapt` math-explainer packs for game boards and Lean theorem cards.

## Credit

Credit goes to the GitHub handles in `proposed_by`, `formalized_by`, `solved_by` and
`[[videos]]`. Points and badges ([RULES.md](RULES.md)) show up on the leaderboard in
`PROBLEMS.md` and on the homepage. Co-authors are welcome: list everyone. If AI helped, say which
system in `ai_assisted`. That's for transparency, not a penalty.

## Finding a PR to review

Start with the green PRs waiting for a first review. When you need the author to
revise something, submit a “Request changes” review and identify the claim,
position, or proof step to revisit. The author can push a fix and re-request
review. [Ready for first review](https://github.com/aviadr1/game-theory-lean/pulls?q=is%3Apr+is%3Aopen+draft%3Afalse+status%3Asuccess+review%3Anone) · [Changes requested](https://github.com/aviadr1/game-theory-lean/pulls?q=is%3Apr+is%3Aopen+review%3Achanges_requested)

The review bot labels the parts of the diff that need attention and keeps one
brief up to date as the author pushes. A PR can appear in several queues. For
example, changing an accepted statement alongside its solution calls for checking
the change in meaning as well as running Lean. Only a maintainer should apply
the existing `statement-change` exception. [Problem reviews](https://github.com/aviadr1/game-theory-lean/pulls?q=is%3Apr+is%3Aopen+label%3A%22review%3A+problem%22)

For solution revisions, the brief reports lines added and removed in solution
files. Check whether work moved to a helper, whether a certificate shrank, or
whether a lemma explains several cases at once. A longer proof can be clearer.
The reviewer makes that judgment and the proof check verifies the claim.
[Solution revisions](https://github.com/aviadr1/game-theory-lean/pulls?q=is%3Apr+is%3Aopen+label%3A%22review%3A+solution+revision%22)
