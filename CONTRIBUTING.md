# Contributing games and proofs

You can start with an issue in plain English. Name the game and rules variant,
describe the starting position, and give the question or proposed proof idea.
A position that someone else can play through makes a good first problem.

| Contribution | What to put in the pull request |
| --- | --- |
| Game | Add rules under `Games/<Game>/`. Include a small checked example showing a legal move, outcome, or invariant. |
| Proof about a game | Add the theorem next to the game it concerns, or put a lemma shared by several games in `GameTheory/`. Name the theorem in the PR and explain the proof idea. |
| Open problem | Add `Problems/<Game>/<Name>.lean`. Define `statement : Prop` in the matching namespace and describe the question in game terms. An open problem can go green on its own. |
| Solution | Import the problem in `Solutions/<Game>/<Name>.lean`. In the matching namespace, give `theorem proof : Problems.<Game>.<Name>.statement`. A refutation uses `theorem disproof : ¬ Problems.<Game>.<Name>.statement`. |
| Improvement | Edit the existing proof while keeping its theorem, problem statement, and rules fixed. Give the before-and-after line or certificate-node count for a smaller proof, or explain which argument became clearer. Reviewers assess elegance. |

The Gobblet example separates the accepted claim from the certificate that proves
it. [Problem](Problems/GobbletGobblers/OptimalWinPly.lean) · [Solution](Solutions/GobbletGobblers/OptimalWinPly.lean)

With Elan installed, run the same check as the pull request from the repository root.

```sh
python3 scripts/verify-proofs.py
```

Lake builds the pinned Lean version's package targets and every source module in
the four contribution directories. Build warnings fail the check. Lean checks
each named solution against the exact problem, audits declarations for
dependencies on axioms beyond `propext`, `Classical.choice`, and `Quot.sound`,
and replays the compiled declarations through its kernel. A reviewer checks
that the rules and formal statement express the intended game.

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
