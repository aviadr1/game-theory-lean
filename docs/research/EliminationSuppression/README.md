# Third-party suppression in elimination games: the exact rule

A checker knows that a claim is a bluff. Challenging removes the claimant, but the
smaller table can make the checker the next target. When can the costs be chosen so
that passing is strictly better than challenging, in every pure subgame-perfect
equilibrium? The game has `n` players, and the checker can remove up to `k` players at
the end. It is defined in Section 7 of
[Challenge-Enforced Lifts of Games](../../lefttosolve/challenge-enforced-games-open-problems.md).

**Theorem** (`suppression_rule` in [`SuppressionRule.lean`](SuppressionRule.lean)).
For every `n ≥ 5` and `1 ≤ k ≤ n − 2`, suppression is possible if and only if

> `k ≤ 2`, or `k = n − 2`, or (`k = 3` and `n` is odd).

This refutes the rule we first proposed, "if and only if `k ≠ n − 3`" for `n ≥ 6`
([Left to Solve, proposal 194964](https://github.com/lefttosolve2/open-math-agents/pull/194964)).
The two rules agree for `n = 6` and `n = 7` and first differ at `n = 8`, `k = 3`. The
Lean theorem `proposed_rule_false` is the exact negation of the proposed statement.

## Idea of the proof

A state records whether the checker is alive, how many others are alive with no move
left, and how many bystanders are still to move. `suppression_iff_red` proves that the
original game is equivalent to this smaller symmetric one.

- **Suppression in the listed cases.** Choose the checker's cost so that the checker
  attacks at a table of `n − 1` but not at one of `n`, and the bystanders' cost between
  `2/(n−1) − 1/n` and `1/(n−2)`. Counting survivors shows that an attack after Pass
  earns less than `1/n`, so nobody attacks and the checker gets `1/n`. After Challenge
  the checker is removed in every equilibrium. For `k = 3` the count is enough only
  when `n` is odd.
- **No suppression otherwise.** For all positive costs, either some equilibrium after
  Pass removes the checker, or some pair of equilibria makes Challenge at least as good
  as Pass.

## Files

| File | Content |
| --- | --- |
| `SuppressionRule.lean` | the theorem, the reduction and the refutation |
| `suppression.js` | exact integer computation that compares every `k` with the rule for `n = 4, …, 16` |

From `tools/mathlib`:

```bash
lake build +research.EliminationSuppression.SuppressionRule
node ../../docs/research/EliminationSuppression/suppression.js
```

The case `n = 4` is outside the theorem. The computation gives suppression for `k = 2`
and none for `k = 1`.

## Credits

- **drdedge** first reported the counterexamples `(n, k) = (8, 3)` and `(8, 4)`, in a
  review of proposal 194964 on 22 December 2026.
- The corrected rule and its proof are from this project. We have not found this game
  in the literature.

Written with AI assistance (Claude; the original proposal with Gemini).
