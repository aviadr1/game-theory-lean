# Markov chain games with correlated private chains

**Question** (Gensbittel and Renault, [arXiv:1210.7221](https://arxiv.org/abs/1210.7221), Section 7;
[Left to Solve proposal 247276](https://github.com/lefttosolve2/open-math-agents/pull/247276)).
Two players play a zero-sum game for `T` stages. The payoff depends on a pair of states `(k_t, l_t)`,
which moves as a finite Markov chain. Player 1 sees only `k_t` and Player 2 sees only `l_t`. Actions are
public. Payoffs are not observed. Let `v_T` be the value of the game with average payoff. Gensbittel and
Renault proved that `v_T` converges when the two chains are independent.
Does `v_T` converge when they are correlated?

**Answer so far.** The general question is **open**. This folder proves convergence in Lean for two
classes of correlated chains and for two examples. It also proves that two properties one might
hope for can fail: the limit can depend on the start of an irreducible aperiodic chain, and such a chain
can have no uniform value.

## What is proved in Lean

All names are in the namespace `CorrelatedChainGames`. Payoffs lie in `[-1, 1]`.

| Result | Lean name | File |
| --- | --- | --- |
| `v_T` converges if the payoff table is constant on each recurrence class of the chain. The kernel, the correlation and the initial law are arbitrary. No rate is given. | `Settled.value_converges` | [`Settle.lean`](Settle.lean) |
| `v_T` converges if both next states are drawn independently, from laws that depend on Player 2's present state only, and Player 2's own kernel has all entries at least `δ > 0`. The payoff table is arbitrary. The limit is the same for every initial law, and the error is at most `8/(δT)`. | `Delayed.value_rate` | [`Delayed.lean`](Delayed.lean) |
| The same with the players exchanged. | `Delayed.value_rate'` | [`Delayed.lean`](Delayed.lean) |
| A repeated game with a permanent hidden payoff state, finite private signals before play with any joint law, and a public i.i.d. signal at every stage has a value for every `T`. The values converge, with error at most `√(\|A\| \|I\| \|J\| / T)`. Here `A` is the set of public signals, and `I`, `J` are the action sets. | `Permanent.value_rate` | [`Permanent.lean`](Permanent.lean) |
| A chain with four states whose two-step law is exactly uniform: `v_T = 0` for every `T` from one known start, and `v_T = 1/2` for every `T` from the uniform start. | `Parity4.value_start`, `Parity4.value_unif`, `Parity4.limit_depends_on_start` | [`Parity4.lean`](Parity4.lean) |
| A chain with sixteen states, irreducible and aperiodic, started from its uniform stationary law, with **no uniform value**. Player 1 guarantees nothing above `71/400`, and Player 2 guarantees nothing below `1/5`. | `Sixteen.no_uniform_value` | [`SixteenNoUniformValue.lean`](SixteenNoUniformValue.lean) |
| For the same sixteen-state chain `v_T` does converge, with error at most `4/√T`. | `Sixteen.sixteen_value_converges` | [`SixteenConvergence.lean`](SixteenConvergence.lean) |

A uniform value asks for one strategy that is good in all long games at once. Convergence of `v_T` allows
a different strategy for each `T`. So the last two rows do not contradict each other, and the sixteen-state
chain does not answer the question.

Notes on the formal statements:

- [`Definitions.lean`](Definitions.lean) contains the definitions of the Lean statement of the question on
  Left to Solve, copied from
  [pull request 358348](https://github.com/lefttosolve2/open-math-agents/pull/358348) with a new namespace.
  Lean writes `T + 1` for the number of stages.
- `gameValue` is `sup inf` over behaviour strategies. That this equals `inf sup` is standard (Kuhn's
  theorem and the minimax theorem). We state that equality in Lean only for the games of `Permanent.lean`.
- `Settled.value_converges` is the full question with one extra hypothesis, `Settles g P`.
- The definition of the uniform value is ours, in `SixteenNoUniformValue.lean`. It follows Definition 2.2 of
  Gensbittel, Oliu-Barton and Venel ([arXiv:1301.1935](https://arxiv.org/abs/1301.1935)).
- [`SixteenChain.lean`](SixteenChain.lean) defines the sixteen-state chain used by the two files after it.

## What is on paper, computed, or open

- **On paper:** [`sixteen-state.md`](sixteen-state.md) is a readable proof that the sixteen-state chain has
  no uniform value. The theorem itself is proved in Lean.
- **Computed:** [`check_sixteen_state.py`](check_sixteen_state.py) checks the two numerical bounds of that
  note in exact rational arithmetic. The Lean proof does not use it.
- **Open:** convergence of `v_T` for a general correlated chain, also when the chain is irreducible and
  aperiodic. What is missing is an argument for payoff tables that keep changing inside a recurrence
  class, outside the special cases above.

A separate paper on permanent hidden states with i.i.d. signals is in preparation.

## Credit and literature

- The question and the theorem for independent chains are due to Fabien Gensbittel and Jérôme Renault
  ([arXiv:1210.7221](https://arxiv.org/abs/1210.7221); Math. Oper. Res. 40, 2015). The Lean statement of the
  question is by Jagraj Singh.
- The convergence proof in `Permanent.lean` uses the system of Mertens and Zamir for repeated games with
  incomplete information on both sides. A rate that does not depend on the types was announced, without
  proof, by Neyman and Sorin (Int. J. Game Theory 39 (2010) 29–52, Section 5, Comment 4). They refer to
  Neyman, "The error term in repeated games with incomplete information" (discussion paper 522, Hebrew
  University), which we could not obtain. We do not claim that `Permanent.lean` or `Settle.lean` is new.
- We have not found the case of `Delayed.lean` in the literature. When Player 1's next state is an exact
  copy of Player 2's present state, Theorem 2.3 of
  [arXiv:1301.1935](https://arxiv.org/abs/1301.1935) appears to cover it.
- Both examples rest on a known fact: an observer of an ergodic finite chain may never forget where it
  started. See Baxendale, Chigansky and Liptser
  ([arXiv:math/0205230](https://arxiv.org/abs/math/0205230), Section 3), who credit Delyon and Zeitouni,
  and Kaijser (1975). We have not found in the literature a correlated irreducible aperiodic chain without
  a uniform value.
- The four-state example and the idea of the sixteen-state example were proposed by Gemini.

**AI assistance.** The Lean files and texts were written by AI agents (Claude, Gemini) under the direction
of Aviad Rozenhek; no mathematician has refereed the paper proofs.

## Build and check

```bash
cd tools/mathlib
lake build +research.CorrelatedChainGames.Settle      # likewise for the other files
cd ../..
python3 docs/research/CorrelatedChainGames/check_sixteen_state.py
```

The files use Lean 4.36.0 and the Mathlib version pinned in `tools/mathlib`. The theorems depend only on the
axioms `propext`, `Classical.choice` and `Quot.sound`.
