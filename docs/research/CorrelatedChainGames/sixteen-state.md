# A sixteen-state correlated chain with no uniform value

This note is a readable proof of the theorem `Sixteen.no_uniform_value` in
[`SixteenNoUniformValue.lean`](SixteenNoUniformValue.lean). The two follow the same plan. In Section 4 the
note uses a finite computation with exact fractions, and Lean uses explicit strategies on six intervals of
beliefs.

**Uniform value** (as in [arXiv:1301.1935](https://arxiv.org/abs/1301.1935), Definition 2.2). Player 1
*guarantees* `v` if for every `ε > 0` there are a strategy and a number `T₀` such that the `T`-stage average
payoff is at least `v - ε` for all `T ≥ T₀` and every strategy of Player 2. Player 2 guarantees `v`
symmetrically. The game has uniform value `v` if both players guarantee `v`. Strategies are those of the
infinite game, so they do not depend on `T`.

**The game.** Player 1's state is `k = (k₁, k₂)` and Player 2's state is `l = (l₁, l₂)`. All four entries are
bits. The chain consists of two independent copies of a four-state chain:

- `(k₁, l₁)` moves to `(1 - k₁, 0)` or to `(k₁, 1)`, with probability 1/2 each;
- `(l₂, k₂)` moves to `(1 - l₂, 0)` or to `(l₂, 1)`, with probability 1/2 each.

Two steps of the chain give the uniform law on the 16 states. So the chain is irreducible and aperiodic. It
starts from the uniform law, which is stationary. The payoff to Player 1 is `G_{k₁,l₂}(i, j)`, with rows `i`:

| `G₀₀` | `G₀₁` | `G₁₀` | `G₁₁` |
| --- | --- | --- | --- |
| `(0, -1)` | `(-1, -1)` | `(1, -1)` | `(-1, -1)` |
| `(1, 1)` | `(1, -1)` | `(-1, 1)` | `(1, 1)` |

## 1. Reduction to permanent private bits

Let `b₁ = k₁` and `b₂ = l₂` at stage 1. For `t ≥ 2` let `x_t = 1` if `k₁` has just flipped, and `y_t = 1` if `l₂`
has just flipped (otherwise 0). Then `x_t = 1 - l₁` and `y_t = 1 - k₂` at stage `t`. Player 1 sees `k₁` and `k₂`,
Player 2 sees `l₁` and `l₂`, so both players know all `x_t` and `y_t`. Put

`a_t = (x₂ + … + x_t, y₂ + … + y_t) mod 2`, and `a₁ = (0, 0)`.

At stage `t` we have `k₁ = b₁ + a_t(1)` and `l₂ = b₂ + a_t(2)` modulo 2. The `a_t` with `t ≥ 2` are independent and
uniform on `{0, 1}²`. They are also independent of `(b₁, b₂)`, which is uniform. The remaining data are `k₂` at
stage 1 for Player 1 and `l₁` at stage 1 for Player 2. These are independent coins that affect nothing else.

So this is a repeated game in which each player has a permanent private bit, and a public signal `a_t` is seen
before the actions of stage `t`.

For `p, q ∈ [0, 1]` let `u(p, q)` be the value of the matrix game `∑ p(c) q(d) G_{c,d}`, where `c = 1` has
probability `p` and `d = 1` has probability `q`. Let

`U(p, q) = [u(p, q) + u(1-p, q) + u(p, 1-q) + u(1-p, 1-q)] / 4`.

`U` does not change under `p → 1-p` or `q → 1-q`. It is 2-Lipschitz in each variable, because moving `p` by `h`
moves every matrix entry by at most `2h`. Put

`m = max_p min_q U(p, q)` and `M = min_q max_p U(p, q)`.

By the symmetry it is enough to take `p` and `q` in `[0, 1/2]`.

## 2. Player 1 cannot guarantee more than `m`

Fix a strategy of Player 1 and `ε > 0`. Call a strategy of Player 2 *blind* if it does not use `b₂`. Let `H_t` be
the public history before the actions of stage `t`, including `a_t`. Under a blind strategy let
`p_t = P(b₁ = 1 | H_t)`. This is a martingale. Only Player 1's actions move it; `a_t` and Player 2's actions
do not.

**Choice of `N`.** For a blind strategy `ρ` let `V_n(ρ) = E ∑_{t<n} (p_{t+1} - p_t)²`. Since `p` is a martingale
that starts at 1/2, `V_n(ρ) = E (p_n - 1/2)² ≤ 1/4`. Take a blind strategy `ρ₀` and `N ≥ 2` such that `V_N(ρ₀)` is
within `ε²` of the supremum of `V_n(ρ)` over all blind `ρ` and all `n`. Then every blind strategy that agrees
with `ρ₀` before stage `N` satisfies

`E ∑_{t≥N} (p_{t+1} - p_t)² ≤ ε²`.  (1)

**Player 2's reply.** Before stage `N`, play `ρ₀`. At stage `N`, compute `p_N` (this is possible, since Player 1's
strategy is fixed) and choose `q*` that minimizes `U(p_N, ·)`. Draw a private bit `r` by a lottery that depends on
`b₂`, so that `r` is uniform and `P(b₂ = 1 | r, H_N) = q_r`, where `q₀ = q*` and `q₁ = 1 - q*`. This is possible
because `b₂` is uniform given `H_N`. From stage `N` on, play at each stage `t` an optimal column strategy of the
matrix game at `(p_t, q_r)` shifted by `a_t`. Here a shift by `a_t` replaces `p_t` by `1 - p_t` if `a_t(1) = 1`,
and `q_r` by `1 - q_r` if `a_t(2) = 1`.

Two facts hold given `r`.

- Player 2 now plays a blind strategy that agrees with `ρ₀` before stage `N`. So (1) holds, and `p_t` is still the
  belief about `b₁`.
- `b₂` has law `q_r` and is independent of `b₁`, of Player 1's coin, of `H_t` and of the actions at stage `t`.
  Indeed, given `r` and `H_N`, nothing after the lottery depends on `b₂`.

**One stage.** Let `z^b` be the law of Player 1's action `i_t` given `b₁ = b` and `H_t`, and let `z` be the average of
`z⁰` and `z¹` with weights `1 - p_t` and `p_t`. If we replace each `z^b` by `z`, the expected payoff changes by at
most `∑_b P(b₁ = b | H_t) |z^b - z|₁`. By Bayes' rule this equals `2 E[|p_{t+1} - p_t| | H_t]`. After the
replacement, the payoff is at most `u` at the shifted pair `(p_t, q_r)`, because Player 2 plays optimally there.
Average over `a_t`, which is uniform and independent of `p_t` and `r`. For `t ≥ N` this gives at most
`U(p_t, q_r) = U(p_t, q*)`. Finally

`U(p_t, q*) ≤ U(p_N, q*) + 2 |p_t - p_N| ≤ m + 2 |p_t - p_N|`.

**Sum.** By (1), `E |p_t - p_N| ≤ ε`. By the Cauchy–Schwarz inequality, the average of `E |p_{t+1} - p_t|` over the
stages from `N` to `T` is at most `ε / √(T - N + 1) ≤ ε`. The stages before `N` cost at most `2N/T`. Hence the
average payoff over `T` stages is at most `m + 4ε + 2N/T`. So Player 1 guarantees nothing above `m`.

## 3. Player 2 cannot guarantee less than `M`

This is the same argument with the players exchanged. Player 1 first uses up the information in Player 2's
strategy. Then Player 1 chooses `p*` that maximizes `U(·, q_N)`, splits `b₁` into the beliefs `p*` and `1 - p*`, and
gets at least `M - 4ε - 2N/T`.

## 4. `m < M`

Compute `U` exactly for `p = r/400` with `0 ≤ r ≤ 200`, and `q ∈ {0, 1/4, 1/2}`. Every `p` in `[0, 1/2]` is within
`1/800` of such a point, so the Lipschitz error is at most `2/800 = 1/400`. Using only three values of `q` can only
raise the minimum. The result is `m ≤ 71/400`. The same computation with `p` and `q` exchanged gives `M ≥ 1/5`.
The script [`check_sixteen_state.py`](check_sixteen_state.py) does both in exact fractions.

**Conclusion.** A uniform value `v` would satisfy `v ≤ m` and `v ≥ M`. But `m ≤ 71/400 < 1/5 ≤ M`. So there is no
uniform value. ∎

## Remarks

- These bounds are about one strategy against all long horizons. They do not speak against convergence of the
  values `v_T` of the finite games. In this example the values do converge, by the theorem
  `Sixteen.sixteen_value_converges` in [`SixteenConvergence.lean`](SixteenConvergence.lean).
- We do not cite the theorem of Aumann and Maschler for Sections 2 and 3. Here a player sees the action that was
  played, but not the whole plan "action as a function of the public signal". So the theorem for standard
  signalling does not apply word for word.
- That an observer of an ergodic finite chain may never forget its start is known. See Baxendale, Chigansky and
  Liptser, [arXiv:math/0205230](https://arxiv.org/abs/math/0205230), Section 3, who credit Delyon and Zeitouni,
  and Kaijser (1975). We have not found in the literature a correlated irreducible aperiodic chain without a
  uniform value.
