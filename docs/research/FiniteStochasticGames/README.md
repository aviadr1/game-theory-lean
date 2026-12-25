# Finite zero-sum stochastic games: the discounted values converge

[`Limit.lean`](Limit.lean) proves in Lean 4, for finite state and action sets and
**real** payoffs and transition probabilities:

- for each discount rate `t` in (0, 1), Shapley's operator has exactly one fixed
  point `v t`;
- `v t s` converges as `t` goes to 0, for each state `s`.

The main theorem is `FiniteStochasticGame.limitStatement : LimitStatement`.

**What is new.** Only this Lean proof. The theorem is classical (Bewley and
Kohlberg, 1976), and there is earlier Lean work on it, listed under Credits.

## Useful results in the file

| Name | Content |
| --- | --- |
| `limit_of_fixed_points` | any family of fixed points converges |
| `limit_of_fixed_points_near` | the same when the fixed points are given only for `t` in `(0, d)` |
| `fixed_point_dist` | same transitions and payoffs within `e`: values within `e`, at every `t` in (0, 1) |
| `shapley_fixed` | existence and uniqueness of the fixed point |
| `matVal_saddle` | minimax: optimal mixed actions for both players |
| `exists_minor` | a square minor that is zero at the value and nonzero at some other level |
| `limit_of_polynomials` | a bounded continuous function that solves one of finitely many polynomial equations has a limit at 0 |

## Proof

1. Minimax comes from Sion's theorem in Mathlib. Shapley's operator is a contraction.
2. For pure stationary strategies `a`, `b`, a discount rate `t` and a level `z`, put
   `aux t k z a b = det(I - (1-t)Q) * (payoff from k - z)`. By Cramer's rule this is
   one determinant, so it is a polynomial in `t` and `z`. It is linear in each row,
   so products of mixed actions average correctly.
3. The matrix `aux t k z` has value 0 at `z = v t k` and positive value below it. By
   `exists_minor`, some square minor vanishes at `v t k` and is not identically zero
   in `z`.
4. There are finitely many minors, so `v t k` always solves one of finitely many
   nonzero polynomial equations `P i (t, z) = 0`.
5. Except for finitely many levels `c`, each `P i (·, c)` is a nonzero polynomial, so
   `v · k` crosses `c` finitely often near 0. A bounded function with this property
   converges.

No Tarski–Seidenberg theorem, Puiseux series or Markov chain formula is used.

## Limits

- The value is the fixed point of Shapley's operator. The file does not prove that it
  is the value over history-dependent strategies.
- There is no rate of convergence and no formula for the limit.
- The action sets do not depend on the state.

## Check

From `tools/mathlib`:

```bash
lake build +research.FiniteStochasticGames.Limit
```

## Credits

- T. Bewley and E. Kohlberg (1976) for the theorem; L. S. Shapley (1953) for the
  operator; M. Sion for the minimax theorem.
- L. Attia and M. Oliu-Barton, [arXiv:1809.06102](https://arxiv.org/abs/1809.06102),
  for the auxiliary matrix game. The argument here follows their idea.
- Earlier Lean work. None of its code is used here.
  - [uniform-equilibrium-lean](https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean)
    gives another Lean route to the limit for real data, with the discounted values as
    a hypothesis.
  - [2026-concurrent-games-in-ptime-lean](https://github.com/pazz/2026-concurrent-games-in-ptime-lean)
    proves the limit with a rate, for rational data.
  - [GameTheoryLib](https://github.com/hassanmunif/GameTheoryLib) proves minimax and
    Shapley's theorem.

The Lean code and this text were written with AI assistance (Claude).
