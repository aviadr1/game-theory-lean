# Renault's hidden two-state Markov game: bounds and two exact values

A two-state Markov chain stays in its state with probability `p` at each stage. Player 1
sees the state; Player 2 sees only the past actions. Player 1 earns 1 when both players
choose the action that matches the state. The value of the long game, `v_p`, is known
for `p ≤ 2/3` and at one further parameter, `p* = 0.7589…`. For other `p`, including `p = 3/4`, no
exact value was found in the literature. [`ValueBounds.lean`](ValueBounds.lean) proves the following in Lean 4.

**The exact value at `p = 3/4` remains open.** This folder does not solve it.

| Result | Name in namespace `RenaultLimit` |
| --- | --- |
| For `0 < p < 1` the `N`-stage values converge to `v_p`, and `abs(v_N − v_p) ≤ C/N` with `C = 1/(2(1 − abs(2p − 1)))` | `limP_tendsto`, `valueP_rate` |
| `0.35268041 ≤ v_{3/4} ≤ 0.35268052` | `limP_three_quarters` |
| For rational `p` in (0, 1) and rational `e > 0`, the rational number `approxValue p e` is within `e` of `v_p` | `approxValue_spec` |
| For `1/2 < p < 1`, `v_p ≤ p/(4(2p − 1))` | `limP_le_quad` |
| Exact values at the two parameters below | `limP_P1`, `limP_P2` |
| At `p = 3/4` the belief orbit of the strategy `σ*` is infinite | `foldB_orbit_infinite` |

Here `v_N` is the sup inf of the expected average payoff over `N` stages, over behaviour
strategies, with a uniform first state. At `p = 3/4` the file bounds the inf sup too
(`Renault.valueInfSup_bounds`).

## The two exact values

Each parameter is the only root of its polynomial in the interval shown.

| | `p₁ = 0.728588717…` | `p₂ = 0.741603673…` |
| --- | --- | --- |
| Polynomial | `81p⁴ − 153p³ + 104p² − 30p + 3` | `729p⁶ − 2349p⁵ + 3150p⁴ − 2249p³ + 901p² − 192p + 17` |
| Interval | (0.72, 0.73) | (0.74, 0.75) |
| Value | `0.36367942…` | `0.35689241…` |
| The value is a root of an integer polynomial of | degree 4, `limP_P1_algebraic` | degree 6, `limP_P2_algebraic` |

## Limits

- `approxValue` proves that approximation is possible. It is not a practical program:
  its running time is exponential in the number of stages. The interval at `3/4` comes
  from separate certificates.
- `σ*` is not optimal at `p = 3/4` (Bressaud and Quas). An infinite orbit for `σ*` does
  not show that an optimal strategy has one, or that no closed form exists.
- The link to the uniform and discounted values is not in Lean.

## Relation to the literature

- The problem is from Renault (2006) and Hörner, Rosenberg, Solan and Vieille (2010).
  Existence of the value is due to Renault (2006) and Neyman (2008).
- The strategy `σ*`, and the idea that a finite belief orbit gives an explicit value,
  are due to Hörner, Rosenberg, Solan and Vieille. Bressaud and Quas (2017) study `σ*`
  further and compute `0.35267964…` at `3/4` as what one strategy of Player 1 earns.
  This agrees with the interval above, whose lower end is larger.
- The value at `p₁` appears to follow from Proposition 8 of Bressaud and Quas and a
  finite check. We did not find the value at `p₂` or the bound `p/(4(2p − 1))` in the
  versions we read. We have not checked every journal version, so we do not claim that
  they are new.

## Check

From `tools/mathlib` (a little over a minute):

```bash
lake build +research.RenaultHiddenChain.ValueBounds
```

The question at `p = 3/4` is
[proposal 247275](https://github.com/lefttosolve2/open-math-agents/pull/247275) on Left
to Solve. Written with AI assistance (Claude and Gemini).
