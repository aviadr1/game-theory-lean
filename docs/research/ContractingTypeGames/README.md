# Zero-sum stochastic games with contracting private types

**Question** ([Left to Solve, proposal 194760](https://github.com/lefttosolve2/open-math-agents/pull/194760)).
Two players play a finite zero-sum stochastic game. The public state and the actions are seen by both. Each player also has a private type.
The next pair of types is drawn from a law that depends on the state, the actions and the old pair of types. This law contracts: any two old pairs give laws at total
variation distance at most `ρ < 1`. Must the `γ`-discounted value converge as `γ → 1`?

**Answer: the general question is open.** This folder proves convergence in Lean for three classes of games. In each class there is an extra hypothesis on the type kernel,
so none of the files is a solution of the proposal.

## Proved in Lean

`S`, the type sets and the action sets are finite. Both actions may move the public state and the types. Both players may have private types, and the payoff may depend on both types.
The sup inf is `discountedValue`, the proposal's own definition. The inf sup is `upperValue`.
All names are in the namespace `ContractingTypeGames`.

| Result | Lean name | File |
| --- | --- | --- |
| **Product kernels.** The kernel contracts, and it is a product: each next type is drawn independently and depends on that player's own old type, the state and the actions. Then sup inf and inf sup converge to one number. It is the same for every prior, and may depend on the first public state. | `product_kernel_limit`, `product_kernel_value` | [ProductKernelLimit.lean](ProductKernelLimit.lean) |
| **Fresh draws.** The next pair does not depend on the old pair (`ρ = 0`). The two new types may be correlated. Then the value exists at every `γ` in (0, 1) and converges, for every prior. | `fresh_value`, `limit_rho_zero` | [FreshDrawLimit.lean](FreshDrawLimit.lean) |
| **One type drives both.** The two next types are independent given the past, and both laws depend on player 2's old type, not on player 1's. All entries of player 2's kernel are at least `δ > 0`. Then sup inf and inf sup converge to one number, the same for every prior. | `positive_kernel_limit` | [PositiveKernelLimit.lean](PositiveKernelLimit.lean) |
| In the last class, two priors change the discounted value by at most `8(1-γ)/δ`. | `prior_gap` | same file |
| For **every** finite game of the proposal, sup inf = inf sup at each `γ` in (0, 1). No hypothesis on the kernel. | `value_exists` | [ValueExists.lean](ValueExists.lean) |
| For product kernels, two priors change the discounted value by at most `4(1-γ)/(1-γρ)`. | `any_two_priors` | [ProductPriors.lean](ProductPriors.lean) |
| If both players have strategies that achieve the value of one prior from every pair of types, up to `C(1-γ)`, the values at that prior converge. No hypothesis on the kernel beyond this. | `limit_of_robust` | [BlockComparison.lean](BlockComparison.lean) |

The third class does not assume the contraction hypothesis, and player 1's kernel is arbitrary there. So it overlaps the class of the proposal; neither contains the other.
The mirrored case follows by exchanging the players. That is not stated in Lean.

The other files: [Definitions.lean](Definitions.lean) has the proposal's definitions without any change, and [FiniteHorizon.lean](FiniteHorizon.lean) has the tools for finitely many stages.
The limit theorem for finite stochastic games comes from [`../FiniteStochasticGames`](../FiniteStochasticGames).

## Idea of the proofs

*Product kernels and one driving type.*

1. A player can restart with an invented type, whatever the true types are, and loses only `C(1-γ)`. For product kernels the invented type is coupled with the true one.
   For one driving type, a comparison of the best and the worst starting pair gives the bound.
2. Cut the play into blocks of `H` stages. By step 1 the value is close to the fixed point of Shapley's operator of a finite stochastic game whose stages are the blocks (`value_block_of_robust`).
3. That fixed point converges, by the theorem of Bewley and Kohlberg. The error of step 2 tends to a number of order `1/H`. Let `H` grow.

*Fresh draws.* The game is itself a finite stochastic game. Its state is the public state together with the last public record, and its actions are maps from types to actions. There is no error term.

## Not proved in Lean

- **Only on paper:** [OPEN_QUESTIONS.md](OPEN_QUESTIONS.md) treats one public state and types that no action moves. It has complete proofs that
  - two numbers `α ≤ β` bound the values, and from two explicit families of priors the values converge to `β` and to `α`, so a limit independent of the prior is equivalent to `α = β`;
  - `α = β` for a class of kernels driven by one type (the "return join");
  - with several public states, no single law for rare public resets of the types keeps the values stable.
- **Open:** correlated draws that also depend on the old types; a next type that depends on both old types; kernels driven by one type with zero entries, in general.
  Already for one public state and types that no action moves, we do not know whether the limit exists at every prior.
- **Not claimed:** convergence of the averages over `T` stages, a uniform value, or a rate, for the Lean theorems. `fresh_value` does not say that the limit is the same for every prior.

## Credit and earlier work

- **Problem:** the authors named in the proposal.
- **Product kernels.** The theorem is not new. A written proof for independent types moved by actions, with any prior, is in `PrivateTypeCoupling.md` of Aviad Rozenhek's
  [open-math-agents repository](https://github.com/aviadr1/open-math-agents), folder `research/endogenous-resampling-uniform-value` (public since 5 December 2026, AI-assisted, not peer reviewed).
  It also covers the averages over `T` stages, which the Lean files do not.
- **Fresh draws.** Also not new: the same folder states it on paper twice, in its `README.md` and in `SmallContractionBound.md`. There the limit does not depend on the prior.
- **One driving type.** We have not found this case in the literature. If player 1's next type is an exact copy of player 2's old type and player 1's actions move nothing,
  Gensbittel, Oliu-Barton and Venel ([arXiv:1301.1935](https://arxiv.org/abs/1301.1935), Theorem 2.3) appears to cover it. Neyman (2008) coupled a chain with fresh stationary blocks earlier.
- **Exogenous types.** Renault (2006) treats one informed player. Gensbittel and Renault ([arXiv:1210.7221](https://arxiv.org/abs/1210.7221)) treat independent exogenous chains on both sides.
  Their theorem is about averages over `T` stages. They leave the convergence of the discounted values open there.
- **Tools.** Finite stochastic games: Bewley and Kohlberg (1976), with an idea of Attia and Oliu-Barton ([arXiv:1809.06102](https://arxiv.org/abs/1809.06102)) in the Lean proof.
  Invented types: Renault, Solan and Vieille ([arXiv:1204.0323](https://arxiv.org/abs/1204.0323)). Mixed and behaviour strategies: Kuhn (1953).
- **AI assistance.** The Lean files and texts were written by AI agents (Claude, Gemini) under the direction of Aviad Rozenhek; no mathematician has refereed the paper proofs.

## Check

From `tools/mathlib`:

```bash
lake build +research.ContractingTypeGames.ProductKernelLimit +research.ContractingTypeGames.FreshDrawLimit +research.ContractingTypeGames.PositiveKernelLimit
```

This builds all eight files. The repository's audit (`tools/mathlib/verify.py`) replays them in the kernel and allows only the axioms `propext`, `Classical.choice` and `Quot.sound`.
The files were compiled with Lean 4.36.0, not with the toolchain of the Left to Solve site.
