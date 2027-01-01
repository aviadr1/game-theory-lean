# One public state: what is proved on paper, and what is open

This note belongs to [Left to Solve proposal 194760](https://github.com/lefttosolve2/open-math-agents/pull/194760).
Everything here is a **paper proof**. Nothing in this note is checked in Lean, and no mathematician has refereed it.

Sections 1 to 5 treat the smallest case that we cannot settle: one public state, and private types that no action moves.
Section 6 has several public states. Section 7 lists the open questions.

**Results.**

- Two numbers `α ≤ β` bound the values from every prior (Theorem 2).
- From two explicit families of priors the discounted values converge, to `β` and to `α` (Theorem 4).
  So "the limit exists and is the same for every prior" is equivalent to `α = β` (Corollary 5).
- `α = β` for a class of kernels in which one player's type drives both next types (Theorem 7).
- With several public states, no reset law that ignores the state keeps the values stable under rare public resets (Theorem 8).

## 1. Setting

`x_t` is the type of player 1 (the maximiser) and `y_t` the type of player 2. The pair `z_t = (x_t, y_t)` takes values
in a finite set `E`. It is a Markov chain with kernel `K`, whatever the players do. Any two rows of `K` have total
variation distance at most `ρ < 1`. Total variation is half the `ℓ¹` distance. `π` is the stationary law.
At each stage each player sees the own new type, then both act, and the actions become public.
The stage payoff `r(x, y, i, j)` lies in `[-1, 1]`. All sets are finite.

For a prior `μ` on `E`:

- `v_γ(μ)` is the value for the payoff `(1-γ) Σ γ^t r_t`;
- `v_T(μ)` is the value for the average of `T` stages.

Let `(z_t)`, `t ∈ ℤ`, be the stationary chain on all integers. We use two games that start at time 0.

- Game **A**: player 1 knows `x_0`; player 2 knows `y_i` for all `i ≤ 0`.
- Game **B**: player 1 knows `x_i` for all `i ≤ 0`; player 2 knows `y_0`.

`A_T`, `B_T` are the values for the **total** payoff of `T` stages. `A_γ`, `B_γ` are the values for the discounted
payoff, normalised as above. These values exist. In A player 1 has a compact set of mixed strategies and the payoff is
continuous on it, so a minimax theorem applies, and player 1 has an optimal strategy. In B the same holds for player 2.
More information never hurts its owner, so `A_T ≤ B_T` and `A_γ ≤ B_γ`.

**A remark used many times.** Suppose a player knows something that, given the other things this player knows and the
present pair `z_t`, is independent of the future types and of all that the opponent knows. Then it is only private
randomness. It does not change what the opponent can guarantee.

## 2. Old knowledge gets stale

**Lemma 1.** For `L ≥ 1` let

`δ_L = E ‖ P(x_0 ∈ · | y_i, i ≤ 0; z_i, i ≤ -L) - P(x_0 ∈ · | y_i, i ≤ 0) ‖` (total variation),

or the same with `x` and `y` exchanged, whichever is larger. Then `δ_L ≤ sqrt(ρ^L log|E| / 2)`.

*Proof.* Let `U = (z_i)_{i ≤ -L}`, `O_t = (y_i)_{i ≤ t}` and `a_t = I(U; z_t | O_t)`, a conditional mutual information.

1. `a_{-L} ≤ log|E|`, since `z_{-L}` has at most `|E|` values.
2. `y_{t+1}` is a function of `z_{t+1}`. By the chain rule `a_{t+1} = I(U; z_{t+1} | O_t, y_{t+1}) ≤ I(U; z_{t+1} | O_t)`.
3. Given `O_t` and `z_t`, the pair `z_{t+1}` is independent of `U`. A kernel with Dobrushin coefficient `ρ` contracts
   relative entropy by the factor `ρ` at least (a standard fact). So `I(U; z_{t+1} | O_t) ≤ ρ a_t`.

Hence `a_0 ≤ ρ^L log|E|`. Pinsker's inequality and Jensen's inequality give the bound. ∎

**Theorem 2.** The limits `α = lim A_T / T` and `β = lim B_T / T` exist, and `α ≤ β`. Moreover, uniformly over all priors `μ`,

`α ≤ liminf v_γ(μ) ≤ limsup v_γ(μ) ≤ β` as `γ → 1`, and the same for `v_T(μ)` as `T → ∞`.

Also `liminf A_γ ≥ α` and `limsup B_γ ≤ β`.

*Proof.* We prove the lower bounds. The upper bounds follow by exchanging the players.
Fix `L` and `H`. Player 1 repeats this block: `L` stages with one fixed action, then `H` stages with an optimal strategy
of `A_H`. In these `H` stages player 1 uses only the own types from their first stage on.

*One block.* Let the block start at time `u`, so its active part starts at `t = u + L`. Tell player 2 the whole past
`z_i`, `i ≤ u`, and all of player 1's coins from earlier blocks. This only helps player 2.

- Given `z_u`, everything older than `u` is independent of all types after `u`. So it is private randomness for player 2,
  drawn from a kernel that depends on `z_u`. The actions in the buffer tell nothing.
- Suppose first that `z_u` has the law `π`. Player 2 knows `y_i`, `i ≤ t`, and `z_u`, up to private randomness.
  Replace the conditional law of `x_t` given this knowledge by its law given `(y_i)_{i ≤ t}` alone. Given `z_t` the future does not
  depend on the past, and the payoff of the `H` stages lies in `[-H, H]`. By Lemma 1 the expected payoff changes by at most `2Hδ_L`.
  After the change player 2's extra knowledge is private randomness, so the active part pays at least `A_H`.
- In general the law of `z_u` is within `ρ^u` of `π`. This costs at most `2Hρ^u` more.

So the active part pays at least `A_H - 2Hδ_L - 2Hρ^u`, and the buffer at least `-L`.

*Average payoff.* The blocks start at `u = k(L+H)`, `k = 0, 1, …`. The errors `2Hρ^u` have a sum of at most `2H/(1-ρ)`. Hence, uniformly in `μ`,

`liminf_T v_T(μ) ≥ (A_H - 2Hδ_L - L) / (H + L)`. (∗)

The same strategy can be played in the game A with `T` stages: player 2's knowledge before time 0 is part of the past just discussed.
So (∗) holds with `A_T / T` on the left. Let `H → ∞` along a sequence that realises `limsup A_H / H`, and then `L → ∞`. This gives
`liminf A_T / T ≥ limsup A_H / H`. So `α` exists, and (∗) gives `liminf v_T(μ) ≥ α`.

*Discounted payoff.* In the active part that starts at `t` the weights are `(1-γ)γ^{t+s}`, `0 ≤ s < H`. Replacing `γ^{t+s}` by `γ^u`
changes the payoff of the block by at most `(1-γ)γ^u H (H+L)(1-γ)`. Since `(1-γ) Σ_k γ^{k(L+H)} = (1-γ)/(1-γ^{L+H}) → 1/(L+H)`,
the bound (∗) holds for `liminf_γ v_γ(μ)`, uniformly in `μ`, and for `liminf_γ A_γ`. Finally `α ≤ β` because `A_T ≤ B_T`. ∎

## 3. The discounted versions of the two games

**Theorem 3.** `A_γ → α` and `B_γ → β` as `γ → 1`.

*Proof.* We prove `liminf B_γ ≥ β`. With Theorem 2 this gives `B_γ → β`. The proof for A is the mirror image.

Let `τ` be an optimal strategy of player 2 in `B_γ`. In the game B with `T` stages let player 2 repeat this block:
`L` stages with one fixed action, then `τ` for a **secret** random number `n` of stages, with `P(n = m) = (1-γ)γ^{m-1}`, `m ≥ 1`.
The numbers are independent of each other and of everything else. In each block `τ` uses only the own types from the start of the active part on.
Continue the play after stage `T` in an arbitrary way, so that the last block is complete.

Announce each block end to player 1 when it happens. This only helps player 1. Let `n_k` be the length of the `k`-th active part, `S_0 = 0`,
`S_k = S_{k-1} + L + n_k`, and let `R_k` be the total payoff of the `k`-th active part.

*One block.* Fix `n_1, …, n_{k-1}`. They are independent of the types, so the types are still stationary.
While the block lasts, player 1 learns nothing about `n_k` except that it has not ended, and `τ` does not depend on `n_k`. So

`E[R_k | n_1, …, n_{k-1}] = Σ_{s ≥ 0} P(n_k > s) E[r_s] = Σ_{s ≥ 0} γ^s E[r_s]`,

where `r_s` is the payoff at stage `s` of a block that never ends. By Lemma 1 (with the players exchanged), as in the proof of
Theorem 2, player 1's older knowledge is private randomness up to `δ_L`. The normalised discounted payoff lies in `[-1, 1]`, so

`E[R_k | n_1, …, n_{k-1}] ≤ c / (1-γ)`, with `c = B_γ + 2δ_L`.

*Adding up.* Let `κ = min{k : S_k ≥ T}`. On every path

`Σ_{t < T} r_t ≤ Σ_{k ≤ κ} (L + R_k) + (S_κ - T)`.

The event `{κ ≥ k} = {S_{k-1} < T}` depends on `n_1, …, n_{k-1}` only. So `E Σ_{k ≤ κ} R_k ≤ E[κ] c / (1-γ)`.
Put `D = L + 1/(1-γ)`, the mean length of a block. The geometric law has no memory, so `0 ≤ E[S_κ - T] ≤ D`. Wald's identity gives
`E[κ] D = E[S_κ] = T + E[S_κ - T]`. So `E[κ]/T → 1/D` as `T → ∞`. This is a limit, so the sign of `c` does not matter. Hence

`β = lim B_T / T ≤ (L + c/(1-γ)) / D = (c + L(1-γ)) / (1 + L(1-γ)) ≤ c + 2L(1-γ)`.

The last step uses `c ≥ -1`. So `β ≤ B_γ + 2δ_L + 2L(1-γ)` for every `L`. Take `L = ⌈log(1/(1-γ))⌉`. Then `δ_L → 0` and `L(1-γ) → 0`. ∎

## 4. Two families of priors with a limit

Let `π₁`, `π₂` be the marginals of `π`.

- For `π₂(y₀) > 0` let `p[y₀]` be the prior "`y = y₀`, and `x` has the law `π(· | y₀)`".
- For `π₁(x₀) > 0` let `q[x₀]` be the prior "`x = x₀`, and `y` has the law `π(· | x₀)`".

**Theorem 4.** For every contracting kernel and every payoff,

`v_γ(p[y₀]) → β` and `v_γ(q[x₀]) → α` as `γ → 1`, and `v_T(p[y₀]) → β` and `v_T(q[x₀]) → α` as `T → ∞`.

*Proof.* In the game B tell player 1 also `y_0`. This does not lower the value. Now `y_0` is public and player 1 knows `x_0`.
Given `(x_0, y_0)`, player 1's older types are independent of the future, so they are private randomness. What is left is the game with the
prior `p[y_0]`, with `y_0` drawn from `π₂` and announced. Hence

`B_γ ≤ Σ_{y₀} π₂(y₀) v_γ(p[y₀])`.

By Theorem 3 the left side tends to `β`. By Theorem 2 each term on the right satisfies `limsup v_γ(p[y₀]) ≤ β`. An average whose terms are
asymptotically at most `β`, with fixed positive weights, and which is itself asymptotically at least `β`, has all its terms tending to `β`.
The same argument with `B_T / T` gives the statement for `v_T`. The statements for `q[x₀]` are the mirror images. ∎

**Corollary 5.** For a fixed kernel and payoff these are equivalent:

1. `α = β`;
2. `v_γ(μ)` converges for every prior `μ`, to a limit that does not depend on `μ`;
3. the same as 2 for `v_T(μ)`.

*Proof.* If `α = β`, Theorem 2 gives 2 and 3, even uniformly in `μ`. If `α < β`, the limits at `p[y₀]` and `q[x₀]` differ by Theorem 4. ∎

**What `α < β` would not show.** The proposal asks whether `v_γ(μ)` converges at each prior; the limit may depend on the prior.
A kernel with `α < β` would not refute this. The values do converge at the priors `p[y₀]` and `q[x₀]`.
A counterexample needs a prior at which `v_γ(μ)` oscillates.

## 5. The return join: a class with `α = β`

In this section the next pair depends on `y` only: `x_{t+1} ~ K₁(y_t)` and `y_{t+1} ~ K₂(y_t)`, independent given `y_t`.
Assume that `K₂` contracts (any two rows at distance less than 1) and that all entries of `K₁` are positive.
Then the joint kernel contracts too, because the overlap of two product laws is at least the product of the overlaps.
`K₂` has exactly one recurrent class `R`, and it is aperiodic. `π₂` is the stationary law of `K₂`, carried by `R`.

### 5.1 A finite test

Fix `L`. For a path `y = (y_0, …, y_L)` in `R` let `K(y)(s) = Π_{i=1}^{L} K₁(y_{i-1})(s_i)`, the law of the signals `x_1, …, x_L` given the path.
Let `h = (h_0, …, h_L)` be the stationary path, with law `P(h)`. For `y₀ ∈ R` let `E_L(y₀)` be the least total variation distance between the two laws on pairs `(h, s)`

`P(h) (K(h)G)(s)` and `Σ_y c(h, y) K(y)(s)`,

over all kernels `G` from signal strings to signal strings, and all probability laws `c` on pairs of paths such that `c(h, y) > 0` only if
`y_L = h_L` and `y` is a path of `K₂` that starts at `y₀` and has positive probability. Let `E_L = max_{y₀ ∈ R} E_L(y₀)`.

In words: player 1 may garble the true signals of an unknown path `h`. The result should look like the true signals of some legal path from the known start
`y₀` that ends at the same type as `h`.

**Proposition 6.** `β - α ≤ 2 E_L` for every `L` with `E_L` defined (that is, `K₂^L > 0` on `R × R`).

*Proof.* Consider two games of `N` stages with total payoff, in which the payoff of stage 0 is set to 0 and `x_0` is dropped.

- `M_N(y₀)`: both players know `y₀`. Let `M_N = max_{y₀ ∈ R} M_N(y₀)`.
- `m_N`: `y_0` has the law `π₂`, and only player 2 is told `y_0`.

*Comparison with A and B.* Types after time 0 depend on the past through `y_0` only. In the game A player 1 can ignore `x_0`, and then player 2's
older types are private randomness. So `A_N ≥ m_N - 1`. In the game B tell player 1 also `y_0`. Then `x_0` and the older types are private
randomness after stage 0. So `B_N ≤ M_N + 1`. Hence `β - α ≤ limsup (M_N - m_N)/N`.

*Claim:* `M_N - m_N ≤ (2L+2)/t + 2 E_L N`, where `t > 0` does not depend on `N`.

Let `y₀` attain `M_N`, and let `σ` be an optimal strategy of player 1 in that game. Take `G` and `c` that attain `E_L(y₀)`.
Let `P_{y₀}(y)` be the probability of the path `y` from `y₀`, let `c(y) = Σ_h c(h, y)`, and let `t` be the minimum of `P_{y₀}(y)/c(y)` over the paths with `c(y) > 0`,
and over `y₀ ∈ R`. Then `0 < t ≤ 1`. Fix an action `b` of player 2.

*(i) Unknown start.* Player 1 plays a fixed action at stages `0, …, L-1`. At stage `L` player 1 has seen `x_1, …, x_L`, draws `s` from `G`, and pretends that the
signals were `s` and that player 2 played `b` at the first `L` stages. Player 1 also draws the own pretended actions from `σ`. Then player 1 goes on with `σ`,
with the true signals from `x_{L+1}` on. Some reply of player 2 holds the total to at most `m_N`. From stage `L` on this reply is a function `T(h)` of the
path `h = (y_0, …, y_L)` and of coins. Let `Φ(h, s)` be the expected payoff of the stages after `L`, given `h` and `s`. The stages `1, …, L` pay at least `-L`, so
`E Φ(h, s) ≤ m_N + L` when `(h, s)` has the law `P(h)(K(h)G)(s)`.

*(ii) Known start.* Player 1 uses `σ`. Player 2 plays `b` at the stages `0, …, L-1`. At stage `L` player 2 knows the path `y`, and chooses a mode with the own coins.

- *Copy mode*, with probability `t c(y)/P_{y₀}(y) ≤ 1`: draw `h` from `c(h, y)/c(y)` and go on with `T(h)`.
- *Hold mode* otherwise: given `y`, the signals `x_1, …, x_L` and player 1's coins are private randomness of player 1 for the game that starts at `y_L ∈ R`.
  So player 2 has a reply that holds the payoff from stage `L` on to at most `M_{N-L} + 1`. The 1 covers stage `L`, whose payoff depends on `x_L`.
  Also `M_{N-L} ≤ M_N + L`, since extra stages cost at most 1 each.

In copy mode `h_L = y_L`, so the future types have the law that belongs to `h`. The pairs `(h, s)` that occur in copy mode have total mass `t` and the law
`Σ_y c(h, y) K(y)(s)`. This law is within `E_L` of the law in (i), and `|Φ| ≤ N`. So copy mode contributes at most `t (m_N + L + 2 E_L N)` after stage `L`.

*(iii) Sum.* The stages `1, …, L-1` pay at most `L`, and stage `L` in copy mode at most 1. So

`M_N ≤ L + 1 + (1-t)(M_N + L + 1) + t (m_N + L + 2 E_L N) ≤ (1-t) M_N + t m_N + 2 t E_L N + 2L + 2`.

This is the claim. Divide by `N` and let `N → ∞`. ∎

### 5.2 The theorem

For `z ∈ R` let `pred(z) = {y ∈ R : K₂(y, z) > 0}`: the **recurrent** predecessors of `z`.

**Theorem 7 (return join).** Let `K₂` contract and let all entries of `K₁` be positive. Suppose that one law `λ` on signals lies in the convex hull of
`{K₁(y) : y ∈ pred(z)}` for **every** `z ∈ R`. Choose for each `z ∈ R` a law `B(z, ·)` on `pred(z)` with `Σ_y B(z, y) K₁(y) = λ`, and suppose that the Markov
chain `B` on `R` has only one recurrent class and that this class is aperiodic. Then `E_L ≤ C q^L` for all large `L`, with some `q < 1`. So `α = β`, for all payoffs and all
finite action sets, and `v_γ(μ)` converges to the same limit from every prior `μ`.

*Proof.* Choose `r` such that `K₂^r(y, u) > 0` for all `y, u ∈ R`. Let `L > r` and fix `y₀ ∈ R`. For each `z ∈ R` build a random path that ends at `y_L = z`:

- go backwards: `y_{L-1} ~ B(y_L, ·)`, `y_{L-2} ~ B(y_{L-1}, ·)`, …, down to `y_r`;
- given `y_r = u`, draw `y_1, …, y_{r-1}` from the law of the chain `K₂` from `y₀`, conditioned on being at `u` at time `r`.

The path starts at `y₀`, stays in `R`, uses only transitions of positive probability, and ends at `z`. Given the path, draw signals `s_i ~ K₁(y_{i-1})`.

*Step 1: the late signals do not show `z`.* In the law of `(s_{r+1}, …, s_L)` sum over `y_r` first, then over `y_{r+1}`, and so on.
Each sum is `Σ_y B(u, y) K₁(y)(s) = λ(s)`, whatever `u` is. So `s_{r+1}, …, s_L` are independent with law `λ`, for every `z`.

*Step 2: given the late signals, `y_r` forgets `z`.* Given `(s_{r+1}, …, s_L)`, the path runs backwards from `z` as a Markov chain with the kernels
`Q_s(u, y) = B(u, y) K₁(y)(s) / λ(s)`. By assumption some power `B^n` has a column with all entries at least `b > 0`. Let `κ > 0` be the least entry of `K₁`.
Then `K₁(y)(s)/λ(s) ≥ κ`, so every product of `n` such kernels has the same column with entries at least `κ^n b`. So each run of `n` steps contracts total variation by
`1 - κ^n b`, whatever the signals are. Hence the joint law of `(y_r, s_{r+1}, …, s_L)` depends on `z` by at most `C q^{L-r}` in total variation.

*Step 3: the early signals.* The law of `(s_1, …, s_r)` given `y_r` and the late signals depends on `y_r` only, through one fixed kernel. A kernel does not increase
total variation. So the law `S_z` of the whole string satisfies `‖S_z - S_{z'}‖ ≤ C q^{L-r}` for all `z, z' ∈ R`.

*Conclusion.* Fix `z₀ ∈ R`. Let `G` ignore the true signals and draw a string from `S_{z₀}`. Let `c(h, y) = P(h) ·` (probability of the path `y` built from `z = h_L`).
Then `E_L(y₀)` is at most `Σ_h P(h) ‖S_{h_L} - S_{z₀}‖ ≤ C q^{L-r}`. There are finitely many `y₀`. Proposition 6 gives `β - α ≤ 2 E_L → 0`, and Corollary 5 gives the rest. ∎

**Why recurrent predecessors.** Contraction makes `K₂^r(y, u)` positive only for recurrent `u`. A backward path through a transient type could fail to be reachable from `y₀`.

**Example.** Three types on a cycle; `y` stays or moves on, each with probability 1/2. Two signals; signal 1 has probability 0.9, 0.5, 0.1 at the types 1, 2, 3.
Then `pred(1) = {1, 3}`, `pred(2) = {1, 2}`, `pred(3) = {2, 3}`. Take `λ = K₁(2)`, `B(1, ·) = (1/2, 0, 1/2)`, and let `B(2, ·)` and `B(3, ·)` be the point mass at 2.
Type 2 is absorbing for `B`, so the theorem applies.

**Where the hypothesis fails.** If the rows of `K₁` are linearly independent, a law in the hull has only one representation, so the hypothesis says that all recurrent types
have a common predecessor. The cycle above with three signals, "a copy of `y` with a small error", has independent rows and no common predecessor. It is not covered.

## 6. Several public states: no single reset law works

One idea for several public states is this. Add rare **public resets**: at each transition, with probability `η`, both players see that the types are redrawn from a fixed law
`q₀`. The public state stays. If the patient values with resets were close to the patient values without them, for small `η`, one could study the simpler game.
Theorem 8 shows that one law `q₀` for all public states cannot do this.

### 6.1 The game

Fix `r, q, d > 0` with `r + q + d = 1`. There are four public states: two live states `s₁`, `s₂`, and two absorbing states that pay `+1` and `-1` for ever.
Types: `θ_i = (S_i, X_i, M_i)`, with bits `S_i` and `X_i`, and a symbol `M_i` in {blank, reset, letter, test-0, test-1}.
The hidden bit is `Q = S₁ ⊕ S₂`. No action moves the types.

*At `s₁`* player 1 is the **sender** and player 2 the **receiver**.

- *Types.* At each transition draw a mode. A new target `X₁'` and a new mask `S₁'` are fair bits, independent of all the rest, and `M₁'` is blank and `X₂' = 0`.
  - *reset* (probability `r`): the new `Q'` is 1 with probability 1/4, independent of the past;
  - *letter* (probability `q`): `Q' = Q`;
  - *test* (probability `d`): `Q'` as for reset. The receiver also gets a bit. The bit equals the new target `X₁'` if the **old** `Q` was 1. Otherwise it is an independent fair bit.

  The receiver's symbol `M₂'` shows the mode and, for a test, the bit. The receiver's share is `S₂' = S₁' ⊕ Q'`.
- *Actions.* The sender announces a bit `a`. At the same time the receiver continues or guesses a bit.
  - Continue: player 1 gets 0 if `a = X₁` and `-1` otherwise. The state stays `s₁`.
  - Guess: if the guess equals `a`, player 1 gets `-1` for ever, from this stage on. Otherwise player 1 gets `+1` for ever.

*At `s₂`* everything is mirrored: player 2 is the sender, player 1 the receiver, all payoffs change sign, and `Q` is replaced by `1 - Q`. So a test at `s₂` shows the target if the old `Q` was 0,
and a natural reset gives `Q = 0` with probability 1/4.

At each state all rows of the type kernel contain the same reset part of mass `r`. So the kernel contracts with `ρ = 1 - r`, as the proposal requires.

**Values without public resets.** For every prior, `v_γ → -1/6` from `s₁` and `v_γ → +1/6` from `s₂`. Put `ε = 1 - γ`.

*Player 1 guarantees `-1/6 - o(1)` at `s₁`.* Fix `T`. For the first `T` stages play a fair coin. After that announce the target with probability 5/6, with fresh coins.

- A guess in the first `T` stages has expected payoff 0.
- Let `t ≥ T`. Suppose that some transition up to stage `t-1` was a reset or a test. The last such transition drew `Q` afresh, and since then `Q` has not changed. The receiver's shares are masked by fair bits
  that the sender does not use. So given all that the receiver knows before stage `t`, `Q` is 1 with probability 1/4. If a test comes now, its bit equals the target with probability `5/8`. So the announcement equals the bit with
  probability `(5/8)(5/6) + (3/8)(1/6) = 7/12`, and guessing the bit pays `1 - 14/12 = -1/6`. The opposite guess pays `+1/6`. Without a test the target is fair for the receiver, and a guess pays 0. Continuing pays `-1/6` on average.
- There was no reset or test in the first `T-1` transitions with probability `q^{T-1}`.

So the payoff is at least `-1/6 - 2q^{T-1} - 2Tε`. Let `ε → 0`, then `T → ∞`.

*Player 2 holds it to `-1/6 + O(ε)`.* The receiver secretly chooses a parity with a fair coin. At each stage `t ≥ 2` of this parity, if the transition into `t-1` was a reset and the transition into `t` a test,
the receiver guesses the test bit with probability `4ε/(rd)`. Otherwise the receiver continues.
At stages of one parity these events use separate transitions, so they are independent, and the receiver stops there with probability exactly `4ε`.
Follow the sender's play as if the receiver never stopped. The sender sees only fair bits that are independent of the modes, of the redrawn `Q` and of the parity. Let `m_t` be the probability that the announcement at stage `t` equals the target.
A guess at stage `t` pays `(1/4)(1 - 2m_t)` on average, since the test bit is the target with probability 1/4 and is otherwise independent and fair. The probability that play reaches stage `t` is `(1-4ε)^{t/2}(1 + O(ε))` for both parities. So the payoff is at most

`Σ_t w^t [ ε(m_t - 1) + 2ε·(1/4)(1 - 2m_t) ] + O(ε) = -(ε/2) Σ_t w^t + O(ε)`, with `w = γ(1-4ε)^{1/2} = 1 - 3ε + O(ε²)`.

This is `-1/6 + O(ε)`. The claim at `s₂` is the mirror image.

### 6.2 The theorem

For `η ∈ (0, 1)` and a law `q₀` on pairs of types, let `v^η_γ(s)` be the value from the live state `s` of the game with public resets, from any fixed prior. Let

`gap(η) = max over s ∈ {s₁, s₂} of limsup_{γ → 1} |v^η_γ(s) - v(s)|`, with `v(s₁) = -1/6` and `v(s₂) = 1/6`.

**Theorem 8.** For **every** law `q₀` and every `η ≤ 1/1000`, `gap(η) ≥ 1/300`.

So no reset law that is the same at both live states is stable as `η → 0`.

*Proof.* Write `g = gap(η)`, `g' = (1/6 + g)/(1 - 2η) - 1/6`, so `g' ≥ g`. Let `(x, y)` be the pair of types drawn from `q₀`, let `Q` be its hidden bit, and `P`, `E` refer to `q₀`.

**Step 1.** *There is a function `m` of `x` with values in `[0, 1]` such that*

1. `E m ≥ 5/6 - g'`;
2. `E[1(Q=1)(1 - 2m)] ≥ -1/6 - g'`;
3. `(1/4) E[ψ(y)(1 - 2m(x))] ≥ (-1/6 - g') E ψ` *for every function* `ψ ≥ 0` *of* `y`.

*One era.* Consider `s₁`. Let `V` be the value of the game that starts with a public reset. A public reset draws the types afresh and both see it. So `V` is also the value of the game that lasts one era: it ends
at the next public reset with the payoff `V`, discounted. Let `σ` be an optimal strategy of the sender in the one-era game. It may depend on `ε`, but not on the receiver's strategy. Against every receiver it gets at least `V`.

The receiver can always continue, and continuing pays at most 0, so `V ≤ 0`. From any other start the receiver can continue until the first public reset. So `v^η_γ(s₁) ≤ V + O(ε/η)`. With `V* = -1/6 - g` this gives `liminf V ≥ V*` as `ε → 0`.

*The receiver.* The age of a stage is the number of stages since the last public reset. Fix `N ≥ 2`, a number `a ≥ 0` and a function `ψ ≥ 0` of `y`. For small `ε` the receiver guesses the test bit at the ages `n = 2, …, N` in two cases, and otherwise continues.

- The transition into age `n-1` was a natural reset, and the one into age `n` a test (probability `rd`). Guess with probability `εψ(y)/(rd)`. The tested `Q` is new: it is 1 with probability 1/4, independent of all that came before.
- The transitions into the ages `1, …, n-1` were letters, and the one into age `n` a test (probability `q^{n-1}d`). Guess with probability `εa/(q^{n-1}d)`. The tested `Q` is the one drawn at the last public reset.

The cases exclude each other, because `n - 1 ≥ 1`. As long as the receiver continues, the sender sees only fair bits, which are independent of the modes and, given `x`, of `(Q, y)`. Let `m_n(x)` be the probability that the sender announces the target at age `n`,
given `x`, if the era lasts that long and the receiver has continued. It does not depend on `a` and `ψ`. Given `x`, this event is independent of `(Q, y)` and of the modes.

*First order in `ε`.* The era reaches age `n` with probability `(1-η)^n`, and its mean length is `1/η`. Put

`p = η Σ_{n=2}^N (1-η)^n = (1-η)² - (1-η)^{N+1}`, `m = (η/p) Σ_{n=2}^N (1-η)^n m_n`, `A = a + E ψ`.

The receiver guesses during the era with probability `εpA/η + O(ε²)`. If not, the era ends with the payoff `V` times `1 - ε·(length) + O(ε²)` on average. Continuing pays at most 0 at the ages outside `2, …, N`.
So the statement "the sender gets at least `V`" becomes, after subtracting `V` and multiplying by `η/ε`,

`p(E m - 1) + p( (1/4) E[ψ(y)(1 - 2m(x))] + a E[1(Q=1)(1 - 2m(x))] ) - V(1 + pA) ≥ -O(ε)`.

The constant in `O(ε)` depends on `N, η, a, ψ` only.

*Limits.* There are finitely many `x`. Let `ε → 0` along a sequence on which `m` converges. Since `1 + pA > 0` and `liminf V ≥ V*`, the inequality holds in the limit with `V*` for `V` and 0 on the right, for **all** `a` and `ψ` with the same `m`.

- `a = 0`, `ψ = 0`: `E m ≥ 1 + V*/p`.
- Divide by `a` and let `a → ∞`: `E[1(Q=1)(1 - 2m)] ≥ V*`.
- Replace `ψ` by `Cψ`, divide by `C`, and let `C → ∞`: `(1/4) E[ψ(1 - 2m)] ≥ V* E ψ`.

Now let `N → ∞` along a sequence on which `m` converges. Then `p → (1-η)² ≥ 1 - 2η`, and `V* < 0`, so `E m ≥ 1 - (1/6 + g)/(1 - 2η) = 5/6 - g'`. This is 1. Since `V* ≥ -1/6 - g'`, 2 and 3 follow. This ends step 1.

The mirror at `s₂` gives a function `m'` of `y` with the same three properties, with `Q = 0` in place of `Q = 1`, and with `x` and `y` exchanged.

**Step 2.** Let `b = P(Q = 1)`. By 2, `E[m 1(Q=1)] ≤ b/2 + 1/12 + g'/2`. With 1,

`E[(1-m) 1(Q=0)] = 1 - b - E m + E[m 1(Q=1)] ≤ 1/4 - b/2 + 3g'/2`.

The left side is at least 0, so `b ≤ 1/2 + 3g'`. The mirror gives `1 - b ≤ 1/2 + 3g'`. Hence `E[(1-m) 1(Q=0)] ≤ 3g'`.
Let `f(y) = 1 - m'(y)`. The mirror gives `E[f 1(Q=1)] ≤ 3g'`, and `E[m' 1(Q=0)] ≤ (1-b)/2 + 1/12 + g'/2`, so

`E f ≥ E[f 1(Q=0)] ≥ (1-b)/2 - 1/12 - g'/2 ≥ 1/6 - 2g'`.

**Step 3.** Since `f` and `1 - m` lie in `[0, 1]`, `E[f(1-m)] ≤ E[(1-m) 1(Q=0)] + E[f 1(Q=1)] ≤ 6g'`. Use 3 with `ψ = f`:

`(-1/6 - g') E f ≤ (1/4)(-E f + 2E[f(1-m)]) ≤ -(1/4) E f + 3g'`.

So `3g' ≥ (1/12 - g') E f`. If `g' ≤ 1/250`, the right side is at least `(1/12 - 1/250)(1/6 - 2/250) > 0.0125`, but the left side is at most `0.012`. So `g' > 1/250`, and

`g = (1/6 + g')(1 - 2η) - 1/6 > (1/6 + 1/250)(0.998) - 1/6 > 0.0036 > 1/300`. ∎

**In words.** To repair `s₁`, the sender there must know after a reset when `Q = 1`. To repair `s₂`, the sender there must know when `Q = 0`. But the second sender is the receiver at `s₁`, and this knowledge gives the receiver better moments to guess at `s₁`.

**What this does not show.** The game above has a limit value, so it is no counterexample to the proposal. The theorem only excludes one method, resets with one law for all public states. The constant 1/300 is not the best one.

## 7. Open questions

Questions 1 to 4 are about one public state and types that no action moves.

1. **Is `α = β` for every contracting kernel and every payoff?** Equivalently: does the limit exist at every prior, with the same value for all priors?
2. **Does `lim v_γ(μ)` exist at every prior `μ`?** This is what the proposal asks in this case. A yes to question 1 gives a yes here. A kernel with `α < β` would not give a no.
   For such a kernel the priors other than `p[y₀]` and `q[x₀]` would have to be studied.
3. **Kernels driven by `y`.** Let `x' ~ K₁(y)` and `y' ~ K₂(y)` with `K₂` contracting. Does `inf_L E_L = 0` always hold? By Proposition 6 this would give `α = β`. If `inf_L E_L > 0`, `α < β` would still not follow.
4. **The smallest case we cannot settle.** Three types on a cycle, `y` stays or moves on with probability 1/2 each, and `x'` is a copy of `y` that is wrong with probability `e` (each wrong value with probability `e/2`), `0 < e < 2/3`. Is `α = β`?
   Theorem 7 does not apply. Player 1 would have to use the true signals, because the law of the last signal already depends on where the path ends.

The next two questions have several public states.

5. **Reset laws that depend on the state.** Suppose no action moves the types, and let public resets at the state `s` use the stationary law of the kernel `K(s, ·)`. Does `limsup_{γ → 1} |v^η_γ - v_γ|` tend to 0 as `η → 0`, for every contracting game?
6. **The full proposal.** Several public states, a joint kernel moved by actions, and private types on both sides. We know no contracting game without a limit, and no proof that there is none. The cases proved in Lean are listed in the [README](README.md).

## Credit

- The entropy recursion of Lemma 1 and the idea of restarting in blocks are in earlier notes of Aviad Rozenhek's
  [open-math-agents repository](https://github.com/aviadr1/open-math-agents), folder `research/endogenous-resampling-uniform-value` (`SublinearPlanInformation.md`, `PrivateTypeCoupling.md`).
- The masked stopping game of Section 6 is from the same folder (`AutomatonValue.md`, `PeriodicPrivateReinitialization.md`). The first of these proves its uniform value; Section 6.1 has a shorter argument for the discounted limit only.
- That a kernel contracts relative entropy at least as fast as its Dobrushin coefficient is a standard fact.
- We claim no novelty for Theorems 2 to 8. We have not made a thorough literature search for them.
- The proofs and this text were written by AI agents (Claude, Gemini) under the direction of Aviad Rozenhek; no mathematician has refereed them.
