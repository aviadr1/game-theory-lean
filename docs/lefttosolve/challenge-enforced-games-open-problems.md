# Challenge-Enforced Lifts of Games: Six Open Problems in Decentralized Verification, Negative Dependence, and Elimination Dynamics

[Companion program on hand value, bluffing history and the identity of the challenger](possession-bluffing-and-verification.md)

*Authors: Aviad Rozenhek (in collaboration with Gemini 4 Neon)*

## 1. Unified Framework: Challenge-Enforced Lifts

Many strategic settings—spanning card games (*Coup*, *Cheat / Bullshit*, *Liar's Dice*), decentralized blockchain verification (optimistic rollup dispute games), and self-regulatory auditing—share a single underlying construction that we call the **Challenge-Enforced Lift** of a game.

Let $\Gamma$ be a dynamic $n$-player game in which each player $i \in \{1, \dots, n\}$ holds a private type $\theta_i$ drawn from a joint prior $\mu$ (often from a finite shared pool without replacement) that restricts player $i$'s legally feasible actions to a subset $A(\theta_i)$. In the **Challenge-Enforced Lift** $\widehat{\Gamma}(\lambda, b, \Pi)$:

1. **Unrestricted claims:** Any player may claim any action $a \in \bigcup_\theta A(\theta)$, regardless of whether $a \in A(\theta_i)$.
2. **Decentralized peer verification:** Rather than relying on a trusted referee, legality is enforced endogenously by bystanders under a challenge protocol $\Pi$ (simultaneous tie-breaking, clockwise sequential priority, or mediated correlation).
3. **Bilateral penalties and bounties:** If a challenged claim is illegal ($a \notin A(\theta_i)$), the claimant suffers penalty $\lambda$ and the challenger receives bounty $b \ge 0$ (which is $b = 0$ in *Coup* and *Cheat*, and $b > 0$ in optimistic rollup fraud proofs). If the claim is legal, the challenger suffers penalty $\lambda$ and the claimant's private type may be **endogenously resampled** from the remaining hidden pool.

In particular, the tabletop card game **Coup** ($n \in \{2, \dots, 6\}$) is the Challenge-Enforced Lift of a five-role resource-and-elimination game with zero challenger bounty ($b = 0$), finite-deck without-replacement private types (hand size $h \in \{1, 2\}$), a mandatory elimination cap ($C_{\max} = 10$ vs. attack cost $\kappa = 7$), and endogenous deck resampling (*Ambassador* exchanges and successful-challenge redraws).

Removing the referee exposes sharp mathematical boundaries in probability, Bayesian game theory, combinatorial elimination games, third-party retaliation dynamics, and stochastic games. Below we formulate six self-contained problems that isolate each boundary cleanly, together with machine-checked Lean 4 resolutions for the three that turned out to be provable or disprovable.

### Status Summary

| # | ID | Status | Left to Solve PR | Lean 4 Formalization |
|---|---|---|---|---|
| 1 | `strongly-rayleigh-sequential-truncation-monotonicity` | **Open** | `#194765` (open) | — |
| 2 | `challenge-enforced-protocol-deterrence` | **Disproved** | `#194758` (closed) | `Games.Coup.ProtocolReversal.protocol_deterrence_reversal` |
| 3 | `n-player-coin-coup-early-attack-avoidance` | **Proved** | `#194763` (closed) | `Games.Coup.CoinCoup.hoard_until_forced_pure_spe_exists` |
| 4 | `endogenous-resampling-uniform-value` | **Open** | `#194760` (open) | — |
| 5 | `coin-coup-guaranteed-spe-coin-monotonicity` | **Proved** | `#194961` (closed) | `Games.Coup.CoinCoup.guaranteed_spe_coin_monotone` |
| 6 | `third-party-retaliation-suppression-characterization` | **Proposed rule disproved; exact rule proved** | `#194964` (open) | `ThirdPartyRetaliationSuppression.suppression_rule` in [`EliminationSuppression`](../research/EliminationSuppression/README.md) |

---

## 2. Open Problem 1: Sequential Threshold Truncation of Block-Sum Strongly Rayleigh Measures

**ID:** `strongly-rayleigh-sequential-truncation-monotonicity`

### Background and Motivation

Classical monotone Bayesian Nash equilibrium (BNE) theory—Milgrom–Weber (1982), Athey (2001), McAdams (2003), Van Zandt–Vives (2007), and Reny (2011)—pairs **strategic complements** with **positive affiliation** ($MTP_2$). In decentralized claim–challenge games (*Coup*, *Cheat*, sampling-without-replacement audits), challenging is a **strategic substitute** (if another bystander challenges, you prefer to abstain) while private evidence drawn from a finite pool exhibits **negative dependence**.

In $n \ge 3$ dimensions, Borcea, Brändén, and Liggett (2009) established that **Strongly Rayleigh (SR)** measures satisfy Conditional Negative Association ($\text{CNA}+$) and stochastic covering under coordinate conditioning and total-sum conditioning. However, as noted by Pemantle (2022) and subsequent literature, SR measures are **not** in general closed under conditioning on multi-level subset threshold events $\{X_j \le \tau_j\}$ where $X_j = \sum_{r=1}^h Y_{j,r}$ is a block sum ($h \ge 2$). In a sequential challenge protocol where earlier bystanders pass whenever their card count satisfies $X_j \le \tau_j$, existence of monotone threshold Perfect Bayesian Equilibria hinges on whether downward block-sum threshold truncation preserves stochastic monotonicity of the remaining blocks.

### Formal Statement

Let $m \ge 2$ and $h \ge 2$ be integers, and let $\Omega = \operatorname{Fin}(m+1) \times \operatorname{Fin} h \to \operatorname{Bool}$. Let $\mu : \Omega \to [0, 1]$ be a probability distribution ($\sum_{\omega \in \Omega} \mu(\omega) = 1$) that is **Strongly Rayleigh**: its multivariate generating polynomial

$$P_\mu(z) = \sum_{\omega \in \Omega} \mu(\omega) \prod_{j=0}^{m} \prod_{r=0}^{h-1} z_{j,r}^{\mathbf{1}[\omega(j,r)=\mathrm{true}]}$$

has no zeros in the open upper half-plane $\{z : \operatorname{Fin}(m+1) \times \operatorname{Fin} h \to \mathbb{C} \mid \forall j\,r,\ \operatorname{Im}(z_{j,r}) > 0\}$.

For each $j \in \operatorname{Fin}(m+1)$, define the block sum $X_j(\omega) = |\{r \in \operatorname{Fin} h : \omega(j,r) = \mathrm{true}\}| \in \{0, \dots, h\}$. Let $1 \le r \le m - 1$, let $\tau_1, \dots, \tau_r \in \{0, \dots, h\}$, and set

$$E = \{\omega \in \Omega : \forall j \in \{1, \dots, r\},\ X_j(\omega) \le \tau_j\}.$$

Fix a remaining block $i \in \{r+1, \dots, m\}$, let $S = \{0, r+1, \dots, m\} \setminus \{i\}$, and let $f : (S \to \{0, \dots, h\}) \to \mathbb{R}$ be coordinatewise non-decreasing.

**Open Question 1.** Must it hold for every such $\mu$, $E$, $i$, $f$, and every $0 \le c_1 < c_2 \le h$ with $\mu(E \cap \{X_i = c_1\}) > 0$ and $\mu(E \cap \{X_i = c_2\}) > 0$ that

$$\mathbb{E}_\mu\!\left[f(X_S) \mid E \cap \{X_i = c_2\}\right] \le \mathbb{E}_\mu\!\left[f(X_S) \mid E \cap \{X_i = c_1\}\right]?$$

An affirmative proof establishes monotone threshold equilibria across all sequential finite-pool strategic-substitutes games; a counterexample shows that sequential challenge truncation can break negative dependence and induce non-monotone equilibria.

---

## 3. Problem 2 (Disproved in Lean 4): Simultaneous vs. Sequential Deterrence in $n$-Player Hypergeometric Claim–Challenge Games

**ID:** `challenge-enforced-protocol-deterrence` *(resolved negatively; Left to Solve PR `#194758` withdrawn)*

### Background and Motivation

In $n$-player ($n \ge 3$) constant-sum claim–challenge games such as *Coup* (where the rulebook leaves challenge priority unspecified) and optimistic verification games, challenging a non-targeted claim creates a **Volunteer's Dilemma with negatively correlated private evidence** and an $(n - 1):1$ personal risk-reward dilution (losing a life costs $1/n$ while eliminating a rival yields $1/(n(n-1))$).

Comparing **simultaneous** challenging ($\Pi_{\text{sim}}$) against **sequential clockwise** challenging ($\Pi_{\text{seq}}$) pits two opposing forces against each other:
1. **Strategic buck-passing:** In sequential play, early bystanders pass hoping a later bystander absorbs the risk, forcing the final bystander to challenge more aggressively (Weesie, 1994).
2. **Bayesian chilling:** Each pass signals weak private evidence, lowering later bystanders' posterior probability that the claimant is bluffing.

### Formal Statement

Let $n \ge 3$, $D \ge n$, $2 \le k \le D - 1$, $\delta \in (0, \frac{1}{n(n-1)})$, and $b \ge 0$. Consider the $n$-player binary-evidence ($h = 1$) hypergeometric claim–challenge game $\mathcal{G}(n, D, k, \delta, b)$:

* Nature deals a subset of $k$ target cards uniformly without replacement from a deck of $D$ cards; claimant $P_0$ and bystanders $P_1, \dots, P_{n-1}$ each observe one card $X_j \in \{0, 1\}$.
* If $X_0 = 1$, $P_0$ claims truthfully (probability $1$). If $X_0 = 0$, $P_0$ bluffs (claims) with probability $\beta \in [0, 1]$ and passes with probability $1 - \beta$. Passing yields payoff $0$ to every player.
* When $P_0$ claims:
  * If no bystander challenges, $P_0$ receives $\delta$ and each bystander receives $-\frac{\delta}{n-1}$.
  * If a nonempty subset $C \subseteq \{1, \dots, n-1\}$ challenges, a single challenger $j$ is chosen—uniformly from $C$ under $\Pi_{\text{sim}}$, or as $\min C$ under $\Pi_{\text{seq}}$:
    * If $X_0 = 0$: $P_0$ receives $-\frac{1}{n}$, $j$ receives $\frac{1}{n(n-1)} + b$, and each bystander $i \notin \{0, j\}$ receives $\frac{1}{n(n-1)} - \frac{b}{n-2}$.
    * If $X_0 = 1$: $j$ receives $-\frac{1}{n}$, $P_0$ receives $\frac{1}{n(n-1)} + \delta$, and each bystander $i \notin \{0, j\}$ receives $\frac{1}{n(n-1)} - \frac{\delta}{n-2}$.

Let $\beta_{\text{sim}}^*$ be the infimum of bluffing probabilities $\beta \in [0, 1]$ over all symmetric Bayesian Nash equilibria of $\Pi_{\text{sim}}$ (where all bystanders share a common strategy $q : \{0, 1\} \to [0, 1]$), and let $\beta_{\text{seq}}^*$ be the infimum of $\beta \in [0, 1]$ over all Perfect Bayesian Equilibria of $\Pi_{\text{seq}}$ (where bystander $j$ chooses $q_j : \{0, 1\} \to [0, 1]$ given that bystanders $1, \dots, j-1$ passed).

**Question 2.** Does sequential priority always weakly improve deterrence over symmetric simultaneous challenging—that is, does $\beta_{\text{seq}}^* \le \beta_{\text{sim}}^*$ hold for all valid parameters $(n, D, k, \delta, b)$?

### Resolution (Disproved — Strict Regime Reversal)

**Answer: No.** Formalized over any linearly ordered field $R$ (including $\mathbb{Q}$ and $\mathbb{R}$) in [`Games/Coup/ProtocolReversal.lean`](https://github.com/aviadr1/game-theory-lean/blob/8b026ae5a967432afb000c164877f14df3310dfa/Games/Coup/ProtocolReversal.lean) (`high_delta_sim_beats_seq`, `low_delta_seq_beats_sim`, `protocol_deterrence_reversal`):

* **High-stakes counterexample (`δ = 21/145` at `(n, D, k, b) = (3, 15, 3, 0)`):** A symmetric simultaneous BNE exists at $q(0)=0, q(1)=\frac{3}{4}$ with $\beta_{\mathrm{sim}} = \frac{23173}{114816} \approx 0.2018$, whereas *every* sequential PBE satisfies $\beta \ge \frac{1011}{4576} \approx 0.2209 > \beta_{\mathrm{sim}}$. Thus $\beta_{\mathrm{sim}}^* < \beta_{\mathrm{seq}}^*$.
* **Low-stakes reversal (`δ = 51/1303` at `(n, D, k, b) = (3, 15, 3, 0)`):** A sequential PBE exists at $q_1 \equiv 0, q_2(0)=0, q_2(1)=\frac{51}{104}$ with $\beta_{\mathrm{seq}} = \frac{2453}{8736} \approx 0.2808$, whereas *every* symmetric simultaneous BNE satisfies $\beta \ge \frac{84603}{291200} \approx 0.2905 > \beta_{\mathrm{seq}}$. Thus $\beta_{\mathrm{seq}}^* < \beta_{\mathrm{sim}}^*$.

---

## 4. Problem 3 (Proved in Lean 4): Voluntary Early-Attack Avoidance in Finite-Cap $n$-Player Coin-and-Coup Games

**ID:** `n-player-coin-coup-early-attack-avoidance` *(proved affirmatively; Left to Solve PR `#194763` withdrawn)*

### Background and Motivation

Classical $n$-player elimination games (truels and static $n$-uels; see e.g. `arXiv:2409.01681`) assume players have no resource accumulation and must fire on their turn. In dynamic resource-and-elimination games such as *Coup* ($\kappa = 7$, $C_{\max} = 10$), launching a costly unrewarded attack creates a positive externality for all $n - 2$ bystanders while depleting the attacker's coins. The mandatory attack cap $C_{\max}$ prevents infinite hoarding, but raises a fundamental structural question: is waiting until forced at $C_{\max}$ always sustainable in equilibrium while $n \ge 3$ players remain?

### Formal Statement

Let $n \ge 3$, $\kappa \ge 1$, and $C_{\max} > \kappa$ be integers. Define the finite deterministic turn-based $n$-player game $\mathcal{E}(n, \kappa, C_{\max})$:

* A state $(A, c, i)$ consists of a nonempty set of alive players $A \subseteq \operatorname{Fin} n$, a coin vector $c : \operatorname{Fin} n \to \operatorname{Fin}(C_{\max} + 1)$, and an active player $i \in A$.
* States with $|A| = 1$ are terminal: the unique survivor receives payoff $1$ and all eliminated players receive $0$.
* At any non-terminal state $(A, c, i)$ ($|A| \ge 2$), the legal moves for player $i$ are:
  1. `income`, legal iff $c(i) < C_{\max}$: replaces $c(i)$ with $c(i) + 1$ and advances turn to the next element of $A$ in cyclic order modulo $n$.
  2. `coup j` for $j \in A \setminus \{i\}$, legal iff $c(i) \ge \kappa$: replaces $c(i)$ with $c(i) - \kappa$, removes $j$ from $A$, and advances turn to the next element of $A \setminus \{j\}$ after $i$ in cyclic order modulo $n$.

Because every `coup` strictly reduces $|A|$ and at most $n C_{\max}$ consecutive `income` moves can occur between `coup` moves, $\mathcal{E}(n, \kappa, C_{\max})$ is a finite acyclic game. A **Markov strategy profile** $\sigma$ assigns to each non-terminal state $(A, c, i)$ a probability distribution over legal moves; $\sigma$ is a **Markov Perfect Equilibrium (MPE)** if at every non-terminal state, every move in the support of $\sigma(A, c, i)$ maximizes player $i$'s expected terminal payoff given $\sigma$ at successor states.

Call an MPE $\sigma$ **hoard-until-forced** if at every state $(A, c, i)$ reachable with positive probability under $\sigma$ from the initial state $(\operatorname{Fin} n, \mathbf{0}, 0)$ satisfying $|A| \ge 3$ and $c(i) < C_{\max}$, player $i$ plays `income` with probability $1$.

**Question 3.** For every $n \ge 3$, $\kappa \ge 1$, and $C_{\max} > \kappa$, does $\mathcal{E}(n, \kappa, C_{\max})$ admit a hoard-until-forced Markov Perfect Equilibrium?

### Resolution (Proved — Pure Hoard-Until-Forced SPE Always Exists)

**Answer: Yes** (in fact, a **pure** hoard-until-forced subgame-perfect equilibrium always exists). Formalized in [`Games/Coup/CoinCoup.lean`](https://github.com/aviadr1/game-theory-lean/blob/6b1374c1e4c2fe18e6a4ec4194371070d70499bb/Games/Coup/CoinCoup.lean) (`not_onlyWin_of_turnInvariant`, `hoard_until_forced_pure_spe_exists`):

* **Punishability Lemma (`not_onlyWin_of_turnInvariant`):** Whenever a state $s$ with $|s| \ge 2$ satisfies the turn-order coin invariant for player $p$ (every player ahead of $p$ in cyclic order has at least $c(p)$ coins, every player behind $p$ has at least $c(p) + 1$ coins, and at least one opponent precedes $p$ or has $\ge c(p) + 1$ coins), $p$ cannot win in every pure SPE ($W(s) \neq \{p\}$); hence there exists a pure SPE from $s$ in which $p$ loses.
* **Global Hoarding Invariant (`hoardSpeWin_of_inv`):** Along any hoard-until-forced trajectory from $(0, \dots, 0)$, every voluntary early coup by an active player $a$ drops $a$ to the back of the turn order with $c(a) - \kappa \le c(q)$ for every surviving opponent $q$, satisfying the Punishability Lemma and deterring every early coup.

---

## 5. Open Problem 4: Existence of the Limit Value under Dobrushin-Contracting Endogenous Type Resampling

**ID:** `endogenous-resampling-uniform-value`

### Background and Motivation

In zero-sum repeated games with incomplete information on both sides and *exogenous, independent* Markovian private types, Gensbittel and Renault (2015, `arXiv:1210.7221`) proved that the discounted value $v_\gamma$ converges as $\gamma \to 1^-$, and Ziliotto (2024, `arXiv:2106.09405`) established the limit value for absorbing games with two-sided incomplete information. By contrast, in general zero-sum stochastic games with incomplete information and action-controlled transitions, the limit value $\lim_{\gamma \to 1^-} v_\gamma$ need not exist (Ziliotto, 2016; Vigeral, 2013). More recently, Chatterjee, Lurie, Saona, and Ziliotto (2025/2026; `arXiv:2405.12583`, `arXiv:2602.06480`) proved existence and approximability of the uniform value under ergodic and generalized Doeblin conditions for blind and hidden stochastic games with symmetric/public observations (where both players share a common posterior belief).

In **Deck-Resampling Stochastic Games**—modeling card swaps with a hidden court deck in *Coup* (*Ambassador* exchanges, challenge redraws) as well as cybersecurity moving-target defense—players endogenously trigger correlated resampling of private types while retaining **two-sided private observations** over a general (possibly non-ergodic) public state space $S$. When every action induces a strict Dobrushin contraction on the hidden-type kernel, old private information decays exponentially fast. Does this contraction suffice to guarantee existence of the limit value?

### Formal Statement

Let $S, \Theta_1, \Theta_2, A_1, A_2$ be finite nonempty sets, and set $\Theta = \Theta_1 \times \Theta_2$. A finite two-player zero-sum stochastic game with endogenous type resampling consists of:
* a stage payoff function $r : S \times \Theta \times A_1 \times A_2 \to [-1, 1]$,
* a public-state transition kernel $T : S \times A_1 \times A_2 \to \Delta(S)$,
* an action-controlled hidden-type resampling kernel $K : S \times A_1 \times A_2 \times \Theta \to \Delta(\Theta)$.

At each stage $t \in \mathbb{N}$, players observe the public history $(s_0, a_0, \dots, s_{t-1}, a_{t-1}, s_t)$ together with their own private-type history $(\theta_{i,0}, \dots, \theta_{i,t})$, and simultaneously choose actions $a_{1,t} \in A_1$, $a_{2,t} \in A_2$. For each discount factor $\gamma \in (0, 1)$, initial public state $s \in S$, and initial prior $\beta \in \Delta(\Theta)$, let

$$v_\gamma(s, \beta) = \sup_{\sigma_1} \inf_{\sigma_2} (1 - \gamma)\, \mathbb{E}_{s,\beta,\sigma_1,\sigma_2}\!\left[\sum_{t=0}^\infty \gamma^t r(s_t, \theta_t, a_{1,t}, a_{2,t})\right]$$

be the $\gamma$-discounted minimax value over behavioral strategies $(\sigma_1, \sigma_2)$.

Assume the **uniform Dobrushin contraction condition**: there exists $\rho \in [0, 1)$ such that for all $s \in S$, $(a_1, a_2) \in A_1 \times A_2$, and all $\theta, \theta' \in \Theta$,

$$\frac{1}{2} \sum_{\tilde\theta \in \Theta} \bigl|K(s, a_1, a_2, \theta)(\tilde\theta) - K(s, a_1, a_2, \theta')(\tilde\theta)\bigr| \le \rho.$$

**Open Question 4.** Under this uniform Dobrushin contraction condition, must the limit $\lim_{\gamma \to 1^-} v_\gamma(s, \beta)$ exist for every finite game $(S, \Theta_1, \Theta_2, A_1, A_2, r, T, K)$ and every $(s, \beta) \in S \times \Delta(\Theta)$?

---

## 6. Problem 5 (Proved in Lean 4): Wealth Monotonicity of Guaranteed Subgame-Perfect Wins in $n$-Player Coin-Coup

**ID:** `coin-coup-guaranteed-spe-coin-monotonicity` *(proved affirmatively; Left to Solve PR `#194961` withdrawn)*

### Background and Motivation

In two-player deterministic resource-and-elimination games (such as 1v1 Coin-Coup), an extra coin can never hurt its holder. In multiplayer ($n \ge 3$) elimination games with a mandatory attack cap $C_{\max}$, however, **wealth liability** is pervasive: an extra coin can push a player into the mandatory Coup threshold one turn earlier, forcing them to attack first, deplete their coins, and be eliminated by the surviving rival.

In the deterministic $n$-player Coin-Coup game $\mathcal{E}(n, \kappa, C_{\max})$ defined in Section 4, exact backward induction for standard 3-player parameters ($n = 3, \kappa = 7, C_{\max} = 10$) reveals a striking asymmetry across equilibrium refinements:
* **Best-case pure SPE payoffs violate monotonicity** (196 violations across $11^3 \times 3$ transitions): for example, from coin state $(0, 0, 3)$ (player $0$ to move), player $2$ wins in some pure SPE, whereas adding one coin to player $2$ yields $(0, 0, 4)$, where player $2$ loses in *every* pure SPE.
* **Canonical uniform-tie-breaking symmetric SPE payoffs violate monotonicity** (303 violations, with drops up to $1/2$): from $(6, 6, 6)$, player $1$ has win probability $1/2$, whereas from $(6, 7, 6)$ player $1$'s win probability collapses to $0$.
* **Worst-case (guaranteed) pure SPE wins are strictly monotone** across all $n \ge 2$ and $1 \le \kappa \le C_{\max}$.

### Formal Statement

Let $n \ge 3$ and $1 \le \kappa \le C_{\max}$ be integers, and consider the finite acyclic perfect-information game $\mathcal{E}(n, \kappa, C_{\max})$ of Section 4 (allowing $\kappa = C_{\max}$ as well as $\kappa < C_{\max}$). For any state $s = (A, c, i)$ with $i \in A$, let $W(s) \subseteq A$ denote the set of terminal winners achievable in **pure subgame-perfect equilibria** of the subgame rooted at $s$:
* If $|A| = 1$, then $W(s) = A$.
* If $|A| \ge 2$, then $w \in W(s)$ iff there exists a legal move $m_0$ at $s$ with $w \in W(\mathrm{step}(s, m_0))$ such that for every legal move $m'$ at $s$, there exists $w' \in W(\mathrm{step}(s, m'))$ satisfying $(w' = i \implies w = i)$.

Say that player $p \in A$ has a **guaranteed pure-SPE win** at $s$ if $W(s) = \{p\}$ (equivalently, every pure SPE from $s$ terminates with $p$ as the sole survivor). For any $p \in A$ with $c(p) < C_{\max}$, let $s + e_p$ denote the identical state except that player $p$'s coin count is increased from $c(p)$ to $c(p) + 1$.

**Question 5.** For every $n \ge 3$, every $1 \le \kappa \le C_{\max}$, every state $s = (A, c, i)$ with $|A| \ge 3$, and every player $p \in A$ with $c(p) < C_{\max}$, does
$$W(s) = \{p\} \implies W(s + e_p) = \{p\}$$
always hold?

### Resolution (Proved — Universal Guaranteed-SPE Wealth Monotonicity)

**Answer: Yes.** Formalized for all $1 \le \kappa \le C_{\max}$ and all valid states in [`Games/Coup/CoinCoup.lean`](https://github.com/aviadr1/game-theory-lean/blob/6b1374c1e4c2fe18e6a4ec4194371070d70499bb/Games/Coup/CoinCoup.lean) (`guaranteed_spe_opponent_antimonotone`, `guaranteed_spe_coin_monotone`):

* First, **opponent coin anti-monotonicity** (`guaranteed_spe_opponent_antimonotone`): for any opponent $q \neq p$, removing one coin from $q$ preserves $W(s) = \{p\}$ (proved by well-founded induction on $(|s|, \sum_j (C_{\max} - c_j))$).
* Second, **self coin monotonicity** (`guaranteed_spe_coin_monotone`): at any non-terminal state with $W(s) = \{p\}$, every active opponent $a \neq p$ must satisfy $c(a) < \kappa$ (otherwise $a$ could legally eliminate $p$, destroying $W(s) = \{p\}$). When $p$ is active and $c(p) = C_{\max} - 1$ wins via `income`, unrolling one full round of forced opponent `income` moves brings the turn back to $p$ with $c(p) = C_{\max}$ and every opponent at $c(q) + 1$; applying `guaranteed_spe_opponent_antimonotone` once per opponent cancels the $+1$ coins and yields $W(s + e_p) = \{p\}$.

---

## 7. Open Problem 6: Characterization of Universal Third-Party Suppression of Truthful Challenging

**ID:** `third-party-retaliation-suppression-characterization`

### Background and Motivation

In multiplayer decentralized verification games with subsequent elimination rounds, catching a dishonest claimant does not merely remove a rival—it shrinks the survivor pool and can activate the checker's own follow-up attack power, making the checker the primary threat to uninvolved bystanders. Anticipating third-party retaliation by a beneficiary of the elimination, a checker who knows **with certainty** ($p = 1$) that a claim is a bluff may strictly prefer to pass.

When all $n - 2$ bystanders move sequentially and both the bystanders and the checker choose targets strategically in pure subgame-perfect equilibrium, two competing forces interact:
1. **Endogenous deterrence of bystanders** (for small $n$ or low bystander cost $c_r$, attacking the checker can leave a smaller subgame in which a later bystander eliminates the intervenor).
2. **Two-for-one provocation chains** (after the checker passes, an early bystander can attack the claimant to trigger the checker's follow-up threat so that a later bystander eliminates the checker for free).

Exact critical-interval backward induction for $n \in \{4, 5, 6, 7\}$ reveals an unexpected structural boundary at $k = n - 3$ (where the checker leaves exactly one bystander alive after a challenge):
* For $n = 4$: universal suppression exists for $k = 2$, and is **impossible** for $k = 1 = n - 3$.
* For $n = 5$: universal suppression exists for all $k \in \{1, 2, 3\}$ (with $k = 2$ succeeding via a cooperative cascade regime with $c_r > \frac{1}{n-2}$).
* For $n = 6$: universal suppression exists for $k \in \{1, 2, 4\}$, and is **impossible** for $k = 3 = n - 3$.
* For $n = 7$: universal suppression exists for $k \in \{1, 2, 3, 5\}$, and is **impossible** for $k = 4 = n - 3$.

### Formal Statement

Let $n \ge 4$, let $1 \le k \le n - 2$ be an integer, and let $c, c_r > 0$ be real numbers. Consider the finite three-stage perfect-information game $\mathcal{R}(n, k, c, c_r)$ among players $\{0, 1, \dots, n - 1\}$ (claimant $P_0$, designated checker $P_1$, and bystanders $P_2, \dots, P_{n-1}$):

1. **Stage 1 (Certain-bluff challenge):** $P_1$ observes a known false claim by $P_0$ and chooses either `Challenge` (removing $P_0$, leaving active set $A_1 = \{1, \dots, n - 1\}$) or `Pass` (leaving $A_1 = \{0, 1, \dots, n - 1\}$).
2. **Stage 2 (Sequential third-party intervention):** For $i = 2, 3, \dots, n - 1$ in order, if $i$ is still in the active set $A$, player $i$ chooses either `Pass` (cost $0$, active set unchanged) or `Attack t` for any $t \in A \setminus \{i\}$ (cost $c_r$ paid by $i$, removing $t$ from $A$).
3. **Stage 3 (Checker's follow-up attacks):** If $1 \in A$, player $1$ chooses an integer $j \in \{0, 1, \dots, \min(k, |A| - 1)\}$ and a subset $T \subseteq A \setminus \{1\}$ of size $j$ to remove at cost $j c$ paid by $P_1$, leaving final survivor set $A_{\mathrm{fin}} = A \setminus T$. If $1 \notin A$, then $A_{\mathrm{fin}} = A$.
4. **Payoffs:** Each survivor $i \in A_{\mathrm{fin}}$ receives equal prize share $\frac{1}{|A_{\mathrm{fin}}|}$ minus any attack costs paid by $i$; each eliminated player $i \notin A_{\mathrm{fin}}$ receives $0$ minus any attack costs paid by $i$.

Let $\mathrm{SPE}_1(\mathrm{Pass})$ and $\mathrm{SPE}_1(\mathrm{Challenge})$ denote the sets of payoffs to player $1$ across all pure subgame-perfect equilibria of the Stage-2-and-3 subgames following `Pass` and `Challenge`, respectively. Say that $(n, k)$ admits **universal pure-SPE challenge suppression** if there exist $c, c_r > 0$ such that
$$\forall u \in \mathrm{SPE}_1(\mathrm{Pass}),\ \forall v \in \mathrm{SPE}_1(\mathrm{Challenge}),\quad u > v.$$

**Open Question 6.** For every integer $n \ge 6$ and every $k \in \{1, \dots, n - 2\}$, does $(n, k)$ admit universal pure-SPE challenge suppression if and only if $k \ne n - 3$?

**Answer: no.** The rule holds for $n = 6, 7$ and fails at $(n, k) = (8, 3)$, a counterexample first reported by drdedge in a review of proposal 194964 (22 December 2026). The exact rule, proved in Lean for every $n \ge 5$ and $1 \le k \le n - 2$, is: suppression exists if and only if $k \le 2$, or $k = n - 2$, or $k = 3$ and $n$ is odd. See [`docs/research/EliminationSuppression`](../research/EliminationSuppression/README.md).

---

## References

1. J. Borcea, P. Brändén, and T. M. Liggett, *Negative dependence and the geometry of polynomials*, J. Amer. Math. Soc. 22 (2009), 521–567. `https://arxiv.org/abs/0707.2340`
2. J. Hermon and J. Salez, *Modified log-Sobolev inequalities for strong-Rayleigh measures*, 2019. `https://arxiv.org/abs/1902.02775`
3. *Extremal negative dependence and the strongly Rayleigh property*, 2025. `https://arxiv.org/abs/2504.17679`
4. L. Carminati, B. H. Zhang, G. Farina, N. Gatti, and T. Sandholm, *Hidden-Role Games: Equilibrium Concepts and Computation*, 2023/2026. `https://arxiv.org/abs/2308.16017`
5. *It Takes Two: A Peer-Prediction Solution for Blockchain Verifier's Dilemma*, 2024. `https://arxiv.org/abs/2406.01794`
6. *Hollow Victory: How Malicious Proposers Exploit Validator Incentives in Optimistic Rollup Dispute Games*, 2025. `https://arxiv.org/abs/2504.05094`
7. *Static Nuel Games with Terminal Payoff*, 2024. `https://arxiv.org/abs/2409.01681`
8. F. Gensbittel and J. Renault, *The value of Markov chain games with lack of information on both sides*, Math. Oper. Res. 40 (2015), 820–841. `https://arxiv.org/abs/1210.7221`
9. Y. Ouyang, H. Tavafoghi, and D. Teneketzis, *Dynamic Games with Asymmetric Information: Common Information Based Perfect Bayesian Equilibria and Sequential Decomposition*, 2015. `https://arxiv.org/abs/1510.07001`
10. B. Ziliotto, *Absorbing games with incomplete information on both sides*, 2024. `https://arxiv.org/abs/2106.09405`
11. K. Chatterjee, A. Lurie, R. Saona, and B. Ziliotto, *Ergodic blind stochastic games*, 2024/2025. `https://arxiv.org/abs/2405.12583`
12. K. Chatterjee, A. Lurie, R. Saona, and B. Ziliotto, *Approximating the value of ergodic hidden stochastic games*, 2026. `https://arxiv.org/abs/2602.06480`
13. C. Huynh, *CoupVisor: Strategy Optimization by Round and Challenge Decision Support*, 2026. `https://arxiv.org/abs/2608.15868`
14. J. Keane, S. Keyser, and J. Kedziora, *Strategy Masking: A Method for Guardrails in Value-based Reinforcement Learning Agents*, 2025. `https://arxiv.org/abs/2501.05501`
