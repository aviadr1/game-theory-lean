# Bounded Rationality, Limited Information, and Strategic Repertoires: An Economic Research Program

This note extracts the general economic and mathematical research program behind [ThreeSeatHistory.md](ThreeSeatHistory.md) and [ResearchProgram.md](ResearchProgram.md). Stripping away the card-game vocabulary of Coup reveals a cluster of sharp open problems about **bounded cognitive capacity, imperfect memory, strategic opacity, correlated outside options, and relational trade** — the exact frictions that govern everyday human economic activity: purchasing, brand adherence, trading, importing, supply-chain contracting, and long-term transactional relationships.

**What can you learn about a counterparty from a history they helped choose?** In one Coup deal the claimant prepares roles, chooses when to Tax, and decides how to deliver a true claim. In procurement a supplier prepares for specifications, chooses which orders to bid for, and may withhold an inspection record. In both cases yesterday’s observation matters only through what it implies for today’s decision and its outside option. Sections 1–5 develop the game-theoretic questions. Section 6 connects them to verification costs, contract identification and experiments on purchasing and trading. [Joint roadmap](#6-joint-roadmap-from-a-coup-deal-to-a-market-relationship) · [Market benchmarks, proofs and experimental designs](MarketRelationships.md)

---

## 1. Method: Generating Frontier Open Problems from Concrete Games

*(For the standalone methodological note, see [Methodology.md](Methodology.md).)*

The research workflow behind this directory (and the companion [IntervalUrns](../IntervalUrns/EXTENSIONS_AND_CONJECTURES.md) program) follows a five-stage loop designed to turn concrete human intuition into machine-checked mathematics and frontier economic conjectures:

1. **Start from a concrete, human-scale game.** Pick a familiar hidden-information game (here, *Coup*) whose rules are compact enough to analyze exactly, yet rich enough to mirror real-world economic and trust conundrums: deciding whether to trust a supplier's claim, whether to switch away from a familiar brand, how many parallel counterparties to maintain, and how to read a competitor's pass or hesitation.
2. **Interrogate states, strategies, and realistic human limitations.** Rather than assuming unbounded Bayesian omniscience, explicitly model the cognitive and informational limits that shape real decision-making:
   - bounded capacity to reason and sustain parallel contingency plans or options (repertoire size $k$),
   - imperfect memory of past transactions, trust histories, and ledgers ($K$-period or finite-state memory, or correlation neglect),
   - inability to deceive or overextend without execution leakage (load-dependent friction $b_k(\lambda)$),
   - imperfect yet real tell/audit detection that is itself *gameable* because reliable actors can deliberately adjust their transparency or delivery inside an attainable set $[\ell, h]$.
3. **Formulate game-level conjectures, model in Lean, and run computational assessments.** Translate strategic questions about specific reachable states into exact formulas, Lean 4 certificates (eliminating silent algebraic, conditioning, or edge-case slips), and exact-rational simulations across parameter regimes to find sharp phase transitions, decision reversals, and counterexamples before attempting general theorems.
4. **Strip the tabletop skin and connect to frontier mathematics and economic theory.** Identify the invariant mathematical objects underneath the game example — mixture-variance likelihood wedges, controlled-channel garblings, negatively associated finite pools, finite-state automata, Berk–Nash misspecification — and map them directly onto established literatures and genuinely open gaps.
5. **Solve open problems, bridge domains, and pose the next wave of conjectures.** Prove general theorems (and sharp impossibility/counterexample boundaries) in Lean 4 that transfer across domains — for instance, unifying negative-association urn theory with sequential observational learning, or generalizing binary tell algebra into a multi-signal controlled-channel Blackwell theory — and use each proved boundary to formulate sharper new open problems.

---

## 2. Economic Anatomy of the Three-Seat Rehearsal Model

Read through an economic lens, [ThreeSeatHistory.md](ThreeSeatHistory.md) and [ResearchProgram.md](ResearchProgram.md) isolate four structural mechanisms that appear throughout real markets:

| Tabletop mechanism in `CommittedCoup` | Real-world economic analogue | Core mathematical object |
|---|---|---|
| **Private rehearsal repertoire ($k$ stories, load $b_k(\lambda)$)** | Brand consideration sets, supplier portfolios, multi-market importing, managerial span of control: broader coverage gives option value but leaks execution friction across *all* transactions. | Endogenous action-set choice with cross-action monitoring externality. |
| **Fixed private load across two Taxes (`m²` vs. `m² + Var(b)`)** | Repeated purchasing / relational trade with a persistent counterparty vs. anonymous spot trade or correlation-neglecting buyers who treat each transaction as a fresh independent draw. | Positive exchangeability of repeated signals from a persistent hidden mixture (`persistence_margin`). |
| **Third-seat cancellation (`deciding_worlds`: $w_{SS} > w_{DD}$) & clockwise pass** | Correlated outside options under scarce supply (switching away from a suspect supplier lands you with a rival drawn from the same constrained pool) and sequential public due diligence / buyer pass cascades. | Joint posterior over negatively correlated counterparties + observational updating from passes (`bluff_survives_both`). |
| **Controlled truthful delivery ($a \in [\ell, h]$) & channel comparison** | Strategic opacity, obfuscated pricing, voluntary compliance noise, or deliberate conservatism by reliable firms to prevent screening. | Joint strategy-and-garbling comparison of partially sender-controlled experiments (`TellComparison.lean`). |

---

## 3. Literature Map and Open Gaps

The four mechanisms above sit directly at the intersection of five active literatures in microeconomic theory and decision theory — each with a concrete unresolved gap:

1. **Bounded memory and optimal information coarsening.**
   - *Prior work:* Hellman & Cover (1970, *Ann. Math. Stat.*), Piccione & Rubinstein (1997, *GEB*), Wilson (2014, *Rev. Econ. Stud.*, "Bounded Memory and Biases in Information Processing"), Liu & Skrzypacz (2014, *JET*), Ekmekci (2011, *JET*), Monte (2007), and Pei (2024, *JPE*, "Reputation Effects under Short Memories").
   - *Open gap:* Hellman–Cover and Wilson optimize finite-state memory against an **exogenous** signal stream; short-memory reputation models (Pei, Liu–Skrzypacz) use exogenous type/action costs rather than an opponent who **endogenously chooses** a persistent hidden load/repertoire to exploit the observer's memory bound.
2. **Correlation neglect and misspecified equilibrium learning.**
   - *Prior work:* Esponda & Pouzo (2016, *Econometrica*, Berk–Nash equilibrium), Enke & Zimmermann (2019, *QJE*, correlation neglect), Frick, Iijima & Ishii (*Econometrica*, fragility of social learning under misspecification).
   - *Open gap:* Quantifying the **equilibrium** exploitation of a buyer who treats persistent-load signals as fresh i.i.d. draws (extending fixed-policy comparisons like `fresh_load_comparison` to full strategic best responses).
3. **Brand adherence, consideration sets, and relational loyalty.**
   - *Prior work:* Caplin, Dean & Leahy (2019, *JPE*, rational inattention & optimal consideration sets), Board (2011, *Econometrica*, "Relational Contracts and the Value of Loyalty"), Halac (2012, *AER*), Malcomson (2016, *Econometrica*), Li & Matouschek (2013), and Macchiavello & Morjaria (2015, *AER*, relational trade in global value chains / imports).
   - *Open gap:* Relational contracting with **persistent private information** remains largely open in multi-party settings, and rarely models **cross-option cognitive/operational load spillover** ($b_k(\lambda)$) as a microfoundation for narrow brand adherence and insider supplier loyalty even without exogenous switching costs.
4. **Dynamic and strategic Blackwell comparison of experiments.**
   - *Prior work:* Blackwell (1951, 1953), Greenshtein (1996, sequential experiments), Gossner (2000), Lehrer, Rosenberg & Shmaya (2010), de Oliveira (2018), Pawlick, Colbert & Zhu (2018, leaky deception), and Kartik (2009, lying costs).
   - *Open gap:* Classical Blackwell dominance fails in dynamic/strategic games; there is no clean necessary-and-sufficient characterization of when one **partially sender-controlled** monitoring technology $(\mathcal{T}_1, \mathcal{F}_1)$ dominates another across dynamic games (generalizing Result 2 of [ResearchProgram.md](ResearchProgram.md)).
5. **Observational learning under finite-pool scarcity (negative dependence).**
   - *Prior work:* Banerjee (1992), Bikhchandani, Hirshleifer & Welch (1992), Smith & Sørensen (2000), and Harel, Mossel, Strack & Tamuz (2021).
   - *Open gap:* Classical herding assumes conditionally independent private signals about a common state. In scarce-supply markets, imports, credit syndication, and Coup, observers hold **negatively associated private inventories** drawn without replacement — directly bridging this directory with the negative-association framework in [IntervalUrns](../IntervalUrns/EXTENSIONS_AND_CONJECTURES.md).

---

## 4. Five-Pillar Research Program: Bold Conjectures and Open Problems

[ThreeSeatHistory.md](ThreeSeatHistory.md) establishes exact fixed-policy examples inside Coup. The five pillars below lift its mechanisms into **general economic conjectures** designed for computational exploration and Lean 4 formalization.

### Pillar 1: The Persistence–Variance Dichotomy (Specialization vs. Barbell Mixing)

For a persistent hidden defect rate $B \sim \mu$ with mean $m = \mathbb{E}[B]$ and variance $\sigma^2 = \operatorname{Var}(B)$, two conditionally independent transactions yield
$$
\mathbb{P}(1,1) = m^2 + \sigma^2, \qquad \mathbb{P}(0,0) = (1-m)^2 + \sigma^2, \qquad \mathbb{P}(0,1) + \mathbb{P}(1,0) = 2\bigl(m(1-m) - \sigma^2\bigr).
$$
Against a truthful baseline $a < m$, increasing load variance $\sigma^2$ raises **both** tails: double-defect streaks $(1,1)$ and double-clean streaks $(0,0)$. Consequently, counterparty memory ($K \ge 2$) does not push markets uniformly in one direction — it induces a **screening-regime dichotomy**:
- **Tolerance / relational-trade regime ("stick unless twice burned"):** Load dispersion $\sigma^2 > 0$ hurts the seller by triggering rejection on $(1,1)$, pushing equilibrium toward **pure, narrow specialization** (brand/repertoire purity).
- **Zero-tolerance / strict-qualification regime ("approve only if twice clean", e.g., import customs, credit underwriting):** Load dispersion $\sigma^2 > 0$ helps the seller by boosting $(0,0)$ passage, rewarding **barbell / heterogeneous capacity mixing**.

Proved so far (Lean-checked): the exact two-signal law, the persistence shifts and the tolerance/strict sign flip for any finite prior, and the extension to every streak length with strict spread monotonicity. See [PersistenceVariance.md](PersistenceVariance.md) and [ProgramProgress.md](ProgramProgress.md), which also records the status of Pillars 2 to 5. The full conjectures below remain open.

> **Conjecture 1A (Exact Convex-Order Characterization of Persistent-Load Dominance).**
> For $t \ge 2$ conditionally i.i.d. binary signals from a persistent hidden load $B \sim \mu$ against a constant baseline $a$, characterize the exact partial order $\mu \preceq_t \mu'$ for sender preference across (i) tolerance-threshold receivers, (ii) zero-tolerance receivers, and (iii) all zero-sum receivers. In particular, at fixed mean $m \ne a$, mean-preserving spreads ($\mu \le_{\text{cx}} \mu'$) are *never* uniformly Blackwell-ordered for $t \ge 2$, whereas at $a = m$ larger convex order is strictly more Blackwell-informative.

> **Conjecture 1B (Equilibrium Purity vs. Mixing under Memory).**
> In a 2-period sender–receiver screening game with endogenous repertoire choice $k \in \{1, \dots, K\}$, turning on receiver memory ($K_{\text{mem}} = 1 \to 2$) strictly eliminates mixed-load equilibria in the tolerance regime (enforcing pure specialization) while strictly expanding mixed-load equilibria in the strict-qualification regime.

---

### Pillar 2: The Controlled-Channel Blackwell Theorem (Strategic Opacity)

Result 2 of [ResearchProgram.md](ResearchProgram.md) and [TellComparison.lean](TellComparison.lean) show that for binary tells with sender-controlled truthful rates $a \in [\ell, h]$, no delivery-preserving garbling maps technology 2 to technology 1, yet an affine garbling coupled with truthful re-targeting ($a \mapsto G(a)$) guarantees weak value dominance whenever $h \le b_1 \le b_2$.

> **Conjecture 2A (Exact Iff Controlled-Channel Blackwell Theorem).**
> Let a controlled monitoring technology $(\Sigma, \mathcal{T}, f)$ consist of a finite signal alphabet $\Sigma$, a nonempty compact convex set of attainable truthful distributions $\mathcal{T} \subseteq \Delta(\Sigma)$, and a defective/bluffing distribution $f \in \Delta(\Sigma)$. Then $(\Sigma_1, \mathcal{T}_1, f_1)$ weakly dominates $(\Sigma_2, \mathcal{T}_2, f_2)$ for the sender across **every** finite dynamic zero-sum game with perfect recall and public signals **if and only if** for every $\tau \in \mathcal{T}_2$ there exists a Markov kernel (garbling) $G_\tau : \Sigma_2 \to \Delta(\Sigma_1)$ such that
> $$
> G_\tau(f_2) = f_1 \qquad \text{and} \qquad G_\tau(\tau) \in \mathcal{T}_1.
> $$
>
> *Correction.* An earlier version asked for one kernel $G$ with $G(\mathcal{T}_2) \subseteq \mathcal{T}_1$. That version is false: [ProgramProgress.md](ProgramProgress.md) gives an exact binary counterexample, checked in `ControlledChannel.lean`. The "if" direction of the per-law version is proved for one-shot decisions (`secures_pointwise`). The "only if" is also proved for one-shot decisions when $\mathcal{T}_1$ is compact and convex (`one_shot_iff` in `ControlledChannelConverse.lean`), so one-shot 2A is an exact iff in this form. The dynamic extension remains open.

> **Conjecture 2B (Non-Zero-Sum Reversal — Strategic Opacity Hurts Joint Trade Surplus).**
> In non-zero-sum bilateral trade / relational contracting with positive gains from trade, expanding the reliable seller's strategic opacity set $\mathcal{T}$ can strictly *lower* equilibrium surplus for both parties (a commitment failure), whereas committing to a narrower transparent delivery set strictly expands trade volume.

---

### Pillar 3: Scarcity-Driven Fraud Deterrence vs. Observational Pass Cascades

[ThreeSeatHistory.md](ThreeSeatHistory.md) highlights two opposing forces in multi-buyer auditing under scarcity:
1. **Negative-association deterrence (`bluff_survives_both`):** Because private inventories come from a finite pool without replacement, $42/143 < (15/26)^2$. Under fixed monotone audit thresholds, negative association (as formalized in [IntervalUrns/Extensions.lean](../IntervalUrns/Extensions.lean)) makes joint non-detection **strictly sub-multiplicative** across observers.
2. **Sequential pass cascades (`second_observer_policy`):** When observers act sequentially and observe public passes, each pass reveals low private inventory by the passer, shifting later observers' beliefs toward truthfulness and raising their challenge thresholds.

> **Conjecture 3A (Simultaneous vs. Sequential Auditing Under Scarcity).**
> Let $n$ observers hold negatively associated private inventories drawn without replacement from a finite pool $(N, m)$ and decide whether to audit a claim with signal likelihood ratio $f/t$.
> 1. **NA Sub-Multiplicativity:** Under simultaneous (sealed) auditing with arbitrary monotone threshold rules, $\mathbb{P}(\text{all pass} \mid \text{fraud}) \le \prod_{i=1}^n \mathbb{P}(\text{observer } i \text{ passes} \mid \text{fraud})$.
> 2. **Sequential Cascade Reversal:** Characterize the exact threshold region in $(N, m, n, f/t)$ where sequential public auditing induces a **strictly higher** fraud survival probability than simultaneous auditing, and characterize the onset of a **pass cascade** (after $k^*$ public passes, all remaining buyers pass regardless of private inventory).
>
> *Status of part 2.* Exact searches find no case where sequential auditing helps the claim less in hypergeometric and Pólya urns, but an exchangeable law of three players' counts reverses it (sequential survival 0, simultaneous 2/3), so a dependence hypothesis beyond exchangeability is needed. Negative association is not the driver: positively dependent Pólya draws also favour the fraudster, and log-concavity of the count law is neither necessary nor sufficient. See [ProgramProgress.md](ProgramProgress.md).

> **Conjecture 3B (Correlated Outside-Option Inertia).**
> Generalizing `deciding_worlds` ($w_{SS} > w_{DD}$) to an $n$-supplier market with negatively associated quality/inventory: prove that stronger negative dependence across suppliers strictly raises the buyer's optimal switching threshold $\theta^*$ (posterior defect probability needed to abandon an incumbent) above the independent-supplier benchmark — generating rational **brand/supplier inertia** even when the incumbent is believed more likely defective than not.
>
> *Status.* In the smallest two-supplier instance the threshold exceeds the independent benchmark only when the incumbent's prior defect probability exceeds the threshold, and is below it otherwise ([ProgramProgress.md](ProgramProgress.md), `threshold_shift`). The unconditional "strictly raises" needs a hypothesis on the prior, or a different benchmark.

---

### Pillar 4: Adversarial Finite-Memory Inference and the Equilibrium Price of Correlation Neglect

[ThreeSeatHistory.md](ThreeSeatHistory.md) computes a fixed-policy value of memory (`9/3200`) and a fixed-policy fresh-load reversal (`fresh_load_comparison`). Making both the counterparty's repertoire and the observer's memory rule endogenous connects directly to Hellman–Cover (1970), Wilson (2014), Esponda–Pouzo (2016), and Pei (2024):

> **Conjecture 4A (Strategic Hellman–Cover for 2-State Loyalty Automata).**
> Consider a finite-horizon ($T \ge 3$) repeated buyer–seller auditing game in which the buyer is restricted to an $S$-state memory automaton (with $S = 2$ corresponding to `"Trust"` / `"Suspicious"`) and the seller endogenously chooses a persistent hidden repertoire/load $k$ and truthful delivery $a \in [\ell, h]$. Determine the exact minimax Value of Memory $V(S) - V(1)$ and prove when extremal **randomization** in the 2-state transition rule is strictly required against a strategic sender.

> **Conjecture 4B (Equilibrium Price of Correlation Neglect).**
> Compare the equilibrium payoff of a fully Bayesian buyer against a **Fresh-Load (Correlation-Neglecting) Berk–Nash** buyer who fits a memoryless i.i.d. model to a persistent-load seller. Conjecture: in equilibrium, the seller endogenously amplifies repertoire dispersion $\operatorname{Var}(b)$ specifically to exploit fresh-load misspecification, making the equilibrium Price of Correlation Neglect strictly larger than the fixed-policy loss.

---

### Pillar 5: Endogenous Brand Adherence and Non-Monotone Repertoire Phase Transitions

Problems 2 and 3 of [ResearchProgram.md](ResearchProgram.md) ask whether optimal repertoire size in Coup is monotone in the cognitive decay parameter $\lambda$ (single-crossing) or can exhibit non-monotone reversals. In economics, this is the fundamental comparative statics question of **specialization and brand adherence under coordination friction**:

> **Conjecture 5A (Non-Monotonicity vs. Single-Crossing in Strategic Repertoire Choice).**
> Construct a minimal 2-period strategic trade/auditing game (solvable in closed form and certifiable in Lean 4) showing that equilibrium repertoire size $k^*(\lambda)$ can be **non-monotone in $\lambda$** (broad $\to$ narrow $\to$ broad) due to opponent best-response shifts — and prove a sharp structural sufficient condition (e.g., $\mathrm{TP}_2$ / supermodular monitoring) under which single-crossing holds and yields a unique **Brand-Collapse Threshold $\lambda_c$** with $k^*(\lambda) = 1$ for all $\lambda > \lambda_c$.

> **Conjecture 5B (Cognitive-Spillover Loyalty Wedge Without Switching Costs).**
> In a repeated multi-supplier procurement game with **zero** exogenous switching costs and **zero** contractual hold-up, introduce cross-supplier operational load spillover $b_k(\lambda)$. Prove that when $\lambda$ exceeds an explicit threshold, buyers rationally maintain a strict **insider–outsider loyalty wedge** — excluding objectively cheaper outside suppliers to prevent load spillover from degrading reliability with their incumbent.

---

## 5. Concrete Execution Roadmap

To keep every step verifiable and avoid getting bogged down in full 18-turn Coup game-tree explosion before the theory is sharp:

1. **Milestone 1 (Pillars 1 & 2 — General Information-Economics Theorems in Lean 4):**
   - Formalize the 2-period Persistence–Variance Dichotomy (Conjecture 1A/1B) and prove the multi-signal Controlled-Channel Blackwell Iff Theorem (Conjecture 2A) unconditionally in Lean 4.
2. **Milestone 2 (Pillar 3 — Unifying `CommittedCoup` and `IntervalUrns`):**
   - Prove the general NA Sub-Multiplicativity bound for simultaneous auditing directly from `IntervalUrns`, run exact-rational sweeps over $(N, m, n, f/t)$ to locate exact sequential pass-cascade reversals, and formalize the sharp Simultaneous-vs-Sequential Auditing Theorem (Conjecture 3A).
3. **Milestone 3 (Pillars 4 & 5 — Minimal Canonical Trade Game):**
   - Define a compact, canonical 2–3 period Repeated Trade & Auditing Game capturing persistent hidden load, strategic opacity, and bounded memory; solve its equilibria exactly (Bayesian, 2-state automaton, and fresh-load Berk–Nash); and certify the Price of Correlation Neglect (Conjecture 4B), randomized 2-state loyalty necessity (Conjecture 4A), and non-monotonicity / Brand-Collapse Threshold (Conjecture 5A/5B) in Lean 4.

## 6. Joint roadmap from a Coup deal to a market relationship

Follow one relationship from preparation through choice, observation and the next decision. At entry, separate physical capability $\theta$ (which card or specification the agent actually has) from the repertoire $M$ they privately prepare after seeing it. At each opportunity record which claims or offers were available, which the agent chose, what evidence was produced, who could see or withhold it, and which outside option the observer faced. This gives three different meanings to a blank in the ledger: no opportunity arose, an opportunity was declined, or evidence was produced and withheld. A protocol may make these look identical to a buyer. The analyst needs to specify which distinctions an experiment or a change in record keeping can recover.

| Existing pillar | Shared mechanism | Question that uses both programs |
| --- | --- | --- |
| 1. Persistence and variance | A fixed repertoire links performances by the same counterparty. Separate marginal success rates lose that link. | When do repeat claims or quotes identify whether the same supplier can meet two obligations together? Market Conjecture C asks for the sign of the value of the bundled contract. |
| 2. Controlled channels | Choosing how to deliver a true claim and choosing which noisy reports to release both change what reaches the observer. | Which comparisons of signal quality survive costly withholding? Market Conjecture A starts at the critical cost for two symmetric noisy signals. |
| 3. Scarcity and public passes | Two observers can have correlated evidence and different incentives to act on it. Passing can change the next observer’s belief. | Can two private record holders with the same evidence and reward budget as a central buyer achieve its allocation? Market Conjecture B asks for the disclosure incentive needed to close a gap. |
| 4. Bounded memory and correlation neglect | A buyer can forget a signal that existed, count related signals as independent, or never see a withheld signal. Each changes the value of keeping a longer history. | How much of the observed loss disappears when the buyer gets the full released ledger, and how much more disappears when retention is mandatory? Recompute the supplier’s best response under each policy. |
| 5. Repertoire choice and loyalty | Practicing an additional role, supplier specification or comparison procedure may change performance on one already practiced. | Does a purchasing advantage follow a familiar brand when its comparison procedure moves to a rival? Compare that result with the model’s predictions for the choice of a second imagined hand. |

### First theory target: the value of linking two records

In the three-seat opening, the observers’ hands come from one deck. Multiplying their marginal pass probabilities gives the wrong probability that a Tax survives. In the perfect-record market benchmark, the withholding-cost cutoff depends on $q(x)$, the probability of producing evidence that resolves the buyer’s choice at exposure $x$. These results meet in a simple calculation. Suppose a complete record requires two fields, each available with marginal probability $x$, the gain from a mistaken response is $h(x)=x$, and only a complete record reveals the regime. [Three-seat calculation](ThreeSeatHistory.md#with-all-six-cards-still-hidden) · [Withholding-cost proof](MarketRelationships.md#a-benchmark-with-a-sharp-price-of-concealment)

| How the fields arrive | Joint availability $q(x)$ | Cutoff $\sup_{0<x\le1}x/(2q(x))$ |
| --- | ---: | ---: |
| Both come from the same event | $x$ | $1/2$ |
| They arrive independently | $x^2$ | Infinite when arbitrarily small exposures are feasible |

The number of fields and their individual frequencies are identical. Their joint availability determines whether a finite withholding price can bound the supplier’s total net rent. This comparison follows from the **perfect public record** benchmark. It gives a control case for the **open** decentralized problem, where each holder decides whether to disclose. Start with two exposure sizes and two binary reports. Solve the central buyer’s problem, then give the two record holders separate disclosure decisions. Keep raw joint evidence, types, allocations and total reward budget fixed. Check every on-path disclosure incentive and measure allocation loss per transaction. An example in which an indifferent holder can sustain an inefficient outcome would still leave open whether *every* equilibrium is inefficient. In parallel, the one-buyer noisy benchmark isolates the critical-cost question without the coordination problem. [Market Conjectures A and B](MarketRelationships.md#three-papers-worth-attempting)

### Identification target: the decision on an untried bundle

Two separate success rates of one half are compatible with half the suppliers meeting both specifications, or every supplier meeting exactly one. A buyer with a break-even success probability of one quarter should award the bundle in the first case and decline it in the second. The hard case begins when the buyer already has a long history linked by seller, including quotes and refusals. Derive bounds on bundle surplus from those histories allowing the seller to choose what to bid for. Then add paired, randomly assigned validation tasks on the same prepared supplier. Report whether the interval crosses zero before and after validation. If existing bids already determine the sign, the proposed extra inspection has no decision value. In Coup the corresponding question is which counterfactual role claims a single repertoire could sustain, conditional on the real hand and seat. [Market Conjecture C and identification benchmarks](MarketRelationships.md#three-papers-worth-attempting)

### Behavioral target: distinguish preparation from selection

Begin with one hidden deal, record the real cards, and assign rehearsal breadth before play. Compare performance on randomly prompted roles with the roles players volunteer. Vary access to notes and measure per-role practice. This distinguishes a change in delivery on the *same* claim from a change in which claims ever enter the record. Test whether an observer can exploit the difference to improve a decision on held-out deals.

For purchases, transfer a practiced comparison procedure to an unfamiliar brand while holding prices, product quality and experience using the product fixed. For trading, vary whether two recommendations come from one prepared analyst or two independent analysts, and whether the trader can see that linkage. Elicit beliefs before the order. For imports, use invitations, rejected bids and paired qualification tasks alongside completed shipments. If rehearsal affects voluntary choices but leaves randomly prompted performance unchanged, retain the selection result and reconsider the proposed cognitive spillover. [Designs, competing explanations and prior evidence](MarketRelationships.md#where-to-take-the-theory-outside-the-game)

**Order of work.** Reproduce the three-seat reversal and public-record cutoffs first. Use them to check the critical-cost and decentralized models, with a proof or a counterexample as the deliverable. Pilot the paired validation and brand/procedure experiment before interpreting field transactions. The Coup arithmetic has Lean certificates; the market benchmarks have written proofs. Equilibrium repertoire rankings, the private-record cutoff, identification under strategic bidding, and the behavioral effects remain research targets.
