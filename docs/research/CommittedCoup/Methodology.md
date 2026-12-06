# Method: From Concrete Games to Frontier Open Problems

This note documents the research methodology used across `docs/research/CommittedCoup/` (and the companion [IntervalUrns](../IntervalUrns/EXTENSIONS_AND_CONJECTURES.md) program) to derive economic models, identify genuinely non-trivial conjectures, and connect tabletop play to frontier mathematics and economic theory.

Instead of beginning with an abstract axiomatic framework and searching for examples, the workflow starts from **a concrete human game** and systematically climbs from play intuition to machine-checked theorems and cross-domain open problems.

---

## The Five-Stage Loop

### 1. Start from a concrete game that is easy to think about in human terms
Choose a compact, familiar game (here, *Coup*) whose core mechanics directly mirror everyday economic and trust conundrums — deciding whether to trust a claim, whether to stick with a familiar brand or supplier, how many parallel options to juggle, when to audit, and how to read a competitor's decision to pass. Because the rules are concrete and small enough to reason about by hand, human intuition ("taste") stays sharp: it is immediately obvious which scenarios feel surprising, fragile, or economically meaningful rather than algebraically contrived.

### 2. Interrogate game states and strategies while modeling real human limitations
Ask concrete strategic questions about reachable game states (*Should you challenge a second nervous Tax? When is it worth rehearsing a second imaginary hand? What does another seat's pass reveal?*) while explicitly encoding the bounded-rationality frictions that dominate real human economic activity:
- **Limited cognitive and operational capacity:** people and firms cannot sustain unbounded parallel stories, suppliers, or contingency plans without degrading execution across all of them (repertoire size $k$ and spillover load $b_k(\lambda)$).
- **Limited memory of trust histories and ledgers:** decision-makers often retain only short windows, coarse summaries, or misspecified "fresh-draw" models instead of full Bayesian transaction ledgers.
- **Imperfect deception:** people cannot lie or overextend cleanly at zero cost — hidden load leaks into observable friction.
- **Imperfect and gameable tell detection:** observers *can* extract signal from behavioral or operational tells, yet detection is noisy and reliable actors can strategically adjust or jam their own delivery inside an attainable range ($a \in [\ell, h]$).

### 3. Formulate game conjectures, model in Lean, and run computational assessments
Turn the strategic questions from Stage 2 into crisp quantitative statements:
- **Exact Lean 4 modeling:** formalize the state definitions, likelihoods, payoffs, and core inequalities in Lean 4 (e.g., [CaptainTell.lean](CaptainTell.lean), [TellComparison.lean](TellComparison.lean), [WeightedTell.lean](WeightedTell.lean), [ThreeSeatHistory.lean](ThreeSeatHistory.lean)) so the kernel catches silent conditioning mistakes, edge cases, or hidden assumptions.
- **Simulations and exact assessments:** run exact-rational enumerations, parameter sweeps, and counterfactual stress tests (such as comparing fixed-load vs. fresh-load updating, perturbing posteriors, or sweeping cognitive-decay parameters $\lambda$) to locate phase transitions, verify robustness, and filter out false or trivial guesses before investing in full general proofs.

### 4. Connect to frontier mathematics and open problems
Once a clean mechanism survives Stage 3, strip away the card-game skin to isolate the invariant mathematical structure underneath — for example:
- mixture-variance likelihood wedges ($m^2$ vs. $m^2 + \operatorname{Var}(b)$) $\longrightarrow$ bounded memory, correlation neglect, and Berk–Nash equilibrium,
- controlled delivery intervals with affine garblings $\longrightarrow$ dynamic/strategic Blackwell comparison of partially sender-controlled experiments,
- finite-deck without-replacement scarcity across competing seats $\longrightarrow$ negative association, total positivity, and observational learning under negative dependence,
- repertoire load spillovers $\longrightarrow$ consideration sets, relational loyalty, and endogenous specialization.

Map those exact structures against the published literature to distinguish what is already known from where genuine open gaps live (detailed in [BoundedRationalityProgram.md](BoundedRationalityProgram.md)).

### 5. Solve open problems, bridge domains, and generate new conjectures
Attack the open problems uncovered in Stage 4 with the same rigor — proving general theorems and sharp counterexamples unconditionally in Lean 4, and actively bridging previously separate research threads (such as combining `IntervalUrns` negative-association inequalities with `CommittedCoup` sequential pass cascades). Each solved theorem or sharp counterexample narrows the boundary of what is true and immediately generates the next, sharper wave of conjectures and open problems.
