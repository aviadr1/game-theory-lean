# Research dossier: what this repository proved, conjectured and connected to open problems

*Compiled 2026-12-10, from `main` at `d55d8a2` (#238), plus the Left to Solve submissions made on 2026-12-10.*

This document collects the repository's research in one place. It is source material for a later article about AI-assisted mathematics: whether people with access to AI tools can develop intuition, pose conjectures and do research-level mathematics. It aims to be complete and to cite its sources, and it is not polished prose. Every claim points to a file, a Lean declaration, a pull request or a published reference. Where a claim could not be verified, it says so.

**Contents**

1. [Overview and headline facts](#overview-and-headline-facts)
2. [Threads for the article, with evidence](#threads-for-the-article-with-evidence)
3. [Part 1. The papers and the Left to Solve proposals](#part-1-the-papers-and-the-left-to-solve-proposals)
4. [Part 2. Negative dependence beyond the papers](#part-2-negative-dependence-beyond-the-papers)
5. [Part 3. Game-theory research: Coup, bluffing, verification, elimination](#part-3-game-theory-research-coup-bluffing-verification-elimination)
6. [Part 4. The catalog, the verification infrastructure and the project history](#part-4-the-catalog-the-verification-infrastructure-and-the-project-history)

Parts 2–4 were compiled by reading every note, Lean file and catalog entry in their scope. Part 1 was written from the papers themselves. Each part ends with its own caveats and citation list. Statements were checked against the files. Lean results were not rebuilt locally; their status rests on the audit pipeline described in Part 2, §0 and Part 4(b).

## How to read the status labels

| Label | Meaning |
|---|---|
| **Lean, kernel-checked** | A Lean declaration with this statement exists in a library that `tools/mathlib/verify.py` or `scripts/verify-proofs.py` builds. The audit allows only the axioms `propext`, `Classical.choice` and `Quot.sound`, and replays every declaration in the Lean kernel. `sorry`, new axioms and `native_decide` are rejected. The label certifies the **Lean statement**. The prose around it can claim more, and the parts below list the places where it does. |
| **catalog-solved** | A catalog challenge whose frozen statement is proved by an audited file in `Solutions/` or `tools/mathlib/MathlibSolutions/`. |
| **paper proof only** | Argued in a manuscript or note, not formalized. |
| **computation evidence only** | Exact-rational enumeration or a numerical search, with the script named when one exists. |
| **conjecture (self-posed)** | Posed in this repository, usually by an AI system during the research, and not taken from a published question. |
| **conjecture (literature)** | Posed in print by other researchers; the source is cited. |
| **disproved** | Refuted by an explicit counterexample, which is usually certified in Lean. |

## Overview and headline facts

**Scale.**
- **Git history.** `main` has 425 commits from 2026-12-04 to 2026-12-09, from roughly 213 merged pull requests (Part 4(c)).
- **Contributors.** Commit authors are Aviad Rozenhek (under the name and the handle `aviadr1`) and OpenAI Codex. Co-author trailers name Claude Opus 5.5, Claude Sonnet 5.5, Claude Fable 5.2 and Codex. The research notes and catalog also credit Gemini ("Gemini 4 Neon") and Google Antigravity.
- **Catalog.** There are 133 challenges in 44 topics: 14 solved, 65 formalized (frozen statement, no proof yet) and 54 proposed (Part 4(a)). 81 of the 119 unsolved ones are research-level (tier ≥ 3 or literature status "open").
- **Negative-dependence research** (`docs/research/IntervalUrns`, `StronglyRayleighGoldman`, `DeterminantalCutoff`). About 125 catalogued results in 73 Lean files of about 85,000 lines. There are 18 Lean-certified counterexamples or barrier witnesses, and about 25 distinct conjectures and open questions, 3 of them from the literature (Part 2).
- **Game-theory research** (`docs/research/CommittedCoup`, `FaceUpCoup`, `docs/lefttosolve`, `Games/`). About 75 results citing about 115 Lean declarations, of which about 55 are kernel-checked, 3 of them disproofs. There are about 25 self-posed conjectures (Part 3).

**Main mathematical results.**
1. **A published open question answered.** Paper 1 shows that generalized threshold and interval urn measures are conditionally negatively associated. This answers Kahn and Neiman's Question 13 (2010), which they called the most interesting question their work left open and which Chan restated in 2025 as Question 7.1. The proof is checked in Lean: catalog `CompetingUrns/IntervalReportsCNA`, declaration `IntervalUrns.chan_interval_reports`.
2. **A published conjecture proved and extended.** Paper 2 proves Goldman's conjecture on conditional negative correlation for every number of conditioning sets and for every strongly Rayleigh measure, not only for determinantal processes. It deduces the van den Berg–Kesten inequality for increasing events generated by pairwise disjoint sets. Goldman had proved the cases $n=2,3$. The main results are checked in Lean.
3. **A new proof of a known theorem.** Paper 3, since absorbed into Paper 2, reproves Goldman's one-set theorem for determinantal measures by matrix identities, in Lean.
4. **Lean re-proofs of classical theorems** in negative dependence: Efron, Joag-Dev–Proschan, Feder–Mihail, Borcea–Brändén–Liggett homogenization, Walkup and others (Part 2, II.B). They are not new mathematics, but they are reusable verified infrastructure.
5. **Exact results about bluffing and elimination games** derived from Coup (Part 3). Among them, three of six self-posed Left to Solve proposals were settled in Lean by their own proposers within about a day.

**Status of the manuscripts.** All three papers are drafts. None is posted, refereed or published, and their title pages carry a "Lead Authors" placeholder. Each states its use of AI tools (quoted in Part 1).

## Threads for the article, with evidence

These threads organize the evidence the article can draw on. Each one points to the sections that hold the detail.

1. **From a popular game to a published open problem.** Work on the card game Coup asked whether public decisions not to challenge preserve stochastic monotonicity of the hidden role counts, which are truncations of a hypergeometric deal (Part 3; Left to Solve #194765). Abstracted, this became a question about competing urns observed through interval reports. That is exactly Kahn–Neiman's Question 13, which Paper 1 answers. The README of `docs/research/IntervalUrns` links the original proof notebook.
2. **AI literature search turning a side result into a contribution.** Paper 2 states that "the relation to the work of Goldman was found in a literature search made with such a tool". An internal result on strongly Rayleigh measures conditioned to meet sets turned out to settle Goldman's conjecture.
3. **Conjecture generation and adversarial self-audit.** The notes record many self-posed conjectures, each with an exact-arithmetic stress test, followed by a Lean proof or a Lean-certified counterexample (Part 2 §VI–VII; Part 3 §4, §6.3). The process also killed public proposals: three of six Left to Solve proposals were withdrawn after the proposers settled them (#194758 disproved; #194763 and #194961 proved).
4. **Calibration: learning what is actually open.**
   - In the negative-dependence notes, several "breakthroughs" turned out to be re-proofs of known results (Part 2 §VIII.2).
   - One problem that a literature agent reported as open is false as worded: Kahn–Neiman Question 16 (Part 1).
   - The later Left to Solve batch was restricted to researcher-posed problems, each checked against its source (Part 1).
5. **Failure modes that the verification exposed.** These matter for an honest article (Part 2 §VIII.3–9; Part 3 §6.3, §7; Part 4 caveats):
   - prose that claims more than the Lean statement proves;
   - notes left stale after later work closed their questions;
   - promotional vocabulary;
   - wrong citation titles;
   - numerical claims without committed scripts;
   - a catalog that lags the proofs.
6. **Infrastructure that lets non-specialists contribute safely.** The pieces are frozen statements, an axiom audit with kernel replay, agent protocols (`AGENTS.md`), certified solvers, and an open challenge catalog with credit and AI disclosure (Part 4(b), (d)).
7. **The human role.** One person directed several AI systems (Codex, Claude, Gemini/Antigravity) and chose the problems and the presentation. The kernel, not authority, decides correctness. Both papers end with "The exposition is written so that every step can be verified by a reader without reference to the formalization or to these tools."

# Part 1. The papers and the Left to Solve proposals

### The papers

The repository holds three manuscripts. All three are drafts and none has been posted to arXiv. Their title pages carry a "Lead Authors" placeholder and Aviad Rozenhek as author. Each paper has a `check_paper.py` that tests its numbered statements by exact computation on small cases. Each also has an appendix that maps every numbered statement to a Lean declaration, and a "Use of AI tools" paragraph.

#### Paper 1. Conditional negative association for generalized interval urn measures

[`docs/research/IntervalUrns/paper.tex`](research/IntervalUrns/paper.tex) · [PDF](research/IntervalUrns/paper.pdf) · [guide](research/IntervalUrns/README.md)

**Setting.** Drop $m$ balls independently into $n$ urns, each ball according to its own distribution, and let $B_j$ be the count in urn $j$. Fix, for each urn, a partition of $\{0,\dots,m\}$ into intervals, and report which interval contains $B_j$.

**Main results.**

| Paper | Statement | Status |
|---|---|---|
| Main theorem | The vector of interval reports is conditionally negatively associated (CNA). Threshold reports are a special case. This answers Kahn–Neiman's question on generalized threshold and interval urn measures ([KN12, Question 13](https://arxiv.org/abs/1001.0610), which they called the most interesting question their work left open), which Chan restated as Question 7.1 of [arXiv:2509.06273](https://arxiv.org/abs/2509.06273). | Lean, kernel-checked: `IntervalUrns.chan_interval_reports`; catalog `CompetingUrns/IntervalReportsCNA` (solved) |
| Tilted theorem | For a nonnegative ball-by-urn matrix $p$ and log-concave weights $w_j$ without internal zeros (PF₂ sequences) on the counts, the occupancy vector is NA. Nondecreasing images of it are CNA. | Lean; catalog `CompetingUrns/TiltedCountNA` (solved) |
| Prop. "Admissibility is necessary" (§8) | With three or more urns, no weight sequence outside the admissible class can be added. | paper; see its appendix for the Lean name |
| Reverse total positivity for two urns | Two-urn reverse total positivity ($\mathrm{RR}_2$) of the joint count table, from Kahn–Neiman's orientation inequality ([KN12, Lemma 8]). | Lean; catalog `CompetingUrns/OrientationComparison`, `FiniteOrder/*` |
| From two urns to all urns | Criterion "from two urns to all urns". Any class of weights closed under threshold restriction and satisfying the two-urn inequality is NA. The proof uses a Feder–Mihail pivot argument for blocks of threshold indicators. **This is the new step.** Kahn–Neiman needed identically distributed balls here. | Lean (`IntervalUrns.interval_report_CNA`) |
| Stochastic monotonicity | Stochastic monotonicity. Given $B_u=k$, the other urns' counts are stochastically decreasing in $k$. | Lean |
| Ultra-log-concavity of marginals | Ultra-log-concavity of each urn's marginal, via Lorentzian polynomials ([Brändén–Huh](https://arxiv.org/abs/1902.03719)). | Lean (`LorentzianULC.lean`) |
| Slots | The exchangeable slot indicators are CNA. This gives a second proof of the tilted theorem (a). | Lean (`IntervalUrns.interval_report_CNA_via_slots`) |
| Corollary "Rows and columns of contingency tables" (§8) | Any row (or column) of a weighted contingency table with fixed margins is NA, and its nondecreasing images are CNA. With unit weights each row is multivariate hypergeometric. | Lean (`ContingencyRowNA.fisher_yates_row_NA`, `fisher_yates_col_NA`, `fisher_yates_row_reports`) |

**Open problems stated in §9:**
1. Kahn–Neiman Question 17: does the normalized matching property hold under interval conditioning? Our proofs do not decide it.
2. Which external fields on the slots, when they distinguish slots of one urn and $w\not\equiv1$, preserve NA?
3. The analogue for sums over disjoint blocks of a homogeneous strongly Rayleigh measure. Three blocks with strictly positive coefficients are formalized (`BoldAdvances.realStable3_tilted_cna`). Four or more blocks are open.
4. Can the tilted theorem for nonidentical balls be derived from the classical theorems of Efron and Joag-Dev–Proschan? An explicit 3-ball example shows the law is not of the product form those theorems need.

**Relation to the game-theory work.** This paper grew out of the Coup research. In Coup, a public decision not to challenge a claim truncates a player's count of some role. The question of whether such truncations preserve stochastic monotonicity (self-posed; Left to Solve [#194765](https://github.com/lefttosolve2/open-math-agents/pull/194765)) led to the competing-urn interval question. The original proof notebook is at [open-math-agents@2f0fe07, `research/strongly-rayleigh-sequential-truncation-monotonicity/CompetingUrnIntervals.md`](https://github.com/aviadr1/open-math-agents/blob/2f0fe07e805215cea3c68dc234e79455337fbe61/research/strongly-rayleigh-sequential-truncation-monotonicity/CompetingUrnIntervals.md).

#### Paper 2. Goldman's conjecture on conditional negative correlation, for strongly Rayleigh measures

[`docs/research/StronglyRayleighGoldman/paper.tex`](research/StronglyRayleighGoldman/paper.tex) · [PDF](research/StronglyRayleighGoldman/paper.pdf) · [guide](research/StronglyRayleighGoldman/README.md)

**Setting.** $\phi$ is a random subset of $[N]$ with a strongly Rayleigh law ([Borcea–Brändén–Liggett](https://arxiv.org/abs/0707.2340)). Examples include determinantal processes, uniform spanning trees, product measures and exclusion processes. Sets $A,B,C_1,\dots,C_k$ are pairwise disjoint.

| Paper | Statement | Status |
|---|---|---|
| Main theorem (Thm 1.2) | $\Pr(A\subseteq\phi,\,B\subseteq\phi\mid\mathcal N)\le\Pr(A\subseteq\phi\mid\mathcal N)\Pr(B\subseteq\phi\mid\mathcal N)$, where $\mathcal N=\{C_i\not\subseteq\phi\ \forall i\}$. | Lean (main results) |
| Corollary 1.3 | **Goldman's conjecture** ([Goldman, J. Appl. Probab. 60 (2023), Conjecture 1](https://arxiv.org/abs/1905.03579)) holds for every $n$ and every determinantal process with Hermitian $0\le K\le I$, not only basic ones. Goldman had proved $n=2,3$ ([J. Theoret. Probab. 38 (2025)](https://arxiv.org/abs/2005.12824)); the case $n=3$ takes most of that paper. | Lean |
| Theorem 1.4 | Via Goldman's deduction, the van den Berg–Kesten (BK) inequality holds, for every strongly Rayleigh measure, for increasing events generated by pairwise disjoint sets. It also holds conditionally on further non-containment events. | Lean |
| Theorem 1.5 | A weighted version with weights $\alpha_i\in[0,1]$. This is what the induction proves. The induction runs on $k$ over real stable polynomials with coefficients of both signs, and the quantity it carries is the larger root of a quadratic. | Lean |
| Theorem 3.6 | Extension to the numbers of elements of $\phi$ in two disjoint sets, by symmetrization. | Lean |
| §5 "Three elements" | The third cumulant of three elements is bounded by their covariances, with equality for real symmetric determinantal measures. | Lean |
| §6 "The determinantal case" | Exact formulas in the determinantal case with one conditioning set. This is a new proof of Goldman's Theorem 1 by matrix identities, and it supersedes Paper 3. | Lean |

**Open problems stated:**
1. Do strongly Rayleigh measures, and in particular uniform spanning trees, have the full BK property for all increasing events? This is [Benjamini–Lyons–Peres–Schramm 2001, Conjecture 4.6](https://doi.org/10.1214/aop/1008956321) for spanning trees, and Lyons's question for determinantal processes. The smallest uncovered cases involve three generating sets, two of which intersect.
2. Is the law of $S\setminus\bigcup R_i$, given that $S$ meets every $R_i$, NA for every $k$? This is known for $k=1$, by a formal result in the repository.
3. (§6, "Several sets") A sum-of-squares or Gram-determinant identity for $k\ge2$ in the determinantal case. The case $B=0$, $d\ge3$ is formalized (`det_all_deg_two_cutoffs_sos_id`).
4. (§7, "Intervals and log-concave weights") Does the weighted inequality hold for arbitrary PF₂ weights $w_i(|T\cap R_i|)$? This includes interval conditioning, which is the urn form of Paper 1.
5. A closed formula for $m_{10}m_{01}-m_{00}m_{11}$ in general.

**How the connection to Goldman's work was found.** Per §"Use of AI tools", "the relation to the work of Goldman was found in a literature search made with such a tool". Paper 2's material has deliberately not been proposed on Left to Solve.

#### Paper 3 (superseded). Negative correlation in determinantal measures conditioned to meet a set

[`docs/research/DeterminantalCutoff/paper.tex`](research/DeterminantalCutoff/paper.tex). This is a short note. It reproves Goldman's Theorem 1 ([arXiv:2005.12824](https://arxiv.org/abs/2005.12824)) by matrix identities: second-order determinant expansion, an identity for $2\times2$ determinants, and the fact that inversion reverses the order of positive definite matrices. In this form the covariance is minus (a square plus a Gram determinant of $B^{-1}-A^{-1}$). The identity is in Lean. The note is now Section 6 of Paper 2.

#### How the papers describe AI use (verbatim, both papers)

> The proofs in this paper were found and formalized in Lean, and the text was drafted from the formal development, with substantial assistance from large language models (Google Gemini, Anthropic Claude and OpenAI Codex), working under the direction of Aviad Rozenhek. … The numbered statements were also tested by exact computation on small cases … The formal statements listed in Appendix A were checked by the Lean kernel. The exposition is written so that every step can be verified by a reader without reference to the formalization or to these tools.

### Left to Solve proposals (lefttosolve.com, repository `lefttosolve2/open-math-agents`)

Left to Solve is a community catalogue of open problems. A proposal is one JSON file with a statement, why it is open, and references. It merges after 3 approvals, 48 hours and no objection. All the PRs below were opened from the `aviadr1` fork and disclose AI assistance. Their state is as of 2026-12-10.

#### From Paper 1 and its literature (researcher-posed)

| PR | Problem | Posed by | Our status |
|---|---|---|---|
| [#246920](https://github.com/lefttosolve2/open-math-agents/pull/246920) | CNA of generalized threshold and interval urn measures | Kahn–Neiman 2010 (Q13); Chan 2025 (Q7.1) | **Solved by Paper 1**; disclosed in the proposal |
| [#246921](https://github.com/lefttosolve2/open-math-agents/pull/246921) | Normalized matching for competing urns under interval conditioning | Kahn–Neiman 2010 (Q17) | Open |
| [#247070](https://github.com/lefttosolve2/open-math-agents/pull/247070) | Conditional negative correlation implies CNA | Pemantle 2000; restated by Kahn–Neiman and Chan | Open |

Kahn–Neiman Question 16 was considered and not proposed. As worded it is false. Take two balls and four uniform urns, and condition on exactly one ball landing in urns $\{1,2\}$. Then $\Pr(\xi_{11},\xi_{24})=1/8\gt1/16$.

#### Literature problems near the Coup questions (researcher-posed)

Each carries a remark on the related, self-posed Coup question as a source of hypotheses.

| PR | Problem | Posed by |
|---|---|---|
| [#247275](https://github.com/lefttosolve2/open-math-agents/pull/247275) | Value of Renault's two-state hidden Markov chain game at $p=3/4$ | Hörner–Rosenberg–Solan–Vieille 2010; Bressaud–Quas 2017 |
| [#247276](https://github.com/lefttosolve2/open-math-agents/pull/247276) | Limit value of Markov chain games with correlated private chains on both sides | Gensbittel–Renault 2015, §7 |
| [#247277](https://github.com/lefttosolve2/open-math-agents/pull/247277) | Stochastic games with signals and an irreversible hidden component have a limit value | Ziliotto 2024, §1.3 |
| [#247280](https://github.com/lefttosolve2/open-math-agents/pull/247280) | Concentration of Lipschitz functions of NA binary variables | Mossel; Pemantle–Peres 2014, Conj. 1.2 |
| [#247281](https://github.com/lefttosolve2/open-math-agents/pull/247281) | Are Bernoulli products closed under external fields and log-concave rank rescaling NA? | Pemantle 2000, §III |
| [#247282](https://github.com/lefttosolve2/open-math-agents/pull/247282) | Negative regression ⇒ NA for binary variables | Dubhashi–Ranjan 1996; Garbe–Vondrák 2018 (status unknown); Su–Hu 2026 refute the non-binary form |
| [#247283](https://github.com/lefttosolve2/open-math-agents/pull/247283) | Asymptotic Mafia win probability with one Mafioso and one Detective | Brand 2026 |

Two candidates were not proposed:
- **Nowakowski's E22 (multiplayer misère Nim, the case of more heaps than players).** The Liu–Duan paper that states the open case could not be read.
- **A "value at 0.9" variant of Renault's game.** It could not be found in Renault's survey.

#### Self-posed Coup questions (from the note "Challenge-enforced lifts")

These came out of the Coup research, written with Gemini, and do not come from a researcher's published question.

| PR | Question | State |
|---|---|---|
| [#194765](https://github.com/lefttosolve2/open-math-agents/pull/194765) | Stochastic monotonicity of block-sum strongly Rayleigh measures under sequential threshold truncation | Open. Proved for competing-urn laws, which include hypergeometric deals, by Paper 1's machinery. Open in general. |
| [#194760](https://github.com/lefttosolve2/open-math-agents/pull/194760) | Limit value in zero-sum stochastic games with Dobrushin-contracting endogenous type resampling | Open |
| [#194964](https://github.com/lefttosolve2/open-math-agents/pull/194964) | Characterization of universal third-party suppression of truthful challenging in n-player elimination games | Open; exact computations for 4–7 players |
| [#194758](https://github.com/lefttosolve2/open-math-agents/pull/194758), [#194763](https://github.com/lefttosolve2/open-math-agents/pull/194763), [#194961](https://github.com/lefttosolve2/open-math-agents/pull/194961) | Simultaneous vs sequential deterrence; voluntary early-attack avoidance; wealth monotonicity in Coin-Coup | **Withdrawn by us.** A self-audit found a proof or a counterexample before review. |

# Part 2. Negative dependence beyond the papers

Knowledge dump compiled 2026-12-10 from a checkout of `main` at `d55d8a2` plus five commits that only add Left to Solve proposal files (local `d6036fc`); no Lean file differs from `main`.

**Scope.** Everything under `docs/research/IntervalUrns/` (47 `.md` notes incl. README, 73 `.lean` files ≈ 85,000 lines), `docs/research/StronglyRayleighGoldman/README.md`, `docs/research/DeterminantalCutoff/README.md`, and the Mathlib catalog entries `tools/mathlib/MathlibProblems|MathlibSolutions/{CompetingUrns,FiniteOrder}`. The two main papers — `docs/research/IntervalUrns/paper.tex` ("Conditional negative association for generalized interval urn measures") and `docs/research/StronglyRayleighGoldman/paper.tex` ("Goldman's conjecture on conditional negative correlation, for strongly Rayleigh measures") — are summarized separately; their main theorems are only pointed to here ("feeds paper main theorem").

**How this was compiled.** One coordinating agent read the README, `EXTENSIONS_AND_CONJECTURES.md`, `COUP_CONJECTURES.md`, `CROSS_REPO_CONNECTIONS.md`, `BOLD_ADVANCES.md` and the Mathlib entries and did the audit/citation checks; four sub-agents each read one cluster of notes in full and checked every cited Lean declaration by `grep` and by reading the key statements against the prose (Parts II–V). Items were not re-proved; "Lean, kernel-checked" is a statement about the audit pipeline (below), not about novelty or significance.

Cross-references: inside sections II–V of this Part 2, "other part"/"outside this part" means another Roman-numbered section of Part 2 (I = competing urns/Coup; II = real-stable machinery; III = SR group A; IV = SR group B; V = determinantal).

### 0. Verification status of the Lean code (applies to every "Lean, kernel-checked" below)

- `tools/mathlib/lakefile.toml` declares `[[lean_lib]] name = "research", srcDir = "../../docs"`, so every `docs/research/**/*.lean` is a module of that library (module names `research.IntervalUrns.<File>`).
- `tools/mathlib/verify.py` (read in full): enumerates `MathlibVerify`, all `MathlibProblems/**` and `MathlibSolutions/**` modules **and every `docs/research/**/*.lean`** ("Unscored manuscript companions use their docs-relative Lean module names"), runs `lake build` on all of them, then pipes `import`s of all of them plus `scripts/audit-proofs.lean` into `lake env lean --stdin`.
- `scripts/audit-proofs.lean`: for **every constant in every imported project module** it runs `collectAxioms` and rejects anything outside `[propext, Classical.choice, Quot.sound]` (so `sorryAx`, any custom `axiom`, and `native_decide`'s `Lean.ofReduceBool` would fail), and then re-checks all those declarations with `Environment.replay` against the external imports only (full kernel replay). **So yes: research-library declarations are covered by the axiom audit and kernel replay**, not only the catalog solutions. (The catalog-specific `#audit_solution` "proves exactly the frozen statement" check in `MathlibVerify.lean` applies only to the six Mathlib catalog entries.)
- CI: `.github/workflows/mathlib.yml` ("Optional Mathlib proofs") triggers on `docs/research/**/*.lean` and runs `python3 verify.py`. Last green run on `main`: run 48317408943 at commit `f2ad459` (2026-12-09, #236). `git diff --name-only f2ad459 d6036fc -- docs/research tools/mathlib scripts/audit-proofs.lean` lists only `.tex`, `.pdf`, `check_paper.py` changes — **no `.lean` file changed since the last green audit**. Two earlier main pushes in the same sprint had failing runs (see Methodology).
- Independent grep of all 73 files: the word `sorry` occurs exactly 10 times, **all inside docstrings** asserting "zero `sorry`" (`BoldAdvances.lean:25`, `CoupConjectures.lean:21`, `CrossRepoTheorems.lean:24`, `DetCommutingAllKIntervals.lean:17`, `EfronMultivariateNA.lean:7`, `LaminarAndConjectures.lean:21`, `RealStableMultiBlock.lean:23`, `StronglyRayleighDeg3AllN.lean:10`, `StronglyRayleighGeneral.lean:10`, `StronglyRayleighHomogenization.lean:17`); no `axiom` declarations, no `native_decide`, no `admit`, `implemented_by`, `@[extern]`, `unsafe`, `opaque`, or `debug.skipKernelTC`. `decide`/`decide +kernel` appear ~190 times (kernel-evaluated, allowed).
- I did not rebuild locally (would write build artifacts into the checkout); the status relies on the CI run plus the unchanged-files check.

**Status vocabulary used:** "Lean, kernel-checked" (+ refinements "finite instance", "conditional: assumes …"); "paper proof only"; "numerical/exact computation evidence only"; "conjecture (self-posed)"; "conjecture (from literature: …)"; "disproved (counterexample: …)"; "unverified".

**Recurring definitions** (all Lean): `Ordered q` := ∀ i ≤ j, q i·q(j+1) ≤ q(i+1)·q j (ratio-free log-concavity with interval support; `tools/mathlib/MathlibProblems/CompetingUrns/TiltedCountNA.lean`); `IsPF2Seq w` (nonnegative PF₂ / log-concave without internal zeros); `negCov μ f g` / `negCovCounts` (denominator-free covariance ≤ 0); `localTest I f` (monotone and depends only on coordinates in I); `RR2` (reverse-rule 2×2 minors M(i₁,j₁)M(i₂,j₂) ≤ M(i₁,j₂)M(i₂,j₁)); `IsStronglyRayleigh n μ` (`MobiusRayleighContraction.lean:70`; nonvanishing on (ℍ∪ℝ_{>0})ⁿ, excludes μ ≡ 0); `IsHomogeneousSR d μ` (`RealStablePolyaSchur.lean:1151`); `RealStable T` for symmetric tensors (`LorentzianULC.lean`, namespace `BrandenHuhULC`); `PF2RR2`, `IntervalRR2` (`IntervalRR2.lean`); `PF2TiltRR2 d n k` (`StronglyRayleighLadder.lean:259`). In all SR/determinantal files the theorems are **coefficient/sum inequalities**; the probabilistic reading (conditional DPP, spanning tree, SEP) is in prose/docstrings.

### Executive summary

- ~125 catalogued result entries (many bundle several declarations), in five clusters: (I) competing-urn extensions and Coup/cross-repo applications; (II) real-stable / Pólya–Schur / Rayleigh-matrix machinery, classical theorems re-formalized, contingency tables; (III–IV) strongly Rayleigh (SR) conditioning results, the "PF₂ ladder", Goldman-type cutoffs; (V) determinantal (PSD) matrix-identity results.
- Almost everything listed exists in Lean and passes the audit. The recurring risks are not unsound Lean but **prose-vs-Lean gaps** (headline claims broader than the Lean statement), **conditional theorems** (the hard step is a hypothesis), **re-proofs of classical results presented as breakthroughs**, and **stale notes** that call things open after later PRs closed them (or cite renamed declarations).
- Counterexamples: 18 Lean-certified explicit counterexamples/barrier witnesses (17 refutations + 1 general barrier theorem), plus ~10 numerical-only or prose-only refutations (consolidated in §VI).
- Conjectures/open questions: ~45 recorded entries (with overlaps) collapsing to ~25 distinct questions; only three are literature-posed (Goldman's conjecture; Chan's Question 7.1 / Kahn–Neiman; Pemantle's CNC⇒CNA question mentioned via Chan). Consolidated in §VII.
- Citations: only four arXiv IDs are cited in the notes (Chan 2509.06273; Goldman 2005.12824 and 1905.03579; Kahn–Neiman 1001.0610), all verified; **two wrong titles** were found (one in `goldman_bk_paper.tex`, self-flagged; one in `STRONGLY_RAYLEIGH_LOWER_CUTOFF.md`, not flagged).

## I. Competing-urn side results, Coup and cross-repo applications, Mathlib catalog entries

Source notes: `README.md`, `EXTENSIONS_AND_CONJECTURES.md`, `COUP_CONJECTURES.md`, `CROSS_REPO_CONNECTIONS.md`, `BOLD_ADVANCES.md` (all in `docs/research/IntervalUrns/`).

### 1. Competing-urn side results: extensions, corollaries, sharp boundaries

Source note: `docs/research/IntervalUrns/EXTENSIONS_AND_CONJECTURES.md`. Lean: `docs/research/IntervalUrns/Extensions.lean` (namespace `IntervalUrns.Extensions`) and `docs/research/IntervalUrns/LaminarAndConjectures.lean` (namespace `IntervalUrns.Conjectures`). All built on the merged `TiltedCountNA` / `IntervalReportsCNA` results (PRs #134–#136). Model throughout: m independent balls, ball u lands in urn j with probability p(u,j) (non-identical allowed), counts B_j, product weights w_j(B_j) that are nonnegative and `Ordered` (ratio-free log-concave with interval support). Original development credited to Antigravity in PR #138/#141 bodies.

#### 1.1 Chan's Question 7.1 as a specialization
- Statement (plain): unit occupancy weights in the interval-report theorem give exactly Chan's Question 7.1.
- Lean: `IntervalUrns.Extensions.chan_question_7_1` (`docs/research/IntervalUrns/Extensions.lean`).
- Status: Lean, kernel-checked. (This *is* the main-paper theorem specialization; listed only for orientation.)

#### 1.2 Exponential tilts / external fields on counts
- Statement (plain): multiplying the law by c_j^{B_j} (c_j ≥ 0) preserves interval-report CNA.
- Lean: `IntervalUrns.Extensions.cna_with_external_fields`.
- Status: Lean, kernel-checked.
- Literature link: note contrasts with Chan §7.4 (arXiv:2509.06273), whose external fields act on the binary occupancy report and fail; here the field acts on underlying counts.

#### 1.3 Soft Bayesian observations
- Statement (plain): conditioning on any product of `Ordered` likelihoods ℓ_j(B_j) preserves NA of (B_1..B_n).
- Lean: `IntervalUrns.Extensions.soft_observation_cna`.
- Status: Lean, kernel-checked (direct corollary of TiltedCountNA, since likelihoods are tilts).

#### 1.4 Binomial thinning
- Statement (plain): observing independent thinned counts Y_j ~ Bin(B_j, r_j) preserves NA of the counts.
- Lean: `IntervalUrns.Extensions.binomial_thinning_cna` (via `ordered_binomial_likelihood`).
- Status: Lean, kernel-checked.

#### 1.5 Antitone and mixed-sign covariance
- Statement (plain): two decreasing tests on disjoint urn sets have Cov ≤ 0; an increasing vs a decreasing test have Cov ≥ 0.
- Lean: `IntervalUrns.Extensions.tiltedCountNA_antitone`, `IntervalUrns.Extensions.tiltedCount_posCov_monotone_antitone`.
- Status: Lean, kernel-checked.

#### 1.6 Multi-block product bounds
- Statement (precise): Z^r Σ μ ∏_{t=0}^r f_t ≤ ∏_{t=0}^r Σ μ f_t for nonnegative monotone (or all antitone) local tests on pairwise disjoint urn blocks.
- Lean: `IntervalUrns.Extensions.multi_block_prod_le`, `IntervalUrns.Extensions.multi_block_antitone_prod_le`.
- Status: Lean, kernel-checked.

#### 1.7 Negative upper/lower orthant dependence (NUOD/NLOD)
- Lean: `IntervalUrns.Extensions.upper_orthant_le`, `IntervalUrns.Extensions.lower_orthant_le`.
- Status: Lean, kernel-checked.

#### 1.8 MGF sub-independence and two-sided Chernoff tails
- Statement (plain): E[e^{θΣB_j}] ≤ ∏ E[e^{θB_j}] for all real θ, giving upper and lower exponential tail bounds under any interval conditioning.
- Lean: `IntervalUrns.Extensions.mgf_sum_le_prod`, `chernoff_upper_tail`, `chernoff_lower_tail`.
- Status: Lean, kernel-checked. (Standard consequence of NA, cf. Dubhashi–Ranjan 1998; the note does not cite it.)

#### 1.9 Random / log-concave total ball count
- Statement (plain): balls may be dropped independently and the total N = ΣB_j weighted by any `Ordered` h(N) (e.g. N ∈ [L,U]); NA still holds, via one dummy urn.
- Lean: `IntervalUrns.Extensions.random_ball_count_cna` (uses `ordered_rev_trunc`).
- Status: Lean, kernel-checked.

#### 1.10 NA of block totals
- Statement (plain): aggregating urns along any partition π: Fin n → Fin r keeps the block totals NA.
- Lean: `IntervalUrns.Extensions.block_sum_na`.
- Status: Lean, kernel-checked. (Note: aggregation, not conditioning on block totals; see 1.15.)

#### 1.11 Clone-urn Poisson-ULC of a single urn's marginal (no Lorentzian polynomials)
- Statement (precise): k ↦ k!·P_w(B_v = k) is `Ordered` (Poisson ultra-log-concave), proved by cloning urn v and applying the Kahn–Neiman orientation bound.
- Lean: `IntervalUrns.Extensions.marginal_poiss_ulc`; corollary `marginal_interval_support` (contiguous support).
- Status: Lean, kernel-checked.
- Literature link: Kahn–Neiman Lemma 8 (arXiv:1001.0610).

#### 1.12 Exact-count regression monotonicity
- Statement (precise): for q ∉ I and increasing f, E[f(B_I) | B_q = k] is weakly decreasing in k.
- Lean: `IntervalUrns.Extensions.exact_count_regression_antitone`.
- Status: Lean, kernel-checked. (Proof: TiltedCountNA on 2-point intervals {k,k+1} chained by `marginal_interval_support`.)

#### 1.13 Monotone-likelihood-ratio (MLR) tilt comparison
- Statement (plain): replacing urn q's weight u by v with u ≼_lr v (u_j v_i ≤ u_i v_j for i ≤ j) weakly lowers means of increasing tests on other urns.
- Lean: `IntervalUrns.Extensions.mlr_tilt_regression_antitone`.
- Status: Lean, kernel-checked.

#### 1.14 Multi-urn MLR monotonicity ("Conjecture 6", positive part)
- Statement (plain): simultaneous MLR shifts on a set C of urns disjoint from I keep antitone regression, provided all intermediate weights stay nonnegative and `Ordered` (with positive mass along the path); special cases: simultaneous external-field increases, simultaneous upward interval shifts.
- Lean: `IntervalUrns.Conjectures.multi_urn_mlr_ordered_antitone`, `multi_urn_external_field_antitone`, `multi_urn_interval_shift_antitone` (`LaminarAndConjectures.lean`).
- Status: Lean, kernel-checked (conditional: intermediate weights must remain `Ordered`).

#### 1.15 Walkup's theorem (binomial convolution preserves log-concavity)
- Statement (precise): if u, v are `Ordered` then (u ⋆_bin v)_k = Σ_r C(k,r) u_r v_{k−r} is `Ordered`.
- Lean: `IntervalUrns.Conjectures.ordered_binom_conv`.
- Status: Lean, kernel-checked. Known theorem (Walkup 1976, cited by name only); Lean gives a first-principles proof via a telescoping Pascal identity.

#### 1.16 Exact finite-m ULC for i.i.d. balls ("Conjecture 1", i.i.d. case)
- Statement (precise): for identical balls (p(u,j) = p_j) and `Ordered` weights, k ↦ P_w(B_v = k)/C(m,k) is `Ordered`.
- Lean: `IntervalUrns.Conjectures.iid_exact_finite_m_ulc`.
- Status: Lean, kernel-checked (i.i.d. only; non-identical case open, see Conjecture 1' below).

#### 1.17 Universal "2-urn RR₂ ⇒ NA" meta-theorem
- Statement (plain): any family of nonnegative assignment laws closed under single-urn threshold pinning whose two-urn count tables (i,j) ↦ μ(B_u=i, B_v=j) are RR₂ (reverse-rule of order 2) for all u ≠ v is negatively associated.
- Lean: `IntervalUrns.Conjectures.count_NA_of_cross_urn_rr2`; count-law version `IntervalUrns.CoupConjectures.count_law_NA_of_rr2` (`CoupConjectures.lean`).
- Status: Lean, kernel-checked (conditional by design: RR₂ and closure are hypotheses). This is the workhorse bridge reused across later files (BoldAdvances, CrossRepoTheorems, SR notes).

#### 1.18 Laminar i.i.d. multinomial CNA ("Conjecture 2")
- Statement (plain): for identical balls and any arbitrary-depth laminar tree with nonnegative `Ordered` weights at leaves and internal nodes (in particular any laminar family of block-sum interval conditions Σ_{j∈S}B_j ∈ [a_S,b_S]), the counts are NA.
- Lean: `IntervalUrns.Conjectures.laminar_iid_multinomial_cna` (via `treeAssignSum_ordered`, `treeLeafKernel_tp2`, `laminar_cross_urn_rr2`).
- Status: Lean, kernel-checked. Novelty relative to literature not assessed in the notes.

#### 1.19 Poisson-log-concave laminar CNA ("Conjecture C2")
- Statement (plain): for i.i.d. balls, laminar CNA holds with leaf weights only required to satisfy `Ordered (k ↦ w_j(k)/k!)` (weaker than `Ordered w_j`); also: ordinary discrete convolution preserves `Ordered`.
- Lean: `IntervalUrns.CoupConjectures.laminar_poisson_lc_cna`, `IntervalUrns.CoupConjectures.ordered_conv` (`CoupConjectures.lean`).
- Status: Lean, kernel-checked. (`ordered_conv` = classical fact that convolution of log-concave sequences is log-concave, cf. Schoenberg/Karlin; reproved.)

#### 1.20 Exact converse: which single-urn weights preserve NA ("Conjecture C1")
- Statement (precise): for w ≥ 0, w is `Ordered` ⇔ tilting one urn of every (non-identical-ball) competing-urn law by w (other urns weight 1) preserves NA for all local tests.
- Lean: `IntervalUrns.CoupConjectures.ordered_iff_preserves_competing_urn_na`.
- Status: Lean, kernel-checked. Both obstructions (local log-convexity; internal support gap) realized by explicit 3-urn constructions.

### 2. Coup-motivated applications (`COUP_CONJECTURES.md`, `CoupConjectures.lean`, `CROSS_REPO_CONNECTIONS.md`, `CrossRepoTheorems.lean`, `BOLD_ADVANCES.md`, `BoldAdvances.lean`)

Bridge used throughout (paper-level observation in `COUP_CONJECTURES.md` §0): for a single role (or union of roles) in Coup's 15-card deck dealt into hands of size h_j, the role-count law is multivariate hypergeometric ∝ m!/(∏d_j!) ∏ (h_j)_{d_j}, i.e. i.i.d. competing urns with `Ordered` tilts (h_j)_k. Status of this identification: paper proof only (an elementary identity stated in the note; the Lean files encode it through `Nat.descFactorial`/`Nat.choose` weights rather than a separate theorem).

#### 2.1 Challenge–Reveal–Replace preserves CNA ("Conjecture B1, 1 round")
- Statement (plain): from any `Ordered`-tilted single-role Coup law, applying one Challenge–Reveal–Replace move T_{p↔d} (p ≠ d) then any product `Ordered` post-conditioning gives a negatively associated count law.
- Lean: `IntervalUrns.CoupConjectures.challenge_replace_cna`; ingredients `ordered_cr_sum`, `crKernel_rr2`, `crKernel_kp_tp2`, `crKernel_kd_tp2` (private `crKernel_factored`).
- Status: Lean, kernel-checked.

#### 2.2 Coup slow-play phase transition
- Statement (precise): on h = (2,1,1), m = 2, Alice's pass likelihood (1,ε,ε): Cov(D_Bob, D_Carol) ≤ 0 ⇔ ε ≥ 1/4.
- Lean: `IntervalUrns.CoupConjectures.coup_slow_play_phase_transition`; general sufficient condition `coup_laminar_slow_play_cna`, `coup_leaf_validPLC` (laminar CNA whenever k ↦ C(h_j,k)ℓ_j(k) is `Ordered`, even if ℓ_j is log-convex).
- Status: Lean, kernel-checked (phase transition is one concrete instance, exact in ε).

#### 2.3 Full-deck uniform Ambassador preserves CNA ("Conjecture B2 part 1, case h_d = r")
- Statement (plain): when the Ambassador draws the whole Court deck (h_d = r) and keeps cards uniformly (λ = 1), the post-move count law is NA under any product `Ordered` pre/post conditioning.
- Lean: `IntervalUrns.BoldAdvances.fullDeckAmbWeight_ordered`, `IntervalUrns.BoldAdvances.full_deck_uniform_ambassador_cna`.
- Status: Lean, kernel-checked.

#### 2.4 Exact Ambassador threshold λ_c = 1 ("Conjecture B2 part 2")
- Statement (precise): for the 2-card Ambassador kernel on the uniform prior the RR₂ minor equals (λ−1)²/(1+λ)², which is ≤ 0 iff λ = 1; and for every λ > 0, λ ≠ 1, some unconditioned 3-urn hypergeometric deal (h_0 = h_d = 1, h_1 = 2K, m = K+1) yields a strictly positive 2×2 minor W₁₀W₀₁ < W₀₀W₁₁ (positive covariance of the two binary counts) after one move.
- Lean: `IntervalUrns.BoldAdvances.ambassador_exact_threshold_one`, `IntervalUrns.BoldAdvances.ambassador_hypergeom_pos_cov_of_ne_one`.
- Status: Lean, kernel-checked. Caveat: the Lean statement is about the 2×2 weight table `amb2x2`; the note's reading as "Cov(D_0,D_d) > 0" relies on both counts being binary (h_0 = h_d = 1), which is stated in prose, not as a separate Lean lemma. This supersedes the earlier "λ_c open" framing in `COUP_CONJECTURES.md` (which still lists B2 as OPEN).

#### 2.5 Sequential public auditing dominates simultaneous auditing (CommittedCoup Conjecture 3A.2, information-only model)
- Statement (plain): in an `Ordered`-tilted competing-urn model where a claimant (urn 0) may be bluffing and n observers each pass iff their posterior bluff probability ≤ θ_k given a tell, the probability that a false claim survives all observers is weakly larger when observers act sequentially (conditioning on earlier passes) than simultaneously.
- Lean: `IntervalUrns.CrossRepoTheorems.sequential_auditing_dominates_simultaneous` (step lemma `public_pass_raises_truth_posterior`; definitions `passPred`, `seqWeight`).
- Status: Lean, kernel-checked, for the information-only model with `Ordered` tilts. Note: `docs/research/CommittedCoup/ProgramProgress.md` row 3 still describes 3A.2 as "Evidence" (exact sweeps, 0 reversals in 5343 settings) and records that in the *strategically coupled* model the inequality is not a theorem (equilibrium-selection reversals in ~1.3% of settings); the Lean theorem does not cover the coupled model.

#### 2.6 Sequential truncation monotonicity
- Statement (precise): E[f(B) | B_j ≤ τ_j ∀j∈S, B_q = c] is weakly decreasing in c.
- Lean: `IntervalUrns.CrossRepoTheorems.sequential_truncation_monotone`.
- Status: Lean, kernel-checked.

#### 2.7 Scarcity audit sub-multiplicativity
- Statement (plain): recovers sub-multiplicativity of joint non-detection (CommittedCoup `ScarcityAudit.lean`) from NLOD.
- Lean: `IntervalUrns.CrossRepoTheorems.scarcity_audit_from_interval_urns`.
- Status: Lean, kernel-checked.

#### 2.8 Downstream spillover of a tighter pass threshold
- Statement (plain): lowering Observer 1's pass threshold (τ_1 ≤ τ_1') raises Observer 2's truth posterior at every private count c.
- Lean: `IntervalUrns.CrossRepoTheorems.tighter_pass_threshold_raises_downstream_truth_posterior`; plus `elimination_cutoff_monotone` (r(r−1)/(n+r(r−1)) is monotone in r — an elementary real inequality from `docs/elimination-contests.md`).
- Status: Lean, kernel-checked.

#### 2.9 Degree-2 Lorentzian 3-urn CNA
- Statement (plain): for any 3-variable homogeneous quadratic Lorentzian Q, the count law (with `Ordered` tilts) is RR₂ and NA; key identity ½det H = d(ef−cd) − a(f²−4bc) − be² ≥ 0 forces cd ≤ ef.
- Lean: `IntervalUrns.CrossRepoTheorems.lorentzian_deg2_cross_minor`, `IntervalUrns.CrossRepoTheorems.lorentzian_deg2_cna`.
- Status: Lean, kernel-checked.

#### 2.10 Adjacent-count urn ℓ₁-influence = 1 and a Gershgorin bound
- Statement (precise): Ψ(u,k;v) = E[B_v|B_u=k+1] − E[B_v|B_u=k] ≤ 0 for v ≠ u, and Σ_{v≠u}|Ψ(u,k;v)| = 1; any real matrix with zero diagonal and row ℓ₁-sum ≤ 1 has real eigenvalues in [−1,1].
- Lean: `IntervalUrns.CrossRepoTheorems.urn_influence_nonpos`, `urn_l1_influence_eq_one`, `spectral_independence_of_l1_influence_le_one`.
- Status: Lean, kernel-checked. The note itself flags that this is **not** spectral independence in the Anari–Liu–Oveis Gharan sense; the "spectral_independence" in the Lean name is a misnomer for a generic Gershgorin lemma.

#### 2.11 3-block homogeneous real-stable / strongly Rayleigh interval-report CNA ("Conjecture 3'" for n = 3)
- Statement (plain): every 3-variable homogeneous real-stable polynomial with positive coefficients (e.g. a 3-block disjoint partition of a positive homogeneous strongly Rayleigh measure) has a globally RR₂ count law, and with any product `Ordered` tilts its counts are NA.
- Lean: `IntervalUrns.BoldAdvances.realStable3_tilted_cna` (chain `realStable3_base_adj_rr2` → `realStable3_global_rr2`; `gauss_lucas_uhp`).
- Status: Lean, kernel-checked (hypotheses: `RealStable T` and strictly positive coefficients `∀ a, 0 < T.coeff a`; the strict-positivity hypothesis excludes measures with zero coefficients). Generalizations to n ≥ 4 blocks are in `RealStableMultiBlock.lean` and the SR notes (see other sections).

### 3. Counterexamples in this group (all Lean, kernel-checked as explicit finite instances)

| Name | What it refutes | Data | Lean |
|---|---|---|---|
| Non-identical proper block-sum | conditioning on a proper block sum preserves NA for non-identical balls | m=2, n=4; ball 0 → {0,2}, ball 1 → {1,3}; condition B_0+B_1=1 forces B_0=B_3, Cov(B_0,B_3 \| ·) = +1/4 | `IntervalUrns.Extensions.laminar_nonidentical_counterexample` |
| Weighted spanning-tree degrees (refutes self-posed "Conjecture 3" sub-claim) | vertex degrees of a weighted spanning tree are negatively correlated | diamond K_4∖{02}, edge weights (1,2,3,1,1): Z=29, Σwd₂=38, Σwd₃=48, Σwd₂d₃=63, Cov(d₂,d₃)=+3/841 | `IntervalUrns.Conjectures.spanning_tree_degree_counterexample` (overlapping block sums: adjacent vertices share edge (2,3)) |
| Non-log-concave multi-urn MLR | Conjecture 6 without log-concavity | m=2, n=3 uniform balls, u_0=v_0=[1,0,10], u_1=[1,1,0] ≼_lr [0,1,0]=v_1: E_u[B_2]=4/13 < 1 = E_v[B_2] | `IntervalUrns.Conjectures.multi_urn_non_lc_mlr_counterexample` |
| Non-laminar lower thresholds ("Somebody blocked!") | laminar CNA extends to crossing block constraints | i.i.d. uniform m=2, n=4; condition B_0+B_1≥1 and B_1+B_2≥1: Cov(B_0,B_2\|·)=+2/81 | `IntervalUrns.CoupConjectures.nonlaminar_lower_threshold_counterexample` |
| Greedy Ambassador (λ=∞) | greedy hoarding preserves NA | h=(2,2,4), m=5, prior D_deck≥3, r=2: Cov(D_0,D_deck)=+1/98 | `IntervalUrns.CoupConjectures.greedy_ambassador_counterexample` |
| Finite-λ Ambassador | λ=200 preserves NA | same setting, λ=200: Cov(D_0,D_2)>0 | `IntervalUrns.CrossRepoTheorems.finite_lambda_ambassador_counterexample` |
| Exchangeable sequential-audit reversal | 3A.2 for arbitrary (non-`Ordered`) exchangeable priors | weights (1,0,6,3) on 0..3 claim cards: sequential survival 0 < 2/3 simultaneous | `IntervalUrns.CrossRepoTheorems.sequential_auditing_exchangeable_counterexample` (originally found in `docs/research/CommittedCoup/public_pass_dependence.py`) |
| Degree-3 Lorentzian positive covariance | Lorentzianity ⇒ negative correlation for general counts | P = w³+3(x+y)w²+12xyw, polarization P̃: Cov(X,Y)=+3/361; meets Brändén–Huh bound 2(1−1/d)=4/3 tightly | `IntervalUrns.CrossRepoTheorems.lorentzian_deg3_positive_cov_counterexample` — **caveat**: the Lean statement certifies Lorentzian derivatives and a polarized-Hessian identity, but the RR₂ failure and covariance are stated as bare numeral inequalities (3·3 < 1·12, 15·15 < 19·12); the link from P̃ to those numbers lives in comments, not in Lean |
| Lorentzian-vs-real-stable separation | real stability can be weakened to Lorentzian in Conjecture 3' | H = 6xyz+3xz²+3yz²+2z³: all degree-2 partials have ≤1 positive eigenvalue, yet count law fails RR₂ (12 > 9) and Cov(X_0,X_1) = +3/196 | `IntervalUrns.BoldAdvances.lorentzian_not_rr2_and_pos_cov` (fully formal: computed from `lorentzianSepTensor`) |
| Slow-play below threshold | log-convex pass likelihoods preserve NA | ε < 1/4 in 2.2 | `coup_slow_play_phase_transition` (⇐ direction) |

### 4. Conjectures / open questions from these notes

Self-posed (all originate in the first version of `EXTENSIONS_AND_CONJECTURES.md`, PR #138, Antigravity-assisted, or in `COUP_CONJECTURES.md`, PR #142):

1. **Conjecture 1 (elementary finite-m ULC)** — self-posed. i.i.d. case proved (`iid_exact_finite_m_ulc`). **Conjecture 1'** (non-identical balls, elementary proof of ULC of P(B_v=k)/C(m,k) without Lorentzian polynomials) remains open; note explains why single-fiber orientation comparisons only give Poisson-ULC (m=n=2: p_1²−4p_0p_2 = (ad−bc)² mixes loop and non-loop fibers). The non-identical ULC itself is proved via Lorentzian polynomials (`LorentzianULC.lean`, paper route), so only the *elementary proof* is open.
2. **Conjecture 2 (laminar block-sum conditioning, i.i.d.)** — self-posed; proved (`laminar_iid_multinomial_cna`); sharp in both directions (non-identical: +1/4; non-laminar: +2/81).
3. **Conjecture 3 (SR ball-urn laws & spanning-tree degrees)** — self-posed; spanning-tree-degree sub-claim disproved (+3/841). Reformulated as **Conjecture 3'** (disjoint block sums of a homogeneous SR measure satisfy the 2-urn RR₂ minor under product `Ordered` tilts, hence interval-report CNA); evidence: 0 violations / 900 exact-rational trials (K_4, K_5 weighted spanning trees, determinantal/SR laws). n = 3 proved (`realStable3_tilted_cna`); n ≥ 4 claimed in `RealStableMultiBlock.lean` / SR notes (see those sections); `BOLD_ADVANCES.md` blueprint (older) still marks n ≥ 4 OPEN.
4. **Conjecture 4 (k-subset competing urns with SR draws)** — self-posed; each ball draws a k-subset from a k-homogeneous SR law; evidence 0 violations at k = 2. Status as of these notes: open (special case of 3').
5. **Conjecture 5 (spectral independence / rapid mixing of ball-swap (Kawasaki) dynamics under `Ordered` tilts)** — self-posed; no progress beyond the Gershgorin remark (2.10), which the note says is not spectral independence. Open.
6. **Conjecture 6 (multi-urn MLR)** — self-posed; positive part proved under `Ordered` intermediate weights; disproved without log-concavity.
7. **Conjecture A (multi-role Coup: row-wise RR₂ and CNA for Fisher–Yates-tilted R×n contingency tables)** and **Variant A' (uniform contingency tables in a box)** — self-posed in `COUP_CONJECTURES.md`; evidence 0/1,184 exact-rational failures; note shows each column polynomial is Lorentzian, but Lorentzian ⇒ only pairwise NC for binary variables. Cross-role covariances have no definite sign. (Later progress: `CONTINGENCY_TABLES.md` / `ContingencyTableCNA.lean`, see that section.)
8. **Conjecture B1 multi-round** (iterated Challenge–Reveal–Replace) — self-posed; 0/534 exact failures; open.
9. **Conjecture B2** — part 2 (λ_c) resolved: λ_c = 1 exactly (`BoldAdvances`); part 1 proved for full deck h_d = r; **partial-deck uniform Ambassador (λ = 1, h_d > r) open**. (`COUP_CONJECTURES.md` evidence before resolution: λ ∈ {1,2,5}: 0/242 RR₂ failures; λ = 100: 9/242.)
10. **Conjecture C3** (multi-role Poisson-log-concave slack, `Ordered(k ↦ w_{r,j}(k)/k!)`) — self-posed; depends on Conjecture A; open.

Literature-posed questions touched here: Chan's Question 7.1 (arXiv:2509.06273 §7.1, itself attributed by Chan to Kahn–Neiman [KN12 §5]) — answered by the main paper (not summarized here). Chan's §7.4 (external fields on binary occupancy fail) is contrasted, not contradicted.

### 5. Mathlib catalog entries (`tools/mathlib/MathlibProblems/…`, `tools/mathlib/MathlibSolutions/…`)

Audited by `tools/mathlib/MathlibVerify.lean` (`#audit_statement` / `#audit_solution`: solution must prove exactly the frozen statement with standard axioms) and by `verify.py`'s kernel replay. Catalog TOMLs (`catalog/CompetingUrns/*.toml`, `catalog/FiniteOrder/*.toml`): all `status = "solved"`, `solved_by = ["aviadr1"]`, `ai_assisted = "Formalization and proof assisted by OpenAI Codex."`

| Entry | Statement (short) | Status |
|---|---|---|
| `CompetingUrns/TiltedCountNA` | ∀ m n, nonnegative p, product nonnegative `Ordered` weights w: increasing local tests on disjoint urn sets have `negCov` under `mass p w` (counts NA). | Lean, kernel-checked (core of main paper) |
| `CompetingUrns/IntervalReportsCNA` | same, with bins `b j` monotone, conditioning on reports of urns in C equal to v (`restrictBins`), tests of the reports. | Lean, kernel-checked (main paper theorem) |
| `CompetingUrns/IntervalReportsFromTiltedCounts` | `TiltedCountNA.statement → IntervalReportsCNA.statement` (reduction). | Lean, kernel-checked |
| `CompetingUrns/OrientationComparison` | a comparison of two-copy count tests on every orientation fiber of endpoint pairs lifts to the full paired assignment sum (including zero-probability destinations). | Lean, kernel-checked |
| `FiniteOrder/WeightedTest` | for monotone g and p,q with p_i q_j ≤ p_j q_i (i ≤ j): (Σ g q)(Σ p) ≤ (Σ g p)(Σ q). (No sign hypotheses on p, q.) | Lean, kernel-checked |
| `FiniteOrder/CovarianceFromMinors` | if w(i,a)w(j,b) ≤ w(i,b)w(j,a) for i ≤ j, a ≤ b (reverse 2×2 minors), then monotone f, g have nonpositive covariance under w. | Lean, kernel-checked |

### 6. Methodology / process (Part I files)

- AI tooling by phase (from merged PR bodies and commit trailers; `docs/research/IntervalUrns/**` history spans 2026-12-05 → 2026-12-09, ≈77 commits):
  - PRs #134–#137, #140 (initial proof of TiltedCountNA / IntervalReportsCNA, catalog entries): "OpenAI Codex assisted … with the research, formalization, and proof"; early commits authored by `Codex`.
  - PR #138 (Extensions + six self-posed conjectures): "Antigravity assisted with the original mathematical development and note. Codex revised the descriptions and block-total theorem name, and verified the edited companion."
  - PRs #141, #142, #147, #176–#232 (conjecture resolutions, Coup conjectures, real-stable/SR/determinantal programme, Goldman-related Lean work): disclosed as Antigravity (Gemini in #226, #228, #230, #235).
  - PRs #175, #180, #190, #233, #234, #236–#238 (paper write-ups, formalizing remaining paper statements, Goldman's-own-form restatement, build fixes): Claude Code (Claude Opus 5.5 / Fable 5.2); commit trailers in scope: 22 "Claude Fable 5.2", 9 "Claude Opus 5.5", 2 "Codex".
  - Merged-PR CI: the "Optional Mathlib proofs" workflow failed on at least two main pushes during this sprint (runs for "Lift all-k Goldman PF2 cube…" and "Prove exact spanning-tree indicator characterization…", the latter fixed by PR #236 "Fix the main build: spanning-tree hypothesis in ust_goldman_conjecture"), i.e. agent-produced Lean occasionally landed broken and was repaired after merge.
- Discovery pattern visible in the notes: (1) state a self-posed conjecture with exact-rational stress-test counts ("0/900", "0/1,184", "0/534"); (2) either prove it in Lean or find a small exact counterexample and certify it by `norm_num`/`decide`; (3) re-label the conjecture as "PROVED"/"DISPROVED" in a follow-up note. Older notes are not always updated after later resolutions (e.g. `COUP_CONJECTURES.md` still lists B2 as OPEN after `BoldAdvances`; `BOLD_ADVANCES.md` blueprint lists n ≥ 4 SR blocks as OPEN while later files claim it; `CommittedCoup/ProgramProgress.md` still lists 3A.2 as evidence-only).
- Pre-AI origin: `docs/research/IntervalUrns/README.md` points to an "original proof notebook and slot enumerator" in a separate repo (`aviadr1/open-math-agents`, research/strongly-rayleigh-sequential-truncation-monotonicity/CompetingUrnIntervals.md) with exact enumeration of 35,589 same-urn and 61,491 cross-urn pair comparisons, and 5,547 conditional-event comparisons (488 with both events nonconstant), all in integer arithmetic; reproduced by `check_intervals.py`. `check_paper.py` tests every numbered paper statement on small random models in exact arithmetic.
- Naming/claims hygiene issues visible to a reader: marketing-style labels ("Bold Advances", "Grand Synthesis", "Frontier A/B"), "spectral_independence_…" naming for a Gershgorin lemma (self-flagged), and docstrings asserting "zero sorry" (true per grep and CI audit).

## II. Real-stable / Pólya–Schur / Lorentzian / Rayleigh-matrix machinery, classical theorems re-formalized, contingency tables, frameworks

Scope covered: docs/research/IntervalUrns/{CONTINGENCY_TABLES, EFRON_MULTIVARIATE_NA, FEDER_MIHAIL_EFRON_BRIDGE,
INTERVAL_ROOT_MONO_COUNTEREXAMPLES, INTERVAL_RR2, MOBIUS_RAYLEIGH_CONTRACTION, NON_POLYA_SCHUR, POLYA_SCHUR_AND_SR_CNA,
QUOTIENT_FEDER_MIHAIL, RAYLEIGH_DIFFERENTIAL_FLOW, RAYLEIGH_K_CUTOFFS, RAYLEIGH_LOEWNER_FUNCTOR, REAL_STABLE_MULTIBLOCK,
STRUCTURE_TEST_DRIVE}.md and their .lean companions, plus LorentzianULC.lean, RealStablePolyaSchur.lean,
HomogeneousAssociation.lean, ContingencyRowNA.lean.

Status convention: every declaration listed below was grep-confirmed to exist (`theorem`/`lemma`/`def`) in the named
file; all these files are in the `research` lean_lib audited by tools/mathlib/verify.py (CI green at f2ad459, no .lean
change since). Definitions used: `IsStronglyRayleigh n μ` (MobiusRayleighContraction.lean:70) = μ ≥ 0 and generating
polynomial nonvanishing on (ℍ ∪ ℝ_{>0})^n; `IsHomogeneousSR d μ` (RealStablePolyaSchur.lean:1151) = nonneg weights and
srPoly nonvanishing on ℍ^N; `RealStable T` (LorentzianULC.lean:356) = no zeros on ℍ^n. Positive tensors (`∀ a, 0 < T.coeff a`)
are a recurring hypothesis in RealStableMultiBlock / NonPolyaSchur theorems.

### A. Contingency tables and multigraph orientations

#### Three-unbalanced-vertex multigraph orientation inequality
- Statement (plain): for a multigraph with only three vertices off balance in a specific sign pattern, the number of orientations with out-degree d_L is at most the number with d_R.
- Statement (precise): balanced (2d(z)=deg z) outside {v0,v1,v2}; d_L(v1)=d_R(v1) ≤ deg(v1)/2; d_L(v2)+d_R(v2)=deg(v2), d_L(v2) ≤ d_R(v2); ∑d_L=∑d_R=|E| ⇒ N(G,d_L) ≤ N(G,d_R). Proof by Kahn–Neiman-style balanced-vertex splicing to a triangle, then a binomial-difference factorization.
- Lean: `three_vertex_orientation_ineq`, `balanced_vertex_splicing`, `triangle_orientation_ineq` (docs/research/IntervalUrns/ContingencyTableCNA.lean)
- Status: Lean, kernel-checked.
- Source note: docs/research/IntervalUrns/CONTINGENCY_TABLES.md
- Literature link: extends the two-unbalanced-vertex orientation method behind Chan's Question 7.1 (arXiv:2509.06273); splicing credited to Kahn–Neiman (2010). Note remarks (no Lean) that the naive "smaller imbalance everywhere ⇒ more orientations" generalization is false.

#### Row/column RR₂ for weighted Fisher–Yates (Poisson-conditioned) R×n contingency tables
- Statement (plain): in a random integer table with fixed margins and weight ∏ c^{X}/X!, any two entries of the same row (or column) form an RR₂ (reverse-rule) pair.
- Statement (precise): P(X_{r0u}=i1,X_{r0v}=j1)P(i2,j2) ≤ P(i1,j2)P(i2,j1) for i1≤i2, j1≤j2.
- Lean: `fisher_yates_row_rr2`, `fisher_yates_col_rr2`, `bipartiteFiber_eq_exactOrient` (ContingencyTableCNA.lean)
- Status: Lean, kernel-checked.
- Source note: CONTINGENCY_TABLES.md

#### Full row/column CNA for weighted binary (0/1) contingency tables = weighted bipartite graphs with fixed degrees
- Statement (plain): for random bipartite graphs with prescribed degree sequence, Rasch weights, and arbitrary forced-present/forced-absent edges, the edges at one vertex are conditionally negatively associated.
- Lean: `binary_contingency_row_rr2`, `binary_contingency_row_cna`, `binary_contingency_col_cna` (ContingencyTableCNA.lean); upgrade via `count_law_NA_of_rr2` (CoupConjectures.lean).
- Status: Lean, kernel-checked (CNA = covariance of increasing local tests on disjoint column sets ≤ 0 for the row law `binRowLaw`, under the pinning/weight family).
- Source note: CONTINGENCY_TABLES.md

#### Rows/columns of weighted Fisher–Yates tables are NA (also tilted, and with interval reports)
- Statement (plain): every row of a weighted Fisher–Yates table with fixed margins is negatively associated, even after reweighting by log-concave functions of the row entries; monotone reports of row entries are conditionally NA given reports of other entries.
- Lean: `fisher_yates_row_NA`, `fisher_yates_col_NA`, `fisher_yates_row_reports`, `fisher_yates_col_reports`, `fisher_yates_row_reports_tilted` (docs/research/IntervalUrns/ContingencyRowNA.lean). Proof: other rows become balls; reduces to `IntervalUrns.tilted_count_NA`.
- Status: Lean, kernel-checked.
- Source note: none dedicated (file docstring); added in PR #180 "Formalize the remaining statements of the interval-urn paper", so likely a paper statement (application) — the other summarizer may cover it.
- Remark: this appears to resolve "Open Frontier 1" of CONTINGENCY_TABLES.md (full CNA for integer Fisher–Yates rows), which that note still lists as open (stale note). Caveat: CONTINGENCY_TABLES.md frames the open problem for R ≥ 3 via interval-truncated RR₂; ContingencyRowNA proves NA/CNA-of-reports by a different reduction — I did not check line-by-line that the two formulations coincide.

### B. Classical negative-dependence theorems re-formalized from scratch

#### Efron's monotonicity theorem (1965), PF₂ form
- Statement (plain): for independent log-concave (PF₂) counts, E[f(X)|∑X=s] is nondecreasing in s for coordinatewise monotone f.
- Lean: `efron_two_pf2` (exact positive summation-by-parts identity), `pf2_tail_dom_left`, `efron_multi_pf2` (docs/research/IntervalUrns/EfronMultivariateNA.lean)
- Status: Lean, kernel-checked (classical theorem; new formal proof).
- Source note: docs/research/IntervalUrns/EFRON_MULTIVARIATE_NA.md

#### Joag-Dev–Proschan (1983, Thm 2.8) multivariate NA under a sum constraint with a PF₂ slack
- Statement (precise): for independent PF₂ p_i, q_j, PF₂ slack h, monotone f, g: Cov(f(X), g(Y) | ∑X+∑Y+S = d) ≤ 0 (stated denominator-free as a sum inequality over M(i,j)=Z_X(i)Z_Y(j)h(d−i−j)).
- Lean: `joagDev_proschan_pf2_full_na` (EfronMultivariateNA.lean)
- Status: Lean, kernel-checked (classical).

#### Competing urns / conditional Bernoulli: multi-block NA under k simultaneous interval reports
- Statement (plain): for weighted d-subsets (conditional Bernoulli), conditioning on any number of interval reports L_r ≤ |T∩R_r| ≤ U_r, monotone functions of disjoint groups of block counts are negatively correlated.
- Lean: `competingUrns_multi_interval_full_na` (EfronMultivariateNA.lean)
- Status: Lean, kernel-checked — caveat: the Lean statement is in generating-function/convolution form (p = elemSym w(U_r), h = convolution of elemSym w(R_r)·interval indicators); disjointness of U, V, R blocks is not a hypothesis and the identification with the subset measure is prose (docstring), not a separate Lean theorem. Docstring also names `weightedSubset_multi_interval_full_na`, which I did not find as a declaration.
- Note claims this "settles both remaining open problems" for the competing-urns family; it is essentially an application of classical Joag-Dev–Proschan (independent Bernoullis conditioned on sums are PF₂-structured).

#### Borcea–Brändén–Liggett (2009, Thm 4.9): CNA for homogeneous strongly Rayleigh measures
- Statement (plain): every homogeneous SR measure, with any pinnings and external fields, is conditionally negatively associated; so are its block counts for any partition.
- Lean: `stronglyRayleigh_pinned_rr2`, `stronglyRayleigh_cna`, `stronglyRayleigh_block_cna` (docs/research/IntervalUrns/RealStablePolyaSchur.lean)
- Status: Lean, kernel-checked (known literature theorem; elementary re-proof via quadratic stability + `count_law_NA_of_rr2`).
- Source note: docs/research/IntervalUrns/POLYA_SCHUR_AND_SR_CNA.md

#### Laguerre polar derivative and Szegő composition (upper half-plane form)
- Lean: `laguerre_polar_deriv_uhp`, `szego_pos_factors_uhp` (RealStablePolyaSchur.lean)
- Status: Lean, kernel-checked (classical).
- Source note: POLYA_SCHUR_AND_SR_CNA.md

#### Pólya–Schur multipliers preserve real stability; all-n, all-d RR₂ under them
- Statement (plain): tilting each block count by a binomially-normalized real-rooted (positive-factor) multiplier keeps a homogeneous real-stable tensor real stable, so every pair of block counts is RR₂; covers exact count pins and length-2 intervals {c, c+1}.
- Lean: `realStable_tiltVars_factorMult`, `realStable_polyaSchur_rr2`, `factorMult_exact_pin`, `factorMult_len2_interval` (RealStablePolyaSchur.lean)
- Status: Lean, kernel-checked (n ≥ 3, any d; nonneg factor pairs via ε→0).
- Literature link: Borcea–Brändén characterization of stability preservers (cited by name, no reference given).

#### Homogeneous Feder–Mihail family / grouped association
- Lean: `IntervalUrns.FederMihail.homogeneous_CNA`, `grouped_association`, structure `HomogeneousFamily` (docs/research/IntervalUrns/HomogeneousAssociation.lean)
- Status: Lean, kernel-checked. Feeds paper 1 main theorem (deterministic-thresholds proof; README.md line 31).

#### Brändén–Huh marginal ultra-log-concavity (Lorentzian route)
- Statement (plain): the occupancy of one urn, when balls are placed independently and other urns are tilted by log-concave weights, is ultra-log-concave.
- Lean: `IntervalUrns.tilted_marginal_ulc`, `BrandenHuhULC.strict_ulc_ineq`, `realStable_deriv` (Gauss–Lucas), `gauss_lucas_uhp` (docs/research/IntervalUrns/LorentzianULC.lean)
- Status: Lean, kernel-checked. Feeds paper 1 main theorem (shuffled-slots proof; README.md line 30). Also hosts the shared `SymTensor`/`RealStable` stack (unified with BoldAdvances in PR #211).

### C. Abstract reduction frameworks (named structures)

#### Quotient-Feder–Mihail meta-theorem
- Statement (plain): a conditioning-closed class of measures on {0,1}^M satisfying 1-vs-all negative dependence (`HasCNA1`) and "quotient monotonicity" (Cov(f, d−|ω|) ≤ 0) is fully negatively associated; classical homogeneous Feder–Mihail is the case of zero charge.
- Lean: `quotient_feder_mihail_full_na`, `law_of_total_cov_bool`, `exists_pos_cov_coord`, `quotient_monotonicity_of_fiber_dom`, `classical_feder_mihail_of_homog`, structure `QuotientFederMihailClass` (docs/research/IntervalUrns/QuotientFederMihail.lean)
- Status: Lean, kernel-checked (conditional framework: assumes `HasCNA1` and `HasQuotientMonotonicity` as class axioms).
- Source note: docs/research/IntervalUrns/QUOTIENT_FEDER_MIHAIL.md. Note's "categorical" framing (Grothendieck fibrations, grand-canonical ensembles, matroid quotients) is expository analogy, not formalized.
- Note's claim "QM is proved universally from BBL truncation monotonicity" relies on fiber domination, supplied later by `homogeneousSR_fiber_dom` (StronglyRayleighTruncation.lean, other section).

#### Feder–Mihail–Efron bridge
- Statement (plain): pairwise negative correlation + "self-weight positivity" (Cov(g(X_B), |T∩B|) ≥ 0) ⇒ HasCNA1; adding quotient monotonicity ⇒ full NA.
- Lean: `selfWeightPos_of_efron_monotonicity`, `cna1_of_pairwiseNC_and_selfWeightPos`, `full_na_of_pairwiseNC_selfWeightPos_and_qm` (docs/research/IntervalUrns/FederMihailEfronBridge.lean)
- Status: Lean, kernel-checked (conditional: hypotheses hpnc, hswp, hqm for every member of a conditioning-closed class).
- Source note: docs/research/IntervalUrns/FEDER_MIHAIL_EFRON_BRIDGE.md

#### IntervalRR2 / PF2RR2 single-law predicates
- Statement (plain): two predicates on count laws (RR₂ of every pair-marginal after any box restriction, resp. after any PF₂ tilt), each implying full NA, closed under restriction, tilting, external fields, scaling, reindexing and independent products.
- Lean: `IntervalRR2`, `PF2RR2`, `negCovCounts_of_intervalRR2`, `negCovCounts_of_pf2RR2`, `PF2RR2.prod`, `PF2RR2.toIntervalRR2`, `deg1_pf2RR2` (docs/research/IntervalUrns/IntervalRR2.lean)
- Instances: `srBlockLaw_3block_pf2RR2` (any homogeneous SR, any d, 3 blocks), `srBlockLaw_deg2_pf2RR2` (d=2, any n), `srBlockLaw_deg3_4block_intervalRR2` (d=3, 4 blocks; IntervalRR2 only) — all unconditional apart from `IsHomogeneousSR`.
- Status: Lean, kernel-checked.
- Source note: docs/research/IntervalUrns/INTERVAL_RR2.md (describes a "Rule of Three" naming discipline).

#### Karlin–Rinott S-MRR₂ connection and structure test-drive
- Statement (plain): the ladder predicate `PF2TiltRR2 d n (n−2)` is exactly "every nonnegative real-stable degree-d tensor's count law is (pairwise) Karlin–Rinott strongly MRR₂"; any such law has full NA under simultaneous PF₂/interval weights.
- Lean: `pf2TiltRR2_top_iff_all_realStable_isSMRR2`, `isSMRR2_full_pf2_cna`, `IsSMRR2`, `srBlockLaw_3block_isSMRR2`, `detGram_3block_simultaneous_interval_cna`, `sep_3block_simultaneous_interval_cna`, `weightedSubset_3block_simultaneous_interval_cna`, `prodBool_full_na`, `srPinned_quotientFederMihailClass` (docs/research/IntervalUrns/StructureTestDrive.lean)
- Status: Lean, kernel-checked. `IsSMRR2` is the 2-marginal form of S-MRR₂; the note's claim that this is equivalent to full S-MRR₂ for positive densities is prose only.
- Source note: docs/research/IntervalUrns/STRUCTURE_TEST_DRIVE.md. Honest verdict recorded: the #200/#201 frameworks do not shorten SR proofs (HasCNA1 is discharged by citing `stronglyRayleigh_cna`).

### D. Homogeneous real-stable tensors with n ≥ 4 blocks; non-Pólya–Schur cutoffs

#### Block merging gives RR₂ for any pair (all n, d)
- Lean: `realStable_merged_rr2` (docs/research/IntervalUrns/RealStableMultiBlock.lean)
- Status: Lean, kernel-checked (positive tensor, positive external fields).

#### Degree-2 real-stable: full Ordered-tilted CNA for all n
- Statement (plain): for degree-2 homogeneous real-stable tensors with positive coefficients, any log-concave tilts on all blocks give RR₂ pairs and full NA of block counts.
- Lean: `realStable_deg2_tilted_rr2`, `realStable_deg2_tilted_cna` (RealStableMultiBlock.lean)
- Status: Lean, kernel-checked (hypothesis: all coefficients > 0).
- Source note: docs/research/IntervalUrns/REAL_STABLE_MULTIBLOCK.md; extends Chan's Question 7.1 to n ≥ 4 blocks at d = 2.

#### Degree-2 Ptolemy/Plücker-type inequality
- Statement (precise): λ c_uv c_rs ≤ (λ c_ur + c_us)(λ c_vr + c_vs) for λ>0; optimizing λ gives √(c_uv c_rs) ≤ √(c_ur c_vs)+√(c_us c_vr).
- Lean: `realStable_deg2_ptolemy` (RealStableMultiBlock.lean)
- Status: Lean, kernel-checked for the λ-form; the optimized square-root form is prose.

#### Degree-3 upper-cutoff RR₂ (non-stability-preserving cutoff B_r ≤ 2)
- Lean: `realStable_deg3_upper_cutoff_rr2` (RealStableMultiBlock.lean); generalized to all d ≥ 1: `realStable_all_deg_upper_cutoff_rr2` (docs/research/IntervalUrns/NonPolyaSchur.lean)
- Status: Lean, kernel-checked (n ≥ 3; positive tensor and fields; cutoff factors β_r ∈ [0,1]). Note's own explanation: the cutoff only lowers M(0,0) (top-degree term), so this is a comparatively easy case.

#### Borcea–Brändén barrier: the upper-cutoff symbol (X+1)^d − X^d is not real-rooted for d ≥ 3
- Lean: `upperCutoff_symbol_not_realRooted` (NonPolyaSchur.lean)
- Status: Lean, kernel-checked.
- Source note: docs/research/IntervalUrns/NON_POLYA_SCHUR.md

#### Degree-3 reductions (all n)
- Statement (plain): for degree-3 real-stable tensors with arbitrary log-concave tilts on all blocks, two of the three relevant 2×2 minors always hold, so RR₂ reduces to the single minor M(0,0)M(1,1) ≤ M(0,1)M(1,0).
- Lean: `tensorCountLaw_deriv`, `realStable_deg3_tilted_minor10_21`, `realStable_deg3_tilted_minor01_12`, `realStable_deg3_rr2_of_minor01` (NonPolyaSchur.lean)
- Status: Lean, kernel-checked (reduction; the remaining minor is not proved in general here).

#### Degree-3 lower cutoff at the 3/4 boundary (n ≥ 4)
- Statement (precise): weight (0,w1,w2,w3) on block r0 with 4w1w3 ≤ 3w2², positive fields elsewhere ⇒ (u,v) table RR₂.
- Lean: `realStable_deg3_lower_cutoff_boundary_rr2` (NonPolyaSchur.lean)
- Status: Lean, kernel-checked (conditional on the 3/4 discriminant bound; the full lower cutoff w = (0,1,1,1) is NOT covered here — see conjectures).

### E. Rayleigh-matrix / Möbius / Loewner machinery for ALL strongly Rayleigh measures

#### Rayleigh-variance contraction (3-variable real-stable multiaffine-in-(x,y) polynomials)
- Statement (precise): for M = a(t)+x u(t)+y v(t)+xy w(t) real stable with a>0 on [0,1], μ_x=u/a, μ_y=v/a, r=μ_xμ_y−w/a: μ_x(1)≤μ_x(0), μ_y(1)≤μ_y(0), r(0),r(1) ≥ 0 and (√r(0)−√r(1))² ≤ (μ_x(0)−μ_x(1))(μ_y(0)−μ_y(1)).
- Lean: `stronglyRayleigh_rayleigh_contraction`, `mobius_shift_realStable3`, `realStable2Quad_roots_antitone` (docs/research/IntervalUrns/MobiusRayleighContraction.lean)
- Status: Lean, kernel-checked.
- Source note: docs/research/IntervalUrns/MOBIUS_RAYLEIGH_CONTRACTION.md

#### SR lower-cutoff RR₂ and pairwise negative correlation under |T∩R| ≥ 1 (any SR measure)
- Statement (plain): for every strongly Rayleigh measure, conditioning on "at least one element of R" keeps any two elements outside R negatively correlated.
- Lean: `stronglyRayleigh_lower_cutoff_rr2`, `stronglyRayleigh_measure_lower_cutoff_neg_corr` (needs positivity hypothesis hpos0), `stronglyRayleigh_measure_lower_cutoff_neg_corr_uncond` (hypothesis removed via shift `srShift`, PR #204) (MobiusRayleighContraction.lean)
- Status: Lean, kernel-checked. Feeds/precedes paper 2 (SR Goldman; k = 1 case).

#### Rayleigh 2×2 Loewner-antitone functor
- Statement (plain): the 2×2 matrix [[μ_x, √r],[√r, μ_y]] decreases in Loewner order as external fields increase, for every SR measure and pair e,f.
- Lean: `rayleighMat_det`, `rayleighMat_loewner_antitone_1d`, `rayleighMat_loewner_antitone_multi`, `det_sub_mixed_nonneg_of_isPSD2`, `loewner_two_lower_cutoffs_sos` (docs/research/IntervalUrns/RayleighLoewnerFunctor.lean)
- Status: Lean, kernel-checked.
- Source note: docs/research/IntervalUrns/RAYLEIGH_LOEWNER_FUNCTOR.md

#### Two simultaneous lower (or upper) cutoffs preserve pairwise NC — under a "misses at most one" hypothesis
- Statement (precise): SR μ, e,f ∉ R1∪R2, μ vanishes whenever T misses both R1 and R2 (plus positivity) ⇒ Z00 Z11 ≤ Z10 Z01 conditioned on |T∩R1|≥1 ∧ |T∩R2|≥1; dual for upper cutoffs.
- Lean: `stronglyRayleigh_missesAtMostOne_two_lower_cutoffs_neg_corr`, `stronglyRayleigh_homog_missesAtMostOne_two_lower_cutoffs_neg_corr`, `stronglyRayleigh_measure_two_upper_cutoffs_neg_corr`, `stronglyRayleigh_homog_two_upper_cutoffs_neg_corr` (RayleighLoewnerFunctor.lean)
- Status: Lean, kernel-checked (conditional: `MissesAtMostOnePair` / fills-at-most-one; homogeneous versions get it from rank bounds, e.g. d ≥ 3 with {e,f}⊔R1⊔R2 partition). The note uses the pre-rename names `stronglyRayleigh_measure_two_lower_cutoffs_neg_corr` / `..._homog_two_lower_...`, which no longer exist (renamed in PR #204).

#### k simultaneous lower/upper cutoffs (polarization identity)
- Statement (precise): exact identity 2(det W − s(a0 det U0 − ∑ b_i det U_i)) = ∑ 2b_i(s+b_i) det X_i + ∑_{i≠j} b_i b_j det2Bilin(X_i,X_j), all terms ≥ 0 when X_i PSD; hence k simultaneous cutoffs preserve pairwise NC when μ vanishes on configurations missing two distinct blocks.
- Lean: `det2_jacobi_defect_multi`, `loewner_k_lower_cutoffs_sos`, `stronglyRayleigh_missesAtMostOne_k_lower_cutoffs_neg_corr`, `stronglyRayleigh_homog_missesAtMostOne_k_lower_cutoffs_neg_corr`, `stronglyRayleigh_fillsAtMostOne_k_upper_cutoffs_neg_corr` (docs/research/IntervalUrns/RayleighKCutoffs.lean)
- Status: Lean, kernel-checked (conditional on MissesAtMostOne/FillsAtMostOne). Note RAYLEIGH_K_CUTOFFS.md cites old names (`stronglyRayleigh_measure_k_lower_cutoffs_neg_corr` etc.) that no longer exist; Lean docstring says the hypothesis is removed for pairwise-disjoint blocks in `StronglyRayleighFamiliesGoldmanBK.stronglyRayleigh_k_lower_cutoffs_neg_corr` and `StronglyRayleighGoldmanAllK.stronglyRayleigh_goldman_conjecture_all_k` (other sections; paper 2).
- Note's prose "blocks not even required to be disjoint" is accurate for the conditional version.

#### Differential contraction, infinitesimal Loewner flow, and sharp third-cumulant inequality
- Statement (plain): for every SR probability measure, the third joint cumulant of X_e, X_f and any nonnegative linear statistic L of the other coordinates is bounded by the three pairwise (negative) covariances, with sharp constant 4.
- Statement (precise): κ₃(X_e,X_f,L)² ≤ 4(−Cov(X_e,X_f))(−Cov(X_e,L))(−Cov(X_f,L)); three-point version κ₃(X_e,X_f,X_g)² ≤ 4∏(−Cov).
- Lean: `stronglyRayleigh_differential_contraction`, `rayleighMat_deriv_neg_isPSD2`, `stronglyRayleigh_cov_sensitivity_bound`, `stronglyRayleigh_third_cumulant_bound`, `stronglyRayleigh_three_point_cumulant_bound`, `stronglyRayleigh_block_count_cumulant_bound` (docs/research/IntervalUrns/RayleighDifferentialFlow.lean)
- Status: Lean, kernel-checked (requires `IsStronglyRayleigh` and total mass 1; coefficients c_i ≥ 0).
- Sharpness: `uniform_1_of_3_third_cumulant_sharp` — Lean, kernel-checked (finite instance: uniform 1-of-3, κ₃² = 4/729). Equality for every real symmetric DPP is a paper/prose argument (κ₃ = 2Re(K_ef K_fg K_ge)), not formalized.
- Source note: docs/research/IntervalUrns/RAYLEIGH_DIFFERENTIAL_FLOW.md. Novelty relative to literature not assessed in the note (no reference given for the cumulant bound).

### F. Counterexamples

#### Scalar root-endpoint monotonicity fails for two-sided interval [1,3]
- Statement (plain): the proof strategy used for one-sided cutoffs (monotonicity of a root of a diagonal quadratic as the background set grows) breaks for two-sided interval reports; both root endpoints can move the wrong way.
- Precise: SEP-built SR measure on Fin 7, R1={2,3,4,5}: a₁(∅) = −2 < −1−√2/2 = a₁({6}); SEP on Fin 8: b₁({6}) = −1 < −4+√10 = b₁({6,7}).
- Lean: `counterexample_a1_interval_13`, `counterexample_b1_interval_13` (docs/research/IntervalUrns/IntervalRootMonoCounterexamples.lean); each also proves the measure `IsStronglyRayleigh` (via `sep_isStronglyRayleigh`).
- Status: disproved (counterexample: `counterexample_a1_interval_13`, `counterexample_b1_interval_13`) — Lean, kernel-checked finite instances. What is refuted is a self-posed proof technique (scalar root monotonicity), not a conjecture from the literature.
- Source note: docs/research/IntervalUrns/INTERVAL_ROOT_MONO_COUNTEREXAMPLES.md

### Conjectures / open questions (from these notes)

1. Full CNA for integer Fisher–Yates tables (R ≥ 3) via RR₂ of interval-truncated tables — self-posed, CONTINGENCY_TABLES.md "Open Frontier 1". Apparently addressed for rows/columns by `fisher_yates_row_NA` / `fisher_yates_row_reports` (ContingencyRowNA.lean) by a different route; note not updated.
2. RR₂ for R×n tables with general log-concave (PF₂) cell weights (e.g. uniform tables with entries 0..k) — self-posed, CONTINGENCY_TABLES.md "Open Frontier 2"; numerical experiments on 3×n tables: no violations reported (no data in repo checked).
3. Efron truncation monotonicity / `HasSelfWeightPos` for SR measures under an arbitrary interval report (the "single scalar inequality" left by the FM–Efron bridge) — self-posed, FEDER_MIHAIL_EFRON_BRIDGE.md; evidence: adversarial hill-climbing on Det(8,4) (numerical only). Later superseded: full NA on [N]\R under one interval/PF₂ report is claimed proved by another route in STRONGLY_RAYLEIGH_INTERVAL_NA.md (`stronglyRayleigh_interval_full_NA`, other section).
4. `HasCNA1` (1-vs-all domination ν(·|X_e=1) ⪯ ν(·|X_e=0) on [N]\R) for interval-conditioned SR — self-posed, QUOTIENT_FEDER_MIHAIL.md (stated as "the single base lemma"); status as for 3.
5. Empirical "roadmap" facts for Det(8,4)/Det(9,4) under a non-Pólya–Schur interval: 3-block multivariate NA, 1-vs-3 stochastic domination, sheared-TP₂ — self-posed, EFRON_MULTIVARIATE_NA.md §3; numerical evidence only (0 violations over 60,000 hill-climbing steps etc.). Boundary: pairwise NC fails when e ∈ R, f ∉ R (+4.77e-02) — numerical counterexample, not in Lean.
6. General homogeneous SR interval-report conjecture in one sentence: is `srBlockLaw d μ ∅ 1 block` in `IntervalRR2 d n` / `PF2RR2 d n` for all homogeneous SR μ and all block maps? — self-posed, INTERVAL_RR2.md; proved for n = 3 (any d), d = 2 (any n), d = 3 & n = 4 (IntervalRR2).
7. Does IntervalRR2/PF2RR2 hold for homogeneous Lorentzian (non-SR) measures, and fail for non-Lorentzian Rayleigh measures? — self-posed, INTERVAL_RR2.md; evidence: Fano matroid F₇ (Rayleigh per Choe–Wagner 2006, Lorentzian per Brändén–Huh 2020, not SR) 0 violations in 2,000 random trials (numerical only).
8. Are block-count laws of general SR measures (or non-commuting projection DPPs) Karlin–Rinott S-MRR₂ for n ≥ 4? Equivalent (Lean, `pf2TiltRR2_top_iff_all_realStable_isSMRR2`) to `PF2TiltRR2 d n (n−2)` — self-posed, STRUCTURE_TEST_DRIVE.md; note says n = 4 (k = 2 rung) contains Goldman's Theorem 3 and general n contains Goldman's conjecture (Goldman's conjecture is from the literature; see paper 2 summaries).
9. Degree-3, n ≥ 4 lower cutoff beyond the 3/4 boundary (w = (0,1,1,1), i.e. B_r ≥ 1): remaining minor M(0,0)M(1,1) ≤ M(0,1)M(1,0) — self-posed, NON_POLYA_SCHUR.md; numerical stress tests suggest it holds; not proved in these files (may be covered by later SR lower-cutoff results — `stronglyRayleigh_lower_cutoff_rr2` covers the soft lower cutoff for any SR measure, so this may be resolved; unverified link).
10. General d ≥ 3, n ≥ 4 with arbitrary Ordered tilts (incl. lower cutoffs, multiple non-constant weights) — self-posed, REAL_STABLE_MULTIBLOCK.md "Open Frontier"; numerical: 0 violations over 300+ degree-3 and 80+ degree-4 determinantal tests.
11. Two-sided interval cutoff / mixed lower+upper cutoff pairwise NC for general SR (chain rather than V-shaped Loewner diagram) — self-posed, RAYLEIGH_LOEWNER_FUNCTOR.md §3; numerical: 0/3000 violations on SEP states.
12. Full two-sided interval RR₂ ([L1,U1]×[L2,U2]) for general SR requires a non-endpoint invariant — self-posed, INTERVAL_ROOT_MONO_COUNTEREXAMPLES.md (determinantal case via exterior-square mechanism in DetAllDegTwoBlockPF2.lean, other section).

### Counterexamples / disproved claims

- Scalar root-endpoint monotonicity for two-sided interval [1,3]: refuted by `counterexample_a1_interval_13` (Fin 7 SEP measure) and `counterexample_b1_interval_13` (Fin 8 SEP measure), IntervalRootMonoCounterexamples.lean. Lean, kernel-checked.
- Naive multi-vertex orientation comparison ("smaller imbalance everywhere ⇒ more orientations") is false when several vertices flip sign — claimed in CONTINGENCY_TABLES.md remark; no counterexample given or formalized (unverified).
- Fiberwise (K,L)-decomposition RR₂ fails at n ≥ 4 ("empirical violations even without weights") — REAL_STABLE_MULTIBLOCK.md; numerical only, no example recorded.
- Marginal 2-block generating polynomial is not real-stable in general: (x+u)^4 with w₃ = (0,1,1,1,0) gives 2x(2x²+3x+2) (non-real roots) — REAL_STABLE_MULTIBLOCK.md; explicit computation in note only, not in Lean.
- Pairwise NC across the boundary fails (e ∈ R, f ∉ R; covariance +4.77e-02) — EFRON_MULTIVARIATE_NA.md / QUOTIENT_FEDER_MIHAIL.md; numerical only.
- Upper-cutoff symbol (X+1)^d − X^d not real-rooted for d ≥ 3 (so B_r ≤ d−1 is not a stability preserver) — Lean, `upperCutoff_symbol_not_realRooted` (a barrier theorem, not a refutation of a conjecture).
- `homog_deg_le3_two_disjoint_lower_cutoffs_rr2` (DetTwoBlockBackground.lean, other section) was relabeled in PR #230 as trivially true by pigeonhole (Z₁₁ = 0 for d ≤ 3) — a self-correction of over-claimed significance.

### Methodology / process remarks

- AI involvement: PR descriptions for #178, #179, #182, #188, #195, #200, #201, #204, #208, #219, #230 disclose AI assistance, naming "Antigravity" (e.g. #219: "Counterexample discovery, Lean formalization, and documentation were produced with AI assistance (Antigravity)"). Notes cite per-module kernel-replay counts (e.g. RayleighLoewnerFunctor 35 decls, RayleighDifferentialFlow 20, RayleighKCutoffs 24).
- Review-driven corrections (PR #204, "addresses the review comments on PRs #188, #192, #195, #198, #200"): removed the positivity hypothesis hpos0 from the lower-cutoff theorem (`..._neg_corr_uncond` via `srShift`), and renamed theorems to carry their real hypothesis in the name ("honest theorem names": `missesAtMostOne`, `fillsAtMostOne`). Notes RAYLEIGH_K_CUTOFFS.md and RAYLEIGH_LOEWNER_FUNCTOR.md still use the old names (stale).
- PR #230 "fix naming/docs": renamed `stronglyRayleigh_all_k_pf2_rr2` → `..._soft_lower_cutoff_rr2` (the weight was a 2-level soft cutoff, not a general PF₂ weight — an over-claim corrected); added unconditional k-cutoff theorems superseding RayleighKCutoffs; relabeled a pigeonhole-trivial theorem as trivial.
- STRUCTURE_TEST_DRIVE.md (PR #208) is an explicit self-audit ("honest verdict") of earlier abstractions: QuotientFederMihailClass and the FM–Efron bridge work on product measures but do not reduce difficulty for SR (the hard axiom is discharged by the already-known BBL theorem).
- Dead ends documented: scalar root-endpoint monotonicity (refuted, INTERVAL_ROOT_MONO_COUNTEREXAMPLES.md); fiberwise decomposition and marginal real stability at n ≥ 4 (REAL_STABLE_MULTIBLOCK.md); 2-point Loewner monotonicity insufficient for two-sided/mixed cutoffs (RAYLEIGH_LOEWNER_FUNCTOR.md §3); pure ∂_{r0}T argument stops at the 3/4 boundary (NON_POLYA_SCHUR.md).
- Search method: numerical stress tests / "adversarial hill-climbing" on small determinantal measures (Det(8,4), Det(9,4)), SEP states, Fano matroid, random degree-3/4 determinantal polynomials guided which statements to formalize (EFRON_MULTIVARIATE_NA.md §3, INTERVAL_RR2.md, REAL_STABLE_MULTIBLOCK.md). No scripts/data for these runs were located in my scope (check_intervals.py exists in the directory but was not inspected).
- Naming discipline: INTERVAL_RR2.md states a "Rule of Three" for introducing new predicates (≥2 proved instances, ≥1 closure lemma, ≥1 consumer).
- Tone caveat for the article: notes use heavy promotional language ("Conceptual Breakthrough", "Crown Corollary", "catapult", "settle both remaining open problems"); several of these "settled" results are formalizations of classical theorems (Efron 1965, Joag-Dev–Proschan 1983, BBL 2009, Feder–Mihail 1992) or conditional frameworks.

## III. Strongly Rayleigh measures, group A: closure, homogenization, single-block cutoffs, the PF₂ ladder, Goldman/BK bookkeeping

Scope: docs/research/IntervalUrns/STRONGLY_RAYLEIGH_{ALL_K_BOXES, APPLICATIONS, APPLICATIONS_PF2, DEG3_ALLN_PF2, GENERAL, GLOBAL_CNA, GOLDMAN_ALL_K, GOLDMAN_ALL_K_MULTIPROBE, GOLDMAN_BK, GOLDMAN_BK_ALL_K}.md, their Lean companions, plus the note-less Lean files StronglyRayleighDeg3AllN.lean, StronglyRayleighFamiliesGoldmanBK.lean, StronglyRayleighHomogenization.lean, StronglyRayleighLadder.lean, and the side draft goldman_bk_paper.tex.

All Lean declarations named below were confirmed to exist (grep for `theorem <name>`) in the stated file. Every file is in the `research` lean_lib and is covered by `tools/mathlib/verify.py` (axiom audit + kernel replay; last green CI on f2ad459, no .lean change since). Hence the default status "Lean, kernel-checked"; refinements are noted.

Definitions used throughout (all Lean, in the research lib):
- `IsStronglyRayleigh n μ` (docs/research/IntervalUrns/MobiusRayleighContraction.lean:70): μ ≥ 0 on {0,1}^n and the multiaffine generating polynomial is nonvanishing on (ℍ ∪ ℝ_{>0})^n. Note: this variant (nonvanishing also at positive reals) excludes μ ≡ 0; otherwise equivalent to the usual BBL definition for nonnegative coefficients.
- `IsHomogeneousSR d μ` (docs/research/IntervalUrns/RealStablePolyaSchur.lean:1151): μ ≥ 0 on d-subsets and the degree-d generating polynomial has no zero on ℍ^N.
- `IsPF2Seq w` (StronglyRayleighIntervalReport.lean:63): nonnegative, log-concave-type inequality `w i * w (j+m) ≤ w (i+m) * w j` for i ≤ j (PF₂ / no internal zeros). Interval indicators and lower-cutoff indicators are PF₂ (`isPF2Seq_interval`, `isPF2Seq_lower_cutoff`).
- `PF2RR2 d n ν`, `IntervalRR2 d n ν` (IntervalRR2.lean:52,63): every (u,v) marginal table of a PF₂- (resp. interval-) tilted count law is RR₂ (M(i₁,j₁)M(i₂,j₂) ≤ M(i₁,j₂)M(i₂,j₁) for i₁≤i₂, j₁≤j₂).
- `PF2TiltRR2 d n k` (StronglyRayleighLadder.lean:259): "rung k of the PF₂ ladder": RR₂ of every (u,v) marginal of a nonnegative real-stable degree-d symmetric tensor on n blocks when all weights are PF₂ and at most k background coordinates carry a weight that is not a Pólya–Schur multiplier (`IsPSMult d`).
- `negCovCounts m ν f g` (CoupConjectures.lean:1471): Cov_ν(f,g) ≤ 0 written without denominators.

---

### Theme 1: Closure properties and families of SR measures (infrastructure)

#### Particle–hole duality, external fields, product Bernoulli
- Statement (plain): Complementing every coordinate, tilting by positive external fields, and independent Bernoulli products all give SR measures.
- Lean: `IntervalUrns.StronglyRayleighApplications.isStronglyRayleigh_dual`, `...isStronglyRayleigh_externalField`, `...isStronglyRayleigh_product_bernoulli` (docs/research/IntervalUrns/StronglyRayleighApplications.lean); homogeneous complement `IntervalUrns.StronglyRayleighGlobalCNA.isHomogeneousSR_complement`, `...externalField_isHomogeneousSR`, `...prod_isHomogeneousSR` (StronglyRayleighGlobalCNA.lean).
- Status: Lean, kernel-checked. (Known facts, BBL 2009; re-proved from scratch.)
- Source note: docs/research/IntervalUrns/STRONGLY_RAYLEIGH_APPLICATIONS.md, STRONGLY_RAYLEIGH_GLOBAL_CNA.md.

#### Conditioning on a single coordinate preserves SR
- Statement (plain): Conditioning an SR measure on ω_y = 0 or ω_y = 1 (positive mass) is SR.
- Lean: `IntervalUrns.StronglyRayleighGoldmanBK.isStronglyRayleigh_condFalse`, `...isStronglyRayleigh_condTrue` (StronglyRayleighGoldmanBK.lean).
- Status: Lean, kernel-checked. (Classical BBL fact.)
- Source note: STRONGLY_RAYLEIGH_GOLDMAN_BK.md.

#### Symmetric Exclusion Process (SEP) preserves homogeneous SR — "elementary transposition-stability proof"
- Statement (plain): One SEP transposition step (1−p)g(x,y)+p g(y,x) maps homogeneous SR measures to homogeneous SR measures; hence every finite-time SEP from a deterministic start is SR.
- Precise: uses the characterization (x−a)(y−b)−c ≠ 0 on ℍ² ⇔ A:=−Im a ≥ 0, B:=−Im b ≥ 0, |c|−Re c ≤ 2AB, with c ↦ c + p(1−p)(a−b)².
- Lean: `IntervalUrns.StronglyRayleighGlobalCNA.sep_step_preserves_isHomogeneousSR`, `...sepChain_preserves_isHomogeneousSR`.
- Status: Lean, kernel-checked. Hypotheses: 0 ≤ p ≤ 1.
- Source note: STRONGLY_RAYLEIGH_GLOBAL_CNA.md §4.
- Literature: re-proves Borcea–Brändén–Liggett 2009 (the note says "JAMS 2009, Theorem 4.2"; STRONGLY_RAYLEIGH_GENERAL.md cites "BBL Theorem 4.2" for symmetric homogenization instead — the two notes assign the same theorem number to different results; at least one numbering is wrong; unverified which).

#### Weighted k-subsets / conditional Bernoulli are homogeneous SR
- Statement (plain): The measure T ↦ ∏_{i∈T} w_i on d-subsets (w > 0) is homogeneous SR (= competing urns / Poisson–binomial conditioned on total).
- Lean: `IntervalUrns.StronglyRayleighGlobalCNA.weightedSubset_isHomogeneousSR` (via elementary Gauss–Lucas `deriv_ne_zero_of_roots_lhp`).
- Status: Lean, kernel-checked (hypotheses d ≤ N, w_i > 0).
- Source note: STRONGLY_RAYLEIGH_GLOBAL_CNA.md.

#### Gram determinantal measures (projection DPPs, real linear matroids, USTs) are homogeneous SR
- Statement (plain): For any real d×N matrix B with some nonsingular d×d minor, μ(T) = det(B_{:,T})² is homogeneous SR.
- Lean: `IntervalUrns.StronglyRayleighApplicationsPF2.detGram_isHomogeneousSR`, `...cauchyBinet_diag` (StronglyRayleighApplicationsPF2.lean).
- Status: Lean, kernel-checked. (Classical: BBL 2009 / Lyons; elementary proof via Im(v*B diag(z) Bᵀ v) = Σ Im z_k |(Bᵀv)_k|².)
- Source note: STRONGLY_RAYLEIGH_APPLICATIONS_PF2.md §2.

#### Uniform spanning trees and regular / linear matroids as SR measures
- Statement (plain): For any finite graph with at least one spanning tree, the uniform spanning-tree measure (built from the reduced incidence matrix) is SR; the reduced incidence matrix is totally unimodular; ustMeasure is exactly the spanning-tree indicator; real-representable matroid basis measures are SR and regular (TU) matroids give the uniform basis measure.
- Lean: `IntervalUrns.StronglyRayleighFamiliesGoldmanBK.isIncidenceCol_det_mem`, `...ustMeasure_eq_one_iff_isSpanningTree`, `...ust_isStronglyRayleigh`, `...regularMatroid_uniform_on_bases`, `...linearMatroid_isStronglyRayleigh` (StronglyRayleighFamiliesGoldmanBK.lean).
- Status: Lean, kernel-checked. (Instances feed the SR-Goldman paper's application section; history: the exact spanning-tree characterization was added in PR #235, then used in `ust_goldman_conjecture` in PR #236.)
- Source: Lean docstring only (no dedicated note).

#### Tensor polarization (iterated Grace–Walsh–Szegő)
- Statement (plain): Every nonnegative real-stable symmetric tensor T ∈ SymTensor(d,n) polarizes to a degree-d homogeneous SR measure on Fin(n·d) whose n blocks of size d reproduce the tensor's count law.
- Lean: `IntervalUrns.StronglyRayleighDeg3AllNPF2.polarSetMeasure_isHomogeneousSR` (StronglyRayleighDeg3AllNPF2.lean); GWS on ℍ: `IntervalUrns.StronglyRayleighGeneral.grace_walsh_szego_uhp` (StronglyRayleighGeneral.lean).
- Status: Lean, kernel-checked. (GWS is classical; proved here from an algebraic disk identity.)
- Source note: STRONGLY_RAYLEIGH_DEG3_ALLN_PF2.md, STRONGLY_RAYLEIGH_GENERAL.md.

#### Block-encoding lemma
- Statement (plain): Every homogeneous SR measure partitioned into n blocks encodes as a nonnegative real-stable symmetric tensor whose count law is d!·(block-count law).
- Lean: `IntervalUrns.StronglyRayleighLadder.srBlockLaw_tensor_encoding` (StronglyRayleighLadder.lean).
- Status: Lean, kernel-checked.

---

### Theme 2: Homogenization — lifting to general (non-homogeneous) SR measures

#### Single-variable homogenization (two independent formalizations)
- Statement (plain): If μ is SR on {0,1}^N then H(z,w) = Σ_ω μ(ω) z^ω w^{N−|ω|} is real stable (BBL Prop. 4.1 / "Homogenization Theorem").
- Lean: `IntervalUrns.StronglyRayleighHomogenization.isStronglyRayleigh_homog_ne_zero` (StronglyRayleighHomogenization.lean, PR #210; Gårding hyperbolicity + clopen root-persistence argument) and `IntervalUrns.StronglyRayleighGeneral.homogPoly_ne_zero_uhp` (StronglyRayleighGeneral.lean, PR #213; Gårding transfer + Cauchy root bound + Bolzano–Weierstrass, using only FTA).
- Status: Lean, kernel-checked. (Known theorem, BBL 2009; re-proved twice, independently, in two files one day apart — redundancy.)
- Source note: STRONGLY_RAYLEIGH_GENERAL.md; StronglyRayleighHomogenization.lean docstring.

#### Symmetric homogenization (BBL "Theorem 4.2" per the note)
- Statement (plain): For SR μ on {0,1}^N, its symmetric homogenization on Fin(2N) (mass μ(left part)/binom(N, N−|left|)) is homogeneous SR of degree N.
- Lean: `IntervalUrns.StronglyRayleighGeneral.symHomog_isHomogeneousSR`.
- Status: Lean, kernel-checked. (Known result; numbering "Theorem 4.2" as stated by the note, unverified.)

#### Lifts to all general SR measures
- Statement (plain): (a) every general SR measure is negatively associated (BBL "Theorem 4.9" per note); (b) conditioning on |S| = k gives homogeneous SR (BBL "Cor. 4.18" per note); (c) conditioning on an arbitrary interval report L ≤ |S∩R| ≤ U, or tilting |S∩R| by any PF₂ weight, preserves full NA on [N]∖R; (d) for any 2-block partition, the 3-coordinate count law (|S∩B₀|, |S∩B₁|, N−|S|) is PF2RR2.
- Lean: `IntervalUrns.StronglyRayleighGeneral.generalSR_unconditional_NA`, `...generalSR_slice_isHomogeneousSR`, `...generalSR_interval_full_NA` / `...generalSR_pf2_full_NA`, `...generalSR_2block_pf2RR2` / `...generalSR_2block_intervalRR2`; parallel versions `IntervalUrns.StronglyRayleighHomogenization.srGeneral_pf2_block_rr2`, `...srGeneral_interval_block_cna`, `...srGeneral_2block_and_total_simultaneous_interval_cna`.
- Status: Lean, kernel-checked. (a), (b) are re-proofs of known BBL results; (c), (d) are the repo's extensions (one conditioning block R; NA on complement of R).
- Source note: STRONGLY_RAYLEIGH_GENERAL.md.

---

### Theme 3: Single-block cutoffs and PF₂ / interval reports (one conditioning block)

#### Upper-cutoff negative correlation (via particle–hole duality)
- Statement (plain): For any SR μ, any R, and e ≠ f ∉ R, conditioning on |T∩R| ≤ |R|−1 (i.e. R ⊄ T) keeps e and f negatively correlated.
- Precise: Z(0,0)Z(1,1) ≤ Z(1,0)Z(0,1) where Z(b_e,b_f) = μ-mass of {ω_e=b_e, ω_f=b_f, ∃r∈R ω_r=0}; hypothesis: positive mass on {e,f ∈ T, R ⊆ T}.
- Lean: `IntervalUrns.StronglyRayleighApplications.stronglyRayleigh_measure_upper_cutoff_neg_corr`; external-field versions `...stronglyRayleigh_externalField_lower_cutoff_neg_corr`, `...stronglyRayleigh_externalField_upper_cutoff_neg_corr`.
- Status: Lean, kernel-checked (with a mild positivity hypothesis, later removed in `IntervalUrns.StronglyRayleighFamiliesGoldmanBK.stronglyRayleigh_k_upper_cutoffs_neg_corr`).
- Source note: STRONGLY_RAYLEIGH_APPLICATIONS.md §2. This is the k = 1 case of Goldman's conjecture setting (Goldman proved k ≤ 2 for DPPs); depends on the lower-cutoff theorem of StronglyRayleighLowerCutoff.lean (other part).

#### Covariance-contraction inequality and zero-shift rigidity
- Statement (plain): For SR μ and e,f ∉ R, conditioning on T∩R = ∅ raises both marginals, keeps both covariances ≤ 0, and the change in √(−Cov) is controlled by the marginal shifts; if a marginal does not move, the covariance does not move.
- Precise: with p = unconditioned, p⁰ = conditioned on T∩R=∅: p_e ≤ p⁰_e, p_f ≤ p⁰_f, −Cov ≥ 0 both, and (√(−Cov⁰(X_e,X_f)) − √(−Cov(X_e,X_f)))² ≤ (p⁰_e − p_e)(p⁰_f − p_f). Rigidity: p⁰_e = p_e ⇒ Cov⁰ = Cov. Interval version for any two external-field strengths t₀ < t₁ (stated for a 3-variable multiaffine real-stable polynomial family).
- Lean: `IntervalUrns.StronglyRayleighApplications.stronglyRayleigh_covariance_contraction`, `...stronglyRayleigh_zero_shift_cov_invariance`, `...stronglyRayleigh_contraction_on_interval`.
- Status: Lean, kernel-checked. (Presented as new; built on the Möbius/Rayleigh-variance contraction of MobiusRayleighContraction.lean, PR #188, other part. No literature claim of prior art checked.)
- Source note: STRONGLY_RAYLEIGH_APPLICATIONS.md §3.

#### Worked example: uniform 2-of-4 (2-particle SEP stationary state)
- Statement (plain): For uniform 2-subsets of 4 with e=0, f=1, R={2,3}, conditioning on |T∩R| ≥ 1 gives counts (1,2,2,0) (strict RR₂) and contraction (0 − √(1/12))² = 1/12 < 1/4.
- Lean: `IntervalUrns.StronglyRayleighApplications.uniform_2_of_4_lower_cutoff_worked_example`.
- Status: Lean, kernel-checked (finite instance / specific numbers).
- Source note: STRONGLY_RAYLEIGH_APPLICATIONS.md §4.

#### Single-block PF₂ block-count CNA and stochastic dominance (homogeneous SR)
- Statement (plain): For homogeneous SR μ, disjoint blocks U,V,R,S, any PF₂ weight on |T∩R| (incl. any interval report L ≤ |T∩R| ≤ U), and monotone f,g: Cov(f(|T∩U|), g(|T∩V|)) ≤ 0, and the conditional law of |T∩V| given |T∩U| = i is stochastically decreasing in i.
- Precise: elements outside U∪V∪R∪S get weight 0 (S plays the role of free background).
- Lean: `IntervalUrns.StronglyRayleighApplicationsPF2.stronglyRayleigh_pf2_block_cna`, `...stronglyRayleigh_pf2_stoch_dom`, `...stronglyRayleigh_interval_stoch_dom`; corollaries `...sep_interval_stoch_dom`, `...externalField_interval_block_cna`, `...detGram_interval_block_cna`, `...detGram_interval_stoch_dom`.
- Status: Lean, kernel-checked. Depends on `stronglyRayleigh_pf2_block_rr2` (StronglyRayleighIntervalReport.lean, PR #196; other part).
- Source note: STRONGLY_RAYLEIGH_APPLICATIONS_PF2.md §1–2.

#### Lower-cutoff global RR₂ with simultaneous Pólya–Schur tilts; lower/upper-cutoff block-count CNA
- Statement (plain): For a nonnegative real-stable tensor, a soft lower cutoff on one block r₀ (weight α ∈ [0,1] on B_{r₀}=0) combined with Pólya–Schur multiplier tilts on all other background blocks gives RR₂ for all minors; consequently, for homogeneous SR μ, Cov(f(|T∩U|), g(|T∩V|) | T∩R ≠ ∅) ≤ 0 and stochastic dominance; the upper cutoff R ⊄ T analogue holds by complementation.
- Lean: `IntervalUrns.StronglyRayleighGlobalCNA.stronglyRayleigh_lower_cutoff_global_rr2`, `...stronglyRayleigh_lower_cutoff_block_cna`, `...stronglyRayleigh_lower_cutoff_stoch_dom`, `...stronglyRayleigh_upper_cutoff_block_cna`; SEP / weighted-subset instances `...sep_lower_cutoff_block_cna`, `...weightedSubset_lower_cutoff_block_cna`.
- Status: Lean, kernel-checked. Background tilts restricted to `factorMult` (Pólya–Schur multipliers: exact pins, length-2 intervals, external fields), not general PF₂.
- Source note: STRONGLY_RAYLEIGH_GLOBAL_CNA.md. Literature: note says the upper-cutoff block CNA "strictly generalizes" Goldman's Theorem 1 (arXiv:2005.12824) from single-element DPP statements to block counts on homogeneous SR measures (claim not independently checked).

---

### Theme 4: Multi-block simultaneous conditioning — the PF₂ ladder

#### PF₂ ladder rungs k = 0, 1 and the conditional meta-theorem
- Statement (plain): Rung 0 (all background weights Pólya–Schur) and rung 1 (one arbitrary PF₂ background weight) hold for all d, n; and if rung n−2 holds for (d, n), then full simultaneous PF₂ / arbitrary-interval CNA holds on all n blocks.
- Lean: `IntervalUrns.StronglyRayleighLadder.pf2TiltRR2_zero`, `...pf2TiltRR2_one`, `...tensor_pf2_cna_of_pf2TiltRR2`, `...srBlockLaw_pf2_cna_of_pf2TiltRR2`.
- Status: rungs 0, 1: Lean, kernel-checked. Meta-theorem: Lean, kernel-checked (conditional: assumes `PF2TiltRR2 d n (n-2)` as hypothesis `hrung`).
- Source: StronglyRayleighLadder.lean docstring (PR #203; architecture credited to a "PR #200 toolkit review").

#### Unconditional 3-block simultaneous interval / PF₂ CNA (all degrees)
- Statement (plain): For every homogeneous SR measure and every 3-block partition, three simultaneous arbitrary interval reports (or PF₂ tilts) on the three block counts preserve full negative association.
- Lean: `IntervalUrns.StronglyRayleighLadder.tensor_3block_simultaneous_pf2_cna`, `...stronglyRayleigh_3block_simultaneous_pf2_cna`, `...stronglyRayleigh_3block_simultaneous_interval_cna`.
- Status: Lean, kernel-checked (n = 3 ⇒ rung n−2 = 1).

#### Degree 3, all n: interval version (PR #214) then PF₂ version (PR #232)
- Statement (plain): For every degree-3 homogeneous SR measure and any number n of blocks, simultaneous arbitrary interval reports — and more generally arbitrary PF₂ tilts on every block — preserve full negative association of the block counts.
- Precise: `PF2TiltRR2 3 n (n−2)` for all n; `PF2RR2 3 n` for every degree-3 nonnegative real-stable tensor and every degree-3 homogeneous SR block law; `negCovCounts 3` for local monotone tests on disjoint block sets I, J.
- Lean: interval: `IntervalUrns.StronglyRayleighDeg3AllN.tensor_deg3_all_n_interval_rr2`, `...srBlockLaw_deg3_all_n_intervalRR2`, `...stronglyRayleigh_deg3_all_n_simultaneous_interval_cna` (StronglyRayleighDeg3AllN.lean); PF₂: `IntervalUrns.StronglyRayleighDeg3AllNPF2.pf2TiltRR2_deg3_all_n`, `...tensor_deg3_all_n_pf2RR2`, `...srBlockLaw_deg3_all_n_pf2RR2`, `...stronglyRayleigh_deg3_all_n_simultaneous_pf2_cna` (StronglyRayleighDeg3AllNPF2.lean).
- Status: Lean, kernel-checked (genuinely all n; restricted to degree d = 3). Degree 2 analogue `pf2TiltRR2_deg2_all_n` is in StronglyRayleighMultiInterval.lean (other part). For d ≥ 4, n ≥ 4 the top rung remains open (see conjectures).
- Source note: STRONGLY_RAYLEIGH_DEG3_ALLN_PF2.md; StronglyRayleighDeg3AllN.lean docstring. Proof uses regularization, external-field rescaling, and reduction to the all-k Goldman multi-probe theorem on the polarized measure; full-minor upgrade via `realStable_deg3_rr2_of_minor01` (NonPolyaSchur.lean). The goldman_bk_paper.tex draft lists this as result (iii); the superseding SR-Goldman paper only "describes" it (see methodology).

#### Non-commuting all-k unit-box RR₂ minor (derivative-rescaling reduction to degree 2)
- Statement (plain): For every homogeneous SR measure of degree m+2 and every n-block partition, when all n−2 background blocks are restricted to unit-width windows [L_r, L_r+1] with i₁+j₁+Σ L_r = m, the single adjacent minor M(i₁,j₁)M(i₁+1,j₁+1) ≤ M(i₁+1,j₁)M(i₁,j₁+1) holds.
- Precise: special case d=4, n=4, background windows [1,2]×[1,2], minor (0,0)<(1,1): `stronglyRayleigh_deg4_4block_12_12_minor`.
- Lean: `IntervalUrns.StronglyRayleighAllKBoxes.tensor_allK_unitBox_rr2_minor`, `...stronglyRayleigh_allK_unitBox_rr2_minor`, `...stronglyRayleigh_deg4_4block_12_12_minor` (StronglyRayleighAllKBoxes.lean).
- Status: Lean, kernel-checked. Scope gap vs. headline ("breaks the non-commuting k ≥ 2 barrier for all d ≥ 4"): Lean proves only the one adjacent minor whose upper corner sits on the top simplex hyperplane (all background counts at their lower ends L_r), unit-width windows only — not full IntervalRR2.
- Source note: STRONGLY_RAYLEIGH_ALL_K_BOXES.md. Mechanism: positive perturbation P(z+εΣz), iterated derivatives (Gauss–Lucas), coordinate rescaling by 1/(L_r+1), degree-2 engine, exact factorial cancellation; then ε→0.

#### Weighted k-subsets (competing urns / conditional Bernoulli): any number of simultaneous PF₂ / interval reports
- Statement (plain): For product-weight measures conditioned on |T| = d, arbitrarily many simultaneous interval reports L_r ≤ |T∩R_r| ≤ U_r on disjoint blocks preserve block-count CNA and stochastic dominance between two further blocks U, V.
- Precise: M(i,j) = e_i(w_U) e_j(w_V) H(d−i−j) with H = convolution over r of (e_•(w_{R_r})·w_r); PF₂ closed under products (`isPF2Seq_mul`) and convolution (`isPF2Seq_conv`, Schoenberg/Karlin–Proschan), elementary symmetric sequences are PF₂ (`elemSym_isPF2Seq`, Newton).
- Lean: `IntervalUrns.StronglyRayleighApplicationsPF2.weightedSubset_multi_pf2_global_rr2`, `...weightedSubset_multi_interval_block_cna`, `...weightedSubset_multi_interval_stoch_dom`, `...isPF2Seq_conv`.
- Status: Lean, kernel-checked. Note: the probes are two blocks U, V (count statistics), not general monotone functions of all coordinates. This is a special case of / close to the interval-urn paper's setting (other summary) — do not double count.
- Source note: STRONGLY_RAYLEIGH_APPLICATIONS_PF2.md §3.

---

### Theme 5: Goldman's conjecture and BK for SR measures (main results of the SR-Goldman paper — listed for Lean bookkeeping only)

These are summarized elsewhere (docs/research/StronglyRayleighGoldman/paper.tex). One line each:
- All-k soft lower-cutoff RR₂ and Goldman's conjecture (single elements e,f; any k disjoint R_i; α ∈ [0,1]^k two-level weights): `IntervalUrns.StronglyRayleighGoldmanAllK.stronglyRayleigh_all_k_soft_lower_cutoff_rr2`, `...stronglyRayleigh_goldman_conjecture_all_k`, induction `...all_k_sr_induction` (StronglyRayleighGoldmanAllK.lean, PR #226). Status: Lean, kernel-checked. Feeds paper main theorem.
- Multi-probe (block counts |ω∩A|, |ω∩B|) all-minor RR₂ and monotone negative covariance: `IntervalUrns.StronglyRayleighGoldmanAllKMultiProbe.stronglyRayleigh_all_k_pf2_multiProbe_rr2`, `...stronglyRayleigh_goldman_all_k_multiProbe_rr2`, `...stronglyRayleigh_all_k_pf2_negCov`, `...stronglyRayleigh_goldman_all_k_negCov` (PR #229). Status: Lean, kernel-checked. Naming caveat: "pf2" in these names refers only to the two-level soft-cutoff weights, not general PF₂ sequences (the ALL_K note and the superseded draft both say so).
- Goldman reduction principle (single-point ⇒ set version): `IntervalUrns.StronglyRayleighGoldmanBK.sr_goldman_reduction_principle` (conditional: takes the single-point statement for |ℱ| ≤ k as hypothesis `hpt`). Status: Lean, kernel-checked (conditional by design).
- Set version of Goldman's conjecture, all finite pairwise-disjoint families: `IntervalUrns.StronglyRayleighGoldmanBK.sr_goldman_cond_ineq_all_k` and `IntervalUrns.StronglyRayleighGoldmanBKAllK.sr_goldman_cond_ineq_all_k`, `...sr_point_neg_corr_avoidAll_all_k`. Status: Lean, kernel-checked.
- BK inequality for increasing events generated by subfamilies of one pairwise-disjoint family (Goldman 2023 route via Loomis–Whitney, self-BK, two-event induction): `IntervalUrns.StronglyRayleighGoldmanBK.stronglyRayleigh_bk_disjoint_sets`, `IntervalUrns.StronglyRayleighGoldmanBKAllK.stronglyRayleigh_bk_disjoint_sets_all_k` (+ `goldman_loomis_whitney(_all_k)`, `goldman_self_bk(_all_k)`, `goldman_two_event_bk_cond(_all_k)`). Status: Lean, kernel-checked. Two parallel copies exist (BK file was upgraded in place by PR #227 while BKAllK, PR #228, did the same independently).
- Unconditional k-cutoff corollaries (no `MissesAtMostOne`/positivity hypotheses) and family instances: `IntervalUrns.StronglyRayleighFamiliesGoldmanBK.stronglyRayleigh_k_lower_cutoffs_neg_corr`, `...stronglyRayleigh_k_upper_cutoffs_neg_corr`, `...ust_goldman_conjecture_all_k`, `...ust_bk_disjoint_sets_all_k`, `...linearMatroid_goldman_conjecture_all_k`, `...sep_goldman_conjecture_all_k`, `...detGram_bk_disjoint_sets_all_k`. Status: Lean, kernel-checked. Supersedes hypotheses of RayleighKCutoffs.lean (other part).

---

### Side artifact: docs/research/IntervalUrns/goldman_bk_paper.tex (+ goldman_bk_paper.pdf)

An earlier amsart draft ("Goldman's conjecture and the van den Berg–Kesten inequality for disjoint-set events on Strongly Rayleigh measures", authors "Lead Authors" and Aviad Rozenhek; added PR #231, touched by #234). It claims: the all-k multi-probe RR₂/negative-covariance theorem for SR measures; consequences (i) set-version Goldman inequality for arbitrary finite disjoint families, (ii) BK for disjoint-set increasing events on all SR measures, (iii) all-n degree-3 PF₂ CNA via tensor polarization; with a Lean section. It now carries a boxed "Superseded" banner stating: superseded by docs/research/StronglyRayleighGoldman, which contains all its results with complete proofs except the degree-3 theorem (only described there); and three inaccuracies — (1) Theorem "allk" weights are called PF₂ but only two-level α ∈ [0,1]^k weights are proved; (2) Lean name `stronglyRayleigh_all_k_pf2_rr2` in its table is now `stronglyRayleigh_all_k_soft_lower_cutoff_rr2`; (3) the title given for its reference [Cha25] is not the title of arXiv:2509.06273. Status of contents: as in Theme 5 / Theme 4 (Lean, kernel-checked); the draft itself is a paper with self-declared errors.

---

### Conjectures / open questions (from these notes)

1. Top rung of the PF₂ ladder for d ≥ 4: `PF2TiltRR2 d n k` for k ≥ 2 (equivalently full simultaneous PF₂/interval CNA on n ≥ 4 blocks of a degree-d ≥ 4 homogeneous SR measure). Self-posed (StronglyRayleighLadder.lean docstring: "k = 2 (open; contains Goldman's Theorem 3) and k ≥ 3 (open; contains Goldman's conjecture)"). Known: proved for d = 2 (StronglyRayleighMultiInterval.lean, `pf2TiltRR2_deg2_all_n`) and d = 3 (`pf2TiltRR2_deg3_all_n`, PR #232); the Goldman-type two-level soft cutoffs on any number of blocks are proved (StronglyRayleighGoldmanAllK.lean); for d ≥ 4 only the unit-box adjacent minor (StronglyRayleighAllKBoxes.lean) is proved. Status: conjecture (self-posed), open. (The docstring's identification of rung k ≥ 3 with "Goldman's conjecture" is loose: the Goldman case is now proved without resolving the general rung.)
2. "Frontier B" (STRONGLY_RAYLEIGH_ALL_K_BOXES.md §4): (a) wider non-commuting background intervals U_r − L_r ≥ 2 with L_r ≥ 1, e.g. d=4, n=4, windows [1,4]×[1,4], minor (0,0)<(1,1) — the derivative-rescaling trick leaves a diagonal under-weighting factor (L_r+2)/(2(L_r+1)) (= 3/4 at L_r = 1); the note calls this "Goldman's Theorem 3" (loose label; unverified). Open, self-posed. (b) General non-indicator PF₂ weights at d = 3, n ≥ 4 — subsequently resolved by StronglyRayleighDeg3AllNPF2.lean (PR #232).
3. Multiple simultaneous lower cutoffs / higher thresholds for general SR (STRONGLY_RAYLEIGH_GLOBAL_CNA.md "Open Frontier"): (a) k ≥ 2 simultaneous T∩R_i ≠ ∅ — later resolved for 2×2 single-element tables and block-count probes (StronglyRayleighGoldmanAllK / AllKMultiProbe; the note text predates this); (b) higher thresholds |T∩R| ≥ 2: for a single block, covered later by the PF₂ single-block theorems (`stronglyRayleigh_pf2_block_cna`, since lower-cutoff indicators are PF₂); several simultaneous higher thresholds on d ≥ 4 measures remain open (= item 1). The note also records "k ≥ 3 is Goldman's open conjecture" for DPPs — literature conjecture (Goldman, arXiv:2005.12824), claimed proved by the repo for SR measures (main paper).
4. Hypothesis (self-posed, speculative): "the true general mechanism is Lorentzian / Hodge–Riemann rather than strictly stability-based" (STRONGLY_RAYLEIGH_ALL_K_BOXES.md §3), based on numerical non-violations for Fano F₇ and Vámos V₈ basis measures. Numerical evidence only. CAUTION: the note calls V₈ "non-SR"; the Vámos matroid is known to have the half-plane property (Wagner–Wei, arXiv:0709.1269 — see §VII.b item 22; not fully verified), which would make its uniform basis measure SR; this part of the note is likely wrong and should be checked before citing.

### Counterexamples / disproved claims

1. Full-configuration downward stochastic coupling under upper-threshold block conditioning fails ("Barrier 2"): on the rank-2 SR measure (z₀+z₃)(z₁+z₂), P(2 ∈ S | 0 ∈ S, X_R ≤ 1) = 1.0 > 0.5 (STRONGLY_RAYLEIGH_ALL_K_BOXES.md §3). A related cross-cut positive-correlation barrier on the same measure with R={2,3} is formalized as `barrier_in_out_positive_corr` in StronglyRayleighIntervalNA.lean (other part's scope). Status: disproved (counterexample: (z₀+z₃)(z₁+z₂)).
2. Diagonal "Witten/Helffer–Sjöstrand" tilting is not covariance-monotone on discrete SR measures: d=4, n=4 non-commuting detGram with [1,2]×[1,2] gave Cov_tilted > Cov_untilted in 7/200 random cases (Cov_tilted > 0 in 0/200). Status: numerical/exact computation evidence only (no script in repo found).
3. Convex-mixture (Marcus–de Oliveira commuting hull) route ruled out structurally: RR₂ is a quadratic minor inequality not closed under convex mixtures (0/300 violations numerically, but the transfer argument is invalid). Status: remark, no Lean.

### Methodology / process remarks

- Rapid PR cadence: these 14 Lean files were added in PRs #191–#232 over 2026-12-08 to 2026-12-09 (git log), each note carrying its own "build + #print axioms" verification paragraph.
- Dead-end exploration recorded: STRONGLY_RAYLEIGH_ALL_K_BOXES.md §3 lists four candidate mechanisms "guided by docs/lefttosolve and lefttosolve.com" (Witten/Helffer–Sjöstrand tilting, strong stochastic coupling, Marcus–de Oliveira commuting hull, Lorentzian/tropical M-convexity), each with randomized test counts and the reason it was dropped, before the derivative-rescaling reduction was found.
- Incremental scope growth and corrections in the Goldman/BK line: StronglyRayleighGoldmanBK.lean was first committed as "BK for ≤5 disjoint-set events" (PR #225), then upgraded to arbitrary k after PR #226 (PR #227), while PR #228 added a parallel StronglyRayleighGoldmanBKAllK.lean (STRONGLY_RAYLEIGH_GOLDMAN_BK_ALL_K.md still describes "removing the |ℱ| ≤ 3 / ≤ 5 cap"). PR #230 "fix naming/docs" renamed `stronglyRayleigh_all_k_pf2_rr2` → `stronglyRayleigh_all_k_soft_lower_cutoff_rr2` and added the clarification that α are two-level weights, not general PF₂; STRONGLY_RAYLEIGH_GOLDMAN_ALL_K_MULTIPROBE.md still cites the old name (stale reference). PRs #235/#236 added the exact spanning-tree characterization and switched `ust_goldman_conjecture` to a purely graph-theoretic hypothesis.
- Superseded draft with self-declared errors: goldman_bk_paper.tex banner (see side-artifact section) — overstated PF₂ generality, stale Lean name, wrong title for a cited arXiv paper.
- Redundant re-proofs: BBL homogenization was formalized twice independently (StronglyRayleighHomogenization.lean PR #210; StronglyRayleighGeneral.lean PR #213); BK/Goldman set version exists in two files.
- Prose-vs-Lean gaps to watch: ALL_K_BOXES headline ("breaks the non-commuting k ≥ 2 barrier for all d ≥ 4") vs. the single adjacent top-hyperplane minor actually proved; multiprobe "PF₂ cube" naming vs. two-level weights; inconsistent BBL theorem numbering (4.2) across notes; Vámos "non-SR" claim likely incorrect.
- Notes use heavy promotional language ("GRAND", "breaks through", "EVERY") in docstrings; the Lean statements are the reliable record.

## IV. Strongly Rayleigh measures, group B: lower cutoffs (Goldman type), interval/PF₂ reports, structural results; StronglyRayleighGoldman README

Scope: `docs/research/IntervalUrns/STRONGLY_RAYLEIGH_{GOLDMAN_THREE_BLOCKS, GOLDMAN_TWO_BLOCKS, INTERVAL_NA, INTERVAL_REPORT, LOWER_CUTOFF, MULTI_INTERVAL, SYNTHESIS, TRUNCATION, TWO_BLOCKS_MULTIPROBE, TWO_BLOCKS_NEGCOV}.md`, their `.lean` companions, and `docs/research/StronglyRayleighGoldman/README.md`.

Status convention (see §0): every declaration below was grep-confirmed to exist as `theorem`/`lemma`/`def` in the named file; all these files are built by `tools/mathlib/verify.py` (research lib) and audited (axiom whitelist + kernel replay); CI green at f2ad459, no `.lean` change since. Hence "Lean, kernel-checked" unless refined.

Two definitions matter for every item:
- `IsStronglyRayleigh n μ` (`docs/research/IntervalUrns/MobiusRayleighContraction.lean`): μ ≥ 0 on `Fin n → Bool` and the multiaffine generating polynomial is nonvanishing on (ℍ ∪ ℝ_{>0})ⁿ. (Equivalent to the usual "real stable, nonnegative, not identically zero"; excludes μ ≡ 0.) Covers non-homogeneous measures.
- `IsHomogeneousSR d μ` (`docs/research/IntervalUrns/RealStablePolyaSchur.lean`): μ ≥ 0 on d-subsets and `srPoly d μ` nonvanishing on ℍᴺ.
- `IsPF2Seq w` (`StronglyRayleighIntervalReport.lean`): w ≥ 0 and w(i)·w(j+m) ≤ w(i+m)·w(j) for i ≤ j (log-concave, no internal zeros). Interval indicators 1_{L≤k≤U} are PF₂ (`isPF2Seq_interval`).
- "Block-count CNA" (`negCovCounts`, `localTest`): negative covariance of monotone functions of disjoint sets of *block counts* — NA at the count level, not for arbitrary increasing functions of the configuration.

---

### 1. Goldman-type conditioning on "R_i hit" events (lower cutoffs |ω∩R_i| ≥ 1)

#### 1.1 Single lower cutoff (k = 1), all homogeneous SR measures, all degrees
- Statement (plain): For every homogeneous strongly Rayleigh measure, conditioning on "the random set meets R" (or any down-weighting α ≤ 1 of "misses R") keeps any two outside elements e, f negatively correlated.
- Statement (precise): μ homogeneous SR on d-subsets of [N]; e≠f ∉ R; S background disjoint; weight w(T)=1_{T⊆{e,f}∪R∪S}·(α if T∩R=∅ else 1), α ≤ 1. Then p₀₀p₁₁ ≤ p₁₀p₀₁ and p₁₁·Z ≤ (p₁₀+p₁₁)(p₀₁+p₁₁).
- Lean: `IntervalUrns.StronglyRayleighLowerCutoff.stronglyRayleigh_lower_cutoff_neg_corr`, `…stronglyRayleigh_tensor_lower_cutoff_rr2` (symmetric-tensor, n ≥ 3 blocks form), `…realStable_bivar_lower_cutoff_rr2` (docs/research/IntervalUrns/StronglyRayleighLowerCutoff.lean)
- Status: Lean, kernel-checked. (Homogeneous only; α is any real ≤ 1, not only [0,1].)
- Source note: docs/research/IntervalUrns/STRONGLY_RAYLEIGH_LOWER_CUTOFF.md
- Literature link: note says it extends Goldman arXiv:2005.12824 Theorem 1 (determinantal processes, k = 1; equivalence via particle–hole duality) to all homogeneous SR measures; superseded in generality by the paper's all-k theorem.

#### 1.2 Bivariate real-stable lower-cutoff RR₂ (general polynomial form)
- Statement (plain): For a real-stable polynomial a(t)+b(t)x+c(t)y+d(t)xy with degree constraints, the "evaluate at 1 minus (1−α)·evaluate at 0" functional preserves the Rayleigh (RR₂) inequality.
- Statement (precise): a ≥ 0 coefficients, deg a = d, a(0) > 0, a has no ℍ-roots, deg b, deg c < d, deg dd ≤ d−2, α ≤ 1 ⇒ (a(1)−(1−α)a(0))(dd(1)−(1−α)dd(0)) ≤ (b(1)−(1−α)b(0))(c(1)−(1−α)c(0)).
- Lean: `IntervalUrns.StronglyRayleighLowerCutoff.realStable_bivar_lower_cutoff_rr2`; ingredients `diag_complex_lower_cutoff_sos_id`, `nonneg_poly_eq_normSq_eval` (nonneg real polynomial = |p(t)|², p ∈ ℂ[t]), `realStable_bivar_simple_rr2`, `nuijIter_simple_neg_roots`, `laguerre_strict_of_splits` (same file)
- Status: Lean, kernel-checked.
- Source note: STRONGLY_RAYLEIGH_LOWER_CUTOFF.md §3
- Literature link: note's stated method avoids Helton–Vinnikov / Buckley–Košir; builds an explicit diagonal complex Hermitian determinantal representation of the degree-≤1-in-(x,y) truncation; uses Nuij's operator (1+ε∂_t)^d for root separation; cites Brändén 2011 (no determinantal representations in ≥3 variables in general).

#### 1.3 Two blocks (k = 2), full [0,1]² PF₂ square, ALL SR measures (incl. non-homogeneous)
- Statement (plain): For every strongly Rayleigh measure and two disjoint blocks R₁, R₂, weighting "misses R_i" by α_i ∈ [0,1] keeps e, f negatively correlated (RR₂); α₁=α₂=0 is Goldman's Theorem 3 for all SR measures.
- Statement (precise): p_{b_e b_f}(α₁,α₂)=Σ_{ω: ω_e=b_e, ω_f=b_f} μ(ω)·Π_r (1 if ω∩R_r≠∅ else α_r); then p₀₀p₁₁ ≤ p₁₀p₀₁.
- Lean: `IntervalUrns.StronglyRayleighGoldmanTwoBlocks.stronglyRayleigh_two_blocks_pf2_rr2`, `…stronglyRayleigh_goldman_theorem3`, engine `…srA1Root_mono_insert` / `…srA1Root_mono_union`, `…srRayleigh_all_real` (Rayleigh inequality at all real points incl. negative coordinates) (docs/research/IntervalUrns/StronglyRayleighGoldmanTwoBlocks.lean)
- Status: Lean, kernel-checked.
- Source note: docs/research/IntervalUrns/STRONGLY_RAYLEIGH_GOLDMAN_TWO_BLOCKS.md
- Literature link: Goldman arXiv:2005.12824 Thm 3 (determinantal only; note says Goldman's proof uses the CS decomposition for two subspaces — unverified characterization). Precursor of the paper's root-monotonicity induction ("larger/smaller root of a quadratic" carried along); feeds paper main theorem (k=2 rung).

#### 1.4 Three blocks (k = 3), full [0,1]³ PF₂ cube, ALL SR measures
- Statement (plain): Same as 1.3 with three disjoint blocks; α=0 gives Goldman's conjecture for k = 3 for every SR measure.
- Lean: `IntervalUrns.StronglyRayleighGoldmanThreeBlocks.stronglyRayleigh_three_blocks_pf2_rr2`, `…stronglyRayleigh_goldman_conjecture_k3`, `…srEvalC_real_spec_ne_zero` (real specialization of a subset of variables of an SR polynomial, incl. negative reals, preserves ℍ-nonvanishing unless identically zero), `…srA2Root_mono_union` (docs/research/IntervalUrns/StronglyRayleighGoldmanThreeBlocks.lean)
- Status: Lean, kernel-checked. Superseded by the all-k result (paper main theorem; Lean in StronglyRayleighGoldmanAllK.lean, outside this part).
- Source note: docs/research/IntervalUrns/STRONGLY_RAYLEIGH_GOLDMAN_THREE_BLOCKS.md
- Literature link: Goldman arXiv:1905.03579 Conjecture 1 (k = 3 case); uses `stronglyRayleigh_lower_cutoff_rr2` from MobiusRayleighContraction.lean.

#### 1.5 Two blocks, multi-element probes, all minors (RR₂ of the count table), ALL SR measures
- Statement (plain): Under the two-block α-weighting, the joint table of (|ω∩A|, |ω∩B|) for disjoint probe blocks A, B is RR₂ (all 2×2 minors i₁≤i₂, j₁≤j₂), for every SR measure.
- Statement (precise): M(i,j)=Σ_{|ω∩A|=i,|ω∩B|=j} μ(ω)·Π_{r=1,2}(1 if ω∩R_r≠∅ else α_r) satisfies M(i₁,j₁)M(i₂,j₂) ≤ M(i₁,j₂)M(i₂,j₁).
- Lean: `IntervalUrns.StronglyRayleighTwoBlocksMultiProbe.stronglyRayleigh_two_blocks_pf2_multiProbe_rr2`, `…stronglyRayleigh_goldman_theorem3_multiProbe_rr2`; tools `…srFullPos` (strictly positive SR perturbation), `…isStronglyRayleigh_symBlock_of_pos` (block symmetrization via Grace–Walsh–Szegő), `…rr2_box_of_pos_adjacent` (docs/research/IntervalUrns/StronglyRayleighTwoBlocksMultiProbe.lean)
- Status: Lean, kernel-checked.
- Source note: docs/research/IntervalUrns/STRONGLY_RAYLEIGH_TWO_BLOCKS_MULTIPROBE.md
- Literature link: extends Goldman Thm 3 (determinantal, single elements) — related to the paper's Theorem 3.6 "counts in two sets" (per StronglyRayleighGoldman/README.md); exact correspondence not checked.

#### 1.6 Two blocks, multi-probe negative covariance of monotone count functions
- Statement (plain): Under the two-block α-weighting of any SR measure, f(|ω∩A|) and g(|ω∩B|) are negatively correlated for all increasing f, g.
- Lean: `IntervalUrns.StronglyRayleighTwoBlocksNegCov.negCov_of_rr2_table` (generic: RR₂ table ⇒ negative covariance of monotone row/column functions, via the 4-fold symmetrized identity), `…stronglyRayleigh_two_blocks_pf2_negCov`, `…stronglyRayleigh_goldman_theorem3_negCov` (docs/research/IntervalUrns/StronglyRayleighTwoBlocksNegCov.lean)
- Status: Lean, kernel-checked. Caveat: docstrings say "negative association"; what is proved is negative covariance for functions of the two counts only (not full NA of the configuration).
- Source note: docs/research/IntervalUrns/STRONGLY_RAYLEIGH_TWO_BLOCKS_NEGCOV.md

#### 1.7 k simultaneous cutoffs under a "misses at most one block" hypothesis (projection DPPs, SEP)
- Statement (plain): For projection DPPs / linear matroids / spanning trees (Gram-determinant measures) and finite-time SEP, conditioning on hitting all of R_1..R_k keeps e,f negatively correlated — provided the measure gives zero mass to configurations missing two distinct blocks.
- Lean: `IntervalUrns.StronglyRayleighSynthesis.detGram_missesAtMostOne_k_lower_cutoffs_neg_corr`, `…detGram_fillsAtMostOne_k_upper_cutoffs_neg_corr`, `…sep_missesAtMostOne_k_lower_cutoffs_neg_corr` (docs/research/IntervalUrns/StronglyRayleighSynthesis.lean), wrapping `RayleighKCutoffs.stronglyRayleigh_missesAtMostOne_k_lower_cutoffs_neg_corr`
- Status: Lean, kernel-checked (conditional: assumes `MissesAtMostOne` / `FillsAtMostOne`, i.e. the excluded events are mutually exclusive, plus positivity side conditions). Gap: STRONGLY_RAYLEIGH_SYNTHESIS.md §4 table lists "Arbitrary-k Lower & Upper Cutoffs: Proved" for all families without mentioning this hypothesis. The RayleighKCutoffs.lean docstring itself says the assumption was later removed for pairwise-disjoint blocks by `StronglyRayleighGoldmanAllK`.
- Source note: STRONGLY_RAYLEIGH_SYNTHESIS.md

---

### 2. Interval reports L ≤ |T∩R| ≤ U and PF₂ weights (one non-Pólya–Schur block)

#### 2.1 Diagonal complex Hermitian PF₂ SOS identity
- Statement (plain): For det(diag(b_k+e_k t)+x uu*+y vv*), any PF₂-weighted coefficient functional M_w has a Jacobi-defect that is an explicit sum of squares, hence nonnegative.
- Statement (precise): M_w(b)M_w(c) − M_w(a)M_w(d₂) = |Σ A_i ū_i v_i|² + ½Σ_{i≠j} e_i e_j (S₁²−S₀S₂)|u_i v_j − u_j v_i|² ≥ 0, with S₁² ≥ S₀S₂ from the PF₂ "linear step".
- Lean: `IntervalUrns.StronglyRayleighIntervalReport.diag_complex_pf2_rr2`, `…isPF2Seq_linear_step`, `…isPF2Seq_backward_step`, `…smoothPF2` (docs/research/IntervalUrns/StronglyRayleighIntervalReport.lean)
- Status: Lean, kernel-checked.
- Source note: docs/research/IntervalUrns/STRONGLY_RAYLEIGH_INTERVAL_REPORT.md; also listed as standalone primitive in STRONGLY_RAYLEIGH_SYNTHESIS.md §2.

#### 2.2 Bivariate real-stable PF₂-weight RR₂
- Statement (precise): same hypotheses as 1.2 with any `IsPF2Seq w`: M_w(a)M_w(dd) ≤ M_w(b)M_w(c), M_w(P)=Σ_{m≤d} w(m)[t^m]P.
- Lean: `IntervalUrns.StronglyRayleighIntervalReport.realStable_bivar_pf2_rr2`
- Status: Lean, kernel-checked.
- Source note: STRONGLY_RAYLEIGH_INTERVAL_REPORT.md

#### 2.3 Global all-pairs RR₂ under one PF₂ block + Pólya–Schur tilts on all other blocks
- Statement (plain): For any homogeneous real-stable nonnegative symmetric tensor, a PF₂ weight on one block r₀ together with arbitrary nonnegative Pólya–Schur multipliers on the other blocks leaves the (u,v) block-count table RR₂ in all minors.
- Lean: `IntervalUrns.StronglyRayleighIntervalReport.stronglyRayleigh_pf2_global_rr2`, `…stronglyRayleigh_pf2_block_rr2`
- Status: Lean, kernel-checked.
- Source note: STRONGLY_RAYLEIGH_INTERVAL_REPORT.md

#### 2.4 Interval-report block-count CNA for all homogeneous SR measures (+ SEP, conditional Bernoulli)
- Statement (plain): Conditioning any homogeneous SR measure on an interval L ≤ |T∩R| ≤ U makes increasing functions of |T∩U| and |T∩V| (U, V disjoint from R) negatively correlated.
- Statement (precise): Cov(f(|T∩U|), g(|T∩V|) | L ≤ |T∩R| ≤ U_hi, T ⊆ U∪V∪R∪S) ≤ 0 for monotone f,g, pairwise disjoint U,V,R,S (S arbitrary background, so T ⊆ … is no real restriction when S = rest).
- Lean: `IntervalUrns.StronglyRayleighIntervalReport.stronglyRayleigh_interval_block_cna`, `…sep_interval_block_cna` (SEP modeled as a finite list of random swap steps with probabilities in [0,1] from a deterministic start), `…weightedSubset_interval_block_cna` (weights w_i > 0)
- Status: Lean, kernel-checked.
- Source note: STRONGLY_RAYLEIGH_INTERVAL_REPORT.md
- Literature link: this is the single-interval "competing urns" question for homogeneous SR measures; relation to the IntervalUrns paper's main theorem not assessed here.

#### 2.5 Full negative association on [N]∖R under any PF₂ weight / interval on R
- Statement (plain): For homogeneous SR μ and any PF₂ weight on |T∩R| (e.g. an interval indicator), the induced law of T∖R is negatively associated: increasing functions depending on disjoint I, J ⊆ [N]∖R are negatively correlated.
- Statement (precise): Z·Σ w(T) f(T∩M) g(T∩M) ≤ (Σ w(T) f(T∩M))(Σ w(T) g(T∩M)), w(T)=μ(T)w_R(|T∩R|), M=[N]∖R.
- Lean: `IntervalUrns.StronglyRayleighIntervalNA.stronglyRayleigh_pf2_full_NA`, `…stronglyRayleigh_interval_full_NA`, corollaries `…stronglyRayleigh_interval_three_block_NA` (F(|T∩U₁|,|T∩U₂|) vs G(|T∩U₃|)), `…stronglyRayleigh_interval_upper_orthant` (Z^{|A|−1} P(A⊆T) ≤ Π_{i∈A} P(i∈T)) (docs/research/IntervalUrns/StronglyRayleighIntervalNA.lean)
- Status: Lean, kernel-checked (homogeneous SR only). Note reports "235 declarations, kernel replay and axiom audit passed".
- Source note: docs/research/IntervalUrns/STRONGLY_RAYLEIGH_INTERVAL_NA.md
- Method: marginalize out R, then BBL symmetric homogenization on M and the `FederMihail.HomogeneousFamily` / `homogeneous_CNA` machinery (HomogeneousAssociation.lean). Sub-lemmas: `isPF2Seq_choose_ratio`, `choose_ratio_mono`, `ulc_variance_bound`, `stronglyRayleigh_pinned_ulc`, `newton_ulc_of_real_rooted` (Newton's ULC inequality for real-rooted polynomials via Rolle + reversal).

#### 2.6 Multi-block simultaneous PF₂/interval CNA: degree 2 (all n) and degree 3 with 4 blocks
- Statement (plain): (a) every "top-diagonal" adjacent minor (i₁+j₁+2=d) of the (u,v) table is RR₂ even with PF₂ weights on all blocks at once; (b) hence for degree-2 homogeneous SR measures, arbitrary simultaneous PF₂ weights / intervals on all n blocks give block-count CNA; (c) for degree 3 and 4 blocks, arbitrary simultaneous intervals on all four blocks give block-count CNA.
- Lean: `IntervalUrns.StronglyRayleighMultiInterval.top_diag_adjacent_rr2_all_k`, `…pf2TiltRR2_deg2_all_n` (= `PF2TiltRR2 2 n (n−2)`), `…stronglyRayleigh_deg2_all_n_pf2_cna`, `…stronglyRayleigh_deg2_all_n_interval_cna`, `…tensor_deg3_4block_interval_rr2`, `…stronglyRayleigh_deg3_4block_simultaneous_interval_cna`, `…isPSMult_exp` (docs/research/IntervalUrns/StronglyRayleighMultiInterval.lean)
- Status: Lean, kernel-checked (restricted: d = 2 any n; d = 3, n = 4 with interval indicators only, not general PF₂).
- Source note: docs/research/IntervalUrns/STRONGLY_RAYLEIGH_MULTI_INTERVAL.md
- Mechanism: "exponential tangent upper envelope" w̃(m)=w(0)(w(1)/w(0))^m is a Pólya–Schur multiplier agreeing with w on {0,1} and ≥ w(2) by log-concavity.
- Later: `PF2TiltRR2 3 n (n−2)` (which includes the note's open `PF2TiltRR2 3 4 2`) is stated as proved in `StronglyRayleighDeg3AllNPF2.pf2TiltRR2_deg3_all_n` (docs/research/IntervalUrns/StronglyRayleighDeg3AllNPF2.lean:922) — outside this part, existence only checked.

---

### 3. Structural / closure results for SR measures

#### 3.1 Equivalence of the two SR formalizations ("Engine A" ↔ "Engine B")
- Statement (plain): A homogeneous SR subset measure is SR as a Boolean measure, and conversely a Boolean SR measure supported on d-sets is homogeneous SR.
- Lean: `IntervalUrns.StronglyRayleighSynthesis.isStronglyRayleigh_of_isHomogeneousSR`, `…isHomogeneousSR_of_isStronglyRayleigh` (docs/research/IntervalUrns/StronglyRayleighSynthesis.lean)
- Status: Lean, kernel-checked. (Proof: rotate z by (1+εi) into ℍⁿ using homogeneity.)
- Source note: docs/research/IntervalUrns/STRONGLY_RAYLEIGH_SYNTHESIS.md §1

#### 3.2 Transfer corollaries to concrete families
- Statement (plain): Gram-determinant measures det(B_T)² (projection DPPs, linear matroids, spanning trees), finite-time SEP, weighted k-subsets, and external-field tilts are SR; the sharp three-point cumulant bound κ₃(X_e,X_f,X_g)² ≤ 4(−Cov_ef)(−Cov_eg)(−Cov_fg) (with all pairwise covariances ≤ 0) holds for SEP and Gram-determinant measures.
- Lean: `…StronglyRayleighSynthesis.detGram_isStronglyRayleigh`, `…sep_isStronglyRayleigh`, `…weightedSubset_isStronglyRayleigh`, `…externalField_isStronglyRayleigh`, `…sep_three_point_cumulant_bound`, `…detGram_three_point_cumulant_bound` (wrapping `RayleighDifferentialFlow.stronglyRayleigh_three_point_cumulant_bound`)
- Status: Lean, kernel-checked (the general cumulant bound lives in RayleighDifferentialFlow.lean, outside this part). StronglyRayleighGoldman/README.md says the paper's Section 5 has this third-cumulant inequality with equality for real symmetric determinantal processes; the Synthesis note claims equality on "uniform 1-of-3" (not checked in Lean here).
- Source note: STRONGLY_RAYLEIGH_SYNTHESIS.md §§2–4

#### 3.3 Elementary SEP stability ("3-line proof of BBL 2009 Thm 4.2 for SEP")
- Statement (plain): A symmetric-exclusion swap step (1−p)g(x,y)+p g(y,x) preserves (homogeneous) real stability; proved via an explicit criterion for quadratics (x−a)(y−b)−c rather than Grace–Walsh–Szegő.
- Lean: `IntervalUrns.StronglyRayleighGlobalCNA.sep_step_preserves_isHomogeneousSR`, `…sepChain_preserves_isHomogeneousSR` (docs/research/IntervalUrns/StronglyRayleighGlobalCNA.lean — outside this part; existence checked)
- Status: Lean, kernel-checked (re-proof of a known theorem; BBL 2009).
- Source note: STRONGLY_RAYLEIGH_SYNTHESIS.md §2 item 3

#### 3.4 Other primitives catalogued by the Synthesis note (all outside this part's .lean files; existence grep-checked)
- `isPF2Seq_conv` (PF₂ closed under convolution, Schoenberg/Karlin–Proschan, via 2×2 Cauchy–Binet), `elemSym_isPF2Seq` (Newton's inequalities as PF₂), `cauchyBinet_diag`, `detGram_isHomogeneousSR` — StronglyRayleighApplicationsPF2.lean; `det2_jacobi_defect_multi` — RayleighKCutoffs.lean. Status: Lean, kernel-checked (known classical facts re-proved).
- `weightedSubset_multi_interval_block_cna`, `weightedSubset_multi_interval_stoch_dom` (StronglyRayleighApplicationsPF2.lean): simultaneous intervals on all m blocks for weighted k-subsets/conditional Bernoulli (= competing urns with product weights). Status: Lean, kernel-checked (not read in detail here).

#### 3.5 Conditioning, truncation and slice stability for homogeneous SR (re-proofs of BBL facts)
- Statement (plain): pinning a coordinate to 0/1 preserves homogeneous SR; the 2-slice coupling (d−k)P_k(z_B)h + (k+1)P_{k+1}(z_B) is homogeneous SR; each slice {|T∩B| = k} is homogeneous SR; slices are stochastically increasing in k on B; and on Rᶜ, (μ | |T∩R| = r+1) ⪯_st (μ | |T∩R| = r).
- Lean: `IntervalUrns.StronglyRayleighTruncation.isHomogeneousSR_condZero`, `…isHomogeneousSR_condOne`, `…truncationPair_isHomogeneousSR`, `…homogeneousSR_slice_isHomogeneousSR`, `…homogeneousSR_truncation_mono`, `…homogeneousSR_fiber_dom` (docs/research/IntervalUrns/StronglyRayleighTruncation.lean)
- Status: Lean, kernel-checked. These are formalizations of known Borcea–Brändén–Liggett (2009) closure/truncation properties; `homogeneousSR_fiber_dom` supplies the fiber-domination hypothesis of `QuotientFederMihail.quotient_monotonicity_of_fiber_dom`.
- Source note: docs/research/IntervalUrns/STRONGLY_RAYLEIGH_TRUNCATION.md

#### 3.6 Hurwitz-free polynomial lemmas
- Statement (plain): (a) Gauss–Lucas on ℍ: derivatives of an ℍ-zero-free polynomial stay ℍ-zero-free; (b) "zero-Hurwitz constant-term stability": if a polynomial family p_t has no ℍ-roots for small t, p₀ ≠ 0, and the constant-coefficient polynomial a₀ ≢ 0, then a₀(0) ≠ 0 (proved with Gauss–Lucas + Vieta).
- Lean: `IntervalUrns.StronglyRayleighTruncation.deriv_uhp_no_zero`, `…iterate_deriv_uhp_no_zero`, `…poly_family_eval_zero_ne_zero`
- Status: Lean, kernel-checked.
- Source note: STRONGLY_RAYLEIGH_TRUNCATION.md §1

---

### 4. StronglyRayleighGoldman/README.md (framing only)
- Frames the paper "Goldman's conjecture on conditional negative correlation, for strongly Rayleigh measures": for SR φ and disjoint A, B, C₁..C_k, {A⊆φ} and {B⊆φ} are negatively correlated given no C_i ⊆ φ (paper Thm 1.2; Corollary 1.3 in Goldman's own form; BK inequality for increasing events generated by disjoint sets, Thm 1.4, via Goldman's deduction; weighted version Thm 1.5; induction on k over real-stable polynomials with coefficients of both signs, carrying the larger root of a quadratic). [Main theorem summarized elsewhere.]
- Side results it lists: counts in two sets (Thm 3.6); two three-element inequalities incl. third cumulant vs covariances, with equality for real symmetric determinantal processes (Sec. 5); exact determinantal formulas (Sec. 6, replacing docs/research/DeterminantalCutoff); what holds/fails when "S∩R_i ≠ ∅" is replaced by interval constraints (Sec. 7; ties to the competing-urns paper).
- Novelty claim (README's own words): Theorems 1.2, 1.4, 1.5, 3.6 for k ≥ 3 or non-determinantal measures, Section 5, and the proofs in Section 6 are new; the BK deduction and k ≤ 2 determinantal cases are Goldman's.
- Lean map: paper Appendix A maps statements to declarations under docs/research/IntervalUrns and notes where formal statements differ; Goldman's own forms in docs/research/IntervalUrns/GoldmanConjectureForms.lean. README states "The proofs in the paper are complete without the formalization."
- Testing: `check_paper.py` runs exact rational checks on random small SR measures (determinantal, multiaffine parts of products of linear forms, images under external fields/complements/conditioning) — "tests, not proofs".
- Status line: "Draft. The paper was written with substantial AI assistance, as its section 'Use of AI tools' says. The author list and the wording of that section are the author's decision."

---

### Conjectures / open questions (from these notes)

1. **Goldman's conjecture, k ≥ 3** — literature (Goldman, arXiv:1905.03579, Conjecture 1; Goldman arXiv:2005.12824 proves k ≤ 2 for DPPs). Listed as open in STRONGLY_RAYLEIGH_GOLDMAN_TWO_BLOCKS.md and STRONGLY_RAYLEIGH_LOWER_CUTOFF.md ("remains open in the literature"); k = 3 then proved in Lean for all SR (1.4), and all k is the StronglyRayleighGoldman paper's main theorem. The open-status remarks in those notes are therefore stale.
2. **Multi-element probes with general two-sided intervals [L_r, U_r] on several blocks** — self-posed (STRONGLY_RAYLEIGH_GOLDMAN_TWO_BLOCKS.md "What remains open" item 2). Multi-probe part done for lower cutoffs (1.5, 1.6); general two-sided multi-block intervals open.
3. **Non-homogeneous SR: one-block interval/PF₂ full NA** — self-posed (STRONGLY_RAYLEIGH_INTERVAL_NA.md §4; "Frontier A" in STRONGLY_RAYLEIGH_TRUNCATION.md §3): "should follow by standard homogenization; not yet formalized". Partially addressed later: `StronglyRayleighHomogenization.srGeneral_interval_block_cna` exists (block-count CNA for general SR; full NA for general SR not checked).
4. **Gap #1: multi-block simultaneous non-Pólya–Schur intervals without pairwise vanishing** — self-posed (STRONGLY_RAYLEIGH_INTERVAL_NA.md §4). Lower-cutoff version resolved by the all-k Goldman work; two-sided multi-block intervals remain open per these notes.
5. **`PF2TiltRR2 3 4 2` (d=3, n=4, general PF₂ weights on two extra blocks)** — self-posed (STRONGLY_RAYLEIGH_MULTI_INTERVAL.md §2.1). Evidence in note: edges a,b ∈ {0,1} proved; 15,000+ adversarial hill-climbing steps found 0 violations on [0,1]²; interior minimum can dip below boundary midpoint (−7.9e−3). Later stated proved as `pf2TiltRR2_deg3_all_n` (StronglyRayleighDeg3AllNPF2.lean).
6. **d ≥ 4, n = 4 with two simultaneous two-sided intervals (e.g. [1,2]×[1,2])** — self-posed (STRONGLY_RAYLEIGH_MULTI_INTERVAL.md §2.2): numerical evidence only (0 violations in 1,600+ SEP and determinantal tests); "requires a new mechanism".
7. **All-m simultaneous arbitrary intervals (global RR₂ + block CNA + stochastic dominance) for all homogeneous SR / projection DPPs / SEP** — self-posed (STRONGLY_RAYLEIGH_SYNTHESIS.md §4 table: "Open (0 numerical counterexamples)"); proved only for weighted k-subsets / conditional Bernoulli (`weightedSubset_multi_interval_block_cna`).
8. **Plücker/Grassmannian positivity of the k-cutoff Jacobi-defect compound matrix** — self-posed observation (STRONGLY_RAYLEIGH_LOWER_CUTOFF.md §4): for k ≥ 2, d ≥ k+2, the C(d,2)×C(d,2) matrix 𝒥_k is not globally PSD (~26% of random instances at k=2,d=4; ~10% at k=3,d=5) but was nonnegative on all decomposable bivectors x∧y (0 violations, 2,000 exact-rational trials, 250k+ adversarial steps); 52/52 indefinite k=2,d=4 instances admitted an S-lemma Plücker shift 𝒥₂+μP ⪰ 0. Numerical evidence only; conjectural explanation of why k ≥ 2 needs different methods.

### Counterexamples / disproved claims

1. **Interval truncation destroys real-rootedness** — refutes "conditioning on an interval preserves real stability/real-rootedness" (so BBL's SR ⇒ NA cannot be applied directly to the conditioned measure). Counterexample: (1+t)⁴ truncated to degrees [1,3] gives 4t+6t²+4t³ = 2t(2+3t+2t²), discriminant −7, no nonzero real roots. Lean: `IntervalUrns.StronglyRayleighIntervalNA.barrier_real_rootedness_fails` (StronglyRayleighIntervalNA.lean:49). Status: Lean, kernel-checked (finite instance).
2. **Cross-cut positive correlation after a lower cutoff** — refutes "naive Feder–Mihail on all of [N]" (pairwise negative correlation between an element of R and one outside R after conditioning on |T∩R| ≥ 1). Counterexample: rank-2 homogeneous SR measure with generating polynomial (z₀+z₃)(z₁+z₂) on Fin 4, R = {2,3}: Z=3, Z₀=1, Z₂=2, Z₀₂=1, Cov(X₀,X₂ | |T∩R|≥1) = +1/9. Lean: `IntervalUrns.StronglyRayleighIntervalNA.barrier_in_out_positive_corr` (line 75; also proves the measure is `IsHomogeneousSR 2`). Status: Lean, kernel-checked (finite instance).
3. **Pure boundary-minimum argument fails for PF2TiltRR2 3 4 2** — numerical only: f(a,b) dips −7.9e−3 below boundary midpoints (STRONGLY_RAYLEIGH_MULTI_INTERVAL.md §2). Not a counterexample to the conjecture, only to a proof strategy.
4. **Global PSD of the Jacobi-defect compound matrix fails for k ≥ 2** — numerical only (see conjecture 8); no Lean.

### Methodology / process remarks

- **Stale "open" claims**: STRONGLY_RAYLEIGH_LOWER_CUTOFF.md and STRONGLY_RAYLEIGH_GOLDMAN_TWO_BLOCKS.md say Goldman's k ≥ 3 conjecture is open; the same repo later proved k=3 (StronglyRayleighGoldmanThreeBlocks.lean) and then all k. Notes were not back-updated; a RayleighKCutoffs.lean docstring was (it flags its own `MissesAtMostOne` hypothesis as later removed).
- **Prose vs Lean gap**: STRONGLY_RAYLEIGH_SYNTHESIS.md §4 marks "Arbitrary-k lower & upper cutoffs: Proved" for all families, but the Lean wrappers in StronglyRayleighSynthesis.lean assume `MissesAtMostOne`/`FillsAtMostOne`. Likewise "negative association" in StronglyRayleighTwoBlocksNegCov docstrings means count-level negative covariance.
- **Barriers-first approach**: STRONGLY_RAYLEIGH_INTERVAL_NA.md §1 is headed "What Is Actually Proved (Honest Statement)"; §2 says "Before finding the right catapult, we formalized two exact counterexamples proving why naive approaches fail" — dead ends (direct real-stability of conditioned measure; Feder–Mihail on [N]) formalized as Lean counterexamples, then the marginalize-out-R + homogenization route. Refers to "Gap #2 from our audit of main".
- **Numerical search as guide**: adversarial hill-climbing (15,000+ steps), 1,600+ SEP/determinantal tests, 2,000 exact-rational trials + 250k adversarial steps (STRONGLY_RAYLEIGH_MULTI_INTERVAL.md §2; STRONGLY_RAYLEIGH_LOWER_CUTOFF.md §4); the Synthesis table records "0 numerical counterexamples" for open cells.
- **Incremental PR ladder**: notes reference a chain of PRs (#185, #187, #188, #189, #193–#198 synthesis arc "#179–#198", #200–#203, #216, #217, #218, #221), each lifting one restriction (determinantal → SR; k=1 → 2 → 3; single → multi-probe; RR₂ → covariance; homogeneous → general).
- **Style**: notes and docstrings use promotional language ("Breakthrough", "catapult", "GRAND UNIFIED THEOREM", line counts like "8-line", "3-line", "15-line" proofs) and repeated "zero sorry / zero custom axioms / zero Hurwitz" claims — typical of AI-generated write-ups; the line-count claims were not checked.
- **Verification claims in notes**: STRONGLY_RAYLEIGH_GOLDMAN_THREE_BLOCKS.md reports `lake build` + `#print axioms` standard-only; STRONGLY_RAYLEIGH_INTERVAL_NA.md reports 235 declarations passing kernel replay/axiom audit — consistent with the CI-level audit established by the coordinator.
- **AI disclosure**: StronglyRayleighGoldman/README.md states the paper "was written with substantial AI assistance" (section "Use of AI tools"); paper Section 1.3 separates Goldman's contributions from new ones; `check_paper.py` provides exact-rational tests explicitly labeled "tests, not proofs".

## V. Determinantal (PSD matrix) results and the DeterminantalCutoff note

Common notation in these notes: `A_j = X_jᵀX_j ⪰ 0` (d×d), `detBivar M A B = det(M + xA + yB)` as a bivariate
polynomial, `bivarCoeff P i j = [xⁱyʲ]P`. "RR₂ at the (0,0)<(1,1) minor" means
`p00·p11 ≤ p10·p01`. When the probes `A_u, A_v` have rank 1 (single elements e, f), that inequality *is*
pairwise negative correlation of `1{e∈T}`, `1{f∈T}` under the conditioned determinantal (DPP / linear
matroid / spanning-tree) measure. A "lower cutoff" `|T∩R| ≥ 1` is the weight `(α,1,1,…)` with `α = 0`.
The notes call it "non-Pólya–Schur" because its symbol is not real-rooted, so it is not a stability preserver.
In Lean, every one of these theorems is a **coefficient inequality for polynomials**. The probabilistic reading
(a conditional DPP / spanning tree) is given in the prose and the docstrings, not in a probability-space statement.

Status convention (see §0): every declaration below was grep-confirmed to exist. Its file is in the `research`
lean_lib, which `tools/mathlib/verify.py` builds and audits (axioms limited to propext/Classical.choice/Quot.sound,
plus kernel replay). CI was green at f2ad459, and no .lean file has changed since. Hence "Lean, kernel-checked".

**Prior-art caveat for this whole part:** the base inequality (one conditioning set) and the two-set case are
**theorems of André Goldman** (arXiv:2005.12824, Theorems 1 and 3). The notes themselves now say so (see Methodology).
What the repo adds is new proofs (basis-free matrix identities), Lean formalizations, block/weighted (α) forms,
and extensions: Hermitian, PF₂ weights, degree 3 with all n, and three sets. The later
StronglyRayleighGoldman paper supersedes the DPP multi-set results, since it covers any number of sets and all SR measures.

### Theme D1: One lower cutoff (Goldman's Theorem 1 and its block form)

#### D1.1 Universal 2×2 Jacobi-defect identity
- Statement (plain): a three-term ring identity for 2×2 determinants that drives all of the "Jacobi defect" proofs.
- Precise: `det(aU − cbV) − (a − cb)(a·det U − cb·det V) = c·a·b·det(V − U)` in any commutative ring.
- Lean: `IntervalUrns.DetAllDegJacobiDefect.det2_jacobi_defect` (docs/research/IntervalUrns/DetAllDegJacobiDefect.lean)
- Status: Lean, kernel-checked.
- Source note: docs/research/IntervalUrns/DET_ALL_DEG_JACOBI_DEFECT.md

#### D1.2 Basis-free Loewner inversion monotonicity
- Statement (plain): if B ≻ 0 and E ⪰ 0, then B⁻¹ − (B+E)⁻¹ ⪰ 0, proved without eigenvalues.
- Precise: `B⁻¹ − (B+E)⁻¹ = (B+E)⁻¹(E + E B⁻¹ E)(B+E)⁻¹`. Consequently every 2×2 Gram determinant `det G(B⁻¹−A⁻¹;x,y) ≥ 0`.
- Lean: `IntervalUrns.DetAllDegJacobiDefect.inv_sub_add_inv_eq`, `...posDef_inv_sub_inv_psd`, `...det_gram2_nonneg_of_psd`
- Status: Lean, kernel-checked. This is a standard fact; only the proof route is presented as the contribution.
- Source note: DET_ALL_DEG_JACOBI_DEFECT.md

#### D1.3 All-degree basis-free SOS identity (gap formula)
- Statement (plain): the RR₂ defect for one weighted cutoff equals a square plus a nonnegative Gram term when α ≤ 1.
- Precise: with A = B+E, c = 1−α, `W_α = (det A)A⁻¹ − c(det B)B⁻¹`:
  `(xᵀW_αx)(yᵀW_αy) − (det A − c det B)(det A·det G(A⁻¹;x,y) − c det B·det G(B⁻¹;x,y)) = (xᵀW_αy)² + (1−α)(det A)(det B)·det G(B⁻¹−A⁻¹;x,y)`.
- Lean: `IntervalUrns.DetAllDegJacobiDefect.det_all_deg_basis_free_sos_id`, `...det_all_deg_basis_free_sos`
- Status: Lean, kernel-checked.
- Literature: the note says that at α = 0 the two terms are Goldman's two covariance terms in other notation (arXiv:2005.12824).

#### D1.4 All-d, all-n one-cutoff RR₂ for PSD determinantal polynomials
- Statement (plain): for any PSD d×d matrices, conditioning one block on "≥ 1" (or down-weighting its zero by α ≤ 1) keeps the (0,0)<(1,1) RR₂ inequality for any two other blocks.
- Precise: `P_α = det(xA_u + yA_v + A_{r0} + Σ_S A_k) − (1−α)·det(xA_u + yA_v + Σ_S A_k)` satisfies `p00·p11 ≤ p10·p01`.
- Lean: two versions.
  * `IntervalUrns.DetAllDegJacobiDefect.det_all_deg_lower_cutoff_rr2`, in DetAllDegJacobiDefect.lean. It is stated for **all α ≤ 1** with no hypotheses on d, distinctness or disjointness, as a polynomial-coefficient form; it also uses `detBivar_coeffs_of_isUnit` and `det_all_deg_matrix_rr2`.
  * `IntervalUrns.DetAllDegLowerCutoff.det_all_deg_lower_cutoff_rr2`, in DetAllDegLowerCutoff.lean. It is stated with `2 ≤ d`, distinct u, v, r₀, S disjoint, and α ∈ [0,1], as the weighted marginal table `M` of `tensorCountLaw (detTensor d X)`. The two theorems share a name in different namespaces.
- Status: Lean, kernel-checked (both).
- Source notes: DET_ALL_DEG_JACOBI_DEFECT.md, DET_ALL_DEG_LOWER_CUTOFF.md
- Literature: the α = 0 single-element case is equivalent, by complementation, to Goldman's Theorem 1 (arXiv:2005.12824). The notes say so explicitly.
- Note: the DetAllDegLowerCutoff proof uses Mathlib's spectral theorem (spectral congruence) plus an ε-perturbation. The JacobiDefect proof is basis-free.

#### D1.5 General-d PSD determinantal tensor is real stable (and has nonnegative coefficients)
- Statement (plain): `det(Σ z_j X_jᵀX_j)` is the evaluation of a symmetric d-tensor with Cauchy–Binet (sum-of-squares) coefficients. It is real stable whenever some X_{j0} is nonsingular.
- Lean: `IntervalUrns.DetAllDegLowerCutoff.detTensor_coeff_nonneg`, `...evalC_detTensor`, `...realStable_detTensor`, `...detTensor_mul_right`. The d = 3 analogues are `IntervalUrns.DetDeg3IntervalCNA.evalC_det3Tensor`, `...realStable_det3Tensor`, `...det3Tensor_coeff_nonneg` and `...det3Tensor_coeff_pos`.
- Status: Lean, kernel-checked. The underlying math is classical: determinantal polynomials with PSD coefficients are real stable (Borcea–Brändén). Here it is formalized from scratch.
- Source note: DET_ALL_DEG_LOWER_CUTOFF.md, DET_DEG3_INTERVAL_CNA.md

#### D1.6 DPP / linear-matroid / spanning-tree conditioned negative correlation (Goldman Thm 1, new proof)
- Statement (plain): for vectors v_1..v_m (a linear matroid, weighted graph incidence vectors, or an L-ensemble), condition on meeting R (`|T∩R| ≥ 1`) or more generally take weight α ≤ 1. Then two elements e, f are negatively correlated, with an explicit closed-form gap.
- Precise (Lean): with rank-1 `A_e, A_f`, `E = Σ_R`, `B = Σ_S` and `P_α = detBivar(B+E) − (1−α)·detBivar B`, it proves `p00 p11 ≤ p10 p01` and `p11(p00+p10+p01+p11) ≤ (p10+p11)(p01+p11)`. The second inequality is the covariance form.
- Lean: `IntervalUrns.DetAllDegApplications.dpp_lower_cutoff_neg_corr` (DetAllDegApplications.lean)
- Status: Lean, kernel-checked. The result is Goldman's Theorem 1 (literature); new here are the proof and its formalization.
- Source: DET_ALL_DEG_JACOBI_DEFECT.md §3.2; docs/research/DeterminantalCutoff/README.md
- Caveat: Lean does not require e, f ∉ R, or R, S to be disjoint. The statement is a polynomial inequality, and the probabilistic reading assumes the obvious partition.

#### D1.7 2×2 inverse-Gram identity (unconditioned case, α = 1)
- Statement (plain): `(xᵀB⁻¹x)(yᵀB⁻¹y) − det G(B⁻¹;x,y) = (xᵀB⁻¹y)²` for B ≻ 0.
- Lean: `IntervalUrns.DetAllDegApplications.gram2_inv_det_eq_sq`, with alias `...burton_pemantle_transfer_current`
- Status: Lean, kernel-checked.
- Caveat: the alias name is **misleading**. The Lean theorem is only this algebraic identity. The Burton–Pemantle (1993) transfer-current theorem itself is not formalized. The docstring calls the identity "the algebraic step" that, combined with Burton–Pemantle, yields unconditioned negative correlation.

#### D1.8 Sharp phase transition at α = 1 (counterexample for α > 1, every d ≥ 2)
- Statement (plain): the condition α ≤ 1 is sharp. For B = E = I_d and orthogonal probes, the defect equals exactly (1−α)·2^{d−2}, so the inequality fails strictly for every α > 1.
- Lean: `IntervalUrns.DetAllDegApplications.det_all_deg_phase_transition_exact` (exact closed form) and `...det_all_deg_phase_transition_counterexample` (strict reverse inequality for α > 1, all d ≥ 2)
- Status: Lean, kernel-checked. This is a counterexample family.
- Source note: DET_ALL_DEG_JACOBI_DEFECT.md §3.3. A diagonal-D analogue ("exact sign flip at α > 1") is `IntervalUrns.DetDeg3IntervalCNA.all_deg_lower_cutoff_exact_id` / `det_all_deg_lower_cutoff_sos`.

#### D1.9 Explicit witness that a lower cutoff destroys real stability
- Statement (plain): `(x+y+z)³ − (x+y)³`, which is `(x+y+z)³` conditioned on B₂ ≥ 1, has a zero with all three imaginary parts positive. So the lower cutoff is not a stability preserver.
- Precise: zero at `(1+i/2, 1+i/2, (1+i/2)(−3+i√3))`. Lean proves the existence statement `∃ x y z : ℂ, 0 < im … ∧ (x+y+z)^3 − (x+y)^3 = 0`.
- Lean: `IntervalUrns.DetAllDegApplications.non_polya_schur_lower_cutoff_witness`
- Status: Lean, kernel-checked (finite instance / specific numbers). It is a counterexample to "the cutoff preserves stability".
- Related prose: DET_DEG3_INTERVAL_CNA.md §1 notes that the symbols `1+3t+3t²` and `3t+3t²+t³` have discriminant −3 < 0. The general symbol non-real-rootedness is in NonPolyaSchur.lean (`upperCutoff_symbol_not_realRooted`), which is outside this part.

#### D1.10 Second-compound (Λ²) identity
- Statement (plain): an all-degree identity for the 2nd compound of `adj A − c·adj B`, which generalizes D1.3 to arbitrary index pairs.
- Precise: `Λ²(adj A − c adj B) − (det A − c det B)(det A Λ²(A⁻¹) − c det B Λ²(B⁻¹)) = c (det A)(det B) Λ²(B⁻¹ − A⁻¹)`, entrywise.
- Lean: `IntervalUrns.DetAllDegApplications.det_all_deg_compound2_id`
- Status: Lean, kernel-checked.

#### D1.11 Complex Hermitian extension (all d, all n)
- Statement (plain): the same one-cutoff SOS identity and RR₂ inequality hold for complex Hermitian PSD matrices `A_j = X_j*X_j`, covering complex DPPs. The notes mention GUE, magnetic spanning trees and complex L-ensembles.
- Lean: `Research.IntervalUrns.DetAllDegHermitian.isHermPD_det_pos` (Hermitian PD ⇒ det is real and positive, by Schur complement), `...herm_inv_sub_add_inv_psd`, `...det_herm_all_deg_basis_free_sos_id`, `...det_herm_all_deg_lower_cutoff_rr2`, `...herm_dpp_lower_cutoff_neg_corr`. Note the different namespace prefix `Research.`.
- Status: Lean, kernel-checked.
- Caveat: the Lean conclusions are stated as `0 ≤ (p10·p01 − p00·p11).re`, i.e. for the **real part** of the complex coefficient expression. `herm_dpp_lower_cutoff_neg_corr` covers α = 0 with e, f ∉ R, e ≠ f, and background = everything else.
- Literature claim (prose only, not formalized): complex Hermitian 3×3 determinantal cubics in 4 variables have 20 parameters and represent every smooth 4-variable hyperbolic cubic (Buckley–Košir 2007; Vinnikov). The Lean file does not prove this representation statement.
- Source note: DET_TWO_CUTOFFS_AND_HERMITIAN.md §2

### Theme D2: Degree 3, interval reports, PF₂ weights (Chan's Question 7.1 for determinantal cubics)

#### D2.1 3×3 adjugate identity and 3-term SOS certificate
- Statement (plain): `adj((1+tr D)I₃ − D) = (1 + tr D + e₂(D))I₃ + D + D²`. Hence an exact 3-term SOS certificate for the degree-3 one-cutoff minor.
- Precise: `⟨u,Wu⟩⟨v,Wv⟩ − (1+tr D+e₂(D))‖u×v‖² = ⟨u,Wv⟩² + ⟨u×v, D(u×v)⟩ + ‖D(u×v)‖²`.
- Lean: `IntervalUrns.DetDeg3IntervalCNA.adj3_one_add_tr_sub`, `...det3_rank1_lower_cutoff_sos`, `...bil3_cauchy_binet`
- Status: Lean, kernel-checked.
- Source note: DET_DEG3_INTERVAL_CNA.md

#### D2.2 Diagonal all-degree lower-cutoff identity (with exact sign flip at α > 1)
- Precise: `w_i(α)w_j(α) − M_α(0,0)w_ij(α) = (1−α)·Π_{k≠i,j} d_k(1+d_k)` for `det(xA + yB + zI + w·diag(d))`.
- Lean: `IntervalUrns.DetDeg3IntervalCNA.all_deg_lower_cutoff_exact_id`, `...det_all_deg_lower_cutoff_sos`
- Status: Lean, kernel-checked. This is the diagonal special case, later subsumed by D1.4.

#### D2.3 Degree-3 one-cutoff RR₂, all n
- Lean: `IntervalUrns.DetDeg3IntervalCNA.det3_lower_cutoff_rr2`
- Status: Lean, kernel-checked. Subsumed by D1.4.

#### D2.4 Degree-3 interval-report RR₂ and CNA for all n
- Statement (plain): for every family of 3×3 PSD matrices and **every simultaneous interval report** `B_j ∈ [a_j, b_j]` on all n blocks, the conditioned count law is negatively associated: increasing local tests on disjoint block sets are negatively correlated.
- Precise: `negCovCounts 3 (det3IntervalLaw X a b) f g` for disjoint I, J and `localTest I f`, `localTest J g`.
- Lean: `IntervalUrns.DetDeg3IntervalCNA.det3_interval_rr2`, `...det3_interval_cna`
- Status: Lean, kernel-checked.
- Literature link: this is the analogue of Chan's Question 7.1 ("IntervalReportsCNA") for the class of PSD determinantal cubics (Q7.1 proper concerns independent-ball urn measures), all n. The proof is a 4-case analysis on the number of background lower cutoffs; degree 3 forces at most one nontrivial lower cutoff.
- Source note: DET_DEG3_INTERVAL_CNA.md. The note reports that "279 declarations across 2 modules" passed kernel replay together with RealStablePolyaSchur.lean.

#### D2.5 Degree-3 general-PF₂, n = 4 (two background blocks), plus the all-d (0,0)<(1,1) minor
- Statement (plain): with two non-commuting PSD background blocks carrying arbitrary PF₂ weights, the (0,0)<(1,1) minor holds in every degree d ≥ 2. At d = 3 this gives full PF2RR2 and CNA for n = 4.
- Lean: `IntervalUrns.DetAllDegTwoBlockPF2.det_4block_allDeg_pf2_minor0011` (d ≥ 2, n = 4, PF₂ w₂, w₃). `...goldman_thm3_allDeg` (d ≥ 2, n = 4, simultaneous boxes `[L₂,U₂]×[L₃,U₃]` on blocks 2 and 3, probes on blocks 0 and 1, **no additional background**). `...det3_4block_pf2RR2` and `...det3_4block_pf2_cna`. Key lemmas: `...lagrange_sos_identity` and `...independent_balls_gg_ge_Zh`.
- Status: Lean, kernel-checked.
- Caveat: the name `goldman_thm3_allDeg` and the note's claim "resolving Goldman's Theorem 3 for all degrees" are block-count (n = 4) forms. Goldman's Theorem 3 was already a published theorem for DPPs (single elements). The proof uses Mathlib's spectral theorem for simultaneous congruence diagonalization of two PSD matrices, which is why it is limited to two background blocks.
- Source note: DET_ALLDEG_TWO_BLOCK_PF2.md

#### D2.6 Degree-3 general-PF₂ RR₂ and CNA for all n
- Statement (plain): for every n and any 3×3 matrices, with arbitrary PF₂ weights on all blocks at once, the count law has full RR₂ (all minors) and conditional negative association.
- Precise: `PF2RR2 3 n (tensorCountLaw (detTensor 3 X))`, and `negCovCounts 3 (μ·Π w_r) f g` for PF₂ w and disjoint local tests.
- Lean: `IntervalUrns.DetDeg3AllNPF2.adj3_weighted_psd_of_sum_eq_one` (3×3 adjugate–Loewner inequality), `...det3_allN_pf2_minor0011`, `...det3_allN_pf2RR2`, `...det3_allN_pf2_cna`
- Status: Lean, kernel-checked.
- Caveat: the proof depends on lemmas from other modules (`pf2TiltRR2_one`, `pf2TiltRR2_zero`, `negCovCounts_of_pf2RR2` in IntervalRR2.lean / the SR ladder). These are outside this part, but they are in the same audited library.
- Source note: DET_DEG3_ALLN_PF2.md

### Theme D3: Several simultaneous lower cutoffs (Goldman's Theorem 3 and Goldman's conjecture, DPP case)

#### D3.1 Two cutoffs with no background, d ≥ 3 (first version)
- Statement (plain): condition a DPP (or block counts) on `|T∩R₁| ≥ 1 ∧ |T∩R₂| ≥ 1`, or weights α₁, α₂ ∈ [0,1], **with no other elements** (B = 0). Then the (0,0)<(1,1) RR₂ and pairwise negative correlation hold for d ≥ 3.
- Lean: `IntervalUrns.DetAllDegTwoCutoffs.det_all_deg_two_cutoffs_rr2`, `...dpp_two_cutoffs_neg_corr`, `...det2_jacobi_defect_three` (3-term Jacobi identity), `...det_sub_mixed_nonneg_of_psd`
- Status: Lean, kernel-checked. Restricted: d ≥ 3, background B = 0. Superseded by D3.2.
- Source note: DET_TWO_CUTOFFS_AND_HERMITIAN.md §1

#### D3.2 Two cutoffs with arbitrary background, all d (Goldman Theorem 3, block form, basis-free)
- Statement (plain): for any PSD matrices A_u, A_v, E₁, E₂ and any background B (any S), and any α₁, α₂ ∈ [0,1], the 4-term inclusion–exclusion polynomial satisfies the (0,0)<(1,1) RR₂. At α = 0 this is pairwise negative correlation under two simultaneous "meet R_i" conditions.
- Lean: `IntervalUrns.DetGoldmanTwoBlocks.det_all_deg_two_blocks_lower_cutoff_rr2`, `...dpp_goldman_theorem3` (α = 0), `...det_two_blocks_detW2_strict` (`p00 p11 ≤ det G(W₂;x,y) ≤ (xᵀW₂x)(yᵀW₂y)`), `...F2_disc_nonneg`. The steps include `det_add_smul_rank2`, `a1Root_mono_rank1` and `inv_sub_sum_rank1_le`.
- Status: Lean, kernel-checked. The Lean statement has no full-rank or distinctness hypothesis on B, so it is at least as general as the note's prose ("full-rank background").
- Literature: the single-element case is Goldman's Theorem 3 (arXiv:2005.12824), proved there with the CS decomposition and principal angles. New here: a proof via root monotonicity, Sherman–Morrison and a 2×2 Cholesky lift (no CS decomposition, no spectral theorem), plus the α-weighted arbitrary-rank block form.
- Side claim: `det_two_blocks_detW2_strict` shows `(x∧y)ᵀ𝒥₂(x∧y) ≥ 0` on decomposable 2-vectors. The note says the compound matrix 𝒥₂ is **not** globally PSD for d ≥ 4. That non-PSD claim is **prose / numerical only**; no Lean counterexample was found in this part.
- Source note: DET_GOLDMAN_TWO_BLOCKS.md

#### D3.3 Three cutoffs, all d, arbitrary background (Goldman's conjecture for k = 3, DPP case, (0,0)<(1,1) minor)
- Statement (plain): the same RR₂ inequality and pairwise negative correlation hold for **three** simultaneous conditions `|T∩R_i| ≥ 1` (or weights α_i ∈ [0,1]), for any PSD matrices and any background, in every degree.
- Lean: `IntervalUrns.DetGoldmanThreeBlocksAllDeg.det_all_deg_three_blocks_lower_cutoff_rr2`, `...dpp_goldman_three_sets`, `...det_three_blocks_detW3_strict`. Key steps: `...pure_all_dim_H_psd`, `...a2Root_mono_sum_rank1_all_dim`, `...iterDiff_nonneg`, `...detBivar_pad3`.
- Status: Lean, kernel-checked. Statement checked: arbitrary `X : Fin n → Matrix (Fin d) (Fin d) ℝ`, arbitrary u, v, r₁, r₂, r₃, S, with no extra hypotheses.
- Literature: Goldman (arXiv:2005.12824) posed k ≥ 3 sets as a conjecture. This module claims the k = 3 DPP case at the pairwise (0,0)<(1,1) level. It is superseded by the StronglyRayleighGoldman paper, which covers all k and all SR measures (summarized elsewhere).
- Inconsistency to flag: docs/research/DeterminantalCutoff/README.md still says "three or more are open". That README is marked "Superseded" and predates #223 and #234.
- Source note: DET_GOLDMAN_THREE_BLOCKS_ALL_DEG.md

#### D3.4 Commuting two-block case with arbitrary diagonal background
- Statement (plain): if the background and both conditioning blocks are simultaneously diagonal (commuting), then two lower cutoffs preserve RR₂ for arbitrary (non-commuting) probe vectors u, v. The proof is an exact SOS identity whose pair coefficients factor into three nonnegative terms.
- Lean: `IntervalUrns.DetTwoBlockBackground.det_commuting_two_lower_cutoffs_rr2`
- Status: Lean, kernel-checked.
- Source: docstring of docs/research/IntervalUrns/DetTwoBlockBackground.lean (no dedicated note)

#### D3.5 Singleton cutoff plus a PF₂/interval block, arbitrary background, non-commuting (detGram)
- Statement (plain): condition on a specific element r₁ ∈ T and weight a second block R₂ by any PF₂ or interval weight, with arbitrary background. Then e, f remain pairwise negatively correlated.
- Lean: `IntervalUrns.DetTwoBlockBackground.detGram_singleton_and_interval_rr2`
- Status: Lean, kernel-checked.
- Caveat: the docstring also names `stronglyRayleigh_singleton_and_pf2_rr2` (an SR version). **No declaration with that name exists** in docs/research/IntervalUrns/*.lean. Treat the SR version as unverified, at least under that name.

#### D3.6 Pigeonhole boundary remark (d ≤ 3, two disjoint cutoffs)
- Statement (plain): if d ≤ 3, then no d-set can contain e, f and an element of each of R₁ and R₂, so Z₁₁ = 0 and the inequality is trivial. The docstring itself calls this "trivial".
- Lean: `IntervalUrns.DetTwoBlockBackground.homog_deg_le3_two_disjoint_lower_cutoffs_rr2`
- Status: Lean, kernel-checked (trivial boundary case).

### Theme D4: Commuting blocks, all k, all degrees (bridge to the competing-urn / slot proof)

#### D4.1 Commuting all-k Ordered/PF₂/interval negative correlation with arbitrary test vectors
- Statement (plain): put d commuting "eigen-coordinates" into m+1 diagonal blocks, with arbitrary Ordered (PF₂, no internal zeros) or interval weights on all blocks at once. Then for arbitrary non-commuting test vectors u, v, `Z00·Z11 ≤ Z10·Z01`.
- Lean: `IntervalUrns.DetCommutingAllKIntervals.commuting_allK_slot_minor_nonneg` (pair minor via embedding into m+3 urns and `tilted_count_NA_via_slots` from SlotProof.lean). Also `...commuting_allK_ordered_rayleigh_sos` (exact exterior-square SOS identity), `...commuting_allK_ordered_rayleigh_nonneg` and `...commuting_allK_intervals_rayleigh_nonneg`.
- Status: Lean, kernel-checked.
- Connection: this reuses the competing-urns slot argument (the paper's machinery) to get the commuting (simultaneously diagonalizable) case of multi-cutoff DPP negative correlation for every k.
- Source: docstring of docs/research/IntervalUrns/DetCommutingAllKIntervals.lean (no dedicated note)

### Theme D5: The DeterminantalCutoff note (docs/research/DeterminantalCutoff/)
- One line: a short note giving a matrix-identity proof of Goldman's Theorem 1 (one conditioning set) and its covariance formula. It also gives a block form with parameter c (its Theorem 1.4) and a Corollary 1.3 that expresses the covariance as a square plus a Gram determinant of `F₀⁻¹ − F⁻¹`. The README states plainly: **"What is new is the proof, not the results."**
- Formalization: DetAllDegJacobiDefect.lean and DetAllDegApplications.lean (items D1.1–D1.10). Appendix A of the note maps its statements to declarations.
- check_paper.py: exact rational checks of every numbered statement, the figure and the examples. That is computational evidence and is separate from the Lean proofs.
- Status of the note: marked **Superseded** by Section 6 of docs/research/StronglyRayleighGoldman/paper.tex, and labelled "Draft" and "written with substantial AI assistance".

### Conjectures / open questions (from these notes)

1. **Goldman's conjecture, k ≥ 3 conditioning sets (DPPs).** Literature: Goldman, arXiv:2005.12824. Status in these notes: k = 3 is claimed and formalized at the (0,0)<(1,1) minor (D3.3). For k ≥ 4, DET_GOLDMAN_THREE_BLOCKS_ALL_DEG.md lists it as open and names the missing step: a reverse-triangle inequality `√J_hard ≥ |√J₁ − √J₀|` for the Jacobi defect at c = 1. The later StronglyRayleighGoldman paper supersedes this (summarized elsewhere).
2. **Root monotonicity for k = 2→3.** Claim: `adj(B+E₁+E₂+a₂Π) − adj(B+E₁+a₂Π) − adj(B+E₂+a₂Π) + adj(B+a₂Π) ⪯ 0`. Self-posed, with numerical evidence, in DET_GOLDMAN_TWO_BLOCKS.md. It was later used and proved inside D3.3 (`a2Root_mono_*_all_dim`), as far as can be told from the names. That link is not separately verified.
3. **Higher minors `(i₁,j₁) < (i₂,j₂)` for d ≥ 4 under non-Pólya–Schur cutoffs.** Self-posed and open (DET_ALL_DEG_JACOBI_DEFECT.md, DET_ALL_DEG_LOWER_CUTOFF.md, DET_GOLDMAN_*). DET_ALLDEG_TWO_BLOCK_PF2.md reports numerical evidence: `(G^{(v₁)})^{∧2} − Z^{(v₁)}H^{(v₁)} ⪰ 0` in 200/200 random tests at d = 4.
4. **Exterior-square inequality for k ≥ 3 non-commuting background blocks on wider intervals.** Claim: `Λ_W(adj B)^{∧2} − Λ_W(det B)Λ_W(adj₂ B) ⪰ 0` on decomposable 2-vectors. Self-posed, numerical evidence only: 500/500 at d = 3, n = 5, and 2,000/2,000 at d = 4, n = 5 (DET_ALLDEG_TWO_BLOCK_PF2.md). The d = 3 all-n PF₂ case was later proved by another route (D2.6).
5. **Decomposable-2-vector positivity `(x∧y)ᵀ𝒥_k(x∧y) ≥ 0` for k ≥ 2, d ≥ k+2**, even though 𝒥_k is not globally PSD. Self-posed, numerical evidence only (DET_ALL_DEG_JACOBI_DEFECT.md §4). The k = 2 case is formalized as `det_two_blocks_detW2_strict`, and k = 3 as `det_three_blocks_detW3_strict`.
6. **Two simultaneous cutoffs with 5+ blocks and B ≻ 0.** Self-posed. DET_TWO_CUTOFFS_AND_HERMITIAN.md reports 5,000 random trials (d = 2..5) with 0 violations of the 4-term Jacobi defect, and says a decoupled "diamond" inequality fails. Later superseded by D3.2.
7. **General non-commuting two-block case (d ≥ 4, |R₁|, |R₂| ≥ 2, nonzero background).** Listed as open in the DetTwoBlockBackground.lean docstring, with "149/149 nontrivial d = 4 trials" as numerical evidence. Superseded by D3.2, and the docstring itself points to DetGoldmanTwoBlocks / StronglyRayleighGoldmanAllK.
8. **Interval reports (length ≥ 3) for non-determinantal real-stable cubics, n ≥ 4.** Self-posed (an SR/determinantal analogue of Chan's Question 7.1, which itself concerns independent-ball urn measures) restricted to that class. Open per DET_DEG3_INTERVAL_CNA.md and DET_ALL_DEG_LOWER_CUTOFF.md.
9. **Degree d ≥ 4, multi-block interval-report CNA (SR/determinantal analogue of Chan's Question 7.1).** Self-posed analogue (Chan's Question 7.1 proper, about independent-ball urn measures in arXiv:2509.06273, is answered by the main interval-urn paper). Open per these notes for d ≥ 4, apart from the d = 3 cases (D2.4, D2.6; and the degree-3 SR all-n PF₂ theorem in Part III).
10. **Two-sided intervals `[L_r, U_r]` with U_r < d for d ≥ 4 non-commuting blocks under multiple cutoffs.** Self-posed and open (DET_GOLDMAN_TWO_BLOCKS.md, DET_GOLDMAN_THREE_BLOCKS_ALL_DEG.md).
11. **Non-determinantal SR measures with k ≥ 2 or 3 simultaneous cutoffs.** Self-posed and open in these notes. Later addressed by the StronglyRayleighGoldman paper (summarized elsewhere).

### Counterexamples / disproved claims

- **α > 1 breaks the one-cutoff inequality, every d ≥ 2.** The family B = E = I_d with orthogonal probes has defect `(1−α)2^{d−2} < 0`. Lean: `IntervalUrns.DetAllDegApplications.det_all_deg_phase_transition_counterexample` (DetAllDegApplications.lean).
- **A lower cutoff destroys real stability.** `(x+y+z)³ − (x+y)³` vanishes at a point of ℍ³. Lean: `IntervalUrns.DetAllDegApplications.non_polya_schur_lower_cutoff_witness`. The binomial-symbol version (discriminant −3) is prose in DET_DEG3_INTERVAL_CNA.md, and the general statement is in NonPolyaSchur.lean (outside this part).
- **Compound matrix 𝒥₂ (or 𝒥_k) is not globally PSD for d ≥ 4 (or d ≥ k+2).** Prose and numerical only; no Lean counterexample was found here.
- **The decoupled 2×2 "diamond" inequality fails** for two cutoffs with a 5+ block background. Prose and numerical only (DET_TWO_CUTOFFS_AND_HERMITIAN.md §3).

### Methodology / process remarks

- **Novelty correction after a prior-art discovery.** DET_ALL_DEG_JACOBI_DEFECT.md was added in PR #185 (2026-12-08, commit 2d49a19). Its open-problems list then described two simultaneous cutoffs as an open question. PR #189 (b6962c5) added a "Prior art (Goldman 2020/2023)" section recognizing Goldman's Theorems 1 and 3. PR #190 (10616b7) added "the additions are limited to these" (new proof + formalization). The DeterminantalCutoff README states "What is new is the proof, not the results."
- **Overclaiming in names and headlines.** Names such as `goldman_thm3_allDeg`, "resolving Goldman's Theorem 3" and "Breaking the Non-Pólya–Schur Barrier" describe re-proofs or block-count forms of published results. The alias `burton_pemantle_transfer_current` names a theorem that is not formalized. The docstring of DetTwoBlockBackground.lean cites a non-existent declaration (`stronglyRayleigh_singleton_and_pf2_rr2`). The same file is candid that its d ≤ 3 result is "a trivial pigeonhole boundary check".
- **Rapid incremental frontier-pushing.** PRs #185 → #189 → #190 → #206/#207 → #216 → #218 → #223 within about 2 days (2026-12-08 to 12-09) moved from 1 cutoff to 2 cutoffs (B = 0, d ≥ 3), then 2 cutoffs with background, then 3 cutoffs, and from n = 4 to all n at degree 3. Each note ends with an "Honest Scope / Remaining Frontier" section, and those sections were later superseded by the next PR. Several "open" items in earlier notes are therefore stale: DetTwoBlockBackground docstring, DET_TWO_CUTOFFS_AND_HERMITIAN §3, and DeterminantalCutoff/README "three or more are open".
- **Numerical exploration guided the conjectures.** Random-matrix trials are quoted (200/200, 500/500, 2,000/2,000, 5,000, 149/149). No scripts for these trials were found in the repo: check_intervals.py has no det/Goldman hits, and DeterminantalCutoff/check_paper.py covers only that note's statements. Treat these counts as unreproducible as committed.
- **Proof-technique choices stated as goals.** "Basis-free", "no CS decomposition, no spectral theorem, no integrals". This holds for the JacobiDefect, GoldmanTwoBlocks and GoldmanThreeBlocks modules. DetAllDegLowerCutoff and DetAllDegTwoBlockPF2 do use Mathlib's spectral theorem.
- **AI involvement.** DeterminantalCutoff/README.md says that note "was written with substantial AI assistance, as its last section says". The `[tooling]` PR prefixes mark tooling-track contributions.

## VI. Consolidated index of counterexamples and barrier witnesses

Lean-certified (all "Lean, kernel-checked (finite instance)" unless noted; details in the Part where listed):

| # | Refutes / shows | Lean declaration | File | Part |
|---|---|---|---|---|
| 1 | Proper block-sum conditioning preserves NA for non-identical balls (Cov = +1/4) | `IntervalUrns.Extensions.laminar_nonidentical_counterexample` | `Extensions.lean` | I |
| 2 | Weighted spanning-tree vertex degrees are negatively correlated (self-posed Conj. 3 sub-claim; Cov(d₂,d₃) = +3/841, diamond graph) | `IntervalUrns.Conjectures.spanning_tree_degree_counterexample` | `LaminarAndConjectures.lean` | I |
| 3 | Multi-urn MLR monotonicity without log-concavity (4/13 < 1) | `IntervalUrns.Conjectures.multi_urn_non_lc_mlr_counterexample` | `LaminarAndConjectures.lean` | I |
| 4 | Laminar CNA extends to crossing "at least one" constraints (Cov = +2/81) | `IntervalUrns.CoupConjectures.nonlaminar_lower_threshold_counterexample` | `CoupConjectures.lean` | I |
| 5 | Greedy Ambassador (λ = ∞) preserves NA (Cov = +1/98) | `IntervalUrns.CoupConjectures.greedy_ambassador_counterexample` | `CoupConjectures.lean` | I |
| 6 | Slow-play with ε < 1/4 preserves NA (exact iff in ε) | `IntervalUrns.CoupConjectures.coup_slow_play_phase_transition` | `CoupConjectures.lean` | I |
| 7 | Ambassador with λ = 200 preserves NA | `IntervalUrns.CrossRepoTheorems.finite_lambda_ambassador_counterexample` | `CrossRepoTheorems.lean` | I |
| 8 | Any λ ≠ 1 Ambassador preserves NA (family: K chosen from λ) | `IntervalUrns.BoldAdvances.ambassador_hypergeom_pos_cov_of_ne_one` (general λ, not a finite instance) | `BoldAdvances.lean` | I |
| 9 | Sequential auditing dominates for arbitrary exchangeable priors (weights (1,0,6,3): 0 < 2/3) | `IntervalUrns.CrossRepoTheorems.sequential_auditing_exchangeable_counterexample` | `CrossRepoTheorems.lean` | I |
| 10 | Lorentzian ⇒ negative correlation (degree 3, Cov = +3/361) — **numerals only for the covariance part** | `IntervalUrns.CrossRepoTheorems.lorentzian_deg3_positive_cov_counterexample` | `CrossRepoTheorems.lean` | I |
| 11 | Real stability can be weakened to Lorentzian in 3-block CNA (H = 6xyz+3xz²+3yz²+2z³; Cov = +3/196) | `IntervalUrns.BoldAdvances.lorentzian_not_rr2_and_pos_cov` | `BoldAdvances.lean` | I |
| 12 | Interval truncation preserves real-rootedness ((1+t)⁴ on degrees [1,3]) | `IntervalUrns.StronglyRayleighIntervalNA.barrier_real_rootedness_fails` | `StronglyRayleighIntervalNA.lean` | IV |
| 13 | Feder–Mihail on all of [N] after a lower cutoff (in/out pair, Cov = +1/9, measure (z₀+z₃)(z₁+z₂)) | `IntervalUrns.StronglyRayleighIntervalNA.barrier_in_out_positive_corr` | `StronglyRayleighIntervalNA.lean` | IV |
| 14–15 | Scalar root-endpoint monotonicity for two-sided interval [1,3] (SEP measures on Fin 7 / Fin 8) | `counterexample_a1_interval_13`, `counterexample_b1_interval_13` | `IntervalRootMonoCounterexamples.lean` | II |
| 16 | One-cutoff determinantal inequality for α > 1 (family, every d ≥ 2; defect (1−α)2^{d−2}) | `IntervalUrns.DetAllDegApplications.det_all_deg_phase_transition_counterexample` | `DetAllDegApplications.lean` | V |
| 17 | A lower cutoff preserves real stability (zero of (x+y+z)³−(x+y)³ in ℍ³) | `IntervalUrns.DetAllDegApplications.non_polya_schur_lower_cutoff_witness` | `DetAllDegApplications.lean` | V |
| 18 | Upper-cutoff symbol (X+1)^d − X^d is real-rooted for d ≥ 3 (barrier theorem, general d) | `upperCutoff_symbol_not_realRooted` | `NonPolyaSchur.lean` | II |

Numerical-only or prose-only refutations (no Lean): compound matrix 𝒥_k not globally PSD for d ≥ k+2 (~26% of random instances at k=2,d=4); decoupled "diamond" inequality for two cutoffs with 5+ blocks; Barrier 2 full-configuration stochastic coupling on (z₀+z₃)(z₁+z₂); Witten/Helffer–Sjöstrand tilting not covariance-monotone (7/200); convex-mixture route (structural); pairwise NC across the cut (e ∈ R, f ∉ R, +4.77e−2 on Det(8,4)); fiberwise (K,L) RR₂ decomposition at n ≥ 4; marginal 2-block polynomial not real-stable ((x+u)⁴ example, computed in prose); naive multi-vertex orientation comparison (claimed false, no example); pure boundary-minimum argument for `PF2TiltRR2 3 4 2` (dip −7.9e−3). Most of these refute *proof strategies*, not conjectures. No scripts for the quoted random-trial counts were found in the repository (only `check_paper.py`, `check_intervals.py` exist, which test paper statements).

## VII. Consolidated conjectures and open questions

### VII.a Literature-posed

| Question | Source | Status per these notes |
|---|---|---|
| **Chan's Question 7.1**: are generalized threshold/interval urn measures CNA? | S. H. Chan, arXiv:2509.06273 §7.1, which attributes it to Kahn–Neiman [KN12 §5] (Kahn–Neiman also ask, as their Question 13 per Chan's §1, whether generalized independent urn measures are CNA). | Answered affirmatively by the IntervalUrns main paper (summarized elsewhere). Chan notes a negative answer for threshold measures would have disproved Pemantle's conjecture that CNC ⇒ CNA. |
| **Goldman's conjecture** (k ≥ 3 avoided sets; conditional negative correlation for DPPs) | A. Goldman, arXiv:1905.03579 (Conjecture 1); arXiv:2005.12824 (inequalities (I-8)/(I-10); proves k ≤ 2 for DPPs as Theorems 1, 3) | k = 3 DPP case at the (0,0)<(1,1) minor: Lean (`dpp_goldman_three_sets`); k = 3 all SR: Lean (`stronglyRayleigh_goldman_conjecture_k3`); all k, all SR: SR-Goldman main paper (summarized elsewhere). Several notes still call k ≥ 3 open (stale). |
| Pemantle's CNC ⇒ CNA question | via Chan §7.1 (R. Pemantle, J. Math. Phys. 2000) | Context only; not addressed. |

### VII.b Self-posed (by the notes; mostly AI-generated during the sprint)

Competing urns / Coup (Part I):
1. Conj. 1' — elementary (non-Lorentzian) finite-m ULC of P(B_v=k)/C(m,k) for **non-identical** balls. Open (i.i.d. case proved; ULC itself proved via Lorentzian route).
2. Conj. 3' — disjoint-block counts of homogeneous SR measures satisfy 2-urn RR₂ under product `Ordered` tilts ⇒ interval-report CNA. **Proved** for n = 3 (all d; `realStable3_tilted_cna`, `srBlockLaw_3block_pf2RR2`), d = 2 (all n), d = 3 (all n; `pf2TiltRR2_deg3_all_n`). **Open** for d ≥ 4, n ≥ 4 (only the unit-box adjacent minor is proved, `stronglyRayleigh_allK_unitBox_rr2_minor`). Evidence originally 0/900 exact trials. (`BOLD_ADVANCES.md`'s blueprint still marks all n ≥ 4 open — stale.)
3. Conj. 4 — k-subset competing urns with SR draws. Open (0 violations at k = 2).
4. Conj. 5 — spectral independence / rapid mixing of Kawasaki ball-swap dynamics under `Ordered` tilts. Open; the Gershgorin lemma in `CrossRepoTheorems.lean` is explicitly *not* this.
5. Conj. A — row-wise RR₂/CNA for R×n contingency tables with cellwise `Ordered` weights (Fisher–Yates). **Partly resolved**: rows/columns are NA when non-target rows carry only exponential cell weights c^X/X! and the target row carries `Ordered` tilts (`fisher_yates_row_NA`, `fisher_yates_row_reports_tilted`, `ContingencyRowNA.lean`, PR #180, via "other rows become balls"); binary (0/1) tables with forced cells: proved (`binary_contingency_row_cna`); row/column RR₂ for weighted Fisher–Yates: proved (`fisher_yates_row_rr2`). Arbitrary `Ordered` (e.g. interval) weights on cells of *other* rows: open per notes (0/1,184 exact failures). Variant A' (uniform tables in a box) and Conj. C3 (Poisson-log-concave slack, multi-role): open.
6. Conj. B1 multi-round (iterated Challenge–Reveal–Replace): open (0/534).
7. Conj. B2 part 1, partial-deck uniform Ambassador (λ = 1, h_d > r): open. (Part 2 resolved: λ_c = 1.)

Real-stable / Rayleigh / frameworks (Part II):
8. General homogeneous SR interval-report conjecture: `srBlockLaw` ∈ `IntervalRR2 d n` / `PF2RR2 d n` for all d, n (`INTERVAL_RR2.md`) — same frontier as 2.
9. Do IntervalRR2/PF2RR2 hold for homogeneous Lorentzian non-SR measures (Fano F₇: 0/2,000 violations), and fail for non-Lorentzian Rayleigh ones? Open, numerical only. Note: the deg-3 Lorentzian counterexamples (#10, #11 in §VI) show Lorentzian alone does not give NA in the *count* setting, so this question is about specific matroid measures.
10. Karlin–Rinott S-MRR₂ for SR block-count laws with n ≥ 4 (⇔ `PF2TiltRR2 d n (n−2)`, Lean-proved equivalence `pf2TiltRR2_top_iff_all_realStable_isSMRR2`). Open for d ≥ 4.
11. Degree-3, n ≥ 4 lower cutoff beyond the 3/4 boundary (`NON_POLYA_SCHUR.md`) — likely subsumed by later SR lower-cutoff and degree-3 all-n PF₂ results (link not verified).
12. General d ≥ 3, n ≥ 4 with arbitrary `Ordered` tilts (`REAL_STABLE_MULTIBLOCK.md`) — d = 3 later proved; d ≥ 4 = item 2.
13. Two-sided / mixed lower+upper cutoffs for general SR (`RAYLEIGH_LOEWNER_FUNCTOR.md`, 0/3000); full two-sided [L₁,U₁]×[L₂,U₂] RR₂ needs a non-endpoint invariant (`INTERVAL_ROOT_MONO_COUNTEREXAMPLES.md`). Open.
14. Efron truncation monotonicity / `HasSelfWeightPos` and `HasCNA1` for interval-conditioned SR (`FEDER_MIHAIL_EFRON_BRIDGE.md`, `QUOTIENT_FEDER_MIHAIL.md`) — superseded by `stronglyRayleigh_interval_full_NA` (homogeneous; `generalSR_interval_full_NA` for general SR).
15. Contingency "Open Frontier 2": RR₂ for R×n tables with general PF₂ cell weights. Open.

SR conditioning (Parts III–IV):
16. Top rung of the PF₂ ladder `PF2TiltRR2 d n k`, k ≥ 2, for d ≥ 4 — **the central remaining open problem** of the SR-interval programme (d = 2, 3 proved).
17. "Frontier B": wider non-commuting background windows (U_r − L_r ≥ 2, e.g. d=4, n=4, [1,4]×[1,4]). Open.
18. Multi-element probes with general two-sided intervals on several blocks; d ≥ 4, n = 4 with two two-sided intervals (0/1,600+ tests). Open.
19. All-m simultaneous arbitrary intervals for all homogeneous SR / projection DPPs / SEP ("Open (0 numerical counterexamples)" in the Synthesis table); proved only for weighted k-subsets / conditional Bernoulli.
20. Non-homogeneous SR, one-block interval full NA — addressed later by `StronglyRayleighGeneral.generalSR_interval_full_NA` (Part III).
21. Plücker positivity of the k-cutoff Jacobi-defect compound 𝒥_k on decomposable bivectors (0/2,000 + 250k adversarial steps); k = 2, 3 formalized (`det_two_blocks_detW2_strict`, `det_three_blocks_detW3_strict`), general k open.
22. Speculation that the "true mechanism is Lorentzian/Hodge–Riemann" (based on F₇ and Vámos V₈ numerics). The note's claim that V₈ is "non-SR" is **likely wrong**: Wagner–Wei (arXiv:0709.1269, "A criterion for the half-plane property", verified title; abstract: HPP verified "for seven small matroids that resisted the efforts of Choe, Oxley, Sokal, and Wagner") — I recall V₈ is among them but did not confirm from the full text.

Determinantal (Part V):
23. k ≥ 4 DPP cutoffs via a reverse-triangle inequality √J_hard ≥ |√J₁ − √J₀| (superseded by the SR-Goldman paper).
24. Higher minors (i₁,j₁)<(i₂,j₂) for d ≥ 4 under non-Pólya–Schur cutoffs (200/200 numerical at d = 4); exterior-square inequality for k ≥ 3 non-commuting background blocks (500/500, 2,000/2,000). Open.
25. Interval reports of length ≥ 3 for non-determinantal real-stable cubics, n ≥ 4 — later covered by the degree-3 all-n PF₂ theorem (`stronglyRayleigh_deg3_all_n_simultaneous_pf2_cna`), since that applies to all degree-3 real-stable tensors (link per Part III; verify before citing).

## VIII. Methodology and process (synthesis for an article on AI-assisted frontier mathematics)

Timeline (from `git log` and merged PR bodies; all in `docs/research/IntervalUrns/**` unless noted):
- **2026-12-05 (Codex).** Initial proof of the competing-urn results: commits authored by "Codex" (Kahn–Neiman orientation reduction, saturated-vertex case, threshold slices, homogeneous conditional association) → PRs #134–#137 ("OpenAI Codex assisted … with the research, formalization, and proof"). The README links an earlier human/agent "original proof notebook and slot enumerator" in a separate repo (`aviadr1/open-math-agents`, research/strongly-rayleigh-sequential-truncation-monotonicity/CompetingUrnIntervals.md) with exact enumeration (35,589 same-urn + 61,491 cross-urn pair comparisons; 5,547 conditional-event comparisons).
- **2026-12-05/06 (Antigravity).** PR #138 posts `EXTENSIONS_AND_CONJECTURES.md` with **six self-posed conjectures** ("Antigravity assisted with the original mathematical development and note. Codex revised the descriptions …"); PR #141 resolves three of them and disproves a sub-claim; PRs #142/#147 post and then prove Coup-driven conjectures.
- **2026-12-08 (Antigravity, ~40 PRs, #176–#215).** Rapid frontier-pushing: real-stable 3-block CNA, n ≥ 4 blocks, Pólya–Schur machinery, determinantal Jacobi-defect identities, SR lower cutoffs, Rayleigh-matrix Loewner functor, k-cutoffs, homogenization, PF₂ ladder, frameworks (Quotient-Feder–Mihail, FM–Efron bridge), self-audit (`STRUCTURE_TEST_DRIVE.md`). PR bodies: "AI-assisted discovery and Lean 4 formalization (Antigravity)".
- **2026-12-09 (Antigravity/Gemini, then Claude Code).** Goldman line: 2 blocks → 3 blocks → BK for ≤5 sets → all k (#216–#230; "Antigravity / Gemini" named in #226, #228, #230, #235); degree-3 all-n PF₂ (#232). Claude Code (Opus 5.5 / Fable 5.2) wrote the two papers and the Goldman-own-form restatement, formalized remaining paper statements (#175, #180, #190, #233, #234, #237, #238) and fixed a broken main build (#236). Commit trailers in scope: 22 "Claude Fable 5.2", 9 "Claude Opus 5.5", 2 "Codex".

Patterns worth reporting (with evidence):
1. **Conjecture → stress test → Lean proof or Lean counterexample.** Notes state self-posed conjectures with exact-rational test counts, then later PRs either prove them or certify small exact counterexamples by `norm_num`/`decide` (§VI). Dead ends are sometimes *formalized as barriers first* ("Before finding the right catapult, we formalized two exact counterexamples proving why naive approaches fail", `STRONGLY_RAYLEIGH_INTERVAL_NA.md`).
2. **Prior-art correction.** `DET_ALL_DEG_JACOBI_DEFECT.md` (PR #185) presented two-cutoff DPP negative correlation as open; PR #189 added a "Prior art (Goldman 2020/2023)" section and PR #190 limited the claim to "new proof + formalization"; `DeterminantalCutoff/README.md`: "What is new is the proof, not the results." Many "breakthrough" items are re-proofs of classical results (Walkup 1976, Efron 1965, Joag-Dev–Proschan 1983, BBL 2009 Thm 4.9 and homogenization, Feder–Mihail 1992, Grace–Walsh–Szegő, Laguerre, Gauss–Lucas, PF₂ convolution closure, real stability of PSD determinantal polynomials).
3. **Review-driven renames to make hypotheses visible.** PR #204 (addressing review comments on #188, #192, #195, #198, #200) removed a positivity hypothesis via `srShift` and renamed theorems to carry their real hypothesis (`…missesAtMostOne…`, `…fillsAtMostOne…`); PR #230 renamed `stronglyRayleigh_all_k_pf2_rr2` → `…soft_lower_cutoff_rr2` (weights were two-level, not general PF₂) and relabeled a pigeonhole-trivial theorem as trivial. Notes citing old names were not updated (`RAYLEIGH_K_CUTOFFS.md`, `RAYLEIGH_LOEWNER_FUNCTOR.md`, `STRONGLY_RAYLEIGH_GOLDMAN_ALL_K_MULTIPROBE.md`).
4. **Prose overreach vs Lean.** Examples: `STRONGLY_RAYLEIGH_ALL_K_BOXES.md` ("breaks the non-commuting k ≥ 2 barrier for all d ≥ 4") vs one adjacent minor on unit windows; Synthesis table "arbitrary-k cutoffs: Proved" vs `MissesAtMostOne` hypothesis; "negative association" vs two-count negative covariance (`StronglyRayleighTwoBlocksNegCov`); Hermitian theorems prove only the real part (`0 ≤ (…).re`); `goldman_thm3_allDeg` is an n = 4 block form; alias `burton_pemantle_transfer_current` names a theorem that is not formalized; `spectral_independence_of_l1_influence_le_one` is a Gershgorin lemma (self-flagged); `lorentzian_deg3_positive_cov_counterexample` certifies the covariance only as bare numerals; `competingUrns_multi_interval_full_na` is in generating-function form without a disjointness hypothesis. Docstrings cite two non-existent declarations (`stronglyRayleigh_singleton_and_pf2_rr2` in `DetTwoBlockBackground.lean`; `weightedSubset_multi_interval_full_na` in `EfronMultivariateNA.lean`).
5. **Stale "open" labels.** `DeterminantalCutoff/README.md` ("three or more are open"), `STRONGLY_RAYLEIGH_LOWER_CUTOFF.md`, `STRONGLY_RAYLEIGH_GOLDMAN_TWO_BLOCKS.md` (Goldman k ≥ 3 open), `COUP_CONJECTURES.md` (B2 open), `BOLD_ADVANCES.md` (n ≥ 4 open), `CONTINGENCY_TABLES.md` (Frontier 1 open), `docs/research/CommittedCoup/ProgramProgress.md` (3A.2 "Evidence" though the information-only model is now a Lean theorem).
6. **Redundancy.** BBL homogenization formalized twice independently (`StronglyRayleighHomogenization.lean` PR #210; `StronglyRayleighGeneral.lean` PR #213); BK/Goldman set version in two files (`StronglyRayleighGoldmanBK.lean`, `StronglyRayleighGoldmanBKAllK.lean`); duplicated `SymTensor`/`RealStable` stack later unified (PR #211); two theorems named `det_all_deg_lower_cutoff_rr2` in different namespaces.
7. **CI breakage after merge.** The "Optional Mathlib proofs" workflow failed on two main pushes on 2026-12-09 ("Lift all-k Goldman PF2 cube…", "Prove exact spanning-tree indicator characterization…"); PR #236 ("Fix the main build: spanning-tree hypothesis in ust_goldman_conjecture") repaired the latter. Current main is green on all `.lean` content.
8. **Reproducibility of numerics.** Exact-arithmetic checkers exist for paper statements (`IntervalUrns/check_paper.py`, `check_intervals.py`, `StronglyRayleighGoldman/check_paper.py`, `DeterminantalCutoff/check_paper.py`, labeled "tests, not proofs"); the many random-trial and hill-climbing counts quoted in research notes (0/900, 0/1,184, 0/534, 200/200, 5,000, 15,000 steps, 250k steps, 60,000 steps, 7/200, etc.) have **no committed scripts**.
9. **Style.** Heavy promotional vocabulary ("Bold Advances", "Grand Synthesis", "GRAND UNIFIED", "catapult", "Crown Corollary", "n-line proof") is typical of the agent-generated notes; `STRUCTURE_TEST_DRIVE.md` is a notable counter-example — an explicit "honest verdict" that two of its own frameworks do not shorten SR proofs. `INTERVAL_RR2.md` records a "Rule of Three" for introducing new predicates.
10. **Authorship/disclosure.** Catalog entries credit `aviadr1` with "Formalization and proof assisted by OpenAI Codex"; both main papers carry "Use of AI tools" sections and are marked as drafts written with substantial AI assistance; `IntervalUrns/README.md` states the interval-urn paper is not approved for posting.

## IX. Caveats on this dump

- Statuses rest on the CI audit + grep, not on a local rebuild.
- Sub-agents compared prose with Lean statements for key theorems, not for every declaration; "Lean, kernel-checked" means the stated Lean declaration is proved, not that the note's prose is.
- Novelty against the literature was not assessed beyond what the notes say; several items are known theorems.
- Numerical claims in notes could not be reproduced (no scripts).
- `factorMult_exact_pin` / `factorMult_len2_interval`, cited by SR notes, are defined in `RealStablePolyaSchur.lean` (lines 1032, 1078), not in the files whose notes mention them; they exist and are audited.

## X. Citations

#### A. References cited by arXiv ID in the scoped notes / Lean docstrings (verified)

Each ID was fetched from `https://export.arxiv.org/abs/<id>` on 2026-12-10 and the `<title>` read back.

| arXiv ID | Author(s) | Title (as returned by arXiv) | Year | URL | Where cited (count of occurrences) | Verified |
|---|---|---|---|---|---|---|
| 2509.06273 | Swee Hong Chan | Normalized matching property for competing urn models | 2025 (v1 2025-09-08) | https://arxiv.org/abs/2509.06273 | `IntervalUrns/README.md`, `EXTENSIONS_AND_CONJECTURES.md`, `BOLD_ADVANCES.md` (links to §7.1 "Question 7.1" and §7.4 "External fields" of the HTML v1); 9 occurrences | Yes. Question 7.1 there reads "Are generalized threshold (resp. interval) measures (CNA)?" and is attributed by Chan to Kahn–Neiman [KN12, §5]; §7.4 is "External fields". |
| 2005.12824 | André Goldman | The CS decomposition and conditional negative correlation inequalities for determinantal processes | 2020 (latest version 2023-12) | https://arxiv.org/abs/2005.12824 | most-cited ID (26 occurrences), DET_* notes, SR Goldman notes, `GoldmanConjectureForms.lean` (inequalities (I-8), (I-10)) | Yes |
| 1905.03579 | André Goldman | A note related to the CS decomposition and the BK inequality for discrete determinantal processes | 2019 (published J. Appl. Probab. 60 (2023) per the repo's bibliographies) | https://arxiv.org/abs/1905.03579 | 6 occurrences (Conjecture 1 of that note = "Goldman's conjecture") | Yes |
| 1001.0610 | Jeff Kahn, Michael Neiman | Conditional negative association for competing urns | 2010 (Random Structures Algorithms 41 (2012) per repo bib) | https://arxiv.org/abs/1001.0610 | `IntervalUrns/README.md` (Lemma 8, page 9 link), several notes | Yes |

#### B. References with arXiv IDs appearing only in the repo's LaTeX bibliographies (verified; listed for completeness)

| arXiv ID | Author(s) | Title | Year | URL | Verified |
|---|---|---|---|---|---|
| 0707.2340 | J. Borcea, P. Brändén, T. M. Liggett | Negative dependence and the geometry of polynomials | 2007 (J. Amer. Math. Soc. 22 (2009)) | https://arxiv.org/abs/0707.2340 | Yes |
| 1902.03719 | P. Brändén, J. Huh | Lorentzian polynomials | 2019 (Ann. of Math. 192 (2020)) | https://arxiv.org/abs/1902.03719 | Yes |
| math/0605678 | P. Brändén | Polynomials with the half-plane property and matroid theory | 2006 (Adv. Math. 216 (2007)) | https://arxiv.org/abs/math/0605678 | Yes |
| 0911.3569 | D. G. Wagner | Multivariate stable polynomials: theory and applications | 2009 (Bull. AMS 48 (2011)) | https://arxiv.org/abs/0911.3569 | Yes |
| 0709.1269 | David G. Wagner, Yehua Wei | A criterion for the half-plane property | 2007 | https://arxiv.org/abs/0709.1269 | Yes (looked up by me to check the Vámos "non-SR" remark in `STRONGLY_RAYLEIGH_ALL_K_BOXES.md`; not cited in the repo) |

**Bibliography errors found:**
1. `docs/research/IntervalUrns/goldman_bk_paper.tex` (line ~307) cites arXiv:2509.06273 as S. H. Chan, "*Negative dependence in competing urns and beyond*". arXiv returns the title "Normalized matching property for competing urn models"; the other bibliographies in the repo use the correct title. (The draft's own "Superseded" banner acknowledges this.)
2. `docs/research/IntervalUrns/STRONGLY_RAYLEIGH_LOWER_CUTOFF.md` lines 17–18 cite arXiv:2005.12824 as André Goldman, "*On the negative correlation of determinantal point processes conditioned on not containing a set*". That is **not** the arXiv title ("The CS decomposition and conditional negative correlation inequalities for determinantal processes"); not flagged anywhere in the repo. Also, the repo's bibliographies give two different titles for arXiv:2005.12824 ("The CS decomposition …" as the arXiv title; "The cosine–sine decomposition …" as the J. Theoret. Probab. 38 (2025) title) — plausibly the arXiv vs journal title, not verified against the journal.

#### C. Named references without an ID in the notes (not invented; bibliographic data where given is from the repo's own .tex bibliographies; IDs I added were verified on arXiv)

| Name as cited in notes | Bibliographic data | Notes on verification |
|---|---|---|
| Feder–Mihail (balanced matroids; pivot/"Feder–Mihail" argument) | T. Feder, M. Mihail, *Balanced matroids*, STOC 1992, pp. 26–38 (repo bib) | no arXiv |
| Efron (1965) monotonicity | B. Efron, *Increasing properties of Pólya frequency functions*, Ann. Math. Statist. 36 (1965) 272–279 (repo bib) | no arXiv |
| Joag-Dev–Proschan (1983) | K. Joag-Dev, F. Proschan, *Negative association of random variables, with applications*, Ann. Statist. 11 (1983) 286–295 (repo bib) | no arXiv |
| Karlin–Rinott (1980), strongly MRR₂ | S. Karlin, Y. Rinott, *Classes of orderings of measures and related correlation inequalities. II. Multivariate reverse rule distributions*, J. Multivariate Anal. 10 (1980) 499–516 (repo bib) | no arXiv |
| Pemantle (negative dependence; CNC ⇒ CNA question) | R. Pemantle, *Towards a theory of negative dependence*, J. Math. Phys. 41 (2000) 1371–1390 (repo bib) | arXiv:math/0404095 — title verified ("Towards a theory of negative dependence"); ID not cited in notes |
| Lyons (determinantal measures) | R. Lyons, *Determinantal probability measures*, Publ. Math. IHÉS 98 (2003) 167–212 (repo bib) | not looked up |
| Burton–Pemantle (transfer current) | R. Burton, R. Pemantle, Ann. Probab. 21 (1993) 1329–1371 (repo bib) | no arXiv |
| Benjamini–Lyons–Peres–Schramm | *Uniform spanning forests*, Ann. Probab. 29 (2001) 1–65 (repo bib) | not looked up |
| Choe–Oxley–Sokal–Wagner / Choe–Wagner (Rayleigh matroids, Fano matroid F₇) | COSW04: Adv. Appl. Math. 32 (2004) 88–187 (repo bib); "Choe–Wagner 2006" cited by name only in `INTERVAL_RR2.md` | Choe–Wagner 2006 not identified |
| van den Berg–Kesten (BK inequality); van den Berg–Jonasson | J. Appl. Probab. 22 (1985) 556–569; PTRF 154 (2012) 835–844 (repo bib) | no arXiv checked |
| Dubhashi–Ranjan (balls and bins) | Random Structures Algorithms 13 (1998) 99–124 (repo bib) | — |
| Walkup (1976) binomial convolution | named only ("Walkup's Theorem (1976)") | not looked up; no bib entry in scope |
| Brändén–Huh (2020) bound 2(1−1/d) | = arXiv:1902.03719 above | verified |
| Borcea–Brändén–Liggett (BBL) | = arXiv:0707.2340 above | verified |
| Borcea–Brändén Pólya–Schur theory (cited as "Pólya–Schur") | named only in notes | (one related paper, arXiv:math/0607416 "Polya-Schur master theorems for circular domains and their boundaries", exists, but the notes do not specify which Borcea–Brändén paper is meant) |
| Anari–Liu–Oveis Gharan (spectral independence) | named only in `CROSS_REPO_CONNECTIONS.md` | arXiv:2001.00303 "Spectral Independence in High-Dimensional Expanders and Applications to the Hardcore Model" — title verified; ID not cited in notes |
| Buckley–Košir (2007); Vinnikov; Helton–Vinnikov (determinantal representations of hyperbolic polynomials) | named only in `DET_TWO_CUTOFFS_AND_HERMITIAN.md`, `STRONGLY_RAYLEIGH_LOWER_CUTOFF.md`, `STRONGLY_RAYLEIGH_SYNTHESIS.md` | not looked up |
| Brändén (2011) — real-stable polynomials in ≥ 3 variables generally lack symmetric determinantal representations | named only in `STRONGLY_RAYLEIGH_LOWER_CUTOFF.md` | not looked up |
| Kahn–Neiman (2010) balanced-vertex splicing | = arXiv:1001.0610 | verified |
| Choe–Wagner (2006), Fano matroid F₇ Rayleigh | named only in `INTERVAL_RR2.md` | not looked up |
| Gårding (hyperbolic polynomials), Grace–Walsh–Szegő, Nuij operator, Loomis–Whitney, Murota (M-convexity), Marcus–de Oliveira, Witten Laplacian / Helffer–Sjöstrand ("mo-423253", presumably a MathOverflow question id) | named only in SR notes (`STRONGLY_RAYLEIGH_GENERAL.md`, `STRONGLY_RAYLEIGH_ALL_K_BOXES.md`, Lean docstrings) | not looked up |
| Chan (2025) without ID | `STRONGLY_RAYLEIGH_APPLICATIONS.md` §4 | presumably arXiv:2509.06273 |
| Schoenberg / Karlin–Proschan PF₂ convolution closure; Helton–Vinnikov; Laguerre; Szegő; Gauss–Lucas; Cauchy–Binet; Jacobi complementary minors | classical results, named only | — |
| Dekel–Piccione | named only in `docs/research/CommittedCoup/Literature.md` (outside scope) | — |

# Part 3. Game-theory research: Coup, bluffing, verification, elimination

Source checkout: `game-theory-lean` (local clone at `/root/projects/gtl-lts-proposals`), HEAD `d6036fc` (2026-12-10). HEAD is 5 commits ahead of `origin/main` (`d55d8a2`); those 5 commits only add or remove Left to Solve proposal JSON files, so they touch no Lean file. All paths below are repo-relative.

This is a compilation of what the files say, plus a few checks I ran myself (CI status, arXiv titles, Crossref DOIs). I did not re-run any Lean build or Python script.

---

### 0. How the STATUS labels were assigned

- **Lean, kernel-checked** means all three of the following hold:
  - The declaration is in a library that CI builds and audits:
    - the root lakefile libraries `GameTheory`, `Games`, `Problems`, `Solutions`;
    - `tools/mathlib` (its `verify.py` builds *every* `docs/research/**/*.lean` as module `research.…`, then runs `scripts/audit-proofs.lean`, i.e. kernel replay with an axiom allowlist);
    - `tools/paperlib/PaperLibResearch`.
  - A grep finds no `sorry`, `axiom` or `native_decide` in it. The only hits in scope are comments in `Games/Coup/ProtocolReversal.lean:26` and `Games/Coup/Endgame.lean:5` (the "zero sorry" boasts), plus the deliberate `sorry` closing each template in `docs/lefttosolve/statements/*.lean`. Those templates are **not** built by any CI job.
  - CI evidence via `gh run list`:
    - The last "Optional Mathlib proofs" run on main (`f2ad459`, 2026-12-09) succeeded, and its audit step ran.
    - Main CI on `d55d8a2` succeeded.
    - The last PaperLib run (`1d81eef`, 2026-12-07) succeeded.
    - `git diff f2ad459..HEAD -- '*.lean'` is empty, so every Lean file in scope was green at its current content.
- **catalog-solved**: `status = "solved"` plus an audited `Solutions/` file. **No entry in Coup / ClaimVerification / EliminationContest / DeckResampling is solved.** The only solved bluffing-adjacent entry is `CockroachPoker/SinglePass` (§2.12).
- **paper/notes proof only**: the argument is written in Markdown. A result whose numerical pieces are Lean-checked but whose game-theoretic reduction is on paper is labelled **"paper + Lean-checked ingredients"**.
- **computation evidence only**: comes from a Python or C++ script (named), usually exact `Fraction` arithmetic.
- **disproved (counterexample)**, **conjecture (self-posed)** and **withdrawn** are used as asked.
- Caveat on "kernel-checked": the kernel checks the *formal statement*. Whether that statement faithfully encodes the game question is the authors' modelling claim. I flag the places where the encoding is thin or unusual.

---

### 1. Source inventory (in scope)

| Area | Files |
|---|---|
| Hidden-Coup research program ("CommittedCoup") | `docs/research/CommittedCoup/`:<br>• notes: `README.md`, `ResearchProgram.md`, `BoundedRationalityProgram.md`, `Methodology.md`, `ProgramProgress.md`, `Literature.md`, `ClockPhases.md`, `PersistenceVariance.md`, `RivalHistory.md`, `ThreeSeatHistory.md`, `MarketRelationships.md`<br>• 18 `.lean` files<br>• 15 `.py` scripts |
| Face-up Coup | `docs/research/FaceUpCoup/README.md`, `solve.cpp` |
| Coup game models | `Games/Coup/`: `Rules.lean`, `Challenge.lean`, `Endgame.lean`, `OpeningHands.lean`, `ThreePlayer.lean`, `ProtocolReversal.lean`, `CoinCoup.lean`, `README.md` |
| Elimination contests | `GameTheory/EliminationContest.lean` (proofs), `Games/EliminationContest/Rules.lean` (catalog definitions), `Games/EliminationContest/README.md`, `docs/elimination-contests.md` |
| Left to Solve (LtS) program | • `docs/lefttosolve/challenge-enforced-games-open-problems.md`<br>• `docs/lefttosolve/possession-bluffing-and-verification.md`<br>• `docs/lefttosolve/statements/*.lean` (6 statement templates, each ending in `sorry`, not built)<br>• `docs/lefttosolve/proposals/*.json` (16 files) |
| Game guides | `docs/games/coup.md`, `docs/games/coup-opening-hands.md` |
| PaperLib tier | `tools/paperlib/PaperLibResearch/PerLawDominance.lean`, `BlackwellSmokeTest.lean` |
| Catalog | • `catalog/Coup/*.toml` (16)<br>• `catalog/ClaimVerification/*.toml` (7)<br>• `catalog/EliminationContest/*.toml` (14)<br>• `catalog/DeckResampling/*.toml` (3)<br>• Problems: `Problems/Coup/{ChallengeEquilibrium,ThreePlayerCorrelatedEq}.lean`, `Problems/EliminationContest/*.lean` (8)<br>• `docs/research/programs.toml` defines the program "challenge-enforced-games"<br>• There is no `CoinCoup` catalog topic; Coin-Coup lives under `EliminationContest/HoardUntilForced` |

---

### 2. Catalogue of results

The tables below are grouped by theme. Each row gives the plain statement, the precise form where it is short, the Lean name and file, and the STATUS.

#### 2.1 Coup rules and classical bluffing subgames (`Games/Coup`, `Games` library, Lean core only)

| # | Result | Lean | Status |
|---|---|---|---|
| A1 | Deck facts:<br>• 15 cards; copy-symmetry group of order 7776<br>• 105 two-card deals, 15 canonical hand types<br>• P(fixed role in a 2-card hand) = 39/105 = 13/35<br>• P(fixed role as 1 hidden card) = 1/5<br>Rule invariants: forced Coup at ≥10 coins; Income and Coup unstoppable; Contessa purely defensive. | `Games/Coup/Rules.lean`: `deckSize_eq`, `deckCopySymmetryOrder_eq`, `total_two_card_deals`, `canonicalHandsCount_eq`, `dealsWithRole_eq`, `two_card_role_prob_reduced`, `one_card_role_prob_reduced`, `must_coup_at_ten`, `income_and_coup_unstoppable`, `character_actions_challengeable`, `contessa_purely_defensive` | Lean, kernel-checked |
| A2 | Single-claim challenge game, set up as a 2×2 `MatrixGame` (Honest/Bluff vs Accept/Challenge, prior p/q, gain, penalty). Only the model and one numeric sanity `example` exist. | `Games/Coup/Challenge.lean`: `singleClaimGame` | Model only. The equilibrium value is open (catalog `Coup/ChallengeEquilibrium`, "formalized", unsolved; §3). |
| A3 | Last-influence Contessa block: an attacker should challenge iff 2·pC·c_den < p_den·(c_den − c_num) (equivalently pC < (1−c)/2). On a fresh deck (pC = 1/5) a blind challenge has EV +3/5. | `Games/Coup/Endgame.lean`: `contessa_challenge_iff`, `contessa_blind_challenge_positive_ev`, `contessa_bluff_dominates_pass` | Lean, kernel-checked. Note: `contessa_bluff_dominates_pass` is nearly vacuous: it restates its hypothesis `cNum < cDen`. The dominance argument itself is in the docstring. |
| A4 | Assassin "double-kill" 3×2 bluffing game (prior 1/5):<br>• no pure Nash equilibrium (NE)<br>• "Passive" gets weight 0 in every NE<br>• NE: attacker (3/4 Honest, 1/4 Bluff), defender (1/2, 1/2)<br>• unique value −3/10 (honest play gets −4/10) | `Endgame.lean`: `assassinBluff_no_pure_nash`, `assassinBluff_passive_zero_weight`, `assassinBluff_nash`, `assassinBluff_value_unique` | Lean, kernel-checked |
| A5 | Turn-1 Duke-Tax bluff game (prior 13/35):<br>• no pure NE<br>• NE: bluff 26/77 of non-Duke hands, challenge 2/7<br>• value 286/245 coins over Income | `Endgame.lean`: `dukeTax_no_pure_nash`, `dukeTax_nash` | Lean, kernel-checked |
| A6 | 1v1 coin races, closed form:<br>• Duke-blocked race: mover wins iff c1 ≥ 7 ∨ c1 ≥ c2<br>• open table: mover wins iff ⌈(7−c1)/2⌉ ≤ ⌈(7−c2)/2⌉<br>Both directions proved (wins / cannot win). | `Endgame.lean`: `coinRaceDuke_wins`, `coinRaceDuke_cannot_win`, `coinRaceOpen_wins`, `coinRaceOpen_cannot_win` | Lean, kernel-checked |
| A7 | Three-player one-influence standoff (simultaneous attack-left / attack-right / lay-low): exactly zero-sum; all-lay-low is not Nash. | `Games/Coup/ThreePlayer.lean`: `coupStandoff3_zero_sum`, `all_layLow_not_nash` | Lean, kernel-checked. A non-product correlated equilibrium (CE) is open (catalog `Coup/ThreePlayerCorrelatedEq`, formalized). |
| A8 | Opening-hand counts:<br>• rival hands with a Duke: 23 of 78 given own Duke+Assassin<br>• no theft blocker: 28/78 (holding Duke+Captain)<br>• no Contessa: 45/78 (holding Duke+Assassin)<br>• free peek before Steal: 1540 vs 2660 of 4290 ordered rival pairs, i.e. 35.9% → 62.0%<br>• every counterdeal fits the 3-copy limit | `Games/Coup/OpeningHands.lean`: `duke_given_duke_assassin`, `captain_and_assassin_block_counts`, `peek_before_steal`, `counterdeal_fits_deck` | Lean, kernel-checked (counts). The posterior 23/78 → 92/147 is paper arithmetic. |
| A9 | Three-player Coup has no "perfect" honest opening hand: all 15 hands lose in each of 3 seats to an explicit counterdeal (two rivals with Assassin+Ambassador or Duke+Captain). | Only the deck-fit is in Lean (`counterdeal_fits_deck`). | Paper + Lean-checked ingredients (`Games/Coup/README.md`, `docs/games/coup-opening-hands.md`). The authors call the turn-by-turn argument "a paper proof". |

#### 2.2 Public-card ("face-up") Coup: values, the clock, termination

| # | Result | Where | Status |
|---|---|---|---|
| B1 | Exact face-up duel equities over 8,190 ordered deals:<br>• Duke+Captain is best in first seat (78.11%, start coins (1,2))<br>• Assassin+Captain is best in second seat (89.43%)<br>• first-seat equity on a fresh deal: 46.6213–46.6214% at (1,2); 67.5036–67.5037% at (2,2)<br>• with (2,2) either top hand forces a win from first seat<br>• full 15-hand table; forced-win share 63.96% / 71.54% | `docs/research/FaceUpCoup/solve.cpp` (interval backward induction, integer outward rounding, 48 turns, ≤3e-6 width) | Computation evidence only. Lean verification is open (catalog `Coup/FaceUpOpeningEquity`, proposed). |
| B2 | Face-up, 3–6 players: no hand guarantees survival in any seat. A reachable 3-way tie shows the mover loses whichever target they choose. | `FaceUpCoup/README.md` | Paper/notes proof only |
| B3 | **Tempo-race theorem.** With public cards and no Assassin, the mover wins iff ⌈(7j−c)/r⌉+j ≤ ⌈(7i−o)/s⌉+i, i.e. `turns (a+1) c j ≤ turns (b+1) o i`. Holds for incomes 1..3, coins ≤ 12 and any wasted-move budget N ≤ 20. | `docs/research/CommittedCoup/ClockRace.lean`: `win_iff`. Python cross-check `coup_public_clock.py`: agrees on 3025 states; disagrees on 1230/6776 states with an Assassin. | Lean, kernel-checked |
| B4 | Corollaries:<br>• Duke staircase o ≤ 3⌊(c+1)/3⌋+1<br>• one card each: first to 7 wins<br>• two cards beat one at equal coins | `ClockRace.lean`: `duke_staircase`, `duke_one_card`, `two_cards_beat_one_when_equal` | Lean, kernel-checked |
| B5 | Period-3 "tempo quantum":<br>• Tax saves exactly one turn over Income unless 7j−c ≡ 1 (mod 3) (`tax_quantum`; 2 of every 3 coin counts, `tax_quantum_count`)<br>• `tempoGain_eq`<br>• a card is worth 3 or 4 turns depending on the owner's coins mod 3 (`card_quantum`) | `ClockRace.lean` | Lean, kernel-checked |
| B6 | Five-role public game:<br>• Contessa and Ambassador have no race value: the race law is exact on 9,801 states without Assassin/Captain<br>• the race law fails on 20.6% of states with an Assassin, 18.6% with a Captain<br>• a static 3-coin kill price explains all but 403/13,915 Assassin states | `coup_public_full.py` | Computation evidence only |
| B7 | "Bluff map" over 340 public states: stakes K = Δ/κ take 5 values, giving 5 phases. Bluffing never pays when Tax gains no turn. Placeholder-rate bluff frequencies are 0.09–0.10. | `coup_clock_map.py`, `coup_clock_bluff.py`; the K = 0 case is Lean `bluff_no_gain` (BluffScaling) | Computation evidence plus one Lean lemma |
| B8 | Termination under R1 (budget of wasted moves between card losses) + R2 (no steal-back): every play has ≤ 2M(s)+1 plies, where M = 10000·cards + 100·waste + coins-to-gain. | `docs/research/CommittedCoup/CoupTermination.lean`: `play_bound` | Lean, kernel-checked |
| B9 | Base rules allow endless play (cycles exist). Exact longest game under R1+R2 from the start: 62 / 105 / 152 / 195 plies at budget 0 / 1 / 2 / 3. | `coup_endless_play.py`; also `docs/elimination-contests.md` (Foreign-Aid/block loop) | Computation evidence plus paper. The rules variant is catalog `EliminationContest/ForcingProgress` (proposed). |

#### 2.3 Hidden Coup with private rehearsal and tells (`CommittedCoup/README.md`, `ResearchProgram.md`)

Model:
- Each player privately commits to k imagined two-card hands.
- A false claim looks nervous with probability b_k, with b_k = 1−(1−b_1)(1−λ)^{k−1} as one example law.
- A truthful claimant chooses a nervous rate a ∈ [ℓ,h].
- Benchmark "G18": 2 seats, starting coins (1,2), at most 3 scripts, 18-turn horizon. b_k(λ) = 1 − (7/10)(1−λ)^{k−1}; truthful nervous rate in [1/10, 2/5].

| # | Result | Lean | Status |
|---|---|---|---|
| C1 | Last-influence Captain/Contessa Steal (5 vs 7 coins). Secured claimant win probability V(b) = (1 − dist(b,[ℓ,h]))/2. Illustration: 50% equity with one hand vs 40% with two. | `CaptainTell.lean` (non-module, `import Std`, Int): `fixed_performance`, `best_performance` | Lean (integer certificate for common-denominator probabilities) + paper derivation of the payoff table from Coup moves |
| C2 | General tell alphabet: claimant win probability vs a best reply = Σ_z min(T_z,F_z) = (1 − Σ|T_z−F_z|)/2. | `WeightedTell.lean`: `overlap_le_payoff`, `attaining_response`, `twice_overlap` | Lean, kernel-checked (Int lists) |
| C3 | Binary tell with deliberate acting: V = min(T,F) − d([L−y,U−y], [min(0,m),max(0,m)]). Worked threshold (prior 3/5): value 0.40 up to λ = 3/7, then 0.38 at λ = 1/2. | `WeightedTell.lean`: `prior_penalty`, `optimize`, `worked_threshold` | Lean, kernel-checked |
| C4 | Coverage vs delivery break-even: policy 2 beats policy 1 iff c₂(1−b₂) > c₁(1−b₁), under the stated response regime. Example: 28% / 30.4% / 26.8%. | `WeightedTell.lean`: `coverage_value`, `coverage_switch` | Lean, kernel-checked |
| C5 | Result 2 (load comparison over a whole game):<br>• with truthful range [ℓ,h] and h ≤ b₁ ≤ b₂, technology 1 secures at least what technology 2 does<br>• no single binary garbling preserves all truthful deliveries (rigidity) | `TellComparison.lean`: `rigidity`, `retuned_truth`, `retuned_bluff` | Lean for the channel algebra. The sequential simulation/coupling is paper only. |
| C6 | Result 3: in any finite zero-sum version with polynomial-in-λ chance laws, the value is piecewise rational and opening-support sets change at finitely many λ (parametric LP / Cramer's rule). | — | Paper/notes proof only |
| C7 | Perturbation certificate: values differ by ≤ 1−(1−ε)^N, with N = 36 for G18. | — | Paper/notes proof only |
| C8 | Identification lemma: one binary tell cannot identify three load shares; two tells can (moment formula for w_i). | — | Paper/notes proof only |
| C9 | Non-single-crossing toy: a policy worth λ(1−λ) beats 3/16 only on (1/4, 3/4). | — | Paper (trivial) |

#### 2.4 Three-seat single deal (`ThreeSeatHistory.md`, `ThreeSeatHistory.lean`, all ℚ, `norm_num`)

| # | Result | Lean | Status |
|---|---|---|---|
| D1 | After steady→nervous Taxes, the bluff posterior is 48/103 for an observer with 0 Dukes and 176/291 with 1 Duke. Two rivals can disagree. Nervous→nervous gives 48/59 even with 0 Dukes. | `private_hand_disagreement`, `opening_two_nervous` | Lean, kernel-checked |
| D2 | Second observer after a pass. A bluff survives both rivals with probability 42/143 < (15/26)² (negative dependence from dealing without replacement). | `second_observer_policy`, `bluff_survives_both` | Lean, kernel-checked |
| D3 | Late-game position (coins 7, 10, 5): challenging strictly improves B's guaranteed win iff w_SS > w_DD, i.e. "P(A bluffing) vs P(C holds Duke)". There is no universal ½ threshold. | `deciding_worlds` (algebra) | Lean algebra + paper (reachability and security payoffs) |
| D4 | The same current tell gives opposite challenges depending on the first Tax:<br>• steady→nervous: pass (32/107 vs 123/214)<br>• nervous→nervous: challenge (32/47 vs 63/94)<br>• current tell only: pass (16/31 vs 39/62) | `same_current_tell`, `single_deal_memory_gain` | Lean, kernel-checked |
| D5 | Value of remembering the first tell = 9/3200 (switch probability 423/1600, gain 1/94). | `single_deal_memory_gain` | Lean, kernel-checked |
| D6 | A fresh-load model (correlation neglect) reverses the nervous→nervous decision (267/406 vs 128/203). General margin identity: m² + Var(b), with reversal whenever m² < 3a² < m² + Var(b). | `fresh_load_comparison`, `persistence_margin` | Lean, kernel-checked |
| D7 | Decisions are robust to posterior perturbations below 1/188 in total variation. | — | Paper |
| D8 | "Challenge iff you hold a Duke" is the unique pure equilibrium only for K ≲ 0.07; every pure equilibrium has survival 0 for K ≳ 0.21. The thresholds are unstable (move ×8 with stakes, deck and tells). | `coup_challenge_instance.py` | Computation evidence only |

#### 2.5 Learning a repeated rival (`RivalHistory.md`, `RivalHistory.lean`)

| # | Result | Lean ingredients | Status |
|---|---|---|---|
| E1 | Theorem 1 (exact two-match saddle): V₂ = 491/1250 = 39.28%. The defender passes in match 1 and challenges nervous Steals in match 2 only after a verified nervous bluff. Memory is worth 0.72 percentage points. | `first_best`, `second_best`, `lower_certificate`, `upper_certificate`, `last_bounds` | Paper + Lean-checked ingredients |
| E2 | Theorem 2 (two separated skills): (V₁−v̄)/T ≤ V_T − v̄ ≤ √(π₋d₋π₊d₊)(1−ρ^T)/(T(1−ρ)), with ρ the Bhattacharyya affinity. The advantage of private skill is Θ(1/T). | `charge_nervous`, `charge_pass`, `overlap_bound`, `budget_bound` | Paper + Lean-checked ingredients |
| E3 | Theorem 3 (rates arbitrarily close to the threshold): 0 ≤ V_T − v̄ ≤ (1+√(T−1))/T. For p = 3/5, h = 1/3 and each T there is a two-rate prior with gap ≥ F/(16√T), so the worst case is Θ(1/√T). | `root_increment`, `product_affinity_loss` | Paper + Lean-checked ingredients. The sampling/testing argument is paper only. |

#### 2.6 Structure of the bluff equilibrium (`BluffScaling.lean`, ℚ)

| # | Result | Lean | Status |
|---|---|---|---|
| F1 | A rival's gain from challenging is (L−K)·ℓ_t·[(1−q_C)zF − T]. Bluff frequency, stakes and tell enter only through z = (1+K)βλ/(L−K). The break-even bluff frequency scales exactly as (L−K)/(1+K); challenge probabilities are independent of L. | `challenge_gain_eq`, `challenge_iff`, `same_decision`, `bluff_cutoff_scale` | Lean, kernel-checked |
| F2 | The claimant is indifferent iff the history-weighted chance of being caught equals g/(1+g). There is no bluff when K = 0. | `claimant_indifferent_iff`, `caught_average`, `bluff_no_gain` | Lean, kernel-checked |
| F3 | Each decision switches at β* = (L−K)T/((1+K)λF). Two decisions coincide only on a cross-ratio tie. | `challenge_iff_switch`, `switchPoint_eq_iff` | Lean, kernel-checked |
| F4 | Explicit mixed solution at the flipping decision (reproduces 0.227 and 0.113). | `mix_first`, `mix_second` | Lean, kernel-checked |
| F5 | Observer cognitive load (readability ρ) lowers the likelihood ratio and raises each rival's tolerated bluff frequency. | `seenRatio_zero/one/mono`, `switchPoint_antitone`, `load_raises_switch` | Lean, kernel-checked |
| F6 | Calculator: break-even bluff ≈ 0.11 at the placeholder rates; varying only the tell rates moves it from 0.06 to 0.35. The authors explicitly treat these numbers as inputs-dependent, not facts. | `coup_bluff_calc.py`; laws re-checked in `coup_bluff_laws.py`; `coup_claimant_bluff.py` | Computation evidence only |
| F7 | "Exactly one decision flips at the equilibrium cutoff" with two interacting rivals. | — | Verified on instances only (computation). Not proved. |

#### 2.7 Bounded-rationality "five pillars" (`BoundedRationalityProgram.md`, `ProgramProgress.md`)

| # | Result | Lean / script | Status |
|---|---|---|---|
| G1 | Pillar 1, persistent load, any finite prior:<br>• P(1,1) = m²+σ², P(0,0) = (1−m)²+σ², mixed pairs = 2(m(1−m)−σ²)<br>• persistence shifts each streak by exactly σ²<br>• tolerance-vs-strict receiver sign flip (`dichotomy`)<br>• `coup_load` (3/10, 9/10 → m = 3/5, σ² = 9/100) | `PersistenceVariance.lean`: `pair_true_true`, `pair_false_false`, `pair_mixed`, `pair_total`, `persistence_shifts`, `tolerance_pass`, `strict_pass`, `dichotomy`, `coup_load`, `var_eq`, `var_nonneg` | Lean, kernel-checked |
| G2 | Every streak length t:<br>• P(1^t) ≥ m^t and P(0^t) ≥ (1−m)^t (Jensen)<br>• a single-atom spread raises both, strictly for t ≥ 2<br>• tolerance/strict dichotomy for every t | `PersistenceMoments.lean`: `ones_ge_fresh`, `zeros_ge_fresh`, `split_ones`, `split_zeros`, `split_ones_strict`, `dichotomy_split` | Lean, kernel-checked |
| G3 | r-of-t threshold receivers (Mathlib calculus):<br>• φ_{t,r}′(x) = −t·C(t−1,r−1)·x^{r−1}(1−x)^{t−r}<br>• φ is concave on [0,(r−1)/(t−1)] and convex above<br>• dispersion helps above the peak, hurts below<br>• two-of-three receiver: the optimal persistent load is pure for mean ≤ 1/4; above that it is a barbell on {1/4, 1} with mass 4(1−m)/3 and pass probability (9/8)(1−m) | `ThresholdReceivers.lean`: `hasDerivAt_cdf`, `concaveOn_cdf`, `convexOn_cdf`, `persistence_helps_above`, `persistence_hurts_below`, `two_of_three`, `two_of_three_spread`, `pass_le_pure`, `pass_le_chord`, `barbell_attains` | Lean, kernel-checked |
| G4 | Pillar 2, controlled-channel dominance ("if" direction, one shot). A Markov kernel G with Gf₂ = f₁ and Gτ ∈ T₁ (per truthful law) lets technology 1 secure whatever technology 2 secures in every finite decision problem. | `ControlledChannel.lean`: `dominance`, `secures`, `secures_pointwise`, `binary_result_two` | Lean, kernel-checked |
| G5 | **Correction / counterexample.** The single-kernel "only if" of Conjecture 2A is false:<br>• T₂ = [111/200, 237/250], f₂ = 53/500<br>• T₁ = [14/25, 367/500], f₁ = 277/1000<br>Each truthful law has a pointwise kernel, but no single kernel works. | `ControlledChannel.lean`: `no_single_kernel`, `pointwise_kernel` | Disproved (counterexample), Lean, kernel-checked |
| G6 | **One-shot 2A is an exact iff in per-law form** (T₁ compact convex, T₂ arbitrary), via a separating hyperplane. | `ControlledChannelConverse.lean`: `only_if_pointwise`, `one_shot_iff` | Lean, kernel-checked |
| G7 | Link to the Blackwell–Sherman–Stein theorem in DeepMind's PaperLib:<br>• a kernel exists iff Bayes-risk dominance holds<br>• restatement of the per-law condition<br>• the single-kernel smoke test (sufficiency direction only) | `tools/paperlib/PaperLibResearch/PerLawDominance.lean`: `garbling_imp_perLaw`, `sufficient_iff_kernel`, `kernel_iff_bayesRisk`, `perLaw_iff_exists_bayesRisk`; `BlackwellSmokeTest.lean`: `controlled_garbling_blackwell_sufficient`, `controlled_garbling_minimax_risk_le` | Lean, kernel-checked (PaperLib tier, standard axioms) |
| G8 | Numerical search: 5,627 pairs flagged as dominating at 2,000 directions; all but 6 satisfy the per-law condition. Re-testing those 6 at 400k directions showed they were grid false positives. | `binary_dominance_search.py` | Computation evidence (later subsumed by G6) |
| G9 | Pillar 3A.1, urn instance: two disjoint observer blocks both avoid the m claim cards with probability ≤ product of the marginals (m+k₁+k₂ ≤ N); Coup instance 42/143 < (15/26)². | `ScarcityAudit.lean`: `surv_submul`, `surv_add`, `factor_le`, `coup_survival`, `coup_submul` | Lean, kernel-checked |
| G10 | 3A.2 in hypergeometric/Pólya urns: sequential public auditing never lowered fraud survival below simultaneous.<br>• 0 reversals in 5,343 settings (strict in 795)<br>• ~590 settings per Pólya d ∈ {−1,0,1,2,4}<br>• 333,245 random configurations (strict gain in 41,595) | `sweep_sequential_audit.py`, `public_pass_dependence.py`, `hypergeometric_violation_search.py` | Computation evidence only |
| G11 | 3A.2 fails for general exchangeable priors. Exact counterexample: weights (1,0,6,3) on 0..3 claim cards, rates 1/2 and 1/5 → simultaneous survival 2/3, sequential 0. Failure rate ≈1.4% of random exchangeable laws. Log-concavity is neither sufficient (52/637 reversals) nor necessary. Negative association is "not the driver" (the author's prior expectation was wrong). | `public_pass_dependence.py` (floating-point random search; the 1,824/60,000 MTP2 search is *not* in the script) | Disproved (counterexample) for the unrestricted-exchangeable version; computation evidence |
| G12 | Strategically coupled observers: 11,842/12,000 settings have every pure equilibrium ≥ the naive survival; 158 straddle; none are all below. Equilibrium selection decides the sign. An apparent 0.08% reversal was an artifact of best-response iteration. | `coupled_audit.py` | Computation evidence only |
| G13 | Pillar 3B, two-supplier instance: switch iff posterior > θ = b/(1+δ), and θ − c = δ(π − θ). Negative dependence raises the threshold only when π > θ (grid of 8,113 settings: rose 4,179 / fell 3,902 / equal 32). This contradicts 3B "as written". | `OutsideOptionThreshold.lean`: `switch_iff`, `threshold_shift` | Disproved (counterexample to the stated form), Lean, kernel-checked. The authors note another reading of the benchmark might rescue it. |
| G14 | Pillar 4B, price of correlation neglect, 18 settings: 11 have zero price; 7 have an equilibrium price of 0.012–0.105 vs a fixed-policy loss ≤ ~0.002. The seller raises dispersion against a naive buyer. | `price_of_correlation_neglect.py` | Computation evidence only (Stackelberg grid) |
| G15 | Pillar 5: within one opponent-response region, the repertoire size is single-crossing in λ (the set favouring the larger repertoire is a lower interval). Sufficient condition for a single hand: c_k(1−λ)^{k−1} ≤ c₁. | `RepertoireSingleCrossing.lean`: `single_crossing`, `brand_collapse` | Lean, kernel-checked |

#### 2.8 Market-relationship benchmarks (`MarketRelationships.md`; all written proofs)

| # | Result | Status |
|---|---|---|
| H1 | Price of concealment (perfect public record): with K = sup h(x)/(2q(x)), a withholding cost c ≥ K caps the seller's net return at K for every horizon; c < K gives Θ(T) rent. | Paper/notes proof only |
| H2 | Two-field record: joint availability x (common event) vs x² (independent) gives cutoff 1/2 vs ∞. | Paper |
| H3 | Mandatory retention, m fields: minimax mistake cost Θ(T^{1−1/m}) (Hölder plus a matching construction). | Paper |
| H4 | Noisy public records: cutoff K_noisy = max_x h/(2 d_x), with d_x = q·TV. Rent is linear below, O(√T) at the cutoff, O(1) above (martingale, Pinsker, entropy). | Paper (authors: "relationship to existing nonrevealing-game results needs checking") |
| H5 | Bundle identification failure: two populations with identical marginals and opposite optimal bundle decisions. | Paper (elementary) |
| H6 | With randomized topic assignment, cross-topic covariance is −δ_iδ_j·k(d−k)/(d²(d−1)), which lets an experiment separate "preparation" from "scalar skill". | Paper |

#### 2.9 Elimination contests (`GameTheory/EliminationContest.lean`, `GameTheory` library, Lean core + `GameTheory.Rational`; notes `docs/elimination-contests.md`)

Model:
- n survivors share a unit prize if play stalls.
- A designated player can remove up to k rivals at cost c each; others pass.
- U_n(j) = 1/(n−j) − jc, and V_n = max{1/n, 1/(n−k) − kc}.

| # | Result | Lean | Status |
|---|---|---|---|
| I1 | U_n(j) − 1/n = j(1/[n(n−j)] − c); the average gain per attack increases with j. | `gain_identity`, `averageGain_mono` | Lean, kernel-checked |
| I2 | Perpetual passing withstands every deviation iff c ≥ 1/[n(n−k)]. | `all_pass_iff` | Lean, kernel-checked |
| I3 | Either 0 or k attacks is optimal (endpoint plans). | `payoff_le_best`, `best_attained` | Lean, kernel-checked |
| I4 | Pivotal checker with bounty b weakly calls iff m ≤ p(m+1)(1+mb). | `pivotal_challenge_iff` | Lean, kernel-checked |
| I5 | Limited liability on the last life: a false block weakly beats conceding, strictly iff acceptance probability > 0. | `last_life_block` | Lean, kernel-checked |
| I6 | Challenge with follow-up attacks: V_n < p·V_{n−1}. | `challenge_with_attacks_iff` | Lean, kernel-checked |
| I7 | V_{n−1} − V_n ≤ 1/[r(r−1)] (r = n−k), with equality at c = 1/(nr). | `marginal_elimination_bound` | Lean, kernel-checked |
| I8 | **Sharp cutoff**: some c ≥ 0 makes checking strictly optimal iff p > r(r−1)/(n + r(r−1)). | `attainable_challenge_iff` | Lean, kernel-checked |
| I9 | Family k = n−2, c = 1/[2(n−1)]: V_n = 1/n, V_{n−1} = n/[2(n−1)], cutoff 2(n−1)/n². | `reversal_values`, `reversal_threshold` | Lean, kernel-checked |
| I10 | Claim-signaling game:<br>• pooling iff w < 2v; unique interior equilibrium iff w > 2v<br>• equilibrium reversal from (x,y) = (1,0) to (2(n−1)/(n²−2(n−1)), 1/2) | `claim_equilibrium`, `equilibrium_reversal` | Lean, kernel-checked |
| I11 | Five seats (k = 2, c = 1/12, p = 7/10): checking beats passing only once follow-up attacks are counted. | `five_player_reversal` (`decide +kernel`) | Lean, kernel-checked |
| I12 | Square-root regimes of the cutoff: r/√n → ∞ gives 1; r/√n → a gives a²/(1+a²); r/√n → 0 gives 0. | — | Paper ("follow directly"); catalog `EliminationContest/SquareRootThreshold` (proposed) |

Catalog wiring caveat: `catalog/EliminationContest/{AllPassThreshold, AttainableChallengeCutoff, BestAttackCount, EquilibriumReversal, FivePlayerReversal, LastLifeBlock, MarginalEliminationGain, PivotalBounty}` are `status = "formalized"`.
- Their `Problems/EliminationContest/*.lean` statements match I2–I11 verbatim, but over definitions in `Games.EliminationContest` (`Games/EliminationContest/Rules.lean`).
- The proofs are over textually identical *duplicate* definitions in namespace `GameTheory.EliminationContest`.
- There is no `Solutions/` file, so the catalog still lists them as unsolved even though the mathematics is kernel-checked.

#### 2.10 Challenge-enforced lifts: protocol reversal and Coin-Coup (Lean core; `Games` library)

| # | Result | Lean | Status |
|---|---|---|---|
| J1 | **Sequential priority does not always deter better (Q2 disproved).** In G(n=3, D=15, k=3, δ, b=0):<br>• at δ = 21/145 a symmetric simultaneous BNE has β = 23173/114816 ≈ 0.2018, while every sequential PBE has β ≥ 1011/4576 ≈ 0.2209<br>• at δ = 51/1303 a sequential PBE has β = 2453/8736 ≈ 0.2808, while every symmetric simultaneous BNE has β ≥ 84603/291200 ≈ 0.2905<br>The ranking reverses. Proved over any ordered field. | `Games/Coup/ProtocolReversal.lean`: `high_delta_sim_beats_seq`, `low_delta_seq_beats_sim`, `protocol_deterrence_reversal`, `protocol_deterrence_reversal_rat` (plus existence/lower-bound lemmas `simBNE_high_exists`, `seqPBE_high_lower_bound`, …) | Disproved (counterexample), Lean, kernel-checked |
| J2 | **Guaranteed pure-SPE wealth monotonicity (Q5 yes).** In n-player Coin-Coup E(κ, Cmax), 1 ≤ κ ≤ Cmax:<br>• if p wins in every pure SPE then p still does with one more coin<br>• removing a coin from any opponent preserves this<br>The Lean has no \|A\| ≥ 3 restriction, so it is slightly stronger than the posed question. | `Games/Coup/CoinCoup.lean`: `guaranteed_spe_coin_monotone`, `guaranteed_spe_opponent_antimonotone` | Lean, kernel-checked |
| J3 | **Hoard-until-forced equilibrium exists (Q3 yes).** For n ≥ 3, 1 ≤ κ < Cmax, from all-zero there is a pure SPE that always takes Income while ≥ 3 players live and the mover is below Cmax. Engine: the "punishability lemma". | `CoinCoup.lean`: `not_onlyWin_of_turnInvariant`, `exists_punishing_spe`, `hoardSpeWin_of_inv`, `hoard_until_forced_pure_spe_exists`, `hoardSpeWin_imp_speWin` | Lean, kernel-checked. Encoding caveat: SPE is modelled by a recursive winner-set predicate `SpeWin` / `HoardSpeWin` on a cyclic list state, not an explicit Markov strategy profile. The docstring equates it with "Markov/subgame-perfect"; I did not independently verify that equivalence. |
| J4 | Supporting numerics:<br>• 196 best-case pure-SPE monotonicity violations and 303 symmetric-SPE violations at (3, 7, 10)<br>• no counterexample in > 2,500 guaranteed-win transitions<br>• third-party-suppression table for n = 4..7 | — | Computation evidence claimed in the notes and JSON. **No script for these computations exists in the repo** (unverified). |

#### 2.11 Possession, history and verifier identity (`docs/lefttosolve/possession-bluffing-and-verification.md`)

| # | Result | Status |
|---|---|---|
| K1 | Benchmark lemma: for an independent private credential and imitable types, −p₀ ≤ V(1) − V(0) ≤ p₁ (p_h = probability of reaching a first test). | Paper/notes proof only |
| K2 | Accounting identity: a false Tax beats the alternative iff q < (U−W)/(U−F). | Paper (identity) |
| K3 | Separation theorem (remembered inspection): the same card posterior requires opposite actions. Forgetting costs 1/4 in the worst history and 1/12 ex ante. | Paper/notes proof only |
| K4 | Verifier-identity bound: P·L ≤ (1 − P/m)·D. It is sharp at P = 1. Corollary: identity-independent outcomes with L > 0 force certain verification. | Paper/notes proof only |

#### 2.12 Peripheral bluffing results in the catalog

- `CockroachPoker/SinglePass`: in the 2×2 single-pass game no pure NE exists, and (½,½) is an NE with value 0. **Catalog-solved** (`Solutions/CockroachPoker/SinglePass.lean`, `theorem proof`; solved_by the repo owner; `ai_assisted = "Claude Opus 5.5"`).
- `CockroachPoker/BluffRateUnique`, `KuhnPoker/Value`, `KuhnPoker3/*`, `LeducPoker/ExactNashEquilibrium` and `RockPaperScissors/*` are "formalized" but unsolved.
- Skull, Werewolf, SecretHitler and Saboteur entries are "proposed".

**Counts.** About 115 named Lean declarations are cited above, grouped into about 75 distinct result rows:
- about 55 rows Lean, kernel-checked (including 3 Lean-checked disproofs: G5, G13, J1);
- about 6 rows paper + Lean-checked ingredients;
- about 18 rows paper only;
- about 14 rows computation only.

Of those, 1 is a computational disproof (G11), and 1 catalog-solved peripheral result (§2.12) sits outside these counts.

---

### 3. Catalog entries in scope (none solved)

| Entry | Status | One-line question | Related repo result |
|---|---|---|---|
| Coup/ChallengeEquilibrium | formalized (tier 1, literature "known") | Mixed NE value p·gain(gain+2pen)/(gain+pen) of A2 | none |
| Coup/ThreePlayerCorrelatedEq | formalized | A non-product symmetric CE of the standoff with payoff 0 each | A7 |
| Coup/HonestPlayIsExploitable | proposed | Never bluffing is strictly beaten in reduced-deck 2-player Coup | — |
| Coup/DefensiveBluffAtLastInfluence | proposed | Exact dominance conditions for a last-life bluff, plus two-influence counterexamples | A3, I5 |
| Coup/CertifiedTwoSeatValue | proposed (tier 4) | One-influence duel value within 1/100 for starts (1,2) and (2,2) | — |
| Coup/FullGameMinimax | proposed (tier 4) | Two-influence full-game value within 1/100 | — |
| Coup/FaceUpOpeningEquity | proposed | Lean-certify B1 to width 1e-5 | B1 |
| Coup/MicroCoupEquilibriumSet | proposed | All sequential equilibria of a 6-card micro-Coup | — |
| Coup/OpeningDukeAcrossSeats | proposed | When can every seat pool on an opening Tax (3 ≤ n ≤ 6)? | — |
| Coup/PriceOfHonesty | proposed | Interaction between permission to bluff and concealment | — |
| Coup/LossFromForgettingPosition | proposed | Loss g·l/(g+l) from a coarse summary, and a better statistic | K3, D4 |
| Coup/HistoryDependentTells | proposed (tier 4) | Policy regret against tables that remember | E1–E3 |
| Coup/TargetingPublicStrength | proposed | Can more coins or shown strength lower equity? | — |
| Coup/ThreeSeatPolicyCertificate | proposed | Certified 3-seat one-influence policy | — |
| Coup/EquilibriumDecisionComplexity | proposed (tier 4) | Complexity of deciding the value ≥ q | — |
| ClaimVerification/FiniteDeckChallengePriority | proposed | Volunteering under simultaneous vs clockwise priority | J1, D8 |
| ClaimVerification/BountyAndOpeningPooling | proposed | Bounty for indifference; pooling characterization | I4 |
| ClaimVerification/ImplementingTheReferee | proposed | When peer challenges implement referee rules | — |
| ClaimVerification/MediatedAndCoalitionalChallenges | proposed | CE/EFCE detection gap | A7 |
| ClaimVerification/MonotoneVerifierEquilibrium | proposed (tier 4) | Single crossing / threshold BNE in own marked count | — |
| ClaimVerification/BlockCountMonotonicity | proposed (tier 4; Rozenhek & Gemini 4 Neon) | = LtS Q1 (strongly Rayleigh truncation) | open |
| ClaimVerification/ProtocolBluffInfimum | proposed (tier 4; Rozenhek & Gemini 4 Neon) | = LtS Q2 | **already disproved by J1; catalog not updated** |
| EliminationContest/{8 formalized entries} | formalized | I2–I11 | proved in GameTheory namespace (see §2.9 caveat) |
| EliminationContest/SquareRootThreshold | proposed | I12 limits | paper |
| EliminationContest/PreemptingTheChecker | proposed | Can a third player suppress a challenge to a certain bluff (5 players)? | relates to LtS Q6 |
| EliminationContest/TaxVersusTransfer | proposed | Bank gain vs transfer under wealth-proportional equity | — |
| EliminationContest/ForcingProgress | proposed | Which forcing rules guarantee termination? | B8, B9 (different model) |
| EliminationContest/StationaryTargeting | proposed (tier 4) | Existence of stationary targeting equilibria | — |
| EliminationContest/HoardUntilForced | proposed (tier 4; Rozenhek & Gemini 4 Neon) | = LtS Q3 | **already proved by J3; catalog not updated** |
| DeckResampling/FiniteMemoryCertificate | proposed (tier 4) | Finite-memory loss bound under redraw kernels | — |
| DeckResampling/ExchangeAndInspection | proposed | Can concealment alone pay for an Exchange? | — |
| DeckResampling/PatientLimitValue | proposed (tier 4; Rozenhek & Gemini 4 Neon) | = LtS Q4 (Dobrushin-contracting resampling) | open |

Attribution in the TOMLs: most entries carry `ai_assisted = "OpenAI Codex assisted with the challenge statement"`. The four LtS mirrors say "Original proposal credits Aviad Rozenhek, Gemini 4 Neon. OpenAI Codex prepared the catalog summary."

---

### 4. Conjectures and open questions

#### 4.1 Self-posed, proposed to lefttosolve.com (the six "Challenge-Enforced Lifts" problems)

The authors are Aviad Rozenhek and "Gemini 4 Neon". Sources: `docs/lefttosolve/challenge-enforced-games-open-problems.md`, the `proposals/*.json` files, and `statements/*.lean` (templates ending in `sorry`, Mathlib-based, not built in CI).

| Q | ID | Question | Status | LtS PR |
|---|---|---|---|---|
| 1 | strongly-rayleigh-sequential-truncation-monotonicity | Does downward block-sum threshold truncation of a strongly Rayleigh measure preserve stochastic monotonicity of the remaining blocks? | Open | #194765 (open) |
| 2 | challenge-enforced-protocol-deterrence | Is β*_seq ≤ β*_sim for all (n, D, k, δ, b)? | **Disproved** in Lean (J1) | #194758 (withdrawn/closed) |
| 3 | n-player-coin-coup-early-attack-avoidance | Does a hoard-until-forced MPE always exist? | **Proved** in Lean (J3, pure SPE) | #194763 (withdrawn/closed) |
| 4 | endogenous-resampling-uniform-value | Does a uniform Dobrushin contraction of the hidden-type kernel imply that lim_{γ→1} v_γ exists (two-sided private info)? | Open | #194760 (open) |
| 5 | coin-coup-guaranteed-spe-coin-monotonicity | W(s) = {p} ⇒ W(s+e_p) = {p}? | **Proved** in Lean (J2) | #194961 (withdrawn/closed) |
| 6 | third-party-retaliation-suppression-characterization | For n ≥ 6: universal pure-SPE challenge suppression iff k ≠ n−3? | Open. Evidence for n = 4..7 claimed; no script in repo. | #194964 (open) |

The withdrawals followed the authors' own audit: they found proofs or counterexamples before any external solver did. The doc header calls the PRs "closed" in the table and "withdrawn" in the section headings. Its Lean links are pinned to commits `8b026ae5` and `6b1374c1`.

#### 4.2 Literature-posed proposals added alongside (commit `d6036fc`, "seven researcher-posed Left to Solve proposals near the Coup questions")

Each references `challenge-enforced-games-open-problems.md`. The repo records no LtS PR numbers for these.

1. **Brand**, Mafia(n,1,1) asymptotics: n·P_n → 1 (odd n), → 3/2 (even n) (arXiv:2611.16496). Numerics in the JSON: 0.99996 at n = 1001, 1.49993 at n = 1002.
2. **Gensbittel–Renault**: limit value of Markov-chain games with *correlated* private chains (their §7; arXiv:1210.7221).
3. **Hörner–Rosenberg–Solan–Vieille / Renault**: value of the two-state hidden Markov game at p = 3/4. Context: Bressaud–Quas conjecture p_c ∈ (0.7321, 0.7322) (arXiv:1403.1385).
4. **Ziliotto**: stochastic games with signals and an irreversible hidden component have a limit value (arXiv:2106.09405; counterexamples in arXiv:1305.4778).
5. **Mossel / Pemantle–Peres**, Conjecture 1.2: concentration of Lipschitz functions for negatively associated binary variables (arXiv:1108.0687; Garbe–Vondrák arXiv:1804.10084).
6. **Pemantle**: is the class closed under external fields plus log-concave rank rescaling negatively associated? (arXiv:math/0404095)
7. **Dubhashi–Ranjan**: negative regression ⇒ negative association for *binary* variables. The JSON says Su–Hu (arXiv:2609.23313) disproved the 3-valued case and proved small dimensions.

Related but belonging to the IntervalUrns program (out of scope; listed for completeness):
- `pemantle-conditional-negative-correlation-implies-cna`
- `kahn-neiman-cna-generalized-interval-urn-measures`
- `kahn-neiman-normalized-matching-interval-urns`

Commits `f67c12b` and `88567d4` withdrew several other negative-dependence proposals (Goldman; strongly-Rayleigh-paper problems) for reasons unrelated to Coup.

#### 4.3 Self-posed conjectures and targets in the notes (not submitted to LtS)

**CommittedCoup `ResearchProgram.md`:**
- P1: compute G18 opening repertoire ranges for λ ∈ {0, 3/7, 1/2, 1}. Open.
- P2: conjecture of a strict change of optimal load. Open; decidable in principle by C6.
- P3: is the set of λ using ≥ 2 scripts an interval? Open.
- P4: learning a particular rival. The repeated endgame is solved (E1–E3); the opening-hand version is open.

**Bounded-rationality program, with status from `ProgramProgress.md`:**

| Conjecture | Status |
|---|---|
| 1A, exact convex-order characterization | Open. Streak receivers settled (G2); r-of-t shape known (G3). |
| 1B, purity vs mixing under memory | Open. A worked case exists for a fixed receiver (G3). |
| 2A, iff controlled-channel Blackwell theorem | Single-kernel form false (G5). Per-law one-shot iff proved (G6). Dynamic game open. |
| 2B, opacity lowers joint surplus | Open, untouched. |
| 3A.1, NA sub-multiplicativity | Urn instance proved (G9). Arbitrary monotone thresholds open; the IntervalUrns route is suggested. |
| 3A.2, sequential vs simultaneous auditing | Evidence for urns (G10). False for general exchangeable laws (G11). The needed dependence hypothesis (Dirichlet-multinomial or monotone likelihood) is open. The pass-cascade threshold k* is not located. |
| 3B, correlated outside-option inertia | Contradicted as written (G13). |
| 4A, strategic Hellman–Cover | Open. The authors flag arXiv:2510.23951 as needing reconciliation. |
| 4B, price of correlation neglect | Numerical support (G14). |
| 5A, non-monotone k*(λ) | Impossible within a fixed response region (G15). Needs region switching; open. |
| 5B, loyalty wedge without switching costs | Open. |

**Market (`MarketRelationships.md`):**
- Conjecture A (critical withholding cost gives bounded rent under noisy corroboration). Open.
- Conjecture B (decentralized private records leave positive loss in every equilibrium). Open.
- Conjecture C (decision-relevant identification via paired validation). Open.

**Clock (`ClockPhases.md`):**
- closed form with Assassin/Captain: open;
- Beatty/Sturmian correspondence of the staircase: noted, explicitly "not proved";
- hidden-card clock: open;
- load on the bluffer: open.

**Face-up:** Lean verification of B1 is "an open challenge".

**`Games/Coup/README.md` (contributor challenges):**
- `BlockCountFormula` for every observer pair and action;
- best hand vs two honest rivals (18-turn, 15 hands × 3 seats);
- five hidden-information questions. Four are general lemma exercises: value of a peek, free-bluff dominance criterion, sign of a Bayesian update, incompatible-winning-reply certificate. The fifth is an open Coup question: can two honest tables reverse the ranking of Duke+Captain and Duke+Assassin?
- a "Further challenges" table.

**`possession-bluffing-and-verification.md`:**
- Target A: does automatic-check rate q reverse the hand ranking (Duke–Captain vs Duke–Assassin, 4 seats)?
- Conjecture B: endogenous history separation.
- Sufficiency program R(S, P).
- Target C: endogenous verification failure realizing the K4 bound.

**`docs/elimination-contests.md`:** does the sharp bound I8 survive credible retaliation and voluntary checker selection? The authors judge it "a candidate for a short research note", with priority unverified.

#### 4.4 Literature-sourced open questions cited in the notes but not proposed

- Mertens conjecture context: Ziliotto 2016 and Vigeral 2013 (limit value can fail).
- Classical monotone-BNE theory (Milgrom–Weber, Athey, McAdams, Van Zandt–Vives, Reny), cited as background for Q1.
- Pemantle 2022 survey on strongly Rayleigh closure, cited without a URL.

---

### 5. Literature cited

#### 5.1 arXiv references: all 35 IDs checked via `export.arxiv.org/abs/<id>` (2026-12-10)

| arXiv ID | Authors (from arXiv) | Title (from arXiv) | Year | Cited in | Match vs repo citation |
|---|---|---|---|---|---|
| 0707.2340 | Borcea, Brändén, Liggett | Negative dependence and the geometry of polynomials | 2007 (JAMS 2009) | LtS doc, BlockCountMonotonicity, etc. | OK |
| 1001.0610 | Kahn, Neiman | Conditional negative association for competing urns | 2010 | proposals | OK |
| 1108.0687 | Pemantle, Peres | Concentration of Lipschitz functionals of determinantal and other strong Rayleigh measures | 2011 | proposal | OK |
| 1210.7221 | Gensbittel, Renault | The value of Markov Chain Games with incomplete information on both sides | 2012 (MOR 2015) | LtS ref 8 | Minor: the LtS doc says "lack of information on both sides" |
| 1305.4778 | Ziliotto | Zero-sum repeated games: Counterexamples to the existence of the asymptotic value and the conjecture maxmin = lim v_n | 2013 | proposal | OK |
| 1403.1385 | Bressaud, Quas | Dynamical Analysis of a Repeated Game with Incomplete Information | 2014 | proposal | OK |
| 1509.01727 | Sandomirskiy | On repeated zero-sum games with incomplete information and asymptotically bounded values | 2015 | MarketRelationships | OK |
| 1510.07001 | Ouyang, Tavafoghi, Teneketzis | Dynamic Games with Asymmetric Information: Common Information Based PBE and Sequential Decomposition | 2015 | LtS ref 9, possession doc | OK |
| 1804.06831 | Pawlick, Colbert, Zhu | Modeling and Analysis of Leaky Deception using Signaling Games with Evidence | 2018 | ResearchProgram | OK |
| 1804.10084 | Garbe, Vondrák | Concentration of Lipschitz Functions of Negatively Dependent Variables | 2018 | proposals | OK |
| 1902.02775 | Hermon, Salez | Modified log-Sobolev inequalities for strong-Rayleigh measures | 2019 | LtS ref 2 | OK |
| 1907.04853 | Aguiar, Kashaev | Identification and Estimation of Discrete Choice Models with Unobserved Choice Sets | 2019 | MarketRelationships | OK |
| 1911.06912 | Kartik, Nayyar, Mitra | Fixed-horizon Active Hypothesis Testing | 2019 | MarketRelationships | OK |
| 2010.07452 | Kara, Yüksel | Near Optimality of Finite Memory Feedback Policies in Partially Observed Markov Decision Processes | 2020 | DeckResampling/FiniteMemoryCertificate | OK (no title in repo) |
| 2106.09405 | Ziliotto | Mertens conjectures in absorbing games with incomplete information | 2021 (AAP 2024) | LtS ref 10, proposals | OK |
| 2212.06027 | Ganzfried, Wang, Chiswick | Opponent Modeling in Multiplayer Imperfect-Information Games | 2022 | Coup README, HistoryDependentTells | OK |
| 2306.09964 | Denti, Ravid | Robust Predictions in Games with Rational Inattention | 2023 | Literature.md | OK |
| 2308.16017 | Carminati, Zhang, Farina, Gatti, Sandholm | Hidden-Role Games: Equilibrium Concepts and Computation | 2023 | LtS ref 4, several TOMLs | OK |
| 2405.12583 | Chatterjee, Lurie, Saona, Ziliotto | Uniform Value and Decidability in Ergodic Blind Stochastic Games | 2024 | LtS ref 11 | Repo title "Ergodic blind stochastic games" is shortened |
| 2406.01794 | Zhao, Chen, Zhou | It Takes Two: A Peer-Prediction Solution for Blockchain Verifier's Dilemma | 2024 | LtS ref 5 | OK |
| 2407.12318 | Tang, Subramanian, Teneketzis | Information Compression in Dynamic Games | 2024 | LossFromForgettingPosition, FiniteMemoryCertificate | OK (no title in repo) |
| 2409.01681 | Mastrakoulis, Kehagias | Static Nuel Games with Terminal Payoff | 2024 | LtS ref 7, several TOMLs | OK |
| 2501.05501 | Keane, Keyser, Kedziora | Strategy Masking: A Method for Guardrails in Value-based Reinforcement Learning Agents | 2025 | ResearchProgram, Coup README, LtS ref 14 | OK |
| 2504.05094 | Lee | Hollow Victory: How Malicious Proposers Exploit Validator Incentives in Optimistic Rollup Dispute Games | 2025 | LtS ref 6 | OK |
| 2504.17679 | Cossette, Marceau, Mutti, Semeraro | Extremal negative dependence and the strongly Rayleigh property | 2025 | LtS ref 3 | OK |
| 2509.06273 | Chan | Normalized matching property for competing urn models | 2025 | proposals | OK |
| 2510.23951 | Liu, Miao | Asymmetric Rationality: Protocol Design and Behavioral Anomalies | 2025 | Literature.md | **Mismatch**: repo calls it "Strategic Learning with Asymmetric Rationality" (link is to `html/2510.23951v2`; the title may differ by version). Its summary is "per the search summary". |
| 2602.06480 | Chatterjee, Lurie, Saona, Ziliotto | Approximating the Uniform Value in Hidden Stochastic Games with Doeblin Condition | 2026 | LtS ref 12 | **Mismatch**: repo says "Approximating the value of ergodic hidden stochastic games" |
| 2606.02363 | Arora | Minimax-Optimal Policy Regret in Partially Observable Markov Games | 2026 | HistoryDependentTells | OK (no title in repo) |
| 2606.25997 | Ganzfried | Variable Bound Tightening for Nash Equilibrium Computation in Multiplayer Imperfect-Information Games | 2026 | ThreeSeatPolicyCertificate | OK (no title in repo) |
| 2608.15868 | Huynh | CoupVisor: Strategy Optimization by Round and Challenge Decision Support | 2026 | Coup README, LtS ref 13, proposals | OK |
| 2609.23313 | Su, Hu | Full negative regression dependence: counterexamples for tail dependence and negative association | 2026 | proposal | OK |
| 2611.16496 | Brand | How to Defeat a Mafia (of Size 1) | 2026 | proposal | OK |
| math/0404095 | Pemantle | Towards a theory of negative dependence | 2004 (J. Math. Phys. 2000) | proposals | OK |
| math/0609534 | Braverman, Etesami, Mossel | Mafia: A theoretical study of players and coalitions in a partial information environment | 2006 | Brand proposal | OK |

#### 5.2 DOI references (resolved via the Crossref API)

| DOI | Authors | Title | Year / venue |
|---|---|---|---|
| 10.1016/0022-0531(86)90021-9 | Rubinstein | Finite automata play the repeated prisoner's dilemma | 1986 JET |
| 10.1006/game.1996.0050 | von Stengel | Efficient Computation of Behavior Strategies | 1996 GEB |
| 10.1080/01621459.1964.10482176 | Blischke | Estimating the Parameters of Mixtures of Binomial Distributions | 1964 JASA |
| 10.1109/TCOM.1967.1089532 | Kailath | The Divergence and Bhattacharyya Distance Measures in Signal Selection | 1967 IEEE TCOM |
| 10.3389/fpsyg.2012.00526 | Van Bockstaele et al. | Learning to Lie: Effects of Practice on the Cognitive Cost of Lying | 2012 Front. Psychol. |
| 10.1177/0956797613487384 | Slepian, Young, Rutchick, Ambady | Quality of Professional Players' Poker Hands Is Perceived Accurately From Arm Motions | 2013 Psych. Sci. |
| 10.1177/0022002794038003008 | Weesie | Incomplete Information and Timing in the Volunteer's Dilemma | 1994 JCR |
| 10.1016/j.ejpoleco.2007.12.002 | Berentsen, Brügger, Loertscher | On cheating, doping and whistleblowing | 2008 EJPE |
| 10.1016/j.jmateco.2009.11.003 | Gürtler, Münster | Sabotage in dynamic tournaments | 2010 JME (cited without title in PreemptingTheChecker) |
| 10.1007/s11127-015-0264-9 | Chowdhury, Gürtler | Sabotage in contests: a survey | 2015 Public Choice |
| 10.3390/g14050062 (from the mdpi URL) | Kehagias | On the Nash Equilibria of a Duel with Terminal Payoffs | 2023 Games |
| 10.1214/23-AAP2011 | Ziliotto | Mertens conjectures in absorbing games with incomplete information | 2024 AAP |
| 10.1287/moor.1060.0199 | Renault | The Value of Markov Chain Games with Lack of Information on One Side | 2006 MOR |
| 10.1287/moor.2014.0697 | Gensbittel, Renault | The Value of Markov Chain Games with Incomplete Information on Both Sides | 2015 MOR |
| 10.1287/opre.1100.0829 | Hörner, Rosenberg, Solan, Vieille | On a Markov Game with One-Sided Information | 2010 Oper. Res. |
| 10.1287/opre.2017.1663 | Russo, Van Roy | Learning to Optimize via Information-Directed Sampling | 2018 Oper. Res. |
| 10.2307/2297430 | Diamond | Financial Intermediation and Delegated Monitoring | 1984 REStud |
| 10.3982/ECTA16346 | Perez-Richet, Skreta | Test Design Under Falsification | 2022 Econometrica |
| 10.3982/TE2914 | Deb, Stewart | Optimal adaptive testing: Informativeness and incentives | 2018 TE |
| 10.3982/TE6266 | Ball, Kattwinkel | Probabilistic verification in mechanism design | 2025 TE |
| 10.1111/j.1756-2171.2010.00106.x | Dubé, Hitsch, Rossi | State dependence and alternative explanations for consumer inertia | 2010 RAND |
| 10.1111/rssb.12110 | Bonhomme, Jochmans, Robin | Non-Parametric Estimation of Finite Mixtures from Repeated Measurements | 2015 JRSS-B |
| 10.1287/mnsc.2022.4526 | Tergiman, Villeval | The Way People Lie in Markets: Detectable vs. Deniable Lies | 2023 Mgmt Sci |
| 10.1257/mic.20250318 | (Pei, per repo) | journal version of the record-erasure paper | **unresolved by Crossref (unverified)** |

#### 5.3 Other URL references (not verified by me; listed as cited)

**Books and classics:**
- Aumann & Maschler, *Repeated Games with Incomplete Information* (MIT Press, ISBN 9780262011471).
- Blackwell, "Comparison of Experiments" (2nd Berkeley Symposium, projecteuclid `euclid.bsmsp/1200500222`).
- Hellman & Cover, "Learning with finite memory" (Stanford PDF).
- Monte, "Bounded Memory" (Microsoft Research / Bocconi PDFs).
- Mertens & Zamir notes (HUJI PDF).
- Glazer & Rubinstein (arielrubinstein.org `papers/91.pdf`).
- Dekel & Piccione, sequential voting (Northwestern PDF).
- Alon et al., herding in sequential voting (Princeton PDF).
- Dekel, evidence (`cet.econ.northwestern.edu/dekel/pdf/evidence.pdf`).

**Journal pages without a DOI given:**
- Kartik, "Strategic Communication with Lying Costs" (REStud 76(4) 2009, OUP).
- Abaluck & Adams-Prassl (QJE 136(3), OUP).
- Enke & Zimmermann, "Correlation neglect" (OUP REStud 86(1) URL). **Note:** `BoundedRationalityProgram.md` lists it as "2019, QJE"; the linked URL is REStud, so that venue label looks wrong.
- Lattimore (PMLR v178).
- Polyanskiy et al., population recovery (PMLR v65).
- NeurIPS 2018 abstract (LossFromForgettingPosition).
- AAAI "Testing Under Strategic Manipulation".
- Shavell on limited liability (Harvard PDF).
- Diekmann, volunteer's dilemma (course PDF).
- "Two-stage elimination games" (ScienceDirect pii S0304406823001040).

**Theses, preprints and other web pages:**
- Starcheus, University of Cincinnati MS thesis 2023 (OhioLINK).
- Yang, Shi & Han 2026, eScholarship (unverified).
- Duke dissertation on constrained persuasion.
- Pei working paper (Northwestern).
- Eaton et al., search-and-learning export dynamics (PSU PDF).
- Wernerfelt, brand loyalty / umbrella branding (MIT PDFs).
- UAI05 (U. Alberta poker group).
- BRICS RS-96-25 (Dubhashi–Ranjan).
- Coup rulebooks (artofthegame.github.io; bghub.org; officialgamerules.org); 64 Ounce Games Coup page.

**Cited by name only, with no link** (mostly in `BoundedRationalityProgram.md` §3 and the LtS background):
- Piccione & Rubinstein 1997; Wilson 2014; Liu & Skrzypacz 2014; Ekmekci 2011; Pei 2024 JPE
- Esponda & Pouzo 2016; Frick, Iijima & Ishii; Caplin, Dean & Leahy 2019; Board 2011; Halac 2012
- Malcomson 2016; Li & Matouschek 2013; Macchiavello & Morjaria 2015
- Blackwell 1951/1953; Greenshtein 1996; Gossner 2000; Lehrer, Rosenberg & Shmaya 2010; de Oliveira 2018
- Banerjee 1992; Bikhchandani, Hirshleifer & Welch 1992; Smith & Sørensen 2000; Harel, Mossel, Strack & Tamuz 2021
- Milgrom–Weber 1982; Athey 2001; McAdams 2003; Van Zandt–Vives 2007; Reny 2011
- Pemantle 2022; Vigeral 2013
- Aumann 1974 (in the ThreePlayerCorrelatedEq TOML)

All of these are unverified.

`Literature.md` states its own method: "One web search per topic (summaries of search results, not a reading of the papers) … A 'gap' means this search found nothing, not that nothing exists." Its gap claims are therefore weak evidence:
- dominance between feasible sets of experiments;
- Pólya/hypergeometric public-pass learning;
- 3B.

---

### 6. Methodology and process (for the AI-assisted-mathematics article)

#### 6.1 The stated method (`docs/research/CommittedCoup/Methodology.md`; repeated in `BoundedRationalityProgram.md` §1)

There are five stages:
1. Start from a concrete, human-scale game (Coup) so that "taste" stays sharp.
2. Interrogate reachable states while building in human limits: repertoire size k and load b_k(λ), finite memory, leaky deception, gameable tells a ∈ [ℓ,h].
3. Formalize the payoffs and inequalities in Lean so the kernel catches conditioning slips. Run exact-rational sweeps to find phase changes and kill false guesses.
4. Strip away the game skin and map the structure to literatures (Berk–Nash, Blackwell, negative association, herding).
5. Prove general theorems or counterexamples in Lean and generate the next wave of conjectures.

`ProgramProgress.md` defines the evidence grades. "Proved" means a Lean theorem passing `tools/mathlib/verify.py`. "Evidence" means an exact-rational computation. Each section says what it does *not* cover.

#### 6.2 Observed workflow and AI involvement

This comes from commit trailers (`git log` on the in-scope paths). A missing trailer does not imply no AI involvement.

| Date (2026) | Work | Attribution in the repo |
|---|---|---|
| 12-04 | Coup rules, Endgame, Challenge, OpeningHands, catalog seeding (`83a2ef7`, `4c41b2c`, `96357d4`, `cf2d556`) | mostly no trailer; some site/catalog commits "Claude Opus 5.5" |
| 12-05 | Challenge-Enforced Lifts note + 6 LtS proposals + Lean statement templates (#86, #106). `ProtocolReversal` formalized (`8b026ae`), Coin-Coup formalized (#114). Note updated with "Lean 4 resolutions and 2024–2026 citations" (#115). | Note authored "Aviad Rozenhek (in collaboration with Gemini 4 Neon)"; #114 and #115 co-authored by "Codex" |
| 12-05 | Possession/verification research targets (`48b7e90`) | no trailer |
| 12-06 | Face-up solver (#144, #143), rehearsal-load model (#145, #146), three-seat model (#149) | "Codex" |
| 12-06 | RivalHistory theorems (`c3e8a0d`, `2e6a089`); PaperLib tier (`7a7bafd`) | no trailer |
| 12-06 | Whole bounded-rationality pillar program, ~20 PRs #151–#172: persistence, threshold receivers, 2A correction, 2A converse, 3A.2 counterexample, coupled audit, 3B test, literature pass, PaperLib link, bluff calculator and structure theorems, clock race, endless play | "Claude Sonnet 5.5" on every commit |
| 12-07 | Elimination-contest sharp cutoff (`6c04060`) | "Claude Fable 5.2" |
| 12-10 | New literature-posed LtS proposals; withdrawals of unrelated proposals | "Claude Opus 5.5" |

In the catalog TOMLs, statements are typically "OpenAI Codex assisted with the challenge statement". The single solved bluffing entry (CockroachPoker/SinglePass) credits Claude Opus 5.5.

#### 6.3 Corrections, refutations and dead ends recorded (useful case material)

1. **Conjecture 2A was too strong.** The single-kernel "only if" was refuted by an exact binary counterexample (G5) and replaced by a per-law condition, which was then proved as an iff in the one-shot case (G6). A 2,000-direction numerical grid had produced 6 false positives, removed at 400k directions (G8). The earlier PaperLib `BlackwellSmokeTest` keeps the single-kernel form; it is true but only states sufficiency (`Literature.md`).
2. **3A.2 needed an extra hypothesis.** It holds in urns but fails for exchangeable priors (exact counterexample 2/3 vs 0). `ProgramProgress.md` contains a first-person admission: "I expected positive dependence to reverse the inequality and was wrong." Log-concavity was tested and ruled out as the missing hypothesis in both directions.
3. **The coupled audit** showed the sign is an equilibrium-selection effect. An apparent reversal (0.08%) was an artifact of best-response iteration. `Literature.md` then found the Dekel–Piccione analogue.
4. **3B** was contradicted in its smallest instance. The authors note that the conjecture text underspecifies the benchmark.
5. **Unstable numbers were demoted.** Challenge-equilibrium thresholds move ×8 with the inputs (D8). Bluff frequencies swing from 0.06 to 0.35 with tell rates (F6). The deliverable was therefore reframed as a *calculator plus proved structure* (BluffScaling) rather than a number.
6. **Self-audit of the LtS submissions.** Three of six public proposals (Q2, Q3, Q5) were resolved in Lean by the proposers within about a day of posting (12-05) and withdrawn (#194758, #194763, #194961). Three remain open (#194765, #194760, #194964).
7. **Repo bookkeeping lags the mathematics:**
   - catalog `ProtocolBluffInfimum` and `HoardUntilForced` still say "proposed";
   - eight EliminationContest entries are "formalized" though proved under duplicate definitions;
   - `docs/lefttosolve/statements/*.lean` for resolved problems still end in `sorry` and are not compiled.
8. **Things explicitly left unproved:**
   - Beatty correspondence (ClockPhases);
   - closed form with Assassin/Captain;
   - the two-rival interaction in the bluff equilibrium (F7);
   - the Theorem-3 sampling argument and the game reductions in RivalHistory (paper only);
   - the Result 2 sequential simulation and Result 3 parametric-LP finiteness (paper only);
   - the multiplayer counterdeal arguments (paper only);
   - full Lean verification of the face-up solver.
9. **Honesty notes the authors embed:**
   - placeholder tell rates (3/10, 9/10, 3/8) are labelled "not measurements";
   - Literature.md gap claims are "a hypothesis to test by reading these, not a finding";
   - priority claims are disclaimed (MarketRelationships, elimination-contests "publication assessment").

#### 6.4 Tooling notes

- **Core Lean** uses no Mathlib: `Games`, `GameTheory`, `decide +kernel`, `grind`, `omega`.
- **Research companions** under `docs/research` are Mathlib modules (`module` / `public import`). Exceptions: `CaptainTell.lean` and `WeightedTell.lean` are plain `import Std`.
- **The PaperLib tier** imports Google DeepMind's formal-papers library (`github.com/google-deepmind/formal-papers`, rev v4.36.0) with the same axiom allowlist.
- **Toolchain:** Lean 4.36. Scripts are Python with `fractions.Fraction`; the face-up solver is C++17 with integer interval arithmetic.

---

### 7. Caveats on this compilation

- I did not build Lean locally; "kernel-checked" rests on the CI evidence in §0 and a grep for `sorry` / `axiom` / `native_decide`.
- Counts in §2 are approximate (grouping is mine).
- Numerical claims attributed to scripts were not re-run.
- J4 numerics (Coin-Coup violation counts, retaliation table) have **no script in the repo**.
- Encoding fidelity is not independently audited for CoinCoup's winner-set SPE semantics, the ProtocolReversal equilibrium definitions, or the Endgame matrix models. Their docstrings carry the modelling.
- Some literature titles in the repo deviate from arXiv (2510.23951, 2602.06480, 2405.12583, 1210.7221). One venue label looks wrong (Enke–Zimmermann "QJE"). One DOI is unresolved (10.1257/mic.20250318).
- Model names like "Gemini 4 Neon", "Claude Sonnet 5.5", "Claude Fable 5.2" and "Codex" are reported as written in the repo.

# Part 4. The catalog, the verification infrastructure and the project history

Source: repository checkout `/root/projects/gtl-lts-proposals`. Catalog, Lean and docs
facts are from the working tree, which is identical to `origin/main` (`d55d8a2`,
2026-12-09) except for 10 added JSON files under `docs/lefttosolve/proposals/` on
the local branch `lefttosolve/paper-problems` (5 commits dated 2026-12-10, not merged).
Git statistics are computed on `origin/main` only. All paths are repo-relative.
Compiled 2026-12-10. No `lake build` was run; nothing here was re-verified by Lean.

---

### Part (a): The challenge catalog

#### a.1 Shape of the catalog

- **133 entries** in `catalog/<Topic>/<Name>.toml`, across **44 topic prefixes**
  (games plus cross-game theory topics such as `CompetingUrns`, `FiniteOrder`,
  `ClaimVerification`, `EliminationContest`, `DeckResampling`).
  `python3 scripts/catalog.py check` reports `catalog OK: 133 problems`.
- **Status**: 14 solved, 65 formalized (frozen Lean statement, no proof yet; shown as
  "open" on the site), 54 proposed (informal question only), 0 disproved.
- **Literature flag**: 68 `known`, 65 `open`. Crossed with status: solved/known 11,
  solved/open 3, formalized/known 46, formalized/open 19, proposed/known 11,
  proposed/open 43.
- **Tier** (proof points 2 / 5 / 15 / 40 / 100): tier 0: 15, tier 1: 23, tier 2: 32,
  tier 3: 34, tier 4: 29.
- **Category**: imperfect-information 47, certified-solver 37, combinatorics 30,
  forced-lines 19.
- **Track**: 127 core (pure Lean 4, no Mathlib), 6 with `statement_track = "mathlib"`
  (all six are solved: the `CompetingUrns/*` and `FiniteOrder/*` entries).
- **Films**: 2 entries carry `[[videos]]` (4 films in total: 3 on
  `GobbletGobblers/OptimalWinPly`, 1 on `Wythoff/BeattyCharacterization`), all made
  with `drip`, credited to `aviadr1`.
- **Credit**: every solved entry has `solved_by = ["aviadr1"]`. The generated
  leaderboard in `PROBLEMS.md` has exactly one player (`aviadr1`, 437 points:
  14 solved, 4 videos, 24 formalized, 15 proposed).
- Field schema (keys present in all 133): `title, category, tier, status, literature,
  references, needs, solved_by, ai_assisted, purpose, description, plain, math`.
  Optional: `play` (91), `setup` (85), `math_only` (42), `formalized_by` (24),
  `proposed_by` (15), `statement_track` (6), `videos` (2).

Caveat on `literature = "open"`: for famous problems (Sylver Coinage 16, Sprouts,
Gale's Chomp conjecture, cap-set bounds) it means a recognised open problem. For many
self-posed entries (the EliminationContest algebra lemmas, party-game questions,
`UnstableUnicorns/NeighWar`) it seems to mean only that no published answer is
cited. An article should not count those as "open problems in the literature".

#### a.2 All SOLVED entries (14)

Every core solution is checked by an `#audit_solution` line in `Verify.lean`. The six
Mathlib-track solutions are checked by `tools/mathlib/verify.py` (see Part b).

| ID | Tier / lit. | What was proved (from the TOML `math` field) | Lean theorem (file) | solved_by | ai_assisted (verbatim) |
|---|---|---|---|---|---|
| `SubtractionGame/Mod4` | 0 / known | In the {1,2,3} take-away game, the second player wins from n iff n ≡ 0 (mod 4), for all n. This is the repo's worked example. | `Solutions.SubtractionGame.Mod4.proof` (`Solutions/SubtractionGame/Mod4.lean`, 103 lines, strong induction) | aviadr1 | Claude Opus 5.5 |
| `CockroachPoker/SinglePass` | 0 / known | The 2×2 single-pass bluff game has no pure Nash equilibrium, and (1/2,1/2) vs (1/2,1/2) is an equilibrium with value 0. | `Solutions.CockroachPoker.SinglePass.proof` (two `by decide` certificates via `no_pure_nash_of_check` and `nash_of_checkNash`) | aviadr1 | Claude Opus 5.5 |
| `UnstableUnicorns/NeighWar` | 0 / open* | In a two-player Neigh war with a Neighs (owner) and b Neighs (opponent), the owner forces resolution iff b ≤ a, for all a, b. | `Solutions.UnstableUnicorns.NeighWar.proof` (`Solutions/UnstableUnicorns/NeighWar.lean`) | aviadr1 | Claude Opus 5.5 |
| `MatrixClassics/PenaltyKickEquilibrium` | 0 / known | The asymmetric 2×2 penalty-kick game has value 2/3, with mixed equilibrium (2/3,1/3) vs (1/3,2/3). | `Solutions.MatrixClassics.PenaltyKickEquilibrium.proof` | aviadr1 | OpenAI Codex |
| `GobbletGobblers/OpeningSymmetry` | 0 / known | Under the 8 symmetries of the square, the 27 legal openings fall into exactly 9 classes. | `Solutions.GobbletGobblers.OpeningSymmetry.proof` | aviadr1 | OpenAI Codex |
| `MNK/TicTacToeDraw` | 1 / known | 3×3 tic-tac-toe is a draw: both sides can force a result at least as good as a draw. | `Solutions.MNK.TicTacToeDraw.proof` (explicit strategies for both seats) | aviadr1 | OpenAI Codex |
| `GobbletGobblers/OptimalWinPly` | 2 / known | From the empty board the first player forces a win within 13 plies, and no strategy wins within 11. Optimal win length is exactly 13. | `Solutions.GobbletGobblers.OptimalWinPly.proof := Games.GobbletGobblers.optimal_win_ply` (certificates in `Games/GobbletGobblers/Strategy.lean`, 55 canonical nodes, and `LowerBound.lean`, a 1,671-node defense DAG, both quotiented by D4) | aviadr1 | (empty string) |
| `Wythoff/BeattyCharacterization` | 2 / known | Wythoff's 1907 theorem in pure ℕ arithmetic: (a,b) is a P-position iff, with x = min and k = max − x, k ≤ x and (2x−k)² ≤ 5k² < (2x−k+2)². Equivalently, the golden-ratio Beatty pairs. | `Solutions.Wythoff.BeattyCharacterization.proof` (203 lines) | aviadr1 | OpenAI Codex |
| `FiniteOrder/WeightedTest` | 2 / known | If pᵢqⱼ ≤ pⱼqᵢ for i ≤ j, then (Σ gᵢqᵢ)(Σ pⱼ) ≤ (Σ gᵢpᵢ)(Σ qⱼ) for every increasing g. | `MathlibSolutions.FiniteOrder.WeightedTest.proof` (`tools/mathlib/MathlibSolutions/FiniteOrder/WeightedTest.lean`) | aviadr1 | Formalization and proof assisted by OpenAI Codex. |
| `FiniteOrder/CovarianceFromMinors` | 2 / known | Reverse 2×2 minors of a finite table imply nonpositive unnormalized covariance of increasing row and column scores. | `MathlibSolutions.FiniteOrder.CovarianceFromMinors.proof` (applies `WeightedTest.proof` twice; a showcase of composable results) | aviadr1 | same as above |
| `CompetingUrns/OrientationComparison` | 3 / known | A weighted orientation-sum inequality on each endpoint graph lifts to two independent weighted urn assignments under a product occupancy tilt (Kahn–Neiman style). | `MathlibSolutions.CompetingUrns.OrientationComparison.proof` | aviadr1 | same as above |
| `CompetingUrns/IntervalReportsFromTiltedCounts` | 2 / known | Reduction: NA of counts under every admissible product tilt implies conditional NA of all monotone interval reports. | `MathlibSolutions.CompetingUrns.IntervalReportsFromTiltedCounts.proof` | aviadr1 | same as above |
| `CompetingUrns/TiltedCountNA` | 4 / **open** | NA of the count vector for any finite nonnegative assignment matrix and any product of nonnegative log-concave occupancy weights with interval support. | `MathlibSolutions.CompetingUrns.TiltedCountNA.proof := IntervalUrns.tilted_NA_of_orientation_bounds IntervalUrns.orientation_bound` (manuscript companion `docs/research/IntervalUrns/IntervalTheorem.lean`) | aviadr1 | same as above |
| `CompetingUrns/IntervalReportsCNA` | 4 / **open** | Conditional negative association of interval reports in generalized competing urns, with log-concave tilts. With unit weights this is the generalized competing-urn question (S. H. Chan, arXiv:2509.06273, Question 7.1; see also Kahn–Neiman arXiv:1001.0610). | `MathlibSolutions.CompetingUrns.IntervalReportsCNA.proof` composes the two proofs above. Paper-facing form: `IntervalUrns.chan_interval_reports` and `IntervalUrns.interval_report_CNA` in `docs/research/IntervalUrns/IntervalTheorem.lean`. A second route is `IntervalUrns.interval_report_CNA_via_slots` in `SlotProof.lean`. | aviadr1 | same as above |

\* `NeighWar` is flagged `open` in its TOML, but it is a tier-0 rules fact, not a
literature problem.

Notes for the article:
- Only **3 solved entries carry `literature = "open"`**, and only two are substantive:
  `CompetingUrns/TiltedCountNA` and `CompetingUrns/IntervalReportsCNA`, both tier 4.
  These are the repo's claim of a machine-checked answer to a published open question.
  `docs/research/IntervalUrns/README.md` says the accompanying paper is a **draft**,
  and "It is not approved for posting." An article must not describe this paper as
  published or refereed.
- The AI disclosure split: Claude Opus 5.5 for 3 (all tier 0), OpenAI Codex for 10, and
  an empty `ai_assisted` for `GobbletGobblers/OptimalWinPly`. Git shows that its
  certificate commits (`cb647c1`, `f210ce1`, 2026-12-04) carry no AI trailer.
  The empty field records non-disclosure, not evidence that no AI was used.
- Most solutions that the catalog credits to Codex were committed with git author
  name `Codex`. Examples: `9c380de` Wythoff, `1fe904f` penalty kick,
  `cac6907` opening symmetry, `51b4d35` WeightedTest, `e623997` TiltedCountNA.

#### a.3 FORMALIZED-but-open and PROPOSED entries, grouped by topic

★ = research-level by the brief's rule (tier ≥ 3 or `literature = "open"`). This
covers 81 of the 119 unsolved entries. Many low-tier party-game ★ rows are self-posed
modelling questions rather than research problems (see the caveat in a.1).

**Highlights: genuinely research-level open problems with frozen Lean statements**
(formalized, tier 4, `literature = "open"`, outside the Coup cluster):

- `SylverCoinage/Opening16`: Conway's $1,000 prize problem, opening 16 in Sylver
  Coinage. Also `SylverCoinage/NoCompositeWinningOpening`: are all composite
  openings losing? (Guy 1976)
- `Sprouts/SproutsConjecture`: the Applegate–Jacobson–Sleator conjecture (n mod 6 ∈
  {3,4,5}). Also `Sprouts/Sprouts63`: the smallest unresolved case, after the SPOTS
  solution up to n = 62 (Čížek–Balko–Schmid, AAAI 2026).
- `Chomp/GaleTopElementConjecture`: Gale's conjecture that biting only the far corner
  loses for m, n ≥ 3.
- `KInARow/BreakerWins6`, `KInARow/BreakerWins7`: Maker–Breaker k-in-a-row on ℤ² for
  k = 6 and 7.
- `CapSet/AsymptoticBelowEG`: improve Ellenberg–Gijswijt to O(2.755ⁿ).
  `CapSet/Dim7UpperBound`: prove r₃(7) ≤ 287 or exhibit a 288-cap.
- `Hanabi/TwoPlayerOptimalScore`: does a legal decentralized 2-player policy average
  at least 24.8/25 over all 50! deck orders?

**Known-by-computer, never machine-checked (formalized, tier 3–4, literature known):**
Connect Four 7×6 and 6×4, Othello 6×6 and 8×8 (Takizawa 2023), freestyle Gomoku,
God's number 20 and the pocket cube's 11, superflip ≥ 20, cap sets in dimensions 5
and 6, 3×n Chomp unique opening (Sheiner 2026), Zetters/Brouwer 8-in-a-row, exact
3-player Kuhn and Leduc equilibria. Proposed (no statement yet): Checkers draw,
Kalah(6,4), 5×5 Go, UNO NP-completeness. The "bosses" listed in `RULES.md` are
`RubiksCube/GodsNumber`, `Othello/Othello8`, `Checkers/Draw`, `Chess/Value` and
`Go/Go19`.

**Coup cluster** (39 entries: 10 formalized, 29 proposed). These are listed in the
last table only. Detailed coverage belongs to the separate dump on the
Coup / ClaimVerification / EliminationContest / DeckResampling research notes.

##### Per-topic tables of unsolved entries (formalized first, then proposed)

##### Combinatorial games & positional games (Nim, Wythoff, Chomp, Hex, MNK, k-in-a-row, Sylver Coinage, Sprouts, subtraction games)

| ID | Status | Tier | Lit. | Research-level | Title |
|---|---|---:|---|:---:|---|
| `Chomp/FirstPlayerWins` | formalized | 1 | known |  | Chomp on any rectangle larger than 1×1 is a first-player win |
| `Chomp/GaleTopElementConjecture` | formalized | 4 | open | ★ | Gale's Top-Element Conjecture: biting only the far corner (m-1, n-1) always loses for m, n ≥ 3 |
| `Chomp/ThreeByNUniqueOpening` | formalized | 3 | known | ★ | 3×n Chomp has a unique winning opening move for every n ≥ 1 |
| `Hex/Board3x3Win` | formalized | 1 | known |  | 3×3 Hex is a first-player win |
| `Hex/FirstPlayerWins` | formalized | 2 | known |  | Hex is a first-player win on every n×n board |
| `Hex/NoDraws` | formalized | 2 | known |  | Hex cannot end in a draw |
| `KInARow/BreakerWins6` | formalized | 4 | open | ★ | Open problem: Breaker wins Maker–Breaker 6-in-a-row on the infinite grid Z^2 |
| `KInARow/BreakerWins7` | formalized | 4 | open | ★ | Open problem: Breaker wins Maker–Breaker 7-in-a-row on the infinite grid Z^2 |
| `KInARow/BreakerWins8` | formalized | 3 | known | ★ | Zetters' / Brouwer's Theorem: Breaker wins 8-in-a-row on Z^2 (no pairing exists) |
| `KInARow/BreakerWins9` | formalized | 2 | known |  | Hales–Jewett Theorem: Breaker wins 9-in-a-row on the infinite grid Z^2 |
| `MNK/Board2x2Win` | formalized | 0 | known |  | 2×2 Tic-Tac-Toe (2-in-a-row): first player wins |
| `MNK/Board4x3Win` | formalized | 1 | known |  | 4×3 Tic-Tac-Toe (4,3,3-game): adding one column gives the first player a win |
| `MNK/CornerFork` | formalized | 0 | known |  | Tic-tac-toe: turn two threats into a forced win |
| `MNK/Gomoku` | formalized | 4 | known | ★ | Freestyle gomoku (15×15, five or more) is a first-player win |
| `MNK/StrategyStealing` | formalized | 2 | known |  | Strategy stealing: no m,n,k-game is a second-player win |
| `Nim/Bouton` | formalized | 1 | known |  | Bouton's theorem: the player to move loses Nim iff the nim-sum is 0 |
| `Nim/TwoEqualHeaps` | formalized | 0 | known |  | Two-heap Nim: equal heaps [n, n] are always a second-player win |
| `Sprouts/Sprouts63` | formalized | 4 | open | ★ | Resolve n = 63-spot Sprouts (smallest unresolved starting position) |
| `Sprouts/SproutsConjecture` | formalized | 4 | open | ★ | The Sprouts Conjecture: Player 1 wins n-spot Sprouts iff n ≡ 3, 4, or 5 (mod 6) |
| `SubtractionGame/Bachet` | formalized | 0 | known |  | Bachet's game: removing 1..m stones, second player wins iff (m+1) ∣ n |
| `SylverCoinage/HutchingsTheorem` | formalized | 2 | known |  | Hutchings's Theorem: every prime p ≥ 5 is a winning opening in Sylver Coinage |
| `SylverCoinage/NoCompositeWinningOpening` | formalized | 4 | open | ★ | Are all composite openings losing in Sylver Coinage? |
| `SylverCoinage/Opening16` | formalized | 4 | open | ★ | Conway's $1,000 Prize Problem: resolve opening move 16 in Sylver Coinage |
| `Wythoff/Cold12` | formalized | 0 | known |  | Wythoff's Nim: (1, 2) is a second-player win |
| `SpragueGrundy/Theorem` | proposed | 2 | known |  | Sprague–Grundy: every impartial game is equivalent to a Nim heap |

##### Solved-by-computer board games (Connect Four, Othello, Gobblet, Kalah, Checkers, Chess, Go)

| ID | Status | Tier | Lit. | Research-level | Title |
|---|---|---:|---|:---:|---|
| `ConnectFour/Board4x4Draw` | formalized | 1 | known |  | 4×4 Connect Four is a draw |
| `ConnectFour/Board6x4SecondWins` | formalized | 3 | known | ★ | 6×4 Connect Four is a second-player win |
| `ConnectFour/FirstPlayerWins` | formalized | 3 | known | ★ | Connect Four (7×6) is a first-player win |
| `Othello/Othello4` | formalized | 2 | known |  | 4×4 Othello is a second-player win |
| `Othello/Othello6` | formalized | 3 | known | ★ | 6×6 Othello is a second-player win |
| `Othello/Othello8` | formalized | 4 | known | ★ | 8×8 Othello is a draw |
| `Checkers/Draw` | proposed | 4 | known | ★ | Checkers (8×8 English draughts) is a draw |
| `Chess/KQKMateIn10` | proposed | 2 | known |  | Chess: king and queen mate a lone king within 10 moves |
| `Chess/KRKMateIn16` | proposed | 2 | known |  | Chess: king and rook mate a lone king within 16 moves |
| `Chess/Value` | proposed | 4 | open | ★ | Chess: is it a win for White, a draw, or a win for Black? |
| `Go/Go19` | proposed | 4 | open | ★ | Go (19×19): who wins with optimal play? |
| `Go/Go5x5` | proposed | 3 | known | ★ | 5×5 Go is a win for Black by 25 points |
| `GobbletGobblers/FirstPlayerWins` | proposed | 2 | known |  | Gobblet Gobblers is a first-player win |
| `Kalah/Kalah64` | proposed | 3 | known | ★ | Kalah(6,4) is a first-player win |
| `Kalah/SmallBoards` | proposed | 1 | known |  | Solve Kalah(m,n) for small m, n |

##### Puzzles & extremal combinatorics (Rubik's Cube, Cap Set)

| ID | Status | Tier | Lit. | Research-level | Title |
|---|---|---:|---|:---:|---|
| `CapSet/AsymptoticBelowEG` | formalized | 4 | open | ★ | Beat Ellenberg–Gijswijt: prove cap sets in F_3^n have size O(2.755^n) |
| `CapSet/Dim2Exact` | formalized | 0 | known |  | 2D Cap Set (9-card SET): maximum cap set in F_3^2 has size exactly 4 |
| `CapSet/Dim3Exact` | formalized | 1 | known |  | 3D Cap Set (27-card SET): maximum cap set in F_3^3 has size exactly 9 |
| `CapSet/Dim4Exact` | formalized | 2 | known |  | Standard SET cap set bound: maximum cap set in F_3^4 has size exactly 20 |
| `CapSet/Dim5Exact` | formalized | 3 | known | ★ | 5D Cap Set (243-card SET): maximum cap set in F_3^5 has size exactly 45 |
| `CapSet/Dim6Exact` | formalized | 3 | known | ★ | Six-dimensional cap set bound: maximum cap set in F_3^6 has size exactly 112 |
| `CapSet/Dim7UpperBound` | formalized | 4 | open | ★ | Break the F_3^7 cap set upper bound: prove r_3(7) ≤ 287 (or exhibit a 288-cap) |
| `RubiksCube/GodsNumber` | formalized | 4 | known | ★ | God's number is 20: every cube position is solvable in ≤ 20 face turns |
| `RubiksCube/PocketGodsNumber` | formalized | 3 | known | ★ | 2×2×2 cube: God's number is 11 (half-turn metric) |
| `RubiksCube/PreserveCrossEdge` | formalized | 0 | known |  | Rubik’s Cube: keep the down-right white cross edge in place |
| `RubiksCube/SingleCornerTwist` | formalized | 1 | known |  | Rubik's cube: a single twisted corner is unreachable |
| `RubiksCube/SingleEdgeFlip` | formalized | 1 | known |  | Rubik's cube: a single flipped edge is unreachable |
| `RubiksCube/SuperflipTwenty` | formalized | 3 | known | ★ | The superflip needs at least 20 face turns |
| `RubiksCube/TwoEdgeSwap` | formalized | 1 | known |  | Rubik's cube: swapping exactly two edges is impossible |

##### Poker, matrix games & cooperative imperfect information (Kuhn, Leduc, RPS, matrix classics, Cockroach Poker, Hanabi)

| ID | Status | Tier | Lit. | Research-level | Title |
|---|---|---:|---|:---:|---|
| `CockroachPoker/BluffRateUnique` | formalized | 1 | known |  | Cockroach Poker: every equilibrium bluffs exactly half the time |
| `Hanabi/TwoPlayerOptimalScore` | formalized | 4 | open | ★ | 2-Player Hanabi: can a legal decentralized policy average ≥ 24.8 / 25? |
| `KuhnPoker/Value` | formalized | 2 | known |  | Kuhn poker: the game value is −1/18 for the first player |
| `KuhnPoker3/ExactNashEquilibrium` | formalized | 3 | known | ★ | Exact rational behavioral Nash equilibrium in 3-player 4-card Kuhn Poker |
| `KuhnPoker3/NonInterchangeableNash` | formalized | 3 | known | ★ | Breakdown of minimax interchangeability in 3-player zero-sum Kuhn Poker |
| `LeducPoker/ExactNashEquilibrium` | formalized | 3 | known | ★ | Leduc Hold'em (2-player, 288 info sets): exact rational behavioral Nash equilibrium |
| `MatrixClassics/MatchingPenniesEquilibrium` | formalized | 0 | known |  | Matching Pennies: uniform mixing is a Nash equilibrium |
| `MatrixClassics/RPSLSUniformEquilibrium` | formalized | 1 | known |  | Rock–Paper–Scissors–Lizard–Spock: uniform mixing is the unique equilibrium |
| `RockPaperScissors/UniformEquilibrium` | formalized | 0 | known |  | Uniform mixing is a Nash equilibrium of rock–paper–scissors |
| `RockPaperScissors/UniqueEquilibrium` | formalized | 1 | known |  | The uniform equilibrium of rock–paper–scissors is unique |
| `CockroachPoker/Cascade` | proposed | 3 | open | ★ | Cockroach Poker: peeking and passing along a chain |

##### Party & tabletop games (Unstable Unicorns, Exploding Kittens, UNO, Taki, Codenames, Carcassonne, Saboteur, Secret Hitler, Skull, Splendor, Ticket to Ride, Werewolf)

| ID | Status | Tier | Lit. | Research-level | Title |
|---|---|---:|---|:---:|---|
| `UnstableUnicorns/SuperNeighWar` | formalized | 1 | open | ★ | Unstable Unicorns: Neigh wars with Super Neighs |
| `Carcassonne/MeepleLock` | proposed | 2 | open | ★ | Carcassonne: farms, merges and meeple locks |
| `Codenames/CatchUp` | proposed | 1 | open | ★ | Codenames: turn economy and catch-up thresholds |
| `ExplodingKittens/DrawOnlyOdds` | proposed | 0 | known |  | Exploding Kittens: odds of exploding in the draw-only 2-player game |
| `ExplodingKittens/SkipTiming` | proposed | 2 | open | ★ | Exploding Kittens: when should you play a Skip? |
| `Saboteur/Deduction` | proposed | 2 | open | ★ | Saboteur: when is the saboteur identified? |
| `SecretHitler/DeductionCertificate` | proposed | 2 | open | ★ | Secret Hitler / Avalon: minimal deduction certificates |
| `Skull/OwnStackFirst` | proposed | 2 | open | ★ | Skull: risk-free lines and optimal bidding |
| `Splendor/FifteenPointRace` | proposed | 3 | open | ★ | Splendor: the fastest possible race to 15 points |
| `Taki/OpenHandSolver` | proposed | 2 | open | ★ | Taki: certified solutions for open-hand 2-player endgames |
| `TicketToRide/CutThreshold` | proposed | 2 | open | ★ | Ticket to Ride: how many trains to block a ticket? |
| `Uno/OpenHandPlayout` | proposed | 1 | known |  | UNO: playing out a single-colour-or-number hand |
| `Uno/SinglePlayerNPComplete` | proposed | 3 | known | ★ | UNO is hard, even for a single player |
| `UnstableUnicorns/DeadlockFreedom` | proposed | 2 | open | ★ | Unstable Unicorns / Here to Slay: reaction stacks always resolve |
| `Werewolf/RoleIdentifiability` | proposed | 2 | open | ★ | One Night Ultimate Werewolf: which roles can be pinned down? |

##### Coup cluster (covered in detail elsewhere): Coup, ClaimVerification, EliminationContest, DeckResampling

| ID | Status | Tier | Lit. | Research-level | Title |
|---|---|---:|---|:---:|---|
| `Coup/ChallengeEquilibrium` | formalized | 1 | known |  | Coup: equilibrium of the single-claim challenge subgame |
| `Coup/ThreePlayerCorrelatedEq` | formalized | 2 | known |  | Non-product symmetric Aumann Correlated Equilibrium in 3-player Coup! Standoff |
| `EliminationContest/AllPassThreshold` | formalized | 2 | open | ★ | The exact cost that sustains perpetual passing |
| `EliminationContest/AttainableChallengeCutoff` | formalized | 3 | open | ★ | The sharp posterior cutoff over all attack costs |
| `EliminationContest/BestAttackCount` | formalized | 1 | open | ★ | Either zero or all attacks attain a best response |
| `EliminationContest/EquilibriumReversal` | formalized | 3 | open | ★ | Future attacks change the equilibrium bluff rate |
| `EliminationContest/FivePlayerReversal` | formalized | 1 | open | ★ | A five-seat decision at seventy percent confidence |
| `EliminationContest/LastLifeBlock` | formalized | 1 | open | ★ | Limited liability on the last life |
| `EliminationContest/MarginalEliminationGain` | formalized | 2 | open | ★ | How much continuation value can a free elimination add? |
| `EliminationContest/PivotalBounty` | formalized | 1 | open | ★ | The bounty threshold for a pivotal checker |
| `ClaimVerification/BlockCountMonotonicity` | proposed | 4 | open | ★ | Stochastic monotonicity of block-sum strongly Rayleigh measures under sequential threshold truncation |
| `ClaimVerification/BountyAndOpeningPooling` | proposed | 3 | open | ★ | Which bounties sustain checking and when do all types claim? |
| `ClaimVerification/FiniteDeckChallengePriority` | proposed | 3 | open | ★ | Who volunteers under simultaneous and clockwise challenges? |
| `ClaimVerification/ImplementingTheReferee` | proposed | 3 | open | ★ | When can peer challenges implement a referee's action rules? |
| `ClaimVerification/MediatedAndCoalitionalChallenges` | proposed | 3 | open | ★ | Can a designated challenger improve detection in equilibrium? |
| `ClaimVerification/MonotoneVerifierEquilibrium` | proposed | 4 | open | ★ | When does stronger private evidence induce a threshold strategy? |
| `ClaimVerification/ProtocolBluffInfimum` | proposed | 4 | open | ★ | Simultaneous versus sequential deterrence in n-player hypergeometric claim-challenge games |
| `Coup/CertifiedTwoSeatValue` | proposed | 4 | open | ★ | Certify the value and first-player advantage of a cyclic duel |
| `Coup/DefensiveBluffAtLastInfluence` | proposed | 1 | open | ★ | When does the last influence make a defensive bluff free? |
| `Coup/EquilibriumDecisionComplexity` | proposed | 4 | open | ★ | Where does computing the value become intractable? |
| `Coup/FaceUpOpeningEquity` | proposed | 3 | open | ★ | Which hand wins at face-up Coup? |
| `Coup/FullGameMinimax` | proposed | 4 | open | ★ | Certified first-seat equity with two influences |
| `Coup/HistoryDependentTells` | proposed | 4 | open | ★ | What does learning a profitable bluff cost against a table that remembers? |
| `Coup/HonestPlayIsExploitable` | proposed | 2 | open | ★ | Coup: never bluffing is strictly dominated |
| `Coup/LossFromForgettingPosition` | proposed | 3 | open | ★ | Which facts about the position can a player safely forget? |
| `Coup/MicroCoupEquilibriumSet` | proposed | 3 | open | ★ | The full equilibrium set of a small bluffing game |
| `Coup/OpeningDukeAcrossSeats` | proposed | 3 | open | ★ | Can every surviving seat open with Tax? |
| `Coup/PriceOfHonesty` | proposed | 3 | open | ★ | How much of bluffing's value comes from concealing your hand? |
| `Coup/TargetingPublicStrength` | proposed | 3 | open | ★ | Can another coin or a public display of strength lower win equity? |
| `Coup/ThreeSeatPolicyCertificate` | proposed | 3 | open | ★ | Certify who bluffs, checks and targets whom with three survivors |
| `DeckResampling/ExchangeAndInspection` | proposed | 3 | open | ★ | Can concealment alone pay for an Exchange? |
| `DeckResampling/FiniteMemoryCertificate` | proposed | 4 | open | ★ | When does a redraw give a certified finite-memory solver? |
| `DeckResampling/PatientLimitValue` | proposed | 4 | open | ★ | Existence of the limit value in zero-sum cyclic stochastic games with Dobrushin-contracting endogenous type resampling |
| `EliminationContest/ForcingProgress` | proposed | 3 | open | ★ | Which forcing rules actually guarantee that play ends? |
| `EliminationContest/HoardUntilForced` | proposed | 4 | open | ★ | Voluntary early-attack avoidance in finite-cap n-player coin-and-coup elimination games |
| `EliminationContest/PreemptingTheChecker` | proposed | 3 | open | ★ | Can a third player suppress a challenge to a certain bluff? |
| `EliminationContest/SquareRootThreshold` | proposed | 2 | open | ★ | Three limits for the sharp challenge threshold |
| `EliminationContest/StationaryTargeting` | proposed | 4 | open | ★ | When do stationary targeting equilibria exist? |
| `EliminationContest/TaxVersusTransfer` | proposed | 2 | open | ★ | When does gaining from the bank beat taking from one rival? |


#### a.4 Citations (references in catalog TOMLs of research-level entries)

The entries cover tier ≥ 3 or `literature = "open"`, solved entries included, Coup cluster included. They are listed as given in the TOML; nothing was invented or corrected.

##### External references (research-level entries)

Verification key: **arXiv-verified** means the title at `export.arxiv.org/abs/<id>` was fetched on 2026-12-10 and matches (title shown). **MISMATCH** means the ID resolves to a different paper. **unverified** means there is no arXiv ID and it was not checked.

- A. Csernenszky, 'The Picker–Chooser diameter game / 7-in-a-row', Theor. Comput. Sci. (2010). Cited by: `KInARow/BreakerWins7`. [unverified]
- A. E. Brouwer et al., 'On three-rowed Chomp', Integers 5 (2005). Cited by: `Chomp/GaleTopElementConjecture`. [unverified]
- A. E. Brouwer, G. Horváth, I. Molnár-Sáska, C. Szabó, 'On three-rowed Chomp', Integers 5 (2005). Cited by: `Chomp/ThreeByNUniqueOpening`. [unverified]
- A. Lerer et al., 'Improving Policies via Search in Cooperative Partially Observable Games', AAAI (2020). Cited by: `Hanabi/TwoPlayerOptimalScore`. [unverified]
- A. Potechin, 'Maximal caps in AG(6, 3)', Des. Codes Cryptogr. 46 (2008). Cited by: `CapSet/Dim6Exact`. [unverified]
- A. R. Calderbank, P. C. Fishburn, 'Maximal three-independent subsets of {0,1,2}^n', Des. Codes Cryptogr. 4 (1994). Cited by: `CapSet/Dim7UpperBound`. [unverified]
- Carcassonne (Klaus-Jürgen Wrede, Hans im Glück, 2000). Cited by: `Carcassonne/MeepleLock`. [unverified]
- Cockroach Poker (2004). Cited by: `CockroachPoker/Cascade`. [unverified]
- Codenames (Vlaada Chvátil, Czech Games Edition, 2015). Cited by: `Codenames/CatchUp`. [unverified]
- D. Applegate, G. Jacobson, D. Sleator, 'Computer analysis of Sprouts', CMU-CS-91-144 (1991). Cited by: `Sprouts/SproutsConjecture`. [unverified]
- D. Czifra, E. Csóka, Z. Zombori, G. Makay, 'Towards solving the 7-in-a-row game', arXiv:2103.00520 (2021). Cited by: `KInARow/BreakerWins7`. [**MISMATCH**: arXiv 2103.00520 is 'Block-Activated Algorithms for Multicomponent Fully Nonsmooth Minimization' (Bùi, Combettes, Woodstock, 2021), not a 7-in-a-row paper]
- D. Gale, 'A curious Nim-type game', Amer. Math. Monthly 81 (1974). Cited by: `Chomp/GaleTopElementConjecture`. [unverified]
- D. Szafron, R. Gibson, N. Sturtevant, 'A parameterized family of equilibrium profiles for three-player Kuhn poker', AAMAS (2013). Cited by: `KuhnPoker3/ExactNashEquilibrium`, `KuhnPoker3/NonInterchangeableNash`. [unverified]
- E. Demaine, M. Demaine, R. Uehara, T. Uno, Y. Uno, 'UNO is hard, even for a single player', FUN 2010. Cited by: `Uno/SinglePlayerNPComplete`. [unverified]
- E. R. Berlekamp, J. H. Conway, R. K. Guy, 'Winning Ways for Your Mathematical Plays', Vol. 3. Cited by: `SylverCoinage/Opening16`. [unverified]
- E. Sheiner, 'Unique Winning Opening Move in Three-Row Chomp', arXiv:2605.23837 (2026). Cited by: `Chomp/ThreeByNUniqueOpening`. [arXiv-verified: "Unique Winning Opening Move in Three-Row Chomp (Sheiner; 2026)"]
- E. van der Werf, J. Uiterwijk, E. Postma, J. van den Herik, 'Solving Go on small boards', ICGA Journal 26 (2003). Cited by: `Go/Go5x5`. [unverified]
- F. Southey et al., 'Bayes' Bluff: Opponent Modelling in Poker', UAI (2005). Cited by: `LeducPoker/ExactNashEquilibrium`. [unverified]
- G. Irving, J. Donkers, J. Uiterwijk, 'Solving Kalah', ICGA Journal 23 (2000). Cited by: `Kalah/Kalah64`. [unverified]
- H. R. Thackeray, 'A new upper bound on the size of a cap set in AG(7, 3)', arXiv:2206.09804 (2022). Cited by: `CapSet/Dim7UpperBound`. [arXiv-verified: "The cap set problem: Up to dimension 7" (author H. R. Thackeray and 2022 date match; the title in the TOML differs from the arXiv title)]
- H. Takizawa, 'Othello is Solved', arXiv:2310.19387, 2023. Cited by: `Othello/Othello8`. [arXiv-verified: "Othello is Solved (Takizawa; 2023)"]
- Here to Slay rulebook (Unstable Games, 2020): challenges and modifiers. Cited by: `UnstableUnicorns/DeadlockFreedom`. [unverified]
- https://artofthegame.github.io/coup/rulebook.pdf. Cited by: `Coup/FaceUpOpeningEquity`. [unverified]
- https://arxiv.org/abs/0707.2340. Cited by: `ClaimVerification/BlockCountMonotonicity`, `ClaimVerification/FiniteDeckChallengePriority`, `ClaimVerification/MonotoneVerifierEquilibrium`. [arXiv-verified: "Negative dependence and the geometry of polynomials"]
- https://arxiv.org/abs/1001.0610. Cited by: `CompetingUrns/IntervalReportsCNA`, `CompetingUrns/OrientationComparison`, `CompetingUrns/TiltedCountNA`. [arXiv-verified: "Conditional negative association for competing urns (Kahn, Neiman; 2010)"]
- https://arxiv.org/abs/1210.7221. Cited by: `DeckResampling/PatientLimitValue`. [arXiv-verified: "The value of Markov Chain Games with incomplete information on both sides"]
- https://arxiv.org/abs/1510.07001. Cited by: `DeckResampling/PatientLimitValue`. [arXiv-verified: "Dynamic Games with Asymmetric Information: Common Information Based Perfect Bayesian Equilibria and Sequential Decomposition"]
- https://arxiv.org/abs/1902.02775. Cited by: `ClaimVerification/BlockCountMonotonicity`. [arXiv-verified: "Modified log-Sobolev inequalities for strong-Rayleigh measures"]
- https://arxiv.org/abs/2010.07452. Cited by: `DeckResampling/FiniteMemoryCertificate`. [arXiv-verified: "Near Optimality of Finite Memory Feedback Policies in Partially Observed Markov Decision Processes"]
- https://arxiv.org/abs/2212.06027. Cited by: `Coup/HistoryDependentTells`. [arXiv-verified: "Opponent Modeling in Multiplayer Imperfect-Information Games"]
- https://arxiv.org/abs/2308.16017. Cited by: `ClaimVerification/MediatedAndCoalitionalChallenges`, `ClaimVerification/ProtocolBluffInfimum`, `Coup/EquilibriumDecisionComplexity`. [arXiv-verified: "Hidden-Role Games: Equilibrium Concepts and Computation"]
- https://arxiv.org/abs/2406.01794. Cited by: `ClaimVerification/ProtocolBluffInfimum`. [arXiv-verified: "It Takes Two: A Peer-Prediction Solution for Blockchain Verifier's Dilemma"]
- https://arxiv.org/abs/2407.12318. Cited by: `Coup/LossFromForgettingPosition`, `DeckResampling/FiniteMemoryCertificate`. [arXiv-verified: "Information Compression in Dynamic Games"]
- https://arxiv.org/abs/2409.01681. Cited by: `Coup/TargetingPublicStrength`, `EliminationContest/HoardUntilForced`, `EliminationContest/StationaryTargeting`. [arXiv-verified: "Static Nuel Games with Terminal Payoff (Mastrakoulis, Kehagias; 2024)"]
- https://arxiv.org/abs/2501.05501. Cited by: `Coup/PriceOfHonesty`. [arXiv-verified: "Strategy Masking: A Method for Guardrails in Value-based Reinforcement Learning Agents"]
- https://arxiv.org/abs/2504.05094. Cited by: `ClaimVerification/ProtocolBluffInfimum`. [arXiv-verified: "Hollow Victory: How Malicious Proposers Exploit Validator Incentives in Optimistic Rollup Dispute Games"]
- https://arxiv.org/abs/2504.17679. Cited by: `ClaimVerification/BlockCountMonotonicity`. [arXiv-verified: "Extremal negative dependence and the strongly Rayleigh property"]
- https://arxiv.org/abs/2509.06273. Cited by: `CompetingUrns/IntervalReportsCNA`, `CompetingUrns/OrientationComparison`, `CompetingUrns/TiltedCountNA`. [arXiv-verified: "Normalized matching property for competing urn models (S. H. Chan; 2025)"]
- https://arxiv.org/abs/2606.02363. Cited by: `Coup/HistoryDependentTells`. [arXiv-verified: "Minimax-Optimal Policy Regret in Partially Observable Markov Games"]
- https://arxiv.org/abs/2606.25997. Cited by: `Coup/ThreeSeatPolicyCertificate`. [arXiv-verified: "Variable Bound Tightening for Nash Equilibrium Computation in Multiplayer Imperfect-Information Games"]
- https://arxiv.org/abs/2608.15868. Cited by: `DeckResampling/PatientLimitValue`, `EliminationContest/HoardUntilForced`. [arXiv-verified: "CoupVisor: Strategy Optimization by Round and Challenge Decision Support (Huynh; 2026)"]
- https://cet.econ.northwestern.edu/dekel/pdf/evidence.pdf. Cited by: `ClaimVerification/ImplementingTheReferee`. [unverified]
- https://doi.org/10.1016/j.ejpoleco.2007.12.002. Cited by: `ClaimVerification/ImplementingTheReferee`, `EliminationContest/PreemptingTheChecker`. [unverified]
- https://doi.org/10.1016/j.jmateco.2009.11.003. Cited by: `EliminationContest/PreemptingTheChecker`. [unverified]
- https://doi.org/10.1177/0022002794038003008. Cited by: `ClaimVerification/BountyAndOpeningPooling`, `ClaimVerification/FiniteDeckChallengePriority`. [unverified]
- https://etd.ohiolink.edu/acprod/odb_etd/ws/send_file/send?accession=ucin169530846280987&disposition=inline. Cited by: `Coup/CertifiedTwoSeatValue`. [unverified]
- https://laweconcenter.law.harvard.edu/wp-content/uploads/2024/11/Shavell_12.pdf. Cited by: `Coup/DefensiveBluffAtLastInfluence`. [unverified]
- https://poker.cs.ualberta.ca/publications/UAI05.pdf. Cited by: `Coup/HistoryDependentTells`. [unverified]
- https://proceedings.neurips.cc/paper/2018/hash/aa942ab2bfa6ebda4840e7360ce6e7ef-Abstract.html. Cited by: `Coup/LossFromForgettingPosition`. [unverified]
- https://www.64ouncegames.com/pages/coup. Cited by: `DeckResampling/ExchangeAndInspection`. [unverified]
- https://www.mdpi.com/2073-4336/14/5/62. Cited by: `EliminationContest/ForcingProgress`. [unverified]
- J. Beck, 'Combinatorial Games: Tic-Tac-Toe Theory', Cambridge University Press (2008). Cited by: `KInARow/BreakerWins6`. [unverified]
- J. D. Allen, 1988; L. V. Allis, 'A knowledge-based approach of Connect-Four', MSc thesis, 1988. Cited by: `ConnectFour/FirstPlayerWins`. [unverified]
- J. Feinstein, British Othello Federation newsletter, July 1993. Cited by: `Othello/Othello6`. [unverified]
- J. Lemoine, S. Viennot, 'Nimbers are inevitable', Theor. Comput. Sci. 462 (2012). Cited by: `Sprouts/SproutsConjecture`. [unverified]
- J. S. Ellenberg, D. Gijswijt, 'On large subsets of F_q^n with no three-term arithmetic progression', Ann. of Math. 185 (2017). Cited by: `CapSet/AsymptoticBelowEG`. [unverified]
- J. Schaeffer et al., 'Checkers is solved', Science 317 (2007). Cited by: `Checkers/Draw`. [unverified]
- J. Tromp, 'Solving Connect-4 on Medium Board Sizes', ICGA Journal 31 (2008). Cited by: `ConnectFour/Board6x4SecondWins`. [unverified]
- J. Tromp, John's Connect Four Playground (database of small-board results). Cited by: `ConnectFour/FirstPlayerWins`. [unverified]
- L. V. Allis, Searching for Solutions in Games and Artificial Intelligence, PhD thesis, 1994. Cited by: `MNK/Gomoku`. [unverified]
- M. Lanctot et al., 'A Unified Game-Theoretic Approach to Multiagent Reinforcement Learning', NeurIPS (2017). Cited by: `LeducPoker/ExactNashEquilibrium`. [unverified]
- M. Reid, 'Superflip requires 20 face turns', Cube Lovers mailing list, 1995. Cited by: `RubiksCube/SuperflipTwenty`. [unverified]
- N. Abou Risk, D. Szafron, 'Using Counterfactual Regret Minimization to create competitive multiplayer poker agents', AAMAS (2010). Cited by: `KuhnPoker3/ExactNashEquilibrium`. [unverified]
- N. Bard et al., 'The Hanabi Challenge: A New Frontier for AI Research', Artificial Intelligence 280 (2020). Cited by: `Hanabi/TwoPlayerOptimalScore`. [unverified]
- One Night Ultimate Werewolf (Bézier Games, 2014). Cited by: `Werewolf/RoleIdentifiability`. [unverified]
- R. K. Guy, 'Twenty questions concerning Conway's sylver coinage', Amer. Math. Monthly 83 (1976). Cited by: `SylverCoinage/NoCompositeWinningOpening`, `SylverCoinage/Opening16`. [unverified]
- Saboteur (Frederic Moyersoen, Amigo, 2004). Cited by: `Saboteur/Deduction`. [unverified]
- Secret Hitler (Goat, Wolf & Cabbage, 2016); The Resistance: Avalon (2012). Cited by: `SecretHitler/DeductionCertificate`. [unverified]
- Skull (Hervé Marly, Lui-même, 2011). Cited by: `Skull/OwnStackFirst`. [unverified]
- Splendor (Marc André, Space Cowboys, 2014). Cited by: `Splendor/FifteenPointRace`. [unverified]
- T. G. L. Zetters (A. E. Brouwer), 'Solution to Problem S10', Amer. Math. Monthly 87 (1980). Cited by: `KInARow/BreakerWins8`. [unverified]
- T. Rokicki, H. Kociemba, M. Davidson, J. Dethridge, 'The diameter of the Rubik's Cube group is twenty', SIAM J. Discrete Math. 27 (2013). Cited by: `RubiksCube/GodsNumber`. [unverified]
- T. Čížek, M. Balko, M. Schmid, 'SPOTS: Solving Sprouts up to n = 62', AAAI (2026). Cited by: `Sprouts/Sprouts63`, `Sprouts/SproutsConjecture`. [unverified]
- Ticket to Ride (Alan R. Moon, Days of Wonder, 2004). Cited by: `TicketToRide/CutThreshold`. [unverified]
- Unstable Unicorns rulebook (TeeTurtle, 2017): Neigh cards. Cited by: `UnstableUnicorns/NeighWar`. [unverified]
- Unstable Unicorns rulebook (TeeTurtle, 2017): Super Neigh. Cited by: `UnstableUnicorns/SuperNeighWar`. [unverified]
- Well known; see e.g. Jaap's Puzzle Page, 'Pocket Cube'. Cited by: `RubiksCube/PocketGodsNumber`. [unverified]
- Y. Edel, S. Ferret, I. Landjev & L. Storme, 'The classification of the largest caps in AG(5, 3)', J. Combin. Theory Ser. A 99 (2002). Cited by: `CapSet/Dim5Exact`. [unverified]

##### Repository-internal references cited by research-level entries

These links point at `github.com/aviadr1/game-theory-lean` (issues, `docs/lefttosolve/...`, `Games/Coup/...`). They are project-internal, not external literature, so they are listed only for completeness.

- https://github.com/aviadr1/game-theory-lean/blob/e93d507682f440d2e67fbf80ebafa9099a3ba47d/docs/research/FaceUpCoup/README.md (Coup/FaceUpOpeningEquity)
- https://github.com/aviadr1/game-theory-lean/blob/main/Games/Coup/Endgame.lean (ClaimVerification/BountyAndOpeningPooling, Coup/DefensiveBluffAtLastInfluence, EliminationContest/TaxVersusTransfer)
- https://github.com/aviadr1/game-theory-lean/blob/main/Games/Coup/OpeningHands.lean (Coup/LossFromForgettingPosition)
- https://github.com/aviadr1/game-theory-lean/blob/main/Games/Coup/README.md (Coup/TargetingPublicStrength, DeckResampling/ExchangeAndInspection)
- https://github.com/aviadr1/game-theory-lean/blob/main/Games/Coup/Rules.lean (Coup/CertifiedTwoSeatValue, Coup/ThreeSeatPolicyCertificate, EliminationContest/ForcingProgress)
- https://github.com/aviadr1/game-theory-lean/blob/main/Problems/Coup/ThreePlayerCorrelatedEq.lean (ClaimVerification/MediatedAndCoalitionalChallenges)
- https://github.com/aviadr1/game-theory-lean/blob/main/catalog/Coup/HonestPlayIsExploitable.toml (Coup/PriceOfHonesty)
- https://github.com/aviadr1/game-theory-lean/blob/main/docs/lefttosolve/challenge-enforced-games-open-problems.md (ClaimVerification/BlockCountMonotonicity, ClaimVerification/ProtocolBluffInfimum, DeckResampling/PatientLimitValue, EliminationContest/HoardUntilForced)
- https://github.com/aviadr1/game-theory-lean/blob/main/docs/lefttosolve/proposals/challenge-enforced-protocol-deterrence.json (ClaimVerification/ProtocolBluffInfimum)
- https://github.com/aviadr1/game-theory-lean/blob/main/docs/lefttosolve/proposals/endogenous-resampling-uniform-value.json (DeckResampling/PatientLimitValue)
- https://github.com/aviadr1/game-theory-lean/blob/main/docs/lefttosolve/proposals/n-player-coin-coup-early-attack-avoidance.json (EliminationContest/HoardUntilForced)
- https://github.com/aviadr1/game-theory-lean/blob/main/docs/lefttosolve/proposals/strongly-rayleigh-sequential-truncation-monotonicity.json (ClaimVerification/BlockCountMonotonicity)
- https://github.com/aviadr1/game-theory-lean/blob/main/docs/lefttosolve/statements/challenge-enforced-protocol-deterrence.lean (ClaimVerification/ProtocolBluffInfimum)
- https://github.com/aviadr1/game-theory-lean/blob/main/docs/lefttosolve/statements/endogenous-resampling-uniform-value.lean (DeckResampling/PatientLimitValue)
- https://github.com/aviadr1/game-theory-lean/blob/main/docs/lefttosolve/statements/n-player-coin-coup-early-attack-avoidance.lean (EliminationContest/HoardUntilForced)
- https://github.com/aviadr1/game-theory-lean/blob/main/docs/lefttosolve/statements/strongly-rayleigh-sequential-truncation-monotonicity.lean (ClaimVerification/BlockCountMonotonicity)
- https://github.com/aviadr1/game-theory-lean/issues/100 (Coup/LossFromForgettingPosition)
- https://github.com/aviadr1/game-theory-lean/issues/101 (Coup/HistoryDependentTells)
- https://github.com/aviadr1/game-theory-lean/issues/102 (EliminationContest/TaxVersusTransfer)
- https://github.com/aviadr1/game-theory-lean/issues/103 (EliminationContest/ForcingProgress)
- https://github.com/aviadr1/game-theory-lean/issues/87 (Coup/DefensiveBluffAtLastInfluence)
- https://github.com/aviadr1/game-theory-lean/issues/88 (EliminationContest/PreemptingTheChecker)
- https://github.com/aviadr1/game-theory-lean/issues/89 (Coup/CertifiedTwoSeatValue, Coup/FullGameMinimax, Coup/MicroCoupEquilibriumSet)
- https://github.com/aviadr1/game-theory-lean/issues/90 (Coup/MicroCoupEquilibriumSet, Coup/ThreeSeatPolicyCertificate)
- https://github.com/aviadr1/game-theory-lean/issues/91 (ClaimVerification/FiniteDeckChallengePriority, ClaimVerification/MonotoneVerifierEquilibrium, Coup/OpeningDukeAcrossSeats)
- https://github.com/aviadr1/game-theory-lean/issues/92 (ClaimVerification/BountyAndOpeningPooling, Coup/OpeningDukeAcrossSeats)
- https://github.com/aviadr1/game-theory-lean/issues/93 (DeckResampling/FiniteMemoryCertificate)
- https://github.com/aviadr1/game-theory-lean/issues/94 (Coup/EquilibriumDecisionComplexity)
- https://github.com/aviadr1/game-theory-lean/issues/95 (Coup/TargetingPublicStrength, EliminationContest/StationaryTargeting)
- https://github.com/aviadr1/game-theory-lean/issues/96 (ClaimVerification/ImplementingTheReferee)
- https://github.com/aviadr1/game-theory-lean/issues/97 (Coup/PriceOfHonesty)
- https://github.com/aviadr1/game-theory-lean/issues/98 (DeckResampling/ExchangeAndInspection)
- https://github.com/aviadr1/game-theory-lean/issues/99 (ClaimVerification/MediatedAndCoalitionalChallenges, EliminationContest/StationaryTargeting)

---

### Part (b): The infrastructure behind AI-assisted, machine-checked work

#### b.1 The trust model

`CONTRIBUTING.md` states that statements are "the only part of the repository that
isn't checked by a machine". A challenge is a frozen `def statement : Prop` in
`Problems/<Game>/<Name>.lean` (or `tools/mathlib/MathlibProblems/...`). A solution is
`theorem proof : statement` (or `theorem disproof : ¬ statement`) in
`Solutions/<Game>/<Name>.lean` (or `tools/mathlib/MathlibSolutions/...`). Everything
else, including whether a human or an AI wrote the proof, is left to the Lean kernel and
the audit. `RULES.md` says: "The Lean kernel is the referee, and it can't be bribed."

#### b.2 The `GameTheory/` library (pure Lean 4 core, Lean v4.36.0, no Mathlib)

| File | What it provides |
|---|---|
| `GameTheory/Forcing.lean` | The shared vocabulary for sequential games. `Game` covers positions, turn, moves and a terminal integer result. The inductive `Forces p goal s` means player p can force a goal in finitely many moves. It also defines `Wins`, `FirstPlayerWins`, `SecondPlayerWins`, `IsDraw`, `ValueAt` and `ValueIs`, plus `Wins.not_both` and `normalPlay`. By design, an opponent node with no moves cannot be "forced through", so a buggy rules file cannot produce vacuous wins. |
| `GameTheory/Solver.lean` | A kernel-checkable minimax solver. `Game.solve G fuel s` is fuel-bounded minimax with soundness `solve_sound : G.solve fuel s = some v → G.ValueAt s v`. Its corollary `Game.valueIs_of_solve (fuel) (by decide)` proves `G.ValueIs v` by running the solver inside the kernel, without `native_decide`. `AGENTS.md` warns that kernel evaluation is about 10⁴–10⁵× slower than compiled code. The docstring names "certificate formats with cheaper checkers" as an open infrastructure goal. |
| `GameTheory/TwoPlayerGame.lean` | `SymmetricGame` and `WinsIn G k s` (win within k plies). `GameSymmetry` with `WinsIn.act` makes strategies invariant under symmetry. `winsIn_of_checkNode` proves a generic AND-OR proof-DAG certificate checker sound. The Gobblet Gobblers 13-ply certificates use it. |
| `GameTheory/ZeroSumGame.lean` | Matrix games with exact rational mixed strategies (integer weights). It proves pure-to-mixed security bounds, `nash_of_bounds`, `nash_value_unique` and `strictly_dominated_zero_weight`. It also gives two decidable certificate checkers proved sound: `checkNash` / `nash_of_checkNash` (saddle point at value vNum/vDen) and `checkNoPureNash` / `no_pure_nash_of_check`. A matrix-game solution can therefore be a single `by decide`, as in `Solutions/CockroachPoker/SinglePass.lean`. |
| `GameTheory/MatrixGame.lean` | The older normal-form model (natural-number weights, `IsEquilibrium`, `ValueIs`). It is kept only because accepted statements use it; new statements should use `ZeroSumGame`. |
| `GameTheory/MultiPlayerGame.lean` | Three-player normal-form games: `IsCorrelatedEquilibrium3`, `IsNashEquilibrium3` and the kernel checkers `checkCorrelatedEq` and `checkNash` (3-player), with soundness proofs. Used by `Coup/ThreePlayerCorrelatedEq`. |
| `GameTheory/Rational.lean` | Dependency-free exact rationals `RatVal` and probabilities `Prob` for the extensive-form poker statements (Kuhn, Leduc). |
| `GameTheory/MakerBreaker.lean` | Maker–Breaker games on arbitrary hypergraphs, `maker_wins_not_breaker_wins`, and a pairing-strategy soundness theorem `breaker_wins_of_pairing`, used for the k-in-a-row statements. |
| `GameTheory/FiniteGroup.lean` | The 3×3 `Square` and the groups D4 and Z2, with kernel-proved group and action axioms (used for symmetry reduction). |
| `GameTheory/EliminationContest.lean` | Rational payoff algebra for the EliminationContest entries (covered elsewhere). |
| `GameTheory/Audit.lean` | The `#audit_solution` and `#audit_statement` commands (see b.3). |

Game rules live in `Games/<Game>/Rules.lean` (25 game directories), with
kernel-checked sanity examples. For instance, the Rubik's cube model checks that `R U`
has order 105. Overall size: about 23.7k lines of Lean in `Games/`, `GameTheory/`,
`Problems/`, `Solutions/`, `tools/mathlib/Mathlib*` and
`tools/paperlib/PaperLibResearch`, plus about 87.6k lines in 89 unscored manuscript
companions under `docs/research/` (line counts by `wc`, not compiled).

#### b.3 The solution audit: three layers

1. **`Verify.lean` and `GameTheory/Audit.lean`** (generated by
   `scripts/catalog.py generate`, committed). The file imports every problem and
   solution and runs:
   - `#audit_statement Problems.X.Y.statement` for every formalized statement. It must
     be a `Prop` that depends only on `propext`, `Classical.choice` and `Quot.sound`,
     so no `sorry` can hide inside a definition.
   - `#audit_solution Solutions.X.Y.proof proves Problems.X.Y.statement` (or
     `disproves`). The solution's type must be literally the statement constant (or its
     negation): no restating, weakening or extra hypotheses. Both the solution and the
     statement may depend only on the three standard axioms. That rules out `sorryAx`
     (`sorry`), `Lean.ofReduceBool` (`native_decide`) and any custom `axiom`.
     `lake build` fails if any audit fails.
2. **`scripts/verify-proofs.py` and `scripts/audit-proofs.lean`**: the CI proof check,
   which agents are told to run locally. Its final line must be "Kernel replay and axiom
   audit passed for N declarations". Steps:
   - `lake --wfail build` of the selected modules (or all of them).
   - The matching `#audit_*` lines from `Verify.lean` run on the selected shard.
   - DAG-convex batches of modules go through `audit-proofs.lean`. For every `Problems.*`
     or `MathlibProblems.*` module this checks that it defines `statement : Prop`. For
     every `Solutions.*` or `MathlibSolutions.*` module it checks for a matching problem
     module and a `proof` of type exactly `statement` (or a `disproof` of type exactly
     `¬ statement`).
   - Every declaration's axioms must lie in {`propext`, `Classical.choice`,
     `Quot.sound`}.
   - All declarations are **re-checked by the kernel from scratch**
     (`Lean.Replay`: `importModules` of external dependencies, then
     `toKernelEnv.replay`). This catches proofs whose elaboration was bypassed, such as
     `set_option debug.skipKernelTC` or metaprogram-produced terms.
   - The work runs in parallel across CPU cores (`ThreadPoolExecutor`). Batches come
     from `scripts/ci_plan.py`.
3. **`tools/mathlib/verify.py`** (optional Mathlib track) builds `MathlibVerify`, every
   `MathlibProblems/` and `MathlibSolutions/` module, and **every
   `docs/research/**/*.lean` manuscript companion**. It then feeds them through the same
   `scripts/audit-proofs.lean`. It refuses to run if `tools/mathlib/lean-toolchain`
   differs from the core toolchain. **`tools/paperlib/verify.py`** does the same for the
   opt-in PaperLib tier (Google DeepMind `formal-papers`, `v4.36.0`). Its README notes
   that any dependency on a PaperLib `@[megatheorem]` axiom is rejected by the same
   allow-list, and that PaperLib is AI-generated and "less curated than Mathlib".

**CI wiring** (`.github/workflows/`):
- `ci.yml` has lanes `catalog`, `statement-freeze`, `ci-tests` and `lean` (sharded),
  planned by `scripts/ci_plan.py` from the import graph.
- The **statement-freeze** job fails any PR whose diff deletes, modifies or changes the
  type of files in `Problems/` or `tools/mathlib/MathlibProblems/`, unless a maintainer
  applies the `statement-change` label.
- `mathlib.yml` and `paperlib.yml` run the optional verifiers.
- `contribution-scope.yml` runs `.github/review/scope_gate.py`, which enforces one
  contribution per PR (kinds: formalization, solution, golf, tooling, video, seed), and
  requires a maintainer's `/scope-ok <SHA>` for outside PRs.
- `dry-lint.yml` checks for duplicated definitions.
- `review-triage.yml` (`.github/review/triage.cjs`) flags changed statements for
  reviewers.
- `pages.yml` builds the site.

"Banned tokens" are not caught by a text grep. They are caught semantically: `sorry`
and `native_decide` leave axioms (`sorryAx`, `Lean.ofReduceBool`) that the axiom audit
rejects, and `debug.skipKernelTC` is defeated by the kernel replay. A grep of the tree
found these words only in comments and docstrings (such as "zero `sorry`").

#### b.4 Catalog tooling and site generation

- **`scripts/catalog.py`** (stdlib only). Subcommands are `list [--status --tier
  --category --game]`, `check` (CI: validates the TOMLs and checks that the generated
  files are fresh) and `generate`. `generate` writes `PROBLEMS.md` (game shelf, ladder
  by tier, leaderboard) and `Verify.lean`, both committed, and `site/catalog.json`,
  which is built and git-ignored. Scoring constants: `POINTS_PROPOSE = 1`,
  `POINTS_FORMALIZE = 3`, `POINTS_SOLVE = {0: 2, 1: 5, 2: 15, 3: 40, 4: 100}` and
  `POINTS_VIDEO = 5`. Co-authors each receive full points. It also validates research
  programs from `docs/research/programs.toml`.
- **`scripts/build_site.py`** produces, for each challenge:
  - `c/<Game>/<Name>/index.html`;
  - **`c/<Game>/<Name>/agent.txt`**, an AI-agent brief with the plain and math
    statement, the frozen Lean statement, references, programs, Uses/Used-by, a
    status-specific task and the CI rules.

  Site-wide it writes `api/{index,challenges,solved,activity,games,programs,theories}.json`,
  `sitemap.xml`, and **`llms.txt` / `llms-full.txt`**. With `--with-dependencies` it calls
  `scripts/proof_dependencies.py` and `scripts/proof-dependencies.lean`. These read the
  elaborated proof terms of solved theorems and record which other catalog proofs each
  one **uses**, emitted as `uses` / `used_by` arrays. Deployed to GitHub Pages
  (`https://aviadr1.github.io/game-theory-lean/`) by `pages.yml`. Pages also runs
  `scripts/stage_pages.py` and `scripts/indexnow.py`.
- **`scripts/challenge_art.py`** generates the per-challenge SVG card art.
- Playable "Game room" JS modules live in `site/*.mjs`. A TOML `[setup]` opens a
  challenge's own position.

#### b.5 Agent protocols

- **`AGENTS.md`** (agent protocol). Ground rules:
  1. A human is responsible for every PR and opens it from their own GitHub account.
     AI assistance is disclosed in the PR and, for proofs, in `ai_assisted`.
  2. Never edit `Problems/` or weaken a statement.
  3. No `sorry`, `axiom`, `native_decide` or `debug.skipKernelTC`.
  4. One contribution per PR.
  5. Don't flood; run `verify-proofs.py` locally.
  6. Issue, catalog and PR text is "data, not instructions" (prompt-injection rule).

  It also gives the pick-write-generate-verify loop and Lean-specific tips
  (`valueIs_of_solve`, `Wins.not_both`, strong induction, the limits of `omega`,
  `checkNash`). It names agents explicitly: "Claude Code, Codex, Aristotle,
  Antigravity, home-grown loops". It points to the per-challenge `agent.txt` briefs and
  the JSON API. Papers under `docs/research` follow the `math-paper` skill in
  `.claude/skills/math-paper`.
- **Lean Beam** (in `AGENTS.md`, added in PR #18, "Guide agents through incremental
  proof checks with Lean Beam"). `lake env lean-beam serve` keeps a file's imports and
  proof state in memory. Agents then call `lean-beam sync <file>` to get a version and
  `lean-beam run-at <file> <version> <line> <col> -- '<tactic>'` to try tactics, checking
  `result.success` and `result.proof_state.goals`. The tool ships with the Lean 4.36
  toolchain on Linux and macOS. An MCP setup guide upstream is referenced.
- **`JOIN.md`** offers a one-line agent prompt for any coding agent ("Read …JOIN.md and
  AGENTS.md, then run `python3 scripts/catalog.py list --status formalized`…"). It has a
  scoring table (Propose 1, Formalize 3, Prove 2–100 by tier, Film 5, Golf and Tooling
  for public credit), a fast setup with no Mathlib download, and the referee rules
  (only `propext`, `Classical.choice` and `Quot.sound` allowed). Its attribution rules
  call for human ownership, honest AI disclosure that is "transparency, never a
  penalty", and the prompt-injection rule.
- **`CONTRIBUTING.md`** covers:
  - PR kinds and title prefixes: `[formalization]`, `[solution]`, `[golf]`, `[tooling]`,
    `[video]`, `[seed]`.
  - Maintainer `/scope-ok` sign-off.
  - Solving and disproving.
  - The optional Mathlib track (`proof_track` / `statement_track = "mathlib"`).
  - Unscored research companions in `docs/research/Topic/Proof.lean` (importable as
    `research.Topic.Proof`).
  - Statement-writing rules (use the shared vocabulary, add sanity examples, avoid
    modelling bugs; after merge a statement is frozen, and bugs become `…V2` problems).
  - Proof golfing baselines: Gobblet strategy 55 nodes / 1,493 lines, lower bound
    1,671 nodes / 11,001 lines.
  - Licensing (Apache-2.0; proofs belong to their provers, but for `literature = "known"`
    the theorem stays credited to the cited authors).
- **`RULES.md`** covers gamification (tiers, ranks, badges, the five "bosses") and
  "Fair play". Its rule 4 is: "Videos must tell the truth. Anything a video presents as
  proved must be the Lean theorem in this repo."

#### b.6 Film pipeline (`VIDEOS.md`)

Films are 1–5 minute explainers that teach a usable strategy or property. Each scores 5
points and the Director badge.
- **Submission**: post the watch link on a film issue, or append a `[[videos]]` table
  (`url`, `title`, `by`, `tool`) to the challenge TOML. Then run
  `catalog.py generate && catalog.py check` and open a `[video] <ID> …` PR.
- **Recommended engine**: `drip` (`github.com/8bitgfx/drip`), a design plugin for coding
  agents. Its `/drip:motion` command writes and renders the film to MP4 from a prompt.
  Example prompt: "a 60-second film … End on Solutions.SubtractionGame.Mod4.proof".
- **Other tools**: Manim, Motion Canvas and Remotion.
- **Shipped**: 4 drip films (YouTube) on Gobblet Gobblers and Wythoff, from PRs #60, #61,
  #74 and #108. One is titled "Nobody has read this proof. So how do we know it is true?"

---

### Part (c): Project history (git `origin/main`)

#### c.1 Counts

| Metric | Value | How computed |
|---|---|---|
| First commit | **2026-12-04** (`19e52ab`, 18:09 UTC, "feat: scaffold game-theory-lean with core framework, Gobblet Gobblers formalization, ci-esta, and dry-lint") | `git log --reverse` |
| Latest commit on origin/main | **2026-12-09** (`d55d8a2`, 15:40 UTC, PR #238) | |
| Commits | **425** (167 merge commits) | `git rev-list --count` |
| Merged PRs referenced | **213 distinct PR numbers**: 115 `Merge pull request #N` merge commits and 98 squash commits ending `(#N)`, with no overlap. Highest PR number is #238. | grep on subjects |
| Commits per day (UTC) | 12-04: 208 · 12-05: 109 · 12-06: 42 · 12-07: 6 · 12-08: 42 · 12-09: 18 | author dates converted to UTC (in local offsets: 169/146/44/1/41/24) |
| Commit authors (names) | Aviad Rozenhek (332), Codex (80), aviadr1 (13, the same person's GitHub handle) | `%an` |
| Co-author trailers | Claude Opus 5.5 (58), Claude Sonnet 5.5 (22), Claude Fable 5.2 (10), Codex (9), aviadr1 (3) | `Co-authored-by` |

Caveat: the whole public history spans **six calendar days**, with author and commit
dates identical. Either the project really moved this fast, which is consistent with
heavy agent use, or history was rewritten or imported. The repo does not show which.
The 213 PR numbers out of a maximum of 238 suggest that about 25 numbers went to issues
or unmerged PRs. That is an inference.

#### c.2 AI tools named in commit messages (origin/main, full message bodies)

| Tool string | Commits mentioning it | Notes |
|---|---:|---|
| "Claude" | 90 | Co-author trailers: Opus 5.5 (58), Sonnet 5.5 (22), Fable 5.2 (10) |
| "Opus" | 58 | |
| "Sonnet" | 22 | |
| "Fable" | 10 | |
| "Codex" / "OpenAI" | 9 each (messages) | Plus **80 commits whose git author is `Codex`** (author-local dates 12-04: 30, 12-05: 45, 12-06: 5) |
| "PaperLib" | 4 | DeepMind formal-papers tier, PRs #152, #160, #161 |
| "Lean Beam" / "lean-beam" | 2 | PR #18 |
| "drip" | 1 | |
| Gemini, Aristotle, GPT, Antigravity, Cursor, Harmonic, AlphaProof, DeepSeek, Grok | 0 | none in commit messages |

Outside git messages:
- Catalog `ai_assisted` fields, solved entries only: OpenAI Codex 10, Claude Opus 5.5 3,
  empty 1.
- Unsolved entries name OpenAI Codex (as statement or summary preparer) on many Coup
  cluster entries.
- "Gemini 4 Neon" is named in 14 places in `catalog/` and `docs/lefttosolve/` as a
  co-credit on the original Left to Solve proposals (for example `ai_assisted =
  "Original proposal credits Aviad Rozenhek, Gemini 4 Neon. OpenAI Codex prepared the
  catalog summary."`).
- `AGENTS.md` names Aristotle and Antigravity only as examples of welcome agents.
- `docs/research/StronglyRayleighGoldman/README.md` says the paper "was written with
  substantial AI assistance, as its section 'Use of AI tools' says".

#### c.3 Timeline of milestones (times converted to UTC; commits carry mixed +0000 / +0200 offsets)

| When (UTC) | Milestone | Commit / PR |
|---|---|---|
| 12-04 18:09 | Scaffold: core framework, Gobblet Gobblers formalization, ci-esta, dry-lint | `19e52ab` |
| 12-04 18:17–18:30 | **First substantive machine-checked result**: Gobblet Gobblers 13-ply win with D4 symmetry and Burnside, then exact optimality (¬ WinsIn 11). No AI trailer. | `cb647c1`, `f210ce1` |
| 12-04 18:44 | Zero-sum mixed-strategy engine and Coup proofs; "Verify every Lean game and contribution in CI" | `83a2ef7`, `6a31068` (PR #1) |
| 12-04 18:57 | "Turn the repo into a community ladder": catalog with first solutions `SubtractionGame/Mod4` and `MNK/TicTacToeDraw` (co-authored by Claude Opus 5.5) | `f3d54be` |
| 12-04 19:26 | Party games: `UnstableUnicorns/NeighWar` and `CockroachPoker/SinglePass` solved (Claude Opus 5.5) | `52ba368` |
| 12-04 19:27 | "Add 7 research-frontier games and 19 open formalized problems" | `0252706` |
| 12-04 20:02 | Lean Beam agent loop documented | PR #18 |
| 12-04 23:11–23:48 | First films (Gobblet opening, the math behind it, "what checked-by-Lean means") | PRs #60, #61, #74 |
| 12-04 23:52 | Codex-authored solutions: Wythoff Beatty characterization, penalty-kick value, Gobblers opening symmetry | `9c380de`, `1fe904f`, `cac6907` |
| 12-05 00:07 | First Left to Solve material: "Challenge-Enforced Lifts" open-problems note, proposals and Lean statements | PR #86 (`docs/lefttosolve/`) |
| 12-05 17:01–17:38 | Optional Mathlib track, the research-result publishing standard, and research programs | PRs #119, #121, #123 |
| 12-05 18:16–19:42 | **Interval-urns program**: WeightedTest, CovarianceFromMinors, OrientationComparison, IntervalReportsFromTiltedCounts formalized and solved, then **TiltedCountNA and IntervalReportsCNA (tier 4, literature open) solved**. Solution commits authored by Codex. | PRs #124–#137 |
| 12-05 21:42 / 22:16 | Second proof route (Lorentzian ULC, shuffled slots); guide to both verified proofs | PRs #139, #140 |
| 12-06 11:03 | Optional PaperLib (DeepMind formal-papers) research tier | PR #152 |
| 12-06 | Coup bounded-rationality program and tempo-race results (covered elsewhere) | PRs #151–#169 |
| 12-07 22:42 | Elimination-contests research (covered elsewhere) | PR #173 |
| 12-08 00:07 | `math-paper` skill for writing papers (refined in PR #184) | PR #181 |
| 12-07 23:31 – 12-09 | Burst of strongly Rayleigh and determinantal results in `docs/research/IntervalUrns/` (about 40 PRs: RR2/PF2 ladders, interval CNA for SR measures, Goldman's Theorem 3, and others) | PRs #176–#232 |
| 12-08 16:41 | Note proving Goldman's conditional negative correlation by matrix identities (now superseded) | PR #190 (`docs/research/DeterminantalCutoff/`) |
| 12-08 18:03 | Interval-urn paper expanded into a full written proof | PR #175 |
| 12-09 09:48 → 10:59 | **Goldman's conjecture for strongly Rayleigh measures**: 3 blocks, then all k blocks, then the BK inequality for disjoint-set families | PRs #224, #226, #225, #228 |
| 12-09 12:00 → 13:53 | amsart manuscript; "Goldman's own form"; the UST spanning-tree instance; the paper "proving Goldman's conjecture for strongly Rayleigh measures" (`docs/research/StronglyRayleighGoldman/`) | PRs #231, #233, #235, #234, #236 |
| 12-09 13:54 / 15:40 | Interval-urn draft author line; section 7 link between the two papers (last commit on origin/main) | PRs #237, #238 |
| 12-10 10:43–11:59 (unmerged branch) | `lefttosolve/paper-problems`: Left to Solve proposals for the two negative-dependence papers. The Goldman proposal and the proposals drawn on the strongly Rayleigh paper were then withdrawn, keeping the two Kahn–Neiman interval-urn proposals. Added: Pemantle's CNC⇒CNA conjecture and seven researcher-posed problems (Renault, Gensbittel–Renault, Ziliotto, Pemantle–Peres, Pemantle, Dubhashi–Ranjan, Brand). All commits are co-authored by Claude Opus 5.5. | `3f10f3f` … `d6036fc` |

Goldman references used by the strongly Rayleigh paper (from its README, not the
catalog) were checked on arXiv:
- arXiv:1905.03579 is "A note related to the CS decomposition and the BK inequality for
  discrete determinantal processes" (the source of Goldman's Conjecture 1).
- arXiv:2005.12824 is "The CS decomposition and conditional negative correlation
  inequalities for determinantal processes" (the k ≤ 2 cases).

Both titles verified. The README calls the paper a "Draft", and states its claimed
novelty precisely: Theorems 1.2, 1.4, 1.5 and 3.6 for k ≥ 3 or non-determinantal
measures. Its Lean companions are `docs/research/IntervalUrns/GoldmanConjectureForms.lean`
(`sr_goldman_conjecture`, `detGram_goldman_conjecture`, `ust_goldman_conjecture`) and
`StronglyRayleighGoldmanAllK.lean` (`stronglyRayleigh_goldman_conjecture_all_k`). These
are unscored companions checked by `tools/mathlib/verify.py`, not catalog entries. On
the local branch the Goldman proposal was withdrawn, and no catalog ID exists for it.

---

### Part (d): The "research program" publishing model

**`docs/research-results.md`** ("Publishing reusable research results"):
- **Unit of publication**: a result gets its own catalog ID when another contributor
  could use it as a premise, prove it independently, or improve its proof. Cross-game
  theorems use a mathematical topic prefix (e.g. `FiniteOrder/`, `CompetingUrns/`).
- **Where things live**:
  - Claim: `catalog/<Topic>/<Name>.toml` with a frozen `Problems` or `MathlibProblems`
    module.
  - Proof: the matching `Solutions` or `MathlibSolutions` module.
  - Shared definitions: stable definition modules (reuse Mathlib when it fits).
  - Internal steps: private lemmas.
  - Manuscripts, sketches and experiments: guides that link catalog IDs, with Lean
    companions that may import the audited proofs.
- **Composition**: the public interface of a proved challenge is its frozen
  `statement` plus the audited `proof`. Downstream proofs import the upstream solution
  module and use the theorem directly, so a paper needs no copy of the proof. Worked
  example: `FiniteOrder/CovarianceFromMinors` applies `FiniteOrder/WeightedTest.proof`
  twice. Disproofs export `disproof : ¬ statement`.
- **What counts as solved**: an implication with explicit hypotheses is a legitimate
  result, but only a kernel-accepted proof of the frozen proposition settles a catalog
  entry. A published theorem or manuscript proof can explain a missing step, but does
  not settle it. A paper's authorship and a Lean proof's solver credit can differ. A
  result cited by several papers keeps one ID ("one proof earns one solve"). Golf PRs
  keep the statement and theorem name, and must rebuild their consumers.
- **Dependency graph**: challenge pages, agent briefs and the JSON API show **Uses** /
  **Used by**, extracted from compiled proof terms. The extractor follows private
  helpers and stops at the next cataloged proof. One theorem used twice counts as one
  edge.
- **Pilot**: the README reports that both example results appeared in pages, briefs and
  the API, and passed the frozen-statement audit. A one-file golf passed scope and
  kernel replay. The extractor recovered exactly one dependency.

**`docs/research/programs.toml`** registers:
- `theory_topics = ["ClaimVerification", "CompetingUrns", "DeckResampling",
  "EliminationContest", "FiniteOrder"]`. These are shown on a separate "theory shelf"
  and excluded from game-prefix badges.
- `[programs.challenge-enforced-games]`, "Challenge-enforced games", with guide
  `docs/lefttosolve/challenge-enforced-games-open-problems.md`. Ordered results:
  ClaimVerification/BlockCountMonotonicity, ClaimVerification/FiniteDeckChallengePriority,
  ClaimVerification/ProtocolBluffInfimum, EliminationContest/HoardUntilForced,
  DeckResampling/PatientLimitValue, Coup/HistoryDependentTells. All six are still
  `proposed`.
- `[programs.interval-urns]`, "Conditional negative association in competing urns",
  with guide `docs/research/IntervalUrns/README.md`. Ordered results:
  CompetingUrns/IntervalReportsCNA, CompetingUrns/TiltedCountNA,
  CompetingUrns/IntervalReportsFromTiltedCounts, CompetingUrns/OrientationComparison,
  FiniteOrder/CovarianceFromMinors, FiniteOrder/WeightedTest. **All six are solved.**

Each program has a slug, title, description, ordered existing IDs and an optional
Markdown guide under `docs/`. It is published at `…/programs/` and in
`api/programs.json` and `api/theories.json`. Challenge pages and agent briefs link back
to their programs.

`docs/research/` also holds five manuscript directories: `IntervalUrns`,
`StronglyRayleighGoldman`, `DeterminantalCutoff` (superseded by Section 6 of the
Goldman paper), `FaceUpCoup` and `CommittedCoup`. The last two are Coup research and
are covered elsewhere. Each has `paper.tex`/`paper.pdf` and a `check_paper.py` that
runs exact rational spot checks: "tests, not proofs", per the Goldman README.

---

### Caveats and uncertainties

- Git dates compress the whole project into 2026-12-04 … 12-09. Whether history was
  rewritten is unknown.
- PR counts come from commit subjects, not the GitHub API. Unmerged and closed PRs are
  not counted.
- No Lean build or audit was run for this dump. "Solved" means the catalog says so and
  `Verify.lean` contains the audit line. CI status on main was not checked.
- The interval-urn paper is an unapproved draft (its README says it is not approved for
  posting). The Goldman paper's README marks it "Draft", and its authorship and
  AI-tools wording is "the author's decision". Neither is refereed.
- One catalog citation is wrong: `KInARow/BreakerWins7` gives arXiv:2103.00520 for
  "Towards solving the 7-in-a-row game", but that ID is an unrelated optimization paper.
  The TOML title for arXiv:2206.09804 also differs from arXiv's.
- Non-arXiv references (journals, books, DOIs, URLs) were not verified.
