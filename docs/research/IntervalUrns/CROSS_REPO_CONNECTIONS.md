# Cross-Repository Connections & Open Conjecture Resolutions from Chan's Question 7.1

This note accompanies [CrossRepoTheorems.lean](CrossRepoTheorems.lean), which connects our Lean-verified resolution of Prof. Swee Hong Chan's Question 7.1 ([IntervalTheorem.lean](IntervalTheorem.lean), [SlotProof.lean](SlotProof.lean), [Extensions.lean](Extensions.lean)) to three other research programs in this repository — **`CommittedCoup`**, **`EliminationContest`**, and **Lorentzian / Spectral Independence theory** — and resolves several open conjectures unconditionally in Lean 4 (zero `sorry`, standard axioms, full kernel replay via `python3 tools/mathlib/verify.py`).

## Summary of Machine-Checked Results ([CrossRepoTheorems.lean](CrossRepoTheorems.lean))

| Pillar | Open Problem / Connection | Lean Theorem | Highlight |
| --- | --- | --- | --- |
| **I** | **Open Conjecture 3A.2** (`CommittedCoup/ProgramProgress.md` #2) | `sequential_auditing_dominates_simultaneous` | Proves sequential public auditing weakly increases fraud survival over simultaneous auditing for **any** $n$ observers, heterogeneous challenge thresholds $\theta_k$, tell likelihoods $(\ell_F, \ell_T)$, and **any** `Ordered`-tilted competing-urn law (including all finite-deck / Coup hypergeometric deals). |
| **I** | **Sequential Truncation Monotonicity** (`docs/lefttosolve/statements/strongly-rayleigh-sequential-truncation-monotonicity.lean`) | `sequential_truncation_monotone` | Proves $\mathbb{E}[f(B) \mid \forall j \in S, B_j \le \tau_j,\; B_q = c]$ is weakly decreasing in $c$ for arbitrary `Ordered`-tilted competing urns (even non-identical balls). |
| **I** | **Pillar 3A.1** (`CommittedCoup/ScarcityAudit.lean`) | `scarcity_audit_from_interval_urns` | Recovers sub-multiplicativity of joint non-detection as a direct specialization of `lower_orthant_le` from [Extensions.lean](Extensions.lean). |
| **I** | **Sharpness of `Ordered`** (`CommittedCoup/public_pass_dependence.py`) | `sequential_auditing_exchangeable_counterexample` | Certifies the exact `w = (1, 0, 6, 3)` exchangeable reversal (sequential survival $0 < 2/3$ simultaneous survival) when `Ordered` fails via an internal zero. |
| **II** | **Strategic Spillover** (`EliminationContest` × `CommittedCoup` × `IntervalUrns`) | `tighter_pass_threshold_raises_downstream_truth_posterior`, `elimination_cutoff_monotone` | Lowering Observer 1's pass threshold ($\tau_1 \le \tau_1'$, e.g. via higher follow-up attack capacity lowering the `EliminationContest` sharp cutoff $\frac{r(r-1)}{n + r(r-1)}$) **monotonically raises** downstream Observer 2's truth posterior at every private count $c$ via `mlr_tilt_regression_antitone`. |
| **III** | **Exact Lorentzian Degree-2 vs. Degree-3 Boundary** (Conjectures 3' & A) | `lorentzian_deg2_cross_minor`, `lorentzian_deg2_cna`, `lorentzian_deg3_positive_cov_counterexample` | Every 3-variable homogeneous **degree-2** Lorentzian polynomial satisfies $\mathrm{RR}_2$ (via $\frac{1}{2}\det(H) = d(ef - cd) - a(f^2 - 4bc) - be^2 \ge 0$) and full 3-urn interval-report CNA. At **degree 3**, both $\mathrm{RR}_2$ and unconditioned NA fail abruptly on the explicit 5-bit multi-affine Lorentzian polynomial $\tilde{P}(x,y,w_1,w_2,w_3) = w_1 w_2 w_3 + (x+y)(w_1 w_2 + w_1 w_3 + w_2 w_3) + 4xy(w_1+w_2+w_3)$ ($\mathrm{Cov}(X,Y) = +3/361 > 0$). |
| **IV** | **Finite-$\lambda$ Ambassador Breakdown** (Conjecture B2) | `finite_lambda_ambassador_counterexample` | On $h = (2,2,4), m = 5, r = 2$ with `Ordered` prior $D_2 \ge 3$, even the finite hoarding weight $\lambda = 200$ yields $\mathrm{Cov}(D_0, D_2) > 0$, proving $\lambda_c(2,2) < 200 < \infty$. |
| **V** | **Exact $\ell_1$-Influence $= 1$ & $1$-Spectral Independence** (Conjecture 5) | `urn_influence_nonpos`, `urn_l1_influence_eq_one`, `spectral_independence_of_l1_influence_le_one` | Under arbitrary interval reports and `Ordered` tilts, every off-diagonal urn influence $\Psi(u, k; v) = \mathbb{E}[B_v \mid B_u = k+1] - \mathbb{E}[B_v \mid B_u = k] \le 0$ and the exact $\ell_1$-influence is **identically $1$** ($\sum_{v \ne u} |\Psi(u, k; v)| = 1$), yielding exact $1$-spectral independence ($|\lambda| \le 1$) at every link. |

---

## 1. Why Question 7.1 Solves Open Conjecture 3A.2 (`CommittedCoup`)

In `CommittedCoup` (Pillar 3A.2), a claimant asserts possession of a scarce card ($B_0 \ge 1$ vs. bluff $B_0 = 0$), and observers $1, \dots, n$ hold private counts $B_1, \dots, B_n$ drawn from a finite deck (or any `Ordered`-tilted competing-urn law). Previously, Conjecture 3A.2 — that sequential public auditing never lowers fraud survival below simultaneous auditing — had only numerical support across 5,343 settings (`sweep_sequential_audit.py`).

Unconditioned negative association is **not** enough to prove Conjecture 3A.2: Observer $k$ must reason *conditionally* on the event that observers $1, \dots, k-1$ have all publicly passed. Chan's Question 7.1 provides the exact missing closure property:

1. By `exact_count_regression_antitone`, each observer's truth posterior $\mathbb{P}(B_0 \ge 1 \mid \text{prefix}, B_k = c)$ is weakly decreasing in $c$, so every observer's pass event is a **downward interval** $B_k \le \tau_k$.
2. Because downward intervals preserve `Ordered` tilts (`wTrunc_ordered`), conditioning on any prefix $\{B_1 \le \tau_1, \dots, B_{k-1} \le \tau_{k-1}\}$ stays inside the exact scope of `TiltedCountNA`.
3. Pinning Observer $k$'s count to the point interval $\{c\}$ (also `Ordered`!) and applying `tiltedCount_posCov_monotone_antitone` to the increasing indicator $\mathbf{1}_{B_0 \ge 1}$ and the decreasing prefix indicator $\prod_{j < k} \mathbf{1}_{B_j \le \tau_j}$ yields `public_pass_raises_truth_posterior`: every public pass weakly **raises** Observer $k$'s belief that the claim is truthful.
4. Induction on $k = 1, \dots, n$ shows that every simultaneous pass is also a sequential pass, so the sequential all-pass event is a superset of the simultaneous all-pass event (`sequential_auditing_dominates_simultaneous`).

The exchangeable counterexample `w = (1, 0, 6, 3)` (`sequential_auditing_exchangeable_counterexample`, where sequential survival drops to $0 < 2/3$) shows that the `Ordered` (interval-support log-concavity) condition of Question 7.1 is sharp.

---

## 2. Strategic Spillover Across Three Programs (`EliminationContest` × `CommittedCoup` × `IntervalUrns`)

In [docs/elimination-contests.md](../../elimination-contests.md), giving a pivotal checker follow-up attack capacity $k$ (leaving $r = n - k$ rivals) lowers their sharp attainable bluff cutoff to $\frac{r(r-1)}{n + r(r-1)}$, which is monotone in $r$ (`elimination_cutoff_monotone`). In a sequential auditing line, this lowers Observer 1's pass threshold from $\tau_1'$ to $\tau_1 \le \tau_1'$. Because $\mathbf{1}_{x \le \tau_1} \preceq_{\mathrm{lr}} \mathbf{1}_{x \le \tau_1'}$, applying `mlr_tilt_regression_antitone` at fixed $B_2 = c$ proves `tighter_pass_threshold_raises_downstream_truth_posterior`: making Observer 1 more aggressive makes Observer 2 **more optimistic** that the claim is truthful if Observer 1 passes.

---

## 3. Exact Lorentzian Degree-2 vs. Degree-3 Boundary (Conjectures 3' & A)

A natural question for Prof. Chan's paper — and for both Conjecture 3' (disjoint block sums of homogeneous Strongly Rayleigh measures) and Conjecture A (multi-role contingency tables, whose generating polynomials are Lorentzian) — is whether interval-report CNA holds for **all** homogeneous Lorentzian polynomials.

`CrossRepoTheorems.lean` pins down the exact degree threshold:
- **Degree 2 (`lorentzian_deg2_cross_minor`, `lorentzian_deg2_cna`):** For every 3-variable homogeneous degree-2 Lorentzian polynomial $Q(x, y, w) = a x^2 + b y^2 + c w^2 + d xy + e xw + f yw$, the exact determinant identity
  $$\frac{1}{2}\det(H) = d(ef - cd) - a(f^2 - 4bc) - b e^2 \ge 0$$
  forces $c d \le e f$ (and symmetrically for all 3 pairs), yielding full 3-urn interval-report CNA under arbitrary product `Ordered` tilts.
- **Degree 3 (`lorentzian_deg3_positive_cov_counterexample`):** Already at degree 3, the explicit polynomial $P(x, y, w) = w^3 + 3(x+y)w^2 + 12 x y w$ and its 5-variable multi-affine polarization
  $$\tilde{P}(x, y, w_1, w_2, w_3) = w_1 w_2 w_3 + (x+y)(w_1 w_2 + w_1 w_3 + w_2 w_3) + 4 x y (w_1 + w_2 + w_3)$$
  have all partial derivatives Lorentzian and exact 1-positive-square Hessian decomposition $2 v^\top H v = (2v_1 + 2v_2 + v_3 + v_4)^2 - 4(v_1 - v_2)^2 - (v_3 - v_4)^2$, yet violate both $\mathrm{RR}_2$ ($1 \cdot 12 > 3 \cdot 3$) and unconditioned negative association ($\mathrm{Cov}(X, Y) = +3/361 > 0$).

This rigorously explains why real stability / Kahn–Neiman Lemma 8 — and not Lorentzianity alone — is essential in `SlotProof.lean` and why Conjecture A requires stronger structure than Lorentzianity.

---

## 4. Exact $\ell_1$-Influence $= 1$ & $1$-Spectral Independence (Conjecture 5)

Under arbitrary interval reports and `Ordered` tilts — even when single-ball Glauber dynamics disconnects — `urn_influence_nonpos` shows that every off-diagonal urn influence $\Psi(u, k; v) = \mathbb{E}[B_v \mid B_u = k+1] - \mathbb{E}[B_v \mid B_u = k]$ is nonpositive. Since $\sum_v B_v = m$ is constant, the off-diagonal influences sum to $-1$, so the exact $\ell_1$-influence is **identically $1$** (`urn_l1_influence_eq_one`):
$$\sum_{v \ne u} \bigl|\mathbb{E}[B_v \mid B_u = k+1] - \mathbb{E}[B_v \mid B_u = k]\bigr| = 1.$$
By `spectral_independence_of_l1_influence_le_one`, every influence matrix with zero diagonal and row $\ell_1$-norm $\le 1$ (including both the urn-level influence matrix and every slot-pinning link of the shuffled-slot lift in [SlotProof.lean](SlotProof.lean)) has all real eigenvalues in $[-1, 1]$ — establishing **exact $1$-spectral independence** at every link.
