# Repository Applications and Auxiliary Lemmas from `IntervalUrns`

This note accompanies [CrossRepoTheorems.lean](CrossRepoTheorems.lean), which applies our Lean-verified results on `IntervalUrns` ([IntervalTheorem.lean](IntervalTheorem.lean), [SlotProof.lean](SlotProof.lean), [Extensions.lean](Extensions.lean)) to two internal research programs in this repository — **`CommittedCoup`** and **`EliminationContest`** — together with auxiliary examples on Lorentzian polynomials and adjacent-count urn influences. All Lean theorems pass full kernel replay via `python3 tools/mathlib/verify.py` (zero `sorry`, standard axioms).

## Summary of Machine-Checked Results ([CrossRepoTheorems.lean](CrossRepoTheorems.lean))

| Pillar | Repo Target | Lean Theorem | What Is Proved |
| --- | --- | --- | --- |
| **I** | `CommittedCoup` internal Conjecture 3A.2 (`ProgramProgress.md` #2) | `sequential_auditing_dominates_simultaneous` | Sequential public auditing weakly increases fraud survival over simultaneous auditing for any $n$ observers, heterogeneous challenge thresholds $\theta_k$, tell likelihoods $(\ell_F, \ell_T)$, and any `Ordered`-tilted competing-urn law. |
| **I** | Sequential truncation specialization | `sequential_truncation_monotone` | Specializes `exact_count_regression_antitone` to $\mathbb{E}[f(B) \mid \forall j \in S, B_j \le \tau_j,\; B_q = c]$ weakly decreasing in $c$ for `Ordered`-tilted competing urns. |
| **I** | `CommittedCoup/ScarcityAudit.lean` | `scarcity_audit_from_interval_urns` | Recovers sub-multiplicativity of joint non-detection from `lower_orthant_le` in [Extensions.lean](Extensions.lean). |
| **I** | Sharpness of `Ordered` (`CommittedCoup/public_pass_dependence.py`) | `sequential_auditing_exchangeable_counterexample` | Certifies the exchangeable `w = (1, 0, 6, 3)` reversal (sequential survival $0 < 2/3$ simultaneous survival) when `Ordered` fails via an internal zero. |
| **II** | `EliminationContest` × `CommittedCoup` | `tighter_pass_threshold_raises_downstream_truth_posterior`, `elimination_cutoff_monotone` | Lowering Observer 1's pass threshold ($\tau_1 \le \tau_1'$) monotonically raises downstream Observer 2's truth posterior at every private count $c$ via `mlr_tilt_regression_antitone`. |
| **III** | Lorentzian degree-2 vs. degree-3 remark | `lorentzian_deg2_cross_minor`, `lorentzian_deg2_cna`, `lorentzian_deg3_positive_cov_counterexample` | Certifies that 3-variable homogeneous degree-2 Lorentzian polynomials satisfy $\mathrm{RR}_2$ and 3-urn interval-report CNA, whereas at degree 3 the explicit 5-variable multi-affine Lorentzian polynomial $\tilde{P}$ has $\mathrm{Cov}(X, Y) = +3/361 > 0$ (meeting the Brändén–Huh negative-correlation bound $2(1 - 1/d)$ at $d = 3$). |
| **IV** | `CommittedCoup` finite-$\lambda$ Ambassador example | `finite_lambda_ambassador_counterexample` | Numeric counterexample on $h = (2,2,4), m = 5, r = 2$ with `Ordered` prior $D_2 \ge 3$ showing $\lambda = 200$ yields $\mathrm{Cov}(D_0, D_2) > 0$. |
| **V** | Adjacent-count urn $\ell_1$-influence & Gershgorin bound | `urn_influence_nonpos`, `urn_l1_influence_eq_one`, `spectral_independence_of_l1_influence_le_one` | Specializes `exact_count_regression_antitone` to show $\Psi(u, k; v) = \mathbb{E}[B_v \mid B_u = k+1] - \mathbb{E}[B_v \mid B_u = k] \le 0$; conservation $\sum_v B_v = m$ gives $\sum_{v \ne u} |\Psi(u, k; v)| = 1$, and a generic Gershgorin lemma bounds real eigenvalues of any matrix with row $\ell_1$-sum $\le 1$ by $[-1, 1]$. |

---

## 1. Sequential Public Auditing in `CommittedCoup` (Internal Conjecture 3A.2)

In `CommittedCoup`, a claimant asserts possession of a scarce card ($B_0 \ge 1$ vs. bluff $B_0 = 0$), and observers $1, \dots, n$ hold private counts $B_1, \dots, B_n$ drawn from an `Ordered`-tilted competing-urn law. Because each observer's pass event is a downward interval $B_k \le \tau_k$ (by `exact_count_regression_antitone`) and downward intervals preserve `Ordered` tilts (`wTrunc_ordered`), conditioning on any prefix $\{B_1 \le \tau_1, \dots, B_{k-1} \le \tau_{k-1}\}$ stays inside the scope of `TiltedCountNA`. Applying `tiltedCount_posCov_monotone_antitone` at fixed $B_k = c$ yields `public_pass_raises_truth_posterior`, and induction on $k = 1, \dots, n$ proves `sequential_auditing_dominates_simultaneous`.

The exchangeable counterexample `w = (1, 0, 6, 3)` (`sequential_auditing_exchangeable_counterexample`) shows that the `Ordered` (interval-support log-concavity) hypothesis cannot be dropped.

---

## 2. Strategic Spillover (`EliminationContest` × `CommittedCoup`)

In [docs/elimination-contests.md](../../elimination-contests.md), the attainable bluff cutoff $\frac{r(r-1)}{n + r(r-1)}$ is monotone in $r$ (`elimination_cutoff_monotone`). In a sequential auditing line, lowering Observer 1's pass threshold from $\tau_1'$ to $\tau_1 \le \tau_1'$ applies an anti-monotone likelihood-ratio tilt $\mathbf{1}_{x \le \tau_1} \preceq_{\mathrm{lr}} \mathbf{1}_{x \le \tau_1'}$, so `mlr_tilt_regression_antitone` at fixed $B_2 = c$ yields `tighter_pass_threshold_raises_downstream_truth_posterior`.

---

## 3. Lorentzian Degree-2 vs. Degree-3 Boundary

By Brändén–Huh (2020), homogeneous Lorentzian polynomials of degree $d$ satisfy pairwise negative correlation only up to the factor $2(1 - 1/d)$ (which equals $1$ at $d = 2$ and $4/3$ at $d = 3$). `CrossRepoTheorems.lean` formalizes both sides of this boundary in the 3-urn setting:
- **Degree 2 (`lorentzian_deg2_cross_minor`, `lorentzian_deg2_cna`):** For every 3-variable homogeneous degree-2 Lorentzian polynomial $Q(x, y, w) = a x^2 + b y^2 + c w^2 + d xy + e xw + f yw$, the Hessian determinant identity $\frac{1}{2}\det(H) = d(ef - cd) - a(f^2 - 4bc) - b e^2 \ge 0$ forces $c d \le e f$, yielding 3-urn interval-report CNA.
- **Degree 3 (`lorentzian_deg3_positive_cov_counterexample`):** At $d = 3$, the explicit polynomial $P(x, y, w) = w^3 + 3(x+y)w^2 + 12 x y w$ (and its 5-variable multi-affine polarization $\tilde{P}$) meets the Brändén–Huh bound tightly ($12 \cdot 1 = \frac{4}{3} \cdot 3 \cdot 3$) and has positive covariance $\mathrm{Cov}(X, Y) = +3/361 > 0$.

This illustrates why Lorentzianity of the generating polynomial alone does not imply negative association, and why the orientation inequality is needed in [SlotProof.lean](SlotProof.lean).

---

## 4. Adjacent-Count Urn $\ell_1$-Influence and Gershgorin Bound

From `exact_count_regression_antitone`, every off-diagonal adjacent-count urn influence $\Psi(u, k; v) = \mathbb{E}[B_v \mid B_u = k+1] - \mathbb{E}[B_v \mid B_u = k]$ is nonpositive (`urn_influence_nonpos`). Because $\sum_v B_v = m$ is constant, the off-diagonal terms sum to $-1$, giving `urn_l1_influence_eq_one`:
$$\sum_{v \ne u} \bigl|\mathbb{E}[B_v \mid B_u = k+1] - \mathbb{E}[B_v \mid B_u = k]\bigr| = 1.$$
`spectral_independence_of_l1_influence_le_one` records the standard Gershgorin bound that any real matrix with row $\ell_1$-norm $\le 1$ has all real eigenvalues in $[-1, 1]$. Note that this does **not** establish spectral independence in the standard sense of Anari–Liu–Oveis Gharan (which is defined via pinnings of binary coordinates at all links rather than adjacent-count differences of a single urn).
