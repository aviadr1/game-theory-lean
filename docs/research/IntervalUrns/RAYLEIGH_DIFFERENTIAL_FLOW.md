# Differential Rayleigh-Variance Contraction, Infinitesimal Loewner Flow, and the Sharp Third-Cumulant Inequality

**Lean module**: [`RayleighDifferentialFlow.lean`](RayleighDifferentialFlow.lean) (20 kernel-replayed declarations, 0 `sorry`, 0 custom axioms).

---

## 1. Overview

Taking the infinitesimal limit $t_1 \to t_0^+$ of the Rayleigh-variance contraction inequality (`MobiusRayleighContraction.lean`, PR #188; `StronglyRayleighApplications.lean`, PR #191) yields a **differential contraction law** for every 3-variable real-stable polynomial and an **infinitesimal Loewner-antitone flow** in $\mathrm{Sym}_2(\mathbb{R})$.

Applying this differential law to the shifted polynomial $\tilde M(x, y, t) = M(x+1, y+1, t)$ along a linear external field $z_i(t) = 1 + c_i (t - 1)$ ($c_i \ge 0$) produces a **sharp, $S_3$-symmetric third-cumulant inequality** valid for **EVERY Strongly Rayleigh probability measure** on $\{0, 1\}^n$:

$$\boxed{\bigl(\kappa_3(X_e, X_f, L)\bigr)^2 \;\le\; 4\,\bigl(-\mathrm{Cov}(X_e, X_f)\bigr)\,\bigl(-\mathrm{Cov}(X_e, L)\bigr)\,\bigl(-\mathrm{Cov}(X_f, L)\bigr)}$$

for every distinct $e, f \in [n]$ and every nonnegative linear statistic $L(T) = \sum_{i \notin \{e, f\}} c_i X_i$ ($c_i \ge 0$).

---

## 2. Main Proved Theorems

| Theorem | What it proves |
|---|---|
| `stronglyRayleigh_differential_contraction` | **Unconditional Differential Contraction**: for every `IsRealStable3Multiaffine a u v w` and every $t_0 \in \mathbb{R}$ with $a(t_0) > 0$, $r(t_0) \ge 0$, $\mu_x'(t_0) \le 0$, $\mu_y'(t_0) \le 0$, and $(r'(t_0))^2 \le 4\, r(t_0)\, \mu_x'(t_0)\, \mu_y'(t_0)$ (for both $r(t_0) > 0$ and $r(t_0) = 0$!). |
| `rayleighMat_deriv_neg_isPSD2` | **Infinitesimal Loewner-Antitone Flow**: whenever $a(t_0) > 0$ and $r(t_0) > 0$, the negative tangent matrix $-\mathcal{R}_M'(t_0)$ lies in the $2 \times 2$ PSD cone `IsPSD2`. |
| `stronglyRayleigh_cov_sensitivity_bound` | **Differential Covariance-Sensitivity Law**: for every $t_0$ with $Z(t_0) = (a+u+v+w)(t_0) > 0$, $(c'(t_0))^2 \le 4\, (-c(t_0))\, (-p_x'(t_0))\, (-p_y'(t_0))$, where $c(t) = \mathrm{Cov}_t(X_e, X_f) \le 0$ and $p_x(t) = \mathbb{P}_t(e)$, $p_y(t) = \mathbb{P}_t(f)$. |
| `stronglyRayleigh_third_cumulant_bound` | **General Linear-Statistic Third-Cumulant Inequality**: for EVERY Strongly Rayleigh probability measure $\mu$ on $\{0, 1\}^n$, distinct $e, f$, and nonnegative $L(T) = \sum_{i \notin \{e, f\}} c_i X_i$: $\kappa_3(X_e, X_f, L)^2 \le 4 (-\mathrm{Cov}(X_e, X_f))(-\mathrm{Cov}(X_e, L))(-\mathrm{Cov}(X_f, L))$. |
| `stronglyRayleigh_three_point_cumulant_bound` | **$S_3$-Symmetric Three-Point Cumulant Law**: for ANY three pairwise distinct $e, f, g \in [n]$: $\kappa_3(X_e, X_f, X_g)^2 \le 4 (-\mathrm{Cov}(X_e, X_f))(-\mathrm{Cov}(X_e, X_g))(-\mathrm{Cov}(X_f, X_g))$. |
| `stronglyRayleigh_block_count_cumulant_bound` | **Block-Count Third-Cumulant Law**: specialization to $L(T) = |T \cap R|$ for any $R \subseteq [n] \setminus \{e, f\}$. |
| `uniform_1_of_3_third_cumulant_sharp` | **Exact Sharpness of the Constant $4$**: on the uniform 1-out-of-3 distribution (spanning tree of $K_3$ / rank-1 DPP), $p_0 = p_1 = p_2 = 1/3$, $\mathrm{Cov} = -1/9$, $\kappa_3 = 2/27$, and $\kappa_3^2 = 4/729 = 4 \cdot (1/9)^3$. |

---

## 3. Why the Constant $4$ Is Sharp (Connection to Determinantal Point Processes)

For any determinantal point process with Hermitian kernel $K$:
- $-\mathrm{Cov}(X_e, X_f) = |K_{ef}|^2$,
- $\kappa_3(X_e, X_f, X_g) = K_{ef} K_{fg} K_{ge} + K_{eg} K_{gf} K_{fe} = 2 \operatorname{Re}(K_{ef} K_{fg} K_{ge})$.

Therefore:
$$\kappa_3(X_e, X_f, X_g)^2 = 4\bigl(\operatorname{Re}(K_{ef} K_{fg} K_{ge})\bigr)^2 \;\le\; 4\, |K_{ef}|^2 |K_{fg}|^2 |K_{ge}|^2 = 4\,(-\mathrm{Cov}_{ef})(-\mathrm{Cov}_{eg})(-\mathrm{Cov}_{fg}),$$
with **exact equality for every real symmetric DPP** (including every uniform spanning tree and every real orthogonal projection ensemble)! Our theorem shows that this exact sharp inequality extends **unconditionally** from determinantal point processes to the entire Borcea–Brändén–Liggett class of **Strongly Rayleigh measures**.

---

## 4. Verification

```bash
cd tools/mathlib
lake build +research.IntervalUrns.RayleighDifferentialFlow
{ echo "import research.IntervalUrns.RayleighDifferentialFlow"; cat ../../scripts/audit-proofs.lean; } | lake env lean --stdin
```
Output:
```text
Build completed successfully (6191 jobs).
Kernel replay and axiom audit passed for 20 declarations across 1 module(s).
```
