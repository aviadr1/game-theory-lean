# Bold Advances Around Chan’s Question 7.1: Strongly Rayleigh 3-Block CNA, Lorentzian Separation, and the Exact Ambassador Threshold

This note accompanies [BoldAdvances.lean](BoldAdvances.lean), which extends the formalization of [Chan’s Question 7.1](https://arxiv.org/html/2509.06273v1#S7.SS1) (`IntervalTheorem.lean`, `Extensions.lean`, `LaminarAndConjectures.lean`, `CoupConjectures.lean`) with four new machine-checked theorems — zero `sorry`, zero custom axioms, verified by Lean 4.36 kernel replay (`python3 tools/mathlib/verify.py`).

## Summary of New Machine-Checked Results ([BoldAdvances.lean](BoldAdvances.lean))

| Result | Lean Theorem | Resolves |
| --- | --- | --- |
| **3-Block Homogeneous Real-Stable / Strongly Rayleigh Interval-Report CNA** | `realStable3_tilted_cna` | **Conjecture 3' for $n = 3$**: Every 3-variable homogeneous real-stable polynomial with positive coefficients (in particular, every 3-block disjoint partition of a positive homogeneous Strongly Rayleigh measure) has a globally $\mathrm{RR}_2$ count law and satisfies full `Ordered`-tilted negative association (`negCovCounts`) — hence full interval-report CNA. |
| **Sharp Lorentzian-vs-Real-Stable Separation** | `lorentzian_not_rr2_and_pos_cov` | Proves that **Real Stability cannot be weakened to Lorentzianity** in Conjecture 3': the degree-3 homogeneous tensor for $H(x, y, z) = 6xyz + 3xz^2 + 3yz^2 + 2z^3$ is genuinely Lorentzian (every degree-2 partial derivative has `AtMostOnePosEig`), yet its count law violates both $\mathrm{RR}_2$ ($2 \cdot 6 = 12 > 9 = 3 \cdot 3$) and unconditioned negative association ($\mathrm{Cov}(X_0, X_1) = +3/196 > 0$). |
| **Exact Ambassador Threshold $\lambda_c = 1$** | `ambassador_exact_threshold_one`, `ambassador_hypergeom_pos_cov_of_ne_one` | **Conjecture B2 (Part 2)**: For the 2-card Ambassador kernel on the uniform prior, the exact $\mathrm{RR}_2$ minor is $(\lambda - 1)^2 / (1 + \lambda)^2$, which is $\le 0 \iff \lambda = 1$. Moreover, for **every** $\lambda > 0$ with $\lambda \ne 1$, there exists an **unconditioned** 3-urn hypergeometric Coup deal ($h_0 = 1, h_d = 1, h_1 = 2K, m = K + 1$) where a single Ambassador move $A_{0 \leftrightarrow d}^{(\lambda, 1)}$ creates **strictly positive covariance** $\mathrm{Cov}(D_0, D_d) > 0$. |
| **Full-Deck Uniform Ambassador ($\lambda = 1, h_d = r$) CNA** | `fullDeckAmbWeight_ordered`, `full_deck_uniform_ambassador_cna` | **Conjecture B2 (Part 1, full-deck case $h_d = r$)**: For all $h_p, r$ and all product `Ordered` pre- and post-conditioning, the pooled weight $\Psi(s) = \binom{h_p + r}{s}^{-1} \sum_{d_p + u = s} \binom{h_p}{d_p} w_p(d_p) \binom{r}{u} w_d(u)$ is `Ordered` (proved cleanly via `tilted_marginal_ulc`), and the post-move count law satisfies full negative association (`negCovCounts`) across arbitrary other players. |

---

## Proof Highlights

1. **Real-Stability Inversion + Iterated Gauss–Lucas (`realStable3_base_adj_rr2` → `realStable3_global_rr2` → `realStable3_tilted_cna`):**
   - For a positive homogeneous real-stable tensor $S$ of degree $k + 2$ in 3 variables, consider $p(x, y) = \mathrm{eval}_S(x, y, 1) = \sum_u P_u(y) x^u$ and invert $x \mapsto -1/x$ to obtain $g_y(x) = x^{k+2} p(-1/x, y)$, which has no zeros in the upper half-plane $\mathbb{H}$ for every $y \in \mathbb{H}$.
   - Applying `gauss_lucas_uhp` $k + 1$ times yields the linear polynomial $(k+2)! P_0(y) x - (k+1)! P_1(y)$, whose root $x_0 = P_1(y) / ((k+2) P_0(y))$ must have $\mathrm{Im}(x_0) \le 0$, i.e., $\mathrm{Im}(P_1(y) \overline{P_0(y)}) \le 0$.
   - Evaluating at $y = i\varepsilon$ as $\varepsilon \to 0^+$ cancels all factorials and gives $c_{00} c_{11} \le c_{10} c_{01}$. Iterating partial derivatives (`realStable_deriv`) extends this to adjacent $\mathrm{RR}_2$ across the entire simplex $a + b \le d$, positivity telescopes it to global $\mathrm{RR}_2$, multiplying by `Ordered` $w_2(d - a - b)$ preserves $\mathrm{RR}_2$ (`ordered_sub_rr2`), and `count_law_NA_of_rr2` delivers full negative association.

2. **Why Lorentzianity Fails (`lorentzian_not_rr2_and_pos_cov`):**
   - The polynomial $H(x, y, z) = 6xyz + 3xz^2 + 3yz^2 + 2z^3$ has degree-2 partial derivatives $\partial_x H = 6yz + 3z^2$, $\partial_y H = 6xz + 3z^2$, and $\partial_z H = 6xy + 6xz + 6yz + 6z^2$, each with `AtMostOnePosEig` (explicit hyperplanes $x_1 + x_2 = 0$, $x_0 + x_2 = 0$, and $x_0 + x_1 + 2x_2 = 0$).
   - Yet $H(x, y, 1)$ is not real-stable (at $y = x$, $6x^2 + 6x + 2$ has discriminant $-12 < 0$), and its unweighted count law has $Z = 14$, $\sum X_0 = \sum X_1 = 9$, $\sum X_0 X_1 = 6$, giving $14 \cdot 6 = 84 > 81 = 9 \cdot 9$ ($\mathrm{Cov} = +3/196 > 0$).

3. **Sharpness of Uniform Ambassador (`λ_c = 1`):**
   - At $h_0 = h_d = r = 1$ with an unconditioned third urn $h_1 = 2K$ and $m = K + 1$ target copies, the prior satisfies $w_{00} = w_{11} = \frac{K}{K+1} w_{10}$, so after $A_{0 \leftrightarrow d}^{(\lambda, 1)}$ we get
     $$\mathrm{Cov}(D_0, D_d) > 0 \iff \frac{4\lambda}{(1 + \lambda)^2} < \left(\frac{K}{K + 1}\right)^2.$$
   - Since $\frac{4\lambda}{(1+\lambda)^2} = 1 - \frac{(\lambda - 1)^2}{(1 + \lambda)^2} < 1$ for every $\lambda \ne 1$, choosing $K > 2(1+\lambda)^2 / (\lambda - 1)^2 + 1$ breaks negative correlation for **every** $\lambda \ne 1$.

---

## Living Blueprint: Sharp Boundaries Around Chan’s Question 7.1

```mermaid
flowchart TD
    Q71["Chan Q7.1: Independent Balls + Interval Reports<br/>(PROVED: IntervalTheorem.lean, SlotProof.lean)"]
    Tilted["Product Ordered Tilts on Counts<br/>(PROVED: TiltedCountNA, Extensions.lean)"]
    ConvC1["Non-Ordered Single-Urn Weight<br/>(DISPROVED: ordered_iff_preserves_competing_urn_na)"]
    LaminarIID["I.I.D. Balls + Laminar Block Sums + PLC Slack<br/>(PROVED: laminar_poisson_lc_cna)"]
    NonLam["Crossing Block Sums B0+B1≥1, B1+B2≥1<br/>(DISPROVED: Cov = +2/81)"]
    NonIIDLam["Non-Identical Balls + Proper Block Sum<br/>(DISPROVED: Cov = +1/4)"]
    SR3["3-Block Homogeneous Real-Stable / SR + Ordered Tilts<br/>(PROVED: realStable3_tilted_cna)"]
    Lor3["3-Variable Homogeneous Lorentzian (Non-RS)<br/>(DISPROVED: H = 6xyz+3xz²+3yz²+2z³, Cov = +3/196)"]
    SRn["n ≥ 4 Disjoint Blocks Homogeneous SR + Ordered Tilts<br/>(OPEN: Conjecture 3' / 4)"]
    CR1["1-Round Challenge-Reveal-Replace<br/>(PROVED: challenge_replace_cna)"]
    AmbFull["Full-Deck Uniform Ambassador (λ = 1, h_d = r)<br/>(PROVED: full_deck_uniform_ambassador_cna)"]
    AmbNe1["Biased Ambassador (ANY λ ≠ 1)<br/>(DISPROVED: λ_c = 1 exact, Cov > 0)"]
    AmbPartial["Partial-Deck Uniform Ambassador (λ = 1, h_d > r)<br/>(OPEN: Conjecture B2 Part 1)"]

    Q71 --> Tilted
    Tilted -->|Sharp converse| ConvC1
    Tilted --> LaminarIID
    LaminarIID -->|Drop laminarity| NonLam
    LaminarIID -->|Drop i.i.d.| NonIIDLam
    Tilted --> SR3
    SR3 -->|Weaken RS to Lorentzian| Lor3
    SR3 -->|Generalize n=3 to n≥4| SRn
    LaminarIID --> CR1
    LaminarIID --> AmbFull
    AmbFull -->|Perturb λ ≠ 1| AmbNe1
    AmbFull -->|Partial deck h_d > r| AmbPartial
```
