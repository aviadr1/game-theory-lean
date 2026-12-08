# Full Negative Association on `[N] \ R` under Arbitrary Interval / `PF₂` Conditioning (and Formalized Barrier Theorems)

**Lean formalization:** [`StronglyRayleighIntervalNA.lean`](./StronglyRayleighIntervalNA.lean)  
**Verification:** `lake build +research.IntervalUrns.StronglyRayleighIntervalNA` + `scripts/audit-proofs.lean` — **235 declarations, kernel replay and axiom audit passed** (zero `sorry`, zero custom axioms, zero `native_decide`).

---

## 1. What Is Actually Proved (Honest Statement)

Let $\mu$ be **any** homogeneous Strongly Rayleigh measure of rank $d$ on `Fin N`, let $R \subseteq [N]$ be any subset, let $M = [N] \setminus R$, and let $w_R : \mathbb{N} \to \mathbb{R}_{\ge 0}$ be **any** $\mathrm{PF}_2$ (log-concave with no internal zeros) weight sequence — in particular, the indicator of **any** arbitrary interval $L \le |T \cap R| \le U$.

Weight each $d$-subset $T$ by $w(T) = \mu(T)\, w_R(|T \cap R|)$, with partition function $Z = \sum_{|T| = d} w(T)$.

1. **Full Negative Association on $[N] \setminus R$ (`stronglyRayleigh_pf2_full_NA`, `stronglyRayleigh_interval_full_NA`):**
   For **any** disjoint subsets $I, J \subseteq [N] \setminus R$ and **any** coordinatewise-increasing functions $f, g : \mathcal{P}(M) \to \mathbb{R}$ depending only on $I$ and $J$ respectively,
   $$Z \sum_{|T| = d} w(T)\, f(T \cap M)\, g(T \cap M) \;\le\; \Bigl(\sum_{|T| = d} w(T)\, f(T \cap M)\Bigr)\Bigl(\sum_{|T| = d} w(T)\, g(T \cap M)\Bigr).$$
   In probabilistic terms (whenever $Z > 0$):
   $$\mathrm{Cov}\bigl(f(X_I),\, g(X_J) \;\big|\; L \le |T \cap R| \le U\bigr) \;\le\; 0.$$

2. **Multi-Block Negative Association (`stronglyRayleigh_interval_three_block_NA`):**
   For any three pairwise disjoint blocks $U_1, U_2, U_3 \subseteq [N] \setminus R$ and any increasing $F : \mathbb{N}^2 \to \mathbb{R}$, $G : \mathbb{N} \to \mathbb{R}$,
   $$\mathrm{Cov}\bigl(F(|T \cap U_1|, |T \cap U_2|),\, G(|T \cap U_3|) \;\big|\; L \le |T \cap R| \le U\bigr) \;\le\; 0.$$

3. **Upper-Orthant Negative Dependence (`stronglyRayleigh_interval_upper_orthant`):**
   For any nonempty $A \subseteq [N] \setminus R$,
   $$Z^{|A| - 1}\, \sum_{|T|=d,\, A \subseteq T} w(T) \;\le\; \prod_{i \in A} \sum_{|T|=d,\, i \in T} w(T).$$

This closes **Gap #2** from our audit of `main`: lifting two-block count covariance (`StronglyRayleighIntervalReport.lean`, PR #196) to **full Negative Association** for arbitrary increasing observables on arbitrarily many disjoint blocks in $[N] \setminus R$.

---

## 2. Formalized Barrier Theorems (Why Naive Approaches Fail)

Before finding the right catapult, we formalized two exact counterexamples proving why naive attempts to reach full NA fail:

1. **Barrier 1 — Failure of Univariate Real-Rootedness (`barrier_real_rootedness_fails`):**
   Truncating the real-rooted polynomial $(1 + t)^4 = 1 + 4 t + 6 t^2 + 4 t^3 + t^4$ to the interval $[1, 3]$ yields
   $$q(t) = 4 t + 6 t^2 + 4 t^3 = 2 t (2 + 3 t + 2 t^2),$$
   whose quadratic factor has discriminant $-7 < 0$ and **no nonzero real roots**. Thus conditioning on an interval does **not** preserve real stability or real-rootedness, so Borcea–Brändén–Liggett's SR $\implies$ NA theorem cannot be applied directly to the conditioned measure.

2. **Barrier 2 — Cross-Cut Positive Correlation (`barrier_in_out_positive_corr`):**
   On the rank-2 homogeneous Strongly Rayleigh measure $(z_0 + z_3)(z_1 + z_2)$ on `Fin 4` with $R = \{2, 3\}$, conditioning on $|T \cap R| \ge 1$ gives
   $$Z_{\text{tot}} = 3,\quad Z_0 = 1,\quad Z_2 = 2,\quad Z_{02} = 1,$$
   so $Z_{\text{tot}} Z_{02} - Z_0 Z_2 = +1 > 0$ ($\mathrm{Cov}(X_0, X_2 \mid |T \cap R| \ge 1) = +\tfrac{1}{9} > 0$).
   This proves that **naive Feder–Mihail on $[N]$ fails**: conditioning on $R$ destroys pairwise negative correlation across the cut $(R, [N] \setminus R)$, even for the simplest lower cutoff $|T \cap R| \ge 1$.

---

## 3. The Catapult: Marginalize Out `R` + BBL Symmetric Homogenization on `[N] \ R`

Barrier 2 shows we **must** first marginalize out $R$, leaving the (non-homogeneous!) law on $M = [N] \setminus R$ with $m = |M|$:
$$\nu(S) = \sum_{\substack{|T| = d \\ T \cap M = S}} \mu(T)\, w_R(|T \cap R|) \qquad (S \subseteq M).$$
We then apply **Borcea–Brändén–Liggett symmetric homogenization** on $\Omega = \mathcal{P}([N]) \times \mathcal{P}(\mathrm{Fin}\, m)$ with coordinate set $\iota = \mathrm{Fin}\, N \oplus \mathrm{Fin}\, m$:
$$w_{\mathrm{base}}(S, W) = \frac{\nu(S)}{\binom{m}{|W|}} \cdot \mathbf{1}_{S \subseteq M \;\wedge\; |S| + |W| = m}.$$
Summing out $W$ over all $\binom{m}{m - |S|}$ auxiliary subsets recovers $\nu(S)$ identically, so any increasing functions $f(S), g(S)$ on disjoint $I, J \subseteq M$ have the exact same covariance under $w_{\mathrm{base}}$ as under $\nu$.

The family $\mathcal{C}$ of arbitrary coordinate pinnings $(M_{\mathrm{in}}, M_{\mathrm{out}} \subseteq M;\; A_{\mathrm{in}}, A_{\mathrm{out}} \subseteq \mathrm{Fin}\, m)$ satisfies all four axioms of `FederMihail.HomogeneousFamily` (`HomogeneousAssociation.lean`), where the three pairwise negative-correlation cases reduce to three independent mechanisms:

| Pairwise Case | Reduction & Proof Mechanism |
|---|---|
| `(inl e₁, inl e₂)` | Summing out $W$ multiplies $w_R(k)$ by $\Phi_{r,p}(k) = \binom{r}{m+k-d-p}/\binom{m}{m+k-d}$ (`IsPF2Seq` via `isPF2Seq_choose_ratio` + shift), then `stronglyRayleigh_pf2_pinned_block_rr2` (6-block specialization of `stronglyRayleigh_pf2_global_rr2`). |
| `(inl e, inr b)` and `(inr b, inl e)` | Exact Cauchy–Binet cross-multiplication combining $\mathrm{RR}_2$ of $(X_e, |T \cap R|)$ (`stronglyRayleigh_pf2_pinned_block_rr2` with $w \equiv 1$) with monotonicity of $\Phi_{r-1,p+1}(k)/\Phi_{r-1,p}(k)$ (`choose_ratio_mono`). |
| `(inr b₁, inr b₂)` | **4-line ULC variance bound** (`ulc_variance_bound`) applied to $c(t) = w_R(d - (m - p - t)) \cdot \bigl(p_{\mathrm{pin}}(m - p - t)/\binom{m}{m - p - t}\bigr)$, where pinned ULC (`stronglyRayleigh_pinned_ulc`) is proved via a 1-parameter scaling limit $L \to \infty$ + **Newton's ULC inequality** (`newton_ulc_of_real_rooted`, proved via Rolle/derivative + reversal without Hurwitz). |

Invoking `FederMihail.homogeneous_CNA` immediately yields `stronglyRayleigh_pf2_full_NA` and its corollaries.

---

## 4. What Remains Open

- **Non-homogeneous Strongly Rayleigh measures** (one-block interval / $\mathrm{PF}_2$ full NA): should follow by standard homogenization of $\mu$ before applying `stronglyRayleigh_pf2_full_NA`; not yet formalized.
- **Gap #1 (Multi-block simultaneous non-Pólya–Schur intervals without pairwise-vanishing):** conditioning on $L_1 \le |T \cap R_1| \le U_1$ and $L_2 \le |T \cap R_2| \le U_2$ simultaneously (Goldman's conjecture / multi-block intervals) remains open.
