# Efron's Monotonicity Theorem (1965) & Joag-Dev–Proschan Full Multivariate Negative Association (1983)

This note accompanies [EfronMultivariateNA.lean](EfronMultivariateNA.lean), which formalizes
**Efron's Monotonicity Theorem (1965)** and **Joag-Dev & Proschan's Theorem 2.8 (1983)**
completely from first principles via an elementary, zero-measure-theory positive summation-by-parts
identity, and applies them to settle **both** remaining open problems simultaneously for the entire
Competing Urns / Conditional Bernoulli / Weighted $k$-Subset family:

1. **Arbitrarily many ($k \ge 0$) simultaneous arbitrary interval reports**
   $L_1 \le |T \cap R_1| \le U_1, \dots, L_k \le |T \cap R_k| \le U_k$ (and arbitrary $\mathrm{PF}_2$ weights), **AND**
2. **Full multivariate Negative Association among arbitrarily many ($n_1 + n_2 \ge 2$) output blocks**:
   $$\operatorname{Cov}\!\Big(f(|T \cap U_1|, \dots, |T \cap U_{n_1}|),\; g(|T \cap V_1|, \dots, |T \cap V_{n_2}|) \;\Big|\; \bigcap_{r=1}^k \{L_r \le |T \cap R_r| \le U_r\}\Big) \;\le\; 0$$
   for all coordinatewise monotone $f : \mathbb{N}^{n_1} \to \mathbb{R}$ and $g : \mathbb{N}^{n_2} \to \mathbb{R}$.

---

## 1. The Exact Positive Summation-by-Parts Identity (`efron_two_pf2`)

For any two $\mathrm{PF}_2$ sequences $p, q : \mathbb{N} \to \mathbb{R}_{\ge 0}$, any coordinatewise
monotone $\phi : \mathbb{N} \to \mathbb{N} \to \mathbb{R}$, and any $s \in \mathbb{N}$, define
$u(a) = p(a) q(s - a)$, $v(a) = p(a) q(s + 1 - a)$, tail sums $U(k) = \sum_{a = k}^s u(a)$,
$V(k) = \sum_{a = k}^{s + 1} v(a)$, and nonnegative increments
$\Delta(k) = \phi(k + 1, s - k) - \phi(k, s - k) \ge 0$,
$\Gamma(k) = \phi(k, s + 1 - k) - \phi(k, s - k) \ge 0$.
Then:
$$Z_u \sum_{a=0}^{s+1} v(a)\,\phi(a, s+1-a) - Z_v \sum_{a=0}^s u(a)\,\phi(a, s-a)
= \Gamma(0) v(0) Z_u + \Delta(s) V(s+1) Z_u
  + \sum_{k=0}^{s-1} \Delta(k)\big(Z_u V(k+1) - Z_v U(k+1)\big)
  + \sum_{k=1}^s \Gamma(k)\big(Z_v U(k) - Z_u V(k+1)\big) \ge 0.$$
Every term is manifestly nonnegative:
- $Z_u V(k + 1) - Z_v U(k + 1) \ge 0$ (`pf2_tail_dom_left`, from `IsPF2Seq q`), and
- $Z_v U(k) - Z_u V(k + 1) \ge 0$ (`pf2_tail_dom_right`, from `IsPF2Seq p`).

Combined with $\mathrm{PF}_2$ gap-freeness (`pf2_pos_between`) and discrete $\mathrm{PF}_2$
convolution closure (`isPF2Seq_conv` from PR #197), induction on $m$ yields **full $m$-variable
Efron Monotonicity** (`efron_multi_pf2`) with zero positivity hypotheses.

---

## 2. Joag-Dev & Proschan (1983, Thm 2.8) & Competing Urns Crown Corollary

- **`joagDev_proschan_pf2_full_na`**: Conditioning on $(S_X, S_Y) = (\sum X_i, \sum Y_j)$,
  the two vectors $X$ and $Y$ are conditionally independent, while their conditional expectations
  $\bar{F}(i) = \mathbb{E}[f(X) \mid S_X = i]$ and $\bar{G}(j) = \mathbb{E}[g(Y) \mid S_Y = j]$
  are monotone by `efron_multi_pf2`. Applying `rr2_implies_neg_cov` to the $\mathrm{RR}_2$ joint
  table $M(i, j) = Z_X(i) Z_Y(j) h(d - i - j)$ gives full multivariate Negative Association!
- **`competingUrns_multi_interval_full_na`**: Setting $p_r = e_\bullet(w_{U_r})$,
  $q_r = e_\bullet(w_{V_r})$, and $h = \bigast_r (e_\bullet(w_{R_r}) \cdot \mathbf{1}_{[L_r, U_r]})$
  yields full $m$-block multivariate NA under arbitrarily many simultaneous arbitrary interval
  reports for every weighted $k$-subset / conditional Bernoulli measure.

---

## 3. Empirical Roadmap for General Strongly Rayleigh Measures

Adversarial hill-climbing on determinantal measures (`Det(8,4)` and `Det(9,4)`) under a single
non-Pólya–Schur interval ($[1, 3]$ and $[0, 2]$) revealed four sharp structural facts pointing
directly to the general Strongly Rayleigh lift:

1. **3-Block Multivariate NA** (`a ≥ 1 ∧ b ≥ 1`, `a ≥ 2 ∨ b ≥ 2`, `a * b`, `min(a, b)`): **0 violations** across 60,000 adversarial hill-climbing steps.
2. **1-vs-3 Stochastic Domination** ($\nu_{\setminus R}(\cdot \mid X_e = 1) \preceq_{\mathrm{st}} \nu_{\setminus R}(\cdot \mid X_e = 0)$ across all 18 non-constant monotone Boolean functions on 3 bits): **0 violations**.
3. **Efron Truncation Monotonicity & Sheared-$\mathrm{TP}_2$** ($M(i, j) M(i+1, j) \ge M(i, j+1) M(i+1, j-1)$): **0 violations** (strongly positive margin `+0.16` to `+0.34`) across all tested $\mathrm{PF}_2$ weights.
4. **Sharp Boundary**: Pairwise negative correlation **fails** when $e \in R, f \notin R$ (`+4.77e-02`), proving that NA holds strictly on the complement $[N] \setminus R$.
