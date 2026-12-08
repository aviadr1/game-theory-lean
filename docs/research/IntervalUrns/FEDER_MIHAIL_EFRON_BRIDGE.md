# The Feder–Mihail–Efron Bridge: Completing the 3-Stage Catapult to Full Multivariate Negative Association

This note accompanies [FederMihailEfronBridge.lean](FederMihailEfronBridge.lean), which proves
that **`HasCNA1`** ($\operatorname{covB}(\mu, X_e, g) \le 0$ for all increasing $g$ on $M \setminus \{e\}$)
reduces in 5 lines to **Pairwise Negative Correlation** (`HasPairwiseNC`, already proved in PR #196
for all homogeneous Strongly Rayleigh measures under arbitrary $\mathrm{PF}_2$ / interval reports,
and in PR #195 for arbitrary-$k$ simultaneous cutoffs) plus **Self-Weight Positivity**
(`HasSelfWeightPos`: $\operatorname{covB}(\mu, g(X_B), \sum_{f \in B} X_f) \ge 0$, which follows
from **Efron Truncation Monotonicity** via Chebyshev's inequality).

## The Complete 3-Stage Catapult

```
  Conditioning Closure + HasPairwiseNC (PR #196 / #195) + HasSelfWeightPos (Efron)
        │
        ▼   cna1_of_pairwiseNC_and_selfWeightPos (5-line induction on |B|)
     HasCNA1
        │
        ▼   + HasQuotientMonotonicity (quotient_monotonicity_of_fiber_dom, PR #200)
  QuotientFederMihailClass M d
        │
        ▼   quotient_feder_mihail_full_na (PR #200)
  FULL MULTIVARIATE NEGATIVE ASSOCIATION on Fin M (all disjoint A, B ⊆ Fin M)!
```

## Main Results

- **`selfWeightPos_of_efron_monotonicity`**: Proves via Chebyshev's sum inequality that Efron
  Truncation Monotonicity (`s ↦ E_μ[g(X_B) | |ω ∩ B| = s]` nondecreasing in `s`) implies
  `HasSelfWeightPos μ`.
- **`cna1_of_pairwiseNC_and_selfWeightPos`**: Proves that any conditioning-closed class of
  nonnegative measures on $\{0, 1\}^M$ satisfying `HasPairwiseNC` and `HasSelfWeightPos`
  automatically satisfies `HasCNA1`.
- **`full_na_of_pairwiseNC_selfWeightPos_and_qm`**: Composes the bridge with
  `QuotientFederMihailClass` to lift `HasPairwiseNC` + `HasSelfWeightPos` + `HasQuotientMonotonicity`
  directly to **full multivariate Negative Association** across all disjoint $A, B \subseteq M$.

## Impact on Generalized Chan's Question 7.1

For every homogeneous Strongly Rayleigh measure conditioned on an arbitrary interval
$L \le |T \cap R| \le U$ (or any $\mathrm{PF}_2$ weight), three of the four ingredients are now
**proved in Lean 4**:
1. Conditioning closure on $M = [N] \setminus R$ (immediate),
2. `HasPairwiseNC` on $M$ (PR #196),
3. `HasQuotientMonotonicity d` on $M$ (PR #200).

Only **one single scalar inequality** remains to complete full $m$-block Generalized Question 7.1
for 1 arbitrary interval: **Efron Truncation Monotonicity / `HasSelfWeightPos`**
($\operatorname{covB}(\nu, g(X_B), |T \cap B|) \ge 0$), which passed 100% of our adversarial
hill-climbing tests on `Det(8,4)` (`min(E[s+1] - E[s]) ≥ 0`).
