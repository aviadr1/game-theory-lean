# Persistence and variance: what is proved for Pillar 1

[BoundedRationalityProgram.md](BoundedRationalityProgram.md) Pillar 1 starts from a hidden rate $B$ that is drawn once and then governs two transactions. This note records the part of that pillar that is now a theorem. The checked companion is [PersistenceVariance.lean](PersistenceVariance.lean). It covers any finite prior, not only the two-rate load in [ThreeSeatHistory.md](ThreeSeatHistory.md).

Let $m=\mathbb{E}[B]$ and $\sigma^2=\operatorname{Var}(B)$. Each transaction shows a binary signal that is 1 with probability $B$.

| Result (Lean name) | Statement |
| --- | --- |
| `pair_true_true` | $\mathbb{P}(1,1)=m^2+\sigma^2$ |
| `pair_false_false` | $\mathbb{P}(0,0)=(1-m)^2+\sigma^2$ |
| `pair_mixed` | $\mathbb{P}(1,0)+\mathbb{P}(0,1)=2\bigl(m(1-m)-\sigma^2\bigr)$ |
| `pair_total` | The four probabilities sum to 1. |
| `persistence_shifts` | Against two fresh draws at rate $m$, each streak gains exactly $\sigma^2$ and the mixed pairs lose exactly $2\sigma^2$. |
| `dichotomy` | At equal mean, a prior with larger variance lowers the seller's passing probability for a receiver who rejects after two 1s. It raises the passing probability for a receiver who accepts only after two 0s. |
| `coup_load` | The rates $3/10$ and $9/10$ with equal weight have $m=3/5$, $\sigma^2=9/100$. |

The sign flip in `dichotomy` is the tolerance versus strict-qualification split described in Pillar 1. It needs no assumption about the receiver beyond which of the two streaks triggers the decision.

## What this does not settle

Conjecture 1A (the exact order on priors for every receiver type, and its failure to be a Blackwell order when the mean differs from the truthful rate) and Conjecture 1B (equilibrium purity versus mixing once repertoire size is chosen) remain open. The theorems above are the two-transaction identities those statements build on. Beyond two transactions the pair law is replaced by higher moments, and no result here covers that case.
