# Test-Driving the New Structures (#200, #201, #203) & Karlin–Rinott `S-MRR₂`

**Lean companion**: [`StructureTestDrive.lean`](StructureTestDrive.lean) (0 `sorry`, 0 custom `axiom`, kernel-audited).

This note records a concrete, honest test-drive of the three abstraction layers added in PRs #200, #201, and #203, plus their exact relationship to Karlin & Rinott's (1980) Strongly $\mathrm{MRR}_2$ ($\mathrm{S\text{-}MRR}_2$) condition.

---

## 1. Concrete Models for `#200` (`QuotientFederMihailClass`) & `#201` (`FederMihailEfronBridge`)

Previously, `QuotientFederMihailClass` (#200) and `FederMihailEfronBridge` (#201) had no concrete models instantiated against them. In `StructureTestDrive.lean` we build two models from scratch:

1. **Model 1A — Product Bernoulli Measures (`prodBool_full_na`) via `#201` + `#200`**:
   - For any nonnegative coordinate weights `p : Fin M → Bool → ℝ`, we define `prodBoolMeasure p ω := ∏ i, p i (ω i)`.
   - We prove `prodBool_covB_ind_nonneg` (`HasSelfWeightPos` on every subset `B`), `prodBool_covB_ind_ind` (exact zero covariance between distinct coordinates `e ≠ f`), and `prodBool_full_na` by instantiating `FederMihailEfronBridge.toQuotientFederMihailClass` and calling `QuotientFederMihailClass.full_na`.
   - **Verdict**: On product measures, the `#201` → `#200` pipeline works cleanly with zero friction.

2. **Model 1B — Plain Homogeneous Strongly Rayleigh Measures (`srPinned_quotientFederMihailClass`) via `#200`**:
   - For any homogeneous Strongly Rayleigh measure `μ` of degree `d` on `Fin M`, we lift `μ` to Boolean configurations via `toBoolMeasure d μ`, close it under 0/1 pinning (`pin1`, `pin0`), and instantiate `QuotientFederMihailClass M d`.
   - `HasQuotientMonotonicity` is **trivial** (`covB = 0` because every configuration in the support has constant Hamming weight `d`, so `quotientCharge d ω = 0`).
   - **Honest verdict**: `HasCNA1` (and likewise `HasSelfWeightPos` on strict subsets `B ⊊ Fin M` in `#201`) carries essentially the full difficulty of negative association: our instantiation discharges `cna1` by invoking the already-proved `stronglyRayleigh_cna`, rather than giving a shorter new proof. On interval-conditioned SR measures where `cardBool` varies, `HasQuotientMonotonicity` is genuinely non-trivial (requiring Efron truncation monotonicity).

---

## 2. Exact Connection Between `#203` (`PF2TiltRR2`) and Karlin–Rinott `S-MRR₂` (1980)

In Karlin & Rinott, *Classes of Orderings of Measures and Related Correlation Inequalities. II. Multivariate Reverse Rule Distributions*, J. Multivariate Anal. **10** (1980), 499–516:
- A multivariate density $f(x_1, \dots, x_n)$ is **$\mathrm{MRR}_2$** if $f(x \vee y) f(x \wedge y) \le f(x) f(y)$.
- $f$ is **Strongly $\mathrm{MRR}_2$ ($\mathrm{S\text{-}MRR}_2$)** if for every subset $I \subseteq \{1,\dots,n\}$ and all univariate $\mathrm{PF}_2$ (log-concave) weights $\varphi_j$ on $J = I^c$, the marginal
  $$g(x_I) = \sum_{x_J} f(x_I, x_J) \prod_{j \in J} \varphi_j(x_j)$$
  remains $\mathrm{MRR}_2$.

In `StructureTestDrive.lean` we define `IsSMRR2 d n ν` as the **2-marginal (pairwise `RR₂`) form** of $\mathrm{S\text{-}MRR}_2$: for every `u ≠ v` and all `PF₂` weights `w : Fin n → ℕ → ℝ`, the `(u, v)` marginal table of `x ↦ ν x * ∏ r, w r (x r)` is `RR₂`. (For positive densities on a product of chains, this is equivalent to full $\mathrm{S\text{-}MRR}_2$ via 2-coordinate slices; and the 2-marginal form is directly what drives `count_law_NA_of_rr2`.)

We prove two exact structural theorems:
- `pf2TiltRR2_top_iff_all_realStable_isSMRR2`:
  $$\text{PF2TiltRR2 } d\; n\; (n - 2) \;\Longleftrightarrow\; \forall\, T \ge 0,\; \mathrm{RealStable}(T) \implies \mathrm{IsSMRR2}\; d\; n\; (\mathrm{tensorCountLaw}\; T).$$
- `isSMRR2_full_pf2_cna`:
  Any `IsSMRR2` count law automatically satisfies **full multi-block negative association under arbitrary simultaneous `PF₂` / interval weights** on every block, via `count_law_NA_of_rr2`.

**Literature check**: Classical discrete examples of $\mathrm{S\text{-}MRR}_2$ (Karlin–Rinott 1980; Joag-Dev–Proschan 1983) are multinomial, multivariate hypergeometric, and conditioned independent log-concave counts. Whether block-count laws of general Strongly Rayleigh measures (or even non-commuting Projection DPPs) are $\mathrm{S\text{-}MRR}_2$ is **open** for `n ≥ 4` (for `n = 4` it is Rung `k = 2`, which contains Goldman's Theorem 3; for general `n` it contains Goldman's conjecture).

---

## 3. Concrete 3-Line Payoffs of `#203` (`PF2TiltRR2` + `IsSMRR2`)

For `n = 3` blocks (`k = 1`, already proved unconditionally in `StronglyRayleighLadder.lean` via `#196`), every homogeneous Strongly Rayleigh 3-block count law is unconditionally `IsSMRR2` (`srBlockLaw_3block_isSMRR2`). Plugging existing Strongly Rayleigh models into `stronglyRayleigh_3block_simultaneous_interval_cna` immediately yields **3-line theorems** with zero extra proof effort:

| Theorem | Model | What it proves |
|---|---|---|
| `detGram_3block_simultaneous_interval_cna` | Projection DPPs / Uniform Spanning Trees (`detGramMeasure B`) | Full CNA for 3-block counts under simultaneous arbitrary intervals `[L_r, U_r]` on all 3 blocks |
| `sep_3block_simultaneous_interval_cna` | Finite-Time Symmetric Exclusion Process (`sepMeasure`) | Full CNA for 3-block counts under simultaneous arbitrary intervals on all 3 blocks |
| `weightedSubset_3block_simultaneous_interval_cna` | Weighted `d`-Subsets (`weightedSubsetMeasure`) | Full CNA for 3-block counts under simultaneous arbitrary intervals on all 3 blocks |

---

## 4. Honest Summary Verdict

| Abstraction | Concrete models built | Practical verdict |
|---|---|---|
| `#200` `QuotientFederMihailClass` & `#201` `FederMihailEfronBridge` | Product Bernoullis (`prodBool_full_na`); plain homogeneous SR (`srPinned_quotientFederMihailClass`) | Works cleanly for product measures and cleanly isolates `HasSelfWeightPos` + `HasQuotientMonotonicity`, **but** does not yet shorten SR proofs because `HasCNA1` / `HasSelfWeightPos` on strict subsets `B ⊊ M` still requires the full SR NA engine (and for interval-conditioned SR measures, `HasQuotientMonotonicity` is open). |
| `#203` `PF2TiltRR2` ladder + `IsSMRR2` + `count_law_NA_of_rr2` | 3-block SR (`srBlockLaw_3block_isSMRR2`), Projection DPPs / USTs, Finite-Time SEP, Weighted `d`-Subsets | **High leverage right now**: turns a single 2-block `RR₂` engine into 3-line full multi-block CNA theorems for every concrete SR family, and states the exact open frontier (`PF2TiltRR2 d n (n - 2)` $\leftrightarrow$ all `RealStable` tensors are `IsSMRR2`). |
