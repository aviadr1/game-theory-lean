# Unconditional All-`n` General-`PF₂` `RR₂` and Full Simultaneous CNA for Degree-3 Strongly Rayleigh Measures

**Lean module**: `StronglyRayleighDeg3AllNPF2.lean` (namespace `IntervalUrns.StronglyRayleighDeg3AllNPF2`).

## Main Theorems (Kernel-Verified, Standard Axioms Only)

1. **`polarSetMeasure_isHomogeneousSR`** (General `d, n` Tensor Polarization):
   Every nonnegative `RealStable` symmetric tensor $T \in \mathrm{SymTensor}(d, n)$ polarizes via iterated Grace–Walsh–Szegő (`grace_walsh_szego_uhp`) into a degree-$d$ homogeneous Strongly Rayleigh measure `polarSetMeasure T` on $\mathrm{Fin}(n \cdot d)$ whose $n$ blocks of size $d$ recover `tensorCountLaw T` identically.
2. **`tensor_deg3_all_n_pf2_rr2` & `pf2TiltRR2_deg3_all_n`**:
   Closes the entire `PF2TiltRR2` ladder at degree $d = 3$ for **ALL $n \in \mathbb{N}$** (`PF2TiltRR2 3 n (n - 2)`): for every nonnegative `RealStable` $T : \mathrm{SymTensor}\, 3\, n$, every $u \neq v$, and every product of arbitrary `IsPF2Seq` weights $w : \mathrm{Fin}\, n \to \mathbb{N} \to \mathbb{R}$, the $(u, v)$ marginal table satisfies full all-minor $\mathrm{RR}_2$.
3. **`tensor_deg3_all_n_pf2RR2` & `srBlockLaw_deg3_all_n_pf2RR2`**:
   Every degree-3 nonnegative `RealStable` tensor and every degree-3 homogeneous Strongly Rayleigh block-count law satisfies `PF2RR2 3 n` unconditionally for all $n \in \mathbb{N}$.
4. **`stronglyRayleigh_deg3_all_n_simultaneous_pf2_cna`**:
   Unconditional all-$n$-block simultaneous general-$\mathrm{PF}_2$ full Negative Association (`negCovCounts 3`) for **every** degree-3 homogeneous Strongly Rayleigh measure (determinantal or non-determinantal — including 3-particle Symmetric Exclusion Processes).

## Proof Architecture

1. Regularize $T$ with `perturbTensor ε T` and each $w_r$ with `smoothPF2 3 ε (w r)` so $T_\varepsilon > 0$ and $w_{r, \varepsilon} > 0$ on $\{0, 1, 2, 3\}$.
2. Rescale $T_\varepsilon$ by the positive external field $\lambda_r = w_{r, \varepsilon}(2) / w_{r, \varepsilon}(1)$ for $r \notin \{u, v\}$ (`scaleTensor`), normalizing each $w_{r, \varepsilon}$ to $(\alpha_r, 1, 1, \beta_r)$ with $\alpha_r, \beta_r \in (0, 1]$ by log-concavity.
3. Replacing $\beta_r$ by $1$ only increases $M(0, 0)$ (since $x_r = 3 \implies x_u = x_v = 0$) and leaves $M(1, 0), M(0, 1), M(1, 1)$ unchanged, reducing directly to `stronglyRayleigh_all_k_pf2_multiProbe_rr2` on the polarized Strongly Rayleigh measure `toBoolMeasure 3 (polarSetMeasure T')`.
4. Upgrade the $(0, 0) < (1, 1)$ minor to full all-minor $\mathrm{RR}_2$ via `realStable_deg3_rr2_of_minor01` (`NonPolyaSchur.lean`), let $\varepsilon \to 0^+$, and wire into `srBlockLaw_pf2_cna_of_pf2TiltRR2`.

## Verification

- `cd tools/mathlib && lake build research.IntervalUrns.StronglyRayleighDeg3AllNPF2`: passes with 0 errors, 0 lint warnings, 0 `sorry`s.
- `#print axioms` on `polarSetMeasure_isHomogeneousSR`, `pf2TiltRR2_deg3_all_n`, `tensor_deg3_all_n_pf2RR2`, `srBlockLaw_deg3_all_n_pf2RR2`, and `stronglyRayleigh_deg3_all_n_simultaneous_pf2_cna`: `[propext, Classical.choice, Quot.sound]` only.
