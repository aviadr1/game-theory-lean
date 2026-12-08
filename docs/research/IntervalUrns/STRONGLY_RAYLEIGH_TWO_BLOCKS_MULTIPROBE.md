# Multi-Probe All-Minor Two-Block `PF₂` Square & Goldman's Theorem 3 for All Strongly Rayleigh Measures

**Lean module**: `StronglyRayleighTwoBlocksMultiProbe.lean`
**Main theorems**:
- `stronglyRayleigh_two_blocks_pf2_multiProbe_rr2`: full `RR2` (all minors `(i₁, j₁) < (i₂, j₂)`) for arbitrary disjoint multi-element probe blocks `(A, B)` and two disjoint lower-cutoff `PF₂` blocks `(R₁, α₁)`, `(R₂, α₂)` (`α₁, α₂ ∈ [0, 1]`), for **every** Strongly Rayleigh measure `μ : (Fin n → Bool) → ℝ`
- `stronglyRayleigh_goldman_theorem3_multiProbe_rr2`: Goldman's Theorem 3 (`|ω ∩ R₁| ≥ 1`, `|ω ∩ R₂| ≥ 1`) for multi-element probe blocks `(A, B)` and all higher minors `(i₁, j₁) < (i₂, j₂)` on all Strongly Rayleigh measures

## What is proved

For **every** Strongly Rayleigh measure `μ : (Fin n → Bool) → ℝ` (homogeneous or non-homogeneous, determinantal or non-determinantal — including symmetric exclusion processes), **every** tuple of pairwise disjoint subsets `A, B, R₁, R₂ ⊆ Fin n` of arbitrary sizes, and **every** pair of lower-cutoff weights `α₁, α₂ ∈ [0, 1]`, the `(A, B)` count-marginal table
$$M(i, j) := \sum_{\substack{\omega \in \{0, 1\}^n \\ |\omega \cap A| = i,\; |\omega \cap B| = j}} \mu(\omega)\, \mathbf{1}_{\omega \cap R_1 \ne \emptyset}^{(\alpha_1)}\, \mathbf{1}_{\omega \cap R_2 \ne \emptyset}^{(\alpha_2)}$$
satisfies the full `RR₂` inequality
$$M(i_1, j_1)\, M(i_2, j_2) \;\le\; M(i_1, j_2)\, M(i_2, j_1) \qquad \forall\, i_1 \le i_2,\; j_1 \le j_2.$$

Previously, PR #217 (`StronglyRayleighGoldmanTwoBlocks.lean`) proved this only for single-element probes `|A| = |B| = 1` (the `(0, 0) < (1, 1)` minor), and PR #218 (`DetAllDegTwoBlockPF2.lean`) proved only the `(0, 0) < (1, 1)` minor for determinantal measures at degree `d ≥ 4`. Here we lift PR #217 to **arbitrary-size probe blocks `A, B`** and **all higher minors `(i₁, j₁) < (i₂, j₂)`** for all Strongly Rayleigh measures simultaneously.

## Proof architecture (4 steps)

1. **Strictly positive SR perturbation (`srMobiusAll`, `srFullPos`)**:
   Composing `srShift n ε` (`g_μ(z + ε)`) with the all-coordinate Möbius transform `srMobiusAll n ε` (`∏_i (1 + ε z_i) · g_ν(z_i / (1 + ε z_i))`) yields `srFullPos n ε μ`, which is `IsStronglyRayleigh n` for all `ε > 0`, assigns **strictly positive** weight to every `ω ∈ {0, 1}^n`, and converges pointwise to `μ` as `ε → 0⁺`.
2. **Block symmetrization via Grace–Walsh–Szegő (`symBlock`, `isStronglyRayleigh_symBlock_of_pos`)**:
   Averaging `μ` uniformly over configurations with the same cardinality on `A` preserves nonvanishing on `ℍ^n` by `grace_walsh_szego_uhp` (`StronglyRayleighGeneral.lean`). For strictly positive measures (`∀ ω, 0 < ν ω`), the monic Hurwitz lower bound `norm_eval_ge_pow_of_roots_far` (`StronglyRayleighHomogenization.lean`) upgrades strict-UHP stability to full `IsStronglyRayleigh n`.
3. **External-field pinning limit (`srPinField`, `twoBlockEntry_pin_rr2`)**:
   Weighting violations of pinned values on `P_true, P_false` by `ε > 0` preserves `IsStronglyRayleigh n` directly via positive scaling of `z_i`. Applying `stronglyRayleigh_two_blocks_pf2_rr2` (PR #217) and taking `ε → 0⁺` yields the `(e, f)` `RR₂` inequality on any pinned configuration slice.
4. **Adjacent minors + 2D telescoping (`twoBlockMultiEntry_adjacent_of_pos`, `rr2_box_of_pos_adjacent`)**:
   Symmetrizing `srFullPos n ε μ` on `A` and `B`, pinning `i` elements of `A \ {e}` to `true` and `j` elements of `B \ {f}` to `true`, and applying `twoBlockEntry_pin_rr2` makes the binomial denominators `C(|A|, i) C(|B|, j)` cancel identically, yielding every adjacent minor `M_ε(i, j) M_ε(i+1, j+1) ≤ M_ε(i+1, j) M_ε(i, j+1)`. Strict positivity on `[0..|A|] × [0..|B|]` chains all adjacent minors to all `(i₁, j₁) < (i₂, j₂)`, and letting `ε → 0⁺` removes the perturbation.
