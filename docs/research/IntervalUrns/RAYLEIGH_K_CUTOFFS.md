# Arbitrary-$k$ Simultaneous Non-Pólya–Schur Cutoffs for ALL Strongly Rayleigh Measures

**Lean module**: [`RayleighKCutoffs.lean`](RayleighKCutoffs.lean) (24 kernel-replayed declarations, 0 `sorry`, 0 custom axioms).

---

## 1. The Arbitrary-$k$ Polarization Identity

Let $\operatorname{det2Bilin}(A, B) := A_{00} B_{11} + A_{11} B_{00} - A_{01} B_{10} - A_{10} B_{01} = \operatorname{tr}(\operatorname{adj}(A) B)$ be the symmetric bilinear polarization of the $2 \times 2$ determinant:
$$\det(A + B) = \det A + \det B + \operatorname{det2Bilin}(A, B), \qquad X, Y \in \mathrm{PSD}_2 \implies \operatorname{det2Bilin}(X, Y) \ge 0.$$

For **ANY** finite index set $S$, base matrix $U_0 \in \mathrm{Sym}_2(\mathbb{R})$, family $U_i \in \mathrm{Sym}_2(\mathbb{R})$ with $X_i := U_i - U_0$, scalars $a_0, b_i \in \mathbb{R}$, $s := a_0 - \sum_{i \in S} b_i$, and $W := a_0 U_0 - \sum_{i \in S} b_i U_i$, we prove the exact polarization identity (`det2_jacobi_defect_multi`):

$$2\!\left(\det W - s\!\left(a_0 \det U_0 - \sum_{i \in S} b_i \det U_i\right)\right) \;=\; \sum_{i \in S} 2\, b_i (s + b_i) \det X_i \;+\; \sum_{i \in S} \sum_{j \in S \setminus \{i\}} b_i b_j \operatorname{det2Bilin}(X_i, X_j).$$

Whenever $X_i \in \mathrm{PSD}_2$, $b_i \ge 0$, and $s \ge 0$, **every single term on the right-hand side is nonnegative**!

---

## 2. Main Proved Theorems

| Theorem | What it proves |
|---|---|
| `det2_sum` | Polarized expansion of $2 \det(\sum_{i \in S} F_i)$ over any finite index set $S$. |
| `det2_jacobi_defect_multi` | Exact arbitrary-$k$ $2 \times 2$ Jacobi-defect polarization identity. |
| `loewner_k_lower_cutoffs_sos` | **Universal $(k + 1)$-Point Loewner SOS Inequality**: for any finite family $U_i \succeq U_0$ of Rayleigh $2 \times 2$ matrices and any nonnegative weights $c_i \ge 0$ with $a_0 - \sum_{i \in S} c_i a_i \ge 0$, the $(k+1)$-term $\mathrm{RR}_2$ defect is nonnegative. |
| `stronglyRayleigh_measure_k_lower_cutoffs_neg_corr` | **Simultaneous $k$ Non-Pólya–Schur LOWER Cutoffs (ALL Strongly Rayleigh Measures)**: for ANY finite family of blocks $\{R_i\}_{i \in S}$ avoiding $\{e, f\}$ (not even required to be disjoint!) such that $\mu$ vanishes whenever two distinct blocks are simultaneously empty, conditioning on $\forall i \in S,\; |T \cap R_i| \ge 1$ preserves exact pairwise negative correlation $Z_{00} Z_{11} \le Z_{10} Z_{01}$. |
| `stronglyRayleigh_homog_k_lower_cutoffs_neg_corr` | **Rank-Threshold Specialization**: for any homogeneous Strongly Rayleigh measure of rank $d$ where $|[n] \setminus (R_i \cup R_j)| < d$ for all $i \neq j$ in $S$, conditioning on $\forall i \in S,\; |T \cap R_i| \ge 1$ preserves exact pairwise negative correlation. |
| `stronglyRayleigh_measure_k_upper_cutoffs_neg_corr` | **Simultaneous $k$ Non-Pólya–Schur UPPER Cutoffs (ALL Strongly Rayleigh Measures)** via particle–hole duality (`isStronglyRayleigh_dual`): conditioning on $\forall i \in S,\; |T \cap R_i| \le |R_i| - 1$ preserves exact pairwise negative correlation whenever $\mu$ vanishes on configurations filling any two distinct blocks. |

---

## 3. Verification

```bash
cd tools/mathlib
lake build +research.IntervalUrns.RayleighKCutoffs
{ echo "import research.IntervalUrns.RayleighKCutoffs"; cat ../../scripts/audit-proofs.lean; } | lake env lean --stdin
```
