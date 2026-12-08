# Beyond Borcea–Brändén / Pólya–Schur: Non-Stability-Preserving Cutoffs and Degree-3 Reductions

This note accompanies [`NonPolyaSchur.lean`](NonPolyaSchur.lean), which explores the **non-Pólya–Schur frontier** for homogeneous real-stable polynomials with $n \ge 4$ blocks — complementary to Borcea–Brändén / Pólya–Schur real-stability preservation (exact count pinnings, length-2 intervals, and Borcea–Brändén–Liggett CNA).

All theorems below are kernel-verified in Lean 4 with zero `sorry` and zero custom axioms (`python3 tools/mathlib/verify.py`).

## Results in `NonPolyaSchur.lean`

### 1. Formal Borcea–Brändén Barrier for All $d \ge 3$ (`upperCutoff_symbol_not_realRooted`)
For **every** degree $d \ge 3$, the diagonal interval-cutoff operator $B_r \le d - 1$ (weight $w(k) = \mathbf{1}_{k \le d-1}$) has Borcea–Brändén symbol
$$S_d(X) = \sum_{k=0}^{d-1} \binom{d}{k} X^k = (X + 1)^d - X^d,$$
which has degree $d - 1 \ge 2$ and **does not split over $\mathbb{R}$**:
- For odd $d \ge 3$, $t \mapsto t^d$ is strictly increasing on $\mathbb{R}$, so $S_d(t) > 0$ everywhere (`0` real roots).
- For even $d \ge 4$, $t = -\tfrac{1}{2}$ is the unique real root of $S_d$ and is simple ($S_d'(-\tfrac{1}{2}) = 2 d (1/2)^{d-1} > 0$), so $S_d$ has at most `1` real root counted with multiplicity while $\deg S_d = d - 1 \ge 3$.

Hence $B_r \le d - 1$ lies **strictly outside** the Borcea–Brändén / Pólya–Schur real-stability-preserving class for every $d \ge 3$.

### 2. All-$n$ ($n \ge 3$), All-Degree $d \ge 1$ Non-Pólya–Schur Upper Cutoff $\mathrm{RR}_2$ (`realStable_all_deg_upper_cutoff_rr2`)
Despite violating real-stability preservation for every $d \ge 3$, global $\mathrm{RR}_2$ holds for **every** $n \ge 3$, **every** degree $d \ge 1$, every positive homogeneous real-stable tensor `T : SymTensor d n`, every positive external field $c : \mathrm{Fin}\, n \to \mathbb{R}_{>0}$, and every upper-cutoff factor $\beta_r \in [0, 1]$ on $r \notin \{u, v\}$ ($w_r(d) = \beta_r c_r^d$, $w_r(k) = c_r^k$ for $k < d$).

### 3. Exact Derivative Count-Law Formula and Complete All-$n$ Degree-3 Reduction (`tensorCountLaw_deriv`, `realStable_deg3_tilted_minor10_21`, `realStable_deg3_tilted_minor01_12`, `realStable_deg3_rr2_of_minor01`)
Using `realStable_deriv` (Gauss–Lucas) and `realStable_deg2_tilted_rr2`:
- **Exact derivative count law (`tensorCountLaw_deriv`)**: for all $d, n$,
  $$(d + 1) \cdot \mathrm{tensorCountLaw}(\partial_u T)(x) = (x_u + 1) \cdot \mathrm{tensorCountLaw}(T)(\mathrm{update}\, x\, u\, (x_u + 1)).$$
- **Unconditional higher minors (`realStable_deg3_tilted_minor10_21`, `realStable_deg3_tilted_minor01_12`)**: for **every** $n \ge 2$, every positive degree-3 real-stable $T$, and **every** product of nonnegative `Ordered` weights $w$ (arbitrary intervals on all $n$ blocks simultaneously),
  $$M(1, 0) M(2, 1) \le M(1, 1) M(2, 0) \qquad \text{and} \qquad M(0, 1) M(1, 2) \le M(0, 2) M(1, 1).$$
- **Single-minor reduction (`realStable_deg3_rr2_of_minor01`)**: for **every** $n \ge 2$, every positive degree-3 real-stable $T$, and **every** product of nonnegative `Ordered` weights $w$, global $\mathrm{RR}_2$ of the 2-block marginal table on $(u, v)$ is equivalent to the **single** minor
  $$M(0, 0) M(1, 1) \le M(0, 1) M(1, 0).$$

### 4. All-$n$ ($n \ge 4$) Degree-3 Lower-Cutoff $\mathrm{RR}_2$ at the Exact $\tfrac{3}{4}$ Boundary (`realStable_deg3_lower_cutoff_boundary_rr2`)
For **every** $n \ge 4$, every positive degree-3 real-stable $T$, any block $r_0 \notin \{u, v\}$ with lower-cutoff `Ordered` weight $w_{r_0} = (0, w_1, w_2, w_3)$ satisfying $w_1, w_2 > 0$, $w_3 \ge 0$, and $4 w_1 w_3 \le 3 w_2^2$ (the exact Borcea–Brändén discriminant-zero boundary of $B_{r_0} \ge 1$), and any positive external fields $c_r > 0$ on $r \notin \{u, v, r_0\}$, global $\mathrm{RR}_2$ holds on $(u, v)$ — proved directly via `deriv r₀ T` + `realStable_merged_rr2` at $c'(r_0) = \frac{w_2}{2 w_1}$.

## Open Target Beyond This Note
Crossing from $w_3 \le \frac{3}{4} \frac{w_2^2}{w_1}$ to $w_3 \le \frac{w_2^2}{w_1}$ (i.e. $B_{r_0} \ge 1$ with $w_{r_0} = (0, 1, 1, 1)$) for degree $d = 3, n \ge 4$ requires using real stability of $T$ itself (not only $\partial_{r_0} T$, which attains equality at $\frac{3}{4}$ on $(x + u + v)(y + u + v)$). Empirical stress-testing indicates the single remaining minor $M(0,0) M(1,1) \le M(0,1) M(1,0)$ holds up to $w_3 = w_2^2 / w_1$ via the full real-line Rayleigh inequality $g(u) h(u) \ge f(u) \ell(u)$ ($\forall u \in \mathbb{R}$) together with root interlacing.
