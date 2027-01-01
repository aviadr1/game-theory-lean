# The key step: a cap on a symmetric block keeps a polynomial good

In Lean: `Trunc.Cone.Good.cap` in [`CapStep.lean`](CapStep.lean). The iteration over several blocks is `cone_caps` in
[`ManyCapTables.lean`](ManyCapTables.lean).

**Notation.** `f` is a multiaffine polynomial on a finite set `N` with coefficients `a > 0`. `∂_S f` is its partial
derivative in the variables of `S`. `f` is **good** if for every `W` and every real `y`: when `∂_W f(y) > 0` and
`∂_S f(y) ≥ 0` for all `S ⊇ W`, then `∂_S f(y) > 0` for all `S ⊇ W`.

**Used below, proved in Lean.** A real stable polynomial with positive coefficients is good (`good_stable` in `StableCone.lean`).
A good polynomial satisfies the Rayleigh inequality where all its derivatives are positive (`ConeProperty.lean`).

**Theorem.** Let `f` be good, with `a > 0` symmetric in the block `T`, `|T| = n`, and let `0 ≤ τ ≤ n`. Then
`f_τ(y) = Σ_{Q ⊆ T, |Q| ≤ τ} [T^Q] f` is good on `N \ T`. It has positive coefficients and stays symmetric in every other block in
which `f` is symmetric, so the theorem applies to any number of blocks in turn.

**Proof.** Put `g_l = ∂_W f_l`. By a continuity argument along a line (`step_of_control` in `ConeProperty.lean`) it is enough to
treat a point `y` with `∂_S f(1_T, y) ≥ 0` for all `S ⊇ W`, `g_l ≥ 0` for all `l ≥ τ`, and `g_τ > 0`, and to show that all of
these are positive.

Write `A_k` for a `k`-subset of `T` and `v_k(z) = ∂_{W ∪ A_k} f(z on T, y)`, which is well defined by symmetry. Then
`v_k' = (n-k) v_{k+1}`, `g_l = Σ_{k ≤ l} C(n,k) v_k(0)` and `g_n = v_0(1)`.

0. **`v_0(1) > 0`.** Otherwise `g_n = 0`. Let `d` be the largest `k` with `v_k(0) ≠ 0`; it exists since `g_τ > 0`. Then `v_d` is constant, so
   `v_d(0) = v_d(1) ≥ 0`, and `g_d = g_n = 0`. If `d ≤ τ` then `g_τ = 0`, a contradiction. If `d > τ` then
   `C(n,d) v_d(0) = -g_{d-1} ≤ 0`, so `v_d(0) = 0`, a contradiction. Since `f` is good, `∂_S f(1_T, y) > 0` for all `S ⊇ W`.
1. **The property `Pos_k`:** for all `z` in `(0,1]` and all `S ⊇ W ∪ A_k`, `∂_S f(z, y) > 0`. `Pos_k` implies `Pos_{k+1}`, and `Pos_n`
   holds because nothing there depends on `z`. If `Pos_k` fails, let `r_k` in `(0,1)` be the last `z` at which some `∂_S f` with
   `S ⊇ W ∪ A_k` is `≤ 0`. At `r_k` all of them are `≥ 0` and one is `0`, so goodness gives `v_k(r_k) = 0`. Also `r_k ≥ r_{k+1}`.
2. **If `Pos_0` holds,** all `v_k(0) ≥ 0`, so `g` is nondecreasing and `g_l ≥ g_τ > 0` for `l ≥ τ`.
3. **Otherwise** let `m` be the largest `k` for which `Pos_k` fails. *Claim:* `g_m < 0`. Put `U_k = n!/(n-k)! · v_k`, so
   `U_k' = U_{k+1}`. Let `P_k` be the Taylor polynomial of `U_k` at `0` of order `m-k`, and `R_k = U_k - P_k`. Then `P_k' = P_{k+1}`,
   `R_k' = R_{k+1}`, `R_k(0) = 0` and `R_{m+1} = U_{m+1} > 0` on `(0,1]`, so `R_k > 0` on `(0,1]`. `P_m = U_m(0) < 0`, because `U_m` increases
   strictly and vanishes at `r_m > 0`. If `P_{k+1} < 0` on `[r_{k+1}, 1]`, then `P_k(r_k) = -R_k(r_k) < 0` and `P_k` decreases on
   `[r_k, 1]`, so `P_k < 0` there. Hence `g_m = P_0(1) < 0`.

   So `m < τ`. For `k > m`, `Pos_k` gives `v_k(0) ≥ 0`, so `g` is nondecreasing from `τ` on and `g_l ≥ g_τ > 0`. ∎
