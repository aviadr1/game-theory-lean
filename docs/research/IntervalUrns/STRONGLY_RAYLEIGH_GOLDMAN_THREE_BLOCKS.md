# Goldman's Conjecture for Three Blocks (All Strongly Rayleigh Measures)

Lean 4 formalization: `StronglyRayleighGoldmanThreeBlocks.lean` (namespace `IntervalUrns.StronglyRayleighGoldmanThreeBlocks`).

## Main Theorems

1. **`stronglyRayleigh_three_blocks_pf2_rr2`**:
   For **every** Strongly Rayleigh measure $\mu : \{0, 1\}^n \to \mathbb{R}_{\ge 0}$ (homogeneous or non-homogeneous, determinantal or non-determinantal), every distinct $e \ne f$, every pairwise disjoint triple of blocks $R_1, R_2, R_3 \subseteq [n] \setminus \{e, f\}$ (of arbitrary sizes, with arbitrary remaining background elements), and every triple of weights $\alpha_1, \alpha_2, \alpha_3 \in [0, 1]$,
   $$
   p_{00}(\alpha_1, \alpha_2, \alpha_3) \, p_{11}(\alpha_1, \alpha_2, \alpha_3)
   \;\le\;
   p_{10}(\alpha_1, \alpha_2, \alpha_3) \, p_{01}(\alpha_1, \alpha_2, \alpha_3),
   $$
   where
   $$
   p_{b_e b_f}(\alpha_1, \alpha_2, \alpha_3)
   = \sum_{\omega :\, \omega(e)=b_e,\, \omega(f)=b_f}
     \mu(\omega) \prod_{r=1}^{3} \bigl(\mathbf{1}_{|\omega \cap R_r| \ge 1} + \alpha_r \mathbf{1}_{|\omega \cap R_r| = 0}\bigr).
   $$

2. **`stronglyRayleigh_goldman_conjecture_k3`**:
   Specializing to $\alpha_1 = \alpha_2 = \alpha_3 = 0$ proves the $k = 3$ case of Goldman's Conjecture for **all** Strongly Rayleigh measures: conditioning on three simultaneous lower-cutoff events $|X \cap R_1| \ge 1 \wedge |X \cap R_2| \ge 1 \wedge |X \cap R_3| \ge 1$ preserves negative correlation between any two elements $e, f \notin R_1 \cup R_2 \cup R_3$.

## Proof Architecture

The proof iterates the root-monotonicity engine of `StronglyRayleighGoldmanTwoBlocks.lean` (#217) from $k = 2$ to $k = 3$ by combining it directly with the 3-variable real-stable lower-cutoff theorem `stronglyRayleigh_lower_cutoff_rr2` from `MobiusRayleighContraction.lean` (#188):

1. **Zero-Hurwitz Multiaffine Real Specialization (`srEvalC_real_spec_ne_zero`)**:
   Specializing any subset $U \subseteq [n]$ of variables of a Strongly Rayleigh generating polynomial $g_\mu$ to arbitrary real values $x_0 : [n] \to \mathbb{R}$ (positive, zero, or **negative**) preserves nonvanishing on $\mathbb{H}^{U^c}$ whenever the specialized polynomial is not identically zero. Proved by induction on $|U|$ using a 1-variable complex line interpolation and a local root-multiplicity perturbation.
2. **Half-Line $F_1$ Rayleigh Inequality (`srF1_rayleigh_of_lt_root`)**:
   For $t < r(B \cup R_1)$ (where $r(S)$ is the smaller root of the diagonal quadratic $Q_S(t)$), the constant term $P_{00}(w) = g_\mu(t, t, z_{R_1}=w, z_B=1, 0)$ is a convex binomial combination of $Q_{B \cup T}(t) > 0$ over $T \subseteq R_1$, hence strictly positive on all of $w \in [0, 1]$ (`blockPoly2_00_pos_Icc`). Applying `srEvalC_real_spec_ne_zero` gives `IsRealStable3Multiaffine P₀₀ P₁₀ P₀₁ P₁₁`, and `stronglyRayleigh_lower_cutoff_rr2` (#188) immediately yields the Rayleigh inequality
   $$
   F_1(t; B \cup \{j, v\})\, F_1(t; B) \;\le\; F_1(t; B \cup \{j\})\, F_1(t; B \cup \{v\})
   $$
   for all $c_1 \ge 0$ and all $t < r(B \cup R_1)$.
3. **Telescoped $F_1$ Ratio & Root Monotonicity of $F_2$ (`srF1_rayleigh_ratio_antitone`, `srA2Root_mono_insert`, `srA2Root_mono_union`)**:
   Telescoping `srF1_rayleigh_of_lt_root` over $R_2$ yields antitone $F_1$ ratios for $t < a_1(B \cup R_2)$, which implies root monotonicity $a_2(B \cup R_3) \le a_2(B)$ for the smaller root $a_2$ of $F_2(t; B) = F_1(t; B \cup R_2) - c_2 F_1(t; B)$.
4. **Three-Block Discriminant & External-Field Lift (`F3_disc_nonneg_sr`, `stronglyRayleigh_three_blocks_pf2_rr2`)**:
   Evaluating $F_3(t) = F_2(t; B \cup R_3) - c_3 F_2(t; B)$ at $t_0 = a_2(B \cup R_3) \le a_2(B)$ gives $F_3(t_0) \le 0$, hence non-negative discriminant $4 p_{00} p_{11} \le (p_{10} + p_{01})^2$. Optimizing over the external field $(e \mapsto \lambda,\, f \mapsto \lambda^{-1})$ and taking the Möbius/shift limit $\varepsilon \to 0^+$ removes all positivity and strict-interior hypotheses.

## Verification

- `lake build research.IntervalUrns.StronglyRayleighGoldmanThreeBlocks`: passes with 0 errors and 0 `sorry`s.
- `#print axioms` on `stronglyRayleigh_three_blocks_pf2_rr2` and `stronglyRayleigh_goldman_conjecture_k3`: standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
