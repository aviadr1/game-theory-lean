module

public import research.IntervalUrns.Extensions
public import research.IntervalUrns.CountThresholds

@[expose] public section

namespace IntervalUrns.Conjectures

open IntervalUrns
open IntervalUrns.Extensions
open IntervalUrns.FederMihail
open scoped BigOperators

/-!
# Resolutions of Conjectures from PR #138:
# Walkup's Theorem, Exact Finite-m I.I.D. ULC, Laminar I.I.D. Multinomial CNA,
# Multi-Urn MLR Monotonicity, and Sharp Counterexamples

This module resolves three of the six open conjectures in `EXTENSIONS_AND_CONJECTURES.md`
(and partially resolves two more), all unconditionally in Lean 4 with zero `sorry`:

1. **Walkup's Theorem (`ordered_binom_conv`)**: proved from first principles via an exact
   telescoping Pascal's-triangle identity and centered layer decomposition.
2. **Conjecture 1 for i.i.d. balls (`iid_exact_finite_m_ulc`)**: exact finite-`m` ULC
   `Ordered (k ↦ marginalMass / Nat.choose m k)` for i.i.d. competing urns with arbitrary
   product `Ordered` weights, proved directly from Walkup's Theorem without Lorentzianity.
3. **Conjecture 2 — Full Resolution (`laminar_iid_multinomial_cna`)**: for i.i.d. balls
   (`p u j = p j`), arbitrary-depth laminar trees of `Ordered` block-sum weights (including
   arbitrary laminar interval conditioning) preserve full negative association! Proved
   algebraically via Walkup's Theorem + Cauchy–Binet TP₂/RR₂ matrix multiplication +
   grouped threshold pivoting (`HomogeneousAssociation.grouped_association`).
4. **Conjecture 6 — Complete Resolution (Both Directions)**:
   - Positive (`multi_urn_mlr_ordered_antitone`, `multi_urn_interval_shift_antitone`,
     `multi_urn_external_field_antitone`): simultaneous MLR shifts across any urn set `C ∩ I = ∅`
     preserve antitone regression whenever the tilted weights remain `Ordered`.
   - Sharp Counterexample (`multi_urn_non_lc_mlr_counterexample`): for `m = 2, n = 3` uniform
     balls, a single non-log-concave weight `[1, 0, 10]` reverses monotonicity under an interval
     MLR shift (`4/13 < 1`).
5. **Conjecture 3 Sub-Conjecture Disproof (`spanning_tree_degree_counterexample`)**:
   on the 4-vertex, 5-edge diamond graph `K_4 \ {(0, 2)}` with integer edge weights
   `(1, 2, 3, 1, 1)`, the weighted spanning-tree degree vector violates negative correlation
   even with zero conditioning (`Cov(d_2, d_3) = +3/841 > 0`).
-/

/-! ## Part 1: Walkup's Theorem (1976) and Cauchy–Binet TP₂ / RR₂ Toolbox -/

/-- Adjacent log-concavity together with contiguous interval support implies `Ordered`. -/
lemma ordered_of_adj_and_interval_support {c : ℕ → ℝ} (hc0 : ∀ k, 0 ≤ c k)
    (hadj : ∀ k, c k * c (k + 2) ≤ c (k + 1) * c (k + 1))
    (hsupp : ∀ {a b k}, 0 < c a → 0 < c b → a ≤ k → k ≤ b → 0 < c k) :
    Ordered c := by
  have hstep : ∀ d i, c i * c (i + d + 1) ≤ c (i + 1) * c (i + d) := by
    intro d
    induction d with
    | zero => intro i; simp [mul_comm]
    | succ d ih =>
      intro i
      rcases eq_or_lt_of_le (hc0 i) with hi0 | hipos
      · rw [← hi0, zero_mul]; exact mul_nonneg (hc0 _) (hc0 _)
      · rcases eq_or_lt_of_le (hc0 (i + d + 2)) with hj0 | hjpos
        · rw [show i + (d + 1) + 1 = i + d + 2 by omega, ← hj0, mul_zero]
          exact mul_nonneg (hc0 _) (hc0 _)
        · have hmid : 0 < c (i + d + 1) :=
            hsupp hipos hjpos (by omega) (by omega)
          have h1 := ih i
          have h2 := hadj (i + d)
          have hmul : c (i + d + 1) * (c i * c (i + (d + 1) + 1)) ≤
              c (i + d + 1) * (c (i + 1) * c (i + (d + 1))) := by
            have heq1 : i + (d + 1) + 1 = (i + d) + 2 := by omega
            have heq2 : i + (d + 1) = (i + d) + 1 := by omega
            rw [heq1, heq2]
            calc c (i + d + 1) * (c i * c (i + d + 2))
                = c i * (c (i + d + 1) * c (i + d + 2)) := by ring
              _ ≤ c i * (c (i + d + 1) * c (i + d + 2)) := le_rfl
              _ = (c i * c (i + d + 1)) * c (i + d + 2) := by ring
              _ ≤ (c (i + 1) * c (i + d)) * c (i + d + 2) :=
                  mul_le_mul_of_nonneg_right h1 (hc0 _)
              _ = c (i + 1) * (c (i + d) * c (i + d + 2)) := by ring
              _ ≤ c (i + 1) * (c (i + d + 1) * c (i + d + 1)) :=
                  mul_le_mul_of_nonneg_left h2 (hc0 _)
              _ = c (i + d + 1) * (c (i + 1) * c (i + d + 1)) := by ring
          exact le_of_mul_le_mul_left hmul hmid
  intro i j hij
  have h := hstep (j - i) i
  have h1 : i + (j - i) + 1 = j + 1 := by omega
  have h2 : i + (j - i) = j := by omega
  rwa [h1, h2] at h

/-- Binomial convolution `(u ⋆ v)(k) = ∑_{r=0}^k C(k, r) u(r) v(k - r)`. -/
def binomConv (u v : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℝ) * u r * v (k - r)

lemma binomConv_nonneg {u v : ℕ → ℝ} (hu0 : ∀ k, 0 ≤ u k) (hv0 : ∀ k, 0 ≤ v k) (k : ℕ) :
    0 ≤ binomConv u v k :=
  Finset.sum_nonneg fun r _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hu0 r)) (hv0 (k - r))

/-- Centered layer decomposition for a nonnegative `Ordered` sequence `w`:
`w r * w (N - r)` is symmetric and unimodal on `0 ≤ r ≤ N`, hence a nonnegative combination
of symmetric box indicators `1_{L ≤ r ∧ r ≤ N - L}` (`0 ≤ L ≤ N / 2`). -/
private lemma centered_layer_decomp {w : ℕ → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hw : Ordered w) (N : ℕ) :
    ∃ Δ : Fin (N / 2 + 1) → ℝ, (∀ L, 0 ≤ Δ L) ∧
      ∀ r ≤ N, w r * w (N - r) =
        ∑ L : Fin (N / 2 + 1), if (L : ℕ) ≤ r ∧ r ≤ N - (L : ℕ) then Δ L else 0 := by
  let g (l : ℕ) : ℝ := w l * w (N - l)
  have hg_mono : ∀ l, l + 1 ≤ N / 2 → g l ≤ g (l + 1) := by
    intro l hl
    have hstep := hw l (N - (l + 1)) (by omega)
    have heq : N - (l + 1) + 1 = N - l := by omega
    rw [heq] at hstep
    simpa [g, mul_comm] using hstep
  let Δ : Fin (N / 2 + 1) → ℝ := fun L =>
    if (L : ℕ) = 0 then g 0 else g L - g ((L : ℕ) - 1)
  refine ⟨Δ, ?_, ?_⟩
  · intro L
    dsimp only [Δ]
    split_ifs with h0
    · exact mul_nonneg (hw0 _) (hw0 _)
    · have h1 := hg_mono ((L : ℕ) - 1) (by omega)
      have h2 : (L : ℕ) - 1 + 1 = L := by omega
      rw [h2] at h1
      linarith
  · intro r hr
    let d := min r (N - r)
    have hd_le : d ≤ N / 2 := by omega
    have hsym : w r * w (N - r) = g d := by
      dsimp only [g, d]
      by_cases h : r ≤ N - r
      · rw [min_eq_left h]
      · rw [min_eq_right (by omega), show N - (N - r) = r by omega, mul_comm]
    rw [hsym]
    have hiff (L : Fin (N / 2 + 1)) : ((L : ℕ) ≤ r ∧ r ≤ N - (L : ℕ)) ↔ (L : ℕ) ≤ d := by
      dsimp only [d]; omega
    have hsum_eq :
        (∑ L : Fin (N / 2 + 1), if (L : ℕ) ≤ r ∧ r ≤ N - (L : ℕ) then Δ L else 0) =
        ∑ l ∈ Finset.range (d + 1), if l = 0 then g 0 else g l - g (l - 1) := by
      dsimp only [Δ]
      rw [Fin.sum_univ_eq_sum_range (fun l => if l ≤ r ∧ r ≤ N - l then
        (if l = 0 then g 0 else g l - g (l - 1)) else 0)]
      rw [← Finset.sum_filter]
      have hfilt : ((Finset.range (N / 2 + 1)).filter fun l => l ≤ r ∧ r ≤ N - l) =
          Finset.range (d + 1) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_range]; dsimp only [d]; omega
      rw [hfilt]
    rw [hsum_eq]
    have htele_g : ∀ m, g m = ∑ l ∈ Finset.range (m + 1), if l = 0 then g 0 else g l - g (l - 1) := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ← ih]; simp
    exact htele_g d

/-- Key Pascal telescoping identity on integer ranges:
for `k ≥ 1`, `0 ≤ A ≤ N - A`, and any `r`,
`C(k, r) C(k, N - r) - C(k - 1, r) C(k + 1, N - r) = T(r) - T(r + 1)`
where `T(r) = (if r = 0 then 0 else C(k - 1, r - 1)) * C(k, N - r)`. -/
private lemma walkup_pascal_term (k N r : ℕ) (hk : 1 ≤ k) (hrN : r ≤ N) :
    let T (s : ℕ) : ℝ := (if s = 0 then 0 else (Nat.choose (k - 1) (s - 1) : ℝ)) *
      (if s ≤ N then (Nat.choose k (N - s) : ℝ) else 0)
    (Nat.choose k r : ℝ) * (Nat.choose k (N - r) : ℝ) -
      (Nat.choose (k - 1) r : ℝ) * (Nat.choose (k + 1) (N - r) : ℝ) = T r - T (r + 1) := by
  intro T
  have hk_eq : k = (k - 1) + 1 := by omega
  have h1 : (Nat.choose k r : ℝ) =
      (if r = 0 then 0 else (Nat.choose (k - 1) (r - 1) : ℝ)) + (Nat.choose (k - 1) r : ℝ) := by
    cases r with
    | zero => simp
    | succ r =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      conv_lhs => rw [hk_eq, Nat.choose_succ_succ]
      push_cast; ring
  have h2 : (Nat.choose (k + 1) (N - r) : ℝ) =
      (if r + 1 ≤ N then (Nat.choose k (N - (r + 1)) : ℝ) else 0) + (Nat.choose k (N - r) : ℝ) := by
    by_cases hlt : r + 1 ≤ N
    · have hsub : N - r = (N - (r + 1)) + 1 := by omega
      rw [hsub, Nat.choose_succ_succ]
      simp only [hlt, ↓reduceIte]; push_cast; ring
    · have heq : N - r = 0 := by omega
      simp only [hlt, ↓reduceIte, heq, Nat.choose_zero_right, Nat.cast_one, zero_add]
  dsimp only [T]
  simp only [hrN, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
  rw [h1, h2]; ring

/-- Boundary inequality 1 for Walkup's telescoping sum (`2 * A ≤ N`):
`T(A) ≥ T(N - A + 1)`, i.e. `C(k-1, A-1) C(k, N-A) ≥ C(k-1, N-A) C(k, A-1)`. -/
private lemma walkup_boundary_case1 (k N A : ℕ) (hk : 1 ≤ k) (h2A : 2 * A ≤ N) :
    (Nat.choose (k - 1) (N - A) : ℝ) * (if A = 0 then 0 else (Nat.choose k (A - 1) : ℝ)) ≤
      (if A = 0 then 0 else (Nat.choose (k - 1) (A - 1) : ℝ)) * (Nat.choose k (N - A) : ℝ) := by
  cases A with
  | zero => simp
  | succ A =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hnat : Nat.choose (k - 1) (N - (A + 1)) * Nat.choose k A ≤
        Nat.choose (k - 1) A * Nat.choose k (N - (A + 1)) := by
      by_cases hle : N - (A + 1) ≤ k - 1
      · have hA_le : A ≤ k - 1 := by omega
        have hrec (r : ℕ) (hr : r ≤ k - 1) :
            k * Nat.choose (k - 1) r = (k - r) * Nat.choose k r := by
          have hc1 := Nat.choose_mul_factorial_mul_factorial hr
          have hc2 := Nat.choose_mul_factorial_mul_factorial (show r ≤ k by omega)
          have hf1 : k.factorial = k * (k - 1).factorial := by
            have hk1 : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk1, Nat.factorial_succ]; rw [← hk1]
          have hf2 : (k - r).factorial = (k - r) * (k - 1 - r).factorial := by
            have heq : k - r = (k - 1 - r) + 1 := by omega
            conv_lhs => rw [heq, Nat.factorial_succ]; rw [← heq]
          have hpos : 0 < r.factorial * (k - 1 - r).factorial :=
            Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
          apply Nat.eq_of_mul_eq_mul_right hpos
          calc k * Nat.choose (k - 1) r * (r.factorial * (k - 1 - r).factorial)
              = k * (Nat.choose (k - 1) r * r.factorial * (k - 1 - r).factorial) := by ring
            _ = k * (k - 1).factorial := by rw [hc1]
            _ = k.factorial := hf1.symm
            _ = Nat.choose k r * r.factorial * (k - r).factorial := hc2.symm
            _ = Nat.choose k r * r.factorial * ((k - r) * (k - 1 - r).factorial) := by rw [hf2]
            _ = (k - r) * Nat.choose k r * (r.factorial * (k - 1 - r).factorial) := by ring
        apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
        have hL : k * (Nat.choose (k - 1) (N - (A + 1)) * Nat.choose k A) =
            (k - (N - (A + 1))) * (Nat.choose k (N - (A + 1)) * Nat.choose k A) := by
          calc _ = (k * Nat.choose (k - 1) (N - (A + 1))) * Nat.choose k A := by ring
            _ = ((k - (N - (A + 1))) * Nat.choose k (N - (A + 1))) * Nat.choose k A := by
                rw [hrec (N - (A + 1)) hle]
            _ = _ := by ring
        have hR : k * (Nat.choose (k - 1) A * Nat.choose k (N - (A + 1))) =
            (k - A) * (Nat.choose k (N - (A + 1)) * Nat.choose k A) := by
          calc _ = (k * Nat.choose (k - 1) A) * Nat.choose k (N - (A + 1)) := by ring
            _ = ((k - A) * Nat.choose k A) * Nat.choose k (N - (A + 1)) := by rw [hrec A hA_le]
            _ = _ := by ring
        rw [hL, hR]
        exact Nat.mul_le_mul_right _ (by omega)
      · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]; exact Nat.zero_le _
    exact_mod_cast hnat

/-- Boundary inequality 2 for Walkup's shifted-interval case (`2 * A ≤ N`):
`C(k-1, A-1) C(k, N-A+1) ≤ C(k-1, N-A) C(k, A)`. -/
private lemma walkup_boundary_case2 (k N A : ℕ) (hk : 1 ≤ k) (h2A : 2 * A ≤ N) :
    (if A = 0 then 0 else (Nat.choose (k - 1) (A - 1) : ℝ)) * (Nat.choose k (N - A + 1) : ℝ) ≤
      (Nat.choose (k - 1) (N - A) : ℝ) * (Nat.choose k A : ℝ) := by
  cases A with
  | zero => simp
  | succ A =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hnat : Nat.choose (k - 1) A * Nat.choose k (N - (A + 1) + 1) ≤
        Nat.choose (k - 1) (N - (A + 1)) * Nat.choose k (A + 1) := by
      by_cases hle : N - (A + 1) + 1 ≤ k
      · have hA_le : A + 1 ≤ k := by omega
        have hrec (r : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k) :
            r * Nat.choose k r = k * Nat.choose (k - 1) (r - 1) := by
          have hc1 := Nat.choose_mul_factorial_mul_factorial hrk
          have hc2 := Nat.choose_mul_factorial_mul_factorial (show r - 1 ≤ k - 1 by omega)
          have hf1 : k.factorial = k * (k - 1).factorial := by
            have hk1 : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk1, Nat.factorial_succ]; rw [← hk1]
          have hf2 : r.factorial = r * (r - 1).factorial := by
            have hr1 : r = (r - 1) + 1 := by omega
            conv_lhs => rw [hr1, Nat.factorial_succ]; rw [← hr1]
          have hsub : k - 1 - (r - 1) = k - r := by omega
          rw [hsub] at hc2
          have hpos : 0 < (r - 1).factorial * (k - r).factorial :=
            Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
          apply Nat.eq_of_mul_eq_mul_right hpos
          calc r * Nat.choose k r * ((r - 1).factorial * (k - r).factorial)
              = Nat.choose k r * (r * (r - 1).factorial) * (k - r).factorial := by ring
            _ = Nat.choose k r * r.factorial * (k - r).factorial := by rw [← hf2]
            _ = k.factorial := hc1
            _ = k * (k - 1).factorial := hf1
            _ = k * (Nat.choose (k - 1) (r - 1) * (r - 1).factorial * (k - r).factorial) := by rw [← hc2]
            _ = k * Nat.choose (k - 1) (r - 1) * ((r - 1).factorial * (k - r).factorial) := by ring
        have hpos : 0 < (A + 1) * (N - (A + 1) + 1) := Nat.mul_pos (by omega) (by omega)
        apply Nat.le_of_mul_le_mul_left _ hpos
        have hL : (A + 1) * (N - (A + 1) + 1) * (Nat.choose (k - 1) A * Nat.choose k (N - (A + 1) + 1)) =
            (A + 1) * (k * Nat.choose (k - 1) A * Nat.choose (k - 1) (N - (A + 1))) := by
          have hr := hrec (N - (A + 1) + 1) (by omega) hle
          simp only [Nat.add_sub_cancel] at hr
          calc _ = (A + 1) * Nat.choose (k - 1) A * ((N - (A + 1) + 1) * Nat.choose k (N - (A + 1) + 1)) := by ring
            _ = (A + 1) * Nat.choose (k - 1) A * (k * Nat.choose (k - 1) (N - (A + 1))) := by rw [hr]
            _ = _ := by ring
        have hR : (A + 1) * (N - (A + 1) + 1) * (Nat.choose (k - 1) (N - (A + 1)) * Nat.choose k (A + 1)) =
            (N - (A + 1) + 1) * (k * Nat.choose (k - 1) A * Nat.choose (k - 1) (N - (A + 1))) := by
          have hr := hrec (A + 1) (by omega) hA_le
          simp only [Nat.add_sub_cancel] at hr
          calc _ = (N - (A + 1) + 1) * Nat.choose (k - 1) (N - (A + 1)) * ((A + 1) * Nat.choose k (A + 1)) := by ring
            _ = (N - (A + 1) + 1) * Nat.choose (k - 1) (N - (A + 1)) * (k * Nat.choose (k - 1) A) := by rw [hr]
            _ = _ := by ring
        rw [hL, hR]
        exact Nat.mul_le_mul_right _ (by omega)
      · rw [Nat.choose_eq_zero_of_lt (show k < N - (A + 1) + 1 by omega), mul_zero]; exact Nat.zero_le _
    exact_mod_cast hnat

/-- Layer-by-layer Walkup binomial inequality: for `k ≥ 1`, `N ≤ 2k`, `L₁ ≤ N/2`, `L₂ ≤ (2k-N)/2`,
the sum of `C(k-1, r) C(k+1, N-r)` over `r ∈ [L₁, N-L₁]` with `k-1-r ∈ [L₂, 2k-N-L₂]`
is at most the sum of `C(k, r) C(k, N-r)` over `r ∈ [L₁, N-L₁]` with `k-r ∈ [L₂, 2k-N-L₂]`. -/
private lemma walkup_layer_ineq (k N L₁ L₂ : ℕ) (hk : 1 ≤ k) (hN : N ≤ 2 * k)
    (hL1 : L₁ ≤ N / 2) (hL2 : L₂ ≤ (2 * k - N) / 2) :
    (∑ r ∈ Finset.range (N + 1),
      if (L₁ ≤ r ∧ r ≤ N - L₁) ∧ (r ≤ k - 1 ∧ L₂ ≤ k - 1 - r ∧ k - 1 - r ≤ 2 * k - N - L₂)
      then (Nat.choose (k - 1) r : ℝ) * (Nat.choose (k + 1) (N - r) : ℝ) else 0) ≤
    (∑ r ∈ Finset.range (N + 1),
      if (L₁ ≤ r ∧ r ≤ N - L₁) ∧ (r ≤ k ∧ L₂ ≤ k - r ∧ k - r ≤ 2 * k - N - L₂)
      then (Nat.choose k r : ℝ) * (Nat.choose k (N - r) : ℝ) else 0) := by
  let A : ℕ := max L₁ (N + L₂ - k)
  have h2A : 2 * A ≤ N := by dsimp only [A]; omega
  -- Helper for telescoping sum on `Finset.Icc a b`
  let T (s : ℕ) : ℝ := (if s = 0 then 0 else (Nat.choose (k - 1) (s - 1) : ℝ)) *
    (if s ≤ N then (Nat.choose k (N - s) : ℝ) else 0)
  have htele (a b : ℕ) (hab : a ≤ b) (hbN : b ≤ N) :
      (∑ r ∈ Finset.Icc a b, ((Nat.choose k r : ℝ) * (Nat.choose k (N - r) : ℝ) -
        (Nat.choose (k - 1) r : ℝ) * (Nat.choose (k + 1) (N - r) : ℝ))) = T a - T (b + 1) := by
    have hstep (d : ℕ) : ∀ a, a + d ≤ N →
        (∑ r ∈ Finset.Icc a (a + d), ((Nat.choose k r : ℝ) * (Nat.choose k (N - r) : ℝ) -
          (Nat.choose (k - 1) r : ℝ) * (Nat.choose (k + 1) (N - r) : ℝ))) = T a - T (a + d + 1) := by
      induction d with
      | zero =>
        intro a ha
        simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
        exact walkup_pascal_term k N a hk ha
      | succ d ih =>
        intro a ha
        have hIcc : Finset.Icc a (a + (d + 1)) = insert (a + (d + 1)) (Finset.Icc a (a + d)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : a + (d + 1) ∉ Finset.Icc a (a + d) := by simp
        rw [hIcc, Finset.sum_insert hnot, ih a (by omega),
            walkup_pascal_term k N (a + (d + 1)) hk ha]
        have heq : a + d + 1 = a + (d + 1) := by omega
        rw [heq]; ring
    have hinst := hstep (b - a) a (by omega)
    have h1 : a + (b - a) = b := by omega
    rwa [h1] at hinst
  -- Identify the LHS filter with `Finset.Icc A (N - A)`
  have hLHS_eq :
      (∑ r ∈ Finset.range (N + 1),
        if (L₁ ≤ r ∧ r ≤ N - L₁) ∧ (r ≤ k ∧ L₂ ≤ k - r ∧ k - r ≤ 2 * k - N - L₂)
        then (Nat.choose k r : ℝ) * (Nat.choose k (N - r) : ℝ) else 0) =
      ∑ r ∈ Finset.Icc A (N - A), (Nat.choose k r : ℝ) * (Nat.choose k (N - r) : ℝ) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, A]; omega
  rw [hLHS_eq]
  have htele_main := htele A (N - A) (by omega) (by omega)
  rw [Finset.sum_sub_distrib] at htele_main
  have hTA_TN : T (N - A + 1) ≤ T A := by
    dsimp only [T]
    have hA_le : A ≤ N := by omega
    simp only [hA_le, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
    by_cases hA0 : A = 0
    · simp [hA0]
    · have hle : N - A + 1 ≤ N := by omega
      have hsub : N - (N - A + 1) = A - 1 := by omega
      simp only [hle, hsub, hA0, ↓reduceIte]
      have h1 := walkup_boundary_case1 k N A hk h2A
      simpa only [hA0, ↓reduceIte] using h1
  by_cases hcase : L₁ + k ≥ N + L₂
  · -- Subcase (a): RHS support is a subset of `Finset.Icc A (N - A)`!
    have hRHS_le :
        (∑ r ∈ Finset.range (N + 1),
          if (L₁ ≤ r ∧ r ≤ N - L₁) ∧ (r ≤ k - 1 ∧ L₂ ≤ k - 1 - r ∧ k - 1 - r ≤ 2 * k - N - L₂)
          then (Nat.choose (k - 1) r : ℝ) * (Nat.choose (k + 1) (N - r) : ℝ) else 0) ≤
        ∑ r ∈ Finset.Icc A (N - A), (Nat.choose (k - 1) r : ℝ) * (Nat.choose (k + 1) (N - r) : ℝ) := by
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        simp only [Finset.mem_Icc, A]; omega
      · intro r _ _; positivity
    linarith
  · -- Subcase (b): `L₁ + k < N + L₂`, so `A = N + L₂ - k ≥ 1` and RHS support is `Icc (A - 1) (N - A - 1)`!
    have hA_eq : A = N + L₂ - k := by dsimp only [A]; omega
    have hA_pos : 1 ≤ A := by omega
    have hRHS_eq :
        (∑ r ∈ Finset.range (N + 1),
          if (L₁ ≤ r ∧ r ≤ N - L₁) ∧ (r ≤ k - 1 ∧ L₂ ≤ k - 1 - r ∧ k - 1 - r ≤ 2 * k - N - L₂)
          then (Nat.choose (k - 1) r : ℝ) * (Nat.choose (k + 1) (N - r) : ℝ) else 0) =
        ∑ r ∈ Finset.Icc (A - 1) (N - A - 1),
          (Nat.choose (k - 1) r : ℝ) * (Nat.choose (k + 1) (N - r) : ℝ) := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hRHS_eq]
    -- Relate `Icc (A - 1) (N - A - 1)` to `Icc A (N - A)` by swapping the two endpoints `A - 1` and `N - A`!
    have hsplit1 : Finset.Icc (A - 1) (N - A - 1) =
        insert (A - 1) (Finset.Icc A (N - A - 1)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit2 : Finset.Icc A (N - A) =
        insert (N - A) (Finset.Icc A (N - A - 1)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : A - 1 ∉ Finset.Icc A (N - A - 1) := by simp; omega
    have hnot2 : N - A ∉ Finset.Icc A (N - A - 1) := by simp; omega
    have hdiff_Icc :
        (∑ r ∈ Finset.Icc (A - 1) (N - A - 1), (Nat.choose (k - 1) r : ℝ) * (Nat.choose (k + 1) (N - r) : ℝ)) =
        (∑ r ∈ Finset.Icc A (N - A), (Nat.choose (k - 1) r : ℝ) * (Nat.choose (k + 1) (N - r) : ℝ)) +
        (Nat.choose (k - 1) (A - 1) : ℝ) * (Nat.choose (k + 1) (N - (A - 1)) : ℝ) -
        (Nat.choose (k - 1) (N - A) : ℝ) * (Nat.choose (k + 1) (N - (N - A)) : ℝ) := by
      rw [hsplit1, Finset.sum_insert hnot1, hsplit2, Finset.sum_insert hnot2]; ring
    rw [hdiff_Icc]
    -- Simplify `T A - T (N - A + 1) + C(k-1, N-A) C(k+1, A) - C(k-1, A-1) C(k+1, N-A+1)`
    have hsub1 : N - (A - 1) = (N - A) + 1 := by omega
    have hsub2 : N - (N - A) = A := by omega
    have hsub3 : N - (N - A + 1) = A - 1 := by omega
    have hle1 : A ≤ N := by omega
    have hle2 : N - A + 1 ≤ N := by omega
    have hA_ne : A ≠ 0 := by omega
    have hTA : T A = (Nat.choose (k - 1) (A - 1) : ℝ) * (Nat.choose k (N - A) : ℝ) := by
      simp [T, hA_ne, hle1]
    have hTN : T (N - A + 1) = (Nat.choose (k - 1) (N - A) : ℝ) * (Nat.choose k (A - 1) : ℝ) := by
      simp [T, hle2, hsub3]
    have hP1 : (Nat.choose (k + 1) (N - A + 1) : ℝ) =
        (Nat.choose k (N - A) : ℝ) + (Nat.choose k (N - A + 1) : ℝ) := by
      rw [Nat.choose_succ_succ]; push_cast; ring
    have hP2 : (Nat.choose (k + 1) A : ℝ) =
        (Nat.choose k (A - 1) : ℝ) + (Nat.choose k A : ℝ) := by
      conv_lhs => rw [show A = (A - 1) + 1 by omega, Nat.choose_succ_succ]
      rw [Nat.succ_eq_add_one, show A - 1 + 1 = A by omega]; push_cast; ring
    have hB2 := walkup_boundary_case2 k N A hk h2A
    simp only [hA_ne, ↓reduceIte] at hB2
    rw [hsub1, hsub2, hP1, hP2]
    rw [hTA, hTN] at htele_main
    linarith

/-- **Walkup's Theorem (1976)** (`ordered_binom_conv`):
The binomial convolution `(u ⋆ v)(k) = ∑_{r=0}^k C(k, r) u(r) v(k - r)` of any two
nonnegative `Ordered` sequences is nonnegative and `Ordered`! -/
theorem ordered_binom_conv {u v : ℕ → ℝ} (hu0 : ∀ k, 0 ≤ u k) (hv0 : ∀ k, 0 ≤ v k)
    (hu : Ordered u) (hv : Ordered v) :
    Ordered (binomConv u v) := by
  apply ordered_of_adj_and_interval_support (binomConv_nonneg hu0 hv0)
  · -- Adjacent log-concavity: `c (k - 1) * c (k + 1) ≤ c k * c k` for `k ≥ 1`
    intro k₀
    set k := k₀ + 1
    have hk : 1 ≤ k := by omega
    -- Expand both products and group by `N = r + s ∈ [0, 2k]`
    have hL_expand :
        binomConv u v (k - 1) * binomConv u v (k + 1) =
        ∑ N ∈ Finset.range (2 * k + 1),
          ∑ r ∈ Finset.range (N + 1),
            if r ≤ k - 1 ∧ N - r ≤ k + 1 then
              ((Nat.choose (k - 1) r : ℝ) * (Nat.choose (k + 1) (N - r) : ℝ)) *
              ((u r * u (N - r)) * (v (k - 1 - r) * v ((2 * k - N) - (k - 1 - r))))
            else 0 := by
      unfold binomConv
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      -- Group by `N = r + s`
      have hgroup :
          (∑ r ∈ Finset.range (k - 1 + 1), ∑ s ∈ Finset.range (k + 1 + 1),
            (Nat.choose (k - 1) r : ℝ) * u r * v (k - 1 - r) *
              ((Nat.choose (k + 1) s : ℝ) * u s * v (k + 1 - s))) =
          ∑ p ∈ Finset.range (k - 1 + 1) ×ˢ Finset.range (k + 1 + 1),
            (Nat.choose (k - 1) p.1 : ℝ) * u p.1 * v (k - 1 - p.1) *
              ((Nat.choose (k + 1) p.2 : ℝ) * u p.2 * v (k + 1 - p.2)) :=
        (Finset.sum_product' _ _ _).symm
      rw [hgroup]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)
        (t := Finset.range (2 * k + 1))]
      · apply Finset.sum_congr rfl; intro N hN
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
          omega
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
          exact Prod.ext heq (by omega)
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_range] at hr
          refine ⟨(r, N - r), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          have hp2 : N - p.1 = p.2 := by omega
          have hv2 : 2 * k - N - (k - 1 - p.1) = k + 1 - p.2 := by omega
          rw [hp2, hv2]; ring
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_range] at hp ⊢; omega
    have hR_expand :
        binomConv u v k * binomConv u v k =
        ∑ N ∈ Finset.range (2 * k + 1),
          ∑ r ∈ Finset.range (N + 1),
            if r ≤ k ∧ N - r ≤ k then
              ((Nat.choose k r : ℝ) * (Nat.choose k (N - r) : ℝ)) *
              ((u r * u (N - r)) * (v (k - r) * v ((2 * k - N) - (k - r))))
            else 0 := by
      unfold binomConv
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hgroup :
          (∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1),
            (Nat.choose k r : ℝ) * u r * v (k - r) *
              ((Nat.choose k s : ℝ) * u s * v (k - s))) =
          ∑ p ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1),
            (Nat.choose k p.1 : ℝ) * u p.1 * v (k - p.1) *
              ((Nat.choose k p.2 : ℝ) * u p.2 * v (k - p.2)) :=
        (Finset.sum_product' _ _ _).symm
      rw [hgroup]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)
        (t := Finset.range (2 * k + 1))]
      · apply Finset.sum_congr rfl; intro N hN
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
          exact Prod.ext heq (by omega)
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_range] at hr
          refine ⟨(r, N - r), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          have hp2 : N - p.1 = p.2 := by omega
          have hv2 : 2 * k - N - (k - p.1) = k - p.2 := by omega
          rw [hp2, hv2]; ring
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_range] at hp ⊢; omega
    have hk_eq : k₀ + 2 = k + 1 := rfl
    have hk0_eq : k₀ = k - 1 := by omega
    rw [hk_eq, hk0_eq, hL_expand, hR_expand]
    apply Finset.sum_le_sum; intro N hN
    have hN_le : N ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hN)
    obtain ⟨Δu, hΔu0, hΔu⟩ := centered_layer_decomp hu0 hu N
    obtain ⟨Δv, hΔv0, hΔv⟩ := centered_layer_decomp hv0 hv (2 * k - N)
    -- Substitute centered layer decompositions and swap sums!
    have hL_layer :
        (∑ r ∈ Finset.range (N + 1),
          if r ≤ k - 1 ∧ N - r ≤ k + 1 then
            ((Nat.choose (k - 1) r : ℝ) * (Nat.choose (k + 1) (N - r) : ℝ)) *
            ((u r * u (N - r)) * (v (k - 1 - r) * v ((2 * k - N) - (k - 1 - r))))
          else 0) =
        ∑ L₁ : Fin (N / 2 + 1), ∑ L₂ : Fin ((2 * k - N) / 2 + 1),
          (Δu L₁ * Δv L₂) *
          ∑ r ∈ Finset.range (N + 1),
            if ((L₁ : ℕ) ≤ r ∧ r ≤ N - (L₁ : ℕ)) ∧
               (r ≤ k - 1 ∧ (L₂ : ℕ) ≤ k - 1 - r ∧ k - 1 - r ≤ 2 * k - N - (L₂ : ℕ))
            then (Nat.choose (k - 1) r : ℝ) * (Nat.choose (k + 1) (N - r) : ℝ) else 0 := by
      have hterm (r : ℕ) (hr : r ∈ Finset.range (N + 1)) :
          (if r ≤ k - 1 ∧ N - r ≤ k + 1 then
            ((Nat.choose (k - 1) r : ℝ) * (Nat.choose (k + 1) (N - r) : ℝ)) *
            ((u r * u (N - r)) * (v (k - 1 - r) * v ((2 * k - N) - (k - 1 - r))))
          else 0) =
          ∑ L₁ : Fin (N / 2 + 1), ∑ L₂ : Fin ((2 * k - N) / 2 + 1),
            (Δu L₁ * Δv L₂) *
            if ((L₁ : ℕ) ≤ r ∧ r ≤ N - (L₁ : ℕ)) ∧
               (r ≤ k - 1 ∧ (L₂ : ℕ) ≤ k - 1 - r ∧ k - 1 - r ≤ 2 * k - N - (L₂ : ℕ))
            then (Nat.choose (k - 1) r : ℝ) * (Nat.choose (k + 1) (N - r) : ℝ) else 0 := by
        have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        by_cases hcond : r ≤ k - 1 ∧ N - r ≤ k + 1
        · simp only [hcond, and_self, ↓reduceIte]
          rw [hΔu r hrN, hΔv (k - 1 - r) (by omega), Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro L₁ _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro L₂ _
          by_cases h1 : (L₁ : ℕ) ≤ r ∧ r ≤ N - (L₁ : ℕ) <;>
            by_cases h2 : (L₂ : ℕ) ≤ k - 1 - r ∧ k - 1 - r ≤ 2 * k - N - (L₂ : ℕ) <;>
            simp [h1, h2] <;> ring
        · simp only [hcond, ↓reduceIte]
          symm
          apply Finset.sum_eq_zero; intro L₁ _
          apply Finset.sum_eq_zero; intro L₂ _
          have hnot : ¬ (((L₁ : ℕ) ≤ r ∧ r ≤ N - (L₁ : ℕ)) ∧
              (r ≤ k - 1 ∧ (L₂ : ℕ) ≤ k - 1 - r ∧ k - 1 - r ≤ 2 * k - N - (L₂ : ℕ))) := by
            intro hc; apply hcond; omega
          simp only [hnot, ↓reduceIte, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro L₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro L₂ _
      rw [← Finset.mul_sum]
    have hR_layer :
        (∑ r ∈ Finset.range (N + 1),
          if r ≤ k ∧ N - r ≤ k then
            ((Nat.choose k r : ℝ) * (Nat.choose k (N - r) : ℝ)) *
            ((u r * u (N - r)) * (v (k - r) * v ((2 * k - N) - (k - r))))
          else 0) =
        ∑ L₁ : Fin (N / 2 + 1), ∑ L₂ : Fin ((2 * k - N) / 2 + 1),
          (Δu L₁ * Δv L₂) *
          ∑ r ∈ Finset.range (N + 1),
            if ((L₁ : ℕ) ≤ r ∧ r ≤ N - (L₁ : ℕ)) ∧
               (r ≤ k ∧ (L₂ : ℕ) ≤ k - r ∧ k - r ≤ 2 * k - N - (L₂ : ℕ))
            then (Nat.choose k r : ℝ) * (Nat.choose k (N - r) : ℝ) else 0 := by
      have hterm (r : ℕ) (hr : r ∈ Finset.range (N + 1)) :
          (if r ≤ k ∧ N - r ≤ k then
            ((Nat.choose k r : ℝ) * (Nat.choose k (N - r) : ℝ)) *
            ((u r * u (N - r)) * (v (k - r) * v ((2 * k - N) - (k - r))))
          else 0) =
          ∑ L₁ : Fin (N / 2 + 1), ∑ L₂ : Fin ((2 * k - N) / 2 + 1),
            (Δu L₁ * Δv L₂) *
            if ((L₁ : ℕ) ≤ r ∧ r ≤ N - (L₁ : ℕ)) ∧
               (r ≤ k ∧ (L₂ : ℕ) ≤ k - r ∧ k - r ≤ 2 * k - N - (L₂ : ℕ))
            then (Nat.choose k r : ℝ) * (Nat.choose k (N - r) : ℝ) else 0 := by
        have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        by_cases hcond : r ≤ k ∧ N - r ≤ k
        · simp only [hcond, and_self, ↓reduceIte]
          rw [hΔu r hrN, hΔv (k - r) (by omega), Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro L₁ _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro L₂ _
          by_cases h1 : (L₁ : ℕ) ≤ r ∧ r ≤ N - (L₁ : ℕ) <;>
            by_cases h2 : (L₂ : ℕ) ≤ k - r ∧ k - r ≤ 2 * k - N - (L₂ : ℕ) <;>
            simp [h1, h2] <;> ring
        · simp only [hcond, ↓reduceIte]
          symm
          apply Finset.sum_eq_zero; intro L₁ _
          apply Finset.sum_eq_zero; intro L₂ _
          have hnot : ¬ (((L₁ : ℕ) ≤ r ∧ r ≤ N - (L₁ : ℕ)) ∧
              (r ≤ k ∧ (L₂ : ℕ) ≤ k - r ∧ k - r ≤ 2 * k - N - (L₂ : ℕ))) := by
            intro hc; apply hcond; omega
          simp only [hnot, ↓reduceIte, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro L₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro L₂ _
      rw [← Finset.mul_sum]
    rw [hL_layer, hR_layer]
    apply Finset.sum_le_sum; intro L₁ _
    apply Finset.sum_le_sum; intro L₂ _
    exact mul_le_mul_of_nonneg_left
      (walkup_layer_ineq k N L₁ L₂ hk hN_le (Nat.lt_succ_iff.mp L₁.2) (Nat.lt_succ_iff.mp L₂.2))
      (mul_nonneg (hΔu0 L₁) (hΔv0 L₂))
  · -- Contiguous interval support: Minkowski sum of two intervals is an interval!
    intro a b k ha hb hak hkb
    have hpos_iff (m : ℕ) : 0 < binomConv u v m ↔ ∃ r ≤ m, 0 < u r ∧ 0 < v (m - r) := by
      unfold binomConv
      constructor
      · intro hpos
        by_contra hno
        push Not at hno
        have hzero : (∑ r ∈ Finset.range (m + 1), (Nat.choose m r : ℝ) * u r * v (m - r)) = 0 := by
          apply Finset.sum_eq_zero; intro r hr
          have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rcases eq_or_lt_of_le (hu0 r) with hu_z | hu_p
          · rw [← hu_z, mul_zero, zero_mul]
          · have hv_z : v (m - r) = 0 := le_antisymm (hno r hrm hu_p) (hv0 _)
            rw [hv_z, mul_zero]
        linarith
      · rintro ⟨r, hrm, hur, hvr⟩
        apply Finset.sum_pos'
        · intro s _; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hu0 s)) (hv0 (m - s))
        · refine ⟨r, Finset.mem_range.mpr (by omega), ?_⟩
          exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hrm)) hur) hvr
    obtain ⟨ra, hra_le, hua, hva⟩ := (hpos_iff a).mp ha
    obtain ⟨rb, hrb_le, hub, hvb⟩ := (hpos_iff b).mp hb
    apply (hpos_iff k).mpr
    -- Choose `r` in `[min ra rb, max ra rb]` such that `k - r` is in `[min (a-ra) (b-rb), max (a-ra) (b-rb)]`
    let r := min (max ra rb) (max (min ra rb) (k - min (a - ra) (b - rb)))
    have hr_le : r ≤ k := by dsimp only [r]; omega
    have hr_lo : min ra rb ≤ r := by dsimp only [r]; omega
    have hr_hi : r ≤ max ra rb := by dsimp only [r]; omega
    have hkr_lo : min (a - ra) (b - rb) ≤ k - r := by dsimp only [r]; omega
    have hkr_hi : k - r ≤ max (a - ra) (b - rb) := by dsimp only [r]; omega
    refine ⟨r, hr_le, ?_, ?_⟩
    · rcases le_total ra rb with h | h
      · exact ordered_interval_support hu0 hu hua hub (by rwa [min_eq_left h] at hr_lo)
          (by rwa [max_eq_right h] at hr_hi)
      · exact ordered_interval_support hu0 hu hub hua (by rwa [min_eq_right h] at hr_lo)
          (by rwa [max_eq_left h] at hr_hi)
    · rcases le_total (a - ra) (b - rb) with h | h
      · exact ordered_interval_support hv0 hv hva hvb (by rwa [min_eq_left h] at hkr_lo)
          (by rwa [max_eq_right h] at hkr_hi)
      · exact ordered_interval_support hv0 hv hvb hva (by rwa [min_eq_right h] at hkr_lo)
          (by rwa [max_eq_left h] at hkr_hi)

/-- `k ↦ 1 / k!` is `Ordered`. -/
lemma ordered_inv_factorial : Ordered (fun k => (1 : ℝ) / (k.factorial : ℝ)) := by
  intro i j hij
  have hi : (0 : ℝ) < (i.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos i)
  have hj : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have hi1 : (0 : ℝ) < ((i + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hj1 : (0 : ℝ) < ((j + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_mul_div_comm, div_mul_div_comm]
  simp only [one_mul]
  rw [div_le_div_iff₀ (mul_pos hi hj1) (mul_pos hi1 hj)]
  simp only [one_mul]
  have h1 : ((i + 1).factorial : ℝ) = ((i + 1 : ℕ) : ℝ) * (i.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h2 : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [h1, h2]
  have hij' : ((i + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hij
  have hfac : 0 ≤ (i.factorial : ℝ) * (j.factorial : ℝ) := by positivity
  calc ((i + 1 : ℕ) : ℝ) * (i.factorial : ℝ) * (j.factorial : ℝ)
      = ((i + 1 : ℕ) : ℝ) * ((i.factorial : ℝ) * (j.factorial : ℝ)) := by ring
    _ ≤ ((j + 1 : ℕ) : ℝ) * ((i.factorial : ℝ) * (j.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hij' hfac
    _ = (i.factorial : ℝ) * (((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ)) := by ring

/-- Total positivity of order 2 (`TP2`). -/
def TP2 (K : ℕ → ℕ → ℝ) : Prop :=
  ∀ a₁ a₂ b₁ b₂, a₁ ≤ a₂ → b₁ ≤ b₂ → K a₁ b₂ * K a₂ b₁ ≤ K a₁ b₁ * K a₂ b₂

/-- Reverse total positivity of order 2 (`RR2`). -/
def RR2 (H : ℕ → ℕ → ℝ) : Prop :=
  ∀ a₁ a₂ b₁ b₂, a₁ ≤ a₂ → b₁ ≤ b₂ → H a₁ b₁ * H a₂ b₂ ≤ H a₁ b₂ * H a₂ b₁

/-- Cauchy–Binet 2×2 determinant expansion for matrix multiplication over `Finset.range (M + 1)`. -/
private lemma cauchy_binet_2x2 (K L : ℕ → ℕ → ℝ) (M a₁ a₂ c₁ c₂ : ℕ) :
    2 * ((∑ b ∈ Finset.range (M + 1), K a₁ b * L b c₁) *
         (∑ b ∈ Finset.range (M + 1), K a₂ b * L b c₂) -
         (∑ b ∈ Finset.range (M + 1), K a₁ b * L b c₂) *
         (∑ b ∈ Finset.range (M + 1), K a₂ b * L b c₁)) =
    ∑ b₁ ∈ Finset.range (M + 1), ∑ b₂ ∈ Finset.range (M + 1),
      (K a₁ b₁ * K a₂ b₂ - K a₁ b₂ * K a₂ b₁) * (L b₁ c₁ * L b₂ c₂ - L b₁ c₂ * L b₂ c₁) := by
  have hS1 :
      (∑ b₁ ∈ Finset.range (M + 1), ∑ b₂ ∈ Finset.range (M + 1),
        (K a₁ b₁ * K a₂ b₂) * (L b₁ c₁ * L b₂ c₂ - L b₁ c₂ * L b₂ c₁)) =
      (∑ b ∈ Finset.range (M + 1), K a₁ b * L b c₁) *
      (∑ b ∈ Finset.range (M + 1), K a₂ b * L b c₂) -
      (∑ b ∈ Finset.range (M + 1), K a₁ b * L b c₂) *
      (∑ b ∈ Finset.range (M + 1), K a₂ b * L b c₁) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b₁ _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b₂ _; ring
    · rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b₁ _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b₂ _; ring
  have hS2 :
      (∑ b₁ ∈ Finset.range (M + 1), ∑ b₂ ∈ Finset.range (M + 1),
        (K a₁ b₂ * K a₂ b₁) * (L b₁ c₁ * L b₂ c₂ - L b₁ c₂ * L b₂ c₁)) =
      -((∑ b ∈ Finset.range (M + 1), K a₁ b * L b c₁) *
        (∑ b ∈ Finset.range (M + 1), K a₂ b * L b c₂) -
        (∑ b ∈ Finset.range (M + 1), K a₁ b * L b c₂) *
        (∑ b ∈ Finset.range (M + 1), K a₂ b * L b c₁)) := by
    rw [Finset.sum_comm]
    have hneg : ∀ b₂ b₁, (K a₁ b₂ * K a₂ b₁) * (L b₁ c₁ * L b₂ c₂ - L b₁ c₂ * L b₂ c₁) =
        -((K a₁ b₂ * K a₂ b₁) * (L b₂ c₁ * L b₁ c₂ - L b₂ c₂ * L b₁ c₁)) := fun _ _ => by ring
    simp_rw [hneg, Finset.sum_neg_distrib, hS1]
  have hsplit :
      (∑ b₁ ∈ Finset.range (M + 1), ∑ b₂ ∈ Finset.range (M + 1),
        (K a₁ b₁ * K a₂ b₂ - K a₁ b₂ * K a₂ b₁) * (L b₁ c₁ * L b₂ c₂ - L b₁ c₂ * L b₂ c₁)) =
      (∑ b₁ ∈ Finset.range (M + 1), ∑ b₂ ∈ Finset.range (M + 1),
        (K a₁ b₁ * K a₂ b₂) * (L b₁ c₁ * L b₂ c₂ - L b₁ c₂ * L b₂ c₁)) -
      (∑ b₁ ∈ Finset.range (M + 1), ∑ b₂ ∈ Finset.range (M + 1),
        (K a₁ b₂ * K a₂ b₁) * (L b₁ c₁ * L b₂ c₂ - L b₁ c₂ * L b₂ c₁)) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [hsplit, hS1, hS2]; ring

lemma tp2_mul_tp2 {K L : ℕ → ℕ → ℝ} (hK : TP2 K) (hL : TP2 L) (M : ℕ) :
    TP2 (fun a c => ∑ b ∈ Finset.range (M + 1), K a b * L b c) := by
  intro a₁ a₂ c₁ c₂ ha hc
  have hcb := cauchy_binet_2x2 K L M a₁ a₂ c₁ c₂
  have hnn : 0 ≤ ∑ b₁ ∈ Finset.range (M + 1), ∑ b₂ ∈ Finset.range (M + 1),
      (K a₁ b₁ * K a₂ b₂ - K a₁ b₂ * K a₂ b₁) * (L b₁ c₁ * L b₂ c₂ - L b₁ c₂ * L b₂ c₁) := by
    apply Finset.sum_nonneg; intro b₁ _
    apply Finset.sum_nonneg; intro b₂ _
    rcases le_total b₁ b₂ with hb | hb
    · exact mul_nonneg (sub_nonneg.mpr (hK a₁ a₂ b₁ b₂ ha hb))
        (sub_nonneg.mpr (hL b₁ b₂ c₁ c₂ hb hc))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (by linarith [hK a₁ a₂ b₂ b₁ ha hb]))
        (sub_nonpos.mpr (by linarith [hL b₂ b₁ c₁ c₂ hb hc]))
  linarith

lemma tp2_mul_rr2 {K H : ℕ → ℕ → ℝ} (hK : TP2 K) (hH : RR2 H) (M : ℕ) :
    RR2 (fun a c => ∑ b ∈ Finset.range (M + 1), K a b * H b c) := by
  intro a₁ a₂ c₁ c₂ ha hc
  have hcb := cauchy_binet_2x2 K H M a₁ a₂ c₁ c₂
  have hnp : ∑ b₁ ∈ Finset.range (M + 1), ∑ b₂ ∈ Finset.range (M + 1),
      (K a₁ b₁ * K a₂ b₂ - K a₁ b₂ * K a₂ b₁) * (H b₁ c₁ * H b₂ c₂ - H b₁ c₂ * H b₂ c₁) ≤ 0 := by
    apply Finset.sum_nonpos; intro b₁ _
    apply Finset.sum_nonpos; intro b₂ _
    rcases le_total b₁ b₂ with hb | hb
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hK a₁ a₂ b₁ b₂ ha hb))
        (sub_nonpos.mpr (hH b₁ b₂ c₁ c₂ hb hc))
    · exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (by linarith [hK a₁ a₂ b₂ b₁ ha hb]))
        (sub_nonneg.mpr (by linarith [hH b₂ b₁ c₁ c₂ hb hc]))
  linarith

lemma rr2_mul_tp2 {H K : ℕ → ℕ → ℝ} (hH : RR2 H) (hK : TP2 K) (M : ℕ) :
    RR2 (fun a c => ∑ b ∈ Finset.range (M + 1), H a b * K b c) := by
  intro a₁ a₂ c₁ c₂ ha hc
  have hcb := cauchy_binet_2x2 H K M a₁ a₂ c₁ c₂
  have hnp : ∑ b₁ ∈ Finset.range (M + 1), ∑ b₂ ∈ Finset.range (M + 1),
      (H a₁ b₁ * H a₂ b₂ - H a₁ b₂ * H a₂ b₁) * (K b₁ c₁ * K b₂ c₂ - K b₁ c₂ * K b₂ c₁) ≤ 0 := by
    apply Finset.sum_nonpos; intro b₁ _
    apply Finset.sum_nonpos; intro b₂ _
    rcases le_total b₁ b₂ with hb | hb
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hH a₁ a₂ b₁ b₂ ha hb))
        (sub_nonneg.mpr (hK b₁ b₂ c₁ c₂ hb hc))
    · exact mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (by linarith [hH a₁ a₂ b₂ b₁ ha hb]))
        (sub_nonpos.mpr (by linarith [hK b₂ b₁ c₁ c₂ hb hc]))
  linarith

/-- Any nonnegative `Ordered` sequence satisfies `f(x) f(y) ≤ f(u) f(v)` whenever
`x ≤ u, v ≤ y` and `x + y = u + v`. -/
lemma ordered_four_point {f : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k) (hf : Ordered f) :
    ∀ x u v y, x ≤ u → x ≤ v → u ≤ y → v ≤ y → x + y = u + v →
      f x * f y ≤ f u * f v := by
  -- Induction on `u - x`
  have hgen : ∀ d x u v y, u - x = d → x ≤ u → x ≤ v → u ≤ y → v ≤ y → x + y = u + v →
      f x * f y ≤ f u * f v := by
    intro d
    induction d with
    | zero =>
      intro x u v y hd hxu _ _ _ hsum
      have h1 : u = x := by omega
      have h2 : v = y := by omega
      rw [h1, h2]
    | succ d ih =>
      intro x u v y hd hxu hxv huy hvy hsum
      by_cases hxv_eq : x = v
      · rw [hxv_eq, show u = y by omega, mul_comm]
      · rcases eq_or_lt_of_le (hf0 x) with hx0 | hxpos
        · rw [← hx0, zero_mul]; exact mul_nonneg (hf0 _) (hf0 _)
        · rcases eq_or_lt_of_le (hf0 y) with hy0 | hypos
          · rw [← hy0, mul_zero]; exact mul_nonneg (hf0 _) (hf0 _)
          · have hstep := hf x (y - 1) (by omega)
            rw [show y - 1 + 1 = y by omega] at hstep
            have hih := ih (x + 1) u v (y - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            exact le_trans hstep hih
  intro x u v y h1 h2 h3 h4 h5
  exact hgen (u - x) x u v y rfl h1 h2 h3 h4 h5

/-- Toeplitz kernel `(a, b) ↦ if b ≤ a then f(a - b) else 0` is `TP2` for nonnegative `Ordered f`. -/
lemma tp2_sub_ordered {f : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k) (hf : Ordered f) :
    TP2 (fun a b => if b ≤ a then f (a - b) else 0) := by
  intro a₁ a₂ b₁ b₂ ha hb
  by_cases h12 : b₂ ≤ a₁
  · have h11 : b₁ ≤ a₁ := by omega
    have h21 : b₁ ≤ a₂ := by omega
    have h22 : b₂ ≤ a₂ := by omega
    simp only [h12, h11, h21, h22, ↓reduceIte]
    exact ordered_four_point hf0 hf (a₁ - b₂) (a₁ - b₁) (a₂ - b₂) (a₂ - b₁)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  · simp only [h12, ↓reduceIte, zero_mul]
    split_ifs <;> first | exact mul_nonneg (hf0 _) (hf0 _) | simp

/-- Hankel kernel `(a, b) ↦ h(a + b)` is `RR2` for nonnegative `Ordered h`. -/
lemma rr2_add_ordered {h : ℕ → ℝ} (hh0 : ∀ k, 0 ≤ h k) (hh : Ordered h) :
    RR2 (fun a b => h (a + b)) := by
  intro a₁ a₂ b₁ b₂ ha hb
  exact ordered_four_point hh0 hh (a₁ + b₁) (a₁ + b₂) (a₂ + b₁) (a₂ + b₂)
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Scaling rows or columns by nonnegative weights preserves `TP2`. -/
lemma tp2_scale_rows {K : ℕ → ℕ → ℝ} (hK : TP2 K) {c : ℕ → ℝ} (hc : ∀ a, 0 ≤ c a) :
    TP2 (fun a b => c a * K a b) := by
  intro a₁ a₂ b₁ b₂ ha hb
  have h := hK a₁ a₂ b₁ b₂ ha hb
  have hnn : 0 ≤ c a₁ * c a₂ := mul_nonneg (hc a₁) (hc a₂)
  calc (c a₁ * K a₁ b₂) * (c a₂ * K a₂ b₁)
      = (c a₁ * c a₂) * (K a₁ b₂ * K a₂ b₁) := by ring
    _ ≤ (c a₁ * c a₂) * (K a₁ b₁ * K a₂ b₂) := mul_le_mul_of_nonneg_left h hnn
    _ = (c a₁ * K a₁ b₁) * (c a₂ * K a₂ b₂) := by ring

/-- Transposing a `TP2` matrix preserves `TP2`. -/
lemma tp2_transpose {K : ℕ → ℕ → ℝ} (hK : TP2 K) : TP2 (fun b a => K a b) := by
  intro b₁ b₂ a₁ a₂ hb ha
  have h := hK a₁ a₂ b₁ b₂ ha hb
  linarith

/-- PF₂ Cross-Correlation Closure: if `f, g : ℕ → ℝ` are nonnegative and `Ordered`,
then `G(k) = ∑_{s=0}^M f(k + s) g(s)` is `Ordered`! -/
lemma ordered_cross_corr {f g : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k) (hg0 : ∀ k, 0 ≤ g k)
    (hf : Ordered f) (hg : Ordered g) (M : ℕ) :
    Ordered (fun k => ∑ s ∈ Finset.range (M + 1), f (k + s) * g s) := by
  -- Express `G(k) = ∑_{t=0}^M f(k + t) * g(t)` via `RR2` of `H(k, b) = ∑_{s=0}^M f(k + s) * (if b ≤ s then g(s - b) else 0)`!
  let H : ℕ → ℕ → ℝ := fun a b => ∑ s ∈ Finset.range (M + 1), f (a + s) * (if b ≤ s then g (s - b) else 0)
  have hH_rr2 : RR2 H := rr2_mul_tp2 (rr2_add_ordered hf0 hf) (tp2_sub_ordered hg0 hg) M
  intro i j hij
  -- Compare `G(i) * G(j+1)` with `G(i+1) * G(j)` using `H(i, 0) = G(i)` and `H(i, 1) = ∑_{s=1}^M f(i+s) g(s-1)`!
  -- Even cleaner: write `G(k) = H'(k, 0)` where `H'(a, b) = ∑_{u=0}^{M+j+1} f(a + u) * (if u ≤ M+b then g(u - b) ...)`
  -- Better: use `f'(a) = f(a)` and `T(a, b) = ∑_{u=0}^{j+1+M} (if a ≤ u then f(u - a) else 0)`? No!
  -- Direct shift: `H(i, 0) = ∑_{s=0}^M f(i+s) g(s)` and `H(i+1, 0) = ∑_{s=0}^M f(i+1+s) g(s)`.
  -- Instead, compare `a₁ = i ≤ j = a₂` and `b₁ = 0 ≤ 1 = b₂` in `RR2` of `K(a, b) := ∑_{u=0}^{M+j+1} f(a + b + u) ...`? No!
  -- Simplest: `H(a, b) := ∑_{u=0}^{M+j+1} f(u) * (if a + b ≤ u then g(u - (a + b)) else 0)`? Wait: that gives `G(a+b)`!
  -- YES!! If `K(u, b) = if b ≤ u then g(u - b) else 0` (`TP2`!), and `L(a, u) = if a ≤ u then f(u) ...` — wait:
  -- For `b = 0, 1`: `G(a + b) = ∑_{u=0}^{j + 1 + M} (if a ≤ u then f(u) ...)` doesn't depend only on `a + b` unless we shift!
  -- Actually: `G(k) = ∑_{u=k}^{k+M} f(u) g(u - k) = ∑_{u=0}^{j+1+M} (if u ≤ j+1+M then f(u) else 0) * (if k ≤ u ∧ u - k ≤ M then g(u - k) else 0)`!
  -- Let `gM(r) := if r ≤ M then g r else 0` (`Ordered`!). Then `G(k) = ∑_{u=0}^{j+1+M} f(u) * (if k ≤ u then gM(u - k) else 0)`!
  -- Now let `A(a, u) := if u ≤ a then ...` — NO! Let `gM_rev(r) := if r ≤ M then g(M - r) else 0` (`Ordered`!).
  -- Then `G(k) = ∑_{r=0}^M f(k + M - r) * gM_rev(r)` = `(f * gM_rev)(k + M)`!
  -- And `(f * gM_rev)(a - b)` IS `(T_f · T_{gM_rev})(a, b)` which is `TP2` by `tp2_mul_tp2`!!
  let gRev : ℕ → ℝ := fun r => if r ≤ M then g (M - r) else 0
  have hgRev0 : ∀ r, 0 ≤ gRev r := fun r => by dsimp only [gRev]; split_ifs <;> [exact hg0 _; exact le_rfl]
  have hgRev : Ordered gRev := ordered_rev_trunc hg0 hg M
  have hG_eq (k : ℕ) :
      (∑ s ∈ Finset.range (M + 1), f (k + s) * g s) =
      ∑ r ∈ Finset.range (j + 1 + M + 1),
        (if r ≤ k + M then f (k + M - r) else 0) * (if 0 ≤ r then gRev r else 0) := by
    have h1 : (∑ s ∈ Finset.range (M + 1), f (k + s) * g s) =
        ∑ r ∈ Finset.range (M + 1), f (k + M - r) * g (M - r) := by
      refine Finset.sum_bij (fun s _ => M - s) ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_range] at hs ⊢; omega
      · intro s₁ hs₁ s₂ hs₂ heq; simp only [Finset.mem_range] at hs₁ hs₂; omega
      · intro r hr; simp only [Finset.mem_range] at hr
        exact ⟨M - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro s hs; simp only [Finset.mem_range] at hs
        have h1' : k + M - (M - s) = k + s := by omega
        have h2' : M - (M - s) = s := by omega
        rw [h1', h2']
    rw [h1]
    symm
    rw [← Finset.sum_subset (s₁ := Finset.range (M + 1)) (by intro r hr; simp only [Finset.mem_range] at hr ⊢; omega)]
    · apply Finset.sum_congr rfl; intro r hr
      have hrM : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hrk : r ≤ k + M := by omega
      simp [gRev, hrM, hrk]
    · intro r hr hnot
      have hrM : ¬ (r ≤ M) := by simp only [Finset.mem_range] at hnot; omega
      simp [gRev, hrM]
  -- Apply `tp2_mul_tp2` to `K(a, r) = if r ≤ a then f(a - r) else 0` and `L(r, b) = if b ≤ r then gRev(r - b) else 0`!
  let KL : ℕ → ℕ → ℝ := fun a b =>
    ∑ r ∈ Finset.range (j + 1 + M + 1),
      (if r ≤ a then f (a - r) else 0) * (if b ≤ r then gRev (r - b) else 0)
  have hKL_tp2 : TP2 KL := tp2_mul_tp2 (tp2_sub_ordered hf0 hf) (tp2_sub_ordered hgRev0 hgRev) (j + 1 + M)
  have hshift (a : ℕ) (ha : a ≤ j + 1) :
      KL (a + M) 0 = ∑ s ∈ Finset.range (M + 1), f (a + s) * g s := by
    rw [hG_eq a]; rfl
  have hshift1 (a : ℕ) (ha : a ≤ j) :
      KL (a + 1 + M) 1 = ∑ s ∈ Finset.range (M + 1), f (a + s) * g s := by
    rw [hG_eq a]
    dsimp only [KL]
    have hsplit : Finset.range (j + 1 + M + 1) =
        insert 0 ((Finset.range (j + 1 + M)).map ⟨Nat.succ, Nat.succ_injective⟩) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
      cases r with
      | zero => simp
      | succ r => simp
    have hnot0 : 0 ∉ (Finset.range (j + 1 + M)).map ⟨Nat.succ, Nat.succ_injective⟩ := by simp
    conv_lhs => rw [hsplit, Finset.sum_insert hnot0]
    have h10 : ¬ (1 ≤ 0) := by omega
    simp only [h10, ↓reduceIte, mul_zero, zero_add, Finset.sum_map,
      Function.Embedding.coeFn_mk]
    symm
    rw [Finset.sum_range_succ]
    have hlast : gRev (j + 1 + M) = 0 := by simp [gRev]
    rw [hlast, ite_eq_left (Nat.zero_le _), mul_zero, add_zero]
    apply Finset.sum_congr rfl; intro r _
    have hiff : r + 1 ≤ a + 1 + M ↔ r ≤ a + M := by omega
    have hsub1 : a + 1 + M - (r + 1) = a + M - r := by omega
    have hsub2 : r + 1 - 1 = r := by omega
    have hle1 : 1 ≤ r + 1 := by omega
    have hle0 : 0 ≤ r := Nat.zero_le r
    simp only [hle1, hle0, hsub2, ↓reduceIte]
    by_cases h : r ≤ a + M
    · rw [ite_eq_left h, ite_eq_left (hiff.mpr h), hsub1]
    · rw [ite_eq_right h, ite_eq_right (fun hc => h (hiff.mp hc))]
  have hmain := hKL_tp2 (i + 1 + M) (j + 1 + M) 0 1 (by omega) (by omega)
  rw [hshift1 i hij, hshift1 j le_rfl, hshift (i + 1) (by omega), hshift (j + 1) le_rfl] at hmain
  simpa only [mul_comm] using hmain

/-! ## Part 2: Exact Finite-m ULC for I.I.D. Tilted Competing Urns (Conjecture 1 for i.i.d.) -/

/-- Sum of i.i.d. tilted weights over all `a : Fin k → Fin n` landing in a subset `S : Finset (Fin n)`. -/
def subsetAssignSum {n : ℕ} (p : Fin n → ℝ) (w : Fin n → ℕ → ℝ) (S : Finset (Fin n)) (k : ℕ) : ℝ :=
  ∑ a : Fin k → Fin n,
    if ∀ u, a u ∈ S then (∏ u, p (a u)) * ∏ j ∈ S, w j (occupancy a j) else 0

lemma subsetAssignSum_nonneg {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {w : Fin n → ℕ → ℝ} (hw0 : ∀ j k, 0 ≤ w j k) (S : Finset (Fin n)) (k : ℕ) :
    0 ≤ subsetAssignSum p w S k :=
  Finset.sum_nonneg fun a _ => by
    split_ifs
    · exact mul_nonneg (Finset.prod_nonneg fun u _ => hp _) (Finset.prod_nonneg fun j _ => hw0 j _)
    · exact le_rfl

/-- Splitting `subsetAssignSum` over a disjoint union `S₁ ∪ S₂` gives the exact binomial convolution! -/
lemma subsetAssignSum_union {n : ℕ} (p : Fin n → ℝ) (w : Fin n → ℕ → ℝ)
    {S₁ S₂ : Finset (Fin n)} (hdisj : Disjoint S₁ S₂) (k : ℕ) :
    subsetAssignSum p w (S₁ ∪ S₂) k =
      binomConv (subsetAssignSum p w S₁) (subsetAssignSum p w S₂) k := by
  classical
  unfold subsetAssignSum binomConv
  rw [← Finset.sum_filter]
  -- Group each assignment `a` by the subset `U = {u : Fin k | a u ∈ S₁}`!
  let toSub (a : Fin k → Fin n) : Finset (Fin k) := Finset.univ.filter fun u => a u ∈ S₁
  have hfiber (U : Finset (Fin k)) :
      (∑ a ∈ (Finset.univ.filter fun a : Fin k → Fin n => ∀ u, a u ∈ S₁ ∪ S₂).filter
          (fun a => toSub a = U),
        (∏ u, p (a u)) * ∏ j ∈ S₁ ∪ S₂, w j (occupancy a j)) =
      (∑ a₁ : Fin U.card → Fin n,
        if ∀ u, a₁ u ∈ S₁ then (∏ u, p (a₁ u)) * ∏ j ∈ S₁, w j (occupancy a₁ j) else 0) *
      (∑ a₂ : Fin (k - U.card) → Fin n,
        if ∀ u, a₂ u ∈ S₂ then (∏ u, p (a₂ u)) * ∏ j ∈ S₂, w j (occupancy a₂ j) else 0) := by
    let e₁ : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (by simp)).symm
    let e₂ : Fin (k - U.card) ≃ (Uᶜ : Finset (Fin k)) :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    -- Biject `(a₁, a₂)` with assignments `a` having `toSub a = U` and landing in `S₁ ∪ S₂`
    let combine (a₁ : Fin U.card → Fin n) (a₂ : Fin (k - U.card) → Fin n) : Fin k → Fin n :=
      fun u => if hu : u ∈ U then a₁ (e₁.symm ⟨u, hu⟩) else a₂ (e₂.symm ⟨u, Finset.mem_compl.mpr hu⟩)
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => combine p.1 p.2) ?_ ?_ ?_ ?_
    · rintro ⟨a₁, a₂⟩ hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨fun u => ?_, ?_⟩
      · dsimp only [combine]; split_ifs with hu
        · exact Finset.mem_union_left _ (hp.1 _)
        · exact Finset.mem_union_right _ (hp.2 _)
      · ext u; simp only [toSub, Finset.mem_filter, Finset.mem_univ, true_and, combine]
        split_ifs with hu
        · simp [hu, hp.1]
        · have hnot : a₂ (e₂.symm ⟨u, Finset.mem_compl.mpr hu⟩) ∉ S₁ :=
            fun hc => Finset.disjoint_left.mp hdisj hc (hp.2 _)
          simp [hu, hnot]
    · rintro ⟨a₁, a₂⟩ hp ⟨b₁, b₂⟩ hq heq
      refine Prod.ext (funext fun u => ?_) (funext fun u => ?_)
      · have := congrFun heq (e₁ u).1
        simp only [combine, (e₁ u).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply] at this
        exact this
      · have hnot : (e₂ u).1 ∉ U := Finset.mem_compl.mp (e₂ u).2
        have := congrFun heq (e₂ u).1
        simp only [combine, hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply] at this
        exact this
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨(fun t => a (e₁ t).1, fun t => a (e₂ t).1), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun t => ?_, fun t => ?_⟩
        · have hmem : (e₁ t).1 ∈ toSub a := by rw [ha.2]; exact (e₁ t).2
          exact (Finset.mem_filter.mp hmem).2
        · have hnot : (e₂ t).1 ∉ toSub a := by rw [ha.2]; exact Finset.mem_compl.mp (e₂ t).2
          have hnot1 : a (e₂ t).1 ∉ S₁ := fun hc => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
          exact (Finset.mem_union.mp (ha.1 _)).resolve_left hnot1
      · funext u; dsimp only [combine]; split_ifs with hu
        · simp
        · simp
    · rintro ⟨a₁, a₂⟩ hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hp_prod : (∏ u : Fin k, p (combine a₁ a₂ u)) =
          (∏ t : Fin U.card, p (a₁ t)) * (∏ t : Fin (k - U.card), p (a₂ t)) := by
        rw [← Finset.prod_mul_prod_compl U]
        congr 1
        · rw [← Finset.prod_coe_sort U, ← Equiv.prod_comp e₁]
          apply Finset.prod_congr rfl; intro t _
          simp [combine, (e₁ t).2]
        · rw [← Finset.prod_coe_sort Uᶜ, ← Equiv.prod_comp e₂]
          apply Finset.prod_congr rfl; intro t _
          have hnot : (e₂ t).1 ∉ U := Finset.mem_compl.mp (e₂ t).2
          simp [combine, hnot]
      have hocc1 (j : Fin n) (hj : j ∈ S₁) : occupancy (combine a₁ a₂) j = occupancy a₁ j := by
        unfold occupancy
        refine Finset.card_bij (fun u hu => e₁.symm ⟨u, ?_⟩) ?_ ?_ ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, combine] at hu
          by_contra hnot
          rw [dite_eq_right hnot] at hu
          exact Finset.disjoint_left.mp hdisj (hu ▸ hj) (hp.2 _)
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, combine] at hu ⊢
          have huU : u ∈ U := by
            by_contra hnot
            rw [dite_eq_right hnot] at hu
            exact Finset.disjoint_left.mp hdisj (hu ▸ hj) (hp.2 _)
          simpa [huU] using hu
        · intro u₁ _ u₂ _ heq
          have := e₁.symm.injective heq
          exact congrArg Subtype.val this
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          refine ⟨(e₁ t).1, ?_, by simp⟩
          simp [combine, (e₁ t).2, ht]
      have hocc2 (j : Fin n) (hj : j ∈ S₂) : occupancy (combine a₁ a₂) j = occupancy a₂ j := by
        unfold occupancy
        refine Finset.card_bij (fun u hu => e₂.symm ⟨u, Finset.mem_compl.mpr ?_⟩) ?_ ?_ ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, combine] at hu
          intro huU
          rw [dite_eq_left huU] at hu
          exact Finset.disjoint_left.mp hdisj (hu ▸ hp.1 _) hj
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, combine] at hu ⊢
          have huU : u ∉ U := by
            intro huU
            rw [dite_eq_left huU] at hu
            exact Finset.disjoint_left.mp hdisj (hu ▸ hp.1 _) hj
          simpa [huU] using hu
        · intro u₁ _ u₂ _ heq
          have := e₂.symm.injective heq
          exact congrArg Subtype.val this
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          have hnot : (e₂ t).1 ∉ U := Finset.mem_compl.mp (e₂ t).2
          refine ⟨(e₂ t).1, ?_, by simp⟩
          simp [combine, hnot, ht]
      rw [hp_prod, Finset.prod_union hdisj]
      have hw1 : (∏ j ∈ S₁, w j (occupancy (combine a₁ a₂) j)) = ∏ j ∈ S₁, w j (occupancy a₁ j) :=
        Finset.prod_congr rfl fun j hj => by rw [hocc1 j hj]
      have hw2 : (∏ j ∈ S₂, w j (occupancy (combine a₁ a₂) j)) = ∏ j ∈ S₂, w j (occupancy a₂ j) :=
        Finset.prod_congr rfl fun j hj => by rw [hocc2 j hj]
      rw [hw1, hw2]; ring
  rw [← Finset.sum_fiberwise_of_maps_to (g := toSub) (t := Finset.univ)]
  · simp_rw [hfiber]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (k + 1))]
    · apply Finset.sum_congr rfl; intro r hr
      have hcard_eq : (Finset.univ.filter fun U : Finset (Fin k) => U.card = r).card =
          Nat.choose k r := by
        have h : (Finset.univ.filter fun U : Finset (Fin k) => U.card = r) =
            Finset.powersetCard r Finset.univ := by
          ext U; simp [Finset.mem_powersetCard]
        rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl (fun U hU => by rw [(Finset.mem_filter.mp hU).2])]
      rw [Finset.sum_const, nsmul_eq_mul, hcard_eq]; ring
    · intro U _
      simp only [Finset.mem_range]
      exact Nat.lt_succ_of_le (by simpa using Finset.card_le_univ U)
  · intro _ _; exact Finset.mem_univ _

lemma subsetAssignSum_ordered {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {w : Fin n → ℕ → ℝ} (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (S : Finset (Fin n)) : Ordered (subsetAssignSum p w S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have heq : subsetAssignSum p w ∅ = fun k => if k = 0 then (1 : ℝ) else 0 := by
      funext k; unfold subsetAssignSum
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        apply Finset.sum_eq_zero; intro a _
        simp
    rw [heq]; exact ordered_singleton 0
  | insert j S hj ih =>
    have hdisj : Disjoint {j} S := Finset.disjoint_singleton_left.mpr hj
    have hunion : insert j S = {j} ∪ S := by ext x; simp
    rw [hunion]
    have heq : subsetAssignSum p w ({j} ∪ S) =
        binomConv (subsetAssignSum p w {j}) (subsetAssignSum p w S) :=
      funext fun k => subsetAssignSum_union p w hdisj k
    rw [heq]
    have hsing : subsetAssignSum p w {j} = fun k => (p j) ^ k * w j k := by
      funext k; unfold subsetAssignSum
      rw [Finset.sum_eq_single (fun _ => j)]
      · have hocc : occupancy (fun _ : Fin k => j) j = k := by simp [occupancy]
        simp only [Finset.mem_singleton, implies_true, ↓reduceIte, hocc, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, Finset.prod_singleton]
      · intro a _ hne
        have hnot : ¬ (∀ u, a u ∈ ({j} : Finset (Fin n))) := by
          intro hall; apply hne; funext u; exact Finset.mem_singleton.mp (hall u)
        simp only [hnot, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsing_ord : Ordered (subsetAssignSum p w {j}) := by
      rw [hsing]
      exact ordered_mul (fun k => pow_nonneg (hp j) k) (hw0 j) (ordered_pow (p j)) (hw j)
    exact ordered_binom_conv (subsetAssignSum_nonneg hp hw0 {j}) (subsetAssignSum_nonneg hp hw0 S)
      hsing_ord ih

/-- **Conjecture 1 Resolved for All I.I.D. Tilted Competing Urns (No Lorentzian Polynomials!)**:
For any i.i.d. probabilities `p : Fin n → ℝ` and any product `Ordered` occupancy weights `w`,
the marginal count law at every urn `v` satisfies **exact finite-`m` ULC**:
`k ↦ marginalMass (fun _ => p) w v k / Nat.choose m k` is `Ordered`! -/
theorem iid_exact_finite_m_ulc {m n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (v : Fin n) :
    Ordered (fun k => marginalMass (fun _ : Fin m => p) w v k / (Nat.choose m k : ℝ)) := by
  classical
  -- Factor `marginalMass (fun _ => p) w v k = C(m, k) * (p v ^ k * w v k) * subsetAssignSum p w (univ.erase v) (m - k)`!
  have hfac (k : ℕ) (hk : k ≤ m) :
      marginalMass (fun _ : Fin m => p) w v k =
      (Nat.choose m k : ℝ) * ((p v) ^ k * w v k) *
        subsetAssignSum p w (Finset.univ.erase v) (m - k) := by
    let S₁ : Finset (Fin n) := {v}
    let S₂ : Finset (Fin n) := Finset.univ.erase v
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase v _)
    have hunion : S₁ ∪ S₂ = Finset.univ := by
      ext j; simp only [S₁, S₂, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase,
        Finset.mem_univ, and_true, iff_true]; exact eq_or_ne j v
    unfold marginalMass
    rw [← Finset.sum_filter]
    -- Group assignments with `occupancy a v = k` by `U = {u | a u = v}` (which has card `k`!)
    let toU (a : Fin m → Fin n) : Finset (Fin m) := Finset.univ.filter fun u => a u = v
    have hfiber (U : Finset (Fin m)) (hUc : U.card = k) :
        (∑ a ∈ (Finset.univ.filter fun a : Fin m → Fin n => occupancy a v = k).filter
            (fun a => toU a = U), mass (fun _ : Fin m => p) w a) =
        ((p v) ^ k * w v k) * subsetAssignSum p w S₂ (m - k) := by
      let e₂ : Fin (m - k) ≃ (Uᶜ : Finset (Fin m)) :=
        (Fintype.equivFinOfCardEq (by simp [hUc])).symm
      let build (a₂ : Fin (m - k) → Fin n) : Fin m → Fin n :=
        fun u => if hu : u ∈ U then v else a₂ (e₂.symm ⟨u, Finset.mem_compl.mpr hu⟩)
      unfold subsetAssignSum
      rw [← Finset.sum_filter, Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun a₂ _ => build a₂) ?_ ?_ ?_ ?_
      · intro a₂ ha₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₂ ⊢
        have htoU : toU (build a₂) = U := by
          ext u; simp only [toU, Finset.mem_filter, Finset.mem_univ, true_and, build]
          split_ifs with hu
          · simp [hu]
          · have hne : a₂ (e₂.symm ⟨u, Finset.mem_compl.mpr hu⟩) ≠ v :=
              (Finset.mem_erase.mp (ha₂ _)).1
            simp [hu, hne]
        exact ⟨by unfold occupancy; change (toU (build a₂)).card = k; rw [htoU, hUc], htoU⟩
      · intro a₂ _ b₂ _ heq
        funext t
        have hnot : (e₂ t).1 ∉ U := Finset.mem_compl.mp (e₂ t).2
        have := congrFun heq (e₂ t).1
        simp only [build, hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply] at this
        exact this
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        refine ⟨fun t => a (e₂ t).1, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro t
          have hnot : (e₂ t).1 ∉ toU a := by rw [ha.2]; exact Finset.mem_compl.mp (e₂ t).2
          have hne : a (e₂ t).1 ≠ v := fun hc => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
          exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        · funext u; dsimp only [build]; split_ifs with hu
          · have : u ∈ toU a := by rw [ha.2]; exact hu
            exact (Finset.mem_filter.mp this).2.symm
          · simp
      · intro a₂ ha₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₂
        unfold mass
        have hp_prod : (∏ u : Fin m, p (build a₂ u)) =
            (p v) ^ k * ∏ t : Fin (m - k), p (a₂ t) := by
          rw [← Finset.prod_mul_prod_compl U]
          congr 1
          · have hcongr : (∏ u ∈ U, p (build a₂ u)) = ∏ _u ∈ U, p v :=
              Finset.prod_congr rfl fun u hu => by simp [build, hu]
            rw [hcongr, Finset.prod_const, hUc]
          · rw [← Finset.prod_coe_sort Uᶜ, ← Equiv.prod_comp e₂]
            apply Finset.prod_congr rfl; intro t _
            have hnot : (e₂ t).1 ∉ U := Finset.mem_compl.mp (e₂ t).2
            simp [build, hnot]
        have hocc_v : occupancy (build a₂) v = k := by
          have hfilt : (Finset.univ.filter fun u : Fin m => build a₂ u = v) = U := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, build]
            split_ifs with hu
            · simp [hu]
            · have hne : a₂ (e₂.symm ⟨u, Finset.mem_compl.mpr hu⟩) ≠ v :=
                (Finset.mem_erase.mp (ha₂ _)).1
              simp [hu, hne]
          unfold occupancy; rw [hfilt, hUc]
        have hocc_other (j : Fin n) (hj : j ∈ S₂) : occupancy (build a₂) j = occupancy a₂ j := by
          have hjv : j ≠ v := (Finset.mem_erase.mp hj).1
          unfold occupancy
          refine Finset.card_bij (fun u hu => e₂.symm ⟨u, Finset.mem_compl.mpr ?_⟩) ?_ ?_ ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, build] at hu
            intro huU; rw [dite_eq_left huU] at hu; exact hjv hu.symm
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, build] at hu ⊢
            have huU : u ∉ U := fun huU => by rw [dite_eq_left huU] at hu; exact hjv hu.symm
            simpa [huU] using hu
          · intro u₁ _ u₂ _ heq; exact congrArg Subtype.val (e₂.symm.injective heq)
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            have hnot : (e₂ t).1 ∉ U := Finset.mem_compl.mp (e₂ t).2
            refine ⟨(e₂ t).1, ?_, by simp⟩
            simp [build, hnot, ht]
        rw [hp_prod, ← Finset.mul_prod_erase Finset.univ (fun j => w j (occupancy (build a₂) j))
          (Finset.mem_univ v), hocc_v]
        have hrest : (∏ j ∈ Finset.univ.erase v, w j (occupancy (build a₂) j)) =
            ∏ j ∈ S₂, w j (occupancy a₂ j) :=
          Finset.prod_congr rfl fun j hj => by rw [hocc_other j hj]
        rw [hrest]; ring
    rw [← Finset.sum_fiberwise_of_maps_to (g := toU) (t := Finset.powersetCard k Finset.univ)]
    · rw [Finset.sum_congr rfl (fun U hU => hfiber U (Finset.mem_powersetCard.mp hU).2)]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      ring
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ha⟩
  -- Now `marginalMass / choose m k = (p v ^ k * w v k) * (if k ≤ m then subsetAssignSum (m - k) else 0)`!
  have hquot :
      (fun k => marginalMass (fun _ : Fin m => p) w v k / (Nat.choose m k : ℝ)) =
      fun k => ((p v) ^ k * w v k) *
        (if k ≤ m then subsetAssignSum p w (Finset.univ.erase v) (m - k) else 0) := by
    funext k
    by_cases hk : k ≤ m
    · rw [ite_eq_left hk, hfac k hk]
      have hpos : (Nat.choose m k : ℝ) ≠ 0 :=
        ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos hk))
      field_simp [hpos]
    · rw [ite_eq_right hk, mul_zero, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, div_zero]
  rw [hquot]
  exact ordered_mul
    (fun k => mul_nonneg (pow_nonneg (hp v) k) (hw0 v k))
    (fun k => by split_ifs <;> [exact subsetAssignSum_nonneg hp hw0 _ _; exact le_rfl])
    (ordered_mul (fun k => pow_nonneg (hp v) k) (hw0 v) (ordered_pow (p v)) (hw v))
    (ordered_rev_trunc (subsetAssignSum_nonneg hp hw0 _)
      (subsetAssignSum_ordered hp hw0 hw _) m)

/-! ## Part 3: Full Resolution of Conjecture 2 — Laminar Block-Sum CNA for I.I.D. Multinomials! -/

/-- A binary laminar tree on urns `Fin n` carrying an `Ordered` weight `w` at every leaf
and an `Ordered` block-sum weight `h` at every internal node.
(Any general laminar family can be binarized by inserting internal nodes with constant weight `1`.) -/
inductive LaminarTree (n : ℕ) where
  | leaf (j : Fin n) (w : ℕ → ℝ)
  | node (h : ℕ → ℝ) (left right : LaminarTree n)

/-- Set of leaf urns beneath a node of a `LaminarTree`. -/
def LaminarTree.leaves {n : ℕ} : LaminarTree n → Finset (Fin n)
  | .leaf j _ => {j}
  | .node _ l r => l.leaves ∪ r.leaves

/-- Admissibility of a `LaminarTree`: disjoint child subtrees and nonnegative `Ordered` weights
at every leaf and internal node. -/
def LaminarTree.Valid {n : ℕ} : LaminarTree n → Prop
  | .leaf _ w => (∀ k, 0 ≤ w k) ∧ Ordered w
  | .node h l r => Disjoint l.leaves r.leaves ∧ (∀ k, 0 ≤ h k) ∧ Ordered h ∧ l.Valid ∧ r.Valid

/-- Product of all leaf and internal-node block-sum weights of `T` evaluated at a count vector `x`. -/
def LaminarTree.weight {n : ℕ} : LaminarTree n → Counts n → ℝ
  | .leaf j w, x => w (x j)
  | .node h l r, x => h (∑ j ∈ l.leaves ∪ r.leaves, x j) * l.weight x * r.weight x

lemma LaminarTree.weight_nonneg {n : ℕ} {T : LaminarTree n} (hT : T.Valid) (x : Counts n) :
    0 ≤ T.weight x := by
  induction T with
  | leaf j w => exact hT.1 (x j)
  | node h l r ihl ihr =>
    exact mul_nonneg (mul_nonneg (hT.2.1 _) (ihl hT.2.2.2.1)) (ihr hT.2.2.2.2)

lemma LaminarTree.weight_congr {n : ℕ} (T : LaminarTree n) {x y : Counts n}
    (h : ∀ j ∈ T.leaves, x j = y j) : T.weight x = T.weight y := by
  induction T with
  | leaf j w =>
    simp only [LaminarTree.weight]
    rw [h j (Finset.mem_singleton_self j)]
  | node fn l r ihl ihr =>
    simp only [LaminarTree.weight]
    have hsum : (∑ j ∈ l.leaves ∪ r.leaves, x j) = ∑ j ∈ l.leaves ∪ r.leaves, y j :=
      Finset.sum_congr rfl fun j hj => h j hj
    rw [hsum, ihl (fun j hj => h j (Finset.mem_union_left _ hj)),
        ihr (fun j hj => h j (Finset.mem_union_right _ hj))]

/-- Update a single leaf `j₀`'s weight inside `T` by multiplying by `mult : ℕ → ℝ`. -/
def LaminarTree.mulLeaf {n : ℕ} (j₀ : Fin n) (mult : ℕ → ℝ) : LaminarTree n → LaminarTree n
  | .leaf j w => .leaf j (if j = j₀ then fun k => w k * mult k else w)
  | .node h l r => .node h (l.mulLeaf j₀ mult) (r.mulLeaf j₀ mult)

lemma LaminarTree.leaves_mulLeaf {n : ℕ} (j₀ : Fin n) (mult : ℕ → ℝ) (T : LaminarTree n) :
    (T.mulLeaf j₀ mult).leaves = T.leaves := by
  induction T with
  | leaf j w => rfl
  | node h l r ihl ihr => simp [LaminarTree.mulLeaf, LaminarTree.leaves, ihl, ihr]

lemma LaminarTree.valid_mulLeaf {n : ℕ} {T : LaminarTree n} (hT : T.Valid)
    (j₀ : Fin n) {mult : ℕ → ℝ} (hm0 : ∀ k, 0 ≤ mult k) (hm : Ordered mult) :
    (T.mulLeaf j₀ mult).Valid := by
  induction T with
  | leaf j w =>
    dsimp only [LaminarTree.mulLeaf, LaminarTree.Valid]
    split_ifs
    · exact ⟨fun k => mul_nonneg (hT.1 k) (hm0 k), ordered_mul hT.1 hm0 hT.2 hm⟩
    · exact hT
  | node h l r ihl ihr =>
    refine ⟨?_, hT.2.1, hT.2.2.1, ihl hT.2.2.2.1, ihr hT.2.2.2.2⟩
    simpa [LaminarTree.leaves_mulLeaf] using hT.1

lemma LaminarTree.weight_mulLeaf {n : ℕ} {T : LaminarTree n} (hT : T.Valid)
    (j₀ : Fin n) (mult : ℕ → ℝ) (x : Counts n) :
    (T.mulLeaf j₀ mult).weight x = if j₀ ∈ T.leaves then T.weight x * mult (x j₀) else T.weight x := by
  induction T with
  | leaf j w =>
    simp only [LaminarTree.mulLeaf, LaminarTree.weight, LaminarTree.leaves, Finset.mem_singleton]
    by_cases h : j = j₀
    · subst h; simp
    · have h' : j₀ ≠ j := Ne.symm h
      simp [h, h']
  | node fn l r ihl ihr =>
    simp only [LaminarTree.mulLeaf, LaminarTree.weight, LaminarTree.leaves,
      LaminarTree.leaves_mulLeaf, Finset.mem_union]
    rw [ihl hT.2.2.2.1, ihr hT.2.2.2.2]
    by_cases hl : j₀ ∈ l.leaves
    · have hr : j₀ ∉ r.leaves := Finset.disjoint_left.mp hT.1 hl
      simp only [hl, hr, true_or, ↓reduceIte]; ring
    · by_cases hr : j₀ ∈ r.leaves
      · simp only [hl, hr, or_true, ↓reduceIte]; ring
      · simp only [hl, hr, or_self, ↓reduceIte]

/-- I.I.D. multinomial mass with arbitrary laminar tree weights `T`. -/
def laminarMass {m n : ℕ} (p : Fin n → ℝ) (T : LaminarTree n) (a : Fin m → Fin n) : ℝ :=
  (∏ u, p (a u)) * T.weight (occupancy a)

/-- Subtree assignment sum over `a : Fin k → Fin n` landing in `T.leaves`. -/
def treeAssignSum {n : ℕ} (p : Fin n → ℝ) (T : LaminarTree n) (k : ℕ) : ℝ :=
  ∑ a : Fin k → Fin n, if ∀ u, a u ∈ T.leaves then laminarMass p T a else 0

/-- Subtree leaf kernel: sum over `a : Fin k → Fin n` landing in `T.leaves` with `occupancy a v = i`. -/
def treeLeafKernel {n : ℕ} (p : Fin n → ℝ) (T : LaminarTree n) (v : Fin n) (k i : ℕ) : ℝ :=
  ∑ a : Fin k → Fin n,
    if (∀ u, a u ∈ T.leaves) ∧ occupancy a v = i then laminarMass p T a else 0

/-- Subtree pair cell: sum over `a : Fin k → Fin n` landing in `T.leaves` with `B_u = i ∧ B_v = j`. -/
def treePairCell {n : ℕ} (p : Fin n → ℝ) (T : LaminarTree n) (u v : Fin n) (k i j : ℕ) : ℝ :=
  ∑ a : Fin k → Fin n,
    if (∀ r, a r ∈ T.leaves) ∧ occupancy a u = i ∧ occupancy a v = j then laminarMass p T a else 0

lemma treeAssignSum_nonneg {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {T : LaminarTree n} (hT : T.Valid) (k : ℕ) : 0 ≤ treeAssignSum p T k :=
  Finset.sum_nonneg fun a _ => by
    split_ifs
    · exact mul_nonneg (Finset.prod_nonneg fun u _ => hp _) (LaminarTree.weight_nonneg hT _)
    · exact le_rfl

/-- Master splitting lemma for a binary laminar node `node h l r`:
summing any predicate `P : Counts n → Prop` (depending on counts inside `l.leaves` and `r.leaves`
independently via `P₁` and `P₂`) splits as a binomial convolution! -/
private lemma node_split_sum {n : ℕ} (p : Fin n → ℝ) (h : ℕ → ℝ) (l r : LaminarTree n)
    (hdisj : Disjoint l.leaves r.leaves) (k : ℕ)
    (P₁ P₂ : Counts n → Prop) [DecidablePred P₁] [DecidablePred P₂]
    (hP₁ : ∀ x y, (∀ j ∈ l.leaves, x j = y j) → (P₁ x ↔ P₁ y))
    (hP₂ : ∀ x y, (∀ j ∈ r.leaves, x j = y j) → (P₂ x ↔ P₂ y)) :
    (∑ a : Fin k → Fin n,
      if (∀ u, a u ∈ (LaminarTree.node h l r).leaves) ∧ P₁ (occupancy a) ∧ P₂ (occupancy a)
      then laminarMass p (.node h l r) a else 0) =
    h k * ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) *
      (∑ a₁ : Fin s → Fin n,
        if (∀ u, a₁ u ∈ l.leaves) ∧ P₁ (occupancy a₁) then laminarMass p l a₁ else 0) *
      (∑ a₂ : Fin (k - s) → Fin n,
        if (∀ u, a₂ u ∈ r.leaves) ∧ P₂ (occupancy a₂) then laminarMass p r a₂ else 0) := by
  classical
  rw [← Finset.sum_filter]
  let toSub (a : Fin k → Fin n) : Finset (Fin k) := Finset.univ.filter fun u => a u ∈ l.leaves
  have hfiber (U : Finset (Fin k)) :
      (∑ a ∈ (Finset.univ.filter fun a : Fin k → Fin n =>
          (∀ u, a u ∈ l.leaves ∪ r.leaves) ∧ P₁ (occupancy a) ∧ P₂ (occupancy a)).filter
          (fun a => toSub a = U), laminarMass p (.node h l r) a) =
      h k * ((∑ a₁ : Fin U.card → Fin n,
          if (∀ u, a₁ u ∈ l.leaves) ∧ P₁ (occupancy a₁) then laminarMass p l a₁ else 0) *
        (∑ a₂ : Fin (k - U.card) → Fin n,
          if (∀ u, a₂ u ∈ r.leaves) ∧ P₂ (occupancy a₂) then laminarMass p r a₂ else 0)) := by
    let e₁ : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (by simp)).symm
    let e₂ : Fin (k - U.card) ≃ (Uᶜ : Finset (Fin k)) :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    let combine (a₁ : Fin U.card → Fin n) (a₂ : Fin (k - U.card) → Fin n) : Fin k → Fin n :=
      fun u => if hu : u ∈ U then a₁ (e₁.symm ⟨u, hu⟩) else a₂ (e₂.symm ⟨u, Finset.mem_compl.mpr hu⟩)
    have hocc1 (a₁ : Fin U.card → Fin n) (a₂ : Fin (k - U.card) → Fin n)
        (h2 : ∀ t, a₂ t ∈ r.leaves) (j : Fin n) (hj : j ∈ l.leaves) :
        occupancy (combine a₁ a₂) j = occupancy a₁ j := by
      unfold occupancy
      refine Finset.card_bij (fun u hu => e₁.symm ⟨u, ?_⟩) ?_ ?_ ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, combine] at hu
        by_contra hnot; rw [dite_eq_right hnot] at hu
        exact Finset.disjoint_left.mp hdisj (hu ▸ hj) (h2 _)
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, combine] at hu ⊢
        have huU : u ∈ U := by
          by_contra hnot; rw [dite_eq_right hnot] at hu
          exact Finset.disjoint_left.mp hdisj (hu ▸ hj) (h2 _)
        simpa [huU] using hu
      · intro u₁ _ u₂ _ heq; exact congrArg Subtype.val (e₁.symm.injective heq)
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact ⟨(e₁ t).1, by simp [combine, (e₁ t).2, ht], by simp⟩
    have hocc2 (a₁ : Fin U.card → Fin n) (a₂ : Fin (k - U.card) → Fin n)
        (h1 : ∀ t, a₁ t ∈ l.leaves) (j : Fin n) (hj : j ∈ r.leaves) :
        occupancy (combine a₁ a₂) j = occupancy a₂ j := by
      unfold occupancy
      refine Finset.card_bij (fun u hu => e₂.symm ⟨u, Finset.mem_compl.mpr ?_⟩) ?_ ?_ ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, combine] at hu
        intro huU; rw [dite_eq_left huU] at hu
        exact Finset.disjoint_left.mp hdisj (hu ▸ h1 _) hj
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, combine] at hu ⊢
        have huU : u ∉ U := fun huU => by
          rw [dite_eq_left huU] at hu; exact Finset.disjoint_left.mp hdisj (hu ▸ h1 _) hj
        simpa [huU] using hu
      · intro u₁ _ u₂ _ heq; exact congrArg Subtype.val (e₂.symm.injective heq)
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have hnot : (e₂ t).1 ∉ U := Finset.mem_compl.mp (e₂ t).2
        exact ⟨(e₂ t).1, by simp [combine, hnot, ht], by simp⟩
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_mul]
    have hprod_sum :
        h k * (∑ a₁ ∈ Finset.univ.filter (fun a₁ : Fin U.card → Fin n => (∀ u, a₁ u ∈ l.leaves) ∧ P₁ (occupancy a₁)),
          laminarMass p l a₁ *
          ∑ a₂ ∈ Finset.univ.filter (fun a₂ : Fin (k - U.card) → Fin n => (∀ u, a₂ u ∈ r.leaves) ∧ P₂ (occupancy a₂)),
            laminarMass p r a₂) =
        ∑ q ∈ (Finset.univ.filter (fun a₁ : Fin U.card → Fin n => (∀ u, a₁ u ∈ l.leaves) ∧ P₁ (occupancy a₁))) ×ˢ
              (Finset.univ.filter (fun a₂ : Fin (k - U.card) → Fin n => (∀ u, a₂ u ∈ r.leaves) ∧ P₂ (occupancy a₂))),
          h k * (laminarMass p l q.1 * laminarMass p r q.2) := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
    rw [hprod_sum]
    symm
    refine Finset.sum_bij (fun q _ => combine q.1 q.2) ?_ ?_ ?_ ?_
    · rintro ⟨a₁, a₂⟩ hq
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      refine ⟨⟨fun u => ?_, ?_, ?_⟩, ?_⟩
      · dsimp only [combine]; split_ifs with hu
        · exact Finset.mem_union_left _ (hq.1.1 _)
        · exact Finset.mem_union_right _ (hq.2.1 _)
      · exact (hP₁ _ _ (hocc1 a₁ a₂ hq.2.1)).mpr hq.1.2
      · exact (hP₂ _ _ (hocc2 a₁ a₂ hq.1.1)).mpr hq.2.2
      · ext u; simp only [toSub, Finset.mem_filter, Finset.mem_univ, true_and, combine]
        split_ifs with hu
        · simp [hu, hq.1.1]
        · have hnot : a₂ (e₂.symm ⟨u, Finset.mem_compl.mpr hu⟩) ∉ l.leaves :=
            fun hc => Finset.disjoint_left.mp hdisj hc (hq.2.1 _)
          simp [hu, hnot]
    · rintro ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _ heq
      refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
      · have := congrFun heq (e₁ t).1
        simp only [combine, (e₁ t).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply] at this
        exact this
      · have hnot : (e₂ t).1 ∉ U := Finset.mem_compl.mp (e₂ t).2
        have := congrFun heq (e₂ t).1
        simp only [combine, hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply] at this
        exact this
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      let a₁ : Fin U.card → Fin n := fun t => a (e₁ t).1
      let a₂ : Fin (k - U.card) → Fin n := fun t => a (e₂ t).1
      have ha_eq : combine a₁ a₂ = a := by
        funext u; dsimp only [combine, a₁, a₂]; split_ifs <;> simp
      have h1 : ∀ t, a₁ t ∈ l.leaves := fun t => by
        have hmem : (e₁ t).1 ∈ toSub a := by rw [ha.2]; exact (e₁ t).2
        exact (Finset.mem_filter.mp hmem).2
      have h2 : ∀ t, a₂ t ∈ r.leaves := fun t => by
        have hnot : (e₂ t).1 ∉ toSub a := by rw [ha.2]; exact Finset.mem_compl.mp (e₂ t).2
        have hnot1 : a (e₂ t).1 ∉ l.leaves := fun hc => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
        exact (Finset.mem_union.mp (ha.1.1 _)).resolve_left hnot1
      refine ⟨(a₁, a₂), ?_, ha_eq⟩
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩⟩
      · exact (hP₁ _ _ (by intro j hj; rw [← ha_eq]; exact hocc1 a₁ a₂ h2 j hj)).mp ha.1.2.1
      · exact (hP₂ _ _ (by intro j hj; rw [← ha_eq]; exact hocc2 a₁ a₂ h1 j hj)).mp ha.1.2.2
    · rintro ⟨a₁, a₂⟩ hq
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      unfold laminarMass
      simp only [LaminarTree.weight]
      have hp_prod : (∏ u : Fin k, p (combine a₁ a₂ u)) =
          (∏ t : Fin U.card, p (a₁ t)) * (∏ t : Fin (k - U.card), p (a₂ t)) := by
        rw [← Finset.prod_mul_prod_compl U]
        congr 1
        · rw [← Finset.prod_coe_sort U, ← Equiv.prod_comp e₁]
          apply Finset.prod_congr rfl; intro t _; simp [combine, (e₁ t).2]
        · rw [← Finset.prod_coe_sort Uᶜ, ← Equiv.prod_comp e₂]
          apply Finset.prod_congr rfl; intro t _
          have hnot : (e₂ t).1 ∉ U := Finset.mem_compl.mp (e₂ t).2
          simp [combine, hnot]
      have hsum_occ : (∑ j ∈ l.leaves ∪ r.leaves, occupancy (combine a₁ a₂) j) = k := by
        trans (∑ j : Fin n, occupancy (combine a₁ a₂) j)
        · apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hjnot
          unfold occupancy; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u _ heq
          apply hjnot; rw [← heq]; dsimp only [combine]; split_ifs
          · exact Finset.mem_union_left _ (hq.1.1 _)
          · exact Finset.mem_union_right _ (hq.2.1 _)
        · exact total_occupancy (combine a₁ a₂)
      rw [hp_prod, hsum_occ, l.weight_congr (hocc1 a₁ a₂ hq.2.1),
          r.weight_congr (hocc2 a₁ a₂ hq.1.1)]
      ring
  have hfilt_eq :
      (Finset.univ.filter fun a : Fin k → Fin n =>
        (∀ u, a u ∈ (LaminarTree.node h l r).leaves) ∧ P₁ (occupancy a) ∧ P₂ (occupancy a)) =
      Finset.univ.filter fun a : Fin k → Fin n =>
        (∀ u, a u ∈ l.leaves ∪ r.leaves) ∧ P₁ (occupancy a) ∧ P₂ (occupancy a) := by
    ext a; simp [LaminarTree.leaves]
  rw [hfilt_eq, ← Finset.sum_fiberwise_of_maps_to (g := toSub) (t := Finset.univ)]
  · simp_rw [hfiber]
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (k + 1))]
    · apply Finset.sum_congr rfl; intro s hs
      have hcard_eq : (Finset.univ.filter fun U : Finset (Fin k) => U.card = s).card =
          Nat.choose k s := by
        have h' : (Finset.univ.filter fun U : Finset (Fin k) => U.card = s) =
            Finset.powersetCard s Finset.univ := by ext U; simp [Finset.mem_powersetCard]
        rw [h', Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl (fun U hU => by rw [(Finset.mem_filter.mp hU).2])]
      rw [Finset.sum_const, nsmul_eq_mul, hcard_eq]; ring
    · intro U _
      simp only [Finset.mem_range]
      exact Nat.lt_succ_of_le (by simpa using Finset.card_le_univ U)
  · intro _ _; exact Finset.mem_univ _

lemma treeAssignSum_node {n : ℕ} (p : Fin n → ℝ) (h : ℕ → ℝ) (l r : LaminarTree n)
    (hdisj : Disjoint l.leaves r.leaves) (k : ℕ) :
    treeAssignSum p (.node h l r) k = h k * binomConv (treeAssignSum p l) (treeAssignSum p r) k := by
  have hs := node_split_sum p h l r hdisj k (fun _ => True) (fun _ => True)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
  simpa only [treeAssignSum, binomConv, and_true] using hs

/-- Every valid `LaminarTree` has `Ordered` subtree assignment sums (by Walkup's Theorem!). -/
lemma treeAssignSum_ordered {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {T : LaminarTree n} (hT : T.Valid) : Ordered (treeAssignSum p T) := by
  induction T with
  | leaf j w =>
    have heq : treeAssignSum p (.leaf j w) = fun k => (p j) ^ k * w k := by
      funext k; unfold treeAssignSum laminarMass
      simp only [LaminarTree.leaves, LaminarTree.weight]
      rw [Finset.sum_eq_single (fun _ => j)]
      · have hocc : occupancy (fun _ : Fin k => j) j = k := by simp [occupancy]
        simp only [Finset.mem_singleton, implies_true, ↓reduceIte, hocc, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
      · intro a _ hne
        have hnot : ¬ (∀ u, a u ∈ ({j} : Finset (Fin n))) := fun h =>
          hne (funext fun u => Finset.mem_singleton.mp (h u))
        simp only [hnot, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]
    exact ordered_mul (fun k => pow_nonneg (hp j) k) hT.1 (ordered_pow (p j)) hT.2
  | node h l r ihl ihr =>
    have heq : treeAssignSum p (.node h l r) =
        fun k => h k * binomConv (treeAssignSum p l) (treeAssignSum p r) k :=
      funext fun k => treeAssignSum_node p h l r hT.1 k
    rw [heq]
    exact ordered_mul hT.2.1
      (binomConv_nonneg (treeAssignSum_nonneg hp hT.2.2.2.1) (treeAssignSum_nonneg hp hT.2.2.2.2))
      hT.2.2.1
      (ordered_binom_conv (treeAssignSum_nonneg hp hT.2.2.2.1) (treeAssignSum_nonneg hp hT.2.2.2.2)
        (ihl hT.2.2.2.1) (ihr hT.2.2.2.2))

/-- Helper: `C(k, s) / k! = 1 / (s! * (k - s)!)` for `s ≤ k`. -/
private lemma choose_div_fact (k s : ℕ) (hs : s ≤ k) :
    (Nat.choose k s : ℝ) / (k.factorial : ℝ) =
      (1 / (s.factorial : ℝ)) * (1 / ((k - s).factorial : ℝ)) := by
  have hk : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hsf : (0 : ℝ) < (s.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
  have hks : (0 : ℝ) < ((k - s).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hch : (Nat.choose k s : ℝ) * ((s.factorial : ℝ) * ((k - s).factorial : ℝ)) = (k.factorial : ℝ) := by
    exact_mod_cast (by
      have := Nat.choose_mul_factorial_mul_factorial hs
      linarith : Nat.choose k s * (s.factorial * (k - s).factorial) = k.factorial)
  rw [div_mul_div_comm, one_mul, div_eq_div_iff (ne_of_gt hk) (ne_of_gt (mul_pos hsf hks))]
  linarith

/-- The normalized leaf kernel `(k, i) ↦ treeLeafKernel p T v k i / k!` is `TP2` for every leaf `v ∈ T.leaves`! -/
lemma treeLeafKernel_tp2 {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {T : LaminarTree n} (hT : T.Valid) (v : Fin n) (hv : v ∈ T.leaves) :
    TP2 (fun k i => treeLeafKernel p T v k i / (k.factorial : ℝ)) := by
  induction T with
  | leaf j w =>
    have hjv : v = j := Finset.mem_singleton.mp hv
    subst hjv
    have hdiag (k i : ℕ) :
        treeLeafKernel p (.leaf v w) v k i / (k.factorial : ℝ) =
        if k = i then (p v) ^ k * w k / (k.factorial : ℝ) else 0 := by
      unfold treeLeafKernel laminarMass
      simp only [LaminarTree.leaves, LaminarTree.weight]
      rw [Finset.sum_eq_single (fun _ => v)]
      · have hocc : occupancy (fun _ : Fin k => v) v = k := by simp [occupancy]
        simp only [Finset.mem_singleton, implies_true, hocc, true_and, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        split_ifs <;> ring
      · intro a _ hne
        have hnot : ¬ (∀ u, a u ∈ ({v} : Finset (Fin n))) := fun h =>
          hne (funext fun u => Finset.mem_singleton.mp (h u))
        simp only [hnot, false_and, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hw0 : ∀ k, 0 ≤ w k := hT.1
    intro k₁ k₂ i₁ i₂ hk hi
    dsimp only
    rw [hdiag, hdiag, hdiag, hdiag]
    split_ifs <;> first | exact le_rfl | (exfalso; omega) |
      (simp only [mul_zero, zero_mul]; exact mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg (hp v) _) (hw0 _)) (Nat.cast_nonneg _))
        (div_nonneg (mul_nonneg (pow_nonneg (hp v) _) (hw0 _)) (Nat.cast_nonneg _))) |
      simp
  | node h l r ihl ihr =>
    -- Split by whether `v ∈ l.leaves` or `v ∈ r.leaves`
    rcases Finset.mem_union.mp hv with hvl | hvr
    · -- `v ∈ l.leaves`: express as matrix product of `TP2` step kernel and `TP2` left kernel!
      have hstep_eq (M k i : ℕ) (hkM : k ≤ M) :
          treeLeafKernel p (.node h l r) v k i / (k.factorial : ℝ) =
          ∑ s ∈ Finset.range (M + 1),
            (h k * (if s ≤ k then treeAssignSum p r (k - s) / ((k - s).factorial : ℝ) else 0)) *
            (treeLeafKernel p l v s i / (s.factorial : ℝ)) := by
        have hs := node_split_sum p h l r hT.1 k (fun x => x v = i) (fun _ => True)
          (fun x y hxy => by rw [hxy v hvl]) (fun _ _ _ => Iff.rfl)
        have hker : treeLeafKernel p (.node h l r) v k i =
            h k * ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) *
              treeLeafKernel p l v s i * treeAssignSum p r (k - s) := by
          simpa only [treeLeafKernel, treeAssignSum, and_true] using hs
        rw [hker, mul_div_assoc, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
        simp_rw [← div_eq_mul_inv]
        symm
        rw [← Finset.sum_subset (s₁ := Finset.range (k + 1)) (s₂ := Finset.range (M + 1))
          (by intro s hs'; simp only [Finset.mem_range] at hs' ⊢; omega)]
        · apply Finset.sum_congr rfl; intro s hs'
          have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs')
          rw [ite_eq_left hsk]
          have hch := choose_div_fact k s hsk
          symm
          calc h k * ((Nat.choose k s : ℝ) * treeLeafKernel p l v s i * treeAssignSum p r (k - s) / (k.factorial : ℝ))
              = h k * (((Nat.choose k s : ℝ) / (k.factorial : ℝ)) * treeLeafKernel p l v s i * treeAssignSum p r (k - s)) := by ring
            _ = h k * (((1 / (s.factorial : ℝ)) * (1 / ((k - s).factorial : ℝ))) * treeLeafKernel p l v s i * treeAssignSum p r (k - s)) := by rw [hch]
            _ = h k * (treeAssignSum p r (k - s) / ((k - s).factorial : ℝ)) * (treeLeafKernel p l v s i / (s.factorial : ℝ)) := by ring
        · intro s _ hnot
          have hsk : ¬ (s ≤ k) := by simp only [Finset.mem_range] at hnot; omega
          simp [hsk]
      intro k₁ k₂ i₁ i₂ hk hi
      dsimp only
      rw [hstep_eq k₂ k₁ i₁ hk, hstep_eq k₂ k₂ i₂ le_rfl,
          hstep_eq k₂ k₁ i₂ hk, hstep_eq k₂ k₂ i₁ le_rfl]
      have hAr0 : ∀ d, 0 ≤ treeAssignSum p r d / (d.factorial : ℝ) := fun d =>
        div_nonneg (treeAssignSum_nonneg hp hT.2.2.2.2 d) (Nat.cast_nonneg _)
      have hAr_ord : Ordered (fun d => treeAssignSum p r d / (d.factorial : ℝ)) := by
        have heq : (fun d => treeAssignSum p r d / (d.factorial : ℝ)) =
            fun d => treeAssignSum p r d * (1 / (d.factorial : ℝ)) := by funext d; ring
        rw [heq]
        exact ordered_mul (treeAssignSum_nonneg hp hT.2.2.2.2) (fun _ => by positivity)
          (treeAssignSum_ordered hp hT.2.2.2.2) ordered_inv_factorial
      exact tp2_mul_tp2 (tp2_scale_rows (tp2_sub_ordered hAr0 hAr_ord) hT.2.1)
        (ihl hT.2.2.2.1 hvl) k₂ k₁ k₂ i₁ i₂ hk hi
    · -- `v ∈ r.leaves`: symmetric!
      have hstep_eq (M k i : ℕ) (hkM : k ≤ M) :
          treeLeafKernel p (.node h l r) v k i / (k.factorial : ℝ) =
          ∑ t ∈ Finset.range (M + 1),
            (h k * (if t ≤ k then treeAssignSum p l (k - t) / ((k - t).factorial : ℝ) else 0)) *
            (treeLeafKernel p r v t i / (t.factorial : ℝ)) := by
        have hs := node_split_sum p h l r hT.1 k (fun _ => True) (fun x => x v = i)
          (fun _ _ _ => Iff.rfl) (fun x y hxy => by rw [hxy v hvr])
        have hker : treeLeafKernel p (.node h l r) v k i =
            h k * ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) *
              treeAssignSum p l s * treeLeafKernel p r v (k - s) i := by
          simpa only [treeLeafKernel, treeAssignSum, and_true, true_and] using hs
        -- Reindex `t = k - s`
        have hrev :
            (∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) *
              treeAssignSum p l s * treeLeafKernel p r v (k - s) i) =
            ∑ t ∈ Finset.range (k + 1), (Nat.choose k t : ℝ) *
              treeAssignSum p l (k - t) * treeLeafKernel p r v t i := by
          refine Finset.sum_bij (fun s _ => k - s) ?_ ?_ ?_ ?_
          · intro s hs'; simp only [Finset.mem_range] at hs' ⊢; omega
          · intro s₁ hs₁ s₂ hs₂ heq; simp only [Finset.mem_range] at hs₁ hs₂; omega
          · intro t ht; simp only [Finset.mem_range] at ht
            exact ⟨k - t, Finset.mem_range.mpr (by omega), by omega⟩
          · intro s hs'; simp only [Finset.mem_range] at hs'
            have hsk : s ≤ k := by omega
            rw [Nat.choose_symm hsk, show k - (k - s) = s by omega]
        rw [hker, hrev, mul_div_assoc, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
        simp_rw [← div_eq_mul_inv]
        symm
        rw [← Finset.sum_subset (s₁ := Finset.range (k + 1)) (s₂ := Finset.range (M + 1))
          (by intro t ht'; simp only [Finset.mem_range] at ht' ⊢; omega)]
        · apply Finset.sum_congr rfl; intro t ht'
          have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht')
          rw [ite_eq_left htk]
          have hch := choose_div_fact k t htk
          symm
          calc h k * ((Nat.choose k t : ℝ) * treeAssignSum p l (k - t) * treeLeafKernel p r v t i / (k.factorial : ℝ))
              = h k * (((Nat.choose k t : ℝ) / (k.factorial : ℝ)) * treeAssignSum p l (k - t) * treeLeafKernel p r v t i) := by ring
            _ = h k * (((1 / (t.factorial : ℝ)) * (1 / ((k - t).factorial : ℝ))) * treeAssignSum p l (k - t) * treeLeafKernel p r v t i) := by rw [hch]
            _ = h k * (treeAssignSum p l (k - t) / ((k - t).factorial : ℝ)) * (treeLeafKernel p r v t i / (t.factorial : ℝ)) := by ring
        · intro t _ hnot
          have htk : ¬ (t ≤ k) := by simp only [Finset.mem_range] at hnot; omega
          simp [htk]
      intro k₁ k₂ i₁ i₂ hk hi
      dsimp only
      rw [hstep_eq k₂ k₁ i₁ hk, hstep_eq k₂ k₂ i₂ le_rfl,
          hstep_eq k₂ k₁ i₂ hk, hstep_eq k₂ k₂ i₁ le_rfl]
      have hAl0 : ∀ d, 0 ≤ treeAssignSum p l d / (d.factorial : ℝ) := fun d =>
        div_nonneg (treeAssignSum_nonneg hp hT.2.2.2.1 d) (Nat.cast_nonneg _)
      have hAl_ord : Ordered (fun d => treeAssignSum p l d / (d.factorial : ℝ)) := by
        have heq : (fun d => treeAssignSum p l d / (d.factorial : ℝ)) =
            fun d => treeAssignSum p l d * (1 / (d.factorial : ℝ)) := by funext d; ring
        rw [heq]
        exact ordered_mul (treeAssignSum_nonneg hp hT.2.2.2.1) (fun _ => by positivity)
          (treeAssignSum_ordered hp hT.2.2.2.1) ordered_inv_factorial
      exact tp2_mul_tp2 (tp2_scale_rows (tp2_sub_ordered hAl0 hAl_ord) hT.2.1)
        (ihr hT.2.2.2.2 hvr) k₂ k₁ k₂ i₁ i₂ hk hi

/-- **Key Cross-Leaf RR₂ Theorem on Arbitrary-Depth Laminar Trees**:
For any valid `LaminarTree`, any two distinct leaves `u ≠ v` in `T.leaves`, and any
nonnegative `Ordered` outer count weight `H`, the `H`-weighted joint cell table
`(i, j) ↦ ∑_{k=0}^M H(k) * treePairCell p T u v k i j / k!` is `RR2`! -/
lemma laminar_weighted_pair_rr2 {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {T : LaminarTree n} (hT : T.Valid) (M : ℕ) :
    ∀ (u v : Fin n), u ∈ T.leaves → v ∈ T.leaves → u ≠ v →
      ∀ (H : ℕ → ℝ), (∀ k, 0 ≤ H k) → Ordered H →
        RR2 (fun i j => ∑ k ∈ Finset.range (M + 1), H k * (treePairCell p T u v k i j / (k.factorial : ℝ))) := by
  induction T with
  | leaf w₀ _ =>
    intro u v hu hv huv
    have h1 : u = w₀ := Finset.mem_singleton.mp hu
    have h2 : v = w₀ := Finset.mem_singleton.mp hv
    exact absurd (h1.trans h2.symm) huv
  | node h l r ihl ihr =>
    intro u v hu hv huv H hH0 hH
    let Hh : ℕ → ℝ := fun k => if k ≤ M then H k * h k else 0
    have hHh0 : ∀ k, 0 ≤ Hh k := fun k => by
      dsimp only [Hh]; split_ifs <;> [exact mul_nonneg (hH0 k) (hT.2.1 k); exact le_rfl]
    have hHh_ord : Ordered Hh := by
      have heq : Hh = fun k => if 0 ≤ k ∧ k ≤ M then H k * h k else 0 := by
        funext k; dsimp only [Hh]; simp
      rw [heq]
      exact ordered_restrict_interval (fun k => mul_nonneg (hH0 k) (hT.2.1 k))
        (ordered_mul hH0 hT.2.1 hH hT.2.2.1) 0 M
    rcases Finset.mem_union.mp hu with hul | hur <;> rcases Finset.mem_union.mp hv with hvl | hvr
    · -- Case C: Both `u, v ∈ l.leaves` — absorb `r` into `H'` via `ordered_cross_corr`!
      let H' : ℕ → ℝ := fun s => ∑ t ∈ Finset.range (M + 1), Hh (s + t) * (treeAssignSum p r t / (t.factorial : ℝ))
      have hAr0 : ∀ t, 0 ≤ treeAssignSum p r t / (t.factorial : ℝ) := fun t =>
        div_nonneg (treeAssignSum_nonneg hp hT.2.2.2.2 t) (Nat.cast_nonneg _)
      have hAr_ord : Ordered (fun t => treeAssignSum p r t / (t.factorial : ℝ)) := by
        have heq : (fun t => treeAssignSum p r t / (t.factorial : ℝ)) =
            fun t => treeAssignSum p r t * (1 / (t.factorial : ℝ)) := by funext t; ring
        rw [heq]
        exact ordered_mul (treeAssignSum_nonneg hp hT.2.2.2.2) (fun _ => by positivity)
          (treeAssignSum_ordered hp hT.2.2.2.2) ordered_inv_factorial
      have hH'0 : ∀ s, 0 ≤ H' s := fun s => Finset.sum_nonneg fun t _ => mul_nonneg (hHh0 _) (hAr0 _)
      have hH'_ord : Ordered H' := ordered_cross_corr hHh0 hAr0 hHh_ord hAr_ord M
      have heq_sum (i j : ℕ) :
          (∑ k ∈ Finset.range (M + 1), H k * (treePairCell p (.node h l r) u v k i j / (k.factorial : ℝ))) =
          ∑ s ∈ Finset.range (M + 1), H' s * (treePairCell p l u v s i j / (s.factorial : ℝ)) := by
        have hstep (k : ℕ) (hk : k ∈ Finset.range (M + 1)) :
            H k * (treePairCell p (.node h l r) u v k i j / (k.factorial : ℝ)) =
            ∑ s ∈ Finset.range (k + 1),
              Hh k * (treeAssignSum p r (k - s) / ((k - s).factorial : ℝ)) *
                (treePairCell p l u v s i j / (s.factorial : ℝ)) := by
          have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hs := node_split_sum p h l r hT.1 k (fun x => x u = i ∧ x v = j) (fun _ => True)
            (fun x y hxy => by rw [hxy u hul, hxy v hvl]) (fun _ _ _ => Iff.rfl)
          have hpc : treePairCell p (.node h l r) u v k i j =
              h k * ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) *
                treePairCell p l u v s i j * treeAssignSum p r (k - s) := by
            simpa only [treePairCell, treeAssignSum, and_true] using hs
          rw [hpc, mul_div_assoc, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          simp_rw [← div_eq_mul_inv]
          apply Finset.sum_congr rfl; intro s hs'
          have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs')
          have hch := choose_div_fact k s hsk
          simp only [Hh, hkM, ↓reduceIte]
          calc H k * (h k * ((Nat.choose k s : ℝ) * treePairCell p l u v s i j * treeAssignSum p r (k - s) / (k.factorial : ℝ)))
              = H k * h k * (((Nat.choose k s : ℝ) / (k.factorial : ℝ)) * treePairCell p l u v s i j * treeAssignSum p r (k - s)) := by ring
            _ = H k * h k * (((1 / (s.factorial : ℝ)) * (1 / ((k - s).factorial : ℝ))) * treePairCell p l u v s i j * treeAssignSum p r (k - s)) := by rw [hch]
            _ = H k * h k * (treeAssignSum p r (k - s) / ((k - s).factorial : ℝ)) * (treePairCell p l u v s i j / (s.factorial : ℝ)) := by ring
        rw [Finset.sum_congr rfl hstep]
        -- Reindex `(k, s)` with `s ≤ k ≤ M` to `(s, t)` with `s + t ≤ M`
        dsimp only [H']
        simp_rw [Finset.sum_mul]
        have hLHS :
            (∑ k ∈ Finset.range (M + 1), ∑ s ∈ Finset.range (k + 1),
              Hh k * (treeAssignSum p r (k - s) / ((k - s).factorial : ℝ)) *
                (treePairCell p l u v s i j / (s.factorial : ℝ))) =
            ∑ k ∈ Finset.range (M + 1), ∑ s ∈ Finset.range (M + 1),
              if s ≤ k then Hh k * (treeAssignSum p r (k - s) / ((k - s).factorial : ℝ)) *
                (treePairCell p l u v s i j / (s.factorial : ℝ)) else 0 := by
          apply Finset.sum_congr rfl; intro k hk
          have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext s; simp only [Finset.mem_range, Finset.mem_filter]; omega
        rw [hLHS, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s hs
        have hsM : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [← Finset.sum_filter]
        symm
        rw [← Finset.sum_subset (s₁ := Finset.range (M - s + 1)) (by intro t ht; simp only [Finset.mem_range] at ht ⊢; omega)]
        · refine Finset.sum_bij (fun t _ => s + t) ?_ ?_ ?_ ?_
          · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; omega
          · intro t₁ _ t₂ _ heq; omega
          · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
            exact ⟨k - s, Finset.mem_range.mpr (by omega), by omega⟩
          · intro t _; simp
        · intro t _ hnot
          have hgt : ¬ (s + t ≤ M) := by simp only [Finset.mem_range] at hnot; omega
          simp [Hh, hgt]
      intro i₁ i₂ j₁ j₂ hi hj
      dsimp only
      rw [heq_sum, heq_sum, heq_sum, heq_sum]
      exact ihl hT.2.2.2.1 u v hul hvl huv H' hH'0 hH'_ord i₁ i₂ j₁ j₂ hi hj
    · -- Case A: `u ∈ l.leaves, v ∈ r.leaves` — direct Cauchy–Binet `K_u^T · Hh_add · K_v`!
      let Ku : ℕ → ℕ → ℝ := fun i s => treeLeafKernel p l u s i / (s.factorial : ℝ)
      let Kv : ℕ → ℕ → ℝ := fun t j => treeLeafKernel p r v t j / (t.factorial : ℝ)
      let Hmat : ℕ → ℕ → ℝ := fun s t => Hh (s + t)
      have hKu : TP2 Ku := tp2_transpose (treeLeafKernel_tp2 hp hT.2.2.2.1 u hul)
      have hKv : TP2 Kv := treeLeafKernel_tp2 hp hT.2.2.2.2 v hvr
      have hHmat : RR2 Hmat := rr2_add_ordered hHh0 hHh_ord
      have heq_prod (i j : ℕ) :
          (∑ k ∈ Finset.range (M + 1), H k * (treePairCell p (.node h l r) u v k i j / (k.factorial : ℝ))) =
          ∑ s ∈ Finset.range (M + 1), Ku i s *
            (∑ t ∈ Finset.range (M + 1), Hmat s t * Kv t j) := by
        have hstep (k : ℕ) (hk : k ∈ Finset.range (M + 1)) :
            H k * (treePairCell p (.node h l r) u v k i j / (k.factorial : ℝ)) =
            ∑ s ∈ Finset.range (k + 1),
              Ku i s * (Hmat s (k - s) * Kv (k - s) j) := by
          have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hs := node_split_sum p h l r hT.1 k (fun x => x u = i) (fun x => x v = j)
            (fun x y hxy => by rw [hxy u hul]) (fun x y hxy => by rw [hxy v hvr])
          have hpc : treePairCell p (.node h l r) u v k i j =
              h k * ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) *
                treeLeafKernel p l u s i * treeLeafKernel p r v (k - s) j := by
            simpa only [treePairCell, treeLeafKernel] using hs
          rw [hpc, mul_div_assoc, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          simp_rw [← div_eq_mul_inv]
          apply Finset.sum_congr rfl; intro s hs'
          have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs')
          have hch := choose_div_fact k s hsk
          have hadd : s + (k - s) = k := by omega
          simp only [Ku, Kv, Hmat, hadd, Hh, hkM, ↓reduceIte]
          calc H k * (h k * ((Nat.choose k s : ℝ) * treeLeafKernel p l u s i * treeLeafKernel p r v (k - s) j / (k.factorial : ℝ)))
              = H k * h k * (((Nat.choose k s : ℝ) / (k.factorial : ℝ)) * treeLeafKernel p l u s i * treeLeafKernel p r v (k - s) j) := by ring
            _ = H k * h k * (((1 / (s.factorial : ℝ)) * (1 / ((k - s).factorial : ℝ))) * treeLeafKernel p l u s i * treeLeafKernel p r v (k - s) j) := by rw [hch]
            _ = treeLeafKernel p l u s i / (s.factorial : ℝ) * (H k * h k * (treeLeafKernel p r v (k - s) j / ((k - s).factorial : ℝ))) := by ring
        rw [Finset.sum_congr rfl hstep]
        have hLHS :
            (∑ k ∈ Finset.range (M + 1), ∑ s ∈ Finset.range (k + 1), Ku i s * (Hmat s (k - s) * Kv (k - s) j)) =
            ∑ k ∈ Finset.range (M + 1), ∑ s ∈ Finset.range (M + 1),
              if s ≤ k then Ku i s * (Hmat s (k - s) * Kv (k - s) j) else 0 := by
          apply Finset.sum_congr rfl; intro k hk
          have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext s; simp only [Finset.mem_range, Finset.mem_filter]; omega
        rw [hLHS, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s hs
        have hsM : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [← Finset.sum_filter, Finset.mul_sum]
        symm
        rw [← Finset.sum_subset (s₁ := Finset.range (M - s + 1)) (by intro t ht; simp only [Finset.mem_range] at ht ⊢; omega)]
        · refine Finset.sum_bij (fun t _ => s + t) ?_ ?_ ?_ ?_
          · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; omega
          · intro t₁ _ t₂ _ heq; omega
          · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
            exact ⟨k - s, Finset.mem_range.mpr (by omega), by omega⟩
          · intro t _; simp
        · intro t _ hnot
          have hgt : ¬ (s + t ≤ M) := by simp only [Finset.mem_range] at hnot; omega
          simp [Hmat, Hh, hgt]
      intro i₁ i₂ j₁ j₂ hi hj
      dsimp only
      rw [heq_prod, heq_prod, heq_prod, heq_prod]
      exact tp2_mul_rr2 hKu (rr2_mul_tp2 hHmat hKv M) M i₁ i₂ j₁ j₂ hi hj
    · -- Case B: `u ∈ r.leaves, v ∈ l.leaves` — symmetric to Case A!
      let Kv : ℕ → ℕ → ℝ := fun j s => treeLeafKernel p l v s j / (s.factorial : ℝ)
      let Ku : ℕ → ℕ → ℝ := fun t i => treeLeafKernel p r u t i / (t.factorial : ℝ)
      let Hmat : ℕ → ℕ → ℝ := fun s t => Hh (s + t)
      have hKv : TP2 Kv := tp2_transpose (treeLeafKernel_tp2 hp hT.2.2.2.1 v hvl)
      have hKu : TP2 Ku := treeLeafKernel_tp2 hp hT.2.2.2.2 u hur
      have hHmat : RR2 Hmat := rr2_add_ordered hHh0 hHh_ord
      have heq_prod (i j : ℕ) :
          (∑ k ∈ Finset.range (M + 1), H k * (treePairCell p (.node h l r) u v k i j / (k.factorial : ℝ))) =
          ∑ s ∈ Finset.range (M + 1), Kv j s *
            (∑ t ∈ Finset.range (M + 1), Hmat s t * Ku t i) := by
        have hstep (k : ℕ) (hk : k ∈ Finset.range (M + 1)) :
            H k * (treePairCell p (.node h l r) u v k i j / (k.factorial : ℝ)) =
            ∑ s ∈ Finset.range (k + 1),
              Kv j s * (Hmat s (k - s) * Ku (k - s) i) := by
          have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hs := node_split_sum p h l r hT.1 k (fun x => x v = j) (fun x => x u = i)
            (fun x y hxy => by rw [hxy v hvl]) (fun x y hxy => by rw [hxy u hur])
          have hpc : treePairCell p (.node h l r) u v k i j =
              h k * ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) *
                treeLeafKernel p l v s j * treeLeafKernel p r u (k - s) i := by
            have hswap : treePairCell p (.node h l r) u v k i j =
                ∑ a : Fin k → Fin n,
                  if (∀ q, a q ∈ (LaminarTree.node h l r).leaves) ∧ occupancy a v = j ∧ occupancy a u = i
                  then laminarMass p (.node h l r) a else 0 := by
              unfold treePairCell; apply Finset.sum_congr rfl; intro a _
              congr 1; exact propext (by tauto)
            rw [hswap]; simpa only [treeLeafKernel] using hs
          rw [hpc, mul_div_assoc, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          simp_rw [← div_eq_mul_inv]
          apply Finset.sum_congr rfl; intro s hs'
          have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs')
          have hch := choose_div_fact k s hsk
          have hadd : s + (k - s) = k := by omega
          simp only [Ku, Kv, Hmat, hadd, Hh, hkM, ↓reduceIte]
          calc H k * (h k * ((Nat.choose k s : ℝ) * treeLeafKernel p l v s j * treeLeafKernel p r u (k - s) i / (k.factorial : ℝ)))
              = H k * h k * (((Nat.choose k s : ℝ) / (k.factorial : ℝ)) * treeLeafKernel p l v s j * treeLeafKernel p r u (k - s) i) := by ring
            _ = H k * h k * (((1 / (s.factorial : ℝ)) * (1 / ((k - s).factorial : ℝ))) * treeLeafKernel p l v s j * treeLeafKernel p r u (k - s) i) := by rw [hch]
            _ = treeLeafKernel p l v s j / (s.factorial : ℝ) * (H k * h k * (treeLeafKernel p r u (k - s) i / ((k - s).factorial : ℝ))) := by ring
        rw [Finset.sum_congr rfl hstep]
        have hLHS :
            (∑ k ∈ Finset.range (M + 1), ∑ s ∈ Finset.range (k + 1), Kv j s * (Hmat s (k - s) * Ku (k - s) i)) =
            ∑ k ∈ Finset.range (M + 1), ∑ s ∈ Finset.range (M + 1),
              if s ≤ k then Kv j s * (Hmat s (k - s) * Ku (k - s) i) else 0 := by
          apply Finset.sum_congr rfl; intro k hk
          have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext s; simp only [Finset.mem_range, Finset.mem_filter]; omega
        rw [hLHS, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s hs
        have hsM : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [← Finset.sum_filter, Finset.mul_sum]
        symm
        rw [← Finset.sum_subset (s₁ := Finset.range (M - s + 1)) (by intro t ht; simp only [Finset.mem_range] at ht ⊢; omega)]
        · refine Finset.sum_bij (fun t _ => s + t) ?_ ?_ ?_ ?_
          · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; omega
          · intro t₁ _ t₂ _ heq; omega
          · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
            exact ⟨k - s, Finset.mem_range.mpr (by omega), by omega⟩
          · intro t _; simp
        · intro t _ hnot
          have hgt : ¬ (s + t ≤ M) := by simp only [Finset.mem_range] at hnot; omega
          simp [Hmat, Hh, hgt]
      intro i₁ i₂ j₁ j₂ hi hj
      dsimp only
      rw [heq_prod, heq_prod, heq_prod, heq_prod]
      have hrr := tp2_mul_rr2 hKv (rr2_mul_tp2 hHmat hKu M) M j₁ j₂ i₁ i₂ hj hi
      linarith
    · -- Case D: Both `u, v ∈ r.leaves` — absorb `l` into `H'` via `ordered_cross_corr`!
      let H' : ℕ → ℝ := fun t => ∑ s ∈ Finset.range (M + 1), Hh (t + s) * (treeAssignSum p l s / (s.factorial : ℝ))
      have hAl0 : ∀ s, 0 ≤ treeAssignSum p l s / (s.factorial : ℝ) := fun s =>
        div_nonneg (treeAssignSum_nonneg hp hT.2.2.2.1 s) (Nat.cast_nonneg _)
      have hAl_ord : Ordered (fun s => treeAssignSum p l s / (s.factorial : ℝ)) := by
        have heq : (fun s => treeAssignSum p l s / (s.factorial : ℝ)) =
            fun s => treeAssignSum p l s * (1 / (s.factorial : ℝ)) := by funext s; ring
        rw [heq]
        exact ordered_mul (treeAssignSum_nonneg hp hT.2.2.2.1) (fun _ => by positivity)
          (treeAssignSum_ordered hp hT.2.2.2.1) ordered_inv_factorial
      have hH'0 : ∀ t, 0 ≤ H' t := fun t => Finset.sum_nonneg fun s _ => mul_nonneg (hHh0 _) (hAl0 _)
      have hH'_ord : Ordered H' := ordered_cross_corr hHh0 hAl0 hHh_ord hAl_ord M
      have heq_sum (i j : ℕ) :
          (∑ k ∈ Finset.range (M + 1), H k * (treePairCell p (.node h l r) u v k i j / (k.factorial : ℝ))) =
          ∑ t ∈ Finset.range (M + 1), H' t * (treePairCell p r u v t i j / (t.factorial : ℝ)) := by
        have hstep (k : ℕ) (hk : k ∈ Finset.range (M + 1)) :
            H k * (treePairCell p (.node h l r) u v k i j / (k.factorial : ℝ)) =
            ∑ t ∈ Finset.range (k + 1),
              Hh k * (treeAssignSum p l (k - t) / ((k - t).factorial : ℝ)) *
                (treePairCell p r u v t i j / (t.factorial : ℝ)) := by
          have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hs := node_split_sum p h l r hT.1 k (fun _ => True) (fun x => x u = i ∧ x v = j)
            (fun _ _ _ => Iff.rfl) (fun x y hxy => by rw [hxy u hur, hxy v hvr])
          have hpc : treePairCell p (.node h l r) u v k i j =
              h k * ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) *
                treeAssignSum p l s * treePairCell p r u v (k - s) i j := by
            simpa only [treePairCell, treeAssignSum, true_and, and_true] using hs
          have hrev :
              (∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) *
                treeAssignSum p l s * treePairCell p r u v (k - s) i j) =
              ∑ t ∈ Finset.range (k + 1), (Nat.choose k t : ℝ) *
                treeAssignSum p l (k - t) * treePairCell p r u v t i j := by
            refine Finset.sum_bij (fun s _ => k - s) ?_ ?_ ?_ ?_
            · intro s hs'; simp only [Finset.mem_range] at hs' ⊢; omega
            · intro s₁ hs₁ s₂ hs₂ heq; simp only [Finset.mem_range] at hs₁ hs₂; omega
            · intro t ht; simp only [Finset.mem_range] at ht
              exact ⟨k - t, Finset.mem_range.mpr (by omega), by omega⟩
            · intro s hs'; simp only [Finset.mem_range] at hs'
              rw [Nat.choose_symm (by omega : s ≤ k), show k - (k - s) = s by omega]
          rw [hpc, hrev, mul_div_assoc, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          simp_rw [← div_eq_mul_inv]
          apply Finset.sum_congr rfl; intro t ht'
          have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht')
          have hch := choose_div_fact k t htk
          simp only [Hh, hkM, ↓reduceIte]
          calc H k * (h k * ((Nat.choose k t : ℝ) * treeAssignSum p l (k - t) * treePairCell p r u v t i j / (k.factorial : ℝ)))
              = H k * h k * (((Nat.choose k t : ℝ) / (k.factorial : ℝ)) * treeAssignSum p l (k - t) * treePairCell p r u v t i j) := by ring
            _ = H k * h k * (((1 / (t.factorial : ℝ)) * (1 / ((k - t).factorial : ℝ))) * treeAssignSum p l (k - t) * treePairCell p r u v t i j) := by rw [hch]
            _ = H k * h k * (treeAssignSum p l (k - t) / ((k - t).factorial : ℝ)) * (treePairCell p r u v t i j / (t.factorial : ℝ)) := by ring
        rw [Finset.sum_congr rfl hstep]
        dsimp only [H']
        simp_rw [Finset.sum_mul]
        have hLHS :
            (∑ k ∈ Finset.range (M + 1), ∑ t ∈ Finset.range (k + 1),
              Hh k * (treeAssignSum p l (k - t) / ((k - t).factorial : ℝ)) *
                (treePairCell p r u v t i j / (t.factorial : ℝ))) =
            ∑ k ∈ Finset.range (M + 1), ∑ t ∈ Finset.range (M + 1),
              if t ≤ k then Hh k * (treeAssignSum p l (k - t) / ((k - t).factorial : ℝ)) *
                (treePairCell p r u v t i j / (t.factorial : ℝ)) else 0 := by
          apply Finset.sum_congr rfl; intro k hk
          have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext t; simp only [Finset.mem_range, Finset.mem_filter]; omega
        rw [hLHS, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro t ht
        have htM : t ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        rw [← Finset.sum_filter]
        symm
        rw [← Finset.sum_subset (s₁ := Finset.range (M - t + 1)) (by intro s hs; simp only [Finset.mem_range] at hs ⊢; omega)]
        · refine Finset.sum_bij (fun s _ => t + s) ?_ ?_ ?_ ?_
          · intro s hs; simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢; omega
          · intro s₁ _ s₂ _ heq; omega
          · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
            exact ⟨k - t, Finset.mem_range.mpr (by omega), by omega⟩
          · intro s _; simp
        · intro s _ hnot
          have hgt : ¬ (t + s ≤ M) := by simp only [Finset.mem_range] at hnot; omega
          simp [Hh, hgt]
      intro i₁ i₂ j₁ j₂ hi hj
      dsimp only
      rw [heq_sum, heq_sum, heq_sum, heq_sum]
      exact ihr hT.2.2.2.2 u v hur hvr huv H' hH'0 hH'_ord i₁ i₂ j₁ j₂ hi hj

/-- Cross-urn RR₂ minor for any valid `LaminarTree` covering all of `Fin n`. -/
theorem laminar_cross_urn_rr2 {m n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {T : LaminarTree n} (hT : T.Valid) (hcov : T.leaves = Finset.univ)
    (u v : Fin n) (huv : u ≠ v) :
    RR2 (fun i j => ∑ a : Fin m → Fin n,
      if occupancy a u = i ∧ occupancy a v = j then laminarMass p T a else 0) := by
  let H : ℕ → ℝ := fun k => if k = m then (m.factorial : ℝ) else 0
  have hH0 : ∀ k, 0 ≤ H k := fun k => by dsimp only [H]; split_ifs <;> positivity
  have hH_ord : Ordered H := by
    have heq : H = fun k => (m.factorial : ℝ) * (if k = m then (1 : ℝ) else 0) := by
      funext k; dsimp only [H]; split_ifs <;> ring
    rw [heq]
    exact ordered_mul (fun _ => Nat.cast_nonneg _) (fun _ => by split_ifs <;> norm_num)
      (ordered_const _) (ordered_singleton m)
  have hrr := laminar_weighted_pair_rr2 hp hT m u v
    (by rw [hcov]; exact Finset.mem_univ u) (by rw [hcov]; exact Finset.mem_univ v) huv H hH0 hH_ord
  have heq (i j : ℕ) :
      (∑ k ∈ Finset.range (m + 1), H k * (treePairCell p T u v k i j / (k.factorial : ℝ))) =
      ∑ a : Fin m → Fin n,
        if occupancy a u = i ∧ occupancy a v = j then laminarMass p T a else 0 := by
    rw [Finset.sum_eq_single m]
    · have hpos : (m.factorial : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos m))
      simp only [H, ↓reduceIte]
      rw [mul_div_cancel₀ _ hpos]
      unfold treePairCell
      apply Finset.sum_congr rfl; intro a _
      simp [hcov]
    · intro k _ hne; simp [H, hne]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h
  intro i₁ i₂ j₁ j₂ hi hj
  dsimp only
  have h := hrr i₁ i₂ j₁ j₂ hi hj
  dsimp only at h
  rwa [heq, heq, heq, heq] at h

/-- **Universal Meta-Theorem (`count_NA_of_cross_urn_rr2`)**:
Any family `C` of nonnegative laws on `Fin m → Fin n` that is closed under threshold pinning
(`pin reaches`) and satisfies the two-urn RR₂ minor on every distinct pair `u ≠ v` has
full negative association! (Lifts `HomogeneousAssociation.grouped_association` directly,
mirroring `CountThresholds.count_association`.) -/
theorem count_NA_of_cross_urn_rr2 {m n : ℕ} (C : ((Fin m → Fin n) → ℝ) → Prop)
    (nn : ∀ w, C w → ∀ a, 0 ≤ w a)
    (closed : ∀ w, C w → ∀ i : CountBit m n, ∀ b : Bool, C (pin reaches w i b))
    (hrr2 : ∀ w, C w → ∀ u v : Fin n, u ≠ v →
      RR2 (fun i j => ∑ a : Fin m → Fin n, if occupancy a u = i ∧ occupancy a v = j then w a else 0))
    (w : (Fin m → Fin n) → ℝ) (hw : C w)
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCov w (f ∘ occupancy) (g ∘ occupancy) := by
  -- Helper defs matching `CountThresholds`
  let occ_le (a : Fin m → Fin n) (j : Fin n) : occupancy a j ≤ m := by
    simpa [occupancy] using Finset.card_filter_le Finset.univ (fun u => a u = j)
  let level (a : Fin m → Fin n) (j : Fin n) : Fin (m + 1) :=
    ⟨occupancy a j, Nat.lt_succ_of_le (occ_le a j)⟩
  let slice (q : (Fin m → Fin n) → ℝ) (u : Fin n) (k : Fin (m + 1)) (a : Fin m → Fin n) : ℝ :=
    if level a u = k then q a else 0
  let side (t : Fin m) (b : Bool) : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun k => decide (t.val < k.val) = b
  let others (u : Fin n) : Finset (CountBit m n) := Finset.univ.filter fun j => j.1 ≠ u
  have threshold_sum (a : Fin m → Fin n) (j : Fin n) :
      (∑ t : Fin m, bit reaches (j, t) a) = (occupancy a j : ℝ) := by
    simp only [bit, reaches, decide_eq_true_eq]
    rw [Fin.sum_univ_eq_sum_range (fun t => if t < occupancy a j then (1 : ℝ) else 0),
      ← Finset.sum_filter]
    have h : ((Finset.range m).filter fun t => t < occupancy a j) = Finset.range (occupancy a j) := by
      ext t; simp; have := occ_le a j; omega
    simp [h]
  have pin_rank {S : Finset (CountBit m n)} {q : (Fin m → Fin n) → ℝ}
      (h : homogeneous reaches S q) (i : CountBit m n) (hi : i ∈ S) (b : Bool) :
      homogeneous reaches (S.erase i) (pin reaches q i b) := by
    obtain ⟨r, hr⟩ := h
    refine ⟨r - (if b then 1 else 0), fun a ha => ?_⟩
    obtain ⟨hb, hq⟩ := pin_pos ha
    have H := Finset.sum_erase_add (s := S) (fun j => bit reaches j a) hi
    rw [hr a hq] at H
    simpa only [bit, hb] using eq_sub_of_add_eq H
  have full_rank (q : (Fin m → Fin n) → ℝ) : homogeneous reaches Finset.univ q := by
    refine ⟨m, fun a _ => ?_⟩
    rw [Fintype.sum_prod_type]; simp only [threshold_sum, ← Nat.cast_sum, total_occupancy]
  have other_rank (q : (Fin m → Fin n) → ℝ) (u : Fin n) (k : Fin (m + 1)) :
      homogeneous reaches (others u) (slice q u k) := by
    refine ⟨(m : ℝ) - k.val, fun a ha => ?_⟩
    have hk : level a u = k := by by_contra e; simp [slice, e] at ha
    have H : ∑ j : CountBit m n, bit reaches j a = (m : ℝ) := by
      rw [Fintype.sum_prod_type]; simp only [threshold_sum, ← Nat.cast_sum, total_occupancy]
    have h := Finset.sum_add_sum_compl (others u) (fun j => bit reaches j a)
    have he : (others u)ᶜ = {u} ×ˢ Finset.univ := by ext ⟨z, t⟩; simp [others, eq_comm]
    rw [he, Finset.sum_product] at h
    simp only [Finset.sum_singleton, threshold_sum, H] at h
    have hc : occupancy a u = k.val := congrArg Fin.val hk
    rw [hc] at h
    exact eq_sub_of_add_eq h
  have pin_decomp (q : (Fin m → Fin n) → ℝ) (i : CountBit m n) (b : Bool) :
      pin reaches q i b = ∑ k ∈ side i.2 b, slice q i.1 k := by
    funext a; rw [Finset.sum_apply]; dsimp only [slice]
    rw [Finset.sum_ite_eq (side i.2 b) (level a i.1) (fun _ => q a)]
    simp [side, level, pin, reaches]; rfl
  have side_le {t : Fin m} {k l : Fin (m + 1)} (hk : k ∈ side t true) (hl : l ∈ side t false) :
      l ≤ k := by
    simp only [side, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      decide_eq_false_iff_not] at hk hl
    change l.val ≤ k.val; omega
  have hpair (q : (Fin m → Fin n) → ℝ) (hq : C q) (u : Fin n) (k l : Fin (m + 1)) (hkl : l ≤ k)
      (j : CountBit m n) (hju : j.1 ≠ u) :
      below (slice q u k) (slice q u l) (bit reaches j) := by
    let M (r z : Fin (m + 1)) : ℝ :=
      ∑ a : Fin m → Fin n, if occupancy a u = r.val ∧ occupancy a j.1 = z.val then q a else 0
    have htot (r : Fin (m + 1)) (b : Bool) :
        total (pin reaches (slice q u r) j b) = ∑ z ∈ side j.2 b, M r z := by
      rw [pin_decomp]
      unfold total; simp only [Finset.sum_apply]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro z _
      apply Finset.sum_congr rfl; intro a _
      by_cases hr : occupancy a u = r.val <;> by_cases hz : occupancy a j.1 = z.val <;>
        simp [slice, level, Fin.ext_iff, hr, hz]
    change total (slice q u l) * moment (slice q u k) (bit reaches j) ≤
      total (slice q u k) * moment (slice q u l) (bit reaches j)
    simp only [bit_total]
    rw [split_total reaches (slice q u l) j, split_total reaches (slice q u k) j,
        htot l false, htot l true, htot k false, htot k true]
    have hcross :
        (∑ z ∈ side j.2 false, M l z) * (∑ z ∈ side j.2 true, M k z) ≤
        (∑ z ∈ side j.2 true, M l z) * (∑ z ∈ side j.2 false, M k z) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (s := side j.2 true)]
      apply Finset.sum_le_sum; intro x hx
      apply Finset.sum_le_sum; intro y hy
      have hrr := hrr2 q hq u j.1 hju.symm l.val k.val x.val y.val hkl (side_le hy hx)
      dsimp only [M]; linarith
    linarith
  -- Now apply `compare_family` + `grouped_association` from `HomogeneousAssociation.lean`!
  have exact_cmp (q : (Fin m → Fin n) → ℝ) (hq : C q) (u : Fin n) (k l : Fin (m + 1))
      (hkl : l ≤ k) (F : (Fin m → Fin n) → ℝ)
      (mono : across reaches (others u) (slice q u k) (slice q u l) F) :
      below (slice q u k) (slice q u l) F := by
    let D := fun (T : Finset (CountBit m n)) a b => T ⊆ others u ∧ homogeneous reaches T a ∧
      ∃ q', C q' ∧ a = slice q' u k ∧ b = slice q' u l
    have sn q' (hq' : C q') t a : 0 ≤ slice q' u t a := by
      dsimp only [slice]; split_ifs <;> [exact nn q' hq' a; exact le_rfl]
    have comm (q' : (Fin m → Fin n) → ℝ) t i b :
        pin reaches (slice q' u t) i b = slice (pin reaches q' i b) u t := by
      funext a; by_cases h : reaches a i = b <;> by_cases e : level a u = t <;> simp [pin, slice, h, e]
    apply compare_family reaches D _ _ _ _ (others u) _ _ F
      ⟨Finset.Subset.rfl, other_rank q u k, q, hq, rfl, rfl⟩ mono
    · rintro T _ _ ⟨_, _, q', hq', rfl, rfl⟩; exact ⟨sn q' hq' k, sn q' hq' l⟩
    · exact fun _ _ _ h => h.2.1
    · rintro T _ _ ⟨ht, _, q', hq', rfl, rfl⟩ i hi
      exact hpair q' hq' u k l hkl i (Finset.mem_filter.mp (ht hi)).2
    · rintro T _ _ ⟨ht, hr, q', hq', rfl, rfl⟩ i hi b
      exact ⟨(Finset.erase_subset ..).trans ht, pin_rank hr i hi b, _, closed q' hq' i b, comm .., comm ..⟩
  let D := fun (S : Finset (CountBit m n)) q => C q ∧ homogeneous reaches S q
  have liftTest (L : Finset (Fin n)) (F : Counts n → ℝ) (hF : localTest L F) :
      across reaches (L ×ˢ Finset.univ) w w (F ∘ occupancy) := by
    intro x y _ _ h
    have le (z) (hz : z ∈ L) : occupancy x z ≤ occupancy y z := by
      by_contra! hlt
      let t : Fin m := ⟨occupancy y z, lt_of_lt_of_le hlt (occ_le x z)⟩
      have hh := h (z, t) (Finset.mem_product.mpr ⟨hz, Finset.mem_univ _⟩)
      simp only [reaches, t, hlt, decide_true, lt_self_iff_false, decide_false] at hh
      exact Bool.noConfusion (Bool.eq_true_of_true_le hh)
    calc F (occupancy x) = F (fun z => min (occupancy x z) (occupancy y z)) :=
          hF.2 _ _ fun z hz => (min_eq_left (le z hz)).symm
      _ ≤ F (occupancy y) := hF.1 (fun _ => min_le_right ..)
  apply grouped_association Prod.fst D (fun _ q h => nn q h.1) (fun _ _ h => h.2)
    (fun _ q h i hi b => ⟨closed q h.1 i b, pin_rank h.2 i hi b⟩) _ _ _ ⟨hw, full_rank w⟩ _ _
    (Finset.subset_univ _) (Finset.subset_univ _) _ _ _ (liftTest I f hf) (liftTest J g hg)
  · intro S q hq i _ L _ outside F hF
    rw [pin_decomp, pin_decomp]
    -- Mixture of `below` across `side i.2 true` vs `side i.2 false`
    unfold below
    have hst (A : Finset (Fin (m + 1))) (W : Fin (m + 1) → (Fin m → Fin n) → ℝ) :
        total (∑ k ∈ A, W k) = ∑ k ∈ A, total (W k) := by
      unfold total; simp only [Finset.sum_apply]; exact Finset.sum_comm
    have hsm (A : Finset (Fin (m + 1))) (W : Fin (m + 1) → (Fin m → Fin n) → ℝ) :
        moment (∑ k ∈ A, W k) F = ∑ k ∈ A, moment (W k) F := by
      unfold moment; simp only [Finset.sum_apply, Finset.sum_mul]; exact Finset.sum_comm
    rw [hst (side i.2 true), hst (side i.2 false), hsm (side i.2 true), hsm (side i.2 false),
        Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := side i.2 false)]
    apply Finset.sum_le_sum; intro k hk
    apply Finset.sum_le_sum; intro l hl
    apply exact_cmp q hq.1 i.1 k l (side_le hk hl) F
    intro x y hx hy le
    have hx' : 0 < q x := by dsimp only [slice] at hx; split_ifs at hx; exact hx; exact absurd hx (lt_irrefl 0)
    have hy' : 0 < q y := by dsimp only [slice] at hy; split_ifs at hy; exact hy; exact absurd hy (lt_irrefl 0)
    exact hF x y hx' hy' fun j hj =>
      le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (outside j hj).symm⟩)
  · intro i hi j hj e
    exact Finset.disjoint_left.mp hIJ (Finset.mem_product.mp hi).1 (e ▸ (Finset.mem_product.mp hj).1)

/-- **CONJECTURE 2 PROVED IN FULL GENERALITY (`laminar_iid_multinomial_cna`)**:
For i.i.d. balls (`p : Fin n → ℝ`, `0 ≤ p j`) and ANY valid binary `LaminarTree n` covering
`Fin n` (of arbitrary depth, with arbitrary nonnegative `Ordered` weights at every leaf and
every internal block-sum node — including simultaneous interval conditioning on arbitrary
laminar families of block sums!), the occupancy count vector is **Negatively Associated**! -/
theorem laminar_iid_multinomial_cna {m n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j)
    (T : LaminarTree n) (hT : T.Valid) (hcov : T.leaves = Finset.univ)
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCov (laminarMass (m := m) p T) (f ∘ occupancy) (g ∘ occupancy) := by
  let C : ((Fin m → Fin n) → ℝ) → Prop := fun law =>
    ∃ T' : LaminarTree n, T'.Valid ∧ T'.leaves = Finset.univ ∧ law = laminarMass p T'
  apply count_NA_of_cross_urn_rr2 C _ _ _ (laminarMass p T) ⟨T, hT, hcov, rfl⟩ I J hIJ f g hf hg
  · rintro _ ⟨T', hT', _, rfl⟩ a
    exact mul_nonneg (Finset.prod_nonneg fun u _ => hp _) (LaminarTree.weight_nonneg hT' _)
  · rintro _ ⟨T', hT', hcov', rfl⟩ i b
    let mult : ℕ → ℝ := fun k => if decide (i.2.val < k) = b then 1 else 0
    have hm0 : ∀ k, 0 ≤ mult k := fun _ => by dsimp only [mult]; split_ifs <;> norm_num
    have hm : Ordered mult := by
      cases b
      · have heq : mult = fun k => if k ≤ i.2.val then (1 : ℝ) else 0 := by
          funext k; dsimp only [mult]; simp only [decide_eq_false_iff_not, not_lt]
        rw [heq]; exact ordered_upper_threshold i.2.val
      · have heq : mult = fun k => if i.2.val + 1 ≤ k then (1 : ℝ) else 0 := by
          funext k; dsimp only [mult]
          by_cases h1 : i.2.val < k <;> by_cases h2 : i.2.val + 1 ≤ k <;> simp [h1, h2] <;> omega
        rw [heq]; exact ordered_lower_threshold (i.2.val + 1)
    refine ⟨T'.mulLeaf i.1 mult, LaminarTree.valid_mulLeaf hT' i.1 hm0 hm,
      by rw [T'.leaves_mulLeaf, hcov'], ?_⟩
    funext a
    unfold pin laminarMass reaches
    rw [LaminarTree.weight_mulLeaf hT' i.1 mult (occupancy a), hcov', ite_eq_left (Finset.mem_univ _)]
    dsimp only [mult]
    by_cases h : decide (i.2.val < occupancy a i.1) = b <;> simp [h]
  · rintro _ ⟨T', hT', hcov', rfl⟩ u v huv
    exact laminar_cross_urn_rr2 hp hT' hcov' u v huv

/-! ## Part 4: Complete Resolution of Conjecture 6 (Multi-Urn MLR Theorem & Sharp Counterexample) -/

/-- **Conjecture 6 (Positive Direction — `multi_urn_mlr_ordered_antitone`)**:
Simultaneous MLR shifts `u_q ⪯_lr v_q` across ANY set `C` of urns disjoint from `I`
weakly decrease `E[f(B_I)]`, whenever the intermediate tilted weights remain nonnegative and
`Ordered` (and have positive mass along the coordinate-wise path). -/
theorem multi_urn_mlr_ordered_antitone {m n : ℕ}
    (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (I : Finset (Fin n)) (f : Counts n → ℝ) (hf : localTest I f)
    (u v : Fin n → ℕ → ℝ) :
    ∀ (C : Finset (Fin n)), Disjoint C I →
      ∀ (w : Fin n → ℕ → ℝ), (∀ j k, 0 ≤ w j k) → (∀ j, Ordered (w j)) →
      (∀ q ∈ C, (∀ k, 0 ≤ w q k * u q k) ∧ Ordered (fun k => w q k * u q k)) →
      (∀ q ∈ C, (∀ k, 0 ≤ w q k * v q k) ∧ Ordered (fun k => w q k * v q k)) →
      (∀ q ∈ C, ∀ i j, i ≤ j → u q j * v q i ≤ u q i * v q j) →
      (∀ S ⊆ C, 0 < ∑ a, mass p (fun j k => if j ∈ S then w j k * v j k else if j ∈ C then w j k * u j k else w j k) a) →
      let wU := fun j k => if j ∈ C then w j k * u j k else w j k
      let wV := fun j k => if j ∈ C then w j k * v j k else w j k
      (∑ a, mass p wV a * f (occupancy a)) * (∑ a, mass p wU a) ≤
        (∑ a, mass p wU a * f (occupancy a)) * (∑ a, mass p wV a) := by
  classical
  intro C
  induction C using Finset.induction_on with
  | empty =>
    intro _ w _ _ _ _ _ _
    simp
  | insert q S hqS ih =>
    intro hdisj w hw0 hw hu_ord hv_ord hmlr hpos
    have hqI : q ∉ I := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self q S)
    have hSdisj : Disjoint S I :=
      Finset.disjoint_of_subset_left (Finset.subset_insert q S) hdisj
    let wU : Fin n → ℕ → ℝ := fun j k => if j ∈ insert q S then w j k * u j k else w j k
    let wV : Fin n → ℕ → ℝ := fun j k => if j ∈ insert q S then w j k * v j k else w j k
    let wBase : Fin n → ℕ → ℝ := fun j k => if j ∈ S then w j k * v j k else w j k
    let wMid : Fin n → ℕ → ℝ := Function.update wBase q (fun k => wBase q k * u q k)
    have hwBase0 : ∀ j k, 0 ≤ wBase j k := fun j k => by
      dsimp only [wBase]; split_ifs with hj
      · exact (hv_ord j (Finset.mem_insert_of_mem hj)).1 k
      · exact hw0 j k
    have hwBase_ord : ∀ j, Ordered (wBase j) := fun j => by
      dsimp only [wBase]; by_cases hj : j ∈ S
      · simpa only [hj, ↓reduceIte] using (hv_ord j (Finset.mem_insert_of_mem hj)).2
      · simpa only [hj, ↓reduceIte] using hw j
    have hstep1 := mlr_tilt_regression_antitone p hp wBase hwBase0 hwBase_ord q I hqI f hf
      (u q) (v q) (hmlr q (Finset.mem_insert_self q S))
    have hV_eq : Function.update wBase q (fun k => wBase q k * v q k) = wV := by
      funext j k; dsimp only [wBase, wV]
      by_cases hjq : j = q
      · subst hjq; simp [hqS]
      · simp [hjq]
    rw [hV_eq] at hstep1
    let w' : Fin n → ℕ → ℝ := Function.update w q (fun k => w q k * u q k)
    have hw'0 : ∀ j k, 0 ≤ w' j k := fun j k => by
      by_cases hjq : j = q
      · rw [hjq]; simpa [w'] using (hu_ord q (Finset.mem_insert_self q S)).1 k
      · simp [w', Function.update_of_ne hjq, hw0]
    have hw'_ord : ∀ j, Ordered (w' j) := fun j => by
      by_cases hjq : j = q
      · rw [hjq]; simpa [w'] using (hu_ord q (Finset.mem_insert_self q S)).2
      · simp [w', Function.update_of_ne hjq, hw]
    have hstep2 := ih hSdisj w' hw'0 hw'_ord
      (fun j hj => by
        have hne : j ≠ q := fun h => hqS (h ▸ hj)
        simpa [w', Function.update_of_ne hne] using hu_ord j (Finset.mem_insert_of_mem hj))
      (fun j hj => by
        have hne : j ≠ q := fun h => hqS (h ▸ hj)
        simpa [w', Function.update_of_ne hne] using hv_ord j (Finset.mem_insert_of_mem hj))
      (fun j hj => hmlr j (Finset.mem_insert_of_mem hj))
      (fun T hTS => by
        have hsub : T ⊆ insert q S := hTS.trans (Finset.subset_insert q S)
        have heq_w : (fun j k => if j ∈ T then w' j k * v j k else if j ∈ S then w' j k * u j k else w' j k) =
            fun j k => if j ∈ T then w j k * v j k else if j ∈ insert q S then w j k * u j k else w j k := by
          funext j k; dsimp only [w']
          by_cases hjq : j = q
          · subst hjq
            have hnotT : j ∉ T := fun hc => hqS (hTS hc)
            simp [hnotT, hqS]
          · by_cases hjT : j ∈ T <;> by_cases hjS : j ∈ S <;> simp [hjq, hjT, hjS]
        rw [heq_w]; exact hpos T hsub)
    have hU_eq : (fun j k => if j ∈ S then w' j k * u j k else w' j k) = wU := by
      funext j k; dsimp only [w', wU]
      by_cases hjq : j = q
      · subst hjq; simp [hqS]
      · simp [hjq]
    have hMid_eq : (fun j k => if j ∈ S then w' j k * v j k else w' j k) = wMid := by
      funext j k; dsimp only [w', wMid, wBase]
      by_cases hjq : j = q
      · subst hjq; simp [hqS]
      · simp [hjq]
    rw [hU_eq, hMid_eq] at hstep2
    have hZmid_pos : 0 < ∑ a, mass p wMid a := by
      have heq : wMid = fun j k => if j ∈ S then w j k * v j k else if j ∈ insert q S then w j k * u j k else w j k := by
        funext j k; dsimp only [wMid, wBase]
        by_cases hjq : j = q
        · subst hjq; simp [hqS]
        · by_cases hjS : j ∈ S <;> simp [hjq, hjS]
      rw [heq]; exact hpos S (Finset.subset_insert q S)
    have hZU_nn : 0 ≤ ∑ a, mass p wU a := Finset.sum_nonneg fun a _ =>
      mass_nonneg hp (fun j k => by
        dsimp only [wU]; split_ifs with hj; exact (hu_ord j hj).1 k; exact hw0 j k) a
    have hZV_nn : 0 ≤ ∑ a, mass p wV a := Finset.sum_nonneg fun a _ =>
      mass_nonneg hp (fun j k => by
        dsimp only [wV]; split_ifs with hj; exact (hv_ord j hj).1 k; exact hw0 j k) a
    have hmul :
        (∑ a, mass p wMid a) * ((∑ a, mass p wV a * f (occupancy a)) * (∑ a, mass p wU a)) ≤
        (∑ a, mass p wMid a) * ((∑ a, mass p wU a * f (occupancy a)) * (∑ a, mass p wV a)) := by
      calc (∑ a, mass p wMid a) * ((∑ a, mass p wV a * f (occupancy a)) * (∑ a, mass p wU a))
          = ((∑ a, mass p wV a * f (occupancy a)) * (∑ a, mass p wMid a)) * (∑ a, mass p wU a) := by ring
        _ ≤ ((∑ a, mass p wMid a * f (occupancy a)) * (∑ a, mass p wV a)) * (∑ a, mass p wU a) :=
            mul_le_mul_of_nonneg_right hstep1 hZU_nn
        _ = ((∑ a, mass p wMid a * f (occupancy a)) * (∑ a, mass p wU a)) * (∑ a, mass p wV a) := by ring
        _ ≤ ((∑ a, mass p wU a * f (occupancy a)) * (∑ a, mass p wMid a)) * (∑ a, mass p wV a) :=
            mul_le_mul_of_nonneg_right hstep2 hZV_nn
        _ = (∑ a, mass p wMid a) * ((∑ a, mass p wU a * f (occupancy a)) * (∑ a, mass p wV a)) := by ring
    exact le_of_mul_le_mul_left hmul hZmid_pos

/-- **Corollary (Simultaneous External-Field Antitonicity)**:
Simultaneously increasing positive external fields `0 < λ₁ q ≤ λ₂ q` on any subset `C`
disjoint from `I` decreases the expectation of every coordinatewise increasing function `f`
depending only on urns in `I` — with no hybrid-support assumption beyond `0 < ∑ a, mass p w a`! -/
theorem multi_urn_external_field_antitone {m n : ℕ}
    (p : Fin m → Fin n → ℝ) (hp : ∀ r j, 0 ≤ p r j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (C I : Finset (Fin n)) (hdisj : Disjoint C I)
    (f : Counts n → ℝ) (hf : localTest I f)
    (lam1 lam2 : Fin n → ℝ)
    (h1pos : ∀ q ∈ C, 0 < lam1 q) (hle : ∀ q ∈ C, lam1 q ≤ lam2 q)
    (hZpos : 0 < ∑ a, mass p w a) :
    let w1 : Fin n → ℕ → ℝ := fun j k => if j ∈ C then w j k * (lam1 j) ^ k else w j k
    let w2 : Fin n → ℕ → ℝ := fun j k => if j ∈ C then w j k * (lam2 j) ^ k else w j k
    (∑ a, mass p w2 a * f (occupancy a)) * (∑ a, mass p w1 a) ≤
    (∑ a, mass p w1 a * f (occupancy a)) * (∑ a, mass p w2 a) := by
  have h2pos : ∀ q ∈ C, 0 < lam2 q := fun q hq => lt_of_lt_of_le (h1pos q hq) (hle q hq)
  exact multi_urn_mlr_ordered_antitone p hp I f hf
    (fun q k => (lam1 q) ^ k) (fun q k => (lam2 q) ^ k) C hdisj w hw0 hw
    (fun q hq => ⟨fun k => mul_nonneg (hw0 q k) (pow_nonneg (le_of_lt (h1pos q hq)) k),
      ordered_mul (hw0 q) (fun k => pow_nonneg (le_of_lt (h1pos q hq)) k) (hw q) (ordered_pow (lam1 q))⟩)
    (fun q hq => ⟨fun k => mul_nonneg (hw0 q k) (pow_nonneg (le_of_lt (h2pos q hq)) k),
      ordered_mul (hw0 q) (fun k => pow_nonneg (le_of_lt (h2pos q hq)) k) (hw q) (ordered_pow (lam2 q))⟩)
    (fun q hq i j hij => by
      have h1nn : 0 ≤ lam1 q := le_of_lt (h1pos q hq)
      have h2nn : 0 ≤ lam2 q := le_of_lt (h2pos q hq)
      have hsub : j = i + (j - i) := (Nat.add_sub_of_le hij).symm
      rw [hsub, pow_add, pow_add]
      have hpow : (lam1 q) ^ (j - i) ≤ (lam2 q) ^ (j - i) :=
        pow_le_pow_left₀ h1nn (hle q hq) (j - i)
      have hpref : 0 ≤ (lam1 q) ^ i * (lam2 q) ^ i := mul_nonneg (pow_nonneg h1nn i) (pow_nonneg h2nn i)
      calc (lam1 q) ^ i * (lam1 q) ^ (j - i) * (lam2 q) ^ i
          = (lam1 q) ^ i * (lam2 q) ^ i * (lam1 q) ^ (j - i) := by ring
        _ ≤ (lam1 q) ^ i * (lam2 q) ^ i * (lam2 q) ^ (j - i) := mul_le_mul_of_nonneg_left hpow hpref
        _ = (lam1 q) ^ i * ((lam2 q) ^ i * (lam2 q) ^ (j - i)) := by ring)
    (fun S hSC => by
      by_contra hleZ; push Not at hleZ
      have hwS0 : ∀ j k, 0 ≤ (if j ∈ S then w j k * (lam2 j) ^ k
          else if j ∈ C then w j k * (lam1 j) ^ k else w j k) := fun j k => by
        split_ifs with hS hC
        · exact mul_nonneg (hw0 j k) (pow_nonneg (le_of_lt (h2pos j (hSC hS))) k)
        · exact mul_nonneg (hw0 j k) (pow_nonneg (le_of_lt (h1pos j hC)) k)
        · exact hw0 j k
      have hzero : ∀ a, mass p w a = 0 := by
        intro a
        have hS_le : mass p (fun j k => if j ∈ S then w j k * (lam2 j) ^ k
            else if j ∈ C then w j k * (lam1 j) ^ k else w j k) a ≤ 0 := by
          have h1 := Finset.single_le_sum (f := fun b => mass p (fun j k =>
            if j ∈ S then w j k * (lam2 j) ^ k else if j ∈ C then w j k * (lam1 j) ^ k else w j k) b)
            (fun b _ => mass_nonneg hp hwS0 b) (Finset.mem_univ a)
          linarith
        have hS_ge : 0 ≤ mass p (fun j k => if j ∈ S then w j k * (lam2 j) ^ k
            else if j ∈ C then w j k * (lam1 j) ^ k else w j k) a := mass_nonneg hp hwS0 a
        have hS_eq0 : mass p (fun j k => if j ∈ S then w j k * (lam2 j) ^ k
            else if j ∈ C then w j k * (lam1 j) ^ k else w j k) a = 0 := le_antisymm hS_le hS_ge
        have hfac : mass p (fun j k => if j ∈ S then w j k * (lam2 j) ^ k
            else if j ∈ C then w j k * (lam1 j) ^ k else w j k) a =
            mass p w a * ∏ j : Fin n, (if j ∈ S then (lam2 j) ^ occupancy a j
              else if j ∈ C then (lam1 j) ^ occupancy a j else (1 : ℝ)) := by
          unfold mass; rw [mul_assoc, ← Finset.prod_mul_distrib]
          congr 1; apply Finset.prod_congr rfl; intro j _
          by_cases hS : j ∈ S <;> by_cases hC : j ∈ C <;> simp [hS, hC]
        have hprod_pos : 0 < ∏ j : Fin n, (if j ∈ S then (lam2 j) ^ occupancy a j
            else if j ∈ C then (lam1 j) ^ occupancy a j else (1 : ℝ)) := by
          apply Finset.prod_pos; intro j _
          split_ifs with hS hC
          · exact pow_pos (h2pos j (hSC hS)) _
          · exact pow_pos (h1pos j hC) _
          · norm_num
        rw [hfac] at hS_eq0
        exact (mul_eq_zero.mp hS_eq0).resolve_right (ne_of_gt hprod_pos)
      have hsum0 : (∑ a, mass p w a) = 0 := Finset.sum_eq_zero fun a _ => hzero a
      linarith)

/-- **Corollary (Simultaneous Interval-Shift Antitonicity)**:
Simultaneously shifting interval conditions `[a₁ q, b₁ q] ↦ [a₂ q, b₂ q]` upward
(`a₁ q ≤ a₂ q` and `b₁ q ≤ b₂ q`) across any subset `C` disjoint from `I` decreases the
expectation of every `I`-increasing functional `f`, whenever every intermediate hybrid
interval combination has positive mass. -/
theorem multi_urn_interval_shift_antitone {m n : ℕ}
    (p : Fin m → Fin n → ℝ) (hp : ∀ r j, 0 ≤ p r j)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (C I : Finset (Fin n)) (hdisj : Disjoint C I)
    (f : Counts n → ℝ) (hf : localTest I f)
    (a1 b1 a2 b2 : Fin n → ℕ)
    (ha : ∀ q ∈ C, a1 q ≤ a2 q) (hb : ∀ q ∈ C, b1 q ≤ b2 q)
    (hpos : ∀ S ⊆ C, 0 < ∑ a, mass p (fun j k =>
      if j ∈ S then (if a2 j ≤ k ∧ k ≤ b2 j then w j k else 0)
      else if j ∈ C then (if a1 j ≤ k ∧ k ≤ b1 j then w j k else 0)
      else w j k) a) :
    let w1 : Fin n → ℕ → ℝ := fun j k =>
      if j ∈ C then (if a1 j ≤ k ∧ k ≤ b1 j then w j k else 0) else w j k
    let w2 : Fin n → ℕ → ℝ := fun j k =>
      if j ∈ C then (if a2 j ≤ k ∧ k ≤ b2 j then w j k else 0) else w j k
    (∑ a, mass p w2 a * f (occupancy a)) * (∑ a, mass p w1 a) ≤
    (∑ a, mass p w1 a * f (occupancy a)) * (∑ a, mass p w2 a) := by
  let u : Fin n → ℕ → ℝ := fun q k => if a1 q ≤ k ∧ k ≤ b1 q then (1 : ℝ) else 0
  let v : Fin n → ℕ → ℝ := fun q k => if a2 q ≤ k ∧ k ≤ b2 q then (1 : ℝ) else 0
  have h1eq : (fun j k => if j ∈ C then w j k * u j k else w j k) =
      fun j k => if j ∈ C then (if a1 j ≤ k ∧ k ≤ b1 j then w j k else 0) else w j k := by
    funext j k; dsimp only [u]; split_ifs <;> ring
  have h2eq : (fun j k => if j ∈ C then w j k * v j k else w j k) =
      fun j k => if j ∈ C then (if a2 j ≤ k ∧ k ≤ b2 j then w j k else 0) else w j k := by
    funext j k; dsimp only [v]; split_ifs <;> ring
  have hmain := multi_urn_mlr_ordered_antitone p hp I f hf u v C hdisj w hw0 hw
    (fun q _ => ⟨fun k => mul_nonneg (hw0 q k) (by dsimp only [u]; split_ifs <;> norm_num),
      ordered_mul (hw0 q) (fun k => by dsimp only [u]; split_ifs <;> norm_num) (hw q) (ordered_interval (a1 q) (b1 q))⟩)
    (fun q _ => ⟨fun k => mul_nonneg (hw0 q k) (by dsimp only [v]; split_ifs <;> norm_num),
      ordered_mul (hw0 q) (fun k => by dsimp only [v]; split_ifs <;> norm_num) (hw q) (ordered_interval (a2 q) (b2 q))⟩)
    (fun q hq i j hij => by
      have haq := ha q hq
      have hbq := hb q hq
      dsimp only [u, v]
      split_ifs <;> first | linarith | (exfalso; omega))
    (fun S hSC => by
      have heq : (fun j k => if j ∈ S then w j k * v j k else if j ∈ C then w j k * u j k else w j k) =
          fun j k => if j ∈ S then (if a2 j ≤ k ∧ k ≤ b2 j then w j k else 0)
            else if j ∈ C then (if a1 j ≤ k ∧ k ≤ b1 j then w j k else 0) else w j k := by
        funext j k; dsimp only [u, v]
        by_cases hS : j ∈ S <;> by_cases hC : j ∈ C <;> simp [hS, hC]
      rw [heq]; exact hpos S hSC)
  simpa only [h1eq, h2eq] using hmain

/-- **Conjecture 6 (Sharp Negative Direction — `multi_urn_non_lc_mlr_counterexample`)**:
Without log-concavity on the other urns, simultaneous MLR shifts FAIL even for `m = 2, n = 3`
uniform balls! With `u₀ = v₀ = [1, 0, 10]` (non-log-concave hole at `k = 1`) and interval shift
`u₁ = [1, 1, 0] ⪯_lr [0, 1, 0] = v₁`, we have `E_u[B₂] = 4/13 < 1 = E_v[B₂]`! -/
theorem multi_urn_non_lc_mlr_counterexample :
    ∃ (u v : Fin 3 → ℕ → ℝ),
      (∀ q k, 0 ≤ u q k) ∧ (∀ q k, 0 ≤ v q k) ∧
      (∀ q i j, i ≤ j → u q j * v q i ≤ u q i * v q j) ∧
      (∑ a : Fin 2 → Fin 3, mass (fun _ _ => 1) u a * (occupancy a 2 : ℝ)) *
        (∑ a : Fin 2 → Fin 3, mass (fun _ _ => 1) v a) <
      (∑ a : Fin 2 → Fin 3, mass (fun _ _ => 1) v a * (occupancy a 2 : ℝ)) *
        (∑ a : Fin 2 → Fin 3, mass (fun _ _ => 1) u a) := by
  let u : Fin 3 → ℕ → ℝ := fun q k =>
    if q = 0 then (if k = 0 then 1 else if k = 2 then 10 else 0)
    else if q = 1 then (if k ≤ 1 then 1 else 0)
    else 1
  let v : Fin 3 → ℕ → ℝ := fun q k =>
    if q = 0 then (if k = 0 then 1 else if k = 2 then 10 else 0)
    else if q = 1 then (if k = 1 then 1 else 0)
    else 1
  refine ⟨u, v, ?_, ?_, ?_, ?_⟩
  · intro q k; dsimp only [u]; split_ifs <;> norm_num
  · intro q k; dsimp only [v]; split_ifs <;> norm_num
  · intro q i j hij
    dsimp only [u, v]
    by_cases hq0 : q = 0
    · simp only [hq0, ↓reduceIte]; ring_nf; exact le_rfl
    · by_cases hq1 : q = 1
      · simp only [hq1, ↓reduceIte]; split_ifs <;> first | linarith | (exfalso; omega)
      · simp only [hq0, hq1, ↓reduceIte]; linarith
  · let e : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 :=
      { toFun := fun a => (a 0, a 1)
        invFun := fun xy r => if r = 0 then xy.1 else xy.2
        left_inv := fun a => by funext r; fin_cases r <;> simp
        right_inv := fun ⟨x, y⟩ => by simp }
    have hocc (x y j : Fin 3) :
        occupancy (e.symm (x, y)) j = (if x = j then 1 else 0) + (if y = j then 1 else 0) := by
      unfold occupancy; rw [Finset.card_filter, Fin.sum_univ_two]; simp [e]
    rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm,
        ← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_prod_type, mass, Finset.prod_const_one, one_mul,
      Fin.prod_univ_three, Fin.sum_univ_three, hocc, u, v]
    norm_num

/-! ## Part 5: Disproof of Spanning-Tree Vertex-Degree NA/CNA (Conjecture 3 Sub-Conjecture) -/

/-- **Spanning-Tree Degree Counterexample (`spanning_tree_degree_counterexample`)**:
On the 4-vertex, 5-edge diamond graph `K_4 \ {(0, 2)}` with integer edge weights
`w(0,1) = 1, w(0,3) = 2, w(1,2) = 3, w(1,3) = 1, w(2,3) = 1`, the weighted uniform
spanning-tree degree vector violates negative correlation EVEN WITHOUT CONDITIONING:
`Z = 29`, `∑ w d₂ = 38`, `∑ w d₃ = 48`, `∑ w d₂ d₃ = 63`, so
`Z * ∑ w d₂ d₃ = 1827 > 1824 = (∑ w d₂)(∑ w d₃)` (`Cov(d₂, d₃) = +3/841 > 0`).
This disproves the spanning-tree-degree sub-conjecture of Conjecture 3 and demonstrates
that disjoint column incidence is essential for Strongly Rayleigh CNA. -/
theorem spanning_tree_degree_counterexample :
    -- Index the 5 edges of the diamond graph `K_4 \ {(0, 2)}`:
    -- 0: (0,1), 1: (0,3), 2: (1,2), 3: (1,3), 4: (2,3)
    let endpoints : Fin 5 → Fin 4 × Fin 4 :=
      ![(0, 1), (0, 3), (1, 2), (1, 3), (2, 3)]
    let ew : Fin 5 → ℝ := ![1, 2, 3, 1, 1]
    -- The 8 spanning trees of the diamond graph (every 3-edge subset except the two triangles {0,1,3} and {2,3,4}):
    let isTree (S : Finset (Fin 5)) : Prop :=
      S.card = 3 ∧ S ≠ {0, 1, 3} ∧ S ≠ {2, 3, 4}
    let μ (S : Finset (Fin 5)) : ℝ :=
      if isTree S then ∏ e ∈ S, ew e else 0
    let deg (S : Finset (Fin 5)) (v : Fin 4) : ℝ :=
      ((S.filter fun e => (endpoints e).1 = v ∨ (endpoints e).2 = v).card : ℝ)
    ¬ negCov μ (fun S => deg S 2) (fun S => deg S 3) := by
  classical
  intro endpoints ew isTree μ deg hnc
  unfold negCov at hnc
  -- The 8 trees have exact weights and `(d₂, d₃)` values:
  -- {0,1,2}: wt=6, d=(1,1); {0,1,4}: wt=2, d=(1,2); {0,2,3}: wt=3, d=(1,1);
  -- {0,2,4}: wt=3, d=(2,1); {0,3,4}: wt=1, d=(1,2); {1,2,3}: wt=6, d=(1,2);
  -- {1,2,4}: wt=6, d=(2,2); {1,3,4}: wt=2, d=(1,3).
  -- Sums: Z = 29, ∑ μ d₂ = 38, ∑ μ d₃ = 48, ∑ μ d₂ d₃ = 63, and 29*63 = 1827 > 1824 = 38*48!
  have hZ : (∑ S : Finset (Fin 5), μ S) = 29 := by
    have hq : (∑ S : Finset (Fin 5), if S.card = 3 ∧ S ≠ {0, 1, 3} ∧ S ≠ {2, 3, 4} then
        ∏ e ∈ S, ((![1, 2, 3, 1, 1] : Fin 5 → ℕ) e) else 0) = 29 := by decide
    have hcast : (∑ S : Finset (Fin 5), μ S) =
        ((∑ S : Finset (Fin 5), if S.card = 3 ∧ S ≠ {0, 1, 3} ∧ S ≠ {2, 3, 4} then
          ∏ e ∈ S, ((![1, 2, 3, 1, 1] : Fin 5 → ℕ) e) else 0 : ℕ) : ℝ) := by
      push_cast
      apply Finset.sum_congr rfl; intro S _
      dsimp only [μ, isTree, ew]
      split_ifs
      · apply Finset.prod_congr rfl; intro e _; fin_cases e <;> norm_num
      · simp
    rw [hcast, hq]; norm_num
  have hS2 : (∑ S : Finset (Fin 5), μ S * deg S 2) = 38 := by
    have hq : (∑ S : Finset (Fin 5),
        (if S.card = 3 ∧ S ≠ {0, 1, 3} ∧ S ≠ {2, 3, 4} then
          ∏ e ∈ S, ((![1, 2, 3, 1, 1] : Fin 5 → ℕ) e) else 0) *
        (S.filter fun e => ((![(0, 1), (0, 3), (1, 2), (1, 3), (2, 3)] : Fin 5 → Fin 4 × Fin 4) e).1 = 2 ∨
          ((![(0, 1), (0, 3), (1, 2), (1, 3), (2, 3)] : Fin 5 → Fin 4 × Fin 4) e).2 = 2).card) = 38 := by decide
    have hcast : (∑ S : Finset (Fin 5), μ S * deg S 2) =
        ((∑ S : Finset (Fin 5),
          (if S.card = 3 ∧ S ≠ {0, 1, 3} ∧ S ≠ {2, 3, 4} then
            ∏ e ∈ S, ((![1, 2, 3, 1, 1] : Fin 5 → ℕ) e) else 0) *
          (S.filter fun e => ((![(0, 1), (0, 3), (1, 2), (1, 3), (2, 3)] : Fin 5 → Fin 4 × Fin 4) e).1 = 2 ∨
            ((![(0, 1), (0, 3), (1, 2), (1, 3), (2, 3)] : Fin 5 → Fin 4 × Fin 4) e).2 = 2).card : ℕ) : ℝ) := by
      push_cast
      apply Finset.sum_congr rfl; intro S _
      dsimp only [μ, isTree, ew, deg, endpoints]
      split_ifs
      · congr 1; apply Finset.prod_congr rfl; intro e _; fin_cases e <;> norm_num
      · simp
    rw [hcast, hq]; norm_num
  have hS3 : (∑ S : Finset (Fin 5), μ S * deg S 3) = 48 := by
    have hq : (∑ S : Finset (Fin 5),
        (if S.card = 3 ∧ S ≠ {0, 1, 3} ∧ S ≠ {2, 3, 4} then
          ∏ e ∈ S, ((![1, 2, 3, 1, 1] : Fin 5 → ℕ) e) else 0) *
        (S.filter fun e => ((![(0, 1), (0, 3), (1, 2), (1, 3), (2, 3)] : Fin 5 → Fin 4 × Fin 4) e).1 = 3 ∨
          ((![(0, 1), (0, 3), (1, 2), (1, 3), (2, 3)] : Fin 5 → Fin 4 × Fin 4) e).2 = 3).card) = 48 := by decide
    have hcast : (∑ S : Finset (Fin 5), μ S * deg S 3) =
        ((∑ S : Finset (Fin 5),
          (if S.card = 3 ∧ S ≠ {0, 1, 3} ∧ S ≠ {2, 3, 4} then
            ∏ e ∈ S, ((![1, 2, 3, 1, 1] : Fin 5 → ℕ) e) else 0) *
          (S.filter fun e => ((![(0, 1), (0, 3), (1, 2), (1, 3), (2, 3)] : Fin 5 → Fin 4 × Fin 4) e).1 = 3 ∨
            ((![(0, 1), (0, 3), (1, 2), (1, 3), (2, 3)] : Fin 5 → Fin 4 × Fin 4) e).2 = 3).card : ℕ) : ℝ) := by
      push_cast
      apply Finset.sum_congr rfl; intro S _
      dsimp only [μ, isTree, ew, deg, endpoints]
      split_ifs
      · congr 1; apply Finset.prod_congr rfl; intro e _; fin_cases e <;> norm_num
      · simp
    rw [hcast, hq]; norm_num
  have hS23 : (∑ S : Finset (Fin 5), μ S * (deg S 2 * deg S 3)) = 63 := by
    have hq : (∑ S : Finset (Fin 5),
        (if S.card = 3 ∧ S ≠ {0, 1, 3} ∧ S ≠ {2, 3, 4} then
          ∏ e ∈ S, ((![1, 2, 3, 1, 1] : Fin 5 → ℕ) e) else 0) *
        ((S.filter fun e => ((![(0, 1), (0, 3), (1, 2), (1, 3), (2, 3)] : Fin 5 → Fin 4 × Fin 4) e).1 = 2 ∨
          ((![(0, 1), (0, 3), (1, 2), (1, 3), (2, 3)] : Fin 5 → Fin 4 × Fin 4) e).2 = 2).card *
         (S.filter fun e => ((![(0, 1), (0, 3), (1, 2), (1, 3), (2, 3)] : Fin 5 → Fin 4 × Fin 4) e).1 = 3 ∨
          ((![(0, 1), (0, 3), (1, 2), (1, 3), (2, 3)] : Fin 5 → Fin 4 × Fin 4) e).2 = 3).card)) = 63 := by decide
    have hcast : (∑ S : Finset (Fin 5), μ S * (deg S 2 * deg S 3)) =
        ((∑ S : Finset (Fin 5),
          (if S.card = 3 ∧ S ≠ {0, 1, 3} ∧ S ≠ {2, 3, 4} then
            ∏ e ∈ S, ((![1, 2, 3, 1, 1] : Fin 5 → ℕ) e) else 0) *
          ((S.filter fun e => ((![(0, 1), (0, 3), (1, 2), (1, 3), (2, 3)] : Fin 5 → Fin 4 × Fin 4) e).1 = 2 ∨
            ((![(0, 1), (0, 3), (1, 2), (1, 3), (2, 3)] : Fin 5 → Fin 4 × Fin 4) e).2 = 2).card *
           (S.filter fun e => ((![(0, 1), (0, 3), (1, 2), (1, 3), (2, 3)] : Fin 5 → Fin 4 × Fin 4) e).1 = 3 ∨
            ((![(0, 1), (0, 3), (1, 2), (1, 3), (2, 3)] : Fin 5 → Fin 4 × Fin 4) e).2 = 3).card) : ℕ) : ℝ) := by
      push_cast
      apply Finset.sum_congr rfl; intro S _
      dsimp only [μ, isTree, ew, deg, endpoints]
      split_ifs
      · congr 1; apply Finset.prod_congr rfl; intro e _; fin_cases e <;> norm_num
      · simp
    rw [hcast, hq]; norm_num
  rw [hZ, hS2, hS3, hS23] at hnc
  linarith

end IntervalUrns.Conjectures
