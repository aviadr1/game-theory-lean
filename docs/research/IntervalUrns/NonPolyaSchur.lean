module

public import research.IntervalUrns.RealStableMultiBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

@[expose] public section

open scoped BigOperators

noncomputable section

namespace IntervalUrns.NonPolyaSchur

open IntervalUrns IntervalUrns.Conjectures IntervalUrns.CoupConjectures
open IntervalUrns.BoldAdvances IntervalUrns.RealStableMultiBlock

/-!
# Beyond Borcea–Brändén / Pólya–Schur: Non-Stability-Preserving Interval Cutoffs and Degree-3 Reductions

This module explores the **non-Pólya–Schur frontier** for homogeneous real-stable polynomials
with `n ≥ 4` blocks — complementary to Borcea–Brändén / Pólya–Schur real-stability preservation
(exact pinnings, length-2 intervals, and Borcea–Brändén–Liggett CNA):

1. **Part 1 (`upperCutoff_symbol_not_realRooted`)**: Formal proof that for **every** degree
   `d ≥ 3`, the Borcea–Brändén symbol `S_d(X) = (X + 1)^d - X^d = ∑_{k < d} C(d, k) X^k`
   of the upper interval cutoff `B_r ≤ d - 1` does **not** split over `ℝ` (it has `0` real
   roots for odd `d ≥ 3` and at most `1` real root for even `d ≥ 4`, while `natDegree S_d = d - 1 ≥ 2`).
   Thus `B_r ≤ d - 1` lies **strictly outside** the Borcea–Brändén / Pólya–Schur class for all `d ≥ 3`.

2. **Part 2 (`realStable_all_deg_upper_cutoff_rr2`)**: Despite violating real-stability
   preservation for every `d ≥ 3`, global `RR2` holds for **every** `n ≥ 3` and **every**
   degree `d ≥ 1` under arbitrary positive external fields `c` and arbitrary upper-cutoff
   factors `β_r ∈ [0, 1]` on `r ∉ {u, v}` (`w_r(d) = β_r c_r^d`, `w_r(k) = c_r^k` for `k < d`).

3. **Part 3 (`tensorCountLaw_deriv`, `realStable_deg3_tilted_minor10_21`,
   `realStable_deg3_tilted_minor01_12`, `realStable_deg3_rr2_of_minor01`)**:
   Using `realStable_deriv` (Gauss–Lucas) and `realStable_deg2_tilted_rr2`, we prove:
   - The exact count-law formula `(d + 1) * tensorCountLaw (deriv u T) x = (x u + 1) * tensorCountLaw T (update x u (x u + 1))`.
   - Unconditionally for **every** `n ≥ 2`, every positive degree-3 real-stable tensor `T`,
     and **every** product of nonnegative `Ordered` weights `w` (arbitrary intervals on all `n`
     blocks simultaneously), the higher minors `M(1,0) M(2,1) ≤ M(1,1) M(2,0)` and
     `M(0,1) M(1,2) ≤ M(0,2) M(1,1)` hold.
   - Global `RR2` for all `n ≥ 2`, degree `3`, and arbitrary `Ordered` tilts reduces to the
     **single** minor `M(0,0) M(1,1) ≤ M(0,1) M(1,0)`.

4. **Part 4 (`realStable_deg3_lower_cutoff_boundary_rr2`)**:
   For **every** `n ≥ 4`, every positive degree-3 real-stable `T`, any block `r₀ ∉ {u, v}` with
   lower-cutoff `Ordered` weight `w_{r₀} = (0, w₁, w₂, w₃)` satisfying `w₁ > 0` and
   `w₃ ≤ (3/4) * w₂² / w₁` (the exact Borcea–Brändén discriminant-zero boundary of `B_{r₀} ≥ 1`),
   and any positive external fields `c_r > 0` on `r ∉ {u, v, r₀}`, global `RR2` holds on `(u, v)`.
-/

/-! ## Part 1: Formal Borcea–Brändén Barrier for Upper Cutoffs `B_r ≤ d - 1` (`d ≥ 3`) -/

/-- For every `d ≥ 1`, the polynomial `S_d(X) = (X + 1)^d - X^d` over `ℝ` has
    `natDegree = d - 1` and leading coefficient `d`. -/
lemma upperCutoff_symbol_coeff (d : ℕ) :
    (Polynomial.X + 1 : Polynomial ℝ) ^ d - Polynomial.X ^ d =
      ∑ k ∈ Finset.range d, Polynomial.C ((d.choose k : ℕ) : ℝ) * Polynomial.X ^ k := by
  rw [add_pow, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, Polynomial.C_eq_natCast]

lemma upperCutoff_symbol_natDegree {d : ℕ} (hd : 1 ≤ d) :
    ((Polynomial.X + 1 : Polynomial ℝ) ^ d - Polynomial.X ^ d).natDegree = d - 1 := by
  rw [upperCutoff_symbol_coeff]
  have hle : (∑ k ∈ Finset.range d, Polynomial.C ((d.choose k : ℕ) : ℝ) * Polynomial.X ^ k).natDegree ≤ d - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    have hkd : k ≤ d - 1 := by simp only [Finset.mem_range] at hk; omega
    calc (Polynomial.C ((d.choose k : ℕ) : ℝ) * Polynomial.X ^ k).natDegree
        ≤ (Polynomial.C ((d.choose k : ℕ) : ℝ)).natDegree + (Polynomial.X ^ k).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + k := by simp [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
      _ ≤ d - 1 := by omega
  have hge : d - 1 ≤ (∑ k ∈ Finset.range d, Polynomial.C ((d.choose k : ℕ) : ℝ) * Polynomial.X ^ k).natDegree := by
    apply Polynomial.le_natDegree_of_ne_zero
    have hcoeff_sum : (∑ k ∈ Finset.range d, Polynomial.C ((d.choose k : ℕ) : ℝ) * Polynomial.X ^ k).coeff (d - 1) =
        ∑ k ∈ Finset.range d, (Polynomial.C ((d.choose k : ℕ) : ℝ) * Polynomial.X ^ k).coeff (d - 1) :=
      map_sum (Polynomial.lcoeff ℝ (d - 1)) _ _
    rw [hcoeff_sum, Finset.sum_eq_single (d - 1)]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
      have hch : d.choose (d - 1) = d := by
        cases d with
        | zero => omega
        | succ m => simpa using Nat.choose_succ_self_right m
      rw [hch]
      exact Nat.cast_ne_zero.mpr (by omega)
    · intro k _ hne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
    · intro hmem; simp only [Finset.mem_range] at hmem; omega
  omega

/-- **Formal Borcea–Brändén Barrier (`upperCutoff_symbol_not_realRooted`)**:
For **every** degree `d ≥ 3`, the Borcea–Brändén symbol `S_d(X) = (X + 1)^d - X^d` of the
upper interval cutoff `B_r ≤ d - 1` does **not** split over `ℝ`:
- For odd `d ≥ 3`, `t ↦ t^d` is strictly increasing on `ℝ`, so `(t + 1)^d - t^d > 0` for all `t ∈ ℝ` (0 real roots).
- For even `d ≥ 4`, `t ↦ (t + 1)^d - t^d` has at most 1 real root (namely `t = -1/2`, since `|t + 1| = |t|`),
  yet `natDegree S_d = d - 1 ≥ 3`, so `S_d` cannot split into linear factors over `ℝ`
  (even counting multiplicity, since `S_d'(-1/2) = d * ((1/2)^{d-1} - (-1/2)^{d-1}) = d / 2^{d-2} > 0`,
  so `-1/2` is a simple root!). -/
theorem upperCutoff_symbol_not_realRooted {d : ℕ} (hd : 3 ≤ d) :
    ¬ ((Polynomial.X + 1 : Polynomial ℝ) ^ d - Polynomial.X ^ d).Splits := by
  intro hsplits
  set S : Polynomial ℝ := (Polynomial.X + 1 : Polynomial ℝ) ^ d - Polynomial.X ^ d
  have hdeg : S.natDegree = d - 1 := upperCutoff_symbol_natDegree (by omega)
  have hcard : S.roots.card = d - 1 := by
    rw [← hdeg]; exact hsplits.natDegree_eq_card_roots.symm
  have hne0 : S ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have heval : ∀ t : ℝ, S.eval t = (t + 1) ^ d - t ^ d := by
    intro t; simp [S]
  rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- Even d = m + m ≥ 4: the ONLY real root of (t + 1)^d - t^d is t = -1/2, and it is simple!
    have hm2 : 2 ≤ m := by omega
    have honly : ∀ r ∈ S.roots, r = -(1 / 2 : ℝ) := by
      intro r hr
      have h0 : (r + 1) ^ d - r ^ d = 0 := by
        rw [← heval r]; exact (Polynomial.mem_roots hne0).mp hr
      have heq_pow : (r + 1) ^ (2 * m) = r ^ (2 * m) := by
        rw [show 2 * m = d by omega]; linarith
      have hsq : ((r + 1) ^ 2) ^ m = (r ^ 2) ^ m := by
        rw [← pow_mul, ← pow_mul]; exact heq_pow
      have hsq_eq : (r + 1) ^ 2 = r ^ 2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := pow_lt_pow_left₀ hlt (sq_nonneg (r + 1)) (by omega : m ≠ 0)
          linarith
        · have := pow_lt_pow_left₀ hgt (sq_nonneg r) (by omega : m ≠ 0)
          linarith
      linarith
    -- Since S.roots.card = d - 1 ≥ 3 and every root equals -1/2, multiplicity of -1/2 is ≥ 2,
    -- which forces S'(-1/2) = 0 — contradiction!
    have hmult : 2 ≤ S.roots.count (-(1 / 2 : ℝ)) := by
      have hsub : S.roots = Multiset.replicate S.roots.card (-(1 / 2 : ℝ)) := by
        rw [Multiset.eq_replicate]
        exact ⟨rfl, honly⟩
      rw [hsub, Multiset.count_replicate_self, hcard]; omega
    have hmul_dvd : (Polynomial.X - Polynomial.C (-(1 / 2 : ℝ))) ^ 2 ∣ S := by
      rw [Polynomial.count_roots] at hmult
      exact dvd_trans (pow_dvd_pow _ hmult) (Polynomial.pow_rootMultiplicity_dvd S (-(1 / 2 : ℝ)))
    -- Differentiating (X - c)^2 * q at c gives 0
    obtain ⟨q, hq⟩ := hmul_dvd
    have hderiv0 : (Polynomial.derivative S).eval (-(1 / 2 : ℝ)) = 0 := by
      rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow]
      simp
    -- Yet S'(t) = d * ((t + 1)^{d - 1} - t^{d - 1}), so at t = -1/2:
    -- S'(-1/2) = d * ((1/2)^{2m-1} - (-1/2)^{2m-1}) = 2 * d * (1/2)^{2m-1} > 0!
    have hderiv_eval : (Polynomial.derivative S).eval (-(1 / 2 : ℝ)) =
        (d : ℝ) * (((-(1 / 2 : ℝ) + 1) ^ (d - 1)) - (-(1 / 2 : ℝ)) ^ (d - 1)) := by
      have hS' : Polynomial.derivative S =
          Polynomial.C (d : ℝ) * (Polynomial.X + 1) ^ (d - 1) -
          Polynomial.C (d : ℝ) * Polynomial.X ^ (d - 1) := by
        simp [S, Polynomial.derivative_pow]
      rw [hS']
      simp [mul_sub]
    have hodd : Odd (d - 1) := ⟨m - 1, by omega⟩
    have hpos_val : 0 < (d : ℝ) * (((-(1 / 2 : ℝ) + 1) ^ (d - 1)) - (-(1 / 2 : ℝ)) ^ (d - 1)) := by
      have h1 : (-(1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) := by norm_num
      rw [h1, Odd.neg_pow hodd]
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hp_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (d - 1) := by positivity
      linarith [mul_pos hd_pos (by linarith : (0 : ℝ) < (1 / 2 : ℝ) ^ (d - 1) - -((1 / 2 : ℝ) ^ (d - 1)))]
    linarith
  · -- Odd d = 2m + 1 ≥ 3: t ↦ t^d is strictly increasing on ℝ, so S(t) = (t + 1)^d - t^d > 0 everywhere!
    have hcard_pos : 0 < S.roots.card := by omega
    obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp hcard_pos
    have h0 : (r + 1) ^ d - r ^ d = 0 := by
      rw [← heval r]; exact (Polynomial.mem_roots hne0).mp hr
    have hlt : r ^ d < (r + 1) ^ d := by
      have hodd : Odd d := ⟨m, hm⟩
      exact hodd.strictMono_pow (by linarith : r < r + 1)
    linarith

/-! ## Part 2: All-`n` (`n ≥ 3`), All-Degree `d ≥ 1` Non-Pólya–Schur Upper Cutoff `RR2` -/

/-- **THEOREM 2 (`realStable_all_deg_upper_cutoff_rr2`)**:
For **every** `n ≥ 3`, **every** degree `d ≥ 1`, every positive homogeneous real-stable
tensor `T : SymTensor d n`, any positive external fields `c : Fin n → ℝ`, and any
upper-cutoff factors `β : Fin n → ℝ` with `β r ∈ [0, 1]` on `r ∉ {u, v}` (setting
`w r d = β r * (c r)^d` and `w r k = (c r)^k` for `k < d`, including the non-Pólya–Schur
interval cutoff `B_r ≤ d - 1` when `β r = 0`), the 2-block marginal table on `(u, v)` is
**globally `RR2`**. -/
theorem realStable_all_deg_upper_cutoff_rr2 {d n : ℕ} (hn : 3 ≤ n) (hd : 1 ≤ d)
    (T : SymTensor d n) (hpos : ∀ a, 0 < T.coeff a) (hRS : RealStable T)
    (c : Fin n → ℝ) (hc : ∀ j, 0 < c j)
    (β : Fin n → ℝ) (hβ0 : ∀ j, 0 ≤ β j) (hβ1 : ∀ j, β j ≤ 1)
    (u v : Fin n) (huv : u ≠ v) :
    let w : Fin n → ℕ → ℝ := fun r k =>
      if k = d ∧ r ≠ u ∧ r ≠ v then β r * (c r) ^ d else (c r) ^ k
    RR2 (fun i j => ∑ x ∈ validCounts d n,
      if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0) := by
  intro w
  let M : ℕ → ℕ → ℝ := fun i j => ∑ x ∈ validCounts d n,
    if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0
  let M_raw : ℕ → ℕ → ℝ := fun i j => ∑ x ∈ validCounts d n,
    if x u = i ∧ x v = j then tensorCountLaw (scaleTensor c T) x else 0
  have hrr2_raw : RR2 M_raw := realStable_merged_rr2 hn T hpos hRS c hc u v huv
  have heq_of_pos : ∀ i j : ℕ, 0 < i + j → M i j = M_raw i j := by
    intro i j hij
    dsimp [M, M_raw]
    refine Finset.sum_congr rfl fun x hx => ?_
    by_cases h : x u = i ∧ x v = j
    · rw [if_pos h, if_pos h, tensorCountLaw_scaleTensor]
      congr 1
      refine Finset.prod_congr rfl fun r _ => ?_
      dsimp [w]
      rw [if_neg]
      rintro ⟨hxrd, hru, hrv⟩
      have htot := mem_validCounts.mp hx
      have hsub : ({u, v, r} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := x) hsub
      have hpair : ∑ q ∈ ({u, v, r} : Finset (Fin n)), x q = x u + x v + x r := by
        rw [Finset.sum_insert (by simp [huv, Ne.symm hru]),
            Finset.sum_insert (by simp [Ne.symm hrv]), Finset.sum_singleton]; ring
      rw [hpair, htot, h.1, h.2, hxrd] at hle; omega
    · rw [if_neg h, if_neg h]
  have h00_le : M 0 0 ≤ M_raw 0 0 := by
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases h : x u = 0 ∧ x v = 0
    · rw [if_pos h, if_pos h, tensorCountLaw_scaleTensor]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun a _ => by split_ifs; exact le_of_lt (hpos a); exact le_refl 0)
      refine Finset.prod_le_prod₀ (fun r _ => by
          dsimp [w]; split_ifs
          · exact mul_nonneg (hβ0 r) (pow_nonneg (le_of_lt (hc r)) _)
          · exact pow_nonneg (le_of_lt (hc r)) _)
        fun r _ => ?_
      dsimp [w]; split_ifs with h3
      · rw [h3.1]; nlinarith [hβ1 r, pow_nonneg (le_of_lt (hc r)) d]
      · exact le_refl _
    · rw [if_neg h, if_neg h]
  have hMraw_nn : ∀ i j, 0 ≤ M_raw i j := by
    intro i j; refine Finset.sum_nonneg fun x _ => ?_
    split_ifs
    · refine Finset.sum_nonneg fun a _ => ?_
      split_ifs; exact le_of_lt (scaleTensor_pos c hc T hpos a); exact le_refl 0
    · exact le_refl 0
  intro i₁ i₂ j₁ j₂ hi hj
  change M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁
  by_cases heq : i₁ = i₂ ∨ j₁ = j₂
  · rcases heq with rfl | rfl <;> linarith
  rw [heq_of_pos i₂ j₂ (by omega), heq_of_pos i₁ j₂ (by omega), heq_of_pos i₂ j₁ (by omega)]
  by_cases h00 : i₁ + j₁ = 0
  · have hi1 : i₁ = 0 := by omega
    have hj1 : j₁ = 0 := by omega
    subst hi1; subst hj1
    exact le_trans (mul_le_mul_of_nonneg_right h00_le (hMraw_nn i₂ j₂))
      (hrr2_raw 0 i₂ 0 j₂ hi hj)
  · rw [heq_of_pos i₁ j₁ (by omega)]
    exact hrr2_raw i₁ i₂ j₁ j₂ hi hj

/-! ## Part 3: Count-Law Derivative Formula and All-`n` Degree-3 Reduction to a Single Minor -/

/-- Exact count-law formula for the partial derivative tensor `deriv u T`:
    `(d + 1) * tensorCountLaw (deriv u T) x = (x u + 1) * tensorCountLaw T (Function.update x u (x u + 1))`. -/
lemma tensorCountLaw_deriv {d n : ℕ} (u : Fin n) (T : SymTensor (d + 1) n) (x : Counts n) :
    ((d + 1 : ℕ) : ℝ) * tensorCountLaw (deriv u T) x =
      ((x u + 1 : ℕ) : ℝ) * tensorCountLaw T (Function.update x u (x u + 1)) := by
  -- Double-count pairs (r : Fin (d + 1), b : Fin (d + 1) → Fin n) with b r = u and occupancy b = update x u (x u + 1)!
  let x' : Counts n := Function.update x u (x u + 1)
  have h1 : ((x u + 1 : ℕ) : ℝ) * tensorCountLaw T x' =
      ∑ b : Fin (d + 1) → Fin n, ∑ r : Fin (d + 1),
        if b r = u ∧ occupancy b = x' then T.coeff b else 0 := by
    unfold tensorCountLaw
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hocc : occupancy b = x'
    · rw [if_pos hocc]
      have hcard : (Finset.univ.filter fun r : Fin (d + 1) => b r = u).card = x u + 1 := by
        have := congrFun hocc u
        simp only [x', Function.update_self] at this
        exact this
      have hsum : (∑ r : Fin (d + 1), if b r = u ∧ occupancy b = x' then T.coeff b else 0) =
          ∑ _r ∈ Finset.univ.filter (fun r : Fin (d + 1) => b r = u), T.coeff b := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext r; simp [hocc]
      rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul]
    · rw [if_neg hocc, mul_zero]
      symm; exact Finset.sum_eq_zero fun r _ => by simp [hocc]
  rw [h1, Finset.sum_comm]
  -- For each r : Fin (d + 1), the inner sum equals tensorCountLaw (deriv u T) x!
  have hinner : ∀ r : Fin (d + 1),
      (∑ b : Fin (d + 1) → Fin n, if b r = u ∧ occupancy b = x' then T.coeff b else 0) =
      tensorCountLaw (deriv u T) x := by
    intro r
    -- Bijection between {b | b r = u} and (Fin d → Fin n) via swap 0 r and Fin.cons!
    let e : (Fin (d + 1) → Fin n) ≃ (Fin (d + 1) → Fin n) :=
      { toFun := fun b => b ∘ Equiv.swap 0 r
        invFun := fun b => b ∘ Equiv.swap 0 r
        left_inv := fun b => by funext i; simp
        right_inv := fun b => by funext i; simp }
    have hocc_swap : ∀ b : Fin (d + 1) → Fin n, occupancy (b ∘ Equiv.swap 0 r) = occupancy b := by
      intro b; funext j; unfold occupancy
      refine Finset.card_bij (fun i _ => Equiv.swap 0 r i) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢; exact hi
      · intro i₁ _ i₂ _ h; exact (Equiv.swap 0 r).injective h
      · intro i hi; refine ⟨Equiv.swap 0 r i, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢; simpa using hi
    rw [← Fintype.sum_equiv e
      (fun b => if b 0 = u ∧ occupancy b = x' then T.coeff b else 0)
      (fun b => if b r = u ∧ occupancy b = x' then T.coeff b else 0)
      (fun b => by
        simp [e, hocc_swap b, T.symm b (Equiv.swap 0 r)])]
    -- Now split b : Fin (d + 1) → Fin n into (b 0, fun i => b i.succ)
    let e2 : (Fin n × (Fin d → Fin n)) ≃ (Fin (d + 1) → Fin n) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun b => (b 0, fun i => b i.succ)
        left_inv := fun ⟨k, a⟩ => by ext <;> simp
        right_inv := fun b => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← Fintype.sum_equiv e2 _ _ (fun _ => rfl), Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u]
    · unfold tensorCountLaw BoldAdvances.deriv
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp [e2]
      have hocc_cons : occupancy (Fin.cons (α := fun _ => Fin n) u a) =
          Function.update (occupancy a) u (occupancy a u + 1) := by
        funext j; unfold occupancy
        by_cases hj : j = u
        · subst hj
          simp only [Function.update_self]
          have hsplit : Finset.univ.filter (fun i : Fin (d + 1) => Fin.cons (α := fun _ => Fin n) j a i = j) =
              insert 0 ((Finset.univ.filter (fun i : Fin d => a i = j)).map ⟨Fin.succ, Fin.succ_injective d⟩) := by
            ext i; refine Fin.cases ?_ ?_ i
            · simp
            · intro k; simp [Fin.succ_ne_zero]
          rw [hsplit, Finset.card_insert_of_notMem (by simp [Fin.succ_ne_zero]), Finset.card_map]
        · simp only [Function.update_of_ne hj]
          have hsplit : Finset.univ.filter (fun i : Fin (d + 1) => Fin.cons (α := fun _ => Fin n) u a i = j) =
              (Finset.univ.filter (fun i : Fin d => a i = j)).map ⟨Fin.succ, Fin.succ_injective d⟩ := by
            ext i; refine Fin.cases ?_ ?_ i
            · simp [Ne.symm hj]
            · intro k; simp
          rw [hsplit, Finset.card_map]
      have hiff : occupancy (Fin.cons (α := fun _ => Fin n) u a) = x' ↔ occupancy a = x := by
        rw [hocc_cons]
        constructor
        · intro h; funext j
          have hj := congrFun h j
          by_cases hju : j = u
          · subst hju; simp only [x', Function.update_self] at hj; omega
          · simpa [x', Function.update_of_ne hju] using hj
        · intro h; rw [h]
      simp [hiff]
    · intro k _ hku
      exact Finset.sum_eq_zero fun a _ => by dsimp [e2]; simp [hku]
    · intro h; exact absurd (Finset.mem_univ u) h
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Unconditional Higher Minor 4 (`realStable_deg3_tilted_minor10_21`)**:
For **every** `n ≥ 2`, every positive degree-3 homogeneous real-stable tensor `T`, and
**every** product of nonnegative `Ordered` weights `w` (arbitrary intervals on ALL `n` blocks!),
`M(1, 0) * M(2, 1) ≤ M(1, 1) * M(2, 0)`. -/
theorem realStable_deg3_tilted_minor10_21 {n : ℕ} (T : SymTensor 3 n)
    (hpos : ∀ a, 0 < T.coeff a) (hRS : RealStable T)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hwo : ∀ j, Ordered (w j))
    (u v : Fin n) (huv : u ≠ v) :
    let M : ℕ → ℕ → ℝ := fun i j => ∑ x ∈ validCounts 3 n,
      if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0
    M 1 0 * M 2 1 ≤ M 1 1 * M 2 0 := by
  intro M
  -- Apply `realStable_deg2_tilted_rr2` to `deriv u T` with shifted weight on `u` (actually `w'` = `w` on `r ≠ u`, constant 1 on `u`, and factor out `w u 1 * w u 2`)!
  let T' : SymTensor 2 n := deriv u T
  have hpos' : ∀ a, 0 < T'.coeff a := fun a => hpos (Fin.cons u a)
  have hRS' : RealStable T' := realStable_deriv u T hpos hRS
  let w' : Fin n → ℕ → ℝ := fun r k => if r = u then 1 else w r k
  have hw0' : ∀ r k, 0 ≤ w' r k := fun r k => by dsimp [w']; split_ifs; norm_num; exact hw0 r k
  have hwo' : ∀ r, Ordered (w' r) := fun r => by
    dsimp [w']; split_ifs
    · intro a b _; simp
    · exact hwo r
  have hrr2' := realStable_deg2_tilted_rr2 T' hpos' hRS' w' hw0' hwo' u v huv 0 1 0 1 (by omega) (by omega)
  dsimp only at hrr2'
  -- Relate M (i + 1) j to M' i j via `tensorCountLaw_deriv`!
  -- Specifically: (i + 1) * M (i + 1) j = 3 * w u (i + 1) * M' i j!
  let M' : ℕ → ℕ → ℝ := fun i j => ∑ x ∈ validCounts 2 n,
    if x u = i ∧ x v = j then tensorCountLaw T' x * ∏ r : Fin n, w' r (x r) else 0
  have hrel : ∀ i j : ℕ, ((i + 1 : ℕ) : ℝ) * M (i + 1) j = 3 * w u (i + 1) * M' i j := by
    intro i j
    dsimp [M, M']
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun y _ => Function.update y u (y u + 1)) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, mem_validCounts] at hy ⊢
      refine ⟨?_, by simp [hy.2.1], by simp [Function.update_of_ne huv.symm, hy.2.2]⟩
      have htot := hy.1
      rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ u)] at htot
      rw [← Finset.add_sum_erase Finset.univ (Function.update y u (y u + 1)) (Finset.mem_univ u)]
      rw [Function.update_self]
      have hsum_er : ∑ r ∈ Finset.univ.erase u, Function.update y u (y u + 1) r =
          ∑ r ∈ Finset.univ.erase u, y r :=
        Finset.sum_congr rfl fun r hr => Function.update_of_ne (Finset.ne_of_mem_erase hr) _ _
      rw [hsum_er]; omega
    · intro y₁ _ y₂ _ heq
      funext r
      have hr := congrFun heq r
      by_cases hru : r = u
      · subst hru; simp only [Function.update_self] at hr; omega
      · simpa [Function.update_of_ne hru] using hr
    · intro x hx
      simp only [Finset.mem_filter, mem_validCounts] at hx
      let y : Counts n := Function.update x u i
      refine ⟨y, ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_validCounts]
        refine ⟨?_, by simp [y], by simp [y, Function.update_of_ne huv.symm, hx.2.2]⟩
        have htot := hx.1
        rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ u), hx.2.1] at htot
        rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ u)]
        have hsum_er : ∑ r ∈ Finset.univ.erase u, y r = ∑ r ∈ Finset.univ.erase u, x r :=
          Finset.sum_congr rfl fun r hr => Function.update_of_ne (Finset.ne_of_mem_erase hr) _ _
        rw [hsum_er]; simp only [y, Function.update_self]; omega
      · funext r
        by_cases hru : r = u
        · subst hru; simp [y, hx.2.1]
        · simp [y, Function.update_of_ne hru]
    · intro y hy
      simp only [Finset.mem_filter] at hy
      have hder := tensorCountLaw_deriv u T y
      rw [hy.2.1] at hder
      have hprod : (∏ r : Fin n, w r (Function.update y u (y u + 1) r)) =
          w u (i + 1) * ∏ r : Fin n, w' r (y r) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
            ← Finset.mul_prod_erase Finset.univ (fun r => w' r (y r)) (Finset.mem_univ u)]
        rw [Function.update_self, hy.2.1, show w' u i = 1 by simp [w'], one_mul]
        congr 1; refine Finset.prod_congr rfl fun r hr => ?_
        have hne := Finset.ne_of_mem_erase hr
        simp [w', hne, Function.update_of_ne hne]
      rw [hprod]
      have hder' : 3 * tensorCountLaw T' y = ((i + 1 : ℕ) : ℝ) * tensorCountLaw T (Function.update y u (y u + 1)) := by
        simpa [T', hy.2.1] using hder
      calc 3 * w u (i + 1) * (tensorCountLaw T' y * ∏ r : Fin n, w' r (y r))
          = w u (i + 1) * (3 * tensorCountLaw T' y) * ∏ r : Fin n, w' r (y r) := by ring
        _ = w u (i + 1) * (((i + 1 : ℕ) : ℝ) * tensorCountLaw T (Function.update y u (y u + 1))) *
              ∏ r : Fin n, w' r (y r) := by rw [hder']
        _ = ((i + 1 : ℕ) : ℝ) * (tensorCountLaw T (Function.update y u (y u + 1)) *
              (w u (i + 1) * ∏ r : Fin n, w' r (y r))) := by ring
  have h10 := hrel 0 0
  have h21 := hrel 1 1
  have h11 := hrel 0 1
  have h20 := hrel 1 0
  norm_num at h10 h21 h11 h20
  have hcoeff_nn : 0 ≤ 9 * w u 1 * w u 2 := by
    have := hw0 u 1; have := hw0 u 2; positivity
  have hmul := mul_le_mul_of_nonneg_left hrr2' hcoeff_nn
  change 9 * w u 1 * w u 2 * (M' 0 0 * M' 1 1) ≤ 9 * w u 1 * w u 2 * (M' 0 1 * M' 1 0) at hmul
  have hlhs : 2 * (M 1 0 * M 2 1) = 9 * w u 1 * w u 2 * (M' 0 0 * M' 1 1) := by
    calc 2 * (M 1 0 * M 2 1) = M 1 0 * (2 * M 2 1) := by ring
      _ = (3 * w u 1 * M' 0 0) * (3 * w u 2 * M' 1 1) := by rw [h10, h21]
      _ = 9 * w u 1 * w u 2 * (M' 0 0 * M' 1 1) := by ring
  have hrhs : 2 * (M 1 1 * M 2 0) = 9 * w u 1 * w u 2 * (M' 0 1 * M' 1 0) := by
    calc 2 * (M 1 1 * M 2 0) = M 1 1 * (2 * M 2 0) := by ring
      _ = (3 * w u 1 * M' 0 1) * (3 * w u 2 * M' 1 0) := by rw [h11, h20]
      _ = 9 * w u 1 * w u 2 * (M' 0 1 * M' 1 0) := by ring
  linarith

/-- **Unconditional Higher Minor 5 (`realStable_deg3_tilted_minor01_12`)**:
Symmetric counterpart of `realStable_deg3_tilted_minor10_21`:
`M(0, 1) * M(1, 2) ≤ M(0, 2) * M(1, 1)` for all `n ≥ 2`, positive degree-3 real-stable `T`,
and arbitrary nonnegative `Ordered` weights `w`. -/
theorem realStable_deg3_tilted_minor01_12 {n : ℕ} (T : SymTensor 3 n)
    (hpos : ∀ a, 0 < T.coeff a) (hRS : RealStable T)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hwo : ∀ j, Ordered (w j))
    (u v : Fin n) (huv : u ≠ v) :
    let M : ℕ → ℕ → ℝ := fun i j => ∑ x ∈ validCounts 3 n,
      if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0
    M 0 1 * M 1 2 ≤ M 0 2 * M 1 1 := by
  intro M
  have h := realStable_deg3_tilted_minor10_21 T hpos hRS w hw0 hwo v u huv.symm
  dsimp only at h
  have hswap : ∀ i j : ℕ,
      (∑ x ∈ validCounts 3 n, if x v = i ∧ x u = j then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0) =
      M j i := by
    intro i j; dsimp [M]; refine Finset.sum_congr rfl fun x _ => by simp [and_comm]
  rw [hswap 1 0, hswap 2 1, hswap 1 1, hswap 2 0] at h
  linarith

private lemma deg3_pos_middle_of_00_21 {n : ℕ} (T : SymTensor 3 n) (hpos : ∀ a, 0 < T.coeff a)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hwo : ∀ j, Ordered (w j))
    (u v : Fin n) (huv : u ≠ v)
    (h00 : 0 < ∑ x ∈ validCounts 3 n, if x u = 0 ∧ x v = 0 then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0)
    (h21 : 0 < ∑ x ∈ validCounts 3 n, if x u = 2 ∧ x v = 1 then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0) :
    0 < ∑ x ∈ validCounts 3 n, if x u = 1 ∧ x v = 1 then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0 := by
  have hex21 : ∃ x ∈ validCounts 3 n, (x u = 2 ∧ x v = 1) ∧ 0 < tensorCountLaw T x * ∏ r : Fin n, w r (x r) := by
    by_contra h; push Not at h
    have hle : (∑ x ∈ validCounts 3 n, if x u = 2 ∧ x v = 1 then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0) ≤ 0 :=
      Finset.sum_nonpos fun x hx => by split_ifs with hc; exact h x hx hc; exact le_refl 0
    linarith
  obtain ⟨x21, hx21, ⟨hx21u, hx21v⟩, hx21pos⟩ := hex21
  have hw_pos21 : ∀ r : Fin n, 0 < w r (x21 r) := fun r => by
    by_contra hle; push Not at hle
    have h0 : w r (x21 r) = 0 := le_antisymm hle (hw0 r _)
    have : ∏ q : Fin n, w q (x21 q) = 0 := Finset.prod_eq_zero (Finset.mem_univ r) h0
    rw [this, mul_zero] at hx21pos; linarith
  have hwu2 : 0 < w u 2 := by simpa [hx21u] using hw_pos21 u
  have hwv1 : 0 < w v 1 := by simpa [hx21v] using hw_pos21 v
  have hwr0 : ∀ r : Fin n, r ≠ u → r ≠ v → 0 < w r 0 := by
    intro r hru hrv
    have hxr0 : x21 r = 0 := by
      have htot := mem_validCounts.mp hx21
      have hsub : ({u, v, r} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := x21) hsub
      have hpair : ∑ q ∈ ({u, v, r} : Finset (Fin n)), x21 q = x21 u + x21 v + x21 r := by
        rw [Finset.sum_insert (by simp [huv, Ne.symm hru]),
            Finset.sum_insert (by simp [Ne.symm hrv]), Finset.sum_singleton]; ring
      rw [hpair, htot, hx21u, hx21v] at hle; omega
    simpa [hxr0] using hw_pos21 r
  have hex00 : ∃ x ∈ validCounts 3 n, (x u = 0 ∧ x v = 0) ∧ 0 < tensorCountLaw T x * ∏ r : Fin n, w r (x r) := by
    by_contra h; push Not at h
    have hle : (∑ x ∈ validCounts 3 n, if x u = 0 ∧ x v = 0 then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0) ≤ 0 :=
      Finset.sum_nonpos fun x hx => by split_ifs with hc; exact h x hx hc; exact le_refl 0
    linarith
  obtain ⟨x00, hx00, ⟨hx00u, hx00v⟩, hx00pos⟩ := hex00
  have hw_pos00 : ∀ r : Fin n, 0 < w r (x00 r) := fun r => by
    by_contra hle; push Not at hle
    have h0 : w r (x00 r) = 0 := le_antisymm hle (hw0 r _)
    have : ∏ q : Fin n, w q (x00 q) = 0 := Finset.prod_eq_zero (Finset.mem_univ r) h0
    rw [this, mul_zero] at hx00pos; linarith
  have hwu0 : 0 < w u 0 := by simpa [hx00u] using hw_pos00 u
  have hwu1 : 0 < w u 1 := by have := hwo u 0 1 (by omega); nlinarith [hw0 u 1]
  have hexr0 : ∃ r₀ : Fin n, r₀ ≠ u ∧ r₀ ≠ v ∧ 1 ≤ x00 r₀ := by
    by_contra hall; push Not at hall
    have htot := mem_validCounts.mp hx00
    have hzero : ∑ r : Fin n, x00 r = 0 := Finset.sum_eq_zero fun r _ => by
      by_cases h1 : r = u
      · subst h1; exact hx00u
      · by_cases h2 : r = v
        · subst h2; exact hx00v
        · have := hall r h1 h2; omega
    omega
  obtain ⟨r₀, hr₀u, hr₀v, hr₀ge⟩ := hexr0
  have hwr₀0 : 0 < w r₀ 0 := hwr0 r₀ hr₀u hr₀v
  have hwr₀k : 0 < w r₀ (x00 r₀) := hw_pos00 r₀
  have hwr₀1 : 0 < w r₀ 1 := by
    have hle3 : x00 r₀ ≤ 3 := by
      have htot := mem_validCounts.mp hx00
      have := Finset.single_le_sum (f := x00) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r₀)
      omega
    have hk : x00 r₀ = 1 ∨ x00 r₀ = 2 ∨ x00 r₀ = 3 := by omega
    rcases hk with h1 | h2 | h3
    · simpa [h1] using hwr₀k
    · rw [h2] at hwr₀k; have := hwo r₀ 0 1 (by omega); nlinarith [hw0 r₀ 1]
    · rw [h3] at hwr₀k
      have ho1 := hwo r₀ 0 2 (by omega)
      have ho2 := hwo r₀ 1 2 (by omega)
      have h2pos : 0 < w r₀ 2 := by nlinarith [hw0 r₀ 2, hw0 r₀ 1]
      have ho0 := hwo r₀ 0 1 (by omega)
      nlinarith [hw0 r₀ 1]
  let a : Fin 3 → Fin n := ![u, v, r₀]
  have hocc_u : occupancy a u = 1 := by
    unfold occupancy; rw [Finset.card_eq_one]
    exact ⟨0, by ext i; fin_cases i <;> simp [a, huv.symm, hr₀u]⟩
  have hocc_v : occupancy a v = 1 := by
    unfold occupancy; rw [Finset.card_eq_one]
    exact ⟨1, by ext i; fin_cases i <;> simp [a, huv, hr₀v]⟩
  have hocc_r₀ : occupancy a r₀ = 1 := by
    unfold occupancy; rw [Finset.card_eq_one]
    exact ⟨2, by ext i; fin_cases i <;> simp [a, Ne.symm hr₀u, Ne.symm hr₀v]⟩
  have hocc_o : ∀ r : Fin n, r ≠ u → r ≠ v → r ≠ r₀ → occupancy a r = 0 := by
    intro r hru hrv hrr; unfold occupancy; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; fin_cases i <;> simp [a, Ne.symm hru, Ne.symm hrv, Ne.symm hrr]
  have hTpos : 0 < tensorCountLaw T (occupancy a) := by
    unfold tensorCountLaw
    have hle := Finset.single_le_sum (f := fun b : Fin 3 → Fin n => if occupancy b = occupancy a then T.coeff b else 0)
      (fun b _ => by split_ifs; exact le_of_lt (hpos b); exact le_refl 0) (Finset.mem_univ a)
    simp only [↓reduceIte] at hle; linarith [hpos a]
  have hPpos : 0 < ∏ r : Fin n, w r (occupancy a r) := by
    refine Finset.prod_pos fun r _ => ?_
    by_cases h1 : r = u
    · subst h1; rwa [hocc_u]
    · by_cases h2 : r = v
      · subst h2; rwa [hocc_v]
      · by_cases h3 : r = r₀
        · subst h3; rwa [hocc_r₀]
        · rw [hocc_o r h1 h2 h3]; exact hwr0 r h1 h2
  have hle := Finset.single_le_sum (f := fun x : Counts n => if x u = 1 ∧ x v = 1 then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0)
    (fun x _ => by
      split_ifs
      · refine mul_nonneg (Finset.sum_nonneg fun b _ => by split_ifs; exact le_of_lt (hpos b); exact le_refl 0)
          (Finset.prod_nonneg fun r _ => hw0 r _)
      · exact le_refl 0) (occupancy_mem_validCounts a)
  rw [if_pos ⟨hocc_u, hocc_v⟩] at hle
  exact lt_of_lt_of_le (mul_pos hTpos hPpos) hle

/-- **THEOREM 3 (`realStable_deg3_rr2_of_minor01`) — Complete Reduction of All-`n` Degree-3
`Ordered`-Tilted `RR2` to a Single Minor**:
For **every** `n ≥ 2`, every positive degree-3 homogeneous real-stable tensor `T : SymTensor 3 n`,
and **every** product of nonnegative `Ordered` weights `w : Fin n → ℕ → ℝ`, global `RR2` of the
2-block marginal table on `(u, v)` is equivalent to the **single** minor
`M(0, 0) * M(1, 1) ≤ M(0, 1) * M(1, 0)`! -/
theorem realStable_deg3_rr2_of_minor01 {n : ℕ} (T : SymTensor 3 n)
    (hpos : ∀ a, 0 < T.coeff a) (hRS : RealStable T)
    (w : Fin n → ℕ → ℝ) (hw0 : ∀ j k, 0 ≤ w j k) (hwo : ∀ j, Ordered (w j))
    (u v : Fin n) (huv : u ≠ v)
    (h01 :
      let M : ℕ → ℕ → ℝ := fun i j => ∑ x ∈ validCounts 3 n,
        if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0
      M 0 0 * M 1 1 ≤ M 0 1 * M 1 0) :
    RR2 (fun i j => ∑ x ∈ validCounts 3 n,
      if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0) := by
  let M : ℕ → ℕ → ℝ := fun i j => ∑ x ∈ validCounts 3 n,
    if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0
  have hMnn : ∀ i j, 0 ≤ M i j := by
    intro i j; refine Finset.sum_nonneg fun x _ => ?_
    split_ifs
    · refine mul_nonneg (Finset.sum_nonneg fun a _ => ?_) (Finset.prod_nonneg fun r _ => hw0 r _)
      split_ifs; exact le_of_lt (hpos a); exact le_refl 0
    · exact le_refl 0
  have hMzero : ∀ i j, 3 < i + j → M i j = 0 := by
    intro i j hij
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [if_neg]; rintro ⟨hxu, hxv⟩
    have htot := mem_validCounts.mp hx
    have hle : x u + x v ≤ 3 := by
      have h1 := Finset.sum_le_sum_of_subset (f := x) (Finset.subset_univ ({u, v} : Finset (Fin n)))
      rw [Finset.sum_pair huv, htot] at h1; exact h1
    omega
  have hm4 : M 1 0 * M 2 1 ≤ M 1 1 * M 2 0 :=
    realStable_deg3_tilted_minor10_21 T hpos hRS w hw0 hwo u v huv
  have hm5 : M 0 1 * M 1 2 ≤ M 0 2 * M 1 1 :=
    realStable_deg3_tilted_minor01_12 T hpos hRS w hw0 hwo u v huv
  have hm1 : M 0 0 * M 1 1 ≤ M 0 1 * M 1 0 := h01
  intro i₁ i₂ j₁ j₂ hi hj
  change M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁
  by_cases heq : i₁ = i₂ ∨ j₁ = j₂
  · rcases heq with rfl | rfl <;> linarith
  by_cases hgt : 3 < i₂ + j₂
  · rw [hMzero i₂ j₂ hgt, mul_zero]; exact mul_nonneg (hMnn _ _) (hMnn _ _)
  have hcases : (i₁ = 0 ∧ i₂ = 1 ∧ j₁ = 0 ∧ j₂ = 1) ∨
      (i₁ = 0 ∧ i₂ = 2 ∧ j₁ = 0 ∧ j₂ = 1) ∨
      (i₁ = 0 ∧ i₂ = 1 ∧ j₁ = 0 ∧ j₂ = 2) ∨
      (i₁ = 1 ∧ i₂ = 2 ∧ j₁ = 0 ∧ j₂ = 1) ∨
      (i₁ = 0 ∧ i₂ = 1 ∧ j₁ = 1 ∧ j₂ = 2) := by omega
  rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact hm1
  · by_cases h00 : M 0 0 = 0
    · rw [h00, zero_mul]; exact mul_nonneg (hMnn _ _) (hMnn _ _)
    · by_cases h21 : M 2 1 = 0
      · rw [h21, mul_zero]; exact mul_nonneg (hMnn _ _) (hMnn _ _)
      · have h00p : 0 < M 0 0 := lt_of_le_of_ne (hMnn 0 0) (Ne.symm h00)
        have h21p : 0 < M 2 1 := lt_of_le_of_ne (hMnn 2 1) (Ne.symm h21)
        have h11p : 0 < M 1 1 := deg3_pos_middle_of_00_21 T hpos w hw0 hwo u v huv h00p h21p
        have h10p : 0 < M 1 0 := by
          have hprod_pos : 0 < M 0 1 * M 1 0 := lt_of_lt_of_le (mul_pos h00p h11p) hm1
          by_contra hle; push Not at hle
          rw [le_antisymm hle (hMnn 1 0), mul_zero] at hprod_pos; linarith
        have hprod := mul_le_mul hm1 hm4 (mul_nonneg (hMnn 1 0) (hMnn 2 1)) (mul_nonneg (hMnn 0 1) (hMnn 1 0))
        have hpos_cancel : 0 < M 1 1 * M 1 0 := mul_pos h11p h10p
        nlinarith
  · by_cases h00 : M 0 0 = 0
    · rw [h00, zero_mul]; exact mul_nonneg (hMnn _ _) (hMnn _ _)
    · by_cases h12 : M 1 2 = 0
      · rw [h12, mul_zero]; exact mul_nonneg (hMnn _ _) (hMnn _ _)
      · have h00p : 0 < M 0 0 := lt_of_le_of_ne (hMnn 0 0) (Ne.symm h00)
        have h12p : 0 < M 1 2 := lt_of_le_of_ne (hMnn 1 2) (Ne.symm h12)
        have h00p' : 0 < ∑ x ∈ validCounts 3 n, if x v = 0 ∧ x u = 0 then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0 := by
          simpa only [and_comm] using h00p
        have h12p' : 0 < ∑ x ∈ validCounts 3 n, if x v = 2 ∧ x u = 1 then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0 := by
          simpa only [and_comm] using h12p
        have h11p : 0 < M 1 1 := by
          simpa only [and_comm] using deg3_pos_middle_of_00_21 T hpos w hw0 hwo v u huv.symm h00p' h12p'
        have h01p : 0 < M 0 1 := by
          have hprod_pos : 0 < M 0 1 * M 1 0 := lt_of_lt_of_le (mul_pos h00p h11p) hm1
          by_contra hle; push Not at hle
          rw [le_antisymm hle (hMnn 0 1), zero_mul] at hprod_pos; linarith
        have hprod := mul_le_mul hm1 hm5 (mul_nonneg (hMnn 0 1) (hMnn 1 2)) (mul_nonneg (hMnn 0 1) (hMnn 1 0))
        have hpos_cancel : 0 < M 1 1 * M 0 1 := mul_pos h11p h01p
        nlinarith
  · exact hm4
  · exact hm5

/-! ## Part 4: All-`n` (`n ≥ 4`) Degree-3 Lower-Cutoff `RR2` at the Exact `3/4` Boundary -/

/-- **THEOREM 4 (`realStable_deg3_lower_cutoff_boundary_rr2`)**:
For **every** `n ≥ 4`, every positive degree-3 homogeneous real-stable tensor `T : SymTensor 3 n`,
any distinct `u, v, r₀ : Fin n`, any lower-cutoff `Ordered` weight on `r₀` of the form
`w_{r₀} = (0, w₁, w₂, w₃)` with `w₁ > 0`, `w₂ > 0`, `0 ≤ w₃`, and
`w₃ ≤ (3 / 4) * w₂² / w₁` (the exact Borcea–Brändén discriminant-zero boundary of `B_{r₀} ≥ 1`),
and any positive external fields `c_r > 0` on `r ∉ {u, v, r₀}`, the 2-block marginal table on
`(u, v)` is **globally `RR2`**. -/
theorem realStable_deg3_lower_cutoff_boundary_rr2 {n : ℕ} (hn : 4 ≤ n)
    (T : SymTensor 3 n) (hpos : ∀ a, 0 < T.coeff a) (hRS : RealStable T)
    (u v r₀ : Fin n) (huv : u ≠ v) (hru : r₀ ≠ u) (hrv : r₀ ≠ v)
    (w₁ w₂ w₃ : ℝ) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 ≤ w₃)
    (hbound : 4 * w₁ * w₃ ≤ 3 * w₂ ^ 2)
    (c : Fin n → ℝ) (hc : ∀ j, 0 < c j) :
    let w : Fin n → ℕ → ℝ := fun r k =>
      if r = r₀ then (if k = 0 then 0 else if k = 1 then w₁ else if k = 2 then w₂ else if k = 3 then w₃ else 0)
      else (c r) ^ k
    RR2 (fun i j => ∑ x ∈ validCounts 3 n,
      if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0) := by
  intro w
  have hw0 : ∀ r k, 0 ≤ w r k := by
    intro r k; dsimp [w]; split_ifs
    · norm_num
    · exact le_of_lt hw₁
    · exact le_of_lt hw₂
    · exact hw₃
    · norm_num
    · exact pow_nonneg (le_of_lt (hc r)) _
  have hwo : ∀ r, Ordered (w r) := by
    intro r a b hab; dsimp [w]
    by_cases hr : r = r₀
    · subst hr; simp only [↓reduceIte]
      rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;> simp <;>
        first | omega | (split_ifs <;> nlinarith) | nlinarith
    · simp only [hr, ↓reduceIte]
      have : (c r) ^ a * (c r) ^ (b + 1) = (c r) ^ (a + 1) * (c r) ^ b := by
        rw [← pow_add, ← pow_add, show a + (b + 1) = a + 1 + b by omega]
      linarith
  -- By Theorem 3 (`realStable_deg3_rr2_of_minor01`), it suffices to prove Minor 1: M 0 0 * M 1 1 ≤ M 0 1 * M 1 0!
  refine realStable_deg3_rr2_of_minor01 T hpos hRS w hw0 hwo u v huv ?_
  dsimp only
  -- Apply `realStable_merged_rr2` to `T' = deriv r₀ T` (degree 2!) with external field
  -- c'(r₀) = w₂ / (2 * w₁) > 0 and c'(r) = c r for r ≠ r₀!
  let T' : SymTensor 2 n := deriv r₀ T
  have hpos' : ∀ a, 0 < T'.coeff a := fun a => hpos (Fin.cons r₀ a)
  have hRS' : RealStable T' := realStable_deriv r₀ T hpos hRS
  let c' : Fin n → ℝ := fun r => if r = r₀ then w₂ / (2 * w₁) else c r
  have hc' : ∀ r, 0 < c' r := fun r => by dsimp [c']; split_ifs; positivity; exact hc r
  have hrr2' := realStable_merged_rr2 (by omega : 3 ≤ n) T' hpos' hRS' c' hc' u v huv 0 1 0 1 (by omega) (by omega)
  dsimp only at hrr2'
  let M : ℕ → ℕ → ℝ := fun i j => ∑ x ∈ validCounts 3 n,
    if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0
  let M' : ℕ → ℕ → ℝ := fun i j => ∑ y ∈ validCounts 2 n,
    if y u = i ∧ y v = j then tensorCountLaw (scaleTensor c' T') y else 0
  -- Compare M i j with 3 * w₁ * M' i j for (i, j) ∈ {(0,0), (1,1), (1,0), (0,1)}!
  -- Using `tensorCountLaw_deriv r₀ T y`:
  -- 3 * tensorCountLaw T' y = (y r₀ + 1) * tensorCountLaw T (update y r₀ (y r₀ + 1)).
  -- So for y ∈ validCounts 2 n with y u = i, y v = j:
  --   3 * w₁ * tensorCountLaw (scaleTensor c' T') y
  --   = (y r₀ + 1) * w₁ * (w₂ / (2 w₁))^(y r₀) * (∏_{r ≠ r₀} c_r^{y r}) * tensorCountLaw T (update y r₀ (y r₀ + 1)).
  -- Check the r₀-factor for y r₀ = 0, 1, 2:
  --   y r₀ = 0 (x r₀ = 1): 1 * w₁ * 1 = w₁ = w r₀ 1 (EXACT!)
  --   y r₀ = 1 (x r₀ = 2): 2 * w₁ * (w₂ / (2 w₁)) = w₂ = w r₀ 2 (EXACT!)
  --   y r₀ = 2 (x r₀ = 3): 3 * w₁ * (w₂ / (2 w₁))² = (3/4) * w₂² / w₁ ≥ w₃ = w r₀ 3!
  have hterm_cmp : ∀ y ∈ validCounts 2 n,
      let x := Function.update y r₀ (y r₀ + 1)
      tensorCountLaw T x * ∏ r : Fin n, w r (x r) ≤
        3 * w₁ * tensorCountLaw (scaleTensor c' T') y ∧
      (y r₀ ≤ 1 → tensorCountLaw T x * ∏ r : Fin n, w r (x r) =
        3 * w₁ * tensorCountLaw (scaleTensor c' T') y) := by
    intro y hy x
    rw [tensorCountLaw_scaleTensor]
    have hder : 3 * tensorCountLaw T' y = ((y r₀ + 1 : ℕ) : ℝ) * tensorCountLaw T x := by
      simpa [T', x] using tensorCountLaw_deriv r₀ T y
    have hprod_rest : (∏ r ∈ Finset.univ.erase r₀, w r (x r)) = ∏ r ∈ Finset.univ.erase r₀, (c' r) ^ (y r) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      have hne := Finset.ne_of_mem_erase hr
      simp [w, c', x, hne, Function.update_of_ne hne]
    have hprod_w : (∏ r : Fin n, w r (x r)) = w r₀ (y r₀ + 1) * ∏ r ∈ Finset.univ.erase r₀, (c' r) ^ (y r) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀), hprod_rest]
      simp [x]
    have hprod_c' : (∏ r : Fin n, (c' r) ^ (y r)) = (w₂ / (2 * w₁)) ^ (y r₀) * ∏ r ∈ Finset.univ.erase r₀, (c' r) ^ (y r) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
      simp [c']
    have hyle : y r₀ ≤ 2 := by
      have htot := mem_validCounts.mp hy
      have := Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r₀)
      omega
    have hTnn : 0 ≤ tensorCountLaw T x := Finset.sum_nonneg fun a _ => by split_ifs; exact le_of_lt (hpos a); exact le_refl 0
    have hPnn : 0 ≤ ∏ r ∈ Finset.univ.erase r₀, (c' r) ^ (y r) :=
      Finset.prod_nonneg fun r _ => pow_nonneg (le_of_lt (hc' r)) _
    have hrhs_eq : 3 * w₁ * (tensorCountLaw T' y * ∏ r : Fin n, (c' r) ^ (y r)) =
        (((y r₀ + 1 : ℕ) : ℝ) * w₁ * (w₂ / (2 * w₁)) ^ (y r₀)) *
          (tensorCountLaw T x * ∏ r ∈ Finset.univ.erase r₀, (c' r) ^ (y r)) := by
      rw [hprod_c']
      calc 3 * w₁ * (tensorCountLaw T' y * ((w₂ / (2 * w₁)) ^ (y r₀) * ∏ r ∈ Finset.univ.erase r₀, (c' r) ^ (y r)))
          = (3 * tensorCountLaw T' y) * (w₁ * (w₂ / (2 * w₁)) ^ (y r₀) * ∏ r ∈ Finset.univ.erase r₀, (c' r) ^ (y r)) := by ring
        _ = (((y r₀ + 1 : ℕ) : ℝ) * tensorCountLaw T x) * (w₁ * (w₂ / (2 * w₁)) ^ (y r₀) * ∏ r ∈ Finset.univ.erase r₀, (c' r) ^ (y r)) := by rw [hder]
        _ = (((y r₀ + 1 : ℕ) : ℝ) * w₁ * (w₂ / (2 * w₁)) ^ (y r₀)) *
              (tensorCountLaw T x * ∏ r ∈ Finset.univ.erase r₀, (c' r) ^ (y r)) := by ring
    have hlhs_eq : tensorCountLaw T x * ∏ r : Fin n, w r (x r) =
        w r₀ (y r₀ + 1) * (tensorCountLaw T x * ∏ r ∈ Finset.univ.erase r₀, (c' r) ^ (y r)) := by
      rw [hprod_w]; ring
    rw [hlhs_eq, hrhs_eq]
    have hcases : y r₀ = 0 ∨ y r₀ = 1 ∨ y r₀ = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [h0]; simp [w]
    · rw [h1]; simp only [w, ↓reduceIte]
      have heq1 : ((1 + 1 : ℕ) : ℝ) * w₁ * (w₂ / (2 * w₁)) ^ 1 = w₂ := by
        rw [pow_one]; push_cast; field_simp [ne_of_gt hw₁]
      rw [heq1]; exact ⟨le_refl _, fun _ => rfl⟩
    · rw [h2]; simp only [w, ↓reduceIte]
      have hle2 : w₃ ≤ ((2 + 1 : ℕ) : ℝ) * w₁ * (w₂ / (2 * w₁)) ^ 2 := by
        push_cast
        have : (3 : ℝ) * w₁ * (w₂ / (2 * w₁)) ^ 2 = (3 * w₂ ^ 2) / (4 * w₁) := by
          field_simp [ne_of_gt hw₁]; ring
        rw [this, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * w₁)]
        linarith
      exact ⟨mul_le_mul_of_nonneg_right hle2 (mul_nonneg hTnn hPnn), fun hle1 => by omega⟩
  -- Now lift to sums M i j vs 3 * w₁ * M' i j!
  -- Every x ∈ validCounts 3 n with w r₀ (x r₀) ≠ 0 has x r₀ ≥ 1, so it is in the image of y ↦ update y r₀ (y r₀ + 1)!
  have hsum_rel : ∀ i j : ℕ,
      M i j ≤ 3 * w₁ * M' i j ∧ (1 ≤ i + j → M i j = 3 * w₁ * M' i j) := by
    intro i j
    -- Filter M i j to x with x r₀ ≥ 1 (terms with x r₀ = 0 vanish since w r₀ 0 = 0!)
    have hM_filt : M i j = ∑ x ∈ (validCounts 3 n).filter (fun x => x u = i ∧ x v = j ∧ 1 ≤ x r₀),
        tensorCountLaw T x * ∏ r : Fin n, w r (x r) := by
      dsimp [M]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h1 : x u = i ∧ x v = j
      · by_cases h2 : 1 ≤ x r₀
        · simp [h1, h2]
        · have hx0 : x r₀ = 0 := by omega
          have hprod0 : (∏ r : Fin n, w r (x r)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [w, hx0])
          simp [h1, h2, hprod0]
      · rw [if_neg h1, if_neg (by tauto)]
    have hM'_filt : 3 * w₁ * M' i j =
        ∑ y ∈ (validCounts 2 n).filter (fun y => y u = i ∧ y v = j),
          3 * w₁ * tensorCountLaw (scaleTensor c' T') y := by
      dsimp [M']; rw [← Finset.sum_filter, Finset.mul_sum]
    -- Bijection between the two filtered finsets via y ↦ update y r₀ (y r₀ + 1)!
    have hbij : (∑ x ∈ (validCounts 3 n).filter (fun x => x u = i ∧ x v = j ∧ 1 ≤ x r₀),
          tensorCountLaw T x * ∏ r : Fin n, w r (x r)) =
        ∑ y ∈ (validCounts 2 n).filter (fun y => y u = i ∧ y v = j),
          tensorCountLaw T (Function.update y r₀ (y r₀ + 1)) * ∏ r : Fin n, w r (Function.update y r₀ (y r₀ + 1) r) := by
      symm
      refine Finset.sum_bij (fun y _ => Function.update y r₀ (y r₀ + 1)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro y hy
        simp only [Finset.mem_filter, mem_validCounts] at hy ⊢
        refine ⟨?_, by simp [Function.update_of_ne hru.symm, hy.2.1],
            by simp [Function.update_of_ne hrv.symm, hy.2.2], by simp⟩
        have htot := hy.1
        rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ r₀)] at htot
        rw [← Finset.add_sum_erase Finset.univ (Function.update y r₀ (y r₀ + 1)) (Finset.mem_univ r₀)]
        rw [Function.update_self]
        have hsum_er : ∑ r ∈ Finset.univ.erase r₀, Function.update y r₀ (y r₀ + 1) r =
            ∑ r ∈ Finset.univ.erase r₀, y r :=
          Finset.sum_congr rfl fun r hr => Function.update_of_ne (Finset.ne_of_mem_erase hr) _ _
        rw [hsum_er]; omega
      · intro y₁ _ y₂ _ heq
        funext r
        have hr := congrFun heq r
        by_cases hrr : r = r₀
        · subst hrr; simp only [Function.update_self] at hr; omega
        · simpa [Function.update_of_ne hrr] using hr
      · intro x hx
        simp only [Finset.mem_filter, mem_validCounts] at hx
        let y : Counts n := Function.update x r₀ (x r₀ - 1)
        refine ⟨y, ?_, ?_⟩
        · simp only [Finset.mem_filter, mem_validCounts]
          refine ⟨?_, by simp [y, Function.update_of_ne hru.symm, hx.2.1],
              by simp [y, Function.update_of_ne hrv.symm, hx.2.2.1]⟩
          have htot := hx.1
          rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ r₀)] at htot
          rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ r₀)]
          have hsum_er : ∑ r ∈ Finset.univ.erase r₀, y r = ∑ r ∈ Finset.univ.erase r₀, x r :=
            Finset.sum_congr rfl fun r hr => Function.update_of_ne (Finset.ne_of_mem_erase hr) _ _
          rw [hsum_er]; simp only [y, Function.update_self]; omega
        · funext r
          by_cases hrr : r = r₀
          · subst hrr; simp [y]; omega
          · simp [y, Function.update_of_ne hrr]
    rw [hM_filt, hbij, hM'_filt]
    constructor
    · refine Finset.sum_le_sum fun y hy => ?_
      simp only [Finset.mem_filter] at hy
      exact (hterm_cmp y hy.1).1
    · intro hij
      refine Finset.sum_congr rfl fun y hy => ?_
      simp only [Finset.mem_filter] at hy
      have hyr0 : y r₀ ≤ 1 := by
        have htot := mem_validCounts.mp hy.1
        have hsub : ({u, v, r₀} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset (f := y) hsub
        have hpair : ∑ q ∈ ({u, v, r₀} : Finset (Fin n)), y q = y u + y v + y r₀ := by
          rw [Finset.sum_insert (by simp [huv, Ne.symm hru]),
              Finset.sum_insert (by simp [Ne.symm hrv]), Finset.sum_singleton]; ring
        rw [hpair, htot, hy.2.1, hy.2.2] at hle; omega
      exact (hterm_cmp y hy.1).2 hyr0
  have h00_le := (hsum_rel 0 0).1
  have h11_eq := (hsum_rel 1 1).2 (by omega)
  have h01_eq := (hsum_rel 0 1).2 (by omega)
  have h10_eq := (hsum_rel 1 0).2 (by omega)
  have hM11_nn : 0 ≤ M 1 1 := Finset.sum_nonneg fun x _ => by
    split_ifs
    · refine mul_nonneg (Finset.sum_nonneg fun a _ => by split_ifs; exact le_of_lt (hpos a); exact le_refl 0)
        (Finset.prod_nonneg fun r _ => hw0 r _)
    · exact le_refl 0
  have hcoeff_nn : 0 ≤ (3 * w₁) ^ 2 := by positivity
  calc M 0 0 * M 1 1
      ≤ (3 * w₁ * M' 0 0) * (3 * w₁ * M' 1 1) := by
        rw [← h11_eq]; exact mul_le_mul_of_nonneg_right h00_le hM11_nn
    _ = (3 * w₁) ^ 2 * (M' 0 0 * M' 1 1) := by ring
    _ ≤ (3 * w₁) ^ 2 * (M' 0 1 * M' 1 0) := mul_le_mul_of_nonneg_left hrr2' hcoeff_nn
    _ = (3 * w₁ * M' 0 1) * (3 * w₁ * M' 1 0) := by ring
    _ = M 0 1 * M 1 0 := by rw [← h01_eq, ← h10_eq]

end IntervalUrns.NonPolyaSchur
