import research.IntervalUrns.StronglyRayleighMultiInterval
import research.IntervalUrns.IntervalRR2

/-!
# Non-Commuting All-`k` Unit-Box `RR₂` Minor for All Real-Stable & Strongly Rayleigh Measures

This module proves an **all-degree (`d ≥ 2`), all-`n` (`n ≥ 4`), all-rung (`k = n - 2`
non-commuting background blocks)** `RR₂` minor theorem for **every** homogeneous real-stable
tensor `T : SymTensor d n` and **every** homogeneous Strongly Rayleigh measure `IsHomogeneousSR d μ`,
with **zero commutativity**, **zero determinantal**, and **zero strict-positivity** assumptions:

> For every `u ≠ v : Fin n`, every `i₁, j₁ : ℕ`, and every `L : Fin n → ℕ` with
> `i₁ + j₁ + ∑ r ∈ (univ.erase u).erase v, L r = d - 2`, the `(u, v)` marginal table `M` of
> `srBlockLaw d μ ∅ 1 block` restricted to the `k`-dimensional box `∏_{r ∉ {u, v}} [L r, L r + 1]`
> satisfies
> `M i₁ j₁ * M (i₁ + 1) (j₁ + 1) ≤ M (i₁ + 1) j₁ * M i₁ (j₁ + 1)`.

In particular (`stronglyRayleigh_deg4_4block_12_12_minor`), this resolves the non-commuting
`d = 4, n = 4` (`k = 2`) `(0, 0) < (1, 1)` minor under `[1, 2] × [1, 2]` (and its all-`k`
generalization `d = k + 2, n = k + 2` under `[1, 2]^k`)!

## Proof Architecture (Derivative-Rescaling Reduction to Degree 2)

1. **Positive Perturbation (`perturbTensor`)**: Composing `T` with `z_j ↦ z_j + ε ∑_i z_i` (`ε > 0`)
   preserves `RealStable` in 1 line, makes every entry strictly positive, and converges to `T` as
   `ε → 0⁺`.
2. **Iterated Differentiation (`derivIter`)**: Choosing any `b : Fin (d - 2) → Fin n` with
   `occupancy b u = i₁`, `occupancy b v = j₁`, and `occupancy b r = L r` (`r ∉ {u, v}`),
   iterating `realStable_deriv` along `b` produces a strictly positive degree-2 real-stable
   tensor `derivIter b T_ε : SymTensor 2 n`.
3. **Coordinate Rescaling (`scaleTensor`)**: Rescaling each background coordinate `r ∉ {u, v}` by
   `λ r = 1 / (L r + 1) > 0` (leaving `u, v` unscaled) preserves `RealStable` and **exactly cancels**
   every factorial ratio between `tensorCountLaw T_ε` on `∏_{r ∉ {u, v}} [L r, L r + 1]` and
   `tensorCountLaw T₂` on `∏_{r ∉ {u, v}} [0, 1]`!
4. **Degree-2 All-`n` Engine**: Applying `pf2TiltRR2_deg2_all_n n` (PR #207) to `T₂` with
   `intervalWeight 0 1` on every `r ∉ {u, v}` yields `M₂ 0 0 * M₂ 1 1 ≤ M₂ 1 0 * M₂ 0 1`, which
   rescales identically to `M i₁ j₁ * M (i₁ + 1) (j₁ + 1) ≤ M (i₁ + 1) j₁ * M i₁ (j₁ + 1)`.
5. **Limit `ε = 1 / (m + 1) → 0⁺`**: Transfers the closed inequality to all nonnegative `T` and
   lifts to `IsHomogeneousSR d μ` via `srBlockLaw_tensor_encoding`.
-/

open scoped BigOperators
open Filter Topology
open IntervalUrns IntervalUrns.Conjectures IntervalUrns.CoupConjectures
open IntervalUrns.BoldAdvances BrandenHuhULC
open IntervalUrns.RealStablePolyaSchur IntervalUrns.StronglyRayleighLadder
open IntervalUrns.StronglyRayleighMultiInterval IntervalUrns.StronglyRayleighIntervalReport

namespace IntervalUrns.StronglyRayleighAllKBoxes

/-! ### Part 1: Combinatorial Fiber Lemmas for `SymTensor` -/

/-- If `a, b : Fin d → Fin n` have the same occupancy vector, there is a permutation `σ` with
`a ∘ σ = b`. -/
lemma exists_perm_of_occupancy_eq {d n : ℕ} {a b : Fin d → Fin n} (h : occupancy a = occupancy b) :
    ∃ σ : Equiv.Perm (Fin d), a ∘ σ = b := by
  have hcard : ∀ r : Fin n, Fintype.card {t : Fin d // a t = r} = Fintype.card {t : Fin d // b t = r} := fun r => by
    simp only [Fintype.card_subtype]
    exact congrFun h r
  let e : (r : Fin n) → {t : Fin d // a t = r} ≃ {t : Fin d // b t = r} :=
    fun r => Fintype.equivOfCardEq (hcard r)
  let σ : Equiv.Perm (Fin d) :=
    (Equiv.sigmaFiberEquiv b).symm.trans
      ((Equiv.sigmaCongrRight fun r => (e r).symm).trans (Equiv.sigmaFiberEquiv a))
  refine ⟨σ, funext fun t => ?_⟩
  change a ((e (b t)).symm ⟨t, rfl⟩).1 = b t
  exact ((e (b t)).symm ⟨t, rfl⟩).2

/-- Symmetric tensors take the same value on all tuples with the same occupancy vector. -/
lemma symTensor_coeff_eq_of_occupancy_eq {d n : ℕ} (T : SymTensor d n) {a b : Fin d → Fin n}
    (h : occupancy a = occupancy b) : T.coeff a = T.coeff b := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_occupancy_eq h
  rw [← hσ, T.symm]

/-- Multinomial fiber cardinality: for any `x ∈ validCounts d n`,
`((univ.filter fun a : Fin d → Fin n => occupancy a = x).card : ℝ) = d! / ∏ r, (x r)!`. -/
lemma card_occupancy_fiber {d n : ℕ} {x : Counts n} (hx : x ∈ validCounts d n) :
    ((Finset.univ.filter fun a : Fin d → Fin n => occupancy a = x).card : ℝ) =
    (d.factorial : ℝ) / ∏ r : Fin n, ((x r).factorial : ℝ) := by
  let ν : Counts n → ℝ := fun y => if y = x then 1 else 0
  have hsum := sum_assignLawOfCountLaw (m := d) ν (fun _ => 1)
  have hrhs : (∑ y ∈ validCounts d n, ν y * 1) = 1 := by
    rw [Finset.sum_eq_single x]
    · simp [ν]
    · intro y _ hne; simp [ν, hne]
    · intro hnot; exact absurd hx hnot
  rw [hrhs] at hsum
  have hlhs : (∑ a : Fin d → Fin n, assignLawOfCountLaw ν a * 1) =
      ((Finset.univ.filter fun a : Fin d → Fin n => occupancy a = x).card : ℝ) *
        ((∏ r : Fin n, ((x r).factorial : ℝ)) / (d.factorial : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin d → Fin n => occupancy a = x)]
    have hz : ∑ a ∈ Finset.univ.filter (fun a : Fin d → Fin n => ¬ occupancy a = x),
        assignLawOfCountLaw ν a * 1 = 0 := by
      apply Finset.sum_eq_zero; intro a ha
      have hne := (Finset.mem_filter.mp ha).2
      simp [assignLawOfCountLaw, ν, hne]
    rw [hz, add_zero]
    have hconst : ∀ a ∈ Finset.univ.filter (fun a : Fin d → Fin n => occupancy a = x),
        assignLawOfCountLaw ν a * 1 = ((∏ r : Fin n, ((x r).factorial : ℝ)) / (d.factorial : ℝ)) := by
      intro a ha
      have heq := (Finset.mem_filter.mp ha).2
      simp [assignLawOfCountLaw, ν, heq]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hlhs] at hsum
  have hprod_ne : (∏ r : Fin n, ((x r).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [eq_div_iff hprod_ne]
  have : ((Finset.univ.filter fun a : Fin d → Fin n => occupancy a = x).card : ℝ) *
      (∏ r : Fin n, ((x r).factorial : ℝ)) / (d.factorial : ℝ) = 1 := by
    linear_combination hsum
  exact (div_eq_iff hfac_ne).mp this |>.trans (one_mul _)

/-- Every valid count vector `x ∈ validCounts d n` is realized by some tuple `a : Fin d → Fin n`. -/
lemma exists_tuple_of_mem_validCounts {d n : ℕ} {x : Counts n} (hx : x ∈ validCounts d n) :
    ∃ a : Fin d → Fin n, occupancy a = x := by
  have hcard := card_occupancy_fiber hx
  have hpos : (0 : ℝ) < ((Finset.univ.filter fun a : Fin d → Fin n => occupancy a = x).card : ℝ) := by
    rw [hcard]
    exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos d))
      (Finset.prod_pos fun r _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hne : (Finset.univ.filter fun a : Fin d → Fin n => occupancy a = x).Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  obtain ⟨a, ha⟩ := hne
  exact ⟨a, (Finset.mem_filter.mp ha).2⟩

/-- Explicit multinomial formula for `tensorCountLaw T x` when `occupancy a = x`. -/
lemma tensorCountLaw_eq_multinomial_mul_coeff {d n : ℕ} (T : SymTensor d n)
    {a : Fin d → Fin n} {x : Counts n} (ha : occupancy a = x) :
    tensorCountLaw T x = ((d.factorial : ℝ) / ∏ r : Fin n, ((x r).factorial : ℝ)) * T.coeff a := by
  unfold tensorCountLaw
  rw [← Finset.sum_filter]
  have hconst : ∀ b ∈ Finset.univ.filter (fun b : Fin d → Fin n => occupancy b = x),
      T.coeff b = T.coeff a := fun b hb =>
    symTensor_coeff_eq_of_occupancy_eq T ((Finset.mem_filter.mp hb).2.trans ha.symm)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hx : x ∈ validCounts d n := ha ▸ occupancy_mem_validCounts a
  rw [card_occupancy_fiber hx]

/-! ### Part 2: Positive Perturbation, Iterated Differentiation, and Coordinate Rescaling -/

/-- Positive linear perturbation `z_j ↦ z_j + ε ∑_i z_i` of a symmetric tensor `T : SymTensor d n`. -/
noncomputable def perturbTensor {d n : ℕ} (ε : ℝ) (T : SymTensor d n) : SymTensor d n where
  coeff a := ∑ c : Fin d → Fin n, T.coeff c * ∏ t : Fin d, ((if c t = a t then (1 : ℝ) else 0) + ε)
  symm a σ := by
    refine Finset.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin n))) (fun _ => by simp) fun c _ => ?_
    change T.coeff c * ∏ t : Fin d, ((if c t = a (σ t) then (1 : ℝ) else 0) + ε) =
      T.coeff (c ∘ σ.symm) * ∏ t : Fin d, ((if (c ∘ σ.symm) t = a t then (1 : ℝ) else 0) + ε)
    rw [T.symm c σ.symm]
    congr 1
    refine Finset.prod_equiv σ (fun _ => by simp) fun t _ => by simp

lemma evalC_perturbTensor {d n : ℕ} (ε : ℝ) (T : SymTensor d n) (z : Fin n → ℂ) :
    evalC (perturbTensor ε T) z = evalC T (fun j => z j + (ε : ℂ) * ∑ i : Fin n, z i) := by
  unfold evalC perturbTensor
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_add]
  have h1 : ∀ a : Fin d → Fin n,
      (∑ c : Fin d → Fin n, (T.coeff c : ℂ) *
        ∏ t : Fin d, ((if c t = a t then (1 : ℂ) else 0) + (ε : ℂ))) * (∏ t : Fin d, z (a t)) =
      ∑ c : Fin d → Fin n, (T.coeff c : ℂ) *
        ∏ t : Fin d, (((if c t = a t then (1 : ℂ) else 0) + (ε : ℂ)) * z (a t)) := fun a => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => by rw [mul_assoc, Finset.prod_mul_distrib]
  have hcast : ∀ a : Fin d → Fin n,
      (∑ c : Fin d → Fin n, (T.coeff c : ℂ) *
        ∏ t : Fin d, (↑(if c t = a t then (1 : ℝ) else 0) + (ε : ℂ))) * (∏ t : Fin d, z (a t)) =
      ∑ c : Fin d → Fin n, (T.coeff c : ℂ) *
        ∏ t : Fin d, (((if c t = a t then (1 : ℂ) else 0) + (ε : ℂ)) * z (a t)) := fun a => by
    rw [← h1 a]; congr 1; refine Finset.sum_congr rfl fun c _ => ?_
    congr 1; refine Finset.prod_congr rfl fun t _ => by split_ifs <;> simp
  simp_rw [hcast]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have hfactor : ∀ t : Fin d,
      z (c t) + (ε : ℂ) * ∑ i : Fin n, z i =
      ∑ j : Fin n, (((if c t = j then (1 : ℂ) else 0) + (ε : ℂ)) * z j) := fun t => by
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_eq_single (c t)]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hfactor]
  rw [Fintype.prod_sum]

lemma perturbTensor_realStable {d n : ℕ} {ε : ℝ} (hε : 0 < ε) {T : SymTensor d n}
    (hRS : RealStable T) : RealStable (perturbTensor ε T) := by
  intro z hz
  rw [evalC_perturbTensor]
  refine hRS _ fun j => ?_
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.im_sum]
  have hsum : 0 ≤ ∑ i : Fin n, (z i).im := Finset.sum_nonneg fun i _ => le_of_lt (hz i)
  linarith [hz j, mul_nonneg (le_of_lt hε) hsum]

lemma perturbTensor_pos {d n : ℕ} {ε : ℝ} (hε : 0 < ε) {T : SymTensor d n}
    (hRS : RealStable T) (hnn : ∀ a, 0 ≤ T.coeff a) (a : Fin d → Fin n) :
    0 < (perturbTensor ε T).coeff a := by
  -- First show `∃ c₀, 0 < T.coeff c₀` from `evalC T (fun _ => Complex.I) ≠ 0`.
  have hex : ∃ c₀ : Fin d → Fin n, 0 < T.coeff c₀ := by
    by_contra h
    push Not at h
    have hz : ∀ c, T.coeff c = 0 := fun c => le_antisymm (h c) (hnn c)
    have hne := hRS (fun _ => Complex.I) (fun _ => by simp)
    apply hne
    simp [evalC, hz]
  obtain ⟨c₀, hc₀⟩ := hex
  unfold perturbTensor
  have hterm_pos : 0 < T.coeff c₀ * ∏ t : Fin d, ((if c₀ t = a t then (1 : ℝ) else 0) + ε) :=
    mul_pos hc₀ (Finset.prod_pos fun t _ => by split_ifs <;> linarith)
  have hterm_nn : ∀ c ∈ (Finset.univ : Finset (Fin d → Fin n)),
      0 ≤ T.coeff c * ∏ t : Fin d, ((if c t = a t then (1 : ℝ) else 0) + ε) := fun c _ =>
    mul_nonneg (hnn c) (Finset.prod_nonneg fun t _ => by split_ifs <;> linarith)
  exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hterm_nn (Finset.mem_univ c₀))

private lemma cont_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma cont_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_fsum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k => ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma tendsto_perturbTensor_coeff {d n : ℕ} (T : SymTensor d n) (a : Fin d → Fin n) :
    Tendsto (fun ε : ℝ => (perturbTensor ε T).coeff a) (𝓝 0) (𝓝 (T.coeff a)) := by
  have hcont : Continuous (fun ε : ℝ => (perturbTensor ε T).coeff a) := by
    unfold perturbTensor
    refine cont_finset_sum Finset.univ
      (fun c ε => T.coeff c * ∏ t : Fin d, ((if c t = a t then (1 : ℝ) else 0) + ε))
      fun c _ => continuous_const.mul ?_
    exact cont_finset_prod Finset.univ
      (fun t ε => (if c t = a t then (1 : ℝ) else 0) + ε)
      fun t _ => continuous_const.add continuous_id
  have h0 : (perturbTensor 0 T).coeff a = T.coeff a := by
    dsimp only [perturbTensor]
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hne
      have hex : ∃ t, c t ≠ a t := by
        by_contra h; push Not at h; exact hne (funext h)
      obtain ⟨t, ht⟩ := hex
      have hp0 : (∏ s : Fin d, ((if c s = a s then (1 : ℝ) else 0) + 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
      rw [hp0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [← h0]
  exact hcont.tendsto 0

private def castTensor {d₁ d₂ n : ℕ} (h : d₁ = d₂) (T : SymTensor d₁ n) : SymTensor d₂ n :=
  h ▸ T

/-- Iterated partial derivative `derivIter b T : SymTensor 2 n` of `T : SymTensor (m + 2) n`
along `b : Fin m → Fin n`. -/
def derivIter {n : ℕ} : ∀ {m : ℕ}, (Fin m → Fin n) → SymTensor (m + 2) n → SymTensor 2 n
  | 0, _, T => T
  | m + 1, b, T =>
      derivIter (fun i => b i.succ) (BrandenHuhULC.deriv (b 0) (castTensor (Nat.succ_add m 2) T))

lemma derivIter_coeff {n : ℕ} : ∀ {m : ℕ} (b : Fin m → Fin n) (T : SymTensor (m + 2) n)
    (c : Fin 2 → Fin n),
    (derivIter b T).coeff c = T.coeff (Fin.append b c)
  | 0, b, T, c => by
      dsimp only [derivIter]
      congr 1
      funext t
      have ht : t = Fin.natAdd 0 t := Fin.ext (by simp)
      conv_rhs => rw [ht]
      exact (Fin.append_right b c t).symm
  | m + 1, b, T, c => by
      dsimp only [derivIter]
      rw [derivIter_coeff (fun i => b i.succ) _ c]
      simp only [BrandenHuhULC.deriv]
      have hcast : ∀ (k₁ k₂ : ℕ) (h : k₁ = k₂) (S : SymTensor k₁ n) (f : Fin k₂ → Fin n),
          (castTensor h S).coeff f = S.coeff (f ∘ finCongr h) := by
        intro k₁ k₂ h S f; subst h; rfl
      rw [hcast (m + 1 + 2) ((m + 2) + 1) (Nat.succ_add m 2)]
      congr 1
      funext t
      refine Fin.addCases (fun i => ?_) (fun j => ?_) t
      · rw [Fin.append_left]
        refine Fin.cases ?_ (fun i' => ?_) i
        · have h0 : finCongr (Nat.succ_add m 2) (Fin.castAdd 2 (0 : Fin (m + 1))) = 0 :=
            Fin.ext (by simp)
          dsimp only [Function.comp_apply]
          rw [h0, Fin.cons_zero]
        · have hs : finCongr (Nat.succ_add m 2) (Fin.castAdd 2 i'.succ) = (Fin.castAdd 2 i').succ :=
            Fin.ext (by simp)
          dsimp only [Function.comp_apply]
          rw [hs, Fin.cons_succ, Fin.append_left]
      · rw [Fin.append_right]
        have hr : finCongr (Nat.succ_add m 2) (Fin.natAdd (m + 1) j) = (Fin.natAdd m j).succ :=
          Fin.ext (by simp; omega)
        dsimp only [Function.comp_apply]
        rw [hr, Fin.cons_succ, Fin.append_right]

lemma derivIter_pos {n : ℕ} {m : ℕ} (b : Fin m → Fin n) {T : SymTensor (m + 2) n}
    (hpos : ∀ a, 0 < T.coeff a) (c : Fin 2 → Fin n) :
    0 < (derivIter b T).coeff c := by
  rw [derivIter_coeff]
  exact hpos _

private lemma realStable_cast {d₁ d₂ n : ℕ} (h : d₁ = d₂) {T : SymTensor d₁ n}
    (hRS : RealStable T) : RealStable (castTensor h T) := by
  subst h; exact hRS

private lemma pos_cast {d₁ d₂ n : ℕ} (h : d₁ = d₂) {T : SymTensor d₁ n}
    (hpos : ∀ a, 0 < T.coeff a) : ∀ a, 0 < (castTensor h T).coeff a := by
  subst h; exact hpos

lemma derivIter_realStable {n : ℕ} {m : ℕ} (b : Fin m → Fin n) {T : SymTensor (m + 2) n}
    (hpos : ∀ a, 0 < T.coeff a) (hRS : RealStable T) :
    RealStable (derivIter b T) := by
  induction m with
  | zero => exact hRS
  | succ m ih =>
      dsimp only [derivIter]
      let T' : SymTensor ((m + 2) + 1) n := castTensor (Nat.succ_add m 2) T
      have hpos' : ∀ a, 0 < T'.coeff a := pos_cast (Nat.succ_add m 2) hpos
      have hRS' : RealStable T' := realStable_cast (Nat.succ_add m 2) hRS
      have hd_pos : ∀ a, 0 < (BrandenHuhULC.deriv (b 0) T').coeff a :=
        fun a => hpos' (Fin.cons (b 0) a)
      have hd_RS : RealStable (BrandenHuhULC.deriv (b 0) T') :=
        IntervalUrns.BoldAdvances.realStable_deriv (b 0) T' hpos' hRS'
      exact ih (fun i => b i.succ) hd_pos hd_RS

/-- Positive coordinate rescaling of a degree-2 symmetric tensor `T : SymTensor 2 n`. -/
def scaleTensor {n : ℕ} (lam : Fin n → ℝ) (T : SymTensor 2 n) : SymTensor 2 n where
  coeff c := (∏ t : Fin 2, lam (c t)) * T.coeff c
  symm c σ := by
    rw [T.symm c σ]
    congr 1
    exact Equiv.prod_comp σ (fun t => lam (c t))

lemma scaleTensor_nonneg {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ r, 0 ≤ lam r)
    {T : SymTensor 2 n} (hnn : ∀ c, 0 ≤ T.coeff c) (c : Fin 2 → Fin n) :
    0 ≤ (scaleTensor lam T).coeff c :=
  mul_nonneg (Finset.prod_nonneg fun t _ => hlam (c t)) (hnn c)

lemma scaleTensor_realStable {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ r, 0 < lam r)
    {T : SymTensor 2 n} (hRS : RealStable T) : RealStable (scaleTensor lam T) := by
  intro z hz
  have heq : evalC (scaleTensor lam T) z = evalC T (fun r => (lam r : ℂ) * z r) := by
    unfold evalC scaleTensor
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_prod, Finset.prod_mul_distrib]
    ring
  rw [heq]
  refine hRS _ fun r => ?_
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  exact mul_pos (hlam r) (hz r)

/-! ### Part 3: Main Theorem — All-`k` Non-Commuting Unit-Box `RR₂` Minor -/

/-- Auxiliary: occupancy of `Fin.append b c` is the pointwise sum `occupancy b + occupancy c`. -/
lemma occupancy_append {m k n : ℕ} (b : Fin m → Fin n) (c : Fin k → Fin n) (r : Fin n) :
    occupancy (Fin.append b c) r = occupancy b r + occupancy c r := by
  unfold occupancy
  have h1 : (Finset.univ.filter fun t : Fin (m + k) => Fin.append b c t = r) =
      (Finset.univ.filter fun i : Fin m => b i = r).image (Fin.castAdd k) ∪
      (Finset.univ.filter fun j : Fin k => c j = r).image (Fin.natAdd m) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) t
    · simp only [Fin.append_left]
      constructor
      · intro hi; exact Or.inl ⟨i, hi, rfl⟩
      · rintro (⟨i', hi', heq⟩ | ⟨j', _, heq⟩)
        · rwa [← Fin.castAdd_injective m k heq]
        · have := congrArg Fin.val heq; simp at this; omega
    · simp only [Fin.append_right]
      constructor
      · intro hj; exact Or.inr ⟨j, hj, rfl⟩
      · rintro (⟨i', _, heq⟩ | ⟨j', hj', heq⟩)
        · have := congrArg Fin.val heq; simp at this; omega
        · rwa [← Fin.natAdd_injective k m heq]
  have hdisj : Disjoint
      ((Finset.univ.filter fun i : Fin m => b i = r).image (Fin.castAdd k))
      ((Finset.univ.filter fun j : Fin k => c j = r).image (Fin.natAdd m)) := by
    refine Finset.disjoint_left.mpr fun t ht1 ht2 => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht1
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp ht2
    have := congrArg Fin.val heq; simp at this; omega
  rw [h1, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (Fin.castAdd_injective m k),
    Finset.card_image_of_injective _ (Fin.natAdd_injective k m)]

/-- **Core Positive Case**: for strictly positive real-stable `T : SymTensor (m + 2) n`,
every `u ≠ v : Fin n`, every `i₁, j₁ : ℕ`, and every `L : Fin n → ℕ` with
`i₁ + j₁ + ∑ r ∈ (univ.erase u).erase v, L r = m`, the `(u, v)` marginal table `M` of
`tensorCountLaw T` restricted to `∏_{r ∉ {u, v}} [L r, L r + 1]` satisfies
`M i₁ j₁ * M (i₁ + 1) (j₁ + 1) ≤ M (i₁ + 1) j₁ * M i₁ (j₁ + 1)`. -/
theorem tensor_allK_unitBox_rr2_minor_pos {m n : ℕ} (T : SymTensor (m + 2) n)
    (hpos : ∀ a, 0 < T.coeff a) (hRS : RealStable T)
    (u v : Fin n) (huv : u ≠ v)
    (i₁ j₁ : ℕ) (L : Fin n → ℕ)
    (hsum : i₁ + j₁ + ∑ r ∈ (Finset.univ.erase u).erase v, L r = m) :
    let w : Fin n → ℕ → ℝ := fun r =>
      if r = u ∨ r = v then fun _ => 1 else intervalWeight (L r) (L r + 1)
    let M (i j : ℕ) : ℝ := ∑ x ∈ validCounts (m + 2) n,
      if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0
    M i₁ j₁ * M (i₁ + 1) (j₁ + 1) ≤ M (i₁ + 1) j₁ * M i₁ (j₁ + 1) := by
  intro w M
  -- Base count vector `x₀ ∈ validCounts m n`: `x₀ u = i₁`, `x₀ v = j₁`, `x₀ r = L r` (`r ∉ {u, v}`).
  let x₀ : Counts n := fun r => if r = u then i₁ else if r = v then j₁ else L r
  have hx₀_mem : x₀ ∈ validCounts m n := by
    rw [mem_validCounts]
    have hv_in : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [← Finset.add_sum_erase Finset.univ x₀ (Finset.mem_univ u),
      ← Finset.add_sum_erase (Finset.univ.erase u) x₀ hv_in]
    have hrest : ∑ r ∈ (Finset.univ.erase u).erase v, x₀ r =
        ∑ r ∈ (Finset.univ.erase u).erase v, L r := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrv : r ≠ v := (Finset.mem_erase.mp hr).1
      have hru : r ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp [x₀, hru, hrv]
    simp only [x₀, ↓reduceIte, huv.symm, hrest]
    omega
  obtain ⟨b, hb⟩ := exists_tuple_of_mem_validCounts hx₀_mem
  -- Construct the rescaled degree-2 real-stable tensor `T₂ = scaleTensor lam (derivIter b T)`.
  let lam : Fin n → ℝ := fun r => if r = u ∨ r = v then 1 else (1 : ℝ) / ((L r + 1 : ℕ) : ℝ)
  have hlam_pos : ∀ r, 0 < lam r := fun r => by
    dsimp only [lam]; split_ifs; exact zero_lt_one; positivity
  let T₂ : SymTensor 2 n := scaleTensor lam (derivIter b T)
  have hT₂_RS : RealStable T₂ := scaleTensor_realStable hlam_pos (derivIter_realStable b hpos hRS)
  have hT₂_nn : ∀ c, 0 ≤ T₂.coeff c :=
    scaleTensor_nonneg (fun r => le_of_lt (hlam_pos r)) (fun c => le_of_lt (derivIter_pos b hpos c))
  -- Apply `pf2TiltRR2_deg2_all_n n` to `T₂` with `w₂ r = intervalWeight 0 1` (`r ∉ {u, v}`)!
  let w₂ : Fin n → ℕ → ℝ := fun r => if r = u ∨ r = v then fun _ => 1 else intervalWeight 0 1
  have hw₂_pf2 : ∀ r, IsPF2Seq (w₂ r) := fun r => by
    dsimp only [w₂]; split_ifs
    · exact ⟨fun _ => zero_le_one, fun _ _ _ _ => by simp⟩
    · exact isPF2Seq_interval 0 1
  have hsupp : ∃ S : Finset (Fin n), S.card ≤ n - 2 ∧
      ∀ r, r ≠ u → r ≠ v → r ∉ S → IsPSMult 2 (w₂ r) := by
    refine ⟨(Finset.univ.erase u).erase v, ?_, ?_⟩
    · have hv_in : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin]
      omega
    · intro r hru hrv hrS
      exact absurd (Finset.mem_erase.mpr ⟨hrv, Finset.mem_erase.mpr ⟨hru, Finset.mem_univ r⟩⟩) hrS
  have hrr2 := pf2TiltRR2_deg2_all_n n T₂ hT₂_RS hT₂_nn u v huv w₂ hw₂_pf2 hsupp 0 1 0 1 (by omega) (by omega)
  let M₂ (i j : ℕ) : ℝ := ∑ y ∈ validCounts 2 n,
    if y u = i ∧ y v = j then tensorCountLaw T₂ y * ∏ r : Fin n, w₂ r (y r) else 0
  have hM₂_ineq : M₂ 0 0 * M₂ 1 1 ≤ M₂ 0 1 * M₂ 1 0 := hrr2
  -- Key scaling constant `K = (m + 2)! / (2 * ∏ r, (x₀ r)!) > 0`!
  let K : ℝ := ((m + 2).factorial : ℝ) / (2 * ∏ r : Fin n, ((x₀ r).factorial : ℝ))
  have hK_pos : 0 < K := by
    refine div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) ?_
    exact mul_pos two_pos (Finset.prod_pos fun r _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
  -- General bridge: for ANY `y ∈ validCounts 2 n` with `y r ≤ 1` for all `r ∉ {u, v}`,
  -- let `x = x₀ + y ∈ validCounts (m + 2) n`. Then:
  -- `tensorCountLaw T x * ∏ r, w r (x r) = (K / ((if y u = 1 then i₁ + 1 else 1) * (if y v = 1 then j₁ + 1 else 1))) * (tensorCountLaw T₂ y * ∏ r, w₂ r (y r))`!
  -- Even simpler: compute `tensorCountLaw T (x₀ + y)` directly for any `y ∈ validCounts 2 n` with `∀ r ∉ {u, v}, y r ≤ 1`!
  have hbridge : ∀ y ∈ validCounts 2 n, (∀ r, r ≠ u → r ≠ v → y r ≤ 1) →
      y u ≤ 1 → y v ≤ 1 →
      tensorCountLaw T (fun r => x₀ r + y r) =
        (K / ((if y u = 1 then ((i₁ + 1 : ℕ) : ℝ) else 1) *
              (if y v = 1 then ((j₁ + 1 : ℕ) : ℝ) else 1))) * tensorCountLaw T₂ y := by
    intro y hy hy_bg hyu hyv
    obtain ⟨c, hc⟩ := exists_tuple_of_mem_validCounts hy
    have hocc_app : occupancy (Fin.append b c) = fun r => x₀ r + y r := by
      funext r; rw [occupancy_append, hb, hc]
    rw [tensorCountLaw_eq_multinomial_mul_coeff T hocc_app,
      tensorCountLaw_eq_multinomial_mul_coeff T₂ hc]
    -- Show `∏ r, ((x₀ r + y r)! : ℝ) = (∏ r, (x₀ r)!) * (if y u = 1 then i₁+1 else 1) * (if y v = 1 then j₁+1 else 1) * ∏_{r ∉ {u,v}} (if y r = 1 then L r + 1 else 1)`
    -- and `∏ r, (y r)! = 1` (since `y r ≤ 1` for ALL `r`!)
    -- and `T₂.coeff c = (∏ t : Fin 2, lam (c t)) * T.coeff (Fin.append b c)`!
    have hy_all : ∀ r : Fin n, y r ≤ 1 := fun r => by
      by_cases hru : r = u
      · subst hru; exact hyu
      · by_cases hrv : r = v
        · subst hrv; exact hyv
        · exact hy_bg r hru hrv
    have hy_fac : (∏ r : Fin n, ((y r).factorial : ℝ)) = 1 := by
      refine Finset.prod_eq_one fun r _ => ?_
      have hle := hy_all r
      interval_cases (y r) <;> simp
    have hT₂_c : T₂.coeff c = (∏ t : Fin 2, lam (c t)) * T.coeff (Fin.append b c) := by
      dsimp only [T₂, scaleTensor]; rw [derivIter_coeff]
    have hlam_prod : (∏ t : Fin 2, lam (c t)) = ∏ r : Fin n, lam r ^ y r := by
      rw [← hc]
      have hfib := (Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := c)
        (fun _ _ => Finset.mem_univ _) (fun t => lam (c t))).symm
      rw [hfib]
      refine Finset.prod_congr rfl fun r _ => ?_
      have hconst : ∀ t ∈ Finset.univ.filter (fun t : Fin 2 => c t = r), lam (c t) = lam r :=
        fun t ht => by rw [(Finset.mem_filter.mp ht).2]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]; rfl
    have hfac_ratio : (∏ r : Fin n, (((x₀ r + y r).factorial : ℕ) : ℝ)) =
        (∏ r : Fin n, ((x₀ r).factorial : ℝ)) *
          ((if y u = 1 then ((i₁ + 1 : ℕ) : ℝ) else 1) *
           (if y v = 1 then ((j₁ + 1 : ℕ) : ℝ) else 1)) *
          (∏ r : Fin n, (lam r)⁻¹ ^ y r) := by
      have hterm : ∀ r : Fin n, (((x₀ r + y r).factorial : ℕ) : ℝ) =
          ((x₀ r).factorial : ℝ) *
            (if r = u ∧ y u = 1 then ((i₁ + 1 : ℕ) : ℝ)
             else if r = v ∧ y v = 1 then ((j₁ + 1 : ℕ) : ℝ) else 1) *
            ((lam r)⁻¹ ^ y r) := fun r => by
        have hle := hy_all r
        by_cases hru : r = u
        · subst hru
          have h1 : lam r = 1 := by simp [lam]
          have h2 : x₀ r = i₁ := by simp [x₀]
          rw [h1, h2, inv_one, one_pow, mul_one]
          interval_cases hyr : y r
          · simp [huv]
          · simp [Nat.factorial_succ]; ring
        · by_cases hrv : r = v
          · subst hrv
            have h1 : lam r = 1 := by simp [lam]
            have h2 : x₀ r = j₁ := by simp [x₀, hru]
            rw [h1, h2, inv_one, one_pow, mul_one]
            interval_cases hyr : y r
            · simp [hru]
            · simp [hru, Nat.factorial_succ]; ring
          · have h1 : lam r = 1 / ((L r + 1 : ℕ) : ℝ) := by simp [lam, hru, hrv]
            have h2 : x₀ r = L r := by simp [x₀, hru, hrv]
            rw [h1, h2]
            interval_cases hyr : y r
            · simp [hru, hrv]
            · simp [hru, hrv, Nat.factorial_succ]; ring
      simp_rw [hterm, Finset.prod_mul_distrib]
      congr 2
      have hv_in : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
        ← Finset.mul_prod_erase (Finset.univ.erase u) _ hv_in]
      have hrest1 : ∏ r ∈ (Finset.univ.erase u).erase v,
          (if r = u ∧ y u = 1 then ((i₁ + 1 : ℕ) : ℝ)
           else if r = v ∧ y v = 1 then ((j₁ + 1 : ℕ) : ℝ) else 1) = 1 := by
        refine Finset.prod_eq_one fun r hr => ?_
        have hrv : r ≠ v := (Finset.mem_erase.mp hr).1
        have hru : r ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [hru, hrv]
      rw [hrest1, mul_one]
      simp [huv, huv.symm]
    rw [hy_fac, div_one, hT₂_c, hlam_prod, hfac_ratio]
    have h2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    rw [h2]
    have hlam_eq : (∏ r : Fin n, lam r ^ y r) = (∏ r : Fin n, (lam r)⁻¹ ^ y r)⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun r _ => by rw [← inv_pow, inv_inv]
    rw [hlam_eq]
    dsimp only [K]
    field_simp
  -- Now prove for each `(a, b') ∈ {0, 1}²`:
  -- `M (i₁ + a) (j₁ + b') = (K / ((if a = 1 then i₁ + 1 else 1) * (if b' = 1 then j₁ + 1 else 1))) * M₂ a b'`!
  have hM_eq : ∀ a b' : ℕ, a ≤ 1 → b' ≤ 1 →
      M (i₁ + a) (j₁ + b') =
        (K / ((if a = 1 then ((i₁ + 1 : ℕ) : ℝ) else 1) *
              (if b' = 1 then ((j₁ + 1 : ℕ) : ℝ) else 1))) * M₂ a b' := by
    intro a b' ha hb'
    dsimp only [M, M₂]
    rw [Finset.mul_sum]
    -- Restrict LHS to `S_L = {x ∈ validCounts (m+2) n | x u = i₁ + a ∧ x v = j₁ + b' ∧ ∀ r ∉ {u,v}, L r ≤ x r ∧ x r ≤ L r + 1}`
    -- and RHS to `S_R = {y ∈ validCounts 2 n | y u = a ∧ y v = b' ∧ ∀ r ∉ {u,v}, y r ≤ 1}`!
    let P_L (x : Counts n) : Prop :=
      x u = i₁ + a ∧ x v = j₁ + b' ∧ ∀ r, r ≠ u → r ≠ v → L r ≤ x r ∧ x r ≤ L r + 1
    let P_R (y : Counts n) : Prop :=
      y u = a ∧ y v = b' ∧ ∀ r, r ≠ u → r ≠ v → y r ≤ 1
    have hL_filt : (∑ x ∈ validCounts (m + 2) n,
        if x u = i₁ + a ∧ x v = j₁ + b' then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0) =
        ∑ x ∈ (validCounts (m + 2) n).filter P_L, tensorCountLaw T x := by
      rw [← Finset.sum_filter_add_sum_filter_not (validCounts (m + 2) n) P_L]
      have hz : ∑ x ∈ (validCounts (m + 2) n).filter (fun x => ¬ P_L x),
          (if x u = i₁ + a ∧ x v = j₁ + b' then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        have hnot := (Finset.mem_filter.mp hx).2
        split_ifs with huv'
        · have hex : ∃ r, r ≠ u ∧ r ≠ v ∧ ¬ (L r ≤ x r ∧ x r ≤ L r + 1) := by
            by_contra hall; push Not at hall; exact hnot ⟨huv'.1, huv'.2, hall⟩
          obtain ⟨r, hru, hrv, hnotI⟩ := hex
          have hw0 : w r (x r) = 0 := by
            simp only [w, hru, hrv, or_self, ↓reduceIte, intervalWeight, hnotI]
          rw [Finset.prod_eq_zero (Finset.mem_univ r) hw0, mul_zero]
        · rfl
      rw [hz, add_zero]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hP := (Finset.mem_filter.mp hx).2
      simp only [hP.1, hP.2.1, and_self, ↓reduceIte]
      have hw1 : (∏ r : Fin n, w r (x r)) = 1 := by
        refine Finset.prod_eq_one fun r _ => ?_
        dsimp only [w]; split_ifs with hrv
        · rfl
        · push Not at hrv
          have hI := hP.2.2 r hrv.1 hrv.2
          simp only [intervalWeight, hI, and_self, ↓reduceIte]
      rw [hw1, mul_one]
    have hR_filt : (∑ y ∈ validCounts 2 n,
        (K / ((if a = 1 then ((i₁ + 1 : ℕ) : ℝ) else 1) *
              (if b' = 1 then ((j₁ + 1 : ℕ) : ℝ) else 1))) *
        (if y u = a ∧ y v = b' then tensorCountLaw T₂ y * ∏ r : Fin n, w₂ r (y r) else 0)) =
        ∑ y ∈ (validCounts 2 n).filter P_R,
          (K / ((if a = 1 then ((i₁ + 1 : ℕ) : ℝ) else 1) *
                (if b' = 1 then ((j₁ + 1 : ℕ) : ℝ) else 1))) * tensorCountLaw T₂ y := by
      rw [← Finset.sum_filter_add_sum_filter_not (validCounts 2 n) P_R]
      have hz : ∑ y ∈ (validCounts 2 n).filter (fun y => ¬ P_R y),
          (K / ((if a = 1 then ((i₁ + 1 : ℕ) : ℝ) else 1) *
                (if b' = 1 then ((j₁ + 1 : ℕ) : ℝ) else 1))) *
          (if y u = a ∧ y v = b' then tensorCountLaw T₂ y * ∏ r : Fin n, w₂ r (y r) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro y hy
        have hnot := (Finset.mem_filter.mp hy).2
        by_cases huv' : y u = a ∧ y v = b'
        · simp only [huv', and_self, ↓reduceIte]
          have hex : ∃ r, r ≠ u ∧ r ≠ v ∧ ¬ (y r ≤ 1) := by
            by_contra hall; push Not at hall; exact hnot ⟨huv'.1, huv'.2, hall⟩
          obtain ⟨r, hru, hrv, hnotI⟩ := hex
          have hw0 : w₂ r (y r) = 0 := by
            have hnotI' : ¬ (0 ≤ y r ∧ y r ≤ 1) := fun h => hnotI h.2
            simp only [w₂, hru, hrv, or_self, ↓reduceIte, intervalWeight, hnotI']
          rw [Finset.prod_eq_zero (Finset.mem_univ r) hw0, mul_zero, mul_zero]
        · simp only [huv', ↓reduceIte, mul_zero]
      rw [hz, add_zero]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hP := (Finset.mem_filter.mp hy).2
      simp only [hP.1, hP.2.1, and_self, ↓reduceIte]
      have hw1 : (∏ r : Fin n, w₂ r (y r)) = 1 := by
        refine Finset.prod_eq_one fun r _ => ?_
        dsimp only [w₂]; split_ifs with hrv
        · rfl
        · push Not at hrv
          have hI : 0 ≤ y r ∧ y r ≤ 1 := ⟨Nat.zero_le _, hP.2.2 r hrv.1 hrv.2⟩
          simp only [intervalWeight, hI, and_self, ↓reduceIte]
      rw [hw1, mul_one]
    rw [hL_filt, hR_filt]
    refine (Finset.sum_bij (fun y _ => fun r => x₀ r + y r) ?_ ?_ ?_ ?_).symm
    · intro y hy
      obtain ⟨hyv, hPR⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_filter.mpr ⟨mem_validCounts.mpr ?_, ?_, ?_, ?_⟩
      · rw [Finset.sum_add_distrib, mem_validCounts.mp hx₀_mem, mem_validCounts.mp hyv]
      · simp [x₀, hPR.1]
      · simp [x₀, huv.symm, hPR.2.1]
      · intro r hru hrv
        have := hPR.2.2 r hru hrv
        simp only [x₀, hru, hrv, ↓reduceIte]; omega
    · intro y₁ _ y₂ _ heq
      funext r
      have := congrFun heq r; omega
    · intro x hx
      obtain ⟨hxv, hPL⟩ := Finset.mem_filter.mp hx
      have hge : ∀ r, x₀ r ≤ x r := fun r => by
        dsimp only [x₀]
        split_ifs with hru hrv
        · subst hru; rw [hPL.1]; omega
        · subst hrv; rw [hPL.2.1]; omega
        · exact (hPL.2.2 r hru hrv).1
      let y : Counts n := fun r => x r - x₀ r
      have hadd : (fun r => x₀ r + y r) = x := funext fun r => Nat.add_sub_of_le (hge r)
      refine ⟨y, Finset.mem_filter.mpr ⟨mem_validCounts.mpr ?_, ?_, ?_, ?_⟩, hadd⟩
      · have h1 : (∑ r : Fin n, x₀ r) + (∑ r : Fin n, y r) = ∑ r : Fin n, x r := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => Nat.add_sub_of_le (hge r)
        rw [mem_validCounts.mp hx₀_mem, mem_validCounts.mp hxv] at h1
        omega
      · simp [y, x₀, hPL.1]
      · simp [y, x₀, huv.symm, hPL.2.1]
      · intro r hru hrv
        have := hPL.2.2 r hru hrv
        simp only [y, x₀, hru, hrv, ↓reduceIte]; omega
    · intro y hy
      obtain ⟨hyv, hPR⟩ := Finset.mem_filter.mp hy
      have hb' := hbridge y hyv hPR.2.2 (by rw [hPR.1]; exact ha) (by rw [hPR.2.1]; exact hb')
      rw [hPR.1, hPR.2.1] at hb'
      exact hb'.symm
  -- Combine `hM_eq` with `hM₂_ineq`!
  have h00 := hM_eq 0 0 (by omega) (by omega)
  have h11 := hM_eq 1 1 le_rfl le_rfl
  have h10 := hM_eq 1 0 le_rfl (by omega)
  have h01 := hM_eq 0 1 (by omega) le_rfl
  simp only [add_zero, zero_ne_one, ↓reduceIte, mul_one, one_mul, div_one] at h00 h11 h10 h01
  rw [h00, h11, h10, h01]
  have hscale_nn : 0 ≤ K * (K / (((i₁ + 1 : ℕ) : ℝ) * ((j₁ + 1 : ℕ) : ℝ))) := by positivity
  have hlhs : K * M₂ 0 0 * (K / (((i₁ + 1 : ℕ) : ℝ) * ((j₁ + 1 : ℕ) : ℝ)) * M₂ 1 1) =
      (K * (K / (((i₁ + 1 : ℕ) : ℝ) * ((j₁ + 1 : ℕ) : ℝ)))) * (M₂ 0 0 * M₂ 1 1) := by ring
  have hrhs : K / ((i₁ + 1 : ℕ) : ℝ) * M₂ 1 0 * (K / ((j₁ + 1 : ℕ) : ℝ) * M₂ 0 1) =
      (K * (K / (((i₁ + 1 : ℕ) : ℝ) * ((j₁ + 1 : ℕ) : ℝ)))) * (M₂ 0 1 * M₂ 1 0) := by ring
  rw [hlhs, hrhs]
  exact mul_le_mul_of_nonneg_left hM₂_ineq hscale_nn

/-- **Main Tensor Theorem (`tensor_allK_unitBox_rr2_minor`) — Arbitrary Nonnegative Real-Stable
Tensors, All `d ≥ 2`, All `n`, All `k = n - 2` Non-Commuting Background Blocks**:
Removes strict positivity via `perturbTensor ε T` as `ε = 1 / (k + 1) → 0⁺`! -/
theorem tensor_allK_unitBox_rr2_minor {m n : ℕ} (T : SymTensor (m + 2) n)
    (hRS : RealStable T) (hnn : ∀ a, 0 ≤ T.coeff a)
    (u v : Fin n) (huv : u ≠ v)
    (i₁ j₁ : ℕ) (L : Fin n → ℕ)
    (hsum : i₁ + j₁ + ∑ r ∈ (Finset.univ.erase u).erase v, L r = m) :
    let w : Fin n → ℕ → ℝ := fun r =>
      if r = u ∨ r = v then fun _ => 1 else intervalWeight (L r) (L r + 1)
    let M (i j : ℕ) : ℝ := ∑ x ∈ validCounts (m + 2) n,
      if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0
    M i₁ j₁ * M (i₁ + 1) (j₁ + 1) ≤ M (i₁ + 1) j₁ * M i₁ (j₁ + 1) := by
  intro w M
  let Mε (ε : ℝ) (i j : ℕ) : ℝ := ∑ x ∈ validCounts (m + 2) n,
    if x u = i ∧ x v = j then tensorCountLaw (perturbTensor ε T) x * ∏ r : Fin n, w r (x r) else 0
  have hMε_tend : ∀ i j, Tendsto (fun k : ℕ => Mε ((1 : ℝ) / ((k : ℝ) + 1)) i j) atTop (𝓝 (M i j)) := by
    intro i j
    have hε : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have ht_law : ∀ x, Tendsto (fun k : ℕ => tensorCountLaw (perturbTensor ((1 : ℝ) / ((k : ℝ) + 1)) T) x)
        atTop (𝓝 (tensorCountLaw T x)) := fun x => by
      unfold tensorCountLaw
      refine tendsto_fsum _ _ _ fun a _ => ?_
      by_cases hax : occupancy a = x
      · simp only [hax, ↓reduceIte]
        exact (tendsto_perturbTensor_coeff T a).comp hε
      · simp only [hax, ↓reduceIte]
        exact tendsto_const_nhds
    dsimp only [Mε, M]
    refine tendsto_fsum _ _ _ fun x _ => ?_
    by_cases hxy : x u = i ∧ x v = j
    · simp only [hxy, and_self, ↓reduceIte]
      exact (ht_law x).mul tendsto_const_nhds
    · simp only [hxy, ↓reduceIte]
      exact tendsto_const_nhds
  have hlhs := (hMε_tend i₁ j₁).mul (hMε_tend (i₁ + 1) (j₁ + 1))
  have hrhs := (hMε_tend (i₁ + 1) j₁).mul (hMε_tend i₁ (j₁ + 1))
  refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k => ?_)
  have hε_pos : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
  exact tensor_allK_unitBox_rr2_minor_pos (perturbTensor ((1 : ℝ) / ((k : ℝ) + 1)) T)
    (perturbTensor_pos hε_pos hRS hnn) (perturbTensor_realStable hε_pos hRS)
    u v huv i₁ j₁ L hsum

/-- **Main Strongly Rayleigh Theorem (`stronglyRayleigh_allK_unitBox_rr2_minor`)**:
For **EVERY** homogeneous Strongly Rayleigh measure `IsHomogeneousSR (m + 2) μ` on `Fin N`,
**EVERY** `n`-block partition `block : Fin N → Fin n` (`k = n - 2` non-commuting background
blocks!), **EVERY** `u ≠ v : Fin n`, and **EVERY** `i₁, j₁ : ℕ`, `L : Fin n → ℕ` with
`i₁ + j₁ + ∑ r ∈ (univ.erase u).erase v, L r = m`, the `(u, v)` marginal table `M` of
`srBlockLaw (m + 2) μ ∅ 1 block` restricted to `∏_{r ∉ {u, v}} [L r, L r + 1]` satisfies
`M i₁ j₁ * M (i₁ + 1) (j₁ + 1) ≤ M (i₁ + 1) j₁ * M i₁ (j₁ + 1)`. -/
theorem stronglyRayleigh_allK_unitBox_rr2_minor {N m n : ℕ}
    (μ : Finset (Fin N) → ℝ) (hSR : IsHomogeneousSR (m + 2) μ)
    (block : Fin N → Fin n) (u v : Fin n) (huv : u ≠ v)
    (i₁ j₁ : ℕ) (L : Fin n → ℕ)
    (hsum : i₁ + j₁ + ∑ r ∈ (Finset.univ.erase u).erase v, L r = m) :
    let w : Fin n → ℕ → ℝ := fun r =>
      if r = u ∨ r = v then fun _ => 1 else intervalWeight (L r) (L r + 1)
    let M (i j : ℕ) : ℝ := ∑ x ∈ validCounts (m + 2) n,
      if x u = i ∧ x v = j then srBlockLaw (m + 2) μ ∅ (fun _ => 1) block x * ∏ r : Fin n, w r (x r) else 0
    M i₁ j₁ * M (i₁ + 1) (j₁ + 1) ≤ M (i₁ + 1) j₁ * M i₁ (j₁ + 1) := by
  intro w M
  obtain ⟨T, hRS, hnn, hlaw⟩ := srBlockLaw_tensor_encoding (d := m + 2) μ hSR block
  have hT := tensor_allK_unitBox_rr2_minor T hRS hnn u v huv i₁ j₁ L hsum
  have hfac : (0 : ℝ) < ((m + 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hM_scale : ∀ i j,
      (∑ x ∈ validCounts (m + 2) n,
        if x u = i ∧ x v = j then tensorCountLaw T x * ∏ r : Fin n, w r (x r) else 0) =
      ((m + 2).factorial : ℝ) * M i j := fun i j => by
    dsimp only [M]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · rw [hlaw x]; ring
    · ring
  dsimp only at hT
  rw [hM_scale, hM_scale, hM_scale, hM_scale] at hT
  have hsq : 0 < ((m + 2).factorial : ℝ) * ((m + 2).factorial : ℝ) := mul_pos hfac hfac
  nlinarith

/-- **Explicit Resolution of the Non-Commuting `d = 4, n = 4` (`k = 2`) `[1, 2] × [1, 2]`
`(0, 0) < (1, 1)` Minor Target (`stronglyRayleigh_deg4_4block_12_12_minor`)**:
For **EVERY** degree-4 homogeneous Strongly Rayleigh measure `μ` on `Fin N` and **EVERY**
4-block partition `block : Fin N → Fin 4`, conditioning on `1 ≤ X₂ ≤ 2` and `1 ≤ X₃ ≤ 2`
satisfies `M 0 0 * M 1 1 ≤ M 1 0 * M 0 1`! -/
theorem stronglyRayleigh_deg4_4block_12_12_minor {N : ℕ}
    (μ : Finset (Fin N) → ℝ) (hSR : IsHomogeneousSR 4 μ)
    (block : Fin N → Fin 4) :
    let M (i j : ℕ) : ℝ := ∑ x ∈ validCounts 4 4,
      if x 0 = i ∧ x 1 = j ∧ 1 ≤ x 2 ∧ x 2 ≤ 2 ∧ 1 ≤ x 3 ∧ x 3 ≤ 2
      then srBlockLaw 4 μ ∅ (fun _ => 1) block x else 0
    M 0 0 * M 1 1 ≤ M 1 0 * M 0 1 := by
  intro M
  have h := stronglyRayleigh_allK_unitBox_rr2_minor (m := 2) (n := 4) μ hSR block
    (0 : Fin 4) (1 : Fin 4) (by decide) 0 0 (fun _ => 1) (by decide)
  have hM_eq : ∀ i j,
      (∑ x ∈ validCounts 4 4,
        if x 0 = i ∧ x 1 = j then
          srBlockLaw 4 μ ∅ (fun _ => 1) block x *
          ∏ r : Fin 4, (if r = 0 ∨ r = 1 then (fun _ => (1 : ℝ)) else intervalWeight 1 2) (x r)
        else 0) = M i j := fun i j => by
    dsimp only [M]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fin.prod_univ_four]
    simp only [Fin.isValue, true_or, ↓reduceIte, or_true, one_mul, Fin.reduceEq, or_self]
    unfold intervalWeight
    by_cases h01 : x 0 = i ∧ x 1 = j
    · by_cases h2 : 1 ≤ x 2 ∧ x 2 ≤ 2
      · by_cases h3 : 1 ≤ x 3 ∧ x 3 ≤ 2
        · simp [h01, h2, h3]
        · simp [h01, h2, h3]
      · simp [h01, h2]
        intro h2a h2b; exact absurd ⟨h2a, h2b⟩ h2
    · simp [h01]
      intro hx0 hx1; exact absurd ⟨hx0, hx1⟩ h01
  dsimp only at h
  simp only [Nat.zero_add] at h
  rw [hM_eq, hM_eq, hM_eq, hM_eq] at h
  exact h

end IntervalUrns.StronglyRayleighAllKBoxes
