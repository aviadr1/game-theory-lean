import research.IntervalUrns.StronglyRayleighLowerCutoff

/-!
# Global All-Pairs `RR₂`, Block-Count Conditional Negative Association, Particle–Hole Duality,
# and Non-Determinantal Applications for Homogeneous Strongly Rayleigh Measures

Building on `StronglyRayleighLowerCutoff.lean`, this module lifts the `(0, 1) × (0, 1)`
lower-cutoff `RR₂` theorem to the full global block-count theory and concrete non-determinantal
applications:

1. **Part 1 (`simplexPerturb`, `stronglyRayleigh_lower_cutoff_tilted_adj_rr2`)**:
   Adjacent-pair `RR₂` (`M(a, b) M(a+1, b+1) ≤ M(a+1, b) M(a, b+1)`) for EVERY `(a, b) ∈ ℕ²`,
   EVERY lower-cutoff weight `α ≤ 1` on `B_{r₀} = 0`, and ARBITRARY simultaneous nonnegative
   Pólya–Schur tilts `(α_k, β_k)` on all background blocks `k ∉ {u, v, r₀}` (covering exact
   count pinnings, length-2 interval reports, external fields, etc.).
2. **Part 2 (`rr2_global_of_adj_pos`, `stronglyRayleigh_lower_cutoff_global_rr2`)**:
   **GLOBAL ALL-PAIRS `RR₂`** (`M(i₁, j₁) M(i₂, j₂) ≤ M(i₁, j₂) M(i₂, j₁)` for ALL `i₁ ≤ i₂`
   and `j₁ ≤ j₂`, and ALL `0 ≤ α ≤ 1`), proved via the stability-preserving strictly-positive
   simplex perturbation `z_k ↦ z_k + ε ∑_j z_j` and telescoping on positive grids.
3. **Part 3**: Full block-count Conditional Negative Association (`Cov(f(|T ∩ U|), g(|T ∩ V|) | T ∩ R ≠ ∅) ≤ 0`)
   and first-order stochastic dominance for arbitrary disjoint blocks `U, V, R` and all
   nondecreasing `f, g : ℕ → ℝ`.
4. **Part 4**: Particle–hole duality (`isHomogeneousSR_complement`) and upper-cutoff block-count
   CNA conditioned on `R ⊄ T` (generalizing Goldman's Theorem 1 to arbitrary block counts and
   all homogeneous Strongly Rayleigh measures).
5. **Part 5**: Concrete non-determinantal Strongly Rayleigh families proved `IsHomogeneousSR`:
   weighted `k`-subset / conditional Bernoulli sampling, Symmetric Exclusion Process (SEP)
   transposition chains, and independent products of homogeneous SR measures.
-/

namespace IntervalUrns.StronglyRayleighGlobalCNA

open scoped BigOperators
open IntervalUrns IntervalUrns.Conjectures IntervalUrns.CoupConjectures
open IntervalUrns.BoldAdvances IntervalUrns.RealStablePolyaSchur
open IntervalUrns.StronglyRayleighLowerCutoff

private lemma poly_eval_finset_sum {ι R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma tensorCountLaw_nonneg {d n : ℕ} {T : SymTensor d n} (hnn : ∀ a, 0 ≤ T.coeff a)
    (c : Counts n) : 0 ≤ tensorCountLaw T c :=
  Finset.sum_nonneg fun a _ => by split_ifs; exact hnn a; exact le_rfl

/-! ## Part 1: Simplex Perturbation & Adjacent-Pair Tilted Lower-Cutoff `RR₂` -/

/-- The stability-preserving strictly-positive simplex perturbation of a homogeneous tensor:
`evalC (simplexPerturb ε T) z = evalC T (fun k => z k + ε * ∑ j, z j)`. -/
def simplexPerturb {d n : ℕ} (ε : ℝ) (T : SymTensor d n) : SymTensor d n where
  coeff a := ∑ b : Fin d → Fin n,
    T.coeff b * ∏ r : Fin d, ((if a r = b r then (1 : ℝ) else 0) + ε)
  symm a σ := by
    let eqv : (Fin d → Fin n) ≃ (Fin d → Fin n) := {
      toFun := fun b => b ∘ σ.symm
      invFun := fun b => b ∘ σ
      left_inv := fun b => by funext r; simp
      right_inv := fun b => by funext r; simp
    }
    refine Fintype.sum_equiv eqv _ _ fun b => ?_
    have hcoeff : T.coeff (b ∘ σ.symm) = T.coeff b := T.symm b σ.symm
    have hprod : (∏ r : Fin d, ((if (a ∘ σ) r = b r then (1 : ℝ) else 0) + ε)) =
        ∏ r : Fin d, ((if a r = (b ∘ σ.symm) r then (1 : ℝ) else 0) + ε) := by
      refine Fintype.prod_equiv σ _ _ fun r => ?_
      simp [Function.comp]
    simp only [eqv, Equiv.coe_fn_mk, hcoeff, hprod]

lemma evalC_simplexPerturb {d n : ℕ} (ε : ℝ) (T : SymTensor d n) (z : Fin n → ℂ) :
    evalC (simplexPerturb ε T) z = evalC T (fun k => z k + (ε : ℂ) * ∑ j : Fin n, z j) := by
  unfold evalC simplexPerturb
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_add]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hpush : (∑ a : Fin d → Fin n,
      (T.coeff b : ℂ) *
        (∏ r : Fin d, (((if a r = b r then (1 : ℝ) else 0 : ℝ) : ℂ) + (ε : ℂ))) *
        ∏ r : Fin d, z (a r)) =
      (T.coeff b : ℂ) * ∑ a : Fin d → Fin n,
        ∏ r : Fin d, ((((if a r = b r then (1 : ℝ) else 0 : ℝ) : ℂ) + (ε : ℂ)) * z (a r)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
  rw [hpush]
  congr 1
  rw [(Fintype.prod_sum (fun r j => (((if j = b r then (1 : ℝ) else 0 : ℝ) : ℂ) + (ε : ℂ)) * z j)).symm]
  refine Finset.prod_congr rfl fun r _ => ?_
  have hsplit : (∑ j : Fin n, ((((if j = b r then (1 : ℝ) else 0 : ℝ) : ℂ) + (ε : ℂ)) * z j)) =
      (∑ j : Fin n, ((if j = b r then (1 : ℝ) else 0 : ℝ) : ℂ) * z j) +
      (ε : ℂ) * ∑ j : Fin n, z j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  congr 1
  rw [Finset.sum_eq_single (b r)]
  · simp
  · intro j _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma realStable_simplexPerturb {d n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {T : SymTensor d n} (hRS : RealStable T) :
    RealStable (simplexPerturb ε T) := by
  intro z hz
  rw [evalC_simplexPerturb]
  apply hRS
  intro k
  have hsum_im : 0 ≤ (∑ j : Fin n, z j).im := by
    rw [Complex.im_sum]
    exact Finset.sum_nonneg fun j _ => le_of_lt (hz j)
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  linarith [hz k, mul_nonneg hε hsum_im]

lemma simplexPerturb_coeff_pos {d n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {T : SymTensor d n} (hnn : ∀ b, 0 ≤ T.coeff b) (hne : ∃ b₀, 0 < T.coeff b₀)
    (a : Fin d → Fin n) :
    0 < (simplexPerturb ε T).coeff a := by
  obtain ⟨b₀, hb₀⟩ := hne
  dsimp only [simplexPerturb]
  refine Finset.sum_pos' (fun b _ => mul_nonneg (hnn b) (Finset.prod_nonneg fun r _ => by
    split_ifs <;> linarith)) ⟨b₀, Finset.mem_univ b₀, ?_⟩
  refine mul_pos hb₀ (Finset.prod_pos fun r _ => by split_ifs <;> linarith)

lemma simplexPerturb_zero {d n : ℕ} (T : SymTensor d n) :
    simplexPerturb 0 T = T := by
  ext a
  dsimp only [simplexPerturb]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hne
    have hex : ∃ r : Fin d, a r ≠ b r := by
      by_contra hall; push Not at hall; exact hne (funext fun r => (hall r).symm)
    obtain ⟨r, hr⟩ := hex
    have hp0 : (∏ i : Fin d, ((if a i = b i then (1 : ℝ) else 0) + 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
    rw [hp0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma continuous_simplexPerturb_coeff {d n : ℕ} (T : SymTensor d n) (a : Fin d → Fin n) :
    Continuous (fun ε : ℝ => (simplexPerturb ε T).coeff a) := by
  unfold simplexPerturb
  have hcs : ∀ (s : Finset (Fin d → Fin n)) (f : (Fin d → Fin n) → ℝ → ℝ),
      (∀ b ∈ s, Continuous (f b)) → Continuous (fun ε => ∑ b ∈ s, f b ε) := by
    intro s f hf
    classical
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert b s hb ih =>
      have heq : (fun ε => ∑ x ∈ insert b s, f x ε) = fun ε => f b ε + ∑ x ∈ s, f x ε := by
        funext ε; exact Finset.sum_insert hb
      rw [heq]
      exact (hf b (Finset.mem_insert_self b s)).add (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
  have hcp : ∀ (s : Finset (Fin d)) (f : Fin d → ℝ → ℝ),
      (∀ r ∈ s, Continuous (f r)) → Continuous (fun ε => ∏ r ∈ s, f r ε) := by
    intro s f hf
    classical
    induction s using Finset.induction with
    | empty => simp only [Finset.prod_empty]; exact continuous_const
    | insert r s hr ih =>
      have heq : (fun ε => ∏ x ∈ insert r s, f x ε) = fun ε => f r ε * ∏ x ∈ s, f x ε := by
        funext ε; exact Finset.prod_insert hr
      rw [heq]
      exact (hf r (Finset.mem_insert_self r s)).mul (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
  exact hcs Finset.univ _ fun b _ =>
    continuous_const.mul (hcp Finset.univ _ fun r _ => continuous_const.add continuous_id)

/-- Helper: nonnegative `factorMult` values. -/
private lemma factorMult_nonneg_of_nonneg (d : ℕ) (α β : Fin d → ℝ)
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i) (m : ℕ) :
    0 ≤ factorMult d α β m := by
  have hmul : ∀ (P Q : Polynomial ℝ), (∀ k, 0 ≤ P.coeff k) → (∀ k, 0 ≤ Q.coeff k) →
      ∀ k, 0 ≤ (P * Q).coeff k := fun P Q hP hQ k => by
    rw [Polynomial.coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hP x.1) (hQ x.2)
  have hrec : ∀ (k : ℕ) (a0 b0 : Fin k → ℝ), (∀ i, 0 ≤ a0 i) → (∀ i, 0 ≤ b0 i) →
      ∀ r, 0 ≤ (factorPoly k a0 b0).coeff r := by
    intro k
    induction k with
    | zero =>
      intro _ _ _ _ r
      simp only [factorPoly, Finset.univ_eq_empty, Finset.prod_empty, Polynomial.coeff_one]
      split_ifs <;> norm_num
    | succ k ih =>
      intro a0 b0 ha0 hb0 r
      rw [factorPoly_succ]
      refine hmul _ _ (fun j => ?_) (ih _ _ (fun i => ha0 i.succ) (fun i => hb0 i.succ)) r
      rcases j with _ | _ | j <;> simp [ha0 0, hb0 0]
  exact div_nonneg (hrec d α β hα hβ m) (Nat.cast_nonneg _)

/-- **Part 1 Main Theorem — Adjacent-Pair Lower-Cutoff `RR₂` with Arbitrary Nonnegative
Pólya–Schur Background Tilts**:
For ANY homogeneous `RealStable` tensor `T : SymTensor d n` with nonnegative entries,
ANY distinct blocks `u, v, r₀ : Fin n`, ANY nonnegative Pólya–Schur factor pairs `(αk, βk)`
on all background blocks `k ∉ {u, v, r₀}`, ANY lower-cutoff weight `α ≤ 1` on `B_{r₀} = 0`,
and ANY `(a₀, b₀) : ℕ × ℕ`:
`M(a₀, b₀) * M(a₀ + 1, b₀ + 1) ≤ M(a₀ + 1, b₀) * M(a₀, b₀ + 1)`. -/
theorem stronglyRayleigh_lower_cutoff_tilted_adj_rr2 {d n : ℕ}
    (T : SymTensor d n) (hRS : RealStable T) (hnn : ∀ a, 0 ≤ T.coeff a)
    (u v r₀ : Fin n) (huv : u ≠ v) (hru : r₀ ≠ u) (hrv : r₀ ≠ v)
    (αk βk : Fin n → Fin d → ℝ) (hαk : ∀ k i, 0 ≤ αk k i) (hβk : ∀ k i, 0 ≤ βk k i)
    {α : ℝ} (hα : α ≤ 1) (a₀ b₀ : ℕ) :
    let w : Fin n → ℕ → ℝ := fun k m =>
      if k = u ∨ k = v then 1
      else if k = r₀ then (if m = 0 then α else 1)
      else factorMult d (αk k) (βk k) m
    let M (i j : ℕ) : ℝ := ∑ c ∈ validCounts d n,
      if c u = i ∧ c v = j then tensorCountLaw T c * ∏ k : Fin n, w k (c k) else 0
    M a₀ b₀ * M (a₀ + 1) (b₀ + 1) ≤ M (a₀ + 1) b₀ * M a₀ (b₀ + 1) := by
  intro w M
  -- Handle `d < a₀ + b₀ + 2` directly!
  by_cases hd : d < a₀ + b₀ + 2
  · have hM11 : M (a₀ + 1) (b₀ + 1) = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      split_ifs with hij
      · exfalso
        have hsum : ∑ k : Fin n, c k = d := (Finset.mem_filter.mp hc).2
        have h2 : c u + c v ≤ ∑ k : Fin n, c k := by
          calc c u + c v = ∑ k ∈ ({u, v} : Finset (Fin n)), c k := by rw [Finset.sum_pair huv]
            _ ≤ ∑ k : Fin n, c k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ => Nat.zero_le _)
        omega
      · rfl
    have hprod_ge : 0 ≤ M (a₀ + 1) b₀ * M a₀ (b₀ + 1) := by
      by_cases hd1 : d < a₀ + b₀ + 1
      · have hM10 : M (a₀ + 1) b₀ = 0 := by
          refine Finset.sum_eq_zero fun c hc => ?_
          split_ifs with hij
          · exfalso
            have hsum : ∑ k : Fin n, c k = d := (Finset.mem_filter.mp hc).2
            have h2 : c u + c v ≤ ∑ k : Fin n, c k := by
              calc c u + c v = ∑ k ∈ ({u, v} : Finset (Fin n)), c k := by rw [Finset.sum_pair huv]
                _ ≤ ∑ k : Fin n, c k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    (fun _ _ _ => Nat.zero_le _)
            omega
          · rfl
        rw [hM10, zero_mul]
      · -- `d = a₀ + b₀ + 1`: every `c` with `c u + c v = a₀ + b₀ + 1` has `c r₀ = 0`, so `M = α * (≥ 0)`!
        have hfactor (p q : ℕ) (hpq : p + q = a₀ + b₀ + 1) :
            M p q = α * ∑ c ∈ validCounts d n,
              if c u = p ∧ c v = q then tensorCountLaw T c *
                ∏ k ∈ (Finset.univ \ {u, v, r₀} : Finset (Fin n)), factorMult d (αk k) (βk k) (c k)
              else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c hc => ?_
          have hsum : ∑ k : Fin n, c k = d := (Finset.mem_filter.mp hc).2
          by_cases hij : c u = p ∧ c v = q
          · have hcr0 : c r₀ = 0 := by
              have h3 : c u + c v + c r₀ ≤ ∑ k : Fin n, c k := by
                calc c u + c v + c r₀ = ∑ k ∈ ({u, v, r₀} : Finset (Fin n)), c k := by
                      rw [Finset.sum_insert (by simp [huv, hru.symm]),
                          Finset.sum_insert (by simp [hrv.symm]), Finset.sum_singleton]; omega
                  _ ≤ ∑ k : Fin n, c k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                      (fun _ _ _ => Nat.zero_le _)
              omega
            have hpw : ∏ k : Fin n, w k (c k) =
                α * ∏ k ∈ (Finset.univ \ {u, v, r₀} : Finset (Fin n)), factorMult d (αk k) (βk k) (c k) := by
              have hpart : (Finset.univ : Finset (Fin n)) = {u, v, r₀} ∪ (Finset.univ \ {u, v, r₀}) := by
                ext k; simp
              have hdisj : Disjoint ({u, v, r₀} : Finset (Fin n)) (Finset.univ \ {u, v, r₀}) :=
                Finset.disjoint_sdiff
              conv_lhs => rw [hpart, Finset.prod_union hdisj]
              rw [Finset.prod_insert (by simp [huv, hru.symm]),
                  Finset.prod_insert (by simp [hrv.symm]),
                  Finset.prod_singleton]
              have hwu : w u (c u) = 1 := by simp [w]
              have hwv : w v (c v) = 1 := by simp [w]
              have hwr : w r₀ (c r₀) = α := by simp [w, hru, hrv, hcr0]
              rw [hwu, hwv, hwr, one_mul, one_mul]
              congr 1
              refine Finset.prod_congr rfl fun k hk => ?_
              simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
                true_and, not_or] at hk
              simp [w, hk.1, hk.2.1, hk.2.2]
            simp only [hij, and_self, ↓reduceIte, hpw]
            ring
          · simp [hij]
        rw [hfactor (a₀ + 1) b₀ (by omega), hfactor a₀ (b₀ + 1) (by omega)]
        have hnn_sum (p q : ℕ) : 0 ≤ ∑ c ∈ validCounts d n,
            if c u = p ∧ c v = q then tensorCountLaw T c *
              ∏ k ∈ (Finset.univ \ {u, v, r₀} : Finset (Fin n)), factorMult d (αk k) (βk k) (c k)
            else 0 :=
          Finset.sum_nonneg fun c _ => by
            split_ifs
            · exact mul_nonneg (tensorCountLaw_nonneg hnn c)
                (Finset.prod_nonneg fun k _ => factorMult_nonneg_of_nonneg d (αk k) (βk k) (hαk k) (hβk k) _)
            · exact le_rfl
        nlinarith [sq_nonneg α, mul_nonneg (hnn_sum (a₀ + 1) b₀) (hnn_sum a₀ (b₀ + 1))]
    rw [hM11, mul_zero]; exact hprod_ge
  push Not at hd
  -- Step 1: Build the Pólya–Schur truncated tensor `T'` supported on `c u ∈ {a₀, a₀+1}`, `c v ∈ {b₀, b₀+1}`!
  let wt : Fin n → ℕ → ℝ := fun k m =>
    if k = u then (if m = a₀ ∨ m = a₀ + 1 then 1 else 0)
    else if k = v then (if m = b₀ ∨ m = b₀ + 1 then 1 else 0)
    else if k = r₀ then 1
    else factorMult d (αk k) (βk k) m
  have hwt_factor : ∀ k : Fin n, ∃ (ak bk : Fin d → ℝ),
      (∀ i, 0 ≤ ak i) ∧ (∀ i, 0 ≤ bk i) ∧ (∀ m ≤ d, wt k m = factorMult d ak bk m) := by
    intro k
    by_cases hku : k = u
    · obtain ⟨ak, bk, hak, hbk, hfm⟩ := factorMult_len2_interval (d := d) (c := a₀) (by omega) 1 1
        zero_le_one zero_le_one
      refine ⟨ak, bk, hak, hbk, fun m hm => ?_⟩
      rw [hfm m hm]; simp only [wt, hku, ↓reduceIte]
      by_cases h1 : m = a₀
      · simp [h1]
      · by_cases h2 : m = a₀ + 1 <;> simp [h1, h2]
    · by_cases hkv : k = v
      · obtain ⟨ak, bk, hak, hbk, hfm⟩ := factorMult_len2_interval (d := d) (c := b₀) (by omega) 1 1
          zero_le_one zero_le_one
        refine ⟨ak, bk, hak, hbk, fun m hm => ?_⟩
        rw [hfm m hm]; simp only [wt, hkv, huv.symm, ↓reduceIte]
        by_cases h1 : m = b₀
        · simp [h1]
        · by_cases h2 : m = b₀ + 1 <;> simp [h1, h2]
      · by_cases hkr : k = r₀
        · refine ⟨fun _ => 1, fun _ => 1, fun _ => zero_le_one, fun _ => zero_le_one, fun m hm => ?_⟩
          simp only [wt, hkr, hru, hrv, ↓reduceIte]
          have hfp : ∀ j : ℕ, factorPoly j (fun _ => (1 : ℝ)) (fun _ => 1) = (1 + Polynomial.X) ^ j := by
            intro j
            induction j with
            | zero => simp [factorPoly]
            | succ j ih => rw [factorPoly_succ, ih, pow_succ, mul_comm]; simp
          unfold factorMult
          rw [hfp d]
          have hcoeff : ((1 + Polynomial.X : Polynomial ℝ) ^ d).coeff m = (Nat.choose d m : ℝ) := by
            rw [add_comm, Polynomial.coeff_X_add_one_pow]
          rw [hcoeff]
          exact (div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne')).symm
        · refine ⟨αk k, βk k, hαk k, hβk k, fun m _ => ?_⟩
          simp [wt, hku, hkv, hkr]
  choose αf βf hαf hβf hfm_eq using hwt_factor
  let T' : SymTensor d n := tiltVars wt T
  have hT'_eq : T' = tiltVars (fun k => factorMult d (αf k) (βf k)) T := by
    ext a
    simp only [T', tiltVars]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    exact hfm_eq k (occupancy a k) (by
      calc occupancy a k ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
        _ = d := Fintype.card_fin d)
  have hT'_nn : ∀ a, 0 ≤ T'.coeff a := fun a => by
    simp only [T', tiltVars]
    refine mul_nonneg (Finset.prod_nonneg fun k _ => ?_) (hnn a)
    simp only [wt]
    split_ifs
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact factorMult_nonneg_of_nonneg d (αk k) (βk k) (hαk k) (hβk k) _
  have hT'_law (c : Counts n) :
      tensorCountLaw T' c = tensorCountLaw T c * ∏ k : Fin n, wt k (c k) := by
    simp only [tensorCountLaw, T', tiltVars, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · rw [h]; ring
    · simp
  -- Handle the trivial case where `T'` vanishes on `validCounts d n`.
  by_cases hzero : ∀ c ∈ validCounts d n, tensorCountLaw T' c = 0
  · have hM_zero (i j : ℕ) (hi : i = a₀ ∨ i = a₀ + 1) (hj : j = b₀ ∨ j = b₀ + 1) : M i j = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      split_ifs with hij
      · have h0 := hzero c hc
        rw [hT'_law c] at h0
        have hpart : (Finset.univ : Finset (Fin n)) = {u, v, r₀} ∪ (Finset.univ \ {u, v, r₀}) := by
          ext k; simp
        have hdisj : Disjoint ({u, v, r₀} : Finset (Fin n)) (Finset.univ \ {u, v, r₀}) :=
          Finset.disjoint_sdiff
        have hwt_prod : ∏ k : Fin n, wt k (c k) =
            ∏ k ∈ (Finset.univ \ {u, v, r₀} : Finset (Fin n)), factorMult d (αk k) (βk k) (c k) := by
          conv_lhs => rw [hpart, Finset.prod_union hdisj]
          rw [Finset.prod_insert (by simp [huv, hru.symm]),
              Finset.prod_insert (by simp [hrv.symm]), Finset.prod_singleton]
          have h1 : wt u (c u) = 1 := by simp [wt, hij.1, hi]
          have h2 : wt v (c v) = 1 := by simp [wt, huv.symm, hij.2, hj]
          have h3 : wt r₀ (c r₀) = 1 := by simp [wt, hru, hrv]
          rw [h1, h2, h3, one_mul, one_mul, one_mul]
          refine Finset.prod_congr rfl fun k hk => ?_
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
            true_and, not_or] at hk
          simp [wt, hk.1, hk.2.1, hk.2.2]
        have hw_prod : ∏ k : Fin n, w k (c k) = (if c r₀ = 0 then α else 1) *
            ∏ k ∈ (Finset.univ \ {u, v, r₀} : Finset (Fin n)), factorMult d (αk k) (βk k) (c k) := by
          conv_lhs => rw [hpart, Finset.prod_union hdisj]
          rw [Finset.prod_insert (by simp [huv, hru.symm]),
              Finset.prod_insert (by simp [hrv.symm]), Finset.prod_singleton]
          have h1 : w u (c u) = 1 := by simp [w]
          have h2 : w v (c v) = 1 := by simp [w]
          have h3 : w r₀ (c r₀) = if c r₀ = 0 then α else 1 := by simp [w, hru, hrv]
          rw [h1, h2, h3, one_mul, one_mul]
          congr 1
          refine Finset.prod_congr rfl fun k hk => ?_
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
            true_and, not_or] at hk
          simp [w, hk.1, hk.2.1, hk.2.2]
        rw [hwt_prod] at h0
        rw [hw_prod]
        calc tensorCountLaw T c * ((if c r₀ = 0 then α else 1) *
                ∏ k ∈ (Finset.univ \ {u, v, r₀} : Finset (Fin n)), factorMult d (αk k) (βk k) (c k))
            = (if c r₀ = 0 then α else 1) * (tensorCountLaw T c *
                ∏ k ∈ (Finset.univ \ {u, v, r₀} : Finset (Fin n)), factorMult d (αk k) (βk k) (c k)) := by ring
          _ = 0 := by rw [h0, mul_zero]
      · rfl
    rw [hM_zero a₀ b₀ (Or.inl rfl) (Or.inl rfl),
        hM_zero (a₀ + 1) (b₀ + 1) (Or.inr rfl) (Or.inr rfl),
        hM_zero (a₀ + 1) b₀ (Or.inr rfl) (Or.inl rfl),
        hM_zero a₀ (b₀ + 1) (Or.inl rfl) (Or.inr rfl)]
  push Not at hzero
  obtain ⟨c₀, hc₀_mem, hc₀_ne⟩ := hzero
  have hc₀_pos : 0 < tensorCountLaw T' c₀ :=
    lt_of_le_of_ne (tensorCountLaw_nonneg hT'_nn c₀) (Ne.symm hc₀_ne)
  have hT'_pos_exists : ∃ a, 0 < T'.coeff a := by
    by_contra hall; push Not at hall
    have h0 : tensorCountLaw T' c₀ = 0 :=
      Finset.sum_eq_zero fun a _ => by split_ifs; exact le_antisymm (hall a) (hT'_nn a); rfl
    linarith
  have hT'_RS : RealStable T' := by
    rw [hT'_eq]
    exact realStable_tiltVars_factorMult_nonneg (Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ u)))
      T hRS hnn αf βf hαf hβf (by rwa [← hT'_eq])
  -- Support property of `T'`: `c u ∈ {a₀, a₀+1}` and `c v ∈ {b₀, b₀+1}`!
  have hT'_supp (c : Counts n) (hc : tensorCountLaw T' c ≠ 0) :
      (c u = a₀ ∨ c u = a₀ + 1) ∧ (c v = b₀ ∨ c v = b₀ + 1) := by
    rw [hT'_law c] at hc
    have hprod_ne : ∏ k : Fin n, wt k (c k) ≠ 0 := right_ne_zero_of_mul hc
    constructor
    · by_contra hnot
      exact hprod_ne (Finset.prod_eq_zero (Finset.mem_univ u) (by simp [wt, hnot]))
    · by_contra hnot
      exact hprod_ne (Finset.prod_eq_zero (Finset.mem_univ v) (by simp [wt, huv.symm, hnot]))
  -- Step 2: Build the degree-reduced shifted 4-tuple `(aδ, bδ, cδ, ddδ)` of degree `d' = d - a₀ - b₀ ≥ 2`!
  let d' : ℕ := d - a₀ - b₀
  let S : Finset (Fin n) := Finset.univ \ {u, v, r₀}
  let L_u (δ : ℝ) : Polynomial ℝ := Polynomial.C δ * (1 + Polynomial.X)
  let L_r (δ : ℝ) : Polynomial ℝ := Polynomial.C δ + Polynomial.X
  let L_S (δ : ℝ) : Polynomial ℝ := 1 + Polynomial.C δ * Polynomial.X
  let basePoly (δ : ℝ) (c : Counts n) : Polynomial ℝ :=
    L_r δ ^ (c r₀) * L_S δ ^ (∑ k ∈ S, c k)
  let aδ (δ : ℝ) : Polynomial ℝ :=
    ∑ c ∈ validCounts d n, Polynomial.C (tensorCountLaw T' c) *
      L_u δ ^ ((c u - a₀) + (c v - b₀)) * basePoly δ c
  let bδ (δ : ℝ) : Polynomial ℝ :=
    ∑ c ∈ validCounts d n,
      if c u = a₀ + 1 then Polynomial.C (tensorCountLaw T' c) * L_u δ ^ (c v - b₀) * basePoly δ c else 0
  let cδ (δ : ℝ) : Polynomial ℝ :=
    ∑ c ∈ validCounts d n,
      if c v = b₀ + 1 then Polynomial.C (tensorCountLaw T' c) * L_u δ ^ (c u - a₀) * basePoly δ c else 0
  let ddδ (δ : ℝ) : Polynomial ℝ :=
    ∑ c ∈ validCounts d n,
      if c u = a₀ + 1 ∧ c v = b₀ + 1 then Polynomial.C (tensorCountLaw T' c) * basePoly δ c else 0
  -- Key evaluation identity:
  -- `(x + δ(1+t))^a₀ * (y + δ(1+t))^b₀ * (aδ + bδ x + cδ y + ddδ x y) = evalC T' z`!
  have heval_shift (δ : ℝ) (x y t : ℂ) :
      (x + (δ : ℂ) * (1 + t)) ^ a₀ * (y + (δ : ℂ) * (1 + t)) ^ b₀ *
      (((aδ δ).map (algebraMap ℝ ℂ)).eval t +
       ((bδ δ).map (algebraMap ℝ ℂ)).eval t * x +
       ((cδ δ).map (algebraMap ℝ ℂ)).eval t * y +
       ((ddδ δ).map (algebraMap ℝ ℂ)).eval t * x * y) =
      evalC T' (fun k =>
        if k = u then x + (δ : ℂ) * (1 + t)
        else if k = v then y + (δ : ℂ) * (1 + t)
        else if k = r₀ then (δ : ℂ) + t
        else 1 + (δ : ℂ) * t) := by
    let z : Fin n → ℂ := fun k =>
      if k = u then x + (δ : ℂ) * (1 + t)
      else if k = v then y + (δ : ℂ) * (1 + t)
      else if k = r₀ then (δ : ℂ) + t
      else 1 + (δ : ℂ) * t
    rw [evalC_eq_sum_validCounts T' z]
    simp only [aδ, bδ, cδ, ddδ, Polynomial.map_sum, poly_eval_finset_sum]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h0 : tensorCountLaw T' c = 0
    · simp [h0]
    obtain ⟨hcu, hcv⟩ := hT'_supp c h0
    have hprod_z : ∏ k : Fin n, (z k) ^ (c k) =
        (x + (δ : ℂ) * (1 + t)) ^ (c u) * (y + (δ : ℂ) * (1 + t)) ^ (c v) *
        ((δ : ℂ) + t) ^ (c r₀) * (1 + (δ : ℂ) * t) ^ (∑ k ∈ S, c k) := by
      have hpart : (Finset.univ : Finset (Fin n)) = {u, v, r₀} ∪ S := by
        ext k; simp [S]
      have hdisj : Disjoint ({u, v, r₀} : Finset (Fin n)) S := Finset.disjoint_sdiff
      conv_lhs => rw [hpart, Finset.prod_union hdisj]
      rw [Finset.prod_insert (by simp [huv, hru.symm]),
          Finset.prod_insert (by simp [hrv.symm]), Finset.prod_singleton]
      have hzu : z u = x + (δ : ℂ) * (1 + t) := by simp [z]
      have hzv : z v = y + (δ : ℂ) * (1 + t) := by simp [z, huv.symm]
      have hzr : z r₀ = (δ : ℂ) + t := by simp [z, hru, hrv]
      have hzS : ∀ k ∈ S, z k = 1 + (δ : ℂ) * t := fun k hk => by
        simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or] at hk
        simp [z, hk.1, hk.2.1, hk.2.2]
      rw [hzu, hzv, hzr]
      have hSprod : ∏ k ∈ S, (z k) ^ (c k) = (1 + (δ : ℂ) * t) ^ (∑ k ∈ S, c k) := by
        calc ∏ k ∈ S, (z k) ^ (c k) = ∏ k ∈ S, (1 + (δ : ℂ) * t) ^ (c k) :=
              Finset.prod_congr rfl fun k hk => by rw [hzS k hk]
          _ = (1 + (δ : ℂ) * t) ^ (∑ k ∈ S, c k) := by rw [Finset.prod_pow_eq_pow_sum]
      rw [hSprod]; ring
    rw [hprod_z]
    have hbase : ((basePoly δ c).map (algebraMap ℝ ℂ)).eval t =
        ((δ : ℂ) + t) ^ (c r₀) * (1 + (δ : ℂ) * t) ^ (∑ k ∈ S, c k) := by
      simp [basePoly, L_r, L_S]
    have hLu : ((L_u δ).map (algebraMap ℝ ℂ)).eval t = (δ : ℂ) * (1 + t) := by
      simp [L_u]
    rcases hcu with hcu | hcu <;> rcases hcv with hcv | hcv <;>
      simp [hcu, hcv, hbase, hLu, pow_succ] <;> ring
  -- Step 3: For every `δ > 0`, apply `realStable_bivar_lower_cutoff_rr2` to `(aδ δ, bδ δ, cδ δ, ddδ δ)`!
  have hpos_delta (δ : ℝ) (hδ : 0 < δ) :
      ((aδ δ).eval 1 - (1 - α) * (aδ δ).eval 0) * ((ddδ δ).eval 1 - (1 - α) * (ddδ δ).eval 0) ≤
        ((bδ δ).eval 1 - (1 - α) * (bδ δ).eval 0) * ((cδ δ).eval 1 - (1 - α) * (cδ δ).eval 0) := by
    have hRSδ : IsBivarRealStable (aδ δ) (bδ δ) (cδ δ) (ddδ δ) := by
      intro x y t hx hy ht h0
      have hzero_rhs : evalC T' (fun k =>
          if k = u then x + (δ : ℂ) * (1 + t)
          else if k = v then y + (δ : ℂ) * (1 + t)
          else if k = r₀ then (δ : ℂ) + t
          else 1 + (δ : ℂ) * t) = 0 := by
        rw [← heval_shift δ x y t, h0, mul_zero]
      apply hT'_RS _ _ hzero_rhs
      intro k
      split_ifs
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_im, zero_add, zero_mul, add_zero]
        linarith [mul_pos hδ ht]
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_im, zero_add, zero_mul, add_zero]
        linarith [mul_pos hδ ht]
      · simp [ht]
      · simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos hδ ht
    have ha_uhp : ∀ t : ℂ, 0 < t.im → ((aδ δ).map (algebraMap ℝ ℂ)).eval t ≠ 0 := by
      intro t ht h0
      have hev0 := heval_shift δ 0 0 t
      simp only [mul_zero, add_zero, zero_add] at hev0
      rw [h0, mul_zero] at hev0
      apply hT'_RS _ _ hev0.symm
      intro k
      split_ifs
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_im, Complex.one_im, zero_add, zero_mul, add_zero]
        exact mul_pos hδ ht
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_im, Complex.one_im, zero_add, zero_mul, add_zero]
        exact mul_pos hδ ht
      · simp [ht]
      · simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos hδ ht
    have hcoeff_nn_lin (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (m : ℕ) :
        0 ≤ (Polynomial.C p + Polynomial.C q * Polynomial.X).coeff m := by
      rcases m with _ | _ | m <;> simp [hp, hq]
    have hcoeff_nn_mul (P Q : Polynomial ℝ) (hP : ∀ m, 0 ≤ P.coeff m) (hQ : ∀ m, 0 ≤ Q.coeff m)
        (m : ℕ) : 0 ≤ (P * Q).coeff m := by
      rw [Polynomial.coeff_mul]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (hP x.1) (hQ x.2)
    have hcoeff_nn_pow (P : Polynomial ℝ) (hP : ∀ m, 0 ≤ P.coeff m) (k m : ℕ) :
        0 ≤ (P ^ k).coeff m := by
      induction k generalizing m with
      | zero => rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> norm_num
      | succ k ih => rw [pow_succ]; exact hcoeff_nn_mul _ _ ih hP m
    have hLu_nn (m : ℕ) : 0 ≤ (L_u δ).coeff m := by
      have : L_u δ = Polynomial.C δ + Polynomial.C δ * Polynomial.X := by simp [L_u, mul_add]
      rw [this]; exact hcoeff_nn_lin δ δ (le_of_lt hδ) (le_of_lt hδ) m
    have hLr_nn (m : ℕ) : 0 ≤ (L_r δ).coeff m := by
      have : L_r δ = Polynomial.C δ + Polynomial.C 1 * Polynomial.X := by simp [L_r]
      rw [this]; exact hcoeff_nn_lin δ 1 (le_of_lt hδ) zero_le_one m
    have hLS_nn (m : ℕ) : 0 ≤ (L_S δ).coeff m := by
      have : L_S δ = Polynomial.C 1 + Polynomial.C δ * Polynomial.X := by simp [L_S]
      rw [this]; exact hcoeff_nn_lin 1 δ zero_le_one (le_of_lt hδ) m
    have hbase_nn (c : Counts n) (m : ℕ) : 0 ≤ (basePoly δ c).coeff m :=
      hcoeff_nn_mul _ _ (hcoeff_nn_pow _ hLr_nn _) (hcoeff_nn_pow _ hLS_nn _) m
    have hsum_coeff (s : Finset (Counts n)) (f : Counts n → Polynomial ℝ) (m : ℕ) :
        (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
    have ha_nn (m : ℕ) : 0 ≤ (aδ δ).coeff m := by
      dsimp only [aδ]; rw [hsum_coeff]
      refine Finset.sum_nonneg fun c _ => ?_
      exact hcoeff_nn_mul _ _ (hcoeff_nn_mul _ _ (fun k => by
        rcases k with _ | k <;> simp [tensorCountLaw_nonneg hT'_nn c]) (hcoeff_nn_pow _ hLu_nn _))
        (hbase_nn c) m
    have hnatDeg_lin (p q : ℝ) (hq : q ≠ 0) :
        (Polynomial.C p + Polynomial.C q * Polynomial.X).natDegree = 1 := by
      refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by simp [hq]))
      calc (Polynomial.C p + Polynomial.C q * Polynomial.X).natDegree
          ≤ max (Polynomial.C p).natDegree (Polynomial.C q * Polynomial.X).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max 0 ((Polynomial.C q).natDegree + Polynomial.X.natDegree) := by
            rw [Polynomial.natDegree_C]
            exact max_le_max_left _ Polynomial.natDegree_mul_le
        _ = 1 := by simp
    have hLu_deg : (L_u δ).natDegree = 1 := by
      have : L_u δ = Polynomial.C δ + Polynomial.C δ * Polynomial.X := by simp [L_u, mul_add]
      rw [this]; exact hnatDeg_lin δ δ (ne_of_gt hδ)
    have hLr_deg : (L_r δ).natDegree = 1 := by
      have : L_r δ = Polynomial.C δ + Polynomial.C 1 * Polynomial.X := by simp [L_r]
      rw [this]; exact hnatDeg_lin δ 1 one_ne_zero
    have hLS_deg : (L_S δ).natDegree = 1 := by
      have : L_S δ = Polynomial.C 1 + Polynomial.C δ * Polynomial.X := by simp [L_S]
      rw [this]; exact hnatDeg_lin 1 δ (ne_of_gt hδ)
    have hLu_lead : (L_u δ).leadingCoeff = δ := by
      rw [Polynomial.leadingCoeff, hLu_deg]; simp [L_u, mul_add]
    have hLr_lead : (L_r δ).leadingCoeff = 1 := by
      rw [Polynomial.leadingCoeff, hLr_deg]; simp [L_r]
    have hLS_lead : (L_S δ).leadingCoeff = δ := by
      rw [Polynomial.leadingCoeff, hLS_deg]; simp [L_S, Polynomial.coeff_one]
    have hcount_sum (c : Counts n) (hc_mem : c ∈ validCounts d n) (hc_ne : tensorCountLaw T' c ≠ 0) :
        (c u - a₀) + (c v - b₀) + c r₀ + ∑ k ∈ S, c k = d' := by
      obtain ⟨hcu, hcv⟩ := hT'_supp c hc_ne
      have hsum : ∑ k : Fin n, c k = d := (Finset.mem_filter.mp hc_mem).2
      have hpart : (Finset.univ : Finset (Fin n)) = {u, v, r₀} ∪ S := by ext k; simp [S]
      have hdisj : Disjoint ({u, v, r₀} : Finset (Fin n)) S := Finset.disjoint_sdiff
      rw [hpart, Finset.sum_union hdisj,
          Finset.sum_insert (by simp [huv, hru.symm]),
          Finset.sum_insert (by simp [hrv.symm]), Finset.sum_singleton] at hsum
      dsimp only [d']; omega
    have hterm_deg_le (c : Counts n) (hc_mem : c ∈ validCounts d n) :
        (Polynomial.C (tensorCountLaw T' c) * L_u δ ^ ((c u - a₀) + (c v - b₀)) * basePoly δ c).natDegree ≤ d' := by
      by_cases h0 : tensorCountLaw T' c = 0
      · simp [h0]
      have htot := hcount_sum c hc_mem h0
      calc (Polynomial.C (tensorCountLaw T' c) * L_u δ ^ ((c u - a₀) + (c v - b₀)) * basePoly δ c).natDegree
          ≤ ((Polynomial.C (tensorCountLaw T' c)).natDegree + (L_u δ ^ ((c u - a₀) + (c v - b₀))).natDegree) +
              ((L_r δ ^ (c r₀)).natDegree + (L_S δ ^ (∑ k ∈ S, c k)).natDegree) :=
            Polynomial.natDegree_mul_le.trans
              (Nat.add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_mul_le)
        _ ≤ (0 + ((c u - a₀) + (c v - b₀)) * (L_u δ).natDegree) +
              (c r₀ * (L_r δ).natDegree + (∑ k ∈ S, c k) * (L_S δ).natDegree) := by
            rw [Polynomial.natDegree_C]
            exact Nat.add_le_add (Nat.add_le_add le_rfl Polynomial.natDegree_pow_le)
              (Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le)
        _ = d' := by rw [hLu_deg, hLr_deg, hLS_deg]; omega
    have ha_deg_le : (aδ δ).natDegree ≤ d' :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun c hc => hterm_deg_le c hc
    have ha_coeff_d_pos : 0 < (aδ δ).coeff d' := by
      dsimp only [aδ]; rw [hsum_coeff]
      refine Finset.sum_pos' (fun c _ => hcoeff_nn_mul _ _ (hcoeff_nn_mul _ _ (fun k => by
        rcases k with _ | k <;> simp [tensorCountLaw_nonneg hT'_nn c]) (hcoeff_nn_pow _ hLu_nn _))
        (hbase_nn c) d') ⟨c₀, hc₀_mem, ?_⟩
      have htot := hcount_sum c₀ hc₀_mem hc₀_ne
      let P0 := Polynomial.C (tensorCountLaw T' c₀) * L_u δ ^ ((c₀ u - a₀) + (c₀ v - b₀)) * basePoly δ c₀
      have hP0_deg : P0.natDegree = d' := by
        have hLu_ne : L_u δ ≠ 0 := by intro h; rw [h, Polynomial.leadingCoeff_zero] at hLu_lead; linarith
        have hLr_ne : L_r δ ≠ 0 := by intro h; rw [h, Polynomial.leadingCoeff_zero] at hLr_lead; linarith
        have hLS_ne : L_S δ ≠ 0 := by intro h; rw [h, Polynomial.leadingCoeff_zero] at hLS_lead; linarith
        dsimp only [P0, basePoly]
        rw [Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hc₀_ne) (pow_ne_zero _ hLu_ne))
              (mul_ne_zero (pow_ne_zero _ hLr_ne) (pow_ne_zero _ hLS_ne)),
            Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hc₀_ne) (pow_ne_zero _ hLu_ne),
            Polynomial.natDegree_mul (pow_ne_zero _ hLr_ne) (pow_ne_zero _ hLS_ne),
            Polynomial.natDegree_C, Polynomial.natDegree_pow, Polynomial.natDegree_pow,
            Polynomial.natDegree_pow, hLu_deg, hLr_deg, hLS_deg]
        omega
      have hP0_lead : 0 < P0.leadingCoeff := by
        dsimp only [P0, basePoly]
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
            Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_pow,
            Polynomial.leadingCoeff_pow, hLu_lead, hLr_lead, hLS_lead]
        positivity
      change 0 < P0.coeff d'
      rw [← hP0_deg]
      exact hP0_lead
    have ha_deg : (aδ δ).natDegree = d' :=
      le_antisymm ha_deg_le (Polynomial.le_natDegree_of_ne_zero (ne_of_gt ha_coeff_d_pos))
    have ha0 : 0 < (aδ δ).eval 0 := by
      dsimp only [aδ]; rw [poly_eval_finset_sum]
      refine Finset.sum_pos' (fun c _ => ?_) ⟨c₀, hc₀_mem, ?_⟩
      · simp only [basePoly, L_u, L_r, L_S, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
          add_zero, mul_one, mul_zero, one_pow]
        exact mul_nonneg (mul_nonneg (tensorCountLaw_nonneg hT'_nn c) (pow_nonneg (le_of_lt hδ) _))
          (pow_nonneg (le_of_lt hδ) _)
      · simp only [basePoly, L_u, L_r, L_S, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
          add_zero, mul_one, mul_zero, one_pow]
        positivity
    have hb_deg : bδ δ = 0 ∨ (bδ δ).natDegree < d' := by
      right
      have hle : (bδ δ).natDegree ≤ d' - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun c hc => ?_
        split_ifs with hcu1
        · by_cases h0 : tensorCountLaw T' c = 0
          · simp [h0]
          have htot := hcount_sum c hc h0
          calc (Polynomial.C (tensorCountLaw T' c) * L_u δ ^ (c v - b₀) * basePoly δ c).natDegree
              ≤ ((Polynomial.C (tensorCountLaw T' c)).natDegree + (L_u δ ^ (c v - b₀)).natDegree) +
                  ((L_r δ ^ (c r₀)).natDegree + (L_S δ ^ (∑ k ∈ S, c k)).natDegree) :=
                Polynomial.natDegree_mul_le.trans
                  (Nat.add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_mul_le)
            _ ≤ (0 + (c v - b₀) * (L_u δ).natDegree) +
                  (c r₀ * (L_r δ).natDegree + (∑ k ∈ S, c k) * (L_S δ).natDegree) := by
                rw [Polynomial.natDegree_C]
                exact Nat.add_le_add (Nat.add_le_add le_rfl Polynomial.natDegree_pow_le)
                  (Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le)
            _ = d' - 1 := by rw [hLu_deg, hLr_deg, hLS_deg]; omega
        · simp
      dsimp only [d'] at hle ⊢; omega
    have hc_deg : cδ δ = 0 ∨ (cδ δ).natDegree < d' := by
      right
      have hle : (cδ δ).natDegree ≤ d' - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun c hc => ?_
        split_ifs with hcv1
        · by_cases h0 : tensorCountLaw T' c = 0
          · simp [h0]
          have htot := hcount_sum c hc h0
          calc (Polynomial.C (tensorCountLaw T' c) * L_u δ ^ (c u - a₀) * basePoly δ c).natDegree
              ≤ ((Polynomial.C (tensorCountLaw T' c)).natDegree + (L_u δ ^ (c u - a₀)).natDegree) +
                  ((L_r δ ^ (c r₀)).natDegree + (L_S δ ^ (∑ k ∈ S, c k)).natDegree) :=
                Polynomial.natDegree_mul_le.trans
                  (Nat.add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_mul_le)
            _ ≤ (0 + (c u - a₀) * (L_u δ).natDegree) +
                  (c r₀ * (L_r δ).natDegree + (∑ k ∈ S, c k) * (L_S δ).natDegree) := by
                rw [Polynomial.natDegree_C]
                exact Nat.add_le_add (Nat.add_le_add le_rfl Polynomial.natDegree_pow_le)
                  (Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le)
            _ = d' - 1 := by rw [hLu_deg, hLr_deg, hLS_deg]; omega
        · simp
      dsimp only [d'] at hle ⊢; omega
    have hdd_deg : ddδ δ = 0 ∨ (ddδ δ).natDegree + 2 ≤ d' := by
      right
      have hle : (ddδ δ).natDegree ≤ d' - 2 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun c hc => ?_
        split_ifs with hcuv1
        · by_cases h0 : tensorCountLaw T' c = 0
          · simp [h0]
          have htot := hcount_sum c hc h0
          calc (Polynomial.C (tensorCountLaw T' c) * basePoly δ c).natDegree
              ≤ (Polynomial.C (tensorCountLaw T' c)).natDegree +
                  ((L_r δ ^ (c r₀)).natDegree + (L_S δ ^ (∑ k ∈ S, c k)).natDegree) :=
                Polynomial.natDegree_mul_le.trans (Nat.add_le_add le_rfl Polynomial.natDegree_mul_le)
            _ ≤ 0 + (c r₀ * (L_r δ).natDegree + (∑ k ∈ S, c k) * (L_S δ).natDegree) := by
                rw [Polynomial.natDegree_C]
                exact Nat.add_le_add le_rfl (Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le)
            _ = d' - 2 := by rw [hLr_deg, hLS_deg]; omega
        · simp
      dsimp only [d'] at hle ⊢; omega
    exact realStable_bivar_lower_cutoff_rr2 (aδ δ) (bδ δ) (cδ δ) (ddδ δ)
      hRSδ ha_uhp ha_nn ha_deg ha0 hb_deg hc_deg hdd_deg hα
  -- Step 4: Pass `δ → 0⁺` and match with `M a₀ b₀, M (a₀+1) b₀, M a₀ (b₀+1), M (a₀+1) (b₀+1)`!
  have hcont_eval_a (t : ℝ) : Continuous (fun δ : ℝ => (aδ δ).eval t) := by
    have : (fun δ : ℝ => (aδ δ).eval t) = fun δ =>
        ∑ c ∈ validCounts d n, tensorCountLaw T' c * (δ * (1 + t)) ^ ((c u - a₀) + (c v - b₀)) *
          ((δ + t) ^ (c r₀) * (1 + δ * t) ^ (∑ k ∈ S, c k)) := by
      funext δ; simp [aδ, basePoly, L_u, L_r, L_S, poly_eval_finset_sum]
    rw [this]; fun_prop
  have hcont_eval_b (t : ℝ) : Continuous (fun δ : ℝ => (bδ δ).eval t) := by
    have : (fun δ : ℝ => (bδ δ).eval t) = fun δ =>
        ∑ c ∈ (validCounts d n).filter (fun c => c u = a₀ + 1),
          tensorCountLaw T' c * (δ * (1 + t)) ^ (c v - b₀) *
          ((δ + t) ^ (c r₀) * (1 + δ * t) ^ (∑ k ∈ S, c k)) := by
      funext δ
      simp only [bδ, poly_eval_finset_sum]
      simp_rw [apply_ite (Polynomial.eval t), Polynomial.eval_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ => by simp [basePoly, L_u, L_r, L_S]
    rw [this]; fun_prop
  have hcont_eval_c (t : ℝ) : Continuous (fun δ : ℝ => (cδ δ).eval t) := by
    have : (fun δ : ℝ => (cδ δ).eval t) = fun δ =>
        ∑ c ∈ (validCounts d n).filter (fun c => c v = b₀ + 1),
          tensorCountLaw T' c * (δ * (1 + t)) ^ (c u - a₀) *
          ((δ + t) ^ (c r₀) * (1 + δ * t) ^ (∑ k ∈ S, c k)) := by
      funext δ
      simp only [cδ, poly_eval_finset_sum]
      simp_rw [apply_ite (Polynomial.eval t), Polynomial.eval_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ => by simp [basePoly, L_u, L_r, L_S]
    rw [this]; fun_prop
  have hcont_eval_dd (t : ℝ) : Continuous (fun δ : ℝ => (ddδ δ).eval t) := by
    have : (fun δ : ℝ => (ddδ δ).eval t) = fun δ =>
        ∑ c ∈ (validCounts d n).filter (fun c => c u = a₀ + 1 ∧ c v = b₀ + 1),
          tensorCountLaw T' c * ((δ + t) ^ (c r₀) * (1 + δ * t) ^ (∑ k ∈ S, c k)) := by
      funext δ
      simp only [ddδ, poly_eval_finset_sum]
      simp_rw [apply_ite (Polynomial.eval t), Polynomial.eval_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ => by simp [basePoly, L_r, L_S]
    rw [this]; fun_prop
  have hlim :
      ((aδ 0).eval 1 - (1 - α) * (aδ 0).eval 0) * ((ddδ 0).eval 1 - (1 - α) * (ddδ 0).eval 0) ≤
        ((bδ 0).eval 1 - (1 - α) * (bδ 0).eval 0) * ((cδ 0).eval 1 - (1 - α) * (cδ 0).eval 0) := by
    have hcont_L : Continuous (fun δ : ℝ =>
        ((aδ δ).eval 1 - (1 - α) * (aδ δ).eval 0) * ((ddδ δ).eval 1 - (1 - α) * (ddδ δ).eval 0)) :=
      ((hcont_eval_a 1).sub (continuous_const.mul (hcont_eval_a 0))).mul
        ((hcont_eval_dd 1).sub (continuous_const.mul (hcont_eval_dd 0)))
    have hcont_R : Continuous (fun δ : ℝ =>
        ((bδ δ).eval 1 - (1 - α) * (bδ δ).eval 0) * ((cδ δ).eval 1 - (1 - α) * (cδ δ).eval 0)) :=
      ((hcont_eval_b 1).sub (continuous_const.mul (hcont_eval_b 0))).mul
        ((hcont_eval_c 1).sub (continuous_const.mul (hcont_eval_c 0)))
    have hL := hcont_L.continuousAt (x := 0) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hR := hcont_R.continuousAt (x := 0) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hev : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ((aδ δ).eval 1 - (1 - α) * (aδ δ).eval 0) * ((ddδ δ).eval 1 - (1 - α) * (ddδ δ).eval 0) ≤
        ((bδ δ).eval 1 - (1 - α) * (bδ δ).eval 0) * ((cδ δ).eval 1 - (1 - α) * (cδ δ).eval 0) := by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      exact hpos_delta δ hδ
    exact le_of_tendsto_of_tendsto hL hR hev
  have hwt_to_w (c : Counts n) (hcu : c u = a₀ ∨ c u = a₀ + 1) (hcv : c v = b₀ ∨ c v = b₀ + 1) :
      tensorCountLaw T' c * (1 - (1 - α) * (0 : ℝ) ^ (c r₀)) =
        tensorCountLaw T c * ∏ k : Fin n, w k (c k) := by
    rw [hT'_law c]
    have hpart : (Finset.univ : Finset (Fin n)) = {u, v, r₀} ∪ S := by ext k; simp [S]
    have hdisj : Disjoint ({u, v, r₀} : Finset (Fin n)) S := Finset.disjoint_sdiff
    have hwt_prod : ∏ k : Fin n, wt k (c k) =
        ∏ k ∈ S, factorMult d (αk k) (βk k) (c k) := by
      conv_lhs => rw [hpart, Finset.prod_union hdisj]
      rw [Finset.prod_insert (by simp [huv, hru.symm]),
          Finset.prod_insert (by simp [hrv.symm]), Finset.prod_singleton]
      have h1 : wt u (c u) = 1 := by simp [wt, hcu]
      have h2 : wt v (c v) = 1 := by simp [wt, huv.symm, hcv]
      have h3 : wt r₀ (c r₀) = 1 := by simp [wt, hru, hrv]
      rw [h1, h2, h3, one_mul, one_mul, one_mul]
      refine Finset.prod_congr rfl fun k hk => ?_
      simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hk
      simp [wt, hk.1, hk.2.1, hk.2.2]
    have hw_prod : ∏ k : Fin n, w k (c k) = (if c r₀ = 0 then α else 1) *
        ∏ k ∈ S, factorMult d (αk k) (βk k) (c k) := by
      conv_lhs => rw [hpart, Finset.prod_union hdisj]
      rw [Finset.prod_insert (by simp [huv, hru.symm]),
          Finset.prod_insert (by simp [hrv.symm]), Finset.prod_singleton]
      have h1 : w u (c u) = 1 := by simp [w]
      have h2 : w v (c v) = 1 := by simp [w]
      have h3 : w r₀ (c r₀) = if c r₀ = 0 then α else 1 := by simp [w, hru, hrv]
      rw [h1, h2, h3, one_mul, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hk
      simp [w, hk.1, hk.2.1, hk.2.2]
    rw [hwt_prod, hw_prod]
    by_cases hcr : c r₀ = 0
    · simp [hcr]; ring
    · simp [hcr, zero_pow hcr]
  have hM00 : (aδ 0).eval 1 - (1 - α) * (aδ 0).eval 0 = M a₀ b₀ := by
    simp only [aδ, basePoly, L_u, L_r, L_S, poly_eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_X, zero_mul, zero_add, add_zero, one_pow, mul_one, Finset.mul_sum,
      ← Finset.sum_sub_distrib, M]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hij : c u = a₀ ∧ c v = b₀
    · simp only [hij, Nat.sub_self, add_zero, pow_zero, mul_one, and_self, ↓reduceIte]
      rw [← hwt_to_w c (Or.inl hij.1) (Or.inl hij.2)]; ring
    · by_cases h0 : tensorCountLaw T' c = 0
      · simp [hij, h0]
      obtain ⟨hcu, hcv⟩ := hT'_supp c h0
      have hpos_uv : (c u - a₀) + (c v - b₀) ≠ 0 := by omega
      simp [hij, zero_pow hpos_uv]
  have hM10 : (bδ 0).eval 1 - (1 - α) * (bδ 0).eval 0 = M (a₀ + 1) b₀ := by
    simp only [bδ, basePoly, L_u, L_r, L_S, poly_eval_finset_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, M]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hcu1 : c u = a₀ + 1
    · by_cases hcv0 : c v = b₀
      · simp only [hcu1, hcv0, Nat.sub_self, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
          zero_mul, zero_add, add_zero, one_pow, pow_zero, mul_one, and_self]
        rw [← hwt_to_w c (Or.inr hcu1) (Or.inl hcv0)]; ring
      · by_cases h0 : tensorCountLaw T' c = 0
        · simp [hcu1, hcv0, h0]
        obtain ⟨_, hcv⟩ := hT'_supp c h0
        have hpos_v : c v - b₀ ≠ 0 := by omega
        simp [hcu1, hcv0, zero_pow hpos_v]
    · simp [hcu1]
  have hM01 : (cδ 0).eval 1 - (1 - α) * (cδ 0).eval 0 = M a₀ (b₀ + 1) := by
    simp only [cδ, basePoly, L_u, L_r, L_S, poly_eval_finset_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, M]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hcv1 : c v = b₀ + 1
    · by_cases hcu0 : c u = a₀
      · simp only [hcu0, hcv1, Nat.sub_self, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
          zero_mul, zero_add, add_zero, one_pow, pow_zero, mul_one, and_self]
        rw [← hwt_to_w c (Or.inl hcu0) (Or.inr hcv1)]; ring
      · by_cases h0 : tensorCountLaw T' c = 0
        · simp [hcu0, hcv1, h0]
        obtain ⟨hcu, _⟩ := hT'_supp c h0
        have hpos_u : c u - a₀ ≠ 0 := by omega
        simp [hcu0, hcv1, zero_pow hpos_u]
    · simp [hcv1]
  have hM11 : (ddδ 0).eval 1 - (1 - α) * (ddδ 0).eval 0 = M (a₀ + 1) (b₀ + 1) := by
    simp only [ddδ, basePoly, L_r, L_S, poly_eval_finset_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, M]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hij : c u = a₀ + 1 ∧ c v = b₀ + 1
    · simp only [hij, and_self, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
        zero_mul, zero_add, add_zero, one_pow, mul_one]
      rw [← hwt_to_w c (Or.inr hij.1) (Or.inr hij.2)]; ring
    · simp [hij]
  rw [hM00, hM10, hM01, hM11] at hlim
  exact hlim

/-! ## Part 2: Global All-Pairs `RR₂` via Telescoping & Simplex Perturbation -/

/-- On a triangular grid `{i + j ≤ d}` where `M` is strictly positive (and `0` outside),
adjacent `2 × 2` `RR₂` telescopes to **global all-pairs `RR₂`** for ALL `i₁ ≤ i₂`, `j₁ ≤ j₂`! -/
lemma rr2_global_of_adj_pos {d : ℕ} {M : ℕ → ℕ → ℝ}
    (hpos : ∀ i j, i + j ≤ d → 0 < M i j)
    (hzero : ∀ i j, d < i + j → M i j = 0)
    (hadj : ∀ i j, M i j * M (i + 1) (j + 1) ≤ M (i + 1) j * M i (j + 1))
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) :
    M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁ := by
  have hnn : ∀ i j, 0 ≤ M i j := fun i j => by
    by_cases h : i + j ≤ d
    · exact le_of_lt (hpos i j h)
    · rw [hzero i j (by omega)]
  by_cases htri : i₂ + j₂ ≤ d
  · -- First telescope horizontally (`j₁ → j₂`) for adjacent rows `(i, i+1)`!
    have hrow : ∀ (i j₁ j₂ : ℕ), j₁ ≤ j₂ → i + 1 + j₂ ≤ d →
        M i j₁ * M (i + 1) j₂ ≤ M i j₂ * M (i + 1) j₁ := by
      intro i j₁ j₂ hle hbd
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 : M i j₁ * M (i + 1) (j₁ + k) ≤ M i (j₁ + k) * M (i + 1) j₁ :=
          ih (by omega) (by omega)
        have h2 : M i (j₁ + k) * M (i + 1) (j₁ + k + 1) ≤
            M (i + 1) (j₁ + k) * M i (j₁ + k + 1) := hadj i (j₁ + k)
        have hmid_pos : 0 < M i (j₁ + k) * M (i + 1) (j₁ + k) :=
          mul_pos (hpos i (j₁ + k) (by omega)) (hpos (i + 1) (j₁ + k) (by omega))
        have hmul : (M i j₁ * M (i + 1) (j₁ + k)) * (M i (j₁ + k) * M (i + 1) (j₁ + k + 1)) ≤
            (M i (j₁ + k) * M (i + 1) j₁) * (M (i + 1) (j₁ + k) * M i (j₁ + k + 1)) :=
          mul_le_mul h1 h2 (mul_nonneg (hnn _ _) (hnn _ _)) (mul_nonneg (hnn _ _) (hnn _ _))
        have hcancel : (M i (j₁ + k) * M (i + 1) (j₁ + k)) * (M i j₁ * M (i + 1) (j₁ + k + 1)) ≤
            (M i (j₁ + k) * M (i + 1) (j₁ + k)) * (M i (j₁ + k + 1) * M (i + 1) j₁) := by
          linarith
        exact le_of_mul_le_mul_left hcancel hmid_pos
    -- Now telescope vertically (`i₁ → i₂`)!
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
    induction m with
    | zero => simp [mul_comm]
    | succ m ih =>
      have h1 : M i₁ j₁ * M (i₁ + m) j₂ ≤ M i₁ j₂ * M (i₁ + m) j₁ :=
        ih (by omega) (by omega)
      have h2 : M (i₁ + m) j₁ * M (i₁ + m + 1) j₂ ≤ M (i₁ + m) j₂ * M (i₁ + m + 1) j₁ :=
        hrow (i₁ + m) j₁ j₂ hj (by omega)
      have hmid_pos : 0 < M (i₁ + m) j₁ * M (i₁ + m) j₂ :=
        mul_pos (hpos (i₁ + m) j₁ (by omega)) (hpos (i₁ + m) j₂ (by omega))
      have hmul : (M i₁ j₁ * M (i₁ + m) j₂) * (M (i₁ + m) j₁ * M (i₁ + m + 1) j₂) ≤
          (M i₁ j₂ * M (i₁ + m) j₁) * (M (i₁ + m) j₂ * M (i₁ + m + 1) j₁) :=
        mul_le_mul h1 h2 (mul_nonneg (hnn _ _) (hnn _ _)) (mul_nonneg (hnn _ _) (hnn _ _))
      have hcancel : (M (i₁ + m) j₁ * M (i₁ + m) j₂) * (M i₁ j₁ * M (i₁ + m + 1) j₂) ≤
          (M (i₁ + m) j₁ * M (i₁ + m) j₂) * (M i₁ j₂ * M (i₁ + m + 1) j₁) := by
        linarith
      exact le_of_mul_le_mul_left hcancel hmid_pos
  · rw [hzero i₂ j₂ (by omega), mul_zero]
    exact mul_nonneg (hnn i₁ j₂) (hnn i₂ j₁)

/-- **MAIN FRONTIER THEOREM (Part 2) — Global All-Pairs `RR₂` for All Homogeneous Strongly
Rayleigh / Real-Stable Tensors under a Non-Pólya–Schur Lower Cutoff + Arbitrary Pólya–Schur Tilts**:
For ANY homogeneous `RealStable` tensor `T : SymTensor d n` with nonnegative entries,
ANY distinct blocks `u, v, r₀ : Fin n`, ANY nonnegative Pólya–Schur tilts `(αk, βk)` on all
background blocks `k ∉ {u, v, r₀}`, ANY lower-cutoff weight `0 ≤ α ≤ 1` on `B_{r₀} = 0`
(including `α = 0`, i.e., conditioning on `B_{r₀} ≥ 1`), and ALL pairs `i₁ ≤ i₂`, `j₁ ≤ j₂`:
`M(i₁, j₁) * M(i₂, j₂) ≤ M(i₁, j₂) * M(i₂, j₁)`. -/
theorem stronglyRayleigh_lower_cutoff_global_rr2 {d n : ℕ}
    (T : SymTensor d n) (hRS : RealStable T) (hnn : ∀ a, 0 ≤ T.coeff a)
    (u v r₀ : Fin n) (huv : u ≠ v) (hru : r₀ ≠ u) (hrv : r₀ ≠ v)
    (αk βk : Fin n → Fin d → ℝ) (hαk : ∀ k i, 0 ≤ αk k i) (hβk : ∀ k i, 0 ≤ βk k i)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) :
    let w : Fin n → ℕ → ℝ := fun k m =>
      if k = u ∨ k = v then 1
      else if k = r₀ then (if m = 0 then α else 1)
      else factorMult d (αk k) (βk k) m
    let M (i j : ℕ) : ℝ := ∑ c ∈ validCounts d n,
      if c u = i ∧ c v = j then tensorCountLaw T c * ∏ k : Fin n, w k (c k) else 0
    M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁ := by
  intro w M
  -- Trivial case: `T` is identically zero.
  by_cases hTzero : ∀ a, T.coeff a = 0
  · have hM0 (i j : ℕ) : M i j = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      split_ifs
      · have hlaw0 : tensorCountLaw T c = 0 :=
          Finset.sum_eq_zero fun a _ => by split_ifs; exact hTzero a; rfl
        rw [hlaw0, zero_mul]
      · rfl
    rw [hM0 i₁ j₁, hM0 i₂ j₂, hM0 i₁ j₂, hM0 i₂ j₁]
  push Not at hTzero
  obtain ⟨a₀, ha₀_ne⟩ := hTzero
  have ha₀_pos : 0 < T.coeff a₀ := lt_of_le_of_ne (hnn a₀) (Ne.symm ha₀_ne)
  -- For `ε ∈ (0, 1]`, perturb `T → simplexPerturb ε T`, `αk, βk → αk + ε, βk + ε`, and `α → max α ε`
  -- (or even simpler: `α_ε = (1 - ε) * α + ε`, which lies in `(0, 1]` for `ε ∈ (0, 1]` and `→ α` as `ε → 0⁺`!)
  let αε (ε : ℝ) : ℝ := (1 - ε) * α + ε
  let wε (ε : ℝ) : Fin n → ℕ → ℝ := fun k m =>
    if k = u ∨ k = v then 1
    else if k = r₀ then (if m = 0 then αε ε else 1)
    else factorMult d (fun i => αk k i + ε) (fun i => βk k i + ε) m
  let Mε (ε : ℝ) (i j : ℕ) : ℝ := ∑ c ∈ validCounts d n,
    if c u = i ∧ c v = j
    then tensorCountLaw (simplexPerturb ε T) c * ∏ k : Fin n, wε ε k (c k) else 0
  -- For every `ε ∈ (0, 1)`, `Mε ε` is strictly positive on `{i + j ≤ d}` and satisfies adjacent `RR₂`,
  -- hence global `RR₂`!
  have hpos_eps (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
      Mε ε i₁ j₁ * Mε ε i₂ j₂ ≤ Mε ε i₁ j₂ * Mε ε i₂ j₁ := by
    have hαε_pos : 0 < αε ε := by dsimp only [αε]; nlinarith
    have hαε_le1 : αε ε ≤ 1 := by dsimp only [αε]; nlinarith
    have hTε_pos : ∀ a, 0 < (simplexPerturb ε T).coeff a :=
      simplexPerturb_coeff_pos hε0 hnn ⟨a₀, ha₀_pos⟩
    have hTε_RS : RealStable (simplexPerturb ε T) :=
      realStable_simplexPerturb (le_of_lt hε0) hRS
    have hadj : ∀ i j, Mε ε i j * Mε ε (i + 1) (j + 1) ≤ Mε ε (i + 1) j * Mε ε i (j + 1) :=
      fun i j => stronglyRayleigh_lower_cutoff_tilted_adj_rr2 (simplexPerturb ε T) hTε_RS
        (fun a => le_of_lt (hTε_pos a)) u v r₀ huv hru hrv
        (fun k r => αk k r + ε) (fun k r => βk k r + ε)
        (fun k r => by linarith [hαk k r]) (fun k r => by linarith [hβk k r]) hαε_le1 i j
    have hMε_pos : ∀ i j, i + j ≤ d → 0 < Mε ε i j := by
      intro i j hij
      -- Construct an explicit `a : Fin d → Fin n` with `occupancy a u = i`, `occupancy a v = j`,
      -- `occupancy a r₀ = d - i - j`!
      let a_wit : Fin d → Fin n := fun r =>
        if r.val < i then u else if r.val < i + j then v else r₀
      let c_wit : Counts n := occupancy a_wit
      have hc_mem : c_wit ∈ validCounts d n := occupancy_mem_validCounts a_wit
      have hcu : c_wit u = i := by
        have hfilt : (Finset.univ.filter fun r : Fin d => a_wit r = u) =
            Finset.univ.filter fun r : Fin d => r.val < i := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, a_wit]
          split_ifs with h1 h2
          · simp [h1]
          · simp [huv.symm, h1]
          · simp [hru, h1]
        change (Finset.univ.filter fun r : Fin d => a_wit r = u).card = i
        rw [hfilt]
        have hbij : (Finset.univ.filter fun r : Fin d => r.val < i).card = (Finset.range i).card :=
          Finset.card_bij (fun r _ => r.val)
            (fun r hr => Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
            (fun r₁ _ r₂ _ h => Fin.ext h)
            (fun m hm => ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) (by omega)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      have hcv : c_wit v = j := by
        have hfilt : (Finset.univ.filter fun r : Fin d => a_wit r = v) =
            Finset.univ.filter fun r : Fin d => i ≤ r.val ∧ r.val < i + j := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, a_wit]
          split_ifs with h1 h2
          · simp [huv]; omega
          · simp [h2]; omega
          · simp [hrv]; omega
        change (Finset.univ.filter fun r : Fin d => a_wit r = v).card = j
        rw [hfilt]
        have hbij : (Finset.univ.filter fun r : Fin d => i ≤ r.val ∧ r.val < i + j).card =
            (Finset.range j).card :=
          Finset.card_bij (fun r _ => r.val - i)
            (fun r hr => by have := (Finset.mem_filter.mp hr).2; exact Finset.mem_range.mpr (by omega))
            (fun r₁ hr₁ r₂ hr₂ h => by
              have h1 := (Finset.mem_filter.mp hr₁).2
              have h2 := (Finset.mem_filter.mp hr₂).2
              exact Fin.ext (by omega))
            (fun m hm => ⟨⟨i + m, by have := Finset.mem_range.mp hm; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := Finset.mem_range.mp hm; omega⟩,
              by simp⟩)
        rw [hbij, Finset.card_range]
      have hwε_pos (c : Counts n) (hc : c ∈ validCounts d n) : 0 < ∏ k : Fin n, wε ε k (c k) := by
        refine Finset.prod_pos fun k _ => ?_
        have hck_le : c k ≤ d := by
          have hsum : ∑ j : Fin n, c j = d := (Finset.mem_filter.mp hc).2
          rw [← hsum]
          exact Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        dsimp only [wε]
        split_ifs
        · exact zero_lt_one
        · exact hαε_pos
        · exact zero_lt_one
        · exact factorMult_pos d (fun r => αk k r + ε) (fun r => βk k r + ε)
            (fun r => by linarith [hαk k r]) (fun r => by linarith [hβk k r]) (c k) hck_le
      refine Finset.sum_pos' (fun c hc => ?_) ⟨c_wit, hc_mem, ?_⟩
      · split_ifs
        · exact mul_nonneg (Finset.sum_nonneg fun a _ => by split_ifs; exact le_of_lt (hTε_pos a); exact le_rfl)
            (le_of_lt (hwε_pos c hc))
        · exact le_rfl
      · simp only [hcu, hcv, and_self, ↓reduceIte]
        have hlaw_pos : 0 < tensorCountLaw (simplexPerturb ε T) c_wit :=
          Finset.sum_pos' (fun a _ => by split_ifs; exact le_of_lt (hTε_pos a); exact le_rfl)
            ⟨a_wit, Finset.mem_univ a_wit, by simp [c_wit, hTε_pos a_wit]⟩
        exact mul_pos hlaw_pos (hwε_pos c_wit hc_mem)
    have hMε_zero : ∀ i j, d < i + j → Mε ε i j = 0 := by
      intro i j hij
      refine Finset.sum_eq_zero fun c hc => ?_
      split_ifs with h
      · exfalso
        have hsum : ∑ k : Fin n, c k = d := (Finset.mem_filter.mp hc).2
        have h2 : c u + c v ≤ ∑ k : Fin n, c k := by
          calc c u + c v = ∑ k ∈ ({u, v} : Finset (Fin n)), c k := by rw [Finset.sum_pair huv]
            _ ≤ ∑ k : Fin n, c k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ => Nat.zero_le _)
        omega
      · rfl
    exact rr2_global_of_adj_pos hMε_pos hMε_zero hadj hi hj
  -- Pass `ε → 0⁺` by continuity!
  have hcont_M (i j : ℕ) : Continuous (fun ε : ℝ => Mε ε i j) := by
    have hcs : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ),
        (∀ x ∈ s, Continuous (f x)) → Continuous (fun ε => ∑ x ∈ s, f x ε) := by
      intro ι s f hf
      classical
      induction s using Finset.induction with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert x s hx ih =>
        have heq : (fun ε => ∑ y ∈ insert x s, f y ε) = fun ε => f x ε + ∑ y ∈ s, f y ε := by
          funext ε; exact Finset.sum_insert hx
        rw [heq]
        exact (hf x (Finset.mem_insert_self x s)).add (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))
    have hcp : ∀ (s : Finset (Fin n)) (f : Fin n → ℝ → ℝ),
        (∀ k ∈ s, Continuous (f k)) → Continuous (fun ε => ∏ k ∈ s, f k ε) := by
      intro s f hf
      classical
      induction s using Finset.induction with
      | empty => simp only [Finset.prod_empty]; exact continuous_const
      | insert k s hk ih =>
        have heq : (fun ε => ∏ y ∈ insert k s, f y ε) = fun ε => f k ε * ∏ y ∈ s, f y ε := by
          funext ε; exact Finset.prod_insert hk
        rw [heq]
        exact (hf k (Finset.mem_insert_self k s)).mul (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))
    refine hcs (validCounts d n) _ fun c _ => ?_
    by_cases hij : c u = i ∧ c v = j
    · simp only [hij, and_self, ↓reduceIte]
      have hlaw_cont : Continuous (fun ε : ℝ => tensorCountLaw (simplexPerturb ε T) c) := by
        unfold tensorCountLaw
        refine hcs Finset.univ _ fun a _ => ?_
        by_cases hocc : occupancy a = c
        · simp only [hocc, ↓reduceIte]; exact continuous_simplexPerturb_coeff T a
        · simp only [hocc, ↓reduceIte]; exact continuous_const
      have hprod_cont : Continuous (fun ε : ℝ => ∏ k : Fin n, wε ε k (c k)) := by
        refine hcp Finset.univ _ fun k _ => ?_
        dsimp only [wε, αε]
        split_ifs
        · exact continuous_const
        · fun_prop
        · exact continuous_const
        · exact continuous_factorMult d (αk k) (βk k) (c k)
      exact hlaw_cont.mul hprod_cont
    · simp only [hij, ↓reduceIte]; exact continuous_const
  have hM0 (i j : ℕ) : Mε 0 i j = M i j := by
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · congr 1
      · rw [simplexPerturb_zero]
      · refine Finset.prod_congr rfl fun k _ => ?_
        simp [wε, w, αε]
    · rfl
  have hL : Filter.Tendsto (fun ε : ℝ => Mε ε i₁ j₁ * Mε ε i₂ j₂)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (M i₁ j₁ * M i₂ j₂)) := by
    have h := (((hcont_M i₁ j₁).continuousAt (x := 0) |>.tendsto).mul
      ((hcont_M i₂ j₂).continuousAt (x := 0) |>.tendsto)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [hM0] using h
  have hR : Filter.Tendsto (fun ε : ℝ => Mε ε i₁ j₂ * Mε ε i₂ j₁)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (M i₁ j₂ * M i₂ j₁)) := by
    have h := (((hcont_M i₁ j₂).continuousAt (x := 0) |>.tendsto).mul
      ((hcont_M i₂ j₁).continuousAt (x := 0) |>.tendsto)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [hM0] using h
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      Mε ε i₁ j₁ * Mε ε i₂ j₂ ≤ Mε ε i₁ j₂ * Mε ε i₂ j₁ := by
    have hlt1 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε < 1 :=
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (Set.mem_Iio.mpr zero_lt_one))
    filter_upwards [self_mem_nhdsWithin, hlt1] with ε (hε0 : 0 < ε) hε1
    exact hpos_eps ε hε0 hε1
  exact le_of_tendsto_of_tendsto hL hR hev

/-! ## Part 3: Full Block-Count Conditional Negative Association & First-Order Stochastic Dominance -/

/-- **General `RR₂` Implies Negative Covariance for All Monotone Functions**:
If `M : ℕ → ℕ → ℝ` satisfies global `RR₂` on `{0, ..., d}²`, then for ANY two nondecreasing
functions `f, g : ℕ → ℝ`:
`(∑ i, ∑ j, M i j) * (∑ i, ∑ j, M i j * f i * g j) ≤ (∑ i, ∑ j, M i j * f i) * (∑ i, ∑ j, M i j * g j)`. -/
theorem rr2_implies_neg_cov (d : ℕ) (M : ℕ → ℕ → ℝ)
    (hrr2 : ∀ i₁ i₂ j₁ j₂, i₁ ≤ i₂ → j₁ ≤ j₂ → M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁)
    (f g : ℕ → ℝ) (hf : Monotone f) (hg : Monotone g) :
    (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), M i j) *
      (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), M i j * f i * g j) ≤
    (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), M i j * f i) *
      (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), M i j * g j) := by
  let R := Finset.range (d + 1)
  let S1 : ℝ := ∑ i₁ ∈ R, ∑ i₂ ∈ R, ∑ j₁ ∈ R, ∑ j₂ ∈ R,
    M i₁ j₁ * M i₂ j₂ * (f i₁ - f i₂) * (g j₁ - g j₂)
  let S2 : ℝ := ∑ i₁ ∈ R, ∑ i₂ ∈ R, ∑ j₁ ∈ R, ∑ j₂ ∈ R,
    M i₁ j₂ * M i₂ j₁ * (f i₁ - f i₂) * (g j₂ - g j₁)
  have hS1_eq : S1 = 2 * ((∑ i ∈ R, ∑ j ∈ R, M i j) * (∑ i ∈ R, ∑ j ∈ R, M i j * f i * g j) -
      (∑ i ∈ R, ∑ j ∈ R, M i j * f i) * (∑ i ∈ R, ∑ j ∈ R, M i j * g j)) := by
    have h1 : (∑ i ∈ R, ∑ j ∈ R, M i j) * (∑ i ∈ R, ∑ j ∈ R, M i j * f i * g j) =
        ∑ i₁ ∈ R, ∑ i₂ ∈ R, ∑ j₁ ∈ R, ∑ j₂ ∈ R, M i₁ j₁ * M i₂ j₂ * f i₂ * g j₂ := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i₁ _ => by rw [Finset.sum_comm]]
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
        Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring
    have h2 : (∑ i ∈ R, ∑ j ∈ R, M i j) * (∑ i ∈ R, ∑ j ∈ R, M i j * f i * g j) =
        ∑ i₁ ∈ R, ∑ i₂ ∈ R, ∑ j₁ ∈ R, ∑ j₂ ∈ R, M i₁ j₁ * M i₂ j₂ * f i₁ * g j₁ := by
      rw [mul_comm]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i₁ _ => by rw [Finset.sum_comm]]
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
        Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring
    have h3 : (∑ i ∈ R, ∑ j ∈ R, M i j * f i) * (∑ i ∈ R, ∑ j ∈ R, M i j * g j) =
        ∑ i₁ ∈ R, ∑ i₂ ∈ R, ∑ j₁ ∈ R, ∑ j₂ ∈ R, M i₁ j₁ * M i₂ j₂ * f i₁ * g j₂ := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i₁ _ => by rw [Finset.sum_comm]]
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
        Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring
    have h4 : (∑ i ∈ R, ∑ j ∈ R, M i j * f i) * (∑ i ∈ R, ∑ j ∈ R, M i j * g j) =
        ∑ i₁ ∈ R, ∑ i₂ ∈ R, ∑ j₁ ∈ R, ∑ j₂ ∈ R, M i₁ j₁ * M i₂ j₂ * f i₂ * g j₁ := by
      rw [mul_comm]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i₁ _ => by rw [Finset.sum_comm]]
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
        Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring
    have hcomb : 2 * ((∑ i ∈ R, ∑ j ∈ R, M i j) * (∑ i ∈ R, ∑ j ∈ R, M i j * f i * g j) -
        (∑ i ∈ R, ∑ j ∈ R, M i j * f i) * (∑ i ∈ R, ∑ j ∈ R, M i j * g j)) =
        ((∑ i ∈ R, ∑ j ∈ R, M i j) * (∑ i ∈ R, ∑ j ∈ R, M i j * f i * g j) +
         (∑ i ∈ R, ∑ j ∈ R, M i j) * (∑ i ∈ R, ∑ j ∈ R, M i j * f i * g j)) -
        ((∑ i ∈ R, ∑ j ∈ R, M i j * f i) * (∑ i ∈ R, ∑ j ∈ R, M i j * g j) +
         (∑ i ∈ R, ∑ j ∈ R, M i j * f i) * (∑ i ∈ R, ∑ j ∈ R, M i j * g j)) := by ring
    have hA := congrArg₂ (· + ·) h2 h1
    have hB := congrArg₂ (· + ·) h3 h4
    rw [hcomb, hA, hB]
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
      Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring
  have hS2_eq : S2 = S1 := by
    dsimp only [S1, S2]
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => Finset.sum_comm
  have hsum_nonpos : S1 + S2 ≤ 0 := by
    dsimp only [S1, S2]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun i₁ _ => Finset.sum_nonpos fun i₂ _ =>
      Finset.sum_nonpos fun j₁ _ => Finset.sum_nonpos fun j₂ _ => ?_
    have hfac : M i₁ j₁ * M i₂ j₂ * (f i₁ - f i₂) * (g j₁ - g j₂) +
        M i₁ j₂ * M i₂ j₁ * (f i₁ - f i₂) * (g j₂ - g j₁) =
        (M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁) * ((f i₁ - f i₂) * (g j₁ - g j₂)) := by ring
    rw [hfac]
    rcases le_total i₁ i₂ with hi | hi <;> rcases le_total j₁ j₂ with hj | hj
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hrr2 i₁ i₂ j₁ j₂ hi hj])
        (mul_nonneg_of_nonpos_of_nonpos (by linarith [hf hi]) (by linarith [hg hj]))
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hrr2 i₁ i₂ j₂ j₁ hi hj])
        (mul_nonpos_of_nonpos_of_nonneg (by linarith [hf hi]) (by linarith [hg hj]))
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hrr2 i₂ i₁ j₁ j₂ hi hj])
        (mul_nonpos_of_nonneg_of_nonpos (by linarith [hf hi]) (by linarith [hg hj]))
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hrr2 i₂ i₁ j₂ j₁ hi hj])
        (mul_nonneg (by linarith [hf hi]) (by linarith [hg hj]))
  linarith

/-- **General `RR₂` Implies First-Order Stochastic Dominance (Monotone Likelihood Ratio)**:
If `M : ℕ → ℕ → ℝ` satisfies global `RR₂` on `{0, ..., d}²`, then for ANY `i₁ ≤ i₂` and ANY
nondecreasing `g : ℕ → ℝ`:
`(∑ j, M i₁ j) * (∑ j, M i₂ j * g j) ≤ (∑ j, M i₂ j) * (∑ j, M i₁ j * g j)`,
i.e., `E[g(Y) | X = i₂] ≤ E[g(Y) | X = i₁]`. -/
theorem rr2_implies_stoch_dom (d : ℕ) (M : ℕ → ℕ → ℝ)
    (hrr2 : ∀ i₁ i₂ j₁ j₂, i₁ ≤ i₂ → j₁ ≤ j₂ → M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁)
    {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) (g : ℕ → ℝ) (hg : Monotone g) :
    (∑ j ∈ Finset.range (d + 1), M i₁ j) * (∑ j ∈ Finset.range (d + 1), M i₂ j * g j) ≤
    (∑ j ∈ Finset.range (d + 1), M i₂ j) * (∑ j ∈ Finset.range (d + 1), M i₁ j * g j) := by
  let R := Finset.range (d + 1)
  let S1 : ℝ := ∑ j₁ ∈ R, ∑ j₂ ∈ R, M i₁ j₁ * M i₂ j₂ * (g j₂ - g j₁)
  let S2 : ℝ := ∑ j₁ ∈ R, ∑ j₂ ∈ R, M i₁ j₂ * M i₂ j₁ * (g j₁ - g j₂)
  have hS1_eq : S1 = (∑ j ∈ R, M i₁ j) * (∑ j ∈ R, M i₂ j * g j) -
      (∑ j ∈ R, M i₂ j) * (∑ j ∈ R, M i₁ j * g j) := by
    have h1 : (∑ j ∈ R, M i₁ j) * (∑ j ∈ R, M i₂ j * g j) =
        ∑ j₁ ∈ R, ∑ j₂ ∈ R, M i₁ j₁ * M i₂ j₂ * g j₂ := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring
    have h2 : (∑ j ∈ R, M i₂ j) * (∑ j ∈ R, M i₁ j * g j) =
        ∑ j₁ ∈ R, ∑ j₂ ∈ R, M i₁ j₁ * M i₂ j₂ * g j₁ := by
      rw [mul_comm]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring
    rw [h1, h2]
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring
  have hS2_eq : S2 = S1 := by
    dsimp only [S1, S2]; rw [Finset.sum_comm]
  have hsum_nonpos : S1 + S2 ≤ 0 := by
    dsimp only [S1, S2]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun j₁ _ => Finset.sum_nonpos fun j₂ _ => ?_
    have hfac : M i₁ j₁ * M i₂ j₂ * (g j₂ - g j₁) + M i₁ j₂ * M i₂ j₁ * (g j₁ - g j₂) =
        (M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁) * (g j₂ - g j₁) := by ring
    rw [hfac]
    rcases le_total j₁ j₂ with hj | hj
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hrr2 i₁ i₂ j₁ j₂ hi hj]) (by linarith [hg hj])
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hrr2 i₁ i₂ j₂ j₁ hi hj]) (by linarith [hg hj])
  linarith

/-- **Global All-Pairs Block-Count `RR₂` for Homogeneous Strongly Rayleigh Measures**:
For ANY homogeneous Strongly Rayleigh measure `μ` on `Finset (Fin N)` of size `d`,
ANY pairwise disjoint blocks `U, V, R, S : Finset (Fin N)`, ANY `0 ≤ α ≤ 1`,
and ALL `i₁ ≤ i₂`, `j₁ ≤ j₂`, the conditioned block-count marginals
`M(i, j) = ∑_{|T|=d, |T∩U|=i, |T∩V|=j} μ(T) * w_S(T)` satisfy `M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁`. -/
theorem stronglyRayleigh_lower_cutoff_block_rr2 {N d : ℕ} (μ : Finset (Fin N) → ℝ)
    (hSR : IsHomogeneousSR d μ)
    (U V R S : Finset (Fin N))
    (hUV : Disjoint U V) (hUR : Disjoint U R) (hUS : Disjoint U S)
    (hVR : Disjoint V R) (hVS : Disjoint V S) (hRS : Disjoint R S)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) :
    let wS : Finset (Fin N) → ℝ := fun T =>
      if T ⊆ U ∪ V ∪ R ∪ S then (if Disjoint T R then α else 1) else 0
    let M (i j : ℕ) : ℝ := ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      if (T ∩ U).card = i ∧ (T ∩ V).card = j then μ T * wS T else 0
    M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁ := by
  intro wS M
  let blk : Fin N → Fin 5 := fun x =>
    if x ∈ U then 0 else if x ∈ V then 1 else if x ∈ R then 2 else if x ∈ S then 3 else 4
  let T_blk : SymTensor d 5 := {
    coeff := fun a =>
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
        ∑ σ : Fin d ↪ Fin N,
          if Finset.univ.image σ = T ∧ (fun r => blk (σ r)) = a then μ T else 0
    symm := by
      intro a σp
      refine Finset.sum_congr rfl fun T _ => ?_
      let eqv : (Fin d ↪ Fin N) ≃ (Fin d ↪ Fin N) := {
        toFun := fun τ => σp.symm.toEmbedding.trans τ
        invFun := fun τ => σp.toEmbedding.trans τ
        left_inv := fun τ => Function.Embedding.ext fun r => by simp
        right_inv := fun τ => Function.Embedding.ext fun r => by simp
      }
      refine Fintype.sum_equiv eqv _ _ fun τ => ?_
      have himg : Finset.univ.image (eqv τ) = Finset.univ.image τ := by
        ext x; simp only [eqv, Equiv.coe_fn_mk, Finset.mem_image, Finset.mem_univ, true_and,
          Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
        exact ⟨fun ⟨r, hr⟩ => ⟨σp.symm r, hr⟩, fun ⟨r, hr⟩ => ⟨σp r, by simpa using hr⟩⟩
      have hfun : (fun r => blk ((eqv τ) r)) = a ↔ (fun r => blk (τ r)) = a ∘ σp := by
        simp only [eqv, Equiv.coe_fn_mk, Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
        constructor
        · intro h; funext r; have := congrFun h (σp r); simpa using this
        · intro h; funext r; have := congrFun h (σp.symm r); simpa using this
      simp only [himg, hfun]
  }
  have heval_blk (z : Fin 5 → ℂ) :
      evalC T_blk z = (Nat.factorial d : ℂ) * srPoly d μ (fun x => z (blk x)) := by
    unfold evalC T_blk srPoly
    simp only [Complex.ofReal_sum]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hT_card : T.card = d := (Finset.mem_powersetCard.mp hT).2
    rw [Finset.sum_comm]
    have hinner :
        (∑ σ : Fin d ↪ Fin N, ∑ a : Fin d → Fin 5,
          ((if Finset.univ.image σ = T ∧ (fun r => blk (σ r)) = a then μ T else 0 : ℝ) : ℂ) *
            ∏ r : Fin d, z (a r)) =
        ∑ σ : Fin d ↪ Fin N,
          if Finset.univ.image σ = T then (μ T : ℂ) * ∏ x ∈ T, z (blk x) else 0 := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_eq_single (fun r => blk (σ r))]
      · by_cases himg : Finset.univ.image σ = T
        · simp only [himg, and_self, ↓reduceIte]
          congr 1
          rw [← himg, Finset.prod_image (fun r₁ _ r₂ _ h => σ.injective h)]
        · simp [himg]
      · intro a _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hinner, ← Finset.sum_filter, Finset.sum_const, card_emb_image_eq_factorial hT_card, nsmul_eq_mul]
  have hT_blk_RS : RealStable T_blk := fun z hz => by
    rw [heval_blk z]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
      (hSR.2 (fun x => z (blk x)) (fun x => hz (blk x)))
  have hT_blk_nn : ∀ a, 0 ≤ T_blk.coeff a := fun a => by
    dsimp only [T_blk]
    exact Finset.sum_nonneg fun T hT => Finset.sum_nonneg fun σ _ => by
      split_ifs; exact hSR.1 T hT; exact le_rfl
  obtain ⟨α4, β4, hα4, hβ4, hfm4⟩ := factorMult_exact_pin (d := d) (c := 0) (Nat.zero_le d)
  let αk : Fin 5 → Fin d → ℝ := fun k => if k = 3 then (fun _ => 1) else α4
  let βk : Fin 5 → Fin d → ℝ := fun k => if k = 3 then (fun _ => 1) else β4
  have hαk : ∀ k i, 0 ≤ αk k i := fun k i => by dsimp only [αk]; split_ifs; exact zero_le_one; exact hα4 i
  have hβk : ∀ k i, 0 ≤ βk k i := fun k i => by dsimp only [βk]; split_ifs; exact zero_le_one; exact hβ4 i
  have hfm3 (m : ℕ) (hm : m ≤ d) : factorMult d (αk 3) (βk 3) m = 1 := by
    have hfp : ∀ j : ℕ, factorPoly j (fun _ => (1 : ℝ)) (fun _ => 1) = (1 + Polynomial.X) ^ j := by
      intro j
      induction j with
      | zero => simp [factorPoly]
      | succ j ih => rw [factorPoly_succ, ih, pow_succ, mul_comm]; simp
    simp only [αk, βk, ↓reduceIte, factorMult, hfp d]
    rw [add_comm, Polynomial.coeff_X_add_one_pow]
    exact div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne')
  have hfm4' (m : ℕ) (hm : m ≤ d) : factorMult d (αk 4) (βk 4) m = if m = 0 then 1 else 0 := by
    have h43 : (4 : Fin 5) ≠ 3 := by decide
    simp only [αk, βk, h43, ↓reduceIte, hfm4 m hm, Nat.choose_zero_right, Nat.cast_one, div_one]
  have hrr2_blk := stronglyRayleigh_lower_cutoff_global_rr2 T_blk hT_blk_RS hT_blk_nn
    (0 : Fin 5) 1 2 (by decide) (by decide) (by decide) αk βk hαk hβk hα0 hα1 hi hj
  dsimp only at hrr2_blk
  let w5 : Fin 5 → ℕ → ℝ := fun k m =>
    if k = 0 ∨ k = 1 then 1
    else if k = 2 then (if m = 0 then α else 1)
    else factorMult d (αk k) (βk k) m
  have hM_eq (i j : ℕ) :
      (∑ c ∈ validCounts d 5, if c 0 = i ∧ c 1 = j then tensorCountLaw T_blk c * ∏ k : Fin 5, w5 k (c k) else 0) =
      (Nat.factorial d : ℝ) * M i j := by
    have hstep1 :
        (∑ c ∈ validCounts d 5, if c 0 = i ∧ c 1 = j then tensorCountLaw T_blk c * ∏ k : Fin 5, w5 k (c k) else 0) =
        ∑ a : Fin d → Fin 5,
          if occupancy a 0 = i ∧ occupancy a 1 = j then T_blk.coeff a * ∏ k : Fin 5, w5 k (occupancy a k) else 0 := by
      unfold tensorCountLaw
      have hpush : ∀ c : Counts 5,
          (if c 0 = i ∧ c 1 = j then
            (∑ a : Fin d → Fin 5, if occupancy a = c then T_blk.coeff a else 0) * ∏ k : Fin 5, w5 k (c k)
          else 0) =
          ∑ a : Fin d → Fin 5,
            if occupancy a = c ∧ c 0 = i ∧ c 1 = j then T_blk.coeff a * ∏ k : Fin 5, w5 k (c k) else 0 := by
        intro c
        by_cases hij : c 0 = i ∧ c 1 = j
        · simp only [hij, and_true, ↓reduceIte, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
        · simp [hij]
      simp_rw [hpush]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (occupancy a)]
      · simp
      · intro c _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (occupancy_mem_validCounts a) h
    rw [hstep1]
    simp only [T_blk]
    have hpush2 : ∀ a : Fin d → Fin 5,
        (if occupancy a 0 = i ∧ occupancy a 1 = j then
          (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
            ∑ σ : Fin d ↪ Fin N,
              if Finset.univ.image σ = T ∧ (fun r => blk (σ r)) = a then μ T else 0) *
            ∏ k : Fin 5, w5 k (occupancy a k)
        else 0) =
        ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
          ∑ σ : Fin d ↪ Fin N,
            if Finset.univ.image σ = T ∧ (fun r => blk (σ r)) = a ∧
               occupancy a 0 = i ∧ occupancy a 1 = j
            then μ T * ∏ k : Fin 5, w5 k (occupancy a k) else 0 := by
      intro a
      by_cases hij : occupancy a 0 = i ∧ occupancy a 1 = j
      · simp only [hij, and_true, ↓reduceIte, Finset.sum_mul]
        refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp
      · simp [hij]
    simp_rw [hpush2]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hT_card : T.card = d := (Finset.mem_powersetCard.mp hT).2
    rw [Finset.sum_comm]
    have hinner :
        (∑ σ : Fin d ↪ Fin N, ∑ a : Fin d → Fin 5,
          if Finset.univ.image σ = T ∧ (fun r => blk (σ r)) = a ∧
             occupancy a 0 = i ∧ occupancy a 1 = j
          then μ T * ∏ k : Fin 5, w5 k (occupancy a k) else 0) =
        ∑ σ : Fin d ↪ Fin N,
          if Finset.univ.image σ = T ∧ (T ∩ U).card = i ∧ (T ∩ V).card = j
          then μ T * wS T else 0 := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_eq_single (fun r => blk (σ r))]
      · by_cases himg : Finset.univ.image σ = T
        · have hocc_k (k : Fin 5) :
              occupancy (fun r => blk (σ r)) k = (T.filter (fun x => blk x = k)).card := by
            unfold occupancy; rw [← himg]
            refine Finset.card_bij (fun r _ => σ r)
              (fun r hr => Finset.mem_filter.mpr
                ⟨Finset.mem_image_of_mem _ (Finset.mem_univ r), (Finset.mem_filter.mp hr).2⟩)
              (fun r₁ _ r₂ _ h => σ.injective h)
              (fun x hx => by
                obtain ⟨hxm, hxk⟩ := Finset.mem_filter.mp hx
                obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hxm
                exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hxk⟩, rfl⟩)
          have hocc0 : occupancy (fun r => blk (σ r)) 0 = (T ∩ U).card := by
            rw [hocc_k 0]; congr 1; ext x
            simp only [Finset.mem_filter, Finset.mem_inter]
            refine and_congr_right fun _ => ⟨fun h => ?_, fun h => by simp [blk, h]⟩
            by_contra hnU; simp only [blk, hnU, ↓reduceIte] at h; split_ifs at h <;> simp at h
          have hocc1 : occupancy (fun r => blk (σ r)) 1 = (T ∩ V).card := by
            rw [hocc_k 1]; congr 1; ext x
            simp only [Finset.mem_filter, Finset.mem_inter]
            refine and_congr_right fun _ => ⟨fun h => ?_, fun h => by
              have hnU : x ∉ U := fun hU => Finset.disjoint_left.mp hUV hU h
              simp [blk, hnU, h]⟩
            by_contra hnV; simp only [blk, hnV, ↓reduceIte] at h; split_ifs at h <;> simp at h
          have hocc2 : occupancy (fun r => blk (σ r)) 2 = 0 ↔ Disjoint T R := by
            rw [hocc_k 2, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.disjoint_left]
            constructor
            · intro h x hxT hxR
              have hnU : x ∉ U := fun hU => Finset.disjoint_left.mp hUR hU hxR
              have hnV : x ∉ V := fun hV => Finset.disjoint_left.mp hVR hV hxR
              exact h hxT (by simp [blk, hnU, hnV, hxR])
            · intro h x hxT h2
              have hxR : x ∈ R := by
                by_contra hnR; simp only [blk, hnR, ↓reduceIte] at h2; split_ifs at h2 <;> simp at h2
              exact h hxT hxR
          have hocc4 : occupancy (fun r => blk (σ r)) 4 = 0 ↔ T ⊆ U ∪ V ∪ R ∪ S := by
            rw [hocc_k 4, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            constructor
            · intro h x hxT
              by_contra hnot
              simp only [Finset.mem_union, not_or] at hnot
              exact h hxT (by simp [blk, hnot.1.1.1, hnot.1.1.2, hnot.1.2, hnot.2])
            · intro h x hxT h4
              have hmem := h hxT
              simp only [Finset.mem_union] at hmem
              rcases hmem with ((hxU | hxV) | hxR) | hxS
              · simp [blk, hxU] at h4
              · have hnU : x ∉ U := fun hU => Finset.disjoint_left.mp hUV hU hxV
                simp [blk, hnU, hxV] at h4
              · have hnU : x ∉ U := fun hU => Finset.disjoint_left.mp hUR hU hxR
                have hnV : x ∉ V := fun hV => Finset.disjoint_left.mp hVR hV hxR
                simp [blk, hnU, hnV, hxR] at h4
              · have hnU : x ∉ U := fun hU => Finset.disjoint_left.mp hUS hU hxS
                have hnV : x ∉ V := fun hV => Finset.disjoint_left.mp hVS hV hxS
                have hnR : x ∉ R := fun hR => Finset.disjoint_left.mp hRS hR hxS
                simp [blk, hnU, hnV, hnR, hxS] at h4
          have hocc_le (k : Fin 5) : occupancy (fun r => blk (σ r)) k ≤ d := by
            calc occupancy (fun r => blk (σ r)) k ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
              _ = d := Fintype.card_fin d
          have hw_eq : ∏ k : Fin 5, w5 k (occupancy (fun r => blk (σ r)) k) = wS T := by
            rw [Fin.prod_univ_five]
            simp only [w5, wS, Fin.isValue, Fin.reduceEq, true_or, false_or, or_self, ↓reduceIte,
              one_mul, hfm3 _ (hocc_le 3), hfm4' _ (hocc_le 4), mul_one]
            by_cases hsub : T ⊆ U ∪ V ∪ R ∪ S
            · have h40 : occupancy (fun r => blk (σ r)) 4 = 0 := hocc4.mpr hsub
              simp only [hsub, h40, ↓reduceIte, mul_one]
              by_cases hdisj : Disjoint T R
              · simp [hdisj, hocc2.mpr hdisj]
              · have h2ne : occupancy (fun r => blk (σ r)) 2 ≠ 0 := fun h => hdisj (hocc2.mp h)
                simp [hdisj, h2ne]
            · have h4ne : occupancy (fun r => blk (σ r)) 4 ≠ 0 := fun h => hsub (hocc4.mp h)
              simp only [hsub, h4ne, ↓reduceIte, mul_zero]
          simp only [himg, true_and, hocc0, hocc1, hw_eq]
        · simp [himg]
      · intro a _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hinner]
    by_cases hijT : (T ∩ U).card = i ∧ (T ∩ V).card = j
    · simp only [hijT, and_true, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, card_emb_image_eq_factorial hT_card, nsmul_eq_mul]
    · simp [hijT]
  rw [hM_eq i₁ j₁, hM_eq i₂ j₂, hM_eq i₁ j₂, hM_eq i₂ j₁] at hrr2_blk
  have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) ^ 2 := by positivity
  nlinarith

/-- **MAIN FRONTIER THEOREM (Part 3A) — Full Block-Count Conditional Negative Association
under a Non-Pólya–Schur Lower Cutoff for EVERY Homogeneous Strongly Rayleigh Measure**:
For ANY homogeneous Strongly Rayleigh measure `μ` on `Finset (Fin N)` of size `d`,
ANY pairwise disjoint blocks `U, V, R, S : Finset (Fin N)`, ANY `0 ≤ α ≤ 1` (including `α = 0`,
i.e. conditioning on `T ∩ R ≠ ∅`), and ANY two nondecreasing functions `f, g : ℕ → ℝ`:
`Z * E[f(|T ∩ U|) g(|T ∩ V|)] ≤ E[f(|T ∩ U|)] * E[g(|T ∩ V|)]`,
i.e. `Cov(f(|T ∩ U|), g(|T ∩ V|) | T ∩ R ≠ ∅, T ⊆ U ∪ V ∪ R ∪ S) ≤ 0`. -/
theorem stronglyRayleigh_lower_cutoff_block_cna {N d : ℕ} (μ : Finset (Fin N) → ℝ)
    (hSR : IsHomogeneousSR d μ)
    (U V R S : Finset (Fin N))
    (hUV : Disjoint U V) (hUR : Disjoint U R) (hUS : Disjoint U S)
    (hVR : Disjoint V R) (hVS : Disjoint V S) (hRS : Disjoint R S)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (f g : ℕ → ℝ) (hf : Monotone f) (hg : Monotone g) :
    let wS : Finset (Fin N) → ℝ := fun T =>
      if T ⊆ U ∪ V ∪ R ∪ S then (if Disjoint T R then α else 1) else 0
    let P := (Finset.univ : Finset (Fin N)).powersetCard d
    (∑ T ∈ P, μ T * wS T) * (∑ T ∈ P, μ T * wS T * f (T ∩ U).card * g (T ∩ V).card) ≤
    (∑ T ∈ P, μ T * wS T * f (T ∩ U).card) * (∑ T ∈ P, μ T * wS T * g (T ∩ V).card) := by
  intro wS P
  let M (i j : ℕ) : ℝ := ∑ T ∈ P,
    if (T ∩ U).card = i ∧ (T ∩ V).card = j then μ T * wS T else 0
  have hrr2 : ∀ i₁ i₂ j₁ j₂, i₁ ≤ i₂ → j₁ ≤ j₂ → M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁ :=
    fun i₁ i₂ j₁ j₂ hi hj => stronglyRayleigh_lower_cutoff_block_rr2 μ hSR U V R S
      hUV hUR hUS hVR hVS hRS hα0 hα1 hi hj
  have hsum_gen (h : ℕ → ℕ → ℝ) :
      (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), M i j * h i j) =
      ∑ T ∈ P, μ T * wS T * h (T ∩ U).card (T ∩ V).card := by
    simp only [M, Finset.sum_mul]
    calc (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
            ∑ T ∈ P, (if (T ∩ U).card = i ∧ (T ∩ V).card = j then μ T * wS T else 0) * h i j)
        = ∑ i ∈ Finset.range (d + 1), ∑ T ∈ P, ∑ j ∈ Finset.range (d + 1),
            (if (T ∩ U).card = i ∧ (T ∩ V).card = j then μ T * wS T else 0) * h i j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ T ∈ P, ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
            (if (T ∩ U).card = i ∧ (T ∩ V).card = j then μ T * wS T else 0) * h i j := Finset.sum_comm
      _ = ∑ T ∈ P, μ T * wS T * h (T ∩ U).card (T ∩ V).card := by
          refine Finset.sum_congr rfl fun T hT => ?_
          have hT_card : T.card = d := (Finset.mem_powersetCard.mp hT).2
          have hU_lt : (T ∩ U).card ∈ Finset.range (d + 1) :=
            Finset.mem_range.mpr (Nat.lt_succ_of_le (hT_card ▸ Finset.card_le_card Finset.inter_subset_left))
          have hV_lt : (T ∩ V).card ∈ Finset.range (d + 1) :=
            Finset.mem_range.mpr (Nat.lt_succ_of_le (hT_card ▸ Finset.card_le_card Finset.inter_subset_left))
          rw [Finset.sum_eq_single (T ∩ U).card]
          · rw [Finset.sum_eq_single (T ∩ V).card]
            · simp
            · intro j _ hne; simp [Ne.symm hne]
            · intro h; exact absurd hV_lt h
          · intro i _ hne
            refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hne]
          · intro h; exact absurd hU_lt h
  have hcov := rr2_implies_neg_cov d M hrr2 f g hf hg
  have h0 := hsum_gen (fun _ _ => 1)
  have hf' := hsum_gen (fun i _ => f i)
  have hg' := hsum_gen (fun _ j => g j)
  have hfg := hsum_gen (fun i j => f i * g j)
  simp only [mul_one] at h0
  have hfg' : (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), M i j * f i * g j) =
      ∑ T ∈ P, μ T * wS T * f (T ∩ U).card * g (T ∩ V).card := by
    calc (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), M i j * f i * g j)
        = ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), M i j * (f i * g j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ T ∈ P, μ T * wS T * (f (T ∩ U).card * g (T ∩ V).card) := hfg
      _ = ∑ T ∈ P, μ T * wS T * f (T ∩ U).card * g (T ∩ V).card :=
          Finset.sum_congr rfl fun T _ => by ring
  rw [h0, hf', hg', hfg'] at hcov
  exact hcov

/-- **Part 3B — First-Order Stochastic Dominance under Lower Cutoff**:
For any homogeneous Strongly Rayleigh measure `μ`, disjoint blocks `U, V, R, S`, `0 ≤ α ≤ 1`,
`i₁ ≤ i₂`, and any nondecreasing `g : ℕ → ℝ`, the conditional law of `|T ∩ V|` given
`|T ∩ U| = i` (and `T ∩ R ≠ ∅`) is stochastically decreasing in `i`. -/
theorem stronglyRayleigh_lower_cutoff_stoch_dom {N d : ℕ} (μ : Finset (Fin N) → ℝ)
    (hSR : IsHomogeneousSR d μ)
    (U V R S : Finset (Fin N))
    (hUV : Disjoint U V) (hUR : Disjoint U R) (hUS : Disjoint U S)
    (hVR : Disjoint V R) (hVS : Disjoint V S) (hRS : Disjoint R S)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) (g : ℕ → ℝ) (hg : Monotone g) :
    let wS : Finset (Fin N) → ℝ := fun T =>
      if T ⊆ U ∪ V ∪ R ∪ S then (if Disjoint T R then α else 1) else 0
    let P := (Finset.univ : Finset (Fin N)).powersetCard d
    (∑ T ∈ P, if (T ∩ U).card = i₁ then μ T * wS T else 0) *
      (∑ T ∈ P, if (T ∩ U).card = i₂ then μ T * wS T * g (T ∩ V).card else 0) ≤
    (∑ T ∈ P, if (T ∩ U).card = i₂ then μ T * wS T else 0) *
      (∑ T ∈ P, if (T ∩ U).card = i₁ then μ T * wS T * g (T ∩ V).card else 0) := by
  intro wS P
  let M (i j : ℕ) : ℝ := ∑ T ∈ P,
    if (T ∩ U).card = i ∧ (T ∩ V).card = j then μ T * wS T else 0
  have hrr2 : ∀ a₁ a₂ b₁ b₂, a₁ ≤ a₂ → b₁ ≤ b₂ → M a₁ b₁ * M a₂ b₂ ≤ M a₁ b₂ * M a₂ b₁ :=
    fun a₁ a₂ b₁ b₂ ha hb => stronglyRayleigh_lower_cutoff_block_rr2 μ hSR U V R S
      hUV hUR hUS hVR hVS hRS hα0 hα1 ha hb
  have hsum_row (i : ℕ) (h : ℕ → ℝ) :
      (∑ j ∈ Finset.range (d + 1), M i j * h j) =
      ∑ T ∈ P, if (T ∩ U).card = i then μ T * wS T * h (T ∩ V).card else 0 := by
    simp only [M, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hT_card : T.card = d := (Finset.mem_powersetCard.mp hT).2
    have hV_lt : (T ∩ V).card ∈ Finset.range (d + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hT_card ▸ Finset.card_le_card Finset.inter_subset_left))
    rw [Finset.sum_eq_single (T ∩ V).card]
    · by_cases hiT : (T ∩ U).card = i <;> simp [hiT]
    · intro j _ hne; simp [Ne.symm hne]
    · intro h; exact absurd hV_lt h
  have hsd := rr2_implies_stoch_dom d M hrr2 hi g hg
  have h1 := hsum_row i₁ (fun _ => 1)
  have h2 := hsum_row i₂ (fun _ => 1)
  have hg1 := hsum_row i₁ g
  have hg2 := hsum_row i₂ g
  simp only [mul_one] at h1 h2
  rw [h1, h2, hg1, hg2] at hsd
  exact hsd

/-! ## Part 4: Particle–Hole Duality & Upper-Cutoff Block-Count CNA (`R ⊄ T`) -/

/-- **Particle–Hole Duality for Homogeneous Strongly Rayleigh Measures**:
If `μ` is `IsHomogeneousSR d μ` on `Finset (Fin N)` (with `d ≤ N`), then its complement
`μᶜ(T) := μ(Finset.univ \ T)` is `IsHomogeneousSR (N - d) μᶜ`! -/
theorem isHomogeneousSR_complement {N d : ℕ} (hd : d ≤ N) (μ : Finset (Fin N) → ℝ)
    (hSR : IsHomogeneousSR d μ) :
    IsHomogeneousSR (N - d) (fun T => μ (Finset.univ \ T)) := by
  constructor
  · intro T hT
    have hTc : (Finset.univ \ T) ∈ (Finset.univ : Finset (Fin N)).powersetCard d := by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin,
          (Finset.mem_powersetCard.mp hT).2]
      omega
    exact hSR.1 (Finset.univ \ T) hTc
  · intro z hz
    have hz_ne : ∀ i : Fin N, z i ≠ 0 := fun i h0 => by
      have := hz i; rw [h0, Complex.zero_im] at this; exact lt_irrefl 0 this
    let w : Fin N → ℂ := fun i => -(z i)⁻¹
    have hw_im : ∀ i : Fin N, 0 < (w i).im := fun i => by
      dsimp only [w]
      rw [Complex.neg_im, Complex.inv_im]
      have hns : 0 < Complex.normSq (z i) := Complex.normSq_pos.mpr (hz_ne i)
      have : -(-(z i).im / Complex.normSq (z i)) = (z i).im / Complex.normSq (z i) := by ring
      rw [this]
      exact div_pos (hz i) hns
    have hid : srPoly (N - d) (fun T => μ (Finset.univ \ T)) z =
        ((-1 : ℂ) ^ d * ∏ i : Fin N, z i) * srPoly d μ w := by
      unfold srPoly
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun T _ => Finset.univ \ T)
        (fun T hT => by
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin,
              (Finset.mem_powersetCard.mp hT).2]; omega)
        (fun T₁ _ T₂ _ h => by
          ext x
          have := Finset.ext_iff.mp h x
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this
          tauto)
        (fun T' hT' => ⟨Finset.univ \ T', by
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ T'), Finset.card_univ, Fintype.card_fin,
              (Finset.mem_powersetCard.mp hT').2], by ext x; simp⟩)
        (fun T hT => ?_)
      have hT'_card : (Finset.univ \ T).card = d := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin,
            (Finset.mem_powersetCard.mp hT).2]; omega
      have hprod_split : (∏ i : Fin N, z i) = (∏ i ∈ T, z i) * ∏ i ∈ Finset.univ \ T, z i := by
        have hpart : (Finset.univ : Finset (Fin N)) = T ∪ (Finset.univ \ T) := by ext x; simp
        conv_lhs => rw [hpart]
        exact Finset.prod_union Finset.disjoint_sdiff
      have hprod_w : (∏ i ∈ Finset.univ \ T, w i) =
          (-1 : ℂ) ^ d * (∏ i ∈ Finset.univ \ T, z i)⁻¹ := by
        have : (∏ i ∈ Finset.univ \ T, w i) = ∏ i ∈ Finset.univ \ T, ((-1 : ℂ) * (z i)⁻¹) :=
          Finset.prod_congr rfl fun i _ => by simp [w]
        rw [this, Finset.prod_mul_distrib, Finset.prod_const, hT'_card, Finset.prod_inv_distrib]
      have hprod_ne : (∏ i ∈ Finset.univ \ T, z i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => hz_ne i
      have hneg1 : (-1 : ℂ) ^ d * (-1 : ℂ) ^ d = 1 := by
        rw [← mul_pow]; norm_num
      rw [hprod_w, hprod_split]
      calc (μ (Finset.univ \ T) : ℂ) * ∏ i ∈ T, z i
          = (μ (Finset.univ \ T) : ℂ) * (∏ i ∈ T, z i) *
              (((-1 : ℂ) ^ d * (-1 : ℂ) ^ d) * ((∏ i ∈ Finset.univ \ T, z i) * (∏ i ∈ Finset.univ \ T, z i)⁻¹)) := by
            rw [hneg1, mul_inv_cancel₀ hprod_ne, mul_one, mul_one]
        _ = (-1 : ℂ) ^ d * ((∏ i ∈ T, z i) * ∏ i ∈ Finset.univ \ T, z i) *
              ((μ (Finset.univ \ T) : ℂ) * ((-1 : ℂ) ^ d * (∏ i ∈ Finset.univ \ T, z i)⁻¹)) := by ring
    rw [hid]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero d (by norm_num))
      (Finset.prod_ne_zero_iff.mpr fun i _ => hz_ne i)) (hSR.2 w hw_im)

/-- **MAIN FRONTIER THEOREM (Part 4) — Upper-Cutoff Block-Count CNA (`R ⊄ T`, Goldman's Event)
for EVERY Homogeneous Strongly Rayleigh Measure**:
For ANY homogeneous Strongly Rayleigh measure `μ` on `Finset (Fin N)` of size `d ≤ N`,
ANY pairwise disjoint blocks `U, V, R : Finset (Fin N)`, ANY `0 ≤ α ≤ 1` (including `α = 0`,
i.e. conditioning on `¬(R ⊆ T)`, Goldman's exact conditioning event `A ⊄ φ`), and ANY two
nondecreasing functions `f, g : ℕ → ℝ`:
`Cov(f(|T ∩ U|), g(|T ∩ V|) | R ⊄ T) ≤ 0`. -/
theorem stronglyRayleigh_upper_cutoff_block_cna {N d : ℕ} (hd : d ≤ N) (μ : Finset (Fin N) → ℝ)
    (hSR : IsHomogeneousSR d μ)
    (U V R : Finset (Fin N))
    (hUV : Disjoint U V) (hUR : Disjoint U R) (hVR : Disjoint V R)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (f g : ℕ → ℝ) (hf : Monotone f) (hg : Monotone g) :
    let wU : Finset (Fin N) → ℝ := fun T => if R ⊆ T then α else 1
    let P := (Finset.univ : Finset (Fin N)).powersetCard d
    (∑ T ∈ P, μ T * wU T) * (∑ T ∈ P, μ T * wU T * f (T ∩ U).card * g (T ∩ V).card) ≤
    (∑ T ∈ P, μ T * wU T * f (T ∩ U).card) * (∑ T ∈ P, μ T * wU T * g (T ∩ V).card) := by
  intro wU P
  let S : Finset (Fin N) := Finset.univ \ (U ∪ V ∪ R)
  have hUS : Disjoint U S := Finset.disjoint_left.mpr fun x hxU hxS => by simp [S, hxU] at hxS
  have hVS : Disjoint V S := Finset.disjoint_left.mpr fun x hxV hxS => by simp [S, hxV] at hxS
  have hRS : Disjoint R S := Finset.disjoint_left.mpr fun x hxR hxS => by simp [S, hxR] at hxS
  have hSRc := isHomogeneousSR_complement hd μ hSR
  let f' : ℕ → ℝ := fun k => -f (U.card - k)
  let g' : ℕ → ℝ := fun k => -g (V.card - k)
  have hf' : Monotone f' := fun a b hab => neg_le_neg (hf (Nat.sub_le_sub_left hab U.card))
  have hg' : Monotone g' := fun a b hab => neg_le_neg (hg (Nat.sub_le_sub_left hab V.card))
  have hcna := stronglyRayleigh_lower_cutoff_block_cna (fun T => μ (Finset.univ \ T)) hSRc
    U V R S hUV hUR hUS hVR hVS hRS hα0 hα1 f' g' hf' hg'
  dsimp only at hcna
  have huniv : U ∪ V ∪ R ∪ S = Finset.univ := by ext x; simp [S]
  have hmatch (h : Finset (Fin N) → ℝ) :
      (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard (N - d),
        μ (Finset.univ \ T) * (if T ⊆ U ∪ V ∪ R ∪ S then if Disjoint T R then α else 1 else 0) * h T) =
      ∑ T ∈ P, μ T * wU T * h (Finset.univ \ T) := by
    refine Finset.sum_bij (fun T _ => Finset.univ \ T)
      (fun T hT => by
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin,
            (Finset.mem_powersetCard.mp hT).2]; omega)
      (fun T₁ _ T₂ _ h => by
        ext x; have := Finset.ext_iff.mp h x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this; tauto)
      (fun T' hT' => ⟨Finset.univ \ T', by
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ T'), Finset.card_univ, Fintype.card_fin,
            (Finset.mem_powersetCard.mp hT').2], by ext x; simp⟩)
      (fun T _ => ?_)
    have hdisj_iff : Disjoint T R ↔ R ⊆ Finset.univ \ T := by
      rw [Finset.disjoint_left, Finset.subset_iff]
      constructor
      · intro h x hxR; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxT => h hxT hxR⟩
      · intro h x hxT hxR; exact (Finset.mem_sdiff.mp (h hxR)).2 hxT
    have hinv : Finset.univ \ (Finset.univ \ T) = T := by ext x; simp
    simp only [huniv, Finset.subset_univ, ↓reduceIte, hdisj_iff, wU, hinv]
  have hcard_comp (T A : Finset (Fin N)) : A.card - ((Finset.univ \ T) ∩ A).card = (T ∩ A).card := by
    have hpart : A = (T ∩ A) ∪ ((Finset.univ \ T) ∩ A) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    have hdisj : Disjoint (T ∩ A) ((Finset.univ \ T) ∩ A) :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
    have hsum : A.card = (T ∩ A).card + ((Finset.univ \ T) ∩ A).card := by
      conv_lhs => rw [hpart]
      exact Finset.card_union_of_disjoint hdisj
    omega
  have h0 := hmatch (fun _ => 1)
  have hf_sum := hmatch (fun T => f' (T ∩ U).card)
  have hg_sum := hmatch (fun T => g' (T ∩ V).card)
  have hfg_sum := hmatch (fun T => f' (T ∩ U).card * g' (T ∩ V).card)
  simp only [mul_one] at h0
  have hfg_lhs : (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard (N - d),
      μ (Finset.univ \ T) * (if T ⊆ U ∪ V ∪ R ∪ S then if Disjoint T R then α else 1 else 0) *
        f' (T ∩ U).card * g' (T ∩ V).card) =
      ∑ T ∈ P, μ T * wU T * f (T ∩ U).card * g (T ∩ V).card := by
    calc _ = ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard (N - d),
              μ (Finset.univ \ T) * (if T ⊆ U ∪ V ∪ R ∪ S then if Disjoint T R then α else 1 else 0) *
                (f' (T ∩ U).card * g' (T ∩ V).card) :=
            Finset.sum_congr rfl fun T _ => by ring
      _ = ∑ T ∈ P, μ T * wU T * (f' ((Finset.univ \ T) ∩ U).card * g' ((Finset.univ \ T) ∩ V).card) := hfg_sum
      _ = ∑ T ∈ P, μ T * wU T * f (T ∩ U).card * g (T ∩ V).card := by
            refine Finset.sum_congr rfl fun T _ => ?_
            simp only [f', g', hcard_comp T U, hcard_comp T V]; ring
  have hf_rhs : (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard (N - d),
      μ (Finset.univ \ T) * (if T ⊆ U ∪ V ∪ R ∪ S then if Disjoint T R then α else 1 else 0) *
        f' (T ∩ U).card) =
      -(∑ T ∈ P, μ T * wU T * f (T ∩ U).card) := by
    rw [hf_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [f', hcard_comp T U]; ring
  have hg_rhs : (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard (N - d),
      μ (Finset.univ \ T) * (if T ⊆ U ∪ V ∪ R ∪ S then if Disjoint T R then α else 1 else 0) *
        g' (T ∩ V).card) =
      -(∑ T ∈ P, μ T * wU T * g (T ∩ V).card) := by
    rw [hg_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [g', hcard_comp T V]; ring
  rw [h0, hfg_lhs, hf_rhs, hg_rhs] at hcna
  linarith

/-! ## Part 5: Concrete Non-Determinantal Strongly Rayleigh Families & Applications -/

/-- **Application A (External Field / Exponential Tilting)**:
Multiplying any homogeneous Strongly Rayleigh measure `μ` by a positive product weight
`∏ i ∈ T, λ i` (`λ i > 0`) preserves `IsHomogeneousSR d`. -/
theorem externalField_isHomogeneousSR {N d : ℕ} (μ : Finset (Fin N) → ℝ)
    (hSR : IsHomogeneousSR d μ) (lam : Fin N → ℝ) (hlam : ∀ i, 0 < lam i) :
    IsHomogeneousSR d (fun T => μ T * ∏ i ∈ T, lam i) := by
  constructor
  · intro T hT
    exact mul_nonneg (hSR.1 T hT) (Finset.prod_nonneg fun i _ => le_of_lt (hlam i))
  · intro z hz
    have heq : srPoly d (fun T => μ T * ∏ i ∈ T, lam i) z = srPoly d μ (fun i => (lam i : ℂ) * z i) := by
      unfold srPoly
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Complex.ofReal_mul, Complex.ofReal_prod, Finset.prod_mul_distrib, mul_assoc]
    rw [heq]
    exact hSR.2 (fun i => (lam i : ℂ) * z i) (fun i => by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos (hlam i) (hz i))

/-- **Elementary Complex Gauss–Lucas Lemma for Open Lower Half-Plane**:
If every complex root of a nonzero polynomial `P : Polynomial ℂ` has `r.im < 0`, then
`P.derivative.eval t ≠ 0` for every `t : ℂ` with `0 ≤ t.im`. -/
private lemma deriv_ne_zero_of_roots_lhp {P : Polynomial ℂ} (hP : P ≠ 0) (hdeg : 1 ≤ P.natDegree)
    (hlhp : ∀ r : ℂ, P.eval r = 0 → r.im < 0) {t : ℂ} (ht : 0 ≤ t.im) :
    P.derivative.eval t ≠ 0 := by
  have hsp : P.Splits := IsAlgClosed.splits P
  have hfac : P = Polynomial.C P.leadingCoeff *
      (P.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hsp.natDegree_eq_card_roots.symm).symm
  have hPt_ne : P.eval t ≠ 0 := fun h0 => by linarith [hlhp t h0]
  have hroots_ne : ∀ r ∈ P.roots, t - r ≠ 0 := by
    intro r hr h0
    have htr : t = r := sub_eq_zero.mp h0
    have hr0 : P.eval r = 0 := (Polynomial.mem_roots hP).mp hr
    have htim : 0 ≤ r.im := htr ▸ ht
    linarith [hlhp r hr0]
  have hlog : P.derivative.eval t = P.eval t * (P.roots.map (fun r => (t - r)⁻¹)).sum := by
    have hgen : ∀ (s : Multiset ℂ), (∀ r ∈ s, t - r ≠ 0) →
        (s.map (fun r => Polynomial.X - Polynomial.C r)).prod.derivative.eval t =
        (s.map (fun r => Polynomial.X - Polynomial.C r)).prod.eval t *
          (s.map (fun r => (t - r)⁻¹)).sum := by
      intro s
      induction s using Multiset.induction with
      | empty => intro _; simp
      | cons r s ih =>
        intro hs
        have htr : t - r ≠ 0 := hs r (Multiset.mem_cons_self r s)
        have ih' := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
        rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.derivative_mul,
            Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
            sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, ih', Multiset.map_cons, Multiset.sum_cons]
        have h1 : (t - r) * ((t - r)⁻¹) = 1 := mul_inv_cancel₀ htr
        rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        linear_combination -((Multiset.map (fun r => Polynomial.X - Polynomial.C r) s).prod.eval t) * h1
    have hgen' := hgen P.roots hroots_ne
    have hPeval : P.eval t = P.leadingCoeff *
        (P.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod.eval t := by
      conv_lhs => rw [hfac]
      simp
    conv_lhs => rw [hfac]
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.eval_mul, Polynomial.eval_C, hgen', hPeval]
    ring
  rw [hlog]
  refine mul_ne_zero hPt_ne ?_
  have him_neg : ((P.roots.map (fun r => (t - r)⁻¹)).sum).im < 0 := by
    have hcard : 1 ≤ P.roots.card := by rw [← hsp.natDegree_eq_card_roots]; exact hdeg
    have hne_roots : P.roots ≠ 0 := fun h0 => by simp [h0] at hcard
    have hgen_im : ∀ (s : Multiset ℂ), s ≠ 0 → (∀ r ∈ s, r.im < 0) →
        ((s.map (fun r => (t - r)⁻¹)).sum).im < 0 := by
      intro s
      induction s using Multiset.induction with
      | empty => intro h; exact absurd rfl h
      | cons r s ih =>
        intro _ hs
        rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
        have hr_im : ((t - r)⁻¹).im < 0 := by
          rw [Complex.inv_im]
          have hsub_im : 0 < (t - r).im := by simp only [Complex.sub_im]; linarith [hs r (Multiset.mem_cons_self r s)]
          have hns : 0 < Complex.normSq (t - r) := Complex.normSq_pos.mpr (fun h0 => by
            rw [h0, Complex.zero_im] at hsub_im; exact lt_irrefl 0 hsub_im)
          exact div_neg_of_neg_of_pos (by linarith) hns
        by_cases hs0 : s = 0
        · simp only [hs0, Multiset.map_zero, Multiset.sum_zero, Complex.zero_im, add_zero]
          exact hr_im
        · linarith [ih hs0 fun x hx => hs x (Multiset.mem_cons_of_mem hx)]
    exact hgen_im P.roots hne_roots fun r hr => hlhp r ((Polynomial.mem_roots hP).mp hr)
  intro h0; rw [h0, Complex.zero_im] at him_neg; exact lt_irrefl 0 him_neg

/-- **Application B (Weighted `k`-Subset / Conditional Bernoulli / Poisson-Binomial Sampling)**:
For ANY positive weights `w : Fin N → ℝ` (`w i > 0`) and ANY `d ≤ N`, the weighted `d`-subset
measure `μ(T) = ∏ i ∈ T, w i` (generating polynomial `e_d(w₁ z₁, ..., w_N z_N)`, in general
**non-determinantal**) is `IsHomogeneousSR d μ`! -/
theorem weightedSubset_isHomogeneousSR {N d : ℕ} (hd : d ≤ N) (w : Fin N → ℝ)
    (hw : ∀ i, 0 < w i) :
    IsHomogeneousSR d (fun T => ∏ i ∈ T, w i) := by
  constructor
  · intro T _; exact Finset.prod_nonneg fun i _ => le_of_lt (hw i)
  · intro z hz
    let a : Fin N → ℂ := fun i => (w i : ℂ) * z i
    let Q : Polynomial ℂ := ∏ i : Fin N, (Polynomial.X + Polynomial.C (a i))
    have hQ_coeff : Q.coeff (N - d) = srPoly d (fun T => ∏ i ∈ T, w i) z := by
      have hexp : ∀ (s : Finset (Fin N)) (k : ℕ), k ≤ s.card →
          (∏ i ∈ s, (Polynomial.X + Polynomial.C (a i))).coeff k =
          ∑ T ∈ s.powersetCard (s.card - k), ∏ i ∈ T, a i := by
        intro s
        classical
        induction s using Finset.induction with
        | empty =>
          intro k hk
          have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
          subst hk0; simp
        | insert x s hx ih =>
          intro k hk
          have hcard_ins : (insert x s).card = s.card + 1 := Finset.card_insert_of_notMem hx
          rw [Finset.prod_insert hx, hcard_ins]
          set P := ∏ i ∈ s, (Polynomial.X + Polynomial.C (a i))
          have hP_deg : P.natDegree = s.card := by
            rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C _]
            simp
          have hmul_coeff : ((Polynomial.X + Polynomial.C (a x)) * P).coeff k =
              (if k = 0 then 0 else P.coeff (k - 1)) + a x * P.coeff k := by
            cases k with
            | zero => simp [add_mul]
            | succ k => simp [add_mul, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
          rw [hmul_coeff]
          by_cases hk0 : k = 0
          · subst hk0
            simp only [↓reduceIte, zero_add, Nat.sub_zero, ih 0 (Nat.zero_le _)]
            rw [← hcard_ins, Finset.powersetCard_self, Finset.powersetCard_self,
                Finset.sum_singleton, Finset.sum_singleton, Finset.prod_insert hx]
          · by_cases hktop : k = s.card + 1
            · subst hktop
              have hP0 : P.coeff (s.card + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hP0, mul_zero, add_zero,
                Nat.sub_self, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty]
              have hPlead : P.coeff s.card = 1 := by
                have hm : P.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C _
                rw [← hP_deg]; exact hm.leadingCoeff
              exact hPlead
            · have hk1 : k - 1 ≤ s.card := by omega
              have hk2 : k ≤ s.card := by omega
              simp only [hk0, ↓reduceIte, ih (k - 1) hk1, ih k hk2]
              have hr_eq : s.card + 1 - k = (s.card - k) + 1 := by omega
              have hr_eq2 : s.card - (k - 1) = (s.card - k) + 1 := by omega
              rw [hr_eq, hr_eq2, Finset.powersetCard_succ_insert hx, Finset.sum_union]
              · congr 1
                rw [Finset.sum_image (fun T₁ hT₁ T₂ hT₂ h => by
                  have h1 : x ∉ T₁ := fun h' => hx ((Finset.mem_powersetCard.mp hT₁).1 h')
                  have h2 : x ∉ T₂ := fun h' => hx ((Finset.mem_powersetCard.mp hT₂).1 h')
                  ext y
                  have hy := Finset.ext_iff.mp h y
                  simp only [Finset.mem_insert] at hy
                  by_cases hyx : y = x
                  · subst hyx; exact iff_of_false h1 h2
                  · simpa [hyx] using hy)]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun T hT => ?_
                have hxT : x ∉ T := fun h' => hx ((Finset.mem_powersetCard.mp hT).1 h')
                rw [Finset.prod_insert hxT]
              · rw [Finset.disjoint_left]; intro T hT1 hT2
                obtain ⟨T', _, rfl⟩ := Finset.mem_image.mp hT2
                exact hx ((Finset.mem_powersetCard.mp hT1).1 (Finset.mem_insert_self x T'))
      have hQ_eq := hexp Finset.univ (N - d) (by simp)
      have hcard_eq : (Finset.univ : Finset (Fin N)).card - (N - d) = d := by
        rw [Finset.card_univ, Fintype.card_fin]; omega
      rw [hcard_eq] at hQ_eq
      rw [hQ_eq]
      unfold srPoly
      refine Finset.sum_congr rfl fun T _ => ?_
      simp only [a, Finset.prod_mul_distrib, Complex.ofReal_prod]
    rw [← hQ_coeff]
    have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C _
    have hQ_deg : Q.natDegree = N := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C _]
      simp
    have hQ_lhp : ∀ r : ℂ, Q.eval r = 0 → r.im < 0 := by
      intro r hr
      have hprod0 : ∏ i : Fin N, (r + a i) = 0 := by
        have : Q.eval r = ∏ i : Fin N, (r + a i) := by
          dsimp only [Q]
          exact (map_prod (Polynomial.evalRingHom r) (fun i => Polynomial.X + Polynomial.C (a i)) Finset.univ).trans
            (Finset.prod_congr rfl fun i _ => by simp)
        rwa [← this]
      obtain ⟨i, _, hi0⟩ := Finset.prod_eq_zero_iff.mp hprod0
      have hr_eq : r = -a i := eq_neg_of_add_eq_zero_left hi0
      rw [hr_eq, Complex.neg_im]
      simp only [a, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      linarith [mul_pos (hw i) (hz i)]
    have hiter : ∀ m : ℕ, m ≤ N →
        (Polynomial.derivative^[m] Q ≠ 0) ∧
        (Polynomial.derivative^[m] Q).natDegree = N - m ∧
        (∀ r : ℂ, (Polynomial.derivative^[m] Q).eval r = 0 → r.im < 0) := by
      intro m
      induction m with
      | zero =>
        intro _; exact ⟨hQ_monic.ne_zero, by simpa using hQ_deg, hQ_lhp⟩
      | succ m ih =>
        intro hm
        obtain ⟨hne, hdeg, hlhp⟩ := ih (by omega)
        rw [Function.iterate_succ_apply']
        have hdeg1 : 1 ≤ (Polynomial.derivative^[m] Q).natDegree := by omega
        have hcd : (Polynomial.derivative (Polynomial.derivative^[m] Q)).coeff
            ((Polynomial.derivative^[m] Q).natDegree - 1) ≠ 0 := by
          rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hdeg1]
          have hlead_ne : (Polynomial.derivative^[m] Q).leadingCoeff ≠ 0 :=
            Polynomial.leadingCoeff_ne_zero.mpr hne
          have hne_c : ((((Polynomial.derivative^[m] Q).natDegree - 1 : ℕ) : ℂ) + 1) ≠ 0 := by
            norm_cast
          exact mul_ne_zero hlead_ne hne_c
        have hne_succ : Polynomial.derivative (Polynomial.derivative^[m] Q) ≠ 0 :=
          fun h0 => hcd (by simp [h0])
        have hdeg_succ : (Polynomial.derivative (Polynomial.derivative^[m] Q)).natDegree = N - (m + 1) := by
          have h1 : (Polynomial.derivative (Polynomial.derivative^[m] Q)).natDegree =
              (Polynomial.derivative^[m] Q).natDegree - 1 :=
            le_antisymm (Polynomial.natDegree_derivative_le _) (Polynomial.le_natDegree_of_ne_zero hcd)
          omega
        refine ⟨hne_succ, hdeg_succ, fun r hr => ?_⟩
        by_contra hge
        push Not at hge
        exact deriv_ne_zero_of_roots_lhp hne hdeg1 hlhp hge hr
    obtain ⟨_, _, hlhp_m⟩ := hiter (N - d) (Nat.sub_le N d)
    have hev0_ne : (Polynomial.derivative^[N - d] Q).eval 0 ≠ 0 := fun h0 => by
      have := hlhp_m 0 h0; simp at this
    -- Relate `(derivative^[m] Q).eval 0 = (m! : ℂ) * Q.coeff m`!
    have hderiv_coeff : ∀ (P : Polynomial ℂ) (m k : ℕ),
        (Polynomial.derivative^[m] P).coeff k = (Nat.descFactorial (k + m) m : ℂ) * P.coeff (k + m) := by
      intro P m
      induction m with
      | zero => intro k; simp
      | succ m ih =>
        intro k
        rw [Function.iterate_succ_apply', Polynomial.coeff_derivative, ih (k + 1)]
        have hring : k + 1 + m = k + (m + 1) := by omega
        rw [hring, Nat.descFactorial_succ]
        have hsub : k + (m + 1) - m = k + 1 := by omega
        rw [hsub, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        ring
    have hev0_eq : (Polynomial.derivative^[N - d] Q).eval 0 =
        ((N - d).factorial : ℂ) * Q.coeff (N - d) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, hderiv_coeff Q (N - d) 0, zero_add,
          Nat.descFactorial_self]
    rw [hev0_eq] at hev0_ne
    exact right_ne_zero_of_mul hev0_ne

/-- **Corollary: Weighted `k`-Subset / Conditional Bernoulli Block-Count CNA** under both
lower cutoff (`T ∩ R ≠ ∅`) and upper cutoff (`R ⊄ T`). -/
theorem weightedSubset_lower_cutoff_block_cna {N d : ℕ} (hd : d ≤ N) (w : Fin N → ℝ)
    (hw : ∀ i, 0 < w i)
    (U V R S : Finset (Fin N))
    (hUV : Disjoint U V) (hUR : Disjoint U R) (hUS : Disjoint U S)
    (hVR : Disjoint V R) (hVS : Disjoint V S) (hRS : Disjoint R S)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (f g : ℕ → ℝ) (hf : Monotone f) (hg : Monotone g) :
    let μ : Finset (Fin N) → ℝ := fun T => ∏ i ∈ T, w i
    let wS : Finset (Fin N) → ℝ := fun T =>
      if T ⊆ U ∪ V ∪ R ∪ S then (if Disjoint T R then α else 1) else 0
    let P := (Finset.univ : Finset (Fin N)).powersetCard d
    (∑ T ∈ P, μ T * wS T) * (∑ T ∈ P, μ T * wS T * f (T ∩ U).card * g (T ∩ V).card) ≤
    (∑ T ∈ P, μ T * wS T * f (T ∩ U).card) * (∑ T ∈ P, μ T * wS T * g (T ∩ V).card) :=
  stronglyRayleigh_lower_cutoff_block_cna (fun T => ∏ i ∈ T, w i)
    (weightedSubset_isHomogeneousSR hd w hw) U V R S hUV hUR hUS hVR hVS hRS hα0 hα1 f g hf hg

/-- **Application C (Independent Disjoint Union / Superposition of Homogeneous SR Measures)**:
If `μ₁` is `IsHomogeneousSR d₁ μ₁` on `Fin N₁` and `μ₂` is `IsHomogeneousSR d₂ μ₂` on `Fin N₂`,
then their independent product on `Fin (N₁ + N₂)` is `IsHomogeneousSR (d₁ + d₂)`! -/
theorem prod_isHomogeneousSR {N₁ N₂ d₁ d₂ : ℕ}
    (μ₁ : Finset (Fin N₁) → ℝ) (hSR₁ : IsHomogeneousSR d₁ μ₁)
    (μ₂ : Finset (Fin N₂) → ℝ) (hSR₂ : IsHomogeneousSR d₂ μ₂) :
    let lift1 : Fin N₁ ↪ Fin (N₁ + N₂) := Fin.castAddEmb N₂
    let lift2 : Fin N₂ ↪ Fin (N₁ + N₂) := Fin.natAddEmb N₁
    let proj1 (T : Finset (Fin (N₁ + N₂))) : Finset (Fin N₁) :=
      Finset.univ.filter fun i => lift1 i ∈ T
    let proj2 (T : Finset (Fin (N₁ + N₂))) : Finset (Fin N₂) :=
      Finset.univ.filter fun j => lift2 j ∈ T
    let μ_prod (T : Finset (Fin (N₁ + N₂))) : ℝ :=
      if (proj1 T).card = d₁ ∧ (proj2 T).card = d₂ then μ₁ (proj1 T) * μ₂ (proj2 T) else 0
    IsHomogeneousSR (d₁ + d₂) μ_prod := by
  intro lift1 lift2 proj1 proj2 μ_prod
  constructor
  · intro T _
    dsimp only [μ_prod]
    split_ifs with h
    · exact mul_nonneg (hSR₁.1 _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h.1⟩))
        (hSR₂.1 _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h.2⟩))
    · exact le_rfl
  · intro z hz
    have hsplit : srPoly (d₁ + d₂) μ_prod z =
        srPoly d₁ μ₁ (fun i => z (lift1 i)) * srPoly d₂ μ₂ (fun j => z (lift2 j)) := by
      unfold srPoly
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      have hfilt : (∑ T ∈ (Finset.univ : Finset (Fin (N₁ + N₂))).powersetCard (d₁ + d₂),
          (μ_prod T : ℂ) * ∏ k ∈ T, z k) =
          ∑ T ∈ ((Finset.univ : Finset (Fin (N₁ + N₂))).powersetCard (d₁ + d₂)).filter
            (fun T => (proj1 T).card = d₁ ∧ (proj2 T).card = d₂),
            (μ_prod T : ℂ) * ∏ k ∈ T, z k := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun T _ => ?_
        by_cases h : (proj1 T).card = d₁ ∧ (proj2 T).card = d₂
        · simp [h]
        · simp [μ_prod, h]
      rw [hfilt]
      refine Finset.sum_bij (fun T _ => (proj1 T, proj2 T))
        (fun T hT => by
          have h := (Finset.mem_filter.mp hT).2
          exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h.1⟩,
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h.2⟩⟩)
        (fun T₁ _ T₂ _ h => by
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          ext x
          by_cases hx : x.val < N₁
          · let i : Fin N₁ := ⟨x.val, hx⟩
            have hi : lift1 i = x := Fin.ext rfl
            have := Finset.ext_iff.mp h1 i
            simpa [proj1, hi] using this
          · let j : Fin N₂ := ⟨x.val - N₁, by omega⟩
            have hj : lift2 j = x := Fin.ext (by
              simp only [lift2, Fin.natAddEmb_apply, Fin.val_natAdd, j]; omega)
            have := Finset.ext_iff.mp h2 j
            simpa [proj2, hj] using this)
        (fun ⟨T₁, T₂⟩ hT => by
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hT
          have hc1 : T₁.card = d₁ := (Finset.mem_powersetCard.mp h1).2
          have hc2 : T₂.card = d₂ := (Finset.mem_powersetCard.mp h2).2
          let T := T₁.map lift1 ∪ T₂.map lift2
          have hdisj : Disjoint (T₁.map lift1) (T₂.map lift2) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx1
            obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hx2
            have := congrArg Fin.val hj
            simp only [lift1, lift2, Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at this
            omega
          have hp1 : proj1 T = T₁ := by
            ext i; simp only [proj1, T, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_union, Finset.mem_map]
            constructor
            · rintro (⟨i', hi', h⟩ | ⟨j, _, h⟩)
              · exact lift1.injective h ▸ hi'
              · exfalso; have := congrArg Fin.val h
                simp only [lift1, lift2, Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at this
                omega
            · intro hi; exact Or.inl ⟨i, hi, rfl⟩
          have hp2 : proj2 T = T₂ := by
            ext j; simp only [proj2, T, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_union, Finset.mem_map]
            constructor
            · rintro (⟨i, _, h⟩ | ⟨j', hj', h⟩)
              · exfalso; have := congrArg Fin.val h
                simp only [lift1, lift2, Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at this
                omega
              · exact lift2.injective h ▸ hj'
            · intro hj; exact Or.inr ⟨j, hj, rfl⟩
          refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
            hp1.symm ▸ hc1, hp2.symm ▸ hc2⟩, Prod.ext hp1 hp2⟩
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, hc1, hc2])
        (fun T hT => by
          have h := (Finset.mem_filter.mp hT).2
          have hdecomp : T = (proj1 T).map lift1 ∪ (proj2 T).map lift2 := by
            ext x; simp only [Finset.mem_union, Finset.mem_map, proj1, proj2,
              Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hxT
              by_cases hx : x.val < N₁
              · exact Or.inl ⟨⟨x.val, hx⟩, by simpa [lift1] using hxT, Fin.ext rfl⟩
              · have hjx : lift2 ⟨x.val - N₁, by omega⟩ = x := Fin.ext (by
                  simp only [lift2, Fin.natAddEmb_apply, Fin.val_natAdd]; omega)
                exact Or.inr ⟨⟨x.val - N₁, by omega⟩, by rwa [hjx], hjx⟩
            · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> assumption
          have hdisj : Disjoint ((proj1 T).map lift1) ((proj2 T).map lift2) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx1
            obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hx2
            have := congrArg Fin.val hj
            simp only [lift1, lift2, Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at this
            omega
          have hprod : (∏ k ∈ T, z k) = (∏ i ∈ proj1 T, z (lift1 i)) * ∏ j ∈ proj2 T, z (lift2 j) := by
            conv_lhs => rw [hdecomp]
            rw [Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
          simp only [μ_prod, h, and_self, ↓reduceIte, Complex.ofReal_mul, hprod]
          ring)
    rw [hsplit]
    exact mul_ne_zero (hSR₁.2 (fun i => z (lift1 i)) (fun i => hz (lift1 i)))
      (hSR₂.2 (fun j => z (lift2 j)) (fun j => hz (lift2 j)))

/-- **Application D (Symmetric Exclusion Process / Borcea–Brändén–Liggett 2009, Theorem 4.2)**:
Elementary 3-line algebraic proof that a single lazy transposition step
`(sepStep i j p μ)(T) = (1 - p) μ(T) + p μ(swap i j T)` (`0 ≤ p ≤ 1`) preserves
`IsHomogeneousSR d`, WITHOUT Grace–Walsh–Szegő or the Borcea–Brändén symbol theorem!

Key inequality: a complex multiaffine quadratic `(x - a)(y - b) - c` is nonzero on `ℍ × ℍ`
iff `A := -a.im ≥ 0`, `B := -b.im ≥ 0`, and `‖c‖ - c.re ≤ 2 A B`. Under `(1-p) g(x,y) + p g(y,x)`,
`a_p = (1-p)a + p b`, `b_p = p a + (1-p)b`, `c_p = c + p(1-p)(a-b)²`, and by the triangle inequality:
`‖c_p‖ - c_p.re ≤ (‖c‖ - c.re) + p(1-p)(‖(a-b)²‖ - ((a-b)²).re) ≤ 2 A B + 2 p(1-p)(A-B)² = 2 A_p B_p`. -/
def sepStep {N : ℕ} (i j : Fin N) (p : ℝ) (μ : Finset (Fin N) → ℝ) : Finset (Fin N) → ℝ :=
  fun T => (1 - p) * μ T + p * μ (T.map (Equiv.swap i j).toEmbedding)

private lemma bivar_quad_stable_iff (a b c : ℂ) :
    (∀ x y : ℂ, 0 < x.im → 0 < y.im → (x - a) * (y - b) - c ≠ 0) ↔
    (0 ≤ -a.im ∧ 0 ≤ -b.im ∧ ‖c‖ - c.re ≤ 2 * (-a.im) * (-b.im)) := by
  set A : ℝ := -a.im
  set B : ℝ := -b.im
  constructor
  · intro hne
    have hA : 0 ≤ A := by
      by_contra hlt
      push Not at hlt
      have ha_pos : 0 < a.im := by linarith
      -- Pick `y = b.re + i * R` with huge `R > max 0 (-b.im)` so `‖c / (y - b)‖ < a.im / 2`!
      let R : ℝ := max 1 (max (b.im + 1) (2 * ‖c‖ / a.im + 1 + b.im))
      have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hR_b : 1 ≤ R - b.im := by
        have : b.im + 1 ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
        linarith
      have hR_c : 2 * ‖c‖ / a.im + 1 ≤ R - b.im := by
        have : 2 * ‖c‖ / a.im + 1 + b.im ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
        linarith
      let y : ℂ := ⟨b.re, R⟩
      have hy_im : 0 < y.im := hR_pos
      have hyb_eq : y - b = ((R - b.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [y]
      have hyb_ne : y - b ≠ 0 := by
        intro h0; have := congrArg Complex.im (hyb_eq.symm.trans h0); simp at this; linarith
      let x : ℂ := a + c / (y - b)
      have hx_im : 0 < x.im := by
        have hnorm_div : ‖c / (y - b)‖ ≤ a.im / 2 := by
          rw [norm_div, hyb_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
              Complex.norm_I, mul_one, div_le_iff₀ (by linarith)]
          have h1 : 2 * ‖c‖ ≤ a.im * (R - b.im) := by
            have := (div_le_iff₀ ha_pos).mp (show 2 * ‖c‖ / a.im ≤ R - b.im by linarith)
            linarith
          linarith
        have him_le : |(c / (y - b)).im| ≤ a.im / 2 := (Complex.abs_im_le_norm _).trans hnorm_div
        have him_ge : -(a.im / 2) ≤ (c / (y - b)).im := (abs_le.mp him_le).1
        simp only [x, Complex.add_im]; linarith
      apply hne x y hx_im hy_im
      dsimp only [x]
      rw [add_sub_cancel_left, div_mul_cancel₀ _ hyb_ne, sub_self]
    have hB : 0 ≤ B := by
      by_contra hlt
      push Not at hlt
      have hb_pos : 0 < b.im := by linarith
      let R : ℝ := max 1 (max (a.im + 1) (2 * ‖c‖ / b.im + 1 + a.im))
      have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hR_a : 1 ≤ R - a.im := by
        have : a.im + 1 ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
        linarith
      have hR_c : 2 * ‖c‖ / b.im + 1 ≤ R - a.im := by
        have : 2 * ‖c‖ / b.im + 1 + a.im ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
        linarith
      let x : ℂ := ⟨a.re, R⟩
      have hx_im : 0 < x.im := hR_pos
      have hxa_eq : x - a = ((R - a.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [x]
      have hxa_ne : x - a ≠ 0 := by
        intro h0; have := congrArg Complex.im (hxa_eq.symm.trans h0); simp at this; linarith
      let y : ℂ := b + c / (x - a)
      have hy_im : 0 < y.im := by
        have hnorm_div : ‖c / (x - a)‖ ≤ b.im / 2 := by
          rw [norm_div, hxa_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
              Complex.norm_I, mul_one, div_le_iff₀ (by linarith)]
          have h1 : 2 * ‖c‖ ≤ b.im * (R - a.im) := by
            have := (div_le_iff₀ hb_pos).mp (show 2 * ‖c‖ / b.im ≤ R - a.im by linarith)
            linarith
          linarith
        have him_le : |(c / (x - a)).im| ≤ b.im / 2 := (Complex.abs_im_le_norm _).trans hnorm_div
        have him_ge : -(b.im / 2) ≤ (c / (x - a)).im := (abs_le.mp him_le).1
        simp only [y, Complex.add_im]; linarith
      apply hne x y hx_im hy_im
      dsimp only [y]
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hxa_ne, sub_self]
    refine ⟨hA, hB, ?_⟩
    -- For ANY `u ∈ ℝ` and ANY `v > B`, `y = ⟨b.re + u, v - B⟩` has `y.im > 0`, so `x = a + c / (y - b)`
    -- must have `x.im ≤ 0`, i.e., `c.im * u - c.re * v ≤ A * (u² + v²)`!
    have hquad : ∀ (u v : ℝ), B < v → c.im * u - c.re * v ≤ A * (u ^ 2 + v ^ 2) := by
      intro u v hv
      by_contra hlt; push Not at hlt
      let y : ℂ := ⟨b.re + u, v - B⟩
      have hy_im : 0 < y.im := by dsimp [y]; linarith
      have hyb : y - b = ⟨u, v⟩ := by apply Complex.ext <;> simp [y, B]
      have hv_pos : 0 < v := lt_of_le_of_lt hB hv
      have hns_pos : 0 < u ^ 2 + v ^ 2 := by positivity
      have hyb_ne : y - b ≠ 0 := by
        intro h0; have := congrArg Complex.im (hyb.symm.trans h0); simp at this; linarith
      let x : ℂ := a + c / (y - b)
      have hx_im : 0 < x.im := by
        have hdiv_im : (c / (y - b)).im = (c.im * u - c.re * v) / (u ^ 2 + v ^ 2) := by
          rw [hyb, Complex.div_im]
          have hns : Complex.normSq ⟨u, v⟩ = u ^ 2 + v ^ 2 := by simp [Complex.normSq_apply, sq]
          rw [hns]; simp; ring
        have hgtA : A < (c / (y - b)).im := by
          rw [hdiv_im, lt_div_iff₀ hns_pos]; linarith
        simp only [x, Complex.add_im]; linarith
      apply hne x y hx_im hy_im
      dsimp only [x]; rw [add_sub_cancel_left, div_mul_cancel₀ _ hyb_ne, sub_self]
    -- First deduce `0 ≤ 2 * A * B + c.re` (and when `A = 0`, `c.im = 0 ∧ 0 ≤ c.re`)!
    rcases eq_or_lt_of_le hA with hA0 | hA_pos
    · have hc_im0 : c.im = 0 := by
        by_contra hne_im
        have h1 := hquad (-(c.re * (B + 1)) / c.im + c.im) (B + 1) (by linarith)
        rw [← hA0, zero_mul] at h1
        have h2 : c.im * (-(c.re * (B + 1)) / c.im + c.im) - c.re * (B + 1) = c.im ^ 2 - 2 * c.re * (B + 1) := by
          field_simp [hne_im]; ring
        -- Even simpler: pick `u = (|c.re * (B + 1)| + 1) / c.im`!
        have h3 := hquad ((|c.re * (B + 1)| + 1) / c.im) (B + 1) (by linarith)
        rw [← hA0, zero_mul] at h3
        have h4 : c.im * ((|c.re * (B + 1)| + 1) / c.im) = |c.re * (B + 1)| + 1 :=
          mul_div_cancel₀ _ hne_im
        rw [h4] at h3
        linarith [le_abs_self (c.re * (B + 1))]
      have hc_re_nn : 0 ≤ c.re := by
        have h1 := hquad 0 (B + 1) (by linarith)
        rw [← hA0, zero_mul, mul_zero, zero_sub] at h1
        nlinarith [hB]
      have hnorm : ‖c‖ = c.re := by
        rw [Complex.norm_def, Complex.normSq_apply, hc_im0, mul_zero, add_zero, ← sq,
            Real.sqrt_sq hc_re_nn]
      rw [hnorm, ← hA0]; linarith
    · -- `A > 0`: plug in `u = c.im / (2 * A)` for every `v > B`!
      have hpoly : ∀ v : ℝ, B < v → 0 ≤ 4 * A ^ 2 * v ^ 2 + 4 * A * c.re * v - c.im ^ 2 := by
        intro v hv
        have h1 := hquad (c.im / (2 * A)) v hv
        have h2 : A * ((c.im / (2 * A)) ^ 2 + v ^ 2) - (c.im * (c.im / (2 * A)) - c.re * v) =
            (4 * A ^ 2 * v ^ 2 + 4 * A * c.re * v - c.im ^ 2) / (4 * A) := by
          field_simp [ne_of_gt hA_pos]; ring
        have h3 : 0 ≤ (4 * A ^ 2 * v ^ 2 + 4 * A * c.re * v - c.im ^ 2) / (4 * A) := by linarith
        exact (div_nonneg_iff.mp h3).resolve_right (fun h => by linarith) |>.1
      have hpoly_B : 0 ≤ 4 * A ^ 2 * B ^ 2 + 4 * A * c.re * B - c.im ^ 2 := by
        have hcont : Continuous (fun v : ℝ => 4 * A ^ 2 * v ^ 2 + 4 * A * c.re * v - c.im ^ 2) := by
          fun_prop
        have hT : Filter.Tendsto (fun v : ℝ => 4 * A ^ 2 * v ^ 2 + 4 * A * c.re * v - c.im ^ 2)
            (nhdsWithin B (Set.Ioi B)) (nhds (4 * A ^ 2 * B ^ 2 + 4 * A * c.re * B - c.im ^ 2)) :=
          hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        exact ge_of_tendsto hT (by filter_upwards [self_mem_nhdsWithin] with v hv; exact hpoly v hv)
      have hpos_sum : 0 ≤ 2 * A * B + c.re := by
        by_contra hlt; push Not at hlt
        -- Plug `u = 0` and `v = B + ε` with `0 < ε` small enough that `A * (B + ε) + c.re < 0`!
        let ε : ℝ := -(2 * A * B + c.re) / (2 * A)
        have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
        have h1 := hquad 0 (B + ε) (by linarith)
        have hBv : 0 < B + ε := by linarith
        have hneg : A * (B + ε) + c.re < 0 := by
          have : A * (B + ε) + c.re = A * B + A * ε + c.re := by ring
          have hAε : A * ε = -(2 * A * B + c.re) / 2 := by
            dsimp only [ε]; field_simp [ne_of_gt hA_pos]
          linarith [mul_nonneg (le_of_lt hA_pos) hB]
        nlinarith
      have hsq : ‖c‖ ^ 2 ≤ (2 * A * B + c.re) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith
      have hnorm_le : ‖c‖ ≤ 2 * A * B + c.re := by
        nlinarith [norm_nonneg c]
      linarith
  · -- Converse (2-line Cauchy–Schwarz!):
    rintro ⟨hA, hB, hle⟩ x y hx hy h0
    have heq : (x - a) * (y - b) = c := sub_eq_zero.mp h0
    set u := (x - a).re
    set v := (x - a).im
    set s := (y - b).re
    set t := (y - b).im
    have hv : A < v := by simp only [v, Complex.sub_im, A]; linarith
    have ht : B < t := by simp only [t, Complex.sub_im, B]; linarith
    have hcre : c.re = u * s - v * t := by
      rw [← heq, Complex.mul_re]
    have hnorm_ge : u * s + v * t ≤ ‖c‖ := by
      have hsq : (u * s + v * t) ^ 2 ≤ ‖c‖ ^ 2 := by
        rw [← heq, norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm,
            Complex.normSq_apply, Complex.normSq_apply]
        nlinarith [sq_nonneg (u * t - v * s)]
      nlinarith [norm_nonneg c]
    have hvt : 2 * A * B < 2 * v * t := by nlinarith
    linarith

/-- **3-Line Elementary Proof of Borcea–Brändén–Liggett's 2-Variable Transposition Preserver**:
If a complex multiaffine polynomial `g(x, y) = A + B x + C y + D x y` is nonzero on `ℍ × ℍ`,
then for every `p ∈ [0, 1]`, `(1 - p) g(x, y) + p g(y, x)` is nonzero on `ℍ × ℍ`! -/
private lemma bivar_transposition_preserves_uhp (A0 B0 C0 D0 : ℂ)
    (hne : ∀ x y : ℂ, 0 < x.im → 0 < y.im → A0 + B0 * x + C0 * y + D0 * x * y ≠ 0)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {x y : ℂ} (hx : 0 < x.im) (hy : 0 < y.im) :
    ((1 - p : ℝ) : ℂ) * (A0 + B0 * x + C0 * y + D0 * x * y) +
      (p : ℂ) * (A0 + B0 * y + C0 * x + D0 * y * x) ≠ 0 := by
  by_cases hD : D0 = 0
  · subst hD
    let x' : ℂ := ((1 - p : ℝ) : ℂ) * x + (p : ℂ) * y
    let y' : ℂ := (p : ℂ) * x + ((1 - p : ℝ) : ℂ) * y
    have hconv : ((1 - p : ℝ) : ℂ) * (A0 + B0 * x + C0 * y + 0 * x * y) +
        (p : ℂ) * (A0 + B0 * y + C0 * x + 0 * y * x) =
        A0 + B0 * x' + C0 * y' + 0 * x' * y' := by
      dsimp only [x', y']
      simp only [Complex.ofReal_sub, Complex.ofReal_one]; ring
    rw [hconv]
    apply hne x' y'
    · simp only [x', Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rcases eq_or_lt_of_le hp0 with rfl | hp_pos
      · linarith
      · have h1 : 0 ≤ (1 - p) * x.im := mul_nonneg (by linarith) (le_of_lt hx)
        have h2 : 0 < p * y.im := mul_pos hp_pos hy
        linarith
    · simp only [y', Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rcases eq_or_lt_of_le hp0 with rfl | hp_pos
      · linarith
      · have h1 : 0 < p * x.im := mul_pos hp_pos hx
        have h2 : 0 ≤ (1 - p) * y.im := mul_nonneg (by linarith) (le_of_lt hy)
        linarith
  · -- Divide by `D0 ≠ 0`: `g(u, v) / D0 = (u - a)(v - b) - c`!
    let a : ℂ := -C0 / D0
    let b : ℂ := -B0 / D0
    let c : ℂ := a * b - A0 / D0
    have hfactor : ∀ u v : ℂ, A0 + B0 * u + C0 * v + D0 * u * v = D0 * ((u - a) * (v - b) - c) := by
      intro u v; dsimp only [a, b, c]; field_simp [hD]; ring
    have hstab : ∀ u v : ℂ, 0 < u.im → 0 < v.im → (u - a) * (v - b) - c ≠ 0 := fun u v hu hv h0 =>
      hne u v hu hv (by rw [hfactor u v, h0, mul_zero])
    obtain ⟨hA, hB, hle⟩ := (bivar_quad_stable_iff a b c).mp hstab
    let ap : ℂ := ((1 - p : ℝ) : ℂ) * a + (p : ℂ) * b
    let bp : ℂ := (p : ℂ) * a + ((1 - p : ℝ) : ℂ) * b
    let cp : ℂ := c + ((p * (1 - p) : ℝ) : ℂ) * (a - b) ^ 2
    have htrans_fac :
        ((1 - p : ℝ) : ℂ) * (A0 + B0 * x + C0 * y + D0 * x * y) +
          (p : ℂ) * (A0 + B0 * y + C0 * x + D0 * y * x) =
        D0 * ((x - ap) * (y - bp) - cp) := by
      rw [hfactor x y, hfactor y x]
      dsimp only [ap, bp, cp]
      simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [htrans_fac]
    refine mul_ne_zero hD ?_
    refine (bivar_quad_stable_iff ap bp cp).mpr ⟨?_, ?_, ?_⟩ x y hx hy
    · simp only [ap, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      nlinarith
    · simp only [bp, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      nlinarith
    · -- The 3-line triangle-inequality proof!!
      have hq : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
      have htri : ‖cp‖ ≤ ‖c‖ + (p * (1 - p)) * ‖(a - b) ^ 2‖ := by
        calc ‖cp‖ ≤ ‖c‖ + ‖((p * (1 - p) : ℝ) : ℂ) * (a - b) ^ 2‖ := norm_add_le _ _
          _ = ‖c‖ + (p * (1 - p)) * ‖(a - b) ^ 2‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq]
      have hre_cp : cp.re = c.re + (p * (1 - p)) * ((a - b) ^ 2).re := by
        simp [cp]
      have hsq_diff : ‖(a - b) ^ 2‖ - ((a - b) ^ 2).re = 2 * ((-a.im) - (-b.im)) ^ 2 := by
        rw [norm_pow, Complex.sq_norm, Complex.normSq_apply, sq, Complex.mul_re]
        simp only [Complex.sub_re, Complex.sub_im]; ring
      have hAp : -ap.im = (1 - p) * (-a.im) + p * (-b.im) := by
        simp only [ap, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        ring
      have hBp : -bp.im = p * (-a.im) + (1 - p) * (-b.im) := by
        simp only [bp, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        ring
      rw [hAp, hBp, hre_cp]
      nlinarith [htri, hle, hsq_diff]

/-- **Borcea–Brändén–Liggett (2009) Symmetric Exclusion Process Theorem**:
Every lazy transposition step `sepStep i j p` (`0 ≤ p ≤ 1`) preserves `IsHomogeneousSR d`. -/
theorem sep_step_preserves_isHomogeneousSR {N d : ℕ} (i j : Fin N) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (μ : Finset (Fin N) → ℝ) (hSR : IsHomogeneousSR d μ) :
    IsHomogeneousSR d (sepStep i j p μ) := by
  constructor
  · intro T hT
    dsimp only [sepStep]
    have hT' : T.map (Equiv.swap i j).toEmbedding ∈ (Finset.univ : Finset (Fin N)).powersetCard d := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hT).2]⟩
    exact add_nonneg (mul_nonneg (by linarith) (hSR.1 T hT)) (mul_nonneg hp0 (hSR.1 _ hT'))
  · intro z hz
    by_cases hij : i = j
    · subst hij
      have heq : sepStep i i p μ = μ := by
        funext T; dsimp only [sepStep]; simp; ring
      rw [heq]; exact hSR.2 z hz
    · -- Express `srPoly d (sepStep i j p μ) z = (1 - p) * srPoly d μ z + p * srPoly d μ (z ∘ swap i j)`
      -- and decompose `srPoly d μ` as `A0 + B0 * x + C0 * y + D0 * x * y` in `(z i, z j)`!
      let P := (Finset.univ : Finset (Fin N)).powersetCard d
      let A0 : ℂ := ∑ T ∈ P, if i ∉ T ∧ j ∉ T then (μ T : ℂ) * ∏ k ∈ T, z k else 0
      let B0 : ℂ := ∑ T ∈ P, if i ∈ T ∧ j ∉ T then (μ T : ℂ) * ∏ k ∈ T.erase i, z k else 0
      let C0 : ℂ := ∑ T ∈ P, if i ∉ T ∧ j ∈ T then (μ T : ℂ) * ∏ k ∈ T.erase j, z k else 0
      let D0 : ℂ := ∑ T ∈ P, if i ∈ T ∧ j ∈ T then (μ T : ℂ) * ∏ k ∈ (T.erase i).erase j, z k else 0
      have hdecomp (x y : ℂ) :
          srPoly d μ (fun k => if k = i then x else if k = j then y else z k) =
          A0 + B0 * x + C0 * y + D0 * x * y := by
        let w : Fin N → ℂ := fun k => if k = i then x else if k = j then y else z k
        change ∑ T ∈ P, (μ T : ℂ) * ∏ k ∈ T, w k = A0 + B0 * x + C0 * y + D0 * x * y
        dsimp only [A0, B0, C0, D0]
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun T _ => ?_
        by_cases hiT : i ∈ T <;> by_cases hjT : j ∈ T
        · have hj_er : j ∈ T.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hjT⟩
          have hprod : (∏ k ∈ T, w k) = x * y * ∏ k ∈ (T.erase i).erase j, z k := by
            rw [← Finset.mul_prod_erase T w hiT, ← Finset.mul_prod_erase (T.erase i) w hj_er]
            have hwi : w i = x := by simp [w]
            have hwj : w j = y := by simp [w, Ne.symm hij]
            rw [hwi, hwj, ← mul_assoc]
            congr 1
            refine Finset.prod_congr rfl fun k hk => ?_
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [w, hki, hkj]
          simp only [hiT, hjT, not_true_eq_false, and_self, and_false, false_and, ↓reduceIte,
            zero_mul, zero_add, add_zero, hprod]; ring
        · have hprod : (∏ k ∈ T, w k) = x * ∏ k ∈ T.erase i, z k := by
            rw [← Finset.mul_prod_erase T w hiT]
            have hwi : w i = x := by simp [w]
            rw [hwi]; congr 1
            refine Finset.prod_congr rfl fun k hk => ?_
            have hki : k ≠ i := (Finset.mem_erase.mp hk).1
            have hkj : k ≠ j := fun h => hjT (h ▸ Finset.mem_of_mem_erase hk)
            simp [w, hki, hkj]
          simp only [hiT, hjT, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
            ↓reduceIte, zero_mul, zero_add, add_zero, hprod]; ring
        · have hprod : (∏ k ∈ T, w k) = y * ∏ k ∈ T.erase j, z k := by
            rw [← Finset.mul_prod_erase T w hjT]
            have hwj : w j = y := by simp [w, Ne.symm hij]
            rw [hwj]; congr 1
            refine Finset.prod_congr rfl fun k hk => ?_
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hki : k ≠ i := fun h => hiT (h ▸ Finset.mem_of_mem_erase hk)
            simp [w, hki, hkj]
          simp only [hiT, hjT, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
            ↓reduceIte, zero_mul, zero_add, add_zero, hprod]; ring
        · have hprod : (∏ k ∈ T, w k) = ∏ k ∈ T, z k := by
            refine Finset.prod_congr rfl fun k hk => ?_
            have hki : k ≠ i := fun h => hiT (h ▸ hk)
            have hkj : k ≠ j := fun h => hjT (h ▸ hk)
            simp [w, hki, hkj]
          simp only [hiT, hjT, not_false_eq_true, and_self, and_false, false_and,
            ↓reduceIte, zero_mul, add_zero, hprod]
      have hsr_step : srPoly d (sepStep i j p μ) z =
          ((1 - p : ℝ) : ℂ) * (A0 + B0 * z i + C0 * z j + D0 * z i * z j) +
          (p : ℂ) * (A0 + B0 * z j + C0 * z i + D0 * z j * z i) := by
        have h1 : A0 + B0 * z i + C0 * z j + D0 * z i * z j = srPoly d μ z := by
          rw [← hdecomp (z i) (z j)]
          congr 1; funext k
          by_cases hki : k = i
          · subst hki; simp
          · by_cases hkj : k = j
            · subst hkj; simp [hki]
            · simp [hki, hkj]
        have h2 : A0 + B0 * z j + C0 * z i + D0 * z j * z i = srPoly d μ (fun k => z (Equiv.swap i j k)) := by
          rw [← hdecomp (z j) (z i)]
          congr 1; funext k
          by_cases hki : k = i
          · subst hki; simp
          · by_cases hkj : k = j
            · subst hkj; simp [Ne.symm hij]
            · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
        rw [h1, h2]
        unfold srPoly sepStep
        simp only [Complex.ofReal_add, Complex.ofReal_mul, add_mul, Finset.sum_add_distrib,
          Finset.mul_sum, mul_assoc]
        congr 1
        refine Finset.sum_bij (fun T _ => T.map (Equiv.swap i j).toEmbedding)
          (fun T hT => Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hT).2]⟩)
          (fun T₁ _ T₂ _ h => by
            ext x
            have := Finset.ext_iff.mp h (Equiv.swap i j x)
            simpa [Finset.mem_map] using this)
          (fun T' hT' => ⟨T'.map (Equiv.swap i j).toEmbedding,
            Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hT').2]⟩,
            by ext x; simp⟩)
          (fun T _ => by
            rw [Finset.prod_map]; simp only [Equiv.toEmbedding_apply, Equiv.swap_apply_self])
      rw [hsr_step]
      refine bivar_transposition_preserves_uhp A0 B0 C0 D0 (fun x y hx hy => ?_) hp0 hp1 (hz i) (hz j)
      rw [← hdecomp x y]
      exact hSR.2 _ fun k => by split_ifs <;> first | exact hx | exact hy | exact hz k

/-- Deterministic singleton `δ_{T₀}` (a single `d`-element subset) is `IsHomogeneousSR d`. -/
theorem singleton_isHomogeneousSR {N d : ℕ} (T₀ : Finset (Fin N)) (hT₀ : T₀.card = d) :
    IsHomogeneousSR d (fun T => if T = T₀ then 1 else 0) := by
  constructor
  · intro T _; dsimp only; split_ifs <;> norm_num
  · intro z hz
    unfold srPoly
    rw [Finset.sum_eq_single T₀]
    · simp only [↓reduceIte, Complex.ofReal_one, one_mul]
      exact Finset.prod_ne_zero_iff.mpr fun i _ h0 => by
        have := hz i; rw [h0, Complex.zero_im] at this; exact lt_irrefl 0 this
    · intro T _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT₀⟩) h

/-- **Iterated Symmetric Exclusion Process (SEP)**:
Applying any sequence of lazy transpositions `steps : List (Fin N × Fin N × ℝ)` (with `0 ≤ p ≤ 1`)
to any homogeneous Strongly Rayleigh measure (in particular, a deterministic starting state `δ_{T₀}`)
yields a homogeneous Strongly Rayleigh measure — hence satisfies full block-count CNA under
both lower cutoff (`T ∩ R ≠ ∅`) and upper cutoff (`R ⊄ T`)! -/
def sepChain {N : ℕ} (steps : List (Fin N × Fin N × ℝ)) (μ : Finset (Fin N) → ℝ) :
    Finset (Fin N) → ℝ :=
  steps.foldl (fun acc s => sepStep s.1 s.2.1 s.2.2 acc) μ

theorem sepChain_preserves_isHomogeneousSR {N d : ℕ} (steps : List (Fin N × Fin N × ℝ))
    (hsteps : ∀ s ∈ steps, 0 ≤ s.2.2 ∧ s.2.2 ≤ 1)
    (μ : Finset (Fin N) → ℝ) (hSR : IsHomogeneousSR d μ) :
    IsHomogeneousSR d (sepChain steps μ) := by
  induction steps generalizing μ with
  | nil => exact hSR
  | cons s rest ih =>
    have hs := hsteps s (List.mem_cons_self ..)
    exact ih (fun t ht => hsteps t (List.mem_cons_of_mem s ht))
      (sepStep s.1 s.2.1 s.2.2 μ) (sep_step_preserves_isHomogeneousSR s.1 s.2.1 hs.1 hs.2 μ hSR)

/-- **Corollary: Full Block-Count CNA for the Symmetric Exclusion Process under Lower Cutoff**:
Starting from any deterministic `d`-particle configuration `T₀` and running any sequence of
lazy transpositions, the resulting (in general non-determinantal!) SEP distribution satisfies
`Cov(f(|T ∩ U|), g(|T ∩ V|) | T ∩ R ≠ ∅) ≤ 0` for all disjoint blocks `U, V, R` and all
nondecreasing `f, g : ℕ → ℝ`! -/
theorem sep_lower_cutoff_block_cna {N d : ℕ} (T₀ : Finset (Fin N)) (hT₀ : T₀.card = d)
    (steps : List (Fin N × Fin N × ℝ)) (hsteps : ∀ s ∈ steps, 0 ≤ s.2.2 ∧ s.2.2 ≤ 1)
    (U V R S : Finset (Fin N))
    (hUV : Disjoint U V) (hUR : Disjoint U R) (hUS : Disjoint U S)
    (hVR : Disjoint V R) (hVS : Disjoint V S) (hRS : Disjoint R S)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (f g : ℕ → ℝ) (hf : Monotone f) (hg : Monotone g) :
    let μ := sepChain steps (fun T => if T = T₀ then 1 else 0)
    let wS : Finset (Fin N) → ℝ := fun T =>
      if T ⊆ U ∪ V ∪ R ∪ S then (if Disjoint T R then α else 1) else 0
    let P := (Finset.univ : Finset (Fin N)).powersetCard d
    (∑ T ∈ P, μ T * wS T) * (∑ T ∈ P, μ T * wS T * f (T ∩ U).card * g (T ∩ V).card) ≤
    (∑ T ∈ P, μ T * wS T * f (T ∩ U).card) * (∑ T ∈ P, μ T * wS T * g (T ∩ V).card) :=
  stronglyRayleigh_lower_cutoff_block_cna _
    (sepChain_preserves_isHomogeneousSR steps hsteps _ (singleton_isHomogeneousSR T₀ hT₀))
    U V R S hUV hUR hUS hVR hVS hRS hα0 hα1 f g hf hg

end IntervalUrns.StronglyRayleighGlobalCNA
