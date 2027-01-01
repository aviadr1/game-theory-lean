import research.IntervalUrns.StronglyRayleighGoldmanAllKMultiProbe
import research.IntervalUrns.StronglyRayleighTruncation

/-! Bridges, elimination of short windows, Goldman base case, RR2 for all windows. -/

namespace Trunc

open scoped BigOperators Topology
open Filter
open IntervalUrns IntervalUrns.Conjectures
open IntervalUrns.MobiusRayleighContraction
open IntervalUrns.RealStablePolyaSchur
open IntervalUrns.StronglyRayleighTruncation
open IntervalUrns.StronglyRayleighGlobalCNA
open IntervalUrns.StronglyRayleighGoldmanAllKMultiProbe

/-! ### Boolean words and finite sets -/

/-- Words and their supports. -/
def suppEquiv (M : ℕ) : (Fin M → Bool) ≃ Finset (Fin M) where
  toFun ω := Finset.univ.filter fun i => ω i = true
  invFun S := fun i => decide (i ∈ S)
  left_inv ω := by funext i; simp
  right_inv S := by ext i; simp

/-- Words and their zero sets. -/
def cosuppEquiv (M : ℕ) : (Fin M → Bool) ≃ Finset (Fin M) where
  toFun ω := Finset.univ.filter fun i => ω i = false
  invFun S := fun i => decide (i ∉ S)
  left_inv ω := by funext i; cases h : ω i <;> simp [h]
  right_inv S := by ext i; simp

lemma sum_card_eq {M d : ℕ} (F : Finset (Fin M) → ℂ) :
    (∑ T : Finset (Fin M), if T.card = d then F T else 0) =
      ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d, F T := by
  rw [← Finset.sum_filter, Finset.univ_filter_card_eq]

lemma sum_card_eq_real {M d : ℕ} (F : Finset (Fin M) → ℝ) :
    (∑ T : Finset (Fin M), if T.card = d then F T else 0) =
      ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d, F T := by
  rw [← Finset.sum_filter, Finset.univ_filter_card_eq]

lemma srEval_subsetToBool {M d : ℕ} (μ : Finset (Fin M) → ℝ) (z : Fin M → ℂ) :
    (∑ ω : Fin M → Bool, (subsetToBool d μ ω : ℂ) * ∏ i, if ω i then z i else 1) =
      srPoly d μ z := by
  unfold srPoly
  rw [← sum_card_eq, ← (suppEquiv M).sum_comp]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hp : (∏ i, if ω i then z i else 1) = ∏ i ∈ (suppEquiv M) ω, z i := by
    simp only [suppEquiv, Equiv.coe_fn_mk, Finset.prod_filter]
  have hμ : subsetToBool d μ ω =
      if ((suppEquiv M) ω).card = d then μ ((suppEquiv M) ω) else 0 := rfl
  rw [hp, hμ]
  split_ifs <;> simp

lemma srPoly_smul {M d : ℕ} (μ : Finset (Fin M) → ℝ) (c : ℂ) (z : Fin M → ℂ) :
    srPoly d μ (fun i => c * z i) = c ^ d * srPoly d μ z := by
  unfold srPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]
  ring

/-- A homogeneous strongly Rayleigh measure, read as a measure on words. -/
lemma isStronglyRayleigh_subsetToBool {M d : ℕ} {μ : Finset (Fin M) → ℝ}
    (hSR : IsHomogeneousSR d μ) : IsStronglyRayleigh M (subsetToBool d μ) := by
  refine ⟨subsetToBool_nonneg hSR, fun z hz => ?_⟩
  rw [srEval_subsetToBool]
  have hev : ∀ i, ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < (z i).im + ε * (z i).re := by
    intro i
    rcases hz i with h | ⟨h0, h1⟩
    · have hc : Continuous fun ε : ℝ => (z i).im + ε * (z i).re := by fun_prop
      have ht := (hc.tendsto 0).eventually (lt_mem_nhds (a := (0:ℝ)) (by simpa using h))
      exact ht.filter_mono nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [h0, zero_add]; exact mul_pos hε h1
  obtain ⟨ε, hε⟩ := (eventually_all.mpr hev).exists
  have h := hSR.2 (fun i => (1 + ε * Complex.I) * z i) (fun i => by
    have := hε i
    simp only [Complex.mul_im, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.one_im]
    linarith)
  rw [srPoly_smul] at h
  exact (mul_ne_zero_iff.mp h).2

lemma isHomogeneousSR_const_mul {M d : ℕ} {μ : Finset (Fin M) → ℝ} (hSR : IsHomogeneousSR d μ)
    {c : ℝ} (hc : 0 < c) : IsHomogeneousSR d (fun T => c * μ T) := by
  refine ⟨fun S hS => mul_nonneg hc.le (hSR.1 S hS), fun z hz => ?_⟩
  have : srPoly d (fun T => c * μ T) z = (c : ℂ) * srPoly d μ z := by
    unfold srPoly
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by push_cast; ring
  rw [this]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (hSR.2 z hz)

/-! ### Eliminating a window of at most two consecutive values -/

/-- Pull a set back along an embedding of ground sets. -/
def pre {M M' : ℕ} (e : Fin M ↪ Fin M') (T : Finset (Fin M')) : Finset (Fin M) :=
  Finset.univ.filter fun i => e i ∈ T

@[simp] lemma mem_pre {M M' : ℕ} (e : Fin M ↪ Fin M') (T : Finset (Fin M')) (i : Fin M) :
    i ∈ pre e T ↔ e i ∈ T := by simp [pre]

lemma card_inter_map {M M' : ℕ} (e : Fin M ↪ Fin M') (T : Finset (Fin M')) (A : Finset (Fin M)) :
    (T ∩ A.map e).card = (pre e T ∩ A).card := by
  rw [← Finset.card_map e (s := pre e T ∩ A)]
  congr 1
  ext x
  simp only [Finset.mem_inter, Finset.mem_map, pre, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hx, a, ha, rfl⟩; exact ⟨a, ⟨hx, ha⟩, rfl⟩
  · rintro ⟨a, ⟨hx, ha⟩, rfl⟩; exact ⟨hx, a, ha, rfl⟩

lemma map_subset_iff_pre {M M' : ℕ} (e : Fin M ↪ Fin M') (T : Finset (Fin M'))
    (A : Finset (Fin M)) : A.map e ⊆ T ↔ A ⊆ pre e T := by
  simp only [Finset.subset_iff, Finset.mem_map, pre, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h x hx; exact h ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩; exact h hx

lemma slice_sum {M d : ℕ} (μ : Finset (Fin M) → ℝ) (B : Finset (Fin M)) (k : ℕ)
    (φ : Finset (Fin M) → ℝ) :
    (∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
      (if S ⊆ B then sliceMass d μ B S else 0) * φ S) =
    ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
      if (T ∩ B).card = k then μ T * φ (T ∩ B) else 0 := by
  have h1 : ∀ S ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
      (if S ⊆ B then sliceMass d μ B S else 0) * φ S =
      ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
        if T ∩ B = S then μ T * φ (T ∩ B) else 0 := by
    intro S _
    split_ifs with hS
    · unfold sliceMass
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun T _ => ?_
      split_ifs with h
      · rw [h]
      · rw [zero_mul]
    · rw [zero_mul]
      refine (Finset.sum_eq_zero fun T _ => ?_).symm
      rw [ite_eq_right]
      rintro rfl
      exact hS Finset.inter_subset_right
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_powersetCard]

lemma slice_total {M d : ℕ} (μ : Finset (Fin M) → ℝ) (B : Finset (Fin M)) (k : ℕ) :
    (∑ S ∈ B.powersetCard k, sliceMass d μ B S) =
    ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d, if (T ∩ B).card = k then μ T else 0 := by
  have h := slice_sum (d := d) μ B k (fun _ => 1)
  simp only [mul_one] at h
  rw [← h, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext S
  simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]
  tauto

lemma card_inter_compl {M d : ℕ} {T : Finset (Fin M)}
    (hT : T ∈ (Finset.univ : Finset (Fin M)).powersetCard d) (R : Finset (Fin M)) :
    (T ∩ R).card + (T ∩ Rᶜ).card = d := by
  rw [← (Finset.mem_powersetCard.mp hT).2, ← Finset.sdiff_eq_inter_compl]
  exact Finset.card_inter_add_card_sdiff T R

lemma sum_succ_split {M k : ℕ} (F G : Finset (Fin M) → ℝ) :
    (∑ T' ∈ (Finset.univ : Finset (Fin (M + 1))).powersetCard (k + 1),
      if Fin.last M ∈ T' then F (pre Fin.castSuccEmb T') else G (pre Fin.castSuccEmb T')) =
    (∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard k, F S) +
      ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard (k + 1), G S := by
  have hrec : ∀ T' : Finset (Fin (M + 1)),
      T' = (pre Fin.castSuccEmb T').map Fin.castSuccEmb ∪
        (if Fin.last M ∈ T' then {Fin.last M} else ∅) := by
    intro T'
    ext x
    refine Fin.lastCases ?_ (fun y => ?_) x
    · by_cases h : Fin.last M ∈ T' <;> simp [h, Fin.castSucc_ne_last]
    · by_cases h : Fin.last M ∈ T' <;> simp [h, Fin.castSucc_ne_last]
  have hlast : ∀ S : Finset (Fin M), Fin.last M ∉ S.map Fin.castSuccEmb := by
    intro S; simp [Fin.castSucc_ne_last]
  have hpre1 : ∀ S : Finset (Fin M), pre Fin.castSuccEmb (S.map Fin.castSuccEmb) = S := by
    intro S; ext x; simp
  have hpre2 : ∀ S : Finset (Fin M),
      pre Fin.castSuccEmb (insert (Fin.last M) (S.map Fin.castSuccEmb)) = S := by
    intro S; ext x; simp [Fin.castSucc_ne_last]
  rw [Finset.sum_ite]
  congr 1
  · refine Finset.sum_nbij' (fun T' => pre Fin.castSuccEmb T')
      (fun S => insert (Fin.last M) (S.map Fin.castSuccEmb)) ?_ ?_ ?_ ?_ ?_
    · intro T' hT'
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hT'
      have hc := (Finset.mem_powersetCard.mp h1).2
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      have h3 := hrec T'
      rw [ite_eq_left h2] at h3
      rw [h3, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (hlast _)),
        Finset.card_map, Finset.card_singleton] at hc
      omega
    · intro S hS
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        Finset.mem_insert_self _ _⟩
      rw [Finset.card_insert_of_notMem (hlast S), Finset.card_map,
        (Finset.mem_powersetCard.mp hS).2]
    · intro T' hT'
      have h2 := (Finset.mem_filter.mp hT').2
      have h3 := hrec T'
      rw [ite_eq_left h2] at h3
      conv_rhs => rw [h3]
      rw [Finset.union_comm, Finset.insert_eq]
    · intro S _; exact hpre2 S
    · intro T' _; rfl
  · refine Finset.sum_nbij' (fun T' => pre Fin.castSuccEmb T')
      (fun S => S.map Fin.castSuccEmb) ?_ ?_ ?_ ?_ ?_
    · intro T' hT'
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hT'
      have hc := (Finset.mem_powersetCard.mp h1).2
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      have h3 := hrec T'
      rw [ite_eq_right h2, Finset.union_empty] at h3
      rw [h3, Finset.card_map] at hc
      exact hc
    · intro S hS
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hlast S⟩
      rw [Finset.card_map, (Finset.mem_powersetCard.mp hS).2]
    · intro T' hT'
      have h2 := (Finset.mem_filter.mp hT').2
      have h3 := hrec T'
      rw [ite_eq_right h2, Finset.union_empty] at h3
      exact h3.symm
    · intro S _; exact hpre1 S
    · intro T' _; rfl

/-- **Elimination.** Restricting `|T ∩ R|` to at most two consecutive values and forgetting `R`
gives zero, or again a homogeneous strongly Rayleigh measure (with at most one more site). -/
theorem elim_window {M d : ℕ} {μ : Finset (Fin M) → ℝ} (hSR : IsHomogeneousSR d μ)
    (R : Finset (Fin M)) (lo hi : ℕ) (hw : hi ≤ lo + 1) :
    (∀ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
      lo ≤ (T ∩ R).card ∧ (T ∩ R).card ≤ hi → μ T = 0) ∨
    ∃ (M' d' : ℕ) (ν : Finset (Fin M') → ℝ) (e : Fin M ↪ Fin M'), IsHomogeneousSR d' ν ∧
      ∀ φ : Finset (Fin M) → ℝ, (∀ T, φ (T ∩ Rᶜ) = φ T) →
        (∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
          if lo ≤ (T ∩ R).card ∧ (T ∩ R).card ≤ hi then μ T * φ T else 0) =
        ∑ T' ∈ (Finset.univ : Finset (Fin M')).powersetCard d', ν T' * φ (pre e T') := by
  by_cases hzero : ∀ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
      lo ≤ (T ∩ R).card ∧ (T ∩ R).card ≤ hi → μ T = 0
  · exact Or.inl hzero
  right
  push Not at hzero
  obtain ⟨T₀, hT₀, ⟨hlo₀, hhi₀⟩, hμ₀⟩ := hzero
  have hc₀ := card_inter_compl hT₀ R
  have hpos₀ : 0 < μ T₀ := lt_of_le_of_ne (hSR.1 T₀ hT₀) (Ne.symm hμ₀)
  have htot_nn : ∀ k, 0 ≤ ∑ S ∈ Rᶜ.powersetCard k, sliceMass d μ Rᶜ S :=
    fun k => Finset.sum_nonneg fun S _ => sliceMass_nonneg hSR _ _
  have htot_pos : 0 < ∑ S ∈ Rᶜ.powersetCard (T₀ ∩ Rᶜ).card, sliceMass d μ Rᶜ S := by
    rw [slice_total]
    refine Finset.sum_pos' (fun T hT => ?_) ⟨T₀, hT₀, by simpa using hpos₀⟩
    split_ifs
    · exact hSR.1 T hT
    · exact le_rfl
  by_cases hex : hi ≤ lo ∨ d ≤ lo
  · -- one value
    refine ⟨M, d - lo, _, Function.Embedding.refl _,
      homogeneousSR_slice_isHomogeneousSR hSR Rᶜ (d - lo) (by omega) ?_, fun φ hφ => ?_⟩
    · have : d - lo = (T₀ ∩ Rᶜ).card := by omega
      rw [this]; exact htot_pos
    · have hpre : ∀ T : Finset (Fin M), pre (Function.Embedding.refl _) T = T := by
        intro T; ext x; simp
      simp only [hpre]
      rw [slice_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hc := card_inter_compl hT R
      rw [hφ]
      by_cases h : (T ∩ Rᶜ).card = d - lo
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
  · -- two values
    push Not at hex
    obtain ⟨h1, h2⟩ := hex
    have hhi : hi = lo + 1 := by omega
    subst hhi
    obtain ⟨k, hk⟩ : ∃ k, d = lo + 1 + k := ⟨d - (lo + 1), by omega⟩
    have hν₀ : IsHomogeneousSR (k + 1) (truncPairMeasure d μ Rᶜ k) := by
      refine truncationPair_isHomogeneousSR hSR Rᶜ k (by omega) ?_
      have h3 : (T₀ ∩ Rᶜ).card = k ∨ (T₀ ∩ Rᶜ).card = k + 1 := by omega
      rcases h3 with h3 | h3
      · have := htot_nn (k + 1); rw [h3] at htot_pos; linarith
      · have := htot_nn k; rw [h3] at htot_pos; linarith
    let lam : Fin (M + 1) → ℝ := fun x =>
      if x = Fin.last M then ((k + 1 : ℕ) : ℝ) / ((lo + 1 : ℕ) : ℝ) else 1
    have hlam : ∀ x, 0 < lam x := by
      intro x; dsimp only [lam]; split_ifs <;> positivity
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := by positivity
    refine ⟨M + 1, k + 1, _, Fin.castSuccEmb,
      isHomogeneousSR_const_mul (externalField_isHomogeneousSR _ hν₀ lam hlam) hk1,
      fun φ hφ => ?_⟩
    have hprod : ∀ T' : Finset (Fin (M + 1)), (∏ x ∈ T', lam x) =
        if Fin.last M ∈ T' then ((k + 1 : ℕ) : ℝ) / ((lo + 1 : ℕ) : ℝ) else 1 := by
      intro T'
      dsimp only [lam]
      rw [Finset.prod_ite_eq']
    let Φ : Finset (Fin M) → ℝ := fun S => (if S ⊆ Rᶜ then sliceMass d μ Rᶜ S else 0) * φ S
    have hterm : ∀ T' ∈ (Finset.univ : Finset (Fin (M + 1))).powersetCard (k + 1),
        ((k + 1 : ℕ) : ℝ)⁻¹ * (truncPairMeasure d μ Rᶜ k T' * ∏ x ∈ T', lam x) *
          φ (pre Fin.castSuccEmb T') =
        if Fin.last M ∈ T' then (if (pre Fin.castSuccEmb T').card = k then Φ (pre Fin.castSuccEmb T') else 0)
        else (if (pre Fin.castSuccEmb T').card = k + 1 then Φ (pre Fin.castSuccEmb T') else 0) := by
      intro T' _
      rw [hprod]
      have hb : baseSubset T' = pre Fin.castSuccEmb T' := by
        ext x; simp [baseSubset]
      unfold truncPairMeasure
      dsimp only [Φ]
      rw [hb]
      have hdk : d - k = lo + 1 := by omega
      rw [hdk]
      have e1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have e2 : ((lo + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      split_ifs <;> first | (simp; done) | (field_simp; done) | (field_simp; ring_nf; done) | (field_simp; simp; done)
    rw [Finset.sum_congr rfl hterm,
      sum_succ_split (fun S => if S.card = k then Φ S else 0)
        (fun S => if S.card = k + 1 then Φ S else 0)]
    have hs : ∀ q, (∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard q,
        if S.card = q then Φ S else 0) =
        ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
          if (T ∩ Rᶜ).card = q then μ T * φ T else 0 := by
      intro q
      rw [← Finset.sum_congr rfl fun S hS => (ite_eq_left (Finset.mem_powersetCard.mp hS).2).symm]
      rw [slice_sum]
      exact Finset.sum_congr rfl fun T _ => by rw [hφ]
    rw [hs, hs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hc := card_inter_compl hT R
    split_ifs <;> first | omega | simp

end Trunc
