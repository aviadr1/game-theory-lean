import research.SequentialTruncation.WindowTables

/-! RR2 for two counts under any number of short windows and full-block exclusions. -/

namespace Trunc

open scoped BigOperators
open IntervalUrns IntervalUrns.Conjectures
open IntervalUrns.MobiusRayleighContraction
open IntervalUrns.RealStablePolyaSchur
open IntervalUrns.StronglyRayleighTruncation
open IntervalUrns.StronglyRayleighGlobalCNA
open IntervalUrns.StronglyRayleighGoldmanAllKMultiProbe

/-- Joint table of `|T ∩ F u|` and `|T ∩ F v|`, when each `F s`, `s ∈ S`, has its count in
`[lo s, hi s]` and no `F r`, `r ∈ g`, is contained in `T`. -/
def table {M n : ℕ} (d : ℕ) (μ : Finset (Fin M) → ℝ) (F : Fin n → Finset (Fin M))
    (u v : Fin n) (S g : Finset (Fin n)) (lo hi : Fin n → ℕ) (i j : ℕ) : ℝ :=
  ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
    if ((T ∩ F u).card = i ∧ (T ∩ F v).card = j) ∧
      (∀ s ∈ S, lo s ≤ (T ∩ F s).card ∧ (T ∩ F s).card ≤ hi s) ∧ (∀ r ∈ g, ¬ F r ⊆ T)
    then μ T else 0

lemma table_nonneg {M n d : ℕ} {μ : Finset (Fin M) → ℝ} (hSR : IsHomogeneousSR d μ)
    (F : Fin n → Finset (Fin M)) (u v : Fin n) (S g : Finset (Fin n)) (lo hi : Fin n → ℕ)
    (i j : ℕ) : 0 ≤ table d μ F u v S g lo hi i j :=
  Finset.sum_nonneg fun T hT => by split_ifs; exacts [hSR.1 T hT, le_rfl]

theorem table_rr2_base {M n d : ℕ} {μ : Finset (Fin M) → ℝ} (hSR : IsHomogeneousSR d μ)
    (F : Fin n → Finset (Fin M)) (hF : ∀ r s, r ≠ s → Disjoint (F r) (F s))
    (u v : Fin n) (huv : u ≠ v) (g : Finset (Fin n)) (hu : u ∉ g) (hv : v ∉ g)
    (lo hi : Fin n → ℕ) : RR2 (table d μ F u v ∅ g lo hi) := by
  classical
  by_cases hdM : M < d
  · intro i₁ i₂ j₁ j₂ _ _
    have h0 : ∀ i j, table d μ F u v ∅ g lo hi i j = 0 := by
      intro i j
      unfold table
      rw [Finset.powersetCard_eq_empty.mpr (by simpa using hdM), Finset.sum_empty]
    simp [h0]
  push Not at hdM
  let R : Fin n → Finset (Fin M) := fun r => if r ∈ g then F r else ∅
  let α : Fin n → ℝ := fun r => if r ∈ g then 0 else 1
  let η := subsetToBool (M - d) (fun T => μ (Finset.univ \ T))
  have hη : IsStronglyRayleigh M η :=
    isStronglyRayleigh_subsetToBool (isHomogeneousSR_complement hdM μ hSR)
  have hdisj : ∀ w, w ∉ g → ∀ r, Disjoint (F w) (R r) := by
    intro w hw r
    dsimp only [R]
    split_ifs with h
    · exact hF w r (fun h' => hw (h' ▸ h))
    · exact Finset.disjoint_empty_right _
  have hmain := stronglyRayleigh_all_k_pf2_multiProbe_rr2 hη (hF u v huv) (hdisj u hu) (hdisj v hv)
    (R := R) (α := α)
    (by
      intro r s hrs
      dsimp only [R]
      split_ifs
      · exact hF r s hrs
      all_goals simp)
    (by intro r; dsimp only [α]; split_ifs <;> norm_num)
  have hentry : ∀ i j, i ≤ (F u).card → j ≤ (F v).card →
      table d μ F u v ∅ g lo hi i j =
        allKMultiEntry η (F u) (F v) R α ((F u).card - i) ((F v).card - j) := by
    intro i j hi' hj'
    unfold table allKMultiEntry
    rw [← sum_card_eq_real, ← (cosuppEquiv M).symm.sum_comp]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hval : ∀ x, ((cosuppEquiv M).symm T x = true) ↔ x ∉ T := by
      intro x; simp [cosuppEquiv]
    have hcnt : ∀ A : Finset (Fin M),
        (A.filter fun x => (cosuppEquiv M).symm T x = true).card + (T ∩ A).card = A.card := by
      intro A
      have h1 := Finset.card_filter_add_card_filter_not (s := A) (fun x => x ∈ T)
      have h2 : (A.filter fun x => (cosuppEquiv M).symm T x = true) = A.filter fun x => ¬ x ∈ T :=
        Finset.filter_congr fun x _ => hval x
      have h3 : T ∩ A = A.filter fun x => x ∈ T := by
        ext x; simp [and_comm]
      rw [h2, h3]; omega
    have hηT : η ((cosuppEquiv M).symm T) = if T.card = d then μ T else 0 := by
      dsimp only [η]
      unfold subsetToBool
      have h2 : (Finset.univ.filter fun x => (cosuppEquiv M).symm T x = true) = Finset.univ \ T := by
        ext x; simp [hval]
      have hTM : T.card ≤ M := by simpa using Finset.card_le_univ T
      dsimp only
      rw [h2, Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ,
        Fintype.card_fin, show Finset.univ \ (Finset.univ \ T) = T by ext x; simp]
      by_cases h : T.card = d
      · rw [ite_eq_left (by omega), ite_eq_left h]
      · rw [ite_eq_right (by omega), ite_eq_right h]
    have hprod : (∏ r : Fin n, if ∃ x ∈ R r, (cosuppEquiv M).symm T x = true then (1 : ℝ) else α r) =
        if ∀ r ∈ g, ¬ F r ⊆ T then 1 else 0 := by
      split_ifs with h
      · refine Finset.prod_eq_one fun r _ => ?_
        by_cases hr : r ∈ g
        · rw [ite_eq_left]
          obtain ⟨x, hx, hxT⟩ := Finset.not_subset.mp (h r hr)
          exact ⟨x, by simpa [R, hr] using hx, (hval x).mpr hxT⟩
        · split_ifs <;> simp [α, hr]
      · push Not at h
        obtain ⟨r, hr, hrT⟩ := h
        refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
        rw [ite_eq_right]
        · simp [α, hr]
        · rintro ⟨x, hx, hxT⟩
          exact (hval x).mp hxT (hrT (by simpa [R, hr] using hx))
    unfold allKTilted
    rw [hηT, hprod]
    have hA := hcnt (F u)
    have hB := hcnt (F v)
    have hiff : ((F u).filter fun x => (cosuppEquiv M).symm T x = true).card = (F u).card - i ∧
        ((F v).filter fun x => (cosuppEquiv M).symm T x = true).card = (F v).card - j ↔
        (T ∩ F u).card = i ∧ (T ∩ F v).card = j := by
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
    simp only [hiff]
    by_cases h1 : (T ∩ F u).card = i ∧ (T ∩ F v).card = j <;>
      by_cases h2 : ∀ r ∈ g, ¬ F r ⊆ T <;> by_cases h3 : T.card = d <;> simp [h1, h2, h3]
  intro i₁ i₂ j₁ j₂ hii hjj
  by_cases hbig : (F u).card < i₂ ∨ (F v).card < j₂
  · have h0 : table d μ F u v ∅ g lo hi i₂ j₂ = 0 := by
      unfold table
      refine Finset.sum_eq_zero fun T _ => ite_eq_right ?_
      rintro ⟨⟨h1, h2⟩, _⟩
      have h3 := Finset.card_le_card (Finset.inter_subset_right (s₁ := T) (s₂ := F u))
      have h4 := Finset.card_le_card (Finset.inter_subset_right (s₁ := T) (s₂ := F v))
      omega
    rw [h0, mul_zero]
    exact mul_nonneg (table_nonneg hSR ..) (table_nonneg hSR ..)
  · push Not at hbig
    rw [hentry i₁ j₁ (by omega) (by omega), hentry i₂ j₂ (by omega) (by omega),
      hentry i₁ j₂ (by omega) (by omega), hentry i₂ j₁ (by omega) (by omega)]
    have h := hmain ((F u).card - i₂) ((F u).card - i₁) ((F v).card - j₂) ((F v).card - j₁)
      (by omega) (by omega)
    linarith

/-- **RR2 under short windows and full-block exclusions.** -/
theorem table_rr2 {n : ℕ} (u v : Fin n) (huv : u ≠ v) (g : Finset (Fin n)) (hu : u ∉ g)
    (hv : v ∉ g) (lo hi : Fin n → ℕ) (S : Finset (Fin n)) (huS : u ∉ S) (hvS : v ∉ S)
    (hSg : Disjoint S g) (hw : ∀ s ∈ S, hi s ≤ lo s + 1) :
    ∀ {M d : ℕ} {μ : Finset (Fin M) → ℝ}, IsHomogeneousSR d μ →
      ∀ F : Fin n → Finset (Fin M), (∀ r s, r ≠ s → Disjoint (F r) (F s)) →
        RR2 (table d μ F u v S g lo hi) := by
  classical
  induction S using Finset.induction with
  | empty => intro M d μ hSR F hF; exact table_rr2_base hSR F hF u v huv g hu hv lo hi
  | insert s S hsS ih =>
    intro M d μ hSR F hF
    have hus : u ≠ s := fun h => huS (h ▸ Finset.mem_insert_self _ _)
    have hvs : v ≠ s := fun h => hvS (h ▸ Finset.mem_insert_self _ _)
    have hsg : s ∉ g := Finset.disjoint_left.mp hSg (Finset.mem_insert_self _ _)
    let φ : ℕ → ℕ → Finset (Fin M) → ℝ := fun i j T =>
      if ((T ∩ F u).card = i ∧ (T ∩ F v).card = j) ∧
        (∀ s ∈ S, lo s ≤ (T ∩ F s).card ∧ (T ∩ F s).card ≤ hi s) ∧ (∀ r ∈ g, ¬ F r ⊆ T)
      then 1 else 0
    have hsplit : ∀ i j, table d μ F u v (insert s S) g lo hi i j =
        ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
          if lo s ≤ (T ∩ F s).card ∧ (T ∩ F s).card ≤ hi s then μ T * φ i j T else 0 := by
      intro i j
      unfold table
      refine Finset.sum_congr rfl fun T _ => ?_
      dsimp only [φ]
      simp only [Finset.forall_mem_insert]
      by_cases h1 : lo s ≤ (T ∩ F s).card ∧ (T ∩ F s).card ≤ hi s
      · simp only [h1, and_self, true_and, ite_true, mul_ite, mul_one, mul_zero]
      · simp only [h1, false_and, and_false, ite_false]
    have hint : ∀ r, r ≠ s → ∀ T : Finset (Fin M), T ∩ (F s)ᶜ ∩ F r = T ∩ F r := by
      intro r hr T
      ext x
      simp only [Finset.mem_inter, Finset.mem_compl]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, Finset.disjoint_left.mp (hF r s hr) h2⟩, h2⟩
    have hsub : ∀ r, r ≠ s → ∀ T : Finset (Fin M), F r ⊆ T ∩ (F s)ᶜ ↔ F r ⊆ T := by
      intro r hr T
      rw [Finset.subset_inter_iff, and_iff_left]
      exact fun x hx => Finset.mem_compl.mpr (Finset.disjoint_left.mp (hF r s hr) hx)
    have hφ : ∀ i j T, φ i j (T ∩ (F s)ᶜ) = φ i j T := by
      intro i j T
      dsimp only [φ]
      rw [hint u hus, hint v hvs]
      refine if_congr (and_congr Iff.rfl (and_congr ?_ ?_)) rfl rfl
      · exact forall₂_congr fun t ht => by rw [hint t (fun h => hsS (h ▸ ht))]
      · exact forall₂_congr fun r hr => by rw [hsub r (fun h => hsg (h ▸ hr))]
    rcases elim_window hSR (F s) (lo s) (hi s) (hw s (Finset.mem_insert_self _ _)) with
      h0 | ⟨M', d', ν, e, hν, hsum⟩
    · intro i₁ i₂ j₁ j₂ _ _
      have hz : ∀ i j, table d μ F u v (insert s S) g lo hi i j = 0 := by
        intro i j
        rw [hsplit]
        refine Finset.sum_eq_zero fun T hT => ?_
        split_ifs with h
        · rw [h0 T hT h, zero_mul]
        · rfl
      simp [hz]
    · have heq : table d μ F u v (insert s S) g lo hi =
          table d' ν (fun r => (F r).map e) u v S g lo hi := by
        funext i j
        rw [hsplit, hsum _ (hφ i j)]
        unfold table
        refine Finset.sum_congr rfl fun T _ => ?_
        dsimp only [φ]
        simp only [card_inter_map, map_subset_iff_pre, mul_ite, mul_one, mul_zero]
      rw [heq]
      exact ih (fun h => huS (Finset.mem_insert_of_mem h))
        (fun h => hvS (Finset.mem_insert_of_mem h))
        (Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hSg)
        (fun t ht => hw t (Finset.mem_insert_of_mem ht)) hν _ fun r t hrt => (Finset.disjoint_map e).mpr (hF r t hrt)

end Trunc
