import research.SequentialTruncation.OneCapTables

/-! Short windows, probes and two sites of one group, in the presence of one cap.
The elimination of windows and the probe theorem repeat `ExclusionTables` and `ProbeAssociation` with the cap added. -/

namespace Trunc

open scoped BigOperators
open IntervalUrns IntervalUrns.Conjectures IntervalUrns.CoupConjectures
open IntervalUrns.MobiusRayleighContraction
open IntervalUrns.RealStablePolyaSchur
open IntervalUrns.StronglyRayleighGeneral
open IntervalUrns.StronglyRayleighSynthesis
open IntervalUrns.StronglyRayleighGlobalCNA

/-- Table of two counts under windows on `S`, exclusions on `g` and a cap on `T₀`. -/
def tabC {ι : Type*} {M : ℕ} (d : ℕ) (μ : Finset (Fin M) → ℝ) (F : ι → Finset (Fin M))
    (u v : ι) (S g : Finset ι) (lo hi : ι → ℕ) (T₀ : Finset (Fin M)) (τ : ℕ) (i j : ℕ) : ℝ :=
  ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
    if ((T ∩ F u).card = i ∧ (T ∩ F v).card = j) ∧
      (∀ s ∈ S, lo s ≤ (T ∩ F s).card ∧ (T ∩ F s).card ≤ hi s) ∧ (∀ r ∈ g, ¬ F r ⊆ T) ∧
      (T ∩ T₀).card ≤ τ
    then μ T else 0

lemma tabC_base {ι : Type*} {M d : ℕ} {μ : Finset (Fin M) → ℝ} (hSR : IsHomogeneousSR d μ)
    (F : ι → Finset (Fin M)) (hF : ∀ r s, r ≠ s → Disjoint (F r) (F s))
    (u v : ι) (huv : u ≠ v) (g : Finset ι) (hu : u ∉ g) (hv : v ∉ g) (lo hi : ι → ℕ)
    (T₀ : Finset (Fin M)) (hT : ∀ r, Disjoint T₀ (F r)) (τ : ℕ) :
    RR2 (tabC d μ F u v ∅ g lo hi T₀ τ) := by
  classical
  have h := ctab_rr2 (c := fun T => if T.card = d then μ T else 0) (isStronglyRayleigh_subsetToBool hSR)
    τ (hF u v huv) (hT u).symm (hT v).symm F hF g (fun r _ => hT r)
    (fun r hr => hF u r fun h => hu (h ▸ hr)) (fun r hr => hF v r fun h => hv (h ▸ hr))
  have heq : tabC d μ F u v ∅ g lo hi T₀ τ =
      ctab (fun T => if T.card = d then μ T else 0) (F u) (F v) T₀ τ F g := by
    funext i j
    unfold tabC ctab
    rw [← sum_card_eq_real]
    refine Finset.sum_congr rfl fun T _ => ?_
    unfold Cnd
    by_cases h1 : T.card = d <;> simp [h1, and_comm]
  rw [heq]; exact h

/-- **RR2 under short windows and full-block exclusions.** -/
theorem tabC_rr2 {ι : Type*} [DecidableEq ι] (τ : ℕ) (u v : ι) (huv : u ≠ v) (g : Finset ι) (hu : u ∉ g)
    (hv : v ∉ g) (lo hi : ι → ℕ) (S : Finset ι) (huS : u ∉ S) (hvS : v ∉ S)
    (hSg : Disjoint S g) (hw : ∀ s ∈ S, hi s ≤ lo s + 1) :
    ∀ {M d : ℕ} {μ : Finset (Fin M) → ℝ}, IsHomogeneousSR d μ →
      ∀ F : ι → Finset (Fin M), (∀ r s, r ≠ s → Disjoint (F r) (F s)) →
        ∀ T₀ : Finset (Fin M), (∀ r, Disjoint T₀ (F r)) →
        RR2 (tabC d μ F u v S g lo hi T₀ τ) := by
  classical
  induction S using Finset.induction with
  | empty => intro M d μ hSR F hF T₀ hT; exact tabC_base hSR F hF u v huv g hu hv lo hi T₀ hT τ
  | insert s S hsS ih =>
    intro M d μ hSR F hF T₀ hT
    have hus : u ≠ s := fun h => huS (h ▸ Finset.mem_insert_self _ _)
    have hvs : v ≠ s := fun h => hvS (h ▸ Finset.mem_insert_self _ _)
    have hsg : s ∉ g := Finset.disjoint_left.mp hSg (Finset.mem_insert_self _ _)
    let φ : ℕ → ℕ → Finset (Fin M) → ℝ := fun i j T =>
      if ((T ∩ F u).card = i ∧ (T ∩ F v).card = j) ∧
        (∀ s ∈ S, lo s ≤ (T ∩ F s).card ∧ (T ∩ F s).card ≤ hi s) ∧ (∀ r ∈ g, ¬ F r ⊆ T) ∧ (T ∩ T₀).card ≤ τ
      then 1 else 0
    have hsplit : ∀ i j, tabC d μ F u v (insert s S) g lo hi T₀ τ i j =
        ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
          if lo s ≤ (T ∩ F s).card ∧ (T ∩ F s).card ≤ hi s then μ T * φ i j T else 0 := by
      intro i j
      unfold tabC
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
      refine if_congr (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_))) rfl rfl
      · exact forall₂_congr fun t ht => by rw [hint t (fun h => hsS (h ▸ ht))]
      · exact forall₂_congr fun r hr => by rw [hsub r (fun h => hsg (h ▸ hr))]
      · rw [show T ∩ (F s)ᶜ ∩ T₀ = T ∩ T₀ by
          ext x
          have : x ∈ T₀ → x ∉ F s := fun h => Finset.disjoint_left.mp (hT s) h
          simp only [Finset.mem_inter, Finset.mem_compl]; tauto]
    rcases elim_window hSR (F s) (lo s) (hi s) (hw s (Finset.mem_insert_self _ _)) with
      h0 | ⟨M', d', ν, e, hν, hsum⟩
    · intro i₁ i₂ j₁ j₂ _ _
      have hz : ∀ i j, tabC d μ F u v (insert s S) g lo hi T₀ τ i j = 0 := by
        intro i j
        rw [hsplit]
        refine Finset.sum_eq_zero fun T hT => ?_
        split_ifs with h
        · rw [h0 T hT h, zero_mul]
        · rfl
      simp [hz]
    · have heq : tabC d μ F u v (insert s S) g lo hi T₀ τ =
          tabC d' ν (fun r => (F r).map e) u v S g lo hi (T₀.map e) τ := by
        funext i j
        rw [hsplit, hsum _ (hφ i j)]
        unfold tabC
        refine Finset.sum_congr rfl fun T _ => ?_
        dsimp only [φ]
        simp only [card_inter_map, map_subset_iff_pre, mul_ite, mul_one, mul_zero]
      rw [heq]
      exact ih (fun h => huS (Finset.mem_insert_of_mem h))
        (fun h => hvS (Finset.mem_insert_of_mem h))
        (Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hSg)
        (fun t ht => hw t (Finset.mem_insert_of_mem ht)) hν _ (fun r t hrt => (Finset.disjoint_map e).mpr (hF r t hrt))
        _ fun r => (Finset.disjoint_map e).mpr (hT r)

/-- `table_rr2` over any finite index type; the two probed sets may carry constraints too. -/
theorem probe_cap {ι : Type*} [DecidableEq ι] {M d : ℕ} {μ : Finset (Fin M) → ℝ}
    (hSR : IsHomogeneousSR d μ) (Q : ι → Finset (Fin M))
    (hQ : ∀ r s, r ≠ s → Disjoint (Q r) (Q s)) (lo hi : ι → ℕ) (S g : Finset ι)
    (hSg : Disjoint S g) (hw : ∀ s ∈ S, hi s ≤ lo s + 1) (s t : ι) (hst : s ≠ t)
    (T₀ : Finset (Fin M)) (hT : ∀ r, Disjoint T₀ (Q r)) (τ : ℕ) :
    RR2 (fun i j => ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
      if ((T ∩ Q s).card = i ∧ (T ∩ Q t).card = j) ∧
        (∀ r ∈ S, lo r ≤ (T ∩ Q r).card ∧ (T ∩ Q r).card ≤ hi r) ∧ (∀ r ∈ g, ¬ Q r ⊆ T) ∧
        (T ∩ T₀).card ≤ τ
      then μ T else 0) := by
  classical
  let S' := (S.erase s).erase t
  let g' := (g.erase s).erase t
  have hbase := tabC_rr2 τ s t hst g' (by simp [g']) (by simp [g']) lo hi S' (by simp [S']) (by simp [S'])
    (Finset.disjoint_of_subset_left
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) (Finset.disjoint_of_subset_right
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) hSg))
    (fun r hr => hw r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))) hSR Q hQ T₀ hT
  let ok : ι → ℕ → Prop := fun r i => (r ∈ S → lo r ≤ i ∧ i ≤ hi r) ∧ (r ∈ g → i ≠ (Q r).card)
  let a : ι → ℕ → ℝ := fun r i => if ok r i then 1 else 0
  have ha : ∀ r i, 0 ≤ a r i := fun r i => by dsimp only [a]; split_ifs <;> norm_num
  have hsub : ∀ (T : Finset (Fin M)) r, Q r ⊆ T ↔ (T ∩ Q r).card = (Q r).card := by
    intro T r
    constructor
    · intro h; rw [Finset.inter_eq_right.mpr h]
    · intro h
      exact Finset.inter_eq_right.mp (Finset.eq_of_subset_of_card_le Finset.inter_subset_right h.ge)
  have hall : ∀ T : Finset (Fin M),
      ((∀ r ∈ S, lo r ≤ (T ∩ Q r).card ∧ (T ∩ Q r).card ≤ hi r) ∧ (∀ r ∈ g, ¬ Q r ⊆ T)) ↔
      ok s (T ∩ Q s).card ∧ ok t (T ∩ Q t).card ∧
        (∀ r ∈ S', lo r ≤ (T ∩ Q r).card ∧ (T ∩ Q r).card ≤ hi r) ∧ (∀ r ∈ g', ¬ Q r ⊆ T) := by
    intro T
    simp only [ok, hsub]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1 s, h2 s⟩, ⟨h1 t, h2 t⟩,
        fun r hr => h1 r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)),
        fun r hr => h2 r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))⟩
    · rintro ⟨h1, h2, h3, h4⟩
      constructor
      · intro r hr
        by_cases hrs : r = s
        · subst hrs; exact h1.1 hr
        by_cases hrt : r = t
        · subst hrt; exact h2.1 hr
        exact h3 r (Finset.mem_erase.mpr ⟨hrt, Finset.mem_erase.mpr ⟨hrs, hr⟩⟩)
      · intro r hr
        by_cases hrs : r = s
        · subst hrs; exact h1.2 hr
        by_cases hrt : r = t
        · subst hrt; exact h2.2 hr
        exact h4 r (Finset.mem_erase.mpr ⟨hrt, Finset.mem_erase.mpr ⟨hrs, hr⟩⟩)
  have heq : ∀ i j, (∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
      if ((T ∩ Q s).card = i ∧ (T ∩ Q t).card = j) ∧
        (∀ r ∈ S, lo r ≤ (T ∩ Q r).card ∧ (T ∩ Q r).card ≤ hi r) ∧ (∀ r ∈ g, ¬ Q r ⊆ T) ∧
        (T ∩ T₀).card ≤ τ
      then μ T else 0) = a s i * a t j * tabC d μ Q s t S' g' lo hi T₀ τ i j := by
    intro i j
    unfold tabC
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hall' : ((∀ r ∈ S, lo r ≤ (T ∩ Q r).card ∧ (T ∩ Q r).card ≤ hi r) ∧ (∀ r ∈ g, ¬ Q r ⊆ T) ∧
        (T ∩ T₀).card ≤ τ) ↔ ok s (T ∩ Q s).card ∧ ok t (T ∩ Q t).card ∧
        (∀ r ∈ S', lo r ≤ (T ∩ Q r).card ∧ (T ∩ Q r).card ≤ hi r) ∧ (∀ r ∈ g', ¬ Q r ⊆ T) ∧
        (T ∩ T₀).card ≤ τ := by
      rw [← and_assoc, hall T]; simp only [and_assoc]
    simp only [hall']
    by_cases h1 : (T ∩ Q s).card = i ∧ (T ∩ Q t).card = j
    · obtain ⟨rfl, rfl⟩ := h1
      dsimp only [a]
      by_cases h2 : ok s (T ∩ Q s).card <;> by_cases h3 : ok t (T ∩ Q t).card <;> simp [h2, h3, and_assoc]
    · simp only [h1, false_and, ite_false, mul_zero]
  intro i₁ i₂ j₁ j₂ h₁ h₂
  dsimp only
  rw [heq, heq, heq, heq]
  exact IntervalUrns.StronglyRayleighLadder.rr2_mul_row_col hbase (ha s) (ha t) i₁ i₂ j₁ j₂ h₁ h₂

/-! ### Two sites of the capped group -/

/-- Log-concavity without internal zeros. -/
def LC (a : ℕ → ℝ) : Prop := ∀ i j, i ≤ j → a i * a (j + 2) ≤ a (i + 1) * a (j + 1)

lemma LC.shift {a : ℕ → ℝ} (h : LC a) : LC fun r => a r + a (r + 1) := by
  intro i j hij
  have h1 := h i j hij
  have h2 := h i (j + 1) (by omega)
  have h3 := h (i + 1) (j + 1) (by omega)
  have h4 : a (i + 1) * a (j + 2) ≤ a (i + 2) * a (j + 1) := by
    rcases hij.eq_or_lt with rfl | hlt
    · exact (mul_comm _ _).le
    · exact h (i + 1) j hlt
  dsimp only
  simp only [add_assoc, Nat.reduceAdd] at h1 h2 h3 h4 ⊢
  linarith

lemma LC.cut {a : ℕ → ℝ} (hnn : ∀ k, 0 ≤ a k) (h : LC a) (τ : ℕ) : LC fun k => if k ≤ τ then a k else 0 := by
  intro i j hij
  dsimp only
  by_cases h1 : j + 2 ≤ τ
  · rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    exact h i j hij
  · rw [ite_eq_right h1, mul_zero]
    split_ifs <;> first | exact mul_nonneg (hnn _) (hnn _) | simp

lemma LC.binom {ι : Type*} [DecidableEq ι] {a : ℕ → ℝ} (h : LC a) (U : Finset ι) :
    LC fun r => ∑ B ∈ U.powerset, a (B.card + r) := by
  induction U using Finset.induction with
  | empty => simpa using h
  | @insert u U hu ih =>
    have h1 : (fun r => ∑ B ∈ (insert u U).powerset, a (B.card + r)) =
        fun r => (∑ B ∈ U.powerset, a (B.card + r)) + ∑ B ∈ U.powerset, a (B.card + (r + 1)) := by
      funext r
      rw [Finset.sum_powerset_insert hu]
      congr 1
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [Finset.card_insert_of_notMem fun h => hu (Finset.mem_powerset.mp hB h)]
      congr 1; omega
    rw [h1]; exact ih.shift

/-- Two sites of a group carrying a cap: the pattern masses are log-concave in the size. -/
lemma same_cap {M d : ℕ} {w : Finset (Fin M) → ℝ} {T₀ : Finset (Fin M)} (hinv : Inv T₀ w)
    (hnn : ∀ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d, 0 ≤ w T) (τ : ℕ) {x y : Fin M}
    (hxy : x ≠ y) (hx : x ∈ T₀) (hy : y ∈ T₀)
    (h : RRc d w (fun T => if x ∈ T then 1 else 0) (fun T => (T ∩ T₀.erase x).card)) :
    RRc d (fun T => if (T ∩ T₀).card ≤ τ then w T else 0) (fun T => if x ∈ T then 1 else 0)
      (fun T => if y ∈ T then 1 else 0) := by
  classical
  -- mass of one pattern of size `k`
  obtain ⟨a, ha0, hann, ha⟩ : ∃ a : ℕ → ℝ, (∀ k, T₀.card < k → a k = 0) ∧ (∀ k, 0 ≤ a k) ∧
      ∀ φ : Finset (Fin M) → ℝ, (∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d, φ (T ∩ T₀) * w T) =
        ∑ A ∈ T₀.powerset, φ A * a A.card := by
    let P : ℕ → Finset (Fin M) := fun k => if hk : k ≤ T₀.card then
      Classical.choose (Finset.exists_subset_card_eq hk) else ∅
    have hP : ∀ k, k ≤ T₀.card → P k ⊆ T₀ ∧ (P k).card = k := fun k hk => by
      dsimp only [P]; rw [dite_eq_left hk]; exact Classical.choose_spec (Finset.exists_subset_card_eq hk)
    let a : ℕ → ℝ := fun k => if k ≤ T₀.card then
      ∑ S ∈ T₀ᶜ.powerset, if S.card + k = d then w (S ∪ P k) else 0 else 0
    refine ⟨a, fun k hk => ite_eq_right (by omega), fun k => ?_, fun φ => ?_⟩
    · dsimp only [a]
      split_ifs with hk
      · refine Finset.sum_nonneg fun S hS => ?_
        split_ifs with hd
        · refine hnn _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩)
          rw [Finset.card_union_of_disjoint, (hP k hk).2, hd]
          exact Finset.disjoint_of_subset_right (hP k hk).1
            (Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hS) disjoint_compl_left)
        · exact le_rfl
      · exact le_rfl
    · rw [sum_split d T₀, Finset.sum_powerset]
      refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun A hA => ?_
      obtain ⟨hA1, hA2⟩ := Finset.mem_powersetCard.mp hA
      have hk' : k ≤ T₀.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [a]
      rw [hA2, ite_eq_left hk', Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      obtain ⟨h1, h2⟩ := union_facts hA1 (Finset.mem_powerset.mp hS)
      obtain ⟨h3, h4⟩ := union_facts (hP k hk').1 (Finset.mem_powerset.mp hS)
      split_ifs
      · rw [h1, hinv (S ∪ A) (S ∪ P k) (by rw [h2, h4]) (by rw [h1, h3, hA2, (hP k hk').2])]
      · rw [mul_zero]
  have hxin : ∀ T : Finset (Fin M), x ∈ T ∩ T₀ ↔ x ∈ T := fun T => by simp [hx]
  have hyin : ∀ T : Finset (Fin M), y ∈ T ∩ T₀ ↔ y ∈ T := fun T => by simp [hy]
  -- log-concavity
  have hLC : LC a := by
    let V := T₀.erase x
    have hxV : x ∉ V := Finset.notMem_erase x _
    have hTV : T₀ = insert x V := (Finset.insert_erase hx).symm
    have hVc : V.card + 1 = T₀.card := Finset.card_erase_add_one hx
    have hE : ∀ i k, (∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
        if (if x ∈ T then 1 else 0) = i ∧ (T ∩ T₀.erase x).card = k then w T else 0) =
        if i = 0 then (V.card.choose k : ℝ) * a k else if i = 1 then (V.card.choose k : ℝ) * a (k + 1) else 0 := by
      intro i k
      have h1 := ha fun A => if (if x ∈ A then 1 else 0) = i ∧ (A.erase x).card = k then 1 else 0
      simp only [hxin, ite_mul, one_mul, zero_mul] at h1
      have h2 : ∀ T : Finset (Fin M), (T ∩ T₀).erase x = T ∩ T₀.erase x := fun T => by
        ext z; simp only [Finset.mem_erase, Finset.mem_inter]; tauto
      simp only [h2] at h1
      rw [h1]
      conv_lhs => rw [hTV]
      rw [Finset.sum_powerset_insert hxV]
      have h3 : ∀ B ∈ V.powerset, x ∉ B := fun B hB h => hxV (Finset.mem_powerset.mp hB h)
      have h4 : ∀ (r : ℕ) (c : ℝ), (∑ B ∈ V.powerset, if B.card = k then a (B.card + r) else 0) =
          (V.card.choose k : ℝ) * a (k + r) := by
        intro r _
        rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter,
          Finset.sum_congr rfl fun B hB => by rw [(Finset.mem_powersetCard.mp hB).2], Finset.sum_const,
          Finset.card_powersetCard, nsmul_eq_mul]
      have e1 : (∑ B ∈ V.powerset, if (if x ∈ B then 1 else 0) = i ∧ (B.erase x).card = k then a B.card else 0) =
          if i = 0 then (V.card.choose k : ℝ) * a k else 0 := by
        rw [Finset.sum_congr rfl fun B hB => by
          rw [Finset.erase_eq_of_notMem (h3 B hB), ite_eq_right (h3 B hB)]]
        by_cases hi : i = 0
        · subst hi; simpa using h4 0 0
        · simp [hi, Ne.symm hi]
      have e2 : (∑ B ∈ V.powerset, if (if x ∈ insert x B then 1 else 0) = i ∧ ((insert x B).erase x).card = k
          then a (insert x B).card else 0) = if i = 1 then (V.card.choose k : ℝ) * a (k + 1) else 0 := by
        rw [Finset.sum_congr rfl fun B hB => by
          rw [Finset.erase_insert (h3 B hB), ite_eq_left (Finset.mem_insert_self x B),
            Finset.card_insert_of_notMem (h3 B hB)]]
        by_cases hi : i = 1
        · subst hi; simpa using h4 1 0
        · simp [hi, Ne.symm hi]
      rw [e1, e2]
      by_cases hi : i = 0
      · subst hi; simp
      · simp [hi]
    intro i j hij
    by_cases hj : j + 2 ≤ T₀.card
    · have h1 := h 0 1 i (j + 1) (by omega) (by omega)
      dsimp only at h1
      rw [hE, hE, hE, hE] at h1
      simp only [ite_true, one_ne_zero, ite_false, add_assoc, Nat.reduceAdd] at h1
      have h2 : (0 : ℝ) < (V.card.choose i : ℝ) * (V.card.choose (j + 1) : ℝ) :=
        mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      refine le_of_mul_le_mul_left ?_ h2
      linarith
    · rw [ha0 (j + 2) (by omega), mul_zero]; exact mul_nonneg (hann _) (hann _)
  let a' : ℕ → ℝ := fun k => if k ≤ τ then a k else 0
  let U := (T₀.erase x).erase y
  have hyx : y ∈ T₀.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  have hTU : T₀ = insert x (insert y U) := by rw [Finset.insert_erase hyx, Finset.insert_erase hx]
  have hyU : y ∉ U := Finset.notMem_erase y _
  have hxU : x ∉ insert y U := by
    rw [Finset.insert_erase hyx]; exact Finset.notMem_erase x _
  have hxU' : x ∉ U := fun h => hxU (Finset.mem_insert_of_mem h)
  let f : ℕ → ℝ := fun r => ∑ B ∈ U.powerset, a' (B.card + r)
  have hf : LC f := (hLC.cut hann τ).binom U
  have hH : ∀ i j, (∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
      if (if x ∈ T then 1 else 0) = i ∧ (if y ∈ T then 1 else 0) = j then
        (if (T ∩ T₀).card ≤ τ then w T else 0) else 0) = if i ≤ 1 ∧ j ≤ 1 then f (i + j) else 0 := by
    intro i j
    have h1 := ha fun A => if ((if x ∈ A then 1 else 0) = i ∧ (if y ∈ A then 1 else 0) = j) ∧ A.card ≤ τ then 1 else 0
    simp only [hxin, hyin, ite_mul, one_mul, zero_mul] at h1
    simp only [← ite_and]
    rw [h1]
    conv_lhs => rw [hTU]
    rw [Finset.sum_powerset_insert hxU, Finset.sum_powerset_insert hyU, Finset.sum_powerset_insert hyU]
    have hB : ∀ B ∈ U.powerset, x ∉ B ∧ y ∉ B := fun B hB =>
      ⟨fun h => hxU' (Finset.mem_powerset.mp hB h), fun h => hyU (Finset.mem_powerset.mp hB h)⟩
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hr : (if i ≤ 1 ∧ j ≤ 1 then f (i + j) else 0) =
        ∑ B ∈ U.powerset, if i ≤ 1 ∧ j ≤ 1 then a' (B.card + (i + j)) else 0 := by
      split_ifs <;> simp [f]
    rw [hr]
    refine Finset.sum_congr rfl fun B hB' => ?_
    obtain ⟨h2, h3⟩ := hB B hB'
    have h4 : x ∉ insert y B := by simp [hxy, h2]
    have c1 : (insert y B).card = B.card + 1 := Finset.card_insert_of_notMem h3
    have c2 : (insert x B).card = B.card + 1 := Finset.card_insert_of_notMem h2
    have c3 : (insert x (insert y B)).card = B.card + 2 := by rw [Finset.card_insert_of_notMem h4, c1]
    simp only [c1, c2, c3, h2, h3, h4, Finset.mem_insert_self, Finset.mem_insert, hxy, hxy.symm, or_false,
      or_true, true_or, false_or, ite_true, ite_false, a']
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp
  unfold RRc
  intro i₁ i₂ j₁ j₂ hi hj
  dsimp only
  rw [hH, hH, hH, hH]
  have hfnn : ∀ r, 0 ≤ f r := fun r => Finset.sum_nonneg fun B _ => by
    dsimp only [a']; split_ifs; exacts [hann _, le_rfl]
  by_cases hb : i₂ ≤ 1 ∧ j₂ ≤ 1
  swap
  · rw [ite_eq_right hb, mul_zero]
    exact mul_nonneg (ite_nonneg (hfnn _) le_rfl) (ite_nonneg (hfnn _) le_rfl)
  obtain ⟨hb1, hb2⟩ := hb
  rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left ⟨hb1, hb2⟩, ite_eq_left ⟨by omega, hb2⟩,
    ite_eq_left ⟨hb1, by omega⟩]
  rcases hi.eq_or_lt with rfl | h3
  · exact (mul_comm _ _).le
  rcases hj.eq_or_lt with rfl | h4
  · exact le_rfl
  obtain rfl : i₁ = 0 := by omega
  obtain rfl : j₁ = 0 := by omega
  obtain rfl : i₂ = 1 := by omega
  obtain rfl : j₂ = 1 := by omega
  simpa using hf 0 0 le_rfl

end Trunc
