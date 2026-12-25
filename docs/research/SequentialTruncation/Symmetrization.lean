import research.SequentialTruncation.WindowAssociation

/-! Symmetrising a homogeneous strongly Rayleigh measure over a set of sites. -/

namespace Trunc

open scoped BigOperators
open IntervalUrns IntervalUrns.Conjectures IntervalUrns.CoupConjectures
open IntervalUrns.RealStablePolyaSchur
open IntervalUrns.StronglyRayleighGeneral

/-- `φ T` depends on `T ∩ R` only through its size. -/
def Inv {M : ℕ} (R : Finset (Fin M)) (φ : Finset (Fin M) → ℝ) : Prop :=
  ∀ T T', T \ R = T' \ R → (T ∩ R).card = (T' ∩ R).card → φ T = φ T'

noncomputable def symR {M : ℕ} (μ : Finset (Fin M) → ℝ) (R T : Finset (Fin M)) : ℝ :=
  (∑ A ∈ R.powersetCard (T ∩ R).card, μ ((T \ R) ∪ A)) / ((R.card.choose (T ∩ R).card : ℕ) : ℝ)

lemma symR_inv {M : ℕ} (μ : Finset (Fin M) → ℝ) (R : Finset (Fin M)) : Inv R (symR μ R) := by
  intro T T' h1 h2
  unfold symR; rw [h1, h2]

lemma union_facts {M : ℕ} {R A S : Finset (Fin M)} (hA : A ⊆ R) (hS : S ⊆ Rᶜ) :
    (S ∪ A) ∩ R = A ∧ (S ∪ A) \ R = S := by
  constructor
  · ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact absurd hx (Finset.mem_compl.mp (hS h))
      · exact h
    · exact fun h => ⟨Or.inr h, hA h⟩
  · ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact h
      · exact absurd (hA h) hx
    · exact fun h => ⟨Or.inl h, Finset.mem_compl.mp (hS h)⟩

lemma sdiff_union_inter' {M : ℕ} (T R : Finset (Fin M)) : (T \ R) ∪ (T ∩ R) = T := by
  ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto

lemma sum_split {M : ℕ} {β : Type*} [AddCommMonoid β] (d : ℕ) (R : Finset (Fin M))
    (G : Finset (Fin M) → β) :
    ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d, G T =
      ∑ k ∈ Finset.range (R.card + 1), ∑ A ∈ R.powersetCard k,
        ∑ S ∈ Rᶜ.powerset, if S.card + k = d then G (S ∪ A) else 0 := by
  have h1 : ∀ k ∈ Finset.range (R.card + 1), (∑ A ∈ R.powersetCard k,
        ∑ S ∈ Rᶜ.powerset, if S.card + k = d then G (S ∪ A) else 0) =
      ∑ A ∈ R.powersetCard k,
        ∑ S ∈ Rᶜ.powerset, if S.card + A.card = d then G (S ∪ A) else 0 := fun k _ =>
    Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_powersetCard.mp hA).2]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_powerset
    (f := fun A => ∑ S ∈ Rᶜ.powerset, if S.card + A.card = d then G (S ∪ A) else 0),
    ← Finset.sum_product', ← Finset.sum_filter]
  refine Finset.sum_bij' (fun T _ => (T ∩ R, T \ R)) (fun q _ => q.2 ∪ q.1) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr
      Finset.inter_subset_right, Finset.mem_powerset.mpr fun x hx =>
        Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2⟩, ?_⟩
    have := Finset.card_sdiff_add_card_inter T R
    rw [(Finset.mem_powersetCard.mp hT).2] at this
    exact this
  · intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
    obtain ⟨h3, h4⟩ := Finset.mem_product.mp h1
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_union_of_disjoint, h2]
    exact Finset.disjoint_of_subset_right (Finset.mem_powerset.mp h3)
      (Finset.disjoint_of_subset_left (Finset.mem_powerset.mp h4) disjoint_compl_left)
  · intro T _; exact sdiff_union_inter' T R
  · intro q hq
    obtain ⟨h3, h4⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
    obtain ⟨h5, h6⟩ := union_facts (Finset.mem_powerset.mp h3) (Finset.mem_powerset.mp h4)
    exact Prod.ext h5 h6
  · intro T _; dsimp only; rw [sdiff_union_inter']

lemma symR_union {M k : ℕ} (μ : Finset (Fin M) → ℝ) {R A S : Finset (Fin M)}
    (hA : A ∈ R.powersetCard k) (hS : S ∈ Rᶜ.powerset) :
    symR μ R (S ∪ A) =
      (∑ B ∈ R.powersetCard k, μ (S ∪ B)) / ((R.card.choose k : ℕ) : ℝ) := by
  obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.mp hA
  obtain ⟨h3, h4⟩ := union_facts h1 (Finset.mem_powerset.mp hS)
  unfold symR; rw [h3, h4, h2]

/-- Symmetrising does not change integrals of symmetric functions. -/
lemma sum_symR {M d : ℕ} (μ : Finset (Fin M) → ℝ) (R : Finset (Fin M))
    (φ : Finset (Fin M) → ℝ) (hφ : Inv R φ) :
    ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d, symR μ R T * φ T =
      ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d, μ T * φ T := by
  rw [sum_split d R, sum_split d R]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := R.powersetCard k)]
  refine Finset.sum_congr rfl fun S hS => ?_
  by_cases hd : S.card + k = d
  · simp only [hd, ite_true]
    have hC : ((R.card.choose k : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).ne'
    have hconst : ∀ A ∈ R.powersetCard k, ∀ B ∈ R.powersetCard k, φ (S ∪ A) = φ (S ∪ B) := by
      intro A hA B hB
      obtain ⟨a1, a2⟩ := Finset.mem_powersetCard.mp hA
      obtain ⟨b1, b2⟩ := Finset.mem_powersetCard.mp hB
      obtain ⟨a3, a4⟩ := union_facts a1 (Finset.mem_powerset.mp hS)
      obtain ⟨b3, b4⟩ := union_facts b1 (Finset.mem_powerset.mp hS)
      exact hφ _ _ (by rw [a4, b4]) (by rw [a3, b3, a2, b2])
    obtain ⟨A₀, hA₀⟩ : (R.powersetCard k).Nonempty :=
      Finset.powersetCard_nonempty.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have e1 : ∑ A ∈ R.powersetCard k, symR μ R (S ∪ A) * φ (S ∪ A) =
        ∑ A ∈ R.powersetCard k, (∑ B ∈ R.powersetCard k, μ (S ∪ B)) /
          ((R.card.choose k : ℕ) : ℝ) * φ (S ∪ A₀) :=
      Finset.sum_congr rfl fun A hA => by rw [symR_union μ hA hS, hconst A hA A₀ hA₀]
    have e2 : ∑ A ∈ R.powersetCard k, μ (S ∪ A) * φ (S ∪ A) =
        ∑ A ∈ R.powersetCard k, μ (S ∪ A) * φ (S ∪ A₀) :=
      Finset.sum_congr rfl fun A hA => by rw [hconst A hA A₀ hA₀]
    rw [e1, e2, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, ← Finset.sum_mul]
    field_simp
  · simp [hd]

/-- **Symmetrisation keeps the strong Rayleigh property** (Grace–Walsh–Szegő). -/
theorem symR_isHomogeneousSR {M d : ℕ} {μ : Finset (Fin M) → ℝ} (hSR : IsHomogeneousSR d μ)
    (R : Finset (Fin M)) : IsHomogeneousSR d (symR μ R) := by
  refine ⟨fun T hT => div_nonneg (Finset.sum_nonneg fun A hA => hSR.1 _ ?_) (Nat.cast_nonneg _),
    fun z hz => ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.mp hA
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right h1 Finset.sdiff_disjoint), h2,
      Finset.card_sdiff_add_card_inter, (Finset.mem_powersetCard.mp hT).2]
  let co : ℕ → ℂ := fun k => ∑ S ∈ Rᶜ.powerset,
    if S.card + k = d then (∑ A ∈ R.powersetCard k, (μ (S ∪ A) : ℂ)) * ∏ i ∈ S, z i else 0
  let p : Polynomial ℂ := ∑ k ∈ Finset.range (R.card + 1), Polynomial.C (co k) * Polynomial.X ^ k
  have hdeg : p.natDegree ≤ R.card := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hcoeff : ∀ k ∈ Finset.range (R.card + 1), p.coeff k = co k := by
    intro k hk
    change Polynomial.lcoeff ℂ k _ = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left hk]
  have hdj : ∀ {A S : Finset (Fin M)}, A ⊆ R → S ⊆ Rᶜ → Disjoint S A := fun hA hS =>
    Finset.disjoint_of_subset_right hA (Finset.disjoint_of_subset_left hS disjoint_compl_left)
  have heval : ∀ y : ℂ, p.eval y = srPoly d μ (fun x => if x ∈ R then y else z x) := by
    intro y
    unfold srPoly
    rw [sum_split d R]
    change Polynomial.evalRingHom y _ = _
    rw [map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [co]
    rw [Finset.sum_mul, Finset.sum_comm (s := R.powersetCard k)]
    refine Finset.sum_congr rfl fun S hS => ?_
    split_ifs
    · rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun A hA => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.mp hA
      have hS' := Finset.mem_powerset.mp hS
      rw [Finset.prod_union (hdj h1 hS'),
        Finset.prod_congr rfl fun x hx => ite_eq_right (Finset.mem_compl.mp (hS' hx)),
        Finset.prod_congr rfl fun x (hx : x ∈ A) => ite_eq_left (h1 hx), Finset.prod_const, h2]
      ring
    · simp
  have hno : ∀ y : ℂ, 0 < y.im → p.eval y ≠ 0 := by
    intro y hy
    rw [heval]
    exact hSR.2 _ fun i => by split_ifs; exacts [hy, hz i]
  let em : Fin R.card ↪ Fin M := (R.orderEmbOfFin rfl).toEmbedding
  have hem : (Finset.univ : Finset (Fin R.card)).map em = R := Finset.map_orderEmbOfFin_univ R rfl
  have hgws := grace_walsh_szego_uhp R.card p hdeg hno (fun j => z (em j)) (fun j => hz _)
  have he : ∀ k, (∑ W ∈ (Finset.univ : Finset (Fin R.card)).powersetCard k, ∏ j ∈ W, z (em j)) =
      ∑ B ∈ R.powersetCard k, ∏ i ∈ B, z i := by
    intro k
    conv_rhs => rw [← hem, Finset.powersetCard_map, Finset.sum_map]
    refine Finset.sum_congr rfl fun W _ => ?_
    simp [Finset.mapEmbedding_apply, Finset.prod_map]
  have hfin : srPoly d (symR μ R) z = polarize R.card p (fun j => z (em j)) := by
    unfold srPoly polarize
    rw [sum_split d R]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hcoeff k hk, he, Finset.sum_comm]
    dsimp only [co]
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun S hS => ?_
    split_ifs
    · rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [symR_union μ hB hS, Finset.prod_union
        (hdj (Finset.mem_powersetCard.mp hB).1 (Finset.mem_powerset.mp hS))]
      push_cast
      ring
    · simp
  rw [hfin]; exact hgws

lemma symR_inv_other {M : ℕ} {μ : Finset (Fin M) → ℝ} {R R' : Finset (Fin M)}
    (hd : Disjoint R R') (h : Inv R' μ) : Inv R' (symR μ R) := by
  intro T T' h1 h2
  have hoff : ∀ x, x ∉ R' → (x ∈ T ↔ x ∈ T') := by
    intro x hx
    have := Finset.ext_iff.mp h1 x
    simpa [hx] using this
  have hR : T ∩ R = T' ∩ R := by
    ext x
    simp only [Finset.mem_inter]
    constructor <;> rintro ⟨a, b⟩
    · exact ⟨(hoff x (Finset.disjoint_left.mp hd b)).mp a, b⟩
    · exact ⟨(hoff x (Finset.disjoint_left.mp hd b)).mpr a, b⟩
  unfold symR
  rw [hR]
  congr 1
  refine Finset.sum_congr rfl fun A hA => ?_
  have hA' := (Finset.mem_powersetCard.mp hA).1
  refine h _ _ ?_ ?_
  · ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    by_cases hx : x ∈ R'
    · simp [hx]
    · simp [hx, hoff x hx]
  · have hk : ∀ U : Finset (Fin M), ((U \ R) ∪ A) ∩ R' = U ∩ R' := by
      intro U; ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ⟨h3 | h3, h4⟩
        · exact ⟨h3.1, h4⟩
        · exact absurd h4 (Finset.disjoint_left.mp hd (hA' h3))
      · rintro ⟨h3, h4⟩
        exact ⟨Or.inl ⟨h3, Finset.disjoint_right.mp hd h4⟩, h4⟩
    rw [hk, hk, h2]

/-- All groups can be symmetrised at once. -/
theorem exists_sym {M d p : ℕ} {μ : Finset (Fin M) → ℝ} (hSR : IsHomogeneousSR d μ)
    (F : Fin p → Finset (Fin M)) (hF : ∀ r s, r ≠ s → Disjoint (F r) (F s)) :
    ∃ ν : Finset (Fin M) → ℝ, IsHomogeneousSR d ν ∧ (∀ k, Inv (F k) ν) ∧
      ∀ φ : Finset (Fin M) → ℝ, (∀ k, Inv (F k) φ) →
        ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d, ν T * φ T =
          ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d, μ T * φ T := by
  have key : ∀ K : Finset (Fin p), ∃ ν : Finset (Fin M) → ℝ, IsHomogeneousSR d ν ∧
      (∀ k ∈ K, Inv (F k) ν) ∧ ∀ φ : Finset (Fin M) → ℝ, (∀ k, Inv (F k) φ) →
        ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d, ν T * φ T =
          ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d, μ T * φ T := by
    intro K
    induction K using Finset.induction with
    | empty => exact ⟨μ, hSR, by simp, fun _ _ => rfl⟩
    | insert a K ha ih =>
      obtain ⟨ν, h1, h2, h3⟩ := ih
      refine ⟨symR ν (F a), symR_isHomogeneousSR h1 _, fun k hk => ?_, fun φ hφ => ?_⟩
      · by_cases hka : k = a
        · subst hka; exact symR_inv _ _
        · exact symR_inv_other (hF a k (Ne.symm hka))
            (h2 k ((Finset.mem_insert.mp hk).resolve_left hka))
      · rw [sum_symR _ _ _ (hφ a), h3 φ hφ]
  obtain ⟨ν, h1, h2, h3⟩ := key Finset.univ
  exact ⟨ν, h1, fun k => h2 k (Finset.mem_univ _), h3⟩

/-! ### Single bits of a symmetric set -/

lemma Inv.mono {M : ℕ} {R R' : Finset (Fin M)} (h : R' ⊆ R) {φ : Finset (Fin M) → ℝ}
    (hφ : Inv R φ) : Inv R' φ := by
  intro T T' h1 h2
  have hoff : ∀ x, x ∉ R' → (x ∈ T ↔ x ∈ T') := by
    intro x hx
    simpa [hx] using Finset.ext_iff.mp h1 x
  refine hφ T T' ?_ ?_
  · ext x
    simp only [Finset.mem_sdiff]
    constructor <;> rintro ⟨a, b⟩
    · exact ⟨(hoff x fun h' => b (h h')).mp a, b⟩
    · exact ⟨(hoff x fun h' => b (h h')).mpr a, b⟩
  · have hs : ∀ U : Finset (Fin M), (U ∩ R).card = (U ∩ R').card + ((U \ R') ∩ R).card := by
      intro U
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨a, b⟩; by_cases hx : x ∈ R'
          · exact Or.inl ⟨a, hx⟩
          · exact Or.inr ⟨⟨a, hx⟩, b⟩
        · rintro (⟨a, b⟩ | ⟨⟨a, _⟩, b⟩)
          · exact ⟨a, h b⟩
          · exact ⟨a, b⟩
      · rw [Finset.disjoint_left]; intro x hx hy
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).1).2 (Finset.mem_inter.mp hx).2
    rw [hs T, hs T', h1, h2]

lemma bit_const {M d : ℕ} {P : Finset (Fin M)} {w : Finset (Fin M) → ℝ} (hw : Inv P w)
    {e e' : Fin M} (he : e ∈ P) (he' : e' ∈ P) :
    (∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d, if e ∈ T then w T else 0) =
      ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d, if e' ∈ T then w T else 0 := by
  let s := Equiv.swap e e'
  have hmem : ∀ (T : Finset (Fin M)) x, x ∈ T.map s.toEmbedding ↔ s x ∈ T := by
    intro T x
    rw [Finset.mem_map_equiv]
    simp [s, Equiv.symm_swap]
  have hinv : ∀ T : Finset (Fin M), (T.map s.toEmbedding).map s.toEmbedding = T := by
    intro T; ext x; rw [hmem, hmem]; simp [s]
  have hsP : ∀ x, s x ∈ P ↔ x ∈ P := by
    intro x
    by_cases h1 : x = e
    · subst h1; simp [s, he, he']
    by_cases h2 : x = e'
    · subst h2; simp [s, he, he']
    · simp [s, Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine Finset.sum_bij' (fun T _ => T.map s.toEmbedding) (fun T _ => T.map s.toEmbedding)
    ?_ ?_ ?_ ?_ ?_
  · intro T hT; simpa using hT
  · intro T hT; simpa using hT
  · intro T _; exact hinv T
  · intro T _; exact hinv T
  · intro T _
    have h1 : e' ∈ T.map s.toEmbedding ↔ e ∈ T := by rw [hmem]; simp [s]
    have h2 : w (T.map s.toEmbedding) = w T := by
      refine hw _ _ ?_ ?_
      · ext x
        simp only [Finset.mem_sdiff, hmem]
        refine and_congr_left fun hx => ?_
        rw [show s x = x from Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ he))
          (fun h => hx (h ▸ he'))]
      · have : T.map s.toEmbedding ∩ P = (T ∩ P).map s.toEmbedding := by
          ext x; rw [hmem]; simp only [Finset.mem_inter, hmem, hsP]
        rw [this, Finset.card_map]
    simp only [h1, h2]

lemma bit_eq {M d : ℕ} {P : Finset (Fin M)} {w : Finset (Fin M) → ℝ} (hw : Inv P w)
    {e : Fin M} (he : e ∈ P) :
    (P.card : ℝ) * (∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d, if e ∈ T then w T else 0) =
      ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d, ((T ∩ P).card : ℝ) * w T := by
  rw [← nsmul_eq_mul, ← Finset.sum_const,
    Finset.sum_congr rfl fun e' he' => bit_const hw he he', Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 3
  ext x; simp [and_comm]

/-- From RR2 for the count of a symmetric set to RR2 for one of its bits. -/
theorem rr2_bit {M d : ℕ} {P : Finset (Fin M)} {w : ℕ → Finset (Fin M) → ℝ}
    (hw : ∀ j, Inv P (w j)) (hnn : ∀ j, ∀ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d, 0 ≤ w j T)
    (h : RR2 (fun i j => ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
      if (T ∩ P).card = i then w j T else 0)) {e : Fin M} (he : e ∈ P) :
    RR2 (fun i j => ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
      if (if e ∈ T then 1 else 0) = i then w j T else 0) := by
  let H : ℕ → ℕ → ℝ := fun i j => ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
      if (T ∩ P).card = i then w j T else 0
  let L := P.card
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨e, he⟩)
  have hle : ∀ T : Finset (Fin M), (T ∩ P).card ∈ Finset.range (L + 1) := fun T =>
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Finset.card_le_card Finset.inter_subset_right))
  have hcoef : ∀ (c : ℕ → ℝ) j, ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
      c (T ∩ P).card * w j T = ∑ i ∈ Finset.range (L + 1), c i * H i j := by
    intro c j
    simp only [H, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left (hle T)]
  let A : ℕ → ℝ := fun j => ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d, if e ∈ T then w j T else 0
  let B : ℕ → ℝ := fun j => ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d, if e ∈ T then 0 else w j T
  have hA : ∀ j, (L : ℝ) * A j = ∑ i ∈ Finset.range (L + 1), (i : ℝ) * H i j := fun j => by
    rw [← hcoef (fun i => (i : ℝ))]; exact bit_eq (hw j) he
  have hB : ∀ j, (L : ℝ) * B j = ∑ i ∈ Finset.range (L + 1), ((L : ℝ) - i) * H i j := fun j => by
    have h1 : A j + B j = ∑ i ∈ Finset.range (L + 1), (1 : ℝ) * H i j := by
      rw [← hcoef (fun _ => 1), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun T _ => by split_ifs <;> simp
    have h2 : (L : ℝ) * B j = L * (A j + B j) - L * A j := by ring
    rw [h2, h1, hA, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hAnn : ∀ j, 0 ≤ A j := fun j => Finset.sum_nonneg fun T hT => by
    split_ifs; exacts [hnn j T hT, le_rfl]
  have main : ∀ j₁ j₂, j₁ ≤ j₂ → B j₁ * A j₂ ≤ B j₂ * A j₁ := by
    intro j₁ j₂ hj
    have h3 : ((L : ℝ) * B j₁) * (L * A j₂) ≤ (L * B j₂) * (L * A j₁) := by
      rw [hA, hA, hB, hB, Finset.sum_mul_sum, Finset.sum_mul_sum]
      -- symmetrise the double sum
      have hs : ∀ X : ℕ → ℕ → ℝ, 2 * (∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1), X a b) =
          ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1), (X a b + X b a) := by
        intro X
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun a b => X b a)]; ring
      refine le_of_mul_le_mul_left ?_ (two_pos : (0 : ℝ) < 2)
      rw [hs, hs]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      have hab : ((b : ℝ) - a) * (H a j₁ * H b j₂ - H a j₂ * H b j₁) ≤ 0 := by
        rcases le_total a b with h4 | h4
        · have h5 := h a b j₁ j₂ h4 hj
          have h6 : (a : ℝ) ≤ b := Nat.cast_le.mpr h4
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by dsimp only [H]; linarith)
        · have h5 := h b a j₁ j₂ h4 hj
          have h6 : (b : ℝ) ≤ a := Nat.cast_le.mpr h4
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by dsimp only [H]; linarith)
      have := mul_nonpos_of_nonneg_of_nonpos hL.le hab
      nlinarith
    have h4 : (L : ℝ) * L * (B j₁ * A j₂) ≤ L * L * (B j₂ * A j₁) := by nlinarith
    exact le_of_mul_le_mul_left h4 (mul_pos hL hL)
  have e0 : ∀ j, (∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
      if (if e ∈ T then 1 else 0) = 0 then w j T else 0) = B j := fun j =>
    Finset.sum_congr rfl fun T _ => by by_cases h : e ∈ T <;> simp [h]
  have e1 : ∀ j, (∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
      if (if e ∈ T then 1 else 0) = 1 then w j T else 0) = A j := fun j =>
    Finset.sum_congr rfl fun T _ => by by_cases h : e ∈ T <;> simp [h]
  have e2 : ∀ i j, 2 ≤ i → (∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
      if (if e ∈ T then 1 else 0) = i then w j T else 0) = 0 := fun i j hi =>
    Finset.sum_eq_zero fun T _ => ite_eq_right (by split_ifs <;> omega)
  intro i₁ i₂ j₁ j₂ hi hj
  dsimp only
  rcases Nat.lt_or_ge i₂ 2 with h2 | h2
  · rcases hi.eq_or_lt with h3 | h3
    · subst h3; exact (mul_comm _ _).le
    · obtain rfl : i₁ = 0 := by omega
      obtain rfl : i₂ = 1 := by omega
      rw [e0, e0, e1, e1]; exact main j₁ j₂ hj
  · rw [e2 i₂ _ h2, e2 i₂ _ h2, mul_zero, mul_zero]

end Trunc
