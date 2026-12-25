import research.SequentialTruncation.StableCone

/-! Count tables (RR2) under one arbitrary cap and any number of full-block exclusions.
The passage from bits to counts by symmetrisation and the full-support perturbation follow the
pattern of `StronglyRayleighGoldmanAllKMultiProbe` (whose private box lemma is copied below) and of
the research note `TwoIndicatorReduction.md`. -/

namespace Trunc

open scoped BigOperators Topology
open Filter
open IntervalUrns IntervalUrns.Conjectures
open IntervalUrns.MobiusRayleighContraction
open IntervalUrns.RealStablePolyaSchur
open IntervalUrns.StronglyRayleighGoldmanAllK
open IntervalUrns.StronglyRayleighGoldmanTwoBlocks
open IntervalUrns.StronglyRayleighTwoBlocksMultiProbe
open IntervalUrns.StronglyRayleighGlobalCNA
open Trunc.Cone

variable {n : ℕ}

/-- The constraints: at most `τ` marks in `T₀` and no full block `R r`, `r ∈ g`. -/
def Cnd {κ : Type*} (T₀ : Finset (Fin n)) (τ : ℕ) (R : κ → Finset (Fin n)) (g : Finset κ)
    (T : Finset (Fin n)) : Prop := (T ∩ T₀).card ≤ τ ∧ ∀ r ∈ g, ¬ R r ⊆ T

open scoped Classical in
/-- Capped and excluded coefficients keep the cone property. -/
lemma cone_excl {κ : Type*} {c : Finset (Fin n) → ℝ} (hc : ∀ S, 0 < c S) (hs : StC c)
    (T₀ : Finset (Fin n)) (τ : ℕ) (R : κ → Finset (Fin n)) (hR : ∀ r s, r ≠ s → Disjoint (R r) (R s))
    (g : Finset κ) (hT : ∀ r ∈ g, Disjoint T₀ (R r)) (hne : ∀ r ∈ g, (R r).Nonempty) :
    ∃ (N : Finset (Fin n)) (a : Finset (Fin n) → ℝ), (∀ x, x ∈ N ↔ x ∉ T₀ ∧ ∀ r ∈ g, x ∉ R r) ∧
      Good N a ∧ (∀ S ⊆ N, 0 < a S) ∧
      ∀ S ⊆ N, a S = ∑ T : Finset (Fin n), if T ∩ N = S ∧ Cnd T₀ τ R g T then c T else 0 := by
  induction g using Finset.induction with
  | empty =>
    refine ⟨Finset.univ \ T₀, capT T₀ τ c, fun x => by simp, good_cap hc hs T₀ τ,
      capT_pos (Finset.subset_univ _) τ fun S _ => hc S, fun S hS => ?_⟩
    have hST : Disjoint S T₀ := Finset.disjoint_of_subset_left hS Finset.sdiff_disjoint
    unfold capT
    have h1 : ∀ Q ∈ T₀.powerset, (if Q.card ≤ τ then c (S ∪ Q) else 0) =
        ∑ T : Finset (Fin n), if T = S ∪ Q then (if Q.card ≤ τ then c T else 0) else 0 := by
      intro Q _; rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_eq_single (T ∩ T₀)]
    · have h2 : T = S ∪ T ∩ T₀ ↔ T ∩ (Finset.univ \ T₀) = S := by
        constructor
        · intro h
          rw [h]; ext x
          have := @hS x
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and] at this ⊢
          tauto
        · rintro rfl
          ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
      simp only [h2, Cnd, Finset.notMem_empty, false_imp_iff, implies_true, and_true, ite_and]
    · intro Q hQ hne
      refine ite_eq_right fun h => hne ?_
      rw [h, Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hST,
        Finset.empty_union, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hQ)]
    · intro h; exact absurd (Finset.mem_powerset.mpr Finset.inter_subset_right) h
  | @insert r g hr ih =>
    obtain ⟨N, a, hN, hg, hpos, hval⟩ := ih (fun s hs => hT s (Finset.mem_insert_of_mem hs))
      (fun s hs => hne s (Finset.mem_insert_of_mem hs))
    have hRN : R r ⊆ N := fun x hx => (hN x).mpr
      ⟨Finset.disjoint_right.mp (hT r (Finset.mem_insert_self _ _)) hx, fun s hs =>
        Finset.disjoint_left.mp (hR r s (by rintro rfl; exact hr hs)) hx⟩
    refine ⟨N \ R r, exR (R r) a, fun x => ?_, hg.exR hpos hRN,
      exR_pos hRN (hne r (Finset.mem_insert_self _ _)) hpos, fun S hS => ?_⟩
    · rw [Finset.mem_sdiff, hN, Finset.forall_mem_insert]; tauto
    have hSR : Disjoint S (R r) := Finset.disjoint_of_subset_left hS Finset.sdiff_disjoint
    unfold exR
    have h1 : ∀ Q ∈ (R r).powerset, (if Q = R r then 0 else a (S ∪ Q)) =
        ∑ T : Finset (Fin n), if Q = R r then 0 else
          if T ∩ N = S ∪ Q ∧ Cnd T₀ τ R g T then c T else 0 := by
      intro Q hQ
      split_ifs with h
      · simp
      · exact hval _ (Finset.union_subset (hS.trans Finset.sdiff_subset)
          ((Finset.mem_powerset.mp hQ).trans hRN))
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_eq_single (T ∩ R r)]
    · have h2 : T ∩ N = S ∪ T ∩ R r ↔ T ∩ (N \ R r) = S := by
        constructor
        · intro h
          ext x
          have h3 := Finset.ext_iff.mp h x
          have h4 := @hS x
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at h3 h4 ⊢
          tauto
        · rintro rfl
          ext x
          have := @hRN x
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
      have h3 : T ∩ R r = R r ↔ R r ⊆ T := Finset.inter_eq_right
      have h4 : Cnd T₀ τ R (insert r g) T ↔ ¬ R r ⊆ T ∧ Cnd T₀ τ R g T := by
        unfold Cnd; rw [Finset.forall_mem_insert]; tauto
      rw [h4]
      simp only [h2, h3]
      by_cases h5 : R r ⊆ T <;> simp [h5]
    · intro Q hQ hne
      split_ifs with h h'
      · rfl
      · refine absurd ?_ hne
        have h3 := h'.1
        ext x
        have h4 := Finset.ext_iff.mp h3 x
        have h5 := @hRN x
        have h6 : x ∈ Q → x ∈ R r := fun h => Finset.mem_powerset.mp hQ h
        have h7 : x ∈ S → x ∉ R r := fun h => Finset.disjoint_left.mp hSR h
        simp only [Finset.mem_inter, Finset.mem_union] at h4 ⊢
        tauto
      · rfl
    · intro h; exact absurd (Finset.mem_powerset.mpr Finset.inter_subset_right) h

/-- Copied from `StronglyRayleighGoldmanAllKMultiProbe`, where it is private. -/
lemma box_of_adjacent {M : ℕ → ℕ → ℝ} {a b : ℕ}
    (hpos : ∀ i ≤ a, ∀ j ≤ b, 0 < M i j)
    (hadj : ∀ i < a, ∀ j < b, M i j * M (i + 1) (j + 1) ≤ M (i + 1) j * M i (j + 1)) :
    ∀ i₁ i₂ j₁ j₂, i₁ ≤ i₂ → i₂ ≤ a → j₁ ≤ j₂ → j₂ ≤ b →
      M i₁ j₁ * M i₂ j₂ ≤ M i₁ j₂ * M i₂ j₁ := by
  have hcol : ∀ i₁ i₂ j, i₁ ≤ i₂ → i₂ ≤ a → j < b →
      M i₁ j * M i₂ (j + 1) ≤ M i₁ (j + 1) * M i₂ j := by
    intro i₁ i₂ j hi₁₂ hi₂ hj
    induction i₂ with
    | zero =>
        have : i₁ = 0 := by omega
        subst this; exact le_of_eq (by ring)
    | succ m ih =>
        rcases eq_or_lt_of_le hi₁₂ with rfl | hlt
        · exact le_of_eq (by ring)
        · have hm : i₁ ≤ m := by omega
          have h1 := ih hm (by omega)
          have h2 := hadj m (by omega) j hj
          have hpos_m : 0 < M m j * M m (j + 1) :=
            mul_pos (hpos m (by omega) j (by omega)) (hpos m (by omega) (j + 1) (by omega))
          have hmul : (M i₁ j * M m (j + 1)) * (M m j * M (m + 1) (j + 1)) ≤
              (M i₁ (j + 1) * M m j) * (M (m + 1) j * M m (j + 1)) :=
            mul_le_mul h1 h2
              (mul_nonneg (le_of_lt (hpos m (by omega) j (by omega))) (le_of_lt (hpos (m + 1) (by omega) (j + 1) (by omega))))
              (mul_nonneg (le_of_lt (hpos i₁ (by omega) (j + 1) (by omega))) (le_of_lt (hpos m (by omega) j (by omega))))
          nlinarith
  intro i₁ i₂ j₁ j₂ hi₁₂ hi₂ hj₁₂ hj₂
  induction j₂ with
  | zero =>
      have : j₁ = 0 := by omega
      subst this; exact le_of_eq (by ring)
  | succ m ih =>
      rcases eq_or_lt_of_le hj₁₂ with rfl | hlt
      · exact le_of_eq (by ring)
      · have hm : j₁ ≤ m := by omega
        have h1 := ih hm (by omega)
        have h2 := hcol i₁ i₂ m hi₁₂ hi₂ (by omega)
        have hpos_m : 0 < M i₁ m * M i₂ m :=
          mul_pos (hpos i₁ (by omega) m (by omega)) (hpos i₂ (by omega) m (by omega))
        have hmul : (M i₁ j₁ * M i₂ m) * (M i₁ m * M i₂ (m + 1)) ≤
            (M i₁ m * M i₂ j₁) * (M i₁ (m + 1) * M i₂ m) :=
          mul_le_mul h1 h2
            (mul_nonneg (le_of_lt (hpos i₁ (by omega) m (by omega))) (le_of_lt (hpos i₂ (by omega) (m + 1) (by omega))))
            (mul_nonneg (le_of_lt (hpos i₁ (by omega) m (by omega))) (le_of_lt (hpos i₂ (by omega) j₁ (by omega))))
        nlinarith

open scoped Classical in
/-- Joint table of the counts of `A` and `B` under the constraints. -/
noncomputable def ctab {κ : Type*} (c : Finset (Fin n) → ℝ) (A B T₀ : Finset (Fin n)) (τ : ℕ)
    (R : κ → Finset (Fin n)) (g : Finset κ) (i j : ℕ) : ℝ :=
  ∑ T : Finset (Fin n), if ((T ∩ A).card = i ∧ (T ∩ B).card = j) ∧ Cnd T₀ τ R g T then c T else 0

lemma cnd_congr {κ : Type*} {T₀ : Finset (Fin n)} {τ : ℕ} {R : κ → Finset (Fin n)} {g : Finset κ}
    {D T T' : Finset (Fin n)} (hD : Disjoint D T₀) (hDR : ∀ r ∈ g, Disjoint D (R r))
    (h : T \ D = T' \ D) : Cnd T₀ τ R g T ↔ Cnd T₀ τ R g T' := by
  have hoff : ∀ x, x ∉ D → (x ∈ T ↔ x ∈ T') := fun x hx => by
    simpa [hx] using Finset.ext_iff.mp h x
  have h1 : T ∩ T₀ = T' ∩ T₀ := by
    ext x; simp only [Finset.mem_inter]
    exact and_congr_left fun hx => hoff x (Finset.disjoint_right.mp hD hx)
  unfold Cnd
  rw [h1]
  refine and_congr_right fun _ => forall₂_congr fun r hr => not_congr ?_
  exact forall₂_congr fun x hx => hoff x (Finset.disjoint_right.mp (hDR r hr) hx)

open scoped Classical in
/-- Adjacent minors and positivity of the count table for a positive law symmetric on `A` and `B`. -/
lemma ctab_sym {κ : Type*} {c : Finset (Fin n) → ℝ} (hc : ∀ S, 0 < c S) (hs : StC c)
    {A B T₀ : Finset (Fin n)} (τ : ℕ) (hAB : Disjoint A B) (hA : Inv A c) (hB : Inv B c)
    (hAT : Disjoint A T₀) (hBT : Disjoint B T₀)
    (R : κ → Finset (Fin n)) (hR : ∀ r s, r ≠ s → Disjoint (R r) (R s))
    (g : Finset κ) (hT : ∀ r ∈ g, Disjoint T₀ (R r)) (hne : ∀ r ∈ g, (R r).Nonempty)
    (hAR : ∀ r ∈ g, Disjoint A (R r)) (hBR : ∀ r ∈ g, Disjoint B (R r)) :
    (∀ i ≤ A.card, ∀ j ≤ B.card, 0 < ctab c A B T₀ τ R g i j) ∧
    ∀ i < A.card, ∀ j < B.card, ctab c A B T₀ τ R g i j * ctab c A B T₀ τ R g (i + 1) (j + 1) ≤
      ctab c A B T₀ τ R g (i + 1) j * ctab c A B T₀ τ R g i (j + 1) := by
  obtain ⟨N, a, hN, hg, hapos, hval⟩ := cone_excl hc hs T₀ τ R hR g hT hne
  set D := A ∪ B with hD
  have hDN : D ⊆ N := by
    intro x hx
    rw [hN]
    rcases Finset.mem_union.mp hx with h | h
    · exact ⟨Finset.disjoint_left.mp hAT h, fun r hr => Finset.disjoint_left.mp (hAR r hr) h⟩
    · exact ⟨Finset.disjoint_left.mp hBT h, fun r hr => Finset.disjoint_left.mp (hBR r hr) h⟩
  let y : Fin n → ℝ := fun i => if i ∈ D then 0 else 1
  have hy : ∀ i, 0 ≤ y i := fun i => by dsimp only [y]; split_ifs <;> norm_num
  let m : Finset (Fin n) → ℝ := fun P =>
    ∑ T : Finset (Fin n), if T ∩ D = P ∧ Cnd T₀ τ R g T then c T else 0
  -- the derivative at `y` is a pattern mass
  have hm : ∀ P ⊆ D, pd N a P y = m P := by
    intro P hP
    unfold pd ev
    have h1 : ∀ S ∈ (N \ P).powerset, a (P ∪ S) * ∏ i ∈ S, y i =
        ∑ T : Finset (Fin n), if Disjoint S D then
          (if T ∩ N = P ∪ S ∧ Cnd T₀ τ R g T then c T else 0) else 0 := by
      intro S hS
      have hS' := Finset.mem_powerset.mp hS
      by_cases hSD : Disjoint S D
      · rw [Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.disjoint_left.mp hSD hi)]
        simp only [Finset.prod_const_one, mul_one, hSD, ite_true]
        exact hval _ (Finset.union_subset (hP.trans hDN) (hS'.trans Finset.sdiff_subset))
      · simp only [hSD, ite_false, Finset.sum_const_zero]
        obtain ⟨x, hx, hxD⟩ := Finset.not_disjoint_iff.mp hSD
        rw [Finset.prod_eq_zero hx (show y x = 0 from ite_eq_left hxD), mul_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_eq_single ((T ∩ N) \ P)]
    · by_cases hTD : T ∩ D = P
      · have h2 : Disjoint ((T ∩ N) \ P) D := by
          rw [Finset.disjoint_left]; intro x hx hxD
          obtain ⟨h3, h4⟩ := Finset.mem_sdiff.mp hx
          exact h4 (hTD ▸ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h3).1, hxD⟩)
        have h3 : T ∩ N = P ∪ (T ∩ N) \ P := by
          rw [Finset.union_sdiff_of_subset]
          rw [← hTD]; exact Finset.inter_subset_inter_left hDN
        rw [ite_eq_left h2, ← h3]; simp [hTD]
      · rw [ite_eq_right (show ¬ (T ∩ D = P ∧ Cnd T₀ τ R g T) from fun h => hTD h.1)]
        split_ifs with h2 h3
        · refine absurd ?_ hTD
          ext x
          have h4 := Finset.ext_iff.mp h3.1 x
          have h5 : x ∈ (T ∩ N) \ P → x ∉ D := fun h => Finset.disjoint_left.mp h2 h
          have h6 := @hP x
          have h7 := @hDN x
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at h4 h5 ⊢
          tauto
        · rfl
        · rfl
    · intro S hS hne
      split_ifs with h2 h3
      · refine absurd ?_ hne
        rw [h3.1, Finset.union_sdiff_left]
        exact (Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_of_subset_left
          (Finset.mem_powerset.mp hS) Finset.sdiff_disjoint)).symm
      · rfl
      · rfl
    · intro h
      exact absurd (Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff Finset.inter_subset_right subset_rfl)) h
  -- pattern masses depend on the sizes only
  have hform : ∀ P ⊆ D, m P = ∑ S ∈ Dᶜ.powerset, if Cnd T₀ τ R g S then c (P ∪ S) else 0 := by
    intro P hP
    have h1 : ∀ S ∈ Dᶜ.powerset, (if Cnd T₀ τ R g S then c (P ∪ S) else 0) =
        ∑ T : Finset (Fin n), if T = P ∪ S then (if Cnd T₀ τ R g T then c T else 0) else 0 := by
      intro S hS
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
      have h2 : Cnd T₀ τ R g S ↔ Cnd T₀ τ R g (P ∪ S) := by
        refine cnd_congr (D := D) (Finset.disjoint_union_left.mpr ⟨hAT, hBT⟩)
          (fun r hr => Finset.disjoint_union_left.mpr ⟨hAR r hr, hBR r hr⟩) ?_
        ext x
        have := @hP x
        simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
      simp only [h2]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_eq_single (T \ D)]
    · have h2 : T = P ∪ T \ D ↔ T ∩ D = P := by
        constructor
        · intro h; ext x
          have h3 := Finset.ext_iff.mp h x
          have h4 := @hP x
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at h3 ⊢; tauto
        · rintro rfl; ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
      simp only [h2, ite_and]
    · intro S hS hne
      refine ite_eq_right fun h => hne ?_
      rw [h]; ext x
      have h4 := @hP x
      have h5 : x ∈ S → x ∈ Dᶜ := fun h => Finset.mem_powerset.mp hS h
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl] at h5 ⊢; tauto
    · intro h
      exact absurd (Finset.mem_powerset.mpr fun x hx =>
        Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2) h
  have hinv : ∀ P ⊆ A, ∀ P' ⊆ A, ∀ Q ⊆ B, ∀ Q' ⊆ B, P.card = P'.card → Q.card = Q'.card →
      m (P ∪ Q) = m (P' ∪ Q') := by
    intro P hP P' hP' Q hQ Q' hQ' h1 h2
    rw [hform _ (Finset.union_subset_union hP hQ), hform _ (Finset.union_subset_union hP' hQ')]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hS' := Finset.mem_powerset.mp hS
    have hcut : ∀ {A' P₁ U : Finset (Fin n)}, P₁ ⊆ A' → Disjoint U A' →
        (P₁ ∪ U) \ A' = U ∧ (P₁ ∪ U) ∩ A' = P₁ := by
      intro A' P₁ U h3 h4
      constructor <;> ext x <;> have h5 := @h3 x <;> have h6 : x ∈ U → x ∉ A' := (fun h => Finset.disjoint_left.mp h4 h) <;>
        simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union] <;> tauto
    have hSA : Disjoint S A := Finset.disjoint_left.mpr fun x hx h => Finset.mem_compl.mp (hS' hx)
      (Finset.mem_union_left _ h)
    have hSB : Disjoint S B := Finset.disjoint_left.mpr fun x hx h => Finset.mem_compl.mp (hS' hx)
      (Finset.mem_union_right _ h)
    have e1 : c (P ∪ Q ∪ S) = c (P' ∪ Q ∪ S) := by
      have hd : Disjoint (Q ∪ S) A := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_of_subset_left hQ hAB.symm, hSA⟩
      rw [Finset.union_assoc, Finset.union_assoc]
      refine hA _ _ ?_ ?_
      · rw [(hcut hP hd).1, (hcut hP' hd).1]
      · rw [(hcut hP hd).2, (hcut hP' hd).2, h1]
    have e2 : c (P' ∪ Q ∪ S) = c (P' ∪ Q' ∪ S) := by
      have hd : Disjoint (P' ∪ S) B := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_of_subset_left hP' hAB, hSB⟩
      rw [Finset.union_comm P' Q, Finset.union_comm P' Q', Finset.union_assoc, Finset.union_assoc]
      refine hB _ _ ?_ ?_
      · rw [(hcut hQ hd).1, (hcut hQ' hd).1]
      · rw [(hcut hQ hd).2, (hcut hQ' hd).2, h2]
    rw [e1, e2]
  have htab : ∀ P ⊆ A, ∀ Q ⊆ B, ctab c A B T₀ τ R g P.card Q.card =
      (A.card.choose P.card : ℝ) * (B.card.choose Q.card : ℝ) * m (P ∪ Q) := by
    intro P hP Q hQ
    have h1 : ctab c A B T₀ τ R g P.card Q.card =
        ∑ P' ∈ A.powersetCard P.card, ∑ Q' ∈ B.powersetCard Q.card, m (P' ∪ Q') := by
      unfold ctab
      simp only [m]
      simp_rw [Finset.sum_comm (s := B.powersetCard Q.card)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      have h2 : ∀ P' ∈ A.powersetCard P.card, ∀ Q' ∈ B.powersetCard Q.card,
          (T ∩ D = P' ∪ Q' ↔ P' = T ∩ A ∧ Q' = T ∩ B) := by
        intro P' hP' Q' hQ'
        have h3 := (Finset.mem_powersetCard.mp hP').1
        have h4 := (Finset.mem_powersetCard.mp hQ').1
        constructor
        · intro h
          constructor <;> ext x <;> have h5 := Finset.ext_iff.mp h x <;> have h6 := @h3 x <;>
            have h7 := @h4 x <;> have h8 : x ∈ A → x ∉ B := (fun h => Finset.disjoint_left.mp hAB h) <;>
            simp only [hD, Finset.mem_inter, Finset.mem_union] at h5 ⊢ <;> tauto
        · rintro ⟨rfl, rfl⟩; rw [hD, Finset.inter_union_distrib_left]
      have h3 : (∑ P' ∈ A.powersetCard P.card, ∑ Q' ∈ B.powersetCard Q.card,
          if T ∩ D = P' ∪ Q' ∧ Cnd T₀ τ R g T then c T else 0) =
          ∑ P' ∈ A.powersetCard P.card, ∑ Q' ∈ B.powersetCard Q.card,
          if (P' = T ∩ A ∧ Q' = T ∩ B) ∧ Cnd T₀ τ R g T then c T else 0 :=
        Finset.sum_congr rfl fun P' hP' => Finset.sum_congr rfl fun Q' hQ' =>
          if_congr (and_congr (h2 P' hP' Q' hQ') Iff.rfl) rfl rfl
      rw [h3]
      by_cases hC : Cnd T₀ τ R g T
      · simp only [hC, and_true, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
          Finset.sum_ite_eq', Finset.mem_powersetCard, Finset.inter_subset_right, true_and]
      · simp [hC]
    rw [h1, Finset.sum_congr rfl fun P' hP' => Finset.sum_congr rfl fun Q' hQ' =>
      hinv P' (Finset.mem_powersetCard.mp hP').1 P hP Q' (Finset.mem_powersetCard.mp hQ').1 Q hQ
        (Finset.mem_powersetCard.mp hP').2 (Finset.mem_powersetCard.mp hQ').2]
    simp only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    ring
  have hppos : ∀ S ⊆ N, 0 < pd N a S y := fun S hS => pd_pos hS hapos fun i _ => hy i
  constructor
  · intro i hi j hj
    obtain ⟨P, hP, rfl⟩ := Finset.exists_subset_card_eq hi
    obtain ⟨Q, hQ, rfl⟩ := Finset.exists_subset_card_eq hj
    rw [htab P hP Q hQ, ← hm _ (Finset.union_subset_union hP hQ)]
    exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hi)) (Nat.cast_pos.mpr (Nat.choose_pos hj)))
      (hppos _ ((Finset.union_subset_union hP hQ).trans hDN))
  · intro i hi j hj
    obtain ⟨P', hP', hPc⟩ := Finset.exists_subset_card_eq (show i + 1 ≤ A.card from hi)
    obtain ⟨Q', hQ', hQc⟩ := Finset.exists_subset_card_eq (show j + 1 ≤ B.card from hj)
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < P'.card)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < Q'.card)
    set P := P'.erase u
    set Q := Q'.erase v
    have hPi : P.card = i := by rw [Finset.card_erase_of_mem hu]; omega
    have hQj : Q.card = j := by rw [Finset.card_erase_of_mem hv]; omega
    have hP : P ⊆ A := (Finset.erase_subset _ _).trans hP'
    have hQ : Q ⊆ B := (Finset.erase_subset _ _).trans hQ'
    have hPi' : insert u P = P' := Finset.insert_erase hu
    have hQi' : insert v Q = Q' := Finset.insert_erase hv
    have huv : u ≠ v := fun h => Finset.disjoint_left.mp hAB (hP' hu) (h ▸ hQ' hv)
    have huW : u ∉ P ∪ Q := fun h => (Finset.mem_union.mp h).elim (Finset.notMem_erase u _)
      fun h => Finset.disjoint_left.mp hAB (hP' hu) (hQ h)
    have hvW : v ∉ P ∪ Q := fun h => (Finset.mem_union.mp h).elim
      (fun h => Finset.disjoint_left.mp hAB (hP h) (hQ' hv)) (Finset.notMem_erase v _)
    have hray := hg.rayleigh ((Finset.union_subset_union hP hQ).trans hDN)
      (hDN (Finset.mem_union_left _ (hP' hu))) (hDN (Finset.mem_union_right _ (hQ' hv))) huv huW hvW
      (y := y) (fun S _ hS => hppos S hS)
    have e1 : insert u (P ∪ Q) = P' ∪ Q := by rw [← Finset.insert_union, hPi']
    have e2 : insert v (P ∪ Q) = P ∪ Q' := by rw [← Finset.union_insert, hQi']
    have e3 : insert u (insert v (P ∪ Q)) = P' ∪ Q' := by rw [e2, ← Finset.insert_union, hPi']
    rw [e3, e1, e2, hm _ (Finset.union_subset_union hP hQ), hm _ (Finset.union_subset_union hP' hQ'),
      hm _ (Finset.union_subset_union hP' hQ), hm _ (Finset.union_subset_union hP hQ')] at hray
    have t1 := htab P hP Q hQ
    have t2 := htab P' hP' Q' hQ'
    have t3 := htab P' hP' Q hQ
    have t4 := htab P hP Q' hQ'
    rw [hPi, hQj] at t1
    rw [hPc, hQc] at t2
    rw [hPc, hQj] at t3
    rw [hPi, hQc] at t4
    rw [t1, t2, t3, t4]
    have hk : (0:ℝ) ≤ (A.card.choose i : ℝ) * (A.card.choose (i + 1) : ℝ) *
      ((B.card.choose j : ℝ) * (B.card.choose (j + 1) : ℝ)) := by positivity
    have := mul_le_mul_of_nonneg_left hray hk
    linarith

/-! ### Symmetrisation -/

open scoped Classical in
lemma symBlock_toB (c : Finset (Fin n) → ℝ) (A : Finset (Fin n)) :
    symBlock (toB c) A = toB (symR c A) := by
  funext ω
  unfold symBlock symR
  set T := suppEquiv n ω with hTdef
  change _ = (∑ Q ∈ A.powersetCard (T ∩ A).card, c ((T \ A) ∪ Q)) / ((A.card.choose (T ∩ A).card : ℕ) : ℝ)
  have hmem : ∀ (ω : Fin n → Bool) x, x ∈ suppEquiv n ω ↔ ω x = true := by
    intro ω x; simp [suppEquiv]
  have hcard : ∀ ω : Fin n → Bool, (A.filter fun i => ω i = true) = suppEquiv n ω ∩ A := by
    intro ω; ext x; simp only [Finset.mem_filter, Finset.mem_inter, hmem]; tauto
  have hoff : ∀ ω' : Fin n → Bool, (∀ i, i ∉ A → ω' i = ω i) ↔ suppEquiv n ω' \ A = T \ A := by
    intro ω'
    constructor
    · intro h; ext x
      simp only [Finset.mem_sdiff, hTdef, hmem]
      exact and_congr_left fun hx => by rw [h x hx]
    · intro h i hi
      have h1 := Finset.ext_iff.mp h i
      simp only [Finset.mem_sdiff, hi, not_false_eq_true, and_true, hTdef, hmem] at h1
      exact Bool.eq_iff_iff.mpr h1
  simp only [hcard, hoff]
  congr 1
  unfold toB
  rw [(suppEquiv n).sum_comp (fun T' => if T' \ A = T \ A ∧ (T' ∩ A).card = (T ∩ A).card then c T' else 0)]
  have h1 : ∀ Q ∈ A.powersetCard (T ∩ A).card, c ((T \ A) ∪ Q) =
      ∑ T' : Finset (Fin n), if T' = (T \ A) ∪ Q then c T' else 0 := by
    intro Q _; rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun T' _ => ?_
  have h2 : ∀ Q ∈ A.powersetCard (T ∩ A).card, (T' = (T \ A) ∪ Q ↔ T' \ A = T \ A ∧ Q = T' ∩ A) := by
    intro Q hQ
    have h3 := (Finset.mem_powersetCard.mp hQ).1
    constructor
    · rintro rfl
      constructor <;> ext x <;> have h4 := @h3 x <;>
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] <;> tauto
    · rintro ⟨h4, rfl⟩; rw [← h4, sdiff_union_inter']
  have h3 : (∑ Q ∈ A.powersetCard (T ∩ A).card, if T' = (T \ A) ∪ Q then c T' else 0) =
      ∑ Q ∈ A.powersetCard (T ∩ A).card, if T' \ A = T \ A ∧ Q = T' ∩ A then c T' else 0 :=
    Finset.sum_congr rfl fun Q hQ => if_congr (h2 Q hQ) rfl rfl
  rw [h3]
  by_cases h5 : T' \ A = T \ A
  · simp only [h5, true_and, Finset.sum_ite_eq', Finset.mem_powersetCard, Finset.inter_subset_right]
  · simp [h5]

lemma sum_univ_card {β : Type*} [AddCommMonoid β] (G : Finset (Fin n) → β) :
    ∑ T : Finset (Fin n), G T =
      ∑ d ∈ Finset.range (n + 1), ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard d, G T := by
  rw [← Finset.powerset_univ, Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]

lemma sum_symR_all (c φ : Finset (Fin n) → ℝ) (A : Finset (Fin n)) (hφ : Inv A φ) :
    ∑ T : Finset (Fin n), symR c A T * φ T = ∑ T : Finset (Fin n), c T * φ T := by
  rw [sum_univ_card, sum_univ_card]
  exact Finset.sum_congr rfl fun d _ => sum_symR c A φ hφ

open scoped Classical in
lemma ctab_symR {κ : Type*} (c : Finset (Fin n) → ℝ) {A B T₀ : Finset (Fin n)} (τ : ℕ)
    (R : κ → Finset (Fin n)) (g : Finset κ) (D : Finset (Fin n)) (hDA : D = A ∨ Disjoint D A)
    (hDB : D = B ∨ Disjoint D B) (hDT : Disjoint D T₀) (hDR : ∀ r ∈ g, Disjoint D (R r)) (i j : ℕ) :
    ctab (symR c D) A B T₀ τ R g i j = ctab c A B T₀ τ R g i j := by
  have hcnt : ∀ A', (D = A' ∨ Disjoint D A') → ∀ T T' : Finset (Fin n), T \ D = T' \ D →
      (T ∩ D).card = (T' ∩ D).card → (T ∩ A').card = (T' ∩ A').card := by
    rintro A' (rfl | h) T T' h1 h2
    · exact h2
    · rw [inter_eq_of_disjoint h1 h.symm]
  have h := sum_symR_all c (fun T => if ((T ∩ A).card = i ∧ (T ∩ B).card = j) ∧ Cnd T₀ τ R g T then 1 else 0)
    D (fun T T' h1 h2 => by
      dsimp only
      rw [hcnt A hDA T T' h1 h2, hcnt B hDB T T' h1 h2]
      simp only [cnd_congr (τ := τ) hDT hDR h1])
  unfold ctab
  simpa only [mul_ite, mul_one, mul_zero] using h

open scoped Classical in
/-- **RR2 for counts under one arbitrary cap and full-block exclusions**, any strongly Rayleigh law. -/
theorem ctab_rr2 {κ : Type*} {c : Finset (Fin n) → ℝ} (hSR : IsStronglyRayleigh n (toB c))
    {A B T₀ : Finset (Fin n)} (τ : ℕ) (hAB : Disjoint A B)
    (hAT : Disjoint A T₀) (hBT : Disjoint B T₀)
    (R : κ → Finset (Fin n)) (hR : ∀ r s, r ≠ s → Disjoint (R r) (R s))
    (g : Finset κ) (hT : ∀ r ∈ g, Disjoint T₀ (R r))
    (hAR : ∀ r ∈ g, Disjoint A (R r)) (hBR : ∀ r ∈ g, Disjoint B (R r)) :
    RR2 (ctab c A B T₀ τ R g) := by
  have hcnn : ∀ T, 0 ≤ c T := fun T => by
    have := hSR.1 ((suppEquiv n).symm T); unfold toB at this; rwa [Equiv.apply_symm_apply] at this
  have hnn : ∀ i j, 0 ≤ ctab c A B T₀ τ R g i j := fun i j =>
    Finset.sum_nonneg fun T _ => by split_ifs; exacts [hcnn T, le_rfl]
  intro i₁ i₂ j₁ j₂ hii hjj
  by_cases hne : ∀ r ∈ g, (R r).Nonempty
  swap
  · push Not at hne
    obtain ⟨r, hr, hr0⟩ := hne
    have h0 : ∀ i j, ctab c A B T₀ τ R g i j = 0 := fun i j =>
      Finset.sum_eq_zero fun T _ => ite_eq_right fun h => h.2.2 r hr (by rw [hr0]; exact Finset.empty_subset _)
    simp [h0]
  by_cases hbig : A.card < i₂ ∨ B.card < j₂
  · have h0 : ctab c A B T₀ τ R g i₂ j₂ = 0 := by
      refine Finset.sum_eq_zero fun T _ => ite_eq_right ?_
      rintro ⟨⟨h1, h2⟩, _⟩
      have h3 := Finset.card_le_card (Finset.inter_subset_right (s₁ := T) (s₂ := A))
      have h4 := Finset.card_le_card (Finset.inter_subset_right (s₁ := T) (s₂ := B))
      omega
    rw [h0, mul_zero]
    exact mul_nonneg (hnn _ _) (hnn _ _)
  push Not at hbig
  let cε : ℝ → Finset (Fin n) → ℝ := fun ε T => srFullPos n ε (toB c) ((suppEquiv n).symm T)
  have hcε : ∀ ε, toB (cε ε) = srFullPos n ε (toB c) := fun ε => by
    funext ω; simp [toB, cε]
  let Me : ℝ → ℕ → ℕ → ℝ := fun ε i j => ctab (cε ε) A B T₀ τ R g i j
  have hcont : ∀ i j, Continuous fun ε => Me ε i j := fun i j => by
    refine continuous_finsetSum _ fun T _ => ?_
    split_ifs
    · exact continuous_srFullPos _ _
    · exact continuous_const
  have hMe0 : ∀ i j, Me 0 i j = ctab c A B T₀ τ R g i j := fun i j => by
    refine Finset.sum_congr rfl fun T _ => ?_
    simp [cε, srFullPos_zero, toB]
  have htend : ∀ i j, Tendsto (fun ε => Me ε i j) (𝓝[>] 0) (𝓝 (ctab c A B T₀ τ R g i j)) := fun i j => by
    rw [← hMe0 i j]
    exact ((hcont i j).tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto ((htend i₁ j₁).mul (htend i₂ j₂)) ((htend i₁ j₂).mul (htend i₂ j₁)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨h1, h2⟩ := isStronglyRayleigh_srFullPos hSR (Set.mem_Ioi.mp hε)
  rw [← hcε] at h1 h2
  obtain ⟨h3, h4⟩ := isStronglyRayleigh_symBlock_of_pos h1 h2 A
  rw [symBlock_toB] at h3 h4
  obtain ⟨h5, h6⟩ := isStronglyRayleigh_symBlock_of_pos h3 h4 B
  rw [symBlock_toB] at h5 h6
  have hpos : ∀ S, 0 < symR (symR (cε ε) A) B S := fun S => by
    have := h6 ((suppEquiv n).symm S); unfold toB at this; rwa [Equiv.apply_symm_apply] at this
  have heq : ∀ i j, Me ε i j = ctab (symR (symR (cε ε) A) B) A B T₀ τ R g i j := fun i j => by
    rw [ctab_symR _ τ R g B (Or.inr hAB.symm) (Or.inl rfl) hBT hBR,
      ctab_symR _ τ R g A (Or.inl rfl) (Or.inr hAB) hAT hAR]
  obtain ⟨h7, h8⟩ := ctab_sym hpos (isRealStableMA_of_isStronglyRayleigh h5) τ hAB
    (symR_inv_other hAB.symm (symR_inv _ _)) (symR_inv _ _) hAT hBT R hR g hT hne hAR hBR
  rw [heq, heq, heq, heq]
  exact box_of_adjacent h7 h8 i₁ i₂ j₁ j₂ hii hbig.1 hjj hbig.2

end Trunc
