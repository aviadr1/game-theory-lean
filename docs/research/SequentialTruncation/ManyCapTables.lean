import research.SequentialTruncation.CapStep
import research.SequentialTruncation.OneCapWindows

/-! Counts and probes under any number of arbitrary caps. Same pattern as `OneCapTables`, `ExclusionTables`, `ProbeAssociation`. -/

namespace Trunc

open scoped BigOperators Topology
open Filter
open IntervalUrns IntervalUrns.Conjectures IntervalUrns.CoupConjectures
open IntervalUrns.MobiusRayleighContraction
open IntervalUrns.RealStablePolyaSchur
open IntervalUrns.StronglyRayleighGoldmanAllK
open IntervalUrns.StronglyRayleighGoldmanTwoBlocks
open IntervalUrns.StronglyRayleighTwoBlocksMultiProbe
open IntervalUrns.StronglyRayleighGlobalCNA
open Trunc.Cone

section caps

variable {n : ℕ}

/-- Every block `R r`, `r ∈ g`, has at most `σ r` marks. -/
def Caps {κ : Type*} (R : κ → Finset (Fin n)) (σ : κ → ℕ) (g : Finset κ) (T : Finset (Fin n)) : Prop :=
  ∀ r ∈ g, (T ∩ R r).card ≤ σ r

open scoped Classical in
/-- **Iteration.** All caps can be cut one after another. -/
lemma cone_caps {κ : Type*} {c : Finset (Fin n) → ℝ} (hc : ∀ S, 0 < c S) (hs : StC c)
    (R : κ → Finset (Fin n)) (σ : κ → ℕ) (hR : ∀ r s, r ≠ s → Disjoint (R r) (R s))
    (g : Finset κ) (hsym : ∀ r ∈ g, Inv (R r) c) :
    ∃ (N : Finset (Fin n)) (a : Finset (Fin n) → ℝ), (∀ x, x ∈ N ↔ ∀ r ∈ g, x ∉ R r) ∧
      Good N a ∧ (∀ S ⊆ N, 0 < a S) ∧
      ∀ S ⊆ N, a S = ∑ X ∈ (Finset.univ \ N).powerset, if Caps R σ g X then c (S ∪ X) else 0 := by
  induction g using Finset.induction with
  | empty =>
    exact ⟨Finset.univ, c, fun x => by simp, good_stable hc hs, fun S _ => hc S, fun S _ => by simp [Caps]⟩
  | @insert r g hr ih =>
    obtain ⟨N, a, hN, hg, hpos, hval⟩ := ih fun s hs => hsym s (Finset.mem_insert_of_mem hs)
    have hdis : ∀ s ∈ g, Disjoint (R r) (R s) := fun s hs => hR r s (by rintro rfl; exact hr hs)
    have hRN : R r ⊆ N := fun x hx => (hN x).mpr fun s hs => Finset.disjoint_left.mp (hdis s hs) hx
    have hsymN : SymOn N (R r) a := by
      intro S hS Q hQ Q' hQ' hcard
      rw [hval _ (Finset.union_subset (hS.trans Finset.sdiff_subset) (hQ.trans hRN)),
        hval _ (Finset.union_subset (hS.trans Finset.sdiff_subset) (hQ'.trans hRN))]
      refine Finset.sum_congr rfl fun X hX => ?_
      have hcut : ∀ P ⊆ R r, (S ∪ P ∪ X) \ R r = (S ∪ X) \ R r ∧ (S ∪ P ∪ X) ∩ R r = P := by
        intro P hP
        constructor <;> ext x <;> have h1 := @hP x <;> have h2 := @hS x <;> have h3 := @hRN x <;>
          have h4 : x ∈ X → x ∈ Finset.univ \ N := (fun h => Finset.mem_powerset.mp hX h) <;>
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_univ, true_and] at h2 h4 ⊢ <;>
          tauto
      rw [hsym r (Finset.mem_insert_self _ _) (S ∪ Q ∪ X) (S ∪ Q' ∪ X)
        (by rw [(hcut Q hQ).1, (hcut Q' hQ').1]) (by rw [(hcut Q hQ).2, (hcut Q' hQ').2, hcard])]
    refine ⟨N \ R r, capT (R r) (σ r) a, fun x => ?_, hg.cap hpos hRN hsymN (σ r),
      capT_pos hRN (σ r) hpos, fun S hS => ?_⟩
    · rw [Finset.mem_sdiff, hN, Finset.forall_mem_insert]; tauto
    have hset : Finset.univ \ (N \ R r) = (Finset.univ \ N) ∪ R r := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]; tauto
    have hd : Disjoint (Finset.univ \ N) (R r) := Finset.disjoint_of_subset_right hRN Finset.sdiff_disjoint
    rw [hset, sum_powerset_union hd, Finset.sum_comm]
    unfold capT
    refine Finset.sum_congr rfl fun Q hQ => ?_
    have hQ' := Finset.mem_powerset.mp hQ
    have hcaps : ∀ X ∈ (Finset.univ \ N).powerset, (Caps R σ (insert r g) (X ∪ Q) ↔ Q.card ≤ σ r ∧ Caps R σ g X) := by
      intro X hX
      have hX' := Finset.mem_powerset.mp hX
      unfold Caps
      rw [Finset.forall_mem_insert]
      refine and_congr ?_ (forall₂_congr fun s hs => ?_)
      · have : (X ∪ Q) ∩ R r = Q := by
          ext x
          have h1 := @hQ' x
          have h2 : x ∈ X → x ∉ R r := fun h => Finset.disjoint_left.mp hd (hX' h)
          simp only [Finset.mem_union, Finset.mem_inter]; tauto
        rw [this]
      · have : (X ∪ Q) ∩ R s = X ∩ R s := by
          ext x
          have h2 : x ∈ Q → x ∉ R s := fun h => Finset.disjoint_left.mp (hdis s hs) (hQ' h)
          simp only [Finset.mem_union, Finset.mem_inter]; tauto
        rw [this]
    split_ifs with hq
    · rw [hval _ (Finset.union_subset (hS.trans Finset.sdiff_subset) (hQ'.trans hRN))]
      refine Finset.sum_congr rfl fun X hX => ?_
      have : S ∪ Q ∪ X = S ∪ (X ∪ Q) := by rw [Finset.union_assoc, Finset.union_comm Q X]
      simp only [hcaps X hX, hq, true_and, this]
    · exact (Finset.sum_eq_zero fun X hX => ite_eq_right fun h => hq ((hcaps X hX).mp h).1).symm

open scoped Classical in
/-- Joint table of the counts of `A` and `B` under the caps. -/
noncomputable def ctabs {κ : Type*} (c : Finset (Fin n) → ℝ) (A B : Finset (Fin n))
    (R : κ → Finset (Fin n)) (σ : κ → ℕ) (g : Finset κ) (i j : ℕ) : ℝ :=
  ∑ T : Finset (Fin n), if ((T ∩ A).card = i ∧ (T ∩ B).card = j) ∧ Caps R σ g T then c T else 0

lemma caps_congr {κ : Type*} {R : κ → Finset (Fin n)} {σ : κ → ℕ} {g : Finset κ}
    {D T T' : Finset (Fin n)} (hDR : ∀ r ∈ g, D = R r ∨ Disjoint D (R r))
    (h : T \ D = T' \ D) (hc : (T ∩ D).card = (T' ∩ D).card) : Caps R σ g T ↔ Caps R σ g T' := by
  refine forall₂_congr fun r hr => ?_
  rcases hDR r hr with h1 | h1
  · rw [← h1, hc]
  · rw [inter_eq_of_disjoint h h1.symm]

open scoped Classical in
/-- Adjacent minors and positivity of the count table for a positive law symmetric on `A` and `B`. -/
lemma ctabs_sym {κ : Type*} {c : Finset (Fin n) → ℝ} (hc : ∀ S, 0 < c S) (hs : StC c)
    {A B : Finset (Fin n)} (hAB : Disjoint A B) (hA : Inv A c) (hB : Inv B c)
    (R : κ → Finset (Fin n)) (σ : κ → ℕ) (hR : ∀ r s, r ≠ s → Disjoint (R r) (R s))
    (g : Finset κ) (hsym : ∀ r ∈ g, Inv (R r) c)
    (hAR : ∀ r ∈ g, Disjoint A (R r)) (hBR : ∀ r ∈ g, Disjoint B (R r)) :
    (∀ i ≤ A.card, ∀ j ≤ B.card, 0 < ctabs c A B R σ g i j) ∧
    ∀ i < A.card, ∀ j < B.card, ctabs c A B R σ g i j * ctabs c A B R σ g (i + 1) (j + 1) ≤
      ctabs c A B R σ g (i + 1) j * ctabs c A B R σ g i (j + 1) := by
  obtain ⟨N, a, hN, hg, hapos, hval⟩ := cone_caps hc hs R σ hR g hsym
  set D := A ∪ B with hD
  have hDN : D ⊆ N := by
    intro x hx
    rw [hN]
    rcases Finset.mem_union.mp hx with h | h
    · exact fun r hr => Finset.disjoint_left.mp (hAR r hr) h
    · exact fun r hr => Finset.disjoint_left.mp (hBR r hr) h
  let y : Fin n → ℝ := fun i => if i ∈ D then 0 else 1
  have hy : ∀ i, 0 ≤ y i := fun i => by dsimp only [y]; split_ifs <;> norm_num
  let m : Finset (Fin n) → ℝ := fun P =>
    ∑ T : Finset (Fin n), if T ∩ D = P ∧ Caps R σ g T then c T else 0
  -- pattern masses depend on the sizes only
  have hform : ∀ P ⊆ D, m P = ∑ S ∈ Dᶜ.powerset, if Caps R σ g S then c (P ∪ S) else 0 := by
    intro P hP
    have h1 : ∀ S ∈ Dᶜ.powerset, (if Caps R σ g S then c (P ∪ S) else 0) =
        ∑ T : Finset (Fin n), if T = P ∪ S then (if Caps R σ g T then c T else 0) else 0 := by
      intro S hS
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
      have h2 : Caps R σ g S ↔ Caps R σ g (P ∪ S) := by
        refine forall₂_congr fun r hr => ?_
        have : (P ∪ S) ∩ R r = S ∩ R r := by
          ext x
          have h3 : x ∈ P → x ∉ R r := fun h => by
            rcases Finset.mem_union.mp (hP h) with h' | h'
            · exact Finset.disjoint_left.mp (hAR r hr) h'
            · exact Finset.disjoint_left.mp (hBR r hr) h'
          simp only [Finset.mem_union, Finset.mem_inter]; tauto
        rw [this]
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
  -- the derivative at `y` is a pattern mass
  have hm : ∀ P ⊆ D, pd N a P y = m P := by
    intro P hP
    rw [hform P hP]
    have hset : Dᶜ = (N \ D) ∪ (Finset.univ \ N) := by
      ext x; have := @hDN x
      simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    have hd : Disjoint (N \ D) (Finset.univ \ N) :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset Finset.disjoint_sdiff
    rw [hset, sum_powerset_union hd]
    unfold pd ev
    have hsub : (N \ D).powerset ⊆ (N \ P).powerset :=
      Finset.powerset_mono.mpr (Finset.sdiff_subset_sdiff subset_rfl hP)
    rw [← Finset.sum_subset hsub fun S hS hS' => by
      have hS1 := Finset.mem_powerset.mp hS
      obtain ⟨x, hx, hxD⟩ : ∃ x ∈ S, x ∈ D := by
        by_contra hcon
        push Not at hcon
        exact hS' (Finset.mem_powerset.mpr fun x hx =>
          Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hS1 hx)).1, hcon x hx⟩)
      rw [Finset.prod_eq_zero hx (show y x = 0 from ite_eq_left hxD), mul_zero]]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hS1 := Finset.mem_powerset.mp hS
    rw [Finset.prod_eq_one fun i hi => ite_eq_right (Finset.mem_sdiff.mp (hS1 hi)).2, mul_one]
    beta_reduce
    rw [hval _ (Finset.union_subset (hP.trans hDN) (hS1.trans Finset.sdiff_subset))]
    refine Finset.sum_congr rfl fun X hX => ?_
    have h2 : Caps R σ g X ↔ Caps R σ g (S ∪ X) := by
      refine forall₂_congr fun r hr => ?_
      have : (S ∪ X) ∩ R r = X ∩ R r := by
        ext x
        have h3 : x ∈ S → x ∉ R r := fun h => (hN x).mp (Finset.mem_sdiff.mp (hS1 h)).1 r hr
        simp only [Finset.mem_union, Finset.mem_inter]; tauto
      rw [this]
    simp only [h2, Finset.union_assoc]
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
  have htab : ∀ P ⊆ A, ∀ Q ⊆ B, ctabs c A B R σ g P.card Q.card =
      (A.card.choose P.card : ℝ) * (B.card.choose Q.card : ℝ) * m (P ∪ Q) := by
    intro P hP Q hQ
    have h1 : ctabs c A B R σ g P.card Q.card =
        ∑ P' ∈ A.powersetCard P.card, ∑ Q' ∈ B.powersetCard Q.card, m (P' ∪ Q') := by
      unfold ctabs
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
          if T ∩ D = P' ∪ Q' ∧ Caps R σ g T then c T else 0) =
          ∑ P' ∈ A.powersetCard P.card, ∑ Q' ∈ B.powersetCard Q.card,
          if (P' = T ∩ A ∧ Q' = T ∩ B) ∧ Caps R σ g T then c T else 0 :=
        Finset.sum_congr rfl fun P' hP' => Finset.sum_congr rfl fun Q' hQ' =>
          if_congr (and_congr (h2 P' hP' Q' hQ') Iff.rfl) rfl rfl
      rw [h3]
      by_cases hC : Caps R σ g T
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

open scoped Classical in
lemma ctabs_symR {κ : Type*} (c : Finset (Fin n) → ℝ) {A B : Finset (Fin n)}
    (R : κ → Finset (Fin n)) (σ : κ → ℕ) (g : Finset κ) (D : Finset (Fin n)) (hDA : D = A ∨ Disjoint D A)
    (hDB : D = B ∨ Disjoint D B) (hDR : ∀ r ∈ g, D = R r ∨ Disjoint D (R r)) (i j : ℕ) :
    ctabs (symR c D) A B R σ g i j = ctabs c A B R σ g i j := by
  have hcnt : ∀ A', (D = A' ∨ Disjoint D A') → ∀ T T' : Finset (Fin n), T \ D = T' \ D →
      (T ∩ D).card = (T' ∩ D).card → (T ∩ A').card = (T' ∩ A').card := by
    rintro A' (rfl | h) T T' h1 h2
    · exact h2
    · rw [inter_eq_of_disjoint h1 h.symm]
  have h := sum_symR_all c (fun T => if ((T ∩ A).card = i ∧ (T ∩ B).card = j) ∧ Caps R σ g T then 1 else 0)
    D (fun T T' h1 h2 => by
      dsimp only
      rw [hcnt A hDA T T' h1 h2, hcnt B hDB T T' h1 h2]
      simp only [caps_congr (σ := σ) hDR h1 h2])
  unfold ctabs
  simpa only [mul_ite, mul_one, mul_zero] using h

lemma symR_sr {c : Finset (Fin n) → ℝ} (h : IsStronglyRayleigh n (toB c)) (hpos : ∀ S, 0 < c S)
    (D : Finset (Fin n)) : IsStronglyRayleigh n (toB (symR c D)) ∧ ∀ S, 0 < symR c D S := by
  obtain ⟨h3, h4⟩ := isStronglyRayleigh_symBlock_of_pos h (fun ω => hpos _) D
  rw [symBlock_toB] at h3 h4
  refine ⟨h3, fun S => ?_⟩
  have := h4 ((suppEquiv n).symm S); unfold toB at this; rwa [Equiv.apply_symm_apply] at this

/-- Symmetrise every capped block first. -/
lemma exists_sym_pos {κ : Type*} {c : Finset (Fin n) → ℝ} (h : IsStronglyRayleigh n (toB c))
    (hpos : ∀ S, 0 < c S) (A B : Finset (Fin n)) (R : κ → Finset (Fin n)) (σ : κ → ℕ)
    (hR : ∀ r s, r ≠ s → Disjoint (R r) (R s)) (g : Finset κ)
    (hAR : ∀ r ∈ g, Disjoint A (R r)) (hBR : ∀ r ∈ g, Disjoint B (R r)) (g' : Finset κ) (hg' : g' ⊆ g) :
    ∃ c' : Finset (Fin n) → ℝ, IsStronglyRayleigh n (toB c') ∧ (∀ S, 0 < c' S) ∧
      (∀ r ∈ g', Inv (R r) c') ∧ ∀ i j, ctabs c' A B R σ g i j = ctabs c A B R σ g i j := by
  classical
  induction g' using Finset.induction with
  | empty => exact ⟨c, h, hpos, by simp, fun _ _ => rfl⟩
  | @insert s g' hs ih =>
    obtain ⟨c', h1, h2, h3, h4⟩ := ih ((Finset.subset_insert _ _).trans hg')
    have hsg := hg' (Finset.mem_insert_self s g')
    obtain ⟨h5, h6⟩ := symR_sr h1 h2 (R s)
    refine ⟨symR c' (R s), h5, h6, fun r hr => ?_, fun i j => ?_⟩
    · rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact symR_inv _ _
      · exact symR_inv_other (hR s r (by rintro rfl; exact hs hr')) (h3 r hr')
    · rw [ctabs_symR c' R σ g (R s) (Or.inr (hAR s hsg).symm) (Or.inr (hBR s hsg).symm) fun r _ => by
        by_cases hrs : s = r
        · exact Or.inl (by rw [hrs])
        · exact Or.inr (hR s r hrs), h4]

open scoped Classical in
/-- **RR2 for counts under any number of arbitrary caps**, any strongly Rayleigh law. -/
theorem ctabs_rr2 {κ : Type*} {c : Finset (Fin n) → ℝ} (hSR : IsStronglyRayleigh n (toB c))
    {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (R : κ → Finset (Fin n)) (σ : κ → ℕ) (hR : ∀ r s, r ≠ s → Disjoint (R r) (R s))
    (g : Finset κ)
    (hAR : ∀ r ∈ g, Disjoint A (R r)) (hBR : ∀ r ∈ g, Disjoint B (R r)) :
    RR2 (ctabs c A B R σ g) := by
  have hcnn : ∀ T, 0 ≤ c T := fun T => by
    have := hSR.1 ((suppEquiv n).symm T); unfold toB at this; rwa [Equiv.apply_symm_apply] at this
  have hnn : ∀ i j, 0 ≤ ctabs c A B R σ g i j := fun i j =>
    Finset.sum_nonneg fun T _ => by split_ifs; exacts [hcnn T, le_rfl]
  intro i₁ i₂ j₁ j₂ hii hjj
  by_cases hbig : A.card < i₂ ∨ B.card < j₂
  · have h0 : ctabs c A B R σ g i₂ j₂ = 0 := by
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
  let Me : ℝ → ℕ → ℕ → ℝ := fun ε i j => ctabs (cε ε) A B R σ g i j
  have hcont : ∀ i j, Continuous fun ε => Me ε i j := fun i j => by
    refine continuous_finsetSum _ fun T _ => ?_
    split_ifs
    · exact continuous_srFullPos _ _
    · exact continuous_const
  have hMe0 : ∀ i j, Me 0 i j = ctabs c A B R σ g i j := fun i j => by
    refine Finset.sum_congr rfl fun T _ => ?_
    simp [cε, srFullPos_zero, toB]
  have htend : ∀ i j, Tendsto (fun ε => Me ε i j) (𝓝[>] 0) (𝓝 (ctabs c A B R σ g i j)) := fun i j => by
    rw [← hMe0 i j]
    exact ((hcont i j).tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto ((htend i₁ j₁).mul (htend i₂ j₂)) ((htend i₁ j₂).mul (htend i₂ j₁)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨h1, h2⟩ := isStronglyRayleigh_srFullPos hSR (Set.mem_Ioi.mp hε)
  rw [← hcε] at h1 h2
  have hpε : ∀ S, 0 < cε ε S := fun S => by
    have := h2 ((suppEquiv n).symm S); unfold toB at this; rwa [Equiv.apply_symm_apply] at this
  obtain ⟨c₁, e1, e2, e3, e4⟩ := exists_sym_pos h1 hpε A B R σ hR g hAR hBR g subset_rfl
  obtain ⟨h3, h4⟩ := symR_sr e1 e2 A
  obtain ⟨h5, h6⟩ := symR_sr h3 h4 B
  have heq : ∀ i j, Me ε i j = ctabs (symR (symR c₁ A) B) A B R σ g i j := fun i j => by
    rw [ctabs_symR _ R σ g B (Or.inr hAB.symm) (Or.inl rfl) fun r hr => Or.inr (hBR r hr),
      ctabs_symR _ R σ g A (Or.inl rfl) (Or.inr hAB) fun r hr => Or.inr (hAR r hr), e4]
  obtain ⟨h7, h8⟩ := ctabs_sym h6 (isRealStableMA_of_isStronglyRayleigh h5) hAB
    (symR_inv_other hAB.symm (symR_inv _ _)) (symR_inv _ _) R σ hR g
    (fun r hr => symR_inv_other (hBR r hr) (symR_inv_other (hAR r hr) (e3 r hr))) hAR hBR
  rw [heq, heq, heq, heq]
  exact box_of_adjacent h7 h8 i₁ i₂ j₁ j₂ hii hbig.1 hjj hbig.2

end caps

/-- Table of two counts under windows on `S` and caps on `g`. -/
def tabS {ι : Type*} {M : ℕ} (d : ℕ) (μ : Finset (Fin M) → ℝ) (F : ι → Finset (Fin M))
    (u v : ι) (S g : Finset ι) (lo hi σ : ι → ℕ) (i j : ℕ) : ℝ :=
  ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
    if ((T ∩ F u).card = i ∧ (T ∩ F v).card = j) ∧
      (∀ s ∈ S, lo s ≤ (T ∩ F s).card ∧ (T ∩ F s).card ≤ hi s) ∧ (∀ r ∈ g, (T ∩ F r).card ≤ σ r)
    then μ T else 0

lemma tabS_base {ι : Type*} {M d : ℕ} {μ : Finset (Fin M) → ℝ} (hSR : IsHomogeneousSR d μ)
    (F : ι → Finset (Fin M)) (hF : ∀ r s, r ≠ s → Disjoint (F r) (F s))
    (u v : ι) (huv : u ≠ v) (g : Finset ι) (hu : u ∉ g) (hv : v ∉ g) (lo hi σ : ι → ℕ) :
    RR2 (tabS d μ F u v ∅ g lo hi σ) := by
  classical
  have h := ctabs_rr2 (c := fun T => if T.card = d then μ T else 0) (isStronglyRayleigh_subsetToBool hSR)
    (hF u v huv) F σ hF g
    (fun r hr => hF u r fun h => hu (h ▸ hr)) (fun r hr => hF v r fun h => hv (h ▸ hr))
  have heq : tabS d μ F u v ∅ g lo hi σ =
      ctabs (fun T => if T.card = d then μ T else 0) (F u) (F v) F σ g := by
    funext i j
    unfold tabS ctabs
    rw [← sum_card_eq_real]
    refine Finset.sum_congr rfl fun T _ => ?_
    unfold Caps
    by_cases h1 : T.card = d <;> simp [h1]
  rw [heq]; exact h

/-- **RR2 under short windows and any caps.** -/
theorem tabS_rr2 {ι : Type*} [DecidableEq ι] (u v : ι) (huv : u ≠ v) (g : Finset ι) (hu : u ∉ g)
    (hv : v ∉ g) (lo hi σ : ι → ℕ) (S : Finset ι) (huS : u ∉ S) (hvS : v ∉ S)
    (hSg : Disjoint S g) (hw : ∀ s ∈ S, hi s ≤ lo s + 1) :
    ∀ {M d : ℕ} {μ : Finset (Fin M) → ℝ}, IsHomogeneousSR d μ →
      ∀ F : ι → Finset (Fin M), (∀ r s, r ≠ s → Disjoint (F r) (F s)) →
        RR2 (tabS d μ F u v S g lo hi σ) := by
  classical
  induction S using Finset.induction with
  | empty => intro M d μ hSR F hF; exact tabS_base hSR F hF u v huv g hu hv lo hi σ
  | insert s S hsS ih =>
    intro M d μ hSR F hF
    have hus : u ≠ s := fun h => huS (h ▸ Finset.mem_insert_self _ _)
    have hvs : v ≠ s := fun h => hvS (h ▸ Finset.mem_insert_self _ _)
    have hsg : s ∉ g := Finset.disjoint_left.mp hSg (Finset.mem_insert_self _ _)
    let φ : ℕ → ℕ → Finset (Fin M) → ℝ := fun i j T =>
      if ((T ∩ F u).card = i ∧ (T ∩ F v).card = j) ∧
        (∀ s ∈ S, lo s ≤ (T ∩ F s).card ∧ (T ∩ F s).card ≤ hi s) ∧ (∀ r ∈ g, (T ∩ F r).card ≤ σ r)
      then 1 else 0
    have hsplit : ∀ i j, tabS d μ F u v (insert s S) g lo hi σ i j =
        ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
          if lo s ≤ (T ∩ F s).card ∧ (T ∩ F s).card ≤ hi s then μ T * φ i j T else 0 := by
      intro i j
      unfold tabS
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
    have hφ : ∀ i j T, φ i j (T ∩ (F s)ᶜ) = φ i j T := by
      intro i j T
      dsimp only [φ]
      rw [hint u hus, hint v hvs]
      refine if_congr (and_congr Iff.rfl (and_congr ?_ ?_)) rfl rfl
      · exact forall₂_congr fun t ht => by rw [hint t (fun h => hsS (h ▸ ht))]
      · exact forall₂_congr fun r hr => by rw [hint r (fun h => hsg (h ▸ hr))]
    rcases elim_window hSR (F s) (lo s) (hi s) (hw s (Finset.mem_insert_self _ _)) with
      h0 | ⟨M', d', ν, e, hν, hsum⟩
    · intro i₁ i₂ j₁ j₂ _ _
      have hz : ∀ i j, tabS d μ F u v (insert s S) g lo hi σ i j = 0 := by
        intro i j
        rw [hsplit]
        refine Finset.sum_eq_zero fun T hT => ?_
        split_ifs with h
        · rw [h0 T hT h, zero_mul]
        · rfl
      simp [hz]
    · have heq : tabS d μ F u v (insert s S) g lo hi σ =
          tabS d' ν (fun r => (F r).map e) u v S g lo hi σ := by
        funext i j
        rw [hsplit, hsum _ (hφ i j)]
        unfold tabS
        refine Finset.sum_congr rfl fun T _ => ?_
        dsimp only [φ]
        simp only [card_inter_map, mul_ite, mul_one, mul_zero]
      rw [heq]
      exact ih (fun h => huS (Finset.mem_insert_of_mem h))
        (fun h => hvS (Finset.mem_insert_of_mem h))
        (Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hSg)
        (fun t ht => hw t (Finset.mem_insert_of_mem ht)) hν _ fun r t hrt => (Finset.disjoint_map e).mpr (hF r t hrt)

/-- `tabS_rr2`; the two probed sets may carry constraints too. -/
theorem probe_caps {ι : Type*} [DecidableEq ι] {M d : ℕ} {μ : Finset (Fin M) → ℝ}
    (hSR : IsHomogeneousSR d μ) (Q : ι → Finset (Fin M))
    (hQ : ∀ r s, r ≠ s → Disjoint (Q r) (Q s)) (lo hi σ : ι → ℕ) (S g : Finset ι)
    (hSg : Disjoint S g) (hw : ∀ s ∈ S, hi s ≤ lo s + 1) (s t : ι) (hst : s ≠ t) :
    RR2 (fun i j => ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
      if ((T ∩ Q s).card = i ∧ (T ∩ Q t).card = j) ∧
        (∀ r ∈ S, lo r ≤ (T ∩ Q r).card ∧ (T ∩ Q r).card ≤ hi r) ∧ (∀ r ∈ g, (T ∩ Q r).card ≤ σ r)
      then μ T else 0) := by
  classical
  let S' := (S.erase s).erase t
  let g' := (g.erase s).erase t
  have hbase := tabS_rr2 s t hst g' (by simp [g']) (by simp [g']) lo hi σ S' (by simp [S']) (by simp [S'])
    (Finset.disjoint_of_subset_left
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) (Finset.disjoint_of_subset_right
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) hSg))
    (fun r hr => hw r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))) hSR Q hQ
  let ok : ι → ℕ → Prop := fun r i => (r ∈ S → lo r ≤ i ∧ i ≤ hi r) ∧ (r ∈ g → i ≤ σ r)
  let a : ι → ℕ → ℝ := fun r i => if ok r i then 1 else 0
  have ha : ∀ r i, 0 ≤ a r i := fun r i => by dsimp only [a]; split_ifs <;> norm_num
  have hall : ∀ T : Finset (Fin M),
      ((∀ r ∈ S, lo r ≤ (T ∩ Q r).card ∧ (T ∩ Q r).card ≤ hi r) ∧ (∀ r ∈ g, (T ∩ Q r).card ≤ σ r)) ↔
      ok s (T ∩ Q s).card ∧ ok t (T ∩ Q t).card ∧
        (∀ r ∈ S', lo r ≤ (T ∩ Q r).card ∧ (T ∩ Q r).card ≤ hi r) ∧ (∀ r ∈ g', (T ∩ Q r).card ≤ σ r) := by
    intro T
    simp only [ok]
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
        (∀ r ∈ S, lo r ≤ (T ∩ Q r).card ∧ (T ∩ Q r).card ≤ hi r) ∧ (∀ r ∈ g, (T ∩ Q r).card ≤ σ r)
      then μ T else 0) = a s i * a t j * tabS d μ Q s t S' g' lo hi σ i j := by
    intro i j
    unfold tabS
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [hall]
    by_cases h1 : (T ∩ Q s).card = i ∧ (T ∩ Q t).card = j
    · obtain ⟨rfl, rfl⟩ := h1
      dsimp only [a]
      by_cases h2 : ok s (T ∩ Q s).card <;> by_cases h3 : ok t (T ∩ Q t).card <;> simp [h2, h3]
    · simp only [h1, false_and, ite_false, mul_zero]
  intro i₁ i₂ j₁ j₂ h₁ h₂
  dsimp only
  rw [heq, heq, heq, heq]
  exact IntervalUrns.StronglyRayleighLadder.rr2_mul_row_col hbase (ha s) (ha t) i₁ i₂ j₁ j₂ h₁ h₂

end Trunc
