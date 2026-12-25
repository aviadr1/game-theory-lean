import research.SequentialTruncation.OneCapWindows

/-! Negative association with short windows, full-group exclusions and one cap. The proofs
follow `ProbeAssociation`; the cap enters through `probe_cap` and `same_cap`. -/

namespace Trunc

open scoped BigOperators
open IntervalUrns IntervalUrns.Conjectures IntervalUrns.CoupConjectures
open IntervalUrns.MobiusRayleighContraction
open IntervalUrns.RealStablePolyaSchur
open IntervalUrns.StronglyRayleighGeneral
open IntervalUrns.StronglyRayleighSynthesis

/-- A measure cut by "at most `τ` marks in `T₀`". -/
def cutM {M : ℕ} (μ : Finset (Fin M) → ℝ) (T₀ : Finset (Fin M)) (τ : ℕ) (T : Finset (Fin M)) : ℝ :=
  if (T ∩ T₀).card ≤ τ then μ T else 0

lemma cutM_probe {ι : Type*} [Fintype ι] [DecidableEq ι] {M d : ℕ} {μ : Finset (Fin M) → ℝ}
    (hSR : IsHomogeneousSR d μ) (T₀ : Finset (Fin M)) (τ : ℕ) (Q : ι → Finset (Fin M))
    (hQ : ∀ r s, r ≠ s → Disjoint (Q r) (Q s)) (hQT : ∀ r, Disjoint T₀ (Q r) ∨ Q r = T₀)
    (lo hi : ι → ℕ) (S g : Finset ι)
    (hSg : Disjoint S g) (hw : ∀ s ∈ S, hi s ≤ lo s + 1) (hST : ∀ r ∈ S, Disjoint T₀ (Q r))
    (hgT : ∀ r ∈ g, Disjoint T₀ (Q r)) (s t : ι) (hst : s ≠ t) :
    RR2 (fun i j => ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
      if ((T ∩ Q s).card = i ∧ (T ∩ Q t).card = j) ∧
        (∀ r ∈ S, lo r ≤ (T ∩ Q r).card ∧ (T ∩ Q r).card ≤ hi r) ∧ (∀ r ∈ g, ¬ Q r ⊆ T)
      then cutM μ T₀ τ T else 0) := by
  classical
  let e : ℕ → ℝ := fun i => if i ≤ τ then 1 else 0
  have he : ∀ i, 0 ≤ e i := fun i => by dsimp only [e]; split_ifs <;> norm_num
  have h1 : ∀ i : ℕ, (0:ℝ) ≤ (fun _ => 1) i := fun _ => zero_le_one
  have hbase := probe_rr2 hSR Q hQ lo hi S g hSg hw s t hst
  by_cases hs : Q s = T₀
  · have h := IntervalUrns.StronglyRayleighLadder.rr2_mul_row_col hbase he h1
    convert h using 3 with i j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    unfold cutM
    by_cases h2 : (T ∩ Q s).card = i
    · subst h2; rw [← hs]
      by_cases h3 : (T ∩ Q s).card ≤ τ <;> simp [e, h3]
    · simp [h2]
  by_cases ht : Q t = T₀
  · have h := IntervalUrns.StronglyRayleighLadder.rr2_mul_row_col hbase h1 he
    convert h using 3 with i j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    unfold cutM
    by_cases h2 : (T ∩ Q t).card = j
    · subst h2; rw [← ht]
      by_cases h3 : (T ∩ Q t).card ≤ τ <;> simp [e, h3]
    · simp [h2]
  let Q' : ι → Finset (Fin M) := fun r => Q r \ T₀
  have hQ' : ∀ r, Disjoint T₀ (Q r) → Q' r = Q r := fun r h => Finset.sdiff_eq_self_of_disjoint h.symm
  have h := probe_cap hSR Q' (fun r s hrs => Finset.disjoint_of_subset_left Finset.sdiff_subset
    (Finset.disjoint_of_subset_right Finset.sdiff_subset (hQ r s hrs))) lo hi S g hSg hw s t hst T₀
    (fun r => Finset.disjoint_sdiff) τ
  rw [hQ' s ((hQT s).resolve_right hs), hQ' t ((hQT t).resolve_right ht)] at h
  convert h using 3 with i j
  refine Finset.sum_congr rfl fun T _ => ?_
  have e1 : (∀ r ∈ S, lo r ≤ (T ∩ Q' r).card ∧ (T ∩ Q' r).card ≤ hi r) ↔
      ∀ r ∈ S, lo r ≤ (T ∩ Q r).card ∧ (T ∩ Q r).card ≤ hi r :=
    forall₂_congr fun r hr => by rw [hQ' r (hST r hr)]
  have e2 : (∀ r ∈ g, ¬ Q' r ⊆ T) ↔ ∀ r ∈ g, ¬ Q r ⊆ T :=
    forall₂_congr fun r hr => by rw [hQ' r (hgT r hr)]
  simp only [e1, e2, cutM, ← ite_and, and_assoc]

section cutpairs

variable {M n p d : ℕ} {μ : Finset (Fin M) → ℝ} (hSR : IsHomogeneousSR d μ)
  (b : Fin M → Fin n) (F : Fin p → Finset (Fin M)) (Ex : Finset (Fin p))
  (hF : ∀ r s, r ≠ s → Disjoint (F r) (F s)) (hInv : ∀ k, Inv (F k) μ)
  (hb1 : ∀ k, ∀ x ∈ F k, ∀ y, b y = b x → y = x)
  (lo hi : Fin n → ℕ) (hw : ∀ r, hi r ≤ lo r + 1) (k₀ : Fin p) (hk₀ : k₀ ∉ Ex) (τ : ℕ)

/-- The weight with the cap on the free part of group `k₀`. -/
def fullC (T : Finset (Fin M)) : ℝ :=
  full (μ := cutM μ (fr b F lo hi k₀) τ) b F Ex lo hi T

lemma fullC_eq (T : Finset (Fin M)) : fullC (μ := μ) b F Ex lo hi k₀ τ T =
    if (T ∩ fr b F lo hi k₀).card ≤ τ then full (μ := μ) b F Ex lo hi T else 0 := by
  unfold fullC full exc cutM
  split_ifs <;> rfl

include hSR in
lemma cutM_nonneg (T₀ : Finset (Fin M)) : ∀ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
    0 ≤ cutM μ T₀ τ T := fun T hT => by
  unfold cutM; split_ifs; exacts [hSR.1 T hT, le_rfl]

include hSR in
lemma fullC_nonneg : ∀ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
    0 ≤ fullC (μ := μ) b F Ex lo hi k₀ τ T := fun T hT => by
  rw [fullC_eq]; split_ifs; exacts [full_nonneg hSR b F Ex lo hi T hT, le_rfl]

include hF hInv hb1 in
lemma fullC_inv (k : Fin p) : Inv (fr b F lo hi k) (fullC (μ := μ) b F Ex lo hi k₀ τ) := by
  intro T T' h1 h2
  rw [fullC_eq, fullC_eq, full_inv b F Ex hF hInv hb1 lo hi k T T' h1 h2]
  have : (T ∩ fr b F lo hi k₀).card = (T' ∩ fr b F lo hi k₀).card := by
    by_cases hk : k₀ = k
    · subst hk; exact h2
    · have hd : Disjoint (fr b F lo hi k₀) (fr b F lo hi k) :=
        Qs_disjoint b F hF lo hi (.inr k₀) (.inr k) (by simpa using hk)
      rw [inter_eq_of_disjoint h1 hd]
  rw [this]

include hF in
lemma Qs_cap (s : Fin n ⊕ Fin p) : Disjoint (fr b F lo hi k₀) (Qs b F lo hi s) ∨
    Qs b F lo hi s = fr b F lo hi k₀ := by
  by_cases hs : s = .inr k₀
  · right; rw [hs]; rfl
  · left; exact Qs_disjoint b F hF lo hi (.inr k₀) s (Ne.symm hs)

include hSR hF hb1 hw hk₀ in
lemma cut_probe (s t : Fin n ⊕ Fin p) (hst : s ≠ t) :
    RRc d (fullC (μ := μ) b F Ex lo hi k₀ τ) (fun T => (T ∩ Qs b F lo hi s).card)
      (fun T => (T ∩ Qs b F lo hi t).card) := by
  have h := cutM_probe hSR (fr b F lo hi k₀) τ (Qs b F lo hi) (Qs_disjoint b F hF lo hi) (Qs_cap b F hF lo hi k₀) (Sum.elim lo fun _ => 0)
    (Sum.elim hi fun _ => 0) ((SA b F lo hi).map Function.Embedding.inl)
    ((gA b F Ex hi).map Function.Embedding.inr)
    (by rw [Finset.disjoint_left]; simp)
    (by
      intro s hs
      obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hs
      exact hw r)
    (by
      intro s hs
      obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hs
      exact Qs_disjoint b F hF lo hi (.inr k₀) (.inl r) (by simp))
    (by
      intro s hs
      obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hs
      exact Qs_disjoint b F hF lo hi (.inr k₀) (.inr l) (by
        rintro h; rw [Sum.inr.injEq] at h; exact hk₀ (h ▸ (Finset.mem_filter.mp hl).1))) s t hst
  simp only [Finset.forall_mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply,
    Sum.elim_inl] at h
  unfold RRc fullC
  simp only [full_eq b F Ex hb1 lo hi, ← ite_and]
  exact h

include hSR hF hInv hb1 in
/-- Replace the count of the free part of a group by one of its bits. -/
lemma cut_bit {k : Fin p} {c : Finset (Fin M) → ℕ} (hc : InvN (fr b F lo hi k) c)
    (h : RRc d (fullC (μ := μ) b F Ex lo hi k₀ τ) (fun T => (T ∩ fr b F lo hi k).card) c)
    {x : Fin M} (hx : x ∈ fr b F lo hi k) :
    RRc d (fullC (μ := μ) b F Ex lo hi k₀ τ) (fun T => if x ∈ T then 1 else 0) c := by
  have h1 := rr2_bit (d := d) (P := fr b F lo hi k)
    (w := fun j T => if c T = j then fullC (μ := μ) b F Ex lo hi k₀ τ T else 0)
    (fun j T T' h1 h2 => by
      dsimp only; rw [hc T T' h1 h2, fullC_inv b F Ex hF hInv hb1 lo hi k₀ τ k T T' h1 h2])
    (fun j T hT => by
      split_ifs; exacts [fullC_nonneg hSR b F Ex lo hi k₀ τ T hT, le_rfl])
    (by unfold RRc at h; simpa only [ite_and] using h) hx
  unfold RRc
  simpa only [ite_and] using h1

include hSR hF hb1 hw hk₀ in
/-- Two bits of the same group. -/
lemma cut_same {k : Fin p} (hkk : k ≠ k₀) {x y : Fin M} (hxy : x ≠ y) (hx : x ∈ fr b F lo hi k)
    (hy : y ∈ fr b F lo hi k) :
    RRc d (fullC (μ := μ) b F Ex lo hi k₀ τ) (fun T => if x ∈ T then 1 else 0)
      (fun T => if y ∈ T then 1 else 0) := by
  classical
  -- probe the two sites, drop the exclusion of this group
  let Q' : Bool ⊕ (Fin n ⊕ Fin p) → Finset (Fin M) := fun s => match s with
    | .inl c => if c then {x} else {y}
    | .inr s => if s = .inr k then ∅ else Qs b F lo hi s
  have hxQ : ∀ z ∈ fr b F lo hi k, ∀ s, s ≠ .inr k → z ∉ Qs b F lo hi s := fun z hz s hs h =>
    Finset.disjoint_left.mp (Qs_disjoint b F hF lo hi s (.inr k) hs) h hz
  have hQ' : ∀ r s, r ≠ s → Disjoint (Q' r) (Q' s) := by
    have hone : ∀ (c : Bool) s, Disjoint (Q' (.inl c)) (Q' (.inr s)) := by
      intro c s
      dsimp only [Q']
      by_cases hs : s = .inr k
      · rw [ite_eq_left hs]; exact Finset.disjoint_empty_right _
      · rw [ite_eq_right hs]
        split_ifs
        · exact Finset.disjoint_singleton_left.mpr (hxQ x hx s hs)
        · exact Finset.disjoint_singleton_left.mpr (hxQ y hy s hs)
    rintro (c | r) (c' | s) hrs
    · dsimp only [Q']
      cases c <;> cases c' <;> simp_all [Ne.symm hxy]
    · exact hone c s
    · exact (hone c' r).symm
    · dsimp only [Q']
      split_ifs
      · simp
      · simp
      · simp
      · exact Qs_disjoint b F hF lo hi r s fun h => hrs (by rw [h])
  let S' : Finset (Bool ⊕ (Fin n ⊕ Fin p)) :=
    (SA b F lo hi).map (Function.Embedding.inl.trans Function.Embedding.inr)
  let g' : Finset (Bool ⊕ (Fin n ⊕ Fin p)) :=
    ((gA b F Ex hi).erase k).map (Function.Embedding.inr.trans Function.Embedding.inr)
  have h := cutM_probe hSR (fr b F lo hi k₀) τ Q' hQ' (by
      have hdk := Qs_disjoint b F hF lo hi (.inr k₀) (.inr k) (by simpa using hkk.symm)
      rintro (c | s)
      · left
        dsimp only [Q']
        split_ifs
        · exact Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hdk hx)
        · exact Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hdk hy)
      · dsimp only [Q']
        split_ifs
        · left; exact Finset.disjoint_empty_right _
        · exact Qs_cap b F hF lo hi k₀ s) (Sum.elim (fun _ => 0) (Sum.elim lo fun _ => 0))
    (Sum.elim (fun _ => 0) (Sum.elim hi fun _ => 0)) S' g'
    (by rw [Finset.disjoint_left]; simp [S', g'])
    (by
      intro s hs
      obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hs
      exact hw r)
    (by
      intro s hs
      obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hs
      have hd := Qs_disjoint b F hF lo hi (.inr k₀) (.inl r) (by simp)
      change Disjoint _ (if (Sum.inl r : Fin n ⊕ Fin p) = .inr k then ∅ else Qs b F lo hi (.inl r))
      rw [ite_eq_right (by simp)]; exact hd)
    (by
      intro s hs
      obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hs
      obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hl
      have hd := Qs_disjoint b F hF lo hi (.inr k₀) (.inr l) (by
        rintro h; rw [Sum.inr.injEq] at h; exact hk₀ (h ▸ (Finset.mem_filter.mp h2).1))
      change Disjoint _ (if (Sum.inr l : Fin n ⊕ Fin p) = .inr k then ∅ else Qs b F lo hi (.inr l))
      rw [ite_eq_right (by simpa using h1)]; exact hd) (.inl true) (.inl false) (by simp)
  let C : Finset (Fin M) → Prop := fun T =>
    (∀ r ∈ SA b F lo hi, lo r ≤ (T ∩ Qs b F lo hi (.inl r)).card ∧
        (T ∩ Qs b F lo hi (.inl r)).card ≤ hi r) ∧
      (∀ l ∈ (gA b F Ex hi).erase k, ¬ fr b F lo hi l ⊆ T)
  have hC : ∀ T, ((∀ r ∈ S', (Sum.elim (fun _ => 0) (Sum.elim lo fun _ => 0) : _ → ℕ) r ≤ (T ∩ Q' r).card ∧
      (T ∩ Q' r).card ≤ (Sum.elim (fun _ => 0) (Sum.elim hi fun _ => 0) : _ → ℕ) r) ∧
      (∀ r ∈ g', ¬ Q' r ⊆ T)) ↔ C T := by
    intro T
    simp only [S', g', Finset.forall_mem_map]
    refine and_congr (forall₂_congr fun r hr => ?_) (forall₂_congr fun l hl => ?_)
    · simp [Q']
    · have : l ≠ k := (Finset.mem_erase.mp hl).1
      simp [Q', this, Qs]
  have hbx : ∀ (z : Fin M) (T : Finset (Fin M)), (T ∩ {z}).card = if z ∈ T then 1 else 0 := by
    intro z T
    split_ifs with h
    · rw [Finset.inter_singleton_of_mem h, Finset.card_singleton]
    · rw [Finset.inter_singleton_of_notMem h, Finset.card_empty]
  let N : ℕ → ℕ → ℝ := fun i j => ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
    if ((if x ∈ T then 1 else 0) = i ∧ (if y ∈ T then 1 else 0) = j) ∧ C T then cutM μ (fr b F lo hi k₀) τ T else 0
  have hN : RR2 N := by
    simp only [hC] at h
    simpa only [Q', ite_true, Bool.false_eq_true, ite_false, hbx] using h
  let D : ℕ → ℕ → ℝ := fun i j => ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
    if (if x ∈ T then 1 else 0) = i ∧ (if y ∈ T then 1 else 0) = j then
      fullC (μ := μ) b F Ex lo hi k₀ τ T else 0
  have hfull : ∀ T, fullC (μ := μ) b F Ex lo hi k₀ τ T =
      if C T ∧ (k ∈ gA b F Ex hi → ¬ fr b F lo hi k ⊆ T) then cutM μ (fr b F lo hi k₀) τ T else 0 := by
    intro T
    unfold fullC
    rw [full_eq b F Ex hb1 lo hi]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun l hl => h2 l (Finset.mem_of_mem_erase hl)⟩, h2 k⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun l hl => ?_⟩
      by_cases hlk : l = k
      · subst hlk; exact h3 hl
      · exact h2 l (Finset.mem_erase.mpr ⟨hlk, hl⟩)
  have hle : ∀ i j, D i j ≤ N i j := by
    intro i j
    refine Finset.sum_le_sum fun T hT => ?_
    have := cutM_nonneg hSR τ (fr b F lo hi k₀) T hT
    rw [hfull]
    by_cases h1 : (if x ∈ T then 1 else 0) = i ∧ (if y ∈ T then 1 else 0) = j
    · by_cases h2 : C T
      · rw [ite_eq_left h1, ite_eq_left (show (_ ∧ _) ∧ C T from ⟨h1, h2⟩)]
        split_ifs; exacts [le_rfl, this]
      · rw [ite_eq_left h1, ite_eq_right (show ¬ (C T ∧ _) from fun h => h2 h.1)]
        exact ite_nonneg this le_rfl
    · rw [ite_eq_right h1]
      exact ite_nonneg this le_rfl
  have heq : ∀ i j, i = 0 ∨ j = 0 → D i j = N i j := by
    intro i j hij
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [hfull]
    by_cases h1 : (if x ∈ T then 1 else 0) = i ∧ (if y ∈ T then 1 else 0) = j
    · have h3 : ¬ fr b F lo hi k ⊆ T := by
        intro hs
        rw [ite_eq_left (hs hx), ite_eq_left (hs hy)] at h1
        omega
      simp [h1, h3]
    · simp [h1]
  have hDnn : ∀ i j, 0 ≤ D i j := fun i j => Finset.sum_nonneg fun T hT =>
    ite_nonneg (fullC_nonneg hSR b F Ex lo hi k₀ τ T hT) le_rfl
  have hbig : ∀ i j, 2 ≤ i ∨ 2 ≤ j → D i j = 0 := fun i j hij =>
    Finset.sum_eq_zero fun T _ => ite_eq_right (by split_ifs <;> omega)
  change RR2 D
  intro i₁ i₂ j₁ j₂ hi' hj'
  by_cases hb : 2 ≤ i₂ ∨ 2 ≤ j₂
  · rw [hbig i₂ j₂ hb, mul_zero]; exact mul_nonneg (hDnn _ _) (hDnn _ _)
  rcases hi'.eq_or_lt with h3 | h3
  · subst h3; exact (mul_comm _ _).le
  rcases hj'.eq_or_lt with h4 | h4
  · subst h4; exact le_rfl
  obtain rfl : i₁ = 0 := by omega
  obtain rfl : j₁ = 0 := by omega
  rw [heq 0 0 (Or.inl rfl), heq 0 j₂ (Or.inl rfl), heq i₂ 0 (Or.inr rfl)]
  have h00 : 0 ≤ N 0 0 := heq 0 0 (Or.inl rfl) ▸ hDnn 0 0
  exact (mul_le_mul_of_nonneg_left (hle _ _) h00).trans (hN 0 i₂ 0 j₂ hi' hj')

include hSR hF hInv hb1 hw hk₀ in
/-- Two bits of the capped group. -/
lemma cut_same₀ {x y : Fin M} (hxy : x ≠ y) (hx : x ∈ fr b F lo hi k₀)
    (hy : y ∈ fr b F lo hi k₀) :
    RRc d (fullC (μ := μ) b F Ex lo hi k₀ τ) (fun T => if x ∈ T then 1 else 0)
      (fun T => if y ∈ T then 1 else 0) := by
  classical
  have hfun : fullC (μ := μ) b F Ex lo hi k₀ τ = fun T =>
      if (T ∩ fr b F lo hi k₀).card ≤ τ then full (μ := μ) b F Ex lo hi T else 0 :=
    funext fun T => fullC_eq b F Ex lo hi k₀ τ T
  rw [hfun]
  refine same_cap (full_inv b F Ex hF hInv hb1 lo hi k₀) (full_nonneg hSR b F Ex lo hi) τ hxy hx hy ?_
  have hkg : k₀ ∉ gA b F Ex hi := fun h => hk₀ (Finset.mem_filter.mp h).1
  let Q' : Bool ⊕ (Fin n ⊕ Fin p) → Finset (Fin M) := fun s => match s with
    | .inl c => if c then {x} else (fr b F lo hi k₀).erase x
    | .inr s => if s = .inr k₀ then ∅ else Qs b F lo hi s
  have hxQ : ∀ z ∈ fr b F lo hi k₀, ∀ s, s ≠ .inr k₀ → z ∉ Qs b F lo hi s := fun z hz s hs h =>
    Finset.disjoint_left.mp (Qs_disjoint b F hF lo hi s (.inr k₀) hs) h hz
  have hQ' : ∀ r s, r ≠ s → Disjoint (Q' r) (Q' s) := by
    have hone : ∀ (c : Bool) s, Disjoint (Q' (.inl c)) (Q' (.inr s)) := by
      intro c s
      dsimp only [Q']
      by_cases hs : s = .inr k₀
      · rw [ite_eq_left hs]; exact Finset.disjoint_empty_right _
      · rw [ite_eq_right hs]
        split_ifs
        · exact Finset.disjoint_singleton_left.mpr (hxQ x hx s hs)
        · exact Finset.disjoint_left.mpr fun z hz => hxQ z (Finset.mem_of_mem_erase hz) s hs
    rintro (c | r) (c' | s) hrs
    · dsimp only [Q']
      cases c <;> cases c' <;> simp_all [Ne.symm hxy]
    · exact hone c s
    · exact (hone c' r).symm
    · dsimp only [Q']
      split_ifs
      · simp
      · simp
      · simp
      · exact Qs_disjoint b F hF lo hi r s fun h => hrs (by rw [h])
  let S' : Finset (Bool ⊕ (Fin n ⊕ Fin p)) :=
    (SA b F lo hi).map (Function.Embedding.inl.trans Function.Embedding.inr)
  let g' : Finset (Bool ⊕ (Fin n ⊕ Fin p)) :=
    (gA b F Ex hi).map (Function.Embedding.inr.trans Function.Embedding.inr)
  have h := probe_rr2 hSR Q' hQ' (Sum.elim (fun _ => 0) (Sum.elim lo fun _ => 0))
    (Sum.elim (fun _ => 0) (Sum.elim hi fun _ => 0)) S' g'
    (by rw [Finset.disjoint_left]; simp [S', g'])
    (by
      intro s hs
      obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hs
      exact hw r) (.inl true) (.inl false) (by simp)
  have hbx : ∀ (z : Fin M) (T : Finset (Fin M)), (T ∩ {z}).card = if z ∈ T then 1 else 0 := by
    intro z T
    split_ifs with h
    · rw [Finset.inter_singleton_of_mem h, Finset.card_singleton]
    · rw [Finset.inter_singleton_of_notMem h, Finset.card_empty]
  unfold RRc
  convert h using 3 with i j
  refine Finset.sum_congr rfl fun T _ => ?_
  have e1 : (∀ r ∈ S', (Sum.elim (fun _ => 0) (Sum.elim lo fun _ => 0) : _ → ℕ) r ≤ (T ∩ Q' r).card ∧
      (T ∩ Q' r).card ≤ (Sum.elim (fun _ => 0) (Sum.elim hi fun _ => 0) : _ → ℕ) r) ↔
      ∀ r ∈ SA b F lo hi, lo r ≤ (T ∩ Qs b F lo hi (.inl r)).card ∧
        (T ∩ Qs b F lo hi (.inl r)).card ≤ hi r := by
    simp only [S', Finset.forall_mem_map]
    exact forall₂_congr fun r hr => by simp [Q']
  have e2 : (∀ r ∈ g', ¬ Q' r ⊆ T) ↔ ∀ l ∈ gA b F Ex hi, ¬ fr b F lo hi l ⊆ T := by
    simp only [g', Finset.forall_mem_map]
    refine forall₂_congr fun l hl => ?_
    have : l ≠ k₀ := fun h => hkg (h ▸ hl)
    simp [Q', this, Qs]
  rw [full_eq b F Ex hb1 lo hi]
  simp only [e1, e2, ← ite_and]
  simp only [Q', ite_true, Bool.false_eq_true, ite_false, hbx]

include hSR hF hInv hb1 hw hk₀ in
/-- RR2 for the counts of any two units. -/
theorem cut_units (u v : Fin n) (huv : u ≠ v) :
    RRc d (fullC (μ := μ) b F Ex lo hi k₀ τ) (fun T => cnt b T u) (fun T => cnt b T v) := by
  have hcase : ∀ r, r ∈ SA b F lo hi ∨ ∃ k, ∃ x ∈ fr b F lo hi k, b x = r := by
    intro r
    by_cases hr : r ∈ SA b F lo hi
    · exact Or.inl hr
    · right
      by_contra hcon
      push Not at hcon
      exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcon⟩)
  have hplain : ∀ r ∈ SA b F lo hi, (fun T => cnt b T r) = fun T => (T ∩ Qs b F lo hi (.inl r)).card :=
    fun r hr => by funext T; rw [Qs_inl b F lo hi hr]; rfl
  have hbit : ∀ k, ∀ x ∈ fr b F lo hi k, (fun T => cnt b T (b x)) = fun T => if x ∈ T then 1 else 0 :=
    fun k x hx => by funext T; exact cnt_single b F hb1 (Finset.mem_filter.mp hx).1 T
  have hprobe := cut_probe hSR b F Ex hF hb1 lo hi hw k₀ hk₀ τ
  have hinvQ : ∀ k s, s ≠ .inr k →
      InvN (fr b F lo hi k) (fun T => (T ∩ Qs b F lo hi s).card) := by
    intro k s hs T T' h1 _
    dsimp only
    rw [inter_eq_of_disjoint h1 (Qs_disjoint b F hF lo hi s (.inr k) hs)]
  have hmix : ∀ r ∈ SA b F lo hi, ∀ k, ∀ x ∈ fr b F lo hi k,
      RRc d (fullC (μ := μ) b F Ex lo hi k₀ τ) (fun T => cnt b T (b x)) (fun T => cnt b T r) := by
    intro r hr k x hx
    rw [hplain r hr, hbit k x hx]
    exact cut_bit hSR b F Ex hF hInv hb1 lo hi k₀ τ (hinvQ k (.inl r) (by simp))
      (hprobe (.inr k) (.inl r) (by simp)) hx
  rcases hcase u with hu | ⟨k, x, hx, rfl⟩ <;> rcases hcase v with hv | ⟨l, y, hy, rfl⟩
  · rw [hplain u hu, hplain v hv]
    exact hprobe (.inl u) (.inl v) (by simpa using huv)
  · exact (hmix u hu l y hy).symm
  · exact hmix v hv k x hx
  · rw [hbit k x hx, hbit l y hy]
    by_cases hkl : k = l
    · subst hkl
      by_cases hk : k = k₀
      · subst hk
        exact cut_same₀ hSR b F Ex hF hInv hb1 lo hi hw k hk₀ τ (fun h => huv (h ▸ rfl)) hx hy
      · exact cut_same hSR b F Ex hF hb1 lo hi hw k₀ hk₀ τ hk (fun h => huv (h ▸ rfl)) hx hy
    · have h1 : RRc d (fullC (μ := μ) b F Ex lo hi k₀ τ) (fun T => if x ∈ T then 1 else 0)
          (fun T => (T ∩ fr b F lo hi l).card) :=
        cut_bit hSR b F Ex hF hInv hb1 lo hi k₀ τ (hinvQ k (.inr l) (by simpa using Ne.symm hkl))
          (hprobe (.inr k) (.inr l) (by simpa using hkl)) hx
      refine (cut_bit hSR b F Ex hF hInv hb1 lo hi k₀ τ ?_ h1.symm hy).symm
      intro T T' h2 _
      have h3 : x ∉ fr b F lo hi l := fun h => Finset.disjoint_left.mp (hF k l hkl)
        (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp h).1
      have h4 : x ∈ T ↔ x ∈ T' := by simpa [h3] using Finset.ext_iff.mp h2 x
      simp only [h4]

include hb1 in
/-- With the windows, the marks of a group are the free ones and the pinned ones. -/
lemma card_group (k : Fin p) (T : Finset (Fin M)) (hT : InWin lo hi (cnt b T)) :
    (T ∩ F k).card = (T ∩ fr b F lo hi k).card + ((F k).filter fun x => 1 ≤ lo (b x)).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, fr, Finset.mem_filter]
    by_cases hx : x ∈ F k
    · have h1 := hT (b x)
      rw [cnt_single b F hb1 hx] at h1
      by_cases hxT : x ∈ T
      · rw [ite_eq_left hxT] at h1
        rcases Nat.eq_zero_or_pos (lo (b x)) with h3 | h3
        · simp [hxT, hx, h3, h1.2]
        · simp [hxT, hx, Nat.succ_le_of_lt h3]
      · rw [ite_eq_right hxT] at h1
        have h3 : lo (b x) = 0 := by omega
        simp [hxT, h3]
    · simp [hx]
  · rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2.1
    have h2 := (Finset.mem_filter.mp hx').2
    omega

include hSR hF hInv hb1 hw hk₀ in
/-- RR2 for any two units with the cap on the whole group. -/
theorem cap_units (u v : Fin n) (huv : u ≠ v) :
    RRc d (full (μ := cutM μ (F k₀) τ) b F Ex lo hi) (fun T => cnt b T u) (fun T => cnt b T v) := by
  let p₁ := ((F k₀).filter fun x => 1 ≤ lo (b x)).card
  by_cases hp : p₁ ≤ τ
  · have h : full (μ := cutM μ (F k₀) τ) b F Ex lo hi = fullC (μ := μ) b F Ex lo hi k₀ (τ - p₁) := by
      funext T
      unfold fullC full exc cutM
      by_cases hT : InWin lo hi (cnt b T)
      · have h1 := card_group b F hb1 lo hi k₀ T hT
        have h2 : (T ∩ F k₀).card ≤ τ ↔ (T ∩ fr b F lo hi k₀).card ≤ τ - p₁ := by
          change _ = _ + p₁ at h1; omega
        simp only [h2]
      · simp [hT]
    rw [h]
    exact cut_units hSR b F Ex hF hInv hb1 lo hi hw k₀ hk₀ _ u v huv
  · have h : full (μ := cutM μ (F k₀) τ) b F Ex lo hi = fun _ => 0 := by
      funext T
      unfold full exc cutM
      by_cases hT : InWin lo hi (cnt b T)
      · have h1 := card_group b F hb1 lo hi k₀ T hT
        have h2 : ¬ (T ∩ F k₀).card ≤ τ := by change _ = _ + p₁ at h1; omega
        simp [h2]
      · simp [hT]
    rw [h]
    intro i₁ i₂ j₁ j₂ _ _
    simp

end cutpairs

/-- **Negative association with short windows full-group exclusions and one cap**, homogeneous case. -/
theorem law_na_cap {M n p d : ℕ} {μ : Finset (Fin M) → ℝ} (hSR : IsHomogeneousSR d μ)
    (b : Fin M → Fin n) (F : Fin p → Finset (Fin M)) (Ex : Finset (Fin p))
    (hF : ∀ r s, r ≠ s → Disjoint (F r) (F s)) (hInv : ∀ k, Inv (F k) μ)
    (hb1 : ∀ k, ∀ x ∈ F k, ∀ y, b y = b x → y = x)
    (lo hi : Fin n → ℕ) (hw : ∀ r, hi r ≤ lo r + 1) (k₀ : Fin p) (hk₀ : k₀ ∉ Ex) (τ : ℕ)
    (I J : Finset (Fin n)) (hIJ : Disjoint I J) (f g : Counts n → ℝ)
    (hf : localTest I f) (hg : localTest J g) :
    negCovCounts d (law d (exc (cutM μ (F k₀) τ) F Ex) b lo hi) f g := by
  refine count_law_NA_of_rr2
    (fun ν => ∃ lo hi : Fin n → ℕ, (∀ r, hi r ≤ lo r + 1) ∧ ν = law d (exc (cutM μ (F k₀) τ) F Ex) b lo hi) ?_ ?_ ?_ _
    ⟨lo, hi, hw, rfl⟩ I J hIJ f g hf hg
  · rintro _ ⟨lo, hi, _, rfl⟩ x _
    exact Finset.sum_nonneg fun T hT => by
      unfold exc; split_ifs <;> first | exact cutM_nonneg hSR τ (F k₀) T hT | exact le_rfl
  · rintro _ ⟨lo, hi, hok, rfl⟩ j t p
    refine ⟨fun r => if r = j ∧ p = true then max (lo r) (t.val + 1) else lo r,
      fun r => if r = j ∧ p = false then min (hi r) t.val else hi r, fun r => ?_, ?_⟩
    · have h := hok r
      dsimp only; split_ifs <;> omega
    · funext x
      have hiff : InWin (fun r => if r = j ∧ p = true then max (lo r) (t.val + 1) else lo r)
          (fun r => if r = j ∧ p = false then min (hi r) t.val else hi r) x ↔
          InWin lo hi x ∧ decide (t.val < x j) = p := by
        constructor
        · intro h
          refine ⟨fun r => ?_, ?_⟩
          · have := h r; dsimp only at this; split_ifs at this <;> omega
          · have := h j
            cases p <;> simp at this ⊢ <;> omega
        · rintro ⟨h, hp⟩ r
          have h1 := h r
          dsimp only
          by_cases hr : r = j
          · subst hr
            cases p <;> simp at hp ⊢ <;> omega
          · simp only [hr, false_and, ite_false]; exact h1
      unfold law
      by_cases hp : decide (t.val < x j) = p
      · simp only [hiff, hp, and_true, ite_true]
      · simp only [hiff, hp, and_false, ite_false, Finset.sum_const_zero]
  · rintro _ ⟨lo, hi, hok, rfl⟩ u v huv
    have h := cap_units hSR b F Ex hF hInv hb1 lo hi hok k₀ hk₀ τ u v huv
    have heq : (fun i j => ∑ x ∈ validCounts d n,
        if x u = i ∧ x v = j then law d (exc (cutM μ (F k₀) τ) F Ex) b lo hi x else 0) =
        fun i j => ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
          if cnt b T u = i ∧ cnt b T v = j then full (μ := cutM μ (F k₀) τ) b F Ex lo hi T else 0 := by
      funext i j
      have h1 := sum_law (d := d) (exc (cutM μ (F k₀) τ) F Ex) b lo hi (fun x => if x u = i ∧ x v = j then 1 else 0)
      simp only [mul_ite, mul_one, mul_zero] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun T _ => ?_
      unfold full
      by_cases h2 : InWin lo hi (cnt b T) <;> simp [h2]
    rw [heq]; exact h

/-- **Negative association with short windows full-group exclusions and one cap**, for a general strongly
Rayleigh law. The tests may not look at the excluded groups. -/
theorem word_na_cap {N n p : ℕ} {μ : (Fin N → Bool) → ℝ} (hSR : IsStronglyRayleigh N μ)
    (b : Fin N → Fin n) (F : Fin p → Finset (Fin N)) (Ex : Finset (Fin p))
    (hF : ∀ r s, r ≠ s → Disjoint (F r) (F s))
    (hb1 : ∀ k, ∀ x ∈ F k, ∀ y, b y = b x → y = x)
    (lo hi : Fin n → ℕ) (hw : ∀ r, hi r ≤ lo r + 1) (k₀ : Fin p) (hk₀ : k₀ ∉ Ex) (τ : ℕ)
    (hfree : ∀ k, ∀ x ∈ F k, lo (b x) = 0 ∧ 1 ≤ hi (b x))
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (hI : ∀ k, ∀ x ∈ F k, b x ∉ I) (hJ : ∀ k, ∀ x ∈ F k, b x ∉ J) (f g : Counts n → ℝ)
    (hf : localTest I f) (hg : localTest J g) :
    let ev : (Fin N → Bool) → Prop := fun ω =>
      InWin lo hi (wcnt b ω) ∧ (supportOfBool ω ∩ F k₀).card ≤ τ ∧ ∀ k ∈ Ex, ¬ F k ⊆ supportOfBool ω
    (∑ ω, if ev ω then μ ω * (f (wcnt b ω) * g (wcnt b ω)) else 0) * (∑ ω, if ev ω then μ ω else 0) ≤
    (∑ ω, if ev ω then μ ω * f (wcnt b ω) else 0) * (∑ ω, if ev ω then μ ω * g (wcnt b ω) else 0) := by
  classical
  intro ev
  let F' : Fin p → Finset (Fin (N + N)) := fun k => (F k).image (Fin.castAdd N)
  have hF' : ∀ r s, r ≠ s → Disjoint (F' r) (F' s) := fun r s hrs =>
    (Finset.disjoint_image (Fin.castAdd_injective N N)).mpr (hF r s hrs)
  obtain ⟨ν, hν, hνI, hνs⟩ := exists_sym (symHomog_isHomogeneousSR hSR) F' hF'
  let lo' : Fin (n + N) → ℕ := Fin.addCases lo (fun _ => 0)
  let hi' : Fin (n + N) → ℕ := Fin.addCases hi (fun _ => 1)
  have hw' : ∀ r, hi' r ≤ lo' r + 1 := by
    intro r
    refine Fin.addCases (fun s => ?_) (fun s => ?_) r
    · simp only [lo', hi', Fin.addCases_left]; exact hw s
    · simp [lo', hi']
  have hb1' : ∀ k, ∀ x ∈ F' k, ∀ y, hb b y = hb b x → y = x := by
    intro k x hx y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    revert hy
    refine Fin.addCases (fun w => ?_) (fun w => ?_) y
    · intro hy
      rw [hb_left, hb_left] at hy
      rw [hb1 k z hz w (Fin.castAdd_injective n N hy)]
    · intro hy
      rw [hb_left, hb_right] at hy
      exact absurd (congrArg Fin.val hy) (by simp; omega)
  have hlift : ∀ (K : Finset (Fin n)) (F : Counts n → ℝ), localTest K F →
      localTest (K.map (Fin.castAddEmb N)) (fun x : Counts (n + N) => F fun r => x (Fin.castAdd N r)) := by
    intro K F hF
    refine ⟨fun x y hxy => hF.1 fun r => hxy _, fun x y hxy => hF.2 _ _ fun r hr => ?_⟩
    exact hxy _ (Finset.mem_map.mpr ⟨r, hr, rfl⟩)
  have hna := law_na_cap hν (hb b) F' Ex hF' hνI hb1' lo' hi' hw' k₀ hk₀ τ _ _
    ((Finset.disjoint_map (Fin.castAddEmb N)).mpr hIJ) _ _ (hlift I f hf) (hlift J g hg)
  have hwin : ∀ T, InWin lo' hi' (cnt (hb b) T) ↔ InWin lo hi (cnt b (leftProj T)) := by
    intro T
    constructor
    · intro h r
      have := h (Fin.castAdd N r)
      simpa only [lo', hi', Fin.addCases_left, cnt_hb_left] using this
    · intro h r
      refine Fin.addCases (fun s => ?_) (fun s => ?_) r
      · simp only [lo', hi', Fin.addCases_left, cnt_hb_left]; exact h s
      · simp only [lo', hi', Fin.addCases_right]; exact ⟨Nat.zero_le _, cnt_hb_right b T s⟩
  have hsubF : ∀ (T : Finset (Fin (N + N))) k, F' k ⊆ T ↔ F k ⊆ leftProj T := by
    intro T k; simp [F', Finset.subset_iff, leftProj]
  -- the sums of symmetric tests agree with those of the original law
  have hsum : ∀ h : Counts n → ℝ, (∀ x y : Counts n, (∀ r, (∀ k, ∀ s ∈ F k, b s ≠ r) → x r = y r) →
        h x = h y) →
      (∑ x ∈ validCounts N (n + N), law N (exc (cutM ν (F' k₀) τ) F' Ex) (hb b) lo' hi' x *
        h (fun r => x (Fin.castAdd N r))) = ∑ ω, if ev ω then μ ω * h (wcnt b ω) else 0 := by
    intro h hh
    let ψ : Finset (Fin N) → ℝ := fun S =>
      if InWin lo hi (cnt b S) ∧ (S ∩ F k₀).card ≤ τ ∧ ∀ k ∈ Ex, ¬ F k ⊆ S then h (cnt b S) else 0
    have hψ : ∀ k, Inv (F k) ψ := by
      intro k T T' h1 h2
      have hoff : ∀ r, (∀ s ∈ F k, b s ≠ r) → cnt b T r = cnt b T' r := by
        intro r hr
        unfold cnt
        rw [inter_eq_of_disjoint h1]
        rw [Finset.disjoint_left]
        intro x hx hx'
        exact hr x hx' ((mem_fib _ _ _).mp hx)
      have hin : InWin lo hi (cnt b T) ↔ InWin lo hi (cnt b T') := by
        refine forall_congr' fun r => ?_
        by_cases hr : ∀ s ∈ F k, b s ≠ r
        · rw [hoff r hr]
        · push Not at hr
          obtain ⟨s, hs, rfl⟩ := hr
          obtain ⟨h3, h4⟩ := hfree k s hs
          rw [cnt_single b F hb1 hs, cnt_single b F hb1 hs]
          constructor <;> intro _ <;> split_ifs <;> omega
      have hex : ∀ l, F l ⊆ T ↔ F l ⊆ T' := by
        intro l
        have e2 : ∀ U : Finset (Fin N), F l ⊆ U ↔ (U ∩ F l).card = (F l).card := by
          intro U
          constructor
          · intro h; rw [Finset.inter_eq_right.mpr h]
          · intro h
            exact Finset.inter_eq_right.mp
              (Finset.eq_of_subset_of_card_le Finset.inter_subset_right h.ge)
        rw [e2, e2]
        by_cases hl : l = k
        · subst hl; rw [h2]
        · rw [inter_eq_of_disjoint h1 (hF l k hl)]
      have hhh : h (cnt b T) = h (cnt b T') := hh _ _ fun r hr => hoff r (hr k)
      have hcp : (T ∩ F k₀).card = (T' ∩ F k₀).card := by
        by_cases hl : k₀ = k
        · subst hl; exact h2
        · rw [inter_eq_of_disjoint h1 (hF k₀ k hl)]
      dsimp only [ψ]
      simp only [hin, hex, hhh, hcp]
    have hψ' : ∀ k, Inv (F' k) (fun T => ψ (leftProj T)) := by
      intro k T T' h1 h2
      refine hψ k _ _ ?_ ?_
      · ext x
        have := Finset.ext_iff.mp h1 (Fin.castAdd N x)
        simpa [F', leftProj] using this
      · simpa only [F', leftProj_inter_image_castAdd] using h2
    rw [sum_law (d := N) (exc (cutM ν (F' k₀) τ) F' Ex) (hb b) lo' hi' (fun x => h fun r => x (Fin.castAdd N r))]
    have h1 := sum_symHomog_left μ ψ
    have h2 := hνs _ hψ'
    calc _ = ∑ T ∈ (Finset.univ : Finset (Fin (N + N))).powersetCard N, ν T * ψ (leftProj T) := by
          refine Finset.sum_congr rfl fun T _ => ?_
          have hc : (fun r => cnt (hb b) T (Fin.castAdd N r)) = cnt b (leftProj T) :=
            funext fun r => cnt_hb_left b T r
          have hcc : (T ∩ F' k₀).card = (leftProj T ∩ F k₀).card := leftProj_inter_image_castAdd T (F k₀)
          simp only [hwin, hc, ψ, exc, hsubF, cutM, hcc]
          by_cases h3 : InWin lo hi (cnt b (leftProj T)) <;>
            by_cases h4 : ∀ k ∈ Ex, ¬ F k ⊆ leftProj T <;>
            by_cases h5 : (leftProj T ∩ F k₀).card ≤ τ <;> simp [h3, h4, h5]
      _ = _ := h2
      _ = _ := h1
      _ = _ := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          simp only [ψ, ev, cnt_supp, mul_ite, mul_zero]
  unfold negCovCounts at hna
  have hfI : ∀ x y : Counts n, (∀ r, (∀ k, ∀ s ∈ F k, b s ≠ r) → x r = y r) → f x = f y :=
    fun x y h => hf.2 _ _ fun r hr => h r fun k s hs h' => hI k s hs (h' ▸ hr)
  have hgJ : ∀ x y : Counts n, (∀ r, (∀ k, ∀ s ∈ F k, b s ≠ r) → x r = y r) → g x = g y :=
    fun x y h => hg.2 _ _ fun r hr => h r fun k s hs h' => hJ k s hs (h' ▸ hr)
  have e1 := hsum (fun x => f x * g x) fun x y h => by rw [hfI x y h, hgJ x y h]
  have e2 := hsum (fun _ => 1) fun _ _ _ => rfl
  have e3 := hsum f hfI
  have e4 := hsum g hgJ
  simp only [mul_one] at e2
  rw [← e1, ← e2, ← e3, ← e4]
  exact hna

end Trunc
