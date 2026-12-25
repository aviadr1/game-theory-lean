import research.SequentialTruncation.Symmetrization

/-! Joint negative association with short windows and full-block exclusions. -/

namespace Trunc

open scoped BigOperators
open IntervalUrns IntervalUrns.Conjectures IntervalUrns.CoupConjectures
open IntervalUrns.MobiusRayleighContraction
open IntervalUrns.RealStablePolyaSchur
open IntervalUrns.StronglyRayleighGeneral
open IntervalUrns.StronglyRayleighSynthesis

/-- `table_rr2` over any finite index type; the two probed sets may carry constraints too. -/
theorem probe_rr2 {ι : Type*} [Fintype ι] [DecidableEq ι] {M d : ℕ} {μ : Finset (Fin M) → ℝ}
    (hSR : IsHomogeneousSR d μ) (Q : ι → Finset (Fin M))
    (hQ : ∀ r s, r ≠ s → Disjoint (Q r) (Q s)) (lo hi : ι → ℕ) (S g : Finset ι)
    (hSg : Disjoint S g) (hw : ∀ s ∈ S, hi s ≤ lo s + 1) (s t : ι) (hst : s ≠ t) :
    RR2 (fun i j => ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
      if ((T ∩ Q s).card = i ∧ (T ∩ Q t).card = j) ∧
        (∀ r ∈ S, lo r ≤ (T ∩ Q r).card ∧ (T ∩ Q r).card ≤ hi r) ∧ (∀ r ∈ g, ¬ Q r ⊆ T)
      then μ T else 0) := by
  classical
  let e := Fintype.equivFin ι
  let S' := (S.erase s).erase t
  let g' := (g.erase s).erase t
  have hbase := table_rr2 (e s) (e t) (fun h => hst (e.injective h)) (g'.map e.toEmbedding)
    (by simp [g']) (by simp [g']) (fun x => lo (e.symm x)) (fun x => hi (e.symm x))
    (S'.map e.toEmbedding) (by simp [S']) (by simp [S'])
    ((Finset.disjoint_map _).mpr (Finset.disjoint_of_subset_left
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) (Finset.disjoint_of_subset_right
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) hSg)))
    (by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hx
      simpa using hw r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)))
    hSR (fun x => Q (e.symm x)) (fun x y hxy => hQ _ _ fun h => hxy (e.symm.injective h))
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
        (∀ r ∈ S, lo r ≤ (T ∩ Q r).card ∧ (T ∩ Q r).card ≤ hi r) ∧ (∀ r ∈ g, ¬ Q r ⊆ T)
      then μ T else 0) = a s i * a t j * table d μ (fun x => Q (e.symm x)) (e s) (e t)
        (S'.map e.toEmbedding) (g'.map e.toEmbedding) (fun x => lo (e.symm x))
        (fun x => hi (e.symm x)) i j := by
    intro i j
    unfold table
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [hall, Equiv.symm_apply_apply, Finset.forall_mem_map, Equiv.coe_toEmbedding]
    by_cases h1 : (T ∩ Q s).card = i ∧ (T ∩ Q t).card = j
    · obtain ⟨rfl, rfl⟩ := h1
      dsimp only [a]
      by_cases h2 : ok s (T ∩ Q s).card <;> by_cases h3 : ok t (T ∩ Q t).card <;> simp [h2, h3]
    · simp only [h1, false_and, ite_false, mul_zero]
  intro i₁ i₂ j₁ j₂ h₁ h₂
  dsimp only
  rw [heq, heq, heq, heq]
  exact IntervalUrns.StronglyRayleighLadder.rr2_mul_row_col hbase (ha s) (ha t) i₁ i₂ j₁ j₂ h₁ h₂

lemma RR2.transpose {H : ℕ → ℕ → ℝ} (h : RR2 H) : RR2 (fun i j => H j i) := by
  intro i₁ i₂ j₁ j₂ h1 h2
  have := h j₁ j₂ i₁ i₂ h2 h1
  dsimp only; linarith

/-- The measure with the full-block exclusions. -/
def exc {M p : ℕ} (μ : Finset (Fin M) → ℝ) (F : Fin p → Finset (Fin M)) (Ex : Finset (Fin p))
    (T : Finset (Fin M)) : ℝ := if ∀ k ∈ Ex, ¬ F k ⊆ T then μ T else 0

section pairs

variable {M n p d : ℕ} {μ : Finset (Fin M) → ℝ} (hSR : IsHomogeneousSR d μ)
  (b : Fin M → Fin n) (F : Fin p → Finset (Fin M)) (Ex : Finset (Fin p))
  (hF : ∀ r s, r ≠ s → Disjoint (F r) (F s)) (hInv : ∀ k, Inv (F k) μ)
  (hb1 : ∀ k, ∀ x ∈ F k, ∀ y, b y = b x → y = x)
  (lo hi : Fin n → ℕ) (hw : ∀ r, hi r ≤ lo r + 1)

/-- Sites of group `k` that are not pinned. -/
def fr (k : Fin p) : Finset (Fin M) := (F k).filter fun x => lo (b x) = 0 ∧ 1 ≤ hi (b x)

/-- Probe sets: units without their free group sites, and the free part of each group. -/
def Qs : Fin n ⊕ Fin p → Finset (Fin M)
  | .inl r => (fib b r).filter fun x => ∀ k, x ∉ fr b F lo hi k
  | .inr k => fr b F lo hi k

include hF in
lemma Qs_disjoint (s t : Fin n ⊕ Fin p) (hst : s ≠ t) :
    Disjoint (Qs b F lo hi s) (Qs b F lo hi t) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  rcases s with r | k <;> rcases t with r' | k'
  · have h1 := (mem_fib _ _ _).mp (Finset.mem_filter.mp hx).1
    have h2 := (mem_fib _ _ _).mp (Finset.mem_filter.mp hy).1
    exact hst (by rw [← h1, ← h2])
  · exact (Finset.mem_filter.mp hx).2 k' hy
  · exact (Finset.mem_filter.mp hy).2 k hx
  · exact Finset.disjoint_left.mp (hF k k' fun h => hst (by rw [h])) (Finset.mem_filter.mp hx).1
      (Finset.mem_filter.mp hy).1

/-- Units that are not free group sites. -/
def SA : Finset (Fin n) := Finset.univ.filter fun r => ∀ k, ∀ x ∈ fr b F lo hi k, b x ≠ r
/-- Exclusions that are still active. -/
def gA : Finset (Fin p) := Ex.filter fun k => ∀ x ∈ F k, 1 ≤ hi (b x)

lemma Qs_inl {r : Fin n} (hr : r ∈ SA b F lo hi) : Qs b F lo hi (.inl r) = fib b r := by
  unfold Qs
  refine Finset.filter_true_of_mem fun x hx k hk => ?_
  exact (Finset.mem_filter.mp hr).2 k x hk ((mem_fib _ _ _).mp hx)

include hb1 in
lemma cnt_single {k : Fin p} {x : Fin M} (hx : x ∈ F k) (T : Finset (Fin M)) :
    cnt b T (b x) = if x ∈ T then 1 else 0 := by
  unfold cnt
  have : fib b (b x) = {x} := by
    ext y; rw [mem_fib, Finset.mem_singleton]
    exact ⟨hb1 k x hx y, fun h => h ▸ rfl⟩
  rw [this]
  split_ifs with h
  · rw [Finset.inter_singleton_of_mem h, Finset.card_singleton]
  · rw [Finset.inter_singleton_of_notMem h, Finset.card_empty]

include hb1 in
lemma good_iff (T : Finset (Fin M)) :
    (InWin lo hi (cnt b T) ∧ ∀ k ∈ Ex, ¬ F k ⊆ T) ↔
      (∀ r ∈ SA b F lo hi, lo r ≤ (T ∩ Qs b F lo hi (.inl r)).card ∧
        (T ∩ Qs b F lo hi (.inl r)).card ≤ hi r) ∧
      (∀ k ∈ gA b F Ex hi, ¬ fr b F lo hi k ⊆ T) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun r hr => by rw [Qs_inl b F lo hi hr]; exact h1 r, fun k hk hsub => ?_⟩
    obtain ⟨hkE, hk1⟩ := Finset.mem_filter.mp hk
    refine h2 k hkE fun x hx => ?_
    by_cases h0 : lo (b x) = 0
    · exact hsub (Finset.mem_filter.mpr ⟨hx, h0, hk1 x hx⟩)
    · have h3 := (h1 (b x)).1
      rw [cnt_single b F hb1 hx] at h3
      by_contra hxT
      rw [ite_eq_right hxT] at h3; omega
  · rintro ⟨h1, h2⟩
    have hW : InWin lo hi (cnt b T) := by
      intro r
      by_cases hr : r ∈ SA b F lo hi
      · have := h1 r hr
        rwa [Qs_inl b F lo hi hr] at this
      · have : ∃ k, ∃ x ∈ fr b F lo hi k, b x = r := by
          by_contra hcon
          push Not at hcon
          exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcon⟩)
        obtain ⟨k, x, hx, rfl⟩ := this
        obtain ⟨hxF, h3, h4⟩ := Finset.mem_filter.mp hx
        rw [cnt_single b F hb1 hxF]
        split_ifs <;> omega
    refine ⟨hW, fun k hk hsub => ?_⟩
    by_cases hkg : ∀ x ∈ F k, 1 ≤ hi (b x)
    · exact h2 k (Finset.mem_filter.mpr ⟨hk, hkg⟩) ((Finset.filter_subset _ _).trans hsub)
    · push Not at hkg
      obtain ⟨x, hx, hx1⟩ := hkg
      have h3 := (hW (b x)).2
      rw [cnt_single b F hb1 hx, ite_eq_left (hsub hx)] at h3
      omega

/-- The weight of a set in the law. -/
def full (T : Finset (Fin M)) : ℝ := if InWin lo hi (cnt b T) then exc μ F Ex T else 0

include hb1 in
lemma full_eq (T : Finset (Fin M)) : full (μ := μ) b F Ex lo hi T =
    if (∀ r ∈ SA b F lo hi, lo r ≤ (T ∩ Qs b F lo hi (.inl r)).card ∧
        (T ∩ Qs b F lo hi (.inl r)).card ≤ hi r) ∧
      (∀ k ∈ gA b F Ex hi, ¬ fr b F lo hi k ⊆ T) then μ T else 0 := by
  simp only [← good_iff b F Ex hb1 lo hi T]
  unfold full exc
  by_cases h1 : InWin lo hi (cnt b T) <;> simp [h1]

/-- RR2 for the joint law of two statistics. -/
def RRc (d : ℕ) (w : Finset (Fin M) → ℝ) (c₁ c₂ : Finset (Fin M) → ℕ) : Prop :=
  RR2 (fun i j => ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
    if c₁ T = i ∧ c₂ T = j then w T else 0)

omit hF hInv hb1 hw hSR in
lemma RRc.symm {w : Finset (Fin M) → ℝ} {c₁ c₂ : Finset (Fin M) → ℕ} (h : RRc d w c₁ c₂) :
    RRc d w c₂ c₁ := by
  have := RR2.transpose h
  unfold RRc
  simpa only [and_comm] using this

include hSR hF hb1 hw in
lemma rrc_probe (s t : Fin n ⊕ Fin p) (hst : s ≠ t) :
    RRc d (full (μ := μ) b F Ex lo hi) (fun T => (T ∩ Qs b F lo hi s).card)
      (fun T => (T ∩ Qs b F lo hi t).card) := by
  have h := probe_rr2 hSR (Qs b F lo hi) (Qs_disjoint b F hF lo hi) (Sum.elim lo fun _ => 0)
    (Sum.elim hi fun _ => 0) ((SA b F lo hi).map Function.Embedding.inl)
    ((gA b F Ex hi).map Function.Embedding.inr)
    (by rw [Finset.disjoint_left]; simp)
    (by
      intro s hs
      obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hs
      exact hw r) s t hst
  simp only [Finset.forall_mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply,
    Sum.elim_inl] at h
  unfold RRc
  simp only [full_eq b F Ex hb1 lo hi, ← ite_and]
  exact h

/-- Agreement of statistics on sets that differ only inside `P`. -/
def InvN (P : Finset (Fin M)) (c : Finset (Fin M) → ℕ) : Prop :=
  ∀ T T', T \ P = T' \ P → (T ∩ P).card = (T' ∩ P).card → c T = c T'

omit hF hInv hb1 hw hSR in
lemma inter_eq_of_disjoint {P A T T' : Finset (Fin M)} (h : T \ P = T' \ P) (hd : Disjoint A P) :
    T ∩ A = T' ∩ A := by
  ext x
  simp only [Finset.mem_inter]
  refine and_congr_left fun hx => ?_
  simpa [Finset.disjoint_left.mp hd hx] using Finset.ext_iff.mp h x

include hF hInv hb1 in
lemma full_inv (k : Fin p) : Inv (fr b F lo hi k) (full (μ := μ) b F Ex lo hi) := by
  intro T T' h1 h2
  rw [full_eq b F Ex hb1 lo hi, full_eq b F Ex hb1 lo hi,
    (hInv k).mono (Finset.filter_subset _ _) T T' h1 h2]
  have e1 : ∀ s, (T ∩ Qs b F lo hi s).card = (T' ∩ Qs b F lo hi s).card := by
    intro s
    by_cases hs : s = .inr k
    · subst hs; exact h2
    · rw [inter_eq_of_disjoint h1 (Qs_disjoint b F hF lo hi s (.inr k) hs)]
  have e2 : ∀ (U : Finset (Fin M)) l, fr b F lo hi l ⊆ U ↔
      (U ∩ Qs b F lo hi (.inr l)).card = (fr b F lo hi l).card := by
    intro U l
    constructor
    · intro h; rw [show Qs b F lo hi (.inr l) = fr b F lo hi l from rfl, Finset.inter_eq_right.mpr h]
    · intro h
      exact Finset.inter_eq_right.mp (Finset.eq_of_subset_of_card_le Finset.inter_subset_right h.ge)
  simp only [e2, e1]

include hSR in
lemma full_nonneg : ∀ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
    0 ≤ full (μ := μ) b F Ex lo hi T := fun T hT => by
  unfold full exc; split_ifs <;> first | exact hSR.1 T hT | exact le_rfl

include hSR hF hInv hb1 in
/-- Replace the count of the free part of a group by one of its bits. -/
lemma RRc.bit {k : Fin p} {c : Finset (Fin M) → ℕ} (hc : InvN (fr b F lo hi k) c)
    (h : RRc d (full (μ := μ) b F Ex lo hi) (fun T => (T ∩ fr b F lo hi k).card) c)
    {x : Fin M} (hx : x ∈ fr b F lo hi k) :
    RRc d (full (μ := μ) b F Ex lo hi) (fun T => if x ∈ T then 1 else 0) c := by
  have h1 := rr2_bit (d := d) (P := fr b F lo hi k)
    (w := fun j T => if c T = j then full (μ := μ) b F Ex lo hi T else 0)
    (fun j T T' h1 h2 => by
      dsimp only; rw [hc T T' h1 h2, full_inv b F Ex hF hInv hb1 lo hi k T T' h1 h2])
    (fun j T hT => by
      split_ifs; exacts [full_nonneg hSR b F Ex lo hi T hT, le_rfl])
    (by unfold RRc at h; simpa only [ite_and] using h) hx
  unfold RRc
  simpa only [ite_and] using h1

include hSR hF hb1 hw in
/-- Two bits of the same group. -/
lemma rrc_same {k : Fin p} {x y : Fin M} (hxy : x ≠ y) (hx : x ∈ fr b F lo hi k)
    (hy : y ∈ fr b F lo hi k) :
    RRc d (full (μ := μ) b F Ex lo hi) (fun T => if x ∈ T then 1 else 0)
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
  have h := probe_rr2 hSR Q' hQ' (Sum.elim (fun _ => 0) (Sum.elim lo fun _ => 0))
    (Sum.elim (fun _ => 0) (Sum.elim hi fun _ => 0)) S' g'
    (by rw [Finset.disjoint_left]; simp [S', g'])
    (by
      intro s hs
      obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hs
      exact hw r) (.inl true) (.inl false) (by simp)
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
    if ((if x ∈ T then 1 else 0) = i ∧ (if y ∈ T then 1 else 0) = j) ∧ C T then μ T else 0
  have hN : RR2 N := by
    simp only [hC] at h
    simpa only [Q', ite_true, Bool.false_eq_true, ite_false, hbx] using h
  let D : ℕ → ℕ → ℝ := fun i j => ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
    if (if x ∈ T then 1 else 0) = i ∧ (if y ∈ T then 1 else 0) = j then
      full (μ := μ) b F Ex lo hi T else 0
  have hfull : ∀ T, full (μ := μ) b F Ex lo hi T =
      if C T ∧ (k ∈ gA b F Ex hi → ¬ fr b F lo hi k ⊆ T) then μ T else 0 := by
    intro T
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
    have := hSR.1 T hT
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
    ite_nonneg (full_nonneg hSR b F Ex lo hi T hT) le_rfl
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

include hSR hF hInv hb1 hw in
/-- RR2 for the counts of any two units. -/
theorem rrc_units (u v : Fin n) (huv : u ≠ v) :
    RRc d (full (μ := μ) b F Ex lo hi) (fun T => cnt b T u) (fun T => cnt b T v) := by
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
  have hprobe := rrc_probe hSR b F Ex hF hb1 lo hi hw
  have hinvQ : ∀ k s, s ≠ .inr k →
      InvN (fr b F lo hi k) (fun T => (T ∩ Qs b F lo hi s).card) := by
    intro k s hs T T' h1 _
    dsimp only
    rw [inter_eq_of_disjoint h1 (Qs_disjoint b F hF lo hi s (.inr k) hs)]
  have hmix : ∀ r ∈ SA b F lo hi, ∀ k, ∀ x ∈ fr b F lo hi k,
      RRc d (full (μ := μ) b F Ex lo hi) (fun T => cnt b T (b x)) (fun T => cnt b T r) := by
    intro r hr k x hx
    rw [hplain r hr, hbit k x hx]
    exact RRc.bit hSR b F Ex hF hInv hb1 lo hi (hinvQ k (.inl r) (by simp))
      (hprobe (.inr k) (.inl r) (by simp)) hx
  rcases hcase u with hu | ⟨k, x, hx, rfl⟩ <;> rcases hcase v with hv | ⟨l, y, hy, rfl⟩
  · rw [hplain u hu, hplain v hv]
    exact hprobe (.inl u) (.inl v) (by simpa using huv)
  · exact (hmix u hu l y hy).symm
  · exact hmix v hv k x hx
  · rw [hbit k x hx, hbit l y hy]
    by_cases hkl : k = l
    · subst hkl
      exact rrc_same hSR b F Ex hF hb1 lo hi hw (fun h => huv (h ▸ rfl)) hx hy
    · have h1 : RRc d (full (μ := μ) b F Ex lo hi) (fun T => if x ∈ T then 1 else 0)
          (fun T => (T ∩ fr b F lo hi l).card) :=
        RRc.bit hSR b F Ex hF hInv hb1 lo hi (hinvQ k (.inr l) (by simpa using Ne.symm hkl))
          (hprobe (.inr k) (.inr l) (by simpa using hkl)) hx
      refine (RRc.bit hSR b F Ex hF hInv hb1 lo hi ?_ h1.symm hy).symm
      intro T T' h2 _
      have h3 : x ∉ fr b F lo hi l := fun h => Finset.disjoint_left.mp (hF k l hkl)
        (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp h).1
      have h4 : x ∈ T ↔ x ∈ T' := by simpa [h3] using Finset.ext_iff.mp h2 x
      simp only [h4]

end pairs

/-- **Negative association with short windows and full-group exclusions**, homogeneous case. -/
theorem law_na_exc {M n p d : ℕ} {μ : Finset (Fin M) → ℝ} (hSR : IsHomogeneousSR d μ)
    (b : Fin M → Fin n) (F : Fin p → Finset (Fin M)) (Ex : Finset (Fin p))
    (hF : ∀ r s, r ≠ s → Disjoint (F r) (F s)) (hInv : ∀ k, Inv (F k) μ)
    (hb1 : ∀ k, ∀ x ∈ F k, ∀ y, b y = b x → y = x)
    (lo hi : Fin n → ℕ) (hw : ∀ r, hi r ≤ lo r + 1)
    (I J : Finset (Fin n)) (hIJ : Disjoint I J) (f g : Counts n → ℝ)
    (hf : localTest I f) (hg : localTest J g) :
    negCovCounts d (law d (exc μ F Ex) b lo hi) f g := by
  refine count_law_NA_of_rr2
    (fun ν => ∃ lo hi : Fin n → ℕ, (∀ r, hi r ≤ lo r + 1) ∧ ν = law d (exc μ F Ex) b lo hi) ?_ ?_ ?_ _
    ⟨lo, hi, hw, rfl⟩ I J hIJ f g hf hg
  · rintro _ ⟨lo, hi, _, rfl⟩ x _
    exact Finset.sum_nonneg fun T hT => by
      unfold exc; split_ifs <;> first | exact hSR.1 T hT | exact le_rfl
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
    have h := rrc_units hSR b F Ex hF hInv hb1 lo hi hok u v huv
    have heq : (fun i j => ∑ x ∈ validCounts d n,
        if x u = i ∧ x v = j then law d (exc μ F Ex) b lo hi x else 0) =
        fun i j => ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
          if cnt b T u = i ∧ cnt b T v = j then full (μ := μ) b F Ex lo hi T else 0 := by
      funext i j
      have h1 := sum_law (d := d) (exc μ F Ex) b lo hi (fun x => if x u = i ∧ x v = j then 1 else 0)
      simp only [mul_ite, mul_one, mul_zero] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun T _ => ?_
      unfold full
      by_cases h2 : InWin lo hi (cnt b T) <;> simp [h2]
    rw [heq]; exact h

/-- **Negative association with short windows and full-group exclusions**, for a general strongly
Rayleigh law. The tests may not look at the excluded groups. -/
theorem word_na_exc {N n p : ℕ} {μ : (Fin N → Bool) → ℝ} (hSR : IsStronglyRayleigh N μ)
    (b : Fin N → Fin n) (F : Fin p → Finset (Fin N)) (Ex : Finset (Fin p))
    (hF : ∀ r s, r ≠ s → Disjoint (F r) (F s))
    (hb1 : ∀ k, ∀ x ∈ F k, ∀ y, b y = b x → y = x)
    (lo hi : Fin n → ℕ) (hw : ∀ r, hi r ≤ lo r + 1)
    (hfree : ∀ k, ∀ x ∈ F k, lo (b x) = 0 ∧ 1 ≤ hi (b x))
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (hI : ∀ k, ∀ x ∈ F k, b x ∉ I) (hJ : ∀ k, ∀ x ∈ F k, b x ∉ J) (f g : Counts n → ℝ)
    (hf : localTest I f) (hg : localTest J g) :
    let ev : (Fin N → Bool) → Prop := fun ω =>
      InWin lo hi (wcnt b ω) ∧ ∀ k ∈ Ex, ¬ F k ⊆ supportOfBool ω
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
  have hna := law_na_exc hν (hb b) F' Ex hF' hνI hb1' lo' hi' hw' _ _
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
      (∑ x ∈ validCounts N (n + N), law N (exc ν F' Ex) (hb b) lo' hi' x *
        h (fun r => x (Fin.castAdd N r))) = ∑ ω, if ev ω then μ ω * h (wcnt b ω) else 0 := by
    intro h hh
    let ψ : Finset (Fin N) → ℝ := fun S =>
      if InWin lo hi (cnt b S) ∧ ∀ k ∈ Ex, ¬ F k ⊆ S then h (cnt b S) else 0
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
      dsimp only [ψ]
      simp only [hin, hex, hhh]
    have hψ' : ∀ k, Inv (F' k) (fun T => ψ (leftProj T)) := by
      intro k T T' h1 h2
      refine hψ k _ _ ?_ ?_
      · ext x
        have := Finset.ext_iff.mp h1 (Fin.castAdd N x)
        simpa [F', leftProj] using this
      · simpa only [F', leftProj_inter_image_castAdd] using h2
    rw [sum_law (d := N) (exc ν F' Ex) (hb b) lo' hi' (fun x => h fun r => x (Fin.castAdd N r))]
    have h1 := sum_symHomog_left μ ψ
    have h2 := hνs _ hψ'
    calc _ = ∑ T ∈ (Finset.univ : Finset (Fin (N + N))).powersetCard N, ν T * ψ (leftProj T) := by
          refine Finset.sum_congr rfl fun T _ => ?_
          have hc : (fun r => cnt (hb b) T (Fin.castAdd N r)) = cnt b (leftProj T) :=
            funext fun r => cnt_hb_left b T r
          simp only [hwin, hc, ψ, exc, hsubF]
          by_cases h3 : InWin lo hi (cnt b (leftProj T)) <;>
            by_cases h4 : ∀ k ∈ Ex, ¬ F k ⊆ leftProj T <;> simp [h3, h4]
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
