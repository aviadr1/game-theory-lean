import research.SequentialTruncation.ManyCapTables
import research.SequentialTruncation.OneCapAssociation

/-! Negative association with short windows and one arbitrary cap for every group. Same
pattern as `OneCapAssociation`; the caps enter through `probe_caps` and `same_cap`. -/

namespace Trunc

open scoped BigOperators
open IntervalUrns IntervalUrns.Conjectures IntervalUrns.CoupConjectures
open IntervalUrns.MobiusRayleighContraction
open IntervalUrns.RealStablePolyaSchur
open IntervalUrns.StronglyRayleighGeneral
open IntervalUrns.StronglyRayleighSynthesis

/-- A measure cut by "at most `σ k` marks in `F k`", for every `k`. -/
def capM {M p : ℕ} (μ : Finset (Fin M) → ℝ) (F : Fin p → Finset (Fin M)) (σ : Fin p → ℕ)
    (T : Finset (Fin M)) : ℝ :=
  if ∀ k, (T ∩ F k).card ≤ σ k then μ T else 0

lemma exc_empty {M p : ℕ} (μ : Finset (Fin M) → ℝ) (F : Fin p → Finset (Fin M)) :
    exc μ F ∅ = μ := by funext T; simp [exc]

section capunits

variable {M n p d : ℕ} {μ : Finset (Fin M) → ℝ} (hSR : IsHomogeneousSR d μ)
  (b : Fin M → Fin n) (F : Fin p → Finset (Fin M))
  (hF : ∀ r s, r ≠ s → Disjoint (F r) (F s)) (hInv : ∀ k, Inv (F k) μ)
  (hb1 : ∀ k, ∀ x ∈ F k, ∀ y, b y = b x → y = x)
  (lo hi : Fin n → ℕ) (hw : ∀ r, hi r ≤ lo r + 1) (σ : Fin p → ℕ)

/-- The weight with the caps `σ l`, `l ∈ G`, on the free parts of the groups. -/
def fullS (G : Finset (Fin p)) (T : Finset (Fin M)) : ℝ :=
  if ∀ l ∈ G, (T ∩ fr b F lo hi l).card ≤ σ l then full (μ := μ) b F ∅ lo hi T else 0

include hSR in
lemma capM_nonneg : ∀ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
    0 ≤ capM μ F σ T := fun T hT => by
  unfold capM; split_ifs; exacts [hSR.1 T hT, le_rfl]

include hSR in
lemma fullS_nonneg (G : Finset (Fin p)) : ∀ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
    0 ≤ fullS (μ := μ) b F lo hi σ G T := fun T hT => by
  unfold fullS; split_ifs; exacts [full_nonneg hSR b F ∅ lo hi T hT, le_rfl]

include hF hInv hb1 in
lemma fullS_inv (G : Finset (Fin p)) (k : Fin p) :
    Inv (fr b F lo hi k) (fullS (μ := μ) b F lo hi σ G) := by
  intro T T' h1 h2
  unfold fullS
  rw [full_inv b F ∅ hF hInv hb1 lo hi k T T' h1 h2]
  refine if_congr (forall₂_congr fun l _ => ?_) rfl rfl
  by_cases hk : l = k
  · subst hk; rw [h2]
  · have hd : Disjoint (fr b F lo hi l) (fr b F lo hi k) :=
      Qs_disjoint b F hF lo hi (.inr l) (.inr k) (by simpa using hk)
    rw [inter_eq_of_disjoint h1 hd]

include hSR hF hb1 hw in
lemma caps_probe (s t : Fin n ⊕ Fin p) (hst : s ≠ t) :
    RRc d (fullS (μ := μ) b F lo hi σ Finset.univ) (fun T => (T ∩ Qs b F lo hi s).card)
      (fun T => (T ∩ Qs b F lo hi t).card) := by
  have h := probe_caps hSR (Qs b F lo hi) (Qs_disjoint b F hF lo hi) (Sum.elim lo fun _ => 0)
    (Sum.elim hi fun _ => 0) (Sum.elim (fun _ => 0) σ) ((SA b F lo hi).map Function.Embedding.inl)
    ((Finset.univ : Finset (Fin p)).map Function.Embedding.inr)
    (by rw [Finset.disjoint_left]; simp)
    (by
      intro s hs
      obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hs
      exact hw r) s t hst
  simp only [Finset.forall_mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply,
    Sum.elim_inl, Sum.elim_inr] at h
  unfold RRc
  convert h using 3 with i j
  refine Finset.sum_congr rfl fun T _ => ?_
  have hg : gA b F ∅ hi = ∅ := by unfold gA; exact Finset.filter_empty _
  unfold fullS
  rw [full_eq b F ∅ hb1 lo hi, hg]
  simp only [Finset.notMem_empty, false_imp_iff, implies_true, and_true, ← ite_and]
  exact if_congr (by simp only [Qs]; tauto) rfl rfl

include hSR hF hInv hb1 in
/-- Replace the count of the free part of a group by one of its bits. -/
lemma caps_bit {k : Fin p} {c : Finset (Fin M) → ℕ} (hc : InvN (fr b F lo hi k) c)
    (h : RRc d (fullS (μ := μ) b F lo hi σ Finset.univ) (fun T => (T ∩ fr b F lo hi k).card) c)
    {x : Fin M} (hx : x ∈ fr b F lo hi k) :
    RRc d (fullS (μ := μ) b F lo hi σ Finset.univ) (fun T => if x ∈ T then 1 else 0) c := by
  have h1 := rr2_bit (d := d) (P := fr b F lo hi k)
    (w := fun j T => if c T = j then fullS (μ := μ) b F lo hi σ Finset.univ T else 0)
    (fun j T T' h1 h2 => by
      dsimp only; rw [hc T T' h1 h2, fullS_inv b F hF hInv hb1 lo hi σ _ k T T' h1 h2])
    (fun j T hT => by
      split_ifs; exacts [fullS_nonneg hSR b F lo hi σ _ T hT, le_rfl])
    (by unfold RRc at h; simpa only [ite_and] using h) hx
  unfold RRc
  simpa only [ite_and] using h1

include hSR hF hInv hb1 hw in
/-- Two bits of the same group. -/
lemma caps_same (k₀ : Fin p) {x y : Fin M} (hxy : x ≠ y) (hx : x ∈ fr b F lo hi k₀)
    (hy : y ∈ fr b F lo hi k₀) :
    RRc d (fullS (μ := μ) b F lo hi σ Finset.univ) (fun T => if x ∈ T then 1 else 0)
      (fun T => if y ∈ T then 1 else 0) := by
  classical
  have hfun : fullS (μ := μ) b F lo hi σ Finset.univ = fun T =>
      if (T ∩ fr b F lo hi k₀).card ≤ σ k₀ then fullS (μ := μ) b F lo hi σ (Finset.univ.erase k₀) T else 0 := by
    funext T
    unfold fullS
    rw [← ite_and]
    refine if_congr ⟨fun h => ⟨h k₀ (Finset.mem_univ _), fun l _ => h l (Finset.mem_univ _)⟩, fun h l _ => ?_⟩ rfl rfl
    by_cases hl : l = k₀
    · subst hl; exact h.1
    · exact h.2 l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩)
  rw [hfun]
  refine same_cap (fullS_inv b F hF hInv hb1 lo hi σ _ k₀) (fullS_nonneg hSR b F lo hi σ _) (σ k₀) hxy hx hy ?_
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
    ((Finset.univ : Finset (Fin p)).erase k₀).map (Function.Embedding.inr.trans Function.Embedding.inr)
  have h := probe_caps hSR Q' hQ' (Sum.elim (fun _ => 0) (Sum.elim lo fun _ => 0))
    (Sum.elim (fun _ => 0) (Sum.elim hi fun _ => 0))
    (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) σ)) S' g'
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
  have e2 : (∀ r ∈ g', (T ∩ Q' r).card ≤ (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) σ) : _ → ℕ) r) ↔
      ∀ l ∈ (Finset.univ : Finset (Fin p)).erase k₀, (T ∩ fr b F lo hi l).card ≤ σ l := by
    simp only [g', Finset.forall_mem_map]
    refine forall₂_congr fun l hl => ?_
    have : l ≠ k₀ := (Finset.mem_erase.mp hl).1
    simp [Q', this, Qs]
  have hg : gA b F ∅ hi = ∅ := by unfold gA; exact Finset.filter_empty _
  unfold fullS
  rw [full_eq b F ∅ hb1 lo hi, hg]
  simp only [e1, e2, ← ite_and, Finset.notMem_empty, false_imp_iff, implies_true, and_true]
  simp only [Q', ite_true, Bool.false_eq_true, ite_false, hbx]
  exact if_congr (by tauto) rfl rfl

include hSR hF hInv hb1 hw in
/-- RR2 for the counts of any two units. -/
theorem caps_units (u v : Fin n) (huv : u ≠ v) :
    RRc d (fullS (μ := μ) b F lo hi σ Finset.univ) (fun T => cnt b T u) (fun T => cnt b T v) := by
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
  have hprobe := caps_probe hSR b F hF hb1 lo hi hw σ
  have hinvQ : ∀ k s, s ≠ .inr k →
      InvN (fr b F lo hi k) (fun T => (T ∩ Qs b F lo hi s).card) := by
    intro k s hs T T' h1 _
    dsimp only
    rw [inter_eq_of_disjoint h1 (Qs_disjoint b F hF lo hi s (.inr k) hs)]
  have hmix : ∀ r ∈ SA b F lo hi, ∀ k, ∀ x ∈ fr b F lo hi k,
      RRc d (fullS (μ := μ) b F lo hi σ Finset.univ) (fun T => cnt b T (b x)) (fun T => cnt b T r) := by
    intro r hr k x hx
    rw [hplain r hr, hbit k x hx]
    exact caps_bit hSR b F hF hInv hb1 lo hi σ (hinvQ k (.inl r) (by simp))
      (hprobe (.inr k) (.inl r) (by simp)) hx
  rcases hcase u with hu | ⟨k, x, hx, rfl⟩ <;> rcases hcase v with hv | ⟨l, y, hy, rfl⟩
  · rw [hplain u hu, hplain v hv]
    exact hprobe (.inl u) (.inl v) (by simpa using huv)
  · exact (hmix u hu l y hy).symm
  · exact hmix v hv k x hx
  · rw [hbit k x hx, hbit l y hy]
    by_cases hkl : k = l
    · subst hkl
      exact caps_same hSR b F hF hInv hb1 lo hi hw σ k (fun h => huv (h ▸ rfl)) hx hy
    · have h1 : RRc d (fullS (μ := μ) b F lo hi σ Finset.univ) (fun T => if x ∈ T then 1 else 0)
          (fun T => (T ∩ fr b F lo hi l).card) :=
        caps_bit hSR b F hF hInv hb1 lo hi σ (hinvQ k (.inr l) (by simpa using Ne.symm hkl))
          (hprobe (.inr k) (.inr l) (by simpa using hkl)) hx
      refine (caps_bit hSR b F hF hInv hb1 lo hi σ ?_ h1.symm hy).symm
      intro T T' h2 _
      have h3 : x ∉ fr b F lo hi l := fun h => Finset.disjoint_left.mp (hF k l hkl)
        (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp h).1
      have h4 : x ∈ T ↔ x ∈ T' := by simpa [h3] using Finset.ext_iff.mp h2 x
      simp only [h4]

include hSR hF hInv hb1 hw in
/-- RR2 for any two units with the caps on the whole groups. -/
theorem caps_units_full (u v : Fin n) (huv : u ≠ v) :
    RRc d (full (μ := capM μ F σ) b F ∅ lo hi) (fun T => cnt b T u) (fun T => cnt b T v) := by
  let p₁ : Fin p → ℕ := fun k => ((F k).filter fun x => 1 ≤ lo (b x)).card
  by_cases hp : ∀ k, p₁ k ≤ σ k
  · have h : full (μ := capM μ F σ) b F ∅ lo hi =
        fullS (μ := μ) b F lo hi (fun k => σ k - p₁ k) Finset.univ := by
      funext T
      unfold fullS full exc capM
      by_cases hT : InWin lo hi (cnt b T)
      · have h2 : (∀ k, (T ∩ F k).card ≤ σ k) ↔
            ∀ k ∈ Finset.univ, (T ∩ fr b F lo hi k).card ≤ σ k - p₁ k := by
          simp only [Finset.mem_univ, true_imp_iff]
          refine forall_congr' fun k => ?_
          have h1 := card_group b F hb1 lo hi k T hT
          have h3 := hp k
          change _ = _ + p₁ k at h1; omega
        simp [hT, h2]
      · simp [hT]
    rw [h]
    exact caps_units hSR b F hF hInv hb1 lo hi hw _ u v huv
  · -- a group with more pinned marks than its cap: the weight is zero
    push Not at hp
    obtain ⟨k, hk⟩ := hp
    have h : full (μ := capM μ F σ) b F ∅ lo hi = fun _ => 0 := by
      funext T
      unfold full exc capM
      by_cases hT : InWin lo hi (cnt b T)
      · have h1 := card_group b F hb1 lo hi k T hT
        have h2 : ¬ ∀ k, (T ∩ F k).card ≤ σ k := fun h => by
          have := h k
          change _ = _ + p₁ k at h1; omega
        simp [h2]
      · simp [hT]
    rw [h]
    intro i₁ i₂ j₁ j₂ _ _
    simp

end capunits

/-- **Negative association with short windows and any caps**, homogeneous case. -/
theorem law_na_caps {M n p d : ℕ} {μ : Finset (Fin M) → ℝ} (hSR : IsHomogeneousSR d μ)
    (b : Fin M → Fin n) (F : Fin p → Finset (Fin M))
    (hF : ∀ r s, r ≠ s → Disjoint (F r) (F s)) (hInv : ∀ k, Inv (F k) μ)
    (hb1 : ∀ k, ∀ x ∈ F k, ∀ y, b y = b x → y = x)
    (lo hi : Fin n → ℕ) (hw : ∀ r, hi r ≤ lo r + 1) (σ : Fin p → ℕ)
    (I J : Finset (Fin n)) (hIJ : Disjoint I J) (f g : Counts n → ℝ)
    (hf : localTest I f) (hg : localTest J g) :
    negCovCounts d (law d (exc (capM μ F σ) F ∅) b lo hi) f g := by
  refine count_law_NA_of_rr2
    (fun ν => ∃ lo hi : Fin n → ℕ, (∀ r, hi r ≤ lo r + 1) ∧ ν = law d (exc (capM μ F σ) F ∅) b lo hi) ?_ ?_ ?_ _
    ⟨lo, hi, hw, rfl⟩ I J hIJ f g hf hg
  · rintro _ ⟨lo, hi, _, rfl⟩ x _
    exact Finset.sum_nonneg fun T hT => by
      unfold exc; split_ifs <;> first | exact capM_nonneg hSR F σ T hT | exact le_rfl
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
    have h := caps_units_full hSR b F hF hInv hb1 lo hi hok σ u v huv
    have heq : (fun i j => ∑ x ∈ validCounts d n,
        if x u = i ∧ x v = j then law d (exc (capM μ F σ) F ∅) b lo hi x else 0) =
        fun i j => ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
          if cnt b T u = i ∧ cnt b T v = j then full (μ := capM μ F σ) b F ∅ lo hi T else 0 := by
      funext i j
      have h1 := sum_law (d := d) (exc (capM μ F σ) F ∅) b lo hi (fun x => if x u = i ∧ x v = j then 1 else 0)
      simp only [mul_ite, mul_one, mul_zero] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun T _ => ?_
      unfold full
      by_cases h2 : InWin lo hi (cnt b T) <;> simp [h2]
    rw [heq]; exact h

/-- **Negative association with short windows and any caps**, for a general strongly
Rayleigh law. The tests may not look at the groups. -/
theorem word_na_caps {N n p : ℕ} {μ : (Fin N → Bool) → ℝ} (hSR : IsStronglyRayleigh N μ)
    (b : Fin N → Fin n) (F : Fin p → Finset (Fin N))
    (hF : ∀ r s, r ≠ s → Disjoint (F r) (F s))
    (hb1 : ∀ k, ∀ x ∈ F k, ∀ y, b y = b x → y = x)
    (lo hi : Fin n → ℕ) (hw : ∀ r, hi r ≤ lo r + 1) (σ : Fin p → ℕ)
    (hfree : ∀ k, ∀ x ∈ F k, lo (b x) = 0 ∧ 1 ≤ hi (b x))
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (hI : ∀ k, ∀ x ∈ F k, b x ∉ I) (hJ : ∀ k, ∀ x ∈ F k, b x ∉ J) (f g : Counts n → ℝ)
    (hf : localTest I f) (hg : localTest J g) :
    let ev : (Fin N → Bool) → Prop := fun ω =>
      InWin lo hi (wcnt b ω) ∧ ∀ k, (supportOfBool ω ∩ F k).card ≤ σ k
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
  have hna := law_na_caps hν (hb b) F' hF' hνI hb1' lo' hi' hw' σ _ _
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
  -- the sums of symmetric tests agree with those of the original law
  have hsum : ∀ h : Counts n → ℝ, (∀ x y : Counts n, (∀ r, (∀ k, ∀ s ∈ F k, b s ≠ r) → x r = y r) →
        h x = h y) →
      (∑ x ∈ validCounts N (n + N), law N (exc (capM ν F' σ) F' ∅) (hb b) lo' hi' x *
        h (fun r => x (Fin.castAdd N r))) = ∑ ω, if ev ω then μ ω * h (wcnt b ω) else 0 := by
    intro h hh
    let ψ : Finset (Fin N) → ℝ := fun S =>
      if InWin lo hi (cnt b S) ∧ ∀ k, (S ∩ F k).card ≤ σ k then h (cnt b S) else 0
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
      have hhh : h (cnt b T) = h (cnt b T') := hh _ _ fun r hr => hoff r (hr k)
      have hcp : ∀ l, (T ∩ F l).card = (T' ∩ F l).card := by
        intro l
        by_cases hl : l = k
        · subst hl; exact h2
        · rw [inter_eq_of_disjoint h1 (hF l k hl)]
      dsimp only [ψ]
      simp only [hin, hhh, hcp]
    have hψ' : ∀ k, Inv (F' k) (fun T => ψ (leftProj T)) := by
      intro k T T' h1 h2
      refine hψ k _ _ ?_ ?_
      · ext x
        have := Finset.ext_iff.mp h1 (Fin.castAdd N x)
        simpa [F', leftProj] using this
      · simpa only [F', leftProj_inter_image_castAdd] using h2
    rw [sum_law (d := N) (exc (capM ν F' σ) F' ∅) (hb b) lo' hi' (fun x => h fun r => x (Fin.castAdd N r))]
    have h1 := sum_symHomog_left μ ψ
    have h2 := hνs _ hψ'
    calc _ = ∑ T ∈ (Finset.univ : Finset (Fin (N + N))).powersetCard N, ν T * ψ (leftProj T) := by
          refine Finset.sum_congr rfl fun T _ => ?_
          have hc : (fun r => cnt (hb b) T (Fin.castAdd N r)) = cnt b (leftProj T) :=
            funext fun r => cnt_hb_left b T r
          have hcc : ∀ k, (T ∩ F' k).card = (leftProj T ∩ F k).card := fun k => leftProj_inter_image_castAdd T (F k)
          simp only [hwin, hc, ψ, exc_empty, capM, hcc]
          by_cases h3 : InWin lo hi (cnt b (leftProj T)) <;>
            by_cases h5 : ∀ k, (leftProj T ∩ F k).card ≤ σ k <;> simp [h3, h5]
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
