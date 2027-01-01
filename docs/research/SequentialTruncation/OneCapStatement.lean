import research.SequentialTruncation.OneCapAssociation
import research.SequentialTruncation.ChargedLevels

/-! The site's statement for one arbitrary cap, every other cap in `{0, 1, h - 1, h}`. -/

open scoped Classical BigOperators

namespace Trunc

open IntervalUrns IntervalUrns.Conjectures
open IntervalUrns.StronglyRayleighGoldmanAllK
open IntervalUrns.StronglyRayleighGoldmanTwoBlocks
open StronglyRayleighSequentialTruncation (Config genPoly blockSum truncEvent condMass condExp
  CoordMonotoneOnRemaining)

section
open IntervalUrns.MobiusRayleighContraction IntervalUrns.StronglyRayleighSynthesis
open IntervalUrns.StronglyRayleighGeneral IntervalUrns.RealStablePolyaSchur

/-- RR2 for two block counts of a general strongly Rayleigh law under windows, exclusions and one cap. -/
theorem word_rr2_cap {N n : ℕ} {μ : (Fin N → Bool) → ℝ} (hSR : IsStronglyRayleigh N μ)
    (b : Fin N → Fin n) (u v : Fin n) (huv : u ≠ v) (g S : Finset (Fin n))
    (hu : u ∉ g) (hv : v ∉ g) (huS : u ∉ S) (hvS : v ∉ S) (hSg : Disjoint S g)
    (lo hi : Fin n → ℕ)
    (hw : ∀ s ∈ S, hi s ≤ lo s + 1) (c : Fin n) (hcu : u ≠ c) (hcv : v ≠ c) (hcS : c ∉ S) (hcg : c ∉ g)
    (τ : ℕ) :
    RR2 (fun i j => ∑ ω, if (wcnt b ω u = i ∧ wcnt b ω v = j) ∧
      (∀ s ∈ S, lo s ≤ wcnt b ω s ∧ wcnt b ω s ≤ hi s) ∧
      (∀ r ∈ g, wcnt b ω r ≠ (fib b r).card) ∧ wcnt b ω c ≤ τ then μ ω else 0) := by
  classical
  let Fc : Fin n → Finset (Fin (N + N)) := fun r => if r = c then ∅ else (fib b r).image (Fin.castAdd N)
  have hFc : ∀ r, r ≠ c → Fc r = (fib b r).image (Fin.castAdd N) := fun r hr => ite_eq_right hr
  have hd : ∀ r s, r ≠ s → Disjoint ((fib b r).image (Fin.castAdd N))
      ((fib b s).image (Fin.castAdd N)) := fun r s hrs =>
    (Finset.disjoint_image (Fin.castAdd_injective N N)).mpr (fib_disjoint b r s hrs)
  have h : RR2 (tabC N (symHomog μ) Fc u v S g lo hi ((fib b c).image (Fin.castAdd N)) τ) := by
    refine tabC_rr2 τ u v huv g hu hv lo hi S huS hvS hSg hw (symHomog_isHomogeneousSR hSR) _ ?_ _ ?_
    · intro r s hrs
      dsimp only [Fc]
      split_ifs <;> first | exact hd r s hrs | simp
    · intro r
      dsimp only [Fc]
      split_ifs with hr
      · simp
      · exact hd c r (Ne.symm hr)
  have hsubset : ∀ (T : Finset (Fin (N + N))) r,
      (fib b r).image (Fin.castAdd N) ⊆ T ↔ cnt b (leftProj T) r = (fib b r).card := by
    intro T r
    have h1 : (fib b r).image (Fin.castAdd N) ⊆ T ↔ fib b r ⊆ leftProj T := by
      simp [Finset.subset_iff, leftProj]
    rw [h1]
    unfold cnt
    constructor
    · intro h2; rw [Finset.inter_eq_right.mpr h2]
    · intro h2
      exact Finset.inter_eq_right.mp
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_right h2.ge)
  have heq : tabC N (symHomog μ) Fc u v S g lo hi ((fib b c).image (Fin.castAdd N)) τ =
      fun i j => ∑ ω, if (wcnt b ω u = i ∧ wcnt b ω v = j) ∧
      (∀ s ∈ S, lo s ≤ wcnt b ω s ∧ wcnt b ω s ≤ hi s) ∧
      (∀ r ∈ g, wcnt b ω r ≠ (fib b r).card) ∧ wcnt b ω c ≤ τ then μ ω else 0 := by
    funext i j
    have h1 := sum_symHomog_left μ
      (fun T => if (cnt b T u = i ∧ cnt b T v = j) ∧
        (∀ s ∈ S, lo s ≤ cnt b T s ∧ cnt b T s ≤ hi s) ∧
        (∀ r ∈ g, cnt b T r ≠ (fib b r).card) ∧ cnt b T c ≤ τ then 1 else 0)
    simp only [cnt_supp, mul_ite, mul_one, mul_zero] at h1
    rw [← h1]
    unfold tabC
    refine Finset.sum_congr rfl fun T _ => ?_
    have e1 : (∀ s ∈ S, lo s ≤ (T ∩ Fc s).card ∧ (T ∩ Fc s).card ≤ hi s) ↔
        ∀ s ∈ S, lo s ≤ cnt b (leftProj T) s ∧ cnt b (leftProj T) s ≤ hi s :=
      forall₂_congr fun s hs => by
        rw [hFc s fun h => hcS (h ▸ hs), leftProj_inter_image_castAdd]; rfl
    have e2 : (∀ r ∈ g, ¬ Fc r ⊆ T) ↔ ∀ r ∈ g, cnt b (leftProj T) r ≠ (fib b r).card :=
      forall₂_congr fun s hs => by rw [hFc s fun h => hcg (h ▸ hs), hsubset]
    simp only [e1, e2, hFc u hcu, hFc v hcv, leftProj_inter_image_castAdd]
    rfl
  rwa [heq] at h

end

variable {m h : ℕ}

/-- One arbitrary cap at `j₀`, every other cap `0`, `1`, `h - 1` or vacuous. -/
def ExtremeButOne (m h r : ℕ) (τ : Fin r → ℕ) (j₀ : Fin (m + 1)) : Prop :=
  (¬ cap m h r τ j₀ ≤ 1 ∧ cap m h r τ j₀ < h) ∧
    ∀ j, j ≠ j₀ → cap m h r τ j ≤ 1 ∨ h ≤ cap m h r τ j + 1

theorem adjacent_cap (hh : 0 < h) {μ : Config m h → ℝ}
    (hSR : StronglyRayleighSequentialTruncation.IsStronglyRayleigh μ) (r : ℕ) (τ : Fin r → ℕ)
    (j₀ : Fin (m + 1)) (hgood : ExtremeButOne m h r τ j₀) (i : Fin (m + 1)) (hi : r < i.1)
    (f : (Fin (m + 1) → ℕ) → ℝ) (hf : CoordMonotoneOnRemaining r i f) (c : ℕ) :
    num μ r τ i (c + 1) f * condMass μ r τ i c ≤ num μ r τ i c f * condMass μ r τ i (c + 1) := by
  have hcapi : cap m h r τ i = h := by unfold cap; rw [dite_eq_right (by omega)]
  let big : Fin (m + 1) → Prop := fun j => (cap m h r τ j ≤ 1 ∧ cap m h r τ j < h) ∨ j = i
  obtain ⟨hj₀, hgood⟩ := hgood
  let Gr : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun j => ¬ cap m h r τ j ≤ 1 ∧ cap m h r τ j < h
  let Ex : Finset (Fin (m + 1)) := Gr.erase j₀
  have hj₀G : j₀ ∈ Gr := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩
  have hExG : ∀ k ∈ Ex, k ∈ Gr := fun k hk => Finset.mem_of_mem_erase hk
  let Fs : Fin (m + 1) → Finset (Fin ((m + 1) * h)) := fun j =>
    if j ∈ Gr then Finset.univ.filter (fun x => ((E m h).symm x).1 = j) else ∅
  have hFs : ∀ k, ∀ x ∈ Fs k, k ∈ Gr ∧ ((E m h).symm x).1 = k := by
    intro k x hx
    dsimp only [Fs] at hx
    split_ifs at hx with hk
    · exact ⟨hk, (Finset.mem_filter.mp hx).2⟩
    · exact absurd hx (Finset.notMem_empty x)
  have hExbig : ∀ k ∈ Gr, ¬ big k := by
    intro k hk
    have h1 := (Finset.mem_filter.mp hk).2
    rintro (h2 | h2)
    · exact h1.1 h2.1
    · rw [h2, hcapi] at h1; exact lt_irrefl _ h1.2
  let b := bmap hh big
  let q : Fin ((m + 1) * h) := E m h (i, ⟨0, hh⟩)
  let lo : Fin ((m + 1) * h) → ℕ := fun x => if x = q then c else 0
  let hi' : Fin ((m + 1) * h) → ℕ := fun x => if x = q then c + 1 else
    if big ((E m h).symm x).1 then min 1 (cap m h r τ ((E m h).symm x).1) else 1
  have hok : ∀ x, hi' x ≤ lo x + 1 := by
    intro x
    dsimp only [lo, hi']
    split_ifs <;> omega
  have hFdisj : ∀ r s, r ≠ s → Disjoint (Fs r) (Fs s) := by
    intro r s hrs
    rw [Finset.disjoint_left]
    intro x hx hy
    exact hrs ((hFs r x hx).2.symm.trans (hFs s x hy).2)
  have hbF : ∀ k, ∀ x ∈ Fs k, b x = x := by
    intro k x hx
    obtain ⟨h1, h2⟩ := hFs k x hx
    exact ite_eq_right (by rw [h2]; exact hExbig k h1)
  have hbfst : ∀ x, ((E m h).symm (b x)).1 = ((E m h).symm x).1 := by
    intro x
    obtain ⟨⟨j, s⟩, rfl⟩ := (E m h).surjective x
    dsimp only [b]
    rw [bmap_apply]; split_ifs <;> simp
  have hb1 : ∀ k, ∀ x ∈ Fs k, ∀ y, b y = b x → y = x := by
    intro k x hx y hy
    obtain ⟨h1, h2⟩ := hFs k x hx
    have h3 : ((E m h).symm y).1 = k := by rw [← hbfst y, hy, hbfst x, h2]
    have h4 : b y = y := ite_eq_right (by rw [h3]; exact hExbig k h1)
    rw [← h4, hy, hbF k x hx]
  have hqF : ∀ k, ∀ x ∈ Fs k, x ≠ q := by
    intro k x hx hxq
    obtain ⟨h1, h2⟩ := hFs k x hx
    refine hExbig k h1 (Or.inr ?_)
    rw [← h2, hxq]; simp [q]
  have hfree : ∀ k, ∀ x ∈ Fs k, lo (b x) = 0 ∧ 1 ≤ hi' (b x) := by
    intro k x hx
    obtain ⟨h1, h2⟩ := hFs k x hx
    rw [hbF k x hx]
    dsimp only [lo, hi']
    rw [ite_eq_right (hqF k x hx), ite_eq_right (hqF k x hx), h2, ite_eq_right (hExbig k h1)]
    exact ⟨rfl, le_rfl⟩
  have hsupp : ∀ (ω : Config m h), ∀ k ∈ Ex,
      (Fs k ⊆ IntervalUrns.StronglyRayleighSynthesis.supportOfBool (wd ω) ↔ h ≤ blockSum ω k) := by
    intro ω k hk
    have h0 : Fs k = Finset.univ.filter (fun x => ((E m h).symm x).1 = k) := ite_eq_left (hExG k hk)
    have h1 : Fs k ⊆ IntervalUrns.StronglyRayleighSynthesis.supportOfBool (wd ω) ↔ ∀ s, ω k s = true := by
      rw [h0]
      constructor
      · intro H s
        have := H (Finset.mem_filter.mpr ⟨Finset.mem_univ (E m h (k, s)), by simp⟩)
        simpa [IntervalUrns.StronglyRayleighSynthesis.supportOfBool] using this
      · intro H x hx
        obtain ⟨⟨j, s⟩, rfl⟩ := (E m h).surjective x
        have hj : j = k := by simpa using hx
        subst hj
        simpa [IntervalUrns.StronglyRayleighSynthesis.supportOfBool] using H s
    rw [h1]
    unfold blockSum
    constructor
    · intro H; rw [Finset.filter_true_of_mem fun s _ => H s]; simp
    · intro H s
      have h2 : (Finset.univ.filter fun s : Fin h => ω k s = true) = Finset.univ :=
        Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by simpa using H))
      have h3 : s ∈ Finset.univ.filter fun s : Fin h => ω k s = true := by
        rw [h2]; exact Finset.mem_univ s
      exact (Finset.mem_filter.mp h3).2
  have hcapk : ∀ ω : Config m h,
      (IntervalUrns.StronglyRayleighSynthesis.supportOfBool (wd ω) ∩ Fs j₀).card = blockSum ω j₀ := by
    intro ω
    have h0 : Fs j₀ = Finset.univ.filter (fun x => ((E m h).symm x).1 = j₀) := ite_eq_left hj₀G
    have h1 : IntervalUrns.StronglyRayleighSynthesis.supportOfBool (wd ω) ∩ Fs j₀ =
        (Finset.univ.filter fun s : Fin h => ω j₀ s = true).image fun s => E m h (j₀, s) := by
      rw [h0]
      ext x
      obtain ⟨⟨j, s⟩, rfl⟩ := (E m h).surjective x
      simp only [IntervalUrns.StronglyRayleighSynthesis.supportOfBool, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and, wd_apply, Equiv.symm_apply_apply, Finset.mem_image,
        EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨h2, rfl⟩; exact ⟨s, h2, rfl, rfl⟩
      · rintro ⟨s', h2, rfl, rfl⟩; exact ⟨h2, rfl⟩
    rw [h1, Finset.card_image_of_injective _ fun s s' h2 => congrArg Prod.snd ((E m h).injective h2)]
    rfl
  have hwin : ∀ ω : Config m h, (InWin lo hi' (wcnt b (wd ω)) ∧
        (IntervalUrns.StronglyRayleighSynthesis.supportOfBool (wd ω) ∩ Fs j₀).card ≤ cap m h r τ j₀ ∧ ∀ k ∈ Ex, ¬ Fs k ⊆ IntervalUrns.StronglyRayleighSynthesis.supportOfBool (wd ω)) ↔
      truncEvent r τ ω ∧ (blockSum ω i = c ∨ blockSum ω i = c + 1) := by
    intro ω
    have hq : wcnt b (wd ω) q = blockSum ω i := wcnt_big hh big ω i (Or.inr rfl)
    rw [truncEvent_iff, hcapk]
    constructor
    · rintro ⟨H, Hc, H2⟩
      have h1 := H q
      rw [hq] at h1
      simp only [lo, hi', ite_true] at h1
      refine ⟨fun j => ?_, by omega⟩
      by_cases hc : cap m h r τ j < h
      · have hji : j ≠ i := by rintro rfl; omega
        by_cases hc1 : cap m h r τ j ≤ 1
        · have hbj : big j := Or.inl ⟨hc1, hc⟩
          have h2 := (H (E m h (j, ⟨0, hh⟩))).2
          have hne : E m h (j, ⟨0, hh⟩) ≠ q := fun h' =>
            hji (congrArg Prod.fst ((E m h).injective h'))
          rw [wcnt_big hh big ω j hbj] at h2
          simp only [hi', ite_eq_right hne, Equiv.symm_apply_apply, ite_eq_left hbj] at h2
          omega
        · by_cases hjj : j = j₀
          · rw [hjj]; exact Hc
          have hjE : j ∈ Ex := Finset.mem_erase.mpr ⟨hjj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1, hc⟩⟩
          have h3 := H2 j hjE
          rw [hsupp ω j hjE] at h3
          rcases hgood j hjj with h4 | h4 <;> omega
      · exact (blockSum_le ω j).trans (not_lt.mp hc)
    · rintro ⟨H, hci⟩
      refine ⟨fun x => ?_, H j₀, fun k hk => ?_⟩
      · obtain ⟨⟨j, s⟩, rfl⟩ := (E m h).surjective x
        by_cases hx : E m h (j, s) = q
        · rw [hx, hq]; simp only [lo, hi', ite_true]; omega
        · simp only [lo, hi', ite_eq_right hx, Equiv.symm_apply_apply]
          refine ⟨Nat.zero_le _, ?_⟩
          by_cases hb : big j
          · by_cases hs : s = ⟨0, hh⟩
            · subst hs
              have hji : j ≠ i := by rintro rfl; exact hx rfl
              have hc := hb.resolve_right hji
              have := H j
              rw [wcnt_big hh big ω j hb, ite_eq_left hb]
              omega
            · rw [wcnt_big_ne hh big ω j hb s hs]; exact Nat.zero_le _
          · rw [wcnt_small hh big ω j hb s, ite_eq_right hb]
            split_ifs <;> omega
      · rw [hsupp ω k hk]
        have h1 := (Finset.mem_filter.mp (hExG k hk)).2.2
        have := H k
        omega
  let F : Counts ((m + 1) * h) → ℝ := fun x => f fun j => ∑ s, x (E m h (j, s))
  let G : Counts ((m + 1) * h) → ℝ := fun x => if c + 1 ≤ x q then 1 else 0
  have hF : localTest (Finset.univ.filter fun x => ¬ cap m h r τ ((E m h).symm x).1 < h ∧ ((E m h).symm x).1 ≠ i) F := by
    refine ⟨fun x y hxy => hf.2 _ _ fun j _ _ => Finset.sum_le_sum fun s _ => hxy _,
      fun x y hxy => hf.1 _ _ fun j hj hji => Finset.sum_congr rfl fun s _ => hxy _ ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Equiv.symm_apply_apply]
    refine ⟨?_, hji⟩
    have : cap m h r τ j = h := by unfold cap; rw [dite_eq_right (by omega)]
    rw [this]; exact lt_irrefl _
  have hG : localTest {q} G := by
    refine ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩
    · have : x q ≤ y q := hxy q
      dsimp only [G]
      split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
    · dsimp only [G]; rw [hxy q (Finset.mem_singleton_self _)]
  have hdisj : Disjoint (Finset.univ.filter fun x => ¬ cap m h r τ ((E m h).symm x).1 < h ∧ ((E m h).symm x).1 ≠ i) {q} := by
    rw [Finset.disjoint_singleton_right]
    intro h'
    exact (Finset.mem_filter.mp h').2.2 (by simp [q])
  have hna := word_na_cap (sr_wd hSR) b Fs Ex hFdisj hb1 lo hi' hok j₀ (Finset.notMem_erase j₀ _)
    (cap m h r τ j₀) hfree _ _ hdisj
    (fun k x hx h' => by
      obtain ⟨h1, h2⟩ := hFs k x hx
      rw [hbF k x hx] at h'
      have h3 := (Finset.mem_filter.mp h').2.1
      rw [h2] at h3
      exact h3 (Finset.mem_filter.mp h1).2.2)
    (fun k x hx h' => by
      rw [hbF k x hx] at h'
      exact hqF k x hx (Finset.mem_singleton.mp h')) F G hF hG
  dsimp only at hna
  have hFv : ∀ ω : Config m h, F (wcnt b (wd ω)) = f (blockSum ω) := fun ω => by
    dsimp only [F]; congr 1; funext j; exact sum_wcnt hh big ω j
  have hGv : ∀ ω : Config m h, G (wcnt b (wd ω)) = if c + 1 ≤ blockSum ω i then 1 else 0 :=
    fun ω => by dsimp only [G]; rw [wcnt_big hh big ω i (Or.inr rfl)]
  rw [← wd.sum_comp, ← wd.sum_comp, ← wd.sum_comp, ← wd.sum_comp] at hna
  simp only [Equiv.symm_apply_apply, hwin, hFv, hGv] at hna
  have s1 : (∑ ω : Config m h, if truncEvent r τ ω ∧ (blockSum ω i = c ∨ blockSum ω i = c + 1) then
      μ ω * (f (blockSum ω) * if c + 1 ≤ blockSum ω i then 1 else 0) else 0) =
      num μ r τ i (c + 1) f := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases ht : truncEvent r τ ω
    · by_cases h1 : blockSum ω i = c + 1
      · simp [ht, h1]
      · by_cases h2 : blockSum ω i = c <;> simp [ht, h1, h2]
    · simp [ht]
  have s2 : (∑ ω : Config m h, if truncEvent r τ ω ∧ (blockSum ω i = c ∨ blockSum ω i = c + 1) then
      μ ω else 0) = condMass μ r τ i c + condMass μ r τ i (c + 1) := by
    unfold condMass
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases ht : truncEvent r τ ω
    · by_cases h1 : blockSum ω i = c + 1
      · simp [ht, h1]
      · by_cases h2 : blockSum ω i = c <;> simp [ht, h1, h2]
    · simp [ht]
  have s3 : (∑ ω : Config m h, if truncEvent r τ ω ∧ (blockSum ω i = c ∨ blockSum ω i = c + 1) then
      μ ω * f (blockSum ω) else 0) = num μ r τ i c f + num μ r τ i (c + 1) f := by
    unfold num
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases ht : truncEvent r τ ω
    · by_cases h1 : blockSum ω i = c + 1
      · simp [ht, h1]
      · by_cases h2 : blockSum ω i = c <;> simp [ht, h1, h2]
    · simp [ht]
  have s4 : (∑ ω : Config m h, if truncEvent r τ ω ∧ (blockSum ω i = c ∨ blockSum ω i = c + 1) then
      μ ω * (if c + 1 ≤ blockSum ω i then 1 else 0) else 0) = condMass μ r τ i (c + 1) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases ht : truncEvent r τ ω
    · by_cases h1 : blockSum ω i = c + 1
      · simp [ht, h1]
      · by_cases h2 : blockSum ω i = c <;> simp [ht, h1, h2]
    · simp [ht]
  rw [s1, s2, s3, s4] at hna
  linarith

/-- If two levels at distance at least two are charged, so is the level just above the lower one. -/
theorem level_succ_pos_cap {μ : Config m h → ℝ}
    (hSR : StronglyRayleighSequentialTruncation.IsStronglyRayleigh μ) (r : ℕ) (τ : Fin r → ℕ)
    (j₀ : Fin (m + 1)) (hgood : ExtremeButOne m h r τ j₀) (i : Fin (m + 1)) (hi : r < i.1) (c₁ c₂ : ℕ) (hc : c₁ + 2 ≤ c₂)
    (h₁ : 0 < condMass μ r τ i c₁) (h₂ : 0 < condMass μ r τ i c₂) :
    0 < condMass μ r τ i (c₁ + 1) := by
  obtain ⟨w₁, ht₁, hs₁, hp₁⟩ := exists_of_condMass_pos r τ i c₁ h₁
  obtain ⟨w₂, ht₂, hs₂, hp₂⟩ := exists_of_condMass_pos r τ i c₂ h₂
  have hcapi : cap m h r τ i = h := by unfold cap; rw [dite_eq_right (by omega)]
  have hh2 : 2 ≤ h := by have := blockSum_le w₂ i; omega
  have hh : 0 < h := by omega
  -- a site of block `i` charged by `w₂` only
  obtain ⟨s, hs1, hs2⟩ : ∃ s, w₁ i s = false ∧ w₂ i s = true := by
    by_contra hcon
    push Not at hcon
    have : blockSum w₂ i ≤ blockSum w₁ i := by
      refine Finset.card_le_card fun s hs => ?_
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra h3
      exact hcon s (by simpa using h3) (Finset.mem_filter.mp hs).2
    omega
  obtain ⟨s', hs'⟩ : ∃ s' : Fin h, s' ≠ s := by
    have : Nontrivial (Fin h) := Fin.nontrivial_iff_two_le.mpr hh2
    exact exists_ne s
  let big : Fin (m + 1) → Prop := fun j => cap m h r τ j < h
  have hbi : ¬ big i := by simp [big, hcapi]
  -- split block `i` into `{s}` and the rest
  let b : Fin ((m + 1) * h) → Fin ((m + 1) * h) := fun x =>
    if ((E m h).symm x).1 = i then (if ((E m h).symm x).2 = s then E m h (i, s) else E m h (i, s'))
    else bmap hh big x
  have hb_i : ∀ t, b (E m h (i, t)) = if t = s then E m h (i, s) else E m h (i, s') := by
    intro t; simp [b]
  have hb_j : ∀ j t, j ≠ i → b (E m h (j, t)) = bmap hh big (E m h (j, t)) := by
    intro j t hj; simp [b, hj]
  have hfst : ∀ j t, ((E m h).symm (b (E m h (j, t)))).1 = j := by
    intro j t
    by_cases hj : j = i
    · subst hj; rw [hb_i]; split_ifs <;> simp
    · rw [hb_j j t hj, bmap_apply]; split_ifs <;> simp
  let u := E m h (i, s)
  let v := E m h (i, s')
  have huv : u ≠ v := fun h' => hs' (congrArg Prod.snd ((E m h).injective h')).symm
  have hsingle : ∀ (ω : Config m h) (j : Fin (m + 1)) (x : Fin h),
      wcnt b (wd ω) (E m h (j, x)) =
        ∑ t, if ω j t = true ∧ b (E m h (j, t)) = E m h (j, x) then 1 else 0 := by
    intro ω j x
    rw [wcnt_grid, Finset.sum_eq_single j]
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun t _ => ite_eq_right ?_
      rintro ⟨_, h2⟩
      have h3 := hfst j' t
      rw [h2] at h3
      exact hj' (by simpa using h3.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hu : ∀ ω : Config m h, wcnt b (wd ω) u = if ω i s = true then 1 else 0 := by
    intro ω
    rw [hsingle, Finset.sum_eq_single s]
    · simp [hb_i]
    · intro t _ ht
      refine ite_eq_right ?_
      rintro ⟨_, h2⟩
      rw [hb_i, ite_eq_right ht] at h2
      exact huv h2.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  have hv : ∀ ω : Config m h, wcnt b (wd ω) u + wcnt b (wd ω) v = blockSum ω i := by
    intro ω
    rw [hsingle, hsingle, ← Finset.sum_add_distrib, blockSum_eq]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hb_i]
    by_cases ht : t = s
    · by_cases hω : ω i t = true
      · simp [ht ▸ hω, ht, Ne.symm hs']
      · simp [hω]
    · by_cases hω : ω i t = true
      · simp [ht, hω, hs']
      · simp [hω]
  have hcap : ∀ (ω : Config m h) (j : Fin (m + 1)), big j →
      wcnt b (wd ω) (E m h (j, ⟨0, hh⟩)) = blockSum ω j := by
    intro ω j hj
    have hji : j ≠ i := fun h' => hbi (h' ▸ hj)
    rw [hsingle, blockSum_eq]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hb_j j t hji, bmap_apply, ite_eq_left hj]
    simp
  let rep : Fin (m + 1) → Fin ((m + 1) * h) := fun j => E m h (j, ⟨0, hh⟩)
  have hrep : Function.Injective rep := fun j j' h' => congrArg Prod.fst ((E m h).injective h')
  obtain ⟨hj₀, hgood⟩ := hgood
  have hbj₀ : big j₀ := hj₀.2
  let X : Fin (m + 1) → Prop := fun j => ¬ cap m h r τ j ≤ 1
  let S := (Finset.univ.filter fun j => big j ∧ ¬ X j).image rep
  let g := (Finset.univ.filter fun j => big j ∧ X j ∧ j ≠ j₀).image rep
  let hi' : Fin ((m + 1) * h) → ℕ := fun x => cap m h r τ ((E m h).symm x).1
  have hmemS : ∀ x ∈ S, ∃ j, big j ∧ ¬ X j ∧ rep j = x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨j, (Finset.mem_filter.mp hj).2.1, (Finset.mem_filter.mp hj).2.2, rfl⟩
  have hmemg : ∀ x ∈ g, ∃ j, big j ∧ (X j ∧ j ≠ j₀) ∧ rep j = x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨j, (Finset.mem_filter.mp hj).2.1, (Finset.mem_filter.mp hj).2.2, rfl⟩
  have hnoti : ∀ j t, big j → rep j ≠ E m h (i, t) := by
    intro j t hj h'
    have h3 : j = i := congrArg Prod.fst ((E m h).injective h')
    exact hbi (h3 ▸ hj)
  have hrr := word_rr2_cap (sr_wd hSR) b u v huv g S
    (fun hx => by obtain ⟨j, hj, _, h'⟩ := hmemg _ hx; exact hnoti j s hj h')
    (fun hx => by obtain ⟨j, hj, _, h'⟩ := hmemg _ hx; exact hnoti j s' hj h')
    (fun hx => by obtain ⟨j, hj, _, h'⟩ := hmemS _ hx; exact hnoti j s hj h')
    (fun hx => by obtain ⟨j, hj, _, h'⟩ := hmemS _ hx; exact hnoti j s' hj h')
    (by
      rw [Finset.disjoint_left]; intro x hx hx'
      obtain ⟨j, _, h1, rfl⟩ := hmemS _ hx
      obtain ⟨j', _, h2, h3⟩ := hmemg _ hx'
      exact h1 (hrep h3 ▸ h2.1))
    (fun _ => 0) hi'
    (by
      intro x hx
      obtain ⟨j, hj, h1, rfl⟩ := hmemS _ hx
      simpa [hi', rep] using (not_not.mp h1 : cap m h r τ j ≤ 1))
    (rep j₀) (Ne.symm (hnoti j₀ s hbj₀)) (Ne.symm (hnoti j₀ s' hbj₀))
    (fun hx => by obtain ⟨j, _, h1, h2⟩ := hmemS _ hx; exact h1 (hrep h2 ▸ hj₀.1))
    (fun hx => by obtain ⟨j, _, h1, h2⟩ := hmemg _ hx; exact h1.2 (hrep h2))
    (cap m h r τ j₀)
  -- the constraints say exactly that the event holds
  have hfib : ∀ j, big j → (fib b (rep j)).card = h := by
    intro j hj
    have h1 : (fib b (rep j)).card = wcnt b (wd (fun _ _ => true : Config m h)) (rep j) := by
      unfold fib wcnt; congr 1
    rw [h1, hcap _ j hj]; simp [blockSum]
  have hev : ∀ ω : Config m h,
      ((∀ x ∈ S, 0 ≤ wcnt b (wd ω) x ∧ wcnt b (wd ω) x ≤ hi' x) ∧
        (∀ x ∈ g, wcnt b (wd ω) x ≠ (fib b x).card) ∧
        wcnt b (wd ω) (rep j₀) ≤ cap m h r τ j₀) ↔ truncEvent r τ ω := by
    intro ω
    rw [truncEvent_iff]
    constructor
    · rintro ⟨h1, h2, h0⟩ j
      by_cases hj : big j
      · by_cases hj1 : X j
        swap
        · have h3 := (h1 (rep j) (Finset.mem_image_of_mem rep
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hj1⟩))).2
          rw [hcap ω j hj] at h3
          simpa [hi', rep] using h3
        · by_cases hjj : j = j₀
          · rw [hcap ω j₀ hbj₀] at h0; rw [hjj]; exact h0
          have h3 := h2 (rep j) (Finset.mem_image_of_mem rep
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hj1, hjj⟩))
          rw [hcap ω j hj, hfib j hj] at h3
          have h4 := blockSum_le ω j
          have h5 : cap m h r τ j < h := hj
          have h6 := (hgood j hjj).resolve_left hj1
          omega
      · exact (blockSum_le ω j).trans (not_lt.mp hj)
    · intro H
      refine ⟨fun x hx => ⟨Nat.zero_le _, ?_⟩, fun x hx => ?_, by rw [hcap ω j₀ hbj₀]; exact H j₀⟩
      · obtain ⟨j, hj, _, rfl⟩ := hmemS _ hx
        rw [hcap ω j hj]; simpa [hi', rep] using H j
      · obtain ⟨j, hj, _, rfl⟩ := hmemg _ hx
        rw [hcap ω j hj, hfib j hj]
        have h5 : cap m h r τ j < h := hj
        have := H j
        omega
  let M : ℕ → ℕ → ℝ := fun p q => ∑ ω : Config m h,
    if (wcnt b (wd ω) u = p ∧ wcnt b (wd ω) v = q) ∧ truncEvent r τ ω then μ ω else 0
  have hM : RR2 M := by
    intro i₁ i₂ j₁ j₂ h1 h2
    have h3 := hrr i₁ i₂ j₁ j₂ h1 h2
    dsimp only at h3
    rw [← wd.sum_comp, ← wd.sum_comp, ← wd.sum_comp, ← wd.sum_comp] at h3
    simp only [Equiv.symm_apply_apply, hev] at h3
    exact h3
  have hMnn : ∀ p q, 0 ≤ M p q := fun p q =>
    Finset.sum_nonneg fun ω _ => by split_ifs; exacts [hSR.1.1 ω, le_rfl]
  have hMpos : ∀ ω, truncEvent r τ ω → 0 < μ ω →
      0 < M (wcnt b (wd ω) u) (wcnt b (wd ω) v) := by
    intro ω ht hp
    refine Finset.sum_pos' (fun ω _ => by split_ifs; exacts [hSR.1.1 ω, le_rfl])
      ⟨ω, Finset.mem_univ _, by simpa [ht] using hp⟩
  have p₁ := hMpos w₁ ht₁ hp₁
  have p₂ := hMpos w₂ ht₂ hp₂
  have u₁ : wcnt b (wd w₁) u = 0 := by rw [hu]; simp [hs1]
  have u₂ : wcnt b (wd w₂) u = 1 := by rw [hu]; simp [hs2]
  have v₁ : wcnt b (wd w₁) v = c₁ := by have := hv w₁; omega
  have v₂ : wcnt b (wd w₂) v = c₂ - 1 := by have := hv w₂; omega
  rw [u₁, v₁] at p₁
  rw [u₂, v₂] at p₂
  have h3 := hM 0 1 c₁ (c₂ - 1) (by omega) (by omega)
  have h4 : 0 < M 1 c₁ := by
    refine lt_of_le_of_ne (hMnn _ _) fun h0 => ?_
    rw [← h0, mul_zero] at h3
    exact absurd (mul_pos p₁ p₂) (not_lt.mpr h3)
  refine lt_of_lt_of_le h4 (Finset.sum_le_sum fun ω _ => ?_)
  by_cases h5 : (wcnt b (wd ω) u = 1 ∧ wcnt b (wd ω) v = c₁) ∧ truncEvent r τ ω
  · have h6 : blockSum ω i = c₁ + 1 := by have := hv ω; omega
    rw [ite_eq_left h5, ite_eq_left ⟨h5.2, h6⟩]
  · rw [ite_eq_right h5]; split_ifs; exacts [hSR.1.1 ω, le_rfl]

/-- The site's inequality with one arbitrary cap at `j₀`. -/
theorem condExp_antitone_cap {μ : Config m h → ℝ}
    (hSR : StronglyRayleighSequentialTruncation.IsStronglyRayleigh μ) (r : ℕ) (τ : Fin r → ℕ)
    (j₀ : Fin (m + 1)) (hgood : ExtremeButOne m h r τ j₀) (i : Fin (m + 1)) (hi : r < i.1)
    (f : (Fin (m + 1) → ℕ) → ℝ) (hf : CoordMonotoneOnRemaining r i f) :
    ∀ (n c₁ c₂ : ℕ), c₂ = c₁ + 1 + n → 0 < condMass μ r τ i c₁ → 0 < condMass μ r τ i c₂ →
      condExp μ r τ i c₂ f ≤ condExp μ r τ i c₁ f := by
  have hadj : ∀ c, 0 < condMass μ r τ i c → 0 < condMass μ r τ i (c + 1) →
      condExp μ r τ i (c + 1) f ≤ condExp μ r τ i c f := by
    intro c h1 h2
    have hh : 0 < h := by
      obtain ⟨ω, _, h3, _⟩ := exists_of_condMass_pos r τ i (c + 1) h2
      have := blockSum_le ω i; omega
    have h3 := adjacent_cap hh hSR r τ j₀ hgood i hi f hf c
    unfold condExp
    rw [div_le_div_iff₀ h2 h1]
    exact h3
  intro n
  induction n with
  | zero => rintro c₁ _ rfl h1 h2; exact hadj c₁ h1 h2
  | succ n ih =>
    rintro c₁ c₂ hc h1 h2
    have h3 := level_succ_pos_cap hSR r τ j₀ hgood i hi c₁ c₂ (by omega) h1 h2
    exact (ih (c₁ + 1) c₂ (by omega) h3 h2).trans (hadj c₁ h1 h3)

/-- **The full statement of the problem for every block size, when all caps but at most one are
`0`, `1`, `h - 1` or `h`.** The only added hypothesis is `hτ`; the cap `τ k₀` is arbitrary. -/
theorem main_of_one_cap_extreme :
    ∀ (m h : ℕ), 2 ≤ m → 2 ≤ h →
    ∀ (μ : Config m h → ℝ), StronglyRayleighSequentialTruncation.IsStronglyRayleigh μ →
    ∀ (r : ℕ), 1 ≤ r → r ≤ m - 1 →
    ∀ (τ : Fin r → ℕ), (∀ k, τ k ≤ h) → (∃ k₀, ∀ k, k ≠ k₀ → τ k ≤ 1 ∨ h ≤ τ k + 1) →
    ∀ (i : Fin (m + 1)), r < i.1 →
    ∀ (f : (Fin (m + 1) → ℕ) → ℝ), CoordMonotoneOnRemaining r i f →
    ∀ (c₁ c₂ : ℕ), c₁ < c₂ → c₂ ≤ h →
    0 < condMass μ r τ i c₁ →
    0 < condMass μ r τ i c₂ →
    condExp μ r τ i c₂ f ≤ condExp μ r τ i c₁ f := by
  intro m h hm hh μ hSR r hr1 hr τ hτh ⟨k₀, hτ⟩ i hi f hf c₁ c₂ hc hch h1 h2
  by_cases hk : τ k₀ ≤ 1 ∨ h ≤ τ k₀ + 1
  · exact main_of_extreme_caps m h hm hh μ hSR r hr1 hr τ hτh
      (fun k => by by_cases h' : k = k₀; exacts [h' ▸ hk, hτ k h']) i hi f hf c₁ c₂ hc hch h1 h2
  · have hk₀ := k₀.2
    have hcap : cap m h r τ ⟨k₀.1 + 1, by omega⟩ = τ k₀ := by
      unfold cap; rw [dite_eq_left ⟨by dsimp only; omega, by dsimp only; omega⟩]; rfl
    refine condExp_antitone_cap hSR r τ ⟨k₀.1 + 1, by omega⟩ ⟨by rw [hcap]; omega, fun j hj => ?_⟩
      i hi f hf (c₂ - c₁ - 1) c₁ c₂ (by omega) h1 h2
    unfold cap
    split_ifs with hj'
    · exact hτ ⟨j.1 - 1, by omega⟩ fun h' => hj (by
        have := congrArg Fin.val h'
        ext; dsimp only at this ⊢; omega)
    · omega

end Trunc
