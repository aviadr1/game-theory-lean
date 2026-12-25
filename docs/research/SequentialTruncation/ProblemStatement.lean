import research.SequentialTruncation.ProbeAssociation

/-! The definitions of Left to Solve proposal 194765, copied from
`docs/lefttosolve/statements/strongly-rayleigh-sequential-truncation-monotonicity.lean`, and its
inequality when each cap is at most `1` or at least `h - 1`. In this folder "the site" is Left to Solve. -/

open scoped Classical BigOperators

namespace StronglyRayleighSequentialTruncation

noncomputable section

abbrev Config (m h : ℕ) := Fin (m + 1) → Fin h → Bool

def IsProbDist {m h : ℕ} (μ : Config m h → ℝ) : Prop :=
  (∀ ω, 0 ≤ μ ω) ∧ (∑ ω : Config m h, μ ω) = 1

def genPoly {m h : ℕ} (μ : Config m h → ℝ) (z : Fin (m + 1) → Fin h → ℂ) : ℂ :=
  ∑ ω : Config m h,
    (μ ω : ℂ) * ∏ j : Fin (m + 1), ∏ r : Fin h, if ω j r then z j r else 1

def IsStronglyRayleigh {m h : ℕ} (μ : Config m h → ℝ) : Prop :=
  IsProbDist μ ∧
    ∀ z : Fin (m + 1) → Fin h → ℂ,
      (∀ j r, 0 < (z j r).im) → genPoly μ z ≠ 0

def blockSum {m h : ℕ} (ω : Config m h) (j : Fin (m + 1)) : ℕ :=
  (Finset.univ.filter fun r : Fin h => ω j r = true).card

def truncEvent {m h : ℕ} (r : ℕ) (τ : Fin r → ℕ) (ω : Config m h) : Prop :=
  ∀ k : Fin r, ∀ hk : k.1 + 1 < m + 1, blockSum ω ⟨k.1 + 1, hk⟩ ≤ τ k

def CoordMonotoneOnRemaining {m : ℕ} (r : ℕ) (i : Fin (m + 1))
    (f : (Fin (m + 1) → ℕ) → ℝ) : Prop :=
  (∀ v₁ v₂,
      (∀ j : Fin (m + 1), (j.1 = 0 ∨ r < j.1) → j ≠ i → v₁ j = v₂ j) →
      f v₁ = f v₂) ∧
    (∀ v₁ v₂,
      (∀ j : Fin (m + 1), (j.1 = 0 ∨ r < j.1) → j ≠ i → v₁ j ≤ v₂ j) →
      f v₁ ≤ f v₂)

def condMass {m h : ℕ} (μ : Config m h → ℝ) (r : ℕ) (τ : Fin r → ℕ)
    (i : Fin (m + 1)) (c : ℕ) : ℝ :=
  ∑ ω : Config m h, if truncEvent r τ ω ∧ blockSum ω i = c then μ ω else 0

def condExp {m h : ℕ} (μ : Config m h → ℝ) (r : ℕ) (τ : Fin r → ℕ)
    (i : Fin (m + 1)) (c : ℕ) (f : (Fin (m + 1) → ℕ) → ℝ) : ℝ :=
  (∑ ω : Config m h,
      if truncEvent r τ ω ∧ blockSum ω i = c then μ ω * f (blockSum ω) else 0) /
    condMass μ r τ i c

end

end StronglyRayleighSequentialTruncation

namespace Trunc

open IntervalUrns IntervalUrns.Conjectures
open IntervalUrns.StronglyRayleighGoldmanAllK
open IntervalUrns.StronglyRayleighGoldmanTwoBlocks
open StronglyRayleighSequentialTruncation (Config genPoly blockSum truncEvent condMass condExp
  CoordMonotoneOnRemaining)

/-! ### From "no zero in the open upper half-plane" to the repository's definition -/

lemma specialise_pos {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hnn : ∀ ω, 0 ≤ μ ω)
    (hpos : ∃ ω, 0 < μ ω) (hst : IsRealStableMA μ) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
    (A : Finset (Fin n)) :
    ∃ ν : (Fin n → Bool) → ℝ, (∀ ω, 0 ≤ ν ω) ∧ (∃ ω, 0 < ν ω) ∧ IsRealStableMA ν ∧
      ∀ z, srEvalC ν z = srEvalC μ (fun i => if i ∈ A then (x i : ℂ) else z i) := by
  induction A using Finset.induction with
  | empty => exact ⟨μ, hnn, hpos, hst, fun z => by simp⟩
  | insert a A ha ih =>
    obtain ⟨ν, h1, ⟨ω, hω⟩, h3, h4⟩ := ih
    have hnn' : ∀ ω, 0 ≤ spec1MA ν a (x a) ω := fun ω => by
      unfold spec1MA; split_ifs
      · exact add_nonneg (h1 _) (mul_nonneg (hx a).le (h1 _))
      · exact le_rfl
    have hpos' : ∃ ω, 0 < spec1MA ν a (x a) ω := by
      by_cases hωa : ω a = false
      · refine ⟨ω, ?_⟩
        unfold spec1MA; rw [ite_eq_left hωa]
        exact add_pos_of_pos_of_nonneg hω (mul_nonneg (hx a).le (h1 _))
      · refine ⟨Function.update ω a false, ?_⟩
        unfold spec1MA
        rw [ite_eq_left (by simp), Function.update_idem]
        have : Function.update ω a true = ω := by
          rw [← Bool.not_eq_false _ |>.mp hωa, Function.update_eq_self]
        rw [this]
        exact add_pos_of_nonneg_of_pos (h1 _) (mul_pos (hx a) hω)
    refine ⟨spec1MA ν a (x a), hnn', hpos', ma_spec1_stable h3 a (x a) ⟨fun _ => 1, ?_⟩, fun z => ?_⟩
    · have : srEvalC (spec1MA ν a (x a)) (fun _ => 1) =
          ((∑ ω, spec1MA ν a (x a) ω : ℝ) : ℂ) := by
        unfold srEvalC; push_cast
        exact Finset.sum_congr rfl fun ω _ => by simp
      rw [this, Complex.ofReal_ne_zero]
      obtain ⟨ω', hω'⟩ := hpos'
      exact (Finset.sum_pos' (fun ω _ => hnn' ω) ⟨ω', Finset.mem_univ _, hω'⟩).ne'
    · rw [srEvalC_spec1MA, h4]
      congr 1
      funext i
      by_cases hia : i = a
      · subst hia; simp [ha]
      · simp [hia]

lemma isStronglyRayleigh_of_uhp {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hnn : ∀ ω, 0 ≤ μ ω)
    (hpos : ∃ ω, 0 < μ ω) (hst : IsRealStableMA μ) :
    IntervalUrns.MobiusRayleighContraction.IsStronglyRayleigh n μ := by
  refine ⟨hnn, fun z hz => ?_⟩
  obtain ⟨ν, _, _, h3, h4⟩ := specialise_pos hnn hpos hst
    (fun i => if 0 < (z i).im then 1 else (z i).re)
    (fun i => by
      split_ifs with h
      · exact one_pos
      · exact ((hz i).resolve_left h).2)
    (Finset.univ.filter fun i => ¬ 0 < (z i).im)
  have h := h3 (fun i => if 0 < (z i).im then z i else Complex.I) (fun i => by
    split_ifs with h
    · exact h
    · simp)
  rw [h4] at h
  have hz' : (fun i => if i ∈ Finset.univ.filter (fun i => ¬ 0 < (z i).im) then
      (((if 0 < (z i).im then 1 else (z i).re : ℝ)) : ℂ) else
      if 0 < (z i).im then z i else Complex.I) = z := by
    funext i
    by_cases h : 0 < (z i).im
    · simp [h]
    · have h0 := ((hz i).resolve_left h).1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, not_false_eq_true, ite_true,
        ite_false]
      exact Complex.ext (by simp) (by simp [h0])
  rw [hz'] at h
  exact h

/-! ### Encoding of the grid -/

variable {m h : ℕ}

def E (m h : ℕ) : Fin (m + 1) × Fin h ≃ Fin ((m + 1) * h) := finProdFinEquiv

def wd : Config m h ≃ (Fin ((m + 1) * h) → Bool) where
  toFun ω := fun x => ω ((E m h).symm x).1 ((E m h).symm x).2
  invFun w := fun j r => w (E m h (j, r))
  left_inv ω := by funext j r; simp
  right_inv w := by funext x; simp

@[simp] lemma wd_apply (ω : Config m h) (j : Fin (m + 1)) (r : Fin h) :
    wd ω (E m h (j, r)) = ω j r := by simp [wd]

lemma sr_wd {μ : Config m h → ℝ}
    (hSR : StronglyRayleighSequentialTruncation.IsStronglyRayleigh μ) :
    IntervalUrns.MobiusRayleighContraction.IsStronglyRayleigh ((m + 1) * h)
      (fun w => μ (wd.symm w)) := by
  refine isStronglyRayleigh_of_uhp (fun w => hSR.1.1 _) ?_ ?_
  · by_contra hcon
    push Not at hcon
    have h0 : ∀ ω, μ ω = 0 := fun ω =>
      le_antisymm (by simpa using hcon (wd ω)) (hSR.1.1 ω)
    have := hSR.1.2
    simp [h0] at this
  · intro z hz
    have h1 := hSR.2 (fun j r => z (E m h (j, r))) (fun j r => hz _)
    have h2 : genPoly μ (fun j r => z (E m h (j, r))) = srEvalC (fun w => μ (wd.symm w)) z := by
      unfold genPoly srEvalC
      rw [← wd.sum_comp]
      refine Finset.sum_congr rfl fun ω _ => ?_
      beta_reduce
      rw [Equiv.symm_apply_apply, ← (E m h).prod_comp, Fintype.prod_prod_type]
      simp only [wd_apply]
    rwa [h2] at h1

/-- The cap of every block; `h` means no cap. -/
def cap (m h r : ℕ) (τ : Fin r → ℕ) (j : Fin (m + 1)) : ℕ :=
  if hj : 1 ≤ j.1 ∧ j.1 ≤ r then τ ⟨j.1 - 1, by omega⟩ else h

lemma blockSum_le (ω : Config m h) (j : Fin (m + 1)) : blockSum ω j ≤ h :=
  (Finset.card_filter_le _ _).trans (by simp)

lemma truncEvent_iff (r : ℕ) (τ : Fin r → ℕ) (ω : Config m h) :
    truncEvent r τ ω ↔ ∀ j, blockSum ω j ≤ cap m h r τ j := by
  constructor
  · intro H j
    unfold cap
    split_ifs with hj
    · have h1 := H ⟨j.1 - 1, by omega⟩ (by have := j.2; dsimp only; omega)
      have h2 : (⟨j.1 - 1 + 1, by have := j.2; omega⟩ : Fin (m + 1)) = j := by
        ext; dsimp only; omega
      rwa [h2] at h1
    · exact blockSum_le ω j
  · intro H k hk
    have h1 := H ⟨k.1 + 1, hk⟩
    unfold cap at h1
    rw [dite_eq_left ⟨by dsimp only; omega, by dsimp only; have := k.2; omega⟩] at h1
    exact h1

/-- Number of marked sites of a set `A` of sites. -/
lemma wcnt_eq {N n : ℕ} (b : Fin N → Fin n) (w : Fin N → Bool) (r : Fin n) :
    wcnt b w r = ∑ x, if w x = true ∧ b x = r then 1 else 0 := by
  unfold wcnt; rw [Finset.card_filter]

lemma wcnt_grid {n : ℕ} (b : Fin ((m + 1) * h) → Fin n) (ω : Config m h) (t : Fin n) :
    wcnt b (wd ω) t = ∑ j, ∑ r, if ω j r = true ∧ b (E m h (j, r)) = t then 1 else 0 := by
  rw [wcnt_eq, ← (E m h).sum_comp, Fintype.sum_prod_type]
  simp only [wd_apply]

lemma blockSum_eq (ω : Config m h) (j : Fin (m + 1)) :
    blockSum ω j = ∑ r, if ω j r = true then 1 else 0 := by
  unfold blockSum; rw [Finset.card_filter]

/-- Block map: the blocks in `big` are kept whole, all other sites are singletons. -/
noncomputable def bmap (hh : 0 < h) (big : Fin (m + 1) → Prop) (x : Fin ((m + 1) * h)) : Fin ((m + 1) * h) :=
  if big ((E m h).symm x).1 then E m h (((E m h).symm x).1, ⟨0, hh⟩) else x

lemma bmap_apply (hh : 0 < h) (big : Fin (m + 1) → Prop) (j : Fin (m + 1)) (r : Fin h) :
    bmap hh big (E m h (j, r)) = if big j then E m h (j, ⟨0, hh⟩) else E m h (j, r) := by
  unfold bmap; simp

lemma wcnt_big (hh : 0 < h) (big : Fin (m + 1) → Prop) (ω : Config m h) (j : Fin (m + 1))
    (hj : big j) : wcnt (bmap hh big) (wd ω) (E m h (j, ⟨0, hh⟩)) = blockSum ω j := by
  rw [wcnt_grid, blockSum_eq, Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun r _ => ?_
    simp [bmap_apply, hj]
  · intro j' _ hj'
    refine Finset.sum_eq_zero fun r _ => ite_eq_right ?_
    rintro ⟨_, h2⟩
    rw [bmap_apply] at h2
    split_ifs at h2 <;>
      exact hj' (congrArg Prod.fst ((E m h).injective h2))
  · intro h; exact absurd (Finset.mem_univ _) h

lemma wcnt_big_ne (hh : 0 < h) (big : Fin (m + 1) → Prop) (ω : Config m h) (j : Fin (m + 1))
    (hj : big j) (r : Fin h) (hr : r ≠ ⟨0, hh⟩) :
    wcnt (bmap hh big) (wd ω) (E m h (j, r)) = 0 := by
  rw [wcnt_grid]
  refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun r' _ => ite_eq_right ?_
  rintro ⟨_, h2⟩
  rw [bmap_apply] at h2
  split_ifs at h2 with h3
  · exact hr (congrArg Prod.snd ((E m h).injective h2)).symm
  · have h4 : j' = j := congrArg Prod.fst ((E m h).injective h2)
    exact h3 (h4 ▸ hj)

lemma wcnt_small (hh : 0 < h) (big : Fin (m + 1) → Prop) (ω : Config m h) (j : Fin (m + 1))
    (hj : ¬ big j) (r : Fin h) :
    wcnt (bmap hh big) (wd ω) (E m h (j, r)) = if ω j r = true then 1 else 0 := by
  rw [wcnt_grid, Finset.sum_eq_single j, Finset.sum_eq_single r]
  · simp [bmap_apply, hj]
  · intro r' _ hr'
    refine ite_eq_right ?_
    rintro ⟨_, h2⟩
    rw [bmap_apply, ite_eq_right hj] at h2
    exact hr' (congrArg Prod.snd ((E m h).injective h2))
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro j' _ hj'
    refine Finset.sum_eq_zero fun r' _ => ite_eq_right ?_
    rintro ⟨_, h2⟩
    rw [bmap_apply] at h2
    split_ifs at h2 <;>
      exact hj' (congrArg Prod.fst ((E m h).injective h2))
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sum_wcnt (hh : 0 < h) (big : Fin (m + 1) → Prop) (ω : Config m h) (j : Fin (m + 1)) :
    ∑ r, wcnt (bmap hh big) (wd ω) (E m h (j, r)) = blockSum ω j := by
  by_cases hj : big j
  · rw [Finset.sum_eq_single ⟨0, hh⟩, wcnt_big hh big ω j hj]
    · intro r _ hr; exact wcnt_big_ne hh big ω j hj r hr
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [blockSum_eq]
    exact Finset.sum_congr rfl fun r _ => wcnt_small hh big ω j hj r

lemma fib_bmap_card (hh : 0 < h) (big : Fin (m + 1) → Prop) (j : Fin (m + 1)) (r : Fin h) :
    (fib (bmap hh big) (E m h (j, r))).card ≤ h := by
  have h1 : (fib (bmap hh big) (E m h (j, r))).card =
      wcnt (bmap hh big) (wd (fun _ _ => true : Config m h)) (E m h (j, r)) := by
    unfold fib wcnt; congr 1
  rw [h1]
  refine (Finset.single_le_sum (f := fun r => wcnt (bmap hh big) (wd _) (E m h (j, r)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)).trans ?_
  rw [sum_wcnt]
  exact blockSum_le _ j

/-! ### Adjacent levels -/

/-- The caps covered: `0`, `1`, `h - 1`, or vacuous. -/
def GoodCaps (m h r : ℕ) (τ : Fin r → ℕ) : Prop :=
  ∀ j : Fin (m + 1), cap m h r τ j ≤ 1 ∨ h ≤ cap m h r τ j + 1

/-- Unnormalised conditional expectation. -/
noncomputable def num (μ : Config m h → ℝ) (r : ℕ) (τ : Fin r → ℕ) (i : Fin (m + 1)) (c : ℕ)
    (f : (Fin (m + 1) → ℕ) → ℝ) : ℝ :=
  ∑ ω : Config m h, if truncEvent r τ ω ∧ blockSum ω i = c then μ ω * f (blockSum ω) else 0

theorem adjacent (hh : 0 < h) {μ : Config m h → ℝ}
    (hSR : StronglyRayleighSequentialTruncation.IsStronglyRayleigh μ) (r : ℕ) (τ : Fin r → ℕ)
    (hgood : GoodCaps m h r τ) (i : Fin (m + 1)) (hi : r < i.1)
    (f : (Fin (m + 1) → ℕ) → ℝ) (hf : CoordMonotoneOnRemaining r i f) (c : ℕ) :
    num μ r τ i (c + 1) f * condMass μ r τ i c ≤ num μ r τ i c f * condMass μ r τ i (c + 1) := by
  have hcapi : cap m h r τ i = h := by unfold cap; rw [dite_eq_right (by omega)]
  let big : Fin (m + 1) → Prop := fun j => (cap m h r τ j ≤ 1 ∧ cap m h r τ j < h) ∨ j = i
  let Ex : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun j => ¬ cap m h r τ j ≤ 1 ∧ cap m h r τ j < h
  let Fs : Fin (m + 1) → Finset (Fin ((m + 1) * h)) := fun j =>
    if j ∈ Ex then Finset.univ.filter (fun x => ((E m h).symm x).1 = j) else ∅
  have hFs : ∀ k, ∀ x ∈ Fs k, k ∈ Ex ∧ ((E m h).symm x).1 = k := by
    intro k x hx
    dsimp only [Fs] at hx
    split_ifs at hx with hk
    · exact ⟨hk, (Finset.mem_filter.mp hx).2⟩
    · exact absurd hx (Finset.notMem_empty x)
  have hExbig : ∀ k ∈ Ex, ¬ big k := by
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
    have h0 : Fs k = Finset.univ.filter (fun x => ((E m h).symm x).1 = k) := ite_eq_left hk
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
  have hwin : ∀ ω : Config m h, (InWin lo hi' (wcnt b (wd ω)) ∧
        ∀ k ∈ Ex, ¬ Fs k ⊆ IntervalUrns.StronglyRayleighSynthesis.supportOfBool (wd ω)) ↔
      truncEvent r τ ω ∧ (blockSum ω i = c ∨ blockSum ω i = c + 1) := by
    intro ω
    have hq : wcnt b (wd ω) q = blockSum ω i := wcnt_big hh big ω i (Or.inr rfl)
    rw [truncEvent_iff]
    constructor
    · rintro ⟨H, H2⟩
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
        · have hjE : j ∈ Ex := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1, hc⟩
          have h3 := H2 j hjE
          rw [hsupp ω j hjE] at h3
          rcases hgood j with h4 | h4 <;> omega
      · exact (blockSum_le ω j).trans (not_lt.mp hc)
    · rintro ⟨H, hci⟩
      refine ⟨fun x => ?_, fun k hk => ?_⟩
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
        have h1 := (Finset.mem_filter.mp hk).2.2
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
  have hna := word_na_exc (sr_wd hSR) b Fs Ex hFdisj hb1 lo hi' hok hfree _ _ hdisj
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

/-! ### One arbitrary cap -/

/-- At most one cap is not `0`, `1` or vacuous. -/
def OneCap (m h r : ℕ) (τ : Fin r → ℕ) : Prop :=
  ∃ j₀ : Fin (m + 1), ∀ j, j ≠ j₀ → cap m h r τ j ≤ 1 ∨ h ≤ cap m h r τ j

theorem adjacent_one (hh : 0 < h) {μ : Config m h → ℝ}
    (hSR : StronglyRayleighSequentialTruncation.IsStronglyRayleigh μ) (r : ℕ) (τ : Fin r → ℕ)
    (hgood : OneCap m h r τ) (i : Fin (m + 1)) (hi : r < i.1)
    (f : (Fin (m + 1) → ℕ) → ℝ) (hf : CoordMonotoneOnRemaining r i f) (c : ℕ) :
    num μ r τ i (c + 1) f * condMass μ r τ i c ≤ num μ r τ i c f * condMass μ r τ i (c + 1) := by
  obtain ⟨j₀, hj₀⟩ := hgood
  have hcapi : cap m h r τ i = h := by unfold cap; rw [dite_eq_right (by omega)]
  let big : Fin (m + 1) → Prop := fun j => cap m h r τ j < h ∨ j = i
  let b := bmap hh big
  let q : Fin ((m + 1) * h) := E m h (i, ⟨0, hh⟩)
  let lo : Fin ((m + 1) * h) → ℕ := fun x => if x = q then c else 0
  let hi' : Fin ((m + 1) * h) → ℕ := fun x => if x = q then c + 1 else
    if cap m h r τ ((E m h).symm x).1 < h ∧ ((E m h).symm x).2 = ⟨0, hh⟩ then
      cap m h r τ ((E m h).symm x).1 else 1
  have hok : OkWin (E m h (j₀, ⟨0, hh⟩)) lo hi' := by
    intro x hxk
    obtain ⟨⟨j, s⟩, rfl⟩ := (E m h).surjective x
    dsimp only [lo, hi']
    by_cases hx : E m h (j, s) = q
    · simp [hx]
    · rw [ite_eq_right hx, ite_eq_right hx, Equiv.symm_apply_apply]
      dsimp only
      by_cases hc : cap m h r τ j < h ∧ s = ⟨0, hh⟩
      · rw [ite_eq_left hc]
        have hj : j ≠ j₀ := fun h' => hxk (by rw [h', hc.2])
        rcases hj₀ j hj with h1 | h1
        · omega
        · exact absurd hc.1 (not_lt.mpr h1)
      · rw [ite_eq_right hc]
  have hwin : ∀ ω : Config m h, InWin lo hi' (wcnt b (wd ω)) ↔
      truncEvent r τ ω ∧ (blockSum ω i = c ∨ blockSum ω i = c + 1) := by
    intro ω
    have hq : wcnt b (wd ω) q = blockSum ω i := wcnt_big hh big ω i (Or.inr rfl)
    rw [truncEvent_iff]
    constructor
    · intro H
      have h1 := H q
      rw [hq] at h1
      simp only [lo, hi', ite_true] at h1
      refine ⟨fun j => ?_, by omega⟩
      by_cases hc : cap m h r τ j < h
      · have hji : j ≠ i := by rintro rfl; omega
        have h2 := (H (E m h (j, ⟨0, hh⟩))).2
        have hne : E m h (j, ⟨0, hh⟩) ≠ q := fun h' =>
          hji (congrArg Prod.fst ((E m h).injective h'))
        rw [wcnt_big hh big ω j (Or.inl hc)] at h2
        simpa only [hi', ite_eq_right hne, Equiv.symm_apply_apply, hc, true_and, ite_true] using h2
      · exact (blockSum_le ω j).trans (not_lt.mp hc)
    · rintro ⟨H, hci⟩ x
      obtain ⟨⟨j, s⟩, rfl⟩ := (E m h).surjective x
      by_cases hx : E m h (j, s) = q
      · rw [hx, hq]; simp only [lo, hi', ite_true]; omega
      · simp only [lo, hi', ite_eq_right hx, Equiv.symm_apply_apply]
        refine ⟨Nat.zero_le _, ?_⟩
        by_cases hb : big j
        · by_cases hs : s = ⟨0, hh⟩
          · subst hs
            have hji : j ≠ i := by rintro rfl; exact hx rfl
            have hc : cap m h r τ j < h := hb.resolve_right hji
            rw [wcnt_big hh big ω j hb, ite_eq_left ⟨hc, rfl⟩]
            exact H j
          · rw [wcnt_big_ne hh big ω j hb s hs]; exact Nat.zero_le _
        · rw [wcnt_small hh big ω j hb s, ite_eq_right (show ¬ (cap m h r τ j < h ∧ s = ⟨0, hh⟩) from fun h' => hb (Or.inl h'.1))]
          split_ifs <;> omega
  let F : Counts ((m + 1) * h) → ℝ := fun x => f fun j => ∑ s, x (E m h (j, s))
  let G : Counts ((m + 1) * h) → ℝ := fun x => if c + 1 ≤ x q then 1 else 0
  have hF : localTest (Finset.univ.filter fun x => ¬ big ((E m h).symm x).1) F := by
    refine ⟨fun x y hxy => hf.2 _ _ fun j _ _ => Finset.sum_le_sum fun s _ => hxy _,
      fun x y hxy => hf.1 _ _ fun j hj hji => Finset.sum_congr rfl fun s _ => hxy _ ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Equiv.symm_apply_apply]
    rintro (h1 | h1)
    · change cap m h r τ j < h at h1
      unfold cap at h1; rw [dite_eq_right (by omega)] at h1; omega
    · exact hji h1
  have hG : localTest {q} G := by
    refine ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩
    · have : x q ≤ y q := hxy q
      dsimp only [G]
      split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
    · dsimp only [G]; rw [hxy q (Finset.mem_singleton_self _)]
  have hdisj : Disjoint (Finset.univ.filter fun x => ¬ big ((E m h).symm x).1) {q} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_filter, not_and, not_not]
    intro _; right; simp [q]
  have hna := word_na (sr_wd hSR) b _ lo hi' hok _ _ hdisj F G hF hG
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

end Trunc
