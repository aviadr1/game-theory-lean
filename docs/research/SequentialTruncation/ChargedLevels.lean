import research.SequentialTruncation.ProblemStatement

/-! No empty level between two charged levels, and the final statement. -/

open scoped Classical BigOperators

namespace Trunc

open IntervalUrns IntervalUrns.Conjectures
open StronglyRayleighSequentialTruncation (Config genPoly blockSum truncEvent condMass condExp
  CoordMonotoneOnRemaining)

variable {m h : ℕ}

lemma condMass_nonneg {μ : Config m h → ℝ} (hnn : ∀ ω, 0 ≤ μ ω) (r : ℕ) (τ : Fin r → ℕ)
    (i : Fin (m + 1)) (c : ℕ) : 0 ≤ condMass μ r τ i c :=
  Finset.sum_nonneg fun ω _ => by split_ifs; exacts [hnn ω, le_rfl]

lemma exists_of_condMass_pos {μ : Config m h → ℝ} (r : ℕ) (τ : Fin r → ℕ)
    (i : Fin (m + 1)) (c : ℕ) (hp : 0 < condMass μ r τ i c) :
    ∃ ω, truncEvent r τ ω ∧ blockSum ω i = c ∧ 0 < μ ω := by
  by_contra hcon
  push Not at hcon
  refine absurd hp (not_lt.mpr (Finset.sum_nonpos fun ω _ => ?_))
  split_ifs with h1
  · exact hcon ω h1.1 h1.2
  · exact le_rfl

/-- If two levels at distance at least two are charged, so is the level just above the lower one. -/
theorem level_succ_pos {μ : Config m h → ℝ}
    (hSR : StronglyRayleighSequentialTruncation.IsStronglyRayleigh μ) (r : ℕ) (τ : Fin r → ℕ)
    (hgood : GoodCaps m h r τ ∨ OneCap m h r τ) (i : Fin (m + 1)) (hi : r < i.1) (c₁ c₂ : ℕ) (hc : c₁ + 2 ≤ c₂)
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
  -- `X j`: the cap of `j` is treated as a full-block exclusion
  obtain ⟨X, hX, hXw⟩ : ∃ X : Fin (m + 1) → Prop, (∀ j, X j → h ≤ cap m h r τ j + 1) ∧
      ((∀ j, big j → ¬ X j → cap m h r τ j ≤ 1) ∨
        ((∀ j, ¬ X j) ∧ ∃ j₀, ∀ j, big j → j ≠ j₀ → cap m h r τ j ≤ 1)) := by
    rcases hgood with hg | ⟨j₀, hg⟩
    · exact ⟨fun j => ¬ cap m h r τ j ≤ 1, fun j hj => (hg j).resolve_left hj,
        Or.inl fun j _ hj => not_not.mp hj⟩
    · exact ⟨fun _ => False, fun _ h' => h'.elim, Or.inr ⟨fun _ h' => h', j₀, fun j hj hne =>
        (hg j hne).resolve_right (not_le.mpr hj)⟩⟩
  let S := (Finset.univ.filter fun j => big j ∧ ¬ X j).image rep
  let g := (Finset.univ.filter fun j => big j ∧ X j).image rep
  let hi' : Fin ((m + 1) * h) → ℕ := fun x => cap m h r τ ((E m h).symm x).1
  have hmemS : ∀ x ∈ S, ∃ j, big j ∧ ¬ X j ∧ rep j = x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨j, (Finset.mem_filter.mp hj).2.1, (Finset.mem_filter.mp hj).2.2, rfl⟩
  have hmemg : ∀ x ∈ g, ∃ j, big j ∧ X j ∧ rep j = x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨j, (Finset.mem_filter.mp hj).2.1, (Finset.mem_filter.mp hj).2.2, rfl⟩
  have hnoti : ∀ j t, big j → rep j ≠ E m h (i, t) := by
    intro j t hj h'
    have h3 : j = i := congrArg Prod.fst ((E m h).injective h')
    exact hbi (h3 ▸ hj)
  have hrr := word_rr2 (sr_wd hSR) b u v huv g S
    (fun hx => by obtain ⟨j, hj, _, h'⟩ := hmemg _ hx; exact hnoti j s hj h')
    (fun hx => by obtain ⟨j, hj, _, h'⟩ := hmemg _ hx; exact hnoti j s' hj h')
    (fun hx => by obtain ⟨j, hj, _, h'⟩ := hmemS _ hx; exact hnoti j s hj h')
    (fun hx => by obtain ⟨j, hj, _, h'⟩ := hmemS _ hx; exact hnoti j s' hj h')
    (by
      rw [Finset.disjoint_left]; intro x hx hx'
      obtain ⟨j, _, h1, rfl⟩ := hmemS _ hx
      obtain ⟨j', _, h2, h3⟩ := hmemg _ hx'
      exact h1 (hrep h3 ▸ h2))
    (fun _ => 0) hi'
    (by
      rcases hXw with hXw | ⟨hX0, j₀, hXw⟩
      · left; intro x hx
        obtain ⟨j, hj, h1, rfl⟩ := hmemS _ hx
        simpa [hi', rep] using hXw j hj h1
      · right
        refine ⟨?_, rep j₀, fun x hx hne => ?_⟩
        · exact Finset.eq_empty_of_forall_notMem fun x hx => by
            obtain ⟨j, _, h1, _⟩ := hmemg _ hx; exact hX0 j h1
        · obtain ⟨j, hj, _, rfl⟩ := hmemS _ hx
          simpa [hi', rep] using hXw j hj fun h' => hne (by rw [h']))
  -- the constraints say exactly that the event holds
  have hfib : ∀ j, big j → (fib b (rep j)).card = h := by
    intro j hj
    have h1 : (fib b (rep j)).card = wcnt b (wd (fun _ _ => true : Config m h)) (rep j) := by
      unfold fib wcnt; congr 1
    rw [h1, hcap _ j hj]; simp [blockSum]
  have hev : ∀ ω : Config m h,
      ((∀ x ∈ S, 0 ≤ wcnt b (wd ω) x ∧ wcnt b (wd ω) x ≤ hi' x) ∧
        (∀ x ∈ g, wcnt b (wd ω) x ≠ (fib b x).card)) ↔ truncEvent r τ ω := by
    intro ω
    rw [truncEvent_iff]
    constructor
    · rintro ⟨h1, h2⟩ j
      by_cases hj : big j
      · by_cases hj1 : X j
        swap
        · have h3 := (h1 (rep j) (Finset.mem_image_of_mem rep
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hj1⟩))).2
          rw [hcap ω j hj] at h3
          simpa [hi', rep] using h3
        · have h3 := h2 (rep j) (Finset.mem_image_of_mem rep
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hj1⟩))
          rw [hcap ω j hj, hfib j hj] at h3
          have h4 := blockSum_le ω j
          have h5 : cap m h r τ j < h := hj
          have h6 := hX j hj1
          omega
      · exact (blockSum_le ω j).trans (not_lt.mp hj)
    · intro H
      refine ⟨fun x hx => ⟨Nat.zero_le _, ?_⟩, fun x hx => ?_⟩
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

/-- The site's inequality for all block sizes, when every cap is `0`, `1`, `h - 1` or vacuous,
or when all caps but one are `0`, `1` or vacuous. -/
theorem condExp_antitone_of_goodCaps {μ : Config m h → ℝ}
    (hSR : StronglyRayleighSequentialTruncation.IsStronglyRayleigh μ) (r : ℕ) (τ : Fin r → ℕ)
    (hgood : GoodCaps m h r τ ∨ OneCap m h r τ) (i : Fin (m + 1)) (hi : r < i.1)
    (f : (Fin (m + 1) → ℕ) → ℝ) (hf : CoordMonotoneOnRemaining r i f) :
    ∀ (n c₁ c₂ : ℕ), c₂ = c₁ + 1 + n → 0 < condMass μ r τ i c₁ → 0 < condMass μ r τ i c₂ →
      condExp μ r τ i c₂ f ≤ condExp μ r τ i c₁ f := by
  have hadj : ∀ c, 0 < condMass μ r τ i c → 0 < condMass μ r τ i (c + 1) →
      condExp μ r τ i (c + 1) f ≤ condExp μ r τ i c f := by
    intro c h1 h2
    have hh : 0 < h := by
      obtain ⟨ω, _, h3, _⟩ := exists_of_condMass_pos r τ i (c + 1) h2
      have := blockSum_le ω i; omega
    have h3 := hgood.elim (fun hg => adjacent hh hSR r τ hg i hi f hf c)
      (fun hg => adjacent_one hh hSR r τ hg i hi f hf c)
    unfold condExp
    rw [div_le_div_iff₀ h2 h1]
    exact h3
  intro n
  induction n with
  | zero => rintro c₁ _ rfl h1 h2; exact hadj c₁ h1 h2
  | succ n ih =>
    rintro c₁ c₂ hc h1 h2
    have h3 := level_succ_pos hSR r τ hgood i hi c₁ c₂ (by omega) h1 h2
    exact (ih (c₁ + 1) c₂ (by omega) h3 h2).trans (hadj c₁ h1 h3)

/-- **The full statement of the problem for block sizes `h ≤ 3`.** -/
theorem main_of_h_le_three :
    ∀ (m h : ℕ), 2 ≤ m → 2 ≤ h → h ≤ 3 →
    ∀ (μ : Config m h → ℝ), StronglyRayleighSequentialTruncation.IsStronglyRayleigh μ →
    ∀ (r : ℕ), 1 ≤ r → r ≤ m - 1 →
    ∀ (τ : Fin r → ℕ), (∀ k, τ k ≤ h) →
    ∀ (i : Fin (m + 1)), r < i.1 →
    ∀ (f : (Fin (m + 1) → ℕ) → ℝ), CoordMonotoneOnRemaining r i f →
    ∀ (c₁ c₂ : ℕ), c₁ < c₂ → c₂ ≤ h →
    0 < condMass μ r τ i c₁ →
    0 < condMass μ r τ i c₂ →
    condExp μ r τ i c₂ f ≤ condExp μ r τ i c₁ f := by
  intro m h _ _ h3 μ hSR r _ _ τ _ i hi f hf c₁ c₂ hc _ h1 h2
  exact condExp_antitone_of_goodCaps hSR r τ (Or.inl fun j => by omega) i hi f hf (c₂ - c₁ - 1) c₁ c₂
    (by omega) h1 h2

/-- **The full statement of the problem for every block size, when each cap is `0`, `1`, `h - 1`
or `h`.** The only added hypothesis is `hτ`. -/
theorem main_of_extreme_caps :
    ∀ (m h : ℕ), 2 ≤ m → 2 ≤ h →
    ∀ (μ : Config m h → ℝ), StronglyRayleighSequentialTruncation.IsStronglyRayleigh μ →
    ∀ (r : ℕ), 1 ≤ r → r ≤ m - 1 →
    ∀ (τ : Fin r → ℕ), (∀ k, τ k ≤ h) → (∀ k, τ k ≤ 1 ∨ h ≤ τ k + 1) →
    ∀ (i : Fin (m + 1)), r < i.1 →
    ∀ (f : (Fin (m + 1) → ℕ) → ℝ), CoordMonotoneOnRemaining r i f →
    ∀ (c₁ c₂ : ℕ), c₁ < c₂ → c₂ ≤ h →
    0 < condMass μ r τ i c₁ →
    0 < condMass μ r τ i c₂ →
    condExp μ r τ i c₂ f ≤ condExp μ r τ i c₁ f := by
  intro m h _ _ μ hSR r _ _ τ _ hτ i hi f hf c₁ c₂ hc _ h1 h2
  refine condExp_antitone_of_goodCaps hSR r τ (Or.inl fun j => ?_) i hi f hf (c₂ - c₁ - 1) c₁ c₂
    (by omega) h1 h2
  unfold cap
  split_ifs with hj
  · exact hτ ⟨j.1 - 1, by omega⟩
  · omega

/-- **The full statement of the problem for every block size, when all caps but at most one are
`0`, `1` or `h`.** The only added hypothesis is `hτ`; the cap `τ k₀` is arbitrary. -/
theorem main_of_one_cap :
    ∀ (m h : ℕ), 2 ≤ m → 2 ≤ h →
    ∀ (μ : Config m h → ℝ), StronglyRayleighSequentialTruncation.IsStronglyRayleigh μ →
    ∀ (r : ℕ), 1 ≤ r → r ≤ m - 1 →
    ∀ (τ : Fin r → ℕ), (∀ k, τ k ≤ h) → (∃ k₀, ∀ k, k ≠ k₀ → τ k ≤ 1 ∨ τ k = h) →
    ∀ (i : Fin (m + 1)), r < i.1 →
    ∀ (f : (Fin (m + 1) → ℕ) → ℝ), CoordMonotoneOnRemaining r i f →
    ∀ (c₁ c₂ : ℕ), c₁ < c₂ → c₂ ≤ h →
    0 < condMass μ r τ i c₁ →
    0 < condMass μ r τ i c₂ →
    condExp μ r τ i c₂ f ≤ condExp μ r τ i c₁ f := by
  intro m h _ _ μ hSR r _ hr τ _ ⟨k₀, hτ⟩ i hi f hf c₁ c₂ hc _ h1 h2
  refine condExp_antitone_of_goodCaps hSR r τ
    (Or.inr ⟨⟨k₀.1 + 1, by have := k₀.2; omega⟩, fun j hj => ?_⟩) i hi f hf (c₂ - c₁ - 1) c₁ c₂
    (by omega) h1 h2
  unfold cap
  split_ifs with hj'
  · have := hτ ⟨j.1 - 1, by omega⟩ fun h' => hj (by
      have := congrArg Fin.val h'
      ext; dsimp only at this ⊢; omega)
    omega
  · omega

/-- **The first step `r = 1`**: a single truncated block with an arbitrary cap, every block size. -/
theorem main_of_r_eq_one :
    ∀ (m h : ℕ), 2 ≤ m → 2 ≤ h →
    ∀ (μ : Config m h → ℝ), StronglyRayleighSequentialTruncation.IsStronglyRayleigh μ →
    ∀ (τ : Fin 1 → ℕ), (∀ k, τ k ≤ h) →
    ∀ (i : Fin (m + 1)), 1 < i.1 →
    ∀ (f : (Fin (m + 1) → ℕ) → ℝ), CoordMonotoneOnRemaining 1 i f →
    ∀ (c₁ c₂ : ℕ), c₁ < c₂ → c₂ ≤ h →
    0 < condMass μ 1 τ i c₁ →
    0 < condMass μ 1 τ i c₂ →
    condExp μ 1 τ i c₂ f ≤ condExp μ 1 τ i c₁ f :=
  fun m h hm hh μ hSR τ hτ => main_of_one_cap m h hm hh μ hSR 1 le_rfl (by omega) τ hτ
    ⟨0, fun k hk => absurd (Subsingleton.elim k 0) hk⟩

end Trunc
