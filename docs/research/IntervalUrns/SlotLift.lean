module

public import research.IntervalUrns.HomogeneousAssociation
public import research.IntervalUrns.TwoFreeCounts
public import MathlibSolutions.CompetingUrns.IntervalReportsFromTiltedCounts
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace IntervalUrns

open FederMihail

abbrev Slots (m n : ℕ) := Fin n × Fin m
abbrev Shuffles (m n : ℕ) := Fin n → Equiv.Perm (Fin m)
abbrev SlotSample (m n : ℕ) := (Fin m → Fin n) × Shuffles m n

def occupied {m n} (x : SlotSample m n) (i : Slots m n) : Bool :=
  decide (((x.2 i.1 i.2 : Fin m) : ℕ) < occupancy x.1 i.1)

/-- The permutations independently assign a uniform subset of the required size
to the labeled slots of each urn. Every assignment has the same number of lifts. -/
theorem sum_block {m n} (x : SlotSample m n) (j : Fin n) :
    (∑ t : Fin m, bit occupied (j,t) x) = (occupancy x.1 j : ℝ) := by
  let c := occupancy x.1 j
  have hc : c ≤ m := by
    simpa [c,occupancy] using (Finset.card_filter_le Finset.univ (fun u => x.1 u = j))
  calc
    _ = ∑ t : Fin m, if (t : ℕ) < c then (1:ℝ) else 0 :=
      by simpa only [bit, occupied, decide_eq_true_eq, c] using
           Equiv.sum_comp (x.2 j) (fun t : Fin m => if (t : ℕ) < c then (1:ℝ) else 0)
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun t => if t < c then (1:ℝ) else 0), ← Finset.sum_filter]
      have h : ((Finset.range m).filter fun t => t < c) = Finset.range c := by
        ext t; simp; omega
      simp [h,c]

private theorem sum_occupied {m n} (x : SlotSample m n) :
    (∑ i : Slots m n, bit occupied i x) = (m : ℝ) := by
  rw [Fintype.sum_prod_type]
  simp only [sum_block, ← Nat.cast_sum, total_occupancy]

/-- Pin all slots outside the active set S. Inconsistent pins have zero mass. -/
def pinnedMass {m n} (μ : (Fin m → Fin n) → ℝ) (S : Finset (Slots m n))
    (v : Slots m n → Bool) (x : SlotSample m n) : ℝ :=
  if ∀ i ∉ S, occupied x i = v i then μ x.1 else 0

theorem fixed_of_pos {m n} {μ : (Fin m → Fin n) → ℝ} {S v x}
    (h : 0 < pinnedMass μ S v x) : ∀ i ∉ S, occupied x i = v i := by
  by_contra hn
  simp only [pinnedMass, hn, ite_false, lt_self_iff_false] at h

theorem add_pin {m n} (μ : (Fin m → Fin n) → ℝ) (S : Finset (Slots m n)) (v i t)
    (hi : i ∈ S) :
    pin occupied (pinnedMass μ S v) i t = pinnedMass μ (S.erase i) (Function.update v i t) := by
  funext x
  have fixed : (∀ j ∉ S.erase i, occupied x j = Function.update v i t j) ↔
      occupied x i = t ∧ ∀ j ∉ S, occupied x j = v j := by
    constructor
    · intro h
      refine ⟨by simpa using h i (by simp), ?_⟩
      intro j hj
      have ne : j ≠ i := fun e => hj (e ▸ hi)
      simpa [Function.update_of_ne ne] using h j (by simp [hj])
    · rintro ⟨h,h'⟩ j hj
      by_cases he : j = i
      · simpa [he] using h
      · simpa [Function.update_of_ne he] using h' j (fun hj' => hj (Finset.mem_erase.mpr ⟨he,hj'⟩))
  unfold pin pinnedMass
  rw [if_congr fixed rfl rfl]
  split_ifs <;> simp_all

private theorem slot_rank {m n} (μ : (Fin m → Fin n) → ℝ) (S : Finset (Slots m n)) (v) :
    homogeneous occupied S (pinnedMass μ S v) := by
  refine ⟨m - ∑ i ∈ Sᶜ, (if v i then (1:ℝ) else 0), ?_⟩
  intro x hx
  have h : (∑ i ∈ Sᶜ, bit occupied i x) = ∑ i ∈ Sᶜ, (if v i then (1:ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [bit, fixed_of_pos hx i (Finset.mem_compl.mp hi)]
  have split := Finset.sum_add_sum_compl S (fun i => bit occupied i x)
  rw [h, sum_occupied] at split
  linarith

def PinnedSlotNC {m n} (μ : (Fin m → Fin n) → ℝ) : Prop :=
  ∀ (S : Finset (Slots m n)) v, ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    below (pin occupied (pinnedMass μ S v) i true)
      (pin occupied (pinnedMass μ S v) i false) (bit occupied j)

/-- The pinned slot laws of a law whose free slots are pairwise negatively
correlated under every pinning form a conditioning-closed homogeneous family. -/
theorem slot_family {m n} (μ : (Fin m → Fin n) → ℝ) (hn : ∀ a, 0 ≤ μ a)
    (K : PinnedSlotNC μ) :
    HomogeneousFamily occupied
      (fun S (law : SlotSample m n → ℝ) => ∃ v, law = pinnedMass μ S v) := {
  nonneg := by
    rintro S _ ⟨v,rfl⟩ x
    unfold pinnedMass
    split <;> simp [hn]
  fixedRank := by rintro S _ ⟨v,rfl⟩; exact slot_rank μ S v
  condition := by rintro S _ ⟨v,rfl⟩ i hi t; exact ⟨_, add_pin μ S v i t hi⟩
  pairwise := by rintro S _ ⟨v,rfl⟩; exact K S v }

/-- **Conditional negative association of the slot indicators.** After pinning
the slots outside `S` to arbitrary values `v`, tests which are increasing in
disjoint sets `I`, `J` of free slots have nonpositive covariance. -/
theorem slot_CNA_of_slot_NC {m n} (μ : (Fin m → Fin n) → ℝ) (hn : ∀ a, 0 ≤ μ a)
    (K : PinnedSlotNC μ) (S : Finset (Slots m n)) (v : Slots m n → Bool)
    (I J : Finset (Slots m n)) (hI : I ⊆ S) (hJ : J ⊆ S) (disj : Disjoint I J)
    (f g : SlotSample m n → ℝ)
    (hf : across occupied I (pinnedMass μ S v) (pinnedMass μ S v) f)
    (hg : across occupied J (pinnedMass μ S v) (pinnedMass μ S v) g) :
    negCov (pinnedMass μ S v) f g :=
  homogeneous_CNA (slot_family μ hn K) S _ ⟨v,rfl⟩ I J hI hJ disj f g hf hg

private theorem local_le' {n} {I : Finset (Fin n)} {f : Counts n → ℝ} (hf : localTest I f)
    {x y : Counts n} (h : ∀ j ∈ I, x j ≤ y j) : f x ≤ f y := by
  calc
    f x = f (fun j => min (x j) (y j)) := hf.2 _ _ fun j hj => (min_eq_left (h j hj)).symm
    _ ≤ f y := hf.1 (fun _ => min_le_right ..)

private theorem across_block {m n} {I : Finset (Fin n)} {f : Counts n → ℝ} (hf : localTest I f)
    (law : SlotSample m n → ℝ) : across occupied (I ×ˢ Finset.univ) law law
      (fun x => f (occupancy x.1)) := by
  intro x y _ _ h
  apply local_le' hf
  intro j hj
  have le : (occupancy x.1 j : ℝ) ≤ occupancy y.1 j := by
    rw [← sum_block x j, ← sum_block y j]
    apply Finset.sum_le_sum
    intro t _
    have ht := h (j,t) (Finset.mem_product.mpr ⟨hj,Finset.mem_univ _⟩)
    unfold bit
    generalize h₁ : occupied x (j,t) = a at ht ⊢
    generalize h₂ : occupied y (j,t) = b at ht ⊢
    cases a <;> cases b <;> simp_all
    exact Bool.noConfusion (Bool.eq_true_of_true_le ht)
  exact_mod_cast le

/-- The only probabilistic input needed for disjoint count tests is the pairwise
slot inequality after every possible positive-mass pinning. -/
theorem count_NA_of_slot_NC {m n} (μ : (Fin m → Fin n) → ℝ) (hn : ∀ a, 0 ≤ μ a)
    (K : PinnedSlotNC μ) (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCov μ (f ∘ occupancy) (g ∘ occupancy) := by
  let C := fun S (law : SlotSample m n → ℝ) => ∃ v, law = pinnedMass μ S v
  have H : HomogeneousFamily occupied C := slot_family μ hn K
  let law := fun (x : SlotSample m n) => μ x.1
  have full : C Finset.univ law := ⟨fun _ => false, by funext x; simp [law,pinnedMass]⟩
  have disj : Disjoint (I ×ˢ (Finset.univ : Finset (Fin m))) (J ×ˢ Finset.univ) :=
    Finset.disjoint_left.mpr fun _ hi hj =>
      Finset.disjoint_left.mp hIJ (Finset.mem_product.mp hi).1 (Finset.mem_product.mp hj).1
  have cov := homogeneous_CNA H _ _ full _ _ (Finset.subset_univ _) (Finset.subset_univ _)
    disj _ _ (across_block hf law) (across_block hg law)
  let c : ℝ := Fintype.card (Shuffles m n)
  have hc : 0 < c := by unfold c; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Shuffles m n))
  have liftSum (F : (Fin m → Fin n) → ℝ) :
      (∑ x : SlotSample m n, F x.1) = c * ∑ a, F a := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    simp [c, nsmul_eq_mul]
  unfold negCov at cov ⊢
  dsimp only [law, Function.comp_apply] at cov ⊢
  rw [liftSum μ, liftSum (fun a => μ a * (f (occupancy a) * g (occupancy a))),
    liftSum (fun a => μ a * f (occupancy a)), liftSum (fun a => μ a * g (occupancy a))] at cov
  apply (mul_le_mul_iff_right₀ (mul_pos hc hc)).mp
  linarith only [cov]

/-- Exact reduction to the frozen, unconditional interval-report target. -/
theorem interval_CNA_of_slot_NC
    (K : ∀ {m n} (p : Fin m → Fin n → ℝ), (∀ u j, 0 ≤ p u j) →
      ∀ w, (∀ j k, 0 ≤ w j k) → (∀ j, Ordered (w j)) → PinnedSlotNC (mass p w)) :
    MathlibProblems.CompetingUrns.IntervalReportsCNA.statement := by
  apply MathlibSolutions.CompetingUrns.IntervalReportsFromTiltedCounts.proof
  intro m n p hp w hw hc
  apply count_NA_of_slot_NC _ _ (K p hp w hw hc)
  exact fun a => mul_nonneg (Finset.prod_nonneg fun u _ => hp u _) (Finset.prod_nonneg fun j _ => hw j _)

end IntervalUrns
