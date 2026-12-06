module

public import research.IntervalUrns.SlotLift
public import research.IntervalUrns.CountMinors

@[expose] public section

namespace IntervalUrns

open FederMihail

def freeSlots {m n} (S : Finset (Slots m n)) (j : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun t => (j,t) ∈ S

def fixedBits {m n} (S : Finset (Slots m n)) (v : Slots m n → Bool) (j : Fin n) (b : Bool) :=
  (Finset.univ.filter fun t => (j,t) ∉ S ∧ v (j,t) = b).card

private def swapAt {m n} (j : Fin n) (s t : Fin m) : Equiv.Perm (Shuffles m n) where
  toFun π := Function.update π j ((Equiv.swap s t).trans (π j))
  invFun π := Function.update π j ((Equiv.swap s t).trans (π j))
  left_inv π := by funext z; ext k; by_cases h : z = j <;> simp [h, Function.update_of_ne]
  right_inv π := by funext z; ext k; by_cases h : z = j <;> simp [h, Function.update_of_ne]

private theorem swap_occupied {m n} (a : Fin m → Fin n) (π : Shuffles m n) (j : Fin n)
    (s t : Fin m) (i : Slots m n) :
    occupied (a,swapAt j s t π) i =
      occupied (a,π) (if i.1 = j then (j, Equiv.swap s t i.2) else i) := by
  rcases i with ⟨z,k⟩
  by_cases h : z = j <;> simp [occupied, swapAt, h, Function.update_of_ne]

private theorem swap_preserves {m n} (μ : (Fin m → Fin n) → ℝ) (a : Fin m → Fin n)
    (π : Shuffles m n) (S : Finset (Slots m n)) (v) (j : Fin n) (s t : Fin m)
    (hs : (j,s) ∈ S) (ht : (j,t) ∈ S) :
    pinnedMass μ S v (a,swapAt j s t π) = pinnedMass μ S v (a,π) := by
  have E (i : Slots m n) (hi : i ∉ S) : occupied (a,swapAt j s t π) i = occupied (a,π) i := by
    rw [swap_occupied]
    rcases i with ⟨z,k⟩
    by_cases h : z = j
    · subst z
      have n₁ : k ≠ s := fun e => hi (e ▸ hs)
      have n₂ : k ≠ t := fun e => hi (e ▸ ht)
      simp [Equiv.swap_apply_of_ne_of_ne n₁ n₂]
    · simp [h]
  unfold pinnedMass
  congr 1
  apply propext
  exact forall_congr' fun i => forall_congr' fun hi => by rw [E i hi]

/-- Summing over the independent slot permutations at a fixed assignment. -/
def collapse {m n} (w : SlotSample m n → ℝ) (a : Fin m → Fin n) : ℝ := ∑ π, w (a,π)

private theorem free_exchangeable {m n} (μ : (Fin m → Fin n) → ℝ) (a : Fin m → Fin n)
    (S : Finset (Slots m n)) (v) (j : Fin n) (s t : Fin m) (hs : (j,s) ∈ S) (ht : (j,t) ∈ S)
    (b : Bool) : collapse (pin occupied (pinnedMass μ S v) (j,s) b) a =
      collapse (pin occupied (pinnedMass μ S v) (j,t) b) a := by
  unfold collapse
  rw [← Equiv.sum_comp (swapAt j s t) (fun π => pin occupied (pinnedMass μ S v) (j,s) b (a,π))]
  apply Finset.sum_congr rfl
  intro π _
  simp only [pin, swap_preserves μ a π S v j s t hs ht, swap_occupied,
    ite_true, Equiv.swap_apply_left]

def available {m n} (S : Finset (Slots m n)) (v : Slots m n → Bool)
    (j : Fin n) (b : Bool) (s : ℕ) : ℕ :=
  (if b then s else m-s) - fixedBits S v j b

private theorem fixed_count {m n} (x : SlotSample m n) (S : Finset (Slots m n)) (v)
    (valid : ∀ i ∉ S, occupied x i = v i) (j : Fin n) (b : Bool) :
    ((freeSlots S j).filter fun t => occupied x (j,t) = b).card =
      available S v j b (occupancy x.1 j) := by
  have yes : (Finset.univ.filter fun t => occupied x (j,t) = true).card = occupancy x.1 j := by
    have H := sum_block x j
    simp only [bit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at H
    exact_mod_cast H
  have allBits : (Finset.univ.filter fun t => occupied x (j,t) = b).card =
      (if b then occupancy x.1 j else m - occupancy x.1 j) := by
    cases b
    · have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun t => occupied x (j,t) = true)
      simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin, yes] at h
      simp only [Bool.false_eq_true, ite_false]
      omega
    · exact yes
  let T := Finset.univ.filter fun t => occupied x (j,t) = b
  have h := Finset.card_filter_add_card_filter_not (s := T) (p := fun t => (j,t) ∈ S)
  have he : T.filter (fun t => (j,t) ∈ S) = (freeSlots S j).filter fun t => occupied x (j,t) = b := by
    ext; simp [T, freeSlots, and_comm]
  have he' : T.filter (fun t => (j,t) ∉ S) = Finset.univ.filter fun t => (j,t) ∉ S ∧ v (j,t) = b := by
    ext t
    by_cases h : (j,t) ∈ S <;> simp [h,T,valid]
  rw [he, he'] at h
  change _ + fixedBits S v j b = _ at h
  change _ + _ = (Finset.univ.filter fun t => occupied x (j,t) = b).card at h
  rw [allBits] at h
  unfold available
  omega

/-- Revealing one further slot multiplies each assignment's marginal mass by
the fraction of that urn’s free slots still bearing the revealed bit. -/
theorem collapse_pin {m n} (μ : (Fin m → Fin n) → ℝ) (a : Fin m → Fin n)
    (S : Finset (Slots m n)) (v) (j : Fin n) (s : Fin m) (hs : (j,s) ∈ S) (b : Bool) :
    ((freeSlots S j).card : ℝ) * collapse (pin occupied (pinnedMass μ S v) (j,s) b) a =
    (available S v j b (occupancy a j) : ℝ) * collapse (pinnedMass μ S v) a := by
  let T := freeSlots S j
  calc
    _ = ∑ t ∈ T, collapse (pin occupied (pinnedMass μ S v) (j,s) b) a := by simp [T, nsmul_eq_mul]
    _ = ∑ t ∈ T, collapse (pin occupied (pinnedMass μ S v) (j,t) b) a :=
      Finset.sum_congr rfl fun t ht => free_exchangeable μ a S v j s t hs (Finset.mem_filter.mp ht).2 b
    _ = _ := by
      unfold collapse
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro π _
      by_cases good : ∀ i ∉ S, occupied (a,π) i = v i
      · have count := fixed_count (a,π) S v good j b
        rw [← count, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
        rfl
      · have hz : pinnedMass μ S v (a,π) = 0 := by simp only [pinnedMass,good,ite_false]
        simp [pin,hz]

private theorem ordered_up (d : ℕ) : Ordered (fun k => ((k-d : ℕ) : ℝ)) := by
  intro i j hij
  dsimp only
  by_cases h : d ≤ i
  · have hi : i+1-d = i-d+1 := by omega
    have hj : j+1-d = j-d+1 := by omega
    have hle : i-d ≤ j-d := by omega
    exact_mod_cast (show (i-d)*(j+1-d) ≤ (i+1-d)*(j-d) by
      rw [hi, hj, Nat.mul_add, Nat.add_mul]; simp; omega)
  · simp [Nat.sub_eq_zero_of_le (by omega : i ≤ d)]
    positivity

private theorem ordered_down (d : ℕ) : Ordered (fun k => ((d-k : ℕ) : ℝ)) := by
  intro i j hij
  dsimp only
  by_cases h : j+1 < d
  · have hi : d-i = (d-(i+1))+1 := by omega
    have hj : d-j = (d-(j+1))+1 := by omega
    have hle : d-(j+1) ≤ d-(i+1) := by omega
    exact_mod_cast (show (d-i)*(d-(j+1)) ≤ (d-(i+1))*(d-j) by
      rw [hi, hj, Nat.mul_add, Nat.add_mul]; simp; omega)
  · simp [Nat.sub_eq_zero_of_le (by omega : d ≤ j+1)]
    positivity

private theorem available_ordered {m n} (S : Finset (Slots m n)) (v) (j : Fin n) (b : Bool) :
    Ordered (fun k => (available S v j b k : ℝ)) := by
  cases b
  · simpa only [available, Bool.false_eq_true, ite_false, Nat.sub_right_comm] using
      ordered_down (m - fixedBits S v j false)
  · exact ordered_up _

private theorem ordered_product {w q : ℕ → ℝ} (hw : Ordered w) (hq : Ordered q)
    (nw : ∀ k, 0 ≤ w k) (nq : ∀ k, 0 ≤ q k) : Ordered (fun k => w k*q k) := by
  intro i j hij
  calc
    _ = (w i*w (j+1))*(q i*q (j+1)) := by ring
    _ ≤ (w (i+1)*w j)*(q (i+1)*q j) :=
      mul_le_mul (hw i j hij) (hq i j hij) (mul_nonneg (nq _) (nq _)) (mul_nonneg (nw _) (nw _))
    _ = _ := by ring

/-- After any prescribed pattern of slot revelations, the assignment marginal is
a positive common multiple of another count-tilted competing-urn law. This
includes impossible patterns, where the resulting tilted law vanishes. -/
theorem pinned_assignment_law {m n} (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ)
    (nw : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j)) (S : Finset (Slots m n)) (v) :
    ∃ (c : ℝ) (q : Fin n → ℕ → ℝ), 0 < c ∧ (∀ j k, 0 ≤ q j k) ∧ (∀ j, Ordered (q j)) ∧
      ∀ a, collapse (pinnedMass (mass p w) S v) a = c * mass p q a := by
  classical
  obtain ⟨P,rfl⟩ : ∃ P : Finset (Slots m n), S = Pᶜ := ⟨Sᶜ, (compl_compl _).symm⟩
  induction P using Finset.induction_on
  next =>
    rw [Finset.compl_empty]
    refine ⟨Fintype.card (Shuffles m n), w, by exact_mod_cast Fintype.card_pos, nw, hw, ?_⟩
    intro a
    simp [collapse,pinnedMass,nsmul_eq_mul]
  next i P hi ih =>
    rw [Finset.compl_insert]
    let S := Pᶜ
    have hi : i ∈ S := Finset.mem_compl.mpr hi
    obtain ⟨c,q,hc,nq,hq,H⟩ := ih
    rcases i with ⟨j,t⟩
    let N : ℝ := (freeSlots S j).card
    have hN : 0 < N := by
      have h : 0 < (freeSlots S j).card := Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
      dsimp only [N]
      exact_mod_cast h
    let d (z : Fin n) (k : ℕ) : ℝ := if z=j then available S v j (v (j,t)) k else 1
    have nd z k : 0 ≤ d z k := by unfold d; split <;> positivity
    have hd z : Ordered (d z) := by
      by_cases hh : z=j
      · simpa [d, hh] using available_ordered S v j (v (j,t))
      · simp [d, hh, Ordered]
    refine ⟨c/N, fun z k => q z k * d z k, div_pos hc hN, fun z k => mul_nonneg (nq z k) (nd z k),
      fun z => ordered_product (hq z) (hd z) (nq z) (nd z), ?_⟩
    intro a
    have h := collapse_pin (mass p w) a S v j t hi (v (j,t))
    rw [add_pin _ _ _ _ _ hi, Function.update_eq_self, H] at h
    change N * _ = _ at h
    have eqmass : mass p (fun z k => q z k * d z k) a =
        mass p q a * (available S v j (v (j,t)) (occupancy a j) : ℝ) := by
      simp only [mass,Finset.prod_mul_distrib,mul_assoc]
      congr 2
      simp [d]
    rw [eqmass]
    rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hN), mul_comm _ N, h]
    ring

end IntervalUrns
