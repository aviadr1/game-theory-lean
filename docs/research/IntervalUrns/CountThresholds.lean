module

public import Mathlib.Algebra.BigOperators.Pi
public import research.IntervalUrns.HomogeneousAssociation
public import research.IntervalUrns.TwoFreeCounts
public import research.IntervalUrns.CountMinors

@[expose] public section

namespace IntervalUrns

open FederMihail

abbrev CountBit (m n : ℕ) := Fin n × Fin m

def reaches {m n} (a : Fin m → Fin n) (i : CountBit m n) :=
  decide (i.2.val < occupancy a i.1)

private theorem occ_le {m n} (a : Fin m → Fin n) (j : Fin n) : occupancy a j ≤ m := by
  simpa [occupancy] using Finset.card_filter_le Finset.univ (fun u => a u = j)

private def level {m n} (a : Fin m → Fin n) (j : Fin n) : Fin (m+1) :=
  ⟨occupancy a j, Nat.lt_succ_of_le (occ_le a j)⟩

private def slice {m n} (w : (Fin m → Fin n) → ℝ) (u : Fin n) (k : Fin (m+1))
    (a : Fin m → Fin n) := if level a u = k then w a else 0

private theorem threshold_sum {m n} (a : Fin m → Fin n) (j : Fin n) :
    (∑ t, bit reaches (j,t) a) = (occupancy a j : ℝ) := by
  simp only [bit, reaches, decide_eq_true_eq]
  rw [Fin.sum_univ_eq_sum_range (fun t => if t < occupancy a j then (1:ℝ) else 0),
    ← Finset.sum_filter]
  have h : ((Finset.range m).filter fun t => t < occupancy a j) = Finset.range (occupancy a j) := by
    ext t; simp; have := occ_le a j; omega
  simp [h]

private theorem pin_rank {Ω ι} [Fintype Ω] [DecidableEq ι] {X : Ω → ι → Bool} {S w}
    (h : homogeneous X S w) (i : ι) (hi : i ∈ S) (b : Bool) :
    homogeneous X (S.erase i) (pin X w i b) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r - (if b then 1 else 0), ?_⟩
  intro x hx
  obtain ⟨hb,hw⟩ := pin_pos hx
  have H := Finset.sum_erase_add (s := S) (fun j => bit X j x) hi
  rw [hr x hw] at H
  simpa only [bit,hb] using eq_sub_of_add_eq H

private def others {m n} (u : Fin n) : Finset (CountBit m n) := Finset.univ.filter (fun j => j.1 ≠ u)

private theorem other_rank {m n} (w : (Fin m → Fin n) → ℝ) (u : Fin n) (k : Fin (m+1)) :
    homogeneous reaches (others u) (slice w u k) := by
  refine ⟨(m:ℝ) - k.val, ?_⟩
  intro a ha
  have hk : level a u = k := by by_contra e; simp [slice,e] at ha
  have H : ∑ j : CountBit m n, bit reaches j a = (m:ℝ) := by
    rw [Fintype.sum_prod_type]; simp only [threshold_sum, ← Nat.cast_sum, total_occupancy]
  have h := Finset.sum_add_sum_compl (others u : Finset (CountBit m n)) (fun j => bit reaches j a)
  have he : (others u : Finset (CountBit m n))ᶜ = {u} ×ˢ Finset.univ := by ext ⟨z,t⟩; simp [others,eq_comm]
  rw [he,Finset.sum_product] at h
  simp only [Finset.sum_singleton,threshold_sum,H] at h
  have hc : occupancy a u = k.val := congrArg Fin.val hk
  rw [hc] at h
  exact eq_sub_of_add_eq h

/-- Two exact counts at one urn can be compared on *every* increasing test
outside it, provided their binary tail comparisons persist after further
threshold conditioning. The upper slice has fixed remaining total count. -/
private theorem exact_compare {m n} (C : ((Fin m → Fin n) → ℝ) → Prop)
    (nn : ∀ w, C w → ∀ x, 0 ≤ w x)
    (closed : ∀ w, C w → ∀ i b, C (pin reaches w i b))
    (pair : ∀ w, C w → ∀ u (k l : Fin (m+1)), l ≤ k → ∀ j : CountBit m n, j.1 ≠ u →
      below (slice w u k) (slice w u l) (bit reaches j))
    (w) (hw : C w) (u : Fin n) (k l : Fin (m+1)) (hkl : l ≤ k) (f)
    (mono : across reaches (others u) (slice w u k) (slice w u l) f) :
    below (slice w u k) (slice w u l) f := by
  let D := fun (T : Finset (CountBit m n)) a b => T ⊆ others u ∧ homogeneous reaches T a ∧
    ∃ q, C q ∧ a = slice q u k ∧ b = slice q u l
  have sn q (hq : C q) t a : 0 ≤ slice q u t a := by unfold slice; split <;> simp [nn _ hq]
  have comm (q : (Fin m → Fin n) → ℝ) t i b : pin reaches (slice q u t) i b = slice (pin reaches q i b) u t := by
    funext a; by_cases h : reaches a i = b <;> by_cases e : level a u = t <;> simp [pin,slice,h,e]
  apply compare_family reaches D _ _ _ _ (others u) _ _ f
    ⟨Finset.Subset.rfl,other_rank w u k,w,hw,rfl,rfl⟩ mono
  · rintro T _ _ ⟨_,_,q,hq,rfl,rfl⟩; exact ⟨sn q hq k,sn q hq l⟩
  · exact fun _ _ _ h => h.2.1
  · rintro T _ _ ⟨ht,_,q,hq,rfl,rfl⟩ i hi
    exact pair q hq u k l hkl i (Finset.mem_filter.mp (ht hi)).2
  · rintro T _ _ ⟨ht,hr,q,hq,rfl,rfl⟩ i hi b
    exact ⟨(Finset.erase_subset ..).trans ht, pin_rank hr i hi b, _, closed q hq i b, comm .., comm ..⟩

private def side {m} (t : Fin m) (b : Bool) : Finset (Fin (m+1)) :=
  Finset.univ.filter fun k => decide (t.val < k.val) = b

private theorem pin_decomp {m n} (w : (Fin m → Fin n) → ℝ) (i : CountBit m n) (b : Bool) :
    pin reaches w i b = ∑ k ∈ side i.2 b, slice w i.1 k := by
  funext a
  rw [Finset.sum_apply]
  unfold slice
  rw [Finset.sum_ite_eq (side i.2 b) (level a i.1) (fun _ => w a)]
  simp [side,level,pin,reaches]
  rfl


private theorem sums_total {Ω α} [Fintype Ω] (A : Finset α) (W : α → Ω → ℝ) :
    total (∑ k ∈ A, W k) = ∑ k ∈ A, total (W k) := by
  unfold total; simp only [Finset.sum_apply]; rw [Finset.sum_comm]

private theorem sums_moment {Ω α} [Fintype Ω] (A : Finset α) (W : α → Ω → ℝ) (f) :
    moment (∑ k ∈ A, W k) f = ∑ k ∈ A, moment (W k) f := by
  unfold moment; simp only [Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]

private theorem below_mixtures {Ω α β} [Fintype Ω] (A : Finset α) (B : Finset β)
    (U : α → Ω → ℝ) (V : β → Ω → ℝ) (f)
    (h : ∀ i ∈ A, ∀ j ∈ B, below (U i) (V j) f) :
    below (∑ i ∈ A, U i) (∑ j ∈ B, V j) f := by
  simp only [below, sums_total, sums_moment, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := B)]
  exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => h i hi j hj

private theorem slice_pos {m n} {q : (Fin m → Fin n) → ℝ} {a u t}
    (h : 0 < slice q u t a) : 0 < q a := by
  unfold slice at h; split at h <;> simp_all

private theorem side_le {m} {t : Fin m} {k l} (hk : k ∈ side t true) (hl : l ∈ side t false) :
    l ≤ k := by
  simp [side] at hk hl
  change l.val ≤ k.val
  omega

private theorem full_rank {m n} (w : (Fin m → Fin n) → ℝ) :
    homogeneous reaches Finset.univ w := by
  refine ⟨m,fun a _ => ?_⟩
  rw [Fintype.sum_prod_type]; simp only [threshold_sum, ← Nat.cast_sum, total_occupancy]

/-- Pinning one threshold bit of an urn: the law pinned to `B_u > t` is below the
law pinned to `B_u ≤ t` on every test which is increasing in threshold bits of
other urns. Both pinned laws are mixtures of exact slices of urn `u`. -/
private theorem pinned_compare {m n} (C : ((Fin m → Fin n) → ℝ) → Prop)
    (nn : ∀ w, C w → ∀ x, 0 ≤ w x)
    (closed : ∀ w, C w → ∀ i b, C (pin reaches w i b))
    (pair : ∀ w, C w → ∀ u (k l : Fin (m+1)), l ≤ k → ∀ j : CountBit m n, j.1 ≠ u →
      below (slice w u k) (slice w u l) (bit reaches j))
    (q) (hq : C q) (i : CountBit m n) (L : Finset (CountBit m n))
    (outside : ∀ j ∈ L, i.1 ≠ j.1) (F) (hF : across reaches L q q F) :
    below (pin reaches q i true) (pin reaches q i false) F := by
  rw [pin_decomp, pin_decomp]
  apply below_mixtures
  intro k hk l hl
  apply exact_compare C nn closed pair q hq i.1 k l (side_le hk hl)
  intro x y hx hy le
  exact hF x y (slice_pos hx) (slice_pos hy) fun j hj =>
    le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(outside j hj).symm⟩)

/-- Fixed total occupancy lifts pairwise exact-level/tail comparisons under
threshold restrictions to negative association for disjoint sets of urns. -/
private theorem count_association {m n} (C : ((Fin m → Fin n) → ℝ) → Prop)
    (nn : ∀ w, C w → ∀ x, 0 ≤ w x)
    (closed : ∀ w, C w → ∀ i b, C (pin reaches w i b))
    (pair : ∀ w, C w → ∀ u (k l : Fin (m+1)), l ≤ k → ∀ j : CountBit m n, j.1 ≠ u →
      below (slice w u k) (slice w u l) (bit reaches j))
    (w) (hw : C w) (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCov w (f ∘ occupancy) (g ∘ occupancy) := by
  let D := fun (S : Finset (CountBit m n)) q => C q ∧ homogeneous reaches S q
  have liftTest (L : Finset (Fin n)) (F : Counts n → ℝ) (hF : localTest L F) :
      across reaches (L ×ˢ Finset.univ) w w (F ∘ occupancy) := by
    intro x y _ _ h
    have le (z) (hz : z ∈ L) : occupancy x z ≤ occupancy y z := by
      by_contra! hlt
      let t : Fin m := ⟨occupancy y z,lt_of_lt_of_le hlt (occ_le x z)⟩
      have hh := h (z,t) (Finset.mem_product.mpr ⟨hz,Finset.mem_univ _⟩)
      simp only [reaches,t,hlt,decide_true,lt_self_iff_false,decide_false] at hh
      exact Bool.noConfusion (Bool.eq_true_of_true_le hh)
    calc
      _ = F (fun z => min (occupancy x z) (occupancy y z)) :=
        hF.2 _ _ fun z hz => (min_eq_left (le z hz)).symm
      _ ≤ _ := hF.1 (fun _ => min_le_right ..)
  apply grouped_association Prod.fst D (fun _ q h => nn q h.1) (fun _ _ h => h.2)
    (fun _ q h i hi b => ⟨closed q h.1 i b,pin_rank h.2 i hi b⟩) _ _ _ ⟨hw,full_rank w⟩ _ _
    (Finset.subset_univ _) (Finset.subset_univ _) _ _ _ (liftTest I f hf) (liftTest J g hg)
  · intro S q hq i _ L _ outside F hF
    exact pinned_compare C nn closed pair q hq.1 i L outside F hF
  · intro i hi j hj e
    exact Finset.disjoint_left.mp hIJ (Finset.mem_product.mp hi).1 (e ▸ (Finset.mem_product.mp hj).1)

private theorem total_slice {m n} (w : (Fin m → Fin n) → ℝ) (u : Fin n) (k : Fin (m+1)) :
    total (slice w u k) = ∑ a, if occupancy a u = k.val then w a else 0 := by
  apply Finset.sum_congr rfl
  intro a _
  by_cases hk : occupancy a u = k.val <;> simp [slice,level,Fin.ext_iff,hk]

private theorem moment_slice {m n} (w : (Fin m → Fin n) → ℝ) (u : Fin n) (k : Fin (m+1))
    (F : (Fin m → Fin n) → ℝ) :
    moment (slice w u k) F = ∑ a, if occupancy a u = k.val then w a * F a else 0 := by
  apply Finset.sum_congr rfl
  intro a _
  by_cases hk : occupancy a u = k.val <;> simp [slice,level,Fin.ext_iff,hk]

private theorem total_slice_slice_cell {m n} (w : (Fin m → Fin n) → ℝ)
    (u v : Fin n) (k l : Fin (m+1)) :
    total (slice (slice w u k) v l) =
      ∑ a, if occupancy a u = k.val ∧ occupancy a v = l.val then w a else 0 := by
  apply Finset.sum_congr rfl
  intro a _
  by_cases hk : occupancy a u = k.val <;> by_cases hl : occupancy a v = l.val <;>
    simp [slice,level,Fin.ext_iff,hk,hl]

/-- The two-urn inequality for one law gives the comparison of two exact slices
on every threshold bit of another urn. -/
private theorem pair_of_cells {m n} (w : (Fin m → Fin n) → ℝ)
    (cells : ∀ u v : Fin n, u ≠ v → ∀ i₁ i₂ j₁ j₂ : ℕ, i₁ ≤ i₂ → j₁ ≤ j₂ →
      (∑ a, if occupancy a u = i₁ ∧ occupancy a v = j₁ then w a else 0) *
        (∑ a, if occupancy a u = i₂ ∧ occupancy a v = j₂ then w a else 0) ≤
      (∑ a, if occupancy a u = i₁ ∧ occupancy a v = j₂ then w a else 0) *
        (∑ a, if occupancy a u = i₂ ∧ occupancy a v = j₁ then w a else 0))
    (u : Fin n) (k l : Fin (m+1)) (hkl : l ≤ k) (j : CountBit m n) (hju : j.1 ≠ u) :
    below (slice w u k) (slice w u l) (bit reaches j) := by
  let W := fun r => slice w u r
  let M := fun (r z : Fin (m+1)) =>
    ∑ a, if occupancy a u = r.val ∧ occupancy a j.1 = z.val then w a else 0
  have E r b : total (pin reaches (W r) j b) = ∑ z ∈ side j.2 b, M r z := by
    rw [pin_decomp,sums_total]; exact Finset.sum_congr rfl fun z _ => total_slice_slice_cell ..
  change total (W l) * moment (W k) (bit reaches j) ≤ total (W k) * moment (W l) (bit reaches j)
  simp only [bit_total]
  rw [split_total reaches (W l) j,split_total reaches (W k) j]
  have H : (∑ z ∈ side j.2 false, M l z) * (∑ z ∈ side j.2 true, M k z) ≤
      (∑ z ∈ side j.2 true, M l z) * (∑ z ∈ side j.2 false, M k z) := by
    simp only [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm (s := side j.2 true)]
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    have h := cells u j.1 hju.symm l.val k.val x.val y.val hkl (side_le hy hx)
    simpa only [M,mul_comm] using h
  simp only [E]
  linarith

/-- **From two urns to all urns, slice form.** Let `C` be a class of nonnegative
laws on assignments which is closed under threshold restrictions and whose
two-urn tables satisfy the reverse `2 × 2` inequalities. Then for every law in
`C`, every urn `u` and every increasing test `f` of the other urns, the
conditional mean of `f` given `B_u = k` is nonincreasing in `k`, in
cross-multiplied form. No assumption is made on the masses of the slices. -/
theorem exact_count_compare_of_cells {m n} (C : ((Fin m → Fin n) → ℝ) → Prop)
    (nn : ∀ w, C w → ∀ a, 0 ≤ w a)
    (closed : ∀ w, C w → ∀ i : CountBit m n, ∀ b : Bool, C (pin reaches w i b))
    (cells : ∀ w, C w → ∀ u v : Fin n, u ≠ v → ∀ i₁ i₂ j₁ j₂ : ℕ, i₁ ≤ i₂ → j₁ ≤ j₂ →
      (∑ a, if occupancy a u = i₁ ∧ occupancy a v = j₁ then w a else 0) *
        (∑ a, if occupancy a u = i₂ ∧ occupancy a v = j₂ then w a else 0) ≤
      (∑ a, if occupancy a u = i₁ ∧ occupancy a v = j₂ then w a else 0) *
        (∑ a, if occupancy a u = i₂ ∧ occupancy a v = j₁ then w a else 0))
    (w : (Fin m → Fin n) → ℝ) (hw : C w) (u : Fin n) (I : Finset (Fin n)) (hu : u ∉ I)
    (f : Counts n → ℝ) (hf : localTest I f) {l k : ℕ} (hlk : l ≤ k) :
    (∑ a, if occupancy a u = l then w a else 0) *
        (∑ a, if occupancy a u = k then w a * f (occupancy a) else 0) ≤
      (∑ a, if occupancy a u = k then w a else 0) *
        (∑ a, if occupancy a u = l then w a * f (occupancy a) else 0) := by
  by_cases hk : k ≤ m
  · let k' : Fin (m+1) := ⟨k, Nat.lt_succ_of_le hk⟩
    let l' : Fin (m+1) := ⟨l, Nat.lt_succ_of_le (hlk.trans hk)⟩
    have mono : across reaches (others u) (slice w u k') (slice w u l') (f ∘ occupancy) := by
      intro x y _ _ h
      have le (z) (hz : z ∈ I) : occupancy x z ≤ occupancy y z := by
        by_contra! hlt
        let t : Fin m := ⟨occupancy y z,lt_of_lt_of_le hlt (occ_le x z)⟩
        have hzu : z ≠ u := fun e => hu (e ▸ hz)
        have hh := h (z,t) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hzu⟩)
        simp only [reaches,t,hlt,decide_true,lt_self_iff_false,decide_false] at hh
        exact Bool.noConfusion (Bool.eq_true_of_true_le hh)
      calc
        _ = f (fun z => min (occupancy x z) (occupancy y z)) :=
          hf.2 _ _ fun z hz => (min_eq_left (le z hz)).symm
        _ ≤ _ := hf.1 (fun _ => min_le_right ..)
    have H := exact_compare C nn closed (fun q hq => pair_of_cells q (cells q hq)) w hw u k' l'
      hlk (f ∘ occupancy) mono
    unfold below at H
    rw [total_slice,total_slice,moment_slice,moment_slice] at H
    exact H
  · have zero (F : (Fin m → Fin n) → ℝ) :
        (∑ a, if occupancy a u = k then F a else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => by
        have h : occupancy a u ≠ k := fun e => hk (e ▸ occ_le a u)
        simp [h]
    rw [zero, zero]
    simp

/-- **Comparison of two slices, for functions of the threshold bits.** Let `C` be
a class of nonnegative laws on assignments which is closed under threshold
restrictions and whose two-urn tables satisfy the reverse `2 × 2` inequalities.
Let `w` be in `C`, let `u` be an urn and `l ≤ k`, and let `F` be a function of
assignments which is increasing from the slice `B_u = k` to the slice `B_u = l`
in the threshold bits of the other urns: `F x ≤ F y` whenever `w x > 0`,
`B_u(x) = k`, `w y > 0`, `B_u(y) = l` and every threshold bit of another urn set
by `x` is set by `y`. Then `w(B_u = l) * w[F; B_u = k] ≤ w(B_u = k) * w[F; B_u = l]`. -/
theorem exact_bits_compare_of_cells {m n} (C : ((Fin m → Fin n) → ℝ) → Prop)
    (nn : ∀ w, C w → ∀ a, 0 ≤ w a)
    (closed : ∀ w, C w → ∀ i : CountBit m n, ∀ b : Bool, C (pin reaches w i b))
    (cells : ∀ w, C w → ∀ u v : Fin n, u ≠ v → ∀ i₁ i₂ j₁ j₂ : ℕ, i₁ ≤ i₂ → j₁ ≤ j₂ →
      (∑ a, if occupancy a u = i₁ ∧ occupancy a v = j₁ then w a else 0) *
        (∑ a, if occupancy a u = i₂ ∧ occupancy a v = j₂ then w a else 0) ≤
      (∑ a, if occupancy a u = i₁ ∧ occupancy a v = j₂ then w a else 0) *
        (∑ a, if occupancy a u = i₂ ∧ occupancy a v = j₁ then w a else 0))
    (w : (Fin m → Fin n) → ℝ) (hw : C w) (u : Fin n) {l k : ℕ} (hlk : l ≤ k)
    (F : (Fin m → Fin n) → ℝ)
    (mono : ∀ x y, 0 < w x → occupancy x u = k → 0 < w y → occupancy y u = l →
      (∀ j : CountBit m n, j.1 ≠ u → reaches x j ≤ reaches y j) → F x ≤ F y) :
    (∑ a, if occupancy a u = l then w a else 0) *
        (∑ a, if occupancy a u = k then w a * F a else 0) ≤
      (∑ a, if occupancy a u = k then w a else 0) *
        (∑ a, if occupancy a u = l then w a * F a else 0) := by
  by_cases hk : k ≤ m
  · let k' : Fin (m+1) := ⟨k, Nat.lt_succ_of_le hk⟩
    let l' : Fin (m+1) := ⟨l, Nat.lt_succ_of_le (hlk.trans hk)⟩
    have level_of {q : (Fin m → Fin n) → ℝ} {a : Fin m → Fin n} {t : Fin (m+1)}
        (h : 0 < slice q u t a) : occupancy a u = t.val := by
      unfold slice at h
      split at h
      · next e => exact congrArg Fin.val e
      · exact absurd h (lt_irrefl _)
    have mono' : across reaches (others u) (slice w u k') (slice w u l') F := by
      intro x y hx hy h
      exact mono x y (slice_pos hx) (level_of hx) (slice_pos hy) (level_of hy)
        fun j hj => h j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    have H := exact_compare C nn closed (fun q hq => pair_of_cells q (cells q hq)) w hw u k' l'
      hlk F mono'
    unfold below at H
    rw [total_slice,total_slice,moment_slice,moment_slice] at H
    exact H
  · have zero (G : (Fin m → Fin n) → ℝ) :
        (∑ a, if occupancy a u = k then G a else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => by
        have h : occupancy a u ≠ k := fun e => hk (e ▸ occ_le a u)
        simp [h]
    rw [zero, zero]
    simp

/-- **Pinning a threshold bit of another urn.** Let `C` be a class of nonnegative
laws on assignments which is closed under threshold restrictions and whose
two-urn tables satisfy the reverse `2 × 2` inequalities. Let `w` be in `C`, let
`i = (u, t)` be a threshold bit of urn `u`, and let `F` be increasing in a set `L`
of threshold bits of other urns. Then the mean of `F` under `w` restricted to
`B_u > t` is at most its mean under `w` restricted to `B_u ≤ t`, in
cross-multiplied form: `w(B_u ≤ t) * w[F; B_u > t] ≤ w(B_u > t) * w[F; B_u ≤ t]`. -/
theorem pinned_bit_compare_of_cells {m n} (C : ((Fin m → Fin n) → ℝ) → Prop)
    (nn : ∀ w, C w → ∀ a, 0 ≤ w a)
    (closed : ∀ w, C w → ∀ i : CountBit m n, ∀ b : Bool, C (pin reaches w i b))
    (cells : ∀ w, C w → ∀ u v : Fin n, u ≠ v → ∀ i₁ i₂ j₁ j₂ : ℕ, i₁ ≤ i₂ → j₁ ≤ j₂ →
      (∑ a, if occupancy a u = i₁ ∧ occupancy a v = j₁ then w a else 0) *
        (∑ a, if occupancy a u = i₂ ∧ occupancy a v = j₂ then w a else 0) ≤
      (∑ a, if occupancy a u = i₁ ∧ occupancy a v = j₂ then w a else 0) *
        (∑ a, if occupancy a u = i₂ ∧ occupancy a v = j₁ then w a else 0))
    (w : (Fin m → Fin n) → ℝ) (hw : C w) (i : CountBit m n) (L : Finset (CountBit m n))
    (hL : ∀ j ∈ L, j.1 ≠ i.1) (F : (Fin m → Fin n) → ℝ) (hF : across reaches L w w F) :
    below (pin reaches w i true) (pin reaches w i false) F :=
  pinned_compare C nn closed (fun q hq => pair_of_cells q (cells q hq)) w hw i L
    (fun j hj => (hL j hj).symm) F hF

private theorem total_slice_slice {m n} (p : Fin m → Fin n → ℝ) (q : Fin n → ℕ → ℝ)
    (u v : Fin n) (k l : Fin (m+1)) :
    total (slice (slice (mass p q) u k) v l) = cellMass p q u v k l := by
  apply Finset.sum_congr rfl
  intro a _
  by_cases hk : occupancy a u = k.val <;> by_cases hl : occupancy a v = l.val <;>
    simp [slice,level,Fin.ext_iff,cell,hk,hl]

private theorem pair_of_minors (K : OrientationBoundInequality) {m n}
    (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j) (q : Fin n → ℕ → ℝ)
    (hn : ∀ j k, 0 ≤ q j k) (hc : ∀ j, Ordered (q j)) (u : Fin n) (k l : Fin (m+1))
    (hkl : l ≤ k) (j : CountBit m n) (hju : j.1 ≠ u) :
    below (slice (mass p q) u k) (slice (mass p q) u l) (bit reaches j) := by
  let W := fun r => slice (mass p q) u r
  let M := fun (r z : Fin (m+1)) => cellMass p q u j.1 r z
  have E r b : total (pin reaches (W r) j b) = ∑ z ∈ side j.2 b, M r z := by
    rw [pin_decomp,sums_total]; exact Finset.sum_congr rfl fun z _ => total_slice_slice ..
  change total (W l) * moment (W k) (bit reaches j) ≤ total (W k) * moment (W l) (bit reaches j)
  simp only [bit_total]
  rw [split_total reaches (W l) j,split_total reaches (W k) j]
  have H : (∑ z ∈ side j.2 false, M l z) * (∑ z ∈ side j.2 true, M k z) ≤
      (∑ z ∈ side j.2 true, M l z) * (∑ z ∈ side j.2 false, M k z) := by
    simp only [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm (s := side j.2 true)]
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    simpa only [M,mul_comm] using count_minors_of_orientation_bounds K p hp q hc hn u j.1 hju.symm
      k y l x hkl (side_le hy hx)
  simp only [E]
  linarith

/-- A threshold restriction of one urn multiplies its weight by the indicator of
an initial or final segment of counts, which keeps the weight nonnegative and
`Ordered`. Hence the class of tilted urn laws with a fixed `p` is closed under
threshold restrictions. -/
theorem pin_tilt {m n} (p : Fin m → Fin n → ℝ) (q : Fin n → ℕ → ℝ)
    (hn : ∀ j k, 0 ≤ q j k) (hc : ∀ j, Ordered (q j)) (i : CountBit m n) (b : Bool) :
    ∃ r : Fin n → ℕ → ℝ, (∀ j k, 0 ≤ r j k) ∧ (∀ j, Ordered (r j)) ∧
      pin reaches (mass p q) i b = mass p r := by
  let ok (k : ℕ) := decide (i.2.val < k) = b
  let mult (z : Fin n) (k : ℕ) : ℝ := if z = i.1 then (if ok k then 1 else 0) else 1
  refine ⟨fun z k => q z k * mult z k, ?_, ?_, ?_⟩
  · intro j k; exact mul_nonneg (hn ..) (by unfold mult; split_ifs <;> norm_num)
  · intro z d e hde
    by_cases hz : z = i.1
    · have between (hd : ok d) (he : ok (e+1)) (k) (lo : d ≤ k) (hi : k ≤ e+1) : ok k := by
        cases b <;> simp [ok] at * <;> omega
      by_cases hd : ok d <;> by_cases he : ok (e+1)
      · simpa [mult,hz,hd,he,between hd he (d+1) (by omega) (by omega),
          between hd he e hde (by omega)] using hc z d e hde
      all_goals
        simp only [mult,hz,hd,he,ite_true,ite_false,mul_one,mul_zero,zero_mul]
        split_ifs <;> simp [mul_nonneg,hn]
    · simpa [mult,hz] using hc z d e hde
  · funext a
    have H : (∏ z, mult z (occupancy a z)) = if ok (occupancy a i.1) then 1 else 0 := by
      unfold mult; exact Fintype.prod_ite_eq' i.1 _
    simp only [mass,Finset.prod_mul_distrib,H,pin,reaches]
    by_cases he : ok (occupancy a i.1) <;> simp_all [ok]

/-- Exact count slices and grouped threshold pivots reduce negative association
of the tilted count vector to the multigraph orientation inequality. -/
theorem tilted_NA_of_orientation_bounds (K : OrientationBoundInequality) :
    MathlibProblems.CompetingUrns.TiltedCountNA.statement := by
  intro m n p hp w nw hw
  let C := fun law => ∃ q : Fin n → ℕ → ℝ, (∀ j k, 0 ≤ q j k) ∧ (∀ j, Ordered (q j)) ∧ law = mass p q
  apply count_association C _ _ _ _ ⟨w,nw,hw,rfl⟩
  · rintro _ ⟨q,hq,_,rfl⟩ a
    exact mul_nonneg (Finset.prod_nonneg fun z _ => hp ..) (Finset.prod_nonneg fun z _ => hq ..)
  · rintro _ ⟨q,hn,hc,rfl⟩ i b
    exact pin_tilt p q hn hc i b
  · rintro _ ⟨q,hn,hc,rfl⟩
    exact pair_of_minors K p hp q hn hc

theorem interval_CNA_of_orientation_bounds (K : OrientationBoundInequality) :
    MathlibProblems.CompetingUrns.IntervalReportsCNA.statement :=
  MathlibSolutions.CompetingUrns.IntervalReportsFromTiltedCounts.proof
    (tilted_NA_of_orientation_bounds K)

end IntervalUrns
