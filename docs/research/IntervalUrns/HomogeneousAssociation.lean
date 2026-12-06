module

public import MathlibProblems.CompetingUrns.TiltedCountNA
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace IntervalUrns.FederMihail

variable {Ω ι : Type*} [Fintype Ω]

def total (w : Ω → ℝ) : ℝ := ∑ x, w x
def moment (w f : Ω → ℝ) : ℝ := ∑ x, w x * f x

def pin (X : Ω → ι → Bool) (w : Ω → ℝ) (i : ι) (b : Bool) (x : Ω) : ℝ :=
  if X x i = b then w x else 0

def bit (X : Ω → ι → Bool) (i : ι) (x : Ω) : ℝ := if X x i then 1 else 0

def below (a b f : Ω → ℝ) : Prop := total b * moment a f ≤ total a * moment b f

omit [Fintype Ω] in
theorem pin_nn {X : Ω → ι → Bool} {w : Ω → ℝ} (hn : ∀ x, 0 ≤ w x) (i : ι) (b : Bool) :
    ∀ x, 0 ≤ pin X w i b x := by intro x; unfold pin; split <;> simp [hn]

theorem split_total (X : Ω → ι → Bool) (w : Ω → ℝ) (i : ι) :
    total w = total (pin X w i false) + total (pin X w i true) := by
  unfold total
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by cases h : X x i <;> simp [pin,h]

private theorem split_moment (X : Ω → ι → Bool) (w f : Ω → ℝ) (i : ι) :
    moment w f = moment (pin X w i false) f + moment (pin X w i true) f := by
  unfold moment
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by cases h : X x i <;> simp [pin,h]

theorem bit_total (X : Ω → ι → Bool) (w : Ω → ℝ) (i : ι) :
    moment w (bit X i) = total (pin X w i true) := by
  exact Finset.sum_congr rfl fun x _ => by cases h : X x i <;> simp [pin,bit,h]

theorem moment_zero {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (h : total w = 0) (f : Ω → ℝ) :
    moment w f = 0 := by
  have H := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hw x)).mp h
  simp [moment, fun x => H x (Finset.mem_univ _)]

/-- Unnormalized mixture comparison. The first law puts less mass on the upper bit.
Its test mean on the upper slice is at least its mean on the lower slice. -/
private theorem mix_below (X : Ω → ι → Bool) (i : ι) (a b f : Ω → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (pos : 0 < total (pin X a i true)) (order : below a b (bit X i))
    (pivot : below (pin X a i false) (pin X a i true) f)
    (H : ∀ t, below (pin X a i t) (pin X b i t) f) : below a b f := by
  have h0 := H false
  have h1 := H true
  unfold below at *
  simp only [bit_total] at order
  rw [split_total X a i, split_total X b i] at order
  rw [split_total X a i, split_total X b i, split_moment X a f i, split_moment X b f i]
  let a₀ := total (pin X a i false)
  let a₁ := total (pin X a i true)
  let b₀ := total (pin X b i false)
  let b₁ := total (pin X b i true)
  let x₀ := moment (pin X a i false) f
  let x₁ := moment (pin X a i true) f
  let y₀ := moment (pin X b i false) f
  let y₁ := moment (pin X b i true) f
  change (b₀+b₁) * (x₀+x₁) ≤ (a₀+a₁) * (y₀+y₁)
  change b₀*x₀ ≤ a₀*y₀ at h0
  change b₁*x₁ ≤ a₁*y₁ at h1
  change a₁*x₀ ≤ a₀*x₁ at pivot
  change (b₀+b₁)*a₁ ≤ (a₀+a₁)*b₁ at order
  have p : 0 < a₁ := pos
  have q : 0 ≤ a₀ := Finset.sum_nonneg fun x _ => pin_nn ha i false x
  have qb : 0 ≤ b₀ := Finset.sum_nonneg fun x _ => pin_nn hb i false x
  rcases q.eq_or_lt with he | hp
  · have zb : b₀ = 0 := by
      by_contra hb0
      have := mul_pos (lt_of_le_of_ne qb (Ne.symm hb0)) p
      rw [← he] at order
      linarith
    have zx : x₀ = 0 := moment_zero (pin_nn ha i false) he.symm f
    have zy : y₀ = 0 := moment_zero (pin_nn hb i false) zb f
    simpa only [← he, zb, zx, zy, zero_add] using h1
  · have gain : 0 ≤ a₀*b₁-a₁*b₀ := by linarith
    apply (mul_le_mul_iff_right₀ (mul_pos hp p)).mp
    nlinarith only [mul_nonneg (mul_nonneg p.le (add_nonneg q p.le)) (sub_nonneg.mpr h0),
      mul_nonneg (mul_nonneg q (add_nonneg q p.le)) (sub_nonneg.mpr h1),
      mul_nonneg gain (sub_nonneg.mpr pivot)]

private theorem moment_pin (X : Ω → ι → Bool) (w f : Ω → ℝ) (i : ι) :
    moment (pin X w i true) f = moment w (fun x => bit X i x * f x) := by
  exact Finset.sum_congr rfl fun x _ => by cases h : X x i <;> simp [pin, bit, h]

def homogeneous (X : Ω → ι → Bool) (S : Finset ι) (w : Ω → ℝ) : Prop :=
  ∃ r : ℝ, ∀ x, 0 < w x → ∑ i ∈ S, bit X i x = r

private theorem sum_influence (X : Ω → ι → Bool) (S : Finset ι) (w f : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hom : homogeneous X S w) :
    ∑ i ∈ S, (total w * moment (pin X w i true) f -
      moment w f * total (pin X w i true)) = 0 := by
  obtain ⟨r, hr⟩ := hom
  have H (g : Ω → ℝ) : (∑ i ∈ S, moment (pin X w i true) g) = moment w g * r := by
    simp_rw [moment_pin]
    unfold moment
    rw [Finset.sum_comm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rcases (hw x).eq_or_lt with he | hx
    · simp [← he]
    · rw [← hr x hx, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  have H' := H (fun _ => 1)
  simp only [moment, mul_one] at H'
  change ∑ i ∈ S, total (pin X w i true) = total w * r at H'
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, H, H']
  ring


omit [Fintype Ω] in
theorem pin_pos {X : Ω → ι → Bool} {w : Ω → ℝ} {i : ι} {t : Bool} {x : Ω}
    (h : 0 < pin X w i t x) : X x i = t ∧ 0 < w x := by
  by_cases he : X x i = t
  · exact ⟨he, by simpa [pin,he] using h⟩
  · simp [pin,he] at h

private theorem below_pointwise (a b f : Ω → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (H : ∀ x y, 0 < a x → 0 < b y → f x ≤ f y) : below a b f := by
  unfold below total moment
  rw [mul_comm (∑ _, _) (∑ _, _)]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  rcases (ha x).eq_or_lt with h | hx
  · simp [← h]
  rcases (hb y).eq_or_lt with h | hy
  · simp [← h]
  nlinarith only [mul_nonneg (mul_nonneg hx.le hy.le) (sub_nonneg.mpr (H x y hx hy))]

private theorem find_pivot (X : Ω → ι → Bool) (S : Finset ι) (w f : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hom : homogeneous X S w)
    (someBit : ∃ i ∈ S, 0 < total (pin X w i true)) :
    ∃ i ∈ S, 0 < total (pin X w i true) ∧ below (pin X w i false) (pin X w i true) f := by
  let D i := total w * moment (pin X w i true) f - moment w f * total (pin X w i true)
  have he (i) : 0 ≤ D i ↔ below (pin X w i false) (pin X w i true) f := by
    unfold D below
    rw [split_total X w i, split_moment X w f i]
    constructor <;> intro H <;> linarith
  by_contra! h
  have neg (i) (hi : i ∈ S) (hp : 0 < total (pin X w i true)) : D i < 0 :=
    lt_of_not_ge (fun hh => h i hi hp ((he i).mp hh))
  have nonpos (i) (hi : i ∈ S) : D i ≤ 0 := by
    have H : 0 ≤ total (pin X w i true) := Finset.sum_nonneg fun x _ => pin_nn hw i true x
    rcases H.eq_or_lt with h0 | hp
    · simp [D, ← h0, moment_zero (pin_nn hw i true) h0.symm f]
    · exact (neg i hi hp).le
  obtain ⟨i,hi,hp⟩ := someBit
  have H := Finset.sum_neg' nonpos ⟨i,hi,neg i hi hp⟩
  exact (ne_of_lt H) (sum_influence X S w f hw hom)

def across (X : Ω → ι → Bool) (S : Finset ι) (a b f : Ω → ℝ) : Prop :=
  ∀ x y, 0 < a x → 0 < b y → (∀ j ∈ S, X x j ≤ X y j) → f x ≤ f y

/-- Single-bit stochastic comparison by the Feder–Mihail pivot induction.
Both laws may have zero mass. A coordinate pin is always applied on both sides. -/
theorem compare_family [DecidableEq ι] (X : Ω → ι → Bool)
    (C : Finset ι → (Ω → ℝ) → (Ω → ℝ) → Prop)
    (nn : ∀ S a b, C S a b → (∀ x, 0 ≤ a x) ∧ ∀ x, 0 ≤ b x)
    (hom : ∀ S a b, C S a b → homogeneous X S a)
    (bits : ∀ S a b, C S a b → ∀ i ∈ S, below a b (bit X i))
    (pins : ∀ S a b, C S a b → ∀ i ∈ S, ∀ t,
      C (S.erase i) (pin X a i t) (pin X b i t))
    (S : Finset ι) (a b f : Ω → ℝ) (hC : C S a b) (mono : across X S a b f) : below a b f := by
  induction S using Finset.strongInductionOn generalizing a b with
  | _ S ih =>
    obtain ⟨ha,hb⟩ := nn S a b hC
    by_cases someBit : ∃ i ∈ S, 0 < total (pin X a i true)
    · obtain ⟨i,hi,pos,pivot⟩ := find_pivot X S a f ha (hom _ _ _ hC) someBit
      apply mix_below X i a b f ha hb pos (bits _ _ _ hC i hi) pivot
      intro t
      apply ih _ (Finset.erase_ssubset hi) _ _ (pins _ _ _ hC i hi t)
      intro x y hx hy hxy
      obtain ⟨h₁,hx⟩ := pin_pos hx
      obtain ⟨h₂,hy⟩ := pin_pos hy
      apply mono x y hx hy
      intro j hj
      by_cases he : j = i
      · simp [he,h₁,h₂]
      · exact hxy j (Finset.mem_erase.mpr ⟨he,hj⟩)
    · apply below_pointwise a b f ha hb
      intro x y hx hy
      apply mono x y hx hy
      intro j hj
      by_cases he : X x j = true
      · have : 0 < total (pin X a j true) :=
          Finset.sum_pos' (fun z _ => pin_nn ha j true z)
            ⟨x,Finset.mem_univ _, by simpa [pin,he] using hx⟩
        exact (someBit ⟨j,hj,this⟩).elim
      · simp_all


/-- The active set consists of bits that have not yet been pinned. Zero-mass
pinnings can be included as zero measures. Pairwise negative correlation is
written as a cross-multiplied comparison of the two bit slices. -/
structure HomogeneousFamily [DecidableEq ι] (X : Ω → ι → Bool)
    (C : Finset ι → (Ω → ℝ) → Prop) : Prop where
  nonneg : ∀ S w, C S w → ∀ x, 0 ≤ w x
  fixedRank : ∀ S w, C S w → homogeneous X S w
  condition : ∀ S w, C S w → ∀ i ∈ S, ∀ t, C (S.erase i) (pin X w i t)
  pairwise : ∀ S w, C S w → ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    below (pin X w i true) (pin X w i false) (bit X j)

omit [Fintype Ω] in
private theorem pin_comm (X : Ω → ι → Bool) (w : Ω → ℝ) (i j : ι) (s t : Bool) :
    pin X (pin X w i s) j t = pin X (pin X w j t) i s := by
  funext x
  simp only [pin]
  split_ifs <;> rfl

private theorem singleton [DecidableEq ι] {X : Ω → ι → Bool} {C} (H : HomogeneousFamily X C)
    (S : Finset ι) (w f : Ω → ℝ) (hw : C S w) (i : ι) (hi : i ∈ S)
    (mono : across X (S.erase i) w w f) :
    below (pin X w i true) (pin X w i false) f := by
  let D := fun (T : Finset ι) (a b : Ω → ℝ) => i ∉ T ∧ ∃ q,
    C (insert i T) q ∧ a = pin X q i true ∧ b = pin X q i false
  refine compare_family X D ?_ ?_ ?_ ?_ (S.erase i) _ _ f ?_ ?_
  · intro T a b h
    obtain ⟨_,q,hq,rfl,rfl⟩ := h
    exact ⟨pin_nn (H.nonneg _ _ hq) _ _, pin_nn (H.nonneg _ _ hq) _ _⟩
  · intro T a b h
    obtain ⟨ni,q,hq,rfl,rfl⟩ := h
    have := H.condition _ _ hq i (Finset.mem_insert_self ..) true
    rw [Finset.erase_insert ni] at this
    exact H.fixedRank _ _ this
  · intro T a b h j hj
    obtain ⟨ni,q,hq,rfl,rfl⟩ := h
    exact H.pairwise _ _ hq i (Finset.mem_insert_self ..) j (Finset.mem_insert_of_mem hj)
      (fun he => ni (he ▸ hj))
  · intro T a b h j hj t
    obtain ⟨ni,q,hq,rfl,rfl⟩ := h
    have hij : i ≠ j := fun he => ni (he ▸ hj)
    refine ⟨fun h => ni (Finset.mem_of_mem_erase h), pin X q j t, ?_, pin_comm .., pin_comm ..⟩
    simpa [Finset.erase_insert_of_ne hij] using
      H.condition _ _ hq j (Finset.mem_insert_of_mem hj) t
  · exact ⟨by simp, w, by simpa [Finset.insert_erase hi] using hw, rfl,rfl⟩
  · intro x y hx hy
    exact mono x y (pin_pos hx).2 (pin_pos hy).2

private def diff (X : Ω → ι → Bool) (w : Ω → ℝ) (i : ι) (f : Ω → ℝ) :=
  total (pin X w i false) * moment (pin X w i true) f -
    total (pin X w i true) * moment (pin X w i false) f

private theorem split_cov (X : Ω → ι → Bool) (i : ι) (w f g : Ω → ℝ) (hn : ∀ x, 0 ≤ w x)
    (H : ∀ t, negCov (pin X w i t) f g) (cross : diff X w i f * diff X w i g ≤ 0) :
    negCov w f g := by
  let a := pin X w i false
  let b := pin X w i true
  let fg := fun x => f x * g x
  have ha : 0 ≤ total a := Finset.sum_nonneg fun x _ => pin_nn hn i false x
  have hb : 0 ≤ total b := Finset.sum_nonneg fun x _ => pin_nn hn i true x
  have h0 : total a * moment a fg ≤ moment a f * moment a g := H false
  have h1 : total b * moment b fg ≤ moment b f * moment b g := H true
  change total w * moment w fg ≤ moment w f * moment w g
  rw [split_total X w i, split_moment X w fg i, split_moment X w f i, split_moment X w g i]
  change (total a + total b) * (moment a fg + moment b fg) ≤
    (moment a f + moment b f) * (moment a g + moment b g)
  change (total a * moment b f - total b * moment a f) *
    (total a * moment b g - total b * moment a g) ≤ 0 at cross
  rcases ha.eq_or_lt with he | pa
  · have hz (F) : moment a F = 0 := moment_zero (pin_nn hn i false) he.symm F
    simp only [← he, hz, zero_add]
    exact h1
  rcases hb.eq_or_lt with he | pb
  · have hz (F) : moment b F = 0 := moment_zero (pin_nn hn i true) he.symm F
    simp only [← he, hz, add_zero]
    exact h0
  apply (mul_le_mul_iff_right₀ (mul_pos pa pb)).mp
  nlinarith only [cross,
    mul_nonneg (mul_nonneg hb (add_nonneg ha hb)) (sub_nonneg.mpr h0),
    mul_nonneg (mul_nonneg ha (add_nonneg ha hb)) (sub_nonneg.mpr h1)]

omit [Fintype Ω] in
private theorem across_pin [DecidableEq ι] {X : Ω → ι → Bool} {I w f}
    (mono : across X I w w f) (i : ι) (t : Bool) :
    across X (I.erase i) (pin X w i t) (pin X w i t) f := by
  intro x y hx hy h
  obtain ⟨h₁,hx⟩ := pin_pos hx
  obtain ⟨h₂,hy⟩ := pin_pos hy
  apply mono x y hx hy
  intro j hj
  by_cases he : j = i
  · simp [he,h₁,h₂]
  · exact h j (Finset.mem_erase.mpr ⟨he,hj⟩)

/-- The pivot proof also works for groups of bits. A bit need only have
nonpositive influence on increasing tests supported outside its entire group. -/
theorem grouped_association [DecidableEq ι] {κ : Type*} (group : ι → κ) {X : Ω → ι → Bool}
    (C : Finset ι → (Ω → ℝ) → Prop)
    (nonneg : ∀ S w, C S w → ∀ x, 0 ≤ w x)
    (rank : ∀ S w, C S w → homogeneous X S w)
    (condition : ∀ S w, C S w → ∀ i ∈ S, ∀ b, C (S.erase i) (pin X w i b))
    (external : ∀ S w, C S w → ∀ i ∈ S, ∀ L ⊆ S, (∀ j ∈ L, group i ≠ group j) →
      ∀ f, across X L w w f → below (pin X w i true) (pin X w i false) f)
    (S : Finset ι) (w : Ω → ℝ) (hw : C S w) (I J : Finset ι) (hI : I ⊆ S) (hJ : J ⊆ S)
    (disj : ∀ i ∈ I, ∀ j ∈ J, group i ≠ group j)
    (f g : Ω → ℝ) (hf : across X I w w f) (hg : across X J w w g) : negCov w f g := by
  induction S using Finset.strongInductionOn generalizing w I J with
  | _ S ih =>
    have hn := nonneg _ _ hw
    by_cases someBit : ∃ i ∈ S, 0 < total (pin X w i true)
    · obtain ⟨i,hi,_,hp⟩ := find_pivot X S w f hn (rank _ _ hw) someBit
      apply split_cov X i w f g hn
      · intro t
        exact ih _ (Finset.erase_ssubset hi) _ (condition _ _ hw i hi t) _ _
          (Finset.erase_subset_erase i hI) (Finset.erase_subset_erase i hJ)
          (fun i hi j hj => disj i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj))
          (across_pin hf i t) (across_pin hg i t)
      · have sign : 0 ≤ diff X w i f := sub_nonneg.mpr hp
        by_cases hin : ∃ k ∈ I, group i = group k
        · obtain ⟨k,hk,eqk⟩ := hin
          exact mul_nonpos_of_nonneg_of_nonpos sign (sub_nonpos.mpr
            (external S w hw i hi J hJ (fun j hj => eqk ▸ disj k hk j hj) g hg))
        · have hz := external S w hw i hi I hI (fun k hk e => hin ⟨k,hk,e⟩) f hf
          have hdiff : diff X w i f ≤ 0 := sub_nonpos.mpr hz
          rw [le_antisymm hdiff sign, zero_mul]
    · have const (x y) (hx : 0 < w x) (hy : 0 < w y) : f x = f y := by
        have zero (z) (hz : 0 < w z) (j) (hj : j ∈ I) : X z j = false := by
          cases he : X z j with
          | false => rfl
          | true =>
            have : 0 < total (pin X w j true) :=
              Finset.sum_pos' (fun a _ => pin_nn hn j true a)
                ⟨z,Finset.mem_univ _, by simpa [pin,he] using hz⟩
            exact (someBit ⟨j,hI hj,this⟩).elim
        apply le_antisymm (hf x y hx hy _) (hf y x hy hx _)
        all_goals intro j hj; simp [zero x hx j hj, zero y hy j hj]
      unfold negCov
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      rcases (hn x).eq_or_lt with h | hx
      · simp [← h]
      rcases (hn y).eq_or_lt with h | hy
      · simp [← h]
      rw [const x y hx hy]
      ring_nf
      rfl

/-- Feder–Mihail in the homogeneous finite setting (BBL, Theorem 4.8).
Every member of the conditioning-closed family has negative association for
arbitrary increasing real tests on disjoint active coordinate sets. -/
theorem homogeneous_CNA [DecidableEq ι] {X : Ω → ι → Bool} {C} (H : HomogeneousFamily X C)
    (S : Finset ι) (w : Ω → ℝ) (hw : C S w) (I J : Finset ι) (hI : I ⊆ S) (hJ : J ⊆ S)
    (disj : Disjoint I J) (f g : Ω → ℝ) (hf : across X I w w f) (hg : across X J w w g) :
    negCov w f g := by
  apply grouped_association id C H.nonneg H.fixedRank H.condition _ S w hw I J hI hJ _ f g hf hg
  · intro T law hT i hi L hL outside F mono
    apply singleton H T law F hT i hi
    intro x y hx hy le
    exact mono x y hx hy fun j hj => le j (Finset.mem_erase.mpr ⟨(outside j hj).symm, hL hj⟩)
  · intro i hi j hj e
    change i = j at e
    exact Finset.disjoint_left.mp disj hi (e ▸ hj)

end IntervalUrns.FederMihail
