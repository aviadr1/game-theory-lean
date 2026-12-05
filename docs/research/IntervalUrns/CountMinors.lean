module

public import research.IntervalUrns.Proof
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Ring

@[expose] public section

namespace IntervalUrns

private def layer (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | k+1 => f (k+1) - f k

private theorem sum_layer (f : ℕ → ℝ) (M t : ℕ) (ht : t ≤ M) :
    (∑ k : Fin (M+1), if (k : ℕ) ≤ t then layer f k else 0) = f t := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ t then layer f k else 0)]
  calc
    _ = ∑ k ∈ Finset.range (t+1), layer f k := by
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    _ = f t := by
      induction t with
      | zero => simp [layer]
      | succ t ih =>
        rw [Finset.sum_range_succ, ih (by omega)]
        simp [layer]

private def centered (w : ℕ → ℝ) (D t : ℕ) : ℝ :=
  w (min t (D/2)) * w (D - min t (D/2))

private theorem layer_nonneg {w : ℕ → ℝ} (hw : Ordered w) (hn : ∀ k, 0 ≤ w k)
    (D t : ℕ) : 0 ≤ layer (centered w D) t := by
  cases t with
  | zero => exact mul_nonneg (hn _) (hn _)
  | succ k =>
    apply sub_nonneg.mpr
    by_cases h : k < D/2
    · simpa only [centered, min_eq_left (Nat.le_of_lt h), min_eq_left (show k+1 ≤ D/2 by omega),
          Nat.zero_add] using centered_product hw 0 D k (by omega)
    · simp [centered, min_eq_right (show D/2 ≤ k by omega), min_eq_right (show D/2 ≤ k+1 by omega)]

private theorem centered_min (w : ℕ → ℝ) (a b : ℕ) :
    centered w (a+b) (min a b) = w a * w b := by
  unfold centered
  rw [min_eq_left (show min a b ≤ (a+b)/2 by omega)]
  rcases le_total a b with h | h <;> simp [h, mul_comm]

abbrev Orientation {m n} (lr : EndpointPairs m n) := Orientations lr.val.1 lr.val.2

def firstCount {m n} (lr : EndpointPairs m n) (o : Orientation lr) :=
  occupancy (orientationPair lr.val.1 lr.val.2 o).1

def secondCount {m n} (lr : EndpointPairs m n) (o : Orientation lr) :=
  occupancy (orientationPair lr.val.1 lr.val.2 o).2

private def pooled {m n} (lr : EndpointPairs m n) (j : Fin n) :=
  occupancy lr.val.1 j + occupancy lr.val.2 j

private theorem count_conserved {m n} (lr : EndpointPairs m n) (o : Orientation lr) (j : Fin n) :
    firstCount lr o j + secondCount lr o j = pooled lr j := by
  simp only [pooled, firstCount, secondCount, occupancy, Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  cases h : edgeFlip lr.val.1 lr.val.2 o u <;> simp [orientationPair, h, add_comm]

/-- On a fixed graph, simultaneous lower-bound comparisons for the two counts at
every vertex lift to comparisons for all products of log-concave occupancy weights. -/
theorem weighted_count_comparison {m n} (lr : EndpointPairs m n) (A B : Finset (Orientation lr))
    (w : Fin n → ℕ → ℝ) (hw : ∀ j, Ordered (w j)) (hn : ∀ j k, 0 ≤ w j k)
    (bounds : ∀ k : Fin n → Fin (m+1),
      (∑ o ∈ A, ∏ j, if (k j : ℕ) ≤ min (firstCount lr o j) (secondCount lr o j) then (1:ℝ) else 0) ≤
       ∑ o ∈ B, ∏ j, if (k j : ℕ) ≤ min (firstCount lr o j) (secondCount lr o j) then (1:ℝ) else 0) :
    (∑ o ∈ A, ∏ j, w j (firstCount lr o j) * w j (secondCount lr o j)) ≤
     ∑ o ∈ B, ∏ j, w j (firstCount lr o j) * w j (secondCount lr o j) := by
  let depth := fun o j => min (firstCount lr o j) (secondCount lr o j)
  let Δ := fun j (k : Fin (m+1)) => layer (centered (w j) (pooled lr j)) k
  have expand (o : Orientation lr) (j : Fin n) :
      (∑ k : Fin (m+1), if (k : ℕ) ≤ depth o j then Δ j k else 0) =
        w j (firstCount lr o j) * w j (secondCount lr o j) := by
    have hm : firstCount lr o j ≤ m := by
      simpa only [firstCount, occupancy, Finset.card_univ, Fintype.card_fin] using
        (Finset.card_filter_le (s := (Finset.univ : Finset (Fin m))) (fun u =>
          (orientationPair lr.val.1 lr.val.2 o).1 u = j))
    rw [show (∑ k : Fin (m+1), if (k : ℕ) ≤ depth o j then Δ j k else 0) = _ from
      sum_layer (centered (w j) (pooled lr j)) m (depth o j) ((min_le_left ..).trans hm)]
    rw [← count_conserved lr o j]
    exact centered_min ..
  simpa only [expand] using weighted_orientation_comparison A B depth Δ
    (fun j k => layer_nonneg (hw j) (hn j) _ _) bounds


/-- The two off-diagonal counts ignore common destinations, which contribute an
offset to both copies and are removed before applying the orientation lemma. -/
def loopCount {m n} (lr : EndpointPairs m n) (j : Fin n) :=
  (Finset.univ.filter fun u => lr.val.1 u = lr.val.2 u ∧ lr.val.1 u = j).card

private theorem loop_le {m n} (lr : EndpointPairs m n) (o : Orientation lr) (j : Fin n) :
    loopCount lr j ≤ firstCount lr o j ∧ loopCount lr j ≤ secondCount lr o j := by
  let ab := MathlibSolutions.CompetingUrns.OrientationComparison.orientationEquiv lr.val.1 lr.val.2 o
  have H := fiber_counts ab j
  change _ ≤ occupancy ab.val.1 j ∧ _ ≤ occupancy ab.val.2 j
  rw [H.1, H.2]
  exact ⟨Nat.le_add_right .., Nat.le_add_right ..⟩

private def countBounds {m n} (lr : EndpointPairs m n) (a b : Counts n) : ℝ :=
  ∑ o : Orientation lr, if (∀ j, a j ≤ firstCount lr o j ∧ b j ≤ secondCount lr o j) then 1 else 0

def degreeBounds {m n} (lr : EndpointPairs m n) (a b : Counts n) : ℝ :=
  ∑ o : Orientation lr, if (∀ j, a j ≤ firstCount lr o j - loopCount lr j ∧
    b j ≤ secondCount lr o j - loopCount lr j) then 1 else 0

/-- Kahn–Neiman, Lemma 8, restricted to graphs of labeled nonloop edges. -/
def OrientationBoundInequality : Prop :=
  ∀ {m n} (lr : EndpointPairs m n) (a b r s : Counts n),
    (∀ j, r j ≤ a j ∧ s j ≤ a j ∧ r j + s j ≤ a j + b j) →
    degreeBounds lr a b ≤ degreeBounds lr r s

private theorem countBounds_le {m n} (K : OrientationBoundInequality) (lr : EndpointPairs m n)
    (a b r s : Counts n) (h : ∀ j, r j ≤ a j ∧ s j ≤ a j ∧ r j + s j ≤ a j + b j) :
    countBounds lr a b ≤ countBounds lr r s := by
  let sub := fun (c : Counts n) j => c j - loopCount lr j
  have eqn (c d : Counts n) : countBounds lr c d = degreeBounds lr (sub c) (sub d) := by
    unfold countBounds degreeBounds
    apply Finset.sum_congr rfl
    intro o _
    congr 1
    apply propext
    apply forall_congr'
    intro j
    have := loop_le lr o j
    dsimp [sub]
    omega
  rw [eqn, eqn]
  apply K
  intro j
  have := h j
  dsimp [sub]
  omega

def cell (u v : Fin n) (i j : ℕ) (x : Counts n) : Prop := x u = i ∧ x v = j

instance (u v : Fin n) (i j : ℕ) (x : Counts n) : Decidable (cell u v i j x) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def cellPair {m n} (lr : EndpointPairs m n) (u v : Fin n) (i j k l : ℕ) :=
  Finset.univ.filter fun o : Orientation lr =>
    cell u v i j (firstCount lr o) ∧ cell u v k l (secondCount lr o)

private def extendBounds {n} (k : Fin n → ℕ) (u v : Fin n) (i j : ℕ) (z : Fin n) :=
  max (k z) (if z = u then i else if z = v then j else 0)

private theorem extends_iff {n} (k x : Counts n) (u v : Fin n) (huv : u ≠ v) (i j : ℕ) :
    (∀ z, extendBounds k u v i j z ≤ x z) ↔ (∀ z, k z ≤ x z) ∧ i ≤ x u ∧ j ≤ x v := by
  constructor
  · intro h
    exact ⟨fun z => (le_max_left ..).trans (h z), by simpa [extendBounds] using (le_max_right ..).trans (h u),
      by simpa [extendBounds, Ne.symm huv] using (le_max_right ..).trans (h v)⟩
  · rintro ⟨hk,hi,hj⟩ z
    apply max_le (hk z)
    split_ifs with h h
    · simpa [h] using hi
    · simpa [h] using hj
    · omega

private def layerCount {m n} (lr : EndpointPairs m n) (A : Finset (Orientation lr)) (k : Fin n → ℕ) : ℝ :=
  ∑ o ∈ A, ∏ j, if k j ≤ min (firstCount lr o j) (secondCount lr o j) then (1:ℝ) else 0

private theorem layerCount_eq {m n} (lr : EndpointPairs m n) (u v : Fin n) (huv : u ≠ v)
    (i j k l : ℕ) (d : Counts n) (h₁ : i+k = pooled lr u) (h₂ : j+l = pooled lr v) :
    layerCount lr (cellPair lr u v i j k l) d =
    countBounds lr (extendBounds d u v i j) (extendBounds d u v k l) := by
  unfold layerCount cellPair countBounds
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro o _
  have product : (∏ z, if d z ≤ min (firstCount lr o z) (secondCount lr o z) then (1:ℝ) else 0) =
      if ∀ z, d z ≤ min (firstCount lr o z) (secondCount lr o z) then 1 else 0 := by
    split_ifs with h
    · simp [h]
    · obtain ⟨z,hz⟩ := Classical.not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ z) (by simp [hz])
  rw [product]
  have bounds : (∀ z, extendBounds d u v i j z ≤ firstCount lr o z ∧
                      extendBounds d u v k l z ≤ secondCount lr o z) ↔
      (cell u v i j (firstCount lr o) ∧ cell u v k l (secondCount lr o)) ∧
        ∀ z, d z ≤ min (firstCount lr o z) (secondCount lr o z) := by
    rw [forall_and, extends_iff _ _ _ _ huv, extends_iff _ _ _ _ huv]
    have e₁ := count_conserved lr o u
    have e₂ := count_conserved lr o v
    simp only [cell, le_min_iff, forall_and]
    grind
  rw [if_congr bounds rfl rfl]
  split_ifs <;> simp_all

private theorem layer_swap {m n} (K : OrientationBoundInequality) (lr : EndpointPairs m n)
    (u v : Fin n) (huv : u ≠ v) (i j k l : ℕ) (hi : k ≤ i) (hj : l ≤ j) (d : Counts n) :
    layerCount lr (cellPair lr u v i j k l) d ≤ layerCount lr (cellPair lr u v i l k j) d := by
  by_cases h : i+k = pooled lr u ∧ j+l = pooled lr v
  · rw [layerCount_eq lr u v huv _ _ _ _ _ h.1 h.2, layerCount_eq lr u v huv _ _ _ _ _ h.1 (by omega)]
    apply countBounds_le K
    intro z
    unfold extendBounds
    by_cases hz : z = u <;> by_cases hv : z = v <;> simp [hz, hv, Ne.symm huv] <;> omega
  · have empty : cellPair lr u v i j k l = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro o ho
      have hh := (Finset.mem_filter.mp ho).2
      have h₁ := count_conserved lr o u
      have h₂ := count_conserved lr o v
      simp only [cell] at hh
      omega
    rw [empty]
    unfold layerCount
    simp only [Finset.sum_empty]
    apply Finset.sum_nonneg
    intro o _
    exact Finset.prod_nonneg fun z _ => by split <;> norm_num


private def pairTest {n} (u v : Fin n) (i j k l : ℕ) (x y : Counts n) : ℝ :=
  if cell u v i j x ∧ cell u v k l y then 1 else 0

private theorem orientationSum_cell {m n} (lr : EndpointPairs m n) (w : Fin n → ℕ → ℝ)
    (u v : Fin n) (i j k l : ℕ) :
    orientationSum lr w (pairTest u v i j k l) =
    ∑ o ∈ cellPair lr u v i j k l, ∏ z, w z (firstCount lr o z) * w z (secondCount lr o z) := by
  unfold cellPair orientationSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro o _
  unfold firstCount secondCount pairTest
  by_cases h : cell u v i j (firstCount lr o) ∧ cell u v k l (secondCount lr o)
  all_goals dsimp [firstCount, secondCount] at h
  all_goals simp [h]

/-- Unnormalized mass of one cell of the two-urn count table. -/
def cellMass {m n} (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ) (u v : Fin n) (i j : ℕ) :=
  ∑ a : Fin m → Fin n, if cell u v i j (occupancy a) then mass p w a else 0

private theorem paired_cell_sum {m n} (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ)
    (u v : Fin n) (i j k l : ℕ) :
    (∑ ab : (Fin m → Fin n) × (Fin m → Fin n), mass p w ab.1 * mass p w ab.2 *
      pairTest u v i j k l (occupancy ab.1) (occupancy ab.2)) =
    cellMass p w u v i j * cellMass p w u v k l := by
  unfold cellMass
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  dsimp only
  unfold pairTest
  split_ifs <;> simp_all

/-- Lemma 8 of Kahn and Neiman suffices for every reverse two-by-two count minor
under arbitrary nonnegative, ordered occupancy weights and independent rows. -/
theorem count_minors_of_orientation_bounds (K : OrientationBoundInequality) {m n}
    (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j) (w : Fin n → ℕ → ℝ)
    (hw : ∀ j, Ordered (w j)) (hn : ∀ j k, 0 ≤ w j k) (u v : Fin n) (huv : u ≠ v)
    (i j k l : ℕ) (hi : k ≤ i) (hj : l ≤ j) :
    cellMass p w u v i j * cellMass p w u v k l ≤
    cellMass p w u v i l * cellMass p w u v k j := by
  rw [← paired_cell_sum, ← paired_cell_sum]
  apply MathlibSolutions.CompetingUrns.OrientationComparison.proof p hp w
    (pairTest u v i j k l) (pairTest u v i l k j)
  intro lr
  rw [orientationSum_cell, orientationSum_cell]
  apply weighted_count_comparison lr _ _ w hw hn
  intro d
  exact layer_swap K lr u v huv i j k l hi hj (fun z => d z)

end IntervalUrns
