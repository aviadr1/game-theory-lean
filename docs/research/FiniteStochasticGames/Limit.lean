import Mathlib

/-!
# Finite zero-sum stochastic games have a limit of discounted values

`FiniteStochasticGame.limitStatement` proves the theorem of Bewley and Kohlberg (1976) for real data:
for each discount rate `t` in `(0, 1)` Shapley's operator has exactly one fixed point `v t`, and `v t s`
converges as `t` goes to 0 for each state `s`. See `README.md` for the route and the credits.
-/

namespace FiniteStochasticGame
open Filter Topology

/-- If a continuous `f` on `(0, 1)` always solves one of finitely many nonzero polynomial equations
`P i (t, f t) = 0`, then `f` has a limit at 0, provided it is bounded. -/
theorem limit_of_polynomials {ι : Type*} [Finite ι] (P : ι → Polynomial (Polynomial ℝ)) {f : ℝ → ℝ} {C : ℝ}
    (hf : ContinuousOn f (Set.Ioo 0 1)) (hC : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |f t| ≤ C)
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ i, P i ≠ 0 ∧ ((P i).eval (Polynomial.C (f t))).eval t = 0) :
    ∃ L, Tendsto f (𝓝[>] 0) (𝓝 L) := by
  classical
  have mem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
  -- all but finitely many levels are never crossed near 0
  let bad : Set ℝ := ⋃ i, {c | P i ≠ 0 ∧ (P i).eval (Polynomial.C c) = 0}
  have hbad : bad.Finite := by
    refine Set.finite_iUnion fun i => ?_
    by_cases hi : P i = 0
    · simp [hi]
    · refine Set.Finite.subset (((P i).roots.toFinset.finite_toSet).preimage (Polynomial.C_injective.injOn)) ?_
      rintro c ⟨-, hc⟩
      simp [hi, hc]
  have side : ∀ c ∉ bad, (∀ᶠ t in 𝓝[>] (0 : ℝ), f t < c) ∨ ∀ᶠ t in 𝓝[>] (0 : ℝ), c < f t := by
    intro c hc
    let Z : Set ℝ := ⋃ i, {t | P i ≠ 0 ∧ ((P i).eval (Polynomial.C c)).eval t = 0}
    have hZ : Z.Finite := by
      refine Set.finite_iUnion fun i => ?_
      by_cases hi : P i = 0
      · simp [hi]
      · have hne : (P i).eval (Polynomial.C c) ≠ 0 := fun h0 => hc (Set.mem_iUnion.2 ⟨i, hi, h0⟩)
        refine Set.Finite.subset ((P i).eval (Polynomial.C c)).roots.toFinset.finite_toSet ?_
        rintro t ⟨-, ht⟩
        simp [hne, ht]
    have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∉ Z \ {0} :=
      nhdsWithin_le_nhds ((hZ.subset Set.diff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
    obtain ⟨δ, hδ, hδ'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (inter_mem ev mem)
    have ne : ∀ t ∈ Set.Ioo 0 δ, f t ≠ c := by
      intro t ht e
      obtain ⟨i, hi, h0⟩ := h t (hδ' ht).2
      rw [e] at h0
      exact (hδ' ht).1 ⟨Set.mem_iUnion.2 ⟨i, hi, h0⟩, ht.1.ne'⟩
    have hδ0 : (0 : ℝ) < δ := hδ
    have nb : Set.Ioo 0 δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ0
    have cont : ContinuousOn f (Set.Ioo 0 δ) := hf.mono fun t ht => (hδ' ht).2
    by_contra H
    push Not at H
    obtain ⟨s, hs, hs'⟩ := (H.1.and_eventually nb).exists
    obtain ⟨t, ht, ht'⟩ := (H.2.and_eventually nb).exists
    obtain ⟨u, hu, e⟩ := isPreconnected_Ioo.intermediate_value ht' hs' cont ⟨ht, hs⟩
    exact ne u hu e
  refine tendsto_of_no_upcrossings (s := badᶜ) (hbad.countable.dense_compl ℝ) ?_
    ⟨C, eventually_map.2 (mem_of_superset mem fun t ht => (abs_le.1 (hC t ht)).2)⟩
    ⟨-C, eventually_map.2 (mem_of_superset mem fun t ht => (abs_le.1 (hC t ht)).1)⟩
  rintro a ha b - hab ⟨h1, h2⟩
  rcases side a ha with h3 | h3
  · obtain ⟨t, u, w⟩ := (h2.and_eventually h3).exists
    linarith
  · obtain ⟨t, u, w⟩ := (h1.and_eventually h3).exists
    linarith

/-- A finite zero-sum stochastic game with real payoffs and real transition probabilities. -/
structure Game (S I J : Type*) [Fintype S] where
  g : S → I → J → ℝ
  q : S → I → J → S → ℝ
  q_nonneg : ∀ s i j t, 0 ≤ q s i j t
  q_sum : ∀ s i j, ∑ t, q s i j t = 1

/-- Value of a matrix game: the best level the row player can guarantee with a mixed action. -/
noncomputable def matVal {I J : Type*} [Fintype I] (A : I → J → ℝ) : ℝ :=
  sSup {c | ∃ x ∈ stdSimplex ℝ I, ∀ j, c ≤ ∑ i, x i * A i j}

/-- The one-stage game at `s` with discount rate `t` and continuation payoffs `w`. -/
def Game.stage {S I J : Type*} [Fintype S] (G : Game S I J) (t : ℝ) (w : S → ℝ) (s : S) (i : I) (j : J) : ℝ :=
  t * G.g s i j + (1 - t) * ∑ s', G.q s i j s' * w s'

/-- Discounted values exist, are unique, and converge as the discount rate goes to 0. -/
def LimitStatement : Prop :=
  ∀ (S I J : Type) [Fintype S] [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] (G : Game S I J),
    ∃ v : ℝ → S → ℝ,
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w : S → ℝ, (∀ s, matVal (G.stage t w s) = w s) ↔ w = v t) ∧
      ∀ s, ∃ L, Tendsto (fun t => v t s) (𝓝[>] 0) (𝓝 L)

end FiniteStochasticGame

namespace FiniteStochasticGame
open Filter Topology Matrix

/-- **Step 4.** Let `D z` be a real matrix depending continuously on `z`. Suppose a mixed column `y` keeps
every row at most 0 at `z = v`, and no mixed column does so for `z < v`. Then some square submatrix
has a determinant that vanishes at `v` but not identically. -/
theorem exists_minor {m n : Type*} [Fintype m] [Fintype n] (D : ℝ → Matrix m n ℝ)
    (hD : ∀ i j, Continuous fun z => D z i j) {v : ℝ} {y : n → ℝ} (y0 : ∀ j, 0 ≤ y j) (y1 : y ≠ 0)
    (hy : ∀ i, ∑ j, D v i j * y j ≤ 0)
    (hs : ∀ z < v, ∀ u : n → ℝ, (∀ j, 0 ≤ u j) → u ≠ 0 → ∃ i, 0 < ∑ j, D z i j * u j) :
    ∃ r : Fin (Fintype.card m + 1), ∃ (a : Fin r → m) (b : Fin r → n),
      ((D v).submatrix a b).det = 0 ∧ ∃ z, ((D z).submatrix a b).det ≠ 0 := by
  classical
  by_contra H
  push Not at H
  -- a square submatrix on tight rows and used columns, invertible at `v`, of the largest size
  let good : ℕ → Prop := fun r => ∃ (a : Fin r → m) (b : Fin r → n), (∀ k, ∑ j, D v (a k) j * y j = 0) ∧
    (∀ k, 0 < y (b k)) ∧ ((D v).submatrix a b).det ≠ 0
  have inj : ∀ {r : ℕ} (a : Fin r → m) (b : Fin r → n), ((D v).submatrix a b).det ≠ 0 →
      Function.Injective a ∧ Function.Injective b := by
    intro r a b h
    constructor
    · intro k l e
      by_contra ne
      exact h (det_zero_of_row_eq ne (by funext j; simp [e]))
    · intro k l e
      by_contra ne
      exact h (det_zero_of_column_eq ne (by intro j; simp [e]))
  have bound : ∀ r, good r → r ≤ Fintype.card m := by
    rintro r ⟨a, b, -, -, h⟩
    simpa using Fintype.card_le_of_injective a (inj a b h).1
  have g0 : good 0 := ⟨Fin.elim0, Fin.elim0, fun k => k.elim0, fun k => k.elim0, by simp⟩
  obtain ⟨a, b, ha, hb, hdet⟩ := Nat.findGreatest_spec (P := good) (Nat.zero_le (Fintype.card m)) g0
  have hmax : ¬ good (Nat.findGreatest good (Fintype.card m) + 1) := fun h =>
    absurd (Nat.le_findGreatest (bound _ h) h) (by omega)
  generalize Nat.findGreatest good (Fintype.card m) = r at a b ha hb hdet hmax
  have hr : r ≤ Fintype.card m := bound r ⟨a, b, ha, hb, hdet⟩
  have hbi := (inj a b hdet).2
  -- every bordered minor vanishes for all `z`
  have border : ∀ i j, ∑ j, D v i j * y j = 0 → 0 < y j → ∀ z,
      ((D z).submatrix (Fin.snoc a i : Fin (r + 1) → m) (Fin.snoc b j : Fin (r + 1) → n)).det = 0 := by
    intro i j hi hj z
    by_cases hlt : r + 1 < Fintype.card m + 1
    · refine H ⟨r + 1, hlt⟩ (Fin.snoc a i) (Fin.snoc b j) ?_ z
      by_contra h
      refine hmax ⟨Fin.snoc a i, Fin.snoc b j, ?_, ?_, h⟩
      · intro k; refine Fin.lastCases ?_ (fun k => ?_) k
        · simpa using hi
        · simpa using ha k
      · intro k; refine Fin.lastCases ?_ (fun k => ?_) k
        · simpa using hj
        · simpa using hb k
    · -- more rows than `m` has: two of them are equal
      have : ¬ Function.Injective (Fin.snoc a i : Fin (r + 1) → m) := fun h => by
        have := Fintype.card_le_of_injective _ h
        simp at this; omega
      simp only [Function.Injective] at this
      push Not at this
      obtain ⟨k, l, e, ne⟩ := this
      exact det_zero_of_row_eq ne (by funext j; simp [e])
  let A : ℝ → Matrix (Fin r) (Fin r) ℝ := fun z => (D z).submatrix a b
  have hA : Continuous A := continuous_matrix fun i j => hD _ _
  have hAdet : ∀ᶠ z in 𝓝 v, (A z).det ≠ 0 := hA.matrix_det.continuousAt.eventually_ne hdet
  have cs : ∀ k : Fin r, (finSumFinEquiv (m := r) (n := 1)).symm k.castSucc = Sum.inl k := fun k =>
    finSumFinEquiv_symm_apply_castAdd k
  -- the Schur complement: a bordered entry is determined by the block
  have schur : ∀ z, (A z).det ≠ 0 → ∀ i j, ∑ j, D v i j * y j = 0 → 0 < y j →
      D z i j = ∑ k, D z i (b k) * ((A z)⁻¹ *ᵥ fun l => D z (a l) j) k := by
    intro z hz i j hi hj
    have h := border i j hi hj z
    have e : (D z).submatrix (Fin.snoc a i : Fin (r + 1) → m) (Fin.snoc b j : Fin (r + 1) → n) =
        (fromBlocks (A z) (of fun l (_ : Fin 1) => D z (a l) j) (of fun (_ : Fin 1) k => D z i (b k))
          (of fun _ _ => D z i j)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      ext k l
      refine Fin.lastCases ?_ (fun k => ?_) k <;> refine Fin.lastCases ?_ (fun l => ?_) l <;>
        simp [A, finSumFinEquiv_symm_last, cs]
    rw [e, det_submatrix_equiv_self] at h
    have : Invertible (A z) := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 hz)
    rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv] at h
    have h2 := (mul_eq_zero.1 h).resolve_left hz
    rw [det_fin_one] at h2
    rw [Matrix.mul_assoc] at h2
    exact sub_eq_zero.1 h2
  -- continue the solution `y`: keep the free columns, solve for the block columns
  let R : Finset n := Finset.univ.filter fun j => j ∉ Set.range b
  let c : ℝ → Fin r → ℝ := fun z => -((A z)⁻¹ *ᵥ fun l => ∑ j ∈ R, D z (a l) j * y j)
  have split : ∀ f : n → ℝ, ∑ j, f j = ∑ k, f (b k) + ∑ j ∈ R, f j := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ Set.range b) f]
    congr 1
    rw [← Finset.sum_image (f := f) (s := Finset.univ) (g := b) fun x _ y _ h => hbi h]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp
  have cv : ∀ k, c v k = y (b k) := by
    have h1 : A v *ᵥ (fun k => y (b k)) = -fun l => ∑ j ∈ R, D v (a l) j * y j := by
      funext l
      have := ha l
      rw [split] at this
      simp only [mulVec, dotProduct, Pi.neg_apply, A, submatrix_apply]
      linarith
    have h2 : (A v)⁻¹ *ᵥ (A v *ᵥ fun k => y (b k)) = fun k => y (b k) := by
      rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), one_mulVec]
    intro k
    rw [h1, mulVec_neg] at h2
    exact congrFun h2 k
  let u : ℝ → n → ℝ := fun z j => if h : ∃ k, b k = j then c z h.choose else y j
  have ub : ∀ z k, u z (b k) = c z k := by
    intro z k
    have h : ∃ l, b l = b k := ⟨k, rfl⟩
    simp only [u, dite_eq_left h]
    rw [hbi h.choose_spec]
  have uR : ∀ z, ∀ j ∈ R, u z j = y j := by
    intro z j hj
    have : ¬ ∃ k, b k = j := by simpa [R] using hj
    simp only [u, dite_eq_right this]
  have uv : u v = y := by
    funext j
    by_cases h : ∃ k, b k = j
    · obtain ⟨k, rfl⟩ := h; rw [ub, cv]
    · simp only [u, dite_eq_right h]
  have cc : ∀ k, ContinuousAt (fun z => c z k) v := by
    intro k
    have h1 : ContinuousAt (fun z => (A z)⁻¹) v := by
      have : (fun z => (A z)⁻¹) = fun z => (A z).det⁻¹ • (A z).adjugate := by
        funext z; rw [inv_def, Ring.inverse_eq_inv']
      rw [this]
      exact (hA.matrix_det.continuousAt.inv₀ hdet).smul hA.matrix_adjugate.continuousAt
    have h2 : ContinuousAt (fun z => ∑ l, (A z)⁻¹ k l * ∑ j ∈ R, D z (a l) j * y j) v := by
      refine tendsto_finsetSum _ fun l _ => ?_
      have h3 : ContinuousAt (fun z => (A z)⁻¹ k l) v :=
        (continuous_apply l).continuousAt.comp ((continuous_apply k).continuousAt.comp h1)
      have h4 : Continuous fun z => ∑ j ∈ R, D z (a l) j * y j :=
        continuous_finsetSum _ fun j _ => (hD _ _).mul continuous_const
      exact h3.mul h4.continuousAt
    exact h2.neg
  have uc : ∀ j, ContinuousAt (fun z => u z j) v := by
    intro j
    by_cases h : ∃ k, b k = j
    · obtain ⟨k, rfl⟩ := h; simp only [ub]; exact cc k
    · simp only [u, dite_eq_right h]; exact continuousAt_const
  -- tight rows stay at 0
  have tight : ∀ z, (A z).det ≠ 0 → ∀ i, ∑ j, D v i j * y j = 0 → ∑ j, D z i j * u z j = 0 := by
    intro z hz i hi
    rw [split]
    simp only [ub]
    have e1 : ∑ j ∈ R, D z i j * u z j =
        ∑ j ∈ R, (∑ k, D z i (b k) * ((A z)⁻¹ *ᵥ fun l => D z (a l) j) k) * y j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [uR z j hj]
      rcases (y0 j).eq_or_lt with h | h
      · rw [← h, mul_zero, mul_zero]
      · rw [← schur z hz i j hi h]
    rw [e1]
    have e2 : ∀ k, ((A z)⁻¹ *ᵥ fun l => ∑ j ∈ R, D z (a l) j * y j) k =
        ∑ j ∈ R, ((A z)⁻¹ *ᵥ fun l => D z (a l) j) k * y j := by
      intro k
      simp only [mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    simp only [c, Pi.neg_apply, e2, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [neg_add_eq_zero, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have ev1 : ∀ᶠ z in 𝓝 v, ∀ i, ∑ j, D z i j * u z j ≤ 0 := by
    refine eventually_all.2 fun i => ?_
    rcases (hy i).eq_or_lt with h | h
    · filter_upwards [hAdet] with z hz using (tight z hz i h).le
    · have : ContinuousAt (fun z => ∑ j, D z i j * u z j) v :=
        tendsto_finsetSum _ fun j _ => (hD i j).continuousAt.mul (uc j)
      have h' : ∑ j, D v i j * u v j < 0 := by rwa [uv]
      filter_upwards [this.eventually_lt continuousAt_const h'] with z hz using hz.le
  have ev2 : ∀ᶠ z in 𝓝 v, ∀ j, 0 ≤ u z j := by
    refine eventually_all.2 fun j => ?_
    by_cases h : ∃ k, b k = j
    · obtain ⟨k, rfl⟩ := h
      have h' : 0 < u v (b k) := by rw [uv]; exact hb k
      filter_upwards [continuousAt_const.eventually_lt (uc (b k)) h'] with z hz using hz.le
    · exact Eventually.of_forall fun z => by simp only [u, dite_eq_right h]; exact y0 j
  have ev3 : ∀ᶠ z in 𝓝 v, u z ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 y1
    have h' : u v j ≠ 0 := by rw [uv]; exact hj
    filter_upwards [(uc j).eventually_ne h'] with z hz e
    exact hz (by rw [e]; rfl)
  obtain ⟨z, ⟨⟨h1, h2⟩, h3⟩, hz⟩ :=
    ((((ev1.and ev2).and ev3).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := v) (s := Set.Iio v))).exists
  obtain ⟨i, hi⟩ := hs z hz (u z) h2 h3
  exact absurd (h1 i) (not_le.2 hi)

end FiniteStochasticGame

namespace FiniteStochasticGame
open Filter Topology

section Matrix
variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

/-- A mixed action. -/
def Mixed {I : Type*} [Fintype I] (x : I → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

omit [Nonempty I] [Nonempty J] in
theorem Mixed.avg_le {x : I → ℝ} (hx : Mixed x) {f : I → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) : ∑ i, x i * f i ≤ c := by
  calc ∑ i, x i * f i ≤ ∑ i, x i * c := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hx.1 i)
    _ = c := by rw [← Finset.sum_mul, hx.2, one_mul]

omit [Nonempty I] [Nonempty J] in
theorem Mixed.le_avg {x : I → ℝ} (hx : Mixed x) {f : I → ℝ} {c : ℝ} (h : ∀ i, c ≤ f i) : c ≤ ∑ i, x i * f i := by
  calc c = ∑ i, x i * c := by rw [← Finset.sum_mul, hx.2, one_mul]
    _ ≤ ∑ i, x i * f i := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hx.1 i)

omit [Nonempty I] [Nonempty J] in
theorem swap_avg (A : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) :
    ∑ j, y j * ∑ i, x i * A i j = ∑ i, x i * ∑ j, y j * A i j := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [Nonempty I] [Nonempty J] in
/-- A pair of guarantees at the same level identifies the value. -/
theorem matVal_eq {A : I → J → ℝ} {x : I → ℝ} {y : J → ℝ} {V : ℝ} (hx : Mixed x) (hy : Mixed y)
    (h1 : ∀ j, V ≤ ∑ i, x i * A i j) (h2 : ∀ i, ∑ j, y j * A i j ≤ V) : matVal A = V := by
  refine IsGreatest.csSup_eq ⟨⟨x, hx, h1⟩, ?_⟩
  rintro c ⟨x', hx', h⟩
  calc c ≤ ∑ j, y j * ∑ i, x' i * A i j := hy.le_avg h
    _ = ∑ i, x' i * ∑ j, y j * A i j := swap_avg A x' y
    _ ≤ V := Mixed.avg_le hx' h2

omit [Nonempty I] [Nonempty J] in
theorem mixed_single [DecidableEq I] (k : I) : Mixed (Pi.single k (1 : ℝ) : I → ℝ) :=
  ⟨fun i => by by_cases h : i = k <;> simp [Pi.single_apply, h], by simp⟩

omit [Nonempty I] [Nonempty J] in
theorem mixed_convex : Convex ℝ {x : I → ℝ | Mixed x} := convex_stdSimplex ℝ I

omit [Nonempty I] [Nonempty J] in
theorem mixed_compact : IsCompact {x : I → ℝ | Mixed x} := isCompact_stdSimplex ℝ I

/-- **Minimax** for finite real matrices, from Sion's theorem in Mathlib. -/
theorem matVal_saddle (A : I → J → ℝ) : ∃ x : I → ℝ, ∃ y : J → ℝ, Mixed x ∧ Mixed y ∧
    (∀ j, matVal A ≤ ∑ i, x i * A i j) ∧ ∀ i, ∑ j, y j * A i j ≤ matVal A := by
  classical
  let L₁ : (I → ℝ) → (J → ℝ) →ₗ[ℝ] ℝ := fun x => ∑ j, (∑ i, x i * A i j) • LinearMap.proj j
  let L₂ : (J → ℝ) → (I → ℝ) →ₗ[ℝ] ℝ := fun y => ∑ i, (∑ j, y j * A i j) • LinearMap.proj i
  have e1 : ∀ x y, L₁ x y = ∑ j, y j * ∑ i, x i * A i j := by
    intro x y; simp [L₁, mul_comm]
  have e2 : ∀ x y, L₁ x y = L₂ y x := by
    intro x y; rw [e1, swap_avg]; simp [L₂, mul_comm]
  obtain ⟨y, hy, x, hx, h⟩ := Sion.exists_isSaddlePointOn (X := {y : J → ℝ | Mixed y}) (Y := {x : I → ℝ | Mixed x})
    (f := fun y x => L₁ x y)
    ⟨_, mixed_single (Classical.arbitrary J)⟩ mixed_convex mixed_compact
    (fun x _ => ((L₁ x).continuous_of_finiteDimensional.lowerSemicontinuous).lowerSemicontinuousOn _)
    (fun x _ => ((L₁ x).convexOn mixed_convex).quasiconvexOn)
    mixed_convex ⟨_, mixed_single (Classical.arbitrary I)⟩ mixed_compact
    (fun y _ => by
      simp only [e2]
      exact ((L₂ y).continuous_of_finiteDimensional.upperSemicontinuous).upperSemicontinuousOn _)
    (fun y _ => by
      simp only [e2]
      exact ((L₂ y).concaveOn mixed_convex).quasiconcaveOn)
  have h1 : ∀ j, L₁ x y ≤ ∑ i, x i * A i j := by
    intro j
    have : L₁ x y ≤ L₁ x (Pi.single j 1) := h (Pi.single j 1) (mixed_single j) x hx
    simpa [e1, Pi.single_apply] using this
  have h2 : ∀ i, ∑ j, y j * A i j ≤ L₁ x y := by
    intro i
    have : L₁ (Pi.single i 1) y ≤ L₁ x y := h y hy (Pi.single i 1) (mixed_single i)
    rw [e2 (Pi.single i 1)] at this
    simpa [L₂, Pi.single_apply, mul_comm] using this
  have e : matVal A = L₁ x y := matVal_eq hx hy h1 h2
  exact ⟨x, y, hx, hy, by rw [e]; exact h1, by rw [e]; exact h2⟩

/-- The value for the column player is minus the value for the row player. -/
theorem matVal_neg_transpose (A : I → J → ℝ) : matVal (fun j i => -A i j) = -matVal A := by
  obtain ⟨x, y, hx, hy, h1, h2⟩ := matVal_saddle A
  refine matVal_eq hy hx (fun i => ?_) (fun j => ?_)
  · simp only [mul_neg, Finset.sum_neg_distrib]; exact neg_le_neg (h2 i)
  · simp only [mul_neg, Finset.sum_neg_distrib]; exact neg_le_neg (h1 j)

/-- An optimal mixed action of the row player. -/
theorem exists_optimal (A : I → J → ℝ) : ∃ x ∈ stdSimplex ℝ I, ∀ j, matVal A ≤ ∑ i, x i * A i j := by
  obtain ⟨x, y, hx, hy, h1, h2⟩ := matVal_saddle A
  exact ⟨x, hx, h1⟩

theorem matVal_le_add {A B : I → J → ℝ} {c : ℝ} (h : ∀ i j, A i j ≤ B i j + c) : matVal A ≤ matVal B + c := by
  obtain ⟨x, -, hx, -, h1, -⟩ := matVal_saddle A
  obtain ⟨-, y, -, hy, -, h2⟩ := matVal_saddle B
  calc matVal A ≤ ∑ j, y j * ∑ i, x i * A i j := hy.le_avg h1
    _ = ∑ i, x i * ∑ j, y j * A i j := swap_avg A x y
    _ ≤ matVal B + c := hx.avg_le fun i => by
        calc ∑ j, y j * A i j ≤ ∑ j, y j * (B i j + c) :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h i j) (hy.1 j)
          _ = ∑ j, y j * B i j + c := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hy.2, one_mul]
          _ ≤ matVal B + c := by linarith [h2 i]

theorem abs_matVal_sub_le {A B : I → J → ℝ} {c : ℝ} (h : ∀ i j, |A i j - B i j| ≤ c) :
    |matVal A - matVal B| ≤ c := by
  have h1 := matVal_le_add (A := A) (B := B) (c := c) fun i j => by linarith [(abs_le.1 (h i j)).2]
  have h2 := matVal_le_add (A := B) (B := A) (c := c) fun i j => by linarith [(abs_le.1 (h i j)).1]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem matVal_zero : matVal (fun (_ : I) (_ : J) => (0 : ℝ)) = 0 := by
  obtain ⟨x, y, hx, hy, h1, h2⟩ := matVal_saddle (fun (_ : I) (_ : J) => (0 : ℝ))
  have a := h1 (Classical.arbitrary J); have b := h2 (Classical.arbitrary I)
  simp at a b; linarith
end Matrix

section Shapley
variable {S I J : Type*} [Fintype S] [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] (G : Game S I J)

omit [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] in
theorem q_avg (s : S) (i : I) (j : J) (w : S → ℝ) : |∑ s', G.q s i j s' * w s'| ≤ ‖w‖ := by
  have hm : Mixed (G.q s i j) := ⟨G.q_nonneg s i j, G.q_sum s i j⟩
  have h : ∀ s', |w s'| ≤ ‖w‖ := fun s' => by simpa using norm_le_pi_norm w s'
  exact abs_le.2 ⟨hm.le_avg fun s' => (abs_le.1 (h s')).1, hm.avg_le fun s' => (abs_le.1 (h s')).2⟩

/-- Shapley's operator. -/
noncomputable def shapley (t : ℝ) (w : S → ℝ) (s : S) : ℝ := matVal (G.stage t w s)

omit [Nonempty I] [Nonempty J] in
theorem exists_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ s i j, |G.g s i j| ≤ C := by
  refine ⟨∑ s, ∑ i, ∑ j, |G.g s i j|, by positivity, fun s i j => ?_⟩
  calc |G.g s i j| ≤ ∑ j, |G.g s i j| := Finset.single_le_sum (f := fun j => |G.g s i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i, ∑ j, |G.g s i j| := Finset.single_le_sum (f := fun i => ∑ j, |G.g s i j|) (fun _ _ => by positivity) (Finset.mem_univ i)
    _ ≤ _ := Finset.single_le_sum (f := fun s => ∑ i, ∑ j, |G.g s i j|) (fun _ _ => by positivity) (Finset.mem_univ s)

/-- Dependence of Shapley's operator on the discount rate and on the continuation. -/
theorem shapley_dist {C : ℝ} (C0 : 0 ≤ C) (hC : ∀ s i j, |G.g s i j| ≤ C) {t u : ℝ} (ht : t ≤ 1) (w w' : S → ℝ) :
    ‖shapley G t w - shapley G u w'‖ ≤ (1 - t) * ‖w - w'‖ + |t - u| * (C + ‖w'‖) := by
  have t1 : 0 ≤ 1 - t := by linarith
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun s => ?_
  rw [Real.norm_eq_abs]
  refine abs_matVal_sub_le fun i j => ?_
  have e : G.stage t w s i j - G.stage u w' s i j =
      (1 - t) * ∑ s', G.q s i j s' * (w - w') s' + (t - u) * (G.g s i j - ∑ s', G.q s i j s' * w' s') := by
    simp only [Game.stage, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg t1]; exact mul_le_mul_of_nonneg_left (q_avg G s i j _) t1
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (abs_sub _ _).trans (add_le_add (hC s i j) (q_avg G s i j _))

/-- Existence and uniqueness of the discounted value. -/
theorem shapley_fixed {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : ∃ v : S → ℝ, ∀ w, shapley G t w = w ↔ w = v := by
  obtain ⟨C, C0, hC⟩ := exists_bound G
  have ek : ((1 - t).toNNReal : ℝ) = 1 - t := Real.coe_toNNReal _ (by linarith)
  have hK : ContractingWith (1 - t).toNNReal (shapley G t) := by
    refine ⟨by rw [← NNReal.coe_lt_coe, ek, NNReal.coe_one]; linarith, LipschitzWith.of_dist_le_mul fun w w' => ?_⟩
    have := shapley_dist G C0 hC h1.le (u := t) w w'
    rw [sub_self, abs_zero, zero_mul, add_zero] at this
    rw [dist_eq_norm, dist_eq_norm, ek]; exact this
  exact ⟨hK.fixedPoint, fun w => ⟨fun h => hK.fixedPoint_unique h, fun h => h ▸ hK.fixedPoint_isFixedPt⟩⟩

end Shapley
end FiniteStochasticGame

namespace FiniteStochasticGame
open Filter Topology Matrix

section Det
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- `I - (1 - t) Q`. -/
def resolvent (t : ℝ) (Q : S → S → ℝ) : Matrix S S ℝ := of fun s u => (1 : Matrix S S ℝ) s u - (1 - t) * Q s u

/-- `I - (1 - t) Q` with column `k` replaced by `t b - z * (column k)`. Its determinant is
`det (I - (1 - t) Q) * (payoff from k - z)`. -/
def bordered (t z : ℝ) (k : S) (Q : S → S → ℝ) (b : S → ℝ) : Matrix S S ℝ :=
  of fun s u => if u = k then t * b s - z * ((1 : Matrix S S ℝ) s k - (1 - t) * Q s k)
    else (1 : Matrix S S ℝ) s u - (1 - t) * Q s u

theorem resolvent_mulVec (t : ℝ) (Q : S → S → ℝ) (w : S → ℝ) (s : S) :
    (resolvent t Q *ᵥ w) s = w s - (1 - t) * ∑ u, Q s u * w u := by
  have e : ∑ u, (1 : Matrix S S ℝ) s u * w u = w s := by
    have := congrFun (one_mulVec w) s
    simpa [mulVec, dotProduct] using this
  simp only [resolvent, mulVec, dotProduct, of_apply]
  calc ∑ u, ((1 : Matrix S S ℝ) s u - (1 - t) * Q s u) * w u
      = ∑ u, ((1 : Matrix S S ℝ) s u * w u - (1 - t) * (Q s u * w u)) := Finset.sum_congr rfl fun u _ => by ring
    _ = _ := by rw [Finset.sum_sub_distrib, e, Finset.mul_sum]

theorem cramer_mulVec (M : Matrix S S ℝ) (w : S → ℝ) : cramer M (M *ᵥ w) = M.det • w := by
  rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]

theorem det_bordered (t z : ℝ) (k : S) (Q : S → S → ℝ) (b w : S → ℝ) :
    (bordered t z k Q b).det = (w k - z) * (resolvent t Q).det -
      cramer (resolvent t Q) (resolvent t Q *ᵥ w - t • b) k := by
  have e : bordered t z k Q b = (resolvent t Q).updateCol k (t • b - z • (resolvent t Q *ᵥ Pi.single k 1)) := by
    ext s u
    by_cases h : u = k
    · subst h
      simp [bordered, resolvent]
    · simp [bordered, resolvent, h]
  rw [e, ← cramer_apply, map_sub, map_sub, map_smul, map_smul, cramer_mulVec, cramer_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
  ring

variable {Q : S → S → ℝ} (hQ : ∀ s, Mixed (Q s))
include hQ

theorem resolvent_min {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) {w : S → ℝ}
    (h : ∀ s, 0 ≤ (resolvent t Q *ᵥ w) s) : ∀ s, 0 ≤ w s := by
  intro s
  haveI : Nonempty S := ⟨s⟩
  obtain ⟨m, hm⟩ := Finite.exists_min w
  have h2 := h m
  rw [resolvent_mulVec] at h2
  have h3 := mul_le_mul_of_nonneg_left ((hQ m).le_avg hm) (by linarith : 0 ≤ 1 - t)
  have : 0 ≤ t * w m := by linarith
  exact (nonneg_of_mul_nonneg_right this h0).trans (hm s)

theorem resolvent_det_ne {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : (resolvent t Q).det ≠ 0 := by
  intro h
  obtain ⟨w, hw, e⟩ := exists_mulVec_eq_zero_iff.2 h
  refine hw (funext fun s => le_antisymm ?_ ?_)
  · have := resolvent_min hQ h0 h1 (w := -w) (fun s => by rw [mulVec_neg, e]; simp) s
    simpa using this
  · exact resolvent_min hQ h0 h1 (fun s => by rw [e]; simp) s

theorem resolvent_det_pos {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : 0 < (resolvent t Q).det := by
  by_contra H
  have hc : Continuous fun u : ℝ => (resolvent u Q).det := by
    refine Continuous.matrix_det (continuous_matrix fun s u => ?_)
    simp only [resolvent, of_apply]; fun_prop
  have e1 : (resolvent 1 Q).det = 1 := by
    have : resolvent 1 Q = 1 := by ext s u; simp [resolvent]
    rw [this, det_one]
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc h1 hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨not_lt.1 H, by rw [e1]; exact zero_le_one⟩)
  exact resolvent_det_ne hQ (h0.trans_le hu.1) hu.2 e

theorem cramer_nonneg {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) {b : S → ℝ} (hb : ∀ s, 0 ≤ b s) (k : S) :
    0 ≤ cramer (resolvent t Q) b k := by
  refine resolvent_min hQ h0 h1 (fun s => ?_) k
  rw [mulVec_cramer]
  exact mul_nonneg (resolvent_det_pos hQ h0 h1).le (hb s)

theorem bordered_nonpos {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) {b w : S → ℝ} (k : S)
    (h : ∀ s, t * b s + (1 - t) * ∑ u, Q s u * w u ≤ w s) : (bordered t (w k) k Q b).det ≤ 0 := by
  rw [det_bordered t _ k Q b w, sub_self, zero_mul, zero_sub, neg_nonpos]
  refine cramer_nonneg hQ h0 h1 (fun s => ?_) k
  rw [Pi.sub_apply, resolvent_mulVec, Pi.smul_apply, smul_eq_mul]
  linarith [h s]

theorem bordered_pos {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) {b w : S → ℝ} (k : S)
    (h : ∀ s, w s ≤ t * b s + (1 - t) * ∑ u, Q s u * w u) {z : ℝ} (hz : z < w k) :
    0 < (bordered t z k Q b).det := by
  rw [det_bordered t _ k Q b w]
  have h2 := cramer_nonneg hQ h0 h1 (b := -(resolvent t Q *ᵥ w - t • b)) (fun s => by
    rw [Pi.neg_apply, Pi.sub_apply, resolvent_mulVec, Pi.smul_apply, smul_eq_mul]
    linarith [h s]) k
  rw [map_neg, Pi.neg_apply] at h2
  have := mul_pos (sub_pos.2 hz) (resolvent_det_pos hQ h0 h1)
  linarith
end Det

section Average
variable {S K : Type*} [Fintype S] [DecidableEq S] [Fintype K]

/-- Averaging over pure stationary choices, with product weights, averages the rows. -/
theorem sum_det_rows [DecidableEq K] (y : S → K → ℝ) (R : S → K → S → ℝ) :
    ∑ c : S → K, (∏ s, y s (c s)) * (of fun s u => R s (c s) u).det =
      (of fun s u => ∑ k, y s k * R s k u).det := by
  have h := (detRowAlternating (n := S) (R := ℝ)).toMultilinearMap.map_sum (fun s k => y s k • R s k)
  have e : (of fun s u => ∑ k, y s k * R s k u) = fun s => ∑ k, y s k • R s k := by
    ext s u; simp [Finset.sum_apply]
  rw [e]
  refine Eq.trans ?_ h.symm
  refine Finset.sum_congr rfl fun c _ => ?_
  exact ((detRowAlternating (n := S) (R := ℝ)).toMultilinearMap.map_smul_univ (fun s => y s (c s))
    (fun s => R s (c s))).symm

theorem sum_bordered [DecidableEq K] {y : S → K → ℝ} (hy : ∀ s, Mixed (y s)) (t z : ℝ) (k : S)
    (q : S → K → S → ℝ) (g : S → K → ℝ) :
    ∑ c : S → K, (∏ s, y s (c s)) * (bordered t z k (fun s => q s (c s)) (fun s => g s (c s))).det =
      (bordered t z k (fun s u => ∑ j, y s j * q s j u) (fun s => ∑ j, y s j * g s j)).det := by
  have h := sum_det_rows y fun s j u => if u = k then t * g s j - z * ((1 : Matrix S S ℝ) s k - (1 - t) * q s j k)
    else (1 : Matrix S S ℝ) s u - (1 - t) * q s j u
  refine h.trans (congrArg det ?_)
  ext s u
  have e : ∀ c : ℝ, ∑ j, y s j * c = c := fun c => by rw [← Finset.sum_mul, (hy s).2, one_mul]
  by_cases hu : u = k
  · simp only [bordered, of_apply, hu, ite_true]
    calc ∑ j, y s j * (t * g s j - z * ((1 : Matrix S S ℝ) s k - (1 - t) * q s j k))
        = ∑ j, (t * (y s j * g s j) - y s j * (z * (1 : Matrix S S ℝ) s k) + z * (1 - t) * (y s j * q s j k)) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e]; ring
  · simp only [bordered, of_apply, hu, ite_false]
    calc ∑ j, y s j * ((1 : Matrix S S ℝ) s u - (1 - t) * q s j u)
        = ∑ j, (y s j * (1 : Matrix S S ℝ) s u - (1 - t) * (y s j * q s j u)) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, e]

theorem mixed_avg {y : K → ℝ} (hy : Mixed y) {q : K → S → ℝ} (hq : ∀ k, Mixed (q k)) :
    Mixed fun u => ∑ k, y k * q k u := by
  refine ⟨fun u => Finset.sum_nonneg fun k _ => mul_nonneg (hy.1 k) ((hq k).1 u), ?_⟩
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, (hq _).2, mul_one, hy.2]

omit [DecidableEq S] in
theorem avg_stage {y : K → ℝ} (t : ℝ) (q : K → S → ℝ) (g : K → ℝ) (w : S → ℝ) :
    ∑ k, y k * (t * g k + (1 - t) * ∑ u, q k u * w u) =
      t * ∑ k, y k * g k + (1 - t) * ∑ u, (∑ k, y k * q k u) * w u := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => by ring
end Average

section Main
variable {S I J : Type*} [Fintype S] [DecidableEq S] [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
  (G : Game S I J)

/-- The auxiliary matrix, indexed by pure stationary strategies. -/
def aux (t : ℝ) (k : S) (z : ℝ) : Matrix (S → I) (S → J) ℝ :=
  of fun a b => (bordered t z k (fun s => G.q s (a s) (b s)) (fun s => G.g s (a s) (b s))).det

theorem aux_minor {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {v : S → ℝ} (hv : shapley G t v = v) (k : S) :
    ∃ r : Fin (Fintype.card (S → I) + 1), ∃ (a : Fin r → S → I) (b : Fin r → S → J),
      ((aux G t k (v k)).submatrix a b).det = 0 ∧ ∃ z, ((aux G t k z).submatrix a b).det ≠ 0 := by
  classical
  have sad := fun s => matVal_saddle (G.stage t v s)
  choose x y hx hy hx1 hy1 using sad
  have ev : ∀ s, matVal (G.stage t v s) = v s := fun s => congrFun hv s
  simp only [ev] at hx1 hy1
  have hq : ∀ s i j, Mixed (G.q s i j) := fun s i j => ⟨G.q_nonneg s i j, G.q_sum s i j⟩
  have py : ∀ c : S → J, 0 ≤ ∏ s, y s (c s) := fun c => Finset.prod_nonneg fun s _ => (hy s).1 _
  have px : ∀ c : S → I, 0 ≤ ∏ s, x s (c s) := fun c => Finset.prod_nonneg fun s _ => (hx s).1 _
  refine exists_minor (fun z => aux G t k z) ?_ (y := fun c => ∏ s, y s (c s)) py ?_ ?_ ?_
  · intro a b
    simp only [aux, of_apply]
    refine Continuous.matrix_det (continuous_matrix fun s u => ?_)
    simp only [bordered, of_apply]
    split_ifs <;> fun_prop
  · intro h
    have h2 : ∑ c : S → J, ∏ s, y s (c s) = 1 := by
      have := Finset.prod_univ_sum (fun _ : S => (Finset.univ : Finset J)) (fun s j => y s j)
      rw [Fintype.piFinset_univ] at this
      rw [← this]; simp [(hy _).2]
    have h3 : ∑ c : S → J, ∏ s, y s (c s) = 0 := Finset.sum_eq_zero fun c _ => congrFun h c
    linarith
  · intro a
    have h := sum_bordered hy t (v k) k (fun s j => G.q s (a s) j) (fun s j => G.g s (a s) j)
    calc ∑ c, aux G t k (v k) a c * ∏ s, y s (c s) = _ :=
          (Finset.sum_congr rfl fun c _ => mul_comm _ _).trans h
      _ ≤ 0 := by
          refine bordered_nonpos (fun s => mixed_avg (hy s) fun j => hq s (a s) j) h0 h1.le k fun s => ?_
          have := hy1 s (a s)
          simp only [Game.stage] at this
          rwa [avg_stage] at this
  · intro z hz u hu hu0
    by_contra H
    push Not at H
    have h := fun b : S → J => sum_bordered hx t z k (fun s i => G.q s i (b s)) (fun s i => G.g s i (b s))
    have hp : ∀ b : S → J, 0 < ∑ c, (∏ s, x s (c s)) * aux G t k z c b := by
      intro b
      refine lt_of_lt_of_eq ?_ (h b).symm
      refine bordered_pos (fun s => mixed_avg (hx s) fun i => hq s i (b s)) h0 h1.le k (fun s => ?_) hz
      have := hx1 s (b s)
      simp only [Game.stage] at this
      rwa [avg_stage] at this
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hu0
    have hb' : 0 < u b := lt_of_le_of_ne (hu b) (Ne.symm hb)
    have pos : 0 < ∑ b, u b * ∑ c, (∏ s, x s (c s)) * aux G t k z c b :=
      Finset.sum_pos' (fun b _ => mul_nonneg (hu b) (hp b).le) ⟨b, Finset.mem_univ _, mul_pos hb' (hp b)⟩
    rw [swap_avg (fun c b => aux G t k z c b) (fun c => ∏ s, x s (c s)) u] at pos
    refine absurd pos (not_lt.2 (Finset.sum_nonpos fun c _ => mul_nonpos_of_nonneg_of_nonpos (px c) ?_))
    refine le_trans (le_of_eq ?_) (H c)
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- The entries of the auxiliary matrix, as polynomials in `z` over polynomials in `t`. -/
noncomputable def auxP (k : S) (a : S → I) (b : S → J) : Polynomial (Polynomial ℝ) :=
  Matrix.det (of fun s u =>
    if u = k then Polynomial.C (Polynomial.X * Polynomial.C (G.g s (a s) (b s))) -
        Polynomial.X * Polynomial.C (Polynomial.C ((1 : Matrix S S ℝ) s k) - (1 - Polynomial.X) * Polynomial.C (G.q s (a s) (b s) k))
      else Polynomial.C (Polynomial.C ((1 : Matrix S S ℝ) s u) - (1 - Polynomial.X) * Polynomial.C (G.q s (a s) (b s) u)))

/-- Evaluation at `(t, z)`. -/
noncomputable def ev (t z : ℝ) : Polynomial (Polynomial ℝ) →+* ℝ :=
  (Polynomial.evalRingHom t).comp (Polynomial.evalRingHom (Polynomial.C z))

omit [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] in
theorem ev_auxP (t z : ℝ) (k : S) (a : S → I) (b : S → J) : ev t z (auxP G k a b) = aux G t k z a b := by
  rw [auxP, RingHom.map_det]
  simp only [aux, of_apply]
  congr 1
  ext s u
  simp only [RingHom.mapMatrix_apply, map_apply, of_apply, bordered]
  split_ifs <;>
    simp only [ev, RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]

/-- **Theorem (Bewley and Kohlberg).** In a finite zero-sum stochastic game with real data, the
discounted values converge as the discount rate goes to 0. -/
theorem limit_of_fixed_points {v : ℝ → S → ℝ} (hv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, shapley G t (v t) = v t) (k : S) :
    ∃ L, Tendsto (fun t => v t k) (𝓝[>] 0) (𝓝 L) := by
  classical
  obtain ⟨C, C0, hC⟩ := exists_bound G
  have bd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖v t‖ ≤ C := by
    intro t ht
    have h := shapley_dist G C0 hC (t := t) (u := 1) ht.2.le (v t) 0
    have z : shapley G 1 (0 : S → ℝ) = shapley G 1 0 := rfl
    have h2 : ∀ s, |v t s| ≤ t * C + (1 - t) * ‖v t‖ := by
      intro s
      rw [← congrFun (hv t ht) s]
      have := abs_matVal_sub_le (A := G.stage t (v t) s) (B := fun _ _ => 0) (c := t * C + (1 - t) * ‖v t‖) (fun i j => by
        rw [sub_zero]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos ht.1]; exact mul_le_mul_of_nonneg_left (hC s i j) ht.1.le
        · rw [abs_mul, abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t)]
          exact mul_le_mul_of_nonneg_left (q_avg G s i j _) (by linarith [ht.2]))
      rwa [matVal_zero, sub_zero] at this
    have h3 : ‖v t‖ ≤ t * C + (1 - t) * ‖v t‖ :=
      (pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg ht.1.le C0) (mul_nonneg (by linarith [ht.2]) (norm_nonneg _)))).2
        fun s => by rw [Real.norm_eq_abs]; exact h2 s
    have : t * ‖v t‖ ≤ t * C := by linarith
    exact le_of_mul_le_mul_left this ht.1
  have cont : ContinuousOn (fun t => v t k) (Set.Ioo 0 1) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    have key : ∀ᶠ u in 𝓝 t, dist (v u k) (v t k) ≤ |t - u| * (2 * C) / t := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      have h := shapley_dist G C0 hC (t := t) (u := u) ht.2.le (v t) (v u)
      rw [hv t ht, hv u hu] at h
      have h2 : |t - u| * (C + ‖v u‖) ≤ |t - u| * (2 * C) :=
        mul_le_mul_of_nonneg_left (by linarith [bd u hu]) (abs_nonneg _)
      have h3 : ‖v t - v u‖ * t ≤ |t - u| * (2 * C) := by linarith
      rw [dist_comm]
      refine le_trans ?_ ((le_div_iff₀ ht.1).2 h3)
      rw [Real.dist_eq]
      simpa using norm_le_pi_norm (v t - v u) k
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) key ?_)
    have : Continuous fun u : ℝ => |t - u| * (2 * C) / t := by fun_prop
    have h := this.tendsto t
    simpa using h
  let ι := Σ r : Fin (Fintype.card (S → I) + 1), (Fin r → S → I) × (Fin r → S → J)
  let P : ι → Polynomial (Polynomial ℝ) := fun c => (Matrix.of fun i j => auxP G k (c.2.1 i) (c.2.2 j)).det
  have eP : ∀ (c : ι) (t z : ℝ), ev t z (P c) = ((aux G t k z).submatrix c.2.1 c.2.2).det := by
    intro c t z
    simp only [P]
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [ev_auxP]
  refine limit_of_polynomials P (C := C) cont (fun t ht => ?_) fun t ht => ?_
  · exact le_trans (by simpa using norm_le_pi_norm (v t) k) (bd t ht)
  · obtain ⟨r, a, b, h1, z, h2⟩ := aux_minor G ht.1 ht.2 (hv t ht) k
    refine ⟨⟨r, a, b⟩, fun h => h2 ?_, ?_⟩
    · rw [← eP ⟨r, a, b⟩ t z, h, map_zero]
    · have := eP ⟨r, a, b⟩ t (v t k)
      rw [h1] at this
      exact this

end Main

section Perturbation
variable {S I J : Type*} [Fintype S] [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

/-- Two games with the same transitions and payoffs within `e` have discounted values within `e`,
at every discount rate. -/
theorem fixed_point_dist {G G' : Game S I J} {e t : ℝ} (hq : G.q = G'.q)
    (hg : ∀ s i j, |G.g s i j - G'.g s i j| ≤ e) (h0 : 0 < t) (h1 : t < 1) {v v' : S → ℝ}
    (hv : shapley G t v = v) (hv' : shapley G' t v' = v') (s : S) : |v s - v' s| ≤ e := by
  have t1 : 0 ≤ 1 - t := by linarith
  have e0 : 0 ≤ e := (abs_nonneg _).trans (hg s (Classical.arbitrary I) (Classical.arbitrary J))
  have key : ∀ s, |v s - v' s| ≤ t * e + (1 - t) * ‖v - v'‖ := by
    intro s
    rw [← congrFun hv s, ← congrFun hv' s]
    refine abs_matVal_sub_le fun i j => ?_
    have eq : G.stage t v s i j - G'.stage t v' s i j =
        t * (G.g s i j - G'.g s i j) + (1 - t) * ∑ s', G.q s i j s' * (v - v') s' := by
      simp only [Game.stage, ← hq, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [eq]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos h0]; exact mul_le_mul_of_nonneg_left (hg s i j) h0.le
    · rw [abs_mul, abs_of_nonneg t1]; exact mul_le_mul_of_nonneg_left (q_avg G s i j _) t1
  have h : ‖v - v'‖ ≤ t * e + (1 - t) * ‖v - v'‖ :=
    (pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg h0.le e0) (mul_nonneg t1 (norm_nonneg _)))).2
      fun s => by rw [Real.norm_eq_abs]; exact key s
  have h' : ‖v - v'‖ ≤ e := le_of_mul_le_mul_left (by linarith : t * ‖v - v'‖ ≤ t * e) h0
  calc |v s - v' s| ≤ ‖v - v'‖ := by simpa using norm_le_pi_norm (v - v') s
    _ ≤ e := h'

/-- `limit_of_fixed_points` for a family that is a fixed point only for small discount rates. -/
theorem limit_of_fixed_points_near (G : Game S I J) {d : ℝ} (hd : 0 < d) {v : ℝ → S → ℝ}
    (hv : ∀ t ∈ Set.Ioo (0 : ℝ) d, shapley G t (v t) = v t) (k : S) :
    ∃ L, Tendsto (fun t => v t k) (𝓝[>] 0) (𝓝 L) := by
  classical
  have h : ∀ t : ℝ, ∃ w : S → ℝ, t ∈ Set.Ioo (0 : ℝ) 1 → shapley G t w = w ∧ (t < d → w = v t) := by
    intro t
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
    · obtain ⟨w, hw⟩ := shapley_fixed G ht.1 ht.2
      exact ⟨w, fun _ => ⟨(hw w).2 rfl, fun htd => ((hw (v t)).1 (hv t ⟨ht.1, htd⟩)).symm⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose w hw using h
  obtain ⟨L, hL⟩ := limit_of_fixed_points G (v := w) (fun t ht => (hw t ht).1) k
  refine ⟨L, hL.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hd one_pos)] with t ht
  have := lt_min_iff.1 ht.2
  rw [(hw t ⟨ht.1, this.2⟩).2 this.1]

end Perturbation

/-- The agreed statement. -/
theorem limitStatement : LimitStatement := by
  classical
  intro S I J _ _ _ _ _ G
  have h := fun t : ℝ => fun ht : t ∈ Set.Ioo (0 : ℝ) 1 => shapley_fixed G ht.1 ht.2
  let v : ℝ → S → ℝ := fun t => if ht : t ∈ Set.Ioo (0 : ℝ) 1 then (h t ht).choose else 0
  have hv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, shapley G t w = w ↔ w = v t := by
    intro t ht w
    have e : v t = (h t ht).choose := by simp only [v]; exact dite_eq_left ht
    rw [e]; exact (h t ht).choose_spec w
  refine ⟨v, fun t ht w => ?_, fun s => limit_of_fixed_points G (fun t ht => (hv t ht _).2 rfl) s⟩
  rw [← hv t ht w]
  exact ⟨fun h => funext h, fun h s => congrFun h s⟩

end FiniteStochasticGame
