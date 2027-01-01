import research.SequentialTruncation.StableCone

/-! A cap on a symmetric block keeps the cone property, for any cap. -/

namespace Trunc.Cone

open scoped BigOperators Topology Nat
open Filter Polynomial

/-! ### One variable: signs of Taylor sums when the last zeros are ordered -/

/-- Taylor sum at `0` with `i` terms of the `k`-th function. -/
noncomputable def Tay (U : ℕ → ℝ → ℝ) (k i : ℕ) (x : ℝ) : ℝ := ∑ j ∈ Finset.range i, U (k + j) 0 * x ^ j / (j ! : ℝ)

lemma Tay_zero_right (U : ℕ → ℝ → ℝ) (k i : ℕ) : Tay U k (i + 1) 0 = U k 0 := by
  unfold Tay
  rw [Finset.sum_range_succ']
  simp

lemma hasDerivAt_Tay (U : ℕ → ℝ → ℝ) (k i : ℕ) (x : ℝ) :
    HasDerivAt (Tay U k (i + 1)) (Tay U (k + 1) i x) x := by
  have h : Tay U k (i + 1) = fun x => (∑ j ∈ Finset.range i, U (k + (j + 1)) 0 * x ^ (j + 1) / ((j + 1)! : ℝ)) + U k 0 := by
    funext x; unfold Tay; rw [Finset.sum_range_succ']; simp
  rw [h]
  unfold Tay
  refine HasDerivAt.add_const _ (HasDerivAt.fun_sum fun j _ => ?_)
  have h1 := ((hasDerivAt_pow (j + 1) x).const_mul (U (k + (j + 1)) 0)).div_const ((j + 1)! : ℝ)
  convert h1 using 1
  rw [Nat.factorial_succ, show k + 1 + j = k + (j + 1) by ring]
  have : (j ! : ℝ) ≠ 0 := by positivity
  have : ((j : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

section oneVar

variable {U : ℕ → ℝ → ℝ} (hU : ∀ k x, HasDerivAt (U k) (U (k + 1) x) x)
include hU

/-- The Taylor remainder is positive when the next derivative is. -/
lemma remainder_pos : ∀ (i k : ℕ), (∀ x, 0 < x → x ≤ 1 → 0 < U (k + i) x) →
    ∀ x, 0 < x → x ≤ 1 → 0 < U k x - Tay U k i x := by
  intro i
  induction i with
  | zero => intro k h x h0 h1; simpa [Tay] using h x h0 h1
  | succ i ih =>
    intro k h x h0 h1
    have hd : ∀ x, HasDerivAt (fun x => U k x - Tay U k (i + 1) x) (U (k + 1) x - Tay U (k + 1) i x) x :=
      fun x => (hU k x).sub (hasDerivAt_Tay U k i x)
    have hpos := ih (k + 1) (fun x h0 h1 => by rw [show k + 1 + i = k + (i + 1) by ring]; exact h x h0 h1)
    have hmono : StrictMonoOn (fun x => U k x - Tay U k (i + 1) x) (Set.Icc 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (fun x _ => (hd x).continuousAt.continuousWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hd x).deriv]; exact hpos x hx.1 hx.2.le
    have h2 := hmono ⟨le_rfl, zero_le_one⟩ ⟨h0.le, h1⟩ h0
    simpa [Tay_zero_right] using h2

/-- With ordered zeros `r (k+1) ≤ r k` the Taylor sums are negative at `1`. -/
lemma tay_neg {m : ℕ} (hpos : ∀ x, 0 < x → x ≤ 1 → 0 < U (m + 1) x) {r : ℕ → ℝ}
    (hr0 : ∀ k ≤ m, 0 < r k) (hr1 : ∀ k ≤ m, r k < 1) (hr : ∀ k ≤ m, U k (r k) = 0)
    (hord : ∀ k < m, r (k + 1) ≤ r k) : Tay U 0 (m + 1) 1 < 0 := by
  have step : ∀ i k, k + i = m → (∀ x, r k ≤ x → x ≤ 1 → Tay U (k + 1) i x ≤ 0) →
      ∀ x, r k ≤ x → x ≤ 1 → Tay U k (i + 1) x < 0 := by
    intro i k hk hprev x hx hx1
    have h1 : Tay U k (i + 1) (r k) < 0 := by
      have := remainder_pos hU (i + 1) k (fun x h0 h1 => by
        rw [show k + (i + 1) = m + 1 by omega]; exact hpos x h0 h1) (r k) (hr0 k (by omega)) (hr1 k (by omega)).le
      rw [hr k (by omega)] at this; linarith
    have hanti : AntitoneOn (Tay U k (i + 1)) (Set.Icc (r k) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x _ => (hasDerivAt_Tay U k i x).continuousAt.continuousWithinAt)
        (fun x _ => (hasDerivAt_Tay U k i x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hasDerivAt_Tay U k i x).deriv]; exact hprev x hx.1.le hx.2.le
    exact (hanti ⟨le_rfl, hx.trans hx1⟩ ⟨hx, hx1⟩ hx).trans_lt h1
  have key : ∀ i k, k + i = m → ∀ x, r k ≤ x → x ≤ 1 → Tay U k (i + 1) x < 0 := by
    intro i
    induction i with
    | zero => intro k hk; exact step 0 k hk fun x _ _ => by simp [Tay]
    | succ i ih =>
      intro k hk
      exact step (i + 1) k hk fun x hx hx1 => (ih (k + 1) (by omega) x ((hord k (by omega)).trans hx) hx1).le
  exact key m 0 (by omega) 1 (hr1 0 (by omega)).le le_rfl

/-- **The sign lemma for chains.** -/
lemma chain_sums {n τ : ℕ} (hn : ∀ k, n < k → U k 0 = 0) {Pos : ℕ → ℝ → Prop}
    (h1 : ∀ k ≤ n, ∀ z, Pos k z → 0 < U k z) (h2 : ∀ k < n, ∀ z, Pos k z → Pos (k + 1) z)
    (h2n : ∀ z, 0 < z → z ≤ 1 → Pos n z)
    (h3 : ∀ k ≤ n, (¬ ∀ z, 0 < z → z ≤ 1 → Pos k z) →
      ∃ r, 0 < r ∧ r < 1 ∧ U k r = 0 ∧ ∀ z, r < z → z ≤ 1 → Pos k z)
    (hg : ∀ l, τ ≤ l → 0 ≤ Tay U 0 (l + 1) 1) (hτ : 0 < Tay U 0 (τ + 1) 1) :
    ∀ l, τ ≤ l → 0 < Tay U 0 (l + 1) 1 := by
  classical
  have hex : ∃ M, M ≤ n ∧ ∀ z, 0 < z → z ≤ 1 → Pos M z := ⟨n, le_rfl, h2n⟩
  obtain ⟨M, ⟨hMn, hM⟩, hmin⟩ : ∃ M, (M ≤ n ∧ ∀ z, 0 < z → z ≤ 1 → Pos M z) ∧
      ∀ k < M, ¬ (k ≤ n ∧ ∀ z, 0 < z → z ≤ 1 → Pos k z) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hall : ∀ k, M ≤ k → k ≤ n → ∀ z, 0 < z → z ≤ 1 → Pos k z := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; exact hM
    | succ k _ ih => intro hkn z h0 h1'; exact h2 k (by omega) z (ih (by omega) z h0 h1')
  have hMτ : M ≤ τ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    have hz : ∀ k, ∃ r, k ≤ m → 0 < r ∧ r < 1 ∧ U k r = 0 ∧ ∀ z, r < z → z ≤ 1 → Pos k z := by
      intro k
      by_cases hk : k ≤ m
      · obtain ⟨r, hr⟩ := h3 k (by omega) fun h => hmin k (by omega) ⟨by omega, h⟩
        exact ⟨r, fun _ => hr⟩
      · exact ⟨0, fun h => absurd h hk⟩
    choose r hr using hz
    have := tay_neg hU (m := m) (fun x h0 hx => h1 _ hMn x (hM x h0 hx)) (r := r)
      (fun k hk => (hr k hk).1) (fun k hk => (hr k hk).2.1) (fun k hk => (hr k hk).2.2.1) (fun k hk => by
        by_contra hlt
        push Not at hlt
        obtain ⟨_, e2, e3, _⟩ := hr (k + 1) (by omega)
        have := h1 (k + 1) (by omega) _ (h2 k (by omega) _ ((hr k (by omega)).2.2.2 _ hlt e2.le))
        rw [e3] at this; exact lt_irrefl _ this)
    exact absurd (hg m (by omega)) (not_le.mpr this)
  have hU0 : ∀ k, M ≤ k → 0 ≤ U k 0 := by
    intro k hk
    by_cases hkn : k ≤ n
    · refine ge_of_tendsto ((hU k 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with z hz
      exact (h1 k hkn z (hall k hk hkn z hz.1 hz.2)).le
    · rw [hn k (by omega)]
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => exact hτ
  | succ l hl ih =>
    have : Tay U 0 (l + 1 + 1) 1 = Tay U 0 (l + 1) 1 + U (l + 1) 0 / ((l + 1)! : ℝ) := by
      unfold Tay; rw [Finset.sum_range_succ]; simp
    rw [this]
    exact add_pos_of_pos_of_nonneg ih (div_nonneg (hU0 _ (by omega)) (by positivity))

end oneVar

/-! ### The cap step -/

variable {ι : Type*} [DecidableEq ι]

/-- Coefficients depend on the block `T` only through the number of its marks. -/
def SymOn (N T : Finset ι) (a : Finset ι → ℝ) : Prop :=
  ∀ S ⊆ N \ T, ∀ Q ⊆ T, ∀ Q' ⊆ T, Q.card = Q'.card → a (S ∪ Q) = a (S ∪ Q')

/-- The polynomial `∑ C(n-k, j) ε (j+k) X^j`. -/
noncomputable def Qp (n : ℕ) (ε : ℕ → ℝ) (k : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1), monomial j (((n - k).choose j : ℝ) * ε (j + k))

lemma coeff_Qp (n : ℕ) (ε : ℕ → ℝ) (k j : ℕ) : (Qp n ε k).coeff j = ((n - k).choose j : ℝ) * ε (j + k) := by
  unfold Qp
  rw [finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma derivative_Qp (n : ℕ) (ε : ℕ → ℝ) {k : ℕ} (hk : k < n) :
    derivative (Qp n ε k) = C ((n - k : ℕ) : ℝ) * Qp n ε (k + 1) := by
  ext j
  rw [coeff_derivative, coeff_C_mul, coeff_Qp, coeff_Qp]
  obtain ⟨d, hd⟩ : ∃ d, n - k = d + 1 := ⟨n - k - 1, by omega⟩
  rw [hd, show n - (k + 1) = d by omega, show j + 1 + k = j + (k + 1) by ring]
  have h : ((d : ℝ) + 1) * (d.choose j : ℝ) = ((d + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq d j
  push_cast
  linear_combination -ε (j + (k + 1)) * h

lemma iterate_Qp (n : ℕ) (ε : ℕ → ℝ) : ∀ k ≤ n,
    derivative^[k] (Qp n ε 0) = C (n.descFactorial k : ℝ) * Qp n ε k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', ih (by omega), derivative_C_mul, derivative_Qp n ε (by omega),
      ← mul_assoc, ← C_mul, Nat.descFactorial_succ]
    push_cast
    ring_nf

lemma iterate_Qp_zero (n : ℕ) (ε : ℕ → ℝ) (j : ℕ) :
    (derivative^[j] (Qp n ε 0)).eval 0 / (j ! : ℝ) = (Qp n ε 0).coeff j := by
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]
  have : (j ! : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Any cap on a symmetric block keeps the cone property.** -/
theorem Good.cap {N T : Finset ι} {a : Finset ι → ℝ} (hg : Good N a) (ha : ∀ S ⊆ N, 0 < a S)
    (hTN : T ⊆ N) (hsym : SymOn N T a) (τ : ℕ) : Good (N \ T) (capT T τ a) := by
  classical
  refine good_of_step fun W hW v hv hvW y h0 hnn => ?_
  obtain ⟨hvN, hvT⟩ := Finset.mem_sdiff.mp hv
  have hWN : W ⊆ N := hW.trans Finset.sdiff_subset
  have hWT : Disjoint W T := Finset.disjoint_of_subset_left hW Finset.sdiff_disjoint
  set n := T.card with hn
  let j : ℝ → (ι → ℝ) → ι → ℝ := fun t z i => if i ∈ T then t else z i
  let P : ℕ → Finset ι := fun k => if hk : k ≤ T.card then
    Classical.choose (Finset.exists_subset_card_eq hk) else ∅
  have hP : ∀ k, k ≤ T.card → P k ⊆ T ∧ (P k).card = k := fun k hk => by
    dsimp only [P]; rw [dite_eq_left hk]; exact Classical.choose_spec (Finset.exists_subset_card_eq hk)
  let ε : (ι → ℝ) → ℕ → ℝ := fun z k => ev ((N \ T) \ W) (fun X => a (W ∪ (X ∪ P k))) z
  have hε : ∀ z, ∀ Q ⊆ T, ev ((N \ T) \ W) (fun X => a (W ∪ (X ∪ Q))) z = ε z Q.card := by
    intro z Q hQ
    refine ev_congr (fun X hX => ?_) fun _ _ => rfl
    have hk := Finset.card_le_card hQ
    rw [← Finset.union_assoc, ← Finset.union_assoc]
    exact hsym _ (Finset.union_subset hW (hX.trans Finset.sdiff_subset)) Q hQ _ (hP _ hk).1 (hP _ hk).2.symm
  let q : (ι → ℝ) → ℝ[X] := fun z => Qp n (ε z) 0
  -- derivatives on the diagonal of the block
  have hval : ∀ z t k, ∀ A ⊆ T, A.card = k → pd N a (W ∪ A) (j t z) = (Qp n (ε z) k).eval t := by
    intro z t k A hA hAk
    have hkn : k ≤ n := hAk ▸ Finset.card_le_card hA
    have hset : N \ (W ∪ A) = (N \ T) \ W ∪ (T \ A) := by
      ext x
      have h1 := @hTN x
      have h2 := @hA x
      have h3 : x ∈ W → x ∉ T := fun h => Finset.disjoint_left.mp hWT h
      simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    have hd : Disjoint ((N \ T) \ W) (T \ A) := Finset.disjoint_of_subset_left Finset.sdiff_subset
      (Finset.disjoint_of_subset_right Finset.sdiff_subset Finset.sdiff_disjoint)
    have hterm : ∀ B ∈ (T \ A).powerset, (∏ i ∈ B, j t z i) *
        ev ((N \ T) \ W) (fun X => a (W ∪ A ∪ (X ∪ B))) (j t z) = t ^ B.card * ε z (B.card + k) := by
      intro B hB
      have hB' := Finset.mem_powerset.mp hB
      have hBT : B ⊆ T := hB'.trans Finset.sdiff_subset
      have hBA : Disjoint B A := Finset.disjoint_of_subset_left hB' Finset.sdiff_disjoint
      rw [Finset.prod_congr rfl fun i hi => ite_eq_left (hBT hi), Finset.prod_const,
        ← hAk, ← Finset.card_union_of_disjoint hBA, ← hε z _ (Finset.union_subset hBT hA)]
      congr 1
      refine ev_congr (fun X _ => ?_) fun i hi =>
        ite_eq_right (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2
      congr 1; ext x; simp only [Finset.mem_union]; tauto
    unfold pd
    rw [hset, ev_split hd, Finset.sum_congr rfl hterm,
      Finset.sum_powerset_apply_card (fun i => t ^ i * ε z (i + k)), Finset.card_sdiff_of_subset hA, hAk]
    unfold Qp
    rw [eval_finsetSum]
    have hsub : Finset.range (n - k + 1) ⊆ Finset.range (n + 1) := Finset.range_subset_range.mpr (by omega)
    rw [Finset.sum_subset hsub fun i _ hi => by
      rw [Nat.choose_eq_zero_of_lt (by simpa using hi), zero_smul]]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_monomial, nsmul_eq_mul]; ring
  have hval0 : ∀ z t, pd N a W (j t z) = (q z).eval t := fun z t => by
    have := hval z t 0 ∅ (Finset.empty_subset _) Finset.card_empty
    rwa [Finset.union_empty] at this
  -- partial sums
  have hG : ∀ z l, Signs.G (q z) l = pd (N \ T) (capT T l a) W z := by
    intro z l
    rw [pd_capT, Finset.sum_congr rfl fun Q hQ => by rw [hε z Q (Finset.mem_powerset.mp hQ)],
      Finset.sum_powerset_apply_card (fun i => if i ≤ l then ε z i else 0)]
    unfold Signs.G
    simp only [q, coeff_Qp, Nat.sub_zero, add_zero]
    have e1 : ∀ m, n ≤ m → (∑ i ∈ Finset.range (n + 1), T.card.choose i • (if i ≤ l then ε z i else 0)) =
        ∑ i ∈ Finset.range (m + 1), if i ≤ l then (n.choose i : ℝ) * ε z i else 0 := by
      intro m hm
      rw [Finset.sum_subset (Finset.range_subset_range.mpr (by omega : n + 1 ≤ m + 1)) fun i _ hi => by
        rw [Nat.choose_eq_zero_of_lt (by simpa using hi), zero_smul]]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [nsmul_eq_mul]; split_ifs <;> simp [hn]
    rw [e1 (max n l) (le_max_left _ _), ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp only [Finset.mem_filter, Finset.mem_range]
    have := le_max_right n l; omega
  have hTay : ∀ z l, Tay (fun k t => (derivative^[k] (q z)).eval t) 0 (l + 1) 1 = Signs.G (q z) l := by
    intro z l
    unfold Tay Signs.G
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zero_add, one_pow, mul_one]; exact iterate_Qp_zero n (ε z) i
  have hdeg : ∀ z, (q z).natDegree ≤ n := fun z => by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    simp only [q, coeff_Qp, Nat.sub_zero, Nat.choose_eq_zero_of_lt hi, Nat.cast_zero, zero_mul]
  have hlarge : ∀ z l, n ≤ l → Signs.G (q z) l = (q z).eval 1 := fun z l hl => Signs.G_large ((hdeg z).trans hl)
  have hjc : ∀ γ : ℝ → ι → ℝ, (∀ i, Continuous fun t => γ t i) → ∀ i, Continuous fun t => j 1 (γ t) i := by
    intro γ hγ i
    dsimp only [j]; split_ifs; exacts [continuous_const, hγ i]
  have hnn_ray : ∀ z, (∀ S, W ⊆ S → S ⊆ N → 0 ≤ pd N a S (j 1 z)) → ∀ t, 1 ≤ t → 0 ≤ (q z).eval t := by
    intro z hz t ht
    rw [← hval0]
    have h1 := pd_mono hWN (a := a) (y := j 1 z) (w := fun i => if i ∈ T then t - 1 else 0)
      (fun i => by split_ifs <;> linarith) hz
    have h2 : (fun i => j 1 z i + if i ∈ T then t - 1 else 0) = j t z := by
      funext i; dsimp only [j]; split_ifs <;> ring
    rw [h2] at h1
    exact (hz W subset_rfl hWN).trans h1
  -- the sign lemma at a point of the cone
  have hsigns : ∀ z, (∀ S, W ⊆ S → S ⊆ N → 0 < pd N a S (j 1 z)) →
      (∀ l, τ ≤ l → 0 ≤ Signs.G (q z) l) → 0 < Signs.G (q z) τ → ∀ l, τ ≤ l → 0 < Signs.G (q z) l := by
    intro z hz hG0 hGτ l hl
    let Pos : ℕ → ℝ → Prop := fun k t => ∀ A ∈ T.powersetCard k, ∀ S ∈ N.powerset, W ∪ A ⊆ S → 0 < pd N a S (j t z)
    have hc : ∀ S, Continuous fun t => pd N a S (j t z) := fun S => continuous_pd _ _ _ fun i => by
      dsimp only [j]; split_ifs; exacts [continuous_id, continuous_const]
    have hopen : ∀ k, IsOpen {t | Pos k t} := by
      intro k
      rw [isOpen_iff_eventually]
      intro t ht
      change ∀ᶠ s in nhds t, ∀ A ∈ T.powersetCard k, ∀ S ∈ N.powerset, W ∪ A ⊆ S → 0 < pd N a S (j s z)
      rw [Filter.eventually_all_finset]; intro A hA
      rw [Filter.eventually_all_finset]; intro S hS
      by_cases hAS : W ∪ A ⊆ S
      · filter_upwards [(hc S).continuousAt.eventually (lt_mem_nhds (ht A hA S hS hAS))] with s hs _ using hs
      · exact Filter.Eventually.of_forall fun s h => absurd h hAS
    have hUk : ∀ k ≤ n, ∀ t, (derivative^[k] (q z)).eval t = (n.descFactorial k : ℝ) * (Qp n (ε z) k).eval t := by
      intro k hk t
      dsimp only [q]
      rw [iterate_Qp n _ k hk, eval_mul, eval_C]
    have hdf : ∀ k ≤ n, (0 : ℝ) < (n.descFactorial k : ℝ) := fun k hk =>
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega))
    have hPos1 : ∀ k, Pos k 1 := fun k A _ S hS hAS =>
      hz S (Finset.subset_union_left.trans hAS) (Finset.mem_powerset.mp hS)
    have key := chain_sums (U := fun k t => (derivative^[k] (q z)).eval t) (n := n) (τ := τ) (Pos := Pos)
      (fun k x => by
        have e : derivative^[k + 1] (q z) = derivative (derivative^[k] (q z)) :=
          Function.iterate_succ_apply' _ _ _
        rw [e]
        exact (derivative^[k] (q z)).hasDerivAt x)
      (fun k hk => by
        rw [iterate_derivative_eq_zero ((hdeg z).trans_lt hk), eval_zero])
      (fun k hk t ht => by
        obtain ⟨A, hA, hAk⟩ := Finset.exists_subset_card_eq (show k ≤ T.card from hk)
        rw [hUk k hk, ← hval z t k A hA hAk]
        exact mul_pos (hdf k hk) (ht A (Finset.mem_powersetCard.mpr ⟨hA, hAk⟩) _
          (Finset.mem_powerset.mpr (Finset.union_subset hWN (hA.trans hTN))) subset_rfl))
      (fun k _ t ht A hA S hS hAS => by
        obtain ⟨hA1, hA2⟩ := Finset.mem_powersetCard.mp hA
        obtain ⟨A', hA', hAk⟩ := Finset.exists_subset_card_eq (show k ≤ A.card by omega)
        exact ht A' (Finset.mem_powersetCard.mpr ⟨hA'.trans hA1, hAk⟩) S hS
          ((Finset.union_subset_union_right hA').trans hAS))
      (fun t _ _ A hA S hS hAS => by
        obtain ⟨hA1, hA2⟩ := Finset.mem_powersetCard.mp hA
        have hAT : A = T := Finset.eq_of_subset_of_card_le hA1 (by omega)
        subst hAT
        have h1 := hPos1 n A hA S hS hAS
        have h2 : pd N a S (j t z) = pd N a S (j 1 z) := ev_congr (fun _ _ => rfl) fun i hi => by
          have : i ∉ A := fun h => (Finset.mem_sdiff.mp hi).2 (hAS (Finset.mem_union_right _ h))
          dsimp only [j]; rw [ite_eq_right this, ite_eq_right this]
        rwa [h2])
      (fun k hk hnot => by
        let B : Set ℝ := Set.Icc 0 1 ∩ {t | Pos k t}ᶜ
        have hBc : IsCompact B := isCompact_Icc.inter_right (hopen k).isClosed_compl
        push Not at hnot
        obtain ⟨t₀, h1, h2, h3⟩ := hnot
        have ht₀ : t₀ ∈ B := ⟨⟨h1.le, h2⟩, h3⟩
        have hrB : sSup B ∈ B := hBc.sSup_mem ⟨t₀, ht₀⟩
        set r := sSup B
        have hle : ∀ t ∈ B, t ≤ r := fun t ht => le_csSup hBc.bddAbove ht
        have hr1 : r < 1 := lt_of_le_of_ne hrB.1.2 fun h => hrB.2 (by rw [h]; exact hPos1 k)
        have hr0 : 0 < r := h1.trans_le (hle t₀ ht₀)
        have hafter : ∀ t, r < t → t ≤ 1 → Pos k t := fun t ht ht1 => by
          by_contra hbad
          exact absurd (hle t ⟨⟨(hr0.trans ht).le, ht1⟩, hbad⟩) (not_le.mpr ht)
        refine ⟨r, hr0, hr1, ?_, hafter⟩
        have hbad : ¬ Pos k r := hrB.2
        simp only [Pos] at hbad
        push Not at hbad
        obtain ⟨A, hA, S, hS, hAS, hSle⟩ := hbad
        obtain ⟨hA1, hA2⟩ := Finset.mem_powersetCard.mp hA
        have hnn' : ∀ S, W ∪ A ⊆ S → S ⊆ N → 0 ≤ pd N a S (j r z) := fun S h1 h2 => by
          refine ge_of_tendsto ((hc S).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi r))) ?_
          filter_upwards [Ioc_mem_nhdsGT hr1] with t ht
          exact (hafter t ht.1 ht.2 A hA S (Finset.mem_powerset.mpr h2) h1).le
        have hWA : W ∪ A ⊆ N := Finset.union_subset hWN (hA1.trans hTN)
        have h0 : pd N a (W ∪ A) (j r z) = 0 := by
          refine le_antisymm ?_ (hnn' _ subset_rfl hWA)
          by_contra hpos
          push Not at hpos
          exact absurd (hg _ hWA _ hpos hnn' S hAS (Finset.mem_powerset.mp hS)) (not_lt.mpr hSle)
        rw [hUk k hk, ← hval z r k A hA1 hA2, h0, mul_zero])
      (fun l hl => by rw [hTay]; exact hG0 l hl) (by rw [hTay]; exact hGτ) l hl
    rwa [hTay] at key
  refine step_of_control hW hv hvW
    (U := fun z => (∀ S, W ⊆ S → S ⊆ N → 0 < pd N a S (j 1 z)) ∧
      ∀ l, τ ≤ l → 0 < pd (N \ T) (capT T l a) W z) h0 hnn ?_ ?_ ?_
  · have hfar : ∀ i ∈ N, 0 ≤ y i + ∑ i ∈ N, |y i| := fun i hi => by
      have := Finset.single_le_sum (f := fun i => |y i|) (fun _ _ => abs_nonneg _) hi
      linarith [neg_abs_le (y i)]
    refine ⟨∑ i ∈ N, |y i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun S _ hS =>
      pd_pos hS ha fun i hi => ?_, fun l _ =>
      pd_pos hW (capT_pos hTN l ha) fun i hi => hfar i (Finset.sdiff_subset hi)⟩
    dsimp only [j]
    split_ifs; exacts [zero_le_one, hfar i hi]
  · intro γ T' hγ hU hb
    have hGc : ∀ l, Continuous fun t => pd (N \ T) (capT T l a) W (γ t) := fun l => continuous_pd _ _ _ hγ
    refine real_induction hU (fun t _ _ ht => ?_) fun t ht htT hs' => ?_
    · have h1 : ∀ᶠ s in nhds t, ∀ S ∈ N.powerset, W ⊆ S → 0 < pd N a S (j 1 (γ s)) := by
        rw [Filter.eventually_all_finset]
        intro S hS
        by_cases hWS : W ⊆ S
        · filter_upwards [(continuous_pd N a S (hjc γ hγ)).continuousAt.eventually
            (lt_mem_nhds (ht.1 S hWS (Finset.mem_powerset.mp hS)))] with s hs _ using hs
        · exact Filter.Eventually.of_forall fun s h => absurd h hWS
      have h2 : ∀ᶠ s in nhds t, ∀ l ∈ Finset.Icc τ (τ + n), 0 < pd (N \ T) (capT T l a) W (γ s) := by
        rw [Filter.eventually_all_finset]
        intro l hl
        exact (hGc l).continuousAt.eventually (lt_mem_nhds (ht.2 l (Finset.mem_Icc.mp hl).1))
      filter_upwards [h1, h2] with s hs1 hs2
      refine ⟨fun S hS hSN => hs1 S (Finset.mem_powerset.mpr hSN) hS, fun l hl => ?_⟩
      by_cases hl' : l ≤ τ + n
      · exact hs2 l (Finset.mem_Icc.mpr ⟨hl, hl'⟩)
      · have h3 := hs2 (τ + n) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        rw [← hG, hlarge _ _ (by omega)] at h3 ⊢
        exact h3
    · have hnn1 : ∀ S, W ⊆ S → S ⊆ N → 0 ≤ pd N a S (j 1 (γ t)) := fun S hS hSN =>
        nonneg_of_left (continuous_pd _ a S (hjc γ hγ)) ht fun s h1 h2 => (hs' s h1 h2).1 S hS hSN
      have hnn2 : ∀ l, τ ≤ l → 0 ≤ Signs.G (q (γ t)) l := fun l hl => by
        rw [hG]
        exact nonneg_of_left (hGc l) ht fun s h1 h2 => (hs' s h1 h2).2 l hl
      have hτ : 0 < Signs.G (q (γ t)) τ := by rw [hG]; exact hb t ht.le htT
      have h1 : 0 < (q (γ t)).eval 1 := by
        refine lt_of_le_of_ne (hnn_ray _ hnn1 1 le_rfl) fun hz => ?_
        set Q := q (γ t)
        have hGd : Signs.G Q Q.natDegree = 0 := by rw [Signs.G_large le_rfl, ← hz]
        have hτd : τ < Q.natDegree := by
          by_contra h
          rw [Signs.G_large (not_lt.mp h), ← hz] at hτ
          exact lt_irrefl _ hτ
        obtain ⟨d, hd⟩ : ∃ d, Q.natDegree = d + 1 := ⟨Q.natDegree - 1, by omega⟩
        have hlead : Q.leadingCoeff ≤ 0 := by
          have h2 := Signs.G_succ Q d
          rw [← hd, hGd] at h2
          have h3 := hnn2 d (by omega)
          change Q.coeff Q.natDegree ≤ 0
          linarith
        have h4 := Q.tendsto_atBot_of_leadingCoeff_nonpos (natDegree_pos_iff_degree_pos.mp (by omega)) hlead
        obtain ⟨s, hs1, hs2⟩ := ((h4.eventually (Filter.eventually_lt_atBot 0)).and
          (Filter.eventually_ge_atTop 1)).exists
        exact absurd (hnn_ray _ hnn1 s hs2) (not_le.mpr hs1)
      have hfirst : ∀ S, W ⊆ S → S ⊆ N → 0 < pd N a S (j 1 (γ t)) :=
        hg W hWN _ (by rw [hval0]; exact h1) hnn1
      exact ⟨hfirst, fun l hl => by rw [← hG]; exact hsigns _ hfirst hnn2 hτ l hl⟩
  · intro z hz hall
    have h1 := hz.1 W subset_rfl hWN
    have h2 := hz.1 _ (Finset.subset_insert v W) (Finset.insert_subset hvN hWN)
    have h3 := (hall (pd N a W (j 1 z) / pd N a (insert v W) (j 1 z)) (by positivity)).1 W subset_rfl hWN
    have h4 : ∀ t, j 1 (Function.update z v (z v + -t)) = Function.update (j 1 z) v (j 1 z v + -t) := by
      intro t; funext i
      by_cases hi : i = v
      · subst hi; simp [j, hvT]
      · simp [j, hi]
    rw [h4, pd_update hvN hvW, neg_mul, div_mul_cancel₀ _ h2.ne', add_neg_cancel] at h3
    exact lt_irrefl _ h3

end Trunc.Cone
