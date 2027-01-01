import research.ContractingTypeGames.ValueExists

/-! # Comparison with a game whose stages are blocks

If both players have strategies that achieve the value of one prior from every pair of types, up to an error `κ γ`,
the discounted value is close to the value of a finite stochastic game whose stages are blocks (`value_block_of_robust`).
If `κ γ ≤ C (1 - γ)`, the values converge (`limit_of_robust`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open scoped Classical BigOperators

namespace ContractingTypeGames
open EndogenousResamplingUniformValue Finset FiniteStochasticGame
variable {S Θ₁ Θ₂ A₁ A₂ : Type} [Fintype S] [Fintype Θ₁] [Fintype Θ₂] [Fintype A₁] [Fintype A₂]

/-- The finite stochastic game whose stages are blocks of length `H`; the types are redrawn from `β` in every block. -/
noncomputable def blockGame (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (β : ProbDist (Θ₁ × Θ₂)) (H : ℕ) {I J : Type}
    (σI : I → BehavStrat₁ S Θ₁ A₁ A₂) (τJ : J → BehavStrat₂ S Θ₂ A₁ A₂) : FiniteStochasticGame.Game S I J where
  g s i j := Eb G β H (fun _ => 1 / H) (fun _ => 0) s (σI i) (τJ j)
  q s i j x := Eb G β H (fun _ => 0) (fun y => if y = x then 1 else 0) s (σI i) (τJ j)
  q_nonneg s i j x := sum_nonneg fun θ _ => mul_nonneg (β.2.1 θ) (by
    have := Ev_le G 0 H (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun y => if y = x then 1 else 0)
      (fun y => by split_ifs <;> norm_num) s θ (σI i) (τJ j)
    rw [Ev_zero] at this; simpa using this)
  q_sum s i j := by
    unfold Eb
    rw [sum_comm]
    simp only [← mul_sum]
    have : ∀ θ, ∑ x, Ev G H (fun _ => 0) (fun y => if y = x then 1 else 0) s θ (σI i) (τJ j) = 1 := fun θ => by
      have h := Ev_state G H (fun _ => 1) s θ (σI i) (τJ j)
      rw [Ev_one] at h
      simpa only [one_mul] using h.symm
    simp only [this, mul_one, β.2.2]

theorem block_stage (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (β : ProbDist (Θ₁ × Θ₂)) (H : ℕ) {I J : Type}
    (σI : I → BehavStrat₁ S Θ₁ A₁ A₂) (τJ : J → BehavStrat₂ S Θ₂ A₁ A₂) (t : ℝ) (w : S → ℝ) (s i j) :
    (blockGame G β H σI τJ).stage t w s i j =
      Eb G β H (fun _ => t * (1 / H)) (fun s => (1 - t) * w s) s (σI i) (τJ j) := by
  have h : ∀ θ, Ev G H (fun _ => t * (1 / H)) (fun s => (1 - t) * w s) s θ (σI i) (τJ j) =
      t * Ev G H (fun _ => 1 / H) (fun _ => 0) s θ (σI i) (τJ j) + (1 - t) * ∑ x, w x *
        Ev G H (fun _ => 0) (fun y => if y = x then 1 else 0) s θ (σI i) (τJ j) := fun θ => by
    rw [← Ev_state, ← Ev_lin]; simp only [mul_zero, add_zero, zero_add]
  unfold FiniteStochasticGame.Game.stage blockGame Eb
  simp only [h, mul_add, sum_add_distrib, mul_sum, sum_mul]
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  · rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Distance between the discounted weights and equal weights on the first `H` stages. -/
noncomputable def wdist (γ : ℝ) (H : ℕ) : ℝ := ∑ t ∈ range H, |(1 - γ ^ H) * (1 / H) - (1 - γ) * γ ^ t|

theorem wdist_nonneg (γ H) : 0 ≤ wdist γ H := sum_nonneg fun _ _ => abs_nonneg _

/-- Playing optimally in the block game and then restarting: the value is almost a supersolution. -/
theorem block_lower [Nonempty A₁] [Nonempty A₂] (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (β : ProbDist (Θ₁ × Θ₂)) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) {κ : ℝ} (κ0 : 0 ≤ κ)
    (hr : ∀ ε, 0 < ε → ∀ s, ∃ σ : BehavStrat₁ S Θ₁ A₁ A₂, ∀ θ τ, discountedValue G γ s β - ε - κ ≤ discountedPayoff G γ s (pt θ) σ τ)
    (H : ℕ) {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] (σI : I → BehavStrat₁ S Θ₁ A₁ A₂)
    (τJ : J → BehavStrat₂ S Θ₂ A₁ A₂) (hJ : Complete₂ G H τJ) (s : S) :
    matVal ((blockGame G β H σI τJ).stage (1 - γ ^ H) (fun s => discountedValue G γ s β) s) ≤
      discountedValue G γ s β + (wdist γ H + κ) := by
  set U := fun s => discountedValue G γ s β
  have p0 : 0 ≤ γ ^ H := pow_nonneg h0 H
  have p1 : γ ^ H ≤ 1 := pow_le_one₀ h0 h1.le
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨x, hx, hopt⟩ := exists_optimal ((blockGame G β H σI τJ).stage (1 - γ ^ H) U s)
  set m := matVal ((blockGame G β H σI τJ).stage (1 - γ ^ H) U s)
  obtain ⟨σ', hσ'⟩ := mix_all G H s x hx.1 σI
  simp only [hx.2, one_mul] at hσ'
  choose c hc using fun s => hr ε hε s
  -- the mixture guarantees `m` in the block game
  have g1 : ∀ τ, m ≤ Eb G β H (fun _ => (1 - γ ^ H) * (1 / H)) (fun s => (1 - (1 - γ ^ H)) * U s) s σ' τ := fun τ => by
    obtain ⟨w, w0, w1, hw⟩ := hJ τ
    calc m = ∑ j, w j * m := by rw [← sum_mul, w1, one_mul]
      _ ≤ ∑ j, w j * ∑ i, x i * (blockGame G β H σI τJ).stage (1 - γ ^ H) U s i j :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hopt j) (w0 j)
      _ = _ := by
        simp only [block_stage, Eb, hw, hσ', mul_sum]
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  -- the true play does almost as well
  have g2 : ∀ τ, m - (wdist γ H + γ ^ H * (ε + κ)) ≤ discountedPayoff G γ s β (cat H σ' c) τ := fun τ => by
    rw [disc_prior G h0 h1]
    have e := g1 τ
    have : ∀ θ, Ev G H (fun _ => (1 - γ ^ H) * (1 / H)) (fun s => (1 - (1 - γ ^ H)) * U s) s θ σ' τ ≤
        discountedPayoff G γ s (pt θ) (cat H σ' c) τ + (wdist γ H + γ ^ H * (ε + κ)) := fun θ => by
      have a := Ev_le G (γ ^ H * (ε + κ)) H (fun _ => (1 - γ ^ H) * (1 / H)) (fun t => 1 * ((1 - γ) * γ ^ t))
        (fun s => (1 - (1 - γ ^ H)) * U s) (fun s => 1 * (γ ^ H * (U s - ε - κ))) (fun s => le_of_eq (by ring))
        s θ σ' τ
      have b := cat_lower G h0 h1 c (fun s => U s - ε - κ) hc H 1 zero_le_one s θ σ' τ
      simp only [one_mul] at a b
      exact a.trans (add_le_add_left b _)
    have f := sum_le_sum fun θ (_ : θ ∈ univ) => mul_le_mul_of_nonneg_left (this θ) (β.2.1 θ)
    simp only [mul_add, sum_add_distrib, ← sum_mul, β.2.2, one_mul] at f
    unfold Eb at e
    linarith
  have g3 : m - (wdist γ H + γ ^ H * (ε + κ)) ≤ U s :=
    le_csSup ⟨1, by
      rintro v ⟨σ, h⟩
      exact (h fun _ _ _ => pt (Classical.arbitrary A₂)).trans (abs_le.1 (disc_abs G s β σ _ h0 h1)).2⟩
      ⟨cat H σ' c, g2⟩
  have : γ ^ H * (ε + κ) ≤ ε + κ := mul_le_of_le_one_left (by linarith) p1
  show m ≤ U s + (wdist γ H + κ) + ε
  linarith

theorem block_swap (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (β : ProbDist (Θ₁ × Θ₂)) (H : ℕ) {I J : Type}
    (σI : I → BehavStrat₁ S Θ₁ A₁ A₂) (τJ : J → BehavStrat₂ S Θ₂ A₁ A₂) (t : ℝ) (w : S → ℝ) (s i j) :
    (blockGame (swG G) (swD β) H (fun j => sw₂ (τJ j)) (fun i => sw₁ (σI i))).stage t (fun s => -w s) s j i =
      -(blockGame G β H σI τJ).stage t w s i j := by
  rw [block_stage, block_stage]
  unfold Eb
  rw [← sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.prodComm Θ₂ Θ₁) _ _ fun θ => ?_
  have := Ev_swap G H (fun _ => t * (1 / H)) (fun s => (1 - t) * w s) s θ.swap (σI i) (τJ j)
  rw [Prod.swap_swap] at this
  simp only [mul_neg]
  rw [this, mul_neg]; rfl

/-- The discounted value is close to the discounted value of the block game at the rate `1 - γ ^ H`. -/
theorem value_block_of_robust [Nonempty A₁] [Nonempty A₂] (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (β : ProbDist (Θ₁ × Θ₂)) (κ : ℝ → ℝ)
    (κ0 : ∀ γ ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ κ γ)
    (hr : ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ ε, 0 < ε → ∀ s, ∃ σ : BehavStrat₁ S Θ₁ A₁ A₂, ∀ θ τ, discountedValue G γ s β - ε - κ γ ≤ discountedPayoff G γ s (pt θ) σ τ)
    (hr' : ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ ε, 0 < ε → ∀ s, ∃ σ : BehavStrat₁ S Θ₂ A₂ A₁, ∀ θ τ, discountedValue (swG G) γ s (swD β) - ε - κ γ ≤ discountedPayoff (swG G) γ s (pt θ) σ τ) (H : ℕ) (hH : 0 < H) :
    ∃ v : ℝ → S → ℝ, (∀ s, ∃ L, Filter.Tendsto (fun t => v t s) (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) ∧
      ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ s, |discountedValue G γ s β - v (1 - γ ^ H) s| ≤
        (wdist γ H + κ γ) / (1 - γ ^ H) ∧
        |-discountedValue (swG G) γ s (swD β) - v (1 - γ ^ H) s| ≤
        (wdist γ H + κ γ) / (1 - γ ^ H) := by
  let I := Plan S A₂ A₁ Θ₁ A₁ H
  let J := Plan S A₁ A₂ Θ₂ A₂ H
  let σI : I → BehavStrat₁ S Θ₁ A₁ A₂ := fun i => sw₂ (ext H i)
  let τJ : J → BehavStrat₂ S Θ₂ A₁ A₂ := ext H
  obtain ⟨v, hv, hL⟩ := limitStatement S I J (blockGame G β H σI τJ)
  refine ⟨v, hL, fun γ hγ s₀ => ?_⟩
  have h0 := hγ.1.le
  have h1 := hγ.2
  have t0 : 0 < 1 - γ ^ H := sub_pos.2 (pow_lt_one₀ h0 h1 hH.ne')
  have t1 : 1 - γ ^ H < 1 := sub_lt_self _ (pow_pos hγ.1 H)
  have fx := (hv (1 - γ ^ H) ⟨t0, t1⟩ (v (1 - γ ^ H))).2 rfl
  set δ := wdist γ H + κ γ
  set U := fun s => discountedValue G γ s β
  set U' := fun s => discountedValue (swG G) γ s (swD β)
  set z := v (1 - γ ^ H)
  set Γ := blockGame G β H σI τJ
  have A : ∀ s, matVal (Γ.stage (1 - γ ^ H) U s) ≤ U s + δ :=
    fun s => block_lower G β h0 h1 (κ0 γ hγ) (hr γ hγ) H σI τJ (complete_ext G H) s
  have B : ∀ s, -U' s - δ ≤ matVal (Γ.stage (1 - γ ^ H) (fun s => -U' s) s) := fun s => by
    have b := block_lower (swG G) (swD β) h0 h1 (κ0 γ hγ) (hr' γ hγ) H
      (fun j => sw₂ (τJ j)) (fun i => sw₁ (σI i)) (complete_ext (swG G) H) s
    have e : (blockGame (swG G) (swD β) H (fun j => sw₂ (τJ j)) (fun i => sw₁ (σI i))).stage (1 - γ ^ H) U' s =
        fun j i => -Γ.stage (1 - γ ^ H) (fun s => -U' s) s i j := by
      funext j i
      rw [← block_swap]; simp only [neg_neg]
    have b' : matVal ((blockGame (swG G) (swD β) H (fun j => sw₂ (τJ j)) (fun i => sw₁ (σI i))).stage
      (1 - γ ^ H) U' s) ≤ U' s + δ := b
    rw [e, matVal_neg_transpose] at b'
    linarith
  have sh : ∀ (w w' : S → ℝ) (k : ℝ), (∀ s, w s ≤ w' s + k) → ∀ s,
      matVal (Γ.stage (1 - γ ^ H) w s) ≤ matVal (Γ.stage (1 - γ ^ H) w' s) + (1 - (1 - γ ^ H)) * k := fun w w' k h s => by
    refine matVal_le_add fun i j => ?_
    unfold FiniteStochasticGame.Game.stage
    have : ∑ s', Γ.q s i j s' * w s' ≤ ∑ s', Γ.q s i j s' * w' s' + k := by
      calc _ ≤ ∑ s', Γ.q s i j s' * (w' s' + k) := sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (h s') (Γ.q_nonneg s i j s')
        _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, Γ.q_sum, one_mul]
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 1 - (1 - γ ^ H) by linarith)
    linarith
  -- a one-sided error `δ` gives distance `δ / t`
  have key : ∀ w w' : S → ℝ, (∀ s, w s ≤ matVal (Γ.stage (1 - γ ^ H) w s) + δ) → (∀ s, matVal (Γ.stage (1 - γ ^ H) w' s) ≤ w' s + δ) →
      ((∀ s, w s = z s) ∨ ∀ s, w' s = z s) → ∀ s, w s ≤ w' s + δ / (1 - γ ^ H) := fun w w' hw hw' hz s => by
    have : Nonempty S := ⟨s⟩
    obtain ⟨m, hm⟩ := Finite.exists_max fun s => w s - w' s
    have a := sh w w' (w m - w' m) (fun s => by linarith [hm s]) m
    have : (w m - w' m) * (1 - γ ^ H) ≤ δ := by
      rcases hz with hz | hz
      · have : matVal (Γ.stage (1 - γ ^ H) w m) = w m := by rw [show w = z from funext hz]; exact fx m
        linarith [hw' m]
      · have : matVal (Γ.stage (1 - γ ^ H) w' m) = w' m := by rw [show w' = z from funext hz]; exact fx m
        linarith [hw m]
    have := (le_div_iff₀ t0).2 this
    linarith [hm s]
  have δ0 : 0 ≤ δ := add_nonneg (wdist_nonneg _ _) (κ0 γ hγ)
  have a := key z U (fun s => by rw [fx s]; linarith) A (Or.inl fun _ => rfl) s₀
  have b := key (fun s => -U' s) z (fun s => by linarith [B s]) (fun s => by rw [fx s]; linarith) (Or.inr fun _ => rfl) s₀
  have d := value_le_upper G β h0 h1 s₀
  rw [upper_eq] at d
  have d' : U s₀ ≤ -U' s₀ := d
  exact ⟨abs_le.2 ⟨by show _ ≤ U s₀ - z s₀; linarith, by show U s₀ - z s₀ ≤ _; linarith⟩,
    abs_le.2 ⟨by show _ ≤ -U' s₀ - z s₀; linarith, by show -U' s₀ - z s₀ ≤ _; linarith⟩⟩

/-- The error of the block comparison tends to `4 / ((1 - ρ) H)`. -/
theorem error_tendsto {ρ : ℝ} (r1 : ρ < 1) {H : ℕ} (hH : 0 < H) :
    Filter.Tendsto (fun γ : ℝ => (wdist γ H + 2 * (2 * (1 - γ) / (1 - γ * ρ))) / (1 - γ ^ H))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (4 / ((1 - ρ) * H))) := by
  have hH' : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  have r : (1 : ℝ) - ρ ≠ 0 := by linarith
  let F : ℝ → ℝ := fun γ => ∑ t ∈ range H, |1 / (H : ℝ) - γ ^ t / ∑ i ∈ range H, γ ^ i| +
    4 / ((1 - γ * ρ) * ∑ i ∈ range H, γ ^ i)
  have F1 : F 1 = 4 / ((1 - ρ) * H) := by simp [F]
  have cs : ContinuousAt (fun γ : ℝ => ∑ i ∈ range H, γ ^ i) 1 := by fun_prop
  have cn : ∑ i ∈ range H, (1 : ℝ) ^ i ≠ 0 := by simpa using hH.ne'
  have cF : ContinuousAt F 1 := by
    refine ContinuousAt.add ?_ ?_
    · have k : ∀ t, Filter.Tendsto (fun γ : ℝ => |1 / (H : ℝ) - γ ^ t / ∑ i ∈ range H, γ ^ i|) (nhds 1)
          (nhds |1 / (H : ℝ) - 1 ^ t / ∑ i ∈ range H, 1 ^ i|) := fun t => by
        have : ContinuousAt (fun γ : ℝ => γ ^ t / ∑ i ∈ range H, γ ^ i) 1 := (continuousAt_id.pow t).div cs cn
        exact (continuousAt_const.sub this).abs
      exact tendsto_finsetSum (range H) fun t _ => k t
    · have c2 : ContinuousAt (fun γ : ℝ => 1 - γ * ρ) 1 := by fun_prop
      have r' : (1 : ℝ) - 1 * ρ ≠ 0 := by rw [one_mul]; exact r
      exact continuousAt_const.div (c2.mul cs) (mul_ne_zero r' cn)
  have := cF.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  rw [F1] at this
  refine this.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with γ hγ
  have g : 0 < 1 - γ := by linarith [hγ.2]
  have S0 : 0 < ∑ i ∈ range H, γ ^ i := sum_pos (fun i _ => pow_pos hγ.1 i) ⟨0, mem_range.2 hH⟩
  have e : 1 - γ ^ H = (1 - γ) * ∑ i ∈ range H, γ ^ i := (mul_neg_geom_sum γ H).symm
  have q0 : 1 - γ * ρ ≠ 0 := by nlinarith [hγ.1, hγ.2]
  show F γ = _
  unfold wdist
  rw [add_div, sum_div]
  refine congrArg₂ (· + ·) (sum_congr rfl fun t _ => ?_) ?_
  · rw [e, ← abs_of_pos (mul_pos g S0), ← abs_div, abs_of_pos (mul_pos g S0)]
    congr 1
    field_simp
  · rw [e]; field_simp; ring

/-- **From strategies that work everywhere to a limit.** If both players can achieve the value of the prior `β` from every
pair of types, up to `C (1 - γ)`, then `sup inf` and `inf sup` at `β` converge to one number. -/
theorem limit_of_robust [Nonempty A₁] [Nonempty A₂] (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (β : ProbDist (Θ₁ × Θ₂)) (κ : ℝ → ℝ)
    {C : ℝ} (hC : 4 ≤ C) (κ0 : ∀ γ ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ κ γ) (κC : ∀ γ ∈ Set.Ioo (0 : ℝ) 1, κ γ ≤ C * (1 - γ))
    (hr : ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ ε, 0 < ε → ∀ s, ∃ σ : BehavStrat₁ S Θ₁ A₁ A₂, ∀ θ τ,
      discountedValue G γ s β - ε - κ γ ≤ discountedPayoff G γ s (pt θ) σ τ)
    (hr' : ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ ε, 0 < ε → ∀ s, ∃ σ : BehavStrat₁ S Θ₂ A₂ A₁, ∀ θ τ,
      discountedValue (swG G) γ s (swD β) - ε - κ γ ≤ discountedPayoff (swG G) γ s (pt θ) σ τ) (s₀ : S) :
    ∃ L : ℝ, Filter.Tendsto (fun γ => discountedValue G γ s₀ β) (nhdsWithin 1 (Set.Iio 1)) (nhds L) ∧
      Filter.Tendsto (fun γ => upperValue G γ s₀ β) (nhdsWithin 1 (Set.Iio 1)) (nhds L) := by
  have I01 := Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)
  set f := fun γ => discountedValue G γ s₀ β
  suffices h : ∃ L, Filter.Tendsto f (nhdsWithin 1 (Set.Iio 1)) (nhds L) by
    obtain ⟨L, hL⟩ := h
    exact ⟨L, hL, hL.congr' (by filter_upwards [I01] with γ hγ using (value_exists G s₀ β hγ).symm)⟩
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun η hη => ?_⟩)
  have C0 : 0 < C := by linarith
  obtain ⟨H, hH⟩ := exists_nat_gt (4 / (4 / C * (η / 8)))
  have H0' : (0 : ℝ) < H := lt_trans (by positivity) hH
  have H0 : 0 < H := by exact_mod_cast H0'
  have small : 4 / ((1 - (0 : ℝ)) * H) < 4 / C * (η / 8) := by
    rw [sub_zero, one_mul, div_lt_iff₀ H0']
    rw [div_lt_iff₀ (by positivity)] at hH
    linarith
  obtain ⟨v, hL, hv⟩ := value_block_of_robust G β κ κ0 hr hr' H H0
  obtain ⟨L, hL⟩ := hL s₀
  have tt : Filter.Tendsto (fun γ : ℝ => 1 - γ ^ H) (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt (fun γ : ℝ => 1 - γ ^ H) 1 := by fun_prop
      simpa using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    · filter_upwards [I01] with γ hγ
      exact sub_pos.2 (pow_lt_one₀ hγ.1.le hγ.2 H0.ne')
  have near : ∀ᶠ γ in nhdsWithin (1 : ℝ) (Set.Iio 1), |f γ - L| < η / 4 := by
    filter_upwards [I01, (error_tendsto (ρ := 0) one_pos H0).eventually (gt_mem_nhds small),
      (hL.comp tt).eventually (Metric.ball_mem_nhds L (show 0 < η / 8 by positivity))] with γ hγ e1 e2
    have t0 : 0 < 1 - γ ^ H := sub_pos.2 (pow_lt_one₀ hγ.1.le hγ.2 H0.ne')
    have a : |f γ - v (1 - γ ^ H) s₀| < η / 8 := by
      refine (hv γ hγ s₀).1.trans_lt ?_
      rw [mul_zero, sub_zero, div_one, div_lt_iff₀ t0] at e1
      rw [div_lt_iff₀ t0]
      have w := wdist_nonneg γ H
      have c : C / 4 * (4 / C * (η / 8) * (1 - γ ^ H)) = η / 8 * (1 - γ ^ H) := by field_simp
      have m := mul_lt_mul_of_pos_left e1 (show 0 < C / 4 by linarith)
      rw [c] at m
      nlinarith [κC γ hγ]
    have b : |v (1 - γ ^ H) s₀ - L| < η / 8 := by simpa [Real.dist_eq] using e2
    calc |f γ - L| ≤ |f γ - v (1 - γ ^ H) s₀| + |v (1 - γ ^ H) s₀ - L| := abs_sub_le _ _ _
      _ < η / 4 := by linarith
  refine ⟨{y | |y - L| < η / 4}, near, fun x hx y hy => ?_⟩
  rw [Real.dist_eq]
  calc |x - y| ≤ |x - L| + |L - y| := abs_sub_le _ _ _
    _ < η := by rw [abs_sub_comm L y]; linarith [show |x - L| < η / 4 from hx, show |y - L| < η / 4 from hy]

end ContractingTypeGames
