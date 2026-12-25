import research.ContractingTypeGames.ValueExists

/-! # Next types drawn from a law fixed by public data: the value exists and converges

Special case of Left to Solve 194760; the two new types may be correlated. Main results: `fresh_value`, `limit_rho_zero`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open scoped Classical BigOperators

namespace ContractingTypeGames
open EndogenousResamplingUniformValue Finset FiniteStochasticGame
variable {S Θ₁ Θ₂ A₁ A₂ : Type} [Fintype S] [Fintype Θ₁] [Fintype Θ₂] [Fintype A₁] [Fintype A₂]

/-! ### Types drawn afresh from a law fixed by public data -/

/-- The next type pair does not depend on the current types; the draw may be correlated. -/
def IsFresh (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (law : S → A₁ → A₂ → ProbDist (Θ₁ × Θ₂)) : Prop :=
  ∀ s a b θ, G.K s a b θ = law s a b

/-- One-stage payoff when both players mix after seeing their types. -/
noncomputable def Phi (β : ProbDist (Θ₁ × Θ₂)) (P : Θ₁ → ProbDist A₁) (Q : Θ₂ → ProbDist A₂)
    (h : Θ₁ × Θ₂ → A₁ → A₂ → ℝ) : ℝ := ∑ θ, β.1 θ * ∑ a, ∑ b, (P θ.1).1 a * (Q θ.2).1 b * h θ a b

theorem pure_mix (β : ProbDist (Θ₁ × Θ₂)) (P : Θ₁ → ProbDist A₁) (Q : Θ₂ → ProbDist A₂) (h : Θ₁ × Θ₂ → A₁ → A₂ → ℝ)
    (x : (Θ₁ → A₁) → ℝ) (y : (Θ₂ → A₂) → ℝ) (hx : ∀ θ (F : A₁ → ℝ), ∑ i, x i * F (i θ) = ∑ a, (P θ).1 a * F a)
    (hy : ∀ θ (F : A₂ → ℝ), ∑ j, y j * F (j θ) = ∑ b, (Q θ).1 b * F b) :
    ∑ j, y j * ∑ i, x i * ∑ θ, β.1 θ * h θ (i θ.1) (j θ.2) = Phi β P Q h := by
  have e : ∀ j : Θ₂ → A₂, ∑ i, x i * ∑ θ, β.1 θ * h θ (i θ.1) (j θ.2) = ∑ θ, β.1 θ * ∑ a, (P θ.1).1 a * h θ a (j θ.2) := fun j => by
    simp only [← hx _ (fun a => h _ a (j _)), mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [e]
  have e2 : ∑ j, y j * ∑ θ, β.1 θ * ∑ a, (P θ.1).1 a * h θ a (j θ.2) =
      ∑ θ, β.1 θ * ∑ j, y j * ∑ a, (P θ.1).1 a * h θ a (j θ.2) := by
    simp only [mul_sum (s := (univ : Finset (Θ₁ × Θ₂)))]
    rw [sum_comm]
    simp only [mul_sum (s := (univ : Finset (Θ₂ → A₂)))]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e2]
  unfold Phi
  refine sum_congr rfl fun θ _ => ?_
  rw [hy θ.2 (fun b => ∑ a, (P θ.1).1 a * h θ a b)]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Behaviour of a mixture of pure maps. -/
theorem exists_marg {Θ A : Type} [Fintype Θ] [Fintype A] {x : (Θ → A) → ℝ} (hx : Mixed x) :
    ∃ P : Θ → ProbDist A, ∀ (θ : Θ) (F : A → ℝ), ∑ i, x i * F (i θ) = ∑ a, (P θ).1 a * F a := by
  have key : ∀ (θ : Θ) (F : A → ℝ), ∑ i, x i * F (i θ) = ∑ a, (∑ i, if i θ = a then x i else 0) * F a := fun θ F => by
    simp only [sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by simp
  refine ⟨fun θ => ⟨fun a => ∑ i, if i θ = a then x i else 0,
    fun a => sum_nonneg fun i _ => by split_ifs; exacts [hx.1 i, le_rfl], ?_⟩, key⟩
  have := key θ fun _ => 1
  simp only [mul_one] at this
  rw [← this, hx.2]

theorem exists_pure {Θ A : Type} [Fintype Θ] [Fintype A] (P : Θ → ProbDist A) :
    ∃ x : (Θ → A) → ℝ, Mixed x ∧ ∀ (θ : Θ) (F : A → ℝ), ∑ i, x i * F (i θ) = ∑ a, (P θ).1 a * F a :=
  ⟨fun i => ∏ θ, (P θ).1 (i θ), ⟨fun _ => prod_nonneg fun θ _ => (P θ).2.1 _, prod_mass (fun θ a => (P θ).1 a) fun θ => (P θ).2.2⟩,
    fun θ F => prod_marg (fun θ a => (P θ).1 a) (fun θ => (P θ).2.2) θ F⟩

/-- Stage payoff plus discounted continuation `w`, which depends on the public record. -/
noncomputable def oneStep (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (γ : ℝ) (w : S → S × A₁ × A₂ → ℝ) (s : S) :
    Θ₁ × Θ₂ → A₁ → A₂ → ℝ :=
  fun θ a b => (1 - γ) * G.r s θ a b + γ * ∑ s', (G.T s a b).1 s' * w s' (s, a, b)

/-- What player 1 guarantees in the one-stage game with the true values as continuation, they guarantee in the game. -/
theorem fresh_lower [Nonempty A₁] [Nonempty A₂] (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂)
    {law : S → A₁ → A₂ → ProbDist (Θ₁ × Θ₂)} (hF : IsFresh G law) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1)
    (s : S) (β : ProbDist (Θ₁ × Θ₂)) (P : Θ₁ → ProbDist A₁) (m : ℝ)
    (hm : ∀ Q : Θ₂ → ProbDist A₂, m ≤ Phi β P Q (oneStep G γ (fun s' k => discountedValue G γ s' (law k.1 k.2.1 k.2.2)) s)) :
    m ≤ discountedValue G γ s β := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have ex : ∀ (k : S × A₁ × A₂) (s' : S), ∃ σ : BehavStrat₁ S Θ₁ A₁ A₂, ∀ τ,
      discountedValue G γ s' (law k.1 k.2.1 k.2.2) - ε ≤ discountedPayoff G γ s' (law k.1 k.2.1 k.2.2) σ τ :=
    fun k s' => exists_lower G h0 h1 s' _ hε
  choose c hc using ex
  have main : ∀ τ, m - ε ≤ discountedPayoff G γ s β (restart P c) τ := fun τ => by
    refine le_trans ?_ (le_of_eq (disc_prior G h0 h1 s β _ τ).symm)
    have a := hm fun θ₂ => fst₂ τ s θ₂
    have b : ∀ θ, ∑ x, ∑ y, (P θ.1).1 x * (fst₂ τ s θ.2).1 y *
        oneStep G γ (fun s' k => discountedValue G γ s' (law k.1 k.2.1 k.2.2)) s θ x y ≤
        discountedPayoff G γ s (pt θ) (restart P c) τ + ε := fun θ => by
      rw [disc_split G h0 h1, ← mass2 (P θ.1) (fst₂ τ s θ.2) ε, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      show _ ≤ (P θ.1).1 x * (fst₂ τ s θ.2).1 y * _ + _
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ((P θ.1).2.1 x) ((fst₂ τ s θ.2).2.1 y))
      unfold oneStep
      rw [add_assoc]
      refine add_le_add le_rfl ?_
      have k : ∀ s', ∑ θ', (G.T s x y).1 s' * (G.K s x y θ).1 θ' * (γ * discountedPayoff G γ s' (pt θ')
          (sh₁ (restart P c) (s, x, y) θ.1) (sh₂ τ (s, x, y) θ.2)) =
          (G.T s x y).1 s' * (γ * discountedPayoff G γ s' (law s x y) (c (s, x, y) s') (sh₂ τ (s, x, y) θ.2)) := fun s' => by
        rw [disc_prior G h0 h1 s' (law s x y), hF s x y θ, mul_sum, mul_sum]
        refine sum_congr rfl fun θ' _ => ?_
        rw [disc_congr G h0 h1 s' θ' (σ' := c (s, x, y) s') (fun t h p e => by
          show c (s, x, y) (hd t h) t h p = _
          rw [e])]
        ring
      simp only [k]
      have l : ∀ s', γ * ((G.T s x y).1 s' * discountedValue G γ s' (law s x y)) ≤
          (G.T s x y).1 s' * (γ * discountedPayoff G γ s' (law s x y) (c (s, x, y) s') (sh₂ τ (s, x, y) θ.2)) +
            (G.T s x y).1 s' * ε := fun s' => by
        have t0 := (G.T s x y).2.1 s'
        have u := mul_le_mul_of_nonneg_left (hc (s, x, y) s' (sh₂ τ (s, x, y) θ.2)) (mul_nonneg h0 t0)
        have w := mul_le_mul_of_nonneg_right h1.le (mul_nonneg t0 hε.le)
        simp only at u
        linarith
      have := sum_le_sum fun s' (_ : s' ∈ univ) => l s'
      rw [sum_add_distrib, ← sum_mul, (G.T s x y).2.2, one_mul, ← mul_sum] at this
      exact this
    have d := sum_le_sum fun θ (_ : θ ∈ univ) => mul_le_mul_of_nonneg_left (b θ) (β.2.1 θ)
    simp only [mul_add, sum_add_distrib, ← sum_mul, β.2.2, one_mul] at d
    unfold Phi at a
    linarith
  linarith [le_value G h0 h1 s β _ main]

theorem fresh_upper [Nonempty A₁] [Nonempty A₂] (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂)
    {law : S → A₁ → A₂ → ProbDist (Θ₁ × Θ₂)} (hF : IsFresh G law) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1)
    (s : S) (β : ProbDist (Θ₁ × Θ₂)) (Q : Θ₂ → ProbDist A₂) (m : ℝ)
    (hm : ∀ P : Θ₁ → ProbDist A₁, Phi β P Q (oneStep G γ (fun s' k => upperValue G γ s' (law k.1 k.2.1 k.2.2)) s) ≤ m) :
    upperValue G γ s β ≤ m := by
  rw [upper_eq, neg_le]
  refine fresh_lower (swG G) (law := fun s b a => swD (law s a b)) (fun s b a θ => ?_) h0 h1 s (swD β) Q (-m) fun P => ?_
  · show swD (G.K s a b θ.swap) = _; rw [hF]
  · refine (neg_le_neg (hm P)).trans (le_of_eq ?_)
    unfold Phi
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.prodComm Θ₁ Θ₂) _ _ fun θ => ?_
    show -(β.1 θ * _) = β.1 θ * _
    rw [← mul_neg]
    congr 1
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun a _ => ?_
    unfold oneStep
    simp only [upper_eq, mul_neg, sum_neg_distrib]
    show _ = (Q θ.2).1 b * (P θ.1).1 a * ((1 - γ) * -G.r s θ a b + _)
    show -((P θ.1).1 a * (Q θ.2).1 b * ((1 - γ) * G.r s θ a b + -(γ * ∑ s', (G.T s a b).1 s' * _))) =
      (Q θ.2).1 b * (P θ.1).1 a * ((1 - γ) * -G.r s θ a b + γ * ∑ s', (G.T s a b).1 s' * _)
    ring

/-- The finite stochastic game: a state is the current state and the last public record; an action is a map from types to actions. -/
noncomputable def freshGame (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (lw : Option (S × A₁ × A₂) → ProbDist (Θ₁ × Θ₂)) :
    FiniteStochasticGame.Game (S × Option (S × A₁ × A₂)) (Θ₁ → A₁) (Θ₂ → A₂) where
  g X i j := ∑ θ, (lw X.2).1 θ * G.r X.1 θ (i θ.1) (j θ.2)
  q X i j Y := ∑ θ, (lw X.2).1 θ * if Y.2 = some (X.1, i θ.1, j θ.2) then (G.T X.1 (i θ.1) (j θ.2)).1 Y.1 else 0
  q_nonneg X i j Y := sum_nonneg fun θ _ => mul_nonneg ((lw X.2).2.1 θ) (by split_ifs; exacts [(G.T _ _ _).2.1 _, le_rfl])
  q_sum X i j := by
    rw [sum_comm]
    simp only [← mul_sum, Fintype.sum_prod_type, sum_ite_eq', mem_univ, if_true, (G.T _ _ _).2.2, mul_one, (lw _).2.2]

theorem fresh_stage (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (lw : Option (S × A₁ × A₂) → ProbDist (Θ₁ × Θ₂)) (γ : ℝ)
    (w : S × Option (S × A₁ × A₂) → ℝ) (X i j) : (freshGame G lw).stage (1 - γ) w X i j =
      ∑ θ, (lw X.2).1 θ * oneStep G γ (fun s' k => w (s', some k)) X.1 θ (i θ.1) (j θ.2) := by
  unfold FiniteStochasticGame.Game.stage freshGame oneStep
  have : ∑ Y : S × Option (S × A₁ × A₂), (∑ θ, (lw X.2).1 θ * if Y.2 = some (X.1, i θ.1, j θ.2) then
      (G.T X.1 (i θ.1) (j θ.2)).1 Y.1 else 0) * w Y =
      ∑ θ, (lw X.2).1 θ * ∑ s', (G.T X.1 (i θ.1) (j θ.2)).1 s' * w (s', some (X.1, i θ.1, j θ.2)) := by
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun θ _ => ?_
    simp only [mul_assoc, ← mul_sum, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  simp only [this, mul_add, sum_add_distrib, mul_sum]
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Comparison principle for Shapley's operator. -/
theorem shapley_compare {X I J : Type} [Fintype X] [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (Γ : FiniteStochasticGame.Game X I J) {t : ℝ} (t0 : 0 < t) (t1 : t < 1) {w w' : X → ℝ}
    (hw : ∀ s, w s ≤ matVal (Γ.stage t w s)) (hw' : ∀ s, matVal (Γ.stage t w' s) ≤ w' s) (s : X) : w s ≤ w' s := by
  have : Nonempty X := ⟨s⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun s => w s - w' s
  have a : matVal (Γ.stage t w m) ≤ matVal (Γ.stage t w' m) + (1 - t) * (w m - w' m) := by
    refine matVal_le_add fun i j => ?_
    unfold FiniteStochasticGame.Game.stage
    have : ∑ s', Γ.q m i j s' * w s' ≤ ∑ s', Γ.q m i j s' * w' s' + (w m - w' m) := by
      calc _ ≤ ∑ s', Γ.q m i j s' * (w' s' + (w m - w' m)) :=
            sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (by linarith [hm s']) (Γ.q_nonneg m i j s')
        _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, Γ.q_sum, one_mul]
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 1 - t by linarith)
    linarith
  have b : t * (w m - w' m) ≤ 0 := by linarith [hw m, hw' m]
  have : w m - w' m ≤ 0 := by by_contra h; nlinarith [mul_pos t0 (not_le.1 h)]
  linarith [hm s]

/-- **Fresh draws, possibly correlated.** Both values are equal at every discount, and they converge. -/
theorem fresh_value [Nonempty A₁] [Nonempty A₂] (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂)
    {law : S → A₁ → A₂ → ProbDist (Θ₁ × Θ₂)} (hF : IsFresh G law) (s₀ : S) (β : ProbDist (Θ₁ × Θ₂)) :
    (∀ γ ∈ Set.Ioo (0 : ℝ) 1, discountedValue G γ s₀ β = upperValue G γ s₀ β) ∧
    ∃ L : ℝ, Filter.Tendsto (fun γ => discountedValue G γ s₀ β) (nhdsWithin 1 (Set.Iio 1)) (nhds L) := by
  let lw : Option (S × A₁ × A₂) → ProbDist (Θ₁ × Θ₂) := fun o => o.elim β fun k => law k.1 k.2.1 k.2.2
  let Γ := freshGame G lw
  obtain ⟨v, hv, hL⟩ := limitStatement _ _ _ Γ
  have key : ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ X : S × Option (S × A₁ × A₂),
      discountedValue G γ X.1 (lw X.2) = v (1 - γ) X ∧ upperValue G γ X.1 (lw X.2) = v (1 - γ) X := fun γ hγ => by
    have h0 := hγ.1.le
    have h1 := hγ.2
    have t0 : 0 < 1 - γ := by linarith
    have t1 : 1 - γ < 1 := by linarith [hγ.1]
    have fx := (hv (1 - γ) ⟨t0, t1⟩ (v (1 - γ))).2 rfl
    have lo : ∀ X, matVal (Γ.stage (1 - γ) (fun X => discountedValue G γ X.1 (lw X.2)) X) ≤ discountedValue G γ X.1 (lw X.2) := by
      intro X
      obtain ⟨x, -, hx, -, hopt, -⟩ := matVal_saddle (Γ.stage (1 - γ) (fun X => discountedValue G γ X.1 (lw X.2)) X)
      obtain ⟨P, hP⟩ := exists_marg hx
      refine fresh_lower G hF h0 h1 X.1 (lw X.2) P _ fun Q => ?_
      obtain ⟨y, hy, hQ⟩ := exists_pure Q
      rw [← pure_mix (lw X.2) P Q _ x y hP hQ]
      refine hy.le_avg fun j => (hopt j).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
      rw [fresh_stage]; rfl
    have up : ∀ X, upperValue G γ X.1 (lw X.2) ≤ matVal (Γ.stage (1 - γ) (fun X => upperValue G γ X.1 (lw X.2)) X) := by
      intro X
      obtain ⟨-, y, -, hy, -, hopt⟩ := matVal_saddle (Γ.stage (1 - γ) (fun X => upperValue G γ X.1 (lw X.2)) X)
      obtain ⟨Q, hQ⟩ := exists_marg hy
      refine fresh_upper G hF h0 h1 X.1 (lw X.2) Q _ fun P => ?_
      obtain ⟨x, hx, hP⟩ := exists_pure P
      rw [← pure_mix (lw X.2) P Q _ x y hP hQ, swap_avg]
      refine hx.avg_le fun i => (le_of_eq (sum_congr rfl fun j _ => ?_)).trans (hopt i)
      rw [fresh_stage]; rfl
    intro X
    have a := shapley_compare Γ t0 t1 (w := v (1 - γ)) (fun s => (fx s).ge) lo X
    have b := shapley_compare Γ t0 t1 (w' := v (1 - γ)) up (fun s => (fx s).le) X
    have c := value_le_upper G (lw X.2) h0 h1 X.1
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun γ hγ => (key γ hγ (s₀, none)).1.trans (key γ hγ (s₀, none)).2.symm, ?_⟩
  obtain ⟨L, hL⟩ := hL (s₀, none)
  refine ⟨L, ?_⟩
  have tt : Filter.Tendsto (fun γ : ℝ => 1 - γ) (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt (fun γ : ℝ => 1 - γ) 1 := by fun_prop
      simpa using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    · filter_upwards [self_mem_nhdsWithin] with γ hγ
      exact sub_pos.2 (Set.mem_Iio.1 hγ)
  refine (hL.comp tt).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with γ hγ
  exact ((key γ hγ (s₀, none)).1).symm

/-- The site's conclusion when its contraction hypothesis holds with coefficient 0. -/
theorem limit_rho_zero [Nonempty Θ₁] [Nonempty Θ₂] [Nonempty A₁] [Nonempty A₂] (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂)
    (hD : UniformDobrushin G 0) (s₀ : S) (β : ProbDist (Θ₁ × Θ₂)) :
    ∃ L : ℝ, Filter.Tendsto (fun γ => discountedValue G γ s₀ β) (nhdsWithin 1 (Set.Iio 1)) (nhds L) := by
  refine (fresh_value G (law := fun s a b => G.K s a b (Classical.arbitrary _)) (fun s a b θ => ?_) s₀ β).2
  refine Subtype.ext (funext fun θ' => ?_)
  have h := hD.2.2 s a b θ (Classical.arbitrary _)
  have := (sum_eq_zero_iff_of_nonneg (s := univ) fun θ'' _ => abs_nonneg ((G.K s a b θ).1 θ'' - (G.K s a b (Classical.arbitrary _)).1 θ'')).1
    (le_antisymm (by linarith) (sum_nonneg fun _ _ => abs_nonneg _)) θ' (mem_univ _)
  exact sub_eq_zero.1 (abs_eq_zero.1 this)

end ContractingTypeGames
