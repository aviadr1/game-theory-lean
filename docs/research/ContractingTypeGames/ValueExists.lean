import research.ContractingTypeGames.FiniteHorizon
import research.FiniteStochasticGames.Limit

/-! # The discounted value exists for every finite game of the problem

`value_exists`: sup inf = inf sup at every discount factor in `(0, 1)` and every prior. No hypothesis on the type kernel. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open scoped Classical BigOperators

namespace ContractingTypeGames
open EndogenousResamplingUniformValue Finset FiniteStochasticGame
variable {S Θ₁ Θ₂ A₁ A₂ : Type} [Fintype S] [Fintype Θ₁] [Fintype Θ₂] [Fintype A₁] [Fintype A₂]

/-- The inf sup: the least level to which one strategy of player 2 holds player 1 against every strategy.
Meaningful for `γ` in `[0, 1)`; outside this range the infinite sum may be a junk value. -/
noncomputable def upperValue (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (γ : ℝ) (s₀ : S) (β : ProbDist (Θ₁ × Θ₂)) : ℝ :=
  sInf {v : ℝ | ∃ σ₂ : BehavStrat₂ S Θ₂ A₁ A₂, ∀ σ₁ : BehavStrat₁ S Θ₁ A₁ A₂, discountedPayoff G γ s₀ β σ₁ σ₂ ≤ v}

theorem upper_eq (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (γ : ℝ) (s₀ : S) (β : ProbDist (Θ₁ × Θ₂)) :
    upperValue G γ s₀ β = -discountedValue (swG G) γ s₀ (swD β) := by
  unfold upperValue discountedValue
  rw [Real.sInf_def]
  congr 2
  ext v
  rw [Set.mem_neg]
  constructor
  · rintro ⟨τ, h⟩
    refine ⟨sw₂ τ, fun σ => ?_⟩
    have e : σ = sw₁ (sw₂ σ : BehavStrat₁ S Θ₁ A₁ A₂) := rfl
    rw [e, disc_swap]; linarith [h (sw₂ σ)]
  · rintro ⟨τ, h⟩
    refine ⟨sw₁ τ, fun σ => ?_⟩
    have := h (sw₁ σ)
    have e : τ = sw₂ (sw₁ τ : BehavStrat₂ S Θ₂ A₁ A₂) := rfl
    rw [e, disc_swap] at this; linarith

/-- Weak duality, any prior. -/
theorem value_le_upper [Nonempty A₁] [Nonempty A₂] (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (β : ProbDist (Θ₁ × Θ₂))
    {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (s : S) : discountedValue G γ s β ≤ upperValue G γ s β := by
  refine csSup_le ⟨-1, fun _ _ _ => pt (Classical.arbitrary A₁), fun σ₂ => (abs_le.1 (disc_abs G s _ _ σ₂ h0 h1)).1⟩ ?_
  rintro a ⟨σ, ha⟩
  refine le_csInf ⟨1, fun _ _ _ => pt (Classical.arbitrary A₂), fun σ₁ => (abs_le.1 (disc_abs G s _ σ₁ _ h0 h1)).2⟩ ?_
  rintro b ⟨τ, hb⟩
  exact (ha τ).trans (hb σ)

/-! ### The discounted value exists for every finite game of the problem -/

theorem avg_le {X Y : Type} [Fintype X] [Fintype Y] (p : ProbDist X) (q : ProbDist Y) {F F' : X → Y → ℝ}
    (h : ∀ a b, F a b ≤ F' a b) : ∑ a, ∑ b, p.1 a * q.1 b * F a b ≤ ∑ a, ∑ b, p.1 a * q.1 b * F' a b :=
  sum_le_sum fun a _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h a b) (mul_nonneg (p.2.1 a) (q.2.1 b))

theorem avg_le_add {X Y : Type} [Fintype X] [Fintype Y] (p : ProbDist X) (q : ProbDist Y) {F F' : X → Y → ℝ} {k : ℝ}
    (h : ∀ a b, F a b ≤ F' a b + k) : ∑ a, ∑ b, p.1 a * q.1 b * F a b ≤ ∑ a, ∑ b, p.1 a * q.1 b * F' a b + k := by
  refine (avg_le p q h).trans (le_of_eq ?_)
  simp only [mul_add, sum_add_distrib, mass2]

theorem avg_abs {X Y : Type} [Fintype X] [Fintype Y] (p : ProbDist X) (q : ProbDist Y) {F F' : X → Y → ℝ} {k : ℝ}
    (h : ∀ a b, |F a b - F' a b| ≤ k) :
    |∑ a, ∑ b, p.1 a * q.1 b * F a b - ∑ a, ∑ b, p.1 a * q.1 b * F' a b| ≤ k := by
  have a := avg_le_add p q (F := F) (F' := F') (k := k) fun a b => by linarith [(abs_le.1 (h a b)).2]
  have b := avg_le_add p q (F := F') (F' := F) (k := k) fun a b => by linarith [(abs_le.1 (h a b)).1]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Cutting the discounted payoff after `H` stages. -/
theorem trunc (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) : ∀ H (k : ℝ), 0 ≤ k → ∀ s θ
    (σ : BehavStrat₁ S Θ₁ A₁ A₂) (τ : BehavStrat₂ S Θ₂ A₁ A₂),
    |k * discountedPayoff G γ s (pt θ) σ τ - Ev G H (fun t => k * ((1 - γ) * γ ^ t)) (fun _ => 0) s θ σ τ| ≤ k * γ ^ H := by
  intro H
  induction H with
  | zero =>
    intro k hk s θ σ τ
    simp only [Ev, sub_zero, pow_zero, abs_mul, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left (disc_abs G s _ σ τ h0 h1) hk
  | succ H ih =>
    intro k hk s θ σ τ
    have e : k * discountedPayoff G γ s (pt θ) σ τ = ∑ a, ∑ b, (fst₁ σ s θ.1).1 a * (fst₂ τ s θ.2).1 b *
        (k * (1 - γ) * G.r s θ a b + ∑ s', ∑ θ', (G.T s a b).1 s' * (G.K s a b θ).1 θ' *
          (k * γ * discountedPayoff G γ s' (pt θ') (sh₁ σ (s, a, b) θ.1) (sh₂ τ (s, a, b) θ.2))) := by
      rw [disc_split G h0 h1]
      simp only [mul_sum, mul_add]
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
      congr 1
      · ring
      · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [e]
    simp only [Ev]
    refine avg_abs _ _ fun a b => ?_
    have e1 : (fun t => k * ((1 - γ) * γ ^ (t + 1))) = fun t => k * γ * ((1 - γ) * γ ^ t) := by funext t; ring
    rw [e1, pow_zero, mul_one, add_sub_add_left_eq_sub, show k * γ ^ (H + 1) = k * γ * γ ^ H by ring]
    exact avg_abs _ _ fun s' θ' => ih (k * γ) (mul_nonneg hk h0) s' θ' _ _

theorem trunc_prior (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (H : ℕ) (s : S)
    (β : ProbDist (Θ₁ × Θ₂)) (σ : BehavStrat₁ S Θ₁ A₁ A₂) (τ : BehavStrat₂ S Θ₂ A₁ A₂) :
    Eb G β H (fun t => 1 * ((1 - γ) * γ ^ t)) (fun _ => 0) s σ τ ≤ discountedPayoff G γ s β σ τ + γ ^ H := by
  rw [disc_prior G h0 h1]
  have : ∑ θ, β.1 θ * γ ^ H = γ ^ H := by rw [← sum_mul, β.2.2, one_mul]
  rw [← this, ← sum_add_distrib]
  refine sum_le_sum fun θ _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (β.2.1 θ)
  have := (abs_le.1 (trunc G h0 h1 H 1 zero_le_one s θ σ τ)).1
  simp only [one_mul] at this ⊢
  linarith

theorem le_value [Nonempty A₂] (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (s : S)
    (β : ProbDist (Θ₁ × Θ₂)) {v : ℝ} (σ : BehavStrat₁ S Θ₁ A₁ A₂) (h : ∀ τ, v ≤ discountedPayoff G γ s β σ τ) :
    v ≤ discountedValue G γ s β :=
  le_csSup ⟨1, by
    rintro v ⟨σ, h⟩
    exact (h fun _ _ _ => pt (Classical.arbitrary A₂)).trans (abs_le.1 (disc_abs G s β σ _ h0 h1)).2⟩ ⟨σ, h⟩

theorem trunc_lower [Nonempty A₁] [Nonempty A₂] (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (H : ℕ)
    (s : S) (β : ProbDist (Θ₁ × Θ₂)) {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (σI : I → BehavStrat₁ S Θ₁ A₁ A₂) (τJ : J → BehavStrat₂ S Θ₂ A₁ A₂) (hJ : Complete₂ G H τJ) :
    matVal (fun i j => Eb G β H (fun t => 1 * ((1 - γ) * γ ^ t)) (fun _ => 0) s (σI i) (τJ j)) - γ ^ H ≤
      discountedValue G γ s β := by
  obtain ⟨x, hx, hopt⟩ := exists_optimal (fun i j => Eb G β H (fun t => 1 * ((1 - γ) * γ ^ t)) (fun _ => 0) s (σI i) (τJ j))
  obtain ⟨σ', hσ'⟩ := mix_all G H s x hx.1 σI
  simp only [hx.2, one_mul] at hσ'
  refine le_value G h0 h1 s β σ' fun τ => ?_
  obtain ⟨w, w0, w1, hw⟩ := hJ τ
  have g : matVal (fun i j => Eb G β H (fun t => 1 * ((1 - γ) * γ ^ t)) (fun _ => 0) s (σI i) (τJ j)) ≤
      Eb G β H (fun t => 1 * ((1 - γ) * γ ^ t)) (fun _ => 0) s σ' τ := by
    set m := matVal (fun i j => Eb G β H (fun t => 1 * ((1 - γ) * γ ^ t)) (fun _ => 0) s (σI i) (τJ j))
    calc m = ∑ j, w j * m := by rw [← sum_mul, w1, one_mul]
      _ ≤ ∑ j, w j * ∑ i, x i * Eb G β H (fun t => 1 * ((1 - γ) * γ ^ t)) (fun _ => 0) s (σI i) (τJ j) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hopt j) (w0 j)
      _ = _ := by
        simp only [Eb, hw, hσ', mul_sum]
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  linarith [trunc_prior G h0 h1 H s β σ' τ]

theorem Eb_swap (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (β : ProbDist (Θ₁ × Θ₂)) (H c s)
    (σ : BehavStrat₁ S Θ₁ A₁ A₂) (τ : BehavStrat₂ S Θ₂ A₁ A₂) :
    Eb (swG G) (swD β) H c (fun _ => 0) s (sw₂ τ) (sw₁ σ) = -Eb G β H c (fun _ => 0) s σ τ := by
  unfold Eb
  rw [← sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.prodComm Θ₂ Θ₁) _ _ fun θ => ?_
  have := Ev_swap G H c (fun _ => 0) s θ.swap σ τ
  rw [Prod.swap_swap, neg_zero] at this
  rw [this, mul_neg]; rfl

/-- **The discounted value exists** (sup inf = inf sup) for every finite game of the problem and every prior. -/
theorem value_exists [Nonempty A₁] [Nonempty A₂] (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (s : S) (β : ProbDist (Θ₁ × Θ₂))
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) : upperValue G γ s β = discountedValue G γ s β := by
  have h0 := hγ.1.le
  have h1 := hγ.2
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (value_le_upper G β h0 h1 s)
  obtain ⟨H, hH⟩ := exists_pow_lt_of_lt_one (half_pos hε) h1
  let σI : Plan S A₂ A₁ Θ₁ A₁ H → BehavStrat₁ S Θ₁ A₁ A₂ := fun i => sw₂ (ext H i)
  let τJ : Plan S A₁ A₂ Θ₂ A₂ H → BehavStrat₂ S Θ₂ A₁ A₂ := ext H
  have a := trunc_lower G h0 h1 H s β σI τJ (complete_ext G H)
  have b := trunc_lower (swG G) h0 h1 H s (swD β) (fun j => sw₂ (τJ j)) (fun i => sw₁ (σI i)) (complete_ext (swG G) H)
  simp only [Eb_swap] at b
  rw [matVal_neg_transpose (fun i j => Eb G β H (fun t => 1 * ((1 - γ) * γ ^ t)) (fun _ => 0) s (σI i) (τJ j))] at b
  rw [upper_eq]
  linarith

theorem exists_lower [Nonempty A₁] (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (s : S)
    (β : ProbDist (Θ₁ × Θ₂)) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : BehavStrat₁ S Θ₁ A₁ A₂, ∀ τ, discountedValue G γ s β - ε ≤ discountedPayoff G γ s β σ τ := by
  obtain ⟨v, ⟨σ, hv⟩, hlt⟩ := exists_lt_of_lt_csSup
    (s := {v : ℝ | ∃ σ₁ : BehavStrat₁ S Θ₁ A₁ A₂, ∀ σ₂ : BehavStrat₂ S Θ₂ A₁ A₂, v ≤ discountedPayoff G γ s β σ₁ σ₂})
    ⟨-1, fun _ _ _ => pt (Classical.arbitrary A₁), fun σ₂ => (abs_le.1 (disc_abs G s _ _ σ₂ h0 h1)).1⟩
    (sub_lt_self (discountedValue G γ s β) hε)
  exact ⟨σ, fun τ => hlt.le.trans (hv τ)⟩

theorem exists_upper [Nonempty A₁] [Nonempty A₂] (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (s : S)
    (β : ProbDist (Θ₁ × Θ₂)) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : BehavStrat₂ S Θ₂ A₁ A₂, ∀ σ, discountedPayoff G γ s β σ τ ≤ discountedValue G γ s β + ε := by
  obtain ⟨τ, h⟩ := exists_lower (swG G) hγ.1.le hγ.2 s (swD β) hε
  refine ⟨sw₁ τ, fun σ => ?_⟩
  have := h (sw₁ σ)
  have e : τ = sw₂ (sw₁ τ : BehavStrat₂ S Θ₂ A₁ A₂) := rfl
  rw [e, disc_swap] at this
  have u := value_exists G s β hγ
  rw [upper_eq] at u
  linarith

/-- A plan of player 2 that works from every pair of types is such a plan of player 1 in the exchanged game. -/
theorem robust_swap [Nonempty A₁] [Nonempty A₂] (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (s : S)
    (β : ProbDist (Θ₁ × Θ₂)) {k : ℝ} (h : ∃ τ : BehavStrat₂ S Θ₂ A₁ A₂, ∀ θ σ,
      discountedPayoff G γ s (pt θ) σ τ ≤ discountedValue G γ s β + k) :
    ∃ σ : BehavStrat₁ S Θ₂ A₂ A₁, ∀ θ τ, discountedValue (swG G) γ s (swD β) - k ≤ discountedPayoff (swG G) γ s (pt θ) σ τ := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨sw₂ τ, fun θ σ => ?_⟩
  have e : (pt θ : ProbDist (Θ₂ × Θ₁)) = swD (pt θ.swap) := Subtype.ext (funext fun z => by
    simp only [swD, pt, Prod.swap_injective.eq_iff]
    congr)
  have e' : σ = sw₁ (sw₂ σ : BehavStrat₁ S Θ₁ A₁ A₂) := rfl
  rw [e, e', disc_swap]
  have u := value_exists G s β hγ
  rw [upper_eq] at u
  linarith [hτ θ.swap (sw₂ σ)]

end ContractingTypeGames
