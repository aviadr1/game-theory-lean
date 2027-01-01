import research.ContractingTypeGames.BlockComparison

/-! # Product kernels: the limit value exists

Special case of Left to Solve 194760. Main results: `product_kernel_limit`, `product_kernel_value`; quantitative form: `value_block`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open scoped Classical BigOperators

namespace ContractingTypeGames
open EndogenousResamplingUniformValue Finset FiniteStochasticGame
variable {S Θ₁ Θ₂ A₁ A₂ : Type} [Fintype S] [Fintype Θ₁] [Fintype Θ₂] [Fintype A₁] [Fintype A₂]

/-- `imitate`, with one strategy that works for every actual prior. -/
theorem imitate_all (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {K₁ : S → A₁ → A₂ → Θ₁ → ProbDist Θ₁}
    {K₂ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₂} (hK : IsProduct G K₁ K₂) {ρ : ℝ} (r0 : 0 ≤ ρ) (r1 : ρ < 1)
    (hc : Contracts K₁ ρ) (s₀ : S) (μ : ProbDist Θ₁) (σ : BehavStrat₁ S Θ₁ A₁ A₂) :
    ∃ σ' : BehavStrat₁ S Θ₁ A₁ A₂, ∀ β : ProbDist (Θ₁ × Θ₂), ∀ {γ : ℝ}, 0 ≤ γ → γ < 1 → ∀ σ₂ : BehavStrat₂ S Θ₂ A₁ A₂,
      |discountedPayoff G γ s₀ β σ' σ₂ - discountedPayoff G γ s₀ (prodDist μ (marg₂ β)) σ σ₂| ≤
        2 * (1 - γ) / (1 - γ * ρ) := by
  choose Q hQ hM using fun s a b x y => exists_coupling (K₁ s a b x) (K₁ s a b y)
  refine ⟨fk μ Q σ, fun β γ h0 h1 σ₂ => disc_close G s₀ _ _ _ _ _ _ h0 h1 r0 r1
    (stage_close G hK s₀ β μ Q hQ r0 (fun s a b x y => ?_) σ σ₂)⟩
  refine le_trans (le_of_eq ?_) ((hM s a b x y).trans ?_)
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by congr
  · split_ifs with h
    · subst h; simp
    · exact hc s a b x y

theorem marg₁_prod (μ : ProbDist Θ₁) (ν : ProbDist Θ₂) : marg₁ (prodDist μ ν) = μ :=
  Subtype.ext (funext fun x => by
    show ∑ y, μ.1 x * ν.1 y = _
    rw [← mul_sum, ν.2.2, mul_one])

/-- A strategy that guarantees almost the value from every pair of types, known or not to the opponent. -/
theorem robust [Nonempty A₁] (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {K₁ : S → A₁ → A₂ → Θ₁ → ProbDist Θ₁}
    {K₂ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₂} (hK : IsProduct G K₁ K₂) {ρ : ℝ} (r0 : 0 ≤ ρ) (r1 : ρ < 1)
    (c1 : Contracts K₁ ρ) (c2 : Contracts K₂ ρ) (μ : ProbDist Θ₁) (ν : ProbDist Θ₂) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1)
    {ε : ℝ} (hε : 0 < ε) (s : S) : ∃ σ : BehavStrat₁ S Θ₁ A₁ A₂, ∀ θ τ,
      discountedValue G γ s (prodDist μ ν) - ε - 2 * (2 * (1 - γ) / (1 - γ * ρ)) ≤ discountedPayoff G γ s (pt θ) σ τ := by
  obtain ⟨σ₀, hv⟩ := exists_lower G h0 h1 s (prodDist μ ν) hε
  obtain ⟨σ, hσ⟩ := imitate_all G hK r0 r1 c1 s μ σ₀
  refine ⟨σ, fun θ τ => ?_⟩
  obtain ⟨τ', hτ⟩ := imitate₂ G hK r0 r1 c2 s (prodDist μ ν) (marg₂ (pt θ)) τ
  have a := (abs_le.1 (hσ (pt θ) h0 h1 τ)).1
  have b := (abs_le.1 (hτ h0 h1 σ₀)).2
  rw [marg₁_prod] at b
  linarith [hv τ']

theorem swD_prod (μ : ProbDist Θ₁) (ν : ProbDist Θ₂) : swD (prodDist μ ν) = prodDist ν μ :=
  Subtype.ext (funext fun _ => mul_comm _ _)

theorem swap_product {G : ResamplingGame S Θ₁ Θ₂ A₁ A₂} {K₁ : S → A₁ → A₂ → Θ₁ → ProbDist Θ₁}
    {K₂ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₂} (hK : IsProduct G K₁ K₂) :
    IsProduct (swG G) (fun s b a => K₂ s a b) (fun s b a => K₁ s a b) :=
  fun s b a θ θ' => (hK s a b θ.swap θ'.swap).trans (mul_comm _ _)

/-- The discounted value is close to the discounted value of the block game at the rate `1 - γ ^ H`. -/
theorem value_block [Nonempty A₁] [Nonempty A₂] (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂)
    {K₁ : S → A₁ → A₂ → Θ₁ → ProbDist Θ₁}
    {K₂ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₂} (hK : IsProduct G K₁ K₂) {ρ : ℝ} (r0 : 0 ≤ ρ) (r1 : ρ < 1)
    (c1 : Contracts K₁ ρ) (c2 : Contracts K₂ ρ) (μ : ProbDist Θ₁) (ν : ProbDist Θ₂) (H : ℕ) (hH : 0 < H) :
    ∃ v : ℝ → S → ℝ, (∀ s, ∃ L, Filter.Tendsto (fun t => v t s) (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) ∧
      ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ s, |discountedValue G γ s (prodDist μ ν) - v (1 - γ ^ H) s| ≤
        (wdist γ H + 2 * (2 * (1 - γ) / (1 - γ * ρ))) / (1 - γ ^ H) ∧
        |-discountedValue (swG G) γ s (prodDist ν μ) - v (1 - γ ^ H) s| ≤
        (wdist γ H + 2 * (2 * (1 - γ) / (1 - γ * ρ))) / (1 - γ ^ H) := by
  have h := value_block_of_robust G (prodDist μ ν) (fun γ => 2 * (2 * (1 - γ) / (1 - γ * ρ)))
    (fun γ hγ => mul_nonneg two_pos.le (div_nonneg (by linarith [hγ.2]) (by nlinarith [mul_nonneg hγ.1.le r0, hγ.1, hγ.2])))
    (fun γ hγ ε hε s => robust G hK r0 r1 c1 c2 μ ν hγ.1.le hγ.2 hε s)
    (fun γ hγ ε hε s => by
      rw [swD_prod]
      exact robust (swG G) (swap_product hK) r0 r1 (fun s b a => c2 s a b) (fun s b a => c1 s a b) ν μ hγ.1.le hγ.2 hε s) H hH
  simpa only [swD_prod] using h

/-- **The game has a limit value for product kernels:** sup inf and inf sup have the same limit, for every prior. -/
theorem product_kernel_value [Nonempty Θ₁] [Nonempty Θ₂] [Nonempty A₁] [Nonempty A₂] (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂)
    {K₁ : S → A₁ → A₂ → Θ₁ → ProbDist Θ₁} {K₂ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₂} (hK : IsProduct G K₁ K₂)
    {ρ : ℝ} (hD : UniformDobrushin G ρ) (s₀ : S) :
    ∃ L : ℝ, ∀ β : ProbDist (Θ₁ × Θ₂),
      Filter.Tendsto (fun γ => discountedValue G γ s₀ β) (nhdsWithin 1 (Set.Iio 1)) (nhds L) ∧
      Filter.Tendsto (fun γ => upperValue G γ s₀ β) (nhdsWithin 1 (Set.Iio 1)) (nhds L) := by
  obtain ⟨c1, c2⟩ := contracts_factors G hK hD
  obtain ⟨r0, r1, -⟩ := id hD
  have r : 0 < 1 - ρ := by linarith
  let μ : ProbDist Θ₁ := pt (Classical.arbitrary Θ₁)
  let ν : ProbDist Θ₂ := pt (Classical.arbitrary Θ₂)
  obtain ⟨L, hL, -⟩ := limit_of_robust G (prodDist μ ν) (fun γ => 2 * (2 * (1 - γ) / (1 - γ * ρ))) (C := 4 / (1 - ρ))
    (by rw [le_div_iff₀ r]; linarith)
    (fun γ hγ => mul_nonneg two_pos.le (div_nonneg (by linarith [hγ.2]) (by nlinarith [mul_nonneg hγ.1.le r0, hγ.1, hγ.2])))
    (fun γ hγ => by
      have g : 0 ≤ 1 - γ := by linarith [hγ.2]
      have le : 1 - ρ ≤ 1 - γ * ρ := by nlinarith [hγ.2]
      calc 2 * (2 * (1 - γ) / (1 - γ * ρ)) = 4 * (1 - γ) / (1 - γ * ρ) := by ring
        _ ≤ 4 * (1 - γ) / (1 - ρ) := div_le_div_of_nonneg_left (by linarith) r le
        _ = 4 / (1 - ρ) * (1 - γ) := by ring)
    (fun γ hγ ε hε s => robust G hK r0 r1 c1 c2 μ ν hγ.1.le hγ.2 hε s)
    (fun γ hγ ε hε s => by
      rw [swD_prod]
      exact robust (swG G) (swap_product hK) r0 r1 (fun s b a => c2 s a b) (fun s b a => c1 s a b) ν μ hγ.1.le hγ.2 hε s) s₀
  refine ⟨L, fun β => ?_⟩
  have h := limit_indep_prior G hK hD s₀ _ β L hL
  exact ⟨h, h.congr' (by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with γ hγ using (value_exists G s₀ β hγ).symm)⟩

/-- **Product kernels.** The limit of the discounted values exists for every finite game whose type kernel is a
product and contracts, for every initial state and every prior; the limit does not depend on the prior. -/
theorem product_kernel_limit [Nonempty A₁] [Nonempty A₂] (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂)
    {K₁ : S → A₁ → A₂ → Θ₁ → ProbDist Θ₁} {K₂ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₂} (hK : IsProduct G K₁ K₂)
    {ρ : ℝ} (hD : UniformDobrushin G ρ) (s₀ : S) :
    ∃ L : ℝ, ∀ β : ProbDist (Θ₁ × Θ₂),
      Filter.Tendsto (fun γ => discountedValue G γ s₀ β) (nhdsWithin 1 (Set.Iio 1)) (nhds L) := by
  rcases isEmpty_or_nonempty (Θ₁ × Θ₂) with e | ne
  · exact ⟨0, fun β => absurd β.2.2 (by simp)⟩
  have : Nonempty Θ₁ := ne.map Prod.fst
  have : Nonempty Θ₂ := ne.map Prod.snd
  obtain ⟨L, h⟩ := product_kernel_value G hK hD s₀
  exact ⟨L, fun β => (h β).1⟩

end ContractingTypeGames
