import research.ContractingTypeGames.BlockComparison

/-! # Player 2's type has memory and drives player 1's next type: the limit value exists

Main results: `positive_kernel_limit` and `prior_gap`. All entries of player 2's kernel are positive. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open scoped Classical BigOperators

namespace ContractingTypeGames
open EndogenousResamplingUniformValue Finset FiniteStochasticGame
variable {S Θ₁ Θ₂ A₁ A₂ : Type} [Fintype S] [Fintype Θ₁] [Fintype Θ₂] [Fintype A₁] [Fintype A₂]

/-! ### A bounded gap when every entry of player 2's kernel is positive -/

/-- Given the actions and the OLD type of player 2, the two next types are independent, and neither law depends on
the old type of player 1. -/
def DrivenBy₂ {S Θ₁ Θ₂ A₁ A₂ : Type} [Fintype S] [Fintype Θ₁] [Fintype Θ₂] [Fintype A₁] [Fintype A₂]
    (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (K₁ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₁) (K₂ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₂) : Prop :=
  ∀ s a b x y x' y', (G.K s a b (x, y)).1 (x', y') = (K₁ s a b y).1 x' * (K₂ s a b y).1 y'

theorem driven_eq {G : ResamplingGame S Θ₁ Θ₂ A₁ A₂} {K₁ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₁} {K₂ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₂}
    (hK : DrivenBy₂ G K₁ K₂) (s a b x y) : G.K s a b (x, y) = prodDist (K₁ s a b y) (K₂ s a b y) :=
  Subtype.ext (funext fun θ => hK s a b x y θ.1 θ.2)

/-- Play `σ` as if the first own type were `x₀`. -/
def fx (σ : BehavStrat₁ S Θ₁ A₁ A₂) (x₀ : Θ₁) : BehavStrat₁ S Θ₁ A₁ A₂ := fun t h p => σ t h (Function.update p 0 x₀)

theorem fst_fx (σ : BehavStrat₁ S Θ₁ A₁ A₂) (x₀ : Θ₁) (s x) : fst₁ (fx σ x₀) s x = fst₁ σ s x₀ := by
  show σ 0 _ _ = σ 0 _ _
  congr 1
  funext i
  rw [Fin.fin_one_eq_zero i]; simp

theorem sh_fx (σ : BehavStrat₁ S Θ₁ A₁ A₂) (x₀ : Θ₁) (k x) : sh₁ (fx σ x₀) k x = sh₁ σ k x₀ := by
  funext t h p
  show σ _ _ (Function.update (cQ x p) 0 x₀) = σ _ _ (cQ x₀ p)
  congr 1
  exact Fin.update_cons_zero _ _ _

/-- Player 1's first type matters for the first payoff only. -/
theorem fx_close {G : ResamplingGame S Θ₁ Θ₂ A₁ A₂} {K₁ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₁} {K₂ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₂}
    (hK : DrivenBy₂ G K₁ K₂) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (s x x₀ y) (σ : BehavStrat₁ S Θ₁ A₁ A₂)
    (τ : BehavStrat₂ S Θ₂ A₁ A₂) :
    |discountedPayoff G γ s (pt (x, y)) (fx σ x₀) τ - discountedPayoff G γ s (pt (x₀, y)) σ τ| ≤ 2 * (1 - γ) := by
  rw [disc_split G h0 h1, disc_split G h0 h1]
  simp only [fst_fx, sh_fx, driven_eq hK]
  refine avg_abs _ _ fun a b => ?_
  rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_pos (by linarith : 0 < 1 - γ)]
  have := abs_le.1 (G.r_bound s (x, y) a b)
  have := abs_le.1 (G.r_bound s (x₀, y) a b)
  have : |G.r s (x, y) a b - G.r s (x₀, y) a b| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  nlinarith

/-- Choose the plan by the first own type of player 2. -/
def gl (c : Θ₂ → BehavStrat₂ S Θ₂ A₁ A₂) : BehavStrat₂ S Θ₂ A₁ A₂ := fun t h p => c (p 0) t h p

theorem disc_gl (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (s x y)
    (σ : BehavStrat₁ S Θ₁ A₁ A₂) (c : Θ₂ → BehavStrat₂ S Θ₂ A₁ A₂) :
    discountedPayoff G γ s (pt (x, y)) σ (gl c) = discountedPayoff G γ s (pt (x, y)) σ (c y) := by
  rw [disc_split G h0 h1, disc_split G h0 h1]; rfl

theorem disc_prod (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (s) (α : ProbDist Θ₁) (β : ProbDist Θ₂)
    (σ : BehavStrat₁ S Θ₁ A₁ A₂) (τ : BehavStrat₂ S Θ₂ A₁ A₂) :
    discountedPayoff G γ s (prodDist α β) σ τ = ∑ x, α.1 x * ∑ y, β.1 y * discountedPayoff G γ s (pt (x, y)) σ τ := by
  rw [disc_prior G h0 h1, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => mul_assoc _ _ _

theorem disc_pt_prod (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (s) (x₀ : Θ₁) (β : ProbDist Θ₂)
    (σ : BehavStrat₁ S Θ₁ A₁ A₂) (τ : BehavStrat₂ S Θ₂ A₁ A₂) :
    discountedPayoff G γ s (prodDist (pt x₀) β) σ τ = ∑ y, β.1 y * discountedPayoff G γ s (pt (x₀, y)) σ τ := by
  rw [disc_prod G h0 h1]
  simp [pt]

theorem avg1_le {X : Type} [Fintype X] (p : ProbDist X) {F : X → ℝ} {k : ℝ} (h : ∀ x, F x ≤ k) : ∑ x, p.1 x * F x ≤ k := by
  calc _ ≤ ∑ x, p.1 x * k := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.2.1 x)
    _ = k := by rw [← sum_mul, p.2.2, one_mul]

/-- The largest value with a known pair of types. -/
noncomputable def Mv (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (γ : ℝ) (s : S) : ℝ := ⨆ θ, discountedValue G γ s (pt θ)
/-- What one plan of player 1 guarantees against every pair of types. -/
noncomputable def mv (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (γ : ℝ) (s : S) : ℝ :=
  sSup {v | ∃ σ : BehavStrat₁ S Θ₁ A₁ A₂, ∀ θ (τ : BehavStrat₂ S Θ₂ A₁ A₂), v ≤ discountedPayoff G γ s (pt θ) σ τ}

section
variable [Nonempty Θ₁] [Nonempty Θ₂] [Nonempty A₁] [Nonempty A₂] (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {γ : ℝ}

theorem le_Mv (s θ) : discountedValue G γ s (pt θ) ≤ Mv G γ s := le_ciSup (f := fun θ => discountedValue G γ s (pt θ)) (Set.finite_range _).bddAbove θ

theorem le_mv (h0 : 0 ≤ γ) (h1 : γ < 1) (s) {v : ℝ} (σ : BehavStrat₁ S Θ₁ A₁ A₂)
    (h : ∀ θ τ, v ≤ discountedPayoff G γ s (pt θ) σ τ) : v ≤ mv G γ s :=
  le_csSup ⟨1, by
    rintro v ⟨σ, h⟩
    exact (h (Classical.arbitrary _) fun _ _ _ => pt (Classical.arbitrary A₂)).trans (abs_le.1 (disc_abs G s _ σ _ h0 h1)).2⟩ ⟨σ, h⟩

theorem exists_mv (h0 : 0 ≤ γ) (h1 : γ < 1) (s) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : BehavStrat₁ S Θ₁ A₁ A₂, ∀ θ τ, mv G γ s - ε ≤ discountedPayoff G γ s (pt θ) σ τ := by
  obtain ⟨v, ⟨σ, hv⟩, hlt⟩ := exists_lt_of_lt_csSup
    (s := {v | ∃ σ : BehavStrat₁ S Θ₁ A₁ A₂, ∀ θ (τ : BehavStrat₂ S Θ₂ A₁ A₂), v ≤ discountedPayoff G γ s (pt θ) σ τ})
    ⟨-1, fun _ _ _ => pt (Classical.arbitrary A₁), fun θ σ₂ => (abs_le.1 (disc_abs G s _ _ σ₂ h0 h1)).1⟩
    (sub_lt_self (mv G γ s) hε)
  exact ⟨σ, fun θ τ => hlt.le.trans (hv θ τ)⟩

theorem mv_le (h0 : 0 ≤ γ) (h1 : γ < 1) (s) (β : ProbDist (Θ₁ × Θ₂)) : mv G γ s ≤ discountedValue G γ s β := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨σ, h⟩ := exists_mv G h0 h1 s hε
  have := le_value G h0 h1 s β σ (v := mv G γ s - ε) fun τ => by
    rw [disc_prior G h0 h1]
    calc mv G γ s - ε = ∑ θ, β.1 θ * (mv G γ s - ε) := by rw [← sum_mul, β.2.2, one_mul]
      _ ≤ _ := sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (h θ τ) (β.2.1 θ)
  linarith

/-- Against a fixed plan player 2 has a reply that holds it to the value. -/
theorem exists_reply (h0 : 0 ≤ γ) (h1 : γ < 1) (s) (β : ProbDist (Θ₁ × Θ₂)) (σ : BehavStrat₁ S Θ₁ A₁ A₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ, discountedPayoff G γ s β σ τ ≤ discountedValue G γ s β + ε := by
  by_contra h
  push Not at h
  linarith [le_value G h0 h1 s β σ fun τ => (h τ).le]

variable {G} {K₁ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₁} {K₂ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₂} (hK : DrivenBy₂ G K₁ K₂)
include hK

/-- Step (1). -/
theorem step1 (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (s) (α : ProbDist Θ₁) (β : ProbDist Θ₂) (x₀ : Θ₁) :
    discountedValue G γ s (prodDist α β) ≤ discountedValue G γ s (prodDist (pt x₀) β) + 2 * (1 - γ) := by
  have h0 := hγ.1.le
  have h1 := hγ.2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨τ, hτ⟩ := exists_upper G hγ s (prodDist (pt x₀) β) hε
  refine csSup_le ⟨-1, fun _ _ _ => pt (Classical.arbitrary A₁), fun σ₂ => (abs_le.1 (disc_abs G s _ _ σ₂ h0 h1)).1⟩ ?_
  rintro v ⟨σ, hv⟩
  refine (hv τ).trans ?_
  rw [disc_prod G h0 h1]
  refine avg1_le α fun x => ?_
  have a := hτ (fx σ x)
  rw [disc_pt_prod G h0 h1] at a
  have : ∑ y, β.1 y * discountedPayoff G γ s (pt (x, y)) σ τ ≤
      ∑ y, β.1 y * discountedPayoff G γ s (pt (x₀, y)) (fx σ x) τ + 2 * (1 - γ) := by
    calc _ ≤ ∑ y, β.1 y * (discountedPayoff G γ s (pt (x₀, y)) (fx σ x) τ + 2 * (1 - γ)) :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
            (by linarith [(abs_le.1 (fx_close hK h0 h1 s x₀ x y σ τ)).1]) (β.2.1 y)
      _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, β.2.2, one_mul]
  linarith

/-- Step (2): every law with weights at least `δ` gives a value well below `Mv`, if `mv` is well below `Mv`. -/
theorem step2 (h0 : 0 ≤ γ) (h1 : γ < 1) (s) (β : ProbDist Θ₂) {δ : ℝ} (hδ : 0 ≤ δ) (hβ : ∀ y, δ ≤ β.1 y) (x₀ : Θ₁) :
    discountedValue G γ s (prodDist (pt x₀) β) ≤ (1 - δ) * Mv G γ s + δ * (mv G γ s + 2 * (1 - γ)) := by
  refine csSup_le ⟨-1, fun _ _ _ => pt (Classical.arbitrary A₁), fun σ₂ => (abs_le.1 (disc_abs G s _ _ σ₂ h0 h1)).1⟩ ?_
  rintro v ⟨σ, hv⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have r : ∀ y, ∃ τ, discountedPayoff G γ s (pt (x₀, y)) σ τ ≤ Mv G γ s + ε := fun y => by
    obtain ⟨τ, h⟩ := exists_reply G h0 h1 s (pt (x₀, y)) σ hε
    exact ⟨τ, h.trans (by linarith [le_Mv G (γ := γ) s (x₀, y)])⟩
  choose c hc using r
  by_cases big : Mv G γ s ≤ mv G γ s + 2 * (1 - γ)
  · have a := hv (gl c)
    rw [disc_pt_prod G h0 h1] at a
    simp only [disc_gl G h0 h1] at a
    have := avg1_le β hc
    nlinarith
  · obtain ⟨⟨x, y₀⟩, τ₀, hτ⟩ : ∃ θ τ, discountedPayoff G γ s (pt θ) (fx σ x₀) τ < mv G γ s + ε := by
      by_contra h
      push Not at h
      linarith [le_mv G h0 h1 s _ h]
    have t := (abs_le.1 (fx_close hK h0 h1 s x x₀ y₀ σ τ₀)).1
    have a := hv (gl (Function.update c y₀ τ₀))
    rw [disc_pt_prod G h0 h1] at a
    simp only [disc_gl G h0 h1] at a
    have b : ∀ y, β.1 y * discountedPayoff G γ s (pt (x₀, y)) σ (Function.update c y₀ τ₀ y) ≤
        β.1 y * (Mv G γ s + ε) + if y = y₀ then β.1 y₀ * (mv G γ s + 2 * (1 - γ) - Mv G γ s) else 0 := fun y => by
      split_ifs with e
      · subst e
        rw [Function.update_self, ← mul_add]
        exact mul_le_mul_of_nonneg_left (by linarith) (β.2.1 y)
      · rw [Function.update_of_ne e, add_zero]
        exact mul_le_mul_of_nonneg_left (hc y) (β.2.1 y)
    have d := sum_le_sum fun y (_ : y ∈ univ) => b y
    rw [sum_add_distrib, ← sum_mul, β.2.2, one_mul, sum_ite_eq' univ y₀, if_pos (mem_univ _)] at d
    push Not at big
    nlinarith [hβ y₀]

end

theorem disc_congr₂ (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (s : S) (θ : Θ₁ × Θ₂)
    {τ τ' : BehavStrat₂ S Θ₂ A₁ A₂} (h : ∀ t h p, hd t h = s → τ t h p = τ' t h p) (σ : BehavStrat₁ S Θ₁ A₁ A₂) :
    discountedPayoff G γ s (pt θ) σ τ = discountedPayoff G γ s (pt θ) σ τ' := by
  have e1 : fst₂ τ s θ.2 = fst₂ τ' s θ.2 := h 0 _ _ rfl
  have e2 : ∀ a b, sh₂ τ (s, a, b) θ.2 = sh₂ τ' (s, a, b) θ.2 := fun a b =>
    funext fun t => funext fun h' => funext fun p => h (t + 1) _ _ rfl
  rw [disc_split G h0 h1, disc_split G h0 h1]
  simp only [e1, e2]

/-- `restart` for player 2. -/
def restart₂ (P : ProbDist A₂) (c : S × A₁ × A₂ → S → BehavStrat₂ S Θ₂ A₁ A₂) : BehavStrat₂ S Θ₂ A₁ A₂ := fun t =>
  match t with
  | 0 => fun _ _ => P
  | t + 1 => fun h q => c (h.1 0) (hd t (tP h)) t (tP h) (tQ q)

theorem avg_state {X Y : Type} [Fintype X] [Fintype Y] (p : ProbDist X) (q : ProbDist Y) (f : X → ℝ) :
    ∑ a, ∑ b, p.1 a * q.1 b * f a = ∑ a, p.1 a * f a := by
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_mul, ← mul_sum, q.2.2, mul_one]

section
variable [Nonempty Θ₁] [Nonempty Θ₂] [Nonempty A₁] [Nonempty A₂] {G : ResamplingGame S Θ₁ Θ₂ A₁ A₂} {γ : ℝ}

/-- The matrix game of the public transition with continuation `mv`. -/
noncomputable def Phim (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (γ : ℝ) (s : S) (a : A₁) (b : A₂) : ℝ := ∑ s', (G.T s a b).1 s' * mv G γ s'

/-- Step (3). -/
theorem step3 (h0 : 0 ≤ γ) (h1 : γ < 1) (s) : -(1 - γ) + γ * matVal (Phim G γ s) ≤ mv G γ s := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  choose c hc using fun s' => exists_mv G h0 h1 s' hε
  obtain ⟨x, hx, hopt⟩ := exists_optimal (Phim G γ s)
  let P : ProbDist A₁ := ⟨x, hx⟩
  have := le_mv G h0 h1 s (v := -(1 - γ) + γ * matVal (Phim G γ s) - ε) (restart (fun _ => P) fun _ s' => c s') fun θ τ => by
    rw [disc_split G h0 h1]
    show _ ≤ ∑ a, ∑ b, P.1 a * (fst₂ τ s θ.2).1 b * _
    have A : γ * matVal (Phim G γ s) ≤ ∑ a, ∑ b, P.1 a * (fst₂ τ s θ.2).1 b * (γ * Phim G γ s a b) := by
      have : ∑ a, ∑ b, P.1 a * (fst₂ τ s θ.2).1 b * (γ * Phim G γ s a b) =
          γ * ∑ b, (fst₂ τ s θ.2).1 b * ∑ a, x a * Phim G γ s a b := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by show x _ * _ * _ = _; ring
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ h0
      calc matVal (Phim G γ s) = ∑ b, (fst₂ τ s θ.2).1 b * matVal (Phim G γ s) := by rw [← sum_mul, (fst₂ τ s θ.2).2.2, one_mul]
        _ ≤ _ := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hopt b) ((fst₂ τ s θ.2).2.1 b)
    have B := avg_le_add P (fst₂ τ s θ.2) (F := fun a b => γ * Phim G γ s a b) (k := (1 - γ) + ε)
      (F' := fun a b => (1 - γ) * G.r s θ a b + ∑ s', ∑ θ', (G.T s a b).1 s' * (G.K s a b θ).1 θ' *
        (γ * discountedPayoff G γ s' (pt θ') (sh₁ (restart (fun _ => P) fun _ s' => c s') (s, a, b) θ.1) (sh₂ τ (s, a, b) θ.2)))
      fun a b => by
        have e : γ * Phim G γ s a b = ∑ s', ∑ θ', (G.T s a b).1 s' * (G.K s a b θ).1 θ' * (γ * mv G γ s') := by
          rw [avg_state (G.T s a b) (G.K s a b θ) fun s' => γ * mv G γ s']
          unfold Phim
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        have f := avg_le_add (G.T s a b) (G.K s a b θ) (F := fun s' _ => γ * mv G γ s') (k := ε) (F' := fun s' θ' =>
          γ * discountedPayoff G γ s' (pt θ') (sh₁ (restart (fun _ => P) fun _ s' => c s') (s, a, b) θ.1) (sh₂ τ (s, a, b) θ.2))
          fun s' θ' => by
            rw [disc_congr G h0 h1 s' θ' (σ' := c s') (fun t h p e => by
              show c (hd t h) t h p = _
              rw [e])]
            have := hc s' θ' (sh₂ τ (s, a, b) θ.2)
            nlinarith
        have r := (abs_le.1 (G.r_bound s θ a b)).1
        rw [e]
        nlinarith
    linarith
  linarith

variable {K₁ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₁} {K₂ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₂} (hK : DrivenBy₂ G K₁ K₂)
include hK

/-- Step (4). -/
theorem step4 (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {δ g : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hK₂ : ∀ s a b y y', δ ≤ (K₂ s a b y).1 y')
    (hg : ∀ s, Mv G γ s - mv G γ s ≤ g) (s) (θ : Θ₁ × Θ₂) :
    discountedValue G γ s (pt θ) ≤ (1 - γ) + γ * (matVal (Phim G γ s) + ((1 - δ) * g + 4 * (1 - γ))) := by
  have h0 := hγ.1.le
  have h1 := hγ.2
  obtain ⟨x, y⟩ := θ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  choose c hc using fun (k : S × A₁ × A₂) s' => exists_upper G hγ s' (prodDist (K₁ k.1 k.2.1 k.2.2 y) (K₂ k.1 k.2.1 k.2.2 y)) hε
  have val : ∀ a b s', discountedValue G γ s' (prodDist (K₁ s a b y) (K₂ s a b y)) ≤ mv G γ s' + ((1 - δ) * g + 4 * (1 - γ)) := fun a b s' => by
    have a1 := step1 hK hγ s' (K₁ s a b y) (K₂ s a b y) x
    have a2 := step2 hK h0 h1 s' (K₂ s a b y) hδ (hK₂ s a b y) x
    nlinarith [hg s']
  obtain ⟨q, hq, hopt⟩ := exists_optimal (fun b a => -Phim G γ s a b)
  rw [matVal_neg_transpose] at hopt
  let Q : ProbDist A₂ := ⟨q, hq⟩
  refine csSup_le ⟨-1, fun _ _ _ => pt (Classical.arbitrary A₁), fun σ₂ => (abs_le.1 (disc_abs G s _ _ σ₂ h0 h1)).1⟩ ?_
  rintro v ⟨σ, hv⟩
  refine (hv (restart₂ Q c)).trans ?_
  rw [disc_split G h0 h1]
  show ∑ a, ∑ b, (fst₁ σ s x).1 a * Q.1 b * _ ≤ _
  have A : ∑ a, ∑ b, (fst₁ σ s x).1 a * Q.1 b * (γ * Phim G γ s a b) ≤ γ * matVal (Phim G γ s) := by
    have : ∑ a, ∑ b, (fst₁ σ s x).1 a * Q.1 b * (γ * Phim G γ s a b) =
        γ * ∑ a, (fst₁ σ s x).1 a * ∑ b, q b * Phim G γ s a b := by
      simp only [mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by show _ * q _ * _ = _; ring
    rw [this]
    refine mul_le_mul_of_nonneg_left (avg1_le _ fun a => ?_) h0
    have := hopt a
    simp only [mul_neg, sum_neg_distrib] at this
    linarith
  have B := avg_le_add (fst₁ σ s x) Q (F' := fun a b => γ * Phim G γ s a b) (k := (1 - γ) + γ * ((1 - δ) * g + 4 * (1 - γ)) + ε)
    (F := fun a b => (1 - γ) * G.r s (x, y) a b + ∑ s', ∑ θ', (G.T s a b).1 s' * (G.K s a b (x, y)).1 θ' *
      (γ * discountedPayoff G γ s' (pt θ') (sh₁ σ (s, a, b) x) (sh₂ (restart₂ Q c) (s, a, b) y)))
    fun a b => by
      have e : ∑ s', ∑ θ', (G.T s a b).1 s' * (G.K s a b (x, y)).1 θ' *
          (γ * discountedPayoff G γ s' (pt θ') (sh₁ σ (s, a, b) x) (sh₂ (restart₂ Q c) (s, a, b) y)) =
          ∑ s', (G.T s a b).1 s' * (γ * discountedPayoff G γ s' (prodDist (K₁ s a b y) (K₂ s a b y)) (sh₁ σ (s, a, b) x) (c (s, a, b) s')) := by
        refine sum_congr rfl fun s' _ => ?_
        rw [disc_prior G h0 h1 s' (prodDist _ _), driven_eq hK, mul_sum, mul_sum]
        refine sum_congr rfl fun θ' _ => ?_
        rw [disc_congr₂ G h0 h1 s' θ' (τ' := c (s, a, b) s') (fun t h p e => by
          show c (s, a, b) (hd t h) t h p = _
          rw [e])]
        ring
      have f : ∑ s', (G.T s a b).1 s' * (γ * discountedPayoff G γ s' (prodDist (K₁ s a b y) (K₂ s a b y)) (sh₁ σ (s, a, b) x) (c (s, a, b) s')) ≤
          ∑ s', (G.T s a b).1 s' * (γ * mv G γ s' + (γ * ((1 - δ) * g + 4 * (1 - γ)) + ε)) :=
        sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (by
          have u := hc (s, a, b) s' (sh₁ σ (s, a, b) x)
          have w := val a b s'
          simp only at u
          have := mul_le_mul_of_nonneg_left (u.trans (add_le_add_left w ε)) h0
          nlinarith) ((G.T s a b).2.1 s')
      have k : ∑ s', (G.T s a b).1 s' * (γ * mv G γ s' + (γ * ((1 - δ) * g + 4 * (1 - γ)) + ε)) =
          γ * Phim G γ s a b + (γ * ((1 - δ) * g + 4 * (1 - γ)) + ε) := by
        simp only [mul_add ((G.T s a b).1 _) (γ * _), sum_add_distrib, ← sum_mul, (G.T s a b).2.2, one_mul]
        unfold Phim
        rw [mul_sum]
        congr 1
        exact sum_congr rfl fun _ _ => by ring
      have r := (abs_le.1 (G.r_bound s (x, y) a b)).2
      simp only [e]
      nlinarith
  linarith

/-- The gap between a known start and the worst start, in every public state. -/
theorem gap (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hK₂ : ∀ s a b y y', δ ≤ (K₂ s a b y).1 y') (s : S) :
    Mv G γ s - mv G γ s ≤ 6 * (1 - γ) / δ := by
  have : Nonempty S := ⟨s⟩
  obtain ⟨z, hz⟩ := Finite.exists_max fun s => Mv G γ s - mv G γ s
  have u : Mv G γ z ≤ _ := ciSup_le fun θ => step4 hK hγ hδ.le hδ1 hK₂ hz z θ
  have l := step3 (G := G) hγ.1.le hγ.2 z
  have p : 0 ≤ Mv G γ z - mv G γ z := by
    have t := Classical.arbitrary (Θ₁ × Θ₂)
    linarith [mv_le G hγ.1.le hγ.2 z (pt t), le_Mv G (γ := γ) z t]
  refine (hz s).trans ((le_div_iff₀ hδ).2 ?_)
  have h0 := hγ.1
  have h1 := hγ.2
  set g := Mv G γ z - mv G γ z
  have q : γ * ((1 - δ) * g) ≤ (1 - δ) * g := mul_le_of_le_one_left (mul_nonneg (by linarith) p) h1.le
  nlinarith

/-- One plan of player 2 holds every pair of types near `Mv`. -/
theorem upper_all (h0 : 0 ≤ γ) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (s) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : BehavStrat₂ S Θ₂ A₁ A₂, ∀ θ σ, discountedPayoff G γ s (pt θ) σ τ ≤ Mv G γ s + 2 * (1 - γ) + ε := by
  let x₀ := Classical.arbitrary Θ₁
  choose c hc using fun y => exists_upper G hγ s (pt (x₀, y)) hε
  refine ⟨gl c, fun ⟨x, y⟩ σ => ?_⟩
  rw [disc_gl G h0 hγ.2]
  have a := (abs_le.1 (fx_close hK h0 hγ.2 s x₀ x y σ (c y))).1
  linarith [hc y (fx σ x), le_Mv G (γ := γ) s (x₀, y)]

/-- Both players have a plan that achieves the value of any prior from every pair of types, up to `8 (1 - γ) / δ`. -/
theorem robust_pos (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hK₂ : ∀ s a b y y', δ ≤ (K₂ s a b y).1 y')
    (β : ProbDist (Θ₁ × Θ₂)) {ε : ℝ} (hε : 0 < ε) (s : S) :
    (∃ σ : BehavStrat₁ S Θ₁ A₁ A₂, ∀ θ τ, discountedValue G γ s β - ε - 8 * (1 - γ) / δ ≤ discountedPayoff G γ s (pt θ) σ τ) ∧
    ∃ τ : BehavStrat₂ S Θ₂ A₁ A₂, ∀ θ σ, discountedPayoff G γ s (pt θ) σ τ ≤ discountedValue G γ s β + ε + 8 * (1 - γ) / δ := by
  have h0 := hγ.1.le
  have h1 := hγ.2
  have g := gap hK hγ hδ hδ1 hK₂ s
  have e : 6 * (1 - γ) / δ + 2 * (1 - γ) ≤ 8 * (1 - γ) / δ := by
    have : 2 * (1 - γ) ≤ 2 * (1 - γ) / δ := by rw [le_div_iff₀ hδ]; nlinarith
    calc _ ≤ 6 * (1 - γ) / δ + 2 * (1 - γ) / δ := by linarith
      _ = _ := by ring
  have up : discountedValue G γ s β ≤ Mv G γ s + 2 * (1 - γ) := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨τ, hτ⟩ := upper_all hK h0 hγ s hη
    refine csSup_le ⟨-1, fun _ _ _ => pt (Classical.arbitrary A₁), fun σ₂ => (abs_le.1 (disc_abs G s _ _ σ₂ h0 h1)).1⟩ ?_
    rintro v ⟨σ, hv⟩
    refine (hv τ).trans ?_
    rw [disc_prior G h0 h1]
    exact avg1_le β fun θ => hτ θ σ
  have lo := mv_le G h0 h1 s β
  obtain ⟨σ, hσ⟩ := exists_mv G h0 h1 s hε
  obtain ⟨τ, hτ⟩ := upper_all hK h0 hγ s hε
  exact ⟨⟨σ, fun θ τ => by linarith [hσ θ τ]⟩, ⟨τ, fun θ σ => by linarith [hτ θ σ]⟩⟩

omit hK in
theorem entry_le_one {δ : ℝ} (hK₂ : ∀ s a b y y', δ ≤ (K₂ s a b y).1 y') (s : S) : δ ≤ 1 := by
  let a := Classical.arbitrary A₁; let b := Classical.arbitrary A₂; let y := Classical.arbitrary Θ₂
  refine (hK₂ s a b y y).trans ?_
  exact (single_le_sum (fun i _ => (K₂ s a b y).2.1 i) (mem_univ y)).trans_eq (K₂ s a b y).2.2

/-- **The prior matters by at most `8 (1 - γ) / δ`.** -/
theorem prior_gap {δ : ℝ} (hδ : 0 < δ) (hK₂ : ∀ s a b y y', δ ≤ (K₂ s a b y).1 y') (s : S) (β β' : ProbDist (Θ₁ × Θ₂))
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) : |discountedValue G γ s β - discountedValue G γ s β'| ≤ 8 * (1 - γ) / δ := by
  have hδ1 := entry_le_one hK₂ s
  have k : ∀ β β' : ProbDist (Θ₁ × Θ₂), discountedValue G γ s β - 8 * (1 - γ) / δ ≤ discountedValue G γ s β' := fun β β' => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨⟨σ, h⟩, -⟩ := robust_pos hK hγ hδ hδ1 hK₂ β hε s
    have := le_value G hγ.1.le hγ.2 s β' σ (v := discountedValue G γ s β - ε - 8 * (1 - γ) / δ) fun τ => by
      rw [disc_prior G hγ.1.le hγ.2]
      calc _ = ∑ θ, β'.1 θ * (discountedValue G γ s β - ε - 8 * (1 - γ) / δ) := by rw [← sum_mul, β'.2.2, one_mul]
        _ ≤ _ := sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (h θ τ) (β'.2.1 θ)
    linarith
  exact abs_le.2 ⟨by linarith [k β' β], by linarith [k β β']⟩

end

/-- **Player 2's type has memory, player 1's next type is driven by it.** `S` is any finite set and both actions may
control everything. If every entry of `K₂` is positive, then `sup inf` and `inf sup` converge as `γ → 1` to one number,
the same for every prior. `K₁` is arbitrary and `UniformDobrushin` is not assumed: this class overlaps the class of the
problem, neither contains the other. -/
theorem positive_kernel_limit [Nonempty Θ₁] [Nonempty Θ₂] [Nonempty A₁] [Nonempty A₂] (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂)
    {K₁ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₁} {K₂ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₂} {δ : ℝ} (hK : DrivenBy₂ G K₁ K₂)
    (hδ : 0 < δ) (hK₂ : ∀ s a b y y', δ ≤ (K₂ s a b y).1 y') (s₀ : S) :
    ∃ L : ℝ, ∀ β : ProbDist (Θ₁ × Θ₂),
      Filter.Tendsto (fun γ => discountedValue G γ s₀ β) (nhdsWithin 1 (Set.Iio 1)) (nhds L) ∧
      Filter.Tendsto (fun γ => upperValue G γ s₀ β) (nhdsWithin 1 (Set.Iio 1)) (nhds L) := by
  have hδ1 := entry_le_one hK₂ s₀
  let β₀ : ProbDist (Θ₁ × Θ₂) := pt (Classical.arbitrary _)
  have I01 := Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨L, hL, -⟩ := limit_of_robust G β₀ (fun γ => 8 * (1 - γ) / δ) (C := 8 / δ)
    (by rw [le_div_iff₀ hδ]; linarith)
    (fun γ hγ => div_nonneg (by linarith [hγ.2]) hδ.le) (fun γ _ => le_of_eq (by ring))
    (fun γ hγ ε hε s => (robust_pos hK hγ hδ hδ1 hK₂ β₀ hε s).1)
    (fun γ hγ ε hε s => by
      obtain ⟨τ, h⟩ := (robust_pos hK hγ hδ hδ1 hK₂ β₀ hε s).2
      obtain ⟨σ, h'⟩ := robust_swap G hγ s β₀ (k := ε + 8 * (1 - γ) / δ) ⟨τ, fun θ σ => by linarith [h θ σ]⟩
      exact ⟨σ, fun θ τ => by linarith [h' θ τ]⟩) s₀
  refine ⟨L, fun β => ?_⟩
  have z : Filter.Tendsto (fun γ : ℝ => 8 * (1 - γ) / δ) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have : ContinuousAt (fun γ : ℝ => 8 * (1 - γ) / δ) 1 := by fun_prop
    simpa using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  have d : Filter.Tendsto (fun γ => discountedValue G γ s₀ β - discountedValue G γ s₀ β₀) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) :=
    squeeze_zero_norm' (by filter_upwards [I01] with γ hγ using prior_gap hK hδ hK₂ s₀ β β₀ hγ) z
  have a := d.add hL
  simp only [sub_add_cancel, zero_add] at a
  exact ⟨a, a.congr' (by filter_upwards [I01] with γ hγ using (value_exists G s₀ β hγ).symm)⟩

end ContractingTypeGames
