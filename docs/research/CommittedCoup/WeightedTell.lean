import Std

/-! Win-payoff certificates for the Captain/Contessa continuation. Entries are
joint masses on a common scale, so priors and tell frequencies may both vary. -/
namespace CommittedCoup.WeightedTell

/-- Challenge pays the claimant the true mass. Pass pays the false mass. -/
def payoff {α : Type} (t f : α → Int) (challenge : α → Bool) (signals : List α) : Int :=
  (signals.map fun z => if challenge z then t z else f z).sum

def overlap {α : Type} (t f : α → Int) (signals : List α) : Int :=
  (signals.map fun z => min (t z) (f z)).sum

theorem overlap_le_payoff {α : Type} (t f : α → Int) (r : α → Bool) (zs : List α) :
    overlap t f zs ≤ payoff t f r zs := by
  induction zs with
  | nil => simp [overlap, payoff]
  | cons z zs ih =>
    simp only [overlap, payoff, List.map_cons, List.sum_cons] at *
    cases r z <;> simp <;> omega

theorem attaining_response {α : Type} (t f : α → Int) (zs : List α) :
    payoff t f (fun z => decide (t z ≤ f z)) zs = overlap t f zs := by
  induction zs with
  | nil => simp [payoff, overlap]
  | cons z zs ih =>
    simp only [overlap, payoff, List.map_cons, List.sum_cons] at *
    rw [ih]
    by_cases h : t z ≤ f z <;> simp [h] <;> omega

/-- The overlap equals half of total mass minus the L1 distance. -/
theorem twice_overlap {α : Type} (t f : α → Int) (zs : List α) :
    2 * overlap t f zs =
    (zs.map t).sum + (zs.map f).sum -
    (zs.map fun z => max (t z - f z) (f z - t z)).sum := by
  induction zs with
  | nil => simp [overlap]
  | cons z zs ih =>
    simp only [overlap, List.map_cons, List.sum_cons] at *
    omega

/-- Total masses T, F and nervous masses x, y. -/
def binary (T F x y : Int) : Int := min x y + min (T-x) (F-y)

/-- Distance of the signed nervous-mass imbalance to the interval between
zero and the total prior imbalance. -/
def loss (margin gap : Int) : Int :=
  max 0 (max (gap - max 0 margin) (min 0 margin - gap))

theorem prior_penalty (T F x y : Int) :
    binary T F x y = min T F - loss (T-F) (x-y) := by
  unfold binary loss
  omega

/-- L and U bound the attainable truthful nervous mass. Clamping y to [L,U]
gives one optimizer, including when a whole interval of performances ties. -/
theorem optimize (T F L U y : Int) (h : L ≤ U) :
    let x := min U (max L y)
    L ≤ x ∧ x ≤ U ∧
    binary T F x y =
      min T F - max 0 (max (L-y-max 0 (T-F)) (min 0 (T-F)-(U-y))) ∧
    ∀ x', L ≤ x' → x' ≤ U → binary T F x' y ≤ binary T F x y := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · simp only [prior_penalty, loss]; omega
  · intro x' hx hx'
    simp only [prior_penalty, loss]; omega

/-- The upper truthful delivery is optimal in the challenge-on-nervous region.
F can omit the prior mass of Contessas unable to claim Captain: those lose before
any tell. F-y is the mass of covered false claims that sound steady. -/
theorem coverage_value (T F U y : Int) (nervous : U ≤ y) (steady : F-y ≤ T-U) :
    binary T F U y = U + (F-y) ∧
    ∀ x, x ≤ U → binary T F x y ≤ U + (F-y) := by
  constructor
  · unfold binary; omega
  · intro x hx; unfold binary; omega

/-- Two portfolios facing the same truthful technology. -/
theorem coverage_switch (T U F₁ F₂ y₁ y₂ : Int)
    (n₁ : U ≤ y₁) (s₁ : F₁-y₁ ≤ T-U) (n₂ : U ≤ y₂) (s₂ : F₂-y₂ ≤ T-U) :
    binary T F₁ U y₁ < binary T F₂ U y₂ ↔ F₁-y₁ < F₂-y₂ := by
  rw [(coverage_value T F₁ U y₁ n₁ s₁).1, (coverage_value T F₂ U y₂ n₂ s₂).1]
  omega

/-- Prior 3/5, truthful nervous rate in [1/10,2/5], total mass 100.
Equity first falls when the false nervous mass exceeds 24 out of 40. -/
theorem worked_threshold (y : Int) (hy : 0 ≤ y) :
    binary 60 40 (min 24 (max 6 y)) y = 40 - max 0 (y-24) := by
  have eq := (optimize 60 40 6 24 y (by decide)).2.2.1
  omega

end CommittedCoup.WeightedTell
