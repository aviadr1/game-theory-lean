import Mathlib

open scoped Classical BigOperators

namespace EndogenousResamplingUniformValue

noncomputable section

abbrev ProbDist (X : Type) [Fintype X] :=
  { p : X → ℝ // (∀ x, 0 ≤ p x) ∧ (∑ x : X, p x) = 1 }

structure ResamplingGame (S Θ₁ Θ₂ A₁ A₂ : Type)
    [Fintype S] [Fintype Θ₁] [Fintype Θ₂] [Fintype A₁] [Fintype A₂] where
  r : S → Θ₁ × Θ₂ → A₁ → A₂ → ℝ
  r_bound : ∀ s θ a₁ a₂, |r s θ a₁ a₂| ≤ 1
  T : S → A₁ → A₂ → ProbDist S
  K : S → A₁ → A₂ → Θ₁ × Θ₂ → ProbDist (Θ₁ × Θ₂)

def UniformDobrushin {S Θ₁ Θ₂ A₁ A₂ : Type}
    [Fintype S] [Fintype Θ₁] [Fintype Θ₂] [Fintype A₁] [Fintype A₂]
    (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ρ < 1 ∧
  ∀ (s : S) (a₁ : A₁) (a₂ : A₂) (θ θ' : Θ₁ × Θ₂),
    (1 / 2 : ℝ) * ∑ θ'' : Θ₁ × Θ₂, |(G.K s a₁ a₂ θ).1 θ'' - (G.K s a₁ a₂ θ').1 θ''| ≤ ρ

abbrev PubHist (S A₁ A₂ : Type) (t : ℕ) :=
  (Fin t → S × A₁ × A₂) × S

abbrev PrivHist (Θ : Type) (t : ℕ) :=
  Fin (t + 1) → Θ

abbrev FullHist (S Θ₁ Θ₂ A₁ A₂ : Type) (t : ℕ) :=
  PubHist S A₁ A₂ t × PrivHist (Θ₁ × Θ₂) t

abbrev BehavStrat₁ (S Θ₁ A₁ A₂ : Type) [Fintype A₁] :=
  ∀ t : ℕ, PubHist S A₁ A₂ t → PrivHist Θ₁ t → ProbDist A₁

abbrev BehavStrat₂ (S Θ₂ A₁ A₂ : Type) [Fintype A₂] :=
  ∀ t : ℕ, PubHist S A₁ A₂ t → PrivHist Θ₂ t → ProbDist A₂

def initHistDist {S Θ₁ Θ₂ A₁ A₂ : Type}
    [Fintype S] [Fintype Θ₁] [Fintype Θ₂] [Fintype A₁] [Fintype A₂]
    (s₀ : S) (β : ProbDist (Θ₁ × Θ₂)) :
    FullHist S Θ₁ Θ₂ A₁ A₂ 0 → ℝ :=
  fun h => if h.1.2 = s₀ then β.1 (h.2 0) else 0

def snocPub {S A₁ A₂ : Type} {t : ℕ}
    (h : PubHist S A₁ A₂ t) (a₁ : A₁) (a₂ : A₂) (s' : S) :
    PubHist S A₁ A₂ (t + 1) :=
  (Fin.snoc h.1 (h.2, a₁, a₂), s')

def snocPriv {Θ : Type} {t : ℕ} (h : PrivHist Θ t) (θ' : Θ) :
    PrivHist Θ (t + 1) :=
  Fin.snoc h θ'

noncomputable def stageDist {S Θ₁ Θ₂ A₁ A₂ : Type}
    [Fintype S] [Fintype Θ₁] [Fintype Θ₂] [Fintype A₁] [Fintype A₂]
    (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂)
    (s₀ : S) (β : ProbDist (Θ₁ × Θ₂))
    (σ₁ : BehavStrat₁ S Θ₁ A₁ A₂) (σ₂ : BehavStrat₂ S Θ₂ A₁ A₂) :
    ∀ t : ℕ, FullHist S Θ₁ Θ₂ A₁ A₂ t → ℝ
  | 0 => initHistDist s₀ β
  | t + 1 => fun h' =>
    ∑ h : FullHist S Θ₁ Θ₂ A₁ A₂ t,
      ∑ a₁ : A₁, ∑ a₂ : A₂,
        let s := h.1.2
        let θ := h.2 ⟨t, Nat.lt_succ_self t⟩
        let s' := h'.1.2
        let θ' := h'.2 ⟨t + 1, Nat.lt_succ_self (t + 1)⟩
        if h'.1 = snocPub h.1 a₁ a₂ s' ∧ h'.2 = snocPriv h.2 θ' then
          stageDist G s₀ β σ₁ σ₂ t h *
            (σ₁ t h.1 (fun k => (h.2 k).1)).1 a₁ *
            (σ₂ t h.1 (fun k => (h.2 k).2)).1 a₂ *
            (G.T s a₁ a₂).1 s' *
            (G.K s a₁ a₂ θ).1 θ'
        else
          0

noncomputable def stagePayoff {S Θ₁ Θ₂ A₁ A₂ : Type}
    [Fintype S] [Fintype Θ₁] [Fintype Θ₂] [Fintype A₁] [Fintype A₂]
    (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂)
    (s₀ : S) (β : ProbDist (Θ₁ × Θ₂))
    (σ₁ : BehavStrat₁ S Θ₁ A₁ A₂) (σ₂ : BehavStrat₂ S Θ₂ A₁ A₂)
    (t : ℕ) : ℝ :=
  ∑ h : FullHist S Θ₁ Θ₂ A₁ A₂ t,
    ∑ a₁ : A₁, ∑ a₂ : A₂,
      stageDist G s₀ β σ₁ σ₂ t h *
        (σ₁ t h.1 (fun k => (h.2 k).1)).1 a₁ *
        (σ₂ t h.1 (fun k => (h.2 k).2)).1 a₂ *
        G.r h.1.2 (h.2 ⟨t, Nat.lt_succ_self t⟩) a₁ a₂

noncomputable def discountedPayoff {S Θ₁ Θ₂ A₁ A₂ : Type}
    [Fintype S] [Fintype Θ₁] [Fintype Θ₂] [Fintype A₁] [Fintype A₂]
    (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂)
    (γ : ℝ) (s₀ : S) (β : ProbDist (Θ₁ × Θ₂))
    (σ₁ : BehavStrat₁ S Θ₁ A₁ A₂) (σ₂ : BehavStrat₂ S Θ₂ A₁ A₂) : ℝ :=
  (1 - γ) * ∑' t : ℕ, γ ^ t * stagePayoff G s₀ β σ₁ σ₂ t

noncomputable def discountedValue {S Θ₁ Θ₂ A₁ A₂ : Type}
    [Fintype S] [Fintype Θ₁] [Fintype Θ₂] [Fintype A₁] [Fintype A₂]
    (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂)
    (γ : ℝ) (s₀ : S) (β : ProbDist (Θ₁ × Θ₂)) : ℝ :=
  sSup { v : ℝ | ∃ σ₁ : BehavStrat₁ S Θ₁ A₁ A₂,
    ∀ σ₂ : BehavStrat₂ S Θ₂ A₁ A₂, v ≤ discountedPayoff G γ s₀ β σ₁ σ₂ }

end

end EndogenousResamplingUniformValue

open EndogenousResamplingUniformValue

theorem main :
    ∀ (S Θ₁ Θ₂ A₁ A₂ : Type)
      [Fintype S] [Fintype Θ₁] [Fintype Θ₂] [Fintype A₁] [Fintype A₂]
      [Nonempty S] [Nonempty Θ₁] [Nonempty Θ₂] [Nonempty A₁] [Nonempty A₂]
      (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (ρ : ℝ),
      UniformDobrushin G ρ →
      ∀ (s₀ : S) (β : ProbDist (Θ₁ × Θ₂)),
        ∃ L : ℝ,
          Filter.Tendsto
            (fun γ : ℝ => discountedValue G γ s₀ β)
            (nhdsWithin 1 (Set.Iio 1))
            (nhds L) := by
  sorry
