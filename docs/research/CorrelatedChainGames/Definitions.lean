import Mathlib

/-!
# Limit value of Markov chain games with correlated private chains on both sides

Source: https://arxiv.org/abs/1210.7221
Credit: @jagraj28

The definitions below are copied from the Lean statement of this question on Left to Solve, the file
`statements/gensbittel-renault-correlated-markov-chain-games.lean` in
https://github.com/lefttosolve2/open-math-agents/pull/358348.  Only the namespace is changed.  The
credit line above is that of the original file.

Let `K, L, I, J` be nonempty finite sets, `g : K × L × I × J → [-1, 1]` a payoff function, and
`(zₜ)_{t ≥ 1} = (kₜ, lₜ)` a finite-state Markov chain on `K × L` with initial distribution
`π ∈ Δ(K × L)` and an arbitrary (possibly correlated) stochastic transition kernel `P` on `K × L`.

At each stage `t ≥ 1`, Player 1 observes `kₜ` and Player 2 observes `lₜ`; they simultaneously
choose actions `iₜ ∈ I` and `jₜ ∈ J`; the action pair `(iₜ, jₜ)` is publicly observed, while the
stage payoff `g(kₜ, lₜ, iₜ, jₜ)` to Player 1 is not observed. Let `v_T(π)` be the value of the
`T`-stage zero-sum game with average payoff `(1 / T) ∑_{t=1}^T g(kₜ, lₜ, iₜ, jₜ)`.

Gensbittel and Renault (arXiv:1210.7221, Section 7; Math. Oper. Res. 40, 2015) proved the
existence of `lim_{T → ∞} v_T(π)` when `(kₜ)` and `(lₜ)` are independent Markov chains and asked
whether `lim_{T → ∞} v_T(π)` exists for every correlated Markov chain game and every initial law `π`.

Conventions:
* Nonempty finite sets `K, L, I, J` are modeled by `Fin (k + 1)`, `Fin (l + 1)`, `Fin (m + 1)`,
  `Fin (n + 1)` with `k, l, m, n : ℕ`, covering all finite cardinalities `≥ 1` without loss of
  generality.
* Stage counts are written `T + 1` (`T : ℕ`) so that every game has at least one stage and the
  time-average denominator `(T + 1 : ℝ)` is strictly positive.
* Players use behavioral strategies with perfect recall: at 0-indexed stage `t : Fin (T + 1)`,
  Player 1 maps her private state history `(k₀, ..., kₜ)` and the public past action history
  `((i₀, j₀), ..., (i_{t-1}, j_{t-1}))` to a probability distribution on `I`, and Player 2 maps
  `(l₀, ..., lₜ)` and the same public action history to a probability distribution on `J`.
* Since the `(T + 1)`-stage game is a finite two-player zero-sum game with perfect recall, Kuhn's
  theorem and von Neumann's minimax theorem imply that `sup_σ inf_τ` over behavioral strategies
  equals `inf_τ sup_σ` and is the unique `(T + 1)`-stage value `v_{T+1}(π)`.
-/

namespace CorrelatedChainGames

open Filter

/-- A probability distribution on a finite type `α`. -/
def IsProb {α : Type} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ x : α, 0 ≤ p x) ∧ (∑ x : α, p x = 1)

/-- A `T`-stage behavioral strategy for Player 1: at stage `t`, given her private states up to `t`
and all past public action pairs strictly before `t`, assigns a distribution over `Fin (m + 1)`. -/
abbrev Strategy1 (k m n T : ℕ) :=
  (t : Fin T) →
    (Fin (t.val + 1) → Fin (k + 1)) →
    (Fin t.val → Fin (m + 1) × Fin (n + 1)) →
    Fin (m + 1) → ℝ

/-- A `T`-stage behavioral strategy for Player 2: at stage `t`, given his private states up to `t`
and all past public action pairs strictly before `t`, assigns a distribution over `Fin (n + 1)`. -/
abbrev Strategy2 (l m n T : ℕ) :=
  (t : Fin T) →
    (Fin (t.val + 1) → Fin (l + 1)) →
    (Fin t.val → Fin (m + 1) × Fin (n + 1)) →
    Fin (n + 1) → ℝ

/-- Validity predicate for a Player 1 behavioral strategy: every history yields a probability
distribution over Player 1's actions. -/
def IsStrategy1 {k m n T : ℕ} (σ : Strategy1 k m n T) : Prop :=
  ∀ t hk ha, IsProb (σ t hk ha)

/-- Validity predicate for a Player 2 behavioral strategy: every history yields a probability
distribution over Player 2's actions. -/
def IsStrategy2 {l m n T : ℕ} (τ : Strategy2 l m n T) : Prop :=
  ∀ t hl ha, IsProb (τ t hl ha)

/-- Probability of a full `(T + 1)`-stage play `(ks, ls, is, js)` under initial law `π`,
transition kernel `P`, and behavioral strategies `σ, τ`. -/
noncomputable def playProb {k l m n T : ℕ}
    (π : Fin (k + 1) × Fin (l + 1) → ℝ)
    (P : Fin (k + 1) × Fin (l + 1) → Fin (k + 1) × Fin (l + 1) → ℝ)
    (σ : Strategy1 k m n (T + 1)) (τ : Strategy2 l m n (T + 1))
    (ks : Fin (T + 1) → Fin (k + 1)) (ls : Fin (T + 1) → Fin (l + 1))
    (is : Fin (T + 1) → Fin (m + 1)) (js : Fin (T + 1) → Fin (n + 1)) : ℝ :=
  π (ks 0, ls 0) *
    (∏ t : Fin T, P (ks t.castSucc, ls t.castSucc) (ks t.succ, ls t.succ)) *
    (∏ t : Fin (T + 1),
      σ t (fun s => ks ⟨s.val, Nat.lt_of_lt_of_le s.isLt t.isLt⟩)
          (fun s => (is ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩,
                     js ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩)) (is t) *
      τ t (fun s => ls ⟨s.val, Nat.lt_of_lt_of_le s.isLt t.isLt⟩)
          (fun s => (is ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩,
                     js ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩)) (js t))

/-- Expected `(T + 1)`-stage average payoff to Player 1 under strategies `σ, τ`. -/
noncomputable def expectedPayoff {k l m n T : ℕ}
    (g : Fin (k + 1) → Fin (l + 1) → Fin (m + 1) → Fin (n + 1) → ℝ)
    (π : Fin (k + 1) × Fin (l + 1) → ℝ)
    (P : Fin (k + 1) × Fin (l + 1) → Fin (k + 1) × Fin (l + 1) → ℝ)
    (σ : Strategy1 k m n (T + 1)) (τ : Strategy2 l m n (T + 1)) : ℝ :=
  ∑ ks : Fin (T + 1) → Fin (k + 1),
    ∑ ls : Fin (T + 1) → Fin (l + 1),
      ∑ is : Fin (T + 1) → Fin (m + 1),
        ∑ js : Fin (T + 1) → Fin (n + 1),
          playProb π P σ τ ks ls is js *
            ((∑ t : Fin (T + 1), g (ks t) (ls t) (is t) (js t)) / ((T + 1 : ℕ) : ℝ))

/-- The value `v_{T+1}(π)` of the `(T + 1)`-stage zero-sum correlated Markov chain game. -/
noncomputable def gameValue {k l m n : ℕ}
    (g : Fin (k + 1) → Fin (l + 1) → Fin (m + 1) → Fin (n + 1) → ℝ)
    (π : Fin (k + 1) × Fin (l + 1) → ℝ)
    (P : Fin (k + 1) × Fin (l + 1) → Fin (k + 1) × Fin (l + 1) → ℝ)
    (T : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ σ : Strategy1 k m n (T + 1), IsStrategy1 σ ∧
    x = sInf {y : ℝ | ∃ τ : Strategy2 l m n (T + 1), IsStrategy2 τ ∧
      y = expectedPayoff g π P σ τ}}

end CorrelatedChainGames
