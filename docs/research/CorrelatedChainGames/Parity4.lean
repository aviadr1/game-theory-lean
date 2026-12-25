import research.CorrelatedChainGames.Definitions

/-! # The four-state parity chain

The value depends on the initial law although the chain is irreducible, aperiodic and mixes exactly in two
steps: it is `0` for every number of stages from a known start and `1/2` from the uniform start. -/

open Finset
namespace CorrelatedChainGames
namespace Parity4

section mass
variable {k l m n : ℕ}

/-- Summing out the last stage of a play. -/
lemma mass_step {T : ℕ} (π : Fin (k + 1) × Fin (l + 1) → ℝ)
    (P : Fin (k + 1) × Fin (l + 1) → Fin (k + 1) × Fin (l + 1) → ℝ) (hP : ∀ z, IsProb (P z))
    (σ : Strategy1 k m n (T + 2)) (τ : Strategy2 l m n (T + 2))
    (hσ : IsStrategy1 σ) (hτ : IsStrategy2 τ) :
    ∑ ks, ∑ ls, ∑ is, ∑ js, playProb (T := T + 1) π P σ τ ks ls is js =
    ∑ ks, ∑ ls, ∑ is, ∑ js, playProb (T := T) π P (fun t => σ t.castSucc) (fun t => τ t.castSucc)
      ks ls is js := by
  have split : ∀ {r N : ℕ} (f : (Fin (N + 1) → Fin r) → ℝ),
      ∑ x, f x = ∑ x : Fin N → Fin r, ∑ y : Fin r, f (Fin.snoc x y) := by
    intro r N f
    rw [← (Fin.snocEquiv fun _ : Fin (N + 1) => Fin r).sum_comp, Fintype.sum_prod_type, sum_comm]
    rfl
  have fac : ∀ (ks : Fin (T + 1) → Fin (k + 1)) (a : Fin (k + 1)) (ls : Fin (T + 1) → Fin (l + 1))
      (b : Fin (l + 1)) (is : Fin (T + 1) → Fin (m + 1)) (i : Fin (m + 1))
      (js : Fin (T + 1) → Fin (n + 1)) (j : Fin (n + 1)),
      playProb (T := T + 1) π P σ τ (Fin.snoc ks a) (Fin.snoc ls b) (Fin.snoc is i) (Fin.snoc js j) =
      playProb (T := T) π P (fun t => σ t.castSucc) (fun t => τ t.castSucc) ks ls is js *
        P (ks (Fin.last T), ls (Fin.last T)) (a, b) *
        (σ (Fin.last (T + 1)) (Fin.snoc ks a) (fun s => (is s, js s)) i *
         τ (Fin.last (T + 1)) (Fin.snoc ls b) (fun s => (is s, js s)) j) := by
    intro ks a ls b is i js j
    have e : ∀ {r : ℕ} (x : Fin (T + 1) → Fin r) (y : Fin r) (s : ℕ) (hs : s < T + 1) (hs' : s < T + 2),
        (Fin.snoc x y : Fin (T + 2) → Fin r) ⟨s, hs'⟩ = x ⟨s, hs⟩ := by
      intro r x y s hs hs'
      exact Fin.snoc_castSucc (α := fun _ => Fin r) y x ⟨s, hs⟩
    have z : ∀ {r : ℕ} (x : Fin (T + 1) → Fin r) (y : Fin r),
        (Fin.snoc x y : Fin (T + 2) → Fin r) 0 = x 0 := fun x y => e x y 0 _ _
    unfold playProb
    rw [Fin.prod_univ_castSucc (n := T), Fin.prod_univ_castSucc (n := T + 1), z, z]
    have h1 : ∀ {r : ℕ} (x : Fin (T + 1) → Fin r) (y : Fin r) (t : Fin (T + 1)),
        (fun s : Fin (t.castSucc.val + 1) => (Fin.snoc x y : Fin (T + 2) → Fin r)
          ⟨s.val, Nat.lt_of_lt_of_le s.isLt t.castSucc.isLt⟩) =
        fun s : Fin (t.val + 1) => x ⟨s.val, Nat.lt_of_lt_of_le s.isLt t.isLt⟩ :=
      fun x y t => funext fun s => e x y s.val _ _
    have h2 : ∀ {r : ℕ} (x : Fin (T + 1) → Fin r) (y : Fin r) (t : Fin (T + 1)) (s : Fin t.val),
        (Fin.snoc x y : Fin (T + 2) → Fin r) ⟨s.val, Nat.lt_trans s.isLt t.castSucc.isLt⟩ =
        x ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩ := fun x y t s => e x y s.val _ _
    have h3 : ∀ {r : ℕ} (x : Fin (T + 1) → Fin r) (y : Fin r) (s : Fin (T + 1)),
        (Fin.snoc x y : Fin (T + 2) → Fin r)
          ⟨s.val, Nat.lt_trans s.isLt (Fin.last (T + 1)).isLt⟩ = x s := fun x y s => e x y s.val _ _
    have A : (∏ t : Fin (T + 1),
        σ t.castSucc (fun s => (Fin.snoc ks a : Fin (T + 2) → _) ⟨s.val, Nat.lt_of_lt_of_le s.isLt t.castSucc.isLt⟩)
          (fun s => ((Fin.snoc is i : Fin (T + 2) → _) ⟨s.val, Nat.lt_trans s.isLt t.castSucc.isLt⟩,
            (Fin.snoc js j : Fin (T + 2) → _) ⟨s.val, Nat.lt_trans s.isLt t.castSucc.isLt⟩))
          ((Fin.snoc is i : Fin (T + 2) → _) t.castSucc) *
        τ t.castSucc (fun s => (Fin.snoc ls b : Fin (T + 2) → _) ⟨s.val, Nat.lt_of_lt_of_le s.isLt t.castSucc.isLt⟩)
          (fun s => ((Fin.snoc is i : Fin (T + 2) → _) ⟨s.val, Nat.lt_trans s.isLt t.castSucc.isLt⟩,
            (Fin.snoc js j : Fin (T + 2) → _) ⟨s.val, Nat.lt_trans s.isLt t.castSucc.isLt⟩))
          ((Fin.snoc js j : Fin (T + 2) → _) t.castSucc)) =
        ∏ t : Fin (T + 1),
        σ t.castSucc (fun s => ks ⟨s.val, Nat.lt_of_lt_of_le s.isLt t.isLt⟩)
          (fun s => (is ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩, js ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩)) (is t) *
        τ t.castSucc (fun s => ls ⟨s.val, Nat.lt_of_lt_of_le s.isLt t.isLt⟩)
          (fun s => (is ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩, js ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩)) (js t) := by
      refine prod_congr rfl fun t _ => ?_
      simp only [h2, Fin.snoc_castSucc]
      rw [h1 ks a t, h1 ls b t]
      rfl
    rw [A]
    simp only [h3, Fin.snoc_last, Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.succ_last]
    have h4 : ∀ {r : ℕ} (x : Fin (T + 1) → Fin r) (y : Fin r),
        (fun s : Fin ((Fin.last (T + 1)).val + 1) => (Fin.snoc x y : Fin (T + 2) → Fin r)
          ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Fin.last (T + 1)).isLt⟩) = Fin.snoc x y := fun x y => rfl
    rw [h4, h4]
    have h5 : ∀ a b c d e f : ℝ, a * (b * c) * (d * (e * f)) = a * b * d * c * (e * f) := by
      intros; ring
    exact h5 _ _ _ _ _ _
  have split' : ∀ {r : ℕ} (f : (Fin (T + 1 + 1) → Fin r) → ℝ),
      ∑ x, f x = ∑ x : Fin (T + 1) → Fin r, ∑ y : Fin r, f (Fin.snoc x y) := fun f => split f
  simp only [split', fac]
  refine sum_congr rfl fun ks _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun ls _ => ?_
  have inner : ∀ (a : Fin (k + 1)) (b : Fin (l + 1)),
      ∑ is : Fin (T + 1) → Fin (m + 1), ∑ i, ∑ js : Fin (T + 1) → Fin (n + 1), ∑ j,
        playProb (T := T) π P (fun t => σ t.castSucc) (fun t => τ t.castSucc) ks ls is js *
        P (ks (Fin.last T), ls (Fin.last T)) (a, b) *
        (σ (Fin.last (T + 1)) (Fin.snoc ks a) (fun s => (is s, js s)) i *
         τ (Fin.last (T + 1)) (Fin.snoc ls b) (fun s => (is s, js s)) j) =
      (∑ is, ∑ js, playProb (T := T) π P (fun t => σ t.castSucc) (fun t => τ t.castSucc) ks ls is js) *
        P (ks (Fin.last T), ls (Fin.last T)) (a, b) := by
    intro a b
    rw [sum_mul]
    refine sum_congr rfl fun is _ => ?_
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun js _ => ?_
    simp only [← mul_sum]
    rw [(hτ _ _ _).2]
    simp only [mul_one, ← mul_sum]
    rw [(hσ _ _ _).2, mul_one]
  refine (sum_congr rfl fun a _ => sum_congr rfl fun b _ => inner a b).trans ?_
  simp only [← mul_sum]
  have := (hP (ks (Fin.last T), ls (Fin.last T))).2
  rw [Fintype.sum_prod_type] at this
  rw [this, mul_one]

/-- The play probabilities sum to one. -/
theorem mass_one (π : Fin (k + 1) × Fin (l + 1) → ℝ) (hπ : IsProb π)
    (P : Fin (k + 1) × Fin (l + 1) → Fin (k + 1) × Fin (l + 1) → ℝ) (hP : ∀ z, IsProb (P z)) :
    ∀ (T : ℕ) (σ : Strategy1 k m n (T + 1)) (τ : Strategy2 l m n (T + 1)),
      IsStrategy1 σ → IsStrategy2 τ →
      ∑ ks, ∑ ls, ∑ is, ∑ js, playProb π P σ τ ks ls is js = 1
  | 0, σ, τ, hσ, hτ => by
      have u : ∀ {r : ℕ} (f : (Fin (0 + 1) → Fin r) → ℝ), ∑ x, f x = ∑ y, f fun _ => y := by
        intro r f
        exact ((Equiv.funUnique (Fin 1) (Fin r)).symm.sum_comp f).symm
      simp only [u, playProb, univ_eq_empty, prod_empty, mul_one, Fin.prod_univ_one, Nat.reduceAdd]
      have e : ∀ s : Fin (0 : Fin (0 + 1)).val, False := fun s => s.elim0
      have hi : ∀ (a : Fin (k + 1)) (b : Fin (l + 1)),
          ∑ i, ∑ j, π (a, b) * (σ 0 (fun _ => a) (fun _ => (i, j)) i *
            τ 0 (fun _ => b) (fun _ => (i, j)) j) = π (a, b) := by
        intro a b
        have h0 : ∀ i j, (fun _ : Fin (0 : Fin (0 + 1)).val => (i, j)) =
            (fun s => (e s).elim : Fin (0 : Fin (0 + 1)).val → Fin (m + 1) × Fin (n + 1)) :=
          fun i j => funext fun s => (e s).elim
        simp only [h0, ← mul_sum]
        rw [(hτ _ _ _).2]
        simp only [mul_one]
        rw [(hσ _ _ _).2, mul_one]
      refine Eq.trans (sum_congr rfl fun a _ => sum_congr rfl fun b _ => hi a b) ?_
      rw [← Fintype.sum_prod_type (f := π)]
      exact hπ.2
  | T + 1, σ, τ, hσ, hτ => by
      rw [mass_step π P hP σ τ hσ hτ]
      exact mass_one π hπ P hP T _ _ (fun t => hσ t.castSucc) (fun t => hτ t.castSucc)
end mass

/-- From `(k, l)` go to `(1 - k, 0)` or `(k, 1)`, each with probability `1/2`. -/
noncomputable def Q (z w : Fin 2 × Fin 2) : ℝ := if (w.1 = z.1 ↔ w.2 = 1) then 1 / 2 else 0

/-- Player 2 pays 1 when the guess `j` differs from `k`. -/
def g (a _b : Fin 2) (_i : Fin 1) (j : Fin 2) : ℝ := if j = a then 0 else 1

noncomputable def start (z : Fin 2 × Fin 2) : ℝ := if z = (0, 0) then 1 else 0
noncomputable def unif (_z : Fin 2 × Fin 2) : ℝ := 1 / 4

lemma Q_prob (z) : IsProb (Q z) := by
  constructor
  · intro w; unfold Q; split_ifs <;> norm_num
  · obtain ⟨a, b⟩ := z
    fin_cases a <;> simp [Q, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num

/-- Two steps give the uniform law from every state. -/
lemma Q_two (z w) : ∑ y, Q z y * Q y w = 1 / 4 := by
  obtain ⟨a, b⟩ := z; obtain ⟨c, d⟩ := w
  fin_cases a <;> fin_cases c <;> fin_cases d <;>
    simp [Q, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num

lemma start_prob : IsProb start :=
  ⟨fun z => by unfold start; split_ifs <;> norm_num, by simp [start]⟩

lemma unif_prob : IsProb unif :=
  ⟨fun _ => by unfold unif; norm_num, by simp [unif]⟩

lemma g_mem (a b i j) : g a b i j ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold g; split_ifs <;> norm_num

/-- What Player 2 computes from the own history when the start is `(0, 0)`. -/
def guess : (t : ℕ) → (Fin (t + 1) → Fin 2) → Fin 2
  | 0, _ => 0
  | t + 1, h => if h (Fin.last _) = 1 then guess t fun s => h s.castSucc
      else 1 - guess t fun s => h s.castSucc

lemma flip_eq {a b : Fin 2} (h : ¬ a = b) : a = 1 - b := by revert a b; decide

lemma guess_eq {T : ℕ} (ks ls : Fin (T + 1) → Fin 2) (h0 : ks 0 = 0)
    (h : ∀ t : Fin T, Q (ks t.castSucc, ls t.castSucc) (ks t.succ, ls t.succ) ≠ 0) :
    ∀ (t : ℕ) (ht : t < T + 1),
      ks ⟨t, ht⟩ = guess t fun s => ls ⟨s.val, Nat.lt_of_lt_of_le s.isLt ht⟩
  | 0, _ => h0
  | t + 1, ht => by
      have ih := guess_eq ks ls h0 h t (Nat.lt_of_succ_lt ht)
      have q := h ⟨t, Nat.lt_of_succ_lt_succ ht⟩
      have q' : (ks ⟨t + 1, ht⟩ = ks ⟨t, Nat.lt_of_succ_lt ht⟩ ↔ ls ⟨t + 1, ht⟩ = 1) := by
        by_contra hc
        exact q (if_neg hc)
      unfold guess
      by_cases hl : ls ⟨t + 1, ht⟩ = 1
      · rw [if_pos (show ls ⟨(Fin.last (t + 1)).val, _⟩ = 1 from hl), q'.2 hl]
        exact ih
      · rw [if_neg (show ¬ ls ⟨(Fin.last (t + 1)).val, _⟩ = 1 from hl), flip_eq fun e => hl (q'.1 e)]
        exact congrArg (1 - ·) ih

noncomputable def τ₀ (T : ℕ) : Strategy2 1 0 1 T :=
  fun t h _ j => if j = guess t.val h then 1 else 0

lemma τ₀_valid (T : ℕ) : IsStrategy2 (τ₀ T) := fun t h _ =>
  ⟨fun j => by unfold τ₀; split_ifs <;> norm_num, by simp [τ₀]⟩

lemma playProb_nonneg {T : ℕ} {π : Fin 2 × Fin 2 → ℝ} (hπ : IsProb π)
    {σ : Strategy1 1 0 1 (T + 1)} {τ : Strategy2 1 0 1 (T + 1)} (hσ : IsStrategy1 σ)
    (hτ : IsStrategy2 τ) (ks ls is js) : 0 ≤ playProb π Q σ τ ks ls is js :=
  mul_nonneg (mul_nonneg (hπ.1 _) (prod_nonneg fun _ _ => (Q_prob _).1 _))
    (prod_nonneg fun _ _ => mul_nonneg ((hσ _ _ _).1 _) ((hτ _ _ _).1 _))

lemma avg_nonneg {T : ℕ} (ks ls : Fin (T + 1) → Fin 2) (is : Fin (T + 1) → Fin 1)
    (js : Fin (T + 1) → Fin 2) :
    0 ≤ (∑ t, g (ks t) (ls t) (is t) (js t)) / ((T + 1 : ℕ) : ℝ) :=
  div_nonneg (sum_nonneg fun _ _ => by unfold g; split_ifs <;> norm_num) (Nat.cast_nonneg _)

lemma payoff_nonneg {T : ℕ} {π : Fin 2 × Fin 2 → ℝ} (hπ : IsProb π)
    {σ : Strategy1 1 0 1 (T + 1)} {τ : Strategy2 1 0 1 (T + 1)} (hσ : IsStrategy1 σ)
    (hτ : IsStrategy2 τ) : 0 ≤ expectedPayoff g π Q σ τ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (playProb_nonneg hπ hσ hτ _ _ _ _) (avg_nonneg _ _ _ _)

lemma payoff_start {T : ℕ} (σ : Strategy1 1 0 1 (T + 1)) :
    expectedPayoff g start Q σ (τ₀ (T + 1)) = 0 := by
  unfold expectedPayoff
  refine sum_eq_zero fun ks _ => sum_eq_zero fun ls _ => sum_eq_zero fun is _ =>
    sum_eq_zero fun js _ => ?_
  by_cases hj : ∀ t, js t = ks t
  · have : ∑ t, g (ks t) (ls t) (is t) (js t) = 0 := sum_eq_zero fun t _ => if_pos (hj t)
    rw [this, zero_div, mul_zero]
  push_neg at hj
  obtain ⟨t, ht⟩ := hj
  refine mul_eq_zero_of_left ?_ _
  unfold playProb
  by_cases h0 : ks 0 = 0
  swap
  · have : start (ks 0, ls 0) = 0 := if_neg fun e => h0 (congrArg Prod.fst e)
    rw [this, zero_mul, zero_mul]
  by_cases hq : ∀ t : Fin T, Q (ks t.castSucc, ls t.castSucc) (ks t.succ, ls t.succ) ≠ 0
  swap
  · push_neg at hq
    obtain ⟨s, hs⟩ := hq
    rw [prod_eq_zero (mem_univ s) hs, mul_zero, zero_mul]
  refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ t) (mul_eq_zero_of_right _ ?_))
  exact if_neg fun e => ht (e.trans (guess_eq ks ls h0 hq t.val t.isLt).symm)

/-- The uniform start: every pair of strategies gives exactly `1/2`. -/
lemma payoff_unif {T : ℕ} (σ : Strategy1 1 0 1 (T + 1)) (τ : Strategy2 1 0 1 (T + 1))
    (hσ : IsStrategy1 σ) (hτ : IsStrategy2 τ) : expectedPayoff g unif Q σ τ = 1 / 2 := by
  have one : ∀ t h a (i : Fin 1), σ t h a i = 1 := by
    intro t h a i
    have := (hσ t h a).2
    rw [Fin.sum_univ_one] at this
    rwa [Subsingleton.elim i 0]
  let fl : (Fin (T + 1) → Fin 2) ≃ (Fin (T + 1) → Fin 2) :=
    Equiv.piCongrRight fun _ => Equiv.swap 0 1
  have fl_app : ∀ ks t, fl ks t = Equiv.swap 0 1 (ks t) := fun _ _ => rfl
  have pf : ∀ ks ls is js, playProb unif Q σ τ (fl ks) ls is js = playProb unif Q σ τ ks ls is js := by
    intro ks ls is js
    unfold playProb
    simp only [one, unif, Q, fl_app, (Equiv.swap (0 : Fin 2) 1).injective.eq_iff]
  have gf : ∀ (ks ls : Fin (T + 1) → Fin 2) (is : Fin (T + 1) → Fin 1) (js : Fin (T + 1) → Fin 2),
      (∑ t, g (fl ks t) (ls t) (is t) (js t)) / ((T + 1 : ℕ) : ℝ) =
      1 - (∑ t, g (ks t) (ls t) (is t) (js t)) / ((T + 1 : ℕ) : ℝ) := by
    intro ks ls is js
    have h : ∀ a j : Fin 2, g (Equiv.swap 0 1 a) 0 0 j = 1 - g a 0 0 j := by
      intro a j; fin_cases a <;> fin_cases j <;> simp [g]
    have h' : ∑ t, g (fl ks t) (ls t) (is t) (js t) =
        ((T + 1 : ℕ) : ℝ) - ∑ t, g (ks t) (ls t) (is t) (js t) := by
      refine (sum_congr rfl fun t _ => h (ks t) (js t)).trans ?_
      rw [sum_sub_distrib]
      simp [g]
    rw [h', sub_div, div_self (Nat.cast_ne_zero.2 (Nat.succ_ne_zero T))]
  have key : expectedPayoff g unif Q σ τ = 1 - expectedPayoff g unif Q σ τ := by
    conv_lhs => unfold expectedPayoff
    rw [← fl.sum_comp]
    simp only [pf, gf, mul_sub, mul_one, sum_sub_distrib]
    rw [mass_one unif unif_prob Q Q_prob T σ τ hσ hτ]
    rfl
  linarith

lemma σ_exists (T : ℕ) : ∃ σ : Strategy1 1 0 1 T, IsStrategy1 σ :=
  ⟨fun _ _ _ _ => 1, fun _ _ _ => ⟨fun _ => zero_le_one, by simp⟩⟩

/-- From the known start `(0, 0)` every finite game has value `0`. -/
theorem value_start (T : ℕ) : gameValue g start Q T = 0 := by
  have h : ∀ σ : Strategy1 1 0 1 (T + 1), IsStrategy1 σ →
      sInf {y : ℝ | ∃ τ : Strategy2 1 0 1 (T + 1), IsStrategy2 τ ∧
        y = expectedPayoff g start Q σ τ} = 0 := fun σ hσ =>
    IsLeast.csInf_eq ⟨⟨τ₀ _, τ₀_valid _, (payoff_start σ).symm⟩, by
      rintro y ⟨τ, hτ, rfl⟩; exact payoff_nonneg start_prob hσ hτ⟩
  obtain ⟨σ, hσ⟩ := σ_exists (T + 1)
  exact IsGreatest.csSup_eq ⟨⟨σ, hσ, (h σ hσ).symm⟩, by rintro x ⟨σ', h', rfl⟩; exact (h σ' h').le⟩

/-- From the stationary law every finite game has value `1/2`. -/
theorem value_unif (T : ℕ) : gameValue g unif Q T = 1 / 2 := by
  have h : ∀ σ : Strategy1 1 0 1 (T + 1), IsStrategy1 σ →
      sInf {y : ℝ | ∃ τ : Strategy2 1 0 1 (T + 1), IsStrategy2 τ ∧
        y = expectedPayoff g unif Q σ τ} = 1 / 2 := fun σ hσ =>
    IsLeast.csInf_eq ⟨⟨τ₀ _, τ₀_valid _, (payoff_unif σ _ hσ (τ₀_valid _)).symm⟩, by
      rintro y ⟨τ, hτ, rfl⟩; exact (payoff_unif σ τ hσ hτ).ge⟩
  obtain ⟨σ, hσ⟩ := σ_exists (T + 1)
  exact IsGreatest.csSup_eq ⟨⟨σ, hσ, (h σ hσ).symm⟩, by rintro x ⟨σ', h', rfl⟩; exact (h σ' h').le⟩

/-- The chain mixes exactly in two steps, yet the limit value depends on the initial law. -/
theorem limit_depends_on_start :
    (∀ z, IsProb (Q z)) ∧ (∀ z w, ∑ y, Q z y * Q y w = 1 / 4) ∧
    (∀ a b i j, g a b i j ∈ Set.Icc (-1 : ℝ) 1) ∧ IsProb start ∧ IsProb unif ∧
    Filter.Tendsto (fun T => gameValue g start Q T) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun T => gameValue g unif Q T) Filter.atTop (nhds (1 / 2)) := by
  refine ⟨Q_prob, Q_two, g_mem, start_prob, unif_prob, ?_, ?_⟩
  · simp only [value_start]; exact tendsto_const_nhds
  · simp only [value_unif]; exact tendsto_const_nhds

end Parity4

end CorrelatedChainGames
