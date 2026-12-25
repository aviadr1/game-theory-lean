import research.CorrelatedChainGames.Definitions

/-! # Repeated games with a permanent hidden payoff state: a rate that does not depend on the information

Before play a triple `(θ, x, y)` is drawn from an arbitrary joint law `u` on finite sets.  Player 1 sees `x`,
Player 2 sees `y`, nobody is told `θ`, and none of the three ever changes.  At every stage a public signal
`α`, independent of everything before it, is drawn from a fixed law `ρ` and shown to both players.  They then
choose actions `i` and `j` at the same time, and the actions are public.  Player 2 pays `g θ α i j` to
Player 1, and nobody sees the payment.

The main theorem is `value_rate`.  Strategies, the law of the play and the value are written as in
`Definitions.lean` (`Strategy1`, `playProb`, `expectedPayoff`, `gameValue`), with a type fixed for ever in
place of the private states and with the public signals added.  With one public signal this is the game
without signals.  The general lemmas on finite repeated games in this file are also used by `Settle.lean`,
`Delayed.lean` and the files on the sixteen-state chain.

A rate that does not depend on the types was announced, without proof, by Neyman and Sorin (Int. J. Game
Theory 39 (2010), section 5, Comment 4).  This file does not claim that the result is new. -/

open Finset
namespace CorrelatedChainGames
namespace Permanent

variable {Θ X Y A I J : Type} [Fintype Θ] [Fintype X] [Fintype Y] [Fintype A] [Fintype I] [Fintype J]

/-- A behavioural strategy for `T` stages of a player with types `X` and actions `B`: a law on `B`, given
the own type, the public signals up to now and all earlier pairs of actions. -/
abbrev Strat (X A I J B : Type) (T : ℕ) :=
  (t : Fin T) → X → (Fin (t.val + 1) → A) → (Fin t.val → I × J) → B → ℝ

/-- Every history yields a probability distribution. -/
def IsStrat {B : Type} [Fintype B] {T : ℕ} (σ : Strat X A I J B T) : Prop :=
  ∀ t x s h, IsProb (σ t x s h)

/-- The first `t + 1` signals. -/
def signals {T : ℕ} (s : Fin T → A) (t : Fin T) : Fin (t.val + 1) → A :=
  fun r => s ⟨r.val, Nat.lt_of_lt_of_le r.isLt t.isLt⟩

/-- The pairs of actions of the first `t` stages. -/
def actions {T : ℕ} (is : Fin T → I) (js : Fin T → J) (t : Fin T) : Fin t.val → I × J :=
  fun r => (is ⟨r.val, Nat.lt_trans r.isLt t.isLt⟩, js ⟨r.val, Nat.lt_trans r.isLt t.isLt⟩)

/-- Probability of the types `(θ, x, y)`, the signals `s` and the actions `is`, `js`. -/
noncomputable def playProb {T : ℕ} (u : Θ × X × Y → ℝ) (ρ : A → ℝ)
    (σ : Strat X A I J I T) (τ : Strat Y A I J J T)
    (θ : Θ) (x : X) (y : Y) (s : Fin T → A) (is : Fin T → I) (js : Fin T → J) : ℝ :=
  u (θ, x, y) * ∏ t : Fin T, (ρ (s t) *
    (σ t x (signals s t) (actions is js t) (is t) * τ t y (signals s t) (actions is js t) (js t)))

/-- Expected average payoff to Player 1 over `T + 1` stages. -/
noncomputable def expectedPayoff {T : ℕ} (g : Θ → A → I → J → ℝ) (u : Θ × X × Y → ℝ) (ρ : A → ℝ)
    (σ : Strat X A I J I (T + 1)) (τ : Strat Y A I J J (T + 1)) : ℝ :=
  ∑ θ, ∑ x, ∑ y, ∑ s : Fin (T + 1) → A, ∑ is : Fin (T + 1) → I, ∑ js : Fin (T + 1) → J,
    playProb u ρ σ τ θ x y s is js * ((∑ t, g θ (s t) (is t) (js t)) / ((T + 1 : ℕ) : ℝ))

/-- The largest amount Player 1 can secure in the game with `T + 1` stages (defined as `gameValue` is). -/
noncomputable def lowerValue (g : Θ → A → I → J → ℝ) (u : Θ × X × Y → ℝ) (ρ : A → ℝ) (T : ℕ) : ℝ :=
  sSup {a : ℝ | ∃ σ : Strat X A I J I (T + 1), IsStrat σ ∧
    a = sInf {c : ℝ | ∃ τ : Strat Y A I J J (T + 1), IsStrat τ ∧ c = expectedPayoff g u ρ σ τ}}

/-- The smallest amount to which Player 2 can hold Player 1 in the game with `T + 1` stages. -/
noncomputable def upperValue (g : Θ → A → I → J → ℝ) (u : Θ × X × Y → ℝ) (ρ : A → ℝ) (T : ℕ) : ℝ :=
  sInf {a : ℝ | ∃ τ : Strat Y A I J J (T + 1), IsStrat τ ∧
    a = sSup {c : ℝ | ∃ σ : Strat X A I J I (T + 1), IsStrat σ ∧ c = expectedPayoff g u ρ σ τ}}

/-! ## Splittings and the Mertens-Zamir system -/

section split
variable {α β : Type*} [AddCommMonoid α] [AddCommMonoid β]

/-- The best total of `h` over finite splittings of `a`. -/
noncomputable def spl (h : α → ℝ) (a : α) : ℝ :=
  sSup {r | ∃ l : List α, l.sum = a ∧ r = (l.map h).sum}

lemma sum_le_hom {h : α → ℝ} {ν : α →+ ℝ} (hh : ∀ a, h a ≤ ν a) (l : List α) :
    (l.map h).sum ≤ ν l.sum := by
  rw [map_list_sum]; exact List.sum_le_sum fun a _ => hh a

lemma spl_bdd {h : α → ℝ} {ν : α →+ ℝ} (hh : ∀ a, h a ≤ ν a) (a : α) :
    BddAbove {r | ∃ l : List α, l.sum = a ∧ r = (l.map h).sum} :=
  ⟨ν a, by rintro r ⟨l, rfl, rfl⟩; exact sum_le_hom hh l⟩

lemma le_spl {h : α → ℝ} {ν : α →+ ℝ} (hh : ∀ a, h a ≤ ν a) (l : List α) :
    (l.map h).sum ≤ spl h l.sum := le_csSup (spl_bdd hh _) ⟨l, rfl, rfl⟩

lemma le_spl_self {h : α → ℝ} {ν : α →+ ℝ} (hh : ∀ a, h a ≤ ν a) (a : α) : h a ≤ spl h a := by
  simpa using le_spl hh [a]

lemma spl_le {h : α → ℝ} {a : α} {c : ℝ} (H : ∀ l : List α, l.sum = a → (l.map h).sum ≤ c) :
    spl h a ≤ c :=
  csSup_le ⟨_, [a], by simp, rfl⟩ (by rintro r ⟨l, hl, rfl⟩; exact H l hl)

lemma spl_le_hom {h : α → ℝ} {ν : α →+ ℝ} (hh : ∀ a, h a ≤ ν a) (a : α) : spl h a ≤ ν a :=
  spl_le fun l hl => hl ▸ sum_le_hom hh l

lemma spl_near (h : α → ℝ) (a : α) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : List α, l.sum = a ∧ spl h a ≤ (l.map h).sum + ε := by
  obtain ⟨r, ⟨l, hl, rfl⟩, hr⟩ := exists_lt_of_lt_csSup
    (s := {r | ∃ l : List α, l.sum = a ∧ r = (l.map h).sum}) ⟨_, [a], by simp, rfl⟩
    (show spl h a - ε < sSup _ from sub_lt_self _ hε)
  exact ⟨l, hl, by linarith⟩

lemma spl_mono {h k : α → ℝ} {ν : α →+ ℝ} (hk : ∀ a, k a ≤ ν a) (H : ∀ a, h a ≤ k a) (a : α) :
    spl h a ≤ spl k a :=
  spl_le fun l hl => hl ▸ (List.sum_le_sum fun x _ => H x).trans (le_spl hk l)

lemma spl_add {h : α → ℝ} {ν : α →+ ℝ} (hh : ∀ a, h a ≤ ν a) (a b : α) :
    spl h a + spl h b ≤ spl h (a + b) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨l, rfl, h1⟩ := spl_near h a (half_pos hε)
  obtain ⟨k, rfl, h2⟩ := spl_near h b (half_pos hε)
  have := le_spl hh (l ++ k)
  simp only [List.map_append, List.sum_append] at this
  linarith

lemma spl_sum {h : α → ℝ} {ν : α →+ ℝ} (hh : ∀ a, h a ≤ ν a) (l : List α) :
    (l.map (spl h)).sum ≤ spl h l.sum := by
  induction l with
  | nil => simpa using le_spl hh []
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [spl_add hh a l.sum]

/-- **The Mertens-Zamir system has a solution**, for every payoff `U` bounded by the mass `N`.
`w` is the greatest function that is subadditive in `b` and at most the split of `min w U`. -/
theorem exists_mz (N : α →+ β →+ ℝ) (hN : ∀ a b, 0 ≤ N a b) (U : α → β → ℝ) (hU : ∀ a b, |U a b| ≤ N a b) :
    ∃ w : α → β → ℝ, (∀ a b, |w a b| ≤ N a b) ∧
      (∀ a a' b, w a b + w a' b ≤ w (a + a') b) ∧ (∀ a b b', w a (b + b') ≤ w a b + w a b') ∧
      (∀ a b, ∀ ε > 0, ∃ l : List α, l.sum = a ∧ w a b ≤ (l.map fun x => min (w x b) (U x b)).sum + ε) ∧
      (∀ a b, ∀ ε > 0, ∃ l : List β, l.sum = b ∧ (l.map fun y => max (w a y) (U a y)).sum - ε ≤ w a b) := by
  let C : Set (α → β → ℝ) := {f | (∀ a b, |f a b| ≤ N a b) ∧ (∀ a b b', f a (b + b') ≤ f a b + f a b') ∧
    ∀ a b, f a b ≤ spl (fun x => min (f x b) (U x b)) a}
  have bd : ∀ (f : α → β → ℝ), (∀ a b, f a b ≤ N a b) → ∀ b a, min (f a b) (U a b) ≤ N.flip b a :=
    fun f hf b a => (min_le_left _ _).trans (hf a b)
  -- the class is closed under splitting
  have CS : ∀ f ∈ C, (fun a b => spl (fun x => f x b) a) ∈ C := by
    rintro f ⟨h1, h2, h3⟩
    have hf : ∀ b a, f a b ≤ N.flip b a := fun b a => (abs_le.1 (h1 a b)).2
    have hS : ∀ a b, spl (fun x => f x b) a ≤ N a b := fun a b => spl_le_hom (hf b) a
    refine ⟨fun a b => abs_le.2 ⟨(abs_le.1 (h1 a b)).1.trans (le_spl_self (hf b) a), hS a b⟩, ?_, ?_⟩
    · intro a b b'
      refine spl_le fun l hl => ?_
      subst hl
      refine (List.sum_le_sum fun x _ => h2 x b b').trans ?_
      rw [List.sum_map_add]
      exact add_le_add (le_spl (hf b) l) (le_spl (hf b') l)
    · intro a b
      refine spl_le fun l hl => ?_
      subst hl
      refine (List.sum_le_sum fun x _ => h3 x b).trans ((spl_sum (bd f (fun a b => hf b a) b) l).trans ?_)
      exact spl_mono (bd (fun a b => spl (fun x => f x b) a) hS b)
        (fun x => min_le_min_right _ (le_spl_self (hf b) x)) _
  have C0 : (fun a b => - N a b) ∈ C := by
    refine ⟨fun a b => by rw [abs_neg, abs_of_nonneg (hN a b)], fun a b b' => by simp [add_comm], fun a b => ?_⟩
    have := le_spl_self (bd (fun a b => - N a b) (fun a b => by linarith [hN a b]) b) a
    refine le_trans (le_min le_rfl ?_) this
    exact (abs_le.1 (hU a b)).1
  let w : α → β → ℝ := fun a b => sSup {r | ∃ f ∈ C, r = f a b}
  have Bd : ∀ a b, BddAbove {r | ∃ f ∈ C, r = f a b} := fun a b =>
    ⟨N a b, by rintro r ⟨f, hf, rfl⟩; exact (abs_le.1 (hf.1 a b)).2⟩
  have le_w : ∀ f ∈ C, ∀ a b, f a b ≤ w a b := fun f hf a b => le_csSup (Bd a b) ⟨f, hf, rfl⟩
  have w_le : ∀ a b c, (∀ f ∈ C, f a b ≤ c) → w a b ≤ c := fun a b c H =>
    csSup_le ⟨_, _, C0, rfl⟩ (by rintro r ⟨f, hf, rfl⟩; exact H f hf)
  have wN : ∀ a b, w a b ≤ N a b := fun a b => w_le a b _ fun f hf => (abs_le.1 (hf.1 a b)).2
  have wC : w ∈ C := by
    refine ⟨fun a b => abs_le.2 ⟨le_w _ C0 a b, wN a b⟩, fun a b b' => ?_, fun a b => ?_⟩
    · exact w_le _ _ _ fun f hf => (hf.2.1 a b b').trans (add_le_add (le_w f hf _ _) (le_w f hf _ _))
    · exact w_le _ _ _ fun f hf => (hf.2.2 a b).trans
        (spl_mono (bd w wN b) (fun x => min_le_min_right _ (le_w f hf x b)) a)
  have wF : ∀ b a, w a b ≤ N.flip b a := fun b a => wN a b
  refine ⟨w, wC.1, fun a a' b => ?_, wC.2.1, fun a b ε hε => ?_, fun a b ε hε => ?_⟩
  · have h1 := le_spl (wF b) [a, a']
    have h2 := le_w _ (CS w wC) (a + a') b
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
    exact h1.trans h2
  · obtain ⟨l, hl, h⟩ := spl_near (fun x => min (w x b) (U x b)) a hε
    exact ⟨l, hl, (wC.2.2 a b).trans h⟩
  · -- the dual equation
    let m : α → β → ℝ := fun a y => - max (w a y) (U a y)
    let z : α → β → ℝ := fun a b => - spl (m a) b
    have hm : ∀ a y, m a y ≤ N a y := fun a y => by
      have := le_max_right (w a y) (U a y)
      have := (abs_le.1 (hU a y)).1
      simp only [m]; linarith
    have z1 : ∀ a b, z a b ≤ max (w a b) (U a b) := fun a b => by
      have := le_spl_self (hm a) b
      simp only [z, m] at *; linarith
    have zw : ∀ a b, w a b ≤ z a b := fun a b => by
      have : spl (m a) b ≤ - w a b := spl_le fun l hl => by
        subst hl
        clear hε
        induction l with
        | nil =>
          have := (abs_le.1 (wC.1 a 0)).2
          simp only [map_zero] at this
          simpa using this
        | cons y l ih =>
          have h1 := wC.2.1 a y l.sum
          have h2 := le_max_left (w a y) (U a y)
          simp only [List.map_cons, List.sum_cons, m] at *
          linarith
      simp only [z]; linarith
    have zN : ∀ a b, |z a b| ≤ N a b := fun a b => abs_le.2
      ⟨(abs_le.1 (wC.1 a b)).1.trans (zw a b), (z1 a b).trans (max_le (wN a b) (abs_le.1 (hU a b)).2)⟩
    have zC : z ∈ C := by
      refine ⟨zN, fun a b b' => ?_, fun a b => ?_⟩
      · have := spl_add (hm a) b b'
        simp only [z]; linarith
      · have hz := bd z (fun a b => (abs_le.1 (zN a b)).2) b
        rcases le_total (w a b) (U a b) with h | h
        · have h1 := z1 a b
          rw [max_eq_right h] at h1
          exact (le_min le_rfl h1).trans (le_spl_self hz a)
        · have h1 := z1 a b
          rw [max_eq_left h] at h1
          exact h1.trans ((wC.2.2 a b).trans (spl_mono hz (fun x => min_le_min_right _ (zw x b)) a))
    obtain ⟨l, hl, h⟩ := spl_near (m a) b hε
    refine ⟨l, hl, ?_⟩
    have h1 := le_w z zC a b
    have h2 : (l.map (m a)).sum = - (l.map fun y => max (w a y) (U a y)).sum := by
      clear h hl
      induction l with
      | nil => simp
      | cons y l ih => simp only [List.map_cons, List.sum_cons, ih, m]; ring
    simp only [z] at h1
    linarith

end split

/-! ## The one-stage estimate: revealing information costs a bounded amount in total -/

/-- Subadditivity of `m ^ 2 / n`. -/
lemma sq_div_add {x y p q : ℝ} (hx : |x| ≤ p) (hy : |y| ≤ q) :
    (x + y) ^ 2 / (p + q) ≤ x ^ 2 / p + y ^ 2 / q := by
  have hp := (abs_nonneg x).trans hx
  have hq := (abs_nonneg y).trans hy
  rcases hp.eq_or_lt with rfl | hp
  · have : x = 0 := abs_eq_zero.1 (le_antisymm hx (abs_nonneg x)); simp [this]
  rcases hq.eq_or_lt with rfl | hq
  · have : y = 0 := abs_eq_zero.1 (le_antisymm hy (abs_nonneg y)); simp [this]
  rw [div_add_div _ _ hp.ne' hq.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (x * q - y * p), mul_pos hp hq]

/-- Orthogonality of the increments. -/
lemma var_split {J : Type*} [Fintype J] (μ n : J → ℝ) (h : ∀ j, |μ j| ≤ n j) :
    ∑ j, (μ j - n j * ((∑ k, μ k) / ∑ k, n k)) ^ 2 / n j =
      ∑ j, μ j ^ 2 / n j - (∑ k, μ k) ^ 2 / ∑ k, n k := by
  set M := (∑ k, μ k) / ∑ k, n k with hM
  have h1 : ∀ j, (μ j - n j * M) ^ 2 / n j = μ j ^ 2 / n j - 2 * M * μ j + M ^ 2 * n j := by
    intro j
    rcases eq_or_ne (n j) 0 with h0 | h0
    · have : μ j = 0 := abs_eq_zero.1 (le_antisymm (h0 ▸ h j) (abs_nonneg _)); simp [this, h0]
    · field_simp
      ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rcases eq_or_ne (∑ k, n k) 0 with h0 | h0
  · simp [hM, h0]
  · rw [hM]; field_simp; ring

/-- Replacing the beliefs after the column `j` by the beliefs before it costs at most `c / 2` plus the
increase of the variance divided by `2 * c`. -/
lemma stage {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] (m : Z → J → ℝ) (n : J → ℝ)
    (h : ∀ z j, |m z j| ≤ n j) (e : I → J → Z) (x : I → ℝ) (hx : (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1) {c : ℝ} (hc : 0 < c) :
    ∑ j, n j * ∑ i, x i * ((∑ k, m (e i j) k) / ∑ k, n k) - c / 2 * ∑ j, n j -
      1 / (2 * c) * (∑ j, ∑ z, m z j ^ 2 / n j - ∑ z, (∑ k, m z k) ^ 2 / ∑ k, n k)
      ≤ ∑ j, ∑ i, x i * m (e i j) j := by
  set M : Z → ℝ := fun z => (∑ k, m z k) / ∑ k, n k with hM
  have hV : ∑ j, ∑ z, m z j ^ 2 / n j - ∑ z, (∑ k, m z k) ^ 2 / ∑ k, n k =
      ∑ j, ∑ z, (m z j - n j * M z) ^ 2 / n j := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun j z => (m z j - n j * M z) ^ 2 / n j),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => (var_split (m z) n (h z)).symm
  have key : ∀ j i, n j * M (e i j) - c / 2 * n j - 1 / (2 * c) * ∑ z, (m z j - n j * M z) ^ 2 / n j ≤ m (e i j) j := by
    intro j i
    have hn : 0 ≤ n j := (abs_nonneg _).trans (h (e i j) j)
    have h1 : (m (e i j) j - n j * M (e i j)) ^ 2 / n j ≤ ∑ z, (m z j - n j * M z) ^ 2 / n j :=
      Finset.single_le_sum (f := fun z => (m z j - n j * M z) ^ 2 / n j) (fun z _ => by positivity) (Finset.mem_univ _)
    have h2 : n j * M (e i j) - c / 2 * n j - 1 / (2 * c) * ((m (e i j) j - n j * M (e i j)) ^ 2 / n j) ≤ m (e i j) j := by
      rcases hn.eq_or_lt with h0 | h0
      · have : m (e i j) j = 0 := abs_eq_zero.1 (le_antisymm (h0 ▸ h (e i j) j) (abs_nonneg _))
        simp [this, ← h0]
      · set d := m (e i j) j - n j * M (e i j) with hd
        have h3 : 0 ≤ (d + c * n j) ^ 2 / (2 * c * n j) := by positivity
        have h4 : (d + c * n j) ^ 2 / (2 * c * n j) = 1 / (2 * c) * (d ^ 2 / n j) + d + c / 2 * n j := by
          field_simp
          ring
        linarith
    have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / (2 * c) by positivity)
    linarith
  rw [hV]
  have hj : ∀ j, n j * ∑ i, x i * M (e i j) - c / 2 * n j - 1 / (2 * c) * ∑ z, (m z j - n j * M z) ^ 2 / n j
      ≤ ∑ i, x i * m (e i j) j := by
    intro j
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_left (key j i) (hx.1 i)
    refine le_trans (le_of_eq ?_) this
    set B := 1 / (2 * c) * ∑ z, (m z j - n j * M z) ^ 2 / n j
    have h6 : ∀ i, x i * (n j * M (e i j) - c / 2 * n j - B) = n j * (x i * M (e i j)) - x i * (c / 2 * n j + B) :=
      fun i => by ring
    simp only [h6, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hx.2]
    ring
  have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
  simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum] using this

/-! ## Plays, the first stage, and best replies -/

/-- The strategy of one type. -/
abbrev LS (A I J B : Type) (T : ℕ) :=
  (t : Fin T) → (Fin (t.val + 1) → A) → (Fin t.val → I × J) → B → ℝ

def IsLS {B : Type} [Fintype B] {T : ℕ} (σ : LS A I J B T) : Prop := ∀ t s h, IsProb (σ t s h)

/-- What is left of a strategy after a first stage `(α, (i, j))`. -/
def sh {B : Type} {T : ℕ} (σ : LS A I J B (T + 1)) (c : A × (I × J)) : LS A I J B T :=
  fun t s h => σ t.succ (Fin.cons c.1 s) (Fin.cons c.2 h)

/-- The first action. -/
def fst {B : Type} {T : ℕ} (σ : LS A I J B (T + 1)) (α : A) : B → ℝ := σ 0 (fun _ => α) Fin.elim0

def sg {T : ℕ} (z : Fin T → A × (I × J)) (t : Fin T) : Fin (t.val + 1) → A :=
  fun r => (z ⟨r.val, Nat.lt_of_lt_of_le r.isLt t.isLt⟩).1

def ac {T : ℕ} (z : Fin T → A × (I × J)) (t : Fin T) : Fin t.val → I × J :=
  fun r => (z ⟨r.val, Nat.lt_trans r.isLt t.isLt⟩).2

/-- Expectation of `Φ` over the plays of one pair of types. -/
noncomputable def EE {T : ℕ} (ρ : A → ℝ) (σ : LS A I J I T) (τ : LS A I J J T)
    (Φ : (Fin T → A × (I × J)) → ℝ) : ℝ :=
  ∑ z : Fin T → A × (I × J), (∏ t, (ρ (z t).1 *
    (σ t (sg z t) (ac z t) (z t).2.1 * τ t (sg z t) (ac z t) (z t).2.2))) * Φ z

lemma sg_succ {T : ℕ} (c : A × (I × J)) (z : Fin T → A × (I × J)) (t : Fin T) :
    sg (Fin.cons c z : Fin (T + 1) → A × (I × J)) t.succ = Fin.cons c.1 (sg z t) := by
  funext r; refine Fin.cases rfl (fun r => rfl) r

lemma ac_succ {T : ℕ} (c : A × (I × J)) (z : Fin T → A × (I × J)) (t : Fin T) :
    ac (Fin.cons c z : Fin (T + 1) → A × (I × J)) t.succ = Fin.cons c.2 (ac z t) := by
  funext r; refine Fin.cases rfl (fun r => rfl) r

lemma sg_zero {T : ℕ} (c : A × (I × J)) (z : Fin T → A × (I × J)) :
    sg (Fin.cons c z : Fin (T + 1) → A × (I × J)) 0 = fun _ => c.1 := by
  funext r; obtain ⟨r, hr⟩ := r
  obtain rfl : r = 0 := by simpa using hr
  rfl

lemma sum_cons {C : Type} [Fintype C] {T : ℕ} (F : (Fin (T + 1) → C) → ℝ) :
    ∑ z, F z = ∑ c, ∑ z : Fin T → C, F (Fin.cons c z) := by
  rw [← (Fin.consEquiv (fun _ : Fin (T + 1) => C)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma sum_snoc {S : Type} [Fintype S] {T : ℕ} (F : (Fin (T + 1) → S) → ℝ) :
    ∑ w, F w = ∑ w : Fin T → S, ∑ s, F (Fin.snoc (α := fun _ => S) w s) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (T + 1) => S)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- A sum over sequences of pairs is a double sum over sequences. -/
lemma sum_two {n : ℕ} {B C : Type} [Fintype B] [Fintype C] (F : (Fin n → B × C) → ℝ) :
    ∑ z, F z = ∑ b : Fin n → B, ∑ c : Fin n → C, F fun t => (b t, c t) := by
  let e : (Fin n → B) × (Fin n → C) ≃ (Fin n → B × C) :=
    ⟨fun p t => (p.1 t, p.2 t), fun z => (fun t => (z t).1, fun t => (z t).2), fun _ => rfl, fun _ => rfl⟩
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

/-- The first stage taken out. -/
lemma EE_succ {T : ℕ} (ρ : A → ℝ) (σ : LS A I J I (T + 1)) (τ : LS A I J J (T + 1))
    (Φ : (Fin (T + 1) → A × (I × J)) → ℝ) :
    EE ρ σ τ Φ = ∑ α, ρ α * ∑ i, fst σ α i * ∑ j, fst τ α j *
      EE ρ (sh σ (α, (i, j))) (sh τ (α, (i, j))) (fun z => Φ (Fin.cons (α, (i, j)) z)) := by
  unfold EE
  rw [sum_cons, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_succ, Fin.cons_zero, sg_succ, ac_succ, sg_zero]
  have h0 : ac (Fin.cons (α, (i, j)) z : Fin (T + 1) → A × (I × J)) 0 = Fin.elim0 := by
    funext r; exact r.elim0
  rw [h0]
  simp only [fst, sh]
  ring

lemma IsLS.sh {B : Type} [Fintype B] {T : ℕ} {σ : LS A I J B (T + 1)} (h : IsLS σ) (c : A × (I × J)) :
    IsLS (sh σ c) := fun t s k => h _ _ _

lemma EE_const {ρ : A → ℝ} (hρ : IsProb ρ) (k : ℝ) : ∀ {T : ℕ} (σ : LS A I J I T) (τ : LS A I J J T),
    IsLS σ → IsLS τ → EE ρ σ τ (fun _ => k) = k
  | 0, σ, τ, _, _ => by simp [EE]
  | T + 1, σ, τ, hσ, hτ => by
    rw [EE_succ]
    simp only [EE_const hρ k _ _ (hσ.sh _) (hτ.sh _), ← Finset.sum_mul]
    have h1 : ∀ α, ∑ j, fst τ α j = 1 := fun α => (hτ _ _ _).2
    have h2 : ∀ α, ∑ i, fst σ α i = 1 := fun α => (hσ _ _ _).2
    simp only [h1, h2, one_mul, ← Finset.sum_mul, hρ.2]

lemma EE_add {T : ℕ} (ρ : A → ℝ) (σ : LS A I J I T) (τ : LS A I J J T) (Φ Ψ : (Fin T → A × (I × J)) → ℝ) :
    EE ρ σ τ (fun z => Φ z + Ψ z) = EE ρ σ τ Φ + EE ρ σ τ Ψ := by
  simp only [EE, mul_add, Finset.sum_add_distrib]

/-- Total payoff over the play. -/
def tot {T : ℕ} (g : Θ → A → I → J → ℝ) (θ : Θ) (z : Fin T → A × (I × J)) : ℝ :=
  ∑ t, g θ (z t).1 (z t).2.1 (z t).2.2

/-- Total payoff of one type of Player 1 against weights `β` on the rest. -/
noncomputable def FF {T : ℕ} (g : Θ → A → I → J → ℝ) (ρ : A → ℝ) (β : Θ → Y → ℝ)
    (σ : LS A I J I T) (τ : Y → LS A I J J T) : ℝ :=
  ∑ θ, ∑ y, β θ y * EE ρ σ (τ y) (tot g θ)

/-- The weights after Player 2's action. -/
def nx {T : ℕ} (β : Θ → Y → ℝ) (τ : Y → LS A I J J (T + 1)) (α : A) (j : J) : Θ → Y → ℝ :=
  fun θ y => β θ y * fst (τ y) α j

lemma FF_succ {T : ℕ} (g : Θ → A → I → J → ℝ) {ρ : A → ℝ} (hρ : IsProb ρ) (β : Θ → Y → ℝ)
    (σ : LS A I J I (T + 1)) (τ : Y → LS A I J J (T + 1)) (hσ : IsLS σ) (hτ : ∀ y, IsLS (τ y)) :
    FF g ρ β σ τ = ∑ α, ρ α * ∑ i, fst σ α i * ∑ j,
      (∑ θ, ∑ y, nx β τ α j θ y * g θ α i j +
        FF g ρ (nx β τ α j) (sh σ (α, (i, j))) (fun y => sh (τ y) (α, (i, j)))) := by
  have h : ∀ θ y, EE ρ σ (τ y) (tot g θ) = ∑ α, ρ α * ∑ i, fst σ α i * ∑ j, fst (τ y) α j *
      (g θ α i j + EE ρ (sh σ (α, (i, j))) (sh (τ y) (α, (i, j))) (tot g θ)) := by
    intro θ y
    rw [EE_succ]
    refine Finset.sum_congr rfl fun α _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have : (fun z : Fin T → A × (I × J) => tot g θ (Fin.cons (α, (i, j)) z : Fin (T + 1) → A × (I × J))) =
        fun z => g θ α i j + tot g θ z := by
      funext z; simp [tot, Fin.sum_univ_succ]
    rw [this, EE_add, EE_const hρ _ _ _ (hσ.sh _) ((hτ y).sh _)]
  simp only [FF, h, nx, Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_add]
  -- exchange the finite sums
  have e1 : ∀ F : Θ → Y → A → I → J → ℝ,
      ∑ θ, ∑ y, ∑ α, ∑ i, ∑ j, F θ y α i j = ∑ α, ∑ i, ∑ j, ∑ θ, ∑ y, F θ y α i j := by
    intro F
    calc _ = ∑ p : Θ × Y, ∑ q : A × I × J, F p.1 p.2 q.1 q.2.1 q.2.2 := by
          simp only [Fintype.sum_prod_type]
      _ = _ := by rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]
  rw [e1]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The best total payoff against `τ`, computed backwards. -/
noncomputable def best [Nonempty I] (g : Θ → A → I → J → ℝ) (ρ : A → ℝ) :
    (T : ℕ) → (Θ → Y → ℝ) → (Y → LS A I J J T) → ℝ
  | 0, _, _ => 0
  | T + 1, β, τ => ∑ α, ρ α * univ.sup' univ_nonempty fun i => ∑ j,
      (∑ θ, ∑ y, nx β τ α j θ y * g θ α i j +
        best g ρ T (nx β τ α j) (fun y => sh (τ y) (α, (i, j))))

lemma FF_le_best [Nonempty I] (g : Θ → A → I → J → ℝ) {ρ : A → ℝ} (hρ : IsProb ρ) : ∀ {T : ℕ} (β : Θ → Y → ℝ)
    (σ : LS A I J I T) (τ : Y → LS A I J J T), IsLS σ → (∀ y, IsLS (τ y)) → FF g ρ β σ τ ≤ best g ρ T β τ
  | 0, β, σ, τ, _, _ => by simp [FF, EE, tot, best]
  | T + 1, β, σ, τ, hσ, hτ => by
    rw [FF_succ g hρ β σ τ hσ hτ, best]
    refine Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ?_ (hρ.1 α)
    have hp : IsProb (fst σ α) := hσ _ _ _
    calc _ ≤ ∑ i, fst σ α i * univ.sup' univ_nonempty (fun i => ∑ j,
          (∑ θ, ∑ y, nx β τ α j θ y * g θ α i j +
            best g ρ T (nx β τ α j) (fun y => sh (τ y) (α, (i, j))))) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp.1 i)
          refine le_trans (Finset.sum_le_sum fun j _ => add_le_add le_rfl
            (FF_le_best g hρ _ _ _ (hσ.sh _) fun y => (hτ y).sh _)) ?_
          exact Finset.le_sup' (fun i => ∑ j, (∑ θ, ∑ y, nx β τ α j θ y * g θ α i j +
            best g ρ T (nx β τ α j) (fun y => sh (τ y) (α, (i, j))))) (Finset.mem_univ i)
      _ = _ := by rw [← Finset.sum_mul, hp.2, one_mul]

/-- A pure strategy of one type, as a behavioural one. -/
noncomputable def pr {B : Type} [DecidableEq B] {T : ℕ}
    (p : (t : Fin T) → (Fin (t.val + 1) → A) → (Fin t.val → I × J) → B) : LS A I J B T :=
  fun t s h b => if p t s h = b then 1 else 0

lemma pr_isLS {B : Type} [Fintype B] [DecidableEq B] {T : ℕ}
    (p : (t : Fin T) → (Fin (t.val + 1) → A) → (Fin t.val → I × J) → B) : IsLS (pr p) :=
  fun t s h => ⟨fun b => by unfold pr; split_ifs <;> norm_num, by simp [pr]⟩

/-- A pure best reply exists. -/
lemma best_attained [Nonempty I] [DecidableEq I] (g : Θ → A → I → J → ℝ) {ρ : A → ℝ} (hρ : IsProb ρ) :
    ∀ {T : ℕ} (β : Θ → Y → ℝ) (τ : Y → LS A I J J T), (∀ y, IsLS (τ y)) →
      ∃ p : (t : Fin T) → (Fin (t.val + 1) → A) → (Fin t.val → I × J) → I, FF g ρ β (pr p) τ = best g ρ T β τ
  | 0, β, τ, _ => ⟨fun t => t.elim0, by simp [FF, EE, tot, best]⟩
  | T + 1, β, τ, hτ => by
    choose q hq using fun (α : A) (i : I) (j : J) =>
      best_attained g hρ (nx β τ α j) (fun y => sh (τ y) (α, (i, j))) fun y => (hτ y).sh _
    choose i₀ _ hi using fun α => Finset.exists_mem_eq_sup' (univ_nonempty (α := I)) (fun i => ∑ j,
      (∑ θ, ∑ y, nx β τ α j θ y * g θ α i j + best g ρ T (nx β τ α j) (fun y => sh (τ y) (α, (i, j)))))
    let p : (t : Fin (T + 1)) → (Fin (t.val + 1) → A) → (Fin t.val → I × J) → I :=
      Fin.cons (fun s _ => i₀ (s 0)) (fun t s h => q (s ⟨0, Nat.succ_pos _⟩) (h ⟨0, Nat.succ_pos _⟩).1 (h ⟨0, Nat.succ_pos _⟩).2 t
        (fun r => s ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) (fun r => h ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩))
    refine ⟨p, ?_⟩
    have h1 : ∀ α i j, sh (pr p) (α, (i, j)) = pr (q α i j) := by intro α i j; rfl
    have h2 : ∀ α i, fst (pr p) α i = if i₀ α = i then 1 else 0 := by intro α i; rfl
    rw [FF_succ g hρ β _ τ (pr_isLS p) hτ, best]
    refine Finset.sum_congr rfl fun α _ => ?_
    congr 1
    simp only [h1, h2, hq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact (hi α).symm

/-! ## Player 1's defence against a known strategy -/
section defence
open NNReal

/-- The bilinear form of a matrix on nonnegative weights. -/
noncomputable def bil (k : X → Y → ℝ) : (X → ℝ≥0) →+ (Y → ℝ≥0) →+ ℝ where
  toFun a :=
    { toFun := fun b => ∑ x, ∑ y, (a x : ℝ) * b y * k x y
      map_zero' := by simp
      map_add' := fun b b' => by simp [mul_add, add_mul, Finset.sum_add_distrib] }
  map_zero' := by ext b; simp
  map_add' a a' := by ext b; simp [add_mul, Finset.sum_add_distrib]

lemma bil_apply (k : X → Y → ℝ) (a : X → ℝ≥0) (b : Y → ℝ≥0) : bil k a b = ∑ x, ∑ y, (a x : ℝ) * b y * k x y := rfl

/-- The mass of a pair of weights. -/
noncomputable def NN (u : Θ × X × Y → ℝ) : (X → ℝ≥0) →+ (Y → ℝ≥0) →+ ℝ := bil fun x y => ∑ θ, u (θ, x, y)

/-- The payoff tables, not normalised. -/
noncomputable def mm (g : Θ → A → I → J → ℝ) (u : Θ × X × Y → ℝ) (z : A × I × J) : (X → ℝ≥0) →+ (Y → ℝ≥0) →+ ℝ :=
  bil fun x y => ∑ θ, u (θ, x, y) * g θ z.1 z.2.1 z.2.2

lemma NN_nonneg {u : Θ × X × Y → ℝ} (hu : ∀ p, 0 ≤ u p) (a : X → ℝ≥0) (b : Y → ℝ≥0) : 0 ≤ NN u a b := by
  rw [NN, bil_apply]
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun θ _ => hu _)

lemma mm_abs {g : Θ → A → I → J → ℝ} (hg : ∀ θ α i j, |g θ α i j| ≤ 1) {u : Θ × X × Y → ℝ} (hu : ∀ p, 0 ≤ u p)
    (z : A × I × J) (a : X → ℝ≥0) (b : Y → ℝ≥0) : |mm g u z a b| ≤ NN u a b := by
  rw [mm, NN, bil_apply, bil_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ a x * b y by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun θ _ => ?_)
  rw [abs_mul, abs_of_nonneg (hu _)]
  exact mul_le_of_le_one_right (hu _) (hg _ _ _ _)

/-- The size of the current mean tables. -/
noncomputable def Psi (g : Θ → A → I → J → ℝ) (u : Θ × X × Y → ℝ) (a : X → ℝ≥0) (b : Y → ℝ≥0) : ℝ :=
  ∑ z, mm g u z a b ^ 2 / NN u a b

/-- The weights that a type of Player 1 faces. -/
def wt (u : Θ × X × Y → ℝ) (b : Y → ℝ≥0) (x : X) : Θ → Y → ℝ := fun θ y => u (θ, x, y) * b y

/-- The best total payoff of all types together. -/
noncomputable def BB [Nonempty I] (g : Θ → A → I → J → ℝ) (u : Θ × X × Y → ℝ) (ρ : A → ℝ) (T : ℕ) (b : Y → ℝ≥0)
    (τ : Y → LS A I J J T) (a : X → ℝ≥0) : ℝ := ∑ x, (a x : ℝ) * best g ρ T (wt u b x) τ

/-- The amount secured with `T` stages to go. -/
noncomputable def Phi (g : Θ → A → I → J → ℝ) (u : Θ × X × Y → ℝ) (w : (X → ℝ≥0) → (Y → ℝ≥0) → ℝ) (c : ℝ) (T : ℕ)
    (a : X → ℝ≥0) (b : Y → ℝ≥0) : ℝ :=
  T * w a b - c / 2 * T * NN u a b - 1 / (2 * c) * (Fintype.card (A × I × J) * NN u a b - Psi g u a b)

/-- One stage with a given piece `a` of Player 1's weights. -/
lemma defence_step [Nonempty I] {g : Θ → A → I → J → ℝ} (hg : ∀ θ α i j, |g θ α i j| ≤ 1) {u : Θ × X × Y → ℝ}
    (hu : ∀ p, 0 ≤ u p) {ρ : A → ℝ} (hρ : IsProb ρ) {w U : (X → ℝ≥0) → (Y → ℝ≥0) → ℝ} {c : ℝ} (hc : 0 < c)
    (w0 : ∀ a, w a 0 ≤ 0) (wsub : ∀ a b b', w a (b + b') ≤ w a b + w a b')
    (HU : ∀ a b, ∃ x : A → I → ℝ, (∀ α, IsProb (x α)) ∧ ∀ n : A → J → ℝ, (∀ α j, 0 ≤ n α j) →
      (∀ α, ∑ j, n α j = NN u a b) →
      U a b ≤ ∑ α, ρ α * ∑ j, n α j * ∑ i, x α i * (mm g u (α, i, j) a b / NN u a b))
    {T : ℕ} (IH : ∀ (b : Y → ℝ≥0) (τ : Y → LS A I J J T), (∀ y, IsLS (τ y)) → ∀ a, Phi g u w c T a b ≤ BB g u ρ T b τ a)
    (b : Y → ℝ≥0) (τ : Y → LS A I J J (T + 1)) (hτ : ∀ y, IsLS (τ y)) (a : X → ℝ≥0) :
    U a b + T * w a b - c / 2 * (T + 1) * NN u a b -
      1 / (2 * c) * (Fintype.card (A × I × J) * NN u a b - Psi g u a b) ≤ BB g u ρ (T + 1) b τ a := by
  obtain ⟨x, hx, hU⟩ := HU a b
  let bj : A → J → Y → ℝ≥0 := fun α j y => b y * (fst (τ y) α j).toNNReal
  have hf : ∀ y α, IsProb (fst (τ y) α) := fun y α => hτ y _ _ _
  have bsum : ∀ α, ∑ j, bj α j = b := by
    intro α; funext y; apply NNReal.eq
    simp only [Finset.sum_apply, bj, NNReal.coe_sum, NNReal.coe_mul, Real.coe_toNNReal _ ((hf y α).1 _),
      ← Finset.mul_sum, (hf y α).2, mul_one]
  have hnx : ∀ x α j, nx (wt u b x) τ α j = wt u (bj α j) x := by
    intro x α j; funext θ y
    simp only [nx, wt, bj, NNReal.coe_mul, Real.coe_toNNReal _ ((hf y α).1 _)]; ring
  have Nsum : ∀ α, ∑ j, NN u a (bj α j) = NN u a b := fun α => by rw [← map_sum, bsum]
  have msum : ∀ α z, ∑ j, mm g u z a (bj α j) = mm g u z a b := fun α z => by rw [← map_sum, bsum]
  have wsum : ∀ α, w a b ≤ ∑ j, w a (bj α j) := by
    intro α
    have : ∀ s : Finset J, w a (∑ j ∈ s, bj α j) ≤ ∑ j ∈ s, w a (bj α j) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using w0 a
      | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj]; exact (wsub _ _ _).trans (add_le_add le_rfl ih)
    simpa only [bsum] using this Finset.univ
  set K : ℝ := ((Fintype.card (A × I × J) : ℕ) : ℝ)
  set R := T * w a b - c / 2 * (T + 1) * NN u a b - 1 / (2 * c) * (K * NN u a b - Psi g u a b) with hR
  -- the part of the signal `α`
  let S : A → X → I → ℝ := fun α x i => ∑ j, (∑ θ, ∑ y, nx (wt u b x) τ α j θ y * g θ α i j +
        best g ρ T (nx (wt u b x) τ α j) (fun y => sh (τ y) (α, (i, j))))
  have h1 : ∀ α i, ∑ y, (a y : ℝ) * S α y i = ∑ j, (mm g u (α, i, j) a (bj α j) +
      BB g u ρ T (bj α j) (fun y => sh (τ y) (α, (i, j))) a) := by
    intro α i
    simp only [S, hnx, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_add, Finset.sum_add_distrib, BB]
    congr 1
    rw [mm, bil_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Finset.mul_sum, wt]
    exact Finset.sum_congr rfl fun θ _ => by ring
  have h2 : ∀ α, ∑ j, NN u a (bj α j) * ∑ i, x α i * (mm g u (α, i, j) a b / NN u a b) + R ≤
      ∑ y, (a y : ℝ) * univ.sup' univ_nonempty (S α y) := by
    intro α
    have s1 := stage (fun z j => mm g u z a (bj α j)) (fun j => NN u a (bj α j))
      (fun z j => mm_abs hg hu z a _) (fun i j => (α, i, j)) (x α) (hx α) hc
    simp only [Nsum, msum] at s1
    have s2 : ∑ i, x α i * ∑ y, (a y : ℝ) * S α y i ≤ ∑ y, (a y : ℝ) * univ.sup' univ_nonempty (S α y) := by
      calc _ ≤ ∑ i, x α i * ∑ y, (a y : ℝ) * univ.sup' univ_nonempty (S α y) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (Finset.le_sup' (S α y) (Finset.mem_univ i)) (by positivity)) ((hx α).1 i)
        _ = _ := by rw [← Finset.sum_mul, (hx α).2, one_mul]
    have s3 : ∑ i, x α i * ∑ j, (mm g u (α, i, j) a (bj α j) + Phi g u w c T a (bj α j)) ≤
        ∑ i, x α i * ∑ y, (a y : ℝ) * S α y i := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ ((hx α).1 i)
      rw [h1]
      exact Finset.sum_le_sum fun j _ => add_le_add le_rfl (IH _ _ (fun y => (hτ y).sh _) a)
    have s4 : ∑ i, x α i * ∑ j, (mm g u (α, i, j) a (bj α j) + Phi g u w c T a (bj α j)) =
        ∑ j, ∑ i, x α i * mm g u (α, i, j) a (bj α j) + ∑ j, Phi g u w c T a (bj α j) := by
      simp only [Finset.sum_add_distrib, mul_add, ← Finset.sum_mul, (hx α).2, one_mul]
      congr 1
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    have s5 : ∑ j, Phi g u w c T a (bj α j) = T * ∑ j, w a (bj α j) - c / 2 * T * NN u a b -
        1 / (2 * c) * (K * NN u a b - ∑ j, Psi g u a (bj α j)) := by
      simp only [Phi, Finset.sum_sub_distrib, ← Finset.mul_sum, Nsum]
      rfl
    have s6 := mul_le_mul_of_nonneg_left (wsum α) (Nat.cast_nonneg (α := ℝ) T)
    have s7 : ∑ j, ∑ z, mm g u z a (bj α j) ^ 2 / NN u a (bj α j) = ∑ j, Psi g u a (bj α j) := rfl
    have s8 : ∑ z, mm g u z a b ^ 2 / NN u a b = Psi g u a b := rfl
    rw [s7, s8] at s1
    rw [s5] at s4
    have := s3.trans s2
    rw [s4] at this
    rw [hR]
    linarith
  have h3 := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => mul_le_mul_of_nonneg_left (h2 α) (hρ.1 α)
  have h4 : ∑ α, ρ α * ∑ y, (a y : ℝ) * univ.sup' univ_nonempty (S α y) = BB g u ρ (T + 1) b τ a := by
    simp only [BB, best, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun α _ => by ring
  have h5 := hU (fun α j => NN u a (bj α j)) (fun α j => NN_nonneg hu _ _) Nsum
  rw [h4] at h3
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hρ.2, one_mul] at h3
  linarith

/-- **The defence.**  `w` is subadditive in `b` and at most the split of `min w U`; then every strategy of Player 2
has a reply that secures `Phi`. -/
theorem defence [Nonempty I] {g : Θ → A → I → J → ℝ} (hg : ∀ θ α i j, |g θ α i j| ≤ 1) {u : Θ × X × Y → ℝ}
    (hu : ∀ p, 0 ≤ u p) {ρ : A → ℝ} (hρ : IsProb ρ) {w U : (X → ℝ≥0) → (Y → ℝ≥0) → ℝ} {c : ℝ} (hc : 0 < c)
    (w0 : ∀ a, w a 0 ≤ 0) (wsub : ∀ a b b', w a (b + b') ≤ w a b + w a b')
    (wspl : ∀ a b, ∀ ε > 0, ∃ l : List (X → ℝ≥0), l.sum = a ∧ w a b ≤ (l.map fun x => min (w x b) (U x b)).sum + ε)
    (HU : ∀ a b, ∃ x : A → I → ℝ, (∀ α, IsProb (x α)) ∧ ∀ n : A → J → ℝ, (∀ α j, 0 ≤ n α j) →
      (∀ α, ∑ j, n α j = NN u a b) →
      U a b ≤ ∑ α, ρ α * ∑ j, n α j * ∑ i, x α i * (mm g u (α, i, j) a b / NN u a b)) :
    ∀ (T : ℕ) (b : Y → ℝ≥0) (τ : Y → LS A I J J T), (∀ y, IsLS (τ y)) → ∀ a, Phi g u w c T a b ≤ BB g u ρ T b τ a
  | 0, b, τ, _, a => by
    have h1 : Psi g u a b ≤ Fintype.card (A × I × J) * NN u a b := by
      rw [Psi, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      refine Finset.sum_le_sum fun z _ => ?_
      refine div_le_of_le_mul₀ (NN_nonneg hu a b) (NN_nonneg hu a b) ?_
      rw [← sq_abs, ← sq]
      exact pow_le_pow_left₀ (abs_nonneg _) (mm_abs hg hu z a b) 2
    have h2 : 0 ≤ 1 / (2 * c) * (Fintype.card (A × I × J) * NN u a b - Psi g u a b) :=
      mul_nonneg (by positivity) (sub_nonneg.2 h1)
    simp only [Phi, BB, best, Nat.cast_zero, zero_mul, mul_zero, Finset.sum_const_zero]
    linarith
  | T + 1, b, τ, hτ, a => by
    have IH := defence hg hu hρ hc w0 wsub wspl HU T
    have st := defence_step hg hu hρ hc w0 wsub HU IH b τ hτ
    set K : ℝ := ((Fintype.card (A × I × J) : ℕ) : ℝ) with hK
    have T0 : (0 : ℝ) < T + 1 := by positivity
    have key : ∀ l : List (X → ℝ≥0), (T + 1) * (l.map fun x => min (w x b) (U x b)).sum -
        c / 2 * (T + 1) * NN u l.sum b - 1 / (2 * c) * (K * NN u l.sum b - Psi g u l.sum b) ≤
        BB g u ρ (T + 1) b τ l.sum := by
      intro l
      induction l with
      | nil => simp [Psi, BB]
      | cons a l ih =>
        have e1 : BB g u ρ (T + 1) b τ (a + l.sum) = BB g u ρ (T + 1) b τ a + BB g u ρ (T + 1) b τ l.sum := by
          simp [BB, add_mul, Finset.sum_add_distrib]
        have e2 : NN u (a + l.sum) b = NN u a b + NN u l.sum b := by simp
        have e3 : Psi g u (a + l.sum) b ≤ Psi g u a b + Psi g u l.sum b := by
          simp only [Psi, ← Finset.sum_add_distrib, e2]
          refine Finset.sum_le_sum fun z _ => ?_
          rw [map_add, AddMonoidHom.add_apply]
          exact sq_div_add (mm_abs hg hu z a b) (mm_abs hg hu z _ b)
        have e4 := mul_le_mul_of_nonneg_left e3 (show 0 ≤ 1 / (2 * c) by positivity)
        have e5 : (T + 1) * min (w a b) (U a b) ≤ U a b + T * w a b := by
          have h1 := min_le_right (w a b) (U a b)
          have h2 := mul_le_mul_of_nonneg_left (min_le_left (w a b) (U a b)) (Nat.cast_nonneg (α := ℝ) T)
          linarith
        have e6 := st a
        simp only [List.map_cons, List.sum_cons, e1, e2]
        linarith
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨l, rfl, hl⟩ := wspl a b (ε / (T + 1)) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left hl T0.le
    rw [mul_add, mul_div_cancel₀ _ T0.ne'] at h1
    have h2 := key l
    simp only [Phi, Nat.cast_add, Nat.cast_one]
    linarith

end defence

/-! ## The minimax theorem for the finite game -/

lemma avg_le {B : Type} [Fintype B] {x : B → ℝ} (hx : IsProb x) {f : B → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) :
    ∑ i, x i * f i ≤ c := by
  calc _ ≤ ∑ i, x i * c := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hx.1 i)
    _ = c := by rw [← Finset.sum_mul, hx.2, one_mul]

lemma le_avg {B : Type} [Fintype B] {x : B → ℝ} (hx : IsProb x) {f : B → ℝ} {c : ℝ} (h : ∀ i, c ≤ f i) :
    c ≤ ∑ i, x i * f i := by
  calc c = ∑ i, x i * c := by rw [← Finset.sum_mul, hx.2, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hx.1 i)

lemma avg_abs {W : Type} [Fintype W] {κ : W → ℝ} (hκ : IsProb κ) {G : W → ℝ} {c : ℝ} (hG : ∀ w, |G w| ≤ c) :
    |∑ w, κ w * G w| ≤ c :=
  abs_le.2 ⟨le_avg hκ fun w => (abs_le.1 (hG w)).1, avg_le hκ fun w => (abs_le.1 (hG w)).2⟩

lemma single_prob {B : Type} [Fintype B] [DecidableEq B] (k : B) : IsProb (Pi.single k (1 : ℝ) : B → ℝ) :=
  ⟨fun i => by by_cases h : i = k <;> simp [Pi.single_apply, h], by simp⟩

/-- Minimax for finite matrices, from Sion's theorem in Mathlib. -/
theorem saddle {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] [Nonempty Q] (M : P → Q → ℝ) :
    ∃ (V : ℝ) (x : P → ℝ) (y : Q → ℝ), IsProb x ∧ IsProb y ∧
      (∀ j, V ≤ ∑ i, x i * M i j) ∧ ∀ i, ∑ j, y j * M i j ≤ V := by
  classical
  let L₁ : (P → ℝ) → (Q → ℝ) →ₗ[ℝ] ℝ := fun x => ∑ j, (∑ i, x i * M i j) • LinearMap.proj j
  let L₂ : (Q → ℝ) → (P → ℝ) →ₗ[ℝ] ℝ := fun y => ∑ i, (∑ j, y j * M i j) • LinearMap.proj i
  have cP : Convex ℝ {x : P → ℝ | IsProb x} := convex_stdSimplex ℝ P
  have cQ : Convex ℝ {x : Q → ℝ | IsProb x} := convex_stdSimplex ℝ Q
  have kP : IsCompact {x : P → ℝ | IsProb x} := isCompact_stdSimplex ℝ P
  have kQ : IsCompact {x : Q → ℝ | IsProb x} := isCompact_stdSimplex ℝ Q
  have e1 : ∀ x y, L₁ x y = ∑ j, y j * ∑ i, x i * M i j := by
    intro x y; simp [L₁, mul_comm]
  have e2 : ∀ x y, L₁ x y = L₂ y x := by
    intro x y; rw [e1]; simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [L₂, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨y, hy, x, hx, h⟩ := Sion.exists_isSaddlePointOn (X := {y : Q → ℝ | IsProb y}) (Y := {x : P → ℝ | IsProb x})
    (f := fun y x => L₁ x y)
    ⟨_, single_prob (Classical.arbitrary Q)⟩ cQ kQ
    (fun x _ => ((L₁ x).continuous_of_finiteDimensional.lowerSemicontinuous).lowerSemicontinuousOn _)
    (fun x _ => ((L₁ x).convexOn cQ).quasiconvexOn)
    cP ⟨_, single_prob (Classical.arbitrary P)⟩ kP
    (fun y _ => by
      simp only [e2]
      exact ((L₂ y).continuous_of_finiteDimensional.upperSemicontinuous).upperSemicontinuousOn _)
    (fun y _ => by
      simp only [e2]
      exact ((L₂ y).concaveOn cP).quasiconcaveOn)
  refine ⟨L₁ x y, x, y, hx, hy, fun j => ?_, fun i => ?_⟩
  · have : L₁ x y ≤ L₁ x (Pi.single j 1) := h (Pi.single j 1) (single_prob j) x hx
    simpa [e1, Pi.single_apply] using this
  · have : L₁ (Pi.single i 1) y ≤ L₁ x y := h y hy (Pi.single i 1) (single_prob i)
    rw [e2 (Pi.single i 1)] at this
    simpa [L₂, Pi.single_apply, mul_comm] using this

/-- A pure strategy of one type. -/
abbrev PS (A I J B : Type) (T : ℕ) := (t : Fin T) → (Fin (t.val + 1) → A) → (Fin t.val → I × J) → B

/-- **Kuhn's theorem** for one type: a mixture of pure strategies is a behavioural strategy.
`own` reads the player's own action off a pair of actions. -/
lemma kuhn {B D : Type} [Fintype B] [DecidableEq B] [Fintype D] (own : I × J → B) : ∀ {T : ℕ} (μ : D → ℝ), IsProb μ →
    ∀ p : D → PS A I J B T, ∃ σ : LS A I J B T, IsLS σ ∧ ∀ z : Fin T → A × (I × J),
      ∏ t, σ t (sg z t) (ac z t) (own (z t).2) = ∑ k, μ k * ∏ t, pr (p k) t (sg z t) (ac z t) (own (z t).2)
  | 0, μ, hμ, p => ⟨fun t => t.elim0, fun t => t.elim0, fun z => by simp [hμ.2]⟩
  | T + 1, μ, hμ, p => by
    let f : D → A → B → ℝ := fun k α b => fst (pr (p k)) α b
    have f0 : ∀ k α b, 0 ≤ f k α b := fun k α b => (pr_isLS (p k) _ _ _).1 b
    let W : A → B → ℝ := fun α b => ∑ k, μ k * f k α b
    have W0 : ∀ α b, 0 ≤ W α b := fun α b => Finset.sum_nonneg fun k _ => mul_nonneg (hμ.1 k) (f0 k α b)
    let ν : A × (I × J) → D → ℝ := fun c k =>
      if W c.1 (own c.2) = 0 then μ k else μ k * f k c.1 (own c.2) / W c.1 (own c.2)
    have hν : ∀ c, IsProb (ν c) := by
      intro c
      by_cases h : W c.1 (own c.2) = 0
      · have : ν c = μ := by funext k; simp [ν, h]
        rw [this]; exact hμ
      · refine ⟨fun k => ?_, ?_⟩
        · simp only [ν, h, if_false]
          exact div_nonneg (mul_nonneg (hμ.1 k) (f0 _ _ _)) (W0 _ _)
        · simp only [ν, h, if_false, ← Finset.sum_div]
          exact div_self h
    have hWν : ∀ c k, W c.1 (own c.2) * ν c k = μ k * f k c.1 (own c.2) := by
      intro c k
      by_cases h : W c.1 (own c.2) = 0
      · have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (hμ.1 k) (f0 k c.1 (own c.2)))).1 h k
          (Finset.mem_univ k)
        rw [h, zero_mul, this]
      · simp only [ν, h, if_false]; field_simp
    choose q hq1 hq2 using fun c : A × (I × J) => kuhn own (ν c) (hν c) fun k =>
      (fun t s h => p k t.succ (Fin.cons c.1 s) (Fin.cons c.2 h) : PS A I J B T)
    let σ : LS A I J B (T + 1) := Fin.cons (fun s _ => W (s ⟨0, Nat.succ_pos _⟩))
      (fun t s h => q (s ⟨0, Nat.succ_pos _⟩, h ⟨0, Nat.succ_pos _⟩) t
        (fun r => s ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) (fun r => h ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩))
    refine ⟨σ, ?_, fun z => ?_⟩
    · intro t
      refine Fin.cases ?_ (fun t => ?_) t
      · intro s h
        refine ⟨fun b => W0 _ b, ?_⟩
        change ∑ b, ∑ k, μ k * f k _ b = 1
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum]
        have : ∀ k α, ∑ b, f k α b = 1 := fun k α => (pr_isLS (p k) _ _ _).2
        simp only [this, mul_one, hμ.2]
      · intro s h
        exact hq1 _ t _ _
    · obtain ⟨c, z, rfl⟩ : ∃ c z', z = Fin.cons c z' := ⟨z 0, Fin.tail z, (Fin.cons_self_tail z).symm⟩
      have h0 : ac (Fin.cons c z : Fin (T + 1) → A × (I × J)) 0 = Fin.elim0 := by
        funext r; exact r.elim0
      simp only [Fin.prod_univ_succ, Fin.cons_succ, Fin.cons_zero, sg_succ, ac_succ, sg_zero, h0]
      have h1 : ∏ t : Fin T, σ t.succ (Fin.cons c.1 (sg z t)) (Fin.cons c.2 (ac z t)) (own (z t).2) =
          ∏ t : Fin T, q c t (sg z t) (ac z t) (own (z t).2) := rfl
      have h2 : σ 0 (fun _ => c.1) Fin.elim0 (own c.2) = W c.1 (own c.2) := rfl
      rw [h1, h2, hq2 c z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, hWν, mul_assoc]
      rfl

/-- The places at which a player has to act. -/
abbrev Info (A I J : Type) (T : ℕ) := Σ t : Fin T, (Fin (t.val + 1) → A) × (Fin t.val → I × J)

/-- A pure strategy from a choice at every place. -/
def cur {B : Type} {T : ℕ} (d : Info A I J T → B) : PS A I J B T := fun t s h => d ⟨t, (s, h)⟩

/-- The other half of Kuhn's theorem: a behavioural strategy is a mixture of pure ones. -/
lemma mixture {B : Type} [Fintype B] [DecidableEq B] (own : I × J → B) {T : ℕ} [DecidableEq (Info A I J T)]
    {σ : LS A I J B T} (hσ : IsLS σ) :
    ∃ μ : (Info A I J T → B) → ℝ, IsProb μ ∧ ∀ z : Fin T → A × (I × J),
      ∏ t, σ t (sg z t) (ac z t) (own (z t).2) = ∑ d, μ d * ∏ t, pr (cur d) t (sg z t) (ac z t) (own (z t).2) := by
  let si : Info A I J T → B → ℝ := fun i => σ i.1 i.2.1 i.2.2
  have ex : ∀ f : Info A I J T → B → ℝ, ∑ d : Info A I J T → B, ∏ i, f i (d i) = ∏ i, ∑ b, f i b := fun f => by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine ⟨fun d => ∏ i, si i (d i), ⟨fun d => Finset.prod_nonneg fun i _ => (hσ _ _ _).1 _, ?_⟩, fun z => ?_⟩
  · rw [ex]; exact Finset.prod_eq_one fun i _ => (hσ _ _ _).2
  · let it : Fin T → Info A I J T := fun t => ⟨t, (sg z t, ac z t)⟩
    let b : Fin T → B := fun t => own (z t).2
    have spread : ∀ F : Info A I J T → Fin T → ℝ, ∏ t, F (it t) t = ∏ i, ∏ t, if i = it t then F i t else 1 := by
      intro F
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun t _ => by simp
    have e1 : ∀ d : Info A I J T → B, ∏ t, pr (cur d) t (sg z t) (ac z t) (own (z t).2) =
        ∏ i, ∏ t, if i = it t then (if d i = b t then (1 : ℝ) else 0) else 1 :=
      fun d => spread fun i t => if d i = b t then 1 else 0
    simp only [e1, ← Finset.prod_mul_distrib]
    rw [ex fun i b' => si i b' * ∏ t, if i = it t then (if b' = b t then (1 : ℝ) else 0) else 1]
    refine (spread fun i t => si i (b t)).trans (Finset.prod_congr rfl fun i _ => ?_)
    have off : ∀ t, t ≠ i.1 → i ≠ it t := fun t ht h => ht (congrArg Sigma.fst h).symm
    have s1 : ∀ f : Fin T → ℝ, (∏ t, if i = it t then f t else 1) = if i = it i.1 then f i.1 else 1 := fun f =>
      Finset.prod_eq_single i.1 (fun t _ ht => if_neg (off t ht)) fun h => absurd (Finset.mem_univ _) h
    simp only [s1]
    by_cases hi : i = it i.1
    · simp only [if_pos hi, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · simp only [if_neg hi, mul_one]
      exact (hσ _ _ _).2.symm

/-- The strategy in the game with the players exchanged. -/
def sw {B : Type} {T : ℕ} (σ : LS A I J B T) : LS A J I B T := fun t s h => σ t s fun r => (h r).swap

lemma isLS_sw {A B : Type} [Fintype B] {T : ℕ} {σ : LS A I J B T} (h : IsLS σ) : IsLS (sw σ) := fun t s h' => h t s _

lemma EE_sw {T : ℕ} (ρ : A → ℝ) (σ : LS A I J I T) (τ : LS A I J J T) (Φ : (Fin T → A × (I × J)) → ℝ) :
    EE ρ (sw τ) (sw σ) (fun z => Φ fun t => ((z t).1, (z t).2.swap)) = EE ρ σ τ Φ := by
  unfold EE
  rw [← (Equiv.piCongrRight fun _ : Fin T => Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm J I)).sum_comp]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  congr 1
  exact mul_comm _ _

/-- Expected total payoff. -/
noncomputable def pay {T : ℕ} (g : Θ → A → I → J → ℝ) (u : Θ × X × Y → ℝ) (ρ : A → ℝ)
    (σ : X → LS A I J I T) (τ : Y → LS A I J J T) : ℝ :=
  ∑ x, FF g ρ (fun θ y => u (θ, x, y)) (σ x) τ

/-- The game with the players exchanged. -/
def gs (g : Θ → A → I → J → ℝ) : Θ → A → J → I → ℝ := fun θ α j i => - g θ α i j
def us (u : Θ × X × Y → ℝ) : Θ × Y × X → ℝ := fun p => u (p.1, p.2.2, p.2.1)

lemma pay_sw {T : ℕ} (g : Θ → A → I → J → ℝ) (u : Θ × X × Y → ℝ) (ρ : A → ℝ)
    (σ : X → LS A I J I T) (τ : Y → LS A I J J T) :
    pay (gs g) (us u) ρ (fun y => sw (τ y)) (fun x => sw (σ x)) = - pay g u ρ σ τ := by
  have h : ∀ θ x y, EE ρ (sw (τ y)) (sw (σ x)) (tot (gs g) θ) = - EE ρ (σ x) (τ y) (tot g θ) := by
    intro θ x y
    rw [← EE_sw ρ (σ x) (τ y)]
    simp only [EE, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_neg]
    congr 1
    simp only [tot, ← Finset.sum_neg_distrib]
    rfl
  simp only [pay, FF, h, us, mul_neg, Finset.sum_neg_distrib]
  congr 1
  calc _ = ∑ y, ∑ θ, ∑ x, u (θ, x, y) * EE ρ (σ x) (τ y) (tot g θ) := rfl
    _ = ∑ θ, ∑ y, ∑ x, u (θ, x, y) * EE ρ (σ x) (τ y) (tot g θ) := Finset.sum_comm
    _ = ∑ θ, ∑ x, ∑ y, u (θ, x, y) * EE ρ (σ x) (τ y) (tot g θ) := Finset.sum_congr rfl fun θ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- A mixture of pure strategies of Player 1 as a behavioural strategy. -/
lemma pay_mix [DecidableEq I] {T : ℕ} (g : Θ → A → I → J → ℝ) (u : Θ × X × Y → ℝ) (ρ : A → ℝ)
    {D : Type} [Fintype D] {μ : D → ℝ} (hμ : IsProb μ) (p : D → X → PS A I J I T) :
    ∃ σ : X → LS A I J I T, (∀ x, IsLS (σ x)) ∧ ∀ τ : Y → LS A I J J T,
      pay g u ρ σ τ = ∑ k, μ k * pay g u ρ (fun x => pr (p k x)) τ := by
  choose σ h1 h2 using fun x => kuhn (A := A) (I := I) (J := J) Prod.fst μ hμ fun k => p k x
  refine ⟨σ, h1, fun τ => ?_⟩
  have h3 : ∀ x (τ : LS A I J J T) Φ, EE ρ (σ x) τ Φ = ∑ k, μ k * EE ρ (pr (p k x)) τ Φ := by
    intro x τ Φ
    simp only [EE, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Finset.prod_mul_distrib, h2 x z, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [pay, FF, h3, Finset.mul_sum]
  have e1 : ∀ F : X → Θ → Y → D → ℝ, ∑ x, ∑ θ, ∑ y, ∑ k, F x θ y k = ∑ k, ∑ x, ∑ θ, ∑ y, F x θ y k := by
    intro F
    calc _ = ∑ q : X × Θ × Y, ∑ k, F q.1 q.2.1 q.2.2 k := by simp only [Fintype.sum_prod_type]
      _ = _ := by rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]
  rw [e1]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun θ _ =>
    Finset.sum_congr rfl fun y _ => by ring

/-- Player 1 has a pure best reply. -/
lemma pure_reply [Nonempty I] [DecidableEq I] {T : ℕ} (g : Θ → A → I → J → ℝ) (u : Θ × X × Y → ℝ) {ρ : A → ℝ}
    (hρ : IsProb ρ) (τ : Y → LS A I J J T) (hτ : ∀ y, IsLS (τ y)) :
    ∃ p : X → PS A I J I T, ∀ σ : X → LS A I J I T, (∀ x, IsLS (σ x)) →
      pay g u ρ σ τ ≤ pay g u ρ (fun x => pr (p x)) τ := by
  choose p hp using fun x => best_attained g hρ (fun θ y => u (θ, x, y)) τ hτ
  refine ⟨p, fun σ hσ => Finset.sum_le_sum fun x _ => ?_⟩
  rw [hp]
  exact FF_le_best g hρ _ _ _ (hσ x) hτ

/-- **The finite game has a value**, with optimal behavioural strategies. -/
theorem minimax [Nonempty I] [Nonempty J] (T : ℕ) (g : Θ → A → I → J → ℝ) (u : Θ × X × Y → ℝ) {ρ : A → ℝ}
    (hρ : IsProb ρ) : ∃ (V : ℝ) (σ : X → LS A I J I T) (τ : Y → LS A I J J T),
      (∀ x, IsLS (σ x)) ∧ (∀ y, IsLS (τ y)) ∧
      (∀ τ' : Y → LS A I J J T, (∀ y, IsLS (τ' y)) → V ≤ pay g u ρ σ τ') ∧
      ∀ σ' : X → LS A I J I T, (∀ x, IsLS (σ' x)) → pay g u ρ σ' τ ≤ V := by
  classical
  obtain ⟨V, x, y, hx, hy, h1, h2⟩ := saddle fun (p : X → PS A I J I T) (q : Y → PS A I J J T) =>
    pay g u ρ (fun x => pr (p x)) (fun y => pr (q y))
  obtain ⟨σ, s1, s2⟩ := pay_mix (Y := Y) g u ρ hx fun p => p
  obtain ⟨τ, t1, t2⟩ := pay_mix (Y := X) (gs g) (us u) ρ hy
    fun (q : Y → PS A I J J T) => (fun y t s h => q y t s fun r => (h r).swap : Y → PS A J I J T)
  have t3 : ∀ σ' : X → LS A I J I T, pay g u ρ σ' (fun y => sw (τ y)) =
      ∑ q : Y → PS A I J J T, y q * pay g u ρ σ' (fun y => pr (q y)) := by
    intro σ'
    have h := t2 fun x => sw (σ' x)
    have e1 := pay_sw g u ρ σ' (fun y => sw (τ y))
    have e2 : ∀ q : Y → PS A I J J T, pay (gs g) (us u) ρ (fun y => pr (fun t s h => q y t s fun r => (h r).swap))
        (fun x => sw (σ' x)) = - pay g u ρ σ' (fun y => pr (q y)) := fun q => pay_sw g u ρ σ' (fun y => pr (q y))
    simp only [e2, mul_neg, Finset.sum_neg_distrib] at h
    have e3 : (fun y => sw (sw (τ y))) = τ := rfl
    rw [e3] at e1
    linarith
  refine ⟨V, σ, fun y => sw (τ y), s1, fun y t s h => t1 y t s _, fun τ' hτ' => ?_, fun σ' hσ' => ?_⟩
  · obtain ⟨q, hq⟩ := pure_reply (gs g) (us u) hρ (fun x => sw (σ x)) fun x t s h => s1 x t s _
    have h3 := hq (fun y => sw (τ' y)) fun y t s h => hτ' y t s _
    have e1 := pay_sw g u ρ σ τ'
    have e2 := pay_sw g u ρ σ (fun y => sw (pr (q y)))
    have e3 : (fun y => sw (sw (pr (q y)))) = fun y => pr (q y) := rfl
    rw [e3] at e2
    have h4 := h1 fun y t s h => q y t s fun r => (h r).swap
    have h5 := s2 fun y => sw (pr (q y))
    have h6 : V ≤ pay g u ρ σ (fun y => sw (pr (q y))) := by rw [h5]; exact h4
    linarith
  · obtain ⟨p, hp⟩ := pure_reply g u hρ (fun y => sw (τ y)) fun y t s h => t1 y t s _
    refine (hp σ' hσ').trans ?_
    rw [t3]
    exact h2 p

/-! ## The limit value and the rate -/
section rate
open NNReal

/-- The value of a matrix. -/
noncomputable def val {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] [Nonempty Q] (M : P → Q → ℝ) : ℝ :=
  Classical.choose (saddle M)

lemma val_spec {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] [Nonempty Q] (M : P → Q → ℝ) :
    ∃ (x : P → ℝ) (y : Q → ℝ), IsProb x ∧ IsProb y ∧
      (∀ j, val M ≤ ∑ i, x i * M i j) ∧ ∀ i, ∑ j, y j * M i j ≤ val M := Classical.choose_spec (saddle M)

lemma val_abs {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] [Nonempty Q] {M : P → Q → ℝ} {c : ℝ}
    (h : ∀ i j, |M i j| ≤ c) : |val M| ≤ c := by
  obtain ⟨x, y, hx, hy, h1, h2⟩ := val_spec M
  exact abs_le.2 ⟨(le_avg hy fun j => (abs_le.1 (h (Classical.arbitrary P) j)).1).trans (h2 _),
    (h1 (Classical.arbitrary Q)).trans (avg_le hx fun i => (abs_le.1 (h i _)).2)⟩

/-- A row that is good against every column is good against every division of the mass `N` over the columns. -/
lemma row {x : I → ℝ} {N V : ℝ} {n : J → ℝ} (hN : 0 ≤ N) (hn : ∀ j, 0 ≤ n j) (hs : ∑ j, n j = N) {M : I → J → ℝ}
    [Nonempty J] (hM : ∀ i j, |M i j| ≤ N) (h : ∀ j, V ≤ ∑ i, x i * M i j) :
    V ≤ ∑ j, n j * ∑ i, x i * (M i j / N) := by
  rcases hN.eq_or_lt with h0 | h0
  · have hz : ∀ i j, M i j = 0 := fun i j => abs_eq_zero.1 (le_antisymm (h0 ▸ hM i j) (abs_nonneg _))
    have := h (Classical.arbitrary J)
    simpa [hz] using this
  · have hp : IsProb fun j => n j / N :=
      ⟨fun j => div_nonneg (hn j) hN, by rw [← Finset.sum_div, hs, div_self h0.ne']⟩
    refine (le_avg hp h).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- What Player 1 secures against a known strategy, for a solution `w`. -/
lemma secure [Nonempty I] {g : Θ → A → I → J → ℝ} (hg : ∀ θ α i j, |g θ α i j| ≤ 1) {u : Θ × X × Y → ℝ}
    (hu : ∀ p, 0 ≤ u p) (hN : NN u 1 1 = 1) {ρ : A → ℝ} (hρ : IsProb ρ) {w U : (X → ℝ≥0) → (Y → ℝ≥0) → ℝ}
    {T : ℕ} {c : ℝ} (hc : 0 < c) (hcK : c ^ 2 * (T + 1 : ℕ) = Fintype.card (A × I × J))
    (w0 : ∀ a, w a 0 ≤ 0) (wsub : ∀ a b b', w a (b + b') ≤ w a b + w a b')
    (wspl : ∀ a b, ∀ ε > 0, ∃ l : List (X → ℝ≥0), l.sum = a ∧ w a b ≤ (l.map fun x => min (w x b) (U x b)).sum + ε)
    (HU : ∀ a b, ∃ x : A → I → ℝ, (∀ α, IsProb (x α)) ∧ ∀ n : A → J → ℝ, (∀ α j, 0 ≤ n α j) →
      (∀ α, ∑ j, n α j = NN u a b) →
      U a b ≤ ∑ α, ρ α * ∑ j, n α j * ∑ i, x α i * (mm g u (α, i, j) a b / NN u a b))
    (τ : Y → LS A I J J (T + 1)) (hτ : ∀ y, IsLS (τ y)) :
    ∃ σ : X → LS A I J I (T + 1), (∀ x, IsLS (σ x)) ∧ ((T + 1 : ℕ) : ℝ) * (w 1 1 - c) ≤ pay g u ρ σ τ := by
  classical
  choose p hp using fun x => best_attained g hρ (fun θ y => u (θ, x, y)) τ hτ
  refine ⟨fun x => pr (p x), fun x => pr_isLS _, ?_⟩
  have h1 := defence hg hu hρ hc w0 wsub wspl HU (T + 1) 1 τ hτ 1
  have h2 : BB g u ρ (T + 1) 1 τ 1 = pay g u ρ (fun x => pr (p x)) τ := by
    have e : ∀ x, wt u 1 x = fun θ y => u (θ, x, y) := fun x => by funext θ y; simp [wt]
    simp only [BB, pay, hp, e, Pi.one_apply, NNReal.coe_one, one_mul]
  rw [h2] at h1
  refine le_trans ?_ h1
  have h3 : 0 ≤ Psi g u 1 1 := Finset.sum_nonneg fun z _ => div_nonneg (sq_nonneg _) (by rw [hN]; exact zero_le_one)
  have h4 : 0 ≤ 1 / (2 * c) * Psi g u 1 1 := mul_nonneg (by positivity) h3
  have h5 : 1 / (2 * c) * (Fintype.card (A × I × J) : ℝ) = c / 2 * (T + 1 : ℕ) := by
    rw [← hcK]; field_simp
  simp only [Phi, hN, mul_one, mul_sub, h5]
  linarith

lemma NN_us (u : Θ × X × Y → ℝ) (a : X → ℝ≥0) (b : Y → ℝ≥0) : NN (us u) b a = NN u a b := by
  simp only [NN, bil_apply, us]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma mm_us (g : Θ → A → I → J → ℝ) (u : Θ × X × Y → ℝ) (a : X → ℝ≥0) (b : Y → ℝ≥0) (α : A) (i : I) (j : J) :
    mm (gs g) (us u) (α, j, i) b a = - mm g u (α, i, j) a b := by
  simp only [mm, bil_apply, us, gs, mul_neg, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- One number is within the rate of the value of every finite game. -/
theorem exists_limit [Nonempty I] [Nonempty J] {g : Θ → A → I → J → ℝ} {u : Θ × X × Y → ℝ} {ρ : A → ℝ}
    (hg : ∀ θ α i j, |g θ α i j| ≤ 1) (hu : IsProb u) (hρ : IsProb ρ) :
    ∃ v : ℝ, ∀ (T : ℕ) (c : ℝ), 0 < c → c ^ 2 * (T + 1 : ℕ) = Fintype.card (A × I × J) →
      (∀ τ : Y → LS A I J J (T + 1), (∀ y, IsLS (τ y)) →
        ∃ σ : X → LS A I J I (T + 1), (∀ x, IsLS (σ x)) ∧ ((T + 1 : ℕ) : ℝ) * (v - c) ≤ pay g u ρ σ τ) ∧
      ∀ σ : X → LS A I J I (T + 1), (∀ x, IsLS (σ x)) →
        ∃ τ : Y → LS A I J J (T + 1), (∀ y, IsLS (τ y)) ∧ pay g u ρ σ τ ≤ ((T + 1 : ℕ) : ℝ) * (v + c) := by
  have hN1 : NN u 1 1 = 1 := by
    have := hu.2
    simp only [Fintype.sum_prod_type] at this
    simp only [NN, bil_apply, Pi.one_apply, NNReal.coe_one, one_mul]
    rw [← this, Finset.sum_comm (s := (Finset.univ : Finset Θ))]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  let U : (X → ℝ≥0) → (Y → ℝ≥0) → ℝ := fun a b => ∑ α, ρ α * val fun i j => mm g u (α, i, j) a b
  have hU : ∀ a b, |U a b| ≤ NN u a b := by
    intro a b
    have h := fun α => abs_le.1 (val_abs (M := fun i j => mm g u (α, i, j) a b) fun i j => mm_abs hg hu.1 _ a b)
    exact abs_le.2 ⟨le_avg hρ fun α => (h α).1, avg_le hρ fun α => (h α).2⟩
  obtain ⟨w, w1, w2, w3, w4, w5⟩ := exists_mz (NN u) (NN_nonneg hu.1) U hU
  have hus : ∀ p, 0 ≤ us u p := fun p => hu.1 _
  have hgs : ∀ θ α j i, |gs g θ α j i| ≤ 1 := fun θ α j i => by simpa [gs] using hg θ α i j
  refine ⟨w 1 1, fun T c hc hK => ⟨fun τ hτ => ?_, fun σ hσ => ?_⟩⟩
  · refine secure hg hu.1 hN1 hρ hc hK (fun a => ?_) w3 w4 (fun a b => ?_) τ hτ
    · simpa using (abs_le.1 (w1 a 0)).2
    · choose x y hx hy h1 h2 using fun α => val_spec fun i j => mm g u (α, i, j) a b
      refine ⟨x, hx, fun n hn hs => Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ?_ (hρ.1 α)⟩
      exact row (NN_nonneg hu.1 a b) (hn α) (hs α) (fun i j => mm_abs hg hu.1 _ a b) (h1 α)
  · have hK' : c ^ 2 * (T + 1 : ℕ) = Fintype.card (A × J × I) := by
      rw [hK]; simp only [Fintype.card_prod]; push_cast; ring
    have a1 : ∀ b, - w 0 b ≤ 0 := fun b => by
      have := (abs_le.1 (w1 0 b)).1
      simp only [map_zero, AddMonoidHom.zero_apply, neg_zero] at this
      exact neg_nonpos.2 this
    have a2 : ∀ b a a', - w (a + a') b ≤ - w a b + - w a' b := fun b a a' => by linarith [w2 a a' b]
    have a3 : ∀ b a, ∀ ε > 0, ∃ l : List (Y → ℝ≥0), l.sum = b ∧
        - w a b ≤ (l.map fun y => min (- w a y) (- U a y)).sum + ε := fun b a ε hε => by
      obtain ⟨l, hl, h⟩ := w5 a b ε hε
      refine ⟨l, hl, ?_⟩
      have : (l.map fun x => min (- w a x) (- U a x)).sum = - (l.map fun y => max (w a y) (U a y)).sum := by
        clear h hl
        induction l with
        | nil => simp
        | cons y l ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, min_neg_neg]; ring
      rw [this]; linarith
    have a4 : ∀ b a, ∃ x : A → J → ℝ, (∀ α, IsProb (x α)) ∧ ∀ n : A → I → ℝ, (∀ α i, 0 ≤ n α i) →
        (∀ α, ∑ i, n α i = NN (us u) b a) →
        - U a b ≤ ∑ α, ρ α * ∑ i, n α i * ∑ j, x α j * (mm (gs g) (us u) (α, j, i) b a / NN (us u) b a) := by
      intro b a
      choose x y hx hy h1 h2 using fun α => val_spec fun i j => mm g u (α, i, j) a b
      refine ⟨y, hy, fun n hn hs => ?_⟩
      simp only [U, ← Finset.sum_neg_distrib, ← mul_neg]
      refine Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ?_ (hρ.1 α)
      refine row (NN_nonneg hus b a) (hn α) (hs α) (M := fun j i => mm (gs g) (us u) (α, j, i) b a)
        (fun j i => mm_abs hgs hus _ b a) fun i => ?_
      simp only [mm_us, mul_neg, Finset.sum_neg_distrib]
      exact neg_le_neg (h2 α i)
    obtain ⟨τ, t1, t2⟩ := secure (w := fun b a => - w a b) (U := fun b a => - U a b) hgs hus
      ((NN_us u 1 1).trans hN1) hρ hc hK' a1 a2 a3 a4 (fun x => sw (σ x)) (fun x t s h => hσ x t s _)
    refine ⟨fun y => sw (τ y), fun y t s h => t1 y t s _, ?_⟩
    have := pay_sw g u ρ σ (fun y => sw (τ y))
    have e : (fun y => sw (sw (τ y))) = τ := rfl
    rw [e] at this
    rw [this] at t2
    linarith

/-- A strategy, type by type. -/
def loc {Z B : Type} {T : ℕ} (σ : Strat Z A I J B T) : Z → LS A I J B T := fun x t s h => σ t x s h

lemma expectedPayoff_eq {T : ℕ} (g : Θ → A → I → J → ℝ) (u : Θ × X × Y → ℝ) (ρ : A → ℝ)
    (σ : Strat X A I J I (T + 1)) (τ : Strat Y A I J J (T + 1)) :
    expectedPayoff g u ρ σ τ = pay g u ρ (loc σ) (loc τ) / (T + 1 : ℕ) := by
  let e : (Fin (T + 1) → A × (I × J)) ≃ (Fin (T + 1) → A) × (Fin (T + 1) → I) × (Fin (T + 1) → J) :=
    ⟨fun z => (fun t => (z t).1, fun t => (z t).2.1, fun t => (z t).2.2),
      fun p t => (p.1 t, p.2.1 t, p.2.2 t), fun _ => rfl, fun _ => rfl⟩
  have h : ∀ θ x y, ∑ s : Fin (T + 1) → A, ∑ is : Fin (T + 1) → I, ∑ js : Fin (T + 1) → J,
      playProb u ρ σ τ θ x y s is js * ((∑ t, g θ (s t) (is t) (js t)) / ((T + 1 : ℕ) : ℝ)) =
      u (θ, x, y) * EE ρ (loc σ x) (loc τ y) (tot g θ) / (T + 1 : ℕ) := by
    intro θ x y
    simp only [← Fintype.sum_prod_type']
    rw [EE, Finset.mul_sum, Finset.sum_div, ← e.sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact (show ∀ a b c d : ℝ, a * b * (c / d) = a * (b * c) / d from fun a b c d => by ring) _ _ _ _
  simp only [expectedPayoff, h]
  simp only [pay, FF, Finset.sum_div]
  exact Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun θ x => ∑ y, u (θ, x, y) * EE ρ (loc σ x) (loc τ y) (tot g θ) / ((T + 1 : ℕ) : ℝ))

/-- The lower and the upper value are the value of the finite game, and both players have optimal strategies. -/
theorem value_saddle [Nonempty I] [Nonempty J] (g : Θ → A → I → J → ℝ) (u : Θ × X × Y → ℝ) {ρ : A → ℝ}
    (hρ : IsProb ρ) (T : ℕ) : ∃ (V : ℝ) (σ : X → LS A I J I (T + 1)) (τ : Y → LS A I J J (T + 1)),
      (∀ x, IsLS (σ x)) ∧ (∀ y, IsLS (τ y)) ∧
      (∀ τ' : Y → LS A I J J (T + 1), (∀ y, IsLS (τ' y)) → V ≤ pay g u ρ σ τ') ∧
      (∀ σ' : X → LS A I J I (T + 1), (∀ x, IsLS (σ' x)) → pay g u ρ σ' τ ≤ V) ∧
      lowerValue g u ρ T = V / (T + 1 : ℕ) ∧ upperValue g u ρ T = V / (T + 1 : ℕ) := by
  classical
  obtain ⟨V, σ, τ, hσ, hτ, h1, h2⟩ := minimax (T + 1) g u hρ
  have n0 : (0 : ℝ) < (T + 1 : ℕ) := by positivity
  have hV : pay g u ρ σ τ = V := le_antisymm (h2 σ hσ) (h1 τ hτ)
  let σ₀ : Strat X A I J I (T + 1) := fun t x s h => σ x t s h
  let τ₀ : Strat Y A I J J (T + 1) := fun t y s h => τ y t s h
  have hσ₀ : IsStrat σ₀ := fun t x s h => hσ x t s h
  have hτ₀ : IsStrat τ₀ := fun t y s h => hτ y t s h
  refine ⟨V, σ, τ, hσ, hτ, h1, h2, ?_, ?_⟩
  · have e1 : V / (T + 1 : ℕ) = sInf {c : ℝ | ∃ τ : Strat Y A I J J (T + 1), IsStrat τ ∧ c = expectedPayoff g u ρ σ₀ τ} := by
      refine (IsLeast.csInf_eq (s := {c : ℝ | ∃ τ : Strat Y A I J J (T + 1), IsStrat τ ∧ c = expectedPayoff g u ρ σ₀ τ})
        ⟨⟨τ₀, hτ₀, ?_⟩, ?_⟩).symm
      · rw [expectedPayoff_eq]; exact congrArg (· / _) hV.symm
      · rintro c ⟨τ', h', rfl⟩
        rw [expectedPayoff_eq]
        exact div_le_div_of_nonneg_right (h1 (loc τ') fun y t s h => h' t y s h) n0.le
    refine IsGreatest.csSup_eq ⟨⟨σ₀, hσ₀, e1⟩, ?_⟩
    rintro a ⟨σ', h', rfl⟩
    obtain ⟨q, hq⟩ := pure_reply (gs g) (us u) hρ (fun x => sw (loc σ' x)) fun x t s h => h' t x s _
    refine (csInf_le (s := {c : ℝ | ∃ τ : Strat Y A I J J (T + 1), IsStrat τ ∧ c = expectedPayoff g u ρ σ' τ})
      ⟨- pay (gs g) (us u) ρ (fun y => pr (q y)) (fun x => sw (loc σ' x)) / (T + 1 : ℕ), ?_⟩
      ⟨τ₀, hτ₀, rfl⟩).trans ?_
    · rintro c ⟨τ', h'', rfl⟩
      rw [expectedPayoff_eq]
      refine div_le_div_of_nonneg_right ?_ n0.le
      have := hq (fun y => sw (loc τ' y)) fun y t s h => h'' t y s _
      rw [pay_sw] at this
      linarith
    · rw [expectedPayoff_eq]
      exact div_le_div_of_nonneg_right (h2 (loc σ') fun x t s h => h' t x s h) n0.le
  · have e1 : V / (T + 1 : ℕ) = sSup {c : ℝ | ∃ σ : Strat X A I J I (T + 1), IsStrat σ ∧ c = expectedPayoff g u ρ σ τ₀} := by
      refine (IsGreatest.csSup_eq (s := {c : ℝ | ∃ σ : Strat X A I J I (T + 1), IsStrat σ ∧ c = expectedPayoff g u ρ σ τ₀})
        ⟨⟨σ₀, hσ₀, ?_⟩, ?_⟩).symm
      · rw [expectedPayoff_eq]; exact congrArg (· / _) hV.symm
      · rintro c ⟨σ', h', rfl⟩
        rw [expectedPayoff_eq]
        exact div_le_div_of_nonneg_right (h2 (loc σ') fun x t s h => h' t x s h) n0.le
    refine IsLeast.csInf_eq ⟨⟨τ₀, hτ₀, e1⟩, ?_⟩
    rintro a ⟨τ', h', rfl⟩
    obtain ⟨p, hp⟩ := pure_reply g u hρ (loc τ') fun y t s h => h' t y s h
    refine le_trans ?_ (le_csSup (s := {c : ℝ | ∃ σ : Strat X A I J I (T + 1), IsStrat σ ∧ c = expectedPayoff g u ρ σ τ'})
      ⟨pay g u ρ (fun x => pr (p x)) (loc τ') / (T + 1 : ℕ), ?_⟩ ⟨σ₀, hσ₀, rfl⟩)
    · rw [expectedPayoff_eq]
      exact div_le_div_of_nonneg_right (h1 (loc τ') fun y t s h => h' t y s h) n0.le
    · rintro c ⟨σ', h'', rfl⟩
      rw [expectedPayoff_eq]
      exact div_le_div_of_nonneg_right (hp (loc σ') fun x t s h => h'' t x s h) n0.le

/-- Against a given strategy of Player 1 the payoffs are bounded below. -/
lemma pay_bdd [Nonempty J] {T : ℕ} (g : Θ → A → I → J → ℝ) (u : Θ × X × Y → ℝ) {ρ : A → ℝ} (hρ : IsProb ρ)
    (σ : X → LS A I J I T) (hσ : ∀ x, IsLS (σ x)) :
    ∃ m : ℝ, ∀ τ : Y → LS A I J J T, (∀ y, IsLS (τ y)) → m ≤ pay g u ρ σ τ := by
  classical
  obtain ⟨q, hq⟩ := pure_reply (gs g) (us u) hρ (fun x => sw (σ x)) fun x t s h => hσ x t s _
  refine ⟨- pay (gs g) (us u) ρ (fun y => pr (q y)) (fun x => sw (σ x)), fun τ hτ => ?_⟩
  have := hq (fun y => sw (τ y)) fun y t s h => hτ y t s _
  rw [pay_sw] at this
  linarith

/-- **Main theorem.**  For payoffs in `[-1, 1]` the game with `T + 1` stages has a value, and the values converge.
The distance to the limit is at most `√(|A| |I| |J| / (T + 1))`, whatever the sets of types and of
payoff states and whatever the joint law `u`. -/
theorem value_rate [Nonempty I] [Nonempty J] (g : Θ → A → I → J → ℝ) (u : Θ × X × Y → ℝ) (ρ : A → ℝ)
    (hg : ∀ θ α i j, g θ α i j ∈ Set.Icc (-1 : ℝ) 1) (hu : IsProb u) (hρ : IsProb ρ) :
    (∀ T, lowerValue g u ρ T = upperValue g u ρ T) ∧
    ∃ v : ℝ, Filter.Tendsto (fun T => lowerValue g u ρ T) Filter.atTop (nhds v) ∧
      ∀ T : ℕ, |lowerValue g u ρ T - v| ≤
        √((Fintype.card A * Fintype.card I * Fintype.card J : ℝ) / ((T + 1 : ℕ) : ℝ)) := by
  have hg' : ∀ θ α i j, |g θ α i j| ≤ 1 := fun θ α i j => abs_le.2 (hg θ α i j)
  have key := value_saddle g u hρ
  have hA : Nonempty A := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using hρ.2
  obtain ⟨v, hv⟩ := exists_limit hg' hu hρ
  have rate : ∀ T : ℕ, |lowerValue g u ρ T - v| ≤
      √((Fintype.card A * Fintype.card I * Fintype.card J : ℝ) / ((T + 1 : ℕ) : ℝ)) := by
    intro T
    obtain ⟨V, σ, τ, hσ, hτ, h1, h2, e, -⟩ := key T
    have n0 : (0 : ℝ) < (T + 1 : ℕ) := by positivity
    have K0 : (0 : ℝ) < Fintype.card A * Fintype.card I * Fintype.card J := by
      have := Fintype.card_pos (α := A); have := Fintype.card_pos (α := I); have := Fintype.card_pos (α := J)
      positivity
    set c := √((Fintype.card A * Fintype.card I * Fintype.card J : ℝ) / ((T + 1 : ℕ) : ℝ)) with hc
    have c0 : 0 < c := Real.sqrt_pos.2 (div_pos K0 n0)
    have cK : c ^ 2 * (T + 1 : ℕ) = Fintype.card (A × I × J) := by
      rw [hc, Real.sq_sqrt (div_pos K0 n0).le, div_mul_cancel₀ _ n0.ne']
      simp only [Fintype.card_prod]; push_cast; ring
    obtain ⟨a1, a2⟩ := hv T c c0 cK
    obtain ⟨σ', s1, s2⟩ := a1 τ hτ
    obtain ⟨τ', t1, t2⟩ := a2 σ hσ
    have b1 : v - c ≤ V / (T + 1 : ℕ) := by
      rw [le_div_iff₀ n0, mul_comm]; exact s2.trans (h2 σ' s1)
    have b2 : V / (T + 1 : ℕ) ≤ v + c := by
      rw [div_le_iff₀ n0, mul_comm]; exact (h1 τ' t1).trans t2
    rw [e, abs_le]
    constructor <;> linarith
  refine ⟨fun T => ?_, v, ?_, rate⟩
  · obtain ⟨V, -, -, -, -, -, -, e1, e2⟩ := key T
    rw [e1, e2]
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun T : ℕ => √((Fintype.card A * Fintype.card I * Fintype.card J : ℝ) / ((T + 1 : ℕ) : ℝ)))
      (fun _ => dist_nonneg) (fun T => by rw [Real.dist_eq]; exact rate T) ?_
    have h1 : Filter.Tendsto (fun T : ℕ => (Fintype.card A * Fintype.card I * Fintype.card J : ℝ) / ((T + 1 : ℕ) : ℝ))
        Filter.atTop (nhds 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).comp (Filter.tendsto_add_atTop_nat 1)
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h2
    exact h2

end rate

end Permanent

end CorrelatedChainGames
