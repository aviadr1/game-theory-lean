import research.CorrelatedChainGames.Permanent

/-! # Correlated Markov chain games in which one player's state is a noisy delayed copy of the other's

The question of arXiv:1210.7221 for chains `P (x, y) (x', y') = K₁ y x' * K₂ y y'`: given the past, the next
states of the two players are independent, and both laws depend on Player 2's present state only.  `K₁` is
arbitrary and every entry of `K₂` is at least `δ > 0`.  The payoff table may be any function of the two
states, so it goes on moving for ever.

The values converge, to a number that does not depend on the initial law, with error at most
`8 / (δ (T + 1))` for `T + 1` stages (`value_rate`).  `value_rate'` is the same with the players exchanged.

This is a special case.  The question stays open for correlated chains in general.

We have not found this case in the literature, except that when Player 1's next state is an exact copy of
Player 2's present state (`K₁` deterministic and injective) Theorem 2.3 of Gensbittel, Oliu-Barton and Venel
(arXiv:1301.1935) appears to cover it. -/

open Finset
namespace CorrelatedChainGames
open Filter Permanent
namespace Delayed

/-! ## The total payoff, stage by stage -/
section total
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

/-- Expected total payoff over `T` stages when the pair of states starts at `z`. -/
noncomputable def R (P : X × Y → X × Y → ℝ) (G : X × Y → I → J → ℝ) : (T : ℕ) → LS X I J I T → LS Y I J J T → X × Y → ℝ
  | 0, _, _, _ => 0
  | T + 1, σ, τ, z => ∑ i, fst σ z.1 i * ∑ j, fst τ z.2 j *
      (G z i j + ∑ z', P z z' * R P G T (sh σ (z.1, (i, j))) (sh τ (z.2, (i, j))) z')

/-- The probability that a strategy gives to its own actions along a play. -/
def re {B : Type} (own : I × J → B) {A : Type} {T : ℕ} (σ : LS A I J B T) (z : Fin T → A × (I × J)) : ℝ :=
  ∏ t, σ t (sg z t) (ac z t) (own (z t).2)

/-- The same total with the two strategies replaced by weights on plays, with `c` paid in advance. -/
noncomputable def Z (P : X × Y → X × Y → ℝ) (G : X × Y → I → J → ℝ) : (T : ℕ) → ((Fin T → X × (I × J)) → ℝ) →
    ((Fin T → Y × (I × J)) → ℝ) → X × Y → ℝ → ℝ
  | 0, F, H, _, c => F Fin.elim0 * H Fin.elim0 * c
  | T + 1, F, H, z, c => ∑ i, ∑ j, ∑ z', P z z' *
      Z P G T (fun w => F (Fin.cons (z.1, (i, j)) w)) (fun w => H (Fin.cons (z.2, (i, j)) w)) z' (c + G z i j)

variable {P : X × Y → X × Y → ℝ} {G : X × Y → I → J → ℝ}

lemma re_succ {B : Type} (own : I × J → B) {A : Type} [Fintype A] {T : ℕ} (σ : LS A I J B (T + 1)) (a : A × (I × J)) (z : Fin T → A × (I × J)) :
    re own σ (Fin.cons a z) = fst σ a.1 (own a.2) * re own (sh σ a) z := by
  have h0 : ac (Fin.cons a z : Fin (T + 1) → A × (I × J)) 0 = Fin.elim0 := by funext r; exact r.elim0
  rw [re, Fin.prod_univ_succ]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun t _ => ?_)
  · rw [sg_zero, h0]; rfl
  · rw [sg_succ, ac_succ]; rfl

lemma Z_sum1 {D : Type} [Fintype D] (μ : D → ℝ) : ∀ {T : ℕ} (F : D → (Fin T → X × (I × J)) → ℝ) (H : (Fin T → Y × (I × J)) → ℝ)
    (z : X × Y) (c : ℝ), Z P G T (fun w => ∑ k, μ k * F k w) H z c = ∑ k, μ k * Z P G T (F k) H z c
  | 0, F, H, z, c => by
    simp only [Z, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
  | T + 1, F, H, z, c => by
    simp only [Z]
    simp only [Z_sum1 μ, Finset.mul_sum]
    have e1 : ∀ f : I → J → X × Y → D → ℝ, ∑ i, ∑ j, ∑ z, ∑ k, f i j z k = ∑ k, ∑ i, ∑ j, ∑ z, f i j z k := by
      intro f
      calc _ = ∑ q : I × J × (X × Y), ∑ k, f q.1 q.2.1 q.2.2 k := by simp only [Fintype.sum_prod_type]
        _ = _ := by rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]
    rw [e1]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun z' _ => by ring

/-- Along strategies the weights give the total payoff. -/
lemma Z_eq (hP : ∀ z, IsProb (P z)) : ∀ {T : ℕ} (σ : LS X I J I T) (τ : LS Y I J J T), IsLS σ → IsLS τ → ∀ (a b : ℝ) (z : X × Y) (c : ℝ),
    Z P G T (fun w => a * re Prod.fst σ w) (fun w => b * re Prod.snd τ w) z c = a * b * (R P G T σ τ z + c)
  | 0, σ, τ, _, _, a, b, z, c => by simp [Z, R, re]
  | T + 1, σ, τ, hσ, hτ, a, b, z, c => by
    have h1 : ∑ i, fst σ z.1 i = 1 := (hσ _ _ _).2
    have h2 : ∑ j, fst τ z.2 j = 1 := (hτ _ _ _).2
    simp only [Z, R, re_succ]
    have e : ∀ i j z', Z P G T (fun w => a * (fst σ z.1 i * re Prod.fst (sh σ (z.1, (i, j))) w))
        (fun w => b * (fst τ z.2 j * re Prod.snd (sh τ (z.2, (i, j))) w)) z' (c + G z i j) =
        a * b * (fst σ z.1 i * (fst τ z.2 j * (R P G T (sh σ (z.1, (i, j))) (sh τ (z.2, (i, j))) z' + (c + G z i j)))) := by
      intro i j z'
      simp only [← mul_assoc]
      rw [Z_eq hP _ _ (hσ.sh _) (hτ.sh _)]
      ring
    simp only [e]
    have e2 : ∀ i j, ∑ z', P z z' * (a * b * (fst σ z.1 i * (fst τ z.2 j * (R P G T (sh σ (z.1, (i, j))) (sh τ (z.2, (i, j))) z' + (c + G z i j))))) =
        a * b * (fst σ z.1 i * (fst τ z.2 j * (G z i j + ∑ z', P z z' * R P G T (sh σ (z.1, (i, j))) (sh τ (z.2, (i, j))) z') + fst τ z.2 j * c)) := by
      intro i j
      have h3 := (hP z).2
      calc _ = a * b * (fst σ z.1 i * (fst τ z.2 j * (∑ z', P z z' * R P G T (sh σ (z.1, (i, j))) (sh τ (z.2, (i, j))) z' + (∑ z', P z z') * (c + G z i j)))) := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z' _ => by ring
        _ = _ := by rw [h3]; ring
    simp only [e2]
    have e3 : ∀ (i : I) (K : J → ℝ), ∑ j, a * b * (fst σ z.1 i * (fst τ z.2 j * K j + fst τ z.2 j * c)) =
        a * b * (fst σ z.1 i * ∑ j, fst τ z.2 j * K j + fst σ z.1 i * c) := by
      intro i K
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, h2, one_mul, mul_add]
    simp only [e3]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul]

lemma R_eq_Z (hP : ∀ z, IsProb (P z)) {T : ℕ} {σ : LS X I J I T} {τ : LS Y I J J T} (hσ : IsLS σ) (hτ : IsLS τ) (z : X × Y) :
    R P G T σ τ z = Z P G T (re Prod.fst σ) (re Prod.snd τ) z 0 := by
  have := Z_eq (G := G) hP σ τ hσ hτ 1 1 z 0
  simpa using this.symm

/-- The total is linear in the weights of Player 1. -/
lemma R_mix1 (hP : ∀ z, IsProb (P z)) {T : ℕ} {D : Type} [Fintype D] {μ : D → ℝ} {σ : LS X I J I T} {q : D → LS X I J I T} (hσ : IsLS σ)
    (hq : ∀ k, IsLS (q k)) (h : ∀ w, re Prod.fst σ w = ∑ k, μ k * re Prod.fst (q k) w) {τ : LS Y I J J T} (hτ : IsLS τ) (z : X × Y) :
    R P G T σ τ z = ∑ k, μ k * R P G T (q k) τ z := by
  rw [R_eq_Z hP hσ hτ, show re Prod.fst σ = fun w => ∑ k, μ k * re Prod.fst (q k) w from funext h, Z_sum1]
  exact Finset.sum_congr rfl fun k _ => by rw [R_eq_Z hP (hq k) hτ]

/-- The chain and the payoffs with the players exchanged. -/
def Ps (P : X × Y → X × Y → ℝ) : Y × X → Y × X → ℝ := fun z z' => P z.swap z'.swap
def Gs (G : X × Y → I → J → ℝ) : Y × X → J → I → ℝ := fun z j i => - G z.swap i j

lemma Ps_prob (hP : ∀ z, IsProb (P z)) (z : Y × X) : IsProb (Ps P z) :=
  ⟨fun _ => (hP _).1 _, ((Equiv.prodComm Y X).sum_comp (P z.swap)).trans (hP _).2⟩

lemma R_sw : ∀ {T : ℕ} (σ : LS X I J I T) (τ : LS Y I J J T) (z : X × Y),
    R (Ps P) (Gs G) T (sw τ) (sw σ) z.swap = - R P G T σ τ z
  | 0, _, _, _ => by simp [R]
  | T + 1, σ, τ, z => by
    have h1 : ∀ i j, sh (sw σ) (z.1, (j, i)) = sw (sh σ (z.1, (i, j))) := by
      intro i j; funext t s h
      simp only [sh, sw]; congr 1
      funext r; refine Fin.cases rfl (fun r => rfl) r
    have h2 : ∀ i j, sh (sw τ) (z.2, (j, i)) = sw (sh τ (z.2, (i, j))) := by
      intro i j; funext t s h
      simp only [sh, sw]; congr 1
      funext r; refine Fin.cases rfl (fun r => rfl) r
    have f1 : fst (sw σ) z.1 = fst σ z.1 := by
      unfold fst sw; congr 1; funext r; exact r.elim0
    have f2 : fst (sw τ) z.2 = fst τ z.2 := by
      unfold fst sw; congr 1; funext r; exact r.elim0
    have h3 : ∀ i j, ∑ z', Ps P z.swap z' * R (Ps P) (Gs G) T (sw (sh τ (z.2, (i, j)))) (sw (sh σ (z.1, (i, j)))) z' =
        - ∑ z', P z z' * R P G T (sh σ (z.1, (i, j))) (sh τ (z.2, (i, j))) z' := by
      intro i j
      rw [← (Equiv.prodComm X Y).sum_comp, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z' _ => ?_
      rw [← mul_neg, ← R_sw]; rfl
    simp only [R, Prod.fst_swap, Prod.snd_swap, h1, h2, h3, f1, f2, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Gs, Prod.swap_swap, Finset.sum_neg_distrib]
    ring

lemma R_mix2 (hP : ∀ z, IsProb (P z)) {T : ℕ} {D : Type} [Fintype D] {μ : D → ℝ} {τ : LS Y I J J T} {q : D → LS Y I J J T} (hτ : IsLS τ)
    (hq : ∀ k, IsLS (q k)) (h : ∀ w, re Prod.fst (sw τ) w = ∑ k, μ k * re Prod.fst (sw (q k)) w) {σ : LS X I J I T} (hσ : IsLS σ) (z : X × Y) :
    R P G T σ τ z = ∑ k, μ k * R P G T σ (q k) z := by
  have := R_mix1 (G := Gs G) (Ps_prob hP) (isLS_sw hτ) (fun k => isLS_sw (hq k)) h (isLS_sw hσ) z.swap
  simp only [R_sw, mul_neg, Finset.sum_neg_distrib] at this
  linarith

/-- The total over `T + 1` stages as a sum over the paths of the chain and the plays. -/
lemma Z_path (hP : ∀ z, IsProb (P z)) : ∀ {T : ℕ} (F : (Fin (T + 1) → X × (I × J)) → ℝ) (H : (Fin (T + 1) → Y × (I × J)) → ℝ) (z : X × Y) (c : ℝ),
    Z P G (T + 1) F H z c = ∑ w : Fin T → X × Y, ∑ a : Fin (T + 1) → I × J,
      (∏ t : Fin T, P ((Fin.cons z w : Fin (T + 1) → X × Y) t.castSucc) (w t)) *
        (F (fun t => (((Fin.cons z w : Fin (T + 1) → X × Y) t).1, a t)) * H (fun t => (((Fin.cons z w : Fin (T + 1) → X × Y) t).2, a t)) *
          (c + ∑ t, G ((Fin.cons z w : Fin (T + 1) → X × Y) t) (a t).1 (a t).2))
  | 0, F, H, z, c => by
    rw [Fintype.sum_unique, Permanent.sum_cons, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine Eq.trans ?_ (Fintype.sum_unique _).symm
    simp only [Z]
    rw [← Finset.sum_mul, (hP z).2, one_mul]
    have e1 : ∀ {C : Type} (f g : Fin 1 → C), f 0 = g 0 → f = g := fun f g h => by
      funext t; rw [Subsingleton.elim t 0]; exact h
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    congr 1
    · congr 1
      · exact congrArg F (e1 _ _ rfl)
      · exact congrArg H (e1 _ _ rfl)
    · rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
  | T + 1, F, H, z, c => by
    rw [Z, Permanent.sum_cons]
    simp only [Z_path hP]
    have e1 : ∀ f : I → J → X × Y → ℝ, ∑ i, ∑ j, ∑ z, f i j z = ∑ z, ∑ q : I × J, f q.1 q.2 z := by
      intro f
      rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]
      calc _ = ∑ q : J × I × (X × Y), f q.2.1 q.1 q.2.2 := by simp only [Fintype.sum_prod_type]
        _ = ∑ q : (X × Y) × I × J, f q.2.1 q.2.2 q.1 :=
          Fintype.sum_equiv ⟨fun q => (q.2.2, q.2.1, q.1), fun q => (q.2.2, q.2.1, q.1), fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl
        _ = _ := by simp only [Fintype.sum_prod_type]
    rw [e1]
    refine Finset.sum_congr rfl fun z' _ => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Permanent.sum_cons]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => ?_
    have c1 : ∀ {A : Type} (f : X × Y → A), (fun t => (f ((Fin.cons z (Fin.cons z' w) : Fin (T + 1 + 1) → X × Y) t), (Fin.cons q a : Fin (T + 1 + 1) → I × J) t)) =
        Fin.cons (f z, q) (fun t => (f ((Fin.cons z' w : Fin (T + 1) → X × Y) t), a t)) := by
      intro A f; funext t; refine Fin.cases rfl (fun t => rfl) t
    rw [c1 Prod.fst, c1 Prod.snd, Fin.prod_univ_succ, Fin.sum_univ_succ (n := T + 1)]
    simp only [Fin.cons_succ, Fin.cons_zero, Fin.castSucc_zero, ← Fin.succ_castSucc]
    ring

end total

/-! ## Forgetting the first own type, and merging plans -/
section gap
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J] {P : X × Y → X × Y → ℝ} {G : X × Y → I → J → ℝ}

/-- Play `σ` as if the first own state had been `x₀`. -/
def rt {A B : Type} (x₀ : A) {T : ℕ} (σ : LS A I J B T) : LS A I J B T :=
  fun t s h => σ t (fun r => if r.val = 0 then x₀ else s r) h

/-- Choose the plan by the first own state. -/
def gl {A B : Type} {T : ℕ} (τ : A → LS A I J B T) : LS A I J B T := fun t s h => τ (s ⟨0, Nat.succ_pos _⟩) t s h

lemma R_gl : ∀ {T : ℕ} (σ : LS X I J I T) (τ : Y → LS Y I J J T) (z : X × Y), R P G T σ (gl τ) z = R P G T σ (τ z.2) z
  | 0, _, _, _ => rfl
  | _ + 1, _, _, _ => rfl

lemma R_abs (hP : ∀ z, IsProb (P z)) (hG : ∀ z i j, |G z i j| ≤ 1) : ∀ {T : ℕ} (σ : LS X I J I T) (τ : LS Y I J J T), IsLS σ → IsLS τ →
    ∀ z, |R P G T σ τ z| ≤ T
  | 0, _, _, _, _, z => by simp [R]
  | T + 1, σ, τ, hσ, hτ, z => by
    have h : ∀ i j, |G z i j + ∑ z', P z z' * R P G T (sh σ (z.1, (i, j))) (sh τ (z.2, (i, j))) z'| ≤ (T + 1 : ℕ) := by
      intro i j
      have h1 := fun z' => abs_le.1 (R_abs hP hG _ _ (hσ.sh (z.1, (i, j))) (hτ.sh (z.2, (i, j))) z')
      have h2 := abs_le.1 (hG z i j)
      have h3 := le_avg (hP z) fun z' => (h1 z').1
      have h4 := avg_le (hP z) fun z' => (h1 z').2
      push_cast
      exact abs_le.2 ⟨by linarith, by linarith⟩
    exact abs_le.2 ⟨le_avg (hσ _ _ _) fun i => le_avg (hτ _ _ _) fun j => (abs_le.1 (h i j)).1,
      avg_le (hσ _ _ _) fun i => avg_le (hτ _ _ _) fun j => (abs_le.1 (h i j)).2⟩

/-- The present state of Player 1 matters for the present payoff only. -/
lemma R_rt (hG : ∀ z i j, |G z i j| ≤ 1) (hind : ∀ x x' y z', P (x, y) z' = P (x', y) z') {T : ℕ} {σ : LS X I J I T} {τ : LS Y I J J T}
    (hσ : IsLS σ) (hτ : IsLS τ) (x x₀ : X) (y : Y) : |R P G T (rt x₀ σ) τ (x, y) - R P G T σ τ (x₀, y)| ≤ 2 := by
  cases T with
  | zero => simp [R]
  | succ T =>
    have h1 : fst (rt x₀ σ) x = fst σ x₀ := by
      unfold fst rt; congr 1; funext r; exact if_pos (Nat.lt_one_iff.1 r.isLt)
    have h2 : ∀ c, sh (rt x₀ σ) (x, c) = sh σ (x₀, c) := by
      intro c; funext t s h
      simp only [sh, rt]; congr 1
      funext r; refine Fin.cases rfl (fun r => rfl) r
    have h3 : R P G (T + 1) (rt x₀ σ) τ (x, y) - R P G (T + 1) σ τ (x₀, y) =
        ∑ i, fst σ x₀ i * ∑ j, fst τ y j * (G (x, y) i j - G (x₀, y) i j) := by
      simp only [R, h1, h2, hind x x₀]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    have h4 : ∀ i j, |G (x, y) i j - G (x₀, y) i j| ≤ 2 := fun i j =>
      (abs_sub _ _).trans (by linarith [hG (x, y) i j, hG (x₀, y) i j])
    rw [h3]
    exact abs_le.2 ⟨le_avg (hσ _ _ _) fun i => le_avg (hτ _ _ _) fun j => (abs_le.1 (h4 i j)).1,
      avg_le (hσ _ _ _) fun i => avg_le (hτ _ _ _) fun j => (abs_le.1 (h4 i j)).2⟩

lemma rt_isLS {A B : Type} [Fintype B] (x₀ : A) {T : ℕ} {σ : LS A I J B T} (h : IsLS σ) : IsLS (rt x₀ σ) := fun t s h' => h t _ _
lemma gl_isLS {A B : Type} [Fintype B] {T : ℕ} {τ : A → LS A I J B T} (h : ∀ a, IsLS (τ a)) : IsLS (gl τ) := fun t s h' => h _ t _ _

/-- **Kuhn's theorem**: a lottery over behavioural strategies is a behavioural strategy. -/
lemma merge (hP : ∀ z, IsProb (P z)) {D : Type} [Fintype D] {μ : D → ℝ} (hμ : IsProb μ) {T : ℕ} {σ : D → LS X I J I T} (hσ : ∀ k, IsLS (σ k)) :
    ∃ σ', IsLS σ' ∧ ∀ τ, IsLS τ → ∀ z, R P G T σ' τ z = ∑ k, μ k * R P G T (σ k) τ z := by
  classical
  choose ν h1 h2 using fun k => mixture (Prod.fst : I × J → I) (hσ k)
  have h3 : IsProb fun q : D × (Info X I J T → I) => μ q.1 * ν q.1 q.2 := by
    refine ⟨fun q => mul_nonneg (hμ.1 _) ((h1 _).1 _), ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, (h1 _).2, mul_one, hμ.2]
  obtain ⟨σ', s1, s2⟩ := kuhn (A := X) (Prod.fst : I × J → I) _ h3 fun q => cur q.2
  refine ⟨σ', s1, fun τ hτ z => R_mix1 hP s1 hσ (fun w => (s2 w).trans ?_) hτ z⟩
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Eq.trans ?_ (congrArg (μ k * ·) (h2 k w)).symm
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

/-! ## One plan against all starts, and the best known start -/

/-- One plan of Player 1 secures `c` from every pair of states. -/
def Se (P : X × Y → X × Y → ℝ) (G : X × Y → I → J → ℝ) (T : ℕ) (c : ℝ) : Prop :=
  ∃ σ : LS X I J I T, IsLS σ ∧ ∀ τ, IsLS τ → ∀ z, c ≤ R P G T σ τ z

noncomputable def low (P : X × Y → X × Y → ℝ) (G : X × Y → I → J → ℝ) (T : ℕ) : ℝ := sSup {c | Se P G T c}

/-- The largest amount that Player 1 secures from a pair of states known to both. -/
noncomputable def top (P : X × Y → X × Y → ℝ) (G : X × Y → I → J → ℝ) (T : ℕ) : ℝ :=
  sSup {c | ∃ σ : LS X I J I T, IsLS σ ∧ ∃ z, ∀ τ, IsLS τ → c ≤ R P G T σ τ z}

lemma exLS {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (T : ℕ) : ∃ σ : LS A I J B T, IsLS σ := by
  classical
  exact ⟨pr fun _ _ _ => Classical.arbitrary B, pr_isLS _⟩

variable [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]

lemma low_ge (hP : ∀ z, IsProb (P z)) (hG : ∀ z i j, |G z i j| ≤ 1) {T : ℕ} {c : ℝ} (h : Se P G T c) : c ≤ low P G T := by
  refine le_csSup (s := {c | Se P G T c}) ⟨T, ?_⟩ h
  rintro c ⟨σ, h1, h2⟩
  obtain ⟨τ, hτ⟩ := exLS (A := Y) (I := I) (J := J) (B := J) T
  exact (h2 τ hτ (Classical.arbitrary _)).trans (abs_le.1 (R_abs hP hG σ τ h1 hτ _)).2

lemma low_lt (hP : ∀ z, IsProb (P z)) (hG : ∀ z i j, |G z i j| ≤ 1) {T : ℕ} {c : ℝ} (h : c < low P G T) : Se P G T c := by
  obtain ⟨σ, hσ⟩ := exLS (A := X) (I := I) (J := J) (B := I) T
  obtain ⟨c', ⟨σ', h1, h2⟩, h3⟩ := exists_lt_of_lt_csSup (s := {c | Se P G T c})
    ⟨-T, σ, hσ, fun τ hτ z => (abs_le.1 (R_abs hP hG σ τ hσ hτ z)).1⟩ h
  exact ⟨σ', h1, fun τ hτ z => h3.le.trans (h2 τ hτ z)⟩

lemma top_ge (hP : ∀ z, IsProb (P z)) (hG : ∀ z i j, |G z i j| ≤ 1) {T : ℕ} {c : ℝ} {σ : LS X I J I T} (hσ : IsLS σ) {z : X × Y}
    (h : ∀ τ, IsLS τ → c ≤ R P G T σ τ z) : c ≤ top P G T := by
  refine le_csSup (s := {c | ∃ σ : LS X I J I T, IsLS σ ∧ ∃ z, ∀ τ, IsLS τ → c ≤ R P G T σ τ z}) ⟨T, ?_⟩ ⟨σ, hσ, z, h⟩
  rintro c ⟨σ, h1, z, h2⟩
  obtain ⟨τ, hτ⟩ := exLS (A := Y) (I := I) (J := J) (B := J) T
  exact (h2 τ hτ).trans (abs_le.1 (R_abs hP hG σ τ h1 hτ z)).2

lemma low_le_top (hP : ∀ z, IsProb (P z)) (hG : ∀ z i j, |G z i j| ≤ 1) (T : ℕ) : low P G T ≤ top P G T := by
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨c', h1, h2⟩ := exists_between hc
  obtain ⟨σ, h3, h4⟩ := low_lt hP hG h2
  exact h1.trans_le (top_ge hP hG h3 (z := Classical.arbitrary _) fun τ hτ => h4 τ hτ _)

lemma top_reply (hP : ∀ z, IsProb (P z)) (hG : ∀ z i j, |G z i j| ≤ 1) {T : ℕ} {σ : LS X I J I T} (hσ : IsLS σ) (z : X × Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ, IsLS τ ∧ R P G T σ τ z ≤ top P G T + ε := by
  by_contra H
  push Not at H
  linarith [top_ge hP hG hσ fun τ hτ => (H τ hτ).le]

lemma low_reply (hP : ∀ z, IsProb (P z)) (hG : ∀ z i j, |G z i j| ≤ 1) {T : ℕ} {σ : LS X I J I T} (hσ : IsLS σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ z, IsLS τ ∧ R P G T σ τ z ≤ low P G T + ε := by
  by_contra H
  push Not at H
  linarith [low_ge hP hG ⟨σ, hσ, fun τ hτ z => (H τ z hτ).le⟩]

/-- Against a fixed plan, from a fixed state of Player 1 and a spread-out state of Player 2. -/
lemma spread (hP : ∀ z, IsProb (P z)) (hG : ∀ z i j, |G z i j| ≤ 1) (hind : ∀ x x' y z', P (x, y) z' = P (x', y) z') {T : ℕ}
    {σ : LS X I J I T} (hσ : IsLS σ) (x₀ : X) {β : Y → ℝ} (hβ : IsProb β) {δ : ℝ} (hδ : ∀ y, δ ≤ β y) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ, IsLS τ ∧ ∑ y, β y * R P G T σ τ (x₀, y) ≤ top P G T - δ * (top P G T - low P G T) + 2 + ε := by
  classical
  obtain ⟨τs, ⟨xs, ys⟩, h1, h2⟩ := low_reply hP hG (rt_isLS x₀ hσ) hε
  have h3 := (abs_le.1 (R_rt hG hind hσ h1 xs x₀ ys)).1
  choose τt t1 t2 using fun y => top_reply hP hG hσ (x₀, y) hε
  refine ⟨gl fun y => if y = ys then τs else τt y, gl_isLS fun y => by split_ifs; exacts [h1, t1 y], ?_⟩
  simp only [R_gl]
  have h4 : ∀ y, R P G T σ (if y = ys then τs else τt y) (x₀, y) ≤ top P G T + ε + if y = ys then low P G T + 2 - top P G T else 0 := by
    intro y
    split_ifs with h
    · subst h; linarith
    · linarith [t2 y]
  refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h4 y) (hβ.1 y)).trans ?_
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hβ.2, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h5 : β ys ≤ 1 := hβ.2 ▸ Finset.single_le_sum (fun y _ => hβ.1 y) (Finset.mem_univ ys)
  nlinarith [mul_le_mul_of_nonneg_right (hδ ys) (sub_nonneg.2 (low_le_top hP hG T))]

/-- Plans for several states of Player 1 as one plan for one state. -/
lemma gather (hP : ∀ z, IsProb (P z)) (hG : ∀ z i j, |G z i j| ≤ 1) (hind : ∀ x x' y z', P (x, y) z' = P (x', y) z') {T : ℕ}
    {D : Type} [Fintype D] {κ : D → ℝ} (hκ : IsProb κ) {σ : D → LS X I J I T} (hσ : ∀ d, IsLS (σ d)) (x : D → X) (x₀ : X) :
    ∃ σ', IsLS σ' ∧ ∀ τ, IsLS τ → ∀ y, ∑ d, κ d * R P G T (σ d) τ (x d, y) ≤ R P G T σ' τ (x₀, y) + 2 := by
  obtain ⟨σ', h1, h2⟩ := merge (G := G) hP hκ fun d => rt_isLS (x d) (hσ d)
  refine ⟨σ', h1, fun τ hτ y => ?_⟩
  rw [h2 τ hτ]
  have h3 : ∑ d, κ d * R P G T (σ d) τ (x d, y) ≤ ∑ d, κ d * (R P G T (rt (x d) (σ d)) τ (x₀, y) + 2) :=
    Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (R_rt hG hind (hσ d) hτ x₀ (x d) y)).1]) (hκ.1 d)
  simpa only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hκ.2, one_mul] using h3

/-- The step of the argument: a common part of the laws of Player 2's next state shrinks the gap. -/
theorem top_step {K₁ : Y → X → ℝ} {K₂ : Y → Y → ℝ} (hK₁ : ∀ y, IsProb (K₁ y)) (hK₂ : ∀ y, IsProb (K₂ y))
    (hK : ∀ x y x' y', P (x, y) (x', y') = K₁ y x' * K₂ y y') (hP : ∀ z, IsProb (P z)) (hG : ∀ z i j, |G z i j| ≤ 1)
    {δ : ℝ} (hδ : ∀ y y', δ ≤ K₂ y y') (T : ℕ) :
    top P G (T + 1) ≤ top P G T - δ * (top P G T - low P G T) + 5 := by
  classical
  have hind : ∀ x x' y z', P (x, y) z' = P (x', y) z' := fun x x' y z' => by obtain ⟨a, b⟩ := z'; rw [hK, hK]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨σ₀, hσ₀⟩ := exLS (A := X) (I := I) (J := J) (B := I) (T + 1)
  refine csSup_le (s := {c | ∃ σ : LS X I J I (T + 1), IsLS σ ∧ ∃ z, ∀ τ, IsLS τ → c ≤ R P G (T + 1) σ τ z})
    ⟨-(T + 1 : ℕ), σ₀, hσ₀, Classical.arbitrary _, fun τ hτ => (abs_le.1 (R_abs hP hG σ₀ τ hσ₀ hτ _)).1⟩ ?_
  rintro c ⟨σ, hσ, ⟨x, y⟩, H⟩
  let j₀ : J := Classical.arbitrary J
  let x₀ : X := Classical.arbitrary X
  choose σ' s1 s2 using fun i => gather (G := G) hP hG hind (hK₁ y) (fun _ : X => hσ.sh (x, (i, j₀))) id x₀
  choose τ' t1 t2 using fun i => spread hP hG hind (s1 i) x₀ (hK₂ y) (hδ y) hε
  let τ : LS Y I J J (T + 1) := Fin.cons (α := fun t : Fin (T + 1) => (Fin (t.val + 1) → Y) → (Fin t.val → I × J) → J → ℝ)
    (fun _ _ => Pi.single j₀ 1) (fun t s h => τ' (h ⟨0, Nat.succ_pos _⟩).1 t
      (fun r => s ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) (fun r => h ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩))
  have hτ : IsLS τ := by
    intro t
    refine Fin.cases (fun s h => single_prob j₀) (fun t s h => ?_) t
    exact t1 _ t _ _
  have e1 : fst τ y = Pi.single j₀ 1 := rfl
  have e2 : ∀ i j, sh τ (y, (i, j)) = τ' i := fun i j => rfl
  refine (H τ hτ).trans ?_
  simp only [R, e1, e2]
  refine avg_le (hσ _ _ _) fun i => ?_
  rw [Finset.sum_eq_single j₀ (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul]) fun h => absurd (Finset.mem_univ _) h,
    Pi.single_eq_same, one_mul, Fintype.sum_prod_type, Finset.sum_comm]
  have e3 : ∑ y', ∑ x', P (x, y) (x', y') * R P G T (sh σ (x, (i, j₀))) (τ' i) (x', y') ≤ ∑ y', K₂ y y' * (R P G T (σ' i) (τ' i) (x₀, y') + 2) := by
    refine Finset.sum_le_sum fun y' _ => ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (s2 i (τ' i) (t1 i) y') ((hK₂ y).1 y'))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x' _ => by rw [hK]; simp only [id]; ring
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hK₂ y).2, one_mul] at e3
  linarith [t2 i, (abs_le.1 (hG (x, y) i j₀)).2]

end gap

/-! ## Plans played one after the other -/
section blocks
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J] {P : X × Y → X × Y → ℝ} {G : X × Y → I → J → ℝ}

/-- `n` stages of `σ`, and then `ρ` with everything before forgotten. -/
noncomputable def conc {A B : Type} {m : ℕ} : (n : ℕ) → LS A I J B n → LS A I J B m → LS A I J B (m + n)
  | 0, _, ρ => ρ
  | n + 1, σ, ρ => Fin.cons (α := fun t : Fin (m + n + 1) => (Fin (t.val + 1) → A) → (Fin t.val → I × J) → B → ℝ)
      (fun s _ => fst σ (s ⟨0, Nat.succ_pos _⟩)) (fun t s h => conc n (sh σ (s ⟨0, Nat.succ_pos _⟩, h ⟨0, Nat.succ_pos _⟩)) ρ t
        (fun r => s ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) (fun r => h ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩))

lemma conc_isLS {A B : Type} [Fintype A] [Fintype B] {m : ℕ} {ρ : LS A I J B m} (hρ : IsLS ρ) : ∀ {n : ℕ} {σ : LS A I J B n}, IsLS σ → IsLS (conc n σ ρ)
  | 0, _, _ => hρ
  | n + 1, σ, hσ => fun t => by
    refine Fin.cases (fun s h => hσ _ _ _) (fun t s h => ?_) t
    exact conc_isLS hρ (hσ.sh _) t _ _

/-- The first `n` stages of a strategy. -/
def res {A B : Type} {m n : ℕ} (τ : LS A I J B (m + n)) : LS A I J B n := fun t s h => τ ⟨t.val, by omega⟩ s h

lemma conc_ge (hP : ∀ z, IsProb (P z)) {m : ℕ} {ρ : LS X I J I m} {c : ℝ} (hc : ∀ τ, IsLS τ → ∀ z, c ≤ R P G m ρ τ z) :
    ∀ {n : ℕ} (σ : LS X I J I n) (τ : LS Y I J J (m + n)), IsLS σ → IsLS τ → ∀ z,
      R P G n σ (res τ) z + c ≤ R P G (m + n) (conc n σ ρ) τ z
  | 0, σ, τ, _, hτ, z => by
    have := hc τ hτ z
    simpa [R, conc] using this
  | n + 1, σ, τ, hσ, hτ, z => by
    have h1 : ∑ i, fst σ z.1 i = 1 := (hσ _ _ _).2
    have h2 : ∑ j, fst τ z.2 j = 1 := (hτ _ _ _).2
    have e1 : R P G (n + 1) σ (res τ) z + c = ∑ i, fst σ z.1 i * ∑ j, fst τ z.2 j *
        ((G z i j + ∑ z', P z z' * R P G n (sh σ (z.1, (i, j))) (res (sh (T := m + n) τ (z.2, (i, j)))) z') + c) := by
      simp only [mul_add _ _ c, Finset.sum_add_distrib, ← Finset.sum_mul, h1, h2, one_mul]
      rfl
    rw [e1]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left ?_ ((hτ _ _ _).1 j)) ((hσ _ _ _).1 i)
    have h3 := Finset.sum_le_sum fun z' (_ : z' ∈ Finset.univ) => mul_le_mul_of_nonneg_left
      (conc_ge hP hc (sh σ (z.1, (i, j))) (sh (T := m + n) τ (z.2, (i, j))) (hσ.sh _) (IsLS.sh (T := m + n) hτ _) z') ((hP z).1 z')
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hP z).2, one_mul] at h3
    rw [add_assoc]
    exact add_le_add le_rfl h3

lemma Se_add (hP : ∀ z, IsProb (P z)) {m n : ℕ} {c d : ℝ} (hc : Se P G m c) (hd : Se P G n d) : Se P G (m + n) (d + c) := by
  obtain ⟨ρ, r1, r2⟩ := hc
  obtain ⟨σ, s1, s2⟩ := hd
  exact ⟨conc n σ ρ, conc_isLS r1 s1, fun τ hτ z =>
    (add_le_add (s2 (res τ) (fun t s h => hτ _ _ _) z) le_rfl).trans (conc_ge hP r2 σ τ s1 hτ z)⟩

variable [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]

lemma low_add (hP : ∀ z, IsProb (P z)) (hG : ∀ z i j, |G z i j| ≤ 1) (m n : ℕ) : low P G m + low P G n ≤ low P G (m + n) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := low_lt hP hG (show low P G m - ε / 2 < low P G m by linarith)
  have h2 := low_lt hP hG (show low P G n - ε / 2 < low P G n by linarith)
  linarith [low_ge hP hG (Se_add hP h1 h2)]

/-- **The gap is bounded.** -/
theorem gap_le {K₁ : Y → X → ℝ} {K₂ : Y → Y → ℝ} (hK₁ : ∀ y, IsProb (K₁ y)) (hK₂ : ∀ y, IsProb (K₂ y))
    (hK : ∀ x y x' y', P (x, y) (x', y') = K₁ y x' * K₂ y y') (hP : ∀ z, IsProb (P z)) (hG : ∀ z i j, |G z i j| ≤ 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδ : ∀ y y', δ ≤ K₂ y y') (T : ℕ) : top P G T - low P G T ≤ 6 / δ := by
  induction T with
  | zero =>
    obtain ⟨σ, hσ⟩ := exLS (A := X) (I := I) (J := J) (B := I) 0
    have h1 : (0 : ℝ) ≤ low P G 0 := low_ge hP hG ⟨σ, hσ, fun _ _ _ => le_rfl⟩
    have h2 : top P G 0 ≤ 0 := by
      refine csSup_le (s := {c | ∃ σ : LS X I J I 0, IsLS σ ∧ ∃ z, ∀ τ, IsLS τ → c ≤ R P G 0 σ τ z})
        ⟨0, σ, hσ, Classical.arbitrary _, fun _ _ => le_rfl⟩ ?_
      rintro c ⟨σ, -, z, h⟩
      obtain ⟨τ, hτ⟩ := exLS (A := Y) (I := I) (J := J) (B := J) 0
      exact h τ hτ
    have h3 : 0 ≤ 6 / δ := by positivity
    linarith
  | succ T ih =>
    have h1 := top_step hK₁ hK₂ hK hP hG hδ T
    have h2 : Se P G 1 (-1) := by
      obtain ⟨σ, hσ⟩ := exLS (A := X) (I := I) (J := J) (B := I) 1
      exact ⟨σ, hσ, fun τ hτ z => by simpa using (abs_le.1 (R_abs hP hG σ τ hσ hτ z)).1⟩
    have h3 := low_add (G := G) hP hG T 1
    have h4 := low_ge hP hG h2
    have h5 : δ * (6 / δ) = 6 := by field_simp
    have h6 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hδ1)
    linarith

/-- **One plan of Player 2** holds every start down to the best known start, up to 2. -/
theorem hold (hP : ∀ z, IsProb (P z)) (hG : ∀ z i j, |G z i j| ≤ 1) (hind : ∀ x x' y z', P (x, y) z' = P (x', y) z') (T : ℕ) :
    ∃ τ : LS Y I J J T, IsLS τ ∧ ∀ σ, IsLS σ → ∀ z, R P G T σ τ z ≤ top P G T + 2 := by
  classical
  have mix2 : ∀ {D : Type} [Fintype D] {μ : D → ℝ} {τ : LS Y I J J T} {q : D → LS Y I J J T}, IsLS τ → (∀ k, IsLS (q k)) →
      (∀ w, re Prod.snd τ w = ∑ k, μ k * re Prod.snd (q k) w) → ∀ {σ : LS X I J I T}, IsLS σ → ∀ z,
      R P G T σ τ z = ∑ k, μ k * R P G T σ (q k) z := fun hτ hq h _ hσ z =>
    R_mix2 hP hτ hq (fun w => h fun t => ((w t).1, (w t).2.swap)) hσ z
  obtain ⟨V, x, y, hx, hy, h1, h2⟩ := saddle fun (p : (X × Y) × (Info X I J T → I)) (e : Info Y I J T → J) =>
    R P G T (pr (cur p.2)) (pr (cur e)) p.1
  obtain ⟨τ, t1, t2⟩ := kuhn (A := Y) (Prod.snd : I × J → J) y hy fun e => cur e
  refine ⟨τ, t1, fun σ hσ z => ?_⟩
  have h3 : R P G T σ τ z ≤ V := by
    obtain ⟨ν, n1, n2⟩ := mixture (Prod.fst : I × J → I) hσ
    rw [R_mix1 hP hσ (fun d => pr_isLS _) n2 t1 z]
    refine avg_le n1 fun d => ?_
    rw [mix2 t1 (fun e => pr_isLS _) t2 (pr_isLS _) z]
    exact h2 (z, d)
  refine h3.trans (le_of_forall_pos_le_add fun ε hε => ?_)
  -- a reply for each state of Player 2
  have x₀ : X := Classical.arbitrary X
  have key : ∀ yy : Y, ∃ τ', IsLS τ' ∧ ∑ q : X × (Info X I J T → I), x ((q.1, yy), q.2) * R P G T (pr (cur q.2)) τ' (q.1, yy) ≤
      (∑ q : X × (Info X I J T → I), x ((q.1, yy), q.2)) * (top P G T + 2 + ε) := by
    intro yy
    have p0 : ∀ q : X × (Info X I J T → I), 0 ≤ x ((q.1, yy), q.2) := fun q => hx.1 _
    rcases (Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) => p0 q).eq_or_lt with h | h
    · obtain ⟨τ', hτ'⟩ := exLS (A := Y) (I := I) (J := J) (B := J) T
      refine ⟨τ', hτ', le_of_eq ?_⟩
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => p0 q).1 h.symm
      rw [← h, zero_mul]
      exact Finset.sum_eq_zero fun q hq => by rw [hz q hq, zero_mul]
    · set N := ∑ q : X × (Info X I J T → I), x ((q.1, yy), q.2) with hN
      have hκ : IsProb fun q : X × (Info X I J T → I) => x ((q.1, yy), q.2) / N :=
        ⟨fun q => div_nonneg (p0 q) h.le, by rw [← Finset.sum_div, ← hN, div_self h.ne']⟩
      obtain ⟨σ', s1, s2⟩ := gather (G := G) hP hG hind hκ (fun q => pr_isLS (cur q.2)) Prod.fst x₀
      obtain ⟨τ', r1, r2⟩ := top_reply hP hG s1 (x₀, yy) hε
      refine ⟨τ', r1, ?_⟩
      have h4 : ∑ q : X × (Info X I J T → I), x ((q.1, yy), q.2) * R P G T (pr (cur q.2)) τ' (q.1, yy) =
          N * ∑ q : X × (Info X I J T → I), x ((q.1, yy), q.2) / N * R P G T (pr (cur q.2)) τ' (q.1, yy) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by field_simp
      rw [h4]
      exact mul_le_mul_of_nonneg_left (by linarith [s2 τ' r1 yy]) h.le
  choose τ' k1 k2 using key
  obtain ⟨ν, n1, n2⟩ := mixture (Prod.snd : I × J → J) (gl_isLS k1)
  have h5 : V ≤ ∑ p, x p * R P G T (pr (cur p.2)) (gl τ') p.1 := by
    refine (le_avg n1 h1).trans (le_of_eq ?_)
    simp only [mix2 (gl_isLS k1) (fun e => pr_isLS _) n2 (pr_isLS _), Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun e _ => by ring
  have e1 : ∀ f : (X × Y) × (Info X I J T → I) → ℝ, ∑ p, f p = ∑ yy, ∑ q : X × (Info X I J T → I), f ((q.1, yy), q.2) := by
    intro f
    simp only [Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [e1] at h5
  simp only [R_gl] at h5
  refine h5.trans ((Finset.sum_le_sum fun yy _ => k2 yy).trans (le_of_eq ?_))
  rw [← Finset.sum_mul, ← e1 x, hx.2, one_mul]

/-- Two superadditive sequences whose sum is at most 0 are separated by a line through the origin. -/
lemma line {a b : ℕ → ℝ} (ha : ∀ m n, a m + a n ≤ a (m + n)) (hb : ∀ m n, b m + b n ≤ b (m + n)) (hab : ∀ n, a n + b n ≤ 0) :
    ∃ v : ℝ, ∀ n : ℕ, a n ≤ n * v ∧ n * v ≤ - b n := by
  have mul : ∀ {f : ℕ → ℝ}, (∀ m n, f m + f n ≤ f (m + n)) → ∀ n k : ℕ, ((k + 1 : ℕ) : ℝ) * f n ≤ f ((k + 1) * n) := by
    intro f hf n k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hf ((k + 1) * n) n
      rw [show (k + 1 + 1) * n = (k + 1) * n + n by ring]
      push_cast at ih ⊢
      linarith
  have cross : ∀ s t : ℕ, a (s + 1) / (s + 1 : ℕ) ≤ - b (t + 1) / (t + 1 : ℕ) := by
    intro s t
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul ha (s + 1) t
    have h2 := mul hb (t + 1) s
    have h3 := hab ((t + 1) * (s + 1))
    rw [mul_comm (s + 1) (t + 1)] at h2
    linarith
  refine ⟨sSup (Set.range fun s : ℕ => a (s + 1) / (s + 1 : ℕ)), fun n => ?_⟩
  cases n with
  | zero => constructor <;> · have := ha 0 0; have := hb 0 0; simp at *; linarith
  | succ n =>
    have n0 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    constructor
    · rw [mul_comm, ← div_le_iff₀ n0]
      exact le_csSup ⟨- b 1 / (1 : ℕ), by rintro _ ⟨s, rfl⟩; exact cross s 0⟩ ⟨n, rfl⟩
    · rw [mul_comm, ← le_div_iff₀ n0]
      exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨s, rfl⟩; exact cross s n)

lemma Gs_abs (hG : ∀ z i j, |G z i j| ≤ 1) (z : Y × X) (j : J) (i : I) : |Gs G z j i| ≤ 1 := by
  simpa [Gs] using hG z.swap i j

/-- Both players have one plan for all starts, within a constant of `T v`. -/
theorem core {K₁ : Y → X → ℝ} {K₂ : Y → Y → ℝ} (hK₁ : ∀ y, IsProb (K₁ y)) (hK₂ : ∀ y, IsProb (K₂ y))
    (hK : ∀ x y x' y', P (x, y) (x', y') = K₁ y x' * K₂ y y') (hP : ∀ z, IsProb (P z)) (hG : ∀ z i j, |G z i j| ≤ 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : ∀ y y', δ ≤ K₂ y y') :
    ∃ v : ℝ, ∀ (T : ℕ) (ε : ℝ), 0 < ε → Se P G T (T * v - 8 / δ - ε) ∧ Se (Ps P) (Gs G) T (- (T * v) - 8 / δ - ε) := by
  have hind : ∀ x x' y z', P (x, y) z' = P (x', y) z' := fun x x' y z' => by obtain ⟨a, b⟩ := z'; rw [hK, hK]
  have hδ1 : δ ≤ 1 := by
    let y := Classical.arbitrary Y
    exact (hδ y y).trans ((hK₂ y).2 ▸ Finset.single_le_sum (fun y' _ => (hK₂ y).1 y') (Finset.mem_univ y))
  have hP' := Ps_prob hP
  have hG' := Gs_abs hG
  have h1 : ∀ T, low P G T + low (Ps P) (Gs G) T ≤ 0 := by
    intro T
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨σ, a1, a2⟩ := low_lt hP hG (show low P G T - ε / 2 < low P G T by linarith)
    obtain ⟨τ, b1, b2⟩ := low_lt hP' hG' (show low (Ps P) (Gs G) T - ε / 2 < low (Ps P) (Gs G) T by linarith)
    let z := Classical.arbitrary (X × Y)
    have h2 := a2 (sw τ) (isLS_sw b1) z
    have h3 := b2 (sw σ) (isLS_sw a1) z.swap
    have h4 := R_sw (P := P) (G := G) σ (sw τ) z
    have h5 : sw (sw τ) = τ := rfl
    rw [h5] at h4
    linarith
  have h2 : ∀ T, - (6 / δ + 2) ≤ low P G T + low (Ps P) (Gs G) T := by
    intro T
    obtain ⟨τ, t1, t2⟩ := hold (G := G) hP hG hind T
    have h3 : Se (Ps P) (Gs G) T (- (top P G T + 2)) := by
      refine ⟨sw τ, isLS_sw t1, fun σ hσ z => ?_⟩
      have h4 := R_sw (P := P) (G := G) (sw σ) τ z.swap
      have h5 : sw (sw σ) = σ := rfl
      rw [h5, Prod.swap_swap] at h4
      rw [h4]
      exact neg_le_neg (t2 _ (isLS_sw hσ) _)
    linarith [low_ge hP' hG' h3, gap_le (G := G) hK₁ hK₂ hK hP hG hδ0 hδ1 hδ T]
  obtain ⟨v, hv⟩ := line (low_add hP hG) (low_add hP' hG') h1
  have h3 : 6 / δ + 2 ≤ 8 / δ := by
    rw [div_add' _ _ _ hδ0.ne']; exact div_le_div_of_nonneg_right (by linarith) hδ0.le
  exact ⟨v, fun T ε hε => ⟨low_lt hP hG (by linarith [(hv T).2, h2 T]), low_lt hP' hG' (by linarith [(hv T).1, h2 T])⟩⟩

end blocks

/-! ## The chain game -/
section chainGame

variable {k l m n : ℕ}

lemma payoff_eq (g : Fin (k + 1) → Fin (l + 1) → Fin (m + 1) → Fin (n + 1) → ℝ) (π : Fin (k + 1) × Fin (l + 1) → ℝ)
    {P : Fin (k + 1) × Fin (l + 1) → Fin (k + 1) × Fin (l + 1) → ℝ} (hP : ∀ z, IsProb (P z)) {T : ℕ} {σ : Strategy1 k m n (T + 1)}
    {τ : Strategy2 l m n (T + 1)} (hσ : IsStrategy1 σ) (hτ : IsStrategy2 τ) :
    expectedPayoff g π P σ τ = (∑ z, π z * R P (fun z => g z.1 z.2) (T + 1) σ τ z) / (T + 1 : ℕ) := by
  let CB : (Fin (T + 1) → Fin (k + 1) × Fin (l + 1)) → ℝ := fun w => ∑ a : Fin (T + 1) → Fin (m + 1) × Fin (n + 1),
    (∏ t : Fin T, P (w t.castSucc) (w t.succ)) *
      (re Prod.fst (A := Fin (k + 1)) σ (fun t => ((w t).1, a t)) * re Prod.snd (A := Fin (l + 1)) τ (fun t => ((w t).2, a t)) *
        (0 + ∑ t, g (w t).1 (w t).2 (a t).1 (a t).2))
  have h1 : expectedPayoff g π P σ τ = (∑ w, π (w 0) * CB w) / (T + 1 : ℕ) := by
    rw [Permanent.sum_two, Finset.sum_div]
    refine Finset.sum_congr rfl fun ks _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ls _ => ?_
    simp only [CB]
    rw [Permanent.sum_two, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun is _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun js _ => ?_
    rw [zero_add, re, re, ← Finset.prod_mul_distrib]
    exact (show ∀ a b c d e : ℝ, a * b * c * (d / e) = a * (b * (c * d)) / e from fun a b c d e => by ring) _ _ _ _ _
  rw [h1, Permanent.sum_cons]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [R_eq_Z hP hσ hτ, Z_path hP, Finset.mul_sum]
  rfl

/-- The value lies between what the two players secure with one plan for all starts. -/
lemma value_mem {g : Fin (k + 1) → Fin (l + 1) → Fin (m + 1) → Fin (n + 1) → ℝ} (hg : ∀ a b i j, g a b i j ∈ Set.Icc (-1 : ℝ) 1)
    {P : Fin (k + 1) × Fin (l + 1) → Fin (k + 1) × Fin (l + 1) → ℝ} (hP : ∀ z, IsProb (P z)) {π : Fin (k + 1) × Fin (l + 1) → ℝ} (hπ : IsProb π)
    {T : ℕ} {c d : ℝ} (hc : Se P (fun z => g z.1 z.2) (T + 1) c) (hd : Se (Ps P) (Gs fun z => g z.1 z.2) (T + 1) (- d)) :
    c / (T + 1 : ℕ) ≤ gameValue g π P T ∧ gameValue g π P T ≤ d / (T + 1 : ℕ) := by
  let G : Fin (k + 1) × Fin (l + 1) → Fin (m + 1) → Fin (n + 1) → ℝ := fun z => g z.1 z.2
  have hG : ∀ z i j, |G z i j| ≤ 1 := fun z i j => abs_le.2 (hg _ _ i j)
  obtain ⟨σ, s1, s2⟩ := hc
  obtain ⟨τ₀, t0, t3⟩ := hd
  let τ : Strategy2 l m n (T + 1) := sw τ₀
  have t1 : IsStrategy2 τ := fun t s h => t0 t s _
  have t2 : ∀ σ' : Strategy1 k m n (T + 1), IsStrategy1 σ' → ∀ z, R P G (T + 1) σ' τ z ≤ d := by
    intro σ' hσ' z
    have h1 := t3 (sw σ') (fun t s h => hσ' t s _) z.swap
    have h2 := R_sw (P := P) (G := G) σ' τ z
    have h3 : sw τ = τ₀ := rfl
    rw [h3] at h2
    have h4 := h1.trans h2.le
    linarith
  have n0 : (0 : ℝ) < (T + 1 : ℕ) := by positivity
  let Q : Strategy1 k m n (T + 1) → Set ℝ := fun σ => {y | ∃ τ : Strategy2 l m n (T + 1), IsStrategy2 τ ∧ y = expectedPayoff g π P σ τ}
  have up : ∀ σ, IsStrategy1 σ → sInf (Q σ) ≤ d / (T + 1 : ℕ) := by
    intro σ hσ
    refine (csInf_le (s := Q σ) ⟨-1, ?_⟩ ⟨τ, t1, rfl⟩).trans ?_
    · rintro _ ⟨τ', h', rfl⟩
      rw [payoff_eq g π hP hσ h', le_div_iff₀ n0]
      refine le_avg hπ fun z => ?_
      linarith [(abs_le.1 (R_abs hP hG (T := T + 1) σ τ' hσ h' z)).1]
    · rw [payoff_eq g π hP hσ t1]
      exact div_le_div_of_nonneg_right (avg_le hπ fun z => t2 σ hσ z) n0.le
  have lo : c / (T + 1 : ℕ) ≤ sInf (Q σ) := by
    refine le_csInf (s := Q σ) ⟨_, τ, t1, rfl⟩ ?_
    rintro _ ⟨τ', h', rfl⟩
    rw [payoff_eq g π hP s1 h']
    exact div_le_div_of_nonneg_right (le_avg hπ fun z => s2 τ' h' z) n0.le
  have e : gameValue g π P T = sSup {x : ℝ | ∃ σ, IsStrategy1 σ ∧ x = sInf (Q σ)} := rfl
  rw [e]
  exact ⟨lo.trans (le_csSup (s := {x : ℝ | ∃ σ, IsStrategy1 σ ∧ x = sInf (Q σ)})
      ⟨d / (T + 1 : ℕ), by rintro _ ⟨σ', h', rfl⟩; exact up σ' h'⟩ ⟨σ, s1, rfl⟩),
    csSup_le (s := {x : ℝ | ∃ σ, IsStrategy1 σ ∧ x = sInf (Q σ)}) ⟨_, σ, s1, rfl⟩ (by rintro _ ⟨σ', h', rfl⟩; exact up σ' h')⟩

lemma finish {g : Fin (k + 1) → Fin (l + 1) → Fin (m + 1) → Fin (n + 1) → ℝ} (hg : ∀ a b i j, g a b i j ∈ Set.Icc (-1 : ℝ) 1)
    {P : Fin (k + 1) × Fin (l + 1) → Fin (k + 1) × Fin (l + 1) → ℝ} (hP : ∀ z, IsProb (P z)) {δ v : ℝ}
    (h : ∀ (T : ℕ) (ε : ℝ), 0 < ε → Se P (fun z => g z.1 z.2) T (T * v - 8 / δ - ε) ∧
      Se (Ps P) (Gs fun z => g z.1 z.2) T (- (T * v) - 8 / δ - ε)) (π : Fin (k + 1) × Fin (l + 1) → ℝ) (hπ : IsProb π) :
    Tendsto (fun T : ℕ => gameValue g π P T) atTop (nhds v) ∧
      ∀ T : ℕ, |gameValue g π P T - v| ≤ 8 / (δ * (T + 1 : ℕ)) := by
  have rate : ∀ T : ℕ, |gameValue g π P T - v| ≤ 8 / (δ * (T + 1 : ℕ)) := by
    intro T
    have n0 : (0 : ℝ) < (T + 1 : ℕ) := by positivity
    rw [← div_div, le_div_iff₀ n0]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨h1, h2⟩ := h (T + 1) ε hε
    rw [show - (((T + 1 : ℕ) : ℝ) * v) - 8 / δ - ε = - (((T + 1 : ℕ) : ℝ) * v + 8 / δ + ε) by ring] at h2
    obtain ⟨h3, h4⟩ := value_mem hg hP hπ h1 h2
    rw [div_le_iff₀ n0] at h3
    rw [le_div_iff₀ n0] at h4
    rw [← abs_of_pos n0, ← abs_mul, abs_le]
    constructor <;> linarith
  refine ⟨?_, rate⟩
  have h0 : Tendsto (fun T : ℕ => 8 / (δ * (T + 1 : ℕ))) atTop (nhds 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (8 / δ)
    rw [mul_zero] at h1
    refine h1.congr fun T => ?_
    push_cast
    rw [div_mul_div_comm, mul_one]
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun T => (Real.norm_eq_abs _).le.trans (rate T)) h0)

lemma prod_prob {A B : Type} [Fintype A] [Fintype B] {a : A → ℝ} {b : B → ℝ} (ha : IsProb a) (hb : IsProb b) {p : A × B → ℝ}
    (h : ∀ x y, p (x, y) = a x * b y) : IsProb p :=
  ⟨fun q => by obtain ⟨x, y⟩ := q; rw [h]; exact mul_nonneg (ha.1 x) (hb.1 y), by
    rw [Fintype.sum_prod_type]; simp only [h, ← Finset.mul_sum, hb.2, mul_one, ha.2]⟩

/-- Player 1's next state depends on Player 2's present state only. -/
theorem value_rate {k l m n : ℕ}
    (g : Fin (k + 1) → Fin (l + 1) → Fin (m + 1) → Fin (n + 1) → ℝ)
    (P : Fin (k + 1) × Fin (l + 1) → Fin (k + 1) × Fin (l + 1) → ℝ)
    (K₁ : Fin (l + 1) → Fin (k + 1) → ℝ) (K₂ : Fin (l + 1) → Fin (l + 1) → ℝ) {δ : ℝ}
    (hg : ∀ a b i j, g a b i j ∈ Set.Icc (-1 : ℝ) 1)
    (hK₁ : ∀ y, IsProb (K₁ y)) (hK₂ : ∀ y, IsProb (K₂ y))
    (hP : ∀ x y x' y', P (x, y) (x', y') = K₁ y x' * K₂ y y')
    (hδ : 0 < δ) (hpos : ∀ y y', δ ≤ K₂ y y') :
    ∃ v : ℝ, ∀ π, IsProb π →
      Tendsto (fun T : ℕ => gameValue g π P T) atTop (nhds v) ∧
      ∀ T : ℕ, |gameValue g π P T - v| ≤ 8 / (δ * (T + 1 : ℕ)) := by
  have hP' : ∀ z, IsProb (P z) := fun z => prod_prob (hK₁ z.2) (hK₂ z.2) fun x' y' => hP z.1 z.2 x' y'
  obtain ⟨v, hv⟩ := core (G := fun z => g z.1 z.2) hK₁ hK₂ hP hP' (fun z i j => abs_le.2 (hg _ _ i j)) hδ hpos
  exact ⟨v, fun π hπ => finish hg hP' hv π hπ⟩

/-- Player 2's next state depends on Player 1's present state only. -/
theorem value_rate' {k l m n : ℕ}
    (g : Fin (k + 1) → Fin (l + 1) → Fin (m + 1) → Fin (n + 1) → ℝ)
    (P : Fin (k + 1) × Fin (l + 1) → Fin (k + 1) × Fin (l + 1) → ℝ)
    (K₁ : Fin (k + 1) → Fin (k + 1) → ℝ) (K₂ : Fin (k + 1) → Fin (l + 1) → ℝ) {δ : ℝ}
    (hg : ∀ a b i j, g a b i j ∈ Set.Icc (-1 : ℝ) 1)
    (hK₁ : ∀ x, IsProb (K₁ x)) (hK₂ : ∀ x, IsProb (K₂ x))
    (hP : ∀ x y x' y', P (x, y) (x', y') = K₁ x x' * K₂ x y')
    (hδ : 0 < δ) (hpos : ∀ x x', δ ≤ K₁ x x') :
    ∃ v : ℝ, ∀ π, IsProb π →
      Tendsto (fun T : ℕ => gameValue g π P T) atTop (nhds v) ∧
      ∀ T : ℕ, |gameValue g π P T - v| ≤ 8 / (δ * (T + 1 : ℕ)) := by
  have hP' : ∀ z, IsProb (P z) := fun z => prod_prob (hK₁ z.1) (hK₂ z.1) fun x' y' => hP z.1 z.2 x' y'
  let G : Fin (k + 1) × Fin (l + 1) → Fin (m + 1) → Fin (n + 1) → ℝ := fun z => g z.1 z.2
  have hG : ∀ z i j, |G z i j| ≤ 1 := fun z i j => abs_le.2 (hg _ _ i j)
  obtain ⟨v, hv⟩ := core (P := Ps P) (G := Gs G) hK₂ hK₁ (fun y x y' x' => (hP x y x' y').trans (mul_comm _ _)) (Ps_prob hP') (Gs_abs hG) hδ hpos
  have e : Gs (Gs G) = G := by funext z i j; simp [Gs]
  refine ⟨- v, fun π hπ => finish hg hP' (fun T ε hε => ?_) π hπ⟩
  obtain ⟨h1, h2⟩ := hv T ε hε
  rw [e] at h2
  rw [mul_neg, neg_neg]
  exact ⟨h2, h1⟩

end chainGame

end Delayed

end CorrelatedChainGames
