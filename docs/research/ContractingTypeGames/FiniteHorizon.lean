import research.ContractingTypeGames.ProductPriors

/-! # Finitely many stages: splitting off a stage, plans, mixtures

`Ev G H c f` is the payoff of `H` stages with stage weights `c` and a final payment `f` on the public state.
Main results: `disc_split`, `cat_lower`, `mix_all` (one strategy matches a mixture) and `Ev_plan`
(a strategy is a mixture of finitely many plans). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open scoped Classical BigOperators

namespace ContractingTypeGames
open EndogenousResamplingUniformValue Finset

variable {S Θ₁ Θ₂ A₁ A₂ : Type} [Fintype S] [Fintype Θ₁] [Fintype Θ₂] [Fintype A₁] [Fintype A₂]

/-! ### Splitting off the first stage -/

/-- Put one record in front of a public history. -/
def cP {A B : Type} {t : ℕ} (x : S × A × B) (h : PubHist S A B t) : PubHist S A B (t + 1) := (Fin.cons x h.1, h.2)
def cQ {Θ : Type} {t : ℕ} (x : Θ) (q : PrivHist Θ t) : PrivHist Θ (t + 1) := Fin.cons x q

/-- Continuation of a strategy after the first record. -/
def sh₁ (σ : BehavStrat₁ S Θ₁ A₁ A₂) (x : S × A₁ × A₂) (θ : Θ₁) : BehavStrat₁ S Θ₁ A₁ A₂ :=
  fun t h p => σ (t + 1) (cP x h) (cQ θ p)
def sh₂ (σ : BehavStrat₂ S Θ₂ A₁ A₂) (x : S × A₁ × A₂) (θ : Θ₂) : BehavStrat₂ S Θ₂ A₁ A₂ :=
  fun t h p => σ (t + 1) (cP x h) (cQ θ p)

/-- First-stage actions. -/
def fst₁ (σ : BehavStrat₁ S Θ₁ A₁ A₂) (s : S) (θ : Θ₁) : ProbDist A₁ := σ 0 (Fin.elim0, s) (fun _ => θ)
def fst₂ (σ : BehavStrat₂ S Θ₂ A₁ A₂) (s : S) (θ : Θ₂) : ProbDist A₂ := σ 0 (Fin.elim0, s) (fun _ => θ)

noncomputable def pt {X : Type} [Fintype X] (x : X) : ProbDist X :=
  ⟨fun y => if y = x then 1 else 0, fun y => by dsimp only; split_ifs <;> norm_num, by simp⟩

theorem stage_prior (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (s₀ : S) (β : ProbDist (Θ₁ × Θ₂))
    (σ₁ : BehavStrat₁ S Θ₁ A₁ A₂) (σ₂ : BehavStrat₂ S Θ₂ A₁ A₂) : ∀ t h,
    stageDist G s₀ β σ₁ σ₂ t h = ∑ θ, β.1 θ * stageDist G s₀ (pt θ) σ₁ σ₂ t h := by
  classical
  intro t
  induction t with
  | zero =>
    intro h
    simp only [stageDist, initHistDist, pt]
    split_ifs <;> simp
  | succ t ih =>
    rintro ⟨h, q⟩
    simp only [stage_succ, ih, sum_mul]
    exact sum_congr rfl fun _ _ => by ring

theorem preP_cP {A B : Type} {t : ℕ} (x : S × A × B) (h : PubHist S A B (t + 1)) : preP (cP x h) = cP x (preP h) :=
  Prod.ext (funext fun k => Fin.cases rfl (fun _ => rfl) k) rfl

theorem preQ_cQ {Θ : Type} {t : ℕ} (x : Θ) (q : PrivHist Θ (t + 1)) : preQ (cQ x q) = cQ x (preQ q) :=
  funext fun k => Fin.cases rfl (fun _ => rfl) k

theorem cur_cQ {Θ : Type} {t : ℕ} (x : Θ) (q : PrivHist Θ t) : cur (cQ x q) = cur q := rfl

theorem fst_cQ {t : ℕ} (x : Θ₁ × Θ₂) (q : PrivHist (Θ₁ × Θ₂) t) :
    (fun k => (cQ x q k).1) = cQ x.1 fun k => (q k).1 := by
  funext k; refine Fin.cases rfl (fun _ => rfl) k

theorem snd_cQ {t : ℕ} (x : Θ₁ × Θ₂) (q : PrivHist (Θ₁ × Θ₂) t) :
    (fun k => (cQ x q k).2) = cQ x.2 fun k => (q k).2 := by
  funext k; refine Fin.cases rfl (fun _ => rfl) k

/-- The law of the play, split after the first stage. -/
theorem stage_split (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (s : S) (θ : Θ₁ × Θ₂)
    (σ₁ : BehavStrat₁ S Θ₁ A₁ A₂) (σ₂ : BehavStrat₂ S Θ₂ A₁ A₂) (x : S × A₁ × A₂) (θ₀ : Θ₁ × Θ₂) :
    ∀ t (h : PubHist S A₁ A₂ t) q,
    stageDist G s (pt θ) σ₁ σ₂ (t + 1) (cP x h, cQ θ₀ q) = if x.1 = s ∧ θ₀ = θ then
      (fst₁ σ₁ s θ.1).1 x.2.1 * (fst₂ σ₂ s θ.2).1 x.2.2 * ∑ s', ∑ θ', (G.T s x.2.1 x.2.2).1 s' *
        (G.K s x.2.1 x.2.2 θ).1 θ' * stageDist G s' (pt θ') (sh₁ σ₁ x θ.1) (sh₂ σ₂ x θ.2) t (h, q) else 0 := by
  intro t
  induction t with
  | zero =>
    intro h q
    obtain ⟨s1, a, b⟩ := x
    have e1 : preP (cP (s1, a, b) h) = ((Fin.elim0, s1) : PubHist S A₁ A₂ 0) := Prod.ext (Subsingleton.elim _ _) rfl
    have e2 : preQ (cQ θ₀ q) = fun _ => θ₀ := by funext k; rw [Fin.fin_one_eq_zero k]; rfl
    have e3 : (cP (s1, a, b) h).1 (Fin.last 0) = (s1, a, b) := rfl
    rw [stage_succ, e1, e2, e3]
    simp only [stageDist, initHistDist, pt, cur_cQ]
    by_cases c : s1 = s
    · by_cases d : θ₀ = θ
      · subst c; subst d
        simp only [and_self, if_true, one_mul]
        rw [sum_eq_single h.2, sum_eq_single (q 0)]
        · simp only [if_true, mul_one]
          show _ * _ * (G.T s1 a b).1 h.2 * (G.K s1 a b θ₀).1 (q 0) = _
          simp only [fst₁, fst₂]; ring
        · intro z _ hz; simp [Ne.symm hz]
        · simp
        · intro z _ hz; simp [Ne.symm hz]
        · simp
      · simp [d]
    · simp [c]
  | succ t ih =>
    intro h q
    have e3 : (cP x h).1 (Fin.last (t + 1)) = h.1 (Fin.last t) := rfl
    rw [stage_succ, preP_cP, preQ_cQ, ih, cur_cQ, cur_cQ, e3]
    split_ifs with c
    · obtain ⟨c1, c2⟩ := c
      subst c2
      simp only [stage_succ, mul_sum, sum_mul, fst_cQ, snd_cQ]
      refine sum_congr rfl fun s' _ => sum_congr rfl fun θ' _ => ?_
      show _ = _ * (_ * (_ * ((σ₁ (t + 1) (cP x (preP h)) _).1 _) * ((σ₂ (t + 1) (cP x (preP h)) _).1 _) * _ * _))
      have e4 : (cP x (preP h)).2 = (preP h).2 := rfl
      have e5 : (cP x h).2 = h.2 := rfl
      rw [e4, e5]; ring
    · simp

theorem sum_cP {t : ℕ} (F : PubHist S A₁ A₂ (t + 1) → ℝ) :
    ∑ h, F h = ∑ x : S × A₁ × A₂, ∑ h : PubHist S A₁ A₂ t, F (cP x h) := by
  let e : (S × A₁ × A₂) × PubHist S A₁ A₂ t ≃ PubHist S A₁ A₂ (t + 1) :=
    { toFun := fun x => cP x.1 x.2
      invFun := fun h => (h.1 0, (Fin.tail h.1, h.2))
      left_inv := fun _ => rfl
      right_inv := fun h => Prod.ext (Fin.cons_self_tail h.1) rfl }
  rw [← Fintype.sum_equiv e (fun x => F (e x)) F fun _ => rfl, Fintype.sum_prod_type]
  rfl

theorem sum_cQ {Θ : Type} [Fintype Θ] {t : ℕ} (F : PrivHist Θ (t + 1) → ℝ) :
    ∑ q, F q = ∑ x : Θ, ∑ q : PrivHist Θ t, F (cQ x q) := by
  let e : Θ × PrivHist Θ t ≃ PrivHist Θ (t + 1) :=
    { toFun := fun x => cQ x.1 x.2
      invFun := fun h => (h 0, Fin.tail h)
      left_inv := fun _ => rfl
      right_inv := fun h => Fin.cons_self_tail h }
  rw [← Fintype.sum_equiv e (fun x => F (e x)) F fun _ => rfl, Fintype.sum_prod_type]
  rfl

/-- Stage payoff `t + 1` as an average of stage payoff `t` in the continuation games. -/
theorem pay_split (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (s : S) (θ : Θ₁ × Θ₂)
    (σ₁ : BehavStrat₁ S Θ₁ A₁ A₂) (σ₂ : BehavStrat₂ S Θ₂ A₁ A₂) (t : ℕ) :
    stagePayoff G s (pt θ) σ₁ σ₂ (t + 1) = ∑ a, ∑ b, (fst₁ σ₁ s θ.1).1 a * (fst₂ σ₂ s θ.2).1 b *
      ∑ s', ∑ θ', (G.T s a b).1 s' * (G.K s a b θ).1 θ' *
        stagePayoff G s' (pt θ') (sh₁ σ₁ (s, a, b) θ.1) (sh₂ σ₂ (s, a, b) θ.2) t := by
  classical
  conv_lhs => unfold stagePayoff
  rw [Fintype.sum_prod_type, sum_cP, Fintype.sum_prod_type, sum_eq_single s]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [sum_cQ]
    have : ∀ h : PubHist S A₁ A₂ t, (∑ θ₀ : Θ₁ × Θ₂, ∑ q : PrivHist (Θ₁ × Θ₂) t, ∑ a₁, ∑ a₂,
        stageDist G s (pt θ) σ₁ σ₂ (t + 1) (cP (s, a, b) h, cQ θ₀ q) *
          (σ₁ (t + 1) (cP (s, a, b) h) fun k => (cQ θ₀ q k).1).1 a₁ *
          (σ₂ (t + 1) (cP (s, a, b) h) fun k => (cQ θ₀ q k).2).1 a₂ *
          G.r (cP (s, a, b) h).2 (cQ θ₀ q ⟨t + 1, Nat.lt_succ_self (t + 1)⟩) a₁ a₂) =
        ∑ q : PrivHist (Θ₁ × Θ₂) t, ∑ a₁, ∑ a₂, ∑ s', ∑ θ', (fst₁ σ₁ s θ.1).1 a * (fst₂ σ₂ s θ.2).1 b *
          ((G.T s a b).1 s' * (G.K s a b θ).1 θ' *
          (stageDist G s' (pt θ') (sh₁ σ₁ (s, a, b) θ.1) (sh₂ σ₂ (s, a, b) θ.2) t (h, q) *
          (sh₁ σ₁ (s, a, b) θ.1 t h fun k => (q k).1).1 a₁ * (sh₂ σ₂ (s, a, b) θ.2 t h fun k => (q k).2).1 a₂ *
          G.r h.2 (cur q) a₁ a₂)) := by
      intro h
      rw [sum_eq_single θ]
      · refine sum_congr rfl fun q _ => sum_congr rfl fun a₁ _ => sum_congr rfl fun a₂ _ => ?_
        rw [stage_split, if_pos ⟨rfl, rfl⟩, fst_cQ, snd_cQ]
        simp only [mul_sum, sum_mul]
        refine sum_congr rfl fun s' _ => sum_congr rfl fun θ' _ => ?_
        show _ * _ * _ * G.r h.2 (cur q) a₁ a₂ = _
        simp only [sh₁, sh₂]; ring
      · intro z _ hz
        refine sum_eq_zero fun q _ => sum_eq_zero fun a₁ _ => sum_eq_zero fun a₂ _ => ?_
        rw [stage_split, if_neg fun c => hz c.2]; simp
      · simp
    refine (sum_congr rfl fun h _ => this h).trans ?_
    unfold stagePayoff
    simp only [Fintype.sum_prod_type (α₁ := PubHist S A₁ A₂ t), mul_sum]
    -- both sides: the same terms, sums over (h, q, a₁, a₂) and (s', θ') exchanged
    simp only [← Fintype.sum_prod_type' (α₁ := S)]
    simp only [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv
      { toFun := fun x => ((x.2.2.2.2.1, x.2.2.2.2.2), x.1, x.2.1, x.2.2.1, x.2.2.2.1)
        invFun := fun y => (y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2, y.1.1, y.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ fun _ => rfl
  · intro z _ hz
    refine sum_eq_zero fun y _ => sum_eq_zero fun h _ => ?_
    rw [sum_cQ]
    refine sum_eq_zero fun θ₀ _ => sum_eq_zero fun q _ => sum_eq_zero fun a₁ _ => sum_eq_zero fun a₂ _ => ?_
    rw [stage_split, if_neg fun c => hz c.1]; simp
  · simp

end ContractingTypeGames

namespace ContractingTypeGames
open EndogenousResamplingUniformValue Finset

variable {S Θ₁ Θ₂ A₁ A₂ : Type} [Fintype S] [Fintype Θ₁] [Fintype Θ₂] [Fintype A₁] [Fintype A₂]

/-! ### Discounted payoffs from a known starting pair -/

theorem pay_prior (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (s₀ : S) (β : ProbDist (Θ₁ × Θ₂))
    (σ₁ : BehavStrat₁ S Θ₁ A₁ A₂) (σ₂ : BehavStrat₂ S Θ₂ A₁ A₂) (t : ℕ) :
    stagePayoff G s₀ β σ₁ σ₂ t = ∑ θ, β.1 θ * stagePayoff G s₀ (pt θ) σ₁ σ₂ t := by
  unfold stagePayoff
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [stage_prior]
  simp only [sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem disc_prior (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (s₀ : S)
    (β : ProbDist (Θ₁ × Θ₂)) (σ₁ : BehavStrat₁ S Θ₁ A₁ A₂) (σ₂ : BehavStrat₂ S Θ₂ A₁ A₂) :
    discountedPayoff G γ s₀ β σ₁ σ₂ = ∑ θ, β.1 θ * discountedPayoff G γ s₀ (pt θ) σ₁ σ₂ := by
  unfold discountedPayoff
  have : ∀ t, γ ^ t * stagePayoff G s₀ β σ₁ σ₂ t = ∑ θ, β.1 θ * (γ ^ t * stagePayoff G s₀ (pt θ) σ₁ σ₂ t) := fun t => by
    rw [pay_prior, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  simp only [this]
  rw [Summable.tsum_finsetSum fun θ _ => (summable_pay G s₀ (pt θ) σ₁ σ₂ h0 h1).mul_left _, mul_sum]
  exact sum_congr rfl fun θ _ => by rw [tsum_mul_left]; ring

theorem pay_zero (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (s : S) (θ : Θ₁ × Θ₂)
    (σ₁ : BehavStrat₁ S Θ₁ A₁ A₂) (σ₂ : BehavStrat₂ S Θ₂ A₁ A₂) :
    stagePayoff G s (pt θ) σ₁ σ₂ 0 = ∑ a, ∑ b, (fst₁ σ₁ s θ.1).1 a * (fst₂ σ₂ s θ.2).1 b * G.r s θ a b := by
  classical
  unfold stagePayoff
  rw [sum_eq_single ((Fin.elim0, s), fun _ => θ)]
  · refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [stageDist, initHistDist, pt, if_true, one_mul]
    rfl
  · rintro ⟨⟨h, s'⟩, q⟩ _ hne
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
    have : stageDist G s (pt θ) σ₁ σ₂ 0 ((h, s'), q) = 0 := by
      simp only [stageDist, initHistDist, pt]
      by_cases c : s' = s
      · rw [if_pos c]
        refine if_neg fun d => hne ?_
        refine Prod.ext (Prod.ext (Subsingleton.elim _ _) c) (funext fun k => ?_)
        rw [Fin.fin_one_eq_zero k]; exact d
      · rw [if_neg c]
    rw [this]; ring
  · simp

theorem disc_split (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (s : S) (θ : Θ₁ × Θ₂)
    (σ₁ : BehavStrat₁ S Θ₁ A₁ A₂) (σ₂ : BehavStrat₂ S Θ₂ A₁ A₂) :
    discountedPayoff G γ s (pt θ) σ₁ σ₂ = ∑ a, ∑ b, (fst₁ σ₁ s θ.1).1 a * (fst₂ σ₂ s θ.2).1 b *
      ((1 - γ) * G.r s θ a b + ∑ s', ∑ θ', (G.T s a b).1 s' * (G.K s a b θ).1 θ' *
        (γ * discountedPayoff G γ s' (pt θ') (sh₁ σ₁ (s, a, b) θ.1) (sh₂ σ₂ (s, a, b) θ.2))) := by
  have key : ∑' t, γ ^ (t + 1) * stagePayoff G s (pt θ) σ₁ σ₂ (t + 1) =
      ∑ a, ∑ b, (fst₁ σ₁ s θ.1).1 a * (fst₂ σ₂ s θ.2).1 b * ∑ s', ∑ θ', (G.T s a b).1 s' * (G.K s a b θ).1 θ' *
        (γ * ∑' t, γ ^ t * stagePayoff G s' (pt θ') (sh₁ σ₁ (s, a, b) θ.1) (sh₂ σ₂ (s, a, b) θ.2) t) := by
    have sm := fun s' θ' a b => (summable_pay G s' (pt θ') (sh₁ σ₁ (s, a, b) θ.1) (sh₂ σ₂ (s, a, b) θ.2) h0 h1)
    refine HasSum.tsum_eq ?_
    have := hasSum_sum (s := univ) fun a _ => hasSum_sum (s := univ) fun b _ =>
      (hasSum_sum (s := univ) fun s' _ => hasSum_sum (s := univ) fun θ' _ =>
        ((sm s' θ' a b).hasSum.mul_left γ).mul_left ((G.T s a b).1 s' * (G.K s a b θ).1 θ')).mul_left
          ((fst₁ σ₁ s θ.1).1 a * (fst₂ σ₂ s θ.2).1 b)
    refine this.congr_fun ?_ |> fun h => h
    intro t
    rw [pay_split]
    simp only [mul_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring
  conv_lhs => unfold discountedPayoff
  rw [(summable_pay G s (pt θ) σ₁ σ₂ h0 h1).tsum_eq_zero_add, key, pay_zero, pow_zero, one_mul, mul_add, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  unfold discountedPayoff
  simp only [mul_add, mul_sum]
  congr 1
  · ring
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-! ### Payoff of `H` stages with stage weights `c` and a final payment `f` -/

noncomputable def Ev (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) : ℕ → (ℕ → ℝ) → (S → ℝ) → S → Θ₁ × Θ₂ →
    BehavStrat₁ S Θ₁ A₁ A₂ → BehavStrat₂ S Θ₂ A₁ A₂ → ℝ
  | 0, _, f, s, _, _, _ => f s
  | H + 1, c, f, s, θ, σ₁, σ₂ => ∑ a, ∑ b, (fst₁ σ₁ s θ.1).1 a * (fst₂ σ₂ s θ.2).1 b *
      (c 0 * G.r s θ a b + ∑ s', ∑ θ', (G.T s a b).1 s' * (G.K s a b θ).1 θ' *
        Ev G H (fun t => c (t + 1)) f s' θ' (sh₁ σ₁ (s, a, b) θ.1) (sh₂ σ₂ (s, a, b) θ.2))

/-- First state of a public history. -/
def hd {A B : Type} : ∀ t, PubHist S A B t → S
  | 0, h => h.2
  | _ + 1, h => (h.1 0).1

def tP {A B : Type} {t : ℕ} (h : PubHist S A B (t + 1)) : PubHist S A B t := (Fin.tail h.1, h.2)
def tQ {Θ : Type} {t : ℕ} (q : PrivHist Θ (t + 1)) : PrivHist Θ t := Fin.tail q

/-- Play `σ` for `H` stages, then `c s'` from the state `s'` reached, using only later data. -/
def cat : ℕ → BehavStrat₁ S Θ₁ A₁ A₂ → (S → BehavStrat₁ S Θ₁ A₁ A₂) → BehavStrat₁ S Θ₁ A₁ A₂
  | 0, _, c => fun t h p => c (hd t h) t h p
  | H + 1, σ, c => fun t => match t with
    | 0 => σ 0
    | t + 1 => fun h p => cat H (sh₁ σ (h.1 0) (p 0)) c t (tP h) (tQ p)

theorem cat_lower (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1)
    (c : S → BehavStrat₁ S Θ₁ A₁ A₂) (g : S → ℝ)
    (hc : ∀ s θ τ, g s ≤ discountedPayoff G γ s (pt θ) (c s) τ) : ∀ H (k : ℝ), 0 ≤ k → ∀ s θ σ τ,
    Ev G H (fun t => k * ((1 - γ) * γ ^ t)) (fun s => k * (γ ^ H * g s)) s θ σ τ ≤
      k * discountedPayoff G γ s (pt θ) (cat H σ c) τ := by
  intro H
  induction H with
  | zero =>
    intro k hk s θ σ τ
    have : discountedPayoff G γ s (pt θ) (cat 0 σ c) τ = discountedPayoff G γ s (pt θ) (c s) τ := by
      rw [disc_split G h0 h1, disc_split G h0 h1]; rfl
    rw [this]
    simp only [Ev, pow_zero, one_mul]
    exact mul_le_mul_of_nonneg_left (hc s θ τ) hk
  | succ H ih =>
    intro k hk s θ σ τ
    rw [disc_split G h0 h1]
    simp only [Ev, mul_sum]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    have p0 := mul_nonneg ((fst₁ σ s θ.1).2.1 a) ((fst₂ τ s θ.2).2.1 b)
    conv_rhs => rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ p0
    simp only [mul_add, mul_sum, pow_zero, mul_one]
    refine add_le_add (le_of_eq (by ring)) (sum_le_sum fun s' _ => sum_le_sum fun θ' _ => ?_)
    have w := mul_nonneg ((G.T s a b).2.1 s') ((G.K s a b θ).2.1 θ')
    have := mul_le_mul_of_nonneg_left (ih (k * γ) (mul_nonneg hk h0) s' θ' (sh₁ σ (s, a, b) θ.1) (sh₂ τ (s, a, b) θ.2)) w
    have e1 : (fun t => k * ((1 - γ) * γ ^ (t + 1))) = fun t => k * γ * ((1 - γ) * γ ^ t) := by
      funext t; ring
    have e2 : (fun s => k * (γ ^ (H + 1) * g s)) = fun s => k * γ * (γ ^ H * g s) := by funext s; ring
    rw [e1, e2]
    refine this.trans (le_of_eq ?_)
    show _ * _ * (k * γ * discountedPayoff G γ s' (pt θ') (cat H (sh₁ σ (s, a, b) θ.1) c) _) =
      k * (_ * _ * (γ * discountedPayoff G γ s' (pt θ') (cat H (sh₁ σ (s, a, b) θ.1) c) _))
    ring

/-! ### Mixtures of finitely many strategies of player 1 -/

theorem Ev_congr (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (H c f) (s : S) (θ : Θ₁ × Θ₂) {σ σ' : BehavStrat₁ S Θ₁ A₁ A₂}
    (h : ∀ t h p, hd t h = s → p 0 = θ.1 → σ t h p = σ' t h p) (τ : BehavStrat₂ S Θ₂ A₁ A₂) :
    Ev G H c f s θ σ τ = Ev G H c f s θ σ' τ := by
  cases H with
  | zero => rfl
  | succ H =>
    have e1 : fst₁ σ s θ.1 = fst₁ σ' s θ.1 := h 0 _ _ rfl rfl
    have e2 : ∀ a b, sh₁ σ (s, a, b) θ.1 = sh₁ σ' (s, a, b) θ.1 := fun a b =>
      funext fun t => funext fun h' => funext fun p => h (t + 1) _ _ rfl rfl
    simp only [Ev, e1, e2]

/-- First action law `p`, then `ρ a b s' θ'` after actions `a, b`, next state `s'`, next own type `θ'`. -/
def glue (p : ProbDist A₁) (ρ : A₁ → A₂ → S → Θ₁ → BehavStrat₁ S Θ₁ A₁ A₂) : BehavStrat₁ S Θ₁ A₁ A₂ := fun t =>
  match t with
  | 0 => fun _ _ => p
  | t + 1 => fun h q => ρ (h.1 0).2.1 (h.1 0).2.2 (hd t (tP h)) (tQ q 0) t (tP h) (tQ q)

theorem mix₁ (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {I : Type} [Fintype I] [Nonempty I] : ∀ H (s : S) (θ₁ : Θ₁) (w : I → ℝ)
    (_ : ∀ i, 0 ≤ w i) (σ : I → BehavStrat₁ S Θ₁ A₁ A₂), ∃ σ' : BehavStrat₁ S Θ₁ A₁ A₂, ∀ c f θ₂ τ,
      (∑ i, w i) * Ev G H c f s (θ₁, θ₂) σ' τ = ∑ i, w i * Ev G H c f s (θ₁, θ₂) (σ i) τ := by
  classical
  intro H
  induction H with
  | zero => intro s θ₁ w _ σ; exact ⟨σ (Classical.arbitrary I), fun c f θ₂ τ => by simp only [Ev, sum_mul]⟩
  | succ H ih =>
    intro s θ₁ w hw σ
    by_cases W : ∑ i, w i = 0
    · have z := (sum_eq_zero_iff_of_nonneg fun i _ => hw i).1 W
      exact ⟨σ (Classical.arbitrary I), fun c f θ₂ τ => by
        rw [W, zero_mul]; exact (sum_eq_zero fun i hi => by rw [z i hi, zero_mul]).symm⟩
    · have W0 : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw i
      let p : ProbDist A₁ := ⟨fun a => (∑ i, w i * (fst₁ (σ i) s θ₁).1 a) / ∑ i, w i,
        fun a => div_nonneg (sum_nonneg fun i _ => mul_nonneg (hw i) ((fst₁ (σ i) s θ₁).2.1 a)) W0, by
          rw [← sum_div, sum_comm]; simp only [← mul_sum, (fst₁ _ _ _).2.2, mul_one]; exact div_self W⟩
      have hp : ∀ a, (∑ i, w i) * p.1 a = ∑ i, w i * (fst₁ (σ i) s θ₁).1 a := fun a => mul_div_cancel₀ _ W
      choose ρ hρ using fun a b s' θ' => ih s' θ' (fun i => w i * (fst₁ (σ i) s θ₁).1 a)
        (fun i => mul_nonneg (hw i) ((fst₁ (σ i) s θ₁).2.1 a)) (fun i => sh₁ (σ i) (s, a, b) θ₁)
      refine ⟨glue p ρ, fun c f θ₂ τ => ?_⟩
      have e : ∀ a b c s' θ', Ev G H c f s' θ' (sh₁ (glue p ρ) (s, a, b) θ₁) (sh₂ τ (s, a, b) θ₂) =
          Ev G H c f s' θ' (ρ a b s' θ'.1) (sh₂ τ (s, a, b) θ₂) := fun a b c s' θ' =>
        Ev_congr G H c f s' θ' (fun t h q h1 h2 => by
          show ρ a b (hd t h) (q 0) t h q = _
          rw [h1, h2]) _
      have cell : ∀ a b, (∑ i, w i) * (p.1 a * (fst₂ τ s θ₂).1 b * (c 0 * G.r s (θ₁, θ₂) a b + ∑ s', ∑ θ',
          (G.T s a b).1 s' * (G.K s a b (θ₁, θ₂)).1 θ' *
            Ev G H (fun t => c (t + 1)) f s' θ' (ρ a b s' θ'.1) (sh₂ τ (s, a, b) θ₂))) =
          ∑ i, w i * ((fst₁ (σ i) s θ₁).1 a * (fst₂ τ s θ₂).1 b * (c 0 * G.r s (θ₁, θ₂) a b + ∑ s', ∑ θ',
          (G.T s a b).1 s' * (G.K s a b (θ₁, θ₂)).1 θ' *
            Ev G H (fun t => c (t + 1)) f s' θ' (sh₁ (σ i) (s, a, b) θ₁) (sh₂ τ (s, a, b) θ₂))) := fun a b => by
        have h1 : (∑ i, w i * (fst₁ (σ i) s θ₁).1 a) * (∑ s', ∑ θ', (G.T s a b).1 s' * (G.K s a b (θ₁, θ₂)).1 θ' *
            Ev G H (fun t => c (t + 1)) f s' θ' (ρ a b s' θ'.1) (sh₂ τ (s, a, b) θ₂)) =
            ∑ i, (w i * (fst₁ (σ i) s θ₁).1 a) * ∑ s', ∑ θ', (G.T s a b).1 s' * (G.K s a b (θ₁, θ₂)).1 θ' *
              Ev G H (fun t => c (t + 1)) f s' θ' (sh₁ (σ i) (s, a, b) θ₁) (sh₂ τ (s, a, b) θ₂) := by
          rw [mul_sum]
          simp only [mul_sum (s := (univ : Finset S))]
          conv_rhs => rw [sum_comm]
          refine sum_congr rfl fun s' _ => ?_
          simp only [mul_sum (s := (univ : Finset (Θ₁ × Θ₂)))]
          conv_rhs => rw [sum_comm]
          refine sum_congr rfl fun θ' _ => ?_
          rw [mul_left_comm, hρ a b s' θ'.1 (fun t => c (t + 1)) f θ'.2 (sh₂ τ (s, a, b) θ₂), mul_sum]
          exact sum_congr rfl fun _ _ => by ring
        generalize (∑ s', ∑ θ', (G.T s a b).1 s' * (G.K s a b (θ₁, θ₂)).1 θ' *
            Ev G H (fun t => c (t + 1)) f s' θ' (ρ a b s' θ'.1) (sh₂ τ (s, a, b) θ₂)) = X at h1 ⊢
        rw [show ∀ W P t C : ℝ, W * (P * t * (C + X)) = W * P * (t * C) + t * (W * P * X) from fun _ _ _ _ => by ring,
          hp, h1, sum_mul, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      simp only [Ev, e]
      show (∑ i, w i) * ∑ a, ∑ b, p.1 a * _ * _ = _
      simp only [mul_sum (s := (univ : Finset A₁)), mul_sum (s := (univ : Finset A₂))]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun b _ => cell a b

end ContractingTypeGames

namespace ContractingTypeGames
open EndogenousResamplingUniformValue Finset

/-- Marginal of a product law on a finite function space. -/
theorem prod_marg {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] (p : X → Y → ℝ) (hp : ∀ x, ∑ y, p x y = 1) (x₀ : X) (F : Y → ℝ) :
    ∑ f : X → Y, (∏ x, p x (f x)) * F (f x₀) = ∑ y, p x₀ y * F y := by
  have h := (Fintype.prod_sum (fun x y => p x y * if x = x₀ then F y else 1)).symm
  have e : ∀ f : X → Y, ∏ x, (p x (f x) * if x = x₀ then F (f x) else 1) = (∏ x, p x (f x)) * F (f x₀) := fun f => by
    rw [prod_mul_distrib]; simp
  simp only [e] at h
  rw [h, prod_eq_single x₀]
  · simp
  · intro x _ hx; simp [hx, hp]
  · simp

theorem prod_mass {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] (p : X → Y → ℝ) (hp : ∀ x, ∑ y, p x y = 1) :
    ∑ f : X → Y, ∏ x, p x (f x) = 1 := by
  rw [← Fintype.prod_sum]; simp [hp]

/-- Deterministic plans for `H` stages that remember the public records and the own types. -/
def Plan (S A B Θ C : Type) : ℕ → Type
  | 0 => Unit
  | H + 1 => (S × Θ → C) × ((S × A × B) × Θ → Plan S A B Θ C H)

noncomputable instance instFintypePlan {S A B Θ C : Type} [Fintype S] [Fintype A] [Fintype B] [Fintype Θ] [Fintype C] :
    ∀ H, Fintype (Plan S A B Θ C H)
  | 0 => inferInstanceAs (Fintype Unit)
  | H + 1 => by
    haveI := instFintypePlan (S := S) (A := A) (B := B) (Θ := Θ) (C := C) H
    exact inferInstanceAs (Fintype ((S × Θ → C) × ((S × A × B) × Θ → Plan S A B Θ C H)))

instance instNonemptyPlan {S A B Θ C : Type} [Nonempty C] : ∀ H, Nonempty (Plan S A B Θ C H)
  | 0 => inferInstanceAs (Nonempty Unit)
  | H + 1 => by
    have := instNonemptyPlan (S := S) (A := A) (B := B) (Θ := Θ) (C := C) H
    exact inferInstanceAs (Nonempty ((S × Θ → C) × ((S × A × B) × Θ → Plan S A B Θ C H)))

variable {S Θ₁ Θ₂ A₁ A₂ : Type} [Fintype S] [Fintype Θ₁] [Fintype Θ₂] [Fintype A₁] [Fintype A₂]

/-- A plan as a behaviour strategy; after `H` stages it plays a fixed action. -/
noncomputable def ext [Nonempty A₂] : ∀ H, Plan S A₁ A₂ Θ₂ A₂ H → BehavStrat₂ S Θ₂ A₁ A₂
  | 0, _ => fun _ _ _ => pt (Classical.arbitrary A₂)
  | H + 1, π => fun t => match t with
    | 0 => fun h p => pt (π.1 (h.2, p 0))
    | t + 1 => fun h p => ext H (π.2 (h.1 0, p 0)) t (tP h) (tQ p)

/-- Weight of a plan under a behaviour strategy. -/
noncomputable def wt : ∀ H, BehavStrat₂ S Θ₂ A₁ A₂ → Plan S A₁ A₂ Θ₂ A₂ H → ℝ
  | 0, _, _ => 1
  | H + 1, τ, π => (∏ x, (fst₂ τ x.1 x.2).1 (π.1 x)) * ∏ x, wt H (sh₂ τ x.1 x.2) (π.2 x)

theorem wt_nonneg : ∀ H (τ : BehavStrat₂ S Θ₂ A₁ A₂) π, 0 ≤ wt H τ π
  | 0, _, _ => zero_le_one
  | H + 1, τ, _ => mul_nonneg (prod_nonneg fun x _ => (fst₂ τ x.1 x.2).2.1 _) (prod_nonneg fun _ _ => wt_nonneg H _ _)

theorem sum_plan {H : ℕ} (F : (S × Θ₂ → A₂) → ((S × A₁ × A₂) × Θ₂ → Plan S A₁ A₂ Θ₂ A₂ H) → ℝ) :
    ∑ π : Plan S A₁ A₂ Θ₂ A₂ (H + 1), F π.1 π.2 = ∑ f, ∑ g, F f g :=
  Fintype.sum_prod_type (fun π : (S × Θ₂ → A₂) × ((S × A₁ × A₂) × Θ₂ → Plan S A₁ A₂ Θ₂ A₂ H) => F π.1 π.2)

theorem wt_sum : ∀ H (τ : BehavStrat₂ S Θ₂ A₁ A₂), ∑ π, wt H τ π = 1
  | 0, _ => by
    show ∑ _π : Unit, (1 : ℝ) = 1
    simp
  | H + 1, τ => by
    show ∑ π : Plan S A₁ A₂ Θ₂ A₂ (H + 1), (∏ x, (fst₂ τ x.1 x.2).1 (π.1 x)) * ∏ x, wt H (sh₂ τ x.1 x.2) (π.2 x) = 1
    rw [sum_plan fun f g => (∏ x, (fst₂ τ x.1 x.2).1 (f x)) * ∏ x, wt H (sh₂ τ x.1 x.2) (g x)]
    simp only [← mul_sum]
    rw [prod_mass (fun (x : (S × A₁ × A₂) × Θ₂) π => wt H (sh₂ τ x.1 x.2) π) fun x => wt_sum H _]
    simp only [mul_one]
    exact prod_mass (fun (x : S × Θ₂) c => (fst₂ τ x.1 x.2).1 c) fun x => (fst₂ τ x.1 x.2).2.2

/-- Every behaviour strategy of player 2 is, for `H` stages, a mixture of plans. -/
theorem Ev_plan [Nonempty A₂] (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) : ∀ H (c : ℕ → ℝ) (f : S → ℝ) (s : S) (θ : Θ₁ × Θ₂)
    (σ : BehavStrat₁ S Θ₁ A₁ A₂) (τ : BehavStrat₂ S Θ₂ A₁ A₂),
    Ev G H c f s θ σ τ = ∑ π, wt H τ π * Ev G H c f s θ σ (ext H π) := by
  intro H
  induction H with
  | zero =>
    intro c f s θ σ τ
    show f s = ∑ _π : Unit, 1 * f s
    simp
  | succ H ih =>
    intro c f s θ σ τ
    have e : ∀ π : Plan S A₁ A₂ Θ₂ A₂ (H + 1), Ev G (H + 1) c f s θ σ (ext (H + 1) π) =
        ∑ a, ∑ b, (fst₁ σ s θ.1).1 a * (if b = π.1 (s, θ.2) then 1 else 0) *
          (c 0 * G.r s θ a b + ∑ s', ∑ θ', (G.T s a b).1 s' * (G.K s a b θ).1 θ' *
            Ev G H (fun t => c (t + 1)) f s' θ' (sh₁ σ (s, a, b) θ.1) (ext H (π.2 ((s, a, b), θ.2)))) := fun _ => rfl
    simp only [e]
    show _ = ∑ π : Plan S A₁ A₂ Θ₂ A₂ (H + 1), ((∏ x, (fst₂ τ x.1 x.2).1 (π.1 x)) * ∏ x, wt H (sh₂ τ x.1 x.2) (π.2 x)) * _
    rw [sum_plan fun p g => ((∏ x, (fst₂ τ x.1 x.2).1 (p x)) * ∏ x, wt H (sh₂ τ x.1 x.2) (g x)) *
      ∑ a, ∑ b, (fst₁ σ s θ.1).1 a * (if b = p (s, θ.2) then 1 else 0) *
          (c 0 * G.r s θ a b + ∑ s', ∑ θ', (G.T s a b).1 s' * (G.K s a b θ).1 θ' *
            Ev G H (fun t => c (t + 1)) f s' θ' (sh₁ σ (s, a, b) θ.1) (ext H (g ((s, a, b), θ.2))))]
    -- average over the continuation plans
    have inner : ∀ a b, ∑ g : (S × A₁ × A₂) × Θ₂ → Plan S A₁ A₂ Θ₂ A₂ H, (∏ x, wt H (sh₂ τ x.1 x.2) (g x)) *
        (c 0 * G.r s θ a b + ∑ s', ∑ θ', (G.T s a b).1 s' * (G.K s a b θ).1 θ' *
            Ev G H (fun t => c (t + 1)) f s' θ' (sh₁ σ (s, a, b) θ.1) (ext H (g ((s, a, b), θ.2)))) =
        c 0 * G.r s θ a b + ∑ s', ∑ θ', (G.T s a b).1 s' * (G.K s a b θ).1 θ' *
            Ev G H (fun t => c (t + 1)) f s' θ' (sh₁ σ (s, a, b) θ.1) (sh₂ τ (s, a, b) θ.2) := fun a b => by
      rw [prod_marg (fun x π => wt H (sh₂ τ x.1 x.2) π) (fun x => wt_sum H _) ((s, a, b), θ.2)
        (fun π => c 0 * G.r s θ a b + ∑ s', ∑ θ', (G.T s a b).1 s' * (G.K s a b θ).1 θ' *
            Ev G H (fun t => c (t + 1)) f s' θ' (sh₁ σ (s, a, b) θ.1) (ext H π))]
      simp only [mul_add, sum_add_distrib]
      rw [← sum_mul, wt_sum, one_mul]
      congr 1
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun s' _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun θ' _ => ?_
      rw [ih _ f s' θ' _ (sh₂ τ (s, a, b) θ.2), mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    have mid : ∀ p : S × Θ₂ → A₂, ∑ g : (S × A₁ × A₂) × Θ₂ → Plan S A₁ A₂ Θ₂ A₂ H,
        ((∏ x, (fst₂ τ x.1 x.2).1 (p x)) * ∏ x, wt H (sh₂ τ x.1 x.2) (g x)) *
        ∑ a, ∑ b, (fst₁ σ s θ.1).1 a * (if b = p (s, θ.2) then 1 else 0) *
          (c 0 * G.r s θ a b + ∑ s', ∑ θ', (G.T s a b).1 s' * (G.K s a b θ).1 θ' *
            Ev G H (fun t => c (t + 1)) f s' θ' (sh₁ σ (s, a, b) θ.1) (ext H (g ((s, a, b), θ.2)))) =
        (∏ x, (fst₂ τ x.1 x.2).1 (p x)) * ∑ a, ∑ b, (fst₁ σ s θ.1).1 a * (if b = p (s, θ.2) then 1 else 0) *
          (c 0 * G.r s θ a b + ∑ s', ∑ θ', (G.T s a b).1 s' * (G.K s a b θ).1 θ' *
            Ev G H (fun t => c (t + 1)) f s' θ' (sh₁ σ (s, a, b) θ.1) (sh₂ τ (s, a, b) θ.2)) := fun p => by
      simp only [mul_assoc (∏ x, (fst₂ τ x.1 x.2).1 (p x)), ← mul_sum]
      congr 1
      simp only [mul_sum (s := (univ : Finset A₁)), mul_sum (s := (univ : Finset A₂))]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [← inner a b, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp only [mid]
    rw [prod_marg (fun x c => (fst₂ τ x.1 x.2).1 c) (fun x => (fst₂ τ x.1 x.2).2.2) (s, θ.2) (fun b' =>
      ∑ a, ∑ b, (fst₁ σ s θ.1).1 a * (if b = b' then 1 else 0) *
          (c 0 * G.r s θ a b + ∑ s', ∑ θ', (G.T s a b).1 s' * (G.K s a b θ).1 θ' *
            Ev G H (fun t => c (t + 1)) f s' θ' (sh₁ σ (s, a, b) θ.1) (sh₂ τ (s, a, b) θ.2)))]
    simp only [Ev, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, sum_ite_eq', mem_univ, if_true]
    simp only [mul_sum (s := (univ : Finset A₁))]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-! ### Exchanging the players -/

theorem Ev_swap (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) : ∀ H (c : ℕ → ℝ) (f : S → ℝ) (s : S) (θ : Θ₁ × Θ₂)
    (σ : BehavStrat₁ S Θ₁ A₁ A₂) (τ : BehavStrat₂ S Θ₂ A₁ A₂),
    Ev (swG G) H c (fun s => -f s) s θ.swap (sw₂ τ) (sw₁ σ) = -Ev G H c f s θ σ τ := by
  intro H
  induction H with
  | zero => intros; rfl
  | succ H ih =>
    intro c f s θ σ τ
    have fp : ∀ (k : S × A₁ × A₂) t (h : PubHist S A₂ A₁ t), swP (cP (k.1, k.2.2, k.2.1) h) = cP k (swP h) :=
      fun k t h => Prod.ext (funext fun i => Fin.cases rfl (fun _ => rfl) i) rfl
    have f0 : ∀ s, swP ((Fin.elim0, s) : PubHist S A₂ A₁ 0) = (Fin.elim0, s) := fun s =>
      Prod.ext (Subsingleton.elim _ _) rfl
    have a1 : fst₁ (sw₂ τ) s θ.2 = fst₂ τ s θ.2 := by
      show τ 0 (swP _) _ = _; rw [f0]; rfl
    have a2 : fst₂ (sw₁ σ) s θ.1 = fst₁ σ s θ.1 := by
      show σ 0 (swP _) _ = _; rw [f0]; rfl
    have b1 : ∀ a b, sh₁ (sw₂ τ) (s, b, a) θ.2 = sw₂ (sh₂ τ (s, a, b) θ.2) := fun a b => by
      funext t h q; show τ _ (swP _) _ = τ _ _ _; rw [fp (s, a, b)]
    have b2 : ∀ a b, sh₂ (sw₁ σ) (s, b, a) θ.1 = sw₁ (sh₁ σ (s, a, b) θ.1) := fun a b => by
      funext t h q; show σ _ (swP _) _ = σ _ _ _; rw [fp (s, a, b)]
    simp only [Ev, Prod.fst_swap, Prod.snd_swap, a1, a2, b1, b2]
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun b _ => ?_
    have k : ∀ s', ∑ θ' : Θ₂ × Θ₁, ((swG G).T s b a).1 s' * ((swG G).K s b a θ.swap).1 θ' *
        Ev (swG G) H (fun t => c (t + 1)) (fun s => -f s) s' θ' (sw₂ (sh₂ τ (s, a, b) θ.2)) (sw₁ (sh₁ σ (s, a, b) θ.1)) =
        -∑ θ' : Θ₁ × Θ₂, (G.T s a b).1 s' * (G.K s a b θ).1 θ' *
          Ev G H (fun t => c (t + 1)) f s' θ' (sh₁ σ (s, a, b) θ.1) (sh₂ τ (s, a, b) θ.2) := fun s' => by
      rw [← sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.prodComm Θ₂ Θ₁) _ _ fun θ' => ?_
      have := ih (fun t => c (t + 1)) f s' θ'.swap (sh₁ σ (s, a, b) θ.1) (sh₂ τ (s, a, b) θ.2)
      rw [Prod.swap_swap] at this
      rw [this]
      show (G.T s a b).1 s' * (G.K s a b θ).1 θ'.swap * _ = -((G.T s a b).1 s' * (G.K s a b θ).1 θ'.swap * _)
      rw [mul_neg]; rfl
    simp only [k, sum_neg_distrib]
    show _ * _ * (c 0 * -G.r s θ a b + _) = _
    ring

end ContractingTypeGames

namespace ContractingTypeGames
open EndogenousResamplingUniformValue Finset
variable {S Θ₁ Θ₂ A₁ A₂ : Type} [Fintype S] [Fintype Θ₁] [Fintype Θ₂] [Fintype A₁] [Fintype A₂]

theorem mass2 {X Y : Type} [Fintype X] [Fintype Y] (p : ProbDist X) (q : ProbDist Y) (K : ℝ) :
    ∑ a, ∑ b, p.1 a * q.1 b * K = K := by
  simp only [← sum_mul, ← mul_sum, q.2.2, mul_one, p.2.2, one_mul]

theorem Ev_lin (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (a b : ℝ) : ∀ H (c c' : ℕ → ℝ) (f f' : S → ℝ) (s : S) (θ : Θ₁ × Θ₂)
    (σ : BehavStrat₁ S Θ₁ A₁ A₂) (τ : BehavStrat₂ S Θ₂ A₁ A₂),
    Ev G H (fun t => a * c t + b * c' t) (fun s => a * f s + b * f' s) s θ σ τ =
      a * Ev G H c f s θ σ τ + b * Ev G H c' f' s θ σ τ := by
  intro H
  induction H with
  | zero => intros; rfl
  | succ H ih =>
    intro c c' f f' s θ σ τ
    simp only [Ev]
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    have := fun s' θ' => ih (fun t => c (t + 1)) (fun t => c' (t + 1)) f f' s' θ' (sh₁ σ (s, x, y) θ.1) (sh₂ τ (s, x, y) θ.2)
    simp only [this]
    have k : ∀ E E' : S → Θ₁ × Θ₂ → ℝ, ∑ s', ∑ θ', (G.T s x y).1 s' * (G.K s x y θ).1 θ' * (a * E s' θ' + b * E' s' θ') =
        a * (∑ s', ∑ θ', (G.T s x y).1 s' * (G.K s x y θ).1 θ' * E s' θ') +
        b * (∑ s', ∑ θ', (G.T s x y).1 s' * (G.K s x y θ).1 θ' * E' s' θ') := fun E E' => by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [k]; ring

theorem Ev_zero (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (H) (s : S) (θ : Θ₁ × Θ₂)
    (σ : BehavStrat₁ S Θ₁ A₁ A₂) (τ : BehavStrat₂ S Θ₂ A₁ A₂) : Ev G H (fun _ => 0) (fun _ => 0) s θ σ τ = 0 := by
  simpa using Ev_lin G 0 0 H (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) s θ σ τ

theorem Ev_one (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) : ∀ H (s : S) (θ : Θ₁ × Θ₂)
    (σ : BehavStrat₁ S Θ₁ A₁ A₂) (τ : BehavStrat₂ S Θ₂ A₁ A₂), Ev G H (fun _ => 0) (fun _ => 1) s θ σ τ = 1 := by
  intro H
  induction H with
  | zero => intros; rfl
  | succ H ih =>
    intro s θ σ τ
    simp only [Ev, ih, zero_mul, zero_add, mass2]

theorem Ev_state (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (H) (f : S → ℝ) (s : S) (θ : Θ₁ × Θ₂)
    (σ : BehavStrat₁ S Θ₁ A₁ A₂) (τ : BehavStrat₂ S Θ₂ A₁ A₂) :
    Ev G H (fun _ => 0) f s θ σ τ = ∑ x, f x * Ev G H (fun _ => 0) (fun y => if y = x then 1 else 0) s θ σ τ := by
  have h : ∀ F : Finset S, Ev G H (fun _ => 0) (fun y => ∑ x ∈ F, f x * if y = x then 1 else 0) s θ σ τ =
      ∑ x ∈ F, f x * Ev G H (fun _ => 0) (fun y => if y = x then 1 else 0) s θ σ τ := fun F => by
    induction F using Finset.induction_on with
    | empty => simpa using Ev_zero G H s θ σ τ
    | insert x F hx ih =>
      have := Ev_lin G (f x) 1 H (fun _ => 0) (fun _ => 0) (fun y => if y = x then 1 else 0)
        (fun y => ∑ x ∈ F, f x * if y = x then 1 else 0) s θ σ τ
      simp only [sum_insert hx, ← ih]
      simpa only [mul_zero, add_zero, one_mul] using this
  rw [← h univ]
  congr 1
  funext y; simp

theorem Ev_le (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (δ : ℝ) : ∀ H (c c' : ℕ → ℝ) (f f' : S → ℝ) (_ : ∀ s, f s ≤ f' s + δ)
    (s : S) (θ : Θ₁ × Θ₂) (σ : BehavStrat₁ S Θ₁ A₁ A₂) (τ : BehavStrat₂ S Θ₂ A₁ A₂),
    Ev G H c f s θ σ τ ≤ Ev G H c' f' s θ σ τ + (∑ t ∈ range H, |c t - c' t| + δ) := by
  intro H
  induction H with
  | zero => intro c c' f f' h s θ σ τ; simpa [Ev] using h s
  | succ H ih =>
    intro c c' f f' h s θ σ τ
    rw [sum_range_succ', ← mass2 (fst₁ σ s θ.1) (fst₂ τ s θ.2) (∑ t ∈ range H, |c (t + 1) - c' (t + 1)| + |c 0 - c' 0| + δ)]
    simp only [Ev]
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ((fst₁ σ s θ.1).2.1 x) ((fst₂ τ s θ.2).2.1 y))
    have r : c 0 * G.r s θ x y ≤ c' 0 * G.r s θ x y + |c 0 - c' 0| := by
      have : (c 0 - c' 0) * G.r s θ x y ≤ |c 0 - c' 0| := (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (G.r_bound _ _ _ _))
      linarith
    have k : ∑ s', ∑ θ', (G.T s x y).1 s' * (G.K s x y θ).1 θ' *
          Ev G H (fun t => c (t + 1)) f s' θ' (sh₁ σ (s, x, y) θ.1) (sh₂ τ (s, x, y) θ.2) ≤
        ∑ s', ∑ θ', (G.T s x y).1 s' * (G.K s x y θ).1 θ' *
          Ev G H (fun t => c' (t + 1)) f' s' θ' (sh₁ σ (s, x, y) θ.1) (sh₂ τ (s, x, y) θ.2) +
          (∑ t ∈ range H, |c (t + 1) - c' (t + 1)| + δ) := by
      rw [← mass2 (G.T s x y) (G.K s x y θ) (∑ t ∈ range H, |c (t + 1) - c' (t + 1)| + δ), ← sum_add_distrib]
      refine sum_le_sum fun s' _ => ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun θ' _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (ih (fun t => c (t + 1)) (fun t => c' (t + 1)) f f' h s' θ' _ _)
        (mul_nonneg ((G.T s x y).2.1 s') ((G.K s x y θ).2.1 θ'))
    linarith

/-- One strategy matches a mixture, from every pair of types. -/
theorem mix_all (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {I : Type} [Fintype I] [Nonempty I] (H) (s : S) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (σ : I → BehavStrat₁ S Θ₁ A₁ A₂) : ∃ σ' : BehavStrat₁ S Θ₁ A₁ A₂, ∀ c f θ τ,
      (∑ i, w i) * Ev G H c f s θ σ' τ = ∑ i, w i * Ev G H c f s θ (σ i) τ := by
  choose ρ hρ using fun θ₁ => mix₁ G H s θ₁ w hw σ
  refine ⟨fun t h p => ρ (p 0) t h p, fun c f θ τ => ?_⟩
  rw [Ev_congr G H c f s θ (σ' := ρ θ.1) (fun t h p _ h2 => by rw [h2]) τ]
  exact hρ θ.1 c f θ.2 τ

/-- Average over the prior. -/
noncomputable def Eb (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (β : ProbDist (Θ₁ × Θ₂)) (H : ℕ) (c : ℕ → ℝ) (f : S → ℝ) (s : S)
    (σ : BehavStrat₁ S Θ₁ A₁ A₂) (τ : BehavStrat₂ S Θ₂ A₁ A₂) : ℝ := ∑ θ, β.1 θ * Ev G H c f s θ σ τ

/-- `τJ` contains, up to mixing, every strategy of player 2 over `H` stages. -/
def Complete₂ (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (H : ℕ) {J : Type} [Fintype J] (τJ : J → BehavStrat₂ S Θ₂ A₁ A₂) : Prop :=
  ∀ τ, ∃ w : J → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ ∀ c f s θ σ, Ev G H c f s θ σ τ = ∑ j, w j * Ev G H c f s θ σ (τJ j)

theorem complete_ext [Nonempty A₂] (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (H : ℕ) : Complete₂ G H (ext (S := S) (A₁ := A₁) (Θ₂ := Θ₂) (A₂ := A₂) H) :=
  fun τ => ⟨wt H τ, wt_nonneg H τ, wt_sum H τ, fun c f s θ σ => Ev_plan G H c f s θ σ τ⟩

theorem disc_congr (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (s : S) (θ : Θ₁ × Θ₂)
    {σ σ' : BehavStrat₁ S Θ₁ A₁ A₂} (h : ∀ t h p, hd t h = s → σ t h p = σ' t h p) (τ : BehavStrat₂ S Θ₂ A₁ A₂) :
    discountedPayoff G γ s (pt θ) σ τ = discountedPayoff G γ s (pt θ) σ' τ := by
  have e1 : fst₁ σ s θ.1 = fst₁ σ' s θ.1 := h 0 _ _ rfl
  have e2 : ∀ a b, sh₁ σ (s, a, b) θ.1 = sh₁ σ' (s, a, b) θ.1 := fun a b =>
    funext fun t => funext fun h' => funext fun p => h (t + 1) _ _ rfl
  rw [disc_split G h0 h1, disc_split G h0 h1]
  simp only [e1, e2]

/-- First stage by `P`, then forget the types and play `c k s'` after the public record `k` and the next state `s'`. -/
def restart (P : Θ₁ → ProbDist A₁) (c : S × A₁ × A₂ → S → BehavStrat₁ S Θ₁ A₁ A₂) : BehavStrat₁ S Θ₁ A₁ A₂ := fun t =>
  match t with
  | 0 => fun _ p => P (p 0)
  | t + 1 => fun h q => c (h.1 0) (hd t (tP h)) t (tP h) (tQ q)

end ContractingTypeGames
