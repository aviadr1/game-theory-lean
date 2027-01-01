import research.ContractingTypeGames.Definitions

/-! # Changing the prior when the type kernel is a product

A player can invent a type history with any starting law and couple it with the true one.
Main results: `correlated_prior`, `any_two_priors`, `limit_indep_prior`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open scoped Classical BigOperators

namespace ContractingTypeGames

open EndogenousResamplingUniformValue Finset

/-! ### Maximal coupling -/

/-- A coupling of `P` and `R`, written as a conditional law of the second coordinate given the first. -/
theorem exists_coupling {X : Type} [Fintype X] (P R : ProbDist X) :
    ∃ Q : X → ProbDist X, (∀ y, ∑ x, P.1 x * (Q x).1 y = R.1 y) ∧
      ∑ x, ∑ y, (if x = y then 0 else P.1 x * (Q x).1 y) ≤ (1 / 2 : ℝ) * ∑ x, |P.1 x - R.1 x| := by
  classical
  set m : X → ℝ := fun x => min (P.1 x) (R.1 x) with hm
  set d : ℝ := 1 - ∑ x, m x with hd
  have m0 : ∀ x, 0 ≤ m x := fun x => le_min (P.2.1 x) (R.2.1 x)
  have mP : ∀ x, 0 ≤ P.1 x - m x := fun x => sub_nonneg.2 (min_le_left _ _)
  have mR : ∀ x, 0 ≤ R.1 x - m x := fun x => sub_nonneg.2 (min_le_right _ _)
  have sP : ∑ x, (P.1 x - m x) = d := by rw [sum_sub_distrib, P.2.2]
  have sR : ∑ x, (R.1 x - m x) = d := by rw [sum_sub_distrib, R.2.2]
  have d0 : 0 ≤ d := sP ▸ sum_nonneg fun x _ => mP x
  have dTV : (1 / 2 : ℝ) * ∑ x, |P.1 x - R.1 x| = d := by
    have : ∀ x, |P.1 x - R.1 x| = (P.1 x - m x) + (R.1 x - m x) := fun x => by
      simp only [hm]
      rcases le_total (P.1 x) (R.1 x) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    simp only [this]; rw [sum_add_distrib, sP, sR]; ring
  have zP : d = 0 → ∀ x, P.1 x - m x = 0 := fun h x =>
    (sum_eq_zero_iff_of_nonneg fun x _ => mP x).1 (sP.trans h) x (mem_univ x)
  have zR : d = 0 → ∀ x, R.1 x - m x = 0 := fun h x =>
    (sum_eq_zero_iff_of_nonneg fun x _ => mR x).1 (sR.trans h) x (mem_univ x)
  let J : X → X → ℝ := fun x y => (if x = y then m x else 0) + (P.1 x - m x) * (R.1 y - m y) / d
  have J0 : ∀ x y, 0 ≤ J x y := fun x y => add_nonneg (by split_ifs; exacts [m0 x, le_rfl])
    (div_nonneg (mul_nonneg (mP x) (mR y)) d0)
  have J1 : ∀ x, ∑ y, J x y = P.1 x := fun x => by
    simp only [J, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
    rw [← sum_div, ← mul_sum, sR]
    rcases eq_or_ne d 0 with h | h
    · rw [h, div_zero]; linarith [zP h x]
    · rw [mul_div_cancel_right₀ _ h]; ring
  have J2 : ∀ y, ∑ x, J x y = R.1 y := fun y => by
    simp only [J, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    rw [← sum_div, ← sum_mul, sP]
    rcases eq_or_ne d 0 with h | h
    · rw [h, div_zero]; linarith [zR h y]
    · rw [mul_div_cancel_left₀ _ h]; ring
  let Q : X → ProbDist X := fun x => if h : P.1 x = 0 then R else
    ⟨fun y => J x y / P.1 x, fun y => div_nonneg (J0 x y) (P.2.1 x), by rw [← sum_div, J1, div_self h]⟩
  have PQ : ∀ x y, P.1 x * (Q x).1 y = J x y := fun x y => by
    by_cases h : P.1 x = 0
    · have := (sum_eq_zero_iff_of_nonneg fun y _ => J0 x y).1 ((J1 x).trans h) y (mem_univ y)
      rw [h, zero_mul, this]
    · simp only [Q, dif_neg h]; exact mul_div_cancel₀ _ h
  refine ⟨Q, fun y => by simp only [PQ]; exact J2 y, ?_⟩
  rw [dTV]
  simp only [PQ]
  calc _ ≤ ∑ x, ∑ y, (P.1 x - m x) * (R.1 y - m y) / d := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        have := div_nonneg (mul_nonneg (mP x) (mR y)) d0
        by_cases h : x = y
        · rw [if_pos h]; exact this
        · simp only [if_neg h, J, zero_add]; exact le_rfl
    _ = d * d / d := by simp only [← sum_div, ← mul_sum, sR, ← sum_mul, sP]
    _ ≤ d := by
        rcases eq_or_ne d 0 with h | h
        · simp [h]
        · rw [mul_div_cancel_right₀ _ h]

variable {S Θ₁ Θ₂ A₁ A₂ : Type} [Fintype S] [Fintype Θ₁] [Fintype Θ₂] [Fintype A₁] [Fintype A₂]

/-! ### Histories -/

/-- Public history without its last stage. -/
def preP {t : ℕ} (p : PubHist S A₁ A₂ (t + 1)) : PubHist S A₁ A₂ t :=
  (Fin.init p.1, (p.1 (Fin.last t)).1)

/-- Private history without its last stage. -/
def preQ {Θ : Type} {t : ℕ} (q : PrivHist Θ (t + 1)) : PrivHist Θ t := fun k => q k.castSucc

/-- Current type. -/
def cur {Θ : Type} {t : ℕ} (q : PrivHist Θ t) : Θ := q (Fin.last t)

def zp {t : ℕ} (p : PrivHist Θ₁ t) (q : PrivHist Θ₂ t) : PrivHist (Θ₁ × Θ₂) t := fun k => (p k, q k)

theorem snoc_pre {t : ℕ} (p : PubHist S A₁ A₂ (t + 1)) :
    snocPub (preP p) (p.1 (Fin.last t)).2.1 (p.1 (Fin.last t)).2.2 p.2 = p :=
  Prod.ext (Fin.snoc_init_self p.1) rfl

@[simp] theorem pre_snoc {t : ℕ} (p : PubHist S A₁ A₂ t) (a : A₁) (b : A₂) (s' : S) :
    preP (snocPub p a b s') = p := by
  refine Prod.ext ?_ ?_
  · exact Fin.init_snoc (α := fun _ => S × A₁ × A₂) (p.2, a, b) p.1
  · show (Fin.snoc (α := fun _ => S × A₁ × A₂) p.1 (p.2, a, b) (Fin.last t)).1 = p.2
    rw [Fin.snoc_last]

@[simp] theorem last_snoc {t : ℕ} (p : PubHist S A₁ A₂ t) (a : A₁) (b : A₂) (s' : S) :
    (snocPub p a b s').1 (Fin.last t) = (p.2, a, b) :=
  Fin.snoc_last (α := fun _ => S × A₁ × A₂) (p.2, a, b) p.1

@[simp] theorem snocPub_snd {t : ℕ} (p : PubHist S A₁ A₂ t) (a : A₁) (b : A₂) (s' : S) :
    (snocPub p a b s').2 = s' := rfl

@[simp] theorem preQ_snoc {Θ : Type} {t : ℕ} (q : PrivHist Θ t) (x : Θ) : preQ (snocPriv q x) = q :=
  Fin.init_snoc (α := fun _ => Θ) x q

@[simp] theorem cur_snoc {Θ : Type} {t : ℕ} (q : PrivHist Θ t) (x : Θ) : cur (snocPriv q x) = x :=
  Fin.snoc_last (α := fun _ => Θ) x q

theorem snoc_preQ {Θ : Type} {t : ℕ} (q : PrivHist Θ (t + 1)) : snocPriv (preQ q) (cur q) = q :=
  Fin.snoc_init_self q

theorem sum_pub {t : ℕ} (F : PubHist S A₁ A₂ (t + 1) → ℝ) :
    ∑ p', F p' = ∑ p : PubHist S A₁ A₂ t, ∑ a, ∑ b, ∑ s', F (snocPub p a b s') := by
  let e : PubHist S A₁ A₂ t × A₁ × A₂ × S ≃ PubHist S A₁ A₂ (t + 1) :=
    { toFun := fun x => snocPub x.1 x.2.1 x.2.2.1 x.2.2.2
      invFun := fun p => (preP p, (p.1 (Fin.last t)).2.1, (p.1 (Fin.last t)).2.2, p.2)
      left_inv := fun x => by
        obtain ⟨p, a, b, s'⟩ := x
        refine Prod.ext (pre_snoc p a b s') ?_
        simp only [last_snoc]; rfl
      right_inv := snoc_pre }
  rw [← Fintype.sum_equiv e (fun x => F (e x)) F fun _ => rfl, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

theorem sum_priv {Θ : Type} [Fintype Θ] {t : ℕ} (F : PrivHist Θ (t + 1) → ℝ) :
    ∑ q', F q' = ∑ q : PrivHist Θ t, ∑ θ', F (snocPriv q θ') := by
  let e : PrivHist Θ t × Θ ≃ PrivHist Θ (t + 1) :=
    { toFun := fun x => snocPriv x.1 x.2
      invFun := fun q => (preQ q, cur q)
      left_inv := fun x => Prod.ext (preQ_snoc x.1 x.2) (cur_snoc x.1 x.2)
      right_inv := snoc_preQ }
  rw [← Fintype.sum_equiv e (fun x => F (e x)) F fun _ => rfl, Fintype.sum_prod_type]
  rfl

theorem sum_priv0 {Θ : Type} [Fintype Θ] (F : PrivHist Θ 0 → ℝ) :
    ∑ q, F q = ∑ x, F fun _ => x :=
  (Fintype.sum_equiv (Equiv.funUnique (Fin 1) Θ).symm (fun x => F fun _ => x) F fun _ => rfl).symm

theorem sum_zip {t : ℕ} (F : PrivHist (Θ₁ × Θ₂) t → ℝ) :
    ∑ z, F z = ∑ p : PrivHist Θ₁ t, ∑ q : PrivHist Θ₂ t, F (zp p q) := by
  rw [← Fintype.sum_prod_type' (f := fun p q => F (zp p q))]
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin (t + 1)) (fun _ => Θ₁) (fun _ => Θ₂)) _ _ fun _ => rfl

/-- The site's stage law, without the sum over predecessors. -/
theorem stage_succ (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (s₀ : S) (β : ProbDist (Θ₁ × Θ₂))
    (σ₁ : BehavStrat₁ S Θ₁ A₁ A₂) (σ₂ : BehavStrat₂ S Θ₂ A₁ A₂) (t) (p : PubHist S A₁ A₂ (t + 1))
    (q : PrivHist (Θ₁ × Θ₂) (t + 1)) :
    stageDist G s₀ β σ₁ σ₂ (t + 1) (p, q) = stageDist G s₀ β σ₁ σ₂ t (preP p, preQ q) *
      (σ₁ t (preP p) fun k => (preQ q k).1).1 (p.1 (Fin.last t)).2.1 *
      (σ₂ t (preP p) fun k => (preQ q k).2).1 (p.1 (Fin.last t)).2.2 *
      (G.T (preP p).2 (p.1 (Fin.last t)).2.1 (p.1 (Fin.last t)).2.2).1 p.2 *
      (G.K (preP p).2 (p.1 (Fin.last t)).2.1 (p.1 (Fin.last t)).2.2 (cur (preQ q))).1 (cur q) := by
  classical
  simp only [stageDist]
  rw [sum_eq_single (preP p, preQ q), sum_eq_single (p.1 (Fin.last t)).2.1,
    sum_eq_single (p.1 (Fin.last t)).2.2, if_pos ⟨(snoc_pre p).symm, (snoc_preQ q).symm⟩]
  · rfl
  · intro b _ hb
    refine if_neg fun h => hb ?_
    have := congrArg (fun z : PubHist S A₁ A₂ (t + 1) => (z.1 (Fin.last t)).2.2) h.1
    simp only [last_snoc] at this; exact this.symm
  · simp
  · intro a _ ha
    refine sum_eq_zero fun b _ => if_neg fun h => ha ?_
    have := congrArg (fun z : PubHist S A₁ A₂ (t + 1) => (z.1 (Fin.last t)).2.1) h.1
    simp only [last_snoc] at this; exact this.symm
  · simp
  · rintro ⟨p₀, q₀⟩ _ hh
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => if_neg fun h => hh ?_
    have e1 := congrArg preP h.1
    rw [pre_snoc] at e1
    have e2 := congrArg preQ h.2
    rw [preQ_snoc] at e2
    exact Prod.ext e1.symm e2.symm
  · simp

/-! ### The site's law as a product of player 1's factor and the rest -/

/-- Player 1's factor. -/
noncomputable def Af (σ : BehavStrat₁ S Θ₁ A₁ A₂) : ∀ t, PubHist S A₁ A₂ t → PrivHist Θ₁ t → ℝ
  | 0, _, _ => 1
  | t + 1, h, p => Af σ t (preP h) (preQ p) * (σ t (preP h) (preQ p)).1 (h.1 (Fin.last t)).2.1

/-- Everything except player 1's factor. -/
noncomputable def Rf (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (s₀ : S) (β : ProbDist (Θ₁ × Θ₂))
    (σ₂ : BehavStrat₂ S Θ₂ A₁ A₂) : ∀ t, PubHist S A₁ A₂ t → PrivHist Θ₁ t → PrivHist Θ₂ t → ℝ
  | 0, h, p, q => open scoped Classical in if h.2 = s₀ then β.1 (p 0, q 0) else 0
  | t + 1, h, p, q => Rf G s₀ β σ₂ t (preP h) (preQ p) (preQ q) *
      (σ₂ t (preP h) (preQ q)).1 (h.1 (Fin.last t)).2.2 *
      (G.T (preP h).2 (h.1 (Fin.last t)).2.1 (h.1 (Fin.last t)).2.2).1 h.2 *
      (G.K (preP h).2 (h.1 (Fin.last t)).2.1 (h.1 (Fin.last t)).2.2 (cur (preQ p), cur (preQ q))).1 (cur p, cur q)

theorem stage_eq (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (s₀ : S) (β : ProbDist (Θ₁ × Θ₂))
    (σ₁ : BehavStrat₁ S Θ₁ A₁ A₂) (σ₂ : BehavStrat₂ S Θ₂ A₁ A₂) : ∀ t h p q,
    stageDist G s₀ β σ₁ σ₂ t (h, zp p q) = Af σ₁ t h p * Rf G s₀ β σ₂ t h p q := by
  intro t
  induction t with
  | zero => intro h p q; simp only [stageDist, initHistDist, Af, Rf, one_mul]; rfl
  | succ t ih =>
    intro h p q
    have e : preQ (zp p q) = zp (preQ p) (preQ q) := rfl
    rw [stage_succ, e, ih]
    simp only [Af, Rf]
    show _ * (σ₁ t (preP h) (preQ p)).1 _ * (σ₂ t (preP h) (preQ q)).1 _ * _ *
      (G.K _ _ _ (cur (preQ p), cur (preQ q))).1 (cur p, cur q) = _
    ring

theorem Af_nonneg (σ : BehavStrat₁ S Θ₁ A₁ A₂) : ∀ t h p, 0 ≤ Af σ t h p := by
  intro t
  induction t with
  | zero => intro h p; exact zero_le_one
  | succ t ih => intro h p; exact mul_nonneg (ih _ _) ((σ t _ _).2.1 _)

theorem Rf_nonneg (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (s₀ : S) (β : ProbDist (Θ₁ × Θ₂))
    (σ₂ : BehavStrat₂ S Θ₂ A₁ A₂) : ∀ t h p q, 0 ≤ Rf G s₀ β σ₂ t h p q := by
  intro t
  induction t with
  | zero => intro h p q; simp only [Rf]; split_ifs; exacts [β.2.1 _, le_rfl]
  | succ t ih =>
    intro h p q
    exact mul_nonneg (mul_nonneg (mul_nonneg (ih _ _ _) ((σ₂ t _ _).2.1 _)) ((G.T _ _ _).2.1 _)) ((G.K _ _ _ _).2.1 _)

/-! ### The fake type chain -/

/-- Conditional law of the fake private history given the real one. -/
noncomputable def Qf (μ : ProbDist Θ₁) (Q : S → A₁ → A₂ → Θ₁ → Θ₁ → Θ₁ → ProbDist Θ₁) :
    ∀ t, PubHist S A₁ A₂ t → PrivHist Θ₁ t → PrivHist Θ₁ t → ℝ
  | 0, _, _, f => μ.1 (f 0)
  | t + 1, h, p, f => Qf μ Q t (preP h) (preQ p) (preQ f) *
      (Q (preP h).2 (h.1 (Fin.last t)).2.1 (h.1 (Fin.last t)).2.2 (cur (preQ p)) (cur (preQ f)) (cur p)).1 (cur f)

theorem Qf_nonneg (μ : ProbDist Θ₁) (Q : S → A₁ → A₂ → Θ₁ → Θ₁ → Θ₁ → ProbDist Θ₁) :
    ∀ t h p f, 0 ≤ Qf μ Q t h p f := by
  intro t
  induction t with
  | zero => intro h p f; exact μ.2.1 _
  | succ t ih => intro h p f; exact mul_nonneg (ih _ _ _) ((Q _ _ _ _ _ _).2.1 _)

section fake
variable (μ : ProbDist Θ₁) (Q : S → A₁ → A₂ → Θ₁ → Θ₁ → Θ₁ → ProbDist Θ₁) (σ : BehavStrat₁ S Θ₁ A₁ A₂)

noncomputable def Z (t) (h : PubHist S A₁ A₂ t) (p : PrivHist Θ₁ t) : ℝ := ∑ f, Af σ t h f * Qf μ Q t h p f

theorem Z_nonneg (t h p) : 0 ≤ Z μ Q σ t h p :=
  sum_nonneg fun f _ => mul_nonneg (Af_nonneg σ t h f) (Qf_nonneg μ Q t h p f)

/-- Play `σ` on the fake history. The strategy depends only on player 1's own data. -/
noncomputable def fk : BehavStrat₁ S Θ₁ A₁ A₂ := fun t h p =>
  open scoped Classical in
  if hz : Z μ Q σ t h p = 0 then σ t h p else
    ⟨fun a => (∑ f, Af σ t h f * Qf μ Q t h p f * (σ t h f).1 a) / Z μ Q σ t h p,
      fun a => div_nonneg (sum_nonneg fun f _ => mul_nonneg
        (mul_nonneg (Af_nonneg σ t h f) (Qf_nonneg μ Q t h p f)) ((σ t h f).2.1 a)) (Z_nonneg μ Q σ t h p), by
      rw [← sum_div, sum_comm]
      simp only [← mul_sum, (σ t h _).2.2, mul_one]
      exact div_self hz⟩

theorem Z_fk (t h p a) : Z μ Q σ t h p * (fk μ Q σ t h p).1 a =
    ∑ f, Af σ t h f * Qf μ Q t h p f * (σ t h f).1 a := by
  by_cases hz : Z μ Q σ t h p = 0
  · have := (sum_eq_zero_iff_of_nonneg fun f _ => mul_nonneg (Af_nonneg σ t h f) (Qf_nonneg μ Q t h p f)).1 hz
    rw [hz, zero_mul]
    exact (sum_eq_zero fun f hf => by rw [this f hf, zero_mul]).symm
  · simp only [fk, dif_neg hz]; exact mul_div_cancel₀ _ hz

theorem Af_fk : ∀ t h p, Af (fk μ Q σ) t h p = Z μ Q σ t h p := by
  intro t
  induction t with
  | zero =>
    intro h p
    simp only [Z, Af, Qf, one_mul]
    rw [sum_priv0]; exact μ.2.2.symm
  | succ t ih =>
    intro h p
    show Af (fk μ Q σ) t (preP h) (preQ p) * _ = _
    rw [ih, Z_fk]
    unfold Z
    rw [sum_priv]
    refine sum_congr rfl fun f _ => ?_
    simp only [Af, Qf, preQ_snoc, cur_snoc, ← mul_sum, (Q _ _ _ _ _ _).2.2]
    ring

end fake

/-! ### Fake marginal -/

def prodDist {X Y : Type} [Fintype X] [Fintype Y] (μ : ProbDist X) (ν : ProbDist Y) : ProbDist (X × Y) :=
  ⟨fun z => μ.1 z.1 * ν.1 z.2, fun z => mul_nonneg (μ.2.1 _) (ν.2.1 _), by
    rw [Fintype.sum_prod_type]; simp only [← mul_sum, ν.2.2, mul_one, μ.2.2]⟩

def marg₁ (β : ProbDist (Θ₁ × Θ₂)) : ProbDist Θ₁ :=
  ⟨fun x => ∑ y, β.1 (x, y), fun x => sum_nonneg fun y _ => β.2.1 _, by
    rw [← Fintype.sum_prod_type]; exact β.2.2⟩

def marg₂ (β : ProbDist (Θ₁ × Θ₂)) : ProbDist Θ₂ :=
  ⟨fun y => ∑ x, β.1 (x, y), fun y => sum_nonneg fun x _ => β.2.1 _, by
    rw [sum_comm, ← Fintype.sum_prod_type]; exact β.2.2⟩

/-- The type kernel is a product of two action-controlled kernels. -/
def IsProduct (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (K₁ : S → A₁ → A₂ → Θ₁ → ProbDist Θ₁)
    (K₂ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₂) : Prop :=
  ∀ s a b θ θ', (G.K s a b θ).1 θ' = (K₁ s a b θ.1).1 θ'.1 * (K₂ s a b θ.2).1 θ'.2

section main
variable (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {K₁ : S → A₁ → A₂ → Θ₁ → ProbDist Θ₁}
    {K₂ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₂} (hK : IsProduct G K₁ K₂) (s₀ : S) (β : ProbDist (Θ₁ × Θ₂))
    (μ : ProbDist Θ₁) (Q : S → A₁ → A₂ → Θ₁ → Θ₁ → Θ₁ → ProbDist Θ₁)
    (hQ : ∀ s a b x y y', ∑ x', (K₁ s a b x).1 x' * (Q s a b x y x').1 y' = (K₁ s a b y).1 y')
    (σ : BehavStrat₁ S Θ₁ A₁ A₂) (σ₂ : BehavStrat₂ S Θ₂ A₁ A₂)

include hK hQ in
theorem fake_marginal : ∀ t h f q, ∑ p, Qf μ Q t h p f * Rf G s₀ β σ₂ t h p q =
    Rf G s₀ (prodDist μ (marg₂ β)) σ₂ t h f q := by
  classical
  intro t
  induction t with
  | zero =>
    intro h f q
    rw [sum_priv0]
    simp only [Qf, Rf, prodDist, marg₂]
    split_ifs
    · rw [mul_sum]
    · simp
  | succ t ih =>
    intro h f q
    rw [sum_priv]
    simp only [Qf, Rf, preQ_snoc, cur_snoc, hK _ _ _ _ _]
    rw [← ih, sum_mul, sum_mul, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [← hQ _ _ _ (cur p), sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

/-- Joint law of the real play and the fake type history. -/
noncomputable def D (t) (h : PubHist S A₁ A₂ t) (p : PrivHist Θ₁ t) (q : PrivHist Θ₂ t) (f : PrivHist Θ₁ t) : ℝ :=
  Af σ t h f * Qf μ Q t h p f * Rf G s₀ β σ₂ t h p q

theorem D_nonneg (t h p q f) : 0 ≤ D G s₀ β μ Q σ σ₂ t h p q f :=
  mul_nonneg (mul_nonneg (Af_nonneg σ t h f) (Qf_nonneg μ Q t h p f)) (Rf_nonneg G s₀ β σ₂ t h p q)

theorem pay_zip (σ₁ : BehavStrat₁ S Θ₁ A₁ A₂) (t) : stagePayoff G s₀ β σ₁ σ₂ t =
    ∑ h, ∑ p, ∑ q, ∑ a, ∑ b, Af σ₁ t h p * Rf G s₀ β σ₂ t h p q * (σ₁ t h p).1 a * (σ₂ t h q).1 b *
      G.r h.2 (cur p, cur q) a b := by
  unfold stagePayoff
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_zip]
  simp only [stage_eq]
  rfl

theorem pay_real (t) : stagePayoff G s₀ β (fk μ Q σ) σ₂ t =
    ∑ h, ∑ p, ∑ q, ∑ f, ∑ a, ∑ b, D G s₀ β μ Q σ σ₂ t h p q f * (σ t h f).1 a * (σ₂ t h q).1 b *
      G.r h.2 (cur p, cur q) a b := by
  rw [pay_zip]
  refine sum_congr rfl fun h _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Af_fk, mul_right_comm _ (Rf _ _ _ _ _ _ _ _), Z_fk]
  simp only [sum_mul, D]
  exact sum_congr rfl fun _ _ => by ring

include hK hQ in
theorem pay_fake (t) : stagePayoff G s₀ (prodDist μ (marg₂ β)) σ σ₂ t =
    ∑ h, ∑ p, ∑ q, ∑ f, ∑ a, ∑ b, D G s₀ β μ Q σ σ₂ t h p q f * (σ t h f).1 a * (σ₂ t h q).1 b *
      G.r h.2 (cur f, cur q) a b := by
  rw [pay_zip]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [← fake_marginal G hK s₀ β μ Q hQ σ₂]
  simp only [mul_sum, sum_mul, D]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end main

end ContractingTypeGames

namespace ContractingTypeGames

open EndogenousResamplingUniformValue Finset

variable {S Θ₁ Θ₂ A₁ A₂ : Type} [Fintype S] [Fintype Θ₁] [Fintype Θ₂] [Fintype A₁] [Fintype A₂]

/-! ### Total mass and bounded payoffs -/

theorem mass_one (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (s₀ : S) (β : ProbDist (Θ₁ × Θ₂))
    (σ₁ : BehavStrat₁ S Θ₁ A₁ A₂) (σ₂ : BehavStrat₂ S Θ₂ A₁ A₂) :
    ∀ t, ∑ h : PubHist S A₁ A₂ t, ∑ q, stageDist G s₀ β σ₁ σ₂ t (h, q) = 1 := by
  classical
  intro t
  induction t with
  | zero =>
    rw [Fintype.sum_prod_type]
    simp only [stageDist, initHistDist, sum_priv0]
    simp [β.2.2]
  | succ t ih =>
    rw [sum_pub, ← ih]
    refine sum_congr rfl fun h _ => ?_
    simp only [sum_priv, stage_succ, preQ_snoc, cur_snoc, pre_snoc, last_snoc, snocPub_snd, ← mul_sum,
      (G.K _ _ _ _).2.2, mul_one]
    simp only [← sum_mul]
    simp only [← mul_sum, (G.T _ _ _).2.2, mul_one]
    conv_lhs => enter [2, a]; rw [sum_comm]
    rw [sum_comm]
    simp only [← mul_sum, ((σ₂ _ _ _)).2.2, mul_one, (σ₁ _ _ _).2.2]

theorem pay_abs (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (s₀ : S) (β : ProbDist (Θ₁ × Θ₂))
    (σ₁ : BehavStrat₁ S Θ₁ A₁ A₂) (σ₂ : BehavStrat₂ S Θ₂ A₁ A₂) (t : ℕ) :
    |stagePayoff G s₀ β σ₁ σ₂ t| ≤ 1 := by
  have pos : ∀ h, 0 ≤ stageDist G s₀ β σ₁ σ₂ t h := fun ⟨h, z⟩ => by
    have : z = zp (fun k => (z k).1) (fun k => (z k).2) := rfl
    rw [this, stage_eq]; exact mul_nonneg (Af_nonneg _ _ _ _) (Rf_nonneg _ _ _ _ _ _ _ _)
  rw [← mass_one G s₀ β σ₁ σ₂ t, ← Fintype.sum_prod_type (f := fun h => stageDist G s₀ β σ₁ σ₂ t h)]
  unfold stagePayoff
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h _ => ?_)
  calc _ ≤ ∑ a, ∑ b, stageDist G s₀ β σ₁ σ₂ t h * (σ₁ t h.1 fun k => (h.2 k).1).1 a *
        (σ₂ t h.1 fun k => (h.2 k).2).1 b := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ =>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_))
        have p0 := mul_nonneg (mul_nonneg (pos h) ((σ₁ t h.1 fun k => (h.2 k).1).2.1 a))
          ((σ₂ t h.1 fun k => (h.2 k).2).2.1 b)
        rw [abs_mul, abs_of_nonneg p0]
        exact mul_le_of_le_one_right p0 (G.r_bound _ _ _ _)
    _ = _ := by simp only [← mul_sum, (σ₂ _ _ _).2.2, (σ₁ _ _ _).2.2, mul_one]

/-! ### The probability that the fake type differs from the real one -/

section mismatch
variable (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {K₁ : S → A₁ → A₂ → Θ₁ → ProbDist Θ₁}
    {K₂ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₂} (hK : IsProduct G K₁ K₂) (s₀ : S) (β : ProbDist (Θ₁ × Θ₂))
    (μ : ProbDist Θ₁) (Q : S → A₁ → A₂ → Θ₁ → Θ₁ → Θ₁ → ProbDist Θ₁)
    (hQ : ∀ s a b x y y', ∑ x', (K₁ s a b x).1 x' * (Q s a b x y x').1 y' = (K₁ s a b y).1 y')
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hM : ∀ s a b x y, ∑ x', ∑ y',
      (if x' = y' then 0 else (K₁ s a b x).1 x' * (Q s a b x y x').1 y') ≤ if x = y then 0 else ρ)
    (σ : BehavStrat₁ S Θ₁ A₁ A₂) (σ₂ : BehavStrat₂ S Θ₂ A₁ A₂)

noncomputable def Mis (t : ℕ) : ℝ := ∑ h, ∑ p, ∑ q, ∑ f,
  if cur p = cur f then 0 else D G s₀ β μ Q σ σ₂ t h p q f

include hK hM in
theorem step_mis (t) (h : PubHist S A₁ A₂ t) (p q f) :
    ∑ a, ∑ b, ∑ s', ∑ p', ∑ q', ∑ f', (if p' = f' then 0 else
      D G s₀ β μ Q σ σ₂ (t + 1) (snocPub h a b s') (snocPriv p p') (snocPriv q q') (snocPriv f f')) ≤
    ρ * if cur p = cur f then 0 else D G s₀ β μ Q σ σ₂ t h p q f := by
  have d0 := D_nonneg G s₀ β μ Q σ σ₂ t h p q f
  have e : ∀ a b s' p' q' f', (if p' = f' then 0 else
      D G s₀ β μ Q σ σ₂ (t + 1) (snocPub h a b s') (snocPriv p p') (snocPriv q q') (snocPriv f f')) =
      D G s₀ β μ Q σ σ₂ t h p q f * (σ t h f).1 a * (σ₂ t h q).1 b * (G.T h.2 a b).1 s' *
        ((K₂ h.2 a b (cur q)).1 q' * (if p' = f' then 0 else
          (K₁ h.2 a b (cur p)).1 p' * (Q h.2 a b (cur p) (cur f) p').1 f')) := by
    intro a b s' p' q' f'
    split_ifs
    · simp
    · simp only [D, Af, Qf, Rf, pre_snoc, last_snoc, preQ_snoc, cur_snoc, snocPub_snd, hK _ _ _ _ _]; ring
  have i1 : ∀ a b s', ∑ p', ∑ q', ∑ f', (if p' = f' then 0 else
      D G s₀ β μ Q σ σ₂ (t + 1) (snocPub h a b s') (snocPriv p p') (snocPriv q q') (snocPriv f f')) ≤
      D G s₀ β μ Q σ σ₂ t h p q f * (σ t h f).1 a * (σ₂ t h q).1 b * (G.T h.2 a b).1 s' *
        if cur p = cur f then 0 else ρ := by
    intro a b s'
    simp only [e, ← mul_sum]
    simp only [← sum_mul, (K₂ _ _ _ _).2.2, one_mul]
    exact mul_le_mul_of_nonneg_left (hM _ _ _ _ _)
      (mul_nonneg (mul_nonneg (mul_nonneg d0 ((σ t h f).2.1 a)) ((σ₂ t h q).2.1 b)) ((G.T _ _ _).2.1 _))
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun s' _ => i1 a b s').trans (le_of_eq ?_)
  simp only [← sum_mul, ← mul_sum, (G.T _ _ _).2.2, (σ₂ _ _ _).2.2, (σ _ _ _).2.2, mul_one]
  split_ifs <;> ring

include hK hM hρ in
theorem mis_le : ∀ t, Mis G s₀ β μ Q σ σ₂ t ≤ ρ ^ t := by
  classical
  intro t
  induction t with
  | zero =>
    rw [pow_zero]
    have : Mis G s₀ β μ Q σ σ₂ 0 ≤ ∑ h, ∑ p, ∑ q, ∑ f, D G s₀ β μ Q σ σ₂ 0 h p q f :=
      sum_le_sum fun h _ => sum_le_sum fun p _ => sum_le_sum fun q _ => sum_le_sum fun f _ => by
        split_ifs; exacts [D_nonneg G s₀ β μ Q σ σ₂ 0 h p q f, le_rfl]
    refine this.trans (le_of_eq ?_)
    rw [← mass_one G s₀ β σ σ₂ 0]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_zip]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [stage_eq]
    simp only [D, Af, Qf, one_mul, ← sum_mul]
    rw [sum_priv0]; rw [μ.2.2, one_mul]
  | succ t ih =>
    have : Mis G s₀ β μ Q σ σ₂ (t + 1) ≤ ρ * Mis G s₀ β μ Q σ σ₂ t := by
      unfold Mis
      simp only [mul_sum]
      rw [sum_pub]
      refine sum_le_sum fun h _ => ?_
      refine le_trans (le_of_eq ?_) (sum_le_sum fun p _ => sum_le_sum fun q _ => sum_le_sum fun f _ =>
        step_mis G hK s₀ β μ Q hM σ σ₂ t h p q f)
      simp only [sum_priv (Θ := Θ₁), sum_priv (Θ := Θ₂), cur_snoc]
      -- both sides are the same sum over (a, b, s', p, p', q, q', f, f') in a different order
      simp only [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv
        { toFun := fun x => (x.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.1, x.2.1, x.2.2.1,
            x.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2)
          invFun := fun y => (y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2.1, y.1, y.2.2.2.2.2.2.1, y.2.1,
            y.2.2.2.2.2.2.2.1, y.2.2.1, y.2.2.2.2.2.2.2.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } _ _ fun _ => rfl
    rw [pow_succ']
    exact this.trans (mul_le_mul_of_nonneg_left ih hρ)

include hK hQ hM hρ in
theorem stage_close (t) : |stagePayoff G s₀ β (fk μ Q σ) σ₂ t -
    stagePayoff G s₀ (prodDist μ (marg₂ β)) σ σ₂ t| ≤ 2 * ρ ^ t := by
  classical
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mis_le G hK s₀ β μ Q hρ hM σ σ₂ t) zero_le_two)
  rw [pay_real, pay_fake G hK s₀ β μ Q hQ σ σ₂]
  unfold Mis
  simp only [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun p _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun f _ => ?_))))
  by_cases c : cur p = cur f
  · simp [c]
  · rw [if_neg c]
    have d0 := D_nonneg G s₀ β μ Q σ σ₂ t h p q f
    calc _ ≤ ∑ a, ∑ b, D G s₀ β μ Q σ σ₂ t h p q f * 2 * (σ t h f).1 a * (σ₂ t h q).1 b := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ =>
            (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_))
          have w := mul_nonneg (mul_nonneg d0 ((σ t h f).2.1 a)) ((σ₂ t h q).2.1 b)
          rw [← mul_sub, abs_mul, abs_of_nonneg w]
          have r1 := abs_le.1 (G.r_bound h.2 (cur p, cur q) a b)
          have r2 := abs_le.1 (G.r_bound h.2 (cur f, cur q) a b)
          have : |G.r h.2 (cur p, cur q) a b - G.r h.2 (cur f, cur q) a b| ≤ 2 :=
            abs_le.2 ⟨by linarith, by linarith⟩
          exact (mul_le_mul_of_nonneg_left this w).trans (le_of_eq (by ring))
      _ = _ := by simp only [← mul_sum, (σ₂ _ _ _).2.2, (σ _ _ _).2.2, mul_one]; ring

end mismatch

/-! ### Discounted payoffs -/

theorem summable_pay (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (s₀ : S) (β : ProbDist (Θ₁ × Θ₂))
    (σ₁ : BehavStrat₁ S Θ₁ A₁ A₂) (σ₂ : BehavStrat₂ S Θ₂ A₁ A₂) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) :
    Summable fun t => γ ^ t * stagePayoff G s₀ β σ₁ σ₂ t :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one h0 h1) fun t => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 t)]
    exact mul_le_of_le_one_right (pow_nonneg h0 t) (pay_abs G s₀ β σ₁ σ₂ t)

theorem disc_abs (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (s₀ : S) (β : ProbDist (Θ₁ × Θ₂))
    (σ₁ : BehavStrat₁ S Θ₁ A₁ A₂) (σ₂ : BehavStrat₂ S Θ₂ A₁ A₂) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) :
    |discountedPayoff G γ s₀ β σ₁ σ₂| ≤ 1 := by
  have g : 0 < 1 - γ := by linarith
  have b : ‖∑' t, γ ^ t * stagePayoff G s₀ β σ₁ σ₂ t‖ ≤ (1 - γ)⁻¹ :=
    tsum_of_norm_bounded (hasSum_geometric_of_lt_one h0 h1) fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 t)]
      exact mul_le_of_le_one_right (pow_nonneg h0 t) (pay_abs G s₀ β σ₁ σ₂ t)
  unfold discountedPayoff
  rw [abs_mul, abs_of_pos g]
  exact (mul_le_mul_of_nonneg_left b g.le).trans (le_of_eq (mul_inv_cancel₀ g.ne'))

theorem disc_close {S' Θ₁' Θ₂' A₁' A₂' : Type} [Fintype S'] [Fintype Θ₁'] [Fintype Θ₂'] [Fintype A₁'] [Fintype A₂']
    (G : ResamplingGame S' Θ₁' Θ₂' A₁' A₂') (s₀ : S') (β β' : ProbDist (Θ₁' × Θ₂'))
    (σ₁ σ₁' : BehavStrat₁ S' Θ₁' A₁' A₂') (σ₂ σ₂' : BehavStrat₂ S' Θ₂' A₁' A₂') {γ ρ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1)
    (r0 : 0 ≤ ρ) (r1 : ρ < 1)
    (H : ∀ t, |stagePayoff G s₀ β σ₁ σ₂ t - stagePayoff G s₀ β' σ₁' σ₂' t| ≤ 2 * ρ ^ t) :
    |discountedPayoff G γ s₀ β σ₁ σ₂ - discountedPayoff G γ s₀ β' σ₁' σ₂'| ≤ 2 * (1 - γ) / (1 - γ * ρ) := by
  have g : 0 < 1 - γ := by linarith
  have k0 : 0 ≤ γ * ρ := mul_nonneg h0 r0
  have k1 : γ * ρ < 1 := by nlinarith
  have b : ‖∑' t, (γ ^ t * stagePayoff G s₀ β σ₁ σ₂ t - γ ^ t * stagePayoff G s₀ β' σ₁' σ₂' t)‖ ≤
      2 * (1 - γ * ρ)⁻¹ :=
    tsum_of_norm_bounded ((hasSum_geometric_of_lt_one k0 k1).mul_left 2) fun t => by
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 t), mul_pow]
      exact (mul_le_mul_of_nonneg_left (H t) (pow_nonneg h0 t)).trans (le_of_eq (by ring))
  unfold discountedPayoff
  rw [← mul_sub, ← (summable_pay G s₀ β σ₁ σ₂ h0 h1).tsum_sub (summable_pay G s₀ β' σ₁' σ₂' h0 h1),
    abs_mul, abs_of_pos g]
  exact (mul_le_mul_of_nonneg_left b g.le).trans (le_of_eq (by rw [div_eq_mul_inv]; ring))

/-- Uniform contraction of one factor. -/
def Contracts {Θ : Type} [Fintype Θ] (K : S → A₁ → A₂ → Θ → ProbDist Θ) (ρ : ℝ) : Prop :=
  ∀ s a b x y, (1 / 2 : ℝ) * ∑ z, |(K s a b x).1 z - (K s a b y).1 z| ≤ ρ

/-- Player 1 can imitate any strategy for the prior `μ ⊗ β₂` when the prior is `β`, up to the stated error,
uniformly in player 2's strategy. -/
theorem imitate (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {K₁ : S → A₁ → A₂ → Θ₁ → ProbDist Θ₁}
    {K₂ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₂} (hK : IsProduct G K₁ K₂) {ρ : ℝ} (r0 : 0 ≤ ρ) (r1 : ρ < 1)
    (hc : Contracts K₁ ρ) (s₀ : S) (β : ProbDist (Θ₁ × Θ₂)) (μ : ProbDist Θ₁) (σ : BehavStrat₁ S Θ₁ A₁ A₂) :
    ∃ σ' : BehavStrat₁ S Θ₁ A₁ A₂, ∀ {γ : ℝ}, 0 ≤ γ → γ < 1 → ∀ σ₂ : BehavStrat₂ S Θ₂ A₁ A₂,
      |discountedPayoff G γ s₀ β σ' σ₂ - discountedPayoff G γ s₀ (prodDist μ (marg₂ β)) σ σ₂| ≤
        2 * (1 - γ) / (1 - γ * ρ) := by
  classical
  choose Q hQ hM using fun s a b x y => exists_coupling (K₁ s a b x) (K₁ s a b y)
  refine ⟨fk μ Q σ, fun h0 h1 σ₂ => disc_close G s₀ _ _ _ _ _ _ h0 h1 r0 r1
    (stage_close G hK s₀ β μ Q hQ r0 (fun s a b x y => ?_) σ σ₂)⟩
  refine le_trans (le_of_eq ?_) ((hM s a b x y).trans ?_)
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by congr
  · split_ifs with h
    · subst h; simp
    · exact hc s a b x y

/-! ### Exchanging the players -/

def swD (β : ProbDist (Θ₁ × Θ₂)) : ProbDist (Θ₂ × Θ₁) :=
  ⟨fun z => β.1 z.swap, fun z => β.2.1 _, by
    exact (Fintype.sum_equiv (Equiv.prodComm Θ₂ Θ₁) _ _ fun _ => rfl).trans β.2.2⟩

def swG (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) : ResamplingGame S Θ₂ Θ₁ A₂ A₁ where
  r s θ b a := -G.r s θ.swap a b
  r_bound s θ b a := by rw [abs_neg]; exact G.r_bound _ _ _ _
  T s b a := G.T s a b
  K s b a θ := swD (G.K s a b θ.swap)

def swP {A B : Type} {t : ℕ} (h : PubHist S A B t) : PubHist S B A t :=
  (fun k => ((h.1 k).1, (h.1 k).2.2, (h.1 k).2.1), h.2)

def sw₂ (σ : BehavStrat₂ S Θ₂ A₁ A₂) : BehavStrat₁ S Θ₂ A₂ A₁ := fun t h q => σ t (swP h) q
def sw₁ (σ : BehavStrat₁ S Θ₁ A₁ A₂) : BehavStrat₂ S Θ₁ A₂ A₁ := fun t h q => σ t (swP h) q

theorem stage_swap (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (s₀ : S) (β : ProbDist (Θ₁ × Θ₂))
    (σ₁ : BehavStrat₁ S Θ₁ A₁ A₂) (σ₂ : BehavStrat₂ S Θ₂ A₁ A₂) : ∀ t (h : PubHist S A₂ A₁ t) q,
    stageDist (swG G) s₀ (swD β) (sw₂ σ₂) (sw₁ σ₁) t (h, q) =
      stageDist G s₀ β σ₁ σ₂ t (swP h, fun k => (q k).swap) := by
  intro t
  induction t with
  | zero => intro h q; rfl
  | succ t ih =>
    intro h q
    rw [stage_succ, stage_succ, ih, mul_right_comm (stageDist _ _ _ _ _ _ _)]
    rfl

theorem pay_swap (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (s₀ : S) (β : ProbDist (Θ₁ × Θ₂))
    (σ₁ : BehavStrat₁ S Θ₁ A₁ A₂) (σ₂ : BehavStrat₂ S Θ₂ A₁ A₂) (t : ℕ) :
    stagePayoff (swG G) s₀ (swD β) (sw₂ σ₂) (sw₁ σ₁) t = -stagePayoff G s₀ β σ₁ σ₂ t := by
  unfold stagePayoff
  rw [← sum_neg_distrib]
  refine Fintype.sum_equiv
    { toFun := fun h => (swP h.1, fun k => (h.2 k).swap)
      invFun := fun h => (swP h.1, fun k => (h.2 k).swap)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun h => ?_
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  obtain ⟨h, q⟩ := h
  rw [stage_swap, mul_right_comm (stageDist _ _ _ _ _ _ _)]
  exact mul_neg _ _

theorem disc_swap (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (γ : ℝ) (s₀ : S) (β : ProbDist (Θ₁ × Θ₂))
    (σ₁ : BehavStrat₁ S Θ₁ A₁ A₂) (σ₂ : BehavStrat₂ S Θ₂ A₁ A₂) :
    discountedPayoff (swG G) γ s₀ (swD β) (sw₂ σ₂) (sw₁ σ₁) = -discountedPayoff G γ s₀ β σ₁ σ₂ := by
  unfold discountedPayoff
  simp only [pay_swap, mul_neg, tsum_neg]

/-- The same for player 2. -/
theorem imitate₂ (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {K₁ : S → A₁ → A₂ → Θ₁ → ProbDist Θ₁}
    {K₂ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₂} (hK : IsProduct G K₁ K₂) {ρ : ℝ} (r0 : 0 ≤ ρ) (r1 : ρ < 1)
    (hc : Contracts K₂ ρ) (s₀ : S) (β : ProbDist (Θ₁ × Θ₂)) (ν : ProbDist Θ₂) (σ₂ : BehavStrat₂ S Θ₂ A₁ A₂) :
    ∃ σ₂' : BehavStrat₂ S Θ₂ A₁ A₂, ∀ {γ : ℝ}, 0 ≤ γ → γ < 1 → ∀ σ₁ : BehavStrat₁ S Θ₁ A₁ A₂,
      |discountedPayoff G γ s₀ β σ₁ σ₂' - discountedPayoff G γ s₀ (prodDist (marg₁ β) ν) σ₁ σ₂| ≤
        2 * (1 - γ) / (1 - γ * ρ) := by
  obtain ⟨τ, hτ⟩ := imitate (swG G) (K₁ := fun s b a => K₂ s a b) (K₂ := fun s b a => K₁ s a b)
    (fun s b a θ θ' => (hK s a b θ.swap θ'.swap).trans (mul_comm _ _)) r0 r1 (fun s b a => hc s a b) s₀ (swD β) ν
    (sw₂ σ₂)
  refine ⟨fun t h q => τ t (swP h) q, fun h0 h1 σ₁ => ?_⟩
  have := hτ h0 h1 (sw₁ σ₁)
  have e : prodDist ν (marg₂ (swD β)) = swD (prodDist (marg₁ β) ν) :=
    Subtype.ext (funext fun z => mul_comm _ _)
  rw [e, disc_swap] at this
  have e2 : τ = sw₂ (fun t (h : PubHist S A₁ A₂ t) q => τ t (swP h) q) := rfl
  rw [e2, disc_swap] at this
  rw [abs_sub_comm] at this
  convert this using 2
  ring

/-! ### Values -/

theorem value_le [Nonempty A₁] [Nonempty A₂] (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) (s₀ : S) (β β' : ProbDist (Θ₁ × Θ₂))
    {γ c : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1)
    (H : ∀ σ₁ : BehavStrat₁ S Θ₁ A₁ A₂, ∃ σ₁' : BehavStrat₁ S Θ₁ A₁ A₂, ∀ σ₂' : BehavStrat₂ S Θ₂ A₁ A₂,
      ∃ σ₂ : BehavStrat₂ S Θ₂ A₁ A₂, discountedPayoff G γ s₀ β σ₁ σ₂ ≤ discountedPayoff G γ s₀ β' σ₁' σ₂' + c) :
    discountedValue G γ s₀ β ≤ discountedValue G γ s₀ β' + c := by
  classical
  have pt : ∀ (A : Type) [Fintype A] [Nonempty A], Nonempty (ProbDist A) := fun A _ _ =>
    ⟨fun a => if a = Classical.arbitrary A then 1 else 0, fun a => by dsimp only; split_ifs <;> norm_num, by simp⟩
  obtain ⟨u⟩ := pt A₁
  obtain ⟨w⟩ := pt A₂
  refine csSup_le ⟨-1, fun _ _ _ => u, fun σ₂ => (abs_le.1 (disc_abs G s₀ β _ σ₂ h0 h1)).1⟩ ?_
  rintro v ⟨σ₁, hv⟩
  obtain ⟨σ₁', h'⟩ := H σ₁
  rw [← sub_le_iff_le_add]
  refine le_csSup ⟨1, ?_⟩ ⟨σ₁', fun σ₂' => ?_⟩
  · rintro x ⟨σ, hx⟩
    exact (hx fun _ _ _ => w).trans (abs_le.1 (disc_abs G s₀ β' σ _ h0 h1)).2
  · obtain ⟨σ₂, h⟩ := h' σ₂'
    linarith [hv σ₂]

/-- The site's contraction hypothesis passes to each factor of a product kernel. -/
theorem contracts_factors [Nonempty Θ₁] [Nonempty Θ₂] (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂)
    {K₁ : S → A₁ → A₂ → Θ₁ → ProbDist Θ₁} {K₂ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₂} (hK : IsProduct G K₁ K₂)
    {ρ : ℝ} (hD : UniformDobrushin G ρ) : Contracts K₁ ρ ∧ Contracts K₂ ρ := by
  constructor
  · intro s a b x y
    have z := Classical.arbitrary Θ₂
    have := hD.2.2 s a b (x, z) (y, z)
    simp only [hK _ _ _ _ _, ← sub_mul, abs_mul, abs_of_nonneg ((K₂ _ _ _ _).2.1 _), Fintype.sum_prod_type,
      ← mul_sum, (K₂ _ _ _ _).2.2, mul_one] at this
    exact this
  · intro s a b x y
    have z := Classical.arbitrary Θ₁
    have := hD.2.2 s a b (z, x) (z, y)
    simp only [hK _ _ _ _ _, ← mul_sub, abs_mul, abs_of_nonneg ((K₁ _ _ _ _).2.1 _), Fintype.sum_prod_type,
      ← mul_sum, ← sum_mul, (K₁ _ _ _ _).2.2, one_mul] at this
    exact this

variable [Nonempty Θ₁] [Nonempty Θ₂] [Nonempty A₁] [Nonempty A₂]

/-- Two-sided bound with free marginals (Theorem 2.1 of the report). -/
theorem value_bounds (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {K₁ : S → A₁ → A₂ → Θ₁ → ProbDist Θ₁}
    {K₂ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₂} (hK : IsProduct G K₁ K₂) {ρ : ℝ} (hD : UniformDobrushin G ρ)
    {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (s₀ : S) (β : ProbDist (Θ₁ × Θ₂)) (μ : ProbDist Θ₁) (ν : ProbDist Θ₂) :
    discountedValue G γ s₀ (prodDist μ (marg₂ β)) - 2 * (1 - γ) / (1 - γ * ρ) ≤ discountedValue G γ s₀ β ∧
    discountedValue G γ s₀ β ≤ discountedValue G γ s₀ (prodDist (marg₁ β) ν) + 2 * (1 - γ) / (1 - γ * ρ) := by
  obtain ⟨c1, c2⟩ := contracts_factors G hK hD
  constructor
  · rw [sub_le_iff_le_add]
    refine value_le G s₀ _ _ h0 h1 fun σ => ?_
    obtain ⟨σ', h⟩ := imitate G hK hD.1 hD.2.1 c1 s₀ β μ σ
    exact ⟨σ', fun σ₂ => ⟨σ₂, by linarith [(abs_le.1 (h h0 h1 σ₂)).1]⟩⟩
  · refine value_le G s₀ _ _ h0 h1 fun σ => ⟨σ, fun σ₂ => ?_⟩
    obtain ⟨σ₂', h⟩ := imitate₂ G hK hD.1 hD.2.1 c2 s₀ β ν σ₂
    exact ⟨σ₂', by linarith [(abs_le.1 (h h0 h1 σ)).2]⟩

/-- Replacing a correlated prior by the product of its marginals. -/
theorem correlated_prior (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {K₁ : S → A₁ → A₂ → Θ₁ → ProbDist Θ₁}
    {K₂ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₂} (hK : IsProduct G K₁ K₂) {ρ : ℝ} (hD : UniformDobrushin G ρ)
    {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (s₀ : S) (β : ProbDist (Θ₁ × Θ₂)) :
    |discountedValue G γ s₀ β - discountedValue G γ s₀ (prodDist (marg₁ β) (marg₂ β))| ≤
      2 * (1 - γ) / (1 - γ * ρ) := by
  have h := value_bounds G hK hD h0 h1 s₀ β (marg₁ β) (marg₂ β)
  exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Any two priors give values within `4(1-γ)/(1-γρ)`. -/
theorem any_two_priors (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {K₁ : S → A₁ → A₂ → Θ₁ → ProbDist Θ₁}
    {K₂ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₂} (hK : IsProduct G K₁ K₂) {ρ : ℝ} (hD : UniformDobrushin G ρ)
    {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (s₀ : S) (β β' : ProbDist (Θ₁ × Θ₂)) :
    |discountedValue G γ s₀ β - discountedValue G γ s₀ β'| ≤ 2 * (2 * (1 - γ) / (1 - γ * ρ)) := by
  have a := (value_bounds G hK hD h0 h1 s₀ β (marg₁ β') (marg₂ β)).1
  have b := (value_bounds G hK hD h0 h1 s₀ β' (marg₁ β') (marg₂ β)).2
  have c := (value_bounds G hK hD h0 h1 s₀ β' (marg₁ β) (marg₂ β')).1
  have d := (value_bounds G hK hD h0 h1 s₀ β (marg₁ β) (marg₂ β')).2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Hence the limit value exists for one prior iff it exists for every prior, with the same limit. -/
theorem limit_indep_prior (G : ResamplingGame S Θ₁ Θ₂ A₁ A₂) {K₁ : S → A₁ → A₂ → Θ₁ → ProbDist Θ₁}
    {K₂ : S → A₁ → A₂ → Θ₂ → ProbDist Θ₂} (hK : IsProduct G K₁ K₂) {ρ : ℝ} (hD : UniformDobrushin G ρ)
    (s₀ : S) (β β' : ProbDist (Θ₁ × Θ₂)) (L : ℝ)
    (h : Filter.Tendsto (fun γ => discountedValue G γ s₀ β) (nhdsWithin 1 (Set.Iio 1)) (nhds L)) :
    Filter.Tendsto (fun γ => discountedValue G γ s₀ β') (nhdsWithin 1 (Set.Iio 1)) (nhds L) := by
  have r1 : (1 : ℝ) - 1 * ρ ≠ 0 := by have := hD.2.1; intro h; linarith
  have z : Filter.Tendsto (fun γ : ℝ => 2 * (2 * (1 - γ) / (1 - γ * ρ))) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have c : ContinuousAt (fun γ : ℝ => 2 * (2 * (1 - γ) / (1 - γ * ρ))) 1 := by
      have c1 : ContinuousAt (fun γ : ℝ => 2 * (1 - γ)) 1 := by fun_prop
      have c2 : ContinuousAt (fun γ : ℝ => 1 - γ * ρ) 1 := by fun_prop
      exact continuousAt_const.mul (c1.div c2 r1)
    have := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa using this
  have d : Filter.Tendsto (fun γ => discountedValue G γ s₀ β' - discountedValue G γ s₀ β)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    refine squeeze_zero_norm' ?_ z
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with γ hγ
    exact any_two_priors G hK hD hγ.1.le hγ.2 s₀ β' β
  simpa using d.add h

end ContractingTypeGames
