import research.CorrelatedChainGames.Permanent
import research.CorrelatedChainGames.SixteenChain

/-! # The values converge for the sixteen-state chain

The main theorem is `sixteen_value_converges`.  The chain game has the same finite values as a game with a
permanent hidden pair of bits and a public signal (`value_eq`), so the theorem of `Permanent.lean` applies. -/

open Finset
namespace CorrelatedChainGames
namespace Sixteen

/-! ### The same game with a permanent state and a public signal -/

abbrev AA := Fin 2 × Fin 2

def eqb (a b : Fin 2) : Fin 2 := if a = b then 1 else 0

/-- The states of a player with main bit `x` along the signals `s`; `e` is the first side bit. -/
def kp (x e : Fin 2) {n : ℕ} (s : Fin (n + 1) → AA) (r : Fin (n + 1)) : Fin 4 :=
  pack (x + (s r).1) (if r.val = 0 then e else eqb (s r).2 (s ⟨r.val - 1, by omega⟩).2)

/-- The signals recovered from the states, when the first signal is `c`. -/
def rc (c : AA) {n : ℕ} (hk : Fin (n + 1) → Fin 4) : ℕ → Fin 2
  | 0 => c.2
  | m + 1 => rc c hk m + if h : m + 1 < n + 1 then 1 + side (hk ⟨m + 1, h⟩) else 0

def rec1 (c : AA) {n : ℕ} (hk : Fin (n + 1) → Fin 4) (r : Fin (n + 1)) : AA :=
  (main (hk r) + (main (hk 0) + c.1), rc c hk r.val)

lemma rc_kp (x e : Fin 2) {n : ℕ} (s : Fin (n + 1) → AA) : ∀ m (h : m < n + 1), rc (s 0) (kp x e s) m = (s ⟨m, h⟩).2
  | 0, _ => rfl
  | m + 1, h => by
    have e1 : ∀ a b : Fin 2, a + (1 + eqb b a) = b := by decide
    rw [rc, rc_kp x e s m (by omega), dif_pos h, kp, side_pack, if_neg (by simp)]
    exact e1 _ _

lemma base_kp (x e : Fin 2) {n : ℕ} (s : Fin (n + 1) → AA) : main (kp x e s 0) + (s 0).1 = x := by
  have e1 : ∀ a b : Fin 2, a + b + b = a := by decide
  rw [kp, main_pack, e1]

lemma rec1_kp (x e : Fin 2) {n : ℕ} (s : Fin (n + 1) → AA) : rec1 (s 0) (kp x e s) = s := by
  funext r
  have e1 : ∀ a b : Fin 2, a + b + a = b := by decide
  refine Prod.ext ?_ (rc_kp x e s r.val r.isLt)
  simp only [rec1, base_kp]
  rw [kp, main_pack, e1]

noncomputable def ρ4 : AA → ℝ := fun _ => 1 / 4
noncomputable def uu : AA × Fin 2 × Fin 2 → ℝ := fun p => if (p.2.1, p.2.2) = p.1 then 1 / 4 else 0
def gg : AA → AA → Fin 2 → Fin 2 → ℝ := fun θ α i j => G (θ.1 + α.1) (θ.2 + α.2) i j

/-- Behavioural strategies in the game with signals, type by type. -/
abbrev L1 (T : ℕ) := Fin 2 → Permanent.LS AA (Fin 2) (Fin 2) (Fin 2) T

/-- The first `t` pairs of actions. -/
def ta {T : ℕ} (a : Fin T → AA) (t : Fin T) : Fin t.val → AA := fun r => a ⟨r.val, Nat.lt_trans r.isLt t.isLt⟩

/-- Total payoff for given types and signals, summed over the actions. -/
noncomputable def BQ {T : ℕ} (α : Fin T → AA) (x y : Fin 2) (σ τ : L1 T) : ℝ :=
  ∑ a : Fin T → AA, (∏ t, (σ x t (Permanent.signals α t) (ta a t) (a t).1 * τ y t (Permanent.signals α t) (ta a t) (a t).2)) *
    ∑ t, G (x + (α t).1) (y + (α t).2) (a t).1 (a t).2

/-- Total payoff when the first signal is `c`. -/
noncomputable def HH {T : ℕ} (c : AA) (σ τ : L1 (T + 1)) : ℝ :=
  ∑ x, ∑ y, ∑ α : Fin T → AA, 1 / 4 * (1 / 4) ^ T * BQ (Fin.cons c α : Fin (T + 1) → AA) x y σ τ

lemma EE_BQ {T : ℕ} (σ τ : L1 T) (x y : Fin 2) :
    Permanent.EE ρ4 (σ x) (τ y) (Permanent.tot gg (x, y)) = ∑ α : Fin T → AA, (1 / 4) ^ T * BQ α x y σ τ := by
  unfold Permanent.EE
  rw [Permanent.sum_two]
  refine sum_congr rfl fun α _ => ?_
  rw [BQ, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [prod_mul_distrib]
  simp only [ρ4, prod_const, card_univ, Fintype.card_fin]
  rw [mul_assoc]
  rfl

lemma pay_eq {T : ℕ} (σ τ : L1 (T + 1)) : Permanent.pay gg uu ρ4 σ τ = ∑ c, 1 / 4 * HH c σ τ := by
  have h1 : Permanent.pay gg uu ρ4 σ τ = ∑ x, ∑ y, 1 / 4 * Permanent.EE ρ4 (σ x) (τ y) (Permanent.tot gg (x, y)) := by
    refine sum_congr rfl fun x _ => ?_
    unfold Permanent.FF
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp only [uu, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  rw [h1]
  simp only [EE_BQ, HH, mul_sum]
  have e1 : ∀ F : Fin 2 → Fin 2 → (Fin (T + 1) → AA) → ℝ, ∑ x, ∑ y, ∑ α, F x y α =
      ∑ c, ∑ x, ∑ y, ∑ α : Fin T → AA, F x y (Fin.cons c α) := by
    intro F
    simp only [Permanent.sum_cons]
    calc _ = ∑ p : Fin 2 × Fin 2, ∑ c, ∑ α : Fin T → AA, F p.1 p.2 (Fin.cons c α) := by simp only [Fintype.sum_prod_type]
      _ = _ := by rw [sum_comm]; simp only [Fintype.sum_prod_type]
  rw [e1]
  refine sum_congr rfl fun c _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun α _ => ?_
  rw [pow_succ]; ring

/-! ### The chain along its signals -/

def st (x y : Fin 2) (p q : AA) : Fin 4 × Fin 4 := (pack (x + q.1) (eqb q.2 p.2), pack (y + q.2) (eqb q.1 p.1))

lemma Q_step (x y : Fin 2) (p : AA) (z : Fin 4 × Fin 4) (h1 : main z.1 = x + p.1) (h2 : main z.2 = y + p.2)
    (F : Fin 4 × Fin 4 → ℝ) : ∑ w, Q z w * F w = ∑ q, 1 / 4 * F (st x y p q) := by
  obtain ⟨p1, p2⟩ := p
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [sum_pack, Q, h1, h2, main_pack, side_pack, st]
  fin_cases x <;> fin_cases y <;> fin_cases p1 <;> fin_cases p2 <;>
    simp [Fin.sum_univ_two, move, eqb] <;> ring

lemma chain (x y : Fin 2) : ∀ {T : ℕ} (p : AA) (z : Fin 4 × Fin 4), main z.1 = x + p.1 → main z.2 = y + p.2 →
    ∀ F : (Fin T → Fin 4 × Fin 4) → ℝ,
      ∑ w : Fin T → Fin 4 × Fin 4, (∏ t : Fin T, Q ((Fin.cons z w : Fin (T + 1) → Fin 4 × Fin 4) t.castSucc) (w t)) * F w =
      ∑ α : Fin T → AA, (1 / 4) ^ T * F fun t => st x y ((Fin.cons p α : Fin (T + 1) → AA) t.castSucc) (α t)
  | 0, p, z, _, _, F => by
    simp only [Fintype.sum_unique, univ_eq_empty, prod_empty, pow_zero]
    congr 2; funext t; exact t.elim0
  | T + 1, p, z, h1, h2, F => by
    rw [Permanent.sum_cons, Permanent.sum_cons]
    have e1 : ∀ v (w : Fin T → Fin 4 × Fin 4),
        ∏ t : Fin (T + 1), Q ((Fin.cons z (Fin.cons v w : Fin (T + 1) → Fin 4 × Fin 4) : Fin (T + 2) → Fin 4 × Fin 4) t.castSucc)
          ((Fin.cons v w : Fin (T + 1) → Fin 4 × Fin 4) t) =
        Q z v * ∏ t : Fin T, Q ((Fin.cons v w : Fin (T + 1) → Fin 4 × Fin 4) t.castSucc) (w t) := by
      intro v w; rw [Fin.prod_univ_succ]; rfl
    simp only [e1, mul_assoc, ← mul_sum]
    rw [Q_step x y p z h1 h2 fun v => ∑ w : Fin T → Fin 4 × Fin 4,
      (∏ t : Fin T, Q ((Fin.cons v w : Fin (T + 1) → Fin 4 × Fin 4) t.castSucc) (w t)) * F (Fin.cons v w)]
    rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [chain x y q (st x y p q) (main_pack _ _) (main_pack _ _) fun w => F (Fin.cons (st x y p q) w), mul_sum, mul_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [← mul_assoc, pow_succ, mul_comm ((1 / 4 : ℝ) ^ T)]
    congr 2
    funext t
    refine Fin.cases rfl (fun t => rfl) t

/-- A strategy of the chain game, read along the signals. -/
def Lk {T : ℕ} (e : Fin 2) (σ : Strategy1 3 1 1 T) : L1 T := fun x t s h => σ t (kp x e s) h
def Ll {T : ℕ} (e : Fin 2) (τ : Strategy2 3 1 1 T) : L1 T := fun y t s h => τ t (kp y e fun r => (s r).swap) h

lemma sum_states (c : AA) (F : Fin 4 × Fin 4 → ℝ) :
    ∑ z, F z = ∑ e1, ∑ e2, ∑ x, ∑ y, F (pack (x + c.1) e1, pack (y + c.2) e2) := by
  have s : ∀ (d : Fin 2) (f : Fin 2 → ℝ), ∑ x, f (x + d) = ∑ x, f x := fun d f => Equiv.sum_comp (Equiv.addRight d) f
  have h : ∀ e1 e2, ∑ x, ∑ y, F (pack (x + c.1) e1, pack (y + c.2) e2) = ∑ x, ∑ y, F (pack x e1, pack y e2) := by
    intro e1 e2
    rw [s c.1 fun x => ∑ y, F (pack x e1, pack (y + c.2) e2)]
    exact sum_congr rfl fun x _ => s c.2 fun y => F (pack x e1, pack y e2)
  simp only [h]
  rw [Fintype.sum_prod_type]
  simp only [sum_pack, Fin.sum_univ_two]
  ring

lemma chain_eq {T : ℕ} (c : AA) (σ : Strategy1 3 1 1 (T + 1)) (τ : Strategy2 3 1 1 (T + 1)) :
    expectedPayoff (k := 3) (l := 3) (m := 1) (n := 1) g start Q σ τ =
      (∑ e1, ∑ e2, 1 / 4 * HH c (Lk e1 σ) (Ll e2 τ)) / (T + 1 : ℕ) := by
  let CB : (Fin (T + 1) → Fin 4 × Fin 4) → ℝ := fun w => ∑ a : Fin (T + 1) → AA,
    (∏ t : Fin (T + 1), (σ t (fun s => (w ⟨s.val, Nat.lt_of_lt_of_le s.isLt t.isLt⟩).1) (ta a t) (a t).1 *
      τ t (fun s => (w ⟨s.val, Nat.lt_of_lt_of_le s.isLt t.isLt⟩).2) (ta a t) (a t).2)) *
      ∑ t, G (main (w t).1) (main (w t).2) (a t).1 (a t).2
  have h1 : expectedPayoff (k := 3) (l := 3) (m := 1) (n := 1) g start Q σ τ =
      (∑ w : Fin (T + 1) → Fin 4 × Fin 4, 1 / 16 * ((∏ t : Fin T, Q (w t.castSucc) (w t.succ)) * CB w)) / (T + 1 : ℕ) := by
    rw [Permanent.sum_two, sum_div]
    refine sum_congr rfl fun ks _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun ls _ => ?_
    simp only [CB]
    rw [Permanent.sum_two, mul_sum, mul_sum, sum_div]
    refine sum_congr rfl fun is _ => ?_
    rw [mul_sum, mul_sum, sum_div]
    refine sum_congr rfl fun js _ => ?_
    exact (show ∀ a b c d e : ℝ, a * b * c * (d / e) = a * (b * (c * d)) / e from fun a b c d e => by ring) _ _ _ _ _
  rw [h1]
  congr 1
  rw [Permanent.sum_cons, sum_states c]
  refine sum_congr rfl fun e1 _ => sum_congr rfl fun e2 _ => ?_
  simp only [HH, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have h2 := chain x y (T := T) c (pack (x + c.1) e1, pack (y + c.2) e2) (main_pack _ _) (main_pack _ _)
    fun w => CB (Fin.cons (pack (x + c.1) e1, pack (y + c.2) e2) w)
  rw [← mul_sum]
  refine (congrArg (1 / 16 * ·) h2).trans ?_
  rw [mul_sum]
  refine sum_congr rfl fun α _ => ?_
  have h3 : (Fin.cons (pack (x + c.1) e1, pack (y + c.2) e2)
      (fun t => st x y ((Fin.cons c α : Fin (T + 1) → AA) t.castSucc) (α t)) : Fin (T + 1) → Fin 4 × Fin 4) =
      fun r => (kp x e1 (Fin.cons c α : Fin (T + 1) → AA) r, kp y e2 (fun r => ((Fin.cons c α : Fin (T + 1) → AA) r).swap) r) := by
    funext r
    refine Fin.cases rfl (fun r => rfl) r
  have h4 : CB (fun r => (kp x e1 (Fin.cons c α : Fin (T + 1) → AA) r,
      kp y e2 (fun r => ((Fin.cons c α : Fin (T + 1) → AA) r).swap) r)) =
      BQ (Fin.cons c α : Fin (T + 1) → AA) x y (Lk e1 σ) (Ll e2 τ) := by
    refine sum_congr rfl fun a _ => ?_
    have h5 : ∀ t, main (kp x e1 (Fin.cons c α : Fin (T + 1) → AA) t) = x + ((Fin.cons c α : Fin (T + 1) → AA) t).1 :=
      fun t => main_pack _ _
    have h6 : ∀ t, main (kp y e2 (fun r => ((Fin.cons c α : Fin (T + 1) → AA) r).swap) t) =
        y + ((Fin.cons c α : Fin (T + 1) → AA) t).2 := fun t => main_pack _ _
    simp only [h5, h6]
    rfl
  simp only [h3, h4]
  ring

/-! ### Carrying strategies back -/

/-- A strategy of the game with signals, played in the chain as if the first signal were `c`. -/
def bk1 {T : ℕ} (c : AA) (σ : L1 T) : Strategy1 3 1 1 T := fun t hk ha => σ (main (hk 0) + c.1) t (rec1 c hk) ha
def bk2 {T : ℕ} (c : AA) (τ : L1 T) : Strategy2 3 1 1 T :=
  fun t hl ha => τ (main (hl 0) + c.2) t (fun r => (rec1 c.swap hl r).swap) ha

lemma HH_congr {T : ℕ} (c : AA) {σ σ' τ τ' : L1 (T + 1)} (h1 : ∀ x t s h, s 0 = c → σ x t s h = σ' x t s h)
    (h2 : ∀ x t s h, s 0 = c → τ x t s h = τ' x t s h) : HH c σ τ = HH c σ' τ' := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun α _ => ?_
  congr 1
  refine sum_congr rfl fun a _ => ?_
  congr 1
  refine prod_congr rfl fun t _ => ?_
  rw [h1 x t _ _ rfl, h2 y t _ _ rfl]

lemma Lk_bk1 {T : ℕ} (c : AA) (e : Fin 2) (σ : L1 T) (x t s h) (hs : s 0 = c) : Lk e (bk1 c σ) x t s h = σ x t s h := by
  subst hs
  simp only [Lk, bk1, base_kp, rec1_kp]

lemma Ll_bk2 {T : ℕ} (c : AA) (e : Fin 2) (τ : L1 T) (y t s h) (hs : s 0 = c) : Ll e (bk2 c τ) y t s h = τ y t s h := by
  subst hs
  have h1 := base_kp y e fun r => (s r).swap
  have h2 := rec1_kp y e fun r => (s r).swap
  simp only [Prod.fst_swap] at h1
  simp only [Ll, bk2, h1, h2, Prod.swap_swap]

/-- The value of the chain game is the value of the game with signals. -/
theorem value_eq (T : ℕ) :
    gameValue (k := 3) (l := 3) (m := 1) (n := 1) g start Q T = Permanent.lowerValue gg uu ρ4 T := by
  classical
  have hρ : IsProb ρ4 := ⟨fun _ => by norm_num [ρ4], by simp [ρ4]⟩
  have n0 : (0 : ℝ) < (T + 1 : ℕ) := by positivity
  obtain ⟨V, σ, τ, hσ, hτ, h1, h2, e, -⟩ := Permanent.value_saddle gg uu hρ T
  have mean : ∀ f : AA → ℝ, ∑ c, 1 / 4 * f c = (∑ c, f c) / 4 := fun f => by rw [← mul_sum]; ring
  -- one first signal is good for all replies
  obtain ⟨c, hc⟩ : ∃ c, ∀ τ' : L1 (T + 1), (∀ y, Permanent.IsLS (τ' y)) → V ≤ HH c σ τ' := by
    by_contra H
    push Not at H
    choose ζ z1 z2 using H
    have h3 := h1 (fun y t s h => ζ (s 0) y t s h) fun y t s h => z1 (s 0) y t s h
    rw [pay_eq, mean] at h3
    have h4 : ∑ c, HH c σ (fun y t s h => ζ (s 0) y t s h) < ∑ _c : AA, V := by
      refine sum_lt_sum_of_nonempty univ_nonempty fun c _ => ?_
      rw [HH_congr c (σ' := σ) (τ' := ζ c) (fun _ _ _ _ _ => rfl) (fun x t s h hs => by rw [hs])]
      exact z2 c
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at h4
    norm_num at h4
    linarith
  obtain ⟨d, hd⟩ : ∃ c, ∀ σ' : L1 (T + 1), (∀ y, Permanent.IsLS (σ' y)) → HH c σ' τ ≤ V := by
    by_contra H
    push Not at H
    choose ζ z1 z2 using H
    have h3 := h2 (fun y t s h => ζ (s 0) y t s h) fun y t s h => z1 (s 0) y t s h
    rw [pay_eq, mean] at h3
    have h4 : ∑ _c : AA, V < ∑ c, HH c (fun y t s h => ζ (s 0) y t s h) τ := by
      refine sum_lt_sum_of_nonempty univ_nonempty fun c _ => ?_
      rw [HH_congr c (σ' := ζ c) (τ' := τ) (fun x t s h hs => by rw [hs]) (fun _ _ _ _ _ => rfl)]
      exact z2 c
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at h4
    norm_num at h4
    linarith
  have four : ∀ f : Fin 2 → Fin 2 → ℝ, ∑ e1, ∑ e2, 1 / 4 * f e1 e2 = (f 0 0 + f 0 1 + f 1 0 + f 1 1) / 4 := fun f => by
    simp only [Fin.sum_univ_two]; ring
  have g1 : ∀ τ' : Strategy2 3 1 1 (T + 1), IsStrategy2 τ' →
      V / (T + 1 : ℕ) ≤ expectedPayoff (k := 3) (l := 3) (m := 1) (n := 1) g start Q (bk1 c σ) τ' := by
    intro τ' h'
    rw [chain_eq c, four]
    refine div_le_div_of_nonneg_right ?_ n0.le
    have h3 : ∀ e1 e2, V ≤ HH c (Lk e1 (bk1 c σ)) (Ll e2 τ') := fun e1 e2 => by
      rw [HH_congr c (σ' := σ) (τ' := Ll e2 τ') (fun x t s h hs => Lk_bk1 c e1 σ x t s h hs) (fun _ _ _ _ _ => rfl)]
      exact hc _ fun y t s h => h' _ _ _
    linarith [h3 0 0, h3 0 1, h3 1 0, h3 1 1]
  have g2 : ∀ σ' : Strategy1 3 1 1 (T + 1), IsStrategy1 σ' →
      expectedPayoff (k := 3) (l := 3) (m := 1) (n := 1) g start Q σ' (bk2 d τ) ≤ V / (T + 1 : ℕ) := by
    intro σ' h'
    rw [chain_eq d, four]
    refine div_le_div_of_nonneg_right ?_ n0.le
    have h3 : ∀ e1 e2, HH d (Lk e1 σ') (Ll e2 (bk2 d τ)) ≤ V := fun e1 e2 => by
      rw [HH_congr d (σ' := Lk e1 σ') (τ' := τ) (fun _ _ _ _ _ => rfl) (fun x t s h hs => Ll_bk2 d e2 τ x t s h hs)]
      exact hd _ fun y t s h => h' _ _ _
    linarith [h3 0 0, h3 0 1, h3 1 0, h3 1 1]
  have hb1 : IsStrategy1 (bk1 c σ) := fun t hk ha => hσ _ _ _ _
  have hb2 : IsStrategy2 (bk2 d τ) := fun t hl ha => hτ _ _ _ _
  rw [e]
  refine IsGreatest.csSup_eq ⟨⟨bk1 c σ, hb1, ?_⟩, ?_⟩
  · refine (IsLeast.csInf_eq (s := {y : ℝ | ∃ τ' : Strategy2 3 1 1 (T + 1), IsStrategy2 τ' ∧
      y = expectedPayoff (k := 3) (l := 3) (m := 1) (n := 1) g start Q (bk1 c σ) τ'}) ⟨⟨bk2 d τ, hb2, ?_⟩, ?_⟩).symm
    · exact le_antisymm (g1 _ hb2) (g2 _ hb1)
    · rintro r ⟨τ', h', rfl⟩; exact g1 τ' h'
  · rintro r ⟨σ', h', rfl⟩
    -- payoffs are bounded below
    have b1 : ∀ e1, ∃ m, ∀ τ' : L1 (T + 1), (∀ y, Permanent.IsLS (τ' y)) → m ≤ Permanent.pay gg uu ρ4 (Lk e1 σ') τ' :=
      fun e1 => Permanent.pay_bdd gg uu hρ (Lk e1 σ') fun x t s h => h' _ _ _
    choose m hm using b1
    have b2 : ∀ τ' : Strategy2 3 1 1 (T + 1),
        expectedPayoff (k := 3) (l := 3) (m := 1) (n := 1) g start Q σ' τ' =
          (∑ e1, ∑ e2, 1 / 4 * Permanent.pay gg uu ρ4 (Lk e1 σ') (Ll e2 τ')) / (T + 1 : ℕ) := by
      intro τ'
      have h3 : ∀ c : AA, expectedPayoff (k := 3) (l := 3) (m := 1) (n := 1) g start Q σ' τ' =
          (∑ e1, ∑ e2, 1 / 4 * HH c (Lk e1 σ') (Ll e2 τ')) / (T + 1 : ℕ) := fun c => chain_eq c σ' τ'
      have h4 : expectedPayoff (k := 3) (l := 3) (m := 1) (n := 1) g start Q σ' τ' =
          ∑ c : AA, 1 / 4 * ((∑ e1, ∑ e2, 1 / 4 * HH c (Lk e1 σ') (Ll e2 τ')) / (T + 1 : ℕ)) := by
        simp only [← h3, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        norm_num
        ring
      rw [h4]
      simp only [pay_eq, Fintype.sum_prod_type, Fin.sum_univ_two]
      ring
    refine (csInf_le (s := {y : ℝ | ∃ τ' : Strategy2 3 1 1 (T + 1), IsStrategy2 τ' ∧
      y = expectedPayoff (k := 3) (l := 3) (m := 1) (n := 1) g start Q σ' τ'})
      ⟨(m 0 + m 0 + m 1 + m 1) / 4 / (T + 1 : ℕ), ?_⟩ ⟨bk2 d τ, hb2, rfl⟩).trans (g2 σ' h')
    rintro r ⟨τ', h'', rfl⟩
    rw [b2, four]
    refine div_le_div_of_nonneg_right ?_ n0.le
    have h5 : ∀ e1 e2, m e1 ≤ Permanent.pay gg uu ρ4 (Lk e1 σ') (Ll e2 τ') :=
      fun e1 e2 => hm e1 _ fun y t s h => h'' _ _ _
    linarith [h5 0 0, h5 0 1, h5 1 0, h5 1 1]

/-- The values of the finite games converge in the sixteen-state example, although that game has no uniform
value (theorem `no_uniform_value` in `SixteenNoUniformValue.lean`). -/
theorem sixteen_value_converges :
    ∃ v : ℝ, Filter.Tendsto (fun T : ℕ => gameValue (k := 3) (l := 3) (m := 1) (n := 1) g start Q T)
        Filter.atTop (nhds v) ∧
      ∀ T : ℕ, |gameValue (k := 3) (l := 3) (m := 1) (n := 1) g start Q T - v| ≤ 4 / √((T + 1 : ℕ) : ℝ) := by
  have hρ : IsProb ρ4 := ⟨fun _ => by norm_num [ρ4], by simp [ρ4]⟩
  have hu : IsProb uu := by
    refine ⟨fun p => by unfold uu; split_ifs <;> norm_num, ?_⟩
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, uu]
    norm_num
  have hg : ∀ θ α i j, gg θ α i j ∈ Set.Icc (-1 : ℝ) 1 := by
    intro θ α i j
    have h : ∀ a b i j : Fin 2, G a b i j ∈ Set.Icc (-1 : ℝ) 1 := by
      intro a b i j
      fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> simp [G]
    exact h _ _ _ _
  obtain ⟨-, v, h1, h2⟩ := Permanent.value_rate gg uu ρ4 hg hu hρ
  refine ⟨v, ?_, fun T => ?_⟩
  · simpa only [value_eq] using h1
  · rw [value_eq]
    refine (h2 T).trans (le_of_eq ?_)
    rw [Real.sqrt_div (by positivity)]
    congr 1
    rw [show ((Fintype.card AA : ℝ) * Fintype.card (Fin 2) * Fintype.card (Fin 2)) = 4 ^ 2 by
      simp only [Fintype.card_prod, Fintype.card_fin]; norm_num]
    exact Real.sqrt_sq (by norm_num)

end Sixteen

end CorrelatedChainGames
