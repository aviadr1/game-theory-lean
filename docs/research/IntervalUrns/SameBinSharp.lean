module

public import research.IntervalUrns.SameBinAssociation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# When the balls of an urn and the counts of the other urns are jointly associated

`marks_and_loads_NA_iff`: for a log-concave weight `g`, the marks of an urn with
weight `g` and the counts of the other urns are negatively associated in every
model if and only if `g k = α * c ^ k`.

For the converse, put `r` balls in `u`, let ball `e` choose between `u` and `z`,
and let ball `f` choose between `u` and `v`. The covariance of the mark of `e`
and the count of `v`, times the square of the total mass, is
`g (r+1) ^ 2 - g r * g (r+2)`.
-/

namespace IntervalUrns.SameBin

open IntervalUrns Finset

/-- `e` chooses between urns `0` and `2`, `f` between `0` and `1`, `r` balls are in `0`. -/
def twoFree (r : ℕ) : Fin (r + 2) → Fin 3 → ℝ :=
  Fin.cons (fun j => if j = 1 then 0 else 1)
    (Fin.cons (fun j => if j = 2 then 0 else 1) fun _ j => if j = 0 then 1 else 0)

/-- Weight `g` on urn `0`, no weight on the others. -/
def onZero (g : ℕ → ℝ) : Fin 3 → ℕ → ℝ := fun j k => if j = 0 then g k else 1

theorem twoFree_nonneg (r : ℕ) : ∀ e j, 0 ≤ twoFree r e j := by
  intro e j
  refine Fin.cases ?_ (fun e => Fin.cases ?_ (fun e => ?_) e) e
  all_goals simp only [twoFree, Fin.cons_zero, Fin.cons_succ]; split_ifs <;> norm_num

theorem forced_sum (r : ℕ) (w : Fin 3 → ℕ → ℝ) (H : (Fin r → Fin 3) → ℝ) :
    ∑ a, mass (fun (_ : Fin r) (j : Fin 3) => if j = 0 then (1 : ℝ) else 0) w a * H a =
      w 0 r * w 1 0 * w 2 0 * H (fun _ => 0) := by
  rw [sum_eq_single (fun _ => 0)]
  · unfold mass
    rw [Fin.prod_univ_three]
    simp [occupancy, mul_assoc]
  · intro a _ ha
    obtain ⟨e, he⟩ : ∃ e, a e ≠ 0 := by
      by_contra! h
      exact ha (funext h)
    unfold mass
    rw [prod_eq_zero (mem_univ e) (by simp [he])]
    simp
  · simp

theorem twoFree_sum (r : ℕ) (g : ℕ → ℝ) (F : (Fin (r + 2) → Fin 3) → ℝ) :
    ∑ a, mass (twoFree r) (onZero g) a * F a =
      g (r + 2) * F (Fin.cons 0 (Fin.cons 0 fun _ => 0)) +
      g (r + 1) * F (Fin.cons 0 (Fin.cons 1 fun _ => 0)) +
      g (r + 1) * F (Fin.cons 2 (Fin.cons 0 fun _ => 0)) +
      g r * F (Fin.cons 2 (Fin.cons 1 fun _ => 0)) := by
  have d1 : drop 0 (twoFree r) = Fin.cons (fun j => if j = 2 then 0 else 1)
      fun _ j => if j = 0 then 1 else 0 := by
    funext e j; simp [drop, twoFree]
  have d2 : drop 0 (Fin.cons (fun j => if j = 2 then 0 else 1)
      (fun _ j => if j = 0 then 1 else 0) : Fin (r + 1) → Fin 3 → ℝ) =
      fun _ j => if j = 0 then 1 else 0 := by
    funext e j; simp [drop]
  rw [sum_split 0]
  simp_rw [mass_insertNth, d1, sum_split (0 : Fin (r + 1)), mass_insertNth, d2, mul_assoc,
    ← mul_sum]
  simp_rw [forced_sum]
  simp only [Fin.sum_univ_three, Fin.insertNth_zero', twoFree, Fin.cons_zero]
  simp [shift, onZero]
  ring

/-- **Failure of joint association** when `g` is not geometric. -/
theorem twoFree_not_negCov (r : ℕ) (g : ℕ → ℝ) (h : g r * g (r + 2) < g (r + 1) ^ 2) :
    ¬ negCov (mass (twoFree r) (onZero g)) (fun a => (marks 0 a 0 : ℝ))
      (fun a => (occupancy a 1 : ℝ)) := by
  have o (b b' : Fin 3) :
      occupancy (Fin.cons b (Fin.cons b' fun _ => 0) : Fin (r + 2) → Fin 3) 1 =
        (if (1 : Fin 3) = b' then 1 else 0) + if (1 : Fin 3) = b then 1 else 0 := by
    have h1 := occupancy_insertNth 0 b (Fin.cons b' fun _ => 0 : Fin (r + 1) → Fin 3) 1
    have h2 := occupancy_insertNth 0 b' (fun _ => 0 : Fin r → Fin 3) 1
    rw [Fin.insertNth_zero'] at h1 h2
    rw [h1, h2]
    simp [occupancy]
  intro H
  unfold negCov at H
  have t := twoFree_sum r g (fun _ => 1)
  simp only [mul_one] at t
  rw [t, twoFree_sum, twoFree_sum, twoFree_sum] at H
  simp [o, marks] at H
  nlinarith

/-- The marks of `u` and the counts of the other urns are negatively associated. -/
def JointNA {m n : ℕ} (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ) (u : Fin n) : Prop :=
  ∀ I J : Finset (Fin m ⊕ Fin n), .inr u ∉ I → .inr u ∉ J → Disjoint I J →
    ∀ f g : (Fin m ⊕ Fin n → ℕ) → ℝ, LocalOn I f → LocalOn J g →
      negCov (mass p w) (fun a => f (Sum.elim (marks u a) (occupancy a)))
        (fun a => g (Sum.elim (marks u a) (occupancy a)))

/-- **Exactly the geometric weights.** -/
theorem marks_and_loads_NA_iff {g : ℕ → ℝ} (hg0 : ∀ k, 0 ≤ g k) (hg : Ordered g) :
    (∀ (m n : ℕ) (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ) (u : Fin n),
      (∀ e j, 0 ≤ p e j) → (∀ j k, 0 ≤ w j k) → (∀ j, Ordered (w j)) → w u = g →
      JointNA p w u) ↔
    ∃ α c : ℝ, 0 ≤ c ∧ ∀ k, g k = α * c ^ k := by
  constructor
  · intro H
    have eq (r : ℕ) : g r * g (r + 2) = g (r + 1) ^ 2 := by
      refine le_antisymm (by have := hg r (r + 1) (by omega); linarith) ?_
      by_contra! hlt
      refine twoFree_not_negCov r g hlt ?_
      have := H (r + 2) 3 (twoFree r) (onZero g) 0 (twoFree_nonneg r)
        (fun j k => by unfold onZero; split_ifs <;> simp [hg0])
        (fun j => by
          unfold onZero
          split_ifs
          · exact hg
          · exact one_ordered)
        (by funext k; simp [onZero])
        {.inl 0} {.inr 1} (by simp) (by simp) (by simp)
        (fun x => (x (.inl 0) : ℝ)) (fun x => (x (.inr 1) : ℝ))
        ⟨fun _ _ h => Nat.cast_le.mpr (h (.inl 0)), fun x y h => by simp [h (.inl 0)]⟩
        ⟨fun _ _ h => Nat.cast_le.mpr (h (.inr 1)), fun x y h => by simp [h (.inr 1)]⟩
      exact this
    rcases (hg0 0).eq_or_lt with h0 | h0
    · refine ⟨0, 0, le_rfl, fun k => ?_⟩
      have z : ∀ k, g k = 0 := by
        intro k
        induction k with
        | zero => exact h0.symm
        | succ k ih =>
          have := eq k
          rw [ih, zero_mul] at this
          exact pow_eq_zero_iff (two_ne_zero) |>.mp this.symm
      rw [z k, zero_mul]
    · refine ⟨g 0, g 1 / g 0, div_nonneg (hg0 1) h0.le, ?_⟩
      have step : ∀ k, g (k + 1) = g k * (g 1 / g 0) := by
        intro k
        induction k with
        | zero => field_simp
        | succ k ih =>
          have e := eq k
          rcases (hg0 k).eq_or_lt with hk | hk
          · have h1 : g (k + 1) = 0 := by rw [ih, ← hk, zero_mul]
            have e' := eq (k + 1)
            rw [h1, zero_mul] at e'
            rw [h1, zero_mul]
            exact pow_eq_zero_iff (two_ne_zero) |>.mp e'.symm
          · refine mul_left_cancel₀ hk.ne' ?_
            change g k * g (k + 2) = _
            rw [e]
            rw [show g (k + 1) ^ 2 = g (k + 1) * g (k + 1) from sq _]
            nth_rewrite 1 [ih]
            ring
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [step, ih, pow_succ]; ring
  · rintro ⟨α, c, hc, h⟩ m n p w u hp hn hw rfl I J hI hJ hIJ f g' hf hg'
    exact marks_and_loads_NA hp hn hw u hc h hI hJ hIJ hf hg'

end IntervalUrns.SameBin
