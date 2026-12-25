module

public import research.IntervalUrns.PaperStatements
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Which balls are in a fixed urn: removing one ball

Notation for the files `SameBin*.lean`. For a weight tuple `w` and an urn `u`,
`shift u w` replaces `w u k` by `w u (k+1)`: it is the weight tuple seen by the
other balls when one ball has been put in urn `u`. `Z p w` is the total mass and
`Psi p w f u` the mass of the event that ball `f` is in urn `u`.

`Pair p w u z f` says that ball `f` is less likely to be in `u` when an extra
ball is put in `u` than when the extra ball is put in `z`.
`pair_of_exact` proves it when the count of `z` is exact, from the same
statement with one ball less, by marking a ball of urn `z`. The marking idea is
the one of Hiphex's Lean proof of the normalized matching property for interval
urns (repository lefttosolve2/open-math-agents).
-/

namespace IntervalUrns.SameBin

open IntervalUrns

variable {m n : ℕ}

/-- The weights seen by the other balls when one more ball is in urn `u`. -/
def shift (u : Fin n) (w : Fin n → ℕ → ℝ) : Fin n → ℕ → ℝ :=
  fun j k => if j = u then w j (k + 1) else w j k

/-- Total mass. -/
def Z (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ) : ℝ := ∑ a, mass p w a

/-- Mass of the event that ball `f` is in urn `u`. -/
def Psi (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ) (f : Fin m) (u : Fin n) : ℝ :=
  ∑ a, if a f = u then mass p w a else 0

/-- Remove ball `g`. -/
def drop (g : Fin (m + 1)) (p : Fin (m + 1) → Fin n → ℝ) : Fin m → Fin n → ℝ :=
  fun e => p (g.succAbove e)

/-- An extra ball in `u` makes ball `f` less likely to be in `u` than an extra ball in `z`. -/
def Pair (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ) (u z : Fin n) (f : Fin m) : Prop :=
  Psi p (shift u w) f u * Z p (shift z w) ≤ Psi p (shift z w) f u * Z p (shift u w)

theorem shift_nonneg {w : Fin n → ℕ → ℝ} (hw : ∀ j k, 0 ≤ w j k) (u : Fin n) :
    ∀ j k, 0 ≤ shift u w j k := by
  intro j k; unfold shift; split_ifs <;> exact hw ..

theorem shift_ordered {w : Fin n → ℕ → ℝ} (hw : ∀ j, Ordered (w j)) (u : Fin n) :
    ∀ j, Ordered (shift u w j) := by
  intro j a b hab
  by_cases h : j = u
  · simpa [shift, h] using hw u (a + 1) (b + 1) (by omega)
  · simpa [shift, h] using hw j a b hab

theorem shift_comm (u z : Fin n) (w : Fin n → ℕ → ℝ) :
    shift u (shift z w) = shift z (shift u w) := by
  funext j k; unfold shift; split_ifs <;> rfl

theorem mass_nonneg {p : Fin m → Fin n → ℝ} (hp : ∀ e j, 0 ≤ p e j)
    {w : Fin n → ℕ → ℝ} (hw : ∀ j k, 0 ≤ w j k) (a) : 0 ≤ mass p w a :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => hp ..) (Finset.prod_nonneg fun _ _ => hw ..)

theorem Z_nonneg {p : Fin m → Fin n → ℝ} (hp : ∀ e j, 0 ≤ p e j)
    {w : Fin n → ℕ → ℝ} (hw : ∀ j k, 0 ≤ w j k) : 0 ≤ Z p w :=
  Finset.sum_nonneg fun _ _ => mass_nonneg hp hw _

theorem Psi_nonneg {p : Fin m → Fin n → ℝ} (hp : ∀ e j, 0 ≤ p e j)
    {w : Fin n → ℕ → ℝ} (hw : ∀ j k, 0 ≤ w j k) (f u) : 0 ≤ Psi p w f u :=
  Finset.sum_nonneg fun a _ => by split_ifs <;> simp [mass_nonneg hp hw a]

theorem Psi_le_Z {p : Fin m → Fin n → ℝ} (hp : ∀ e j, 0 ≤ p e j)
    {w : Fin n → ℕ → ℝ} (hw : ∀ j k, 0 ≤ w j k) (f u) : Psi p w f u ≤ Z p w :=
  Finset.sum_le_sum fun a _ => by split_ifs <;> simp [mass_nonneg hp hw a]

theorem occupancy_insertNth (g : Fin (m + 1)) (b : Fin n) (a : Fin m → Fin n) (j : Fin n) :
    occupancy (g.insertNth b a : Fin (m + 1) → Fin n) j =
      occupancy a j + if j = b then 1 else 0 := by
  unfold occupancy
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ g]
  simp [eq_comm, add_comm]

theorem mass_insertNth (p : Fin (m + 1) → Fin n → ℝ) (w : Fin n → ℕ → ℝ)
    (g : Fin (m + 1)) (b : Fin n) (a : Fin m → Fin n) :
    mass p w (g.insertNth b a : Fin (m + 1) → Fin n) = p g b * mass (drop g p) (shift b w) a := by
  unfold mass
  rw [Fin.prod_univ_succAbove _ g]
  have : (∏ j, w j (occupancy (g.insertNth b a : Fin (m + 1) → Fin n) j)) =
      ∏ j, shift b w j (occupancy a j) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [occupancy_insertNth]
    unfold shift
    split_ifs <;> rfl
  rw [this]
  simp [drop, mul_assoc]

/-- Sum over assignments by the position of ball `g`. -/
theorem sum_split (g : Fin (m + 1)) (F : (Fin (m + 1) → Fin n) → ℝ) :
    ∑ a, F a = ∑ b, ∑ a : Fin m → Fin n, F (g.insertNth b a) := by
  rw [← (Fin.insertNthEquiv (fun _ => Fin n) g).sum_comp, Fintype.sum_prod_type]
  rfl

theorem Z_split (p : Fin (m + 1) → Fin n → ℝ) (w : Fin n → ℕ → ℝ) (g : Fin (m + 1)) :
    Z p w = ∑ b, p g b * Z (drop g p) (shift b w) := by
  unfold Z
  rw [sum_split g]
  simp_rw [mass_insertNth, Finset.mul_sum]

theorem Psi_split (p : Fin (m + 1) → Fin n → ℝ) (w : Fin n → ℕ → ℝ) (g : Fin (m + 1))
    (f : Fin m) (u : Fin n) :
    Psi p w (g.succAbove f) u = ∑ b, p g b * Psi (drop g p) (shift b w) f u := by
  unfold Psi
  rw [sum_split g]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mass_insertNth]
  simp

/-- Counting the balls of an urn whose count is exactly `t`. -/
theorem mark_sum {z : Fin n} {t : ℕ} (M : (Fin m → Fin n) → ℝ)
    (hM : ∀ a, occupancy a z ≠ t → M a = 0) :
    (t : ℝ) * ∑ a, M a = ∑ g, ∑ a, if a g = z then M a else 0 := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases h : occupancy a z = t
  · rw [← h]; rfl
  · simp [hM a h]

theorem mass_zero_of_exact {p : Fin m → Fin n → ℝ} {w : Fin n → ℕ → ℝ} {z : Fin n} {t : ℕ}
    (hz : ∀ k, k ≠ t → w z k = 0) (a : Fin m → Fin n) (h : occupancy a z ≠ t) :
    mass p w a = 0 := by
  unfold mass
  rw [Finset.prod_eq_zero (Finset.mem_univ z) (hz _ h), mul_zero]

theorem marked_Z (p : Fin (m + 1) → Fin n → ℝ) (w : Fin n → ℕ → ℝ) (g : Fin (m + 1))
    (z : Fin n) : (∑ a, if a g = z then mass p w a else 0) =
      p g z * Z (drop g p) (shift z w) := by
  rw [sum_split g]
  simp only [Fin.insertNth_apply_same, mass_insertNth]
  rw [Finset.sum_eq_single z]
  · simp [Z, Finset.mul_sum]
  · intro b _ hb; simp [hb]
  · simp

theorem marked_Psi (p : Fin (m + 1) → Fin n → ℝ) (w : Fin n → ℕ → ℝ) (g : Fin (m + 1))
    (f : Fin m) (z u : Fin n) :
    (∑ a, if a g = z then (if a (g.succAbove f) = u then mass p w a else 0) else 0) =
      p g z * Psi (drop g p) (shift z w) f u := by
  rw [sum_split g]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mass_insertNth]
  rw [Finset.sum_eq_single z]
  · simp [Psi, Finset.mul_sum]
  · intro b _ hb; simp [hb]
  · simp

/-- **Marking a ball of an exact urn.** If the weight of `z` lives on one count,
`Pair` for `m + 1` balls follows from `Pair` for `m` balls. -/
theorem pair_of_exact {p : Fin (m + 1) → Fin n → ℝ} (hp : ∀ e j, 0 ≤ p e j)
    {w : Fin n → ℕ → ℝ} (hw : ∀ j k, 0 ≤ w j k) {u z : Fin n} (huz : z ≠ u)
    {t : ℕ} (ht : ∀ k, k ≠ t → w z k = 0) (f : Fin (m + 1))
    (ih : ∀ g : Fin (m + 1), ∀ f' : Fin m, ∀ b, b ≠ u → Pair (drop g p) (shift z w) u b f') :
    Pair p w u z f := by
  have hd (g) : ∀ e j, 0 ≤ drop g p e j := fun e j => hp ..
  have hs := shift_nonneg hw
  unfold Pair
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · have h0 (a : Fin (m + 1) → Fin n) : mass p (shift z w) a = 0 := by
      unfold mass
      rw [Finset.prod_eq_zero (Finset.mem_univ z) (by simp [shift, ht]), mul_zero]
    simp [Z, Psi, h0]
  have hex : ∀ k, k ≠ t → shift u w z k = 0 := fun k hk => by simp [shift, huz, ht k hk]
  have eZ := mark_sum (z := z) (t := t) (mass p (shift u w)) (mass_zero_of_exact hex)
  have eP := mark_sum (z := z) (t := t) (fun a => if a f = u then mass p (shift u w) a else 0)
    (fun a h => by simp [mass_zero_of_exact hex a h])
  have key (g : Fin (m + 1)) :
      (∑ a, if a g = z then (if a f = u then mass p (shift u w) a else 0) else 0) *
          Z p (shift z w) ≤
        Psi p (shift z w) f u * (∑ a, if a g = z then mass p (shift u w) a else 0) := by
    rw [marked_Z]
    by_cases hg : f = g
    · subst hg
      have : (∑ a : Fin (m + 1) → Fin n,
          if a f = z then (if a f = u then mass p (shift u w) a else 0) else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => by
          by_cases h : a f = z
          · simp [h, huz]
          · simp [h]
      rw [this, zero_mul]
      exact mul_nonneg (Psi_nonneg hp (hs z) ..)
        (mul_nonneg (hp ..) (Z_nonneg (hd _) (shift_nonneg (hs u) z)))
    · obtain ⟨f', rfl⟩ := Fin.exists_succAbove_eq hg
      rw [marked_Psi, Z_split p _ g, Psi_split p _ g, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun b _ => ?_
      have hpp := mul_nonneg (hp g z) (hp g b)
      by_cases hb : b = u
      · subst hb
        rw [shift_comm z b w]
        exact le_of_eq (by ring)
      · have h := ih g f' b hb
        unfold Pair at h
        rw [shift_comm u z w] at h
        nlinarith [mul_le_mul_of_nonneg_left h hpp]
  have hsum := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => key g
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← eZ, ← eP] at hsum
  have htr : (0 : ℝ) < t := by exact_mod_cast htpos
  change (t : ℝ) * Psi p (shift u w) f u * Z p (shift z w) ≤
    Psi p (shift z w) f u * ((t : ℝ) * Z p (shift u w)) at hsum
  exact le_of_mul_le_mul_left (by linarith) htr

/-- All urns other than `u` have exact counts. -/
def Exact (u : Fin n) (w : Fin n → ℕ → ℝ) : Prop :=
  ∀ j, j ≠ u → ∃ t, ∀ k, k ≠ t → w j k = 0

theorem Exact.shift {u : Fin n} {w : Fin n → ℕ → ℝ} (h : Exact u w) (z : Fin n) :
    Exact u (shift z w) := by
  intro j hj
  obtain ⟨t, ht⟩ := h j hj
  by_cases hz : j = z
  · refine ⟨t - 1, fun k hk => ?_⟩
    simp only [SameBin.shift, hz, ite_true]
    exact hz ▸ ht _ (by omega)
  · exact ⟨t, fun k hk => by simpa [SameBin.shift, hz] using ht k hk⟩

/-- `Pair` when the counts of all urns other than `u` are exact. -/
theorem pair_exact : ∀ (m : ℕ) (p : Fin m → Fin n → ℝ), (∀ e j, 0 ≤ p e j) →
    ∀ (w : Fin n → ℕ → ℝ), (∀ j k, 0 ≤ w j k) → ∀ u, Exact u w →
    ∀ z, z ≠ u → ∀ f, Pair p w u z f
  | 0, _, _, _, _, _, _, _, _, f => f.elim0
  | m + 1, p, hp, w, hw, u, he, z, hz, f => by
      obtain ⟨t, ht⟩ := he z hz
      exact pair_of_exact hp hw hz ht f fun g f' b hb =>
        pair_exact m (drop g p) (fun _ _ => hp ..) (SameBin.shift z w) (shift_nonneg hw z) u
          (he.shift z) b hb f'

end IntervalUrns.SameBin
