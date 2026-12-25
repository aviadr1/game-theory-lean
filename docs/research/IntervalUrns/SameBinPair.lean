module

public import research.IntervalUrns.SameBinMatching
public import research.IntervalUrns.SameBinTransport
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Two balls in a fixed urn are negatively correlated, for every log-concave tilt

`pair_all` is the main inequality: an extra ball in `u` makes ball `f` less
likely to be in `u` than an extra ball in another urn `z`. The weights are
arbitrary nonnegative log-concave weights without internal zeros, including the
weight of `u` itself. `same_bin_cov_nonpos` is the resulting covariance
inequality for two balls.
-/

namespace IntervalUrns.SameBin

open IntervalUrns Finset
open _root_.IntervalUrns.Extensions (marginalMass)

variable {m n : ℕ}

/-- Two sequences ordered by ratio against two sequences ordered by ratio. -/
theorem ratio_sums (N : ℕ) {α β F G : ℕ → ℝ}
    (h1 : ∀ l k, l ≤ k → α k * β l ≤ α l * β k)
    (h2 : ∀ l k, l ≤ k → F l * G k ≤ F k * G l) :
    (∑ l ∈ range N, α l * F l) * (∑ k ∈ range N, β k * G k) ≤
      (∑ l ∈ range N, β l * F l) * (∑ k ∈ range N, α k * G k) := by
  have e1 : (∑ l ∈ range N, α l * F l) * (∑ k ∈ range N, β k * G k) =
      ∑ l ∈ range N, ∑ k ∈ range N, α l * F l * (β k * G k) := sum_mul_sum ..
  have e1' : (∑ l ∈ range N, α l * F l) * (∑ k ∈ range N, β k * G k) =
      ∑ l ∈ range N, ∑ k ∈ range N, α k * F k * (β l * G l) := by rw [e1, sum_comm]
  have e2 : (∑ l ∈ range N, β l * F l) * (∑ k ∈ range N, α k * G k) =
      ∑ l ∈ range N, ∑ k ∈ range N, β l * F l * (α k * G k) := sum_mul_sum ..
  have e2' : (∑ l ∈ range N, β l * F l) * (∑ k ∈ range N, α k * G k) =
      ∑ l ∈ range N, ∑ k ∈ range N, β k * F k * (α l * G l) := by rw [e2, sum_comm]
  have : 0 ≤ ∑ l ∈ range N, ∑ k ∈ range N,
      (α l * β k - α k * β l) * (F k * G l - F l * G k) := by
    refine sum_nonneg fun l _ => sum_nonneg fun k _ => ?_
    rcases le_total l k with h | h
    · exact mul_nonneg (by linarith [h1 l k h]) (by linarith [h2 l k h])
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [h1 k l h]) (by linarith [h2 k l h])
  have e : ∑ l ∈ range N, ∑ k ∈ range N,
      (α l * β k - α k * β l) * (F k * G l - F l * G k) =
      (∑ l ∈ range N, ∑ k ∈ range N, β l * F l * (α k * G k)) +
      (∑ l ∈ range N, ∑ k ∈ range N, β k * F k * (α l * G l)) -
      (∑ l ∈ range N, ∑ k ∈ range N, α l * F l * (β k * G k)) -
      (∑ l ∈ range N, ∑ k ∈ range N, α k * F k * (β l * G l)) := by
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by ring
  rw [e, ← e1, ← e1', ← e2, ← e2'] at this
  linarith

theorem occ_lt (a : Fin m → Fin n) (z : Fin n) : occupancy a z < m + 1 := by
  have : occupancy a z ≤ (univ : Finset (Fin m)).card := card_filter_le _ _
  simpa [Nat.lt_succ_iff] using this

/-- Splitting a sum by the count of `z`. -/
theorem sum_level (z : Fin n) (g : ℕ → ℝ) (M : (Fin m → Fin n) → ℝ) :
    ∑ a, g (occupancy a z) * M a =
      ∑ t ∈ range (m + 1), g t * ∑ a, if occupancy a z = t then M a else 0 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (occupancy a z)]
  · simp
  · intro t _ ht; simp [Ne.symm ht]
  · intro h; exact absurd (mem_range.mpr (occ_lt a z)) h

theorem mass_scale (p : Fin m → Fin n → ℝ) {w w' : Fin n → ℕ → ℝ} {z : Fin n}
    (h : ∀ j, j ≠ z → w j = w' j) (a : Fin m → Fin n) {c : ℝ}
    (hc : w z (occupancy a z) = c * w' z (occupancy a z)) :
    mass p w a = c * mass p w' a := by
  unfold mass
  rw [← mul_prod_erase univ (fun j => w j (occupancy a j)) (mem_univ z),
    ← mul_prod_erase univ (fun j => w' j (occupancy a j)) (mem_univ z), hc,
    show ∏ j ∈ univ.erase z, w j (occupancy a j) = ∏ j ∈ univ.erase z, w' j (occupancy a j) from
      prod_congr rfl fun j hj => by rw [h j (ne_of_mem_erase hj)]]
  ring

theorem marg_scale (p : Fin m → Fin n → ℝ) {w w' : Fin n → ℕ → ℝ} {z : Fin n} {t : ℕ}
    (h : ∀ j, j ≠ z → w j = w' j) {c : ℝ} (hc : w z t = c * w' z t) :
    marginalMass p w z t = c * marginalMass p w' z t := by
  unfold marginalMass
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  split_ifs with ha
  · exact mass_scale p h a (by rw [ha, hc])
  · simp

theorem psiAt_scale (p : Fin m → Fin n → ℝ) {w w' : Fin n → ℕ → ℝ} {z : Fin n} {t : ℕ}
    (f : Fin m) (u : Fin n)
    (h : ∀ j, j ≠ z → w j = w' j) {c : ℝ} (hc : w z t = c * w' z t) :
    PsiAt p w f u z t = c * PsiAt p w' f u z t := by
  unfold PsiAt
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  split_ifs with ha
  · exact mass_scale p h a (by rw [ha, hc])
  · simp
  · simp

theorem Z_levels (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ) (z : Fin n) :
    Z p w = ∑ t ∈ range (m + 1), marginalMass p w z t := by
  have := sum_level z (fun _ => 1) (mass p w)
  simpa [Z, marginalMass] using this

theorem Psi_levels (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ) (f : Fin m) (u z : Fin n) :
    Psi p w f u = ∑ t ∈ range (m + 1), PsiAt p w f u z t := by
  have := sum_level z (fun _ => 1) (fun a => if a f = u then mass p w a else 0)
  simpa [Psi, PsiAt] using this

theorem Z_exact {p : Fin m → Fin n → ℝ} {w : Fin n → ℕ → ℝ} {z : Fin n} {t : ℕ}
    (hz : ∀ k, k ≠ t → w z k = 0) : Z p w = marginalMass p w z t := by
  unfold Z marginalMass
  refine sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rfl
  · exact mass_zero_of_exact hz a h

theorem Psi_exact {p : Fin m → Fin n → ℝ} {w : Fin n → ℕ → ℝ} {z : Fin n} {t : ℕ}
    (hz : ∀ k, k ≠ t → w z k = 0) (f : Fin m) (u : Fin n) :
    Psi p w f u = PsiAt p w f u z t := by
  unfold Psi PsiAt
  refine sum_congr rfl fun a _ => ?_
  by_cases h : occupancy a z = t
  · simp [h]
  · simp [h, mass_zero_of_exact hz a h]

/-- Replace the weight of `z`. -/
def setw (z : Fin n) (g : ℕ → ℝ) (w : Fin n → ℕ → ℝ) : Fin n → ℕ → ℝ :=
  fun j k => if j = z then g k else w j k

theorem setw_nonneg {w : Fin n → ℕ → ℝ} (hw : ∀ j k, 0 ≤ w j k) (z : Fin n) {g : ℕ → ℝ}
    (hg : ∀ k, 0 ≤ g k) : ∀ j k, 0 ≤ setw z g w j k := by
  intro j k; unfold setw; split_ifs
  · exact hg k
  · exact hw j k

theorem setw_ordered {w : Fin n → ℕ → ℝ} (hw : ∀ j, Ordered (w j)) (z : Fin n) {g : ℕ → ℝ}
    (hg : Ordered g) : ∀ j, Ordered (setw z g w j) := by
  intro j a b hab
  by_cases h : j = z
  · simpa [setw, h] using hg a b hab
  · simpa [setw, h] using hw j a b hab

/-- The weight concentrated on the count `t`. -/
def dirac (t : ℕ) : ℕ → ℝ := fun k => if k = t then 1 else 0

theorem dirac_nonneg (t k : ℕ) : 0 ≤ dirac t k := by unfold dirac; split_ifs <;> norm_num

theorem dirac_ordered (t : ℕ) : Ordered (dirac t) := by
  intro i j hij
  unfold dirac
  split_ifs <;> first | omega | norm_num

/-- Mass of `B_u = i` and `B_z = t`. -/
def joint (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ) (u z : Fin n) (i t : ℕ) : ℝ :=
  ∑ a, if occupancy a u = i ∧ occupancy a z = t then mass p w a else 0

theorem marg_levels (p : Fin m → Fin n → ℝ) {w w' : Fin n → ℕ → ℝ} {u z : Fin n} (t : ℕ)
    (h : ∀ j, j ≠ u → w j = w' j) (h1 : ∀ k, w' u k = 1) :
    marginalMass p w z t = ∑ i ∈ range (m + 1), w u i * joint p w' u z i t := by
  have H := sum_level u (w u) (fun a => if occupancy a z = t then mass p w' a else 0)
  unfold marginalMass joint
  calc _ = ∑ a, w u (occupancy a u) * (if occupancy a z = t then mass p w' a else 0) := by
        refine sum_congr rfl fun a _ => ?_
        split_ifs
        · exact mass_scale p h a (by rw [h1, mul_one])
        · simp
    _ = _ := by
        rw [H]
        refine sum_congr rfl fun i _ => ?_
        congr 1
        refine sum_congr rfl fun a _ => ?_
        by_cases h1 : occupancy a u = i <;> by_cases h2 : occupancy a z = t <;> simp [h1, h2]

theorem one_ordered : Ordered (fun _ => (1 : ℝ)) := fun _ _ _ => le_rfl

/-- One more unit of weight shift at `u`: ball `f` is less likely to be in `u`. -/
theorem psi_shift {p : Fin m → Fin n → ℝ} (hp : ∀ e j, 0 ≤ p e j)
    {w : Fin n → ℕ → ℝ} (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (f : Fin m) (u : Fin n) :
    Psi p (shift u w) f u * Z p w ≤ Psi p w f u * Z p (shift u w) := by
  set O := setw u (fun _ => 1) w with hO
  have a1 (t) : PsiAt p (shift u w) f u u t = w u (t + 1) * PsiAt p O f u u t :=
    psiAt_scale p f u (fun j hj => by funext k; simp [shift, hO, setw, hj]) (by simp [shift, hO, setw])
  have a2 (t) : marginalMass p w u t = w u t * marginalMass p O u t :=
    marg_scale p (fun j hj => by funext k; simp [hO, setw, hj]) (by simp [hO, setw])
  have a3 (t) : PsiAt p w f u u t = w u t * PsiAt p O f u u t :=
    psiAt_scale p f u (fun j hj => by funext k; simp [hO, setw, hj]) (by simp [hO, setw])
  have a4 (t) : marginalMass p (shift u w) u t = w u (t + 1) * marginalMass p O u t :=
    marg_scale p (fun j hj => by funext k; simp [shift, hO, setw, hj]) (by simp [shift, hO, setw])
  rw [Psi_levels p _ f u u, Psi_levels p _ f u u, Z_levels p _ u, Z_levels p _ u]
  simp_rw [a1, a2, a3, a4]
  refine ratio_sums (m + 1) (α := fun l => w u (l + 1)) (β := w u) ?_ ?_
  · intro l k hlk
    have := hw u l k hlk
    linarith
  · intro l k hlk
    exact matching_one_ball hp (setw_nonneg hn u fun _ => zero_le_one)
      (setw_ordered hw u one_ordered) f u hlk

/-- Masses of `B_z = t` when an extra ball sits in `b`, the extra ball being counted. -/
def extra (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ) (z b : Fin n) (t : ℕ) : ℝ :=
  ∑ a : Fin m → Fin n,
    if occupancy a z + (if z = b then 1 else 0) = t then mass p (shift b w) a else 0

theorem extra_ne (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ) {z b : Fin n} (h : z ≠ b) (t : ℕ) :
    extra p w z b t = marginalMass p (shift b w) z t := by
  simp [extra, marginalMass, h]

theorem extra_succ (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ) (z : Fin n) (t : ℕ) :
    extra p w z z (t + 1) = marginalMass p (shift z w) z t := by
  simp [extra, marginalMass]

theorem extra_zero (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ) (z : Fin n) :
    extra p w z z 0 = 0 := by
  simp [extra]

theorem marg_split (p : Fin (m + 1) → Fin n → ℝ) (w : Fin n → ℕ → ℝ) (g : Fin (m + 1))
    (z : Fin n) (t : ℕ) :
    marginalMass p w z t = ∑ b, p g b * extra (drop g p) w z b t := by
  unfold marginalMass extra
  rw [sum_split g]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mass_insertNth, occupancy_insertNth]
  simp

theorem psiAt_split_self (p : Fin (m + 1) → Fin n → ℝ) (w : Fin n → ℕ → ℝ) (g : Fin (m + 1))
    (v z : Fin n) (t : ℕ) :
    PsiAt p w g v z t = p g v * extra (drop g p) w z v t := by
  unfold PsiAt extra
  rw [sum_split g, sum_eq_single v]
  · rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mass_insertNth, occupancy_insertNth]
    simp
  · intro b _ hb; simp [hb]
  · simp

/-- Adding an extra ball that chooses between `u` and `z`: normalized matching for that ball. -/
theorem extra_ratio {p : Fin m → Fin n → ℝ} (hp : ∀ e j, 0 ≤ p e j)
    {w : Fin n → ℕ → ℝ} (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    {u z : Fin n} (hzu : z ≠ u) {t r : ℕ} (htr : t ≤ r) :
    extra p w z u r * extra p w z z t ≤ extra p w z u t * extra p w z z r := by
  let q : Fin (m + 1) → Fin n → ℝ :=
    Fin.cons (fun b => (if b = u then 1 else 0) + if b = z then 1 else 0) p
  have hq : ∀ e j, 0 ≤ q e j := by
    intro e j
    refine Fin.cases ?_ (fun e => ?_) e
    · simp only [q, Fin.cons_zero]; positivity
    · simpa [q] using hp e j
  have hd : drop 0 q = p := by funext e j; simp [drop, q]
  have H := matching_one_ball hq hn hw 0 z htr
  have hm (s) : marginalMass q w z s = extra p w z u s + extra p w z z s := by
    rw [marg_split q w 0, hd]
    simp [q, add_mul, sum_add_distrib]
  have hs (s) : PsiAt q w 0 z z s = extra p w z z s := by
    rw [psiAt_split_self, hd]; simp [q, hzu]
  rw [hm, hm, hs, hs] at H
  linarith

/-- An extra ball in `u` against no extra ball: ratio order in the count of `z`. -/
theorem shift_ratio {p : Fin m → Fin n → ℝ} (hp : ∀ e j, 0 ≤ p e j)
    {w : Fin n → ℕ → ℝ} (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    {u z : Fin n} (hz : u ≠ z) {t r : ℕ} (htr : t ≤ r) :
    marginalMass p (shift u w) z t * marginalMass p w z r ≤
      marginalMass p (shift u w) z r * marginalMass p w z t := by
  set U := setw u (fun _ => 1) w with hU
  have q1 (s) : marginalMass p (shift u w) z s =
      ∑ i ∈ range (m + 1), w u (i + 1) * joint p U u z i s := by
    have := marg_levels p (w := shift u w) (w' := U) (u := u) (z := z) s
      (fun j hj => by funext k; simp [shift, hU, setw, hj]) (fun k => by simp [hU, setw])
    simpa [shift] using this
  have q2 (s) : marginalMass p w z s = ∑ i ∈ range (m + 1), w u i * joint p U u z i s :=
    marg_levels p s (fun j hj => by funext k; simp [hU, setw, hj]) (fun k => by simp [hU, setw])
  rw [q1, q2, q1, q2]
  have H := ratio_sums (m + 1) (α := fun i => w u (i + 1)) (β := w u)
    (F := fun i => joint p U u z i t) (G := fun i => joint p U u z i r)
    (fun l k hlk => by have := hw u l k hlk; linarith)
    (fun l k hlk => by
      have := PaperStatements.two_urn_rr2 p hp U (setw_nonneg hn u fun _ => zero_le_one)
        (setw_ordered hw u one_ordered) u z hz hlk htr
      unfold joint
      linarith)
  linarith

/-- **The pair inequality for all tilts.** -/
theorem pair_all : ∀ (m : ℕ) (p : Fin m → Fin n → ℝ), (∀ e j, 0 ≤ p e j) →
    ∀ (w : Fin n → ℕ → ℝ), (∀ j k, 0 ≤ w j k) → (∀ j, Ordered (w j)) →
    ∀ u z, z ≠ u → ∀ f, Pair p w u z f
  | 0, _, _, _, _, _, _, _, _, f => f.elim0
  | m + 1, p, hp, w, hn, hw, u, z, hz, f => by
    have hz' : u ≠ z := hz.symm
    set O := setw z (fun _ => 1) w with hO
    have hOn : ∀ j k, 0 ≤ O j k := setw_nonneg hn z fun _ => zero_le_one
    have hOo : ∀ j, Ordered (O j) := setw_ordered hw z one_ordered
    let g1 (t : ℕ) := marginalMass p (shift u O) z t
    let g2 (t : ℕ) := marginalMass p O z t
    let h1 (t : ℕ) := PsiAt p (shift u O) f u z t
    let h2 (t : ℕ) := PsiAt p O f u z t
    -- general weights at `z` in terms of `O`
    have su (g : ℕ → ℝ) : ∀ j, j ≠ z → shift u (setw z g w) j = shift u O j := by
      intro j hj; funext k; simp [shift, hO, setw, hj]
    have sz (g : ℕ → ℝ) : ∀ j, j ≠ z → shift z (setw z g w) j = O j := by
      intro j hj; funext k; simp [shift, hO, setw, hj]
    have s0 (g : ℕ → ℝ) : ∀ j, j ≠ z → setw z g w j = O j := by
      intro j hj; funext k; simp [hO, setw, hj]
    have hself : setw z (w z) w = w := by
      funext j k; unfold setw; split_ifs with h
      · rw [h]
      · rfl
    have m1 (g : ℕ → ℝ) (t) : marginalMass p (shift u (setw z g w)) z t = g t * g1 t :=
      marg_scale p (su g) (by simp [shift, hO, setw, hz])
    have m2 (g : ℕ → ℝ) (t) : marginalMass p (shift z (setw z g w)) z t = g (t + 1) * g2 t :=
      marg_scale p (sz g) (by simp [shift, hO, setw])
    have m3 (g : ℕ → ℝ) (t) : marginalMass p (setw z g w) z t = g t * g2 t :=
      marg_scale p (s0 g) (by simp [hO, setw])
    have n1 (g : ℕ → ℝ) (t) : PsiAt p (shift u (setw z g w)) f u z t = g t * h1 t :=
      psiAt_scale p f u (su g) (by simp [shift, hO, setw, hz])
    have n2 (g : ℕ → ℝ) (t) : PsiAt p (shift z (setw z g w)) f u z t = g (t + 1) * h2 t :=
      psiAt_scale p f u (sz g) (by simp [shift, hO, setw])
    have n3 (g : ℕ → ℝ) (t) : PsiAt p (setw z g w) f u z t = g t * h2 t :=
      psiAt_scale p f u (s0 g) (by simp [hO, setw])
    -- equal totals: exact weight of `z`
    have A (t : ℕ) : h1 (t + 1) * g2 t ≤ h2 t * g1 (t + 1) := by
      have vn := setw_nonneg hn z (dirac_nonneg (t + 1))
      have vo := setw_ordered hw z (dirac_ordered (t + 1))
      have ht : ∀ k, k ≠ t + 1 → setw z (dirac (t + 1)) w z k = 0 := fun k hk => by
        simp [setw, dirac, hk]
      have H := pair_of_exact hp vn hz ht f fun g f' b hb =>
        pair_all m (drop g p) (fun _ _ => hp ..) _ (shift_nonneg vn z) (shift_ordered vo z)
          u b hb f'
      have k1 : ∀ k, k ≠ t + 1 → shift u (setw z (dirac (t + 1)) w) z k = 0 := fun k hk => by
        simp [shift, hz, ht k hk]
      have k2 : ∀ k, k ≠ t → shift z (setw z (dirac (t + 1)) w) z k = 0 := fun k hk => by
        simp [shift, ht (k + 1) (by omega)]
      unfold Pair at H
      rw [Psi_exact k1, Z_exact k2, Psi_exact k2, Z_exact k1, m1, m2, n1, n2] at H
      simpa [dirac] using H
    -- adjacent totals
    have B (t : ℕ) : h1 t * g2 t ≤ h2 t * g1 t := by
      have vn := setw_nonneg hn z (dirac_nonneg t)
      have vo := setw_ordered hw z (dirac_ordered t)
      have ht : ∀ k, k ≠ t → setw z (dirac t) w z k = 0 := fun k hk => by
        simp [setw, dirac, hk]
      have H := psi_shift hp vn vo f u
      have k1 : ∀ k, k ≠ t → shift u (setw z (dirac t) w) z k = 0 := fun k hk => by
        simp [shift, hz, ht k hk]
      rw [Psi_exact k1, Z_exact ht, Psi_exact ht, Z_exact k1, m1, m3, n1, n3] at H
      simpa [dirac] using H
    -- the two totals are ordered by ratio
    have C (t r : ℕ) (htr : t ≤ r) : g1 t * g2 r ≤ g1 r * g2 t :=
      shift_ratio hp hOn hOo hz' htr
    have a1 (t) : extra p w z u t = w z t * g1 t := by
      rw [extra_ne p w hz, ← m1, hself]
    have a2 (t) : extra p w z z (t + 1) = w z (t + 1) * g2 t := by
      rw [extra_succ, ← m2, hself]
    let s2 : ℕ → ℝ := fun t => Nat.casesOn t 0 fun t => PsiAt p (shift z w) f u z t
    have b1 (t) : PsiAt p (shift u w) f u z t = w z t * h1 t := by rw [← n1, hself]
    have b2 (t) : s2 (t + 1) = w z (t + 1) * h2 t := by
      change PsiAt p (shift z w) f u z t = _; rw [← n2, hself]
    have bd (v : Fin n → ℕ → ℝ) (hv : ∀ j k, 0 ≤ v j k) (t) :
        0 ≤ PsiAt p v f u z t ∧ PsiAt p v f u z t ≤ marginalMass p v z t := by
      unfold PsiAt marginalMass
      constructor
      · refine sum_nonneg fun a _ => ?_
        have := mass_nonneg hp hv a
        split_ifs <;> simp [this]
      · refine sum_le_sum fun a _ => ?_
        have := mass_nonneg hp hv a
        split_ifs <;> simp [this]
    have T := transport (a1 := extra p w z u) (a2 := extra p w z z)
      (s1 := PsiAt p (shift u w) f u z) (s2 := s2) (m + 1 + 1)
      (fun t => by rw [extra_ne p w hz]; exact bd _ (shift_nonneg hn u) t)
      (fun t => by
        cases t with
        | zero => exact ⟨le_rfl, (extra_zero p w z).ge⟩
        | succ t => rw [extra_succ]; exact bd _ (shift_nonneg hn z) t)
      (fun t ht => by
        rw [extra_ne p w hz]
        unfold marginalMass
        refine sum_eq_zero fun a _ => ?_
        have := occ_lt a z
        rw [ite_eq_right (by omega)])
      (extra_zero p w z)
      (fun t => by
        cases t with
        | zero => rw [extra_zero]; simp [s2]
        | succ t =>
          rw [a1, a2, b1, b2]
          nlinarith [mul_le_mul_of_nonneg_left (A t) (mul_self_nonneg (w z (t + 1)))])
      (fun t => by
        rw [a1, a2, b1, b2]
        nlinarith [mul_le_mul_of_nonneg_left (B t) (mul_nonneg (hn z t) (hn z (t + 1)))])
      (fun t r htr => extra_ratio hp hn hw hz htr)
      (fun t r htr => by
        rw [a1, a1, a2, a2]
        have x1 := hw z t r htr
        have x2 := C t r htr
        have p1 : 0 ≤ g1 r := sum_nonneg fun a _ => by
          have := mass_nonneg hp (shift_nonneg hOn u) a
          split_ifs <;> simp [this]
        have p2 : 0 ≤ g2 t := sum_nonneg fun a _ => by
          have := mass_nonneg hp hOn a
          split_ifs <;> simp [this]
        calc _ = (w z t * w z (r + 1)) * (g1 t * g2 r) := by ring
          _ ≤ (w z t * w z (r + 1)) * (g1 r * g2 t) :=
            mul_le_mul_of_nonneg_left x2 (mul_nonneg (hn ..) (hn ..))
          _ ≤ (w z (t + 1) * w z r) * (g1 r * g2 t) :=
            mul_le_mul_of_nonneg_right x1 (mul_nonneg p1 p2)
          _ = _ := by ring)
    rw [sum_range_succ' (extra p w z z), sum_range_succ' s2, extra_zero] at T
    unfold Pair
    rw [Psi_levels p _ f u z, Psi_levels p _ f u z, Z_levels p _ z, Z_levels p _ z]
    simp only [extra_succ, extra_ne p w hz] at T
    simpa [s2] using T

/-- Indicator of ball `e` being in urn `u`. -/
def inU (u : Fin n) (e : Fin m) (a : Fin m → Fin n) : ℝ := if a e = u then 1 else 0

/-- **Two balls in a fixed urn are negatively correlated** for every nonnegative
`p` and all log-concave occupancy weights. -/
theorem same_bin_cov_nonpos {p : Fin m → Fin n → ℝ} (hp : ∀ e j, 0 ≤ p e j)
    {w : Fin n → ℕ → ℝ} (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (u : Fin n) {e f : Fin m} (hef : f ≠ e) :
    negCov (mass p w) (inU u e) (inU u f) := by
  cases m with
  | zero => exact e.elim0
  | succ m =>
    obtain ⟨f', rfl⟩ := Fin.exists_succAbove_eq hef
    have h1 : ∑ a, mass p w a * (inU u e a * inU u (e.succAbove f') a) =
        p e u * Psi (drop e p) (shift u w) f' u := by
      rw [← marked_Psi]
      refine sum_congr rfl fun a _ => ?_
      unfold inU; split_ifs <;> simp
    have h2 : ∑ a, mass p w a * inU u e a = p e u * Z (drop e p) (shift u w) := by
      rw [← marked_Z]
      refine sum_congr rfl fun a _ => ?_
      unfold inU; split_ifs <;> simp
    have h3 : ∑ a, mass p w a * inU u (e.succAbove f') a = Psi p w (e.succAbove f') u := by
      unfold Psi
      refine sum_congr rfl fun a _ => ?_
      unfold inU; split_ifs <;> simp
    unfold negCov
    rw [h1, h2, h3, Psi_split, show ∑ a, mass p w a = Z p w from rfl, Z_split p w e,
      sum_mul, mul_sum]
    refine sum_le_sum fun b _ => ?_
    by_cases hb : b = u
    · subst hb; exact le_of_eq (by ring)
    · have H := pair_all m (drop e p) (fun _ _ => hp ..) w hn hw u b hb f'
      unfold Pair at H
      nlinarith [mul_le_mul_of_nonneg_left H (mul_nonneg (hp e u) (hp e b))]

end IntervalUrns.SameBin
