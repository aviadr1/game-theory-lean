module

public import research.IntervalUrns.SameBinBasic
public import research.IntervalUrns.Extensions
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Normalized matching for one ball

`matching_one_ball`: for every nonnegative `p` and all log-concave occupancy
weights, the conditional probability that ball `f` is in urn `u` given
`B_u = k` is nondecreasing in `k` (cross-multiplied).

The conditional probability of `f ∈ u` given the counts `c` of all other urns
decreases in `c` (`pair_exact`), and those counts decrease stochastically in
`B_u` (`PaperStatements.tilted_slice_compare`). Kahn and Neiman's Question 17
for interval weights was first answered by Hiphex.
-/

namespace IntervalUrns.SameBin

open IntervalUrns Finset
open _root_.IntervalUrns.Extensions (marginalMass)

variable {m n : ℕ}

/-- Mass of `B_u = k` and `f ∈ v`. -/
def PsiAt (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ) (f : Fin m) (v u : Fin n) (k : ℕ) : ℝ :=
  ∑ a, if occupancy a u = k then (if a f = v then mass p w a else 0) else 0

/-- Exact counts `c` outside `u`, no weight on `u`. -/
def at_ (u : Fin n) (c : Counts n) : Fin n → ℕ → ℝ :=
  fun j k => if j = u then 1 else if k = c j then 1 else 0

theorem at_nonneg (u : Fin n) (c : Counts n) : ∀ j k, 0 ≤ at_ u c j k := by
  intro j k; unfold at_; split_ifs <;> norm_num

theorem at_exact (u : Fin n) (c : Counts n) : Exact u (at_ u c) :=
  fun j hj => ⟨c j, fun k hk => by simp [at_, hj, hk]⟩

theorem shift_at_self (u : Fin n) (c : Counts n) : shift u (at_ u c) = at_ u c := by
  funext j k; unfold shift at_; split_ifs <;> rfl

theorem shift_at_ne {u v : Fin n} (h : v ≠ u) (c : Counts n) :
    shift v (at_ u (Function.update c v (c v + 1))) = at_ u c := by
  funext j k
  unfold shift at_
  by_cases hj : j = v
  · subst hj; simp [h]
  · simp [hj]

/-- Conditional probability of `f ∈ u` given the counts `c` outside `u`. -/
noncomputable def E (p : Fin m → Fin n → ℝ) (f : Fin m) (u : Fin n) (c : Counts n) : ℝ :=
  Psi p (at_ u c) f u / Z p (at_ u c)

theorem Z_at_pos {p : Fin m → Fin n → ℝ} (hp : ∀ e j, 0 < p e j) {u : Fin n} {c : Counts n}
    {a : Fin m → Fin n} (ha : ∀ j, j ≠ u → occupancy a j = c j) : 0 < Z p (at_ u c) := by
  refine Finset.sum_pos' (fun a _ => mass_nonneg (fun e j => (hp e j).le) (at_nonneg u c) a)
    ⟨a, mem_univ _, ?_⟩
  refine mul_pos (prod_pos fun _ _ => hp ..) (prod_pos fun j _ => ?_)
  by_cases hj : j = u
  · simp [at_, hj]
  · simp [at_, hj, ha j hj]

theorem exists_of_Z_pos {p : Fin m → Fin n → ℝ} {u : Fin n} {c : Counts n}
    (h : Z p (at_ u c) ≠ 0) : ∃ a : Fin m → Fin n, ∀ j, j ≠ u → occupancy a j = c j := by
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨a, fun j hj => ?_⟩
  by_contra hne
  apply ha
  unfold mass
  rw [prod_eq_zero (mem_univ j) (by simp [at_, hj, hne]), mul_zero]

/-- Moving one ball from `v` to `u`. -/
theorem occupancy_update {a : Fin m → Fin n} {e : Fin m} {u v : Fin n} (he : a e = v)
    (huv : v ≠ u) (j : Fin n) (hj : j ≠ u) :
    occupancy (Function.update a e u) j + (if j = v then 1 else 0) = occupancy a j := by
  unfold occupancy
  by_cases hv : j = v
  · subst hv
    have : (univ.filter fun x => a x = j) =
        insert e (univ.filter fun x => Function.update a e u x = j) := by
      ext x
      by_cases hx : x = e
      · subst hx; simp [he]
      · simp [hx]
    rw [this, card_insert_of_notMem (by simp [Ne.symm hj])]
    simp
  · simp only [hv, ite_false, add_zero]
    congr 1
    ext x
    by_cases hx : x = e
    · subst hx; simp [he, Ne.symm hj, Ne.symm hv]
    · simp [Function.update_of_ne hx]

theorem E_nonneg {p : Fin m → Fin n → ℝ} (hp : ∀ e j, 0 < p e j) (f u) (c : Counts n) :
    0 ≤ E p f u c :=
  div_nonneg (Psi_nonneg (fun e j => (hp e j).le) (at_nonneg u c) f u)
    (Z_nonneg (fun e j => (hp e j).le) (at_nonneg u c))

theorem E_step {p : Fin m → Fin n → ℝ} (hp : ∀ e j, 0 < p e j) (f : Fin m) (u v : Fin n)
    (c : Counts n) : E p f u (Function.update c v (c v + 1)) ≤ E p f u c := by
  have hp' : ∀ e j, 0 ≤ p e j := fun e j => (hp e j).le
  by_cases hv : v = u
  · subst hv
    have : at_ v (Function.update c v (c v + 1)) = at_ v c := by
      funext j k; unfold at_
      by_cases hj : j = v
      · simp [hj]
      · simp [hj]
    unfold E; rw [this]
  set c' := Function.update c v (c v + 1) with hc'
  by_cases hz : Z p (at_ u c') = 0
  · have : E p f u c' = 0 := by unfold E; rw [hz, div_zero]
    rw [this]; exact E_nonneg hp f u c
  have q' : 0 < Z p (at_ u c') := (Z_nonneg hp' (at_nonneg u c')).lt_of_ne' hz
  have q : 0 < Z p (at_ u c) := by
    obtain ⟨a, ha⟩ := exists_of_Z_pos hz
    have hav : 0 < occupancy a v := by rw [ha v hv, hc']; simp
    obtain ⟨e, he⟩ := Finset.card_pos.mp hav
    have he : a e = v := (mem_filter.mp he).2
    refine Z_at_pos hp (a := Function.update a e u) fun j hj => ?_
    have h := occupancy_update he hv j hj
    rw [ha j hj, hc'] at h
    by_cases hjv : j = v
    · subst hjv; simpa using h
    · simpa [hjv, Function.update_of_ne hjv] using h
  have H := pair_exact m p hp' (at_ u c') (at_nonneg u c') u (at_exact u c') v hv f
  unfold Pair at H
  rw [shift_at_self, hc', shift_at_ne hv] at H
  exact (div_le_div_iff₀ q' q).mpr H

theorem E_antitone {p : Fin m → Fin n → ℝ} (hp : ∀ e j, 0 < p e j) (f : Fin m) (u : Fin n) :
    Antitone (E p f u) := by
  intro c d hcd
  obtain ⟨N, hN⟩ : ∃ N, ∑ j, (d j - c j) = N := ⟨_, rfl⟩
  induction N generalizing c with
  | zero =>
    have : c = d := by
      funext j
      have h : d j - c j = 0 := (Finset.sum_eq_zero_iff.mp hN) j (mem_univ j)
      have h' : c j ≤ d j := hcd j
      omega
    rw [this]
  | succ N ih =>
    obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hN]; omega :
      ∑ j, (d j - c j) ≠ 0)
    refine (ih (c := Function.update c v (c v + 1)) ?_ ?_).trans (E_step hp f u v c)
    · intro j
      by_cases hj : j = v
      · subst hj; simp; omega
      · simpa [Function.update_of_ne hj] using hcd j
    · have h1 := Finset.add_sum_erase univ (fun j => d j - c j) (mem_univ v)
      have h2 := Finset.add_sum_erase univ
        (fun j => d j - Function.update c v (c v + 1) j) (mem_univ v)
      have h3 : ∑ j ∈ univ.erase v, (d j - Function.update c v (c v + 1) j) =
          ∑ j ∈ univ.erase v, (d j - c j) :=
        sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
      simp only [Function.update_self] at h2
      omega

theorem E_congr (p : Fin m → Fin n → ℝ) (f : Fin m) (u : Fin n) {c d : Counts n}
    (h : ∀ j, j ≠ u → c j = d j) : E p f u c = E p f u d := by
  have : at_ u c = at_ u d := by
    funext j k; unfold at_
    by_cases hj : j = u
    · simp [hj]
    · simp [hj, h j hj]
  unfold E; rw [this]

/-- Counts outside `u` determine all counts. -/
theorem occupancy_eq_of_outside {a b : Fin m → Fin n} {u : Fin n}
    (h : ∀ j, j ≠ u → occupancy a j = occupancy b j) : occupancy a = occupancy b := by
  have ha := Finset.add_sum_erase univ (occupancy a) (mem_univ u)
  have hb := Finset.add_sum_erase univ (occupancy b) (mem_univ u)
  rw [total_occupancy] at ha hb
  have : ∑ j ∈ univ.erase u, occupancy a j = ∑ j ∈ univ.erase u, occupancy b j :=
    sum_congr rfl fun j hj => h j (ne_of_mem_erase hj)
  funext j
  by_cases hj : j = u
  · subst hj; omega
  · exact h j hj

theorem mass_at (p : Fin m → Fin n → ℝ) (u : Fin n) (a b : Fin m → Fin n) :
    mass p (at_ u (occupancy a)) b = if occupancy b = occupancy a then ∏ e, p e (b e) else 0 := by
  unfold mass
  split_ifs with h
  · have : ∏ j, at_ u (occupancy a) j (occupancy b j) = 1 :=
      prod_eq_one fun j _ => by unfold at_; rw [h]; simp
    rw [this, mul_one]
  · have : ∃ j, j ≠ u ∧ occupancy b j ≠ occupancy a j := by
      by_contra! H
      exact h (occupancy_eq_of_outside H)
    obtain ⟨j, hj, hne⟩ := this
    rw [prod_eq_zero (mem_univ j) (by simp [at_, hj, hne]), mul_zero]

/-- Averaging `E` over the counts recovers the mass of `f ∈ u`. -/
theorem sum_E {p : Fin m → Fin n → ℝ} (hp : ∀ e j, 0 < p e j) (f : Fin m) (u : Fin n)
    (G : Counts n → ℝ) :
    ∑ a, (∏ e, p e (a e)) * G (occupancy a) * E p f u (occupancy a) =
      ∑ a : Fin m → Fin n, if a f = u then (∏ e, p e (a e)) * G (occupancy a) else 0 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image (occupancy (m := m) (n := n)))
      (g := occupancy) (fun a _ => mem_image_of_mem _ (mem_univ a)),
    ← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image (occupancy (m := m) (n := n)))
      (g := occupancy) (fun a _ => mem_image_of_mem _ (mem_univ a))]
  refine sum_congr rfl fun c hc => ?_
  obtain ⟨a₀, _, rfl⟩ := mem_image.mp hc
  have q : 0 < Z p (at_ u (occupancy a₀)) := Z_at_pos hp (a := a₀) fun _ _ => rfl
  have eZ : Z p (at_ u (occupancy a₀)) =
      ∑ a ∈ univ.filter (fun a => occupancy a = occupancy a₀), ∏ e, p e (a e) := by
    unfold Z; simp_rw [mass_at]; rw [sum_filter]
  have eP : Psi p (at_ u (occupancy a₀)) f u =
      ∑ a ∈ univ.filter (fun a => occupancy a = occupancy a₀),
        if a f = u then ∏ e, p e (a e) else 0 := by
    unfold Psi; simp_rw [mass_at]; rw [sum_filter]
    refine sum_congr rfl fun a _ => ?_
    split_ifs <;> rfl
  have hE : Z p (at_ u (occupancy a₀)) * E p f u (occupancy a₀) =
      Psi p (at_ u (occupancy a₀)) f u := by
    unfold E; field_simp
  calc _ = ∑ a ∈ univ.filter (fun a => occupancy a = occupancy a₀),
        (∏ e, p e (a e)) * (G (occupancy a₀) * E p f u (occupancy a₀)) :=
        sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]; ring
    _ = G (occupancy a₀) * Psi p (at_ u (occupancy a₀)) f u := by
        rw [← sum_mul, ← eZ, ← hE]; ring
    _ = _ := by
        rw [eP, mul_sum]
        refine sum_congr rfl fun a ha => ?_
        rw [(mem_filter.mp ha).2]
        split_ifs <;> ring

theorem matching_pos {p : Fin m → Fin n → ℝ} (hp : ∀ e j, 0 < p e j)
    {w : Fin n → ℕ → ℝ} (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (f : Fin m) (u : Fin n) {l k : ℕ} (hlk : l ≤ k) :
    PsiAt p w f u u l * marginalMass p w u k ≤ PsiAt p w f u u k * marginalMass p w u l := by
  have hloc : localTest (univ.erase u) (fun c => - E p f u c) :=
    ⟨fun c d h => neg_le_neg (E_antitone hp f u h), fun c d h =>
      congrArg Neg.neg (E_congr p f u fun j hj => h j (mem_erase.mpr ⟨hj, mem_univ j⟩))⟩
  have H := PaperStatements.tilted_slice_compare p (fun e j => (hp e j).le) w hn hw u
    (univ.erase u) (notMem_erase u univ) _ hloc hlk
  have key (r : ℕ) : (∑ a, if occupancy a u = r then mass p w a * - E p f u (occupancy a) else 0) =
      - PsiAt p w f u u r := by
    have := sum_E hp f u (fun c => if c u = r then ∏ j, w j (c j) else 0)
    unfold PsiAt
    rw [← sum_neg_distrib]
    have e1 : (∑ a, if occupancy a u = r then mass p w a * - E p f u (occupancy a) else 0) =
        - ∑ a, (∏ e, p e (a e)) * (if occupancy a u = r then ∏ j, w j (occupancy a j) else 0) *
          E p f u (occupancy a) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun a _ => ?_
      unfold mass; split_ifs <;> ring
    rw [e1, this, ← sum_neg_distrib]
    refine sum_congr rfl fun a _ => ?_
    unfold mass; split_ifs <;> ring
  rw [key, key] at H
  unfold marginalMass
  linarith

/-- **Normalized matching for one ball.** For all `l ≤ k`,
`μ(f ∈ u, B_u = l) μ(B_u = k) ≤ μ(f ∈ u, B_u = k) μ(B_u = l)`. -/
theorem matching_one_ball {p : Fin m → Fin n → ℝ} (hp : ∀ e j, 0 ≤ p e j)
    {w : Fin n → ℕ → ℝ} (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (f : Fin m) (u : Fin n) {l k : ℕ} (hlk : l ≤ k) :
    PsiAt p w f u u l * marginalMass p w u k ≤ PsiAt p w f u u k * marginalMass p w u l := by
  let q (ε : ℝ) : Fin m → Fin n → ℝ := fun e j => p e j + ε
  have cm (a : Fin m → Fin n) : Continuous fun ε => mass (q ε) w a := by
    unfold mass
    exact (continuous_finsetProd _ fun e _ => continuous_const.add continuous_id).mul
      continuous_const
  have c1 (r : ℕ) : Continuous fun ε => PsiAt (q ε) w f u u r := by
    unfold PsiAt
    refine continuous_finsetSum _ fun a _ => ?_
    split_ifs <;> first | exact cm a | exact continuous_const
  have c2 (r : ℕ) : Continuous fun ε => marginalMass (q ε) w u r := by
    unfold marginalMass
    refine continuous_finsetSum _ fun a _ => ?_
    split_ifs <;> first | exact cm a | exact continuous_const
  have h0 : q 0 = p := by funext e j; simp [q]
  have t1 := ((c1 l).mul (c2 k)).tendsto 0
  have t2 := ((c1 k).mul (c2 l)).tendsto 0
  simp only [Pi.mul_apply, h0] at t1 t2
  refine le_of_tendsto_of_tendsto (t1.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (t2.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact matching_pos (fun e j => add_pos_of_nonneg_of_pos (hp e j) hε) hn hw f u hlk

end IntervalUrns.SameBin
