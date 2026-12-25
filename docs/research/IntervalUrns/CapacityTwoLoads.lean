module

public import research.IntervalUrns.CapacityConcentration
public import research.IntervalUrns.CapacityLead
public import research.IntervalUrns.PaperStatements

@[expose] public section

/-!
# Two possible loads (Corollary `cor:two` of the interval-urn paper)

If `u_j - l_j ≤ 1` for all bins, then `X_j = B_j - l_j` is a binary vector with exactly
`r = m - ∑ l_j` ones. The concentration argument for homogeneous binary vectors
(`homogeneous_concentration`) applies to the bins instead of the slots, and gives the
bounds of Theorem `thm:conc` with `r` in place of `m`.
-/

namespace IntervalUrns.Capacity

open IntervalUrns FederMihail

/-- Two slices of a tilted law, compared on a test which is increasing in the threshold
bits of the other bins from the upper slice to the lower one:
`PaperStatements.criterion_slice_compare_bits` for the class of all tilted laws. -/
theorem tilted_slice_compare_bits {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ e j, 0 ≤ p e j)
    (w : Fin n → ℕ → ℝ) (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (u : Fin n) {l k : ℕ} (hlk : l ≤ k) (F : (Fin m → Fin n) → ℝ)
    (mono : ∀ x y, 0 < mass p w x → occupancy x u = k → 0 < mass p w y → occupancy y u = l →
      (∀ j : CountBit m n, j.1 ≠ u → reaches x j ≤ reaches y j) → F x ≤ F y) :
    (∑ a, if occupancy a u = l then mass p w a else 0) *
        (∑ a, if occupancy a u = k then mass p w a * F a else 0) ≤
      (∑ a, if occupancy a u = k then mass p w a else 0) *
        (∑ a, if occupancy a u = l then mass p w a * F a else 0) := by
  let C : ((Fin m → Fin n) → ℝ) → Prop := fun law =>
    ∃ q : Fin n → ℕ → ℝ, (∀ j k, 0 ≤ q j k) ∧ (∀ j, Ordered (q j)) ∧ law = mass p q
  refine PaperStatements.criterion_slice_compare_bits C ?_ ?_ ?_ (mass p w) ⟨w, hn, hw, rfl⟩
    u hlk F mono
  · rintro _ ⟨q, hq, _, rfl⟩ a
    exact mass_nonneg hp hq a
  · rintro _ ⟨q, hq, hc, rfl⟩ i b
    exact pin_tilt p q hq hc i b
  · rintro _ ⟨q, hq, hc, rfl⟩ u v huv i₁ i₂ j₁ j₂ hi hj
    exact (mul_comm _ _).trans_le
      ((PaperStatements.two_urn_rr2 p hp q hq hc u v huv hi hj).trans_eq (mul_comm _ _))

/-- The bit of bin `j`: its load exceeds the lower bound. -/
def aboveLower {m n : ℕ} (l : Fin n → ℕ) (a : Fin m → Fin n) (j : Fin n) : Bool :=
  decide (l j < occupancy a j)

/-- With `u_j ≤ l_j + 1`, a load on the support is `l_j` plus its bit. -/
theorem load_eq {m n : ℕ} {p : Fin m → Fin n → ℝ} {l : Fin n → ℕ} {u : Fin n → ℕ∞}
    (hu : ∀ j, u j ≤ (l j + 1 : ℕ)) {a : Fin m → Fin n}
    (ha : mass p (fun j => intervalWeight (l j) (u j)) a ≠ 0) (j : Fin n) :
    occupancy a j = l j + if aboveLower l a j then 1 else 0 := by
  have h : l j ≤ occupancy a j ∧ (occupancy a j : ℕ∞) ≤ u j := by
    by_contra h
    refine ha ?_
    unfold mass
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (intervalWeight_of_notMem h), mul_zero]
  have h2 : occupancy a j ≤ l j + 1 := enat_cast_le.mp (h.2.trans (hu j))
  unfold aboveLower
  by_cases h3 : l j < occupancy a j
  · simp only [h3, decide_true, ite_true]; omega
  · simp only [h3, decide_false, Bool.false_eq_true, ite_false]; omega

/-- The number `r` of the corollary is at most the number of bins. -/
theorem two_loads_rank_le {m n : ℕ} (p : Fin m → Fin n → ℝ) (l : Fin n → ℕ) (u : Fin n → ℕ∞)
    (hu : ∀ j, u j ≤ (l j + 1 : ℕ))
    (hpos : 0 < ∑ a, mass p (fun j => intervalWeight (l j) (u j)) a) :
    m - ∑ j, l j ≤ n := by
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  have h := total_occupancy a
  rw [Finset.sum_congr rfl fun j _ => load_eq hu ha j, Finset.sum_add_distrib] at h
  have : ∑ j, (if aboveLower l a j then 1 else 0) ≤ ∑ _j : Fin n, 1 :=
    Finset.sum_le_sum fun j _ => by split_ifs <;> omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
  omega

/-- **Two possible loads** (Corollary `cor:two`). Let `l_j ≤ u_j ≤ l_j + 1` for all `j`,
let the event `l_j ≤ B_j ≤ u_j` have positive weight, and let `r = m - ∑ l_j ≥ 1`. For `f`
as in Theorem `thm:conc` (the Lipschitz condition still refers to vectors `b` with sum
`m - 1`), `Var f(B) ≤ D² r` and `ℙ(f(B) - 𝔼 f(B) ≥ a) ≤ exp(-a² / (2 D² r))` for `a ≥ 0`,
conditionally on that event. -/
theorem two_loads_concentration {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ e j, 0 ≤ p e j)
    (l : Fin n → ℕ) (u : Fin n → ℕ∞) (_hlu : ∀ j, l j ≤ u j) (hu : ∀ j, u j ≤ (l j + 1 : ℕ))
    (hpos : 0 < ∑ a, mass p (fun j => intervalWeight (l j) (u j)) a)
    (hr : 1 ≤ m - ∑ j, l j) (D : ℝ) (hD : 0 < D) (f : Counts n → ℝ)
    (hf : ∀ (b : Counts n) (i j : Fin n), ∑ k, b k = m - 1 →
      |f (b + Pi.single i 1) - f (b + Pi.single j 1)| ≤ D) :
    variance (mass p fun j => intervalWeight (l j) (u j)) (fun a => f (occupancy a)) ≤
        D ^ 2 * (m - ∑ j, l j : ℕ) ∧
    ∀ a : ℝ, 0 ≤ a →
      prob (mass p fun j => intervalWeight (l j) (u j))
          {σ | a ≤ f (occupancy σ) -
            mean (mass p fun j => intervalWeight (l j) (u j)) fun σ => f (occupancy σ)} ≤
        Real.exp (-(a ^ 2 / (2 * D ^ 2 * (m - ∑ j, l j : ℕ)))) := by
  classical
  set w : Fin n → ℕ → ℝ := fun j => intervalWeight (l j) (u j) with hwdef
  have hn : ∀ j k, 0 ≤ w j k := fun j => intervalWeight_nonneg _ _
  have hw : ∀ j, Ordered (w j) := fun j => intervalWeight_ordered _ _
  have load {a : Fin m → Fin n} (ha : mass p w a ≠ 0) (j : Fin n) :
      occupancy a j = l j + if aboveLower l a j then 1 else 0 := load_eq hu ha j
  refine homogeneous_concentration (X := aboveLower l) (μ := mass p w) (mass_nonneg hp hn) hpos
    (m - ∑ j, l j) hr (fun a ha => ?_) (fun A s hs G hG => ?_) (fun a => f (occupancy a)) D hD
    (fun x y hx hy h => congrArg f (funext fun j => by rw [load hx, load hy, h]))
    (fun s x y hx hy h => ?_)
  · -- exactly `r` bits are set
    have h := total_occupancy a
    rw [Finset.sum_congr rfl fun j _ => load ha j, Finset.sum_add_distrib] at h
    have h' : ∑ j, (if aboveLower l a j then 1 else 0) = m - ∑ j, l j := by omega
    rw [← h']
    push_cast
    rfl
  · -- negative correlation of one bit with increasing functions of the others
    obtain ⟨h1, h2, h3⟩ := interval_restrictions p w (fun j => if j ∈ A then l j + 1 else 0)
      fun _ => ⊤
    set w' : Fin n → ℕ → ℝ := fun j k =>
      intervalWeight (if j ∈ A then l j + 1 else 0) ⊤ k * w j k
    have law : occupiedLaw (aboveLower l) (mass p w) A = mass p w' := by
      rw [← h1]
      funext a
      have e : a ∈ withinCapacities (fun j => if j ∈ A then l j + 1 else 0) (fun _ => ⊤) ↔
          ∀ j ∈ A, aboveLower l a j = true := by
        refine forall_congr' fun j => ?_
        by_cases hj : j ∈ A
        · simp [hj, aboveLower]
        · simp [hj]
      unfold occupiedLaw
      by_cases h : ∀ j ∈ A, aboveLower l a j = true
      · rw [ite_eq_left h, Set.indicator_of_mem (e.mpr h)]
      · rw [ite_eq_right h, Set.indicator_of_notMem (mt e.mp h)]
    have supp {a : Fin m → Fin n} (ha : mass p w' a ≠ 0) : mass p w a ≠ 0 := by
      rw [← law] at ha
      exact (of_occupiedLaw_ne ha).2
    have cmp := tilted_slice_compare_bits p hp w' (h2 hn) (h3 hn hw) s (Nat.le_succ (l s)) G
      fun x y hx _ hy _ hxy => by
        rw [← law] at hx hy
        refine hG x y hx hy fun j hj => ?_
        have hjs := (Finset.mem_erase.mp hj).1
        cases hb : aboveLower l x j
        · exact Bool.false_le _
        · have hlt : l j < occupancy x j := of_decide_eq_true hb
          have hm : l j < m := by
            have := Finset.single_le_sum (f := occupancy x) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ j)
            rw [total_occupancy] at this
            omega
          have := hxy (j, ⟨l j, hm⟩) hjs
          have hx' : reaches x (j, ⟨l j, hm⟩) = true := hb
          rw [hx'] at this
          exact this
    rw [law]
    have pt (a : Fin m → Fin n) (g : ℝ) :
        mass p w' a * g = (if occupancy a s = l s then mass p w' a * g else 0) +
          (if occupancy a s = l s + 1 then mass p w' a * g else 0) := by
      by_cases ha : mass p w' a = 0
      · simp [ha]
      · have := load (supp ha) s
        by_cases hb : aboveLower l a s
        · rw [ite_eq_left hb] at this
          rw [ite_eq_right (by omega), ite_eq_left this, zero_add]
        · rw [ite_eq_right hb, add_zero] at this
          rw [ite_eq_left this, ite_eq_right (by omega), add_zero]
    have pb (a : Fin m → Fin n) (g : ℝ) :
        mass p w' a * (g * bit (aboveLower l) s a) =
          if occupancy a s = l s + 1 then mass p w' a * g else 0 := by
      by_cases ha : mass p w' a = 0
      · simp [ha]
      · have := load (supp ha) s
        unfold bit
        by_cases hb : aboveLower l a s
        · rw [ite_eq_left hb] at this
          rw [ite_eq_left hb, ite_eq_left this, mul_one]
        · rw [ite_eq_right hb, add_zero] at this
          rw [ite_eq_right hb, ite_eq_right (by omega), mul_zero, mul_zero]
    have e1 : ∑ a, mass p w' a = (∑ a, if occupancy a s = l s then mass p w' a else 0) +
        ∑ a, if occupancy a s = l s + 1 then mass p w' a else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by simpa only [mul_one] using pt a 1
    have e2 : ∑ a, mass p w' a * G a =
        (∑ a, if occupancy a s = l s then mass p w' a * G a else 0) +
        ∑ a, if occupancy a s = l s + 1 then mass p w' a * G a else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => pt a (G a)
    have e3 : ∑ a, mass p w' a * bit (aboveLower l) s a =
        ∑ a, if occupancy a s = l s + 1 then mass p w' a else 0 :=
      Finset.sum_congr rfl fun a _ => by simpa only [mul_one, one_mul] using pb a 1
    unfold negCov
    rw [Finset.sum_congr rfl fun a _ => pb a (G a), e1, e2, e3]
    linarith
  · -- moving one bit moves one ball
    refine compare_loads (by omega) hf _ _ (total_occupancy x) (total_occupancy y) s
      (aboveLower l x s) (aboveLower l y s) (fun j => ?_) fun hb => ?_
    · rw [load hx j, load hy j]
      by_cases hj : j = s
      · subst hj
        rw [ite_eq_left rfl]
        push_cast
        linarith
      · rw [ite_eq_right hj, add_zero]
        have := h j hj
        cases h1 : aboveLower l x j <;> cases h2 : aboveLower l y j
        · simp
        · simp
        · rw [h1, h2] at this
          exact absurd this (by decide)
        · simp
    · rw [load hx s, hb]
      simp

end IntervalUrns.Capacity
