module

public import research.IntervalUrns.CapacityBasics
public import MathlibSolutions.CompetingUrns.TiltedCountNA

@[expose] public section

/-!
# Bins with capacities (Theorem `thm:lead`) and adaptive inspection

* `lead`: the loads of independent balls, conditioned on `l_j ≤ B_j ≤ u_j` for all bins,
  are negatively associated.
* `tilted_loads_CNA`: under admissible weights the loads are conditionally negatively
  associated.
* `interval_restrictions`: restricting finitely many loads to intervals gives a weight of
  the same form.
* `adaptive`: the law given the transcript of an adaptive sequence of questions
  "is `B_j > t`?" is of the same form.
-/

namespace IntervalUrns.Capacity

open IntervalUrns

/-- The law of independent balls: ball `e` chooses bin `j` with probability `p e j`. -/
def ballLaw {m n : ℕ} (p : Fin m → Fin n → ℝ) (a : Fin m → Fin n) : ℝ := ∏ e, p e (a e)

/-- The event that all loads respect the lower bounds `l` and the capacities `u`. -/
def withinCapacities {m n : ℕ} (l : Fin n → ℕ) (u : Fin n → ℕ∞) : Set (Fin m → Fin n) :=
  {a | ∀ j, l j ≤ occupancy a j ∧ (occupancy a j : ℕ∞) ≤ u j}

/-- Conditioning independent balls on the capacities is `μ_w` for the indicators `w_j` of
`[l_j, u_j]`. -/
theorem indicator_ballLaw {m n : ℕ} (p : Fin m → Fin n → ℝ) (l : Fin n → ℕ) (u : Fin n → ℕ∞) :
    (withinCapacities l u).indicator (ballLaw p) =
      mass p fun j => intervalWeight (l j) (u j) := by
  funext a
  unfold mass
  by_cases h : a ∈ withinCapacities l u
  · rw [Set.indicator_of_mem h, Finset.prod_eq_one fun j _ => intervalWeight_of_mem (h j), mul_one]
    rfl
  · obtain ⟨j, hj⟩ := not_forall.mp h
    rw [Set.indicator_of_notMem h, Finset.prod_eq_zero (Finset.mem_univ j)
      (intervalWeight_of_notMem hj), mul_zero]

theorem mean_mul_le_of_negCov {Ω : Type*} [Fintype Ω] {μ f g : Ω → ℝ} (hpos : 0 < ∑ a, μ a)
    (h : negCov μ f g) : mean μ (fun a => f a * g a) ≤ mean μ f * mean μ g := by
  unfold mean
  rw [div_mul_div_comm, div_le_div_iff₀ hpos (mul_pos hpos hpos)]
  unfold negCov at h
  nlinarith [mul_le_mul_of_nonneg_left h hpos.le]

/-- **Bins with capacities** (Theorem `thm:lead`). Let the balls choose independently, ball
`e` with distribution `p e`, and let `l_j ≤ u_j ≤ ∞` be such that the event
`Q = {l_j ≤ B_j ≤ u_j for all j}` has positive probability. Then, conditionally on `Q`, the
loads are negatively associated: `𝔼[f(B) g(B) | Q] ≤ 𝔼[f(B) | Q] 𝔼[g(B) | Q]` for
nondecreasing `f`, `g` which depend on disjoint sets of bins. Means under
`Q.indicator (ballLaw p)` are conditional expectations given `Q`. -/
theorem lead {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ e j, 0 ≤ p e j)
    (_hrow : ∀ e, ∑ j, p e j = 1) (l : Fin n → ℕ) (u : Fin n → ℕ∞) (_hlu : ∀ j, l j ≤ u j)
    (hQ : 0 < prob (ballLaw p) (withinCapacities l u))
    (I J : Finset (Fin n)) (hIJ : Disjoint I J) (f g : Counts n → ℝ)
    (hf : localTest I f) (hg : localTest J g) :
    mean ((withinCapacities l u).indicator (ballLaw p))
        (fun a => f (occupancy a) * g (occupancy a)) ≤
      mean ((withinCapacities l u).indicator (ballLaw p)) (fun a => f (occupancy a)) *
        mean ((withinCapacities l u).indicator (ballLaw p)) (fun a => g (occupancy a)) := by
  have hpos : 0 < ∑ a, (withinCapacities l u).indicator (ballLaw p) a := by
    have nn (a : Fin m → Fin n) : 0 ≤ (withinCapacities l u).indicator (ballLaw p) a := by
      rw [indicator_ballLaw]
      exact mass_nonneg hp (fun j => intervalWeight_nonneg _ _) a
    refine lt_of_le_of_ne (Finset.sum_nonneg fun a _ => nn a) fun h0 => hQ.ne' ?_
    unfold prob mean
    have : ∑ a, ballLaw p a * (withinCapacities l u).indicator (fun _ => (1 : ℝ)) a = 0 := by
      rw [h0]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : a ∈ withinCapacities l u <;> simp [h]
    rw [this, zero_div]
  refine mean_mul_le_of_negCov hpos ?_
  rw [indicator_ballLaw]
  exact MathlibSolutions.CompetingUrns.TiltedCountNA.proof m n p hp _
    (fun j => intervalWeight_nonneg _ _) (fun j => intervalWeight_ordered _ _) I J hIJ f g hf hg

/-- The weight `μ` restricted to the event `B_j = v_j` for all `j ∈ C`. -/
noncomputable def fixLoads {m n : ℕ} (μ : (Fin m → Fin n) → ℝ) (C : Finset (Fin n))
    (v : Counts n) (a : Fin m → Fin n) : ℝ :=
  if ∀ j ∈ C, occupancy a j = v j then μ a else 0

/-- **Restricting loads to intervals.** For any `l`, `u`, the weight `μ_w` restricted to
`l_j ≤ B_j ≤ u_j` for all `j` is `μ_{w'}` with `w'_j = 1_{[l_j, u_j]} w_j`, which is again
nonnegative and admissible. -/
theorem interval_restrictions {m n : ℕ} (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ)
    (l : Fin n → ℕ) (u : Fin n → ℕ∞) :
    (withinCapacities l u).indicator (mass p w) =
        mass p (fun j k => intervalWeight (l j) (u j) k * w j k) ∧
      ((∀ j k, 0 ≤ w j k) → ∀ j k, 0 ≤ intervalWeight (l j) (u j) k * w j k) ∧
      ((∀ j k, 0 ≤ w j k) → (∀ j, Ordered (w j)) →
        ∀ j, Ordered fun k => intervalWeight (l j) (u j) k * w j k) := by
  refine ⟨?_, fun h j k => mul_nonneg (intervalWeight_nonneg ..) (h j k), fun h hw j =>
    ordered_mul (intervalWeight_nonneg _ _) (h j) (intervalWeight_ordered _ _) (hw j)⟩
  have h := indicator_ballLaw p l u
  funext a
  have ha := congrFun h a
  unfold mass at ha ⊢
  rw [Finset.prod_mul_distrib, ← mul_assoc, ← ha]
  by_cases hQ : a ∈ withinCapacities l u <;> simp [hQ, ballLaw]

/-- **The loads are CNA** (Theorem `thm:tilted`(b) with `φ_j = id`): after fixing the loads
of any set `C` of bins, nondecreasing functions of disjoint sets of loads have nonpositive
covariance. -/
theorem tilted_loads_CNA {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ e j, 0 ≤ p e j)
    (w : Fin n → ℕ → ℝ) (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (C : Finset (Fin n)) (v : Counts n) (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCov (fixLoads (mass p w) C v) (f ∘ occupancy) (g ∘ occupancy) := by
  classical
  let l : Fin n → ℕ := fun j => if j ∈ C then v j else 0
  let u : Fin n → ℕ∞ := fun j => if j ∈ C then (v j : ℕ∞) else ⊤
  obtain ⟨h1, h2, h3⟩ := interval_restrictions p w l u
  have : fixLoads (mass p w) C v = (withinCapacities l u).indicator (mass p w) := by
    funext a
    have : a ∈ withinCapacities l u ↔ ∀ j ∈ C, occupancy a j = v j := by
      refine forall_congr' fun j => ?_
      by_cases hj : j ∈ C
      · simp only [l, u, hj, ite_true, enat_cast_le, true_imp_iff]
        omega
      · simp [l, u, hj]
    by_cases h : ∀ j ∈ C, occupancy a j = v j
    · rw [Set.indicator_of_mem (this.mpr h), fixLoads, ite_eq_left h]
    · rw [Set.indicator_of_notMem (mt this.mp h), fixLoads, ite_eq_right h]
  rw [this, h1]
  exact MathlibSolutions.CompetingUrns.TiltedCountNA.proof m n p hp _ (h2 hn) (h3 hn hw)
    I J hIJ f g hf hg

/-- The answers to the first `N` questions of an adaptive algorithm on the load vector `b`.
After the answers `h`, the algorithm asks whether `B_j > t`, where `(j, t) = q h`. -/
def transcript {n : ℕ} (q : List Bool → Fin n × ℕ) : ℕ → Counts n → List Bool
  | 0, _ => []
  | N + 1, b => decide ((q (transcript q N b)).2 < b (q (transcript q N b)).1) ::
      transcript q N b

/-- A transcript confines every load to an interval. -/
theorem transcript_interval {n : ℕ} (q : List Bool → Fin n × ℕ) (N : ℕ) (b₀ : Counts n) :
    ∃ (l : Fin n → ℕ) (u : Fin n → ℕ∞), ∀ b : Counts n,
      transcript q N b = transcript q N b₀ ↔ ∀ j, l j ≤ b j ∧ (b j : ℕ∞) ≤ u j := by
  classical
  induction N with
  | zero => exact ⟨fun _ => 0, fun _ => ⊤, fun b => by simp [transcript]⟩
  | succ N ih =>
    obtain ⟨l, u, h⟩ := ih
    rcases hq : q (transcript q N b₀) with ⟨i, t⟩
    have step (b : Counts n) : transcript q (N + 1) b = transcript q (N + 1) b₀ ↔
        (t < b i ↔ t < b₀ i) ∧ transcript q N b = transcript q N b₀ := by
      simp only [transcript, List.cons.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        rw [h2, hq] at h1
        exact ⟨decide_eq_decide.mp h1, h2⟩
      · rintro ⟨h1, h2⟩
        rw [h2, hq]
        exact ⟨decide_eq_decide.mpr h1, rfl⟩
    by_cases ht : t < b₀ i
    · refine ⟨Function.update l i (max (l i) (t + 1)), u, fun b => ?_⟩
      rw [step, h, iff_true_right ht]
      constructor
      · rintro ⟨h1, h2⟩ j
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          exact ⟨max_le (h2 j).1 h1, (h2 j).2⟩
        · rw [Function.update_of_ne hj]
          exact h2 j
      · intro h2
        have hi := h2 i
        rw [Function.update_self] at hi
        refine ⟨(le_max_right _ _).trans hi.1, fun j => ?_⟩
        by_cases hj : j = i
        · subst hj
          exact ⟨(le_max_left _ _).trans hi.1, hi.2⟩
        · have := h2 j
          rwa [Function.update_of_ne hj] at this
    · refine ⟨l, Function.update u i (min (u i) t), fun b => ?_⟩
      rw [step, h, iff_false_right ht, not_lt]
      constructor
      · rintro ⟨h1, h2⟩ j
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          exact ⟨(h2 j).1, le_min (h2 j).2 (enat_cast_le.mpr h1)⟩
        · rw [Function.update_of_ne hj]
          exact h2 j
      · intro h2
        have hi := h2 i
        rw [Function.update_self] at hi
        refine ⟨enat_cast_le.mp (hi.2.trans (min_le_right _ _)), fun j => ?_⟩
        by_cases hj : j = i
        · subst hj
          exact ⟨hi.1, hi.2.trans (min_le_left _ _)⟩
        · have := h2 j
          rwa [Function.update_of_ne hj] at this

/-- **Adaptive inspection.** Let an algorithm ask `N` questions "is `B_j > t`?", each
depending on the earlier answers. For every assignment `a₀`, the weight `μ_w` restricted to
the assignments with the same transcript as `a₀` is `μ_{w'}` for the nonnegative admissible
weights `w'_j = 1_{[l_j, u_j]} w_j`, for suitable `l_j ∈ ℕ` and `u_j ∈ ℕ ∪ {∞}`. -/
theorem adaptive {m n : ℕ} (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ)
    (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (q : List Bool → Fin n × ℕ) (N : ℕ) (a₀ : Fin m → Fin n) :
    ∃ (l : Fin n → ℕ) (u : Fin n → ℕ∞),
      {a | transcript q N (occupancy a) = transcript q N (occupancy a₀)}.indicator (mass p w) =
          mass p (fun j k => intervalWeight (l j) (u j) k * w j k) ∧
        (∀ j k, 0 ≤ intervalWeight (l j) (u j) k * w j k) ∧
        ∀ j, Ordered fun k => intervalWeight (l j) (u j) k * w j k := by
  obtain ⟨l, u, h⟩ := transcript_interval q N (occupancy a₀)
  obtain ⟨h1, h2, h3⟩ := interval_restrictions p w l u
  refine ⟨l, u, ?_, h2 hn, h3 hn hw⟩
  rw [← h1]
  exact congrArg (Set.indicator · (mass p w)) (Set.ext fun a => h (occupancy a))

end IntervalUrns.Capacity
