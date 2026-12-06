module

public import MathlibProblems.CompetingUrns.IntervalReportsCNA
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace IntervalUrns

private theorem local_le {n} {I : Finset (Fin n)} {f : Counts n → ℝ} (hf : localTest I f)
    {x y : Counts n} (h : ∀ j ∈ I, x j ≤ y j) : f x ≤ f y := by
  let z : Counts n := fun j => min (x j) (y j)
  calc
    f x = f z := hf.2 _ _ fun j hj => (min_eq_left (h j hj)).symm
    _ ≤ f y := hf.1 (fun _ => min_le_right ..)

private theorem opposes {n} {I J : Finset (Fin n)} {f g : Counts n → ℝ}
    (hf : localTest I f) (hg : localTest J g) (hIJ : Disjoint I J)
    {x y : Counts n} (one : ∀ j k, x j < y j → x k < y k → j = k) :
    f x < f y → g y ≤ g x := by
  intro h
  by_contra! h'
  have find {S : Finset (Fin n)} {F : Counts n → ℝ} (hF : localTest S F)
      (hh : F x < F y) : ∃ j ∈ S, x j < y j := by
    by_contra! H
    exact (not_le_of_gt hh) (local_le hF H)
  obtain ⟨j,hj,hxy⟩ := find hf h
  obtain ⟨k,hk,hxy'⟩ := find hg h'
  exact Finset.disjoint_left.mp hIJ hj (one j k hxy hxy' ▸ hk)

/-- When any two positive-mass count vectors differ by increases at at most one
coordinate (in either direction), all disjoint increasing tests are negatively
correlated, even after arbitrary reweighting on that support. -/
theorem negCov_of_one_increasing_coordinate {Ω : Type*} [Fintype Ω] {n} (x : Ω → Counts n)
    (μ : Ω → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    (one : ∀ a b, 0 < μ a → 0 < μ b → ∀ j k, x a j < x b j → x a k < x b k → j = k)
    (I J : Finset (Fin n)) (hIJ : Disjoint I J) (f g : Counts n → ℝ)
    (hf : localTest I f) (hg : localTest J g) : negCov μ (f ∘ x) (g ∘ x) := by
  let F a := f (x a)
  let G a := g (x a)
  have pair (a b) : μ a * μ b * ((F a - F b) * (G a - G b)) ≤ 0 := by
    rcases (hμ a).eq_or_lt with he | ha
    · simp [← he]
    rcases (hμ b).eq_or_lt with he | hb
    · simp [← he]
    apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha.le hb.le)
    rcases lt_trichotomy (F a) (F b) with h | h | h
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le)
        (sub_nonneg.mpr (opposes hf hg hIJ (one a b ha hb) h))
    · simp [h]
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le)
        (sub_nonpos.mpr (opposes hf hg hIJ (one b a hb ha) h))
  have hs := Finset.sum_nonpos (s := Finset.univ) fun a _ =>
    Finset.sum_nonpos (s := Finset.univ) fun b _ => pair a b
  have E (a b) : μ a * μ b * ((F a - F b) * (G a - G b)) =
      (μ a * (F a * G a)) * μ b - (μ a * F a) * (μ b * G b) -
      (μ a * G a) * (μ b * F b) + μ a * (μ b * (F b * G b)) := by ring
  simp_rw [E, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul] at hs
  change (∑ a, μ a) * (∑ a, μ a * (F a * G a)) ≤ (∑ a, μ a * F a) * (∑ a, μ a * G a)
  linarith only [hs]

theorem total_occupancy {m n} (a : Fin m → Fin n) : ∑ j, occupancy a j = m := by
  simp only [occupancy, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- The interval-report inequality under any nonnegative assignment law
whose support varies in at most two urn counts between any two assignments. -/
theorem two_free_reports {m n} (μ : (Fin m → Fin n) → ℝ) (hn : ∀ a, 0 ≤ μ a)
    (support : ∀ a c, 0 < μ a → 0 < μ c → ∃ S : Finset (Fin n),
      S.card ≤ 2 ∧ ∀ z ∉ S, occupancy a z = occupancy c z)
    (b : Fin n → ℕ → ℕ) (hb : ∀ j, Monotone (b j))
    (I J : Finset (Fin n)) (hIJ : Disjoint I J) (f g : Counts n → ℝ)
    (hf : localTest I f) (hg : localTest J g) :
    negCov μ (f ∘ report b ∘ occupancy) (g ∘ report b ∘ occupancy) := by
  apply negCov_of_one_increasing_coordinate (fun a => report b (occupancy a)) μ hn _ I J hIJ f g hf hg
  intro a c ha hc j k hj hk
  have hj' := (hb j).reflect_lt hj
  have hk' := (hb k).reflect_lt hk
  obtain ⟨S, hsize, hfix⟩ := support a c ha hc
  by_contra hne
  have mem (z) (hz : occupancy a z < occupancy c z) : z ∈ S := by
    by_contra h
    exact (hfix z h).not_lt hz
  have heq : ({j,k} : Finset (Fin n)) = S :=
    Finset.eq_of_subset_of_card_le (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem _ hj'
      · exact mem _ hk')
      (by simpa [hne] using hsize)
  have le (z : Fin n) : occupancy a z ≤ occupancy c z := by
    by_cases h : z = j
    · simpa [h] using hj'.le
    by_cases h' : z = k
    · simpa [h'] using hk'.le
    exact (hfix z (by simp [← heq, h, h'])).le
  have H := Finset.sum_lt_sum (s := Finset.univ) (fun z _ => le z) ⟨j, Finset.mem_univ _, hj'⟩
  simp only [total_occupancy, lt_self_iff_false] at H

/-- Two urns, any number of balls, arbitrary bins and every conditioning event. -/
theorem two_urn_reports {m} (μ : (Fin m → Fin 2) → ℝ) (hn : ∀ a, 0 ≤ μ a)
    (b : Fin 2 → ℕ → ℕ) (hb : ∀ j, Monotone (b j))
    (I J : Finset (Fin 2)) (hIJ : Disjoint I J) (f g : Counts 2 → ℝ)
    (hf : localTest I f) (hg : localTest J g) :
    negCov μ (f ∘ report b ∘ occupancy) (g ∘ report b ∘ occupancy) := by
  apply two_free_reports μ hn _ b hb I J hIJ f g hf hg
  intro a c _ _
  exact ⟨Finset.univ, by simp, by simp⟩

/-- The frozen conditional inequality when all but at most two urn counts
are identified by their reported bins. The exceptional two can have arbitrary
reports, and conditioning on further bins is allowed. -/
theorem intervalReports_two_free {m n} (p : Fin m → Fin n → ℝ) (hp : ∀ u j, 0 ≤ p u j)
    (w : Fin n → ℕ → ℝ) (hw : ∀ j k, 0 ≤ w j k)
    (b : Fin n → ℕ → ℕ) (hb : ∀ j, Monotone (b j))
    (C I J : Finset (Fin n)) (v : Counts n) (hIJ : Disjoint I J)
    (S : Finset (Fin n)) (hS : S.card ≤ 2)
    (fixed : ∀ z ∉ S, z ∈ C ∧ ∀ x y, b z x = v z → b z y = v z → x = y)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCov (mass p (restrictBins w b C v))
      (f ∘ report b ∘ occupancy) (g ∘ report b ∘ occupancy) := by
  apply two_free_reports _ _ _ b hb I J hIJ f g hf hg
  · intro a
    apply mul_nonneg (Finset.prod_nonneg fun u _ => hp u _)
    apply Finset.prod_nonneg
    intro z _
    unfold restrictBins
    split_ifs <;> simp [hw]
  · have reported (a : Fin m → Fin n) (ha : 0 < mass p (restrictBins w b C v) a)
        (z : Fin n) (hz : z ∈ C) : b z (occupancy a z) = v z := by
      by_contra he
      have zero : ∏ j, restrictBins w b C v j (occupancy a j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ z) (by simp [restrictBins, hz, he])
      simp [mass, zero] at ha
    intro a c ha hc
    exact ⟨S, hS, fun z hz => (fixed z hz).2 _ _ (reported a ha z (fixed z hz).1)
      (reported c hc z (fixed z hz).1)⟩

end IntervalUrns
