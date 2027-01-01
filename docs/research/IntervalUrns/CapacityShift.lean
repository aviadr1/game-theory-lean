module

public import research.IntervalUrns.CapacityBasics
public import MathlibSolutions.CompetingUrns.TiltedCountNA

@[expose] public section

/-!
# Changing a capacity (Theorem `thm:shift` of the interval-urn paper)

If the weights of the bins in a set `U` are multiplied by nonincreasing factors
(for instance, if their capacities are lowered), the joint law of the loads of all
other bins increases stochastically.

The proof is shorter than the one in the paper. The product
`Θ = ∏_{j ∈ U} θ_j(B_j)` is a nonincreasing function of the loads in `U`, so negative
association under the *old* weight gives `𝔼[f Θ] ≥ 𝔼[f] 𝔼[Θ]` in one step. In
particular the hypothesis that the new weights are admissible is not needed, see
`shift_of_old_admissible`.
-/

namespace IntervalUrns.Capacity

open IntervalUrns

/-- **Changing capacities, strong form.** Only the old weights `w` have to be
admissible (`Ordered`). -/
theorem shift_of_old_admissible {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ e j, 0 ≤ p e j)
    (w w' : Fin n → ℕ → ℝ) (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (U : Finset (Fin n)) (θ : Fin n → ℕ → ℝ)
    (hθ0 : ∀ j ∈ U, ∀ k, 0 ≤ θ j k) (hθ : ∀ j ∈ U, Antitone (θ j))
    (hU : ∀ j ∈ U, ∀ k, w' j k = θ j k * w j k) (hUc : ∀ j ∉ U, w' j = w j)
    (hpos : 0 < ∑ a, mass p w' a)
    (f : Counts n → ℝ) (hf : localTest Uᶜ f) :
    mean (mass p w) (f ∘ occupancy) ≤ mean (mass p w') (f ∘ occupancy) := by
  classical
  let Θ : Counts n → ℝ := fun x => ∏ j ∈ U, θ j (x j)
  have hΘ : localTest U (fun x => -Θ x) := by
    refine ⟨fun x y hxy => neg_le_neg ?_, fun x y hxy => congrArg Neg.neg ?_⟩
    · exact Finset.prod_le_prod₀ (fun j hj => hθ0 j hj _) fun j hj => hθ j hj (hxy j)
    · exact Finset.prod_congr rfl fun j hj => by rw [hxy j hj]
  have hm (a : Fin m → Fin n) : mass p w' a = mass p w a * Θ (occupancy a) := by
    have : ∏ j, w' j (occupancy a j) =
        (∏ j, w j (occupancy a j)) * ∏ j ∈ U, θ j (occupancy a j) := by
      rw [← Finset.prod_mul_prod_compl U (fun j => w' j (occupancy a j)),
        ← Finset.prod_mul_prod_compl U (fun j => w j (occupancy a j)),
        Finset.prod_congr rfl (fun j hj => hU j hj _), Finset.prod_mul_distrib,
        Finset.prod_congr rfl (fun (j : Fin n) (hj : j ∈ Uᶜ) =>
          congrFun (hUc j (Finset.mem_compl.mp hj)) (occupancy a j))]
      ring
    simp only [mass, this, Θ]
    ring
  have cov := MathlibSolutions.CompetingUrns.TiltedCountNA.proof m n p hp w hn hw Uᶜ U
    disjoint_compl_left f _ hf hΘ
  have nn := mass_nonneg hp hn
  have hpos0 : 0 < ∑ a, mass p w a := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun a _ => nn a) fun h => ?_
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => nn a).mp h.symm
    exact hpos.ne' (Finset.sum_eq_zero fun a ha => by rw [hm, h0 a ha, zero_mul])
  unfold negCov at cov
  simp only [Function.comp_apply, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at cov
  unfold mean
  rw [div_le_div_iff₀ hpos0 hpos]
  simp only [hm, Function.comp_apply]
  calc _ ≤ _ := cov
    _ = _ := by
      rw [mul_comm]
      exact congrArg (· * _) (Finset.sum_congr rfl fun a _ => by ring)

/-- **Changing capacities** (Theorem `thm:shift`). Let `w` be admissible weights,
`U` a set of bins, `w'_j = θ_j w_j` for `j ∈ U` with nonincreasing
`θ_j : ℕ → [0, ∞)`, and `w'_j = w_j` for `j ∉ U`. If the `w'_j` are admissible and
`|μ_{w'}| > 0`, then `𝔼_w f(B) ≤ 𝔼_{w'} f(B)` for every nondecreasing `f` which
depends only on the bins outside `U`. -/
theorem shift {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ e j, 0 ≤ p e j)
    (w w' : Fin n → ℕ → ℝ) (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (U : Finset (Fin n)) (θ : Fin n → ℕ → ℝ)
    (hθ0 : ∀ j ∈ U, ∀ k, 0 ≤ θ j k) (hθ : ∀ j ∈ U, Antitone (θ j))
    (hU : ∀ j ∈ U, ∀ k, w' j k = θ j k * w j k) (hUc : ∀ j ∉ U, w' j = w j)
    (_hw' : ∀ j, Ordered (w' j)) (hpos : 0 < ∑ a, mass p w' a)
    (f : Counts n → ℝ) (hf : localTest Uᶜ f) :
    mean (mass p w) (f ∘ occupancy) ≤ mean (mass p w') (f ∘ occupancy) :=
  shift_of_old_admissible p hp w w' hn hw U θ hθ0 hθ hU hUc hpos f hf

/-- **Changing the capacity of one bin** `u`: the case `U = {u}` of `shift`. -/
theorem shift_one_bin {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ e j, 0 ≤ p e j)
    (w : Fin n → ℕ → ℝ) (hn : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (u : Fin n) (θ : ℕ → ℝ) (hθ0 : ∀ k, 0 ≤ θ k) (hθ : Antitone θ)
    (hpos : 0 < ∑ a, mass p (Function.update w u fun k => θ k * w u k) a)
    (f : Counts n → ℝ) (hf : localTest {u}ᶜ f) :
    mean (mass p w) (f ∘ occupancy) ≤
      mean (mass p (Function.update w u fun k => θ k * w u k)) (f ∘ occupancy) := by
  refine shift_of_old_admissible p hp w _ hn hw {u} (fun _ => θ) (fun _ _ => hθ0)
    (fun _ _ => hθ) ?_ ?_ hpos f hf
  · intro j hj k
    obtain rfl := Finset.mem_singleton.mp hj
    simp
  · intro j hj
    exact Function.update_of_ne (fun h => hj (Finset.mem_singleton.mpr h)) _ _

/-- **Lowering capacities.** Lowering the capacities of the bins from `c` to `c' ≤ c`,
with common lower bounds `l`, increases the mean of every nondecreasing function of the
loads of those bins whose capacity is unchanged. -/
theorem lower_capacities {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ e j, 0 ≤ p e j)
    (l : Fin n → ℕ) (c c' : Fin n → ℕ∞) (hc : ∀ j, c' j ≤ c j) (U : Finset (Fin n))
    (hU : ∀ j ∉ U, c' j = c j)
    (hpos : 0 < ∑ a, mass p (fun j => intervalWeight (l j) (c' j)) a)
    (f : Counts n → ℝ) (hf : localTest Uᶜ f) :
    mean (mass p fun j => intervalWeight (l j) (c j)) (f ∘ occupancy) ≤
      mean (mass p fun j => intervalWeight (l j) (c' j)) (f ∘ occupancy) := by
  refine shift_of_old_admissible p hp _ _ (fun j => intervalWeight_nonneg _ _)
    (fun j => intervalWeight_ordered _ _) U
    (fun j => intervalWeight 0 (c' j)) (fun j _ k => intervalWeight_nonneg _ _ _) ?_ ?_ ?_
    hpos f hf
  · intro j _ i k hik
    by_cases h : (k : ℕ∞) ≤ c' j
    · rw [intervalWeight_of_mem ⟨Nat.zero_le _, h⟩,
        intervalWeight_of_mem ⟨Nat.zero_le _, (enat_cast_le.mpr hik).trans h⟩]
    · rw [intervalWeight_of_notMem fun h' => h h'.2]
      exact intervalWeight_nonneg _ _ _
  · intro j _ k
    by_cases h : (k : ℕ∞) ≤ c' j
    · rw [intervalWeight_of_mem ⟨Nat.zero_le _, h⟩, one_mul]
      by_cases hl : l j ≤ k
      · rw [intervalWeight_of_mem ⟨hl, h⟩, intervalWeight_of_mem ⟨hl, h.trans (hc j)⟩]
      · rw [intervalWeight_of_notMem fun h' => hl h'.1, intervalWeight_of_notMem fun h' => hl h'.1]
    · rw [intervalWeight_of_notMem fun h' => h h'.2, intervalWeight_of_notMem fun h' => h h'.2,
        zero_mul]
  · intro j hj
    simp only [hU j hj]

end IntervalUrns.Capacity
