import research.LipschitzNegativeAssociation.Definitions

/-!
# Sums of functions of disjoint blocks

`Var (∑ φ_j) ≤ ∑ Var φ_j` for increasing functions `φ_j` of disjoint blocks.
-/

namespace LipschitzNA

variable {n k : ℕ}

/-- Block-additive functions: if the coordinates are split into blocks by `lab` and each `φ j` is
increasing and depends only on block `j`, then under NA `Var (∑ φ j) ≤ ∑ Var (φ j)`. -/
theorem variance_block_sum_le (μ : (Fin n → Bool) → ℝ) (hNA : NegativelyAssociated μ)
    (lab : Fin n → Fin k) (φ : Fin k → (Fin n → Bool) → ℝ) (hm : ∀ j, Monotone (φ j))
    (hd : ∀ j, DependsOn (φ j) {i | lab i = j}) :
    variance μ (fun x => ∑ j, φ j x) ≤ ∑ j, variance μ (φ j) := by
  have s1 : expect μ (fun x => (∑ j, φ j x) * ∑ l, φ l x) =
      ∑ j, ∑ l, expect μ (fun x => φ j x * φ l x) := by
    have e : ∀ x, (∑ j, φ j x) * ∑ l, φ l x = ∑ j, ∑ l, φ j x * φ l x := fun x =>
      Finset.sum_mul_sum _ _ _ _
    simp only [expect, e]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have s2 : expect μ (fun x => ∑ j, φ j x) = ∑ j, expect μ (φ j) := by
    simp only [expect, Finset.mul_sum]
    exact Finset.sum_comm
  unfold variance
  rw [s1, s2, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have : ∑ l ∈ Finset.univ.erase j,
      (expect μ (fun x => φ j x * φ l x) - expect μ (φ j) * expect μ (φ l)) ≤ 0 := by
    refine Finset.sum_nonpos fun l hl => ?_
    have hne : l ≠ j := Finset.ne_of_mem_erase hl
    have dl : DependsOn (φ l) ({i | lab i = j}ᶜ : Set (Fin n)) := by
      intro x y h
      refine hd l fun i hi => h i ?_
      intro hij
      exact hne ((show lab i = l from hi).symm.trans hij)
    linarith [hNA _ _ _ (hm j) (hm l) (hd j) dl]
  linarith

end LipschitzNA
