import research.LipschitzNegativeAssociation.Definitions

/-!
# Covariance of Lipschitz functions of disjoint blocks

`|Cov(b, d)| ≤ -Cov(N_S, N_{Sᶜ})` for 1-Lipschitz `b`, `d`, monotone or not, of disjoint blocks.
-/

namespace LipschitzNA

open Finset

variable {n k : ℕ}

/-- Number of ones in the set `S`. -/
noncomputable def count (S : Set (Fin n)) (x : Fin n → Bool) : ℝ :=
  open Classical in ∑ i, if i ∈ S then bit i x else 0

/-- If `a ± b` and `c ± d` are increasing and live on disjoint sets, NA gives
`|Cov(b, d)| ≤ -Cov(a, c)`. -/
theorem abs_cov_le_of_dominated (μ : (Fin n → Bool) → ℝ) (hNA : NegativelyAssociated μ)
    (S : Set (Fin n)) (a b c d : (Fin n → Bool) → ℝ)
    (h1 : Monotone fun x => a x + b x) (h2 : Monotone fun x => a x - b x)
    (h3 : Monotone fun x => c x + d x) (h4 : Monotone fun x => c x - d x)
    (da : DependsOn a S) (db : DependsOn b S) (dc : DependsOn c Sᶜ) (dd : DependsOn d Sᶜ) :
    |cov μ b d| ≤ -cov μ a c := by
  have e1 : DependsOn (fun x => a x + b x) S := fun x y h => by simp only [da h, db h]
  have e2 : DependsOn (fun x => a x - b x) S := fun x y h => by simp only [da h, db h]
  have e3 : DependsOn (fun x => c x + d x) Sᶜ := fun x y h => by simp only [dc h, dd h]
  have e4 : DependsOn (fun x => c x - d x) Sᶜ := fun x y h => by simp only [dc h, dd h]
  have k1 := hNA S _ _ h1 h3 e1 e3
  have k2 := hNA S _ _ h2 h4 e2 e4
  have k3 := hNA S _ _ h1 h4 e1 e4
  have k4 := hNA S _ _ h2 h3 e2 e3
  rw [expect_add, expect_add] at k1
  rw [expect_sub, expect_sub] at k2
  rw [expect_add, expect_sub] at k3
  rw [expect_sub, expect_add] at k4
  have p1 : expect μ (fun x => (a x + b x) * (c x + d x)) = expect μ (fun x => a x * c x)
      + expect μ (fun x => a x * d x) + expect μ (fun x => b x * c x)
      + expect μ (fun x => b x * d x) := by
    simp only [expect, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  have p2 : expect μ (fun x => (a x - b x) * (c x - d x)) = expect μ (fun x => a x * c x)
      - expect μ (fun x => a x * d x) - expect μ (fun x => b x * c x)
      + expect μ (fun x => b x * d x) := by
    simp only [expect, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  have p3 : expect μ (fun x => (a x + b x) * (c x - d x)) = expect μ (fun x => a x * c x)
      - expect μ (fun x => a x * d x) + expect μ (fun x => b x * c x)
      - expect μ (fun x => b x * d x) := by
    simp only [expect, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  have p4 : expect μ (fun x => (a x - b x) * (c x + d x)) = expect μ (fun x => a x * c x)
      + expect μ (fun x => a x * d x) - expect μ (fun x => b x * c x)
      - expect μ (fun x => b x * d x) := by
    simp only [expect, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [p1] at k1; rw [p2] at k2; rw [p3] at k3; rw [p4] at k4
  unfold cov
  rw [abs_le]
  constructor <;> nlinarith

lemma count_step (S : Set (Fin n)) (x : Fin n → Bool) (i : Fin n) (hi : i ∈ S) :
    count S (Function.update x i true) = count S (Function.update x i false) + 1 := by
  classical
  unfold count
  rw [← add_sum_erase univ _ (mem_univ i), ← add_sum_erase univ _ (mem_univ i)]
  have : ∀ v : Bool, ∑ j ∈ univ.erase i, (if j ∈ S then bit j (Function.update x i v) else 0)
      = ∑ j ∈ univ.erase i, (if j ∈ S then bit j x else 0) := fun v =>
    sum_congr rfl fun j hj => by simp [bit, Function.update_of_ne (ne_of_mem_erase hj)]
  rw [this, this]
  simp [hi, bit]
  ring

lemma count_dep (S : Set (Fin n)) : DependsOn (count S) S := by
  classical
  intro x y h
  unfold count
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp [hi, bit, h i hi]
  · simp [hi]

lemma count_add_mono (S : Set (Fin n)) (b : (Fin n → Bool) → ℝ) (hL : LipschitzOne b)
    (hd : DependsOn b S) (e : ℝ) (he : |e| ≤ 1) : Monotone fun x => count S x + e * b x := by
  refine monotone_of_step _ fun x i => ?_
  by_cases hi : i ∈ S
  · have h1 := step_abs b hL x i
    have h2 := count_step S x i hi
    have h3 : |e * (b (Function.update x i true) - b (Function.update x i false))| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) he).trans h1
    have h4 := (abs_le.mp h3).1
    simp only [h2]
    linarith
  · have hh : ∀ j ∈ S, Function.update x i false j = Function.update x i true j := by
      intro j hj
      have : j ≠ i := fun h => hi (h ▸ hj)
      simp [Function.update_of_ne this]
    simp only [hd hh, count_dep S hh, le_refl]

/-- Under NA, for ANY (not only increasing) 1-Lipschitz `b` on `S` and `d` on `Sᶜ`:
`|Cov(b, d)| ≤ -Cov(N_S, N_Sᶜ)`. -/
theorem abs_cov_lipschitz_le (μ : (Fin n → Bool) → ℝ) (hNA : NegativelyAssociated μ)
    (S : Set (Fin n)) (b d : (Fin n → Bool) → ℝ) (hb : LipschitzOne b) (hd : LipschitzOne d)
    (db : DependsOn b S) (dd : DependsOn d Sᶜ) :
    |cov μ b d| ≤ -cov μ (count S) (count Sᶜ) := by
  have o1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have o2 : |(-1 : ℝ)| ≤ 1 := by norm_num
  refine abs_cov_le_of_dominated μ hNA S (count S) b (count Sᶜ) d ?_ ?_ ?_ ?_
    (count_dep S) db (count_dep Sᶜ) dd
  · simpa using count_add_mono S b hb db 1 o1
  · simpa [sub_eq_add_neg] using count_add_mono S b hb db (-1) o2
  · simpa using count_add_mono Sᶜ d hd dd 1 o1
  · simpa [sub_eq_add_neg] using count_add_mono Sᶜ d hd dd (-1) o2

end LipschitzNA
