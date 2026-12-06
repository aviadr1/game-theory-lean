module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Pillar 1, `t` transactions: persistence is a convexity effect

For a hidden rate `b i ∈ [0,1]` with weights `w i`, a persistent load shows `t`
signals that are all `1` with probability `∑ w i * b i ^ t` and all `0` with
probability `∑ w i * (1 - b i) ^ t`.  Both are expectations of convex functions of
the rate, so persistence (against `t` fresh draws at the mean) raises both streak
probabilities, and any mean-preserving spread raises them further.  A receiver who
rejects after `t` ones therefore loses pass probability to dispersion, while a
receiver who accepts only after `t` zeros gains it. -/

namespace CommittedCoup.PersistenceMoments

variable {ι : Type*} {s : Finset ι} {w b : ι → ℝ}

/-- Probability of a streak of `t` ones. -/
def ones (s : Finset ι) (w b : ι → ℝ) (t : ℕ) : ℝ := ∑ i ∈ s, w i * b i ^ t

/-- Probability of a streak of `t` zeros. -/
def zeros (s : Finset ι) (w b : ι → ℝ) (t : ℕ) : ℝ := ∑ i ∈ s, w i * (1 - b i) ^ t

/-- Persistence never lowers a streak of ones relative to `t` fresh draws. -/
theorem ones_ge_fresh (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw : ∑ i ∈ s, w i = 1)
    (hb : ∀ i ∈ s, 0 ≤ b i) (t : ℕ) :
    (∑ i ∈ s, w i * b i) ^ t ≤ ones s w b t := by
  have := (convexOn_pow (𝕜 := ℝ) t).map_sum_le hw0 hw (fun i hi => (hb i hi : b i ∈ Set.Ici (0:ℝ)))
  simpa [ones, smul_eq_mul] using this

/-- Same for streaks of zeros. -/
theorem zeros_ge_fresh (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw : ∑ i ∈ s, w i = 1)
    (hb : ∀ i ∈ s, b i ≤ 1) (t : ℕ) :
    (1 - ∑ i ∈ s, w i * b i) ^ t ≤ zeros s w b t := by
  have h := (convexOn_pow (𝕜 := ℝ) t).map_sum_le hw0 hw
    (fun i hi => (sub_nonneg.mpr (hb i hi) : (0:ℝ) ≤ 1 - b i))
  have e : ∑ i ∈ s, w i • (1 - b i) = 1 - ∑ i ∈ s, w i * b i := by
    simp only [smul_eq_mul, mul_sub, mul_one, Finset.sum_sub_distrib, hw]
  rw [e] at h
  simpa [zeros, smul_eq_mul] using h

/-- Splitting one atom `c` into `c ± δ` (equal halves of its weight) is a
mean-preserving spread; it raises the one-streak probability. -/
theorem split_ones {c δ : ℝ} (t : ℕ) (hc : 0 ≤ c - δ) (hc2 : 0 ≤ c + δ) :
    c ^ t ≤ ((c - δ) ^ t + (c + δ) ^ t) / 2 := by
  have := (convexOn_pow (𝕜 := ℝ) t).2 (show c - δ ∈ Set.Ici (0:ℝ) from hc)
    (show c + δ ∈ Set.Ici (0:ℝ) from hc2)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have e : (1/2 : ℝ) • (c - δ) + (1/2 : ℝ) • (c + δ) = c := by simp only [smul_eq_mul]; ring
  rw [e] at this
  simp only [smul_eq_mul] at this
  linarith

/-- The same split lowers nothing for zero-streaks: apply `split_ones` to `1 - b`. -/
theorem split_zeros {c δ : ℝ} (t : ℕ) (hc : 0 ≤ (1 - c) - δ) (hc' : 0 ≤ (1 - c) + δ) :
    (1 - c) ^ t ≤ ((1 - (c - δ)) ^ t + (1 - (c + δ)) ^ t) / 2 := by
  have := split_ones (c := 1 - c) (δ := δ) t hc hc'
  have e1 : 1 - (c - δ) = 1 - c + δ := by ring
  have e2 : 1 - (c + δ) = 1 - c - δ := by ring
  rw [e1, e2]; linarith

/-- Strict version at `t ≥ 2`: a genuine spread strictly raises the one-streak. -/
theorem split_ones_strict {c δ : ℝ} {t : ℕ} (ht : 2 ≤ t) (hδ : δ ≠ 0) (hc : 0 ≤ c - δ) (hc2 : 0 ≤ c + δ) :
    c ^ t < ((c - δ) ^ t + (c + δ) ^ t) / 2 := by
  have hs := (strictConvexOn_pow (n := t) ht).2
    (show c - δ ∈ Set.Ici (0:ℝ) from hc) (show c + δ ∈ Set.Ici (0:ℝ) from hc2)
    (by intro h; apply hδ; linarith)
    (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  have e : (1/2 : ℝ) • (c - δ) + (1/2 : ℝ) • (c + δ) = c := by simp only [smul_eq_mul]; ring
  rw [e] at hs
  simp only [smul_eq_mul] at hs
  linarith

/-- Tolerance / strict dichotomy for streak length `t`: moving one atom to a
mean-preserving spread changes the two pass probabilities in opposite directions.
Tolerance pass `1 - ones` weakly falls; strict pass `zeros` weakly rises. -/
theorem dichotomy_split {c δ : ℝ} (t : ℕ) (hc : 0 ≤ (1 - c) - δ) (hc' : 0 ≤ (1 - c) + δ)
    (hcl : 0 ≤ c - δ) (hcl' : 0 ≤ c + δ) :
    (1 - ((c - δ) ^ t + (c + δ) ^ t) / 2 ≤ 1 - c ^ t) ∧
    ((1 - c) ^ t ≤ ((1 - (c - δ)) ^ t + (1 - (c + δ)) ^ t) / 2) :=
  ⟨by linarith [split_ones (c := c) (δ := δ) t hcl hcl'], split_zeros t hc hc'⟩

end CommittedCoup.PersistenceMoments
