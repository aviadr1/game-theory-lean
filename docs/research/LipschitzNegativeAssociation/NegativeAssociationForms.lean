import research.LipschitzNegativeAssociation.ExponentialTails
import research.LipschitzNegativeAssociation.TwoPointCertificates
import research.LipschitzNegativeAssociation.Definitions

/-!
# The three forms of negative association, and the results on the definitions of the problem

The files use negative association in three forms:

* `LipschitzNA.NegativelyAssociated μ`, the definition of the problem: a law on `{0,1}^n`, and the
  splits `S | Sᶜ`;
* `NqdVariance.NABits p X`: random bits `X i k` on a finite probability space, and disjoint `S`, `T`;
* `NqdVariance.NA p Z`: real random variables `Z k`, tested by nondecreasing functions on `ℝ^κ`.

`negativelyAssociated_iff_naBits` and `naBits_iff_na` show that they agree for bits. The rest of the file
restates the main results for `NegativelyAssociated`.
-/

open Finset

namespace NqdVariance

variable {ι : Type*} [Fintype ι] {κ : Type*} [DecidableEq κ]

theorem b2r_monotone : Monotone b2r := by
  intro a b h
  revert h
  cases a <;> cases b <;> simp [b2r]

omit [DecidableEq κ] in
/-- For bits, testing with nondecreasing functions of bits or of real numbers is the same: a function
of bits extends to `ℝ^κ` by rounding each coordinate `z` to the bit `1 ≤ z`. -/
theorem naBits_iff_na {p : ι → ℝ} {X : ι → κ → Bool} :
    NABits p X ↔ NA p (fun k i => b2r (X i k)) := by
  constructor
  · intro h S T hST F G hF hG hFS hGT
    exact h S T hST (fun x => F fun k => b2r (x k)) (fun x => G fun k => b2r (x k))
      (fun x y hxy => hF fun k => b2r_monotone (hxy k))
      (fun x y hxy => hG fun k => b2r_monotone (hxy k))
      (fun x y hxy => hFS _ _ fun k hk => by simp only [hxy k hk])
      (fun x y hxy => hGT _ _ fun k hk => by simp only [hxy k hk])
  · intro h S T hST F G hF hG hFS hGT
    let r : (κ → ℝ) → κ → Bool := fun z k => decide (1 ≤ z k)
    have hr : Monotone r := by
      intro z z' hz k hk
      simp only [r, decide_eq_true_eq] at hk ⊢
      exact hk.trans (hz k)
    have e : ∀ i, r (fun k => b2r (X i k)) = X i := by
      intro i; funext k
      cases hk : X i k <;> simp [r, b2r, hk]
    have := h S T hST (fun z => F (r z)) (fun z => G (r z)) (hF.comp hr) (hG.comp hr)
      (fun z z' hz => hFS _ _ fun k hk => by simp only [r, hz k hk])
      (fun z z' hz => hGT _ _ fun k hk => by simp only [r, hz k hk])
    simpa only [e] using this

end NqdVariance

namespace LipschitzNA

open NqdVariance

/-- The definition of the problem gives the form with two disjoint sets. -/
theorem na_bits {n : ℕ} {μ : (Fin n → Bool) → ℝ} (h : NegativelyAssociated μ) :
    NABits μ (fun x => x) := by
  intro S T hST F G hF hG hFS hGT
  exact h (S : Set (Fin n)) F G hF hG (fun x y hxy => hFS x y fun k hk => hxy k hk)
    fun x y hxy => hGT x y fun k hk => hxy k fun hs => disjoint_left.1 hST hs hk

/-- The definition of the problem and the form with two disjoint sets agree. -/
theorem negativelyAssociated_iff_naBits {n : ℕ} {μ : (Fin n → Bool) → ℝ} :
    NegativelyAssociated μ ↔ NABits μ (fun x => x) := by
  classical
  refine ⟨na_bits, fun h S f g hf hg hfS hgS => ?_⟩
  exact h S.toFinset S.toFinsetᶜ disjoint_compl_right f g hf hg
    (fun x y hxy => hfS fun k hk => hxy k (by simpa using hk))
    (fun x y hxy => hgS fun k hk => hxy k (by simpa using hk))

/-- The variance of the bit `X_k` is `p_k (1 - p_k)`. -/
theorem var_bit {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hp : IsProb μ) (k : Fin n) :
    Var μ (fun x => b2r (x k)) =
      expect μ (fun x => if x k then 1 else 0) * (1 - expect μ (fun x => if x k then 1 else 0)) := by
  have s := E_sq_sub hp (fun x : Fin n → Bool => b2r (x k)) 0
  have sq : ∀ x : Fin n → Bool, (b2r (x k) - 0) ^ 2 = b2r (x k) := fun x => by
    cases x k <;> simp [b2r]
  simp only [sq] at s
  have e : E μ (fun x : Fin n → Bool => b2r (x k)) = expect μ (fun x => if x k then 1 else 0) := rfl
  rw [e] at s
  linarith

/-- Increasing and 1-Lipschitz means one-bit increments in `[0, 1]`. -/
theorem incLipBits_of {n : ℕ} {f : (Fin n → Bool) → ℝ} (hm : Monotone f) (hL : LipschitzOne f) :
    IncLipBits f := by
  intro x k hk
  have hle : x ≤ Function.update x k true := by
    intro j; by_cases hj : j = k
    · subst hj; simp [hk]
    · simp [Function.update_of_ne hj]
  have hd : hammingDist (Function.update x k true) x = 1 := by
    rw [hammingDist, card_eq_one]
    refine ⟨k, ?_⟩
    ext j; by_cases hj : j = k
    · subst hj; simp [hk]
    · simp [Function.update_of_ne hj, hj]
  exact ⟨hm hle, by linarith [(abs_le.1 (hL _ _ hd)).2]⟩

/-- **Any `n`.** A two-point certificate for `F` gives `Var F ≤ ∑ p_k (1 - p_k)`
for every negatively associated law on `{0,1}^n`. `F` itself is arbitrary. -/
theorem var_le_of_twoPoint {n : ℕ} (μ : (Fin n → Bool) → ℝ) (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (hNA : NegativelyAssociated μ) (F : (Fin n → Bool) → ℝ) {m : ℕ} (w : Fin m → ℝ)
    (hw : ∀ t, 0 ≤ w t) (S : Fin m → Finset (Fin n)) (A B : Fin m → (Fin n → Bool) → ℝ)
    (hA : ∀ t, Monotone (A t)) (hB : ∀ t, Monotone (B t)) (hAS : ∀ t, DependsOn (A t) (S t : Set (Fin n)))
    (hBS : ∀ t, DependsOn (B t) (S t : Set (Fin n))ᶜ)
    (hT : ∀ x y, (F x - F y) ^ 2 ≤ hammingDist x y +
      ∑ t, w t * ((A t x - A t y) * (B t x - B t y))) :
    expect μ (fun x => (F x - expect μ F) ^ 2) ≤
      ∑ k, expect μ (fun x => if x k then 1 else 0) * (1 - expect μ (fun x => if x k then 1 else 0)) := by
  have hp : IsProb μ := ⟨h0, h1⟩
  have h := NqdVariance.var_le_of_twoPoint hp (na_bits hNA) (F := F) univ w (fun t _ => hw t) S
    (fun t => (S t)ᶜ) (fun t _ => disjoint_compl_right) A B (fun t _ => hA t) (fun t _ => hB t)
    (fun t _ x y h => hAS t fun k hk => h k hk) (fun t _ x y h => hBS t fun k hk => h k (by simpa using hk))
    (fun x y => by
      refine (hT x y).trans (le_of_eq ?_)
      congr 1
      rw [hammingDist, card_filter]; push_cast
      exact sum_congr rfl fun k _ => by cases x k <;> cases y k <;> simp [b2r])
  exact h.trans (le_of_eq (sum_congr rfl fun k _ => var_bit hp k))

/-- **At most three bits**, on the definitions of the problem. `FourBits.lean` has the case `n = 4`. -/
theorem var_le_of_le_three {n : ℕ} (hn : n ≤ 3) (μ : (Fin n → Bool) → ℝ) (h0 : ∀ x, 0 ≤ μ x)
    (h1 : ∑ x, μ x = 1) (hNA : NegativelyAssociated μ) (f : (Fin n → Bool) → ℝ) (hm : Monotone f)
    (hL : LipschitzOne f) :
    expect μ (fun x => (f x - expect μ f) ^ 2) ≤
      ∑ k, expect μ (fun x => if x k then 1 else 0) * (1 - expect μ (fun x => if x k then 1 else 0)) := by
  have hp : IsProb μ := ⟨h0, h1⟩
  exact (NqdVariance.var_le_of_le_three hn hp (na_bits hNA) (incLipBits_of hm hL)).trans
    (le_of_eq (sum_congr rfl fun k _ => var_bit hp k))

/-- **Tail bound of the problem for mixture trees**, with `c₀ = 1` and `c = 1`: if `f` agrees on the
cube with a `MixTree` function, then `P(f - E f ≥ a) ≤ exp(-a² / n)`. -/
theorem upperTail_le_of_mixTree {n : ℕ} (hn : 0 < n) (μ : (Fin n → Bool) → ℝ) (h0 : ∀ x, 0 ≤ μ x)
    (h1 : ∑ x, μ x = 1) (hNA : NegativelyAssociated μ) {F : (Fin n → ℝ) → ℝ}
    (hF : MixTree univ F) (f : (Fin n → Bool) → ℝ) (hf : ∀ x, f x = F fun k => b2r (x k))
    {a : ℝ} (ha : 0 ≤ a) : upperTail μ f a ≤ Real.exp (-(a ^ 2) / n) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := hF.tail (p := μ) (Z := fun k (x : Fin n → Bool) => b2r (x k)) ⟨h0, h1⟩
    (naBits_iff_na.1 (na_bits hNA)) (fun k x => by cases x k <;> simp [b2r]) univ_nonempty ha
  rw [card_univ, Fintype.card_fin] at h
  refine le_trans (le_of_eq ?_) h
  obtain rfl : f = fun x => F fun k => b2r (x k) := funext hf
  unfold upperTail Pr
  rw [sum_filter]
  rfl

end LipschitzNA
