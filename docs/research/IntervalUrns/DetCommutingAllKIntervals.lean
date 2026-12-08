import research.IntervalUrns.SlotProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# All-`k`, All-Degree, Arbitrary-`PF₂`/Interval Determinantal Negative Correlation for Commuting Blocks with Arbitrary Non-Commuting Test Elements

This module proves a sharp **all-rung (`k = 1, 2, 3, ...`)** gem connecting two previously
separate parts of `docs/research/IntervalUrns/`:
- **Competing-urns / shuffled-slots Lorentzian NA** (`SlotProof.lean`, `tilted_count_NA_via_slots`), and
- **Determinantal point processes with commuting blocks and arbitrary non-commuting test vectors**
  (extending PR #206's `m = 2` lower-cutoff result to **arbitrarily many `m` commuting blocks**
  carrying **arbitrary `Ordered` / `PF₂` / interval weights `[L_l, U_l]` simultaneously**, for
  **all degrees `d`** and **arbitrary non-commuting test vectors `u, v : Fin d → ℝ`**!).

## Main Results (0 `sorry`, 0 custom `axiom`)
1. **`commuting_allK_slot_minor_nonneg`**:
   For any `d, m : ℕ`, any nonnegative diagonal block weights `p : Fin d → Fin (m + 1) → ℝ`
   (coordinate `0` = background, coordinates `1..m` = `m` commuting blocks), and ANY tuple of
   nonnegative `Ordered` (`PF₂` / log-concave without internal zeros) weights
   `w : Fin (m + 1) → ℕ → ℝ`, every pair `i ≠ j : Fin d` satisfies
     `Z00 p w * c2 p w i j ≤ c1 p w i * c1 p w j`.
   *Proof*: Embed the `d` eigen-coordinates into `m + 3` urns (the `m + 1` blocks plus two
   deletion urns `urn_i, urn_j` accessible only to coordinates `i` and `j`, respectively) and
   apply `tilted_count_NA_via_slots` (`SlotProof.lean`)!
2. **`commuting_allK_ordered_rayleigh_sos`**:
   Exact 1-line exterior-square sum-of-squares identity for **arbitrary (non-commuting!)**
   test vectors `u, v : Fin d → ℝ`:
     `Z10 * Z01 - Z00 * Z11 = (∑ i, u i * v i * c1 i)² + (1/2) * ∑_{i ≠ j} (u i * v j - u j * v i)² * (c1 i * c1 j - Z00 * c2 i j)`.
3. **`commuting_allK_ordered_rayleigh_nonneg`** & **`commuting_allK_intervals_rayleigh_nonneg`**:
   For EVERY degree `d`, EVERY number of commuting blocks `m`, EVERY tuple of simultaneous
   arbitrary `Ordered` weights (in particular arbitrary intervals `[L_l, U_l]` on ALL `m + 1`
   blocks at once), and EVERY pair of arbitrary non-commuting test vectors `u, v : Fin d → ℝ`:
     `Z00 * Z11 ≤ Z10 * Z01`!
-/

open scoped BigOperators
open IntervalUrns

noncomputable section

namespace IntervalUrns.DetCommutingAllKIntervals

/-- Total weighted mass `Z00 p w` of `d` commuting eigen-coordinates across `m + 1` blocks
tilted by `w : Fin (m + 1) → ℕ → ℝ`. -/
def Z00 {d m : ℕ} (p : Fin d → Fin (m + 1) → ℝ) (w : Fin (m + 1) → ℕ → ℝ) : ℝ :=
  ∑ a : Fin d → Fin (m + 1), (∏ r : Fin d, p r (a r)) * ∏ l : Fin (m + 1), w l (occupancy a l)

/-- 1-deleted weighted mass `c1 p w i` (eigen-coordinate `i` removed, i.e., supplied by `u` or `v`). -/
def c1 {d m : ℕ} (p : Fin d → Fin (m + 1) → ℝ) (w : Fin (m + 1) → ℕ → ℝ) (i : Fin d) : ℝ :=
  ∑ a : {r : Fin d // r ≠ i} → Fin (m + 1),
    (∏ r : {r : Fin d // r ≠ i}, p r.1 (a r)) *
    ∏ l : Fin (m + 1), w l (Finset.univ.filter fun r : {r : Fin d // r ≠ i} => a r = l).card

/-- 2-deleted weighted mass `c2 p w i j` (eigen-coordinates `i, j` removed, supplied by `u ∧ v`). -/
def c2 {d m : ℕ} (p : Fin d → Fin (m + 1) → ℝ) (w : Fin (m + 1) → ℕ → ℝ) (i j : Fin d) : ℝ :=
  ∑ a : {r : Fin d // r ≠ i ∧ r ≠ j} → Fin (m + 1),
    (∏ r : {r : Fin d // r ≠ i ∧ r ≠ j}, p r.1 (a r)) *
    ∏ l : Fin (m + 1), w l (Finset.univ.filter fun r : {r : Fin d // r ≠ i ∧ r ≠ j} => a r = l).card

/-- Weighted coefficient `Z10` of `x` for an arbitrary (non-commuting) test vector `u : Fin d → ℝ`. -/
def Z10 {d m : ℕ} (p : Fin d → Fin (m + 1) → ℝ) (w : Fin (m + 1) → ℕ → ℝ) (u : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, u i ^ 2 * c1 p w i

/-- Weighted coefficient `Z01` of `y` for an arbitrary (non-commuting) test vector `v : Fin d → ℝ`. -/
def Z01 {d m : ℕ} (p : Fin d → Fin (m + 1) → ℝ) (w : Fin (m + 1) → ℕ → ℝ) (v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, v i ^ 2 * c1 p w i

/-- Weighted coefficient `Z11` of `x y` (Cauchy–Binet exterior square) for arbitrary `u, v : Fin d → ℝ`. -/
def Z11 {d m : ℕ} (p : Fin d → Fin (m + 1) → ℝ) (w : Fin (m + 1) → ℕ → ℝ) (u v : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
    if i ≠ j then (u i * v j - u j * v i) ^ 2 * c2 p w i j else 0

lemma c2_symm {d m : ℕ} (p : Fin d → Fin (m + 1) → ℝ) (w : Fin (m + 1) → ℕ → ℝ) (i j : Fin d) :
    c2 p w i j = c2 p w j i := by
  unfold c2
  let eSub : {r : Fin d // r ≠ i ∧ r ≠ j} ≃ {r : Fin d // r ≠ j ∧ r ≠ i} := {
    toFun := fun r => ⟨r.1, r.2.2, r.2.1⟩
    invFun := fun r => ⟨r.1, r.2.2, r.2.1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  let eFun : ({r : Fin d // r ≠ i ∧ r ≠ j} → Fin (m + 1)) ≃
      ({r : Fin d // r ≠ j ∧ r ≠ i} → Fin (m + 1)) :=
    Equiv.arrowCongr eSub (Equiv.refl _)
  refine Fintype.sum_equiv eFun _ _ fun a => ?_
  congr 1
  · exact (Fintype.prod_equiv eSub _ _ fun r => rfl)
  · refine Finset.prod_congr rfl fun l _ => congrArg (w l) ?_
    refine Finset.card_bij (fun r _ => eSub r)
      (fun r hr => by simpa [eFun, eSub] using hr)
      (fun _ _ _ _ h => eSub.injective h)
      (fun r hr => ⟨eSub.symm r, by simpa [eFun, eSub] using hr, by simp⟩)

/-- **Core Gem (`commuting_allK_slot_minor_nonneg`)**:
For ANY `d, m : ℕ`, ANY nonnegative diagonal block weights `p : Fin d → Fin (m + 1) → ℝ`,
and ANY tuple of nonnegative `Ordered` weights `w : Fin (m + 1) → ℕ → ℝ`, every pair `i ≠ j`
satisfies `Z00 p w * c2 p w i j ≤ c1 p w i * c1 p w j`.

Proved by embedding into `m + 3` competing urns (`m + 1` blocks + 2 deletion urns `urn_i, urn_j`)
and applying `tilted_count_NA_via_slots` (`SlotProof.lean`)! -/
theorem commuting_allK_slot_minor_nonneg {d m : ℕ}
    (p : Fin d → Fin (m + 1) → ℝ) (hp : ∀ r l, 0 ≤ p r l)
    (w : Fin (m + 1) → ℕ → ℝ) (hw : ∀ l k, 0 ≤ w l k) (hord : ∀ l, Ordered (w l))
    (i j : Fin d) (hij : i ≠ j) :
    Z00 p w * c2 p w i j ≤ c1 p w i * c1 p w j := by
  let urnI : Fin (m + 3) := ⟨m + 1, by omega⟩
  let urnJ : Fin (m + 3) := ⟨m + 2, by omega⟩
  have hIJ_ne : urnI ≠ urnJ := by intro h; simp [urnI, urnJ] at h
  let pExt : Fin d → Fin (m + 3) → ℝ := fun r q =>
    if h : q.val < m + 1 then p r ⟨q.val, h⟩
    else if q = urnI then (if r = i then 1 else 0)
    else if q = urnJ then (if r = j then 1 else 0)
    else 0
  let wExt : Fin (m + 3) → ℕ → ℝ := fun q =>
    if h : q.val < m + 1 then w ⟨q.val, h⟩ else fun _ => 1
  have hpExt : ∀ r q, 0 ≤ pExt r q := fun r q => by
    dsimp only [pExt]; split_ifs
    · exact hp r _
    · exact zero_le_one
    · exact le_rfl
    · exact zero_le_one
    · exact le_rfl
    · exact le_rfl
  have hwExt : ∀ q k, 0 ≤ wExt q k := fun q k => by
    dsimp only [wExt]; split_ifs
    · exact hw _ k
    · exact zero_le_one
  have hordExt : ∀ q, Ordered (wExt q) := fun q => by
    dsimp only [wExt]; split_ifs
    · exact hord _
    · intro a b _; simp
  let f : Counts (m + 3) → ℝ := fun x => (x urnI : ℝ)
  let g : Counts (m + 3) → ℝ := fun x => (x urnJ : ℝ)
  have hf : localTest {urnI} f :=
    ⟨fun x y hxy => Nat.cast_le.mpr (hxy urnI),
     fun x y hxy => by dsimp only [f]; rw [hxy urnI (Finset.mem_singleton_self urnI)]⟩
  have hg : localTest {urnJ} g :=
    ⟨fun x y hxy => Nat.cast_le.mpr (hxy urnJ),
     fun x y hxy => by dsimp only [g]; rw [hxy urnJ (Finset.mem_singleton_self urnJ)]⟩
  have hna := tilted_count_NA_via_slots d (m + 3) pExt hpExt wExt hwExt hordExt
    {urnI} {urnJ} (Finset.disjoint_singleton.mpr hIJ_ne) f g hf hg
  -- Helper: on the support of `mass pExt wExt`, every `r ≠ i, j` has `(a r).val < m + 1`,
  -- `a i` is either `< m + 1` or `urnI`, and `a j` is either `< m + 1` or `urnJ`!
  have hsupp_other : ∀ (a : Fin d → Fin (m + 3)), mass pExt wExt a ≠ 0 →
      ∀ r : Fin d, r ≠ i → r ≠ j → (a r).val < m + 1 := by
    intro a hne r hri hrj
    by_contra hge
    have h0 : pExt r (a r) = 0 := by
      dsimp only [pExt]
      rw [dif_neg hge]
      split_ifs <;> first | rfl | exact absurd ‹_› hri | exact absurd ‹_› hrj
    apply hne; unfold mass
    rw [Finset.prod_eq_zero (Finset.mem_univ r) h0, zero_mul]
  have hsupp_i : ∀ (a : Fin d → Fin (m + 3)), mass pExt wExt a ≠ 0 →
      (a i).val < m + 1 ∨ a i = urnI := by
    intro a hne
    by_contra hnot
    push Not at hnot
    have hneJ : a i ≠ urnJ := by
      intro hJ
      have h0 : pExt i (a i) = 0 := by
        dsimp only [pExt]; rw [dif_neg (not_lt.mpr hnot.1), if_neg hnot.2, if_pos hJ, if_neg hij]
      apply hne; unfold mass
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_mul]
    have hlt : (a i).val < m + 3 := (a i).isLt
    have h1 : (a i).val ≠ m + 1 := fun h => hnot.2 (Fin.ext h)
    have h2 : (a i).val ≠ m + 2 := fun h => hneJ (Fin.ext h)
    omega
  have hsupp_j : ∀ (a : Fin d → Fin (m + 3)), mass pExt wExt a ≠ 0 →
      (a j).val < m + 1 ∨ a j = urnJ := by
    intro a hne
    by_contra hnot
    push Not at hnot
    have hneI : a j ≠ urnI := by
      intro hI
      have h0 : pExt j (a j) = 0 := by
        dsimp only [pExt]; rw [dif_neg (not_lt.mpr hnot.1), if_pos hI, if_neg hij.symm]
      apply hne; unfold mass
      rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, zero_mul]
    have hlt : (a j).val < m + 3 := (a j).isLt
    have h1 : (a j).val ≠ m + 1 := fun h => hneI (Fin.ext h)
    have h2 : (a j).val ≠ m + 2 := fun h => hnot.2 (Fin.ext h)
    omega
  -- On the support, `occupancy a urnI = if a i = urnI then 1 else 0`, and similarly for `urnJ`!
  have hoccI : ∀ (a : Fin d → Fin (m + 3)), mass pExt wExt a ≠ 0 →
      occupancy a urnI = if a i = urnI then 1 else 0 := by
    intro a hne
    unfold occupancy
    have hfilt : (Finset.univ.filter fun r : Fin d => a r = urnI) =
        if a i = urnI then {i} else ∅ := by
      ext r
      by_cases hi : a i = urnI
      · simp only [hi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hr
          by_contra hri
          by_cases hrj : r = j
          · subst hrj
            rcases hsupp_j a hne with hlt | hJ
            · rw [hr] at hlt; simp [urnI] at hlt
            · exact hIJ_ne (hr.symm.trans hJ)
          · have hlt := hsupp_other a hne r hri hrj
            rw [hr] at hlt; simp [urnI] at hlt
        · intro hr; subst hr; exact hi
      · simp only [hi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro hr
        by_cases hri : r = i
        · subst hri; exact hi hr
        · by_cases hrj : r = j
          · subst hrj
            rcases hsupp_j a hne with hlt | hJ
            · rw [hr] at hlt; simp [urnI] at hlt
            · exact hIJ_ne (hr.symm.trans hJ)
          · have hlt := hsupp_other a hne r hri hrj
            rw [hr] at hlt; simp [urnI] at hlt
    rw [hfilt]; split_ifs <;> simp
  have hoccJ : ∀ (a : Fin d → Fin (m + 3)), mass pExt wExt a ≠ 0 →
      occupancy a urnJ = if a j = urnJ then 1 else 0 := by
    intro a hne
    unfold occupancy
    have hfilt : (Finset.univ.filter fun r : Fin d => a r = urnJ) =
        if a j = urnJ then {j} else ∅ := by
      ext r
      by_cases hj : a j = urnJ
      · simp only [hj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hr
          by_contra hrj
          by_cases hri : r = i
          · subst hri
            rcases hsupp_i a hne with hlt | hI
            · rw [hr] at hlt; simp [urnJ] at hlt
            · exact hIJ_ne (hI.symm.trans hr)
          · have hlt := hsupp_other a hne r hri hrj
            rw [hr] at hlt; simp [urnJ] at hlt
        · intro hr; subst hr; exact hj
      · simp only [hj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro hr
        by_cases hrj : r = j
        · subst hrj; exact hj hr
        · by_cases hri : r = i
          · subst hri
            rcases hsupp_i a hne with hlt | hI
            · rw [hr] at hlt; simp [urnJ] at hlt
            · exact hIJ_ne (hI.symm.trans hr)
          · have hlt := hsupp_other a hne r hri hrj
            rw [hr] at hlt; simp [urnJ] at hlt
    rw [hfilt]; split_ifs <;> simp
  -- Helper: split `∏ q : Fin (m + 3), wExt q (occupancy a q)` = `∏ l : Fin (m + 1), w l (occupancy a ⟨l.val, _⟩)`.
  have hprod_wExt : ∀ (a : Fin d → Fin (m + 3)),
      (∏ q : Fin (m + 3), wExt q (occupancy a q)) =
      ∏ l : Fin (m + 1), w l (occupancy a ⟨l.val, by omega⟩) := by
    intro a
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hlast1 : wExt (Fin.last (m + 2)) (occupancy a (Fin.last (m + 2))) = 1 := by
      dsimp only [wExt]; rw [dif_neg (by simp [Fin.last])]
    have hlast2 : wExt (Fin.last (m + 1)).castSucc (occupancy a (Fin.last (m + 1)).castSucc) = 1 := by
      dsimp only [wExt]; rw [dif_neg (by simp [Fin.last])]
    rw [hlast1, hlast2, mul_one, mul_one]
    refine Finset.prod_congr rfl fun l _ => ?_
    dsimp only [wExt]; rw [dif_pos (by simp [l.isLt])]; rfl
  -- Now evaluate the 4 sector sums:
  -- Sector (0, 0): `a i ≠ urnI ∧ a j ≠ urnJ` ≃ `Fin d → Fin (m + 1)` → equals `Z00 p w`.
  have hS00 : (∑ a : Fin d → Fin (m + 3), if a i ≠ urnI ∧ a j ≠ urnJ then mass pExt wExt a else 0) =
      Z00 p w := by
    let emb : (Fin d → Fin (m + 1)) → (Fin d → Fin (m + 3)) := fun b r => ⟨(b r).val, by omega⟩
    have hemb_inj : Function.Injective emb := by
      intro b₁ b₂ h; funext r; exact Fin.ext (by simpa [emb] using congrArg Fin.val (congrFun h r))
    unfold Z00
    symm
    refine Finset.sum_of_injOn emb (fun _ _ _ _ h => hemb_inj h)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro a _ hnot_img
      by_contra h0
      have hcond : a i ≠ urnI ∧ a j ≠ urnJ := by
        by_contra hc; simp [hc] at h0
      have hne : mass pExt wExt a ≠ 0 := by simpa [hcond] using h0
      have hall : ∀ r : Fin d, (a r).val < m + 1 := fun r => by
        by_cases hri : r = i
        · subst hri; exact (hsupp_i a hne).resolve_right hcond.1
        · by_cases hrj : r = j
          · subst hrj; exact (hsupp_j a hne).resolve_right hcond.2
          · exact hsupp_other a hne r hri hrj
      apply hnot_img
      refine ⟨fun r => ⟨(a r).val, hall r⟩, Finset.mem_univ _, ?_⟩
      funext r; exact Fin.ext rfl
    · intro b _
      have hi_ne : emb b i ≠ urnI := by intro h; have := congrArg Fin.val h; simp [emb, urnI] at this; omega
      have hj_ne : emb b j ≠ urnJ := by intro h; have := congrArg Fin.val h; simp [emb, urnJ] at this; omega
      simp only [hi_ne, hj_ne, and_self, ne_eq, not_false_eq_true, ↓reduceIte]
      unfold mass
      rw [hprod_wExt]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun r _ => by
          dsimp only [pExt, emb]; rw [dif_pos (b r).isLt]
      · refine Finset.prod_congr rfl fun l _ => congrArg (w l) ?_
        unfold occupancy
        congr 1
  -- Sector (1, 0): `a i = urnI ∧ a j ≠ urnJ` → equals `c1 p w i`.
  have hS10 : (∑ a : Fin d → Fin (m + 3), if a i = urnI ∧ a j ≠ urnJ then mass pExt wExt a else 0) =
      c1 p w i := by
    let emb : ({r : Fin d // r ≠ i} → Fin (m + 1)) → (Fin d → Fin (m + 3)) :=
      fun b r => if h : r = i then urnI else ⟨(b ⟨r, h⟩).val, by omega⟩
    have hemb_inj : Function.Injective emb := by
      intro b₁ b₂ h; funext r
      have hr := congrFun h r.1
      simp only [emb, dif_neg r.2] at hr
      exact Fin.ext (by simpa using congrArg Fin.val hr)
    unfold c1
    symm
    refine Finset.sum_of_injOn emb (fun _ _ _ _ h => hemb_inj h)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro a _ hnot_img
      by_contra h0
      have hcond : a i = urnI ∧ a j ≠ urnJ := by
        by_contra hc; simp [hc] at h0
      have hne : mass pExt wExt a ≠ 0 := by simpa [hcond] using h0
      have hall : ∀ r : {r : Fin d // r ≠ i}, (a r.1).val < m + 1 := fun r => by
        by_cases hrj : r.1 = j
        · rw [hrj]; exact (hsupp_j a hne).resolve_right hcond.2
        · exact hsupp_other a hne r.1 r.2 hrj
      apply hnot_img
      refine ⟨fun r => ⟨(a r.1).val, hall r⟩, Finset.mem_univ _, ?_⟩
      funext r
      by_cases hri : r = i
      · subst hri; simp [emb, hcond.1]
      · dsimp only [emb]; rw [dif_neg hri]
    · intro b _
      have hi_eq : emb b i = urnI := by simp [emb]
      have hj_ne : emb b j ≠ urnJ := by
        dsimp only [emb]; rw [dif_neg hij.symm]; intro h
        have := congrArg Fin.val h; simp [urnJ] at this; omega
      simp only [hi_eq, hj_ne, and_self, ne_eq, not_false_eq_true, ↓reduceIte]
      unfold mass
      rw [hprod_wExt]
      congr 1
      · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hpi : pExt i (emb b i) = 1 := by simp [pExt, emb, urnI]
        rw [hpi, one_mul]
        refine Finset.prod_bij (fun (r : {r : Fin d // r ≠ i}) _ => r.1)
          (fun r _ => Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun r hr => ⟨⟨r, (Finset.mem_erase.mp hr).1⟩, Finset.mem_univ _, rfl⟩)
          (fun r _ => by dsimp only [pExt, emb]; rw [dif_neg r.2, dif_pos (b r).isLt])
      · refine Finset.prod_congr rfl fun l _ => congrArg (w l) ?_
        unfold occupancy
        refine Finset.card_bij (fun (r : {r : Fin d // r ≠ i}) _ => r.1)
          (fun r hr => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            dsimp only [emb]; rw [dif_neg r.2]
            exact Fin.ext (by simpa using congrArg Fin.val hr))
          (fun _ _ _ _ h => Subtype.ext h)
          (fun r hr => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            have hri : r ≠ i := by
              intro h; rw [h] at hr; dsimp only [emb] at hr; rw [dif_pos rfl] at hr
              have := congrArg Fin.val hr; simp [urnI] at this; omega
            refine ⟨⟨r, hri⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp only [emb] at hr; rw [dif_neg hri] at hr
            exact Fin.ext (by simpa using congrArg Fin.val hr))
  -- Sector (0, 1): `a i ≠ urnI ∧ a j = urnJ` → equals `c1 p w j`.
  have hS01 : (∑ a : Fin d → Fin (m + 3), if a i ≠ urnI ∧ a j = urnJ then mass pExt wExt a else 0) =
      c1 p w j := by
    let emb : ({r : Fin d // r ≠ j} → Fin (m + 1)) → (Fin d → Fin (m + 3)) :=
      fun b r => if h : r = j then urnJ else ⟨(b ⟨r, h⟩).val, by omega⟩
    have hemb_inj : Function.Injective emb := by
      intro b₁ b₂ h; funext r
      have hr := congrFun h r.1
      simp only [emb, dif_neg r.2] at hr
      exact Fin.ext (by simpa using congrArg Fin.val hr)
    unfold c1
    symm
    refine Finset.sum_of_injOn emb (fun _ _ _ _ h => hemb_inj h)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro a _ hnot_img
      by_contra h0
      have hcond : a i ≠ urnI ∧ a j = urnJ := by
        by_contra hc; simp [hc] at h0
      have hne : mass pExt wExt a ≠ 0 := by simpa [hcond] using h0
      have hall : ∀ r : {r : Fin d // r ≠ j}, (a r.1).val < m + 1 := fun r => by
        by_cases hri : r.1 = i
        · rw [hri]; exact (hsupp_i a hne).resolve_right hcond.1
        · exact hsupp_other a hne r.1 hri r.2
      apply hnot_img
      refine ⟨fun r => ⟨(a r.1).val, hall r⟩, Finset.mem_univ _, ?_⟩
      funext r
      by_cases hrj : r = j
      · subst hrj; simp [emb, hcond.2]
      · dsimp only [emb]; rw [dif_neg hrj]
    · intro b _
      have hj_eq : emb b j = urnJ := by simp [emb]
      have hi_ne : emb b i ≠ urnI := by
        dsimp only [emb]; rw [dif_neg hij]; intro h
        have := congrArg Fin.val h; simp [urnI] at this; omega
      simp only [hi_ne, hj_eq, and_self, ne_eq, not_false_eq_true, ↓reduceIte]
      unfold mass
      rw [hprod_wExt]
      congr 1
      · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have hpj : pExt j (emb b j) = 1 := by simp [pExt, emb, urnJ, hIJ_ne.symm]
        rw [hpj, one_mul]
        refine Finset.prod_bij (fun (r : {r : Fin d // r ≠ j}) _ => r.1)
          (fun r _ => Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun r hr => ⟨⟨r, (Finset.mem_erase.mp hr).1⟩, Finset.mem_univ _, rfl⟩)
          (fun r _ => by dsimp only [pExt, emb]; rw [dif_neg r.2, dif_pos (b r).isLt])
      · refine Finset.prod_congr rfl fun l _ => congrArg (w l) ?_
        unfold occupancy
        refine Finset.card_bij (fun (r : {r : Fin d // r ≠ j}) _ => r.1)
          (fun r hr => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            dsimp only [emb]; rw [dif_neg r.2]
            exact Fin.ext (by simpa using congrArg Fin.val hr))
          (fun _ _ _ _ h => Subtype.ext h)
          (fun r hr => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            have hrj : r ≠ j := by
              intro h; rw [h] at hr; dsimp only [emb] at hr; rw [dif_pos rfl] at hr
              have := congrArg Fin.val hr; simp [urnJ] at this; omega
            refine ⟨⟨r, hrj⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp only [emb] at hr; rw [dif_neg hrj] at hr
            exact Fin.ext (by simpa using congrArg Fin.val hr))
  -- Sector (1, 1): `a i = urnI ∧ a j = urnJ` → equals `c2 p w i j`.
  have hS11 : (∑ a : Fin d → Fin (m + 3), if a i = urnI ∧ a j = urnJ then mass pExt wExt a else 0) =
      c2 p w i j := by
    let emb : ({r : Fin d // r ≠ i ∧ r ≠ j} → Fin (m + 1)) → (Fin d → Fin (m + 3)) :=
      fun b r => if hi : r = i then urnI else if hj : r = j then urnJ else ⟨(b ⟨r, hi, hj⟩).val, by omega⟩
    have hemb_inj : Function.Injective emb := by
      intro b₁ b₂ h; funext r
      have hr := congrFun h r.1
      simp only [emb, dif_neg r.2.1, dif_neg r.2.2] at hr
      exact Fin.ext (by simpa using congrArg Fin.val hr)
    unfold c2
    symm
    refine Finset.sum_of_injOn emb (fun _ _ _ _ h => hemb_inj h)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro a _ hnot_img
      by_contra h0
      have hcond : a i = urnI ∧ a j = urnJ := by
        by_contra hc; simp [hc] at h0
      have hne : mass pExt wExt a ≠ 0 := by simpa [hcond] using h0
      have hall : ∀ r : {r : Fin d // r ≠ i ∧ r ≠ j}, (a r.1).val < m + 1 := fun r =>
        hsupp_other a hne r.1 r.2.1 r.2.2
      apply hnot_img
      refine ⟨fun r => ⟨(a r.1).val, hall r⟩, Finset.mem_univ _, ?_⟩
      funext r
      by_cases hri : r = i
      · subst hri; simp [emb, hcond.1]
      · by_cases hrj : r = j
        · subst hrj; simp [emb, hri, hcond.2]
        · dsimp only [emb]; rw [dif_neg hri, dif_neg hrj]
    · intro b _
      have hi_eq : emb b i = urnI := by simp [emb]
      have hj_eq : emb b j = urnJ := by simp [emb, hij.symm]
      simp only [hi_eq, hj_eq, and_self, ↓reduceIte]
      unfold mass
      rw [hprod_wExt]
      congr 1
      · have hj_mem : j ∈ (Finset.univ : Finset (Fin d)).erase i :=
          Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
        have hpi : pExt i (emb b i) = 1 := by simp [pExt, emb, urnI]
        have hpj : pExt j (emb b j) = 1 := by simp [pExt, emb, urnJ, hij.symm, hIJ_ne.symm]
        rw [hpi, hpj, one_mul, one_mul]
        refine Finset.prod_bij (fun (r : {r : Fin d // r ≠ i ∧ r ≠ j}) _ => r.1)
          (fun r _ => Finset.mem_erase.mpr ⟨r.2.2, Finset.mem_erase.mpr ⟨r.2.1, Finset.mem_univ _⟩⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun r hr => ⟨⟨r, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1,
            (Finset.mem_erase.mp hr).1⟩, Finset.mem_univ _, rfl⟩)
          (fun r _ => by dsimp only [pExt, emb]; rw [dif_neg r.2.1, dif_neg r.2.2, dif_pos (b r).isLt])
      · refine Finset.prod_congr rfl fun l _ => congrArg (w l) ?_
        unfold occupancy
        refine Finset.card_bij (fun (r : {r : Fin d // r ≠ i ∧ r ≠ j}) _ => r.1)
          (fun r hr => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            dsimp only [emb]; rw [dif_neg r.2.1, dif_neg r.2.2]
            exact Fin.ext (by simpa using congrArg Fin.val hr))
          (fun _ _ _ _ h => Subtype.ext h)
          (fun r hr => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            have hri : r ≠ i := by
              intro h; rw [h] at hr; dsimp only [emb] at hr; rw [dif_pos rfl] at hr
              have := congrArg Fin.val hr; simp [urnI] at this; omega
            have hrj : r ≠ j := by
              intro h; rw [h] at hr; dsimp only [emb] at hr; rw [dif_neg hij.symm, dif_pos rfl] at hr
              have := congrArg Fin.val hr; simp [urnJ] at this; omega
            refine ⟨⟨r, hri, hrj⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp only [emb] at hr; rw [dif_neg hri, dif_neg hrj] at hr
            exact Fin.ext (by simpa using congrArg Fin.val hr))
  -- Express the 4 sums in `hna` via `hS00, hS10, hS01, hS11`!
  have hsum_all : (∑ a : Fin d → Fin (m + 3), mass pExt wExt a) =
      Z00 p w + c1 p w i + c1 p w j + c2 p w i j := by
    rw [← hS00, ← hS10, ← hS01, ← hS11,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by
      by_cases hi : a i = urnI <;> by_cases hj : a j = urnJ <;> simp [hi, hj]
  have hsum_f : (∑ a : Fin d → Fin (m + 3), mass pExt wExt a * (f ∘ occupancy) a) =
      c1 p w i + c2 p w i j := by
    rw [← hS10, ← hS11, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hne : mass pExt wExt a = 0
    · simp [hne]
    · dsimp only [Function.comp_apply, f]
      rw [hoccI a hne]
      by_cases hi : a i = urnI <;> by_cases hj : a j = urnJ <;> simp [hi, hj]
  have hsum_g : (∑ a : Fin d → Fin (m + 3), mass pExt wExt a * (g ∘ occupancy) a) =
      c1 p w j + c2 p w i j := by
    rw [← hS01, ← hS11, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hne : mass pExt wExt a = 0
    · simp [hne]
    · dsimp only [Function.comp_apply, g]
      rw [hoccJ a hne]
      by_cases hi : a i = urnI <;> by_cases hj : a j = urnJ <;> simp [hi, hj]
  have hsum_fg : (∑ a : Fin d → Fin (m + 3),
      mass pExt wExt a * ((f ∘ occupancy) a * (g ∘ occupancy) a)) = c2 p w i j := by
    rw [← hS11]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hne : mass pExt wExt a = 0
    · simp [hne]
    · dsimp only [Function.comp_apply, f, g]
      rw [hoccI a hne, hoccJ a hne]
      by_cases hi : a i = urnI <;> by_cases hj : a j = urnJ <;> simp [hi, hj]
  unfold negCov at hna
  rw [hsum_all, hsum_f, hsum_g, hsum_fg] at hna
  nlinarith

/-- **Exact Exterior-Square Sum-of-Squares Identity**:
For ANY `p`, `w`, and ANY (possibly non-commuting!) test vectors `u, v : Fin d → ℝ`:
  `Z10 * Z01 - Z00 * Z11 = (∑ i, u i * v i * c1 i)² + (1/2) * ∑_{i ≠ j} (u i * v j - u j * v i)² * (c1 i * c1 j - Z00 * c2 i j)`. -/
theorem commuting_allK_ordered_rayleigh_sos {d m : ℕ}
    (p : Fin d → Fin (m + 1) → ℝ) (w : Fin (m + 1) → ℕ → ℝ) (u v : Fin d → ℝ) :
    Z10 p w u * Z01 p w v - Z00 p w * Z11 p w u v =
      (∑ i : Fin d, u i * v i * c1 p w i) ^ 2 +
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then (u i * v j - u j * v i) ^ 2 * (c1 p w i * c1 p w j - Z00 p w * c2 p w i j)
        else 0 := by
  unfold Z10 Z01 Z11
  rw [Finset.sum_mul_sum, sq, Finset.sum_mul_sum]
  have h1 : (∑ i : Fin d, ∑ j : Fin d, (u i ^ 2 * c1 p w i) * (v j ^ 2 * c1 p w j)) -
      (∑ i : Fin d, ∑ j : Fin d, (u i * v i * c1 p w i) * (u j * v j * c1 p w j)) =
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then (u i * v j - u j * v i) ^ 2 * (c1 p w i * c1 p w j) else 0 := by
    have hA : (∑ i : Fin d, ∑ j : Fin d, (u i ^ 2 * c1 p w i) * (v j ^ 2 * c1 p w j)) =
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          (u i ^ 2 * v j ^ 2 + u j ^ 2 * v i ^ 2) * (c1 p w i * c1 p w j) := by
      have hswap : (∑ i : Fin d, ∑ j : Fin d, u j ^ 2 * v i ^ 2 * (c1 p w i * c1 p w j)) =
          ∑ i : Fin d, ∑ j : Fin d, u i ^ 2 * v j ^ 2 * (c1 p w i * c1 p w j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hsplit : (∑ i : Fin d, ∑ j : Fin d, (u i ^ 2 * v j ^ 2 + u j ^ 2 * v i ^ 2) * (c1 p w i * c1 p w j)) =
          (∑ i : Fin d, ∑ j : Fin d, u i ^ 2 * v j ^ 2 * (c1 p w i * c1 p w j)) +
          (∑ i : Fin d, ∑ j : Fin d, u j ^ 2 * v i ^ 2 * (c1 p w i * c1 p w j)) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
      rw [hsplit, hswap]
      have heq : (∑ i : Fin d, ∑ j : Fin d, (u i ^ 2 * c1 p w i) * (v j ^ 2 * c1 p w j)) =
          ∑ i : Fin d, ∑ j : Fin d, u i ^ 2 * v j ^ 2 * (c1 p w i * c1 p w j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [heq]; ring
    rw [hA]
    have hB : (∑ i : Fin d, ∑ j : Fin d, (u i * v i * c1 p w i) * (u j * v j * c1 p w j)) =
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          (2 * u i * v i * u j * v j) * (c1 p w i * c1 p w j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hB, ← mul_sub]
    congr 1
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]; ring
  have h2 : Z00 p w * ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then (u i * v j - u j * v i) ^ 2 * c2 p w i j else 0) =
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then (u i * v j - u j * v i) ^ 2 * (Z00 p w * c2 p w i j) else 0 := by
    rw [show Z00 p w * ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then (u i * v j - u j * v i) ^ 2 * c2 p w i j else 0) =
        (1 / 2 : ℝ) * (Z00 p w * ∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then (u i * v j - u j * v i) ^ 2 * c2 p w i j else 0) by ring]
    congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have h3 : (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then (u i * v j - u j * v i) ^ 2 * (c1 p w i * c1 p w j) else 0) -
      (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then (u i * v j - u j * v i) ^ 2 * (Z00 p w * c2 p w i j) else 0) =
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then (u i * v j - u j * v i) ^ 2 * (c1 p w i * c1 p w j - Z00 p w * c2 p w i j)
        else 0 := by
    rw [← mul_sub]; congr 1
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  linarith

/-- **Main Theorem (`commuting_allK_ordered_rayleigh_nonneg`)**:
For EVERY degree `d`, EVERY number `m` of commuting blocks (plus arbitrary background),
EVERY tuple of nonnegative `Ordered` (`PF₂`) weights `w : Fin (m + 1) → ℕ → ℝ` on ALL blocks
simultaneously, and EVERY pair of **arbitrary (non-commuting!)** test vectors `u, v : Fin d → ℝ`:
  `Z00 p w * Z11 p w u v ≤ Z10 p w u * Z01 p w v`. -/
theorem commuting_allK_ordered_rayleigh_nonneg {d m : ℕ}
    (p : Fin d → Fin (m + 1) → ℝ) (hp : ∀ r l, 0 ≤ p r l)
    (w : Fin (m + 1) → ℕ → ℝ) (hw : ∀ l k, 0 ≤ w l k) (hord : ∀ l, Ordered (w l))
    (u v : Fin d → ℝ) :
    Z00 p w * Z11 p w u v ≤ Z10 p w u * Z01 p w v := by
  have hsos := commuting_allK_ordered_rayleigh_sos p w u v
  have hnn : 0 ≤ (∑ i : Fin d, u i * v i * c1 p w i) ^ 2 +
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then (u i * v j - u j * v i) ^ 2 * (c1 p w i * c1 p w j - Z00 p w * c2 p w i j)
        else 0 := by
    refine add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) ?_)
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split_ifs with hij
    · exact mul_nonneg (sq_nonneg _)
        (sub_nonneg.mpr (commuting_allK_slot_minor_nonneg p hp w hw hord i j hij))
    · exact le_rfl
  linarith

/-- Interval indicator `1_{[L, U]}` is `Ordered`. -/
lemma ordered_interval_ind (L U : ℕ) :
    Ordered (fun k => if L ≤ k ∧ k ≤ U then (1 : ℝ) else 0) := by
  intro i j hij
  by_cases h1 : L ≤ i ∧ i ≤ U <;> by_cases h2 : L ≤ j + 1 ∧ j + 1 ≤ U
  · have h3 : L ≤ i + 1 ∧ i + 1 ≤ U := by omega
    have h4 : L ≤ j ∧ j ≤ U := by omega
    simp [h1, h2, h3, h4]
  · simp only [h1, h2, ↓reduceIte, mul_zero]; split_ifs <;> norm_num
  · simp only [h1, h2, ↓reduceIte, zero_mul]; split_ifs <;> norm_num
  · simp only [h1, h2, ↓reduceIte, zero_mul]; split_ifs <;> norm_num

/-- **Corollary (`commuting_allK_intervals_rayleigh_nonneg`)**:
For EVERY degree `d`, EVERY number `m` of commuting blocks (plus background), EVERY tuple of
arbitrary intervals `[L_l, U_l]` on ALL `m + 1` blocks simultaneously, and EVERY pair of
arbitrary non-commuting test vectors `u, v : Fin d → ℝ`:
  `Z00 * Z11 ≤ Z10 * Z01`! -/
theorem commuting_allK_intervals_rayleigh_nonneg {d m : ℕ}
    (p : Fin d → Fin (m + 1) → ℝ) (hp : ∀ r l, 0 ≤ p r l)
    (L U : Fin (m + 1) → ℕ) (u v : Fin d → ℝ) :
    let w : Fin (m + 1) → ℕ → ℝ := fun l k => if L l ≤ k ∧ k ≤ U l then 1 else 0
    Z00 p w * Z11 p w u v ≤ Z10 p w u * Z01 p w v :=
  commuting_allK_ordered_rayleigh_nonneg p hp
    (fun l k => if L l ≤ k ∧ k ≤ U l then 1 else 0)
    (fun l k => by split_ifs <;> norm_num)
    (fun l => ordered_interval_ind (L l) (U l))
    u v

end IntervalUrns.DetCommutingAllKIntervals
