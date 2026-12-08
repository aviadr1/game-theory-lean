module

public import research.IntervalUrns.ContingencyTableCNA
public import research.IntervalUrns.CoupConjectures
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

open scoped BigOperators

noncomputable section

namespace IntervalUrns.ContingencyRowNA

open IntervalUrns IntervalUrns.Extensions IntervalUrns.Conjectures IntervalUrns.CoupConjectures
open IntervalUrns.ContingencyTableCNA

/-!
# Rows and columns of Fisher–Yates contingency tables are negatively associated

For row sums `m`, column sums `h` and nonnegative cell weights `c`, the weighted Fisher–Yates
weight of a table `X` is `fyWeight c X = ∏ r, ∏ j, c r j ^ X r j / (X r j)!`.

* `fisher_yates_row_NA`: every row of the table is negatively associated, also after
  reweighting by a product of nonnegative `Ordered` functions of the entries of that row.
* `fisher_yates_col_NA`: the same for every column, by transposition.
* `fisher_yates_row_reports`: monotone reports of the entries of a row are conditionally
  negatively associated given the reports of any set of entries of that row.

## Proof

Fix the row `r₀`. The other rows are balls: row `r` contributes `m r` balls, each of which goes
to column `j` with weight `c r j`. Grouping the assignments of the balls by the table they
produce gives `sum_assignments_eq_sum_rowTables`, the expansion of
`∏ r, (∑ j, c r j * z j) ^ m r`. The entries of row `r₀` are then `h - B`, where `B` is the
occupancy vector of the balls, and the factor of row `r₀` in `fyWeight` becomes the occupancy
tilt `k ↦ c r₀ j ^ (h j - k) / (h j - k)! * u j (h j - k)` on `k ≤ h j`, which is `Ordered`.
The claim is then `IntervalUrns.tilted_count_NA` for the tests `k ↦ -f (h - k)`, `k ↦ -g (h - k)`.
-/

/-! ## Balls labelled by rows and the tables they produce -/

/-- The table `X` with one more unit in the cell `(r, j)`. -/
def bump {R n : ℕ} (r : Fin R) (j : Fin n) (X : Table R n) : Table R n :=
  fun r' j' => X r' j' + if r = r' ∧ j = j' then 1 else 0

/-- Tables with prescribed row sums and no condition on the column sums. -/
def rowTables {R n : ℕ} (m : Fin R → ℕ) : Finset (Table R n) :=
  (tableBox (fun r _ => m r)).filter fun X => ∀ r : Fin R, ∑ j : Fin n, X r j = m r

lemma mem_rowTables {R n : ℕ} {m : Fin R → ℕ} {X : Table R n} :
    X ∈ rowTables m ↔ ∀ r : Fin R, ∑ j : Fin n, X r j = m r := by
  simp only [rowTables, Finset.mem_filter, mem_tableBox, and_iff_right_iff_imp]
  intro hrow r j
  have hr := hrow r
  have hle : X r j ≤ ∑ j' : Fin n, X r j' :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- The table of a family of balls: ball `e` belongs to row `ρ e` and is placed in column
`a e`. -/
def ballTable {M R n : ℕ} (ρ : Fin M → Fin R) (a : Fin M → Fin n) : Table R n :=
  fun r j => ∑ e : Fin M, if ρ e = r ∧ a e = j then 1 else 0

/-- The number of balls belonging to row `r`. -/
def rowCount {M R : ℕ} (ρ : Fin M → Fin R) (r : Fin R) : ℕ :=
  ∑ e : Fin M, if ρ e = r then 1 else 0

lemma rowSum_bump {R n : ℕ} (r : Fin R) (j : Fin n) (X : Table R n) (r' : Fin R) :
    ∑ j' : Fin n, bump r j X r' j' = ∑ j' : Fin n, X r' j' + if r = r' then 1 else 0 := by
  simp only [bump, Finset.sum_add_distrib]
  congr 1
  by_cases hr : r = r' <;> simp [hr]

lemma bump_injective {R n : ℕ} (r : Fin R) (j : Fin n) :
    Function.Injective (bump (R := R) (n := n) r j) := by
  intro X Y hXY
  funext r' j'
  have := congrFun (congrFun hXY r') j'
  simpa [bump] using this

/-- Adding a unit to the cell `(r, j)` multiplies the Fisher–Yates weight by
`c r j / (X r j + 1)`. -/
lemma fyWeight_bump {R n : ℕ} (c : Fin R → Fin n → ℝ) (r : Fin R) (j : Fin n) (X : Table R n) :
    ((bump r j X r j : ℕ) : ℝ) * fyWeight c (bump r j X) = c r j * fyWeight c X := by
  have hrest : ∏ r' ∈ Finset.univ.erase r,
        ∏ j' : Fin n, c r' j' ^ bump r j X r' j' / ((bump r j X r' j').factorial : ℝ) =
      ∏ r' ∈ Finset.univ.erase r, ∏ j' : Fin n, c r' j' ^ X r' j' / ((X r' j').factorial : ℝ) := by
    refine Finset.prod_congr rfl fun r' hr' => Finset.prod_congr rfl fun j' _ => ?_
    have hne : r ≠ r' := (Finset.ne_of_mem_erase hr').symm
    simp [bump, hne]
  have hrow : ∏ j' ∈ Finset.univ.erase j,
        c r j' ^ bump r j X r j' / ((bump r j X r j').factorial : ℝ) =
      ∏ j' ∈ Finset.univ.erase j, c r j' ^ X r j' / ((X r j').factorial : ℝ) := by
    refine Finset.prod_congr rfl fun j' hj' => ?_
    have hne : j ≠ j' := (Finset.ne_of_mem_erase hj').symm
    simp [bump, hne]
  have hcell : bump r j X r j = X r j + 1 := by simp [bump]
  have hB : fyWeight c (bump r j X) =
      (c r j ^ (X r j + 1) / (((X r j + 1).factorial : ℕ) : ℝ) *
        ∏ j' ∈ Finset.univ.erase j, c r j' ^ X r j' / ((X r j').factorial : ℝ)) *
      ∏ r' ∈ Finset.univ.erase r, ∏ j' : Fin n, c r' j' ^ X r' j' / ((X r' j').factorial : ℝ) := by
    unfold fyWeight
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), hrest,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hrow, hcell]
  have hX : fyWeight c X =
      (c r j ^ X r j / ((X r j).factorial : ℝ) *
        ∏ j' ∈ Finset.univ.erase j, c r j' ^ X r j' / ((X r j').factorial : ℝ)) *
      ∏ r' ∈ Finset.univ.erase r, ∏ j' : Fin n, c r' j' ^ X r' j' / ((X r' j').factorial : ℝ) := by
    unfold fyWeight
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  rw [hB, hX, hcell, Nat.factorial_succ, pow_succ]
  have hf : ((X r j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk : ((X r j : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

/-- Reindexing tables by the cell that receives an extra unit. -/
lemma sum_rowTables_bump {R n : ℕ} (c : Fin R → Fin n → ℝ) (m mp : Fin R → ℕ) (r₀ : Fin R)
    (j : Fin n) (hm : ∀ r, mp r = m r + if r₀ = r then 1 else 0) (H : Table R n → ℝ) :
    ∑ X ∈ rowTables m, c r₀ j * fyWeight c X * H (bump r₀ j X) =
      ∑ Y ∈ rowTables mp, (Y r₀ j : ℝ) * fyWeight c Y * H Y := by
  have hval : ∀ X : Table R n, c r₀ j * fyWeight c X * H (bump r₀ j X) =
      (bump r₀ j X r₀ j : ℝ) * fyWeight c (bump r₀ j X) * H (bump r₀ j X) := by
    intro X; rw [fyWeight_bump]
  refine Finset.sum_bij_ne_zero (fun X _ _ => bump r₀ j X) ?_ ?_ ?_ ?_
  · intro X hX _
    rw [mem_rowTables] at hX ⊢
    intro r
    rw [rowSum_bump, hX r, hm r]
  · intro X₁ _ _ X₂ _ _ h
    exact bump_injective r₀ j h
  · intro Y hY hne
    have hpos : Y r₀ j ≠ 0 := by
      intro h0; apply hne; simp [h0]
    let X : Table R n := fun r' j' => Y r' j' - if r₀ = r' ∧ j = j' then 1 else 0
    have hXY : bump r₀ j X = Y := by
      funext r' j'
      simp only [bump, X]
      split_ifs with hcell
      · obtain ⟨rfl, rfl⟩ := hcell; omega
      · simp
    refine ⟨X, ?_, ?_, hXY⟩
    · rw [mem_rowTables] at hY ⊢
      intro r
      have hr := hY r
      rw [← hXY, rowSum_bump, hm r] at hr
      omega
    · rw [hval, hXY]; exact hne
  · intro X _ _
    exact hval X

/-- **Multinomial expansion by rows.** Balls labelled by rows are placed in columns, ball `e`
going to column `j` with weight `c (ρ e) j`. Grouping the assignments by the table of the balls
gives the Fisher–Yates weights of all tables whose row sums are the numbers of balls of each
row. This is the expansion of `∏ r, (∑ j, c r j * z j) ^ m r` in two ways. -/
theorem sum_assignments_eq_sum_rowTables {R n : ℕ} (c : Fin R → Fin n → ℝ) :
    ∀ (M : ℕ) (ρ : Fin M → Fin R) (G : Table R n → ℝ),
      ∑ a : Fin M → Fin n, (∏ e, c (ρ e) (a e)) * G (ballTable ρ a) =
        ∑ X ∈ rowTables (rowCount ρ),
          (∏ r, ((rowCount ρ r).factorial : ℝ)) * fyWeight c X * G X := by
  intro M
  induction M with
  | zero =>
    intro ρ G
    have hrc : rowCount ρ = fun _ => 0 := by funext r; simp [rowCount]
    have hrt : rowTables (R := R) (n := n) (fun _ => 0) = {0} := by
      ext X
      rw [mem_rowTables, Finset.mem_singleton]
      constructor
      · intro h0
        funext r j
        exact Finset.sum_eq_zero_iff.mp (h0 r) j (Finset.mem_univ j)
      · rintro rfl r; simp
    have hbt : ∀ a : Fin 0 → Fin n, ballTable ρ a = 0 := by
      intro a; funext r j; simp [ballTable]
    rw [hrc, hrt, Finset.sum_singleton]
    simp [hbt, fyWeight]
  | succ M ih =>
    intro ρ G
    have hrc : ∀ r, rowCount ρ r = rowCount (fun e => ρ e.succ) r + if ρ 0 = r then 1 else 0 := by
      intro r; simp only [rowCount, Fin.sum_univ_succ]; omega
    have hbt : ∀ (j : Fin n) (a' : Fin M → Fin n),
        ballTable ρ (Fin.cons j a') = bump (ρ 0) j (ballTable (fun e => ρ e.succ) a') := by
      intro j a'; funext r j'
      simp only [ballTable, bump, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; omega
    have hL : ∑ a : Fin (M + 1) → Fin n, (∏ e, c (ρ e) (a e)) * G (ballTable ρ a) =
        ∑ j : Fin n, ∑ X ∈ rowTables (rowCount fun e => ρ e.succ),
          (∏ r, ((rowCount (fun e => ρ e.succ) r).factorial : ℝ)) *
            (c (ρ 0) j * fyWeight c X * G (bump (ρ 0) j X)) := by
      rw [← (Fin.consEquiv fun _ : Fin (M + 1) => Fin n).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := ih (fun e => ρ e.succ) (fun X => c (ρ 0) j * G (bump (ρ 0) j X))
      calc ∑ a' : Fin M → Fin n,
              (∏ e, c (ρ e) ((Fin.consEquiv fun _ : Fin (M + 1) => Fin n) (j, a') e)) *
              G (ballTable ρ ((Fin.consEquiv fun _ : Fin (M + 1) => Fin n) (j, a')))
          = ∑ a' : Fin M → Fin n, (∏ e, c (ρ e.succ) (a' e)) *
              (c (ρ 0) j * G (bump (ρ 0) j (ballTable (fun e => ρ e.succ) a'))) := by
            refine Finset.sum_congr rfl fun a' _ => ?_
            simp only [Fin.consEquiv_apply, hbt, Fin.prod_univ_succ, Fin.cons_zero,
              Fin.cons_succ]
            ring
        _ = _ := by
            rw [hj]
            refine Finset.sum_congr rfl fun X _ => ?_
            ring
    have hK : (∏ r, ((rowCount ρ r).factorial : ℝ)) =
        ((rowCount (fun e => ρ e.succ) (ρ 0) : ℝ) + 1) *
          ∏ r, ((rowCount (fun e => ρ e.succ) r).factorial : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (ρ 0)),
        ← Finset.mul_prod_erase Finset.univ
          (fun r => ((rowCount (fun e => ρ e.succ) r).factorial : ℝ)) (Finset.mem_univ (ρ 0))]
      have hrest : ∏ r ∈ Finset.univ.erase (ρ 0), ((rowCount ρ r).factorial : ℝ) =
          ∏ r ∈ Finset.univ.erase (ρ 0), ((rowCount (fun e => ρ e.succ) r).factorial : ℝ) := by
        refine Finset.prod_congr rfl fun r hr => ?_
        have hne : ρ 0 ≠ r := (Finset.ne_of_mem_erase hr).symm
        rw [hrc r]; simp [hne]
      rw [hrest, hrc (ρ 0)]
      simp only [ite_true, Nat.factorial_succ]
      push_cast
      ring
    have hR : ∀ Y ∈ rowTables (R := R) (n := n) (rowCount ρ),
        (∏ r, ((rowCount ρ r).factorial : ℝ)) * fyWeight c Y * G Y =
          ∑ j : Fin n, (∏ r, ((rowCount (fun e => ρ e.succ) r).factorial : ℝ)) *
            ((Y (ρ 0) j : ℝ) * fyWeight c Y * G Y) := by
      intro Y hY
      have hrow := mem_rowTables.mp hY (ρ 0)
      rw [hrc (ρ 0)] at hrow
      simp only [ite_true] at hrow
      have hrow' : (∑ j : Fin n, (Y (ρ 0) j : ℝ)) =
          (rowCount (fun e => ρ e.succ) (ρ 0) : ℝ) + 1 := by
        exact_mod_cast hrow
      rw [hK, ← hrow', ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]
      ring
    rw [hL, (Finset.sum_congr rfl hR).trans Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    exact sum_rowTables_bump c _ _ (ρ 0) j hrc G

/-- The occupancies of the balls are the column sums of their table. -/
lemma sum_ballTable_eq_occupancy {M R n : ℕ} (ρ : Fin M → Fin R) (a : Fin M → Fin n)
    (j : Fin n) : ∑ r : Fin R, ballTable ρ a r j = occupancy a j := by
  simp only [occupancy, ballTable, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hj : a e = j <;> simp [hj]

/-- Every vector of row sizes is the vector of row counts of some labelling of balls. -/
lemma exists_labels {R : ℕ} (m : Fin R → ℕ) :
    ∃ (M : ℕ) (ρ : Fin M → Fin R), rowCount ρ = m := by
  refine ⟨∑ r, m r, fun e => (finSigmaFinEquiv.symm e).1, ?_⟩
  funext r
  unfold rowCount
  rw [← finSigmaFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single r]
  · simp
  · intro r' _ hne; simp [hne]
  · simp

/-! ## Removing one row -/

/-- The Fisher–Yates weight is the factor of row `r₀` times the weight of the other rows. -/
lemma fyWeight_eq_row_mul {R n : ℕ} (c : Fin R → Fin n → ℝ) (X : Table R n) (r₀ : Fin R) :
    fyWeight c X = (∏ j, c r₀ j ^ X r₀ j / ((X r₀ j).factorial : ℝ)) *
      fyWeight c (Function.update X r₀ 0) := by
  have hrest : ∏ r ∈ Finset.univ.erase r₀, ∏ j : Fin n,
        c r j ^ Function.update X r₀ 0 r j / ((Function.update X r₀ 0 r j).factorial : ℝ) =
      ∏ r ∈ Finset.univ.erase r₀, ∏ j : Fin n, c r j ^ X r j / ((X r j).factorial : ℝ) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  have hzero : ∏ j : Fin n, c r₀ j ^ Function.update X r₀ 0 r₀ j /
      ((Function.update X r₀ 0 r₀ j).factorial : ℝ) = 1 := by
    simp
  unfold fyWeight
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
    ← Finset.mul_prod_erase Finset.univ (fun r => ∏ j : Fin n,
      c r j ^ Function.update X r₀ 0 r j / ((Function.update X r₀ 0 r j).factorial : ℝ))
      (Finset.mem_univ r₀), hrest, hzero, one_mul]

lemma colSum_update {R n : ℕ} (X : Table R n) (r₀ : Fin R) (x : Fin n → ℕ) (j : Fin n) :
    ∑ r, Function.update X r₀ x r j = x j + ∑ r, Function.update X r₀ 0 r j := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀),
    ← Finset.add_sum_erase Finset.univ (fun r => Function.update X r₀ 0 r j)
      (Finset.mem_univ r₀)]
  simp only [Function.update_self, Pi.zero_apply, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hr),
    Function.update_of_ne (Finset.ne_of_mem_erase hr)]

lemma sum_update_zero {R : ℕ} (m : Fin R → ℕ) (r₀ : Fin R) :
    m r₀ + ∑ r, Function.update m r₀ 0 r = ∑ r, m r := by
  rw [← Finset.add_sum_erase Finset.univ m (Finset.mem_univ r₀),
    ← Finset.add_sum_erase Finset.univ (Function.update m r₀ 0) (Finset.mem_univ r₀)]
  simp only [Function.update_self, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]

/-- A table with row sums `m` and column sums `h` is its row `r₀` together with a table with
row `r₀` empty; the row `r₀` is recovered as `h` minus the column sums of the other rows. -/
lemma sum_validTables_eq_sum_rowTables {R n : ℕ} (m : Fin R → ℕ) (h : Fin n → ℕ)
    (c : Fin R → Fin n → ℝ) (r₀ : Fin R) (hsum : ∑ r, m r = ∑ j, h j) (Φ : Counts n → ℝ) :
    ∑ X ∈ validTables m h, fyWeight c X * Φ (X r₀) =
      ∑ Y ∈ rowTables (Function.update m r₀ 0),
        fyWeight c Y * ((∏ j, if ∑ r, Y r j ≤ h j then
            c r₀ j ^ (h j - ∑ r, Y r j) / ((h j - ∑ r, Y r j).factorial : ℝ) else 0) *
          Φ (fun j => h j - ∑ r, Y r j)) := by
  have hcol : ∀ X ∈ validTables m h, ∀ j, X r₀ j + ∑ r, Function.update X r₀ 0 r j = h j := by
    intro X hX j
    have hc := colSum_update X r₀ (X r₀) j
    rw [Function.update_eq_self] at hc
    rw [← hc]
    exact (mem_validTables.mp hX).2 j
  have hval : ∀ X ∈ validTables m h, fyWeight c X * Φ (X r₀) =
      fyWeight c (Function.update X r₀ 0) *
        ((∏ j, if ∑ r, Function.update X r₀ 0 r j ≤ h j then
            c r₀ j ^ (h j - ∑ r, Function.update X r₀ 0 r j) /
              ((h j - ∑ r, Function.update X r₀ 0 r j).factorial : ℝ) else 0) *
          Φ (fun j => h j - ∑ r, Function.update X r₀ 0 r j)) := by
    intro X hX
    have hc := hcol X hX
    have h1 : ∀ j, ∑ r, Function.update X r₀ 0 r j ≤ h j := fun j => by have := hc j; omega
    have h2 : ∀ j, h j - ∑ r, Function.update X r₀ 0 r j = X r₀ j := fun j => by
      have := hc j; omega
    simp only [h1, h2, ite_true]
    rw [fyWeight_eq_row_mul c X r₀]
    ring
  refine Finset.sum_bij_ne_zero (fun X _ _ => Function.update X r₀ 0) ?_ ?_ ?_ ?_
  · intro X hX _
    rw [mem_rowTables]
    intro r
    by_cases hr : r = r₀
    · subst hr; simp
    · simp [Function.update_of_ne hr, (mem_validTables.mp hX).1 r]
  · intro X₁ h₁ _ X₂ h₂ _ heq
    funext r j
    by_cases hr : r = r₀
    · subst hr
      have e1 := hcol X₁ h₁ j
      have e2 := hcol X₂ h₂ j
      rw [heq] at e1
      omega
    · have := congrFun (congrFun heq r) j
      simpa [Function.update_of_ne hr] using this
  · intro Y hY hne
    have hrows := mem_rowTables.mp hY
    have hY0 : Y r₀ = 0 := by
      funext j
      have h0 := hrows r₀
      rw [Function.update_self] at h0
      exact Finset.sum_eq_zero_iff.mp h0 j (Finset.mem_univ j)
    have hYY : Function.update Y r₀ 0 = Y := by
      rw [← hY0]; exact Function.update_eq_self r₀ Y
    have hle : ∀ j, ∑ r, Y r j ≤ h j := by
      by_contra hcon
      obtain ⟨j, hj⟩ := not_forall.mp hcon
      apply hne
      have hzero : (∏ j, if ∑ r, Y r j ≤ h j then
          c r₀ j ^ (h j - ∑ r, Y r j) / ((h j - ∑ r, Y r j).factorial : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
      rw [hzero, zero_mul, mul_zero]
    have hXY : Function.update (Function.update Y r₀ fun j => h j - ∑ r, Y r j) r₀ 0 = Y := by
      rw [Function.update_idem, hYY]
    have hX : Function.update Y r₀ (fun j => h j - ∑ r, Y r j) ∈ validTables m h := by
      rw [mem_validTables]
      constructor
      · intro r
        by_cases hr : r = r₀
        · subst hr
          simp only [Function.update_self]
          have h1 : ∑ j, (h j - ∑ r, Y r j) + ∑ j, ∑ r, Y r j = ∑ j, h j := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hle j)
          have h2 : ∑ j, ∑ r', Y r' j = ∑ r', Function.update m r 0 r' := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r' _ => hrows r'
          have h3 := sum_update_zero m r
          omega
        · have hr' := hrows r
          rw [Function.update_of_ne hr] at hr'
          rw [Function.update_of_ne hr]
          exact hr'
      · intro j
        rw [colSum_update, hYY]
        exact Nat.sub_add_cancel (hle j)
    refine ⟨_, hX, ?_, hXY⟩
    rw [hval _ hX, hXY]
    exact hne
  · intro X hX _
    exact hval X hX

/-! ## Negative association of a row -/

/-- The tests `k ↦ -f (h - k)` are again local and nondecreasing. -/
lemma localTest_neg_reflect {n : ℕ} {I : Finset (Fin n)} {f : Counts n → ℝ}
    (hf : localTest I f) (h : Fin n → ℕ) :
    localTest I (fun k : Counts n => -f (fun j => h j - k j)) := by
  refine ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩
  · exact neg_le_neg (hf.1 fun j => Nat.sub_le_sub_left (hxy j) (h j))
  · exact congrArg Neg.neg (hf.2 _ _ fun j hj => by rw [hxy j hj])

/-- The occupancy tilt that carries the factor of the removed row is `Ordered`. -/
lemma ordered_reflected_tilt (q : ℝ) (hq : 0 ≤ q) (H : ℕ) {u : ℕ → ℝ} (hu0 : ∀ k, 0 ≤ u k)
    (hu : Ordered u) :
    Ordered (fun k => if k ≤ H then
      q ^ (H - k) * (1 / ((H - k).factorial : ℝ)) * u (H - k) else 0) :=
  ordered_rev_trunc
    (h := fun i => q ^ i * (1 / (i.factorial : ℝ)) * u i)
    (fun i => mul_nonneg (mul_nonneg (pow_nonneg hq i) (by positivity)) (hu0 i))
    (ordered_mul (fun i => mul_nonneg (pow_nonneg hq i) (by positivity)) hu0
      (ordered_mul (fun i => pow_nonneg hq i) (fun _ => by positivity) (ordered_pow q)
        ordered_inv_factorial) hu) H

/-- **Rows of weighted Fisher–Yates contingency tables are negatively associated.**
Rows of weighted Fisher–Yates contingency tables with fixed margins are negatively
associated, also after reweighting by a product of log-concave (`Ordered`) functions of the
entries of that row. -/
theorem fisher_yates_row_NA {R n : ℕ} (m : Fin R → ℕ) (h : Fin n → ℕ)
    (c : Fin R → Fin n → ℝ) (hc : ∀ r j, 0 ≤ c r j) (r₀ : Fin R)
    (u : Fin n → ℕ → ℝ) (hu0 : ∀ j k, 0 ≤ u j k) (hu : ∀ j, Ordered (u j))
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    (∑ X ∈ validTables m h, fyWeight c X * ∏ j, u j (X r₀ j)) *
        (∑ X ∈ validTables m h, fyWeight c X * (∏ j, u j (X r₀ j)) * (f (X r₀) * g (X r₀))) ≤
      (∑ X ∈ validTables m h, fyWeight c X * (∏ j, u j (X r₀ j)) * f (X r₀)) *
        (∑ X ∈ validTables m h, fyWeight c X * (∏ j, u j (X r₀ j)) * g (X r₀)) := by
  by_cases hsum : ∑ r, m r = ∑ j, h j
  swap
  · have hempty : validTables m h = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun X hX => hsum ?_
      obtain ⟨hr, hcn⟩ := mem_validTables.mp hX
      calc ∑ r, m r = ∑ r, ∑ j, X r j := Finset.sum_congr rfl fun r _ => (hr r).symm
        _ = ∑ j, ∑ r, X r j := Finset.sum_comm
        _ = ∑ j, h j := Finset.sum_congr rfl fun j _ => hcn j
    simp [hempty]
  obtain ⟨M, ρ, hρ⟩ := exists_labels (Function.update m r₀ 0)
  have hK : (0 : ℝ) < ∏ r, ((Function.update m r₀ 0 r).factorial : ℝ) :=
    Finset.prod_pos fun r _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  let p : Fin M → Fin n → ℝ := fun e j => c (ρ e) j
  let w : Fin n → ℕ → ℝ := fun j k => if k ≤ h j then
    c r₀ j ^ (h j - k) * (1 / ((h j - k).factorial : ℝ)) * u j (h j - k) else 0
  have hw0 : ∀ j k, 0 ≤ w j k := by
    intro j k
    simp only [w]
    split_ifs
    · exact mul_nonneg (mul_nonneg (pow_nonneg (hc r₀ j) _) (by positivity)) (hu0 j _)
    · exact le_rfl
  have hw : ∀ j, Ordered (w j) := fun j =>
    ordered_reflected_tilt (c r₀ j) (hc r₀ j) (h j) (hu0 j) (hu j)
  -- The row `r₀` under the tilted Fisher–Yates weight is `h - B` under the tilted urn weight.
  have key : ∀ F : Counts n → ℝ,
      ∑ a : Fin M → Fin n, mass p w a * F (fun j => h j - occupancy a j) =
        (∏ r, ((Function.update m r₀ 0 r).factorial : ℝ)) *
          ∑ X ∈ validTables m h, fyWeight c X * (∏ j, u j (X r₀ j)) * F (X r₀) := by
    intro F
    have hT := sum_assignments_eq_sum_rowTables c M ρ (fun Y =>
      (∏ j, if ∑ r, Y r j ≤ h j then
          c r₀ j ^ (h j - ∑ r, Y r j) / ((h j - ∑ r, Y r j).factorial : ℝ) else 0) *
        ((∏ j, u j (h j - ∑ r, Y r j)) * F (fun j => h j - ∑ r, Y r j)))
    have hV := sum_validTables_eq_sum_rowTables m h c r₀ hsum (fun x => (∏ j, u j (x j)) * F x)
    rw [hρ] at hT
    simp only [sum_ballTable_eq_occupancy] at hT
    have hmass : ∀ a : Fin M → Fin n, mass p w a * F (fun j => h j - occupancy a j) =
        (∏ e, c (ρ e) (a e)) *
          ((∏ j, if occupancy a j ≤ h j then
              c r₀ j ^ (h j - occupancy a j) / ((h j - occupancy a j).factorial : ℝ) else 0) *
            ((∏ j, u j (h j - occupancy a j)) * F (fun j => h j - occupancy a j))) := by
      intro a
      have hprod : ∏ j, w j (occupancy a j) =
          (∏ j, if occupancy a j ≤ h j then
              c r₀ j ^ (h j - occupancy a j) / ((h j - occupancy a j).factorial : ℝ) else 0) *
            ∏ j, u j (h j - occupancy a j) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp only [w]
        split_ifs <;> ring
      simp only [mass, p, hprod]
      ring
    have hV' : ∑ X ∈ validTables m h, fyWeight c X * (∏ j, u j (X r₀ j)) * F (X r₀) =
        ∑ X ∈ validTables m h, fyWeight c X * ((∏ j, u j (X r₀ j)) * F (X r₀)) :=
      Finset.sum_congr rfl fun X _ => mul_assoc _ _ _
    beta_reduce at hV
    rw [Finset.sum_congr rfl fun a _ => hmass a, hT, hV', hV, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    ring
  have hna := tilted_count_NA M n p (fun e j => hc (ρ e) j) w hw0 hw I J hIJ
    (fun k => -f (fun j => h j - k j)) (fun k => -g (fun j => h j - k j))
    (localTest_neg_reflect hf h) (localTest_neg_reflect hg h)
  simp only [negCov, Function.comp_apply, neg_mul, mul_neg, neg_neg,
    Finset.sum_neg_distrib] at hna
  have k1 := key (fun _ => 1)
  have k2 := key (fun x => f x * g x)
  have k3 := key f
  have k4 := key g
  simp only [mul_one] at k1
  rw [k1, k2, k3, k4] at hna
  generalize (∏ r, ((Function.update m r₀ 0 r).factorial : ℝ)) = K at hK hna
  have hKK : 0 < K * K := mul_pos hK hK
  refine le_of_mul_le_mul_left ?_ hKK
  linarith

/-! ## Columns, by transposition -/

lemma fyWeight_transpose {R n : ℕ} (c : Fin R → Fin n → ℝ) (Y : Table n R) :
    fyWeight c (fun r j => Y j r) = fyWeight (fun j r => c r j) Y := by
  unfold fyWeight
  rw [Finset.prod_comm]

lemma sum_validTables_transpose {R n : ℕ} (m : Fin R → ℕ) (h : Fin n → ℕ)
    (Θ : Table R n → ℝ) :
    ∑ X ∈ validTables m h, Θ X = ∑ Y ∈ validTables h m, Θ (fun r j => Y j r) := by
  refine Finset.sum_nbij' (fun X j r => X r j) (fun Y r j => Y j r) ?_ ?_ ?_ ?_ ?_
  · intro X hX; rw [mem_validTables] at hX ⊢; exact ⟨hX.2, hX.1⟩
  · intro Y hY; rw [mem_validTables] at hY ⊢; exact ⟨hY.2, hY.1⟩
  · intro X _; rfl
  · intro Y _; rfl
  · intro X _; rfl

/-- **Columns of weighted Fisher–Yates contingency tables are negatively associated**, also
after reweighting by a product of log-concave (`Ordered`) functions of the entries of that
column. -/
theorem fisher_yates_col_NA {R n : ℕ} (m : Fin R → ℕ) (h : Fin n → ℕ)
    (c : Fin R → Fin n → ℝ) (hc : ∀ r j, 0 ≤ c r j) (j₀ : Fin n)
    (u : Fin R → ℕ → ℝ) (hu0 : ∀ r k, 0 ≤ u r k) (hu : ∀ r, Ordered (u r))
    (I J : Finset (Fin R)) (hIJ : Disjoint I J)
    (f g : Counts R → ℝ) (hf : localTest I f) (hg : localTest J g) :
    (∑ X ∈ validTables m h, fyWeight c X * ∏ r, u r (X r j₀)) *
        (∑ X ∈ validTables m h, fyWeight c X * (∏ r, u r (X r j₀)) *
          (f (fun r => X r j₀) * g (fun r => X r j₀))) ≤
      (∑ X ∈ validTables m h, fyWeight c X * (∏ r, u r (X r j₀)) * f (fun r => X r j₀)) *
        (∑ X ∈ validTables m h, fyWeight c X * (∏ r, u r (X r j₀)) * g (fun r => X r j₀)) := by
  have htr := fisher_yates_row_NA h m (fun j r => c r j) (fun j r => hc r j) j₀ u hu0 hu
    I J hIJ f g hf hg
  rw [sum_validTables_transpose m h, sum_validTables_transpose m h,
    sum_validTables_transpose m h, sum_validTables_transpose m h]
  simp only [fyWeight_transpose]
  exact htr

/-! ## Interval reports of a row -/

/-- Fixing the report of a count preserves `Ordered`. -/
lemma ordered_fixed_report {q : ℕ → ℝ} (hq : Ordered q) (hq0 : ∀ k, 0 ≤ q k)
    {b : ℕ → ℕ} (hb : Monotone b) (v : ℕ) :
    Ordered (fun k => if b k = v then q k else 0) := by
  intro i j hij
  by_cases hi : b i = v <;> by_cases hj : b (j + 1) = v
  · have hmid (k : ℕ) (hik : i ≤ k) (hkj : k ≤ j + 1) : b k = v :=
      le_antisymm (hj ▸ hb hkj) (hi ▸ hb hik)
    simpa only [hi, hj, hmid (i + 1) (by omega) (by omega), hmid j hij (by omega), ite_true]
      using hq i j hij
  all_goals
    simp only [hi, hj, ite_true, ite_false, zero_mul, mul_zero]
    exact mul_nonneg (by split <;> simp [hq0]) (by split <;> simp [hq0])

lemma restrictBins_nonneg {n : ℕ} {u : Fin n → ℕ → ℝ} (hu0 : ∀ j k, 0 ≤ u j k)
    (b : Fin n → ℕ → ℕ) (C : Finset (Fin n)) (v : Counts n) (j : Fin n) (k : ℕ) :
    0 ≤ restrictBins u b C v j k := by
  by_cases hj : j ∈ C <;> by_cases he : b j k = v j <;> simp [restrictBins, hj, he, hu0]

lemma restrictBins_ordered {n : ℕ} {u : Fin n → ℕ → ℝ} (hu0 : ∀ j k, 0 ≤ u j k)
    (hu : ∀ j, Ordered (u j)) {b : Fin n → ℕ → ℕ} (hb : ∀ j, Monotone (b j))
    (C : Finset (Fin n)) (v : Counts n) (j : Fin n) : Ordered (restrictBins u b C v j) := by
  change Ordered (fun k => restrictBins u b C v j k)
  by_cases hj : j ∈ C
  · simpa only [restrictBins, hj, ite_true] using ordered_fixed_report (hu j) (hu0 j) (hb j) (v j)
  · simpa only [restrictBins, hj, ite_false] using hu j

lemma localTest_report {n : ℕ} {I : Finset (Fin n)} {f : Counts n → ℝ}
    (hf : localTest I f) {b : Fin n → ℕ → ℕ} (hb : ∀ j, Monotone (b j)) :
    localTest I (f ∘ report b) :=
  ⟨fun _ _ hxy => hf.1 fun j => hb j (hxy j), fun _ _ hxy =>
    hf.2 _ _ fun j hj => congrArg (b j) (hxy j hj)⟩

/-- **Interval reports of a row, with tilts.** Monotone reports `b j (X r₀ j)` of the entries
of a row are negatively associated given the reports of the entries in `C`, also after
reweighting by a product of log-concave (`Ordered`) functions of the entries of that row. This
is `MathlibProblems.CompetingUrns.IntervalReportsCNA.statement` for a row of a Fisher–Yates
table in place of the occupancies of independent balls. -/
theorem fisher_yates_row_reports_tilted {R n : ℕ} (m : Fin R → ℕ) (h : Fin n → ℕ)
    (c : Fin R → Fin n → ℝ) (hc : ∀ r j, 0 ≤ c r j) (r₀ : Fin R)
    (u : Fin n → ℕ → ℝ) (hu0 : ∀ j k, 0 ≤ u j k) (hu : ∀ j, Ordered (u j))
    (b : Fin n → ℕ → ℕ) (hb : ∀ j, Monotone (b j))
    (C I J : Finset (Fin n)) (v : Counts n) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    (∑ X ∈ validTables m h, fyWeight c X * ∏ j, restrictBins u b C v j (X r₀ j)) *
        (∑ X ∈ validTables m h, fyWeight c X * (∏ j, restrictBins u b C v j (X r₀ j)) *
          (f (report b (X r₀)) * g (report b (X r₀)))) ≤
      (∑ X ∈ validTables m h, fyWeight c X * (∏ j, restrictBins u b C v j (X r₀ j)) *
          f (report b (X r₀))) *
        (∑ X ∈ validTables m h, fyWeight c X * (∏ j, restrictBins u b C v j (X r₀ j)) *
          g (report b (X r₀))) :=
  fisher_yates_row_NA m h c hc r₀ (restrictBins u b C v) (restrictBins_nonneg hu0 b C v)
    (restrictBins_ordered hu0 hu hb C v) I J hIJ (f ∘ report b) (g ∘ report b)
    (localTest_report hf hb) (localTest_report hg hb)

/-- **Interval reports of a row.** For nondecreasing maps `b j`, the reports `b j (X r₀ j)` of
the entries of a row of a weighted Fisher–Yates contingency table are conditionally negatively
associated: for every set `C` of columns and all values `v`, on the event that
`b j (X r₀ j) = v j` for all `j ∈ C`, nondecreasing functions of disjoint sets of reports are
negatively correlated. The conditioning event is the product of indicators in the weight. -/
theorem fisher_yates_row_reports {R n : ℕ} (m : Fin R → ℕ) (h : Fin n → ℕ)
    (c : Fin R → Fin n → ℝ) (hc : ∀ r j, 0 ≤ c r j) (r₀ : Fin R)
    (b : Fin n → ℕ → ℕ) (hb : ∀ j, Monotone (b j))
    (C I J : Finset (Fin n)) (v : Counts n) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    (∑ X ∈ validTables m h,
        fyWeight c X * ∏ j, (if j ∈ C then (if b j (X r₀ j) = v j then (1 : ℝ) else 0) else 1)) *
      (∑ X ∈ validTables m h,
        fyWeight c X * (∏ j, (if j ∈ C then (if b j (X r₀ j) = v j then (1 : ℝ) else 0) else 1)) *
          (f (report b (X r₀)) * g (report b (X r₀)))) ≤
    (∑ X ∈ validTables m h,
        fyWeight c X * (∏ j, (if j ∈ C then (if b j (X r₀ j) = v j then (1 : ℝ) else 0) else 1)) *
          f (report b (X r₀))) *
      (∑ X ∈ validTables m h,
        fyWeight c X * (∏ j, (if j ∈ C then (if b j (X r₀ j) = v j then (1 : ℝ) else 0) else 1)) *
          g (report b (X r₀))) :=
  fisher_yates_row_reports_tilted m h c hc r₀ (fun _ _ => 1) (fun _ _ => zero_le_one)
    (fun _ => ordered_const 1) b hb C I J v hIJ f g hf hg

/-- **Interval reports of a column.** For nondecreasing maps `b r`, the reports
`b r (X r j₀)` of the entries of a column of a weighted Fisher–Yates contingency table are
conditionally negatively associated: for every set `C` of rows and all values `v`, on the event
that `b r (X r j₀) = v r` for all `r ∈ C`, nondecreasing functions of disjoint sets of reports
are negatively correlated. The conditioning event is the product of indicators in the weight. -/
theorem fisher_yates_col_reports {R n : ℕ} (m : Fin R → ℕ) (h : Fin n → ℕ)
    (c : Fin R → Fin n → ℝ) (hc : ∀ r j, 0 ≤ c r j) (j₀ : Fin n)
    (b : Fin R → ℕ → ℕ) (hb : ∀ r, Monotone (b r))
    (C I J : Finset (Fin R)) (v : Counts R) (hIJ : Disjoint I J)
    (f g : Counts R → ℝ) (hf : localTest I f) (hg : localTest J g) :
    (∑ X ∈ validTables m h,
        fyWeight c X * ∏ r, (if r ∈ C then (if b r (X r j₀) = v r then (1 : ℝ) else 0) else 1)) *
      (∑ X ∈ validTables m h,
        fyWeight c X * (∏ r, (if r ∈ C then (if b r (X r j₀) = v r then (1 : ℝ) else 0) else 1)) *
          (f (report b (fun r => X r j₀)) * g (report b (fun r => X r j₀)))) ≤
    (∑ X ∈ validTables m h,
        fyWeight c X * (∏ r, (if r ∈ C then (if b r (X r j₀) = v r then (1 : ℝ) else 0) else 1)) *
          f (report b (fun r => X r j₀))) *
      (∑ X ∈ validTables m h,
        fyWeight c X * (∏ r, (if r ∈ C then (if b r (X r j₀) = v r then (1 : ℝ) else 0) else 1)) *
          g (report b (fun r => X r j₀))) :=
  fisher_yates_col_NA m h c hc j₀ (restrictBins (fun _ _ => 1) b C v)
    (restrictBins_nonneg (fun _ _ => zero_le_one) b C v)
    (restrictBins_ordered (fun _ _ => zero_le_one) (fun _ => ordered_const 1) hb C v)
    I J hIJ (f ∘ report b) (g ∘ report b) (localTest_report hf hb) (localTest_report hg hb)

end IntervalUrns.ContingencyRowNA
