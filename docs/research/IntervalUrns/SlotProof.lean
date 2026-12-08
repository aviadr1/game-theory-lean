module

public import research.IntervalUrns.LorentzianULC
public import research.IntervalUrns.SlotPinning
public import research.IntervalUrns.IntervalTheorem
public import MathlibSolutions.FiniteOrder.WeightedTest

open scoped BigOperators

section PrivateSlotProof

open IntervalUrns IntervalUrns.FederMihail

/-- Falling factorial `n * (n - 1) * ... * (n - r + 1)`. -/
private def falling (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => falling n r * (n - r)

private lemma falling_mul_factorial {n r : ℕ} (hr : r ≤ n) :
    falling n r * (n - r).factorial = n.factorial := by
  induction r with
  | zero => simp [falling]
  | succ r ih =>
    have hsub : n - r = (n - (r + 1)) + 1 := by omega
    calc falling n (r + 1) * (n - (r + 1)).factorial
        = falling n r * ((n - (r + 1) + 1) * (n - (r + 1)).factorial) := by
          simp only [falling, ← hsub]; ring
      _ = falling n r * (n - r).factorial := by
          rw [← Nat.factorial_succ, ← hsub]
      _ = n.factorial := ih (by omega)

private lemma falling_eq_zero_of_lt {n r : ℕ} (h : n < r) : falling n r = 0 := by
  induction r with
  | zero => omega
  | succ r ih =>
    simp only [falling]
    by_cases hlt : n < r
    · rw [ih hlt, zero_mul]
    · have heq : n = r := by omega
      simp [heq]

private lemma falling_choose_identity {m a d F y : ℕ} (hsum : a + d + F = m) (hy : y ≤ F) :
    falling (a + y) a * falling (m - (a + y)) d * m.choose (a + y) * F.factorial =
    m.factorial * F.choose y := by
  have hpos : 0 < y.factorial * (F - y).factorial :=
    Nat.mul_pos (Nat.factorial_pos y) (Nat.factorial_pos (F - y))
  apply Nat.eq_of_mul_eq_mul_right hpos
  have hf1 : falling (a + y) a * y.factorial = (a + y).factorial := by
    simpa [Nat.add_sub_cancel_left] using falling_mul_factorial (n := a + y) (r := a) (by omega)
  have hf2 : falling (m - (a + y)) d * (F - y).factorial = (m - (a + y)).factorial := by
    have hsub : m - (a + y) - d = F - y := by omega
    simpa [hsub] using falling_mul_factorial (n := m - (a + y)) (r := d) (by omega)
  have hch_m : m.choose (a + y) * (a + y).factorial * (m - (a + y)).factorial = m.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega : a + y ≤ m)
  have hch_F : F.choose y * y.factorial * (F - y).factorial = F.factorial :=
    Nat.choose_mul_factorial_mul_factorial hy
  calc falling (a + y) a * falling (m - (a + y)) d * m.choose (a + y) * F.factorial *
        (y.factorial * (F - y).factorial)
      = m.choose (a + y) * (falling (a + y) a * y.factorial) *
        (falling (m - (a + y)) d * (F - y).factorial) * F.factorial := by ring
    _ = (m.choose (a + y) * (a + y).factorial * (m - (a + y)).factorial) * F.factorial := by
        rw [hf1, hf2]
    _ = m.factorial * F.factorial := by rw [hch_m]
    _ = m.factorial * (F.choose y * y.factorial * (F - y).factorial) := by rw [hch_F]
    _ = m.factorial * F.choose y * (y.factorial * (F - y).factorial) := by ring

private lemma fixedBits_add_freeSlots {m n : ℕ} (S : Finset (Slots m n))
    (v : Slots m n → Bool) (u : Fin n) :
    fixedBits S v u true + fixedBits S v u false + (freeSlots S u).card = m := by
  unfold fixedBits freeSlots
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (p := fun t => (u, t) ∈ S)
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  let U := Finset.univ.filter (fun t : Fin m => (u, t) ∉ S)
  have h2 := Finset.card_filter_add_card_filter_not (s := U) (p := fun t => v (u, t) = true)
  have ht : U.filter (fun t => v (u, t) = true) =
      Finset.univ.filter (fun t => (u, t) ∉ S ∧ v (u, t) = true) := by
    ext t; simp [U]
  have hf : U.filter (fun t => ¬(v (u, t) = true)) =
      Finset.univ.filter (fun t => (u, t) ∉ S ∧ v (u, t) = false) := by
    ext t; simp [U]
  rw [ht, hf] at h2
  dsimp only [U] at h2
  omega

private lemma freeSlots_erase_other {m n : ℕ} (S : Finset (Slots m n))
    {u u' : Fin n} (hne : u ≠ u') (s : Fin m) :
    freeSlots (S.erase (u, s)) u' = freeSlots S u' := by
  ext t
  simp only [freeSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨fun h' => hne (Prod.mk.inj h').1.symm, h⟩

private lemma fixedBits_erase_other {m n : ℕ} (S : Finset (Slots m n)) (v : Slots m n → Bool)
    {u u' : Fin n} (hne : u ≠ u') (s : Fin m) (b c : Bool) :
    fixedBits (S.erase (u, s)) (Function.update v (u, s) b) u' c = fixedBits S v u' c := by
  unfold fixedBits
  congr 1
  ext t
  have hpair : (u', t) ≠ (u, s) := fun h => hne (Prod.mk.inj h).1.symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    Function.update_of_ne hpair, not_and_or, not_ne_iff]
  simp [hpair]

private lemma freeSlots_erase_same {m n : ℕ} (S : Finset (Slots m n))
    (u : Fin n) (s : Fin m) (hs : (u, s) ∈ S) :
    (freeSlots (S.erase (u, s)) u).card + 1 = (freeSlots S u).card := by
  have heq : freeSlots (S.erase (u, s)) u = (freeSlots S u).erase s := by
    ext t
    simp [freeSlots, Prod.mk.injEq]
  rw [heq]
  have hmem : s ∈ freeSlots S u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
  exact Finset.card_erase_add_one hmem

private lemma fixedBits_erase_same {m n : ℕ} (S : Finset (Slots m n)) (v : Slots m n → Bool)
    (u : Fin n) (s : Fin m) (hs : (u, s) ∈ S) (b c : Bool) :
    fixedBits (S.erase (u, s)) (Function.update v (u, s) b) u c =
      fixedBits S v u c + (if b = c then 1 else 0) := by
  unfold fixedBits
  let A := Finset.univ.filter (fun t : Fin m => (u, t) ∉ S ∧ v (u, t) = c)
  have hs_not : s ∉ A := by
    simp [A, hs]
  by_cases hbc : b = c
  · subst hbc
    simp only [ite_true]
    have heq : (Finset.univ.filter fun t : Fin m =>
        (u, t) ∉ S.erase (u, s) ∧ Function.update v (u, s) b (u, t) = b) = insert s A := by
      ext t
      by_cases ht : t = s
      · subst ht; simp [A]
      · have hpair : (u, t) ≠ (u, s) := fun h => ht (Prod.mk.inj h).2
        simp [A, ht, hpair]
    rw [heq, Finset.card_insert_of_notMem hs_not]
  · simp only [hbc, ite_false, add_zero]
    congr 1
    ext t
    by_cases ht : t = s
    · subst ht; simp [hbc, hs]
    · have hpair : (u, t) ≠ (u, s) := fun h => ht (Prod.mk.inj h).2
      simp [ht, hpair]

private lemma ordered_up' (d : ℕ) : Ordered (fun k => ((k - d : ℕ) : ℝ)) := by
  intro i j hij
  dsimp only
  by_cases h : d ≤ i
  · have hi : i + 1 - d = i - d + 1 := by omega
    have hj : j + 1 - d = j - d + 1 := by omega
    exact_mod_cast (show (i - d) * (j + 1 - d) ≤ (i + 1 - d) * (j - d) by
      rw [hi, hj, Nat.mul_add, Nat.add_mul]; simp; omega)
  · simp [Nat.sub_eq_zero_of_le (by omega : i ≤ d)]
    positivity

private lemma ordered_down' (d : ℕ) : Ordered (fun k => ((d - k : ℕ) : ℝ)) := by
  intro i j hij
  dsimp only
  by_cases h : j + 1 < d
  · have hi : d - i = (d - (i + 1)) + 1 := by omega
    have hj : d - j = (d - (j + 1)) + 1 := by omega
    exact_mod_cast (show (d - i) * (d - (j + 1)) ≤ (d - (i + 1)) * (d - j) by
      rw [hi, hj, Nat.mul_add, Nat.add_mul]; simp; omega)
  · simp [Nat.sub_eq_zero_of_le (by omega : d ≤ j + 1)]
    positivity

private lemma available_ordered' {m n : ℕ} (S : Finset (Slots m n)) (v) (j : Fin n) (b : Bool) :
    Ordered (fun k => (available S v j b k : ℝ)) := by
  cases b
  · simpa only [available, Bool.false_eq_true, ite_false, Nat.sub_right_comm] using
      ordered_down' (m - fixedBits S v j false)
  · exact ordered_up' _

private lemma ordered_mul {w q : ℕ → ℝ} (hw : Ordered w) (hq : Ordered q)
    (nw : ∀ k, 0 ≤ w k) (nq : ∀ k, 0 ≤ q k) : Ordered (fun k => w k * q k) := by
  intro i j hij
  calc w i * q i * (w (j + 1) * q (j + 1))
      = (w i * w (j + 1)) * (q i * q (j + 1)) := by ring
    _ ≤ (w (i + 1) * w j) * (q (i + 1) * q j) :=
        mul_le_mul (hw i j hij) (hq i j hij) (mul_nonneg (nq _) (nq _)) (mul_nonneg (nw _) (nw _))
    _ = w (i + 1) * q (i + 1) * (w j * q j) := by ring

/-- Exact pinned assignment marginal separating urn `u`'s falling-factorial slot factors
from the log-concave tilts on all other urns `z ≠ u`. -/
private lemma pinned_assignment_law_at_urn {m n : ℕ} (p : Fin m → Fin n → ℝ)
    (w : Fin n → ℕ → ℝ) (nw : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (S : Finset (Slots m n)) (v : Slots m n → Bool) (u : Fin n) :
    ∃ (c : ℝ) (q : Fin n → ℕ → ℝ), 0 < c ∧ (∀ j k, 0 ≤ q j k) ∧ (∀ j, Ordered (q j)) ∧
      ∀ a, collapse (pinnedMass (mass p w) S v) a =
        c * (∏ r : Fin m, p r (a r)) *
          (w u (occupancy a u) * (falling (occupancy a u) (fixedBits S v u true) : ℝ) *
            (falling (m - occupancy a u) (fixedBits S v u false) : ℝ)) *
          (∏ z ∈ Finset.univ.erase u, q z (occupancy a z)) := by
  classical
  obtain ⟨P, rfl⟩ : ∃ P : Finset (Slots m n), S = Pᶜ := ⟨Sᶜ, (compl_compl _).symm⟩
  induction P using Finset.induction_on with
  | empty =>
    rw [Finset.compl_empty]
    refine ⟨Fintype.card (Shuffles m n), w, by exact_mod_cast Fintype.card_pos, nw, hw, ?_⟩
    intro a
    have hft : fixedBits (Finset.univ : Finset (Slots m n)) v u true = 0 := by
      simp [fixedBits]
    have hff : fixedBits (Finset.univ : Finset (Slots m n)) v u false = 0 := by
      simp [fixedBits]
    simp [hft, hff, falling, collapse, pinnedMass, nsmul_eq_mul, mass]
    rw [← Finset.mul_prod_erase Finset.univ (fun z => w z (occupancy a z)) (Finset.mem_univ u)]
    ring
  | insert i P hi ih =>
    rw [Finset.compl_insert]
    let S := Pᶜ
    have hiS : i ∈ S := Finset.mem_compl.mpr hi
    obtain ⟨c, q, hc, nq, hq, H⟩ := ih
    rcases i with ⟨j, t⟩
    let N : ℝ := (freeSlots S j).card
    have hN : 0 < N := by
      have h : 0 < (freeSlots S j).card :=
        Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩⟩
      dsimp only [N]
      exact_mod_cast h
    by_cases hju : j = u
    · subst hju
      refine ⟨c / N, q, div_pos hc hN, nq, hq, ?_⟩
      intro a
      have hpin := collapse_pin (mass p w) a S v j t hiS (v (j, t))
      rw [add_pin _ _ _ _ _ hiS, Function.update_eq_self, H] at hpin
      change N * _ = _ at hpin
      have hupd : Function.update v (j, t) (v (j, t)) = v := Function.update_eq_self (j, t) v
      have hft := fixedBits_erase_same S v j t hiS (v (j, t)) true
      have hff := fixedBits_erase_same S v j t hiS (v (j, t)) false
      rw [hupd] at hft hff
      have hfac :
          (falling (occupancy a j) (fixedBits (S.erase (j, t)) v j true) : ℝ) *
          (falling (m - occupancy a j) (fixedBits (S.erase (j, t)) v j false) : ℝ) =
          (available S v j (v (j, t)) (occupancy a j) : ℝ) *
          ((falling (occupancy a j) (fixedBits S v j true) : ℝ) *
            (falling (m - occupancy a j) (fixedBits S v j false) : ℝ)) := by
        cases hvb : v (j, t)
        · simp only [hvb, Bool.false_eq_true, ite_false, ite_true, add_zero] at hft hff
          rw [hft, hff]
          simp only [falling, available, Bool.false_eq_true, ite_false, Nat.cast_mul]
          ring
        · simp only [hvb, Bool.true_eq_false, ite_true, ite_false, add_zero] at hft hff
          rw [hft, hff]
          simp only [falling, available, ite_true, Nat.cast_mul]
          ring
      have hrhs :
          (c / N) * (∏ r : Fin m, p r (a r)) *
            (w j (occupancy a j) * (falling (occupancy a j) (fixedBits (S.erase (j, t)) v j true) : ℝ) *
              (falling (m - occupancy a j) (fixedBits (S.erase (j, t)) v j false) : ℝ)) *
            (∏ z ∈ Finset.univ.erase j, q z (occupancy a z)) =
          ((available S v j (v (j, t)) (occupancy a j) : ℝ) *
            (c * (∏ r : Fin m, p r (a r)) *
              (w j (occupancy a j) * (falling (occupancy a j) (fixedBits S v j true) : ℝ) *
                (falling (m - occupancy a j) (fixedBits S v j false) : ℝ)) *
              (∏ z ∈ Finset.univ.erase j, q z (occupancy a z)))) / N := by
        calc _ = (c / N) * (∏ r : Fin m, p r (a r)) *
              (w j (occupancy a j) *
                ((falling (occupancy a j) (fixedBits (S.erase (j, t)) v j true) : ℝ) *
                  (falling (m - occupancy a j) (fixedBits (S.erase (j, t)) v j false) : ℝ))) *
              (∏ z ∈ Finset.univ.erase j, q z (occupancy a z)) := by ring
          _ = _ := by rw [hfac]; ring
      rw [hrhs, eq_div_iff (ne_of_gt hN), mul_comm _ N]
      exact hpin
    · let d (z : Fin n) (k : ℕ) : ℝ := if z = j then available S v j (v (j, t)) k else 1
      have nd : ∀ z k, 0 ≤ d z k := fun z k => by unfold d; split <;> positivity
      have hd : ∀ z, Ordered (d z) := fun z => by
        by_cases hh : z = j
        · simpa [d, hh] using available_ordered' S v j (v (j, t))
        · simp [d, hh, Ordered]
      refine ⟨c / N, fun z k => q z k * d z k, div_pos hc hN,
        fun z k => mul_nonneg (nq z k) (nd z k),
        fun z => ordered_mul (hq z) (hd z) (nq z) (nd z), ?_⟩
      intro a
      have hpin := collapse_pin (mass p w) a S v j t hiS (v (j, t))
      rw [add_pin _ _ _ _ _ hiS, Function.update_eq_self, H] at hpin
      change N * _ = _ at hpin
      have hupd : Function.update v (j, t) (v (j, t)) = v := Function.update_eq_self (j, t) v
      have hft := fixedBits_erase_other S v hju t (v (j, t)) true
      have hff := fixedBits_erase_other S v hju t (v (j, t)) false
      rw [hupd] at hft hff
      rw [hft, hff]
      have hprod : (∏ z ∈ Finset.univ.erase u, q z (occupancy a z) * d z (occupancy a z)) =
          (∏ z ∈ Finset.univ.erase u, q z (occupancy a z)) *
            (available S v j (v (j, t)) (occupancy a j) : ℝ) := by
        rw [Finset.prod_mul_distrib]
        congr 1
        have hjmem : j ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hju, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase u) (fun z => d z (occupancy a z)) hjmem]
        have hrest : (∏ z ∈ (Finset.univ.erase u).erase j, d z (occupancy a z)) = 1 :=
          Finset.prod_eq_one fun z hz => by
            have hzj : z ≠ j := (Finset.mem_erase.mp hz).1
            simp [d, hzj]
        rw [hrest, mul_one]
        simp [d]
      rw [hprod]
      have hrhs :
          (c / N) * (∏ r : Fin m, p r (a r)) *
            (w u (occupancy a u) * (falling (occupancy a u) (fixedBits S v u true) : ℝ) *
              (falling (m - occupancy a u) (fixedBits S v u false) : ℝ)) *
            ((∏ z ∈ Finset.univ.erase u, q z (occupancy a z)) *
              (available S v j (v (j, t)) (occupancy a j) : ℝ)) =
          ((available S v j (v (j, t)) (occupancy a j) : ℝ) *
            (c * (∏ r : Fin m, p r (a r)) *
              (w u (occupancy a u) * (falling (occupancy a u) (fixedBits S v u true) : ℝ) *
                (falling (m - occupancy a u) (fixedBits S v u false) : ℝ)) *
              (∏ z ∈ Finset.univ.erase u, q z (occupancy a z)))) / N := by ring
      rw [hrhs, eq_div_iff (ne_of_gt hN), mul_comm _ N]
      exact hpin

private lemma choose_succ_mul (n k : ℕ) :
    (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      calc (k + 1 + 1) * (n + 1 + 1).choose (k + 1 + 1)
          = (k + 1 + 1) * ((n + 1).choose (k + 1) + (n + 1).choose (k + 1 + 1)) := by
            rw [Nat.choose_succ_succ (n + 1) (k + 1)]
        _ = (n + 1).choose (k + 1) + (k + 1) * (n + 1).choose (k + 1) +
            (k + 1 + 1) * (n + 1).choose (k + 1 + 1) := by ring
        _ = (n + 1).choose (k + 1) + (n + 1) * n.choose k + (n + 1) * n.choose (k + 1) := by
            rw [h1, h2]
        _ = (n + 1).choose (k + 1) + (n + 1) * (n.choose k + n.choose (k + 1)) := by ring
        _ = (n + 1).choose (k + 1) + (n + 1) * (n + 1).choose (k + 1) := by
            rw [← Nat.choose_succ_succ n k]
        _ = (n + 1 + 1) * (n + 1).choose (k + 1) := by ring

private lemma choose_ordered (K : ℕ) : Ordered (fun j => (K.choose j : ℝ)) := by
  intro i j hij
  dsimp only
  exact_mod_cast (show K.choose i * K.choose (j + 1) ≤ K.choose (i + 1) * K.choose j by
    by_cases hj : K < j + 1
    · rw [Nat.choose_eq_zero_of_lt hj, mul_zero]; exact Nat.zero_le _
    · have h1 := Nat.choose_succ_right_eq K i
      have h2 := Nat.choose_succ_right_eq K j
      have hpos : 0 < (i + 1) * (j + 1) := Nat.mul_pos (Nat.succ_pos i) (Nat.succ_pos j)
      apply Nat.le_of_mul_le_mul_right _ hpos
      have hL : K.choose i * K.choose (j + 1) * ((i + 1) * (j + 1)) =
          K.choose i * K.choose j * ((K - j) * (i + 1)) := by
        calc K.choose i * K.choose (j + 1) * ((i + 1) * (j + 1))
            = K.choose i * (K.choose (j + 1) * (j + 1)) * (i + 1) := by ring
          _ = K.choose i * (K.choose j * (K - j)) * (i + 1) := by rw [h2]
          _ = K.choose i * K.choose j * ((K - j) * (i + 1)) := by ring
      have hR : K.choose (i + 1) * K.choose j * ((i + 1) * (j + 1)) =
          K.choose i * K.choose j * ((K - i) * (j + 1)) := by
        calc K.choose (i + 1) * K.choose j * ((i + 1) * (j + 1))
            = (K.choose (i + 1) * (i + 1)) * K.choose j * (j + 1) := by ring
          _ = (K.choose i * (K - i)) * K.choose j * (j + 1) := by rw [h1]
          _ = K.choose i * K.choose j * ((K - i) * (j + 1)) := by ring
      rw [hL, hR]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))

/-- Binomial convolution preserves log-concavity: for any nonnegative `Ordered r` and `K : ℕ`,
`(∑ C(K,j) r(j)) * (∑ C(K,j) r(j+2)) ≤ (∑ C(K,j) r(j+1))^2`. -/
private lemma binomial_conv_lc (K : ℕ) (r : ℕ → ℝ) (hr_ord : Ordered r) :
    (∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * r j) *
      (∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * r (j + 2)) ≤
    (∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * r (j + 1)) ^ 2 := by
  let b : ℕ → ℝ := fun j => (K.choose j : ℝ)
  have hb_ord : Ordered b := choose_ordered K
  let f : ℕ × ℕ → ℝ := fun p =>
    b p.1 * b p.2 * (r (p.1 + 1) * r (p.2 + 1) - r p.1 * r (p.2 + 2))
  let R := Finset.range (K + 1)
  let U := R ×ˢ R
  suffices hsum : 0 ≤ ∑ p ∈ U, f p by
    have hexpand : ∑ p ∈ U, f p =
        (∑ j ∈ R, b j * r (j + 1)) ^ 2 -
        (∑ j ∈ R, b j * r j) * (∑ j ∈ R, b j * r (j + 2)) := by
      rw [Finset.sum_product]
      have hterm : ∀ i j, f (i, j) =
          (b i * r (i + 1)) * (b j * r (j + 1)) - (b i * r i) * (b j * r (j + 2)) :=
        fun i j => by dsimp [f]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    linarith
  let D1 := U.filter (fun p => p.1 = p.2 + 1)
  let D2 := U.filter (fun p => p.2 + 2 ≤ p.1)
  let D3 := U.filter (fun p => 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 + 1 ≤ K)
  let D4 := U.filter (fun p => p.1 ≤ p.2 ∧ (p.1 = 0 ∨ p.2 = K))
  have hdisj12 : Disjoint D1 D2 := Finset.disjoint_filter.mpr fun p _ h1 h2 => by omega
  have hdisj12_3 : Disjoint (D1 ∪ D2) D3 := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun p _ h1 h3 => by omega,
           Finset.disjoint_filter.mpr fun p _ h2 h3 => by omega⟩
  have hdisj123_4 : Disjoint (D1 ∪ D2 ∪ D3) D4 := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨Finset.disjoint_filter.mpr fun p _ h1 h4 => by omega,
            Finset.disjoint_filter.mpr fun p _ h2 h4 => by omega⟩,
           Finset.disjoint_filter.mpr fun p _ h3 h4 => by omega⟩
  have hcover : U = D1 ∪ D2 ∪ D3 ∪ D4 := by
    ext ⟨i, j⟩
    simp only [Finset.mem_union, Finset.mem_filter, D1, D2, D3, D4, U, R,
      Finset.mem_product, Finset.mem_range]
    constructor
    · intro ⟨hi, hj⟩
      by_cases hle : i ≤ j
      · by_cases hbd : i = 0 ∨ j = K
        · exact Or.inr ⟨⟨hi, hj⟩, hle, hbd⟩
        · exact Or.inl (Or.inr ⟨⟨hi, hj⟩, by omega, hle, by omega⟩)
      · by_cases heq : i = j + 1
        · exact Or.inl (Or.inl (Or.inl ⟨⟨hi, hj⟩, heq⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨⟨hi, hj⟩, by omega⟩))
    · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  rw [hcover, Finset.sum_union hdisj123_4, Finset.sum_union hdisj12_3, Finset.sum_union hdisj12]
  have hD1 : ∑ p ∈ D1, f p = 0 := Finset.sum_eq_zero fun ⟨i, j⟩ hp => by
    have h : i = j + 1 := (Finset.mem_filter.mp hp).2
    dsimp [f]; rw [h]; ring
  have hD4 : 0 ≤ ∑ p ∈ D4, f p := Finset.sum_nonneg fun ⟨i, j⟩ hp => by
    have hle : i ≤ j := (Finset.mem_filter.mp hp).2.1
    dsimp [f]
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
    have hord := hr_ord i (j + 1) (by omega)
    linarith
  have hD2_eq : ∑ p ∈ D2, f p = ∑ p ∈ D3, f (p.2 + 1, p.1 - 1) := by
    refine (Finset.sum_bij (fun p _ => (p.2 + 1, p.1 - 1)) ?_ ?_ ?_ ?_).symm
    · rintro ⟨i, j⟩ hp
      simp only [D3, D2, U, R, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
      simp only [D3, Finset.mem_filter] at h₁ h₂
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (by omega) (by omega)
    · rintro ⟨x, y⟩ hp
      simp only [D2, D3, U, R, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      exact ⟨(y + 1, x - 1), ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩,
        Prod.ext (by omega) (by omega)⟩
    · intro _ _; rfl
  have hD23 : 0 ≤ (∑ p ∈ D2, f p) + (∑ p ∈ D3, f p) := by
    rw [hD2_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun ⟨i, j⟩ hp => ?_
    simp only [D3, U, R, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    rcases hp with ⟨⟨_, _⟩, hi1, hij, hjK⟩
    have hi_sub : i - 1 + 1 = i := by omega
    have hi_sub2 : i - 1 + 2 = i + 1 := by omega
    have hcomb : f (j + 1, i - 1) + f (i, j) =
        (b i * b j - b (j + 1) * b (i - 1)) * (r (i + 1) * r (j + 1) - r i * r (j + 2)) := by
      dsimp [f]
      rw [hi_sub, hi_sub2]
      ring
    rw [hcomb]
    have hb_ge : b (j + 1) * b (i - 1) ≤ b i * b j := by
      have h := hb_ord (i - 1) j (by omega)
      rw [hi_sub] at h
      linarith
    have hr_ge : r i * r (j + 2) ≤ r (i + 1) * r (j + 1) := hr_ord i (j + 1) (by omega)
    exact mul_nonneg (sub_nonneg.mpr hb_ge) (sub_nonneg.mpr hr_ge)
  linarith

/-- Same-urn pairwise slot negative correlation follows from ULC of the residual count. -/
private lemma ulc_same_urn_pair_nc (F : ℕ) (hF : 2 ≤ F) (r : ℕ → ℝ) (hr_ord : Ordered r) :
    (∑ y ∈ Finset.range (F + 1), (F.choose y : ℝ) * r y * ((F - y : ℕ) : ℝ)) *
      (∑ y ∈ Finset.range (F + 1), (F.choose y : ℝ) * r y * (y : ℝ) * ((y - 1 : ℕ) : ℝ)) ≤
    (∑ y ∈ Finset.range (F + 1), (F.choose y : ℝ) * r y * (y : ℝ)) *
      (∑ y ∈ Finset.range (F + 1), (F.choose y : ℝ) * r y * ((F - y : ℕ) : ℝ) * (y : ℝ)) := by
  obtain ⟨K, rfl⟩ : ∃ K, F = K + 2 := ⟨F - 2, by omega⟩
  let A : ℕ → ℝ := fun t => ∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * r (j + t)
  have hS1 : (∑ y ∈ Finset.range (K + 2 + 1), ((K + 2).choose y : ℝ) * r y * (y : ℝ) * ((y - 1 : ℕ) : ℝ)) =
      ((K + 2 : ℝ) * (K + 1 : ℝ)) * A 2 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.sub_self]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hch : (K + 2).choose (j + 2) * (j + 2) * (j + 1) = (K + 2) * (K + 1) * K.choose j := by
      have h3 := choose_succ_mul (K + 1) (j + 1)
      have h4 := choose_succ_mul K j
      calc (K + 2).choose (j + 2) * (j + 2) * (j + 1)
          = ((j + 2) * (K + 2).choose (j + 2)) * (j + 1) := by ring
        _ = ((K + 2) * (K + 1).choose (j + 1)) * (j + 1) := by rw [h3]
        _ = (K + 2) * ((j + 1) * (K + 1).choose (j + 1)) := by ring
        _ = (K + 2) * ((K + 1) * K.choose j) := by rw [h4]
        _ = (K + 2) * (K + 1) * K.choose j := by ring
    have hchR : ((K + 2).choose (j + 2) : ℝ) * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        ((K + 2 : ℝ) * (K + 1 : ℝ)) * (K.choose j : ℝ) := by
      exact_mod_cast hch
    have hsub : j + 1 + 1 - 1 = j + 1 := by omega
    have hj2 : j + 1 + 1 = j + 2 := by omega
    rw [hsub, hj2]
    calc ((K + 2).choose (j + 2) : ℝ) * r (j + 2) * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)
        = (((K + 2).choose (j + 2) : ℝ) * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) * r (j + 2) := by ring
      _ = (((K + 2 : ℝ) * (K + 1 : ℝ)) * (K.choose j : ℝ)) * r (j + 2) := by rw [hchR]
      _ = (K + 2 : ℝ) * (K + 1 : ℝ) * ((K.choose j : ℝ) * r (j + 2)) := by ring
  have hS2 : (∑ y ∈ Finset.range (K + 2 + 1), ((K + 2).choose y : ℝ) * r y * ((K + 2 - y : ℕ) : ℝ) * (y : ℝ)) =
      ((K + 2 : ℝ) * (K + 1 : ℝ)) * A 1 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.cast_zero, mul_zero, add_zero, Nat.sub_self, zero_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hch : (K + 2).choose (j + 1) * (K + 1 - j) * (j + 1) = (K + 2) * (K + 1) * K.choose j := by
      have h1 := choose_succ_mul (K + 1) j
      have h2 := Nat.choose_succ_right_eq (K + 1) j
      have h3 := choose_succ_mul K j
      have h4 : (K + 1 - j) * (K + 1).choose j = (K + 1) * K.choose j := by linarith
      calc (K + 2).choose (j + 1) * (K + 1 - j) * (j + 1)
          = ((j + 1) * (K + 2).choose (j + 1)) * (K + 1 - j) := by ring
        _ = ((K + 2) * (K + 1).choose j) * (K + 1 - j) := by rw [h1]
        _ = (K + 2) * ((K + 1 - j) * (K + 1).choose j) := by ring
        _ = (K + 2) * ((K + 1) * K.choose j) := by rw [h4]
        _ = (K + 2) * (K + 1) * K.choose j := by ring
    have hchR : ((K + 2).choose (j + 1) : ℝ) * ((K + 2 - (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        ((K + 2 : ℝ) * (K + 1 : ℝ)) * (K.choose j : ℝ) := by
      have hsub : K + 2 - (j + 1) = K + 1 - j := by omega
      rw [hsub]
      exact_mod_cast hch
    calc ((K + 2).choose (j + 1) : ℝ) * r (j + 1) * ((K + 2 - (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)
        = (((K + 2).choose (j + 1) : ℝ) * ((K + 2 - (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) * r (j + 1) := by ring
      _ = (((K + 2 : ℝ) * (K + 1 : ℝ)) * (K.choose j : ℝ)) * r (j + 1) := by rw [hchR]
      _ = (K + 2 : ℝ) * (K + 1 : ℝ) * ((K.choose j : ℝ) * r (j + 1)) := by ring
  have hS3 : (∑ y ∈ Finset.range (K + 2 + 1), ((K + 2).choose y : ℝ) * r y * ((K + 2 - y : ℕ) : ℝ)) =
      (K + 2 : ℝ) * (A 0 + A 1) := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
    have hstep : ∀ y ∈ Finset.range (K + 2),
        ((K + 2).choose y : ℝ) * r y * ((K + 2 - y : ℕ) : ℝ) =
        (K + 2 : ℝ) * (((K + 1).choose y : ℝ) * r y) := by
      intro y _
      have hch : (K + 2).choose y * (K + 2 - y) = (K + 2) * (K + 1).choose y := by
        have h1 := Nat.choose_succ_right_eq (K + 2) y
        have h2 := choose_succ_mul (K + 1) y
        linarith
      have hchR : ((K + 2).choose y : ℝ) * ((K + 2 - y : ℕ) : ℝ) =
          (K + 2 : ℝ) * ((K + 1).choose y : ℝ) := by exact_mod_cast hch
      calc ((K + 2).choose y : ℝ) * r y * ((K + 2 - y : ℕ) : ℝ)
          = (((K + 2).choose y : ℝ) * ((K + 2 - y : ℕ) : ℝ)) * r y := by ring
        _ = ((K + 2 : ℝ) * ((K + 1).choose y : ℝ)) * r y := by rw [hchR]
        _ = (K + 2 : ℝ) * (((K + 1).choose y : ℝ) * r y) := by ring
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_range_succ']
    have hpascal : ∀ j ∈ Finset.range (K + 1),
        ((K + 1).choose (j + 1) : ℝ) * r (j + 1) =
        (K.choose j : ℝ) * r (j + 1) + (K.choose (j + 1) : ℝ) * r (j + 1) := by
      intro j _
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    rw [Finset.sum_congr rfl hpascal, Finset.sum_add_distrib]
    have hshift : (∑ j ∈ Finset.range (K + 1), (K.choose (j + 1) : ℝ) * r (j + 1)) +
        ((K + 1).choose 0 : ℝ) * r 0 = A 0 := by
      dsimp only [A]
      rw [Finset.sum_range_succ' (fun j => (K.choose j : ℝ) * r (j + 0)) K]
      simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one]
      rw [Finset.sum_range_succ (fun j => (K.choose (j + 1) : ℝ) * r (j + 1)) K]
      rw [Nat.choose_eq_zero_of_lt (by omega : K < K + 1), Nat.cast_zero, zero_mul, add_zero]
    have hA1 : (∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * r (j + 1)) = A 1 := rfl
    linarith
  have hS4 : (∑ y ∈ Finset.range (K + 2 + 1), ((K + 2).choose y : ℝ) * r y * (y : ℝ)) =
      (K + 2 : ℝ) * (A 1 + A 2) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hstep : ∀ y ∈ Finset.range (K + 2),
        ((K + 2).choose (y + 1) : ℝ) * r (y + 1) * ((y + 1 : ℕ) : ℝ) =
        (K + 2 : ℝ) * (((K + 1).choose y : ℝ) * r (y + 1)) := by
      intro y _
      have hch := choose_succ_mul (K + 1) y
      have hchR : ((y + 1 : ℕ) : ℝ) * ((K + 2).choose (y + 1) : ℝ) =
          (K + 2 : ℝ) * ((K + 1).choose y : ℝ) := by exact_mod_cast hch
      calc ((K + 2).choose (y + 1) : ℝ) * r (y + 1) * ((y + 1 : ℕ) : ℝ)
          = (((y + 1 : ℕ) : ℝ) * ((K + 2).choose (y + 1) : ℝ)) * r (y + 1) := by ring
        _ = ((K + 2 : ℝ) * ((K + 1).choose y : ℝ)) * r (y + 1) := by rw [hchR]
        _ = (K + 2 : ℝ) * (((K + 1).choose y : ℝ) * r (y + 1)) := by ring
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_range_succ']
    have hpascal : ∀ j ∈ Finset.range (K + 1),
        ((K + 1).choose (j + 1) : ℝ) * r (j + 2) =
        (K.choose j : ℝ) * r (j + 2) + (K.choose (j + 1) : ℝ) * r (j + 2) := by
      intro j _
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    rw [Finset.sum_congr rfl hpascal, Finset.sum_add_distrib]
    have hshift : (∑ j ∈ Finset.range (K + 1), (K.choose (j + 1) : ℝ) * r (j + 2)) +
        ((K + 1).choose 0 : ℝ) * r 1 = A 1 := by
      dsimp only [A]
      rw [Finset.sum_range_succ' (fun j => (K.choose j : ℝ) * r (j + 1)) K]
      simp only [Nat.zero_add, Nat.choose_zero_right, Nat.cast_one]
      rw [Finset.sum_range_succ (fun j => (K.choose (j + 1) : ℝ) * r (j + 2)) K]
      rw [Nat.choose_eq_zero_of_lt (by omega : K < K + 1), Nat.cast_zero, zero_mul, add_zero]
    have hA2 : (∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * r (j + 2)) = A 2 := rfl
    linarith
  rw [hS1, hS2, hS3, hS4]
  have hlc : A 0 * A 2 ≤ A 1 ^ 2 := by
    simpa [A] using binomial_conv_lc K r hr_ord
  have hpos : 0 ≤ (K + 2 : ℝ) * ((K + 2 : ℝ) * (K + 1 : ℝ)) := by positivity
  nlinarith [hlc, hpos]

/-- Helper: sum over `SlotSample m n` equals sum over `Fin m → Fin n` of `collapse`. -/
private lemma total_eq_sum_collapse {m n : ℕ} (law : SlotSample m n → ℝ) :
    total law = ∑ a : Fin m → Fin n, collapse law a := by
  unfold total collapse
  exact Fintype.sum_prod_type law

/-- Same-urn pairwise slot negative correlation under arbitrary log-concave tilts. -/
private lemma same_urn_slot_nc {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ r j, 0 ≤ p r j)
    (w : Fin n → ℕ → ℝ) (hw : ∀ j k, 0 ≤ w j k) (hord : ∀ j, Ordered (w j))
    (S : Finset (Slots m n)) (v : Slots m n → Bool) (u : Fin n) (s t : Fin m)
    (hs : (u, s) ∈ S) (ht : (u, t) ∈ S) (hst : s ≠ t) :
    below (pin occupied (pinnedMass (mass p w) S v) (u, s) true)
      (pin occupied (pinnedMass (mass p w) S v) (u, s) false) (bit occupied (u, t)) := by
  unfold below
  rw [bit_total, bit_total, total_eq_sum_collapse, total_eq_sum_collapse,
    total_eq_sum_collapse, total_eq_sum_collapse]
  let a₀ := fixedBits S v u true
  let d₀ := fixedBits S v u false
  let F := (freeSlots S u).card
  have hsum_m : a₀ + d₀ + F = m := fixedBits_add_freeSlots S v u
  have hF2 : 2 ≤ F := by
    have hsub : ({s, t} : Finset (Fin m)) ⊆ freeSlots S u := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hst] at hcard
    exact hcard
  have hF_pos : (0 : ℝ) < (F : ℝ) := by exact_mod_cast (by omega : 0 < F)
  have hF1_pos : (0 : ℝ) < ((F - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < F - 1)
  have hht' : (u, t) ∈ S.erase (u, s) := Finset.mem_erase.mpr ⟨fun h => hst (Prod.mk.inj h).2.symm, ht⟩
  have hF_erase : (freeSlots (S.erase (u, s)) u).card = F - 1 := by
    have h := freeSlots_erase_same S u s hs
    omega
  let base := collapse (pinnedMass (mass p w) S v)
  have hcol_T : ∀ a, (F : ℝ) * collapse (pin occupied (pinnedMass (mass p w) S v) (u, s) true) a =
      ((occupancy a u - a₀ : ℕ) : ℝ) * base a := fun a => by
    simpa [F, a₀, available, base] using collapse_pin (mass p w) a S v u s hs true
  have hcol_F : ∀ a, (F : ℝ) * collapse (pin occupied (pinnedMass (mass p w) S v) (u, s) false) a =
      ((m - occupancy a u - d₀ : ℕ) : ℝ) * base a := fun a => by
    simpa [F, d₀, available, base] using collapse_pin (mass p w) a S v u s hs false
  have hcol_TT : ∀ a, ((F - 1 : ℕ) : ℝ) * ((F : ℝ) *
      collapse (pin occupied (pin occupied (pinnedMass (mass p w) S v) (u, s) true) (u, t) true) a) =
      ((occupancy a u - (a₀ + 1) : ℕ) : ℝ) * ((occupancy a u - a₀ : ℕ) : ℝ) * base a := by
    intro a
    rw [add_pin (mass p w) S v (u, s) true hs]
    have h1 := collapse_pin (mass p w) a (S.erase (u, s)) (Function.update v (u, s) true) u t hht' true
    rw [hF_erase] at h1
    have hfb : fixedBits (S.erase (u, s)) (Function.update v (u, s) true) u true = a₀ + 1 := by
      simpa [a₀] using fixedBits_erase_same S v u s hs true true
    have hav : available (S.erase (u, s)) (Function.update v (u, s) true) u true (occupancy a u) =
        occupancy a u - (a₀ + 1) := by simp [available, hfb]
    rw [hav] at h1
    have h2 := hcol_T a
    rw [add_pin (mass p w) S v (u, s) true hs] at h2
    rw [mul_left_comm ((F - 1 : ℕ) : ℝ) (F : ℝ), h1, mul_left_comm (F : ℝ), h2]
    ring
  have hcol_FT : ∀ a, ((F - 1 : ℕ) : ℝ) * ((F : ℝ) *
      collapse (pin occupied (pin occupied (pinnedMass (mass p w) S v) (u, s) false) (u, t) true) a) =
      ((occupancy a u - a₀ : ℕ) : ℝ) * ((m - occupancy a u - d₀ : ℕ) : ℝ) * base a := by
    intro a
    rw [add_pin (mass p w) S v (u, s) false hs]
    have h1 := collapse_pin (mass p w) a (S.erase (u, s)) (Function.update v (u, s) false) u t hht' true
    rw [hF_erase] at h1
    have hfb : fixedBits (S.erase (u, s)) (Function.update v (u, s) false) u true = a₀ := by
      simpa [a₀] using fixedBits_erase_same S v u s hs false true
    have hav : available (S.erase (u, s)) (Function.update v (u, s) false) u true (occupancy a u) =
        occupancy a u - a₀ := by simp [available, hfb]
    rw [hav] at h1
    have h2 := hcol_F a
    rw [add_pin (mass p w) S v (u, s) false hs] at h2
    rw [mul_left_comm ((F - 1 : ℕ) : ℝ) (F : ℝ), h1, mul_left_comm (F : ℝ), h2]
    ring
  have hscale_pos : 0 < ((F - 1 : ℕ) : ℝ) * (F : ℝ) * (F : ℝ) :=
    mul_pos (mul_pos hF1_pos hF_pos) hF_pos
  apply le_of_mul_le_mul_left _ hscale_pos
  have hL_eq :
      ((F - 1 : ℕ) : ℝ) * (F : ℝ) * (F : ℝ) *
        ((∑ a, collapse (pin occupied (pinnedMass (mass p w) S v) (u, s) false) a) *
          (∑ a, collapse (pin occupied (pin occupied (pinnedMass (mass p w) S v) (u, s) true) (u, t) true) a)) =
      (∑ a, ((m - occupancy a u - d₀ : ℕ) : ℝ) * base a) *
        (∑ a, ((occupancy a u - (a₀ + 1) : ℕ) : ℝ) * ((occupancy a u - a₀ : ℕ) : ℝ) * base a) := by
    have h1 : (F : ℝ) * ∑ a, collapse (pin occupied (pinnedMass (mass p w) S v) (u, s) false) a =
        ∑ a, ((m - occupancy a u - d₀ : ℕ) : ℝ) * base a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => hcol_F a
    have h2 : ((F - 1 : ℕ) : ℝ) * (F : ℝ) *
        ∑ a, collapse (pin occupied (pin occupied (pinnedMass (mass p w) S v) (u, s) true) (u, t) true) a =
        ∑ a, ((occupancy a u - (a₀ + 1) : ℕ) : ℝ) * ((occupancy a u - a₀ : ℕ) : ℝ) * base a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [mul_assoc]; exact hcol_TT a
    rw [← h1, ← h2]; ring
  have hR_eq :
      ((F - 1 : ℕ) : ℝ) * (F : ℝ) * (F : ℝ) *
        ((∑ a, collapse (pin occupied (pinnedMass (mass p w) S v) (u, s) true) a) *
          (∑ a, collapse (pin occupied (pin occupied (pinnedMass (mass p w) S v) (u, s) false) (u, t) true) a)) =
      (∑ a, ((occupancy a u - a₀ : ℕ) : ℝ) * base a) *
        (∑ a, ((occupancy a u - a₀ : ℕ) : ℝ) * ((m - occupancy a u - d₀ : ℕ) : ℝ) * base a) := by
    have h1 : (F : ℝ) * ∑ a, collapse (pin occupied (pinnedMass (mass p w) S v) (u, s) true) a =
        ∑ a, ((occupancy a u - a₀ : ℕ) : ℝ) * base a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => hcol_T a
    have h2 : ((F - 1 : ℕ) : ℝ) * (F : ℝ) *
        ∑ a, collapse (pin occupied (pin occupied (pinnedMass (mass p w) S v) (u, s) false) (u, t) true) a =
        ∑ a, ((occupancy a u - a₀ : ℕ) : ℝ) * ((m - occupancy a u - d₀ : ℕ) : ℝ) * base a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [mul_assoc]; exact hcol_FT a
    rw [← h1, ← h2]; ring
  rw [hL_eq, hR_eq]
  obtain ⟨c, q, hc, nq, hq, hbase⟩ := pinned_assignment_law_at_urn p w hw hord S v u
  let r : ℕ → ℝ := fun y =>
    w u (a₀ + y) * (if a₀ + y ≤ m then rawMarg p q u (a₀ + y) / (m.choose (a₀ + y) : ℝ) else 0)
  have hr_ord : Ordered r :=
    ordered_mul (IntervalUrns.ordered_shift (hord u) a₀)
      (IntervalUrns.ordered_shift (tilted_marginal_ulc p hp q nq hq u) a₀)
      (fun y => hw u (a₀ + y))
      (fun y => by
        split_ifs
        · apply div_nonneg _ (Nat.cast_nonneg _)
          unfold rawMarg
          refine Finset.sum_nonneg fun a _ => ?_
          split_ifs
          · exact mul_nonneg (Finset.prod_nonneg fun i _ => hp i _)
              (Finset.prod_nonneg fun z _ => nq z _)
          · exact le_rfl
        · exact le_rfl)
  let C : ℝ := c * (m.factorial : ℝ) / (F.factorial : ℝ)
  have hC_pos : 0 < C := div_pos (mul_pos hc (by exact_mod_cast Nat.factorial_pos m))
    (by exact_mod_cast Nat.factorial_pos F)
  have hgroup : ∀ g : ℕ → ℝ,
      (∑ a : Fin m → Fin n, g (occupancy a u) * base a) =
      C * ∑ y ∈ Finset.range (F + 1), (F.choose y : ℝ) * r y * g (a₀ + y) := by
    intro g
    have hsplit : (∑ a : Fin m → Fin n, g (occupancy a u) * base a) =
        ∑ k ∈ Finset.range (m + 1),
          ∑ a : Fin m → Fin n, if occupancy a u = k then g k * base a else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hle : occupancy a u ≤ m := by
        simpa [occupancy] using Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun i => a i = u)
      rw [Finset.sum_ite_eq (Finset.range (m + 1)) (occupancy a u) (fun k => g k * base a)]
      simp [Finset.mem_range, Nat.lt_succ_iff.mpr hle]
    rw [hsplit]
    have hslice : ∀ k ≤ m,
        (∑ a : Fin m → Fin n, if occupancy a u = k then g k * base a else 0) =
        c * w u k * (falling k a₀ : ℝ) * (falling (m - k) d₀ : ℝ) * rawMarg p q u k * g k := by
      intro k _
      unfold rawMarg
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hk : occupancy a u = k
      · simp only [hk, ite_true, base]
        rw [hbase a, hk]
        change g k * (c * (∏ r : Fin m, p r (a r)) *
          (w u k * (falling k a₀ : ℝ) * (falling (m - k) d₀ : ℝ)) *
          (∏ z ∈ Finset.univ.erase u, q z (occupancy a z))) = _
        ring
      · simp [hk]
    have hslice_zero : ∀ k ∈ Finset.range (m + 1), (k < a₀ ∨ a₀ + F < k) →
        (∑ a : Fin m → Fin n, if occupancy a u = k then g k * base a else 0) = 0 := by
      intro k hk hbad
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [hslice k hkm]
      rcases hbad with hlt | hgt
      · rw [falling_eq_zero_of_lt hlt, Nat.cast_zero]; ring
      · rw [falling_eq_zero_of_lt (by omega : m - k < d₀), Nat.cast_zero]; ring
    have hfilt : (∑ k ∈ Finset.range (m + 1),
        ∑ a : Fin m → Fin n, if occupancy a u = k then g k * base a else 0) =
        ∑ k ∈ (Finset.range (m + 1)).filter (fun k => a₀ ≤ k ∧ k ≤ a₀ + F),
          ∑ a : Fin m → Fin n, if occupancy a u = k then g k * base a else 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) (fun k => a₀ ≤ k ∧ k ≤ a₀ + F)]
      have hz : (∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬(a₀ ≤ k ∧ k ≤ a₀ + F)),
          ∑ a : Fin m → Fin n, if occupancy a u = k then g k * base a else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          rcases Finset.mem_filter.mp hk with ⟨hkm, hnot⟩
          exact hslice_zero k hkm (by omega)
      rw [hz, add_zero]
    rw [hfilt, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k - a₀) ?_ ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨_, ha, hb⟩
      exact Finset.mem_range.mpr (by omega)
    · intro k₁ h₁ k₂ h₂ heq
      have ha₁ := (Finset.mem_filter.mp h₁).2.1
      have ha₂ := (Finset.mem_filter.mp h₂).2.1
      omega
    · intro y hy
      have hyF : y ≤ F := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
      exact ⟨a₀ + y, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩,
        Nat.add_sub_cancel_left a₀ y⟩
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkm, ha, hb⟩
      have hkm' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkm)
      set y := k - a₀
      have hky : a₀ + y = k := by omega
      have hyF : y ≤ F := by omega
      rw [hslice k hkm', hky]
      dsimp only [r, C]
      rw [hky]
      simp only [hkm', ite_true]
      have hid := falling_choose_identity hsum_m hyF
      rw [hky] at hid
      have hidR : (falling k a₀ : ℝ) * (falling (m - k) d₀ : ℝ) * (m.choose k : ℝ) * (F.factorial : ℝ) =
          (m.factorial : ℝ) * (F.choose y : ℝ) := by exact_mod_cast hid
      have hch_ne : (m.choose k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hkm')
      have hFfac_ne : (F.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos F)
      have hratio : (falling k a₀ : ℝ) * (falling (m - k) d₀ : ℝ) =
          ((m.factorial : ℝ) / (F.factorial : ℝ)) * (F.choose y : ℝ) / (m.choose k : ℝ) := by
        rw [eq_div_iff hch_ne, div_mul_eq_mul_div, eq_div_iff hFfac_ne]
        exact hidR
      calc c * w u k * (falling k a₀ : ℝ) * (falling (m - k) d₀ : ℝ) * rawMarg p q u k * g k
          = c * w u k * ((falling k a₀ : ℝ) * (falling (m - k) d₀ : ℝ)) * rawMarg p q u k * g k := by ring
        _ = c * w u k * (((m.factorial : ℝ) / (F.factorial : ℝ)) * (F.choose y : ℝ) / (m.choose k : ℝ)) *
              rawMarg p q u k * g k := by rw [hratio]
        _ = c * (m.factorial : ℝ) / (F.factorial : ℝ) *
              ((F.choose y : ℝ) * (w u k * (rawMarg p q u k / (m.choose k : ℝ))) * g k) := by ring
  rw [hgroup (fun k => ((m - k - d₀ : ℕ) : ℝ)),
      hgroup (fun k => ((k - (a₀ + 1) : ℕ) : ℝ) * ((k - a₀ : ℕ) : ℝ)),
      hgroup (fun k => ((k - a₀ : ℕ) : ℝ)),
      hgroup (fun k => ((k - a₀ : ℕ) : ℝ) * ((m - k - d₀ : ℕ) : ℝ))]
  have h1 : (∑ y ∈ Finset.range (F + 1), (F.choose y : ℝ) * r y * ((m - (a₀ + y) - d₀ : ℕ) : ℝ)) =
      ∑ y ∈ Finset.range (F + 1), (F.choose y : ℝ) * r y * ((F - y : ℕ) : ℝ) :=
    Finset.sum_congr rfl fun y hy => by
      have : y ≤ F := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
      rw [show m - (a₀ + y) - d₀ = F - y by omega]
  have h2 : (∑ y ∈ Finset.range (F + 1), (F.choose y : ℝ) * r y *
      (((a₀ + y - (a₀ + 1) : ℕ) : ℝ) * ((a₀ + y - a₀ : ℕ) : ℝ))) =
      ∑ y ∈ Finset.range (F + 1), (F.choose y : ℝ) * r y * (y : ℝ) * ((y - 1 : ℕ) : ℝ) :=
    Finset.sum_congr rfl fun y _ => by
      rw [show a₀ + y - (a₀ + 1) = y - 1 by omega, show a₀ + y - a₀ = y by omega]; ring
  have h3 : (∑ y ∈ Finset.range (F + 1), (F.choose y : ℝ) * r y * ((a₀ + y - a₀ : ℕ) : ℝ)) =
      ∑ y ∈ Finset.range (F + 1), (F.choose y : ℝ) * r y * (y : ℝ) :=
    Finset.sum_congr rfl fun y _ => by rw [show a₀ + y - a₀ = y by omega]
  have h4 : (∑ y ∈ Finset.range (F + 1), (F.choose y : ℝ) * r y *
      (((a₀ + y - a₀ : ℕ) : ℝ) * ((m - (a₀ + y) - d₀ : ℕ) : ℝ))) =
      ∑ y ∈ Finset.range (F + 1), (F.choose y : ℝ) * r y * ((F - y : ℕ) : ℝ) * (y : ℝ) :=
    Finset.sum_congr rfl fun y hy => by
      have : y ≤ F := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
      rw [show a₀ + y - a₀ = y by omega, show m - (a₀ + y) - d₀ = F - y by omega]; ring
  rw [h1, h2, h3, h4]
  have hpair := ulc_same_urn_pair_nc F hF2 r hr_ord
  have hC2 : 0 ≤ C * C := mul_nonneg (le_of_lt hC_pos) (le_of_lt hC_pos)
  nlinarith [hpair, hC2]

/-- Cross-urn pairwise slot negative correlation from Kahn–Neiman's orientation bound. -/
private lemma cross_urn_slot_nc {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ r j, 0 ≤ p r j)
    (w : Fin n → ℕ → ℝ) (hw : ∀ j k, 0 ≤ w j k) (hord : ∀ j, Ordered (w j))
    (S : Finset (Slots m n)) (v : Slots m n → Bool) (u u' : Fin n) (s t : Fin m)
    (hs : (u, s) ∈ S) (ht : (u', t) ∈ S) (huu' : u ≠ u') :
    below (pin occupied (pinnedMass (mass p w) S v) (u, s) true)
      (pin occupied (pinnedMass (mass p w) S v) (u, s) false) (bit occupied (u', t)) := by
  unfold below
  rw [bit_total, bit_total, total_eq_sum_collapse, total_eq_sum_collapse,
    total_eq_sum_collapse, total_eq_sum_collapse]
  let F := (freeSlots S u).card
  let F' := (freeSlots S u').card
  have hF_pos : (0 : ℝ) < (F : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
  have hF'_pos : (0 : ℝ) < (F' : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  have hht' : (u', t) ∈ S.erase (u, s) :=
    Finset.mem_erase.mpr ⟨fun h => huu' (Prod.mk.inj h).1.symm, ht⟩
  let α1 : ℕ → ℝ := fun k => (available S v u true k : ℝ)
  let α0 : ℕ → ℝ := fun k => (available S v u false k : ℝ)
  let β1 : ℕ → ℝ := fun k => (available S v u' true k : ℝ)
  obtain ⟨c, q, hc, nq, hq, hbase⟩ := pinned_assignment_law p w hw hord S v
  have hcol_T : ∀ a, (F : ℝ) * collapse (pin occupied (pinnedMass (mass p w) S v) (u, s) true) a =
      α1 (occupancy a u) * (c * mass p q a) := fun a => by
    have h := collapse_pin (mass p w) a S v u s hs true
    rw [hbase a] at h; exact h
  have hcol_F : ∀ a, (F : ℝ) * collapse (pin occupied (pinnedMass (mass p w) S v) (u, s) false) a =
      α0 (occupancy a u) * (c * mass p q a) := fun a => by
    have h := collapse_pin (mass p w) a S v u s hs false
    rw [hbase a] at h; exact h
  have hcol_bT : ∀ (b : Bool) (a : Fin m → Fin n),
      (F' : ℝ) * ((F : ℝ) *
        collapse (pin occupied (pin occupied (pinnedMass (mass p w) S v) (u, s) b) (u', t) true) a) =
      β1 (occupancy a u') * ((if b then α1 else α0) (occupancy a u) * (c * mass p q a)) := by
    intro b a
    rw [add_pin (mass p w) S v (u, s) b hs]
    have h1 := collapse_pin (mass p w) a (S.erase (u, s)) (Function.update v (u, s) b) u' t hht' true
    rw [freeSlots_erase_other S huu' s] at h1
    have hav : available (S.erase (u, s)) (Function.update v (u, s) b) u' true (occupancy a u') =
        available S v u' true (occupancy a u') := by
      simp [available, fixedBits_erase_other S v huu' s b true]
    rw [hav] at h1
    have h2 : (F : ℝ) * collapse (pinnedMass (mass p w) (S.erase (u, s)) (Function.update v (u, s) b)) a =
        (if b then α1 else α0) (occupancy a u) * (c * mass p q a) := by
      rw [← add_pin (mass p w) S v (u, s) b hs]
      cases b
      · exact hcol_F a
      · exact hcol_T a
    change (F' : ℝ) * _ = _ at h1
    rw [mul_left_comm (F' : ℝ) (F : ℝ), h1, mul_left_comm (F : ℝ), h2]
  have hscale_pos : 0 < (F' : ℝ) * (F : ℝ) * (F : ℝ) := mul_pos (mul_pos hF'_pos hF_pos) hF_pos
  apply le_of_mul_le_mul_left _ hscale_pos
  have hrew : ∀ A B : ℝ, (F' : ℝ) * (F : ℝ) * (F : ℝ) * (A * B) =
      ((F : ℝ) * A) * ((F' : ℝ) * (F : ℝ) * B) := fun _ _ => by ring
  have hL :
      (F' : ℝ) * (F : ℝ) * (F : ℝ) *
        ((∑ a, collapse (pin occupied (pinnedMass (mass p w) S v) (u, s) false) a) *
          (∑ a, collapse (pin occupied (pin occupied (pinnedMass (mass p w) S v) (u, s) true) (u', t) true) a)) =
      (c * c) * ((∑ a, α0 (occupancy a u) * mass p q a) *
        (∑ a, α1 (occupancy a u) * β1 (occupancy a u') * mass p q a)) := by
    have h1 : (F : ℝ) * ∑ a, collapse (pin occupied (pinnedMass (mass p w) S v) (u, s) false) a =
        c * ∑ a, α0 (occupancy a u) * mass p q a := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_; rw [hcol_F a]; ring
    have h2 : (F' : ℝ) * (F : ℝ) *
        ∑ a, collapse (pin occupied (pin occupied (pinnedMass (mass p w) S v) (u, s) true) (u', t) true) a =
        c * ∑ a, α1 (occupancy a u) * β1 (occupancy a u') * mass p q a := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_assoc, hcol_bT true a]; simp only [ite_true]; ring
    rw [hrew, h1, h2]; ring
  have hR :
      (F' : ℝ) * (F : ℝ) * (F : ℝ) *
        ((∑ a, collapse (pin occupied (pinnedMass (mass p w) S v) (u, s) true) a) *
          (∑ a, collapse (pin occupied (pin occupied (pinnedMass (mass p w) S v) (u, s) false) (u', t) true) a)) =
      (c * c) * ((∑ a, α1 (occupancy a u) * mass p q a) *
        (∑ a, α0 (occupancy a u) * β1 (occupancy a u') * mass p q a)) := by
    have h1 : (F : ℝ) * ∑ a, collapse (pin occupied (pinnedMass (mass p w) S v) (u, s) true) a =
        c * ∑ a, α1 (occupancy a u) * mass p q a := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_; rw [hcol_T a]; ring
    have h2 : (F' : ℝ) * (F : ℝ) *
        ∑ a, collapse (pin occupied (pin occupied (pinnedMass (mass p w) S v) (u, s) false) (u', t) true) a =
        c * ∑ a, α0 (occupancy a u) * β1 (occupancy a u') * mass p q a := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_assoc, hcol_bT false a]; simp only [Bool.false_eq_true, ite_false]; ring
    rw [hrew, h1, h2]; ring
  rw [hL, hR]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (le_of_lt hc) (le_of_lt hc))
  let W : Fin (m + 1) → Fin (m + 1) → ℝ := fun x y => cellMass p q u u' x y
  have hgroup2 : ∀ (f1 f2 : ℕ → ℝ),
      (∑ a : Fin m → Fin n, f1 (occupancy a u) * f2 (occupancy a u') * mass p q a) =
      ∑ x : Fin (m + 1), ∑ y : Fin (m + 1), f1 x * f2 y * W x y := by
    intro f1 f2
    have hW : ∀ x y : Fin (m + 1), f1 x * f2 y * W x y =
        ∑ a : Fin m → Fin n,
          if occupancy a u = (x : ℕ) ∧ occupancy a u' = (y : ℕ) then
            f1 x * f2 y * mass p q a
          else 0 := fun x y => by
      unfold W cellMass cell
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : occupancy a u = (x : ℕ) ∧ occupancy a u' = (y : ℕ) <;> simp [h]
    simp_rw [hW]
    have hdirect :
        (∑ x : Fin (m + 1), ∑ y : Fin (m + 1), ∑ a : Fin m → Fin n,
          if occupancy a u = (x : ℕ) ∧ occupancy a u' = (y : ℕ) then f1 x * f2 y * mass p q a else 0) =
        ∑ a : Fin m → Fin n, ∑ x : Fin (m + 1), ∑ y : Fin (m + 1),
          if occupancy a u = (x : ℕ) ∧ occupancy a u' = (y : ℕ) then f1 x * f2 y * mass p q a else 0 := by
      calc _ = ∑ x : Fin (m + 1), ∑ a : Fin m → Fin n, ∑ y : Fin (m + 1),
            if occupancy a u = (x : ℕ) ∧ occupancy a u' = (y : ℕ) then f1 x * f2 y * mass p q a else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hdirect]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hu_le : occupancy a u < m + 1 := Nat.lt_succ_of_le (by
      simpa [occupancy] using Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun i => a i = u))
    have hu'_le : occupancy a u' < m + 1 := Nat.lt_succ_of_le (by
      simpa [occupancy] using Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun i => a i = u'))
    let x₀ : Fin (m + 1) := ⟨occupancy a u, hu_le⟩
    let y₀ : Fin (m + 1) := ⟨occupancy a u', hu'_le⟩
    rw [Finset.sum_eq_single x₀]
    · rw [Finset.sum_eq_single y₀]
      · simp [x₀, y₀]
      · intro y _ hy
        have hne : occupancy a u' ≠ (y : ℕ) := fun h => hy (Fin.ext h.symm)
        simp [hne]
      · intro hy; exact absurd (Finset.mem_univ y₀) hy
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ => ?_
      have hne : occupancy a u ≠ (x : ℕ) := fun h => hx (Fin.ext h.symm)
      simp [hne]
    · intro hx; exact absurd (Finset.mem_univ x₀) hx
  let P : Fin (m + 1) → ℝ := fun x => ∑ y : Fin (m + 1), W x y
  let Q : Fin (m + 1) → ℝ := fun x => ∑ y : Fin (m + 1), β1 y * W x y
  have hA0 : (∑ a, α0 (occupancy a u) * mass p q a) = ∑ x : Fin (m + 1), α0 x * P x := by
    simpa [P, Finset.mul_sum] using hgroup2 α0 (fun _ => 1)
  have hA1 : (∑ a, α1 (occupancy a u) * mass p q a) = ∑ x : Fin (m + 1), α1 x * P x := by
    simpa [P, Finset.mul_sum] using hgroup2 α1 (fun _ => 1)
  have hB1 : (∑ a, α1 (occupancy a u) * β1 (occupancy a u') * mass p q a) =
      ∑ x : Fin (m + 1), α1 x * Q x := by
    rw [hgroup2 α1 β1]
    refine Finset.sum_congr rfl fun x _ => by
      simp only [Q, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
  have hB0 : (∑ a, α0 (occupancy a u) * β1 (occupancy a u') * mass p q a) =
      ∑ x : Fin (m + 1), α0 x * Q x := by
    rw [hgroup2 α0 β1]
    refine Finset.sum_congr rfl fun x _ => by
      simp only [Q, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
  rw [hA0, hA1, hB1, hB0]
  have hPQ : ∀ x₁ x₂ : Fin (m + 1), x₁ ≤ x₂ → P x₁ * Q x₂ ≤ Q x₁ * P x₂ := by
    intro x₁ x₂ hx
    have hminor : ∀ y₁ y₂ : Fin (m + 1), y₁ ≤ y₂ → W x₁ y₁ * W x₂ y₂ ≤ W x₁ y₂ * W x₂ y₁ := by
      intro y₁ y₂ hy
      have h := count_minors_of_orientation_bounds orientation_bound p hp q hq nq u u' huu'
        x₂ y₂ x₁ y₁ hx hy
      dsimp only [W]
      linarith
    have hβ_mono : Monotone (fun y : Fin (m + 1) => β1 y) := by
      intro y₁ y₂ hy
      dsimp only [β1, available]
      exact_mod_cast Nat.sub_le_sub_right (show (y₁ : ℕ) ≤ y₂ from hy) _
    have hwt := MathlibSolutions.FiniteOrder.WeightedTest.proof (W x₁) (W x₂) (fun y => β1 y)
      hβ_mono hminor
    dsimp only [P, Q]
    linarith
  have hpair : ∀ x₁ x₂ : Fin (m + 1),
      0 ≤ (α1 x₁ * α0 x₂ - α1 x₂ * α0 x₁) * (P x₁ * Q x₂ - Q x₁ * P x₂) := by
    intro x₁ x₂
    have hα_case : ∀ a b : Fin (m + 1), a ≤ b →
        α1 a * α0 b ≤ α1 b * α0 a := fun a b hab => by
      have h1 : α1 a ≤ α1 b := by
        dsimp only [α1, available]
        exact_mod_cast Nat.sub_le_sub_right (show (a : ℕ) ≤ b from hab) _
      have h2 : α0 b ≤ α0 a := by
        dsimp only [α0, available]
        exact_mod_cast Nat.sub_le_sub_right (Nat.sub_le_sub_left (show (a : ℕ) ≤ b from hab) m) _
      exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rcases le_total x₁ x₂ with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hα_case x₁ x₂ h)) (sub_nonpos.mpr (hPQ x₁ x₂ h))
    · exact mul_nonneg
        (sub_nonneg.mpr (hα_case x₂ x₁ h))
        (sub_nonneg.mpr (by linarith [hPQ x₂ x₁ h]))
  have hsum_nn : 0 ≤ ∑ x₁ : Fin (m + 1), ∑ x₂ : Fin (m + 1),
      (α1 x₁ * α0 x₂ - α1 x₂ * α0 x₁) * (P x₁ * Q x₂ - Q x₁ * P x₂) :=
    Finset.sum_nonneg fun x₁ _ => Finset.sum_nonneg fun x₂ _ => hpair x₁ x₂
  have hident :
      (∑ x₁ : Fin (m + 1), ∑ x₂ : Fin (m + 1),
        (α1 x₁ * α0 x₂ - α1 x₂ * α0 x₁) * (P x₁ * Q x₂ - Q x₁ * P x₂)) =
      2 * ((∑ x : Fin (m + 1), α1 x * P x) * (∑ x : Fin (m + 1), α0 x * Q x) -
           (∑ x : Fin (m + 1), α0 x * P x) * (∑ x : Fin (m + 1), α1 x * Q x)) := by
    have hterm : ∀ x₁ x₂ : Fin (m + 1),
        (α1 x₁ * α0 x₂ - α1 x₂ * α0 x₁) * (P x₁ * Q x₂ - Q x₁ * P x₂) =
        ((α1 x₁ * P x₁) * (α0 x₂ * Q x₂) - (α1 x₁ * Q x₁) * (α0 x₂ * P x₂)) +
        ((α0 x₁ * Q x₁) * (α1 x₂ * P x₂) - (α0 x₁ * P x₁) * (α1 x₂ * Q x₂)) :=
      fun _ _ => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

end PrivateSlotProof

@[expose] public section

namespace IntervalUrns

/-- Pairwise negative correlation of all uniformly shuffled slot indicators after
arbitrary slot pinnings, proved by combining Brändén–Huh Lorentzian ULC (same-urn
pairs) with Kahn–Neiman's orientation comparison (cross-urn pairs). -/
theorem pinnedSlotNC_of_lorentzian {m n : ℕ}
    (p : Fin m → Fin n → ℝ) (hp : ∀ r j, 0 ≤ p r j)
    (w : Fin n → ℕ → ℝ) (hw : ∀ j k, 0 ≤ w j k) (hord : ∀ j, Ordered (w j)) :
    PinnedSlotNC (mass p w) := by
  intro S v i hi j hj hij
  rcases i with ⟨u, s⟩
  rcases j with ⟨u', t⟩
  by_cases huu' : u = u'
  · subst huu'
    have hst : s ≠ t := fun h => hij (by rw [h])
    exact same_urn_slot_nc p hp w hw hord S v u s t hi hj hst
  · exact cross_urn_slot_nc p hp w hw hord S v u u' s t hi hj huu'

/-- Second (shuffled-slots + Brändén–Huh Lorentzian) kernel proof of negative
association for tilted competing-urn counts. -/
theorem tilted_count_NA_via_slots : MathlibProblems.CompetingUrns.TiltedCountNA.statement := by
  intro m n p hp w hw hord I J hIJ f g hf hg
  apply count_NA_of_slot_NC (mass p w) _ (pinnedSlotNC_of_lorentzian p hp w hw hord) I J hIJ f g hf hg
  intro a
  exact mul_nonneg (Finset.prod_nonneg fun r _ => hp r _) (Finset.prod_nonneg fun z _ => hw z _)

/-- **Conditional negative association of the slot indicators** for tilted
competing urns: after pinning any set of slots to any values, increasing tests
of disjoint sets of the remaining slots have nonpositive covariance. -/
theorem tilted_slot_CNA {m n : ℕ}
    (p : Fin m → Fin n → ℝ) (hp : ∀ r j, 0 ≤ p r j)
    (w : Fin n → ℕ → ℝ) (hw : ∀ j k, 0 ≤ w j k) (hord : ∀ j, Ordered (w j))
    (S : Finset (Slots m n)) (v : Slots m n → Bool)
    (I J : Finset (Slots m n)) (hI : I ⊆ S) (hJ : J ⊆ S) (disj : Disjoint I J)
    (f g : SlotSample m n → ℝ)
    (hf : FederMihail.across occupied I (pinnedMass (mass p w) S v) (pinnedMass (mass p w) S v) f)
    (hg : FederMihail.across occupied J (pinnedMass (mass p w) S v) (pinnedMass (mass p w) S v) g) :
    negCov (pinnedMass (mass p w) S v) f g :=
  slot_CNA_of_slot_NC (mass p w)
    (fun _ => mul_nonneg (Finset.prod_nonneg fun r _ => hp r _) (Finset.prod_nonneg fun z _ => hw z _))
    (pinnedSlotNC_of_lorentzian p hp w hw hord) S v I J hI hJ disj f g hf hg

/-- Second (shuffled-slots + Brändén–Huh Lorentzian) kernel proof of conditional
negative association for monotone interval reports (including Chan's Question 7.1). -/
theorem interval_report_CNA_via_slots :
    MathlibProblems.CompetingUrns.IntervalReportsCNA.statement :=
  interval_CNA_of_slot_NC fun p hp w hw hord => pinnedSlotNC_of_lorentzian p hp w hw hord

end IntervalUrns
