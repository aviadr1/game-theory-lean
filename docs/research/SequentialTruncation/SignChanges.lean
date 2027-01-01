import Mathlib

/-! Sign changes.  If a real-rooted polynomial is positive on `[1, ∞)` and the partial sums of
its coefficients are nonnegative from `τ` on and positive at `τ`, they are positive from `τ` on. -/

namespace Trunc.Signs

open Polynomial

/-- `h` has `k` sign changes ending with a positive term at `n`. -/
def Alt : ℕ → (ℕ → ℝ) → ℕ → Prop
  | 0, h, n => 0 < h n
  | k + 1, h, n => 0 < h n ∧ ∃ m < n, Alt k (fun i => -h i) m

lemma Alt.pos : ∀ {k : ℕ} {h : ℕ → ℝ} {n : ℕ}, Alt k h n → 0 < h n
  | 0, _, _, H => H
  | _ + 1, _, _, H => H.1

lemma Alt.le : ∀ {k : ℕ} {h : ℕ → ℝ} {n : ℕ}, Alt k h n → k ≤ n
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, _, _, ⟨_, _, hm, H⟩ => (Nat.succ_le_succ H.le).trans hm

/-- Shift by one place. -/
def prev (h : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => h n

lemma prev_neg (h : ℕ → ℝ) (n : ℕ) : prev (fun i => -h i) n = -prev h n := by
  cases n <;> simp [prev]

/-- The start of the positive run that ends at `n`. -/
lemma run_start {r : ℝ} (hr : 0 < r) (h : ℕ → ℝ) : ∀ n, 0 < h n →
    ∃ l ≤ n, 0 < r * h l - prev h l ∧ ∀ m < n, h m ≤ 0 → m < l
  | 0, hn => ⟨0, le_rfl, by simpa [prev] using mul_pos hr hn, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | n + 1, hn => by
    by_cases h1 : h n ≤ 0
    · exact ⟨n + 1, le_rfl, by simp only [prev]; linarith [mul_pos hr hn], fun m hm _ => hm⟩
    · obtain ⟨l, hl, h2, h3⟩ := run_start hr h n (not_le.mp h1)
      refine ⟨l, hl.trans (Nat.le_succ n), h2, fun m hm hm0 => h3 m ?_ hm0⟩
      exact lt_of_le_of_ne (Nat.lt_succ_iff.mp hm) fun he => h1 (he ▸ hm0)

/-- Multiplying by `r - z` does not lose sign changes. -/
lemma Alt.lower {r : ℝ} (hr : 0 < r) : ∀ {k : ℕ} {h : ℕ → ℝ} {n : ℕ}, Alt k h n →
    ∃ l ≤ n, (∀ m < n, h m ≤ 0 → m < l) ∧ Alt k (fun i => r * h i - prev h i) l
  | 0, h, n, H => by
    obtain ⟨l, hl, h1, h2⟩ := run_start hr h n H
    exact ⟨l, hl, h2, h1⟩
  | k + 1, h, n, ⟨hn, m, hm, H⟩ => by
    obtain ⟨l, hl, h1, h2⟩ := run_start hr h n hn
    obtain ⟨m', hm', _, h3⟩ := H.lower hr
    have hneg : h m ≤ 0 := by have := H.pos; linarith
    refine ⟨l, hl, h2, h1, m', hm'.trans_lt (h2 m hm hneg), ?_⟩
    have : (fun i => -(r * h i - prev h i)) = fun i => r * -h i - prev (fun i => -h i) i := by
      funext i; rw [prev_neg]; ring
    rw [this]; exact h3

/-- Multiplying by `z + ρ`, `ρ ≥ 0`, creates no sign change. -/
lemma Alt.upper {ρ : ℝ} (hρ : 0 ≤ ρ) : ∀ {k : ℕ} {h : ℕ → ℝ} {n : ℕ},
    Alt k (fun i => ρ * h i + prev h i) n → ∃ l ≤ n, n ≤ l + 1 ∧ Alt k h l := by
  have key : ∀ {h : ℕ → ℝ} {n : ℕ}, 0 < ρ * h n + prev h n → ∃ l ≤ n, n ≤ l + 1 ∧ 0 < h l := by
    intro h n H
    by_cases h1 : 0 < h n
    · exact ⟨n, le_rfl, Nat.le_succ n, h1⟩
    · have h2 : 0 < prev h n := by nlinarith [mul_nonneg hρ (neg_nonneg.mpr (not_lt.mp h1))]
      cases n with
      | zero => simp [prev] at h2
      | succ n => exact ⟨n, Nat.le_succ n, le_rfl, h2⟩
  intro k
  induction k with
  | zero => intro h n H; exact key H
  | succ k ih =>
    rintro h n ⟨hn, m, hm, H⟩
    obtain ⟨l, hl, h1, h2⟩ := key hn
    have : (fun i => -(ρ * h i + prev h i)) = fun i => ρ * -h i + prev (fun i => -h i) i := by
      funext i; rw [prev_neg]; ring
    rw [this] at H
    obtain ⟨m', hm', _, h3⟩ := ih H
    refine ⟨l, hl, h1, h2, m', lt_of_le_of_ne (by omega) fun he => ?_, h3⟩
    have := h3.pos
    rw [he] at this; linarith

/-- Partial sums of the coefficients. -/
noncomputable def G (q : ℝ[X]) (i : ℕ) : ℝ := ∑ j ∈ Finset.range (i + 1), q.coeff j

lemma G_succ (q : ℝ[X]) (i : ℕ) : G q (i + 1) = G q i + q.coeff (i + 1) := Finset.sum_range_succ _ _

lemma G_large {q : ℝ[X]} {N : ℕ} (h : q.natDegree ≤ N) : G q N = q.eval 1 := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le h)]; simp [G]

lemma coeff_mul_linear (q : ℝ[X]) (r : ℝ) (i : ℕ) :
    (q * (X - C r)).coeff i = prev q.coeff i - r * q.coeff i := by
  rw [mul_sub, coeff_sub, coeff_mul_C]
  cases i with
  | zero => simp [prev, mul_comm]
  | succ i => rw [coeff_mul_X]; simp only [prev]; ring

lemma G_mul_linear (q : ℝ[X]) (r : ℝ) : ∀ i, G (q * (X - C r)) i = prev (G q) i - r * G q i
  | 0 => by simp [G, coeff_mul_linear, prev]
  | i + 1 => by
    rw [G_succ, G_mul_linear q r i, coeff_mul_linear, G_succ]
    cases i with
    | zero => simp [prev, G]; ring
    | succ i => simp only [prev]; rw [G_succ]; ring

lemma coeff_eq_G (q : ℝ[X]) (i : ℕ) : q.coeff i = 1 * G q i - prev (G q) i := by
  cases i with
  | zero => simp [G, prev]
  | succ i => simp only [prev]; rw [G_succ]; ring

/-- Upper bound: at most as many sign changes as positive roots. -/
lemma alt_le_card {c : ℝ} {P Z : Multiset ℝ} (hZ : ∀ r ∈ Z, r ≤ 0) : ∀ {k n : ℕ},
    Alt k (C c * (P.map fun r => X - C r).prod * (Z.map fun r => X - C r).prod).coeff n →
      k ≤ P.card := by
  induction Z using Multiset.induction with
  | empty =>
    intro k n H
    rw [Multiset.map_zero, Multiset.prod_zero, mul_one] at H
    refine H.le.trans ?_
    by_contra hn
    have h0 := H.pos
    rw [coeff_eq_zero_of_natDegree_lt] at h0
    · exact lt_irrefl _ h0
    · refine (natDegree_C_mul_le _ _).trans_lt ?_
      rw [natDegree_multiset_prod_X_sub_C_eq_card]; omega
  | cons r Z ih =>
    intro k n H
    have h1 : C c * (P.map fun r => X - C r).prod * ((r ::ₘ Z).map fun r => X - C r).prod =
        (C c * (P.map fun r => X - C r).prod * (Z.map fun r => X - C r).prod) * (X - C r) := by
      rw [Multiset.map_cons, Multiset.prod_cons]; ring
    have h2 : (C c * (P.map fun r => X - C r).prod * ((r ::ₘ Z).map fun r => X - C r).prod).coeff =
        fun i => (-r) * (C c * (P.map fun r => X - C r).prod * (Z.map fun r => X - C r).prod).coeff i +
          prev (C c * (P.map fun r => X - C r).prod * (Z.map fun r => X - C r).prod).coeff i := by
      funext i; rw [h1, coeff_mul_linear]; ring
    rw [h2] at H
    obtain ⟨l, _, _, h3⟩ := H.upper (by linarith [hZ r (Multiset.mem_cons_self r Z)])
    exact ih (fun s hs => hZ s (Multiset.mem_cons_of_mem hs)) h3

/-- Lower bound for the partial sums. -/
lemma alt_G {c : ℝ} (hc : 0 < c) {P Z : Multiset ℝ} (hZ : ∀ r ∈ Z, r ≤ 0)
    (hP : ∀ r ∈ P, 0 < r ∧ r < 1) :
    0 < (C c * (Z.map fun r => X - C r).prod * (P.map fun r => X - C r).prod).eval 1 ∧
    ∃ N₀, ∀ N ≥ N₀, Alt P.card (G (C c * (Z.map fun r => X - C r).prod * (P.map fun r => X - C r).prod)) N := by
  induction P using Multiset.induction with
  | empty =>
    have hev : 0 < (C c * (Z.map fun r => X - C r).prod).eval 1 := by
      rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
      refine mul_pos hc (Multiset.prod_pos fun x hx => ?_)
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      simp only [Function.comp, eval_sub, eval_X, eval_C]
      linarith [hZ r hr]
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, Multiset.card_zero]
    exact ⟨hev, _, fun N hN => by change 0 < G _ N; rwa [G_large hN]⟩
  | cons r P ih =>
    obtain ⟨h1, N₀, h2⟩ := ih fun s hs => hP s (Multiset.mem_cons_of_mem hs)
    obtain ⟨hr0, hr1⟩ := hP r (Multiset.mem_cons_self r P)
    set q := C c * (Z.map fun r => X - C r).prod * (P.map fun r => X - C r).prod
    have hq : C c * (Z.map fun r => X - C r).prod * ((r ::ₘ P).map fun r => X - C r).prod =
        q * (X - C r) := by
      rw [Multiset.map_cons, Multiset.prod_cons]; ring
    rw [hq]
    have hev : 0 < (q * (X - C r)).eval 1 := by
      rw [eval_mul]; simp only [eval_sub, eval_X, eval_C]; exact mul_pos h1 (by linarith)
    obtain ⟨l, _, _, h3⟩ := (h2 N₀ le_rfl).lower hr0
    refine ⟨hev, max (q * (X - C r)).natDegree (l + 1), fun N hN => ?_⟩
    rw [Multiset.card_cons]
    refine ⟨by rw [G_large ((le_max_left _ _).trans hN)]; exact hev, l, by omega, ?_⟩
    have : (fun i => -G (q * (X - C r)) i) = fun i => r * G q i - prev (G q) i := by
      funext i; rw [G_mul_linear]; ring
    rw [this]; exact h3

/-- **The sign lemma.** -/
theorem partial_sums_pos {q : ℝ[X]} (hs : q.Splits) (hpos : ∀ z, 1 ≤ z → 0 < q.eval z) {τ : ℕ}
    (hG : ∀ l, τ ≤ l → 0 ≤ G q l) (hτ : 0 < G q τ) : ∀ l, τ ≤ l → 0 < G q l := by
  have hq0 : q ≠ 0 := by rintro rfl; simpa using hpos 1 le_rfl
  have hr1 : ∀ r ∈ q.roots, r < 1 := fun r hr => by
    by_contra h
    have := hpos r (not_lt.mp h)
    rw [(mem_roots hq0).mp hr] at this
    exact lt_irrefl _ this
  let P := q.roots.filter fun r => 0 < r
  let Z := q.roots.filter fun r => ¬ 0 < r
  have hprod : (q.roots.map fun r => X - C r).prod =
      (P.map fun r => X - C r).prod * (Z.map fun r => X - C r).prod := by
    rw [← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not]
  have hfac : q = C q.leadingCoeff * (q.roots.map fun r => X - C r).prod := hs.eq_prod_roots
  have hc : 0 < q.leadingCoeff := by
    have h1 := hpos 1 le_rfl
    rw [hfac, eval_mul, eval_C] at h1
    refine (pos_iff_pos_of_mul_pos h1).mpr ?_
    rw [eval_multiset_prod, Multiset.map_map]
    refine Multiset.prod_pos fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    simp only [Function.comp, eval_sub, eval_X, eval_C]
    linarith [hr1 r hr]
  have hZ : ∀ r ∈ Z, r ≤ 0 := fun r hr => not_lt.mp (Multiset.mem_filter.mp hr).2
  have hP : ∀ r ∈ P, 0 < r ∧ r < 1 := fun r hr =>
    ⟨(Multiset.mem_filter.mp hr).2, hr1 r (Multiset.mem_filter.mp hr).1⟩
  have hcoeff : ∀ j, τ < j → 0 ≤ q.coeff j := by
    intro j hj
    by_contra hneg
    push Not at hneg
    -- the partial sums have as many sign changes as there are positive roots, all before `τ`
    obtain ⟨_, N₀, hN⟩ := alt_G hc hZ hP
    rw [mul_assoc, mul_comm (Z.map _).prod, ← hprod, ← hfac] at hN
    have hGτ : Alt P.card (G q) τ := by
      have h1 := hN (max N₀ τ) (le_max_left _ _)
      cases hk : P.card with
      | zero => exact hτ
      | succ k =>
        rw [hk] at h1
        obtain ⟨_, m, _, h2⟩ := h1
        refine ⟨hτ, m, ?_, h2⟩
        by_contra hm
        have := h2.pos
        linarith [hG m (not_lt.mp hm)]
    obtain ⟨l, hl, _, h3⟩ := hGτ.lower one_pos
    have h4 : Alt P.card q.coeff l := by
      have : q.coeff = fun i => 1 * G q i - prev (G q) i := funext (coeff_eq_G q)
      rw [this]; exact h3
    -- two more sign changes: at `j` and at the leading coefficient
    have hjd : j < q.natDegree := by
      refine lt_of_le_of_ne (le_natDegree_of_ne_zero hneg.ne) fun h => ?_
      rw [h] at hneg; exact absurd hc (not_lt.mpr hneg.le)
    have h5 : Alt (P.card + 2) q.coeff q.natDegree :=
      ⟨hc, j, hjd, by linarith, l, hl.trans_lt hj, by simpa using h4⟩
    have h6 : q = C q.leadingCoeff * (P.map fun r => X - C r).prod * (Z.map fun r => X - C r).prod := by
      rw [mul_assoc, ← hprod]; exact hfac
    rw [h6] at h5
    have := alt_le_card hZ h5
    omega
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => exact hτ
  | succ l hl ih => rw [G_succ]; linarith [hcoeff (l + 1) (by omega)]

end Trunc.Signs
