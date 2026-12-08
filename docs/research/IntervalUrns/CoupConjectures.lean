module

public import research.IntervalUrns.LaminarAndConjectures
public import research.IntervalUrns.IntervalTheorem

@[expose] public section

namespace IntervalUrns.CoupConjectures

open IntervalUrns
open IntervalUrns.Extensions
open IntervalUrns.Conjectures
open IntervalUrns.FederMihail
open scoped BigOperators

noncomputable section

/-!
# Machine-Checked Resolutions of Coup-Driven Conjectures (`COUP_CONJECTURES.md`)

This module proves the following results unconditionally in Lean 4 (zero `sorry`, standard axioms):

1. **Conjecture C1 — Exact Converse for Non-Identical Competing Urns
   (`ordered_iff_preserves_competing_urn_na`)**:
   A nonnegative weight `w : ℕ → ℝ` preserves negative association across all non-identical
   competing-urn laws (with unit weights on all other urns) **if and only if** `Ordered w`.
2. **Conjecture C2 — Discrete Convolution & Poisson-Log-Concave Laminar CNA
   (`ordered_conv`, `laminar_poisson_lc_cna`, `coup_laminar_slow_play_cna`,
    `coup_slow_play_phase_transition`)**:
   - Ordinary discrete convolution preserves `Ordered` (proved directly from `tp2_mul_tp2`).
   - `laminar_iid_multinomial_cna` extends strictly to **Poisson-log-concave** leaf weights
     `Ordered (k ↦ w_j k / k!)`.
   - For exact single-role Coup deals with hand sizes `h_j` and per-player slow-play/bluff
     likelihoods `ℓ_j`, full laminar CNA holds whenever `Ordered (k ↦ C(h_j, k) * ℓ_j k)`.
   - On `h = (2, 1, 1), m = 2`, slow-playing Foreign Aid `(1, ε, ε)` has the exact phase
     transition `negCov μ_ε (D 1) (D 2) ↔ 1/4 ≤ ε`.
3. **Conjecture B1 (1-Round Full Theorem) — Dynamic Challenge–Reveal–Replace CNA
   (`count_law_NA_of_rr2`, `ordered_cr_sum`, `challenge_replace_cna`)**:
   Starting from any `Ordered`-tilted single-role Coup (multivariate hypergeometric) law,
   applying the asymmetric non-reversible Challenge–Reveal–Replace Markov operator `T_{p ↔ d}`
   followed by arbitrary product `Ordered` observations preserves both the 2-urn `RR2` minor
   and full negative association.
4. **Sharp Counterexamples**:
   - `nonlaminar_lower_threshold_counterexample`: even one-sided overlapping group claims
     `B₀ + B₁ ≥ 1` and `B₁ + B₂ ≥ 1` on `m = 2, n = 4` uniform i.i.d. balls give `Cov = +2/81 > 0`.
   - `greedy_ambassador_counterexample`: on `h = (2, 2, 4), m = 5, D₂ ≥ 3`, greedy Ambassador
     hoarding (`r = 2`) by Player 0 gives `Cov(D₀, D₂) = +1/98 > 0`.
-/

/-! ## Part 1: Exact Converse for Non-Identical Competing Urns (Conjecture C1) -/

private lemma localTest_single_coord {n : ℕ} (j : Fin n) :
    localTest ({j} : Finset (Fin n)) (fun x : Counts n => (x j : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    dsimp only
    exact Nat.cast_le.mpr (hxy j)
  · intro x y hxy
    dsimp only
    rw [hxy j (Finset.mem_singleton_self j)]

/-- A nonnegative sequence which is not `Ordered` either violates log-concavity at
three consecutive indices, or has an internal zero: two positive values `w a`,
`w c` with `a + 1 < c` and `w x = 0` for all `a < x < c`. -/
theorem not_ordered_cases {w : ℕ → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hnotOrd : ¬ Ordered w) :
    (∃ k, w (k + 1) * w (k + 1) < w k * w (k + 2)) ∨
      (∃ a c, a + 1 < c ∧ 0 < w a ∧ 0 < w c ∧ ∀ x, a < x → x < c → w x = 0) := by
  classical
  -- Use `ordered_of_adj_and_interval_support`: either an adjacent log-convexity violation
  -- or an internal zero hole `a < b < c` with `w a > 0, w b = 0, w c > 0`.
  have hviol : (∃ k, w (k + 1) * w (k + 1) < w k * w (k + 2)) ∨
      (∃ a b c, a < b ∧ b < c ∧ 0 < w a ∧ w b = 0 ∧ 0 < w c) := by
    by_contra hnone
    push Not at hnone
    apply hnotOrd
    apply ordered_of_adj_and_interval_support hw0 hnone.1
    intro a b c ha hb hac hcb
    by_cases h1 : a = c
    · rwa [← h1]
    · by_cases h2 : c = b
      · rwa [h2]
      · by_contra hwc0
        have hwc_eq : w c = 0 := le_antisymm (le_of_not_gt hwc0) (hw0 c)
        exact absurd hb (not_lt_of_ge (hnone.2 a c b (by omega) (by omega) ha hwc_eq))
  rcases hviol with ⟨k, hk⟩ | ⟨a₀, b₀, c₀, hab₀, hbc₀, ha₀, hb₀, hc₀⟩
  · exact Or.inl ⟨k, hk⟩
  · right
    -- Extract tight endpoints `a < b₀ < c` with `w a > 0, w c > 0` and `∀ x, a < x → x < c → w x = 0`.
    have hex_c : ∃ x, b₀ < x ∧ 0 < w x := ⟨c₀, hbc₀, hc₀⟩
    let c := Nat.find hex_c
    have hc_spec : b₀ < c ∧ 0 < w c := Nat.find_spec hex_c
    have hc_min : ∀ x, b₀ < x → x < c → w x = 0 := fun x hbx hxc =>
      le_antisymm (le_of_not_gt fun hpos => Nat.find_min hex_c hxc ⟨hbx, hpos⟩) (hw0 x)
    have hex_d : ∃ d, 1 ≤ d ∧ d ≤ b₀ ∧ 0 < w (b₀ - d) :=
      ⟨b₀ - a₀, by omega, by omega, by rwa [show b₀ - (b₀ - a₀) = a₀ by omega]⟩
    let d := Nat.find hex_d
    have hd_spec : 1 ≤ d ∧ d ≤ b₀ ∧ 0 < w (b₀ - d) := Nat.find_spec hex_d
    let a := b₀ - d
    have ha_lt_b : a < b₀ := by omega
    have hb_lt_c : b₀ < c := hc_spec.1
    have ha_pos : 0 < w a := hd_spec.2.2
    have hc_pos : 0 < w c := hc_spec.2
    have hzero_mid : ∀ x, a < x → x < c → w x = 0 := by
      intro x hax hxc
      by_cases hxb : x < b₀
      · have hlt : b₀ - x < d := by omega
        have h1 : ¬ (1 ≤ b₀ - x ∧ b₀ - x ≤ b₀ ∧ 0 < w (b₀ - (b₀ - x))) :=
          Nat.find_min hex_d hlt
        have hnot : ¬ (0 < w x) := fun hpos => h1 ⟨by omega, by omega, by rwa [show b₀ - (b₀ - x) = x by omega]⟩
        exact le_antisymm (le_of_not_gt hnot) (hw0 x)
      · by_cases heq : x = b₀
        · exact heq ▸ hb₀
        · exact hc_min x (by omega) hxc
    exact ⟨a, c, by omega, ha_pos, hc_pos, hzero_mid⟩

/-- The witness for a failure of log-concavity at `k, k + 1, k + 2`: `k + 2` balls and
three urns, with weight `w` on urn `0` and weight `1` on urns `1` and `2`. The first `k`
balls go to urn `0`, ball `k` chooses between urns `0` and `1`, and ball `k + 1` between
urns `0` and `2`. The law is carried by four assignments `A b1 b2`, where `b1` and `b2`
say whether urns `1` and `2` are occupied, with masses `w (k + 2)`, `w (k + 1)`,
`w (k + 1)` and `w k`. -/
theorem convexity_witness (w : ℕ → ℝ) (k : ℕ) :
    ∃ p : Fin (k + 2) → Fin 3 → ℝ, (∀ u j, 0 ≤ p u j) ∧
      ∃ A : Bool → Bool → Fin (k + 2) → Fin 3,
        (∀ b1 b2, occupancy (A b1 b2) 1 = if b1 then 1 else 0) ∧
        (∀ b1 b2, occupancy (A b1 b2) 2 = if b2 then 1 else 0) ∧
        ∀ F : (Fin (k + 2) → Fin 3) → ℝ,
          (∑ a : Fin (k + 2) → Fin 3,
            mass p (Function.update (fun _ _ => 1) (0 : Fin 3) w) a * F a) =
          ∑ bb : Bool × Bool,
            w (k + (if bb.1 then 0 else 1) + (if bb.2 then 0 else 1)) * F (A bb.1 bb.2) := by
  classical
  let p : Fin (k + 2) → Fin 3 → ℝ := fun u j =>
    if u.val < k then (if j = 0 then 1 else 0)
    else if u.val = k then (if j = 0 ∨ j = 1 then 1 else 0)
    else (if j = 0 ∨ j = 2 then 1 else 0)
  have hp : ∀ u j, 0 ≤ p u j := fun u j => by dsimp only [p]; split_ifs <;> norm_num
  let mkA (b1 b2 : Bool) : Fin (k + 2) → Fin 3 := fun u =>
    if u.val < k then 0
    else if u.val = k then (if b1 then 1 else 0)
    else (if b2 then 2 else 0)
  have hmk_inj : Function.Injective (fun bb : Bool × Bool => mkA bb.1 bb.2) := by
    rintro ⟨b1, b2⟩ ⟨c1, c2⟩ heq
    have h1 := congrFun heq ⟨k, by omega⟩
    have h2 := congrFun heq ⟨k + 1, by omega⟩
    simp only [mkA, lt_irrefl, ↓reduceIte, show ¬ (k + 1 < k) by omega,
      show ¬ (k + 1 = k) by omega] at h1 h2
    ext <;> cases b1 <;> cases c1 <;> cases b2 <;> cases c2 <;> simp_all
  have hprod_zero (a : Fin (k + 2) → Fin 3) (hnot : ∀ bb : Bool × Bool, a ≠ mkA bb.1 bb.2) :
      (∏ u : Fin (k + 2), p u (a u)) = 0 := by
    apply Finset.prod_eq_zero_iff.mpr
    by_contra hall; push Not at hall
    have hlt : ∀ u : Fin (k + 2), u.val < k → a u = 0 := by
      intro u hu
      have h := hall u (Finset.mem_univ u)
      dsimp only [p] at h; simp only [hu, ↓reduceIte] at h
      by_contra hne; exact h (by simp [hne])
    have heqk : a ⟨k, by omega⟩ = 0 ∨ a ⟨k, by omega⟩ = 1 := by
      have h := hall ⟨k, by omega⟩ (Finset.mem_univ _)
      dsimp only [p] at h; simp only [lt_irrefl, ↓reduceIte] at h
      by_contra hne; exact h (by simp [hne])
    have heqk1 : a ⟨k + 1, by omega⟩ = 0 ∨ a ⟨k + 1, by omega⟩ = 2 := by
      have h := hall ⟨k + 1, by omega⟩ (Finset.mem_univ _)
      dsimp only [p] at h
      simp only [show ¬ (k + 1 < k) by omega, show ¬ (k + 1 = k) by omega, ↓reduceIte] at h
      by_contra hne; exact h (by simp [hne])
    let b1 : Bool := decide (a ⟨k, by omega⟩ = 1)
    let b2 : Bool := decide (a ⟨k + 1, by omega⟩ = 2)
    apply hnot (b1, b2)
    funext u
    by_cases h1 : u.val < k
    · simp [mkA, h1, hlt u h1]
    · by_cases h2 : u.val = k
      · have hu : u = ⟨k, by omega⟩ := Fin.ext h2
        rw [hu]
        rcases heqk with h0 | h1'
        · simp [mkA, b1, h0]
        · simp [mkA, b1, h1']
      · have h3 : u.val = k + 1 := by omega
        have hu : u = ⟨k + 1, by omega⟩ := Fin.ext h3
        rw [hu]
        rcases heqk1 with h0 | h2'
        · simp [mkA, b2, h0, show ¬ (k + 1 < k) by omega]
        · simp [mkA, b2, h2', show ¬ (k + 1 < k) by omega]
  have hprod_one (b1 b2 : Bool) : (∏ u : Fin (k + 2), p u (mkA b1 b2 u)) = 1 := by
    apply Finset.prod_eq_one; intro u _
    dsimp only [p, mkA]
    by_cases h1 : u.val < k
    · simp [h1]
    · by_cases h2 : u.val = k
      · cases b1 <;> simp [h2]
      · cases b2 <;> simp [h1, h2]
  have hocc0 (b1 b2 : Bool) :
      occupancy (mkA b1 b2) 0 = k + (if b1 then 0 else 1) + (if b2 then 0 else 1) := by
    unfold occupancy
    have hsplit : (Finset.univ.filter fun u : Fin (k + 2) => mkA b1 b2 u = 0) =
        (Finset.univ.filter fun u : Fin (k + 2) => u.val < k) ∪
        (if b1 then ∅ else {⟨k, by omega⟩}) ∪
        (if b2 then ∅ else {⟨k + 1, by omega⟩}) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases h1 : u.val < k
      · simp [mkA, h1]
      · by_cases h2 : u.val = k
        · have hu : u = ⟨k, by omega⟩ := Fin.ext h2
          rw [hu]; cases b1 <;> cases b2 <;> simp [mkA, Fin.ext_iff]
        · have h3 : u.val = k + 1 := by omega
          have hu : u = ⟨k + 1, by omega⟩ := Fin.ext h3
          rw [hu]; cases b1 <;> cases b2 <;> simp [mkA, Fin.ext_iff,
            show ¬ (k + 1 < k) by omega]
    rw [hsplit]
    have hd1 : Disjoint (Finset.univ.filter fun u : Fin (k + 2) => u.val < k)
        (if b1 then ∅ else {⟨k, by omega⟩}) := by
      cases b1 <;> simp [Finset.disjoint_singleton_right]
    have hd2 : Disjoint ((Finset.univ.filter fun u : Fin (k + 2) => u.val < k) ∪
        (if b1 then ∅ else {⟨k, by omega⟩}))
        (if b2 then ∅ else {⟨k + 1, by omega⟩}) := by
      cases b1 <;> cases b2 <;> simp [Finset.disjoint_singleton_right, Fin.ext_iff]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hcard_lt : (Finset.univ.filter fun u : Fin (k + 2) => u.val < k).card = k := by
      refine Finset.card_bij (fun u hu => (⟨u.val, (Finset.mem_filter.mp hu).2⟩ : Fin k))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun v _ => ⟨⟨v.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩)
      |>.trans (by simp)
    rw [hcard_lt]; cases b1 <;> cases b2 <;> simp
  have hocc1 (b1 b2 : Bool) : occupancy (mkA b1 b2) 1 = if b1 then 1 else 0 := by
    unfold occupancy
    have hset : (Finset.univ.filter fun u : Fin (k + 2) => mkA b1 b2 u = 1) =
        if b1 then {⟨k, by omega⟩} else ∅ := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : u.val < k
      · cases b1 <;> simp [mkA, h1, Fin.ext_iff]; omega
      · by_cases h2 : u.val = k
        · have hu : u = ⟨k, by omega⟩ := Fin.ext h2
          rw [hu]; cases b1 <;> simp [mkA]
        · have h3 : u.val = k + 1 := by omega
          have hu : u = ⟨k + 1, by omega⟩ := Fin.ext h3
          rw [hu]; cases b1 <;> cases b2 <;> simp [mkA, Fin.ext_iff,
            show ¬ (k + 1 < k) by omega]
    rw [hset]; cases b1 <;> simp
  have hocc2 (b1 b2 : Bool) : occupancy (mkA b1 b2) 2 = if b2 then 1 else 0 := by
    unfold occupancy
    have hset : (Finset.univ.filter fun u : Fin (k + 2) => mkA b1 b2 u = 2) =
        if b2 then {⟨k + 1, by omega⟩} else ∅ := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : u.val < k
      · cases b2 <;> simp [mkA, h1, Fin.ext_iff]; omega
      · by_cases h2 : u.val = k
        · have hu : u = ⟨k, by omega⟩ := Fin.ext h2
          rw [hu]; cases b1 <;> cases b2 <;> simp [mkA, Fin.ext_iff]
        · have h3 : u.val = k + 1 := by omega
          have hu : u = ⟨k + 1, by omega⟩ := Fin.ext h3
          rw [hu]; cases b2 <;> simp [mkA, show ¬ (k + 1 < k) by omega]
    rw [hset]; cases b2 <;> simp
  have hmass_mk (b1 b2 : Bool) :
      mass p (Function.update (fun _ _ => 1) (0 : Fin 3) w) (mkA b1 b2) =
        w (k + (if b1 then 0 else 1) + (if b2 then 0 else 1)) := by
    unfold mass
    rw [hprod_one, one_mul, Fin.prod_univ_three,
      Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0), hocc0]
    ring
  have hsum_reduce (F : (Fin (k + 2) → Fin 3) → ℝ) :
      (∑ a : Fin (k + 2) → Fin 3,
        mass p (Function.update (fun _ _ => 1) (0 : Fin 3) w) a * F a) =
      ∑ bb : Bool × Bool,
        w (k + (if bb.1 then 0 else 1) + (if bb.2 then 0 else 1)) * F (mkA bb.1 bb.2) := by
    rw [← Finset.sum_subset (s₁ := Finset.univ.image (fun bb : Bool × Bool => mkA bb.1 bb.2))
      (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun x _ y _ h => hmk_inj h)]
      apply Finset.sum_congr rfl; intro bb _
      rw [hmass_mk]
    · intro a _ hnot
      have h0 : (∏ u : Fin (k + 2), p u (a u)) = 0 := hprod_zero a (fun bb h =>
        hnot (Finset.mem_image.mpr ⟨bb, Finset.mem_univ _, h.symm⟩))
      simp [mass, h0]
  exact ⟨p, hp, mkA, hocc1, hocc2, hsum_reduce⟩

/-- The witness for an internal zero `w x = 0` for `a < x < c`: `c` balls and three urns,
with weight `w` on urn `0` and weight `1` on urns `1` and `2`. The first `a` balls go to urn
`0`, ball `a` chooses between urns `0` and `1`, and the later balls between urns `0` and `2`.
The law is carried by two assignments: all balls in urn `0`, with mass `w c`, and no free
ball in urn `0`, with mass `w a`. -/
theorem gap_witness (w : ℕ → ℝ) (a c : ℕ) (hac : a + 1 < c)
    (hzero_mid : ∀ x, a < x → x < c → w x = 0) :
    ∃ p : Fin c → Fin 3 → ℝ, (∀ u j, 0 ≤ p u j) ∧
      ∃ aAll0 aSplit : Fin c → Fin 3,
        occupancy aAll0 1 = 0 ∧ occupancy aAll0 2 = 0 ∧
        occupancy aSplit 1 = 1 ∧ occupancy aSplit 2 = c - a - 1 ∧
        ∀ F : (Fin c → Fin 3) → ℝ,
          (∑ f_a : Fin c → Fin 3,
            mass p (Function.update (fun _ _ => 1) (0 : Fin 3) w) f_a * F f_a) =
          w c * F aAll0 + w a * F aSplit := by
  classical
  let p : Fin c → Fin 3 → ℝ := fun u j =>
    if u.val < a then (if j = 0 then 1 else 0)
    else if u.val = a then (if j = 0 ∨ j = 1 then 1 else 0)
    else (if j = 0 ∨ j = 2 then 1 else 0)
  have hp : ∀ u j, 0 ≤ p u j := fun u j => by dsimp only [p]; split_ifs <;> norm_num
  let aAll0 : Fin c → Fin 3 := fun _ => 0
  let aSplit : Fin c → Fin 3 := fun u =>
    if u.val < a then 0 else if u.val = a then 1 else 2
  have hne_two : aAll0 ≠ aSplit := by
    intro h
    have := congrFun h ⟨a, by omega⟩
    simp [aAll0, aSplit] at this
  have hmass_other (f_a : Fin c → Fin 3) (h1 : f_a ≠ aAll0) (h2 : f_a ≠ aSplit) :
      mass p (Function.update (fun _ _ => 1) (0 : Fin 3) w) f_a = 0 := by
    unfold mass
    by_cases hprod : (∏ u : Fin c, p u (f_a u)) = 0
    · rw [hprod, zero_mul]
    · have hall : ∀ u : Fin c, p u (f_a u) ≠ 0 := fun u hu =>
        hprod (Finset.prod_eq_zero (Finset.mem_univ u) hu)
      have hlt : ∀ u : Fin c, u.val < a → f_a u = 0 := by
        intro u hu
        have h := hall u; dsimp only [p] at h; simp only [hu, ↓reduceIte] at h
        by_contra hne; exact h (by simp [hne])
      have heqa : f_a ⟨a, by omega⟩ = 0 ∨ f_a ⟨a, by omega⟩ = 1 := by
        have h := hall ⟨a, by omega⟩; dsimp only [p] at h
        simp only [lt_irrefl, ↓reduceIte] at h
        by_contra hne; exact h (by simp [hne])
      have hgta : ∀ u : Fin c, a < u.val → f_a u = 0 ∨ f_a u = 2 := by
        intro u hu
        have h := hall u; dsimp only [p] at h
        simp only [show ¬ (u.val < a) by omega, show ¬ (u.val = a) by omega, ↓reduceIte] at h
        by_contra hne; exact h (by simp [hne])
      have hge_a : a ≤ occupancy f_a 0 := by
        unfold occupancy
        have hsub : (Finset.univ.filter fun u : Fin c => u.val < a) ⊆
            Finset.univ.filter (fun u : Fin c => f_a u = 0) := by
          intro u hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt u (Finset.mem_filter.mp hu).2⟩
        have hcard_lt : (Finset.univ.filter fun u : Fin c => u.val < a).card = a := by
          refine Finset.card_bij (fun u hu => (⟨u.val, (Finset.mem_filter.mp hu).2⟩ : Fin a))
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun v _ => ⟨⟨v.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩)
          |>.trans (by simp)
        rw [← hcard_lt]; exact Finset.card_le_card hsub
      have hle_c : occupancy f_a 0 ≤ c := by
        simpa [occupancy] using Finset.card_filter_le Finset.univ (fun u : Fin c => f_a u = 0)
      have hne_c : occupancy f_a 0 ≠ c := by
        intro heq
        apply h1; funext u
        have hfull : (Finset.univ.filter fun v : Fin c => f_a v = 0) = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa [occupancy] using heq.ge)
        dsimp only [aAll0]
        have hm : u ∈ Finset.univ.filter (fun v : Fin c => f_a v = 0) := by
          rw [hfull]; exact Finset.mem_univ u
        exact (Finset.mem_filter.mp hm).2
      have hne_a : occupancy f_a 0 ≠ a := by
        intro heq
        apply h2; funext u
        have hsub : (Finset.univ.filter fun v : Fin c => v.val < a) ⊆
            Finset.univ.filter (fun v : Fin c => f_a v = 0) := by
          intro v hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt v (Finset.mem_filter.mp hv).2⟩
        have hcard_lt : (Finset.univ.filter fun v : Fin c => v.val < a).card = a := by
          refine Finset.card_bij (fun v hv => (⟨v.val, (Finset.mem_filter.mp hv).2⟩ : Fin a))
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun v _ => ⟨⟨v.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩)
          |>.trans (by simp)
        have heq_set : (Finset.univ.filter fun v : Fin c => f_a v = 0) =
            Finset.univ.filter fun v : Fin c => v.val < a :=
          (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_lt]; exact heq.le)).symm
        by_cases h1' : u.val < a
        · simp [aSplit, h1', hlt u h1']
        · have hnz : f_a u ≠ 0 := by
            intro h0
            have hmem : u ∈ Finset.univ.filter (fun v : Fin c => f_a v = 0) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
            rw [heq_set] at hmem
            exact h1' (Finset.mem_filter.mp hmem).2
          by_cases h2' : u.val = a
          · have hu : u = ⟨a, by omega⟩ := Fin.ext h2'
            rw [hu]
            have h1val : f_a ⟨a, by omega⟩ = 1 := heqa.resolve_left (by rwa [← hu])
            simp [aSplit, h1val]
          · have h2val : f_a u = 2 := (hgta u (by omega)).resolve_left hnz
            simp [aSplit, h1', h2', h2val]
      have hw0_mid : w (occupancy f_a 0) = 0 := hzero_mid _ (by omega) (by omega)
      rw [Fin.prod_univ_three, Function.update_self, hw0_mid]
      ring
  have hmass_all0 : mass p (Function.update (fun _ _ => 1) (0 : Fin 3) w) aAll0 = w c := by
    unfold mass
    have hp1 : (∏ u : Fin c, p u (aAll0 u)) = 1 := by
      apply Finset.prod_eq_one; intro u _; dsimp only [p, aAll0]
      by_cases h1 : u.val < a
      · simp [h1]
      · by_cases h2 : u.val = a <;> simp [h1, h2]
    have ho0 : occupancy aAll0 0 = c := by simp [occupancy, aAll0]
    rw [hp1, one_mul, Fin.prod_univ_three,
      Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0), ho0]
    ring
  have hmass_split : mass p (Function.update (fun _ _ => 1) (0 : Fin 3) w) aSplit = w a := by
    unfold mass
    have hp1 : (∏ u : Fin c, p u (aSplit u)) = 1 := by
      apply Finset.prod_eq_one; intro u _; dsimp only [p, aSplit]
      by_cases h1 : u.val < a
      · simp [h1]
      · by_cases h2 : u.val = a <;> simp [h1, h2]
    have ho0 : occupancy aSplit 0 = a := by
      unfold occupancy
      have hset : (Finset.univ.filter fun u : Fin c => aSplit u = 0) =
          Finset.univ.filter fun u : Fin c => u.val < a := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, aSplit]
        by_cases h1 : u.val < a
        · simp [h1]
        · by_cases h2 : u.val = a <;> simp [h1, h2]
      rw [hset]
      refine Finset.card_bij (fun u hu => (⟨u.val, (Finset.mem_filter.mp hu).2⟩ : Fin a))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun v _ => ⟨⟨v.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩)
      |>.trans (by simp)
    rw [hp1, one_mul, Fin.prod_univ_three,
      Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0), ho0]
    ring
  have ho_all0_1 : occupancy aAll0 1 = 0 := by simp [occupancy, aAll0]
  have ho_all0_2 : occupancy aAll0 2 = 0 := by simp [occupancy, aAll0]
  have ho_split_1 : occupancy aSplit 1 = 1 := by
    unfold occupancy
    have hset : (Finset.univ.filter fun u : Fin c => aSplit u = 1) = {⟨a, by omega⟩} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, aSplit]
      by_cases h1 : u.val < a
      · simp [h1, Fin.ext_iff]; omega
      · by_cases h2 : u.val = a
        · simp [h2, Fin.ext_iff]
        · simp [h1, h2, Fin.ext_iff]
    rw [hset]; simp
  have ho_split_2 : occupancy aSplit 2 = c - a - 1 := by
    unfold occupancy
    have hset : (Finset.univ.filter fun u : Fin c => aSplit u = 2) =
        Finset.univ.filter fun u : Fin c => a < u.val := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, aSplit]
      by_cases h1 : u.val < a
      · simp [h1]; omega
      · by_cases h2 : u.val = a
        · simp [h2]
        · simp [h1, h2]; omega
    rw [hset]
    refine Finset.card_bij (fun u hu => (⟨u.val - a - 1, by
        have := (Finset.mem_filter.mp hu).2; omega⟩ : Fin (c - a - 1)))
      (fun _ _ => Finset.mem_univ _)
      (fun u₁ hu₁ u₂ hu₂ h => by
        have h1 := (Finset.mem_filter.mp hu₁).2
        have h2 := (Finset.mem_filter.mp hu₂).2
        have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
      (fun v _ => ⟨⟨v.val + a + 1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
    |>.trans (by simp)
  have hsum_two (F : (Fin c → Fin 3) → ℝ) :
      (∑ f_a : Fin c → Fin 3,
        mass p (Function.update (fun _ _ => 1) (0 : Fin 3) w) f_a * F f_a) =
      w c * F aAll0 + w a * F aSplit := by
    rw [← Finset.sum_subset (s₁ := {aAll0, aSplit}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne_two, hmass_all0, hmass_split]
    · intro f_a _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [hmass_other f_a hnot.1 hnot.2, zero_mul]
  exact ⟨p, hp, aAll0, aSplit, ho_all0_1, ho_all0_2, ho_split_1, ho_split_2, hsum_two⟩


/-- **Conjecture C1 (`ordered_iff_preserves_competing_urn_na`)**:
A nonnegative weight `w : ℕ → ℝ` preserves negative association across all non-identical
competing-urn laws (even with unit weights on all other urns!) **if and only if** `Ordered w`. -/
theorem ordered_iff_preserves_competing_urn_na (w : ℕ → ℝ) (hw0 : ∀ k, 0 ≤ w k) :
    Ordered w ↔
      ∀ {m n : ℕ} (p : Fin m → Fin n → ℝ) (_ : ∀ u j, 0 ≤ p u j) (q : Fin n)
        (I J : Finset (Fin n)) (_ : Disjoint I J)
        (f g : Counts n → ℝ) (_ : localTest I f) (_ : localTest J g),
        negCov (mass p (Function.update (fun _ _ => 1) q w)) (f ∘ occupancy) (g ∘ occupancy) := by
  classical
  constructor
  · intro hw m n p hp q I J hIJ f g hf hg
    have hw'0 : ∀ j k, 0 ≤ Function.update (fun _ _ => (1 : ℝ)) q w j k := fun j k => by
      by_cases hj : j = q
      · subst hj; simpa using hw0 k
      · simp [Function.update_of_ne hj]
    have hw'ord : ∀ j, Ordered (Function.update (fun _ _ => (1 : ℝ)) q w j) := fun j => by
      by_cases hj : j = q
      · subst hj; simpa using hw
      · simp [Function.update_of_ne hj]; exact ordered_const 1
    exact tilted_count_NA m n p hp _ hw'0 hw'ord I J hIJ f g hf hg
  · intro hNA
    by_contra hnotOrd
    rcases not_ordered_cases hw0 hnotOrd with
      ⟨k, hk⟩ | ⟨a, c, hac, ha_pos, hc_pos, hzero_mid⟩
    · -- Case 1: `w (k + 1)^2 < w k * w (k + 2)`.
      obtain ⟨p, hp, mkA, hocc1, hocc2, hsum_reduce⟩ := convexity_witness w k
      have hnc := hNA p hp (0 : Fin 3) ({1} : Finset (Fin 3)) ({2} : Finset (Fin 3))
        (by decide) (fun x => (x 1 : ℝ)) (fun x => (x 2 : ℝ))
        (localTest_single_coord 1) (localTest_single_coord 2)
      unfold negCov at hnc
      have hZ : (∑ a : Fin (k + 2) → Fin 3, mass p (Function.update (fun _ _ => 1) 0 w) a) =
          w (k + 2) + 2 * w (k + 1) + w k := by
        have h1 := hsum_reduce (fun _ => (1 : ℝ))
        simp only [mul_one, Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte,
          Bool.false_eq_true, add_zero] at h1
        rw [h1]; ring
      have hS1 : (∑ a : Fin (k + 2) → Fin 3, mass p (Function.update (fun _ _ => 1) 0 w) a *
          ((occupancy a 1 : ℝ))) = w (k + 1) + w k := by
        have h1 := hsum_reduce (fun a => (occupancy a 1 : ℝ))
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, hocc1, ↓reduceIte,
          Bool.false_eq_true, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, add_zero] at h1
        rw [h1]; ring
      have hS2 : (∑ a : Fin (k + 2) → Fin 3, mass p (Function.update (fun _ _ => 1) 0 w) a *
          ((occupancy a 2 : ℝ))) = w (k + 1) + w k := by
        have h1 := hsum_reduce (fun a => (occupancy a 2 : ℝ))
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, hocc2, ↓reduceIte,
          Bool.false_eq_true, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, add_zero] at h1
        rw [h1]; ring
      have hS12 : (∑ a : Fin (k + 2) → Fin 3, mass p (Function.update (fun _ _ => 1) 0 w) a *
          ((occupancy a 1 : ℝ) * (occupancy a 2 : ℝ))) = w k := by
        have h1 := hsum_reduce (fun a => (occupancy a 1 : ℝ) * (occupancy a 2 : ℝ))
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, hocc1, hocc2, ↓reduceIte,
          Bool.false_eq_true, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, add_zero] at h1
        rw [h1]
      simp only [Function.comp_apply] at hnc
      rw [hZ, hS1, hS2, hS12] at hnc
      nlinarith
    · -- Case 2: an internal zero `w x = 0` for `a < x < c` with `w a > 0`, `w c > 0`.
      obtain ⟨p, hp, aAll0, aSplit, ho_all0_1, ho_all0_2, ho_split_1, ho_split_2, hsum_two⟩ :=
        gap_witness w a c hac hzero_mid
      have hnc := hNA p hp (0 : Fin 3) ({1} : Finset (Fin 3)) ({2} : Finset (Fin 3))
        (by decide) (fun x => (x 1 : ℝ)) (fun x => (x 2 : ℝ))
        (localTest_single_coord 1) (localTest_single_coord 2)
      unfold negCov at hnc
      have hZ := hsum_two (fun _ => (1 : ℝ))
      have hS1 := hsum_two (fun x => (occupancy x 1 : ℝ))
      have hS2 := hsum_two (fun x => (occupancy x 2 : ℝ))
      have hS12 := hsum_two (fun x => (occupancy x 1 : ℝ) * (occupancy x 2 : ℝ))
      simp only [mul_one, ho_all0_1, ho_all0_2, ho_split_1, ho_split_2, Nat.cast_zero,
        Nat.cast_one, mul_zero, zero_add, one_mul] at hZ hS1 hS2 hS12
      simp only [Function.comp_apply] at hnc
      rw [hZ, hS1, hS2, hS12] at hnc
      have hca_pos : (0 : ℝ) < ((c - a - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith [mul_pos ha_pos hc_pos]

/-! ## Part 2: Discrete Log-Concave Convolution & Poisson-Log-Concave Laminar CNA (Conjecture C2) -/

/-- Ordinary discrete convolution `(f * g)(k) = ∑_{r=0}^k f(r) * g(k - r)`. -/
def discConv (f g : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (k + 1), f r * g (k - r)

lemma discConv_nonneg {f g : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k) (hg0 : ∀ k, 0 ≤ g k) (k : ℕ) :
    0 ≤ discConv f g k :=
  Finset.sum_nonneg fun r _ => mul_nonneg (hf0 r) (hg0 (k - r))

/-- **Discrete Prékopa–Leindler / PF₂ Convolution Theorem (`ordered_conv`)**:
Ordinary discrete convolution of two nonnegative `Ordered` sequences is `Ordered`!
Proved cleanly in a few lines directly from `tp2_mul_tp2` and `tp2_sub_ordered`. -/
theorem ordered_conv {f g : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k) (hg0 : ∀ k, 0 ≤ g k)
    (hf : Ordered f) (hg : Ordered g) : Ordered (discConv f g) := by
  let Kf : ℕ → ℕ → ℝ := fun a b => if b ≤ a then f (a - b) else 0
  let Kg : ℕ → ℕ → ℝ := fun b c => if c ≤ b then g (b - c) else 0
  have hKf : TP2 Kf := tp2_sub_ordered hf0 hf
  have hKg : TP2 Kg := tp2_sub_ordered hg0 hg
  have hprod (M a c : ℕ) (haM : a ≤ M) (hca : c ≤ a) :
      (∑ b ∈ Finset.range (M + 1), Kf a b * Kg b c) = discConv f g (a - c) := by
    unfold discConv
    have hsub : Finset.Icc c a ⊆ Finset.range (M + 1) := by
      intro b hb; simp only [Finset.mem_Icc, Finset.mem_range] at hb ⊢; omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_bij (fun b _ => a - b) ?_ ?_ ?_ ?_
      · intro b hb; simp only [Finset.mem_Icc, Finset.mem_range] at hb ⊢; omega
      · intro b₁ hb₁ b₂ hb₂ heq; simp only [Finset.mem_Icc] at hb₁ hb₂; omega
      · intro r hr; simp only [Finset.mem_range] at hr
        exact ⟨a - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro b hb; simp only [Finset.mem_Icc] at hb
        simp only [Kf, Kg, hb.1, hb.2, ↓reduceIte, show a - c - (a - b) = b - c by omega]
    · intro b _ hnot
      simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
      dsimp only [Kf, Kg]
      rcases hnot with hlt | hgt
      · simp [show ¬ (c ≤ b) by omega]
      · simp [show ¬ (b ≤ a) by omega]
  intro i j hij
  have htp := tp2_mul_tp2 hKf hKg (j + 1) j (j + 1) 0 (j - i) (by omega) (by omega)
  dsimp only at htp
  rw [hprod (j + 1) j (j - i) (by omega) (by omega),
      hprod (j + 1) (j + 1) 0 le_rfl (by omega),
      hprod (j + 1) j 0 (by omega) (by omega),
      hprod (j + 1) (j + 1) (j - i) le_rfl (by omega)] at htp
  have h1 : j - (j - i) = i := by omega
  have h2 : j + 1 - 0 = j + 1 := by omega
  have h3 : j - 0 = j := by omega
  have h4 : j + 1 - (j - i) = i + 1 := by omega
  rw [h1, h2, h3, h4] at htp
  linarith

/-- **Poisson-Log-Concave Laminar Validity (`ValidPLC`)**:
Strictly weaker than `LaminarTree.Valid`: at every leaf `j`, we only require
`Ordered (k ↦ w_j k / k!)` (instead of `Ordered w_j`), allowing moderate log-convexity
up to the factorial slack (e.g., Coup slow-play likelihoods with `C(h_j, k) * ℓ_j k` log-concave)! -/
def ValidPLC {n : ℕ} : LaminarTree n → Prop
  | .leaf _ w => (∀ k, 0 ≤ w k) ∧ Ordered (fun k => w k / (k.factorial : ℝ))
  | .node h l r => Disjoint l.leaves r.leaves ∧ (∀ k, 0 ≤ h k) ∧ Ordered h ∧ ValidPLC l ∧ ValidPLC r

lemma weight_nonneg_plc {n : ℕ} {T : LaminarTree n} (hT : ValidPLC T) (x : Counts n) :
    0 ≤ T.weight x := by
  induction T with
  | leaf j w => exact hT.1 (x j)
  | node h l r ihl ihr =>
    exact mul_nonneg (mul_nonneg (hT.2.1 _) (ihl hT.2.2.2.1)) (ihr hT.2.2.2.2)

lemma validPLC_mulLeaf {n : ℕ} {T : LaminarTree n} (hT : ValidPLC T)
    (j₀ : Fin n) {mult : ℕ → ℝ} (hm0 : ∀ k, 0 ≤ mult k) (hm : Ordered mult) :
    ValidPLC (T.mulLeaf j₀ mult) := by
  induction T with
  | leaf j w =>
    dsimp only [LaminarTree.mulLeaf]
    split_ifs
    · refine ⟨fun k => mul_nonneg (hT.1 k) (hm0 k), ?_⟩
      have heq : (fun k => w k * mult k / (k.factorial : ℝ)) =
          fun k => (w k / (k.factorial : ℝ)) * mult k := by funext k; ring
      rw [heq]
      exact ordered_mul (fun k => div_nonneg (hT.1 k) (Nat.cast_nonneg _)) hm0 hT.2 hm
    · exact hT
  | node h l r ihl ihr =>
    exact ⟨by simpa [LaminarTree.leaves_mulLeaf] using hT.1,
      hT.2.1, hT.2.2.1, ihl hT.2.2.2.1, ihr hT.2.2.2.2⟩

lemma weight_mulLeaf_plc {n : ℕ} {T : LaminarTree n} (hT : ValidPLC T)
    (j₀ : Fin n) (mult : ℕ → ℝ) (x : Counts n) :
    (T.mulLeaf j₀ mult).weight x = T.weight x * if j₀ ∈ T.leaves then mult (x j₀) else 1 := by
  induction T with
  | leaf j w =>
    dsimp only [LaminarTree.mulLeaf, LaminarTree.leaves, LaminarTree.weight]
    by_cases h : j = j₀
    · subst h; simp
    · simp [h, Ne.symm h]
  | node h l r ihl ihr =>
    dsimp only [LaminarTree.mulLeaf, LaminarTree.leaves, LaminarTree.weight]
    rw [ihl hT.2.2.2.1, ihr hT.2.2.2.2, LaminarTree.leaves_mulLeaf, LaminarTree.leaves_mulLeaf]
    by_cases hl : j₀ ∈ l.leaves
    · have hr : j₀ ∉ r.leaves := Finset.disjoint_left.mp hT.1 hl
      simp [hl, hr]; ring
    · by_cases hr : j₀ ∈ r.leaves
      · simp [hl, hr]; ring
      · simp [hl, hr]

lemma treeAssignSum_nonneg_plc {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {T : LaminarTree n} (hT : ValidPLC T) (k : ℕ) :
    0 ≤ treeAssignSum p T k := by
  apply Finset.sum_nonneg; intro a _
  split_ifs
  · exact mul_nonneg (Finset.prod_nonneg fun u _ => hp _) (weight_nonneg_plc hT _)
  · exact le_rfl

/-- Under `ValidPLC T`, the normalized assignment sum `k ↦ treeAssignSum p T k / k!` is `Ordered`! -/
lemma treeAssignSum_div_fact_ordered {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {T : LaminarTree n} (hT : ValidPLC T) :
    Ordered (fun k => treeAssignSum p T k / (k.factorial : ℝ)) := by
  induction T with
  | leaf j w =>
    have hleaf : (fun k => treeAssignSum p (.leaf j w) k / (k.factorial : ℝ)) =
        fun k => (p j) ^ k * (w k / (k.factorial : ℝ)) := by
      funext k; unfold treeAssignSum laminarMass
      simp only [LaminarTree.leaves, LaminarTree.weight]
      rw [Finset.sum_eq_single (fun _ => j)]
      · have hocc : occupancy (fun _ : Fin k => j) j = k := by simp [occupancy]
        simp only [Finset.mem_singleton, implies_true, ↓reduceIte, hocc, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        ring
      · intro a _ hne
        have hnot : ¬ (∀ u, a u ∈ ({j} : Finset (Fin n))) := fun h =>
          hne (funext fun u => Finset.mem_singleton.mp (h u))
        simp only [hnot, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hleaf]
    exact ordered_mul (fun k => pow_nonneg (hp j) k)
      (fun k => div_nonneg (hT.1 k) (Nat.cast_nonneg _)) (ordered_pow (p j)) hT.2
  | node h l r ihl ihr =>
    have hnode : (fun k => treeAssignSum p (.node h l r) k / (k.factorial : ℝ)) =
        fun k => h k * discConv (fun s => treeAssignSum p l s / (s.factorial : ℝ))
          (fun t => treeAssignSum p r t / (t.factorial : ℝ)) k := by
      funext k
      have hs := node_split_sum p h l r hT.1 k (fun _ => True) (fun _ => True)
        (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
      have hA : treeAssignSum p (.node h l r) k =
          h k * ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) *
            treeAssignSum p l s * treeAssignSum p r (k - s) := by
        simpa only [treeAssignSum, and_true] using hs
      rw [hA, mul_div_assoc, div_eq_mul_inv, Finset.sum_mul]
      congr 1
      unfold discConv
      apply Finset.sum_congr rfl; intro s hs'
      have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs')
      have hch := choose_div_fact k s hsk
      rw [← div_eq_mul_inv]
      calc (Nat.choose k s : ℝ) * treeAssignSum p l s * treeAssignSum p r (k - s) / (k.factorial : ℝ)
          = ((Nat.choose k s : ℝ) / (k.factorial : ℝ)) * treeAssignSum p l s * treeAssignSum p r (k - s) := by ring
        _ = ((1 / (s.factorial : ℝ)) * (1 / ((k - s).factorial : ℝ))) * treeAssignSum p l s * treeAssignSum p r (k - s) := by rw [hch]
        _ = treeAssignSum p l s / (s.factorial : ℝ) * (treeAssignSum p r (k - s) / ((k - s).factorial : ℝ)) := by ring
    rw [hnode]
    exact ordered_mul hT.2.1
      (discConv_nonneg (fun s => div_nonneg (treeAssignSum_nonneg_plc hp hT.2.2.2.1 s) (Nat.cast_nonneg _))
        (fun t => div_nonneg (treeAssignSum_nonneg_plc hp hT.2.2.2.2 t) (Nat.cast_nonneg _)))
      hT.2.2.1 (ordered_conv
        (fun s => div_nonneg (treeAssignSum_nonneg_plc hp hT.2.2.2.1 s) (Nat.cast_nonneg _))
        (fun t => div_nonneg (treeAssignSum_nonneg_plc hp hT.2.2.2.2 t) (Nat.cast_nonneg _))
        (ihl hT.2.2.2.1) (ihr hT.2.2.2.2))

lemma treeLeafKernel_tp2_plc {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {T : LaminarTree n} (hT : ValidPLC T) (v : Fin n) (hv : v ∈ T.leaves) :
    TP2 (fun k i => treeLeafKernel p T v k i / (k.factorial : ℝ)) := by
  induction T with
  | leaf j w =>
    have hjv : v = j := Finset.mem_singleton.mp hv
    subst hjv
    have hdiag (k i : ℕ) :
        treeLeafKernel p (.leaf v w) v k i / (k.factorial : ℝ) =
        if k = i then (p v) ^ k * w k / (k.factorial : ℝ) else 0 := by
      unfold treeLeafKernel laminarMass
      simp only [LaminarTree.leaves, LaminarTree.weight]
      rw [Finset.sum_eq_single (fun _ => v)]
      · have hocc : occupancy (fun _ : Fin k => v) v = k := by simp [occupancy]
        simp only [Finset.mem_singleton, implies_true, hocc, true_and, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        split_ifs <;> ring
      · intro a _ hne
        have hnot : ¬ (∀ u, a u ∈ ({v} : Finset (Fin n))) := fun h =>
          hne (funext fun u => Finset.mem_singleton.mp (h u))
        simp only [hnot, false_and, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hw0 : ∀ k, 0 ≤ w k := hT.1
    intro k₁ k₂ i₁ i₂ hk hi
    dsimp only
    rw [hdiag, hdiag, hdiag, hdiag]
    split_ifs <;> first | exact le_rfl | (exfalso; omega) |
      (simp only [mul_zero, zero_mul]; exact mul_nonneg
        (div_nonneg (mul_nonneg (pow_nonneg (hp v) _) (hw0 _)) (Nat.cast_nonneg _))
        (div_nonneg (mul_nonneg (pow_nonneg (hp v) _) (hw0 _)) (Nat.cast_nonneg _))) |
      simp
  | node h l r ihl ihr =>
    rcases Finset.mem_union.mp hv with hvl | hvr
    · have hstep_eq (M k i : ℕ) (hkM : k ≤ M) :
          treeLeafKernel p (.node h l r) v k i / (k.factorial : ℝ) =
          ∑ s ∈ Finset.range (M + 1),
            (h k * (if s ≤ k then treeAssignSum p r (k - s) / ((k - s).factorial : ℝ) else 0)) *
            (treeLeafKernel p l v s i / (s.factorial : ℝ)) := by
        have hs := node_split_sum p h l r hT.1 k (fun x => x v = i) (fun _ => True)
          (fun x y hxy => by rw [hxy v hvl]) (fun _ _ _ => Iff.rfl)
        have hker : treeLeafKernel p (.node h l r) v k i =
            h k * ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) *
              treeLeafKernel p l v s i * treeAssignSum p r (k - s) := by
          simpa only [treeLeafKernel, treeAssignSum, and_true] using hs
        rw [hker, mul_div_assoc, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
        simp_rw [← div_eq_mul_inv]
        symm
        rw [← Finset.sum_subset (s₁ := Finset.range (k + 1)) (s₂ := Finset.range (M + 1))
          (by intro s hs'; simp only [Finset.mem_range] at hs' ⊢; omega)]
        · apply Finset.sum_congr rfl; intro s hs'
          have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs')
          rw [ite_eq_left hsk]
          have hch := choose_div_fact k s hsk
          symm
          calc h k * ((Nat.choose k s : ℝ) * treeLeafKernel p l v s i * treeAssignSum p r (k - s) / (k.factorial : ℝ))
              = h k * (((Nat.choose k s : ℝ) / (k.factorial : ℝ)) * treeLeafKernel p l v s i * treeAssignSum p r (k - s)) := by ring
            _ = h k * (((1 / (s.factorial : ℝ)) * (1 / ((k - s).factorial : ℝ))) * treeLeafKernel p l v s i * treeAssignSum p r (k - s)) := by rw [hch]
            _ = h k * (treeAssignSum p r (k - s) / ((k - s).factorial : ℝ)) * (treeLeafKernel p l v s i / (s.factorial : ℝ)) := by ring
        · intro s _ hnot
          have hsk : ¬ (s ≤ k) := by simp only [Finset.mem_range] at hnot; omega
          simp [hsk]
      intro k₁ k₂ i₁ i₂ hk hi
      dsimp only
      rw [hstep_eq k₂ k₁ i₁ hk, hstep_eq k₂ k₂ i₂ le_rfl,
          hstep_eq k₂ k₁ i₂ hk, hstep_eq k₂ k₂ i₁ le_rfl]
      exact tp2_mul_tp2
        (tp2_scale_rows (tp2_sub_ordered
          (fun d => div_nonneg (treeAssignSum_nonneg_plc hp hT.2.2.2.2 d) (Nat.cast_nonneg _))
          (treeAssignSum_div_fact_ordered hp hT.2.2.2.2)) hT.2.1)
        (ihl hT.2.2.2.1 hvl) k₂ k₁ k₂ i₁ i₂ hk hi
    · have hstep_eq (M k i : ℕ) (hkM : k ≤ M) :
          treeLeafKernel p (.node h l r) v k i / (k.factorial : ℝ) =
          ∑ t ∈ Finset.range (M + 1),
            (h k * (if t ≤ k then treeAssignSum p l (k - t) / ((k - t).factorial : ℝ) else 0)) *
            (treeLeafKernel p r v t i / (t.factorial : ℝ)) := by
        have hs := node_split_sum p h l r hT.1 k (fun _ => True) (fun x => x v = i)
          (fun _ _ _ => Iff.rfl) (fun x y hxy => by rw [hxy v hvr])
        have hker : treeLeafKernel p (.node h l r) v k i =
            h k * ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) *
              treeAssignSum p l s * treeLeafKernel p r v (k - s) i := by
          simpa only [treeLeafKernel, treeAssignSum, and_true, true_and] using hs
        have hrev :
            (∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) *
              treeAssignSum p l s * treeLeafKernel p r v (k - s) i) =
            ∑ t ∈ Finset.range (k + 1), (Nat.choose k t : ℝ) *
              treeAssignSum p l (k - t) * treeLeafKernel p r v t i := by
          refine Finset.sum_bij (fun s _ => k - s) ?_ ?_ ?_ ?_
          · intro s hs'; simp only [Finset.mem_range] at hs' ⊢; omega
          · intro s₁ hs₁ s₂ hs₂ heq; simp only [Finset.mem_range] at hs₁ hs₂; omega
          · intro t ht; simp only [Finset.mem_range] at ht
            exact ⟨k - t, Finset.mem_range.mpr (by omega), by omega⟩
          · intro s hs'; simp only [Finset.mem_range] at hs'
            have hsk : s ≤ k := by omega
            rw [Nat.choose_symm hsk, show k - (k - s) = s by omega]
        rw [hker, hrev, mul_div_assoc, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
        simp_rw [← div_eq_mul_inv]
        symm
        rw [← Finset.sum_subset (s₁ := Finset.range (k + 1)) (s₂ := Finset.range (M + 1))
          (by intro t ht'; simp only [Finset.mem_range] at ht' ⊢; omega)]
        · apply Finset.sum_congr rfl; intro t ht'
          have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht')
          rw [ite_eq_left htk]
          have hch := choose_div_fact k t htk
          symm
          calc h k * ((Nat.choose k t : ℝ) * treeAssignSum p l (k - t) * treeLeafKernel p r v t i / (k.factorial : ℝ))
              = h k * (((Nat.choose k t : ℝ) / (k.factorial : ℝ)) * treeAssignSum p l (k - t) * treeLeafKernel p r v t i) := by ring
            _ = h k * (((1 / (t.factorial : ℝ)) * (1 / ((k - t).factorial : ℝ))) * treeAssignSum p l (k - t) * treeLeafKernel p r v t i) := by rw [hch]
            _ = h k * (treeAssignSum p l (k - t) / ((k - t).factorial : ℝ)) * (treeLeafKernel p r v t i / (t.factorial : ℝ)) := by ring
        · intro t _ hnot
          have htk : ¬ (t ≤ k) := by simp only [Finset.mem_range] at hnot; omega
          simp [htk]
      intro k₁ k₂ i₁ i₂ hk hi
      dsimp only
      rw [hstep_eq k₂ k₁ i₁ hk, hstep_eq k₂ k₂ i₂ le_rfl,
          hstep_eq k₂ k₁ i₂ hk, hstep_eq k₂ k₂ i₁ le_rfl]
      exact tp2_mul_tp2
        (tp2_scale_rows (tp2_sub_ordered
          (fun d => div_nonneg (treeAssignSum_nonneg_plc hp hT.2.2.2.1 d) (Nat.cast_nonneg _))
          (treeAssignSum_div_fact_ordered hp hT.2.2.2.1)) hT.2.1)
        (ihr hT.2.2.2.2 hvr) k₂ k₁ k₂ i₁ i₂ hk hi

lemma laminar_weighted_pair_rr2_plc {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {T : LaminarTree n} (hT : ValidPLC T)
    (u v : Fin n) (hu : u ∈ T.leaves) (hv : v ∈ T.leaves) (huv : u ≠ v)
    (M : ℕ) (H : ℕ → ℝ) (hH0 : ∀ k, 0 ≤ H k) (hH : Ordered H) :
    RR2 (fun i j => ∑ k ∈ Finset.range (M + 1), H k * (treePairCell p T u v k i j / (k.factorial : ℝ))) := by
  induction T generalizing u v H with
  | leaf j _ =>
    have huj : u = j := Finset.mem_singleton.mp hu
    have hvj : v = j := Finset.mem_singleton.mp hv
    exact absurd (huj.trans hvj.symm) huv
  | node h l r ihl ihr =>
    let Hh : ℕ → ℝ := fun k => if k ≤ M then H k * h k else 0
    have hHh0 : ∀ k, 0 ≤ Hh k := fun k => by dsimp only [Hh]; split_ifs; exact mul_nonneg (hH0 k) (hT.2.1 k); exact le_rfl
    have hHh_ord : Ordered Hh := by
      have heq : Hh = fun k => (H k * h k) * (if k ≤ M then (1 : ℝ) else 0) := by
        funext k; dsimp only [Hh]; split_ifs <;> ring
      rw [heq]
      exact ordered_mul (fun k => mul_nonneg (hH0 k) (hT.2.1 k))
        (fun _ => by split_ifs <;> norm_num) (ordered_mul hH0 hT.2.1 hH hT.2.2.1) (ordered_upper_threshold M)
    rcases Finset.mem_union.mp hu with hul | hur <;> rcases Finset.mem_union.mp hv with hvl | hvr
    · -- Both in `l`
      have hAr0 : ∀ d, 0 ≤ treeAssignSum p r d / (d.factorial : ℝ) := fun d =>
        div_nonneg (treeAssignSum_nonneg_plc hp hT.2.2.2.2 d) (Nat.cast_nonneg _)
      have hAr_ord : Ordered (fun d => treeAssignSum p r d / (d.factorial : ℝ)) :=
        treeAssignSum_div_fact_ordered hp hT.2.2.2.2
      let H' : ℕ → ℝ := fun s => ∑ t ∈ Finset.range (M + 1), Hh (s + t) * (treeAssignSum p r t / (t.factorial : ℝ))
      have hH'0 : ∀ s, 0 ≤ H' s := fun s => Finset.sum_nonneg fun t _ => mul_nonneg (hHh0 _) (hAr0 _)
      have hH'_ord : Ordered H' := ordered_cross_corr hHh0 hAr0 hHh_ord hAr_ord M
      have heq_sum (i j : ℕ) :
          (∑ k ∈ Finset.range (M + 1), H k * (treePairCell p (.node h l r) u v k i j / (k.factorial : ℝ))) =
          ∑ s ∈ Finset.range (M + 1), H' s * (treePairCell p l u v s i j / (s.factorial : ℝ)) := by
        have hstep (k : ℕ) (hk : k ∈ Finset.range (M + 1)) :
            H k * (treePairCell p (.node h l r) u v k i j / (k.factorial : ℝ)) =
            ∑ s ∈ Finset.range (k + 1),
              Hh k * (treeAssignSum p r (k - s) / ((k - s).factorial : ℝ)) *
                (treePairCell p l u v s i j / (s.factorial : ℝ)) := by
          have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hs := node_split_sum p h l r hT.1 k (fun x => x u = i ∧ x v = j) (fun _ => True)
            (fun x y hxy => by rw [hxy u hul, hxy v hvl]) (fun _ _ _ => Iff.rfl)
          have hpc : treePairCell p (.node h l r) u v k i j =
              h k * ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) *
                treePairCell p l u v s i j * treeAssignSum p r (k - s) := by
            simpa only [treePairCell, treeAssignSum, and_true] using hs
          rw [hpc, mul_div_assoc, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          simp_rw [← div_eq_mul_inv]
          apply Finset.sum_congr rfl; intro s hs'
          have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs')
          have hch := choose_div_fact k s hsk
          simp only [Hh, hkM, ↓reduceIte]
          calc H k * (h k * ((Nat.choose k s : ℝ) * treePairCell p l u v s i j * treeAssignSum p r (k - s) / (k.factorial : ℝ)))
              = H k * h k * (((Nat.choose k s : ℝ) / (k.factorial : ℝ)) * treePairCell p l u v s i j * treeAssignSum p r (k - s)) := by ring
            _ = H k * h k * (((1 / (s.factorial : ℝ)) * (1 / ((k - s).factorial : ℝ))) * treePairCell p l u v s i j * treeAssignSum p r (k - s)) := by rw [hch]
            _ = H k * h k * (treeAssignSum p r (k - s) / ((k - s).factorial : ℝ)) * (treePairCell p l u v s i j / (s.factorial : ℝ)) := by ring
        rw [Finset.sum_congr rfl hstep]
        dsimp only [H']; simp_rw [Finset.sum_mul]
        have hLHS :
            (∑ k ∈ Finset.range (M + 1), ∑ s ∈ Finset.range (k + 1),
              Hh k * (treeAssignSum p r (k - s) / ((k - s).factorial : ℝ)) *
                (treePairCell p l u v s i j / (s.factorial : ℝ))) =
            ∑ k ∈ Finset.range (M + 1), ∑ s ∈ Finset.range (M + 1),
              if s ≤ k then Hh k * (treeAssignSum p r (k - s) / ((k - s).factorial : ℝ)) *
                (treePairCell p l u v s i j / (s.factorial : ℝ)) else 0 := by
          apply Finset.sum_congr rfl; intro k hk
          have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext s; simp only [Finset.mem_range, Finset.mem_filter]; omega
        rw [hLHS, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s hs
        have hsM : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [← Finset.sum_filter]; symm
        rw [← Finset.sum_subset (s₁ := Finset.range (M - s + 1)) (by intro t ht; simp only [Finset.mem_range] at ht ⊢; omega)]
        · refine Finset.sum_bij (fun t _ => s + t) ?_ ?_ ?_ ?_
          · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; omega
          · intro t₁ _ t₂ _ heq; omega
          · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
            exact ⟨k - s, Finset.mem_range.mpr (by omega), by omega⟩
          · intro t _; simp
        · intro t _ hnot
          have hgt : ¬ (s + t ≤ M) := by simp only [Finset.mem_range] at hnot; omega
          simp [Hh, hgt]
      intro i₁ i₂ j₁ j₂ hi hj; dsimp only
      rw [heq_sum, heq_sum, heq_sum, heq_sum]
      exact ihl hT.2.2.2.1 u v hul hvl huv H' hH'0 hH'_ord i₁ i₂ j₁ j₂ hi hj
    · -- `u ∈ l, v ∈ r`
      let Ku : ℕ → ℕ → ℝ := fun i s => treeLeafKernel p l u s i / (s.factorial : ℝ)
      let Kv : ℕ → ℕ → ℝ := fun t j => treeLeafKernel p r v t j / (t.factorial : ℝ)
      let Hmat : ℕ → ℕ → ℝ := fun s t => Hh (s + t)
      have hKu : TP2 Ku := tp2_transpose (treeLeafKernel_tp2_plc hp hT.2.2.2.1 u hul)
      have hKv : TP2 Kv := treeLeafKernel_tp2_plc hp hT.2.2.2.2 v hvr
      have hHmat : RR2 Hmat := rr2_add_ordered hHh0 hHh_ord
      have heq_prod (i j : ℕ) :
          (∑ k ∈ Finset.range (M + 1), H k * (treePairCell p (.node h l r) u v k i j / (k.factorial : ℝ))) =
          ∑ s ∈ Finset.range (M + 1), Ku i s * (∑ t ∈ Finset.range (M + 1), Hmat s t * Kv t j) := by
        have hstep (k : ℕ) (hk : k ∈ Finset.range (M + 1)) :
            H k * (treePairCell p (.node h l r) u v k i j / (k.factorial : ℝ)) =
            ∑ s ∈ Finset.range (k + 1), Ku i s * (Hmat s (k - s) * Kv (k - s) j) := by
          have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hs := node_split_sum p h l r hT.1 k (fun x => x u = i) (fun x => x v = j)
            (fun x y hxy => by rw [hxy u hul]) (fun x y hxy => by rw [hxy v hvr])
          have hpc : treePairCell p (.node h l r) u v k i j =
              h k * ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) *
                treeLeafKernel p l u s i * treeLeafKernel p r v (k - s) j := by
            simpa only [treePairCell, treeLeafKernel] using hs
          rw [hpc, mul_div_assoc, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          simp_rw [← div_eq_mul_inv]
          apply Finset.sum_congr rfl; intro s hs'
          have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs')
          have hch := choose_div_fact k s hsk
          have hadd : s + (k - s) = k := by omega
          simp only [Ku, Kv, Hmat, hadd, Hh, hkM, ↓reduceIte]
          calc H k * (h k * ((Nat.choose k s : ℝ) * treeLeafKernel p l u s i * treeLeafKernel p r v (k - s) j / (k.factorial : ℝ)))
              = H k * h k * (((Nat.choose k s : ℝ) / (k.factorial : ℝ)) * treeLeafKernel p l u s i * treeLeafKernel p r v (k - s) j) := by ring
            _ = H k * h k * (((1 / (s.factorial : ℝ)) * (1 / ((k - s).factorial : ℝ))) * treeLeafKernel p l u s i * treeLeafKernel p r v (k - s) j) := by rw [hch]
            _ = treeLeafKernel p l u s i / (s.factorial : ℝ) * (H k * h k * (treeLeafKernel p r v (k - s) j / ((k - s).factorial : ℝ))) := by ring
        rw [Finset.sum_congr rfl hstep]
        have hLHS :
            (∑ k ∈ Finset.range (M + 1), ∑ s ∈ Finset.range (k + 1), Ku i s * (Hmat s (k - s) * Kv (k - s) j)) =
            ∑ k ∈ Finset.range (M + 1), ∑ s ∈ Finset.range (M + 1),
              if s ≤ k then Ku i s * (Hmat s (k - s) * Kv (k - s) j) else 0 := by
          apply Finset.sum_congr rfl; intro k hk
          have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext s; simp only [Finset.mem_range, Finset.mem_filter]; omega
        rw [hLHS, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s hs
        have hsM : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [← Finset.sum_filter, Finset.mul_sum]; symm
        rw [← Finset.sum_subset (s₁ := Finset.range (M - s + 1)) (by intro t ht; simp only [Finset.mem_range] at ht ⊢; omega)]
        · refine Finset.sum_bij (fun t _ => s + t) ?_ ?_ ?_ ?_
          · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; omega
          · intro t₁ _ t₂ _ heq; omega
          · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
            exact ⟨k - s, Finset.mem_range.mpr (by omega), by omega⟩
          · intro t _; simp
        · intro t _ hnot
          have hgt : ¬ (s + t ≤ M) := by simp only [Finset.mem_range] at hnot; omega
          simp [Hmat, Hh, hgt]
      intro i₁ i₂ j₁ j₂ hi hj; dsimp only
      rw [heq_prod, heq_prod, heq_prod, heq_prod]
      exact tp2_mul_rr2 hKu (rr2_mul_tp2 hHmat hKv M) M i₁ i₂ j₁ j₂ hi hj
    · -- `u ∈ r, v ∈ l`
      let Kv : ℕ → ℕ → ℝ := fun j s => treeLeafKernel p l v s j / (s.factorial : ℝ)
      let Ku : ℕ → ℕ → ℝ := fun t i => treeLeafKernel p r u t i / (t.factorial : ℝ)
      let Hmat : ℕ → ℕ → ℝ := fun s t => Hh (s + t)
      have hKv : TP2 Kv := tp2_transpose (treeLeafKernel_tp2_plc hp hT.2.2.2.1 v hvl)
      have hKu : TP2 Ku := treeLeafKernel_tp2_plc hp hT.2.2.2.2 u hur
      have hHmat : RR2 Hmat := rr2_add_ordered hHh0 hHh_ord
      have heq_prod (i j : ℕ) :
          (∑ k ∈ Finset.range (M + 1), H k * (treePairCell p (.node h l r) u v k i j / (k.factorial : ℝ))) =
          ∑ s ∈ Finset.range (M + 1), Kv j s * (∑ t ∈ Finset.range (M + 1), Hmat s t * Ku t i) := by
        have hstep (k : ℕ) (hk : k ∈ Finset.range (M + 1)) :
            H k * (treePairCell p (.node h l r) u v k i j / (k.factorial : ℝ)) =
            ∑ s ∈ Finset.range (k + 1), Kv j s * (Hmat s (k - s) * Ku (k - s) i) := by
          have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hs := node_split_sum p h l r hT.1 k (fun x => x v = j) (fun x => x u = i)
            (fun x y hxy => by rw [hxy v hvl]) (fun x y hxy => by rw [hxy u hur])
          have hpc : treePairCell p (.node h l r) u v k i j =
              h k * ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) *
                treeLeafKernel p l v s j * treeLeafKernel p r u (k - s) i := by
            have hswap : treePairCell p (.node h l r) u v k i j =
                ∑ a : Fin k → Fin n,
                  if (∀ q, a q ∈ (LaminarTree.node h l r).leaves) ∧ occupancy a v = j ∧ occupancy a u = i
                  then laminarMass p (.node h l r) a else 0 := by
              unfold treePairCell; apply Finset.sum_congr rfl; intro a _
              congr 1; exact propext (by tauto)
            rw [hswap]; simpa only [treeLeafKernel] using hs
          rw [hpc, mul_div_assoc, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          simp_rw [← div_eq_mul_inv]
          apply Finset.sum_congr rfl; intro s hs'
          have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs')
          have hch := choose_div_fact k s hsk
          have hadd : s + (k - s) = k := by omega
          simp only [Ku, Kv, Hmat, hadd, Hh, hkM, ↓reduceIte]
          calc H k * (h k * ((Nat.choose k s : ℝ) * treeLeafKernel p l v s j * treeLeafKernel p r u (k - s) i / (k.factorial : ℝ)))
              = H k * h k * (((Nat.choose k s : ℝ) / (k.factorial : ℝ)) * treeLeafKernel p l v s j * treeLeafKernel p r u (k - s) i) := by ring
            _ = H k * h k * (((1 / (s.factorial : ℝ)) * (1 / ((k - s).factorial : ℝ))) * treeLeafKernel p l v s j * treeLeafKernel p r u (k - s) i) := by rw [hch]
            _ = treeLeafKernel p l v s j / (s.factorial : ℝ) * (H k * h k * (treeLeafKernel p r u (k - s) i / ((k - s).factorial : ℝ))) := by ring
        rw [Finset.sum_congr rfl hstep]
        have hLHS :
            (∑ k ∈ Finset.range (M + 1), ∑ s ∈ Finset.range (k + 1), Kv j s * (Hmat s (k - s) * Ku (k - s) i)) =
            ∑ k ∈ Finset.range (M + 1), ∑ s ∈ Finset.range (M + 1),
              if s ≤ k then Kv j s * (Hmat s (k - s) * Ku (k - s) i) else 0 := by
          apply Finset.sum_congr rfl; intro k hk
          have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext s; simp only [Finset.mem_range, Finset.mem_filter]; omega
        rw [hLHS, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s hs
        have hsM : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [← Finset.sum_filter, Finset.mul_sum]; symm
        rw [← Finset.sum_subset (s₁ := Finset.range (M - s + 1)) (by intro t ht; simp only [Finset.mem_range] at ht ⊢; omega)]
        · refine Finset.sum_bij (fun t _ => s + t) ?_ ?_ ?_ ?_
          · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; omega
          · intro t₁ _ t₂ _ heq; omega
          · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
            exact ⟨k - s, Finset.mem_range.mpr (by omega), by omega⟩
          · intro t _; simp
        · intro t _ hnot
          have hgt : ¬ (s + t ≤ M) := by simp only [Finset.mem_range] at hnot; omega
          simp [Hmat, Hh, hgt]
      intro i₁ i₂ j₁ j₂ hi hj; dsimp only
      rw [heq_prod, heq_prod, heq_prod, heq_prod]
      have hrr := tp2_mul_rr2 hKv (rr2_mul_tp2 hHmat hKu M) M j₁ j₂ i₁ i₂ hj hi
      dsimp only at hrr; linarith
    · -- Both in `r`
      have hAl0 : ∀ d, 0 ≤ treeAssignSum p l d / (d.factorial : ℝ) := fun d =>
        div_nonneg (treeAssignSum_nonneg_plc hp hT.2.2.2.1 d) (Nat.cast_nonneg _)
      have hAl_ord : Ordered (fun d => treeAssignSum p l d / (d.factorial : ℝ)) :=
        treeAssignSum_div_fact_ordered hp hT.2.2.2.1
      let H' : ℕ → ℝ := fun t => ∑ s ∈ Finset.range (M + 1), Hh (t + s) * (treeAssignSum p l s / (s.factorial : ℝ))
      have hH'0 : ∀ t, 0 ≤ H' t := fun t => Finset.sum_nonneg fun s _ => mul_nonneg (hHh0 _) (hAl0 _)
      have hH'_ord : Ordered H' := ordered_cross_corr hHh0 hAl0 hHh_ord hAl_ord M
      have heq_sum (i j : ℕ) :
          (∑ k ∈ Finset.range (M + 1), H k * (treePairCell p (.node h l r) u v k i j / (k.factorial : ℝ))) =
          ∑ t ∈ Finset.range (M + 1), H' t * (treePairCell p r u v t i j / (t.factorial : ℝ)) := by
        have hstep (k : ℕ) (hk : k ∈ Finset.range (M + 1)) :
            H k * (treePairCell p (.node h l r) u v k i j / (k.factorial : ℝ)) =
            ∑ t ∈ Finset.range (k + 1),
              Hh k * (treeAssignSum p l (k - t) / ((k - t).factorial : ℝ)) *
                (treePairCell p r u v t i j / (t.factorial : ℝ)) := by
          have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hs := node_split_sum p h l r hT.1 k (fun _ => True) (fun x => x u = i ∧ x v = j)
            (fun _ _ _ => Iff.rfl) (fun x y hxy => by rw [hxy u hur, hxy v hvr])
          have hpc : treePairCell p (.node h l r) u v k i j =
              h k * ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) *
                treeAssignSum p l s * treePairCell p r u v (k - s) i j := by
            simpa only [treePairCell, treeAssignSum, true_and, and_true] using hs
          have hrev :
              (∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) *
                treeAssignSum p l s * treePairCell p r u v (k - s) i j) =
              ∑ t ∈ Finset.range (k + 1), (Nat.choose k t : ℝ) *
                treeAssignSum p l (k - t) * treePairCell p r u v t i j := by
            refine Finset.sum_bij (fun s _ => k - s) ?_ ?_ ?_ ?_
            · intro s hs'; simp only [Finset.mem_range] at hs' ⊢; omega
            · intro s₁ hs₁ s₂ hs₂ heq; simp only [Finset.mem_range] at hs₁ hs₂; omega
            · intro t ht; simp only [Finset.mem_range] at ht
              exact ⟨k - t, Finset.mem_range.mpr (by omega), by omega⟩
            · intro s hs'; simp only [Finset.mem_range] at hs'
              rw [Nat.choose_symm (by omega : s ≤ k), show k - (k - s) = s by omega]
          rw [hpc, hrev, mul_div_assoc, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          simp_rw [← div_eq_mul_inv]
          apply Finset.sum_congr rfl; intro t ht'
          have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht')
          have hch := choose_div_fact k t htk
          simp only [Hh, hkM, ↓reduceIte]
          calc H k * (h k * ((Nat.choose k t : ℝ) * treeAssignSum p l (k - t) * treePairCell p r u v t i j / (k.factorial : ℝ)))
              = H k * h k * (((Nat.choose k t : ℝ) / (k.factorial : ℝ)) * treeAssignSum p l (k - t) * treePairCell p r u v t i j) := by ring
            _ = H k * h k * (((1 / (t.factorial : ℝ)) * (1 / ((k - t).factorial : ℝ))) * treeAssignSum p l (k - t) * treePairCell p r u v t i j) := by rw [hch]
            _ = H k * h k * (treeAssignSum p l (k - t) / ((k - t).factorial : ℝ)) * (treePairCell p r u v t i j / (t.factorial : ℝ)) := by ring
        rw [Finset.sum_congr rfl hstep]
        dsimp only [H']; simp_rw [Finset.sum_mul]
        have hLHS :
            (∑ k ∈ Finset.range (M + 1), ∑ t ∈ Finset.range (k + 1),
              Hh k * (treeAssignSum p l (k - t) / ((k - t).factorial : ℝ)) *
                (treePairCell p r u v t i j / (t.factorial : ℝ))) =
            ∑ k ∈ Finset.range (M + 1), ∑ t ∈ Finset.range (M + 1),
              if t ≤ k then Hh k * (treeAssignSum p l (k - t) / ((k - t).factorial : ℝ)) *
                (treePairCell p r u v t i j / (t.factorial : ℝ)) else 0 := by
          apply Finset.sum_congr rfl; intro k hk
          have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext t; simp only [Finset.mem_range, Finset.mem_filter]; omega
        rw [hLHS, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro t ht
        have htM : t ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        rw [← Finset.sum_filter]; symm
        rw [← Finset.sum_subset (s₁ := Finset.range (M - t + 1)) (by intro s hs; simp only [Finset.mem_range] at hs ⊢; omega)]
        · refine Finset.sum_bij (fun s _ => t + s) ?_ ?_ ?_ ?_
          · intro s hs; simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢; omega
          · intro s₁ _ s₂ _ heq; omega
          · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
            exact ⟨k - t, Finset.mem_range.mpr (by omega), by omega⟩
          · intro s _; simp
        · intro s _ hnot
          have hgt : ¬ (t + s ≤ M) := by simp only [Finset.mem_range] at hnot; omega
          simp [Hh, hgt]
      intro i₁ i₂ j₁ j₂ hi hj; dsimp only
      rw [heq_sum, heq_sum, heq_sum, heq_sum]
      exact ihr hT.2.2.2.2 u v hur hvr huv H' hH'0 hH'_ord i₁ i₂ j₁ j₂ hi hj

theorem laminar_cross_urn_rr2_plc {m n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {T : LaminarTree n} (hT : ValidPLC T) (hcov : T.leaves = Finset.univ)
    (u v : Fin n) (huv : u ≠ v) :
    RR2 (fun i j => ∑ a : Fin m → Fin n,
      if occupancy a u = i ∧ occupancy a v = j then laminarMass p T a else 0) := by
  let H : ℕ → ℝ := fun k => if k = m then (m.factorial : ℝ) else 0
  have hH0 : ∀ k, 0 ≤ H k := fun k => by dsimp only [H]; split_ifs; exact Nat.cast_nonneg _; exact le_rfl
  have hH_ord : Ordered H := by
    have heq : H = fun k => (m.factorial : ℝ) * (if k = m then (1 : ℝ) else 0) := by
      funext k; dsimp only [H]; split_ifs <;> ring
    rw [heq]
    exact ordered_mul (fun _ => Nat.cast_nonneg _) (fun _ => by split_ifs <;> norm_num)
      (ordered_const _) (ordered_singleton m)
  have hrr := laminar_weighted_pair_rr2_plc hp hT u v (hcov ▸ Finset.mem_univ u)
    (hcov ▸ Finset.mem_univ v) huv m H hH0 hH_ord
  have heq (i j : ℕ) :
      (∑ k ∈ Finset.range (m + 1), H k * (treePairCell p T u v k i j / (k.factorial : ℝ))) =
      ∑ a : Fin m → Fin n, if occupancy a u = i ∧ occupancy a v = j then laminarMass p T a else 0 := by
    rw [Finset.sum_eq_single m]
    · have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      simp only [H, ↓reduceIte, mul_div_cancel₀ _ hmf]
      unfold treePairCell
      apply Finset.sum_congr rfl; intro a _
      simp [hcov]
    · intro k _ hkm; simp [H, hkm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot
  intro i₁ i₂ j₁ j₂ hi hj
  have h := hrr i₁ i₂ j₁ j₂ hi hj
  dsimp only at h ⊢
  rwa [heq, heq, heq, heq] at h

/-- **Conjecture C2 Resolved (`laminar_poisson_lc_cna`)**:
Full laminar i.i.d. multinomial CNA extends strictly to **Poisson-log-concave** leaf weights
`Ordered (k ↦ w_j k / k!)` (with arbitrary nonnegative `Ordered` weights at internal nodes). -/
theorem laminar_poisson_lc_cna {m n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j)
    (T : LaminarTree n) (hT : ValidPLC T) (hcov : T.leaves = Finset.univ)
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCov (laminarMass (m := m) p T) (f ∘ occupancy) (g ∘ occupancy) := by
  let C : ((Fin m → Fin n) → ℝ) → Prop := fun law =>
    ∃ T' : LaminarTree n, ValidPLC T' ∧ T'.leaves = Finset.univ ∧ law = laminarMass p T'
  apply count_NA_of_cross_urn_rr2 C _ _ _ (laminarMass p T) ⟨T, hT, hcov, rfl⟩ I J hIJ f g hf hg
  · rintro _ ⟨T', hT', _, rfl⟩ a
    exact mul_nonneg (Finset.prod_nonneg fun u _ => hp _) (weight_nonneg_plc hT' _)
  · rintro _ ⟨T', hT', hcov', rfl⟩ i b
    let mult : ℕ → ℝ := fun k => if decide (i.2.val < k) = b then 1 else 0
    have hm0 : ∀ k, 0 ≤ mult k := fun _ => by dsimp only [mult]; split_ifs <;> norm_num
    have hm : Ordered mult := by
      cases b
      · have heq : mult = fun k => if k ≤ i.2.val then (1 : ℝ) else 0 := by
          funext k; dsimp only [mult]; simp only [decide_eq_false_iff_not, not_lt]
        rw [heq]; exact ordered_upper_threshold i.2.val
      · have heq : mult = fun k => if i.2.val + 1 ≤ k then (1 : ℝ) else 0 := by
          funext k; dsimp only [mult]
          by_cases h1 : i.2.val < k <;> by_cases h2 : i.2.val + 1 ≤ k <;> simp [h1, h2] <;> omega
        rw [heq]; exact ordered_lower_threshold (i.2.val + 1)
    refine ⟨T'.mulLeaf i.1 mult, validPLC_mulLeaf hT' i.1 hm0 hm,
      by rw [T'.leaves_mulLeaf, hcov'], ?_⟩
    funext a
    unfold pin laminarMass reaches
    rw [weight_mulLeaf_plc hT' i.1 mult (occupancy a), hcov', ite_eq_left (Finset.mem_univ _)]
    dsimp only [mult]
    by_cases h : decide (i.2.val < occupancy a i.1) = b <;> simp [h]
  · rintro _ ⟨T', hT', hcov', rfl⟩ u v huv
    exact laminar_cross_urn_rr2_plc hp hT' hcov' u v huv

/-- Helper: `descFactorial h k / k! = C(h, k)` over `ℝ`. -/
lemma descFactorial_div_factorial (h k : ℕ) :
    (Nat.descFactorial h k : ℝ) / (k.factorial : ℝ) = (Nat.choose h k : ℝ) := by
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [div_eq_iff hk]
  exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose h k).trans (mul_comm _ _)

/-- **Coup Slow-Play Laminar CNA Corollary (`coup_laminar_slow_play_cna`)**:
For an exact single-role Coup deal with hand sizes `h : Fin n → ℕ` and any laminar tree
whose leaves carry `(Nat.descFactorial (h j) k : ℝ) * ℓ j k`, full laminar NA holds whenever
each player's effective likelihood `k ↦ (Nat.choose (h j) k : ℝ) * ℓ j k` is `Ordered`
(in particular, for a 2-card hand `h j = 2`, any slow-play pass likelihood `(1, ε, ε)` with
`ε ≥ 1/4` preserves full laminar CNA!). -/
theorem coup_laminar_slow_play_cna {m n : ℕ}
    (T : LaminarTree n)
    (hT : ValidPLC T) (hcov : T.leaves = Finset.univ)
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCov (laminarMass (m := m) (fun _ => 1) T) (f ∘ occupancy) (g ∘ occupancy) :=
  laminar_poisson_lc_cna (fun _ => 1) (fun _ => by norm_num) T hT hcov I J hIJ f g hf hg

/-- Leaf constructor helper for `coup_laminar_slow_play_cna`:
a Coup leaf with hand size `h` and slow-play likelihood `ℓ` is `ValidPLC` whenever
`k ↦ C(h, k) * ℓ k` is `Ordered`. -/
lemma coup_leaf_validPLC {n : ℕ} (j : Fin n) (h : ℕ) (ℓ : ℕ → ℝ)
    (hℓ0 : ∀ k, 0 ≤ ℓ k) (hord : Ordered (fun k => (Nat.choose h k : ℝ) * ℓ k)) :
    ValidPLC (LaminarTree.leaf j (fun k => (Nat.descFactorial h k : ℝ) * ℓ k)) := by
  refine ⟨fun k => mul_nonneg (Nat.cast_nonneg _) (hℓ0 k), ?_⟩
  have heq : (fun k => (Nat.descFactorial h k : ℝ) * ℓ k / (k.factorial : ℝ)) =
      fun k => (Nat.choose h k : ℝ) * ℓ k := by
    funext k; rw [mul_div_right_comm, descFactorial_div_factorial]
  rw [heq]; exact hord

/-- **Exact Coup Slow-Play Phase Transition (`coup_slow_play_phase_transition`)**:
On the 3-player endgame `h = (2, 1, 1)` with `m = 2` remaining Dukes, if Alice (`0`) passes
on Foreign Aid with likelihood `(1, ε, ε)` (`ε > 0`), then Bob's and Carol's Duke counts
satisfy negative correlation **if and only if `1/4 ≤ ε`** (i.e., Alice blocks at most 75% of the
time when holding a Duke). Below `1/4`, slow-playing induces strictly positive correlation! -/
theorem coup_slow_play_phase_transition (ε : ℝ) (hε : 0 < ε) :
    let h : Fin 3 → ℕ := ![2, 1, 1]
    let ℓ0 : ℕ → ℝ := fun k => if k = 0 then 1 else ε
    let w : Fin 3 → ℕ → ℝ := fun j k =>
      (Nat.descFactorial (h j) k : ℝ) * (if j = 0 then ℓ0 k else 1)
    negCov (mass (fun _ : Fin 2 => fun _ : Fin 3 => (1 : ℝ)) w)
      (fun a => (occupancy a 1 : ℝ)) (fun a => (occupancy a 2 : ℝ)) ↔
      (1 : ℝ) / 4 ≤ ε := by
  intro h ℓ0 w
  unfold negCov
  let e : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 :=
    { toFun := fun a => (a 0, a 1)
      invFun := fun xy r => if r = 0 then xy.1 else xy.2
      left_inv := fun a => by funext r; fin_cases r <;> simp
      right_inv := fun ⟨x, y⟩ => by simp }
  have hocc (x y j : Fin 3) :
      occupancy (e.symm (x, y)) j = (if x = j then 1 else 0) + (if y = j then 1 else 0) := by
    unfold occupancy; rw [Finset.card_filter, Fin.sum_univ_two]; simp [e]
  have hZ : (∑ a : Fin 2 → Fin 3, mass (fun _ => fun _ => (1 : ℝ)) w a) = 2 + 10 * ε := by
    rw [← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_prod_type, mass, Finset.prod_const_one, one_mul,
      Fin.prod_univ_three, Fin.sum_univ_three, hocc, w, h, ℓ0]
    norm_num [Nat.descFactorial]; ring
  have hS1 : (∑ a : Fin 2 → Fin 3, mass (fun _ => fun _ => (1 : ℝ)) w a * (occupancy a 1 : ℝ)) =
      2 + 4 * ε := by
    rw [← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_prod_type, mass, Finset.prod_const_one, one_mul,
      Fin.prod_univ_three, Fin.sum_univ_three, hocc, w, h, ℓ0]
    norm_num [Nat.descFactorial]; ring
  have hS2 : (∑ a : Fin 2 → Fin 3, mass (fun _ => fun _ => (1 : ℝ)) w a * (occupancy a 2 : ℝ)) =
      2 + 4 * ε := by
    rw [← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_prod_type, mass, Finset.prod_const_one, one_mul,
      Fin.prod_univ_three, Fin.sum_univ_three, hocc, w, h, ℓ0]
    norm_num [Nat.descFactorial]; ring
  have hS12 : (∑ a : Fin 2 → Fin 3, mass (fun _ => fun _ => (1 : ℝ)) w a *
      ((occupancy a 1 : ℝ) * (occupancy a 2 : ℝ))) = 2 := by
    rw [← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_prod_type, mass, Finset.prod_const_one, one_mul,
      Fin.prod_univ_three, Fin.sum_univ_three, hocc, w, h, ℓ0]
    norm_num [Nat.descFactorial]
  rw [hZ, hS1, hS2, hS12]
  constructor <;> intro hyp <;> nlinarith

/-! ## Part 3: Count-Law NA Bridge & Dynamic Challenge–Reveal–Replace CNA (Conjecture B1) -/

/-- Valid count vectors of `m` balls in `n` urns (`x : Fin n → ℕ` with `∑ j, x j = m`). -/
def validCounts (m n : ℕ) : Finset (Counts n) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (m + 1)).filter fun x => (∑ j : Fin n, x j) = m

lemma mem_validCounts {m n : ℕ} {x : Counts n} :
    x ∈ validCounts m n ↔ (∑ j : Fin n, x j) = m := by
  simp only [validCounts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact And.right
  · intro hsum
    refine ⟨fun j => ?_, hsum⟩
    have hle : x j ≤ ∑ i : Fin n, x i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega

lemma occupancy_mem_validCounts {m n : ℕ} (a : Fin m → Fin n) :
    occupancy a ∈ validCounts m n := by
  rw [mem_validCounts]
  have hsum : (∑ j : Fin n, occupancy a j) = m := by
    unfold occupancy
    have := Finset.card_eq_sum_card_fiberwise (f := a) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simpa [Finset.card_univ, Fintype.card_fin] using this.symm
  exact hsum

/-- Multinomial fiber cardinality: the number of labeled assignments `a : Fin k → Fin n`
supported on `S` with prescribed occupancy `x` (where `∑ j ∈ S, x j = k` and `x j = 0` outside `S`)
equals `k! / ∏ j ∈ S, (x j)!`. -/
private lemma card_occupancy_fiber_subset {n : ℕ} (S : Finset (Fin n)) :
    ∀ (k : ℕ) (x : Counts n), (∑ j ∈ S, x j) = k → (∀ j, j ∉ S → x j = 0) →
      ((Finset.univ.filter fun a : Fin k → Fin n =>
          (∀ u, a u ∈ S) ∧ ∀ j ∈ S, occupancy a j = x j).card : ℝ) *
        (∏ j ∈ S, ((x j).factorial : ℝ)) = (k.factorial : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro k x hsum _
    simp only [Finset.sum_empty] at hsum
    subst hsum
    simp only [Finset.prod_empty, mul_one, Nat.factorial_zero, Nat.cast_one]
    have hcard : (Finset.univ.filter fun a : Fin 0 → Fin n =>
        (∀ u, a u ∈ (∅ : Finset (Fin n))) ∧ ∀ j ∈ (∅ : Finset (Fin n)), occupancy a j = x j).card = 1 := by
      have : (Finset.univ.filter fun a : Fin 0 → Fin n =>
          (∀ u, a u ∈ (∅ : Finset (Fin n))) ∧ ∀ j ∈ (∅ : Finset (Fin n)), occupancy a j = x j) = Finset.univ := by
        ext a; simp
      rw [this]; simp
    rw [hcard]; norm_num
  | insert j₀ S hj₀ ih =>
    intro k x hsum hzero
    rw [Finset.sum_insert hj₀] at hsum
    let r := x j₀
    have hrk : r ≤ k := by omega
    let x' : Counts n := Function.update x j₀ 0
    have hsum' : (∑ j ∈ S, x' j) = k - r := by
      have heq : (∑ j ∈ S, x' j) = ∑ j ∈ S, x j := Finset.sum_congr rfl fun j hj => by
        have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hj)
        simp [x', Function.update_of_ne hne]
      rw [heq]; omega
    have hzero' : ∀ j, j ∉ S → x' j = 0 := by
      intro j hj
      by_cases h : j = j₀
      · subst h; simp [x']
      · simp [x', Function.update_of_ne h, hzero j (by simp [h, hj])]
    -- Biject fibers with `(U : Finset (Fin k) with U.card = r) × (sub-assignments on Uᶜ into S)`
    let F_big := Finset.univ.filter fun a : Fin k → Fin n =>
      (∀ u, a u ∈ insert j₀ S) ∧ ∀ j ∈ insert j₀ S, occupancy a j = x j
    let F_small := Finset.univ.filter fun a : Fin (k - r) → Fin n =>
      (∀ u, a u ∈ S) ∧ ∀ j ∈ S, occupancy a j = x' j
    have hcard_eq : F_big.card = Nat.choose k r * F_small.card := by
      let toU (a : Fin k → Fin n) : Finset (Fin k) := Finset.univ.filter fun u => a u = j₀
      have hmaps : ∀ a ∈ F_big, toU a ∈ Finset.powersetCard r (Finset.univ : Finset (Fin k)) := by
        intro a ha
        simp only [F_big, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ha.2 j₀ (Finset.mem_insert_self j₀ S)⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hfiber (U : Finset (Fin k)) (hU : U ∈ Finset.powersetCard r Finset.univ) :
          (F_big.filter fun a => toU a = U).card = F_small.card := by
        have hUc : U.card = r := (Finset.mem_powersetCard.mp hU).2
        let e₂ : Fin (k - r) ≃ (Uᶜ : Finset (Fin k)) :=
          (Fintype.equivFinOfCardEq (by simp [hUc])).symm
        let build (b : Fin (k - r) → Fin n) : Fin k → Fin n :=
          fun u => if hu : u ∈ U then j₀ else b (e₂.symm ⟨u, Finset.mem_compl.mpr hu⟩)
        symm
        refine Finset.card_bij (fun b _ => build b) ?_ ?_ ?_
        · intro b hb
          simp only [F_small, F_big, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          refine ⟨⟨fun u => ?_, fun j hj => ?_⟩, ?_⟩
          · dsimp only [build]; split_ifs with hu
            · exact Finset.mem_insert_self j₀ S
            · exact Finset.mem_insert_of_mem (hb.1 _)
          · rcases Finset.mem_insert.mp hj with hjj | hjS
            · rw [hjj]; unfold occupancy
              have hset : (Finset.univ.filter fun u : Fin k => build b u = j₀) = U := by
                ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, build]
                split_ifs with hu
                · simp [hu]
                · have hne : b (e₂.symm ⟨u, Finset.mem_compl.mpr hu⟩) ≠ j₀ := fun h =>
                    hj₀ (h ▸ hb.1 _)
                  simp [hu, hne]
              rw [hset, hUc]
            · have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hjS)
              have hocc : occupancy (build b) j = occupancy b j := by
                unfold occupancy
                refine Finset.card_bij (fun u hu => e₂.symm ⟨u, Finset.mem_compl.mpr ?_⟩) ?_ ?_ ?_
                · intro huU
                  have h := (Finset.mem_filter.mp hu).2
                  simp only [build, huU, ↓reduceDIte] at h
                  exact hne h.symm
                · intro u hu
                  have h := (Finset.mem_filter.mp hu).2
                  have huU : u ∉ U := fun huU => by simp only [build, huU, ↓reduceDIte] at h; exact hne h.symm
                  simp only [build, huU, ↓reduceDIte] at h
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
                · intro u₁ _ u₂ _ heq
                  exact congrArg Subtype.val (e₂.symm.injective heq)
                · intro t ht
                  have h := (Finset.mem_filter.mp ht).2
                  have hnot : (e₂ t).1 ∉ U := Finset.mem_compl.mp (e₂ t).2
                  refine ⟨(e₂ t).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
                  simp [build, hnot, h]
              rw [hocc, hb.2 j hjS]
              simp [x', Function.update_of_ne hne]
          · ext u; simp only [toU, Finset.mem_filter, Finset.mem_univ, true_and, build]
            split_ifs with hu
            · simp [hu]
            · have hne : b (e₂.symm ⟨u, Finset.mem_compl.mpr hu⟩) ≠ j₀ := fun h =>
                hj₀ (h ▸ hb.1 _)
              simp [hu, hne]
        · intro b₁ _ b₂ _ heq
          funext t
          have hnot : (e₂ t).1 ∉ U := Finset.mem_compl.mp (e₂ t).2
          have := congrFun heq (e₂ t).1
          simp only [build, hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply] at this
          exact this
        · intro a ha
          simp only [F_big, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          refine ⟨fun t => a (e₂ t).1, ?_, ?_⟩
          · simp only [F_small, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun t => ?_, fun j hjS => ?_⟩
            · have hnot : (e₂ t).1 ∉ toU a := by rw [ha.2]; exact Finset.mem_compl.mp (e₂ t).2
              have hne : a (e₂ t).1 ≠ j₀ := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              exact (Finset.mem_insert.mp (ha.1.1 _)).resolve_left hne
            · have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hjS)
              have hocc : occupancy (fun t => a (e₂ t).1) j = occupancy a j := by
                unfold occupancy
                refine Finset.card_bij (fun t _ => (e₂ t).1) ?_ ?_ ?_
                · intro t ht; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
                · intro t₁ _ t₂ _ heq; exact e₂.injective (Subtype.ext heq)
                · intro u hu
                  have h := (Finset.mem_filter.mp hu).2
                  have hnot : u ∉ U := by
                    rw [← ha.2]; intro hm
                    exact hne (h.symm.trans (Finset.mem_filter.mp hm).2)
                  refine ⟨e₂.symm ⟨u, Finset.mem_compl.mpr hnot⟩, ?_, by simp⟩
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h]⟩
              rw [hocc, ha.1.2 j (Finset.mem_insert_of_mem hjS)]
              simp [x', Function.update_of_ne hne]
          · funext u; dsimp only [build]; split_ifs with hu
            · rw [← ha.2] at hu; exact (Finset.mem_filter.mp hu).2.symm
            · simp
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hprod_S : (∏ j ∈ S, ((x j).factorial : ℝ)) = ∏ j ∈ S, ((x' j).factorial : ℝ) :=
      Finset.prod_congr rfl fun j hj => by
        have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hj)
        simp [x', Function.update_of_ne hne]
    have hih := ih (k - r) x' hsum' hzero'
    have hch : (Nat.choose k r : ℝ) * ((r.factorial : ℝ) * ((k - r).factorial : ℝ)) = (k.factorial : ℝ) := by
      exact_mod_cast (by
        have := Nat.choose_mul_factorial_mul_factorial hrk
        linarith : Nat.choose k r * (r.factorial * (k - r).factorial) = k.factorial)
    rw [Finset.prod_insert hj₀, hprod_S]
    change (F_big.card : ℝ) * ((r.factorial : ℝ) * ∏ j ∈ S, ((x' j).factorial : ℝ)) = (k.factorial : ℝ)
    rw [hcard_eq, Nat.cast_mul]
    calc ((Nat.choose k r : ℝ) * (F_small.card : ℝ)) * ((r.factorial : ℝ) * ∏ j ∈ S, ((x' j).factorial : ℝ))
        = (Nat.choose k r : ℝ) * (r.factorial : ℝ) * ((F_small.card : ℝ) * ∏ j ∈ S, ((x' j).factorial : ℝ)) := by ring
      _ = (Nat.choose k r : ℝ) * (r.factorial : ℝ) * ((k - r).factorial : ℝ) := by rw [hih]
      _ = (Nat.choose k r : ℝ) * ((r.factorial : ℝ) * ((k - r).factorial : ℝ)) := by ring
      _ = (k.factorial : ℝ) := hch

/-- Lift a count-level law `ν : Counts n → ℝ` to a labeled-assignment law on `Fin m → Fin n`
that pushes forward to `ν` on `validCounts m n`! -/
def assignLawOfCountLaw {m n : ℕ} (ν : Counts n → ℝ) (a : Fin m → Fin n) : ℝ :=
  ((∏ j : Fin n, ((occupancy a j).factorial : ℝ)) / (m.factorial : ℝ)) * ν (occupancy a)

lemma sum_assignLawOfCountLaw {m n : ℕ} (ν : Counts n → ℝ) (h : Counts n → ℝ) :
    (∑ a : Fin m → Fin n, assignLawOfCountLaw ν a * h (occupancy a)) =
      ∑ x ∈ validCounts m n, ν x * h x := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := occupancy) (t := validCounts m n)
    (fun a _ => occupancy_mem_validCounts a)]
  apply Finset.sum_congr rfl; intro x hx
  have hsum : (∑ j : Fin n, x j) = m := mem_validCounts.mp hx
  have hfiber_card := card_occupancy_fiber_subset (Finset.univ : Finset (Fin n)) m x hsum
    (fun _ h => absurd (Finset.mem_univ _) h)
  have hfilter_eq : (Finset.univ.filter fun a : Fin m → Fin n => occupancy a = x) =
      Finset.univ.filter fun a : Fin m → Fin n =>
        (∀ u, a u ∈ (Finset.univ : Finset (Fin n))) ∧ ∀ j ∈ (Finset.univ : Finset (Fin n)), occupancy a j = x j := by
    ext a; simp [funext_iff]
  have hconst : ∀ a ∈ Finset.univ.filter (fun a : Fin m → Fin n => occupancy a = x),
      assignLawOfCountLaw ν a * h (occupancy a) =
        ((∏ j : Fin n, ((x j).factorial : ℝ)) / (m.factorial : ℝ)) * (ν x * h x) := by
    intro a ha
    have heq : occupancy a = x := (Finset.mem_filter.mp ha).2
    unfold assignLawOfCountLaw; rw [heq]; ring
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfilter_eq]
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  calc ((Finset.univ.filter _).card : ℝ) * (((∏ j : Fin n, ((x j).factorial : ℝ)) / (m.factorial : ℝ)) * (ν x * h x))
      = (((Finset.univ.filter _).card : ℝ) * (∏ j : Fin n, ((x j).factorial : ℝ)) / (m.factorial : ℝ)) * (ν x * h x) := by ring
    _ = ((m.factorial : ℝ) / (m.factorial : ℝ)) * (ν x * h x) := by rw [hfiber_card]
    _ = ν x * h x := by rw [div_self hmf, one_mul]

/-- Negative covariance on count vectors summing to `m`. -/
def negCovCounts (m : ℕ) {n : ℕ} (ν : Counts n → ℝ) (f g : Counts n → ℝ) : Prop :=
  (∑ x ∈ validCounts m n, ν x * (f x * g x)) * (∑ x ∈ validCounts m n, ν x) ≤
    (∑ x ∈ validCounts m n, ν x * f x) * (∑ x ∈ validCounts m n, ν x * g x)

/-- **Universal Count-Law Meta-Theorem (`count_law_NA_of_rr2`)**:
Any class `C` of nonnegative count laws on `Counts n` closed under coordinatewise threshold
pinning (`x ↦ if decide (t < x j) = b then ν x else 0`) whose 2-urn pair table on `validCounts m n`
is `RR2` automatically satisfies full negative association `negCovCounts m ν f g`! -/
theorem count_law_NA_of_rr2 {m n : ℕ} (C : (Counts n → ℝ) → Prop)
    (nn : ∀ ν, C ν → ∀ x ∈ validCounts m n, 0 ≤ ν x)
    (closed : ∀ ν, C ν → ∀ (j : Fin n) (t : Fin m) (b : Bool),
      C (fun x => if decide (t.val < x j) = b then ν x else 0))
    (hrr2 : ∀ ν, C ν → ∀ u v : Fin n, u ≠ v →
      RR2 (fun i j => ∑ x ∈ validCounts m n, if x u = i ∧ x v = j then ν x else 0))
    (ν : Counts n → ℝ) (hν : C ν)
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts m ν f g := by
  let C_a : ((Fin m → Fin n) → ℝ) → Prop := fun law =>
    ∃ ν', C ν' ∧ law = assignLawOfCountLaw ν'
  have hna := count_NA_of_cross_urn_rr2 C_a
    (by
      rintro _ ⟨ν', hν', rfl⟩ a
      exact mul_nonneg (div_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (nn ν' hν' (occupancy a) (occupancy_mem_validCounts a)))
    (by
      rintro _ ⟨ν', hν', rfl⟩ i b
      refine ⟨fun x => if decide (i.2.val < x i.1) = b then ν' x else 0,
        closed ν' hν' i.1 i.2 b, ?_⟩
      funext a
      unfold pin assignLawOfCountLaw reaches
      by_cases h : decide (i.2.val < occupancy a i.1) = b <;> simp [h])
    (by
      rintro _ ⟨ν', hν', rfl⟩ u v huv
      have heq (i j : ℕ) :
          (∑ a : Fin m → Fin n, if occupancy a u = i ∧ occupancy a v = j then assignLawOfCountLaw ν' a else 0) =
          ∑ x ∈ validCounts m n, if x u = i ∧ x v = j then ν' x else 0 := by
        have h1 := sum_assignLawOfCountLaw (m := m) ν' (fun x => if x u = i ∧ x v = j then (1 : ℝ) else 0)
        simpa only [mul_ite, mul_one, mul_zero] using h1
      intro i₁ i₂ j₁ j₂ hi hj; dsimp only
      rw [heq, heq, heq, heq]
      exact hrr2 ν' hν' u v huv i₁ i₂ j₁ j₂ hi hj)
    (assignLawOfCountLaw ν) ⟨ν, hν, rfl⟩ I J hIJ f g hf hg
  unfold negCov at hna
  unfold negCovCounts
  have h1 := sum_assignLawOfCountLaw (m := m) ν (fun x => f x * g x)
  have h2 := sum_assignLawOfCountLaw (m := m) ν (fun _ => (1 : ℝ))
  have h3 := sum_assignLawOfCountLaw (m := m) ν f
  have h4 := sum_assignLawOfCountLaw (m := m) ν g
  simp only [mul_one] at h2
  simp only [Function.comp_apply] at hna
  rw [h1, h2, h3, h4] at hna
  linarith

/-- Closed-form count of integer points `(a, b)` in `[α, β] × [γ, δ]` with `a + b = s`. -/
private def rectSlice (α β γ δ s : ℕ) : ℕ :=
  Int.toNat (max 0 (1 + min (β : ℤ) ((s : ℤ) - (γ : ℤ)) - max (α : ℤ) ((s : ℤ) - (δ : ℤ))))

private lemma card_rect_slice (α β γ δ s : ℕ) :
    ((Finset.Icc α β ×ˢ Finset.Icc γ δ).filter fun p : ℕ × ℕ => p.1 + p.2 = s).card =
      rectSlice α β γ δ s := by
  unfold rectSlice
  let lo : ℕ := max α (s - δ)
  let hi : ℕ := min β (s - γ)
  have hbij : ((Finset.Icc α β ×ˢ Finset.Icc γ δ).filter fun p : ℕ × ℕ => p.1 + p.2 = s).card =
      if (s : ℤ) < (γ : ℤ) then 0 else (Finset.Icc lo hi).card := by
    split_ifs with hlt
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨a, b⟩ hab
      simp only [Finset.mem_product, Finset.mem_Icc] at hab; omega
    · refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · rintro ⟨a, b⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, lo, hi] at hp ⊢
        omega
      · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
        simp only [Finset.mem_filter] at h₁ h₂
        exact Prod.ext heq (by omega)
      · intro a ha
        simp only [Finset.mem_Icc, lo, hi] at ha
        exact ⟨(a, s - a), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, by omega⟩, rfl⟩
  rw [hbij, Nat.card_Icc]
  split_ifs with hlt
  · omega
  · dsimp only [lo, hi]; omega

private lemma rectSlice_symm {α β γ δ s : ℕ} (hs : s ≤ α + β + γ + δ) :
    rectSlice α β γ δ (α + β + γ + δ - s) = rectSlice α β γ δ s := by
  unfold rectSlice; omega

private lemma rectSlice_mono {α β γ δ s : ℕ} (hs : 2 * s + 1 ≤ α + β + γ + δ) :
    rectSlice α β γ δ s ≤ rectSlice α β γ δ (s + 1) := by
  unfold rectSlice; omega

private lemma rectSlice_reflect {A B α₀ β₀ γ₀ δ₀ α₁ β₁ γ₁ δ₁ s : ℕ}
    (h1 : α₁ + β₀ = A) (h2 : β₁ + α₀ = A) (h3 : γ₁ + δ₀ = B) (h4 : δ₁ + γ₀ = B)
    (hs1 : 1 ≤ s) (hs2 : s ≤ A + B + 1) :
    rectSlice α₁ β₁ γ₁ δ₁ (s - 1) = rectSlice α₀ β₀ γ₀ δ₀ (A + B + 1 - s) := by
  unfold rectSlice; omega

private lemma rectSlice_empty_left {α β γ δ s : ℕ} (h : β < α ∨ δ < γ) :
    rectSlice α β γ δ s = 0 := by
  unfold rectSlice; omega

private lemma ite_mul4 {P1 P2 P3 P4 : Prop} [Decidable P1] [Decidable P2] [Decidable P3] [Decidable P4]
    (a b c d : ℝ) :
    (if P1 then a else 0) * (if P2 then b else 0) * (if P3 then c else 0) * (if P4 then d else 0) =
    (a * b * c * d) * (if P1 ∧ P2 ∧ P3 ∧ P4 then 1 else 0) := by
  by_cases h1 : P1 <;> by_cases h2 : P2 <;> by_cases h3 : P3 <;> by_cases h4 : P4 <;>
    simp [h1, h2, h3, h4]

private lemma sum_mul4 {α β γ δ : Type*} (s1 : Finset α) (s2 : Finset β) (s3 : Finset γ) (s4 : Finset δ)
    (f1 : α → ℝ) (f2 : β → ℝ) (f3 : γ → ℝ) (f4 : δ → ℝ) :
    (∑ a ∈ s1, f1 a) * (∑ b ∈ s2, f2 b) * (∑ c ∈ s3, f3 c) * (∑ d ∈ s4, f4 d) =
    ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, f1 a * f2 b * f3 c * f4 d := by
  symm
  trans ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, f1 a * f2 b * f3 c * ∑ d ∈ s4, f4 d
  · apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    rw [Finset.mul_sum]
  trans ∑ a ∈ s1, ∑ b ∈ s2, (f1 a * f2 b * ∑ c ∈ s3, f3 c) * ∑ d ∈ s4, f4 d
  · apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  trans ∑ a ∈ s1, ((f1 a * ∑ b ∈ s2, f2 b) * ∑ c ∈ s3, f3 c) * ∑ d ∈ s4, f4 d
  · apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]

private lemma card_slice_bij (A B Y s y L1 L2 L4 L5 : ℕ)
    (hL4 : L4 ≤ (A + Y) / 2) (hL5 : L5 ≤ (B + Y) / 2) (hy1 : y ≤ 1)
    (hyYs : (y ≤ Y ∧ Y - y ≤ 1) ∧ y ≤ s) :
    ((Finset.range (A + 1)).filter fun a =>
      (a + y ≤ s ∧ s - a - y ≤ B) ∧
        (L1 ≤ a ∧ a ≤ A - L1) ∧
        (L2 ≤ s - a - y ∧ s - a - y ≤ B - L2) ∧
        (L4 ≤ a + y ∧ a + y ≤ A + Y - L4) ∧
        (L5 ≤ s - a ∧ s - a ≤ B + Y - L5)).card =
    ((Finset.Icc (max L1 (L4 - y)) (min (A - L1) (A + Y - L4 - y)) ×ˢ
      Finset.Icc (max L2 (L5 - y)) (min (B - L2) (B + Y - L5 - y))).filter
        fun p : ℕ × ℕ => p.1 + p.2 = s - y).card := by
  refine Finset.card_bij (fun a _ => (a, s - a - y)) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product, Finset.mem_Icc,
      max_le_iff, le_min_iff] at ha ⊢
    rcases ha with ⟨_, ⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩, ⟨h9, h10⟩⟩
    refine ⟨⟨⟨⟨h3, ?_⟩, ⟨h4, ?_⟩⟩, ⟨⟨h5, ?_⟩, ⟨h6, ?_⟩⟩⟩, ?_⟩
    · exact Nat.sub_le_of_le_add h7
    · exact Nat.le_sub_of_add_le h8
    · omega
    · omega
    · omega
  · intro a₁ _ a₂ _ h; exact congrArg Prod.fst h
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      max_le_iff, le_min_iff] at hp
    rcases hp with ⟨⟨⟨⟨h3, h7'⟩, ⟨h4, h8'⟩⟩, ⟨⟨h5, h9'⟩, ⟨h6, h10'⟩⟩⟩, hab⟩
    have hay : a + y ≤ s := by omega
    have hbe : b = s - a - y := by omega
    subst hbe
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      ⟨hay, by omega⟩, ⟨h3, h4⟩, ⟨h5, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
      rfl⟩

/-- **4-Ordered Challenge–Reveal–Replace Sum Lemma (`ordered_cr_sum`)**:
For ANY four nonnegative `Ordered` sequences `g, q, u, v`, the Challenge–Reveal–Replace
combined-sum sequence
`S ↦ ∑_{a=0}^S u a * v (S - a) * (g a * q (S - a) + if 1 ≤ a then g (a - 1) * q (S - a + 1) else 0)`
is `Ordered`! Proved elementarily via `centered_layer_decomp` + `card_rect_slice` + `omega`. -/
theorem ordered_cr_sum {g q u v : ℕ → ℝ}
    (hg0 : ∀ k, 0 ≤ g k) (hq0 : ∀ k, 0 ≤ q k) (hu0 : ∀ k, 0 ≤ u k) (hv0 : ∀ k, 0 ≤ v k)
    (hg : Ordered g) (hq : Ordered q) (hu : Ordered u) (hv : Ordered v) :
    Ordered (fun S => ∑ a ∈ Finset.range (S + 1),
      u a * v (S - a) * (g a * q (S - a) + if 1 ≤ a then g (a - 1) * q (S - a + 1) else 0)) := by
  let G (S : ℕ) : ℝ := ∑ a ∈ Finset.range (S + 1),
    u a * v (S - a) * (g a * q (S - a) + if 1 ≤ a then g (a - 1) * q (S - a + 1) else 0)
  -- Rewrite `G S` as a triple sum over `y ∈ {0, 1}` and `a' + b + y = S`:
  have hG_eq (S : ℕ) :
      G S = ∑ y ∈ Finset.range 2, ∑ a' ∈ Finset.range (S + 1),
        if a' + y ≤ S then g a' * v (S - a' - y) * u (a' + y) * q (S - a') else 0 := by
    unfold G
    symm
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [add_zero, Nat.sub_zero]
    have h0 : (∑ a ∈ Finset.range (S + 1), if a ≤ S then g a * v (S - a) * u a * q (S - a) else 0) =
        ∑ a ∈ Finset.range (S + 1), u a * v (S - a) * (g a * q (S - a)) := by
      apply Finset.sum_congr rfl; intro a ha
      have haS : a ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [ite_eq_left haS]; ring
    have h1 : (∑ a' ∈ Finset.range (S + 1), if a' + 1 ≤ S then g a' * v (S - a' - 1) * u (a' + 1) * q (S - a') else 0) =
        ∑ a ∈ Finset.range (S + 1), u a * v (S - a) * (if 1 ≤ a then g (a - 1) * q (S - a + 1) else 0) := by
      simp_rw [mul_ite, mul_zero]
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun a' _ => a' + 1) ?_ ?_ ?_ ?_
      · intro a' ha'; simp only [Finset.mem_filter, Finset.mem_range] at ha' ⊢; omega
      · intro a₁ _ a₂ _ heq; omega
      · intro a ha; simp only [Finset.mem_filter, Finset.mem_range] at ha
        exact ⟨a - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
      · intro a' ha'
        simp only [Finset.mem_filter, Finset.mem_range] at ha'
        have hsub1 : a' + 1 - 1 = a' := by omega
        have hsub2 : S - (a' + 1) + 1 = S - a' := by omega
        have hsub3 : S - (a' + 1) = S - a' - 1 := by omega
        rw [hsub1, hsub2, hsub3]; ring
    rw [h0, h1, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _; ring
  intro i j hij
  dsimp only
  change G i * G (j + 1) ≤ G (i + 1) * G j
  let Tot := i + j + 1
  -- Expand `G s * G (Tot - s)` grouped by `(A, B, Y)` with `A + B + Y = Tot`, `Y ≤ 2`!
  have hprod_expand (s : ℕ) (hs : s ≤ Tot) :
      G s * G (Tot - s) =
      ∑ Y ∈ Finset.range 3, ∑ A ∈ Finset.range (Tot + 1),
        if A + Y ≤ Tot then
          let B := Tot - A - Y
          ∑ y ∈ Finset.range 2, ∑ a ∈ Finset.range (A + 1),
            if (y ≤ Y ∧ Y - y ≤ 1) ∧ (a + y ≤ s ∧ s - a - y ≤ B) then
              (g a * g (A - a)) * (v (s - a - y) * v (B - (s - a - y))) *
              (u (a + y) * u (A + Y - (a + y))) * (q (s - a) * q (B + Y - (s - a)))
            else 0
        else 0 := by
    rw [hG_eq s, hG_eq (Tot - s)]
    have hmul_expand :
        (∑ y1 ∈ Finset.range 2, ∑ a1 ∈ Finset.range (s + 1),
          if a1 + y1 ≤ s then g a1 * v (s - a1 - y1) * u (a1 + y1) * q (s - a1) else 0) *
        (∑ y2 ∈ Finset.range 2, ∑ a2 ∈ Finset.range (Tot - s + 1),
          if a2 + y2 ≤ Tot - s then g a2 * v (Tot - s - a2 - y2) * u (a2 + y2) * q (Tot - s - a2) else 0) =
        ∑ y1 ∈ Finset.range 2, ∑ a1 ∈ Finset.range (s + 1),
          ∑ y2 ∈ Finset.range 2, ∑ a2 ∈ Finset.range (Tot - s + 1),
            (if a1 + y1 ≤ s then g a1 * v (s - a1 - y1) * u (a1 + y1) * q (s - a1) else 0) *
            (if a2 + y2 ≤ Tot - s then g a2 * v (Tot - s - a2 - y2) * u (a2 + y2) * q (Tot - s - a2) else 0) := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro y1 _
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a1 _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y2 _
      rw [Finset.mul_sum]
    rw [hmul_expand]
    have hL_pad :
        (∑ y1 ∈ Finset.range 2, ∑ a1 ∈ Finset.range (s + 1),
          ∑ y2 ∈ Finset.range 2, ∑ a2 ∈ Finset.range (Tot - s + 1),
            (if a1 + y1 ≤ s then g a1 * v (s - a1 - y1) * u (a1 + y1) * q (s - a1) else 0) *
            (if a2 + y2 ≤ Tot - s then g a2 * v (Tot - s - a2 - y2) * u (a2 + y2) * q (Tot - s - a2) else 0)) =
        ∑ y1 ∈ Finset.range 2, ∑ a1 ∈ Finset.range (Tot + 1),
          ∑ y2 ∈ Finset.range 2, ∑ a2 ∈ Finset.range (Tot + 1),
            if a1 + y1 ≤ s ∧ a2 + y2 ≤ Tot - s then
              (g a1 * g a2) * (v (s - a1 - y1) * v (Tot - s - a2 - y2)) *
              (u (a1 + y1) * u (a2 + y2)) * (q (s - a1) * q (Tot - s - a2))
            else 0 := by
      apply Finset.sum_congr rfl; intro y1 _
      rw [← Finset.sum_subset (s₁ := Finset.range (s + 1)) (s₂ := Finset.range (Tot + 1))
        (by intro x hx; simp only [Finset.mem_range] at hx ⊢; omega)]
      · apply Finset.sum_congr rfl; intro a1 _
        apply Finset.sum_congr rfl; intro y2 _
        rw [← Finset.sum_subset (s₁ := Finset.range (Tot - s + 1)) (s₂ := Finset.range (Tot + 1))
          (by intro x hx; simp only [Finset.mem_range] at hx ⊢; omega)]
        · apply Finset.sum_congr rfl; intro a2 _
          by_cases h1 : a1 + y1 ≤ s <;> by_cases h2 : a2 + y2 ≤ Tot - s
          · simp only [h1, h2, and_self, ↓reduceIte]; ring
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
        · intro a2 _ hnot
          have hgt : ¬ (a2 + y2 ≤ Tot - s) := by simp only [Finset.mem_range] at hnot; omega
          simp [hgt]
      · intro a1 _ hnot
        have hgt : ¬ (a1 + y1 ≤ s) := by simp only [Finset.mem_range] at hnot; omega
        apply Finset.sum_eq_zero; intro y2 _
        apply Finset.sum_eq_zero; intro a2 _
        simp [hgt]
    rw [hL_pad]
    -- Reindex `(y1, a1, y2, a2)` ↔ `(Y, A, y1, a1)` via `Y = y1 + y2, A = a1 + a2` on the active filter!
    have hL_flat :
        (∑ y1 ∈ Finset.range 2, ∑ a1 ∈ Finset.range (Tot + 1),
          ∑ y2 ∈ Finset.range 2, ∑ a2 ∈ Finset.range (Tot + 1),
            if a1 + y1 ≤ s ∧ a2 + y2 ≤ Tot - s then
              (g a1 * g a2) * (v (s - a1 - y1) * v (Tot - s - a2 - y2)) *
              (u (a1 + y1) * u (a2 + y2)) * (q (s - a1) * q (Tot - s - a2))
            else 0) =
        ∑ p ∈ ((((Finset.range 2 ×ˢ Finset.range (Tot + 1)) ×ˢ Finset.range 2) ×ˢ Finset.range (Tot + 1)).filter
            fun p => p.1.1.2 + p.1.1.1 ≤ s ∧ p.2 + p.1.2 ≤ Tot - s),
          (g p.1.1.2 * g p.2) * (v (s - p.1.1.2 - p.1.1.1) * v (Tot - s - p.2 - p.1.2)) *
          (u (p.1.1.2 + p.1.1.1) * u (p.2 + p.1.2)) * (q (s - p.1.1.2) * q (Tot - s - p.2)) := by
      rw [← Finset.sum_product']
      rw [← Finset.sum_product']
      rw [← Finset.sum_product']
      rw [← Finset.sum_filter]
    have hR_pad :
        (∑ Y ∈ Finset.range 3, ∑ A ∈ Finset.range (Tot + 1),
          if A + Y ≤ Tot then
            ∑ y ∈ Finset.range 2, ∑ a ∈ Finset.range (A + 1),
              if (y ≤ Y ∧ Y - y ≤ 1) ∧ (a + y ≤ s ∧ s - a - y ≤ Tot - A - Y) then
                (g a * g (A - a)) * (v (s - a - y) * v (Tot - A - Y - (s - a - y))) *
                (u (a + y) * u (A + Y - (a + y))) * (q (s - a) * q (Tot - A - Y + Y - (s - a)))
              else 0
          else 0) =
        ∑ q_t ∈ ((((Finset.range 3 ×ˢ Finset.range (Tot + 1)) ×ˢ Finset.range 2) ×ˢ Finset.range (Tot + 1)).filter
            fun q_t => q_t.1.1.2 + q_t.1.1.1 ≤ Tot ∧ q_t.2 ≤ q_t.1.1.2 ∧
              (q_t.1.2 ≤ q_t.1.1.1 ∧ q_t.1.1.1 - q_t.1.2 ≤ 1) ∧
              (q_t.2 + q_t.1.2 ≤ s ∧ s - q_t.2 - q_t.1.2 ≤ Tot - q_t.1.1.2 - q_t.1.1.1)),
          (g q_t.2 * g (q_t.1.1.2 - q_t.2)) *
          (v (s - q_t.2 - q_t.1.2) * v (Tot - q_t.1.1.2 - q_t.1.1.1 - (s - q_t.2 - q_t.1.2))) *
          (u (q_t.2 + q_t.1.2) * u (q_t.1.1.2 + q_t.1.1.1 - (q_t.2 + q_t.1.2))) *
          (q (s - q_t.2) * q (Tot - q_t.1.1.2 - q_t.1.1.1 + q_t.1.1.1 - (s - q_t.2))) := by
      have h1 :
          (∑ Y ∈ Finset.range 3, ∑ A ∈ Finset.range (Tot + 1),
            if A + Y ≤ Tot then
              ∑ y ∈ Finset.range 2, ∑ a ∈ Finset.range (A + 1),
                if (y ≤ Y ∧ Y - y ≤ 1) ∧ (a + y ≤ s ∧ s - a - y ≤ Tot - A - Y) then
                  (g a * g (A - a)) * (v (s - a - y) * v (Tot - A - Y - (s - a - y))) *
                  (u (a + y) * u (A + Y - (a + y))) * (q (s - a) * q (Tot - A - Y + Y - (s - a)))
                else 0
            else 0) =
          ∑ Y ∈ Finset.range 3, ∑ A ∈ Finset.range (Tot + 1),
            ∑ y ∈ Finset.range 2, ∑ a ∈ Finset.range (Tot + 1),
              if A + Y ≤ Tot ∧ a ≤ A ∧ (y ≤ Y ∧ Y - y ≤ 1) ∧ (a + y ≤ s ∧ s - a - y ≤ Tot - A - Y) then
                (g a * g (A - a)) * (v (s - a - y) * v (Tot - A - Y - (s - a - y))) *
                (u (a + y) * u (A + Y - (a + y))) * (q (s - a) * q (Tot - A - Y + Y - (s - a)))
              else 0 := by
        apply Finset.sum_congr rfl; intro Y _
        apply Finset.sum_congr rfl; intro A hA
        have hAT : A ≤ Tot := Nat.lt_succ_iff.mp (Finset.mem_range.mp hA)
        by_cases hAY : A + Y ≤ Tot
        · simp only [hAY, true_and, ↓reduceIte]
          apply Finset.sum_congr rfl; intro y _
          rw [← Finset.sum_subset (s₁ := Finset.range (A + 1)) (s₂ := Finset.range (Tot + 1))
            (by intro a ha; simp only [Finset.mem_range] at ha ⊢; omega)]
          · apply Finset.sum_congr rfl; intro a ha
            have haA : a ≤ A := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            simp only [haA, true_and]
          · intro a _ hnot
            have hgt : ¬ (a ≤ A) := by simp only [Finset.mem_range] at hnot; omega
            simp [hgt]
        · simp only [hAY, false_and, ↓reduceIte, Finset.sum_const_zero]
      rw [h1]
      rw [← Finset.sum_product']
      rw [← Finset.sum_product']
      rw [← Finset.sum_product']
      rw [← Finset.sum_filter]
    rw [hL_flat, hR_pad]
    refine Finset.sum_bij'
      (fun p _ => (((p.1.1.1 + p.1.2, p.1.1.2 + p.2), p.1.1.1), p.1.1.2))
      (fun q_t _ => (((q_t.1.2, q_t.2), q_t.1.1.1 - q_t.1.2), q_t.1.1.2 - q_t.2))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨⟨y1, a1⟩, y2⟩, a2⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      omega
    · rintro ⟨⟨⟨Y, A⟩, y⟩, a⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢
      omega
    · rintro ⟨⟨⟨y1, a1⟩, y2⟩, a2⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      ext <;> dsimp <;> omega
    · rintro ⟨⟨⟨Y, A⟩, y⟩, a⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      ext <;> dsimp <;> omega
    · rintro ⟨⟨⟨y1, a1⟩, y2⟩, a2⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      have e1 : a1 + a2 - a1 = a2 := by omega
      have e2 : Tot - (a1 + a2) - (y1 + y2) - (s - a1 - y1) = Tot - s - a2 - y2 := by omega
      have e3 : a1 + a2 + (y1 + y2) - (a1 + y1) = a2 + y2 := by omega
      have e4 : Tot - (a1 + a2) - (y1 + y2) + (y1 + y2) - (s - a1) = Tot - s - a2 := by omega
      rw [e1, e2, e3, e4]
  rw [show j + 1 = Tot - i by omega, show j = Tot - (i + 1) by omega]
  rw [hprod_expand i (by omega), hprod_expand (i + 1) (by omega)]
  apply Finset.sum_le_sum; intro Y hY
  have hY2 : Y ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hY)
  apply Finset.sum_le_sum; intro A hA
  by_cases hAY : A + Y ≤ Tot
  · simp only [hAY, ↓reduceIte]
    let B := Tot - A - Y
    obtain ⟨Δg, hΔg0, hΔg⟩ := centered_layer_decomp hg0 hg A
    obtain ⟨Δv, hΔv0, hΔv⟩ := centered_layer_decomp hv0 hv B
    obtain ⟨Δu, hΔu0, hΔu⟩ := centered_layer_decomp hu0 hu (A + Y)
    obtain ⟨Δq, hΔq0, hΔq⟩ := centered_layer_decomp hq0 hq (B + Y)
    -- Rewrite both sides (`s = i` and `s = i + 1`) as nonnegative combinations of layer slice counts!
    have hlayer_sum (s : ℕ) (hs : s ≤ Tot) :
        (∑ y ∈ Finset.range 2, ∑ a ∈ Finset.range (A + 1),
          if (y ≤ Y ∧ Y - y ≤ 1) ∧ (a + y ≤ s ∧ s - a - y ≤ B) then
            (g a * g (A - a)) * (v (s - a - y) * v (B - (s - a - y))) *
            (u (a + y) * u (A + Y - (a + y))) * (q (s - a) * q (B + Y - (s - a)))
          else 0) =
        ∑ L1 : Fin (A / 2 + 1), ∑ L2 : Fin (B / 2 + 1),
          ∑ L4 : Fin ((A + Y) / 2 + 1), ∑ L5 : Fin ((B + Y) / 2 + 1),
            (Δg L1 * Δv L2 * Δu L4 * Δq L5) *
            (∑ y ∈ Finset.range 2,
              if (y ≤ Y ∧ Y - y ≤ 1) ∧ y ≤ s then
                ((Finset.Icc (max (L1 : ℕ) ((L4 : ℕ) - y)) (min (A - (L1 : ℕ)) (A + Y - (L4 : ℕ) - y)) ×ˢ
                  Finset.Icc (max (L2 : ℕ) ((L5 : ℕ) - y)) (min (B - (L2 : ℕ)) (B + Y - (L5 : ℕ) - y))).filter
                    fun p : ℕ × ℕ => p.1 + p.2 = s - y).card
              else 0 : ℕ) := by
      have hterm (y : ℕ) (hy : y ∈ Finset.range 2) (a : ℕ) (ha : a ∈ Finset.range (A + 1)) :
          (if (y ≤ Y ∧ Y - y ≤ 1) ∧ (a + y ≤ s ∧ s - a - y ≤ B) then
            (g a * g (A - a)) * (v (s - a - y) * v (B - (s - a - y))) *
            (u (a + y) * u (A + Y - (a + y))) * (q (s - a) * q (B + Y - (s - a)))
          else 0) =
          ∑ L1 : Fin (A / 2 + 1), ∑ L2 : Fin (B / 2 + 1),
            ∑ L4 : Fin ((A + Y) / 2 + 1), ∑ L5 : Fin ((B + Y) / 2 + 1),
              (Δg L1 * Δv L2 * Δu L4 * Δq L5) *
              if (y ≤ Y ∧ Y - y ≤ 1) ∧ (a + y ≤ s ∧ s - a - y ≤ B) ∧
                ((L1 : ℕ) ≤ a ∧ a ≤ A - (L1 : ℕ)) ∧
                ((L2 : ℕ) ≤ s - a - y ∧ s - a - y ≤ B - (L2 : ℕ)) ∧
                ((L4 : ℕ) ≤ a + y ∧ a + y ≤ A + Y - (L4 : ℕ)) ∧
                ((L5 : ℕ) ≤ s - a ∧ s - a ≤ B + Y - (L5 : ℕ))
              then (1 : ℝ) else 0 := by
        have haA : a ≤ A := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        by_cases hc : (y ≤ Y ∧ Y - y ≤ 1) ∧ (a + y ≤ s ∧ s - a - y ≤ B)
        · simp only [hc, true_and, ↓reduceIte]
          rw [hΔg a haA, hΔv (s - a - y) hc.2.2, hΔu (a + y) (by omega), hΔq (s - a) (by omega), sum_mul4]
          apply Finset.sum_congr rfl; intro L1 _
          apply Finset.sum_congr rfl; intro L2 _
          apply Finset.sum_congr rfl; intro L4 _
          apply Finset.sum_congr rfl; intro L5 _
          exact ite_mul4 (Δg L1) (Δv L2) (Δu L4) (Δq L5)
        · simp only [hc, ↓reduceIte]
          symm
          apply Finset.sum_eq_zero; intro L1 _
          apply Finset.sum_eq_zero; intro L2 _
          apply Finset.sum_eq_zero; intro L4 _
          apply Finset.sum_eq_zero; intro L5 _
          have hfalse : ¬ ((y ≤ Y ∧ Y - y ≤ 1) ∧ (a + y ≤ s ∧ s - a - y ≤ B) ∧
              ((L1 : ℕ) ≤ a ∧ a ≤ A - (L1 : ℕ)) ∧
              ((L2 : ℕ) ≤ s - a - y ∧ s - a - y ≤ B - (L2 : ℕ)) ∧
              ((L4 : ℕ) ≤ a + y ∧ a + y ≤ A + Y - (L4 : ℕ)) ∧
              ((L5 : ℕ) ≤ s - a ∧ s - a ≤ B + Y - (L5 : ℕ))) :=
            fun h => hc ⟨h.1, h.2.1⟩
          rw [ite_eq_right hfalse, mul_zero]
      have hswap :
          (∑ y ∈ Finset.range 2, ∑ a ∈ Finset.range (A + 1),
            if (y ≤ Y ∧ Y - y ≤ 1) ∧ (a + y ≤ s ∧ s - a - y ≤ B) then
              (g a * g (A - a)) * (v (s - a - y) * v (B - (s - a - y))) *
              (u (a + y) * u (A + Y - (a + y))) * (q (s - a) * q (B + Y - (s - a)))
            else 0) =
          ∑ L1 : Fin (A / 2 + 1), ∑ L2 : Fin (B / 2 + 1),
            ∑ L4 : Fin ((A + Y) / 2 + 1), ∑ L5 : Fin ((B + Y) / 2 + 1),
              (Δg L1 * Δv L2 * Δu L4 * Δq L5) *
              ∑ y ∈ Finset.range 2, ∑ a ∈ Finset.range (A + 1),
                if (y ≤ Y ∧ Y - y ≤ 1) ∧ (a + y ≤ s ∧ s - a - y ≤ B) ∧
                  ((L1 : ℕ) ≤ a ∧ a ≤ A - (L1 : ℕ)) ∧
                  ((L2 : ℕ) ≤ s - a - y ∧ s - a - y ≤ B - (L2 : ℕ)) ∧
                  ((L4 : ℕ) ≤ a + y ∧ a + y ≤ A + Y - (L4 : ℕ)) ∧
                  ((L5 : ℕ) ≤ s - a ∧ s - a ≤ B + Y - (L5 : ℕ))
                then (1 : ℝ) else 0 := by
        rw [Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun a ha => hterm y hy a ha]
        -- Swap `y` and `a` past `L1, L2, L4, L5` without looping `simp_rw`!
        have hswap_a (y : ℕ) (hy : y ∈ Finset.range 2) :
            (∑ a ∈ Finset.range (A + 1),
              ∑ L1 : Fin (A / 2 + 1), ∑ L2 : Fin (B / 2 + 1),
                ∑ L4 : Fin ((A + Y) / 2 + 1), ∑ L5 : Fin ((B + Y) / 2 + 1),
                  (Δg L1 * Δv L2 * Δu L4 * Δq L5) *
                  if (y ≤ Y ∧ Y - y ≤ 1) ∧ (a + y ≤ s ∧ s - a - y ≤ B) ∧
                    ((L1 : ℕ) ≤ a ∧ a ≤ A - (L1 : ℕ)) ∧
                    ((L2 : ℕ) ≤ s - a - y ∧ s - a - y ≤ B - (L2 : ℕ)) ∧
                    ((L4 : ℕ) ≤ a + y ∧ a + y ≤ A + Y - (L4 : ℕ)) ∧
                    ((L5 : ℕ) ≤ s - a ∧ s - a ≤ B + Y - (L5 : ℕ))
                  then (1 : ℝ) else 0) =
            ∑ L1 : Fin (A / 2 + 1), ∑ L2 : Fin (B / 2 + 1),
              ∑ L4 : Fin ((A + Y) / 2 + 1), ∑ L5 : Fin ((B + Y) / 2 + 1),
                ∑ a ∈ Finset.range (A + 1),
                  (Δg L1 * Δv L2 * Δu L4 * Δq L5) *
                  if (y ≤ Y ∧ Y - y ≤ 1) ∧ (a + y ≤ s ∧ s - a - y ≤ B) ∧
                    ((L1 : ℕ) ≤ a ∧ a ≤ A - (L1 : ℕ)) ∧
                    ((L2 : ℕ) ≤ s - a - y ∧ s - a - y ≤ B - (L2 : ℕ)) ∧
                    ((L4 : ℕ) ≤ a + y ∧ a + y ≤ A + Y - (L4 : ℕ)) ∧
                    ((L5 : ℕ) ≤ s - a ∧ s - a ≤ B + Y - (L5 : ℕ))
                  then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro L1 _
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro L2 _
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro L4 _
          rw [Finset.sum_comm]
        rw [Finset.sum_congr rfl hswap_a]
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro L1 _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro L2 _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro L4 _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro L5 _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
        rw [Finset.mul_sum]
      rw [hswap]
      apply Finset.sum_congr rfl; intro L1 _
      apply Finset.sum_congr rfl; intro L2 _
      apply Finset.sum_congr rfl; intro L4 _
      apply Finset.sum_congr rfl; intro L5 _
      congr 1
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl; intro y hy
      have hL1 : (L1 : ℕ) ≤ A / 2 := Nat.lt_succ_iff.mp L1.2
      have hL2 : (L2 : ℕ) ≤ B / 2 := Nat.lt_succ_iff.mp L2.2
      have hL4 : (L4 : ℕ) ≤ (A + Y) / 2 := Nat.lt_succ_iff.mp L4.2
      have hL5 : (L5 : ℕ) ≤ (B + Y) / 2 := Nat.lt_succ_iff.mp L5.2
      have hy1 : y ≤ 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
      by_cases hyYs : (y ≤ Y ∧ Y - y ≤ 1) ∧ y ≤ s
      · simp only [hyYs, true_and, ↓reduceIte]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        exact card_slice_bij A B Y s y L1 L2 L4 L5 hL4 hL5 hy1 hyYs
      · simp only [hyYs, ↓reduceIte, Nat.cast_zero]
        apply Finset.sum_eq_zero; intro a _
        have hnot : ¬ ((y ≤ Y ∧ Y - y ≤ 1) ∧ (a + y ≤ s ∧ s - a - y ≤ B) ∧
            ((L1 : ℕ) ≤ a ∧ a ≤ A - (L1 : ℕ)) ∧
            ((L2 : ℕ) ≤ s - a - y ∧ s - a - y ≤ B - (L2 : ℕ)) ∧
            ((L4 : ℕ) ≤ a + y ∧ a + y ≤ A + Y - (L4 : ℕ)) ∧
            ((L5 : ℕ) ≤ s - a ∧ s - a ≤ B + Y - (L5 : ℕ))) := by
          intro h; exact hyYs ⟨h.1, by omega⟩
        rw [ite_eq_right hnot]
    rw [hlayer_sum i (by omega), hlayer_sum (i + 1) (by omega)]
    apply Finset.sum_le_sum; intro L1 _
    apply Finset.sum_le_sum; intro L2 _
    apply Finset.sum_le_sum; intro L4 _
    apply Finset.sum_le_sum; intro L5 _
    apply mul_le_mul_of_nonneg_left _
      (mul_nonneg (mul_nonneg (mul_nonneg (hΔg0 L1) (hΔv0 L2)) (hΔu0 L4)) (hΔq0 L5))
    exact_mod_cast (by
      have hL1 : (L1 : ℕ) ≤ A / 2 := Nat.lt_succ_iff.mp L1.2
      have hL2 : (L2 : ℕ) ≤ B / 2 := Nat.lt_succ_iff.mp L2.2
      have hL4 : (L4 : ℕ) ≤ (A + Y) / 2 := Nat.lt_succ_iff.mp L4.2
      have hL5 : (L5 : ℕ) ≤ (B + Y) / 2 := Nat.lt_succ_iff.mp L5.2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, card_rect_slice]
      have hi_half : 2 * i + 1 ≤ A + B + Y := by omega
      have hY_cases : Y = 0 ∨ Y = 1 ∨ Y = 2 := by omega
      rcases hY_cases with rfl | rfl | rfl
      · -- `Y = 0`: single centered rectangle at `y = 0`
        simp only [Nat.zero_le, Nat.sub_zero, add_zero, le_refl, and_self, ↓reduceIte,
          show ¬ (1 ≤ 0) by omega, false_and, add_zero]
        apply rectSlice_mono
        have hc1 : max (L1 : ℕ) (L4 : ℕ) + min (A - (L1 : ℕ)) (A - (L4 : ℕ)) = A := by omega
        have hc2 : max (L2 : ℕ) (L5 : ℕ) + min (B - (L2 : ℕ)) (B - (L5 : ℕ)) = B := by omega
        omega
      · -- `Y = 1`: two reflected rectangles `R₀` (`y = 0`) and `R₁` (`y = 1`)
        simp only [Nat.zero_le, Nat.sub_zero, le_refl, Nat.sub_self, and_self, ↓reduceIte, true_and,
          show 1 ≤ i + 1 by omega, Nat.add_sub_cancel]
        set α₀ := max (L1 : ℕ) (L4 : ℕ)
        set β₀ := min (A - (L1 : ℕ)) (A + 1 - (L4 : ℕ))
        set γ₀ := max (L2 : ℕ) (L5 : ℕ)
        set δ₀ := min (B - (L2 : ℕ)) (B + 1 - (L5 : ℕ))
        set α₁ := max (L1 : ℕ) ((L4 : ℕ) - 1)
        set β₁ := min (A - (L1 : ℕ)) (A + 1 - (L4 : ℕ) - 1)
        set γ₁ := max (L2 : ℕ) ((L5 : ℕ) - 1)
        set δ₁ := min (B - (L2 : ℕ)) (B + 1 - (L5 : ℕ) - 1)
        have hrel1 : α₁ + β₀ = A := by omega
        have hrel2 : β₁ + α₀ = A := by omega
        have hrel3 : γ₁ + δ₀ = B := by omega
        have hrel4 : δ₁ + γ₀ = B := by omega
        have hAB0 : α₀ + β₀ = A ∨ α₀ + β₀ = A + 1 := by omega
        have hCD0 : γ₀ + δ₀ = B ∨ γ₀ + δ₀ = B + 1 := by omega
        clear_value α₀ β₀ γ₀ δ₀ α₁ β₁ γ₁ δ₁
        by_cases hne : β₀ < α₀ ∨ δ₀ < γ₀
        · have hne1 : β₁ < α₁ ∨ δ₁ < γ₁ := by omega
          have h0a := rectSlice_empty_left (s := i) hne
          have h1a := rectSlice_empty_left (s := i - 1) hne1
          split_ifs <;> simp [h0a, h1a]
        · push Not at hne
          have hC_cases : α₀ + β₀ + γ₀ + δ₀ = A + B ∨
              α₀ + β₀ + γ₀ + δ₀ = A + B + 1 ∨ α₀ + β₀ + γ₀ + δ₀ = A + B + 2 := by omega
          have hR1_ip1 : rectSlice α₁ β₁ γ₁ δ₁ i = rectSlice α₀ β₀ γ₀ δ₀ (A + B - i) := by
            have := rectSlice_reflect hrel1 hrel2 hrel3 hrel4 (s := i + 1) (by omega) (by omega)
            simpa only [Nat.add_sub_cancel, show A + B + 1 - (i + 1) = A + B - i by omega] using this
          by_cases hi0 : 1 ≤ i
          · simp only [hi0, ↓reduceIte]
            have hR1_i : rectSlice α₁ β₁ γ₁ δ₁ (i - 1) = rectSlice α₀ β₀ γ₀ δ₀ (A + B + 1 - i) :=
              rectSlice_reflect hrel1 hrel2 hrel3 hrel4 hi0 (by omega)
            rw [hR1_i, hR1_ip1]
            rcases hC_cases with hC | hC | hC
            · have hs1 : rectSlice α₀ β₀ γ₀ δ₀ (A + B + 1 - i) = rectSlice α₀ β₀ γ₀ δ₀ (i - 1) := by
                have := rectSlice_symm (α := α₀) (β := β₀) (γ := γ₀) (δ := δ₀) (s := i - 1) (by omega)
                rwa [hC, show A + B - (i - 1) = A + B + 1 - i by omega] at this
              have hs2 : rectSlice α₀ β₀ γ₀ δ₀ (A + B - i) = rectSlice α₀ β₀ γ₀ δ₀ i := by
                have := rectSlice_symm (α := α₀) (β := β₀) (γ := γ₀) (δ := δ₀) (s := i) (by omega)
                rwa [hC] at this
              rw [hs1, hs2]
              by_cases him : 2 * i + 1 ≤ A + B
              · have hm1 := rectSlice_mono (α := α₀) (β := β₀) (γ := γ₀) (δ := δ₀) (s := i - 1) (by omega)
                have hm2 := rectSlice_mono (α := α₀) (β := β₀) (γ := γ₀) (δ := δ₀) (s := i) (by omega)
                rw [show i - 1 + 1 = i by omega] at hm1; omega
              · -- `2 * i = A + B`: by symmetry `f(i + 1) = f(i - 1)`!
                have hsym := rectSlice_symm (α := α₀) (β := β₀) (γ := γ₀) (δ := δ₀) (s := i - 1) (by omega)
                rw [hC, show A + B - (i - 1) = i + 1 by omega] at hsym; omega
            · have hs1 : rectSlice α₀ β₀ γ₀ δ₀ (A + B + 1 - i) = rectSlice α₀ β₀ γ₀ δ₀ i := by
                have := rectSlice_symm (α := α₀) (β := β₀) (γ := γ₀) (δ := δ₀) (s := i) (by omega)
                rwa [hC] at this
              have hs2 : rectSlice α₀ β₀ γ₀ δ₀ (A + B - i) = rectSlice α₀ β₀ γ₀ δ₀ (i + 1) := by
                have := rectSlice_symm (α := α₀) (β := β₀) (γ := γ₀) (δ := δ₀) (s := i + 1) (by omega)
                rwa [hC, show A + B + 1 - (i + 1) = A + B - i by omega] at this
              rw [hs1, hs2]
              have hm := rectSlice_mono (α := α₀) (β := β₀) (γ := γ₀) (δ := δ₀) (s := i) (by omega)
              omega
            · have hs1 : rectSlice α₀ β₀ γ₀ δ₀ (A + B + 1 - i) = rectSlice α₀ β₀ γ₀ δ₀ (i + 1) := by
                have := rectSlice_symm (α := α₀) (β := β₀) (γ := γ₀) (δ := δ₀) (s := i + 1) (by omega)
                rwa [hC, show A + B + 2 - (i + 1) = A + B + 1 - i by omega] at this
              have hs2 : rectSlice α₀ β₀ γ₀ δ₀ (A + B - i) = rectSlice α₀ β₀ γ₀ δ₀ (i + 2) := by
                have := rectSlice_symm (α := α₀) (β := β₀) (γ := γ₀) (δ := δ₀) (s := i + 2) (by omega)
                rwa [hC, show A + B + 2 - (i + 2) = A + B - i by omega] at this
              rw [hs1, hs2]
              have hm1 := rectSlice_mono (α := α₀) (β := β₀) (γ := γ₀) (δ := δ₀) (s := i) (by omega)
              by_cases him : 2 * (i + 1) + 1 ≤ A + B + 2
              · have hm2 := rectSlice_mono (α := α₀) (β := β₀) (γ := γ₀) (δ := δ₀) (s := i + 1) (by omega)
                rw [show i + 1 + 1 = i + 2 by omega] at hm2
                omega
              · have hsym := rectSlice_symm (α := α₀) (β := β₀) (γ := γ₀) (δ := δ₀) (s := i) (by omega)
                rw [hC, show A + B + 2 - i = i + 2 by omega] at hsym; omega
          · have hi_eq : i = 0 := by omega
            subst hi_eq
            simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, add_zero, zero_add]
            rw [hR1_ip1]
            simp only [Nat.sub_zero]
            rcases hC_cases with hC | hC | hC
            · have hs := rectSlice_symm (α := α₀) (β := β₀) (γ := γ₀) (δ := δ₀) (s := 0) (by omega)
              rw [hC, Nat.sub_zero] at hs; omega
            · have hm := rectSlice_mono (α := α₀) (β := β₀) (γ := γ₀) (δ := δ₀) (s := 0) (by omega)
              rw [zero_add] at hm; omega
            · have hm := rectSlice_mono (α := α₀) (β := β₀) (γ := γ₀) (δ := δ₀) (s := 0) (by omega)
              rw [zero_add] at hm; omega
      · -- `Y = 2`: single centered rectangle at `y = 1`
        simp only [show ¬ (2 - 0 ≤ 1) by omega, and_false, false_and, ↓reduceIte, zero_add,
          show 1 ≤ 2 ∧ 2 - 1 ≤ 1 by omega, true_and, show 1 ≤ i + 1 by omega, Nat.add_sub_cancel]
        by_cases hi1 : 1 ≤ i
        · simp only [hi1, ↓reduceIte]
          have hm := rectSlice_mono
            (α := max (L1 : ℕ) ((L4 : ℕ) - 1)) (β := min (A - (L1 : ℕ)) (A + 2 - (L4 : ℕ) - 1))
            (γ := max (L2 : ℕ) ((L5 : ℕ) - 1)) (δ := min (B - (L2 : ℕ)) (B + 2 - (L5 : ℕ) - 1))
            (s := i - 1) (by
              have hc1 : max (L1 : ℕ) ((L4 : ℕ) - 1) + min (A - (L1 : ℕ)) (A + 2 - (L4 : ℕ) - 1) = A := by omega
              have hc2 : max (L2 : ℕ) ((L5 : ℕ) - 1) + min (B - (L2 : ℕ)) (B + 2 - (L5 : ℕ) - 1) = B := by omega
              omega)
          rwa [show i - 1 + 1 = i by omega] at hm
        · simp [hi1] :
      (∑ y ∈ Finset.range 2,
        if (y ≤ Y ∧ Y - y ≤ 1) ∧ y ≤ i then
          ((Finset.Icc (max (L1 : ℕ) ((L4 : ℕ) - y)) (min (A - (L1 : ℕ)) (A + Y - (L4 : ℕ) - y)) ×ˢ
            Finset.Icc (max (L2 : ℕ) ((L5 : ℕ) - y)) (min (B - (L2 : ℕ)) (B + Y - (L5 : ℕ) - y))).filter
              fun p : ℕ × ℕ => p.1 + p.2 = i - y).card
        else 0) ≤
      ∑ y ∈ Finset.range 2,
        if (y ≤ Y ∧ Y - y ≤ 1) ∧ y ≤ i + 1 then
          ((Finset.Icc (max (L1 : ℕ) ((L4 : ℕ) - y)) (min (A - (L1 : ℕ)) (A + Y - (L4 : ℕ) - y)) ×ˢ
            Finset.Icc (max (L2 : ℕ) ((L5 : ℕ) - y)) (min (B - (L2 : ℕ)) (B + Y - (L5 : ℕ) - y))).filter
              fun p : ℕ × ℕ => p.1 + p.2 = i + 1 - y).card
        else 0)
  · simp only [hAY, ↓reduceIte, le_rfl]

/-! ### Challenge–Reveal–Replace Kernel Properties and Full Dynamic CNA Theorem -/

/-- The 2-coordinate Challenge–Reveal–Replace kernel `F(a, b)` for player `p` (hand size `hp`,
prior `Ordered` weight `wp`) and Court deck `d` (size `hd`, prior `Ordered` weight `wd`).
After conditioning on `X_p ≥ 1`, moving 1 copy `p → d`, and drawing 1 uniformly random card
from the `hd + 1` cards in `d`, the unnormalized joint weight on post-move counts `(a, b)` is:
`F(a, b) = (if 1 ≤ a then C(hp, a) * wp a * C(hd, b) * wd b * (b + 1) / (hd + 1) else 0)
         + (if 1 ≤ b then C(hp, a + 1) * wp (a + 1) * C(hd, b - 1) * wd (b - 1) * (hd + 1 - b) / (hd + 1) else 0)`. -/
def crKernel (hp hd : ℕ) (wp wd : ℕ → ℝ) (a b : ℕ) : ℝ :=
  (if 1 ≤ a then (Nat.choose hp a : ℝ) * wp a * ((Nat.choose hd b : ℝ) * wd b) * ((b + 1 : ℕ) : ℝ) / ((hd + 1 : ℕ) : ℝ) else 0) +
  (if 1 ≤ b then (Nat.choose hp (a + 1) : ℝ) * wp (a + 1) * ((Nat.choose hd (b - 1) : ℝ) * wd (b - 1)) *
      (((hd + 1 : ℝ) - (b : ℝ)) / ((hd + 1 : ℕ) : ℝ)) else 0)

/-- Exact factored form of `crKernel`:
`crKernel hp hd wp wd a b = C(hd, b) * (g̃ a * q b + if 1 ≤ a then g̃ (a - 1) * q (b + 1) else 0)`,
where `g̃ a' = C(hp, a' + 1) * wp (a' + 1)` and `q b' = if b' = 0 then 0 else (b' / (hd + 1)) * wd (b' - 1)`. -/
private lemma crKernel_factored (hp hd : ℕ) (wp wd : ℕ → ℝ) (a b : ℕ) :
    let gtilde : ℕ → ℝ := fun a' => (Nat.choose hp (a' + 1) : ℝ) * wp (a' + 1)
    let q : ℕ → ℝ := fun b' => if b' = 0 then 0 else (b' : ℝ) / ((hd + 1 : ℕ) : ℝ) * wd (b' - 1)
    crKernel hp hd wp wd a b =
      (Nat.choose hd b : ℝ) * (gtilde a * q b + if 1 ≤ a then gtilde (a - 1) * q (b + 1) else 0) := by
  intro gtilde q
  unfold crKernel
  have hterm1 :
      (if 1 ≤ a then (Nat.choose hp a : ℝ) * wp a * ((Nat.choose hd b : ℝ) * wd b) * ((b + 1 : ℕ) : ℝ) / ((hd + 1 : ℕ) : ℝ) else 0) =
      (Nat.choose hd b : ℝ) * (if 1 ≤ a then gtilde (a - 1) * q (b + 1) else 0) := by
    by_cases ha : 1 ≤ a
    · simp only [ha, ↓reduceIte, gtilde, q, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel, show a - 1 + 1 = a by omega]
      push_cast; ring
    · simp [ha]
  have hterm2 :
      (if 1 ≤ b then (Nat.choose hp (a + 1) : ℝ) * wp (a + 1) * ((Nat.choose hd (b - 1) : ℝ) * wd (b - 1)) *
        (((hd + 1 : ℝ) - (b : ℝ)) / ((hd + 1 : ℕ) : ℝ)) else 0) =
      (Nat.choose hd b : ℝ) * (gtilde a * q b) := by
    by_cases hb : 1 ≤ b
    · have hb0 : b ≠ 0 := by omega
      simp only [hb, hb0, ↓reduceIte, gtilde, q]
      -- Identity: `C(hd, b - 1) * (hd + 1 - b) = C(hd, b) * b` for all `b ≥ 1`!
      have hbin : (Nat.choose hd (b - 1) : ℝ) * ((hd + 1 : ℝ) - (b : ℝ)) = (Nat.choose hd b : ℝ) * (b : ℝ) := by
        by_cases hble : b ≤ hd
        · have hnat : Nat.choose hd (b - 1) * (hd + 1 - b) = Nat.choose hd b * b := by
            have h1 := Nat.choose_succ_right_eq hd (b - 1)
            rw [show b - 1 + 1 = b by omega, show hd - (b - 1) = hd + 1 - b by omega] at h1
            linarith
          have hcast : ((hd + 1 - b : ℕ) : ℝ) = (hd + 1 : ℝ) - (b : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [← hcast]; exact_mod_cast hnat
        · by_cases hbeq : b = hd + 1
          · subst hbeq
            rw [Nat.choose_eq_zero_of_lt (by omega : hd < hd + 1)]
            push_cast; ring
          · rw [Nat.choose_eq_zero_of_lt (by omega : hd < b - 1),
                Nat.choose_eq_zero_of_lt (by omega : hd < b)]
            simp
      calc (Nat.choose hp (a + 1) : ℝ) * wp (a + 1) * ((Nat.choose hd (b - 1) : ℝ) * wd (b - 1)) *
              (((hd + 1 : ℝ) - (b : ℝ)) / ((hd + 1 : ℕ) : ℝ))
          = (Nat.choose hp (a + 1) : ℝ) * wp (a + 1) * wd (b - 1) *
              ((Nat.choose hd (b - 1) : ℝ) * ((hd + 1 : ℝ) - (b : ℝ))) / ((hd + 1 : ℕ) : ℝ) := by ring
        _ = (Nat.choose hp (a + 1) : ℝ) * wp (a + 1) * wd (b - 1) *
              ((Nat.choose hd b : ℝ) * (b : ℝ)) / ((hd + 1 : ℕ) : ℝ) := by rw [hbin]
        _ = (Nat.choose hd b : ℝ) * ((Nat.choose hp (a + 1) : ℝ) * wp (a + 1) * ((b : ℝ) / ((hd + 1 : ℕ) : ℝ) * wd (b - 1))) := by ring
    · have hb0 : b = 0 := by omega
      simp [hb0, q]
  rw [hterm1, hterm2]; ring

/-- Helper: `k ↦ C(h, k)` is `Ordered`. -/
lemma ordered_choose (h : ℕ) : Ordered (fun k => (Nat.choose h k : ℝ)) := by
  apply ordered_of_adj_and_interval_support (fun _ => Nat.cast_nonneg _)
  · intro k
    by_cases hk : k + 2 ≤ h
    · have h1 := Nat.choose_succ_right_eq h k
      have h2 := Nat.choose_succ_right_eq h (k + 1)
      have hkey : Nat.choose h k * Nat.choose h (k + 2) * ((k + 2) * (h - k)) =
          Nat.choose h (k + 1) * Nat.choose h (k + 1) * ((k + 1) * (h - (k + 1))) := by
        calc Nat.choose h k * Nat.choose h (k + 2) * ((k + 2) * (h - k))
            = (Nat.choose h k * (h - k)) * (Nat.choose h (k + 2) * (k + 2)) := by ring
          _ = (Nat.choose h (k + 1) * (k + 1)) * (Nat.choose h (k + 1) * (h - (k + 1))) := by rw [← h1, h2]
          _ = Nat.choose h (k + 1) * Nat.choose h (k + 1) * ((k + 1) * (h - (k + 1))) := by ring
      have hle_fac : (k + 1) * (h - (k + 1)) ≤ (k + 2) * (h - k) := by
        have : h - (k + 1) ≤ h - k := by omega
        nlinarith
      have hpos : 0 < (k + 2) * (h - k) := Nat.mul_pos (by omega) (by omega)
      have h1' : Nat.choose h k * Nat.choose h (k + 2) * ((k + 2) * (h - k)) ≤
          Nat.choose h (k + 1) * Nat.choose h (k + 1) * ((k + 2) * (h - k)) := by
        rw [hkey]; exact Nat.mul_le_mul_left _ hle_fac
      exact_mod_cast Nat.le_of_mul_le_mul_right h1' hpos
    · rw [Nat.choose_eq_zero_of_lt (by omega : h < k + 2)]
      simp only [Nat.cast_zero, mul_zero]
      positivity
  · intro a b c ha hb hac hcb
    have hbh : b ≤ h := by
      by_contra hlt
      rw [Nat.choose_eq_zero_of_lt (by omega : h < b)] at hb
      simp at hb
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))

lemma ordered_shift_left {f : ℕ → ℝ} (hf : Ordered f) : Ordered (fun k => f (k + 1)) := fun i j hij =>
  hf (i + 1) (j + 1) (by omega)

lemma ordered_shift_right {f : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k) (hf : Ordered f) :
    Ordered (fun k => if k = 0 then 0 else f (k - 1)) := by
  intro i j hij
  cases i with
  | zero =>
    simp only [↓reduceIte, zero_mul, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    apply mul_nonneg (hf0 _)
    split_ifs
    · exact le_rfl
    · exact hf0 _
  | succ i' =>
    have hj0 : j ≠ 0 := by omega
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, hj0, ↓reduceIte, Nat.add_sub_cancel]
    have h1 := hf i' (j - 1) (by omega)
    rwa [show j - 1 + 1 = j by omega] at h1

lemma ordered_nat_id : Ordered (fun k : ℕ => (k : ℝ)) := by
  intro i j hij
  push_cast
  have h : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  nlinarith

lemma tp2_hadamard {K L : ℕ → ℕ → ℝ} (hK0 : ∀ a b, 0 ≤ K a b) (hL0 : ∀ a b, 0 ≤ L a b)
    (hK : TP2 K) (hL : TP2 L) : TP2 (fun a b => K a b * L a b) := by
  intro a₁ a₂ b₁ b₂ ha hb
  dsimp only
  calc K a₁ b₂ * L a₁ b₂ * (K a₂ b₁ * L a₂ b₁)
      = (K a₁ b₂ * K a₂ b₁) * (L a₁ b₂ * L a₂ b₁) := by ring
    _ ≤ (K a₁ b₁ * K a₂ b₂) * (L a₁ b₁ * L a₂ b₂) :=
        mul_le_mul (hK a₁ a₂ b₁ b₂ ha hb) (hL a₁ a₂ b₁ b₂ ha hb)
          (mul_nonneg (hL0 _ _) (hL0 _ _)) (mul_nonneg (hK0 _ _) (hK0 _ _))
    _ = K a₁ b₁ * L a₁ b₁ * (K a₂ b₂ * L a₂ b₂) := by ring

lemma rr2_hadamard {H G : ℕ → ℕ → ℝ} (hH0 : ∀ a b, 0 ≤ H a b) (hG0 : ∀ a b, 0 ≤ G a b)
    (hH : RR2 H) (hG : RR2 G) : RR2 (fun a b => H a b * G a b) := by
  intro a₁ a₂ b₁ b₂ ha hb
  dsimp only
  calc H a₁ b₁ * G a₁ b₁ * (H a₂ b₂ * G a₂ b₂)
      = (H a₁ b₁ * H a₂ b₂) * (G a₁ b₁ * G a₂ b₂) := by ring
    _ ≤ (H a₁ b₂ * H a₂ b₁) * (G a₁ b₂ * G a₂ b₁) :=
        mul_le_mul (hH a₁ a₂ b₁ b₂ ha hb) (hG a₁ a₂ b₁ b₂ ha hb)
          (mul_nonneg (hG0 _ _) (hG0 _ _)) (mul_nonneg (hH0 _ _) (hH0 _ _))
    _ = H a₁ b₂ * G a₁ b₂ * (H a₂ b₁ * G a₂ b₁) := by ring

lemma rr2_scale {H : ℕ → ℕ → ℝ} (hH : RR2 H) {c d : ℕ → ℝ}
    (hc : ∀ a, 0 ≤ c a) (hd : ∀ b, 0 ≤ d b) : RR2 (fun a b => c a * d b * H a b) := by
  intro a₁ a₂ b₁ b₂ ha hb
  dsimp only
  have h1 := mul_le_mul_of_nonneg_left (hH a₁ a₂ b₁ b₂ ha hb)
    (mul_nonneg (mul_nonneg (hc a₁) (hc a₂)) (mul_nonneg (hd b₁) (hd b₂)))
  linarith

lemma tp2_scale_cols {K : ℕ → ℕ → ℝ} (hK : TP2 K) {d : ℕ → ℝ} (hd : ∀ b, 0 ≤ d b) :
    TP2 (fun a b => d b * K a b) := by
  intro a₁ a₂ b₁ b₂ ha hb
  dsimp only
  have h1 := mul_le_mul_of_nonneg_left (hK a₁ a₂ b₁ b₂ ha hb) (mul_nonneg (hd b₁) (hd b₂))
  linarith

lemma crKernel_nonneg (hp hd : ℕ) {wp wd : ℕ → ℝ}
    (hwp0 : ∀ k, 0 ≤ wp k) (hwd0 : ∀ k, 0 ≤ wd k) (a b : ℕ) :
    0 ≤ crKernel hp hd wp wd a b := by
  rw [crKernel_factored]
  dsimp only
  refine mul_nonneg (Nat.cast_nonneg _) (add_nonneg ?_ ?_)
  · apply mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hwp0 _))
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hwd0 _)
  · by_cases ha : 1 ≤ a
    · simp only [ha, ↓reduceIte, Nat.succ_ne_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hwp0 _))
        (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hwd0 _))
    · simp [ha]

/-- Property 1 of `crKernel`: `(a, b) ↦ crKernel hp hd wp wd a b` is `RR2`! -/
theorem crKernel_rr2 (hp hd : ℕ) {wp wd : ℕ → ℝ}
    (hwp0 : ∀ k, 0 ≤ wp k) (hwd0 : ∀ k, 0 ≤ wd k)
    (hwp : Ordered wp) (hwd : Ordered wd) :
    RR2 (crKernel hp hd wp wd) := by
  let gtilde : ℕ → ℝ := fun a' => (Nat.choose hp (a' + 1) : ℝ) * wp (a' + 1)
  let q : ℕ → ℝ := fun b' => if b' = 0 then 0 else (b' : ℝ) / ((hd + 1 : ℕ) : ℝ) * wd (b' - 1)
  have hg0 : ∀ k, 0 ≤ gtilde k := fun k => mul_nonneg (Nat.cast_nonneg _) (hwp0 _)
  have hg_ord : Ordered gtilde :=
    ordered_shift_left (ordered_mul (fun _ => Nat.cast_nonneg _) hwp0 (ordered_choose hp) hwp)
  have hq0 : ∀ k, 0 ≤ q k := fun k => by
    dsimp only [q]; split_ifs; exact le_rfl
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hwd0 _)
  have hq_ord : Ordered q := by
    have heq : q = fun b' : ℕ => ((b' : ℝ) * (1 / ((hd + 1 : ℕ) : ℝ))) * (if b' = 0 then 0 else wd (b' - 1)) := by
      funext b'; dsimp only [q]; split_ifs <;> ring
    rw [heq]
    exact ordered_mul (fun _ => by positivity) (fun k => by split_ifs; exact le_rfl; exact hwd0 _)
      (ordered_mul (fun _ => Nat.cast_nonneg _) (fun _ => by positivity) ordered_nat_id (ordered_const _))
      (ordered_shift_right hwd0 hwd)
  have hmat (a b : ℕ) :
      crKernel hp hd wp wd a b =
      (1 : ℝ) * (Nat.choose hd b : ℝ) *
        (∑ y ∈ Finset.range (1 + 1), (if y ≤ a then gtilde (a - y) else 0) * q (y + b)) := by
    rw [crKernel_factored, Finset.sum_range_succ, Finset.sum_range_one]
    dsimp only [gtilde, q]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, zero_add, add_comm 1 b, one_mul]
    by_cases ha : 1 ≤ a <;> simp [ha]
  intro a₁ a₂ b₁ b₂ ha hb
  rw [hmat, hmat, hmat, hmat]
  exact rr2_scale (tp2_mul_rr2 (tp2_sub_ordered hg0 hg_ord) (rr2_add_ordered hq0 hq_ord) 1)
    (fun _ => (by norm_num : (0 : ℝ) ≤ 1)) (fun _ => Nat.cast_nonneg _) a₁ a₂ b₁ b₂ ha hb

/-- Property 2 of `crKernel`: `(S, a) ↦ if a ≤ S then crKernel hp hd wp wd a (S - a) else 0` is `TP2`! -/
theorem crKernel_kp_tp2 (hp hd : ℕ) {wp wd : ℕ → ℝ}
    (hwp0 : ∀ k, 0 ≤ wp k) (hwd0 : ∀ k, 0 ≤ wd k)
    (_hwp : Ordered wp) (hwd : Ordered wd) :
    TP2 (fun S a => if a ≤ S then crKernel hp hd wp wd a (S - a) else 0) := by
  let gtilde : ℕ → ℝ := fun a' => (Nat.choose hp (a' + 1) : ℝ) * wp (a' + 1)
  let q : ℕ → ℝ := fun b' => if b' = 0 then 0 else (b' : ℝ) / ((hd + 1 : ℕ) : ℝ) * wd (b' - 1)
  have hg0 : ∀ k, 0 ≤ gtilde k := fun k => mul_nonneg (Nat.cast_nonneg _) (hwp0 _)
  have hq0 : ∀ k, 0 ≤ q k := fun k => by
    dsimp only [q]; split_ifs; exact le_rfl
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hwd0 _)
  have hq_ord : Ordered q := by
    have heq : q = fun b' : ℕ => ((b' : ℝ) * (1 / ((hd + 1 : ℕ) : ℝ))) * (if b' = 0 then 0 else wd (b' - 1)) := by
      funext b'; dsimp only [q]; split_ifs <;> ring
    rw [heq]
    exact ordered_mul (fun _ => by positivity) (fun k => by split_ifs; exact le_rfl; exact hwd0 _)
      (ordered_mul (fun _ => Nat.cast_nonneg _) (fun _ => by positivity) ordered_nat_id (ordered_const _))
      (ordered_shift_right hwd0 hwd)
  have hinner_eq (M S a : ℕ) (haM : a ≤ M) :
      (if a ≤ S then crKernel hp hd wp wd a (S - a) else 0) =
      (if a ≤ S then (Nat.choose hd (S - a) : ℝ) else 0) *
      (∑ a' ∈ Finset.range (M + 1),
        (if a' ≤ S then q (S - a') else 0) *
        (gtilde a' * if a' ≤ a then (if a - a' ≤ 1 then (1 : ℝ) else 0) else 0)) := by
    by_cases haS : a ≤ S
    · simp only [haS, ↓reduceIte]
      rw [crKernel_factored]
      congr 1
      -- Only `a' = a` and (if `1 ≤ a`) `a' = a - 1` survive in `Finset.range (M + 1)`!
      by_cases ha1 : 1 ≤ a
      · have hsub : ({a - 1, a} : Finset ℕ) ⊆ Finset.range (M + 1) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢; omega
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (by omega : a - 1 ≠ a)]
          have h1 : a - 1 ≤ S := by omega
          have h2 : a - 1 ≤ a := by omega
          have h3 : a - (a - 1) ≤ 1 := by omega
          have h4 : S - (a - 1) = S - a + 1 := by omega
          simp only [ha1, h1, h2, h3, h4, haS, le_refl, Nat.sub_self, Nat.zero_le, ↓reduceIte, mul_one]
          dsimp only [gtilde, q]; ring
        · intro x _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          by_cases hx1 : x ≤ a
          · have hx2 : ¬ (a - x ≤ 1) := by omega
            simp [hx1, hx2]
          · simp [hx1]
      · have ha0 : a = 0 := by omega
        subst ha0
        rw [Finset.sum_eq_single 0]
        · simp only [Nat.zero_le, Nat.sub_zero, ↓reduceIte, show ¬ (1 ≤ 0) by omega, add_zero, mul_one]
          dsimp only [gtilde, q]; ring
        · intro x _ hx0; simp [show ¬ (x ≤ 0) by omega]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [haS, ↓reduceIte, zero_mul]
  intro S₁ S₂ a₁ a₂ hS ha
  dsimp only
  rw [hinner_eq a₂ S₁ a₂ (le_rfl), hinner_eq a₂ S₂ a₁ ha,
      hinner_eq a₂ S₁ a₁ ha, hinner_eq a₂ S₂ a₂ (le_rfl)]
  have hM1 : TP2 (fun S a' => if a' ≤ S then q (S - a') else 0) := tp2_sub_ordered hq0 hq_ord
  have hM2 : TP2 (fun a' a => gtilde a' * if a' ≤ a then (if a - a' ≤ 1 then (1 : ℝ) else 0) else 0) :=
    tp2_scale_rows (tp2_transpose (tp2_sub_ordered (fun _ => by split_ifs <;> norm_num) (ordered_upper_threshold 1))) hg0
  have hC : TP2 (fun S a => if a ≤ S then (Nat.choose hd (S - a) : ℝ) else 0) :=
    tp2_sub_ordered (fun _ => Nat.cast_nonneg _) (ordered_choose hd)
  exact tp2_hadamard
    (fun S a => by split_ifs; exact Nat.cast_nonneg _; exact le_rfl)
    (fun S a => Finset.sum_nonneg fun a' _ => mul_nonneg (by split_ifs; exact hq0 _; exact le_rfl)
      (mul_nonneg (hg0 _) (by split_ifs <;> norm_num)))
    hC (tp2_mul_tp2 hM1 hM2 a₂) S₁ S₂ a₁ a₂ hS ha

/-- Property 3 of `crKernel`: `(S, b) ↦ if b ≤ S then crKernel hp hd wp wd (S - b) b else 0` is `TP2`! -/
theorem crKernel_kd_tp2 (hp hd : ℕ) {wp wd : ℕ → ℝ}
    (hwp0 : ∀ k, 0 ≤ wp k) (hwd0 : ∀ k, 0 ≤ wd k)
    (hwp : Ordered wp) (_hwd : Ordered wd) :
    TP2 (fun S b => if b ≤ S then crKernel hp hd wp wd (S - b) b else 0) := by
  let gtilde : ℕ → ℝ := fun a' => (Nat.choose hp (a' + 1) : ℝ) * wp (a' + 1)
  let q : ℕ → ℝ := fun b' => if b' = 0 then 0 else (b' : ℝ) / ((hd + 1 : ℕ) : ℝ) * wd (b' - 1)
  have hg0 : ∀ k, 0 ≤ gtilde k := fun k => mul_nonneg (Nat.cast_nonneg _) (hwp0 _)
  have hg_ord : Ordered gtilde :=
    ordered_shift_left (ordered_mul (fun _ => Nat.cast_nonneg _) hwp0 (ordered_choose hp) hwp)
  have hq0 : ∀ k, 0 ≤ q k := fun k => by
    dsimp only [q]; split_ifs; exact le_rfl
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hwd0 _)
  have hinner_eq (M S b : ℕ) (hSM : S ≤ M) :
      (if b ≤ S then crKernel hp hd wp wd (S - b) b else 0) =
      (Nat.choose hd b : ℝ) *
      (∑ b' ∈ Finset.range (M + 1),
        (if b' ≤ S then gtilde (S - b') else 0) *
        (q b' * if b ≤ b' then (if b' - b ≤ 1 then (1 : ℝ) else 0) else 0)) := by
    by_cases hbS : b ≤ S
    · simp only [hbS, ↓reduceIte]
      rw [crKernel_factored]
      congr 1
      by_cases hbS1 : b + 1 ≤ S
      · have hsub : ({b, b + 1} : Finset ℕ) ⊆ Finset.range (M + 1) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢; omega
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (by omega : b ≠ b + 1)]
          have h1 : 1 ≤ S - b := by omega
          have h2 : S - (b + 1) = S - b - 1 := by omega
          simp only [hbS, hbS1, h1, h2, le_refl, Nat.sub_self, Nat.zero_le,
            show b ≤ b + 1 by omega, show b + 1 - b ≤ 1 by omega, ↓reduceIte, mul_one]
          rfl
        · intro x _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          by_cases hx1 : b ≤ x
          · have hx2 : ¬ (x - b ≤ 1) := by omega
            simp [hx1, hx2]
          · simp [hx1]
      · have heq : b = S := by omega
        subst heq
        rw [Finset.sum_eq_single b]
        · simp only [le_refl, Nat.sub_self, Nat.zero_le, ↓reduceIte, show ¬ (1 ≤ 0) by omega, add_zero, mul_one]
          rfl
        · intro x _ hxb
          by_cases hx1 : x ≤ b
          · have hx2 : ¬ (b ≤ x) := by omega
            simp [hx2]
          · simp [hx1]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [hbS, ↓reduceIte]
      symm; rw [mul_eq_zero]; right
      apply Finset.sum_eq_zero; intro b' _
      by_cases h1 : b' ≤ S
      · have h2 : ¬ (b ≤ b') := by omega
        simp [h2]
      · simp [h1]
  intro S₁ S₂ b₁ b₂ hS hb
  dsimp only
  rw [hinner_eq S₂ S₁ b₂ hS, hinner_eq S₂ S₂ b₁ le_rfl,
      hinner_eq S₂ S₁ b₁ hS, hinner_eq S₂ S₂ b₂ le_rfl]
  have hN1 : TP2 (fun S b' => if b' ≤ S then gtilde (S - b') else 0) := tp2_sub_ordered hg0 hg_ord
  have hN2 : TP2 (fun b' b => q b' * if b ≤ b' then (if b' - b ≤ 1 then (1 : ℝ) else 0) else 0) :=
    tp2_scale_rows (tp2_sub_ordered (fun _ => by split_ifs <;> norm_num) (ordered_upper_threshold 1)) hq0
  exact tp2_scale_cols (tp2_mul_tp2 hN1 hN2 S₂) (fun _ => Nat.cast_nonneg _) S₁ S₂ b₁ b₂ hS hb

/-- Subset count-level convolution: sum of `∏ j ∈ S, f j (x j)` over `x ∈ validCounts k n`
supported on `S`. -/
def subsetConv {n : ℕ} (f : Fin n → ℕ → ℝ) (S : Finset (Fin n)) (k : ℕ) : ℝ :=
  ∑ x ∈ validCounts k n, if ∀ j, j ∉ S → x j = 0 then ∏ j ∈ S, f j (x j) else 0

lemma subsetConv_nonneg {n : ℕ} {f : Fin n → ℕ → ℝ} (hf0 : ∀ j k, 0 ≤ f j k)
    (S : Finset (Fin n)) (k : ℕ) : 0 ≤ subsetConv f S k := by
  apply Finset.sum_nonneg; intro x _
  split_ifs
  · exact Finset.prod_nonneg fun j _ => hf0 j _
  · exact le_rfl

lemma subsetConv_insert {n : ℕ} (f : Fin n → ℕ → ℝ) {j₀ : Fin n} {S : Finset (Fin n)} (hj₀ : j₀ ∉ S) (k : ℕ) :
    subsetConv f (insert j₀ S) k = discConv (f j₀) (subsetConv f S) k := by
  classical
  unfold subsetConv discConv
  rw [← Finset.sum_filter]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Counts n => x j₀) (t := Finset.range (k + 1))]
  · apply Finset.sum_congr rfl; intro r hr
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    symm
    dsimp only
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun x _ => Function.update x j₀ r) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, mem_validCounts] at hx ⊢
      refine ⟨⟨?_, ?_⟩, by simp⟩
      · have hsum_upd : (∑ j : Fin n, Function.update x j₀ r j) = r + ∑ j ∈ Finset.univ.erase j₀, x j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), Function.update_self]
          congr 1; apply Finset.sum_congr rfl; intro j hj
          exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
        have hsum_x : (∑ j ∈ Finset.univ.erase j₀, x j) = k - r := by
          have h := hx.1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hx.2 j₀ hj₀, zero_add] at h
          exact h
        rw [hsum_upd, hsum_x]; omega
      · intro j hj
        have hne : j ≠ j₀ := fun h => hj (h ▸ Finset.mem_insert_self j₀ S)
        have hnotS : j ∉ S := fun h => hj (Finset.mem_insert_of_mem h)
        rw [Function.update_of_ne hne]; exact hx.2 j hnotS
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_filter] at hx₁ hx₂
      funext j
      by_cases h : j = j₀
      · rw [h, hx₁.2 j₀ hj₀, hx₂.2 j₀ hj₀]
      · have := congrFun heq j
        simpa [Function.update_of_ne h] using this
    · intro x hx
      simp only [Finset.mem_filter, mem_validCounts] at hx
      refine ⟨Function.update x j₀ 0, ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_validCounts]
        refine ⟨?_, ?_⟩
        · have h := hx.1.1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hx.2] at h
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), Function.update_self, zero_add]
          have heq_s : (∑ j ∈ Finset.univ.erase j₀, Function.update x j₀ 0 j) =
              ∑ j ∈ Finset.univ.erase j₀, x j := Finset.sum_congr rfl fun j hj =>
            Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
          rw [heq_s]; omega
        · intro j hj
          by_cases h : j = j₀
          · rw [h]; simp
          · rw [Function.update_of_ne h]; exact hx.1.2 j (by simp [h, hj])
      · funext j; by_cases h : j = j₀
        · rw [h]; simp [hx.2]
        · simp [Function.update_of_ne h]
    · intro x hx
      rw [Finset.prod_insert hj₀, Function.update_self]
      congr 1
      apply Finset.prod_congr rfl; intro j hj
      have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hj)
      rw [Function.update_of_ne hne]
  · intro x hx
    simp only [Finset.mem_filter, mem_validCounts, Finset.mem_range] at hx ⊢
    have hle : x j₀ ≤ ∑ j : Fin n, x j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀)
    omega

lemma subsetConv_ordered {n : ℕ} {f : Fin n → ℕ → ℝ} (hf0 : ∀ j k, 0 ≤ f j k)
    (hf : ∀ j, Ordered (f j)) (S : Finset (Fin n)) : Ordered (subsetConv f S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have heq : subsetConv f ∅ = fun k => if k = 0 then (1 : ℝ) else 0 := by
      funext k; unfold subsetConv
      cases k with
      | zero =>
        rw [Finset.sum_eq_single (fun _ => 0)]
        · simp
        · intro x hx hne
          exfalso; apply hne; funext j
          have hsum := mem_validCounts.mp hx
          have hle : x j ≤ ∑ i : Fin n, x i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
        · intro hnot; exact absurd (mem_validCounts.mpr (by simp)) hnot
      | succ k =>
        simp only [show k + 1 ≠ 0 by omega, ↓reduceIte]
        apply Finset.sum_eq_zero; intro x hx
        have hnot : ¬ (∀ j : Fin n, j ∉ (∅ : Finset (Fin n)) → x j = 0) := by
          intro hall
          have hsum := mem_validCounts.mp hx
          have h0 : (∑ j : Fin n, x j) = 0 := Finset.sum_eq_zero fun j _ => hall j (Finset.notMem_empty j)
          omega
        rw [ite_eq_right hnot]
    rw [heq]; exact ordered_singleton 0
  | insert j₀ S hj₀ ih =>
    have heq : subsetConv f (insert j₀ S) = discConv (f j₀) (subsetConv f S) :=
      funext fun k => subsetConv_insert f hj₀ k
    rw [heq]
    exact ordered_conv (hf0 j₀) (subsetConv_nonneg hf0 S) (hf j₀) ih

/-- **Post-Challenge–Reveal–Replace Count Law (`challengeReplaceLaw`)**:
Starting from an `Ordered`-tilted single-role Coup deal with hand sizes `h` and prior `Ordered`
weights `w`, player `p` defends a challenge against Court deck `d` (`p ≠ d`) via `crKernel`,
followed by arbitrary product `Ordered` post-challenge weights `u` on all urns. -/
def challengeReplaceLaw {n : ℕ} (h : Fin n → ℕ) (p d : Fin n)
    (w u : Fin n → ℕ → ℝ) (x : Counts n) : ℝ :=
  crKernel (h p) (h d) (w p) (w d) (x p) (x d) * u p (x p) * u d (x d) *
    ∏ j ∈ (Finset.univ.erase p).erase d, ((Nat.choose (h j) (x j) : ℝ) * w j (x j) * u j (x j))

/-- **Conjecture B1 (1-Round Full Theorem — `challenge_replace_cna`)**:
Starting from any `Ordered`-tilted single-role Coup deal (`h, w`), applying the asymmetric
non-reversible Challenge–Reveal–Replace operator `T_{p ↔ d}` followed by arbitrary product
`Ordered` post-conditioning `u` preserves BOTH the 2-urn `RR2` minor on every pair AND
**full negative association** of `(Y_1, ..., Y_n)`! -/
theorem challenge_replace_cna {m n : ℕ} (h : Fin n → ℕ) (p d : Fin n) (hpd : p ≠ d)
    (w u : Fin n → ℕ → ℝ)
    (hw0 : ∀ j k, 0 ≤ w j k) (hw : ∀ j, Ordered (w j))
    (hu0 : ∀ j k, 0 ≤ u j k) (hu : ∀ j, Ordered (u j))
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (f g : Counts n → ℝ) (hf : localTest I f) (hg : localTest J g) :
    negCovCounts m (challengeReplaceLaw h p d w u) f g := by
  classical
  let C : (Counts n → ℝ) → Prop := fun ν =>
    ∃ u' : Fin n → ℕ → ℝ, (∀ j k, 0 ≤ u' j k) ∧ (∀ j, Ordered (u' j)) ∧
      ν = challengeReplaceLaw h p d w u'
  apply count_law_NA_of_rr2 C _ _ _ (challengeReplaceLaw h p d w u) ⟨u, hu0, hu, rfl⟩ I J hIJ f g hf hg
  · -- Nonnegativity
    rintro _ ⟨u', hu'0, _, rfl⟩ x _
    unfold challengeReplaceLaw
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (crKernel_nonneg (h p) (h d) (hw0 p) (hw0 d) _ _) (hu'0 p _)) (hu'0 d _))
      (Finset.prod_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw0 j _)) (hu'0 j _))
  · -- Closure under threshold pinning
    rintro _ ⟨u', hu'0, hu', rfl⟩ j₀ t b
    let mult : ℕ → ℝ := fun k => if decide (t.val < k) = b then 1 else 0
    have hm0 : ∀ k, 0 ≤ mult k := fun _ => by dsimp only [mult]; split_ifs <;> norm_num
    have hm : Ordered mult := by
      cases b
      · have heq : mult = fun k => if k ≤ t.val then (1 : ℝ) else 0 := by
          funext k; dsimp only [mult]; simp only [decide_eq_false_iff_not, not_lt]
        rw [heq]; exact ordered_upper_threshold t.val
      · have heq : mult = fun k => if t.val + 1 ≤ k then (1 : ℝ) else 0 := by
          funext k; dsimp only [mult]
          by_cases h1 : t.val < k <;> by_cases h2 : t.val + 1 ≤ k <;> simp [h1, h2] <;> omega
        rw [heq]; exact ordered_lower_threshold (t.val + 1)
    let u'' : Fin n → ℕ → ℝ := Function.update u' j₀ (fun k => u' j₀ k * mult k)
    refine ⟨u'', fun j k => by
      by_cases hj : j = j₀
      · subst hj; simpa [u''] using mul_nonneg (hu'0 j k) (hm0 k)
      · simp [u'', Function.update_of_ne hj, hu'0],
      fun j => by
        by_cases hj : j = j₀
        · subst hj; simpa [u''] using ordered_mul (hu'0 j) hm0 (hu' j) hm
        · simp [u'', Function.update_of_ne hj, hu'], ?_⟩
    funext x
    unfold challengeReplaceLaw
    by_cases hjp : j₀ = p
    · subst hjp
      have hdp : d ≠ j₀ := hpd.symm
      have hprod : (∏ j ∈ (Finset.univ.erase j₀).erase d, (Nat.choose (h j) (x j) : ℝ) * w j (x j) * u'' j (x j)) =
          ∏ j ∈ (Finset.univ.erase j₀).erase d, (Nat.choose (h j) (x j) : ℝ) * w j (x j) * u' j (x j) :=
        Finset.prod_congr rfl fun j hj => by
          have hne : j ≠ j₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          simp [u'', Function.update_of_ne hne]
      rw [hprod]; simp only [u'', Function.update_self, Function.update_of_ne hdp, mult]
      by_cases hc : decide (t.val < x j₀) = b <;> simp [hc]
    · by_cases hjd : j₀ = d
      · subst hjd
        have hprod : (∏ j ∈ (Finset.univ.erase p).erase j₀, (Nat.choose (h j) (x j) : ℝ) * w j (x j) * u'' j (x j)) =
            ∏ j ∈ (Finset.univ.erase p).erase j₀, (Nat.choose (h j) (x j) : ℝ) * w j (x j) * u' j (x j) :=
          Finset.prod_congr rfl fun j hj => by
            have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
            simp [u'', Function.update_of_ne hne]
        rw [hprod]; simp only [u'', Function.update_self, Function.update_of_ne (Ne.symm hjp), mult]
        by_cases hc : decide (t.val < x j₀) = b <;> simp [hc]
      · have hmem : j₀ ∈ (Finset.univ.erase p).erase d :=
          Finset.mem_erase.mpr ⟨hjd, Finset.mem_erase.mpr ⟨hjp, Finset.mem_univ j₀⟩⟩
        have hprod : (∏ j ∈ (Finset.univ.erase p).erase d, (Nat.choose (h j) (x j) : ℝ) * w j (x j) * u'' j (x j)) =
            mult (x j₀) * ∏ j ∈ (Finset.univ.erase p).erase d, (Nat.choose (h j) (x j) : ℝ) * w j (x j) * u' j (x j) := by
          rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem]
          have hrest : (∏ j ∈ ((Finset.univ.erase p).erase d).erase j₀, (Nat.choose (h j) (x j) : ℝ) * w j (x j) * u'' j (x j)) =
              ∏ j ∈ ((Finset.univ.erase p).erase d).erase j₀, (Nat.choose (h j) (x j) : ℝ) * w j (x j) * u' j (x j) :=
            Finset.prod_congr rfl fun j hj => by
              simp [u'', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hrest]; simp only [u'', Function.update_self]; ring
        rw [hprod]; simp only [u'', Function.update_of_ne (Ne.symm hjp), Function.update_of_ne (Ne.symm hjd), mult]
        by_cases hc : decide (t.val < x j₀) = b <;> simp [hc]
  · -- Two-urn RR₂ minor for EVERY distinct pair `(u₁, u₂)`!
    rintro _ ⟨u', hu'0, hu', rfl⟩ u₁ u₂ hu12
    let R : Finset (Fin n) := (Finset.univ.erase p).erase d
    let fl (j : Fin n) (k : ℕ) : ℝ := (Nat.choose (h j) k : ℝ) * w j k * u' j k
    have hfl0 : ∀ j k, 0 ≤ fl j k := fun j k =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw0 j k)) (hu'0 j k)
    have hfl_ord : ∀ j, Ordered (fl j) := fun j =>
      ordered_mul (fun k => mul_nonneg (Nat.cast_nonneg _) (hw0 j k)) (hu'0 j)
        (ordered_mul (fun _ => Nat.cast_nonneg _) (hw0 j) (ordered_choose (h j)) (hw j)) (hu' j)
    let F (a b : ℕ) : ℝ := crKernel (h p) (h d) (w p) (w d) a b * u' p a * u' d b
    have hF0 : ∀ a b, 0 ≤ F a b := fun a b =>
      mul_nonneg (mul_nonneg (crKernel_nonneg (h p) (h d) (hw0 p) (hw0 d) a b) (hu'0 p a)) (hu'0 d b)
    have hF_rr2 : RR2 F := by
      have heq : F = fun a b => u' p a * u' d b * crKernel (h p) (h d) (w p) (w d) a b := by
        funext a b; dsimp only [F]; ring
      rw [heq]; exact rr2_scale (crKernel_rr2 (h p) (h d) (hw0 p) (hw0 d) (hw p) (hw d)) (hu'0 p) (hu'0 d)
    have hKp_tp2 : TP2 (fun S a => if a ≤ S then F a (S - a) else 0) := by
      have heq : (fun S a => if a ≤ S then F a (S - a) else 0) =
          fun S a => u' p a * ((if a ≤ S then crKernel (h p) (h d) (w p) (w d) a (S - a) else 0) *
            (if a ≤ S then u' d (S - a) else 0)) := by
        funext S a; dsimp only [F]; split_ifs <;> ring
      rw [heq]
      exact tp2_scale_cols (tp2_hadamard
        (fun S a => by split_ifs; exact crKernel_nonneg (h p) (h d) (hw0 p) (hw0 d) _ _; exact le_rfl)
        (fun S a => by split_ifs; exact hu'0 d _; exact le_rfl)
        (crKernel_kp_tp2 (h p) (h d) (hw0 p) (hw0 d) (hw p) (hw d))
        (tp2_sub_ordered (hu'0 d) (hu' d))) (hu'0 p)
    have hKd_tp2 : TP2 (fun S b => if b ≤ S then F (S - b) b else 0) := by
      have heq : (fun S b => if b ≤ S then F (S - b) b else 0) =
          fun S b => u' d b * ((if b ≤ S then crKernel (h p) (h d) (w p) (w d) (S - b) b else 0) *
            (if b ≤ S then u' p (S - b) else 0)) := by
        funext S b; dsimp only [F]; split_ifs <;> ring
      rw [heq]
      exact tp2_scale_cols (tp2_hadamard
        (fun S b => by split_ifs; exact crKernel_nonneg (h p) (h d) (hw0 p) (hw0 d) _ _; exact le_rfl)
        (fun S b => by split_ifs; exact hu'0 p _; exact le_rfl)
        (crKernel_kd_tp2 (h p) (h d) (hw0 p) (hw0 d) (hw p) (hw d))
        (tp2_sub_ordered (hu'0 p) (hu' p))) (hu'0 d)
    -- Helper: sum of `challengeReplaceLaw` conditioned on `x p = a, x d = b` equals `F a b * subsetConv fl R (m - a - b)`!
    have hsum_pd (a b : ℕ) :
        (∑ x ∈ validCounts m n, if x p = a ∧ x d = b then challengeReplaceLaw h p d w u' x else 0) =
        F a b * (if a + b ≤ m then subsetConv fl R (m - (a + b)) else 0) := by
      by_cases hab : a + b ≤ m
      · simp only [hab, ↓reduceIte]
        unfold subsetConv
        rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun y _ => Function.update (Function.update y d b) p a) ?_ ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, mem_validCounts] at hy ⊢
          have hpR : p ∉ R := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
          have hdR : d ∉ R := fun h => (Finset.mem_erase.mp h).1 rfl
          refine ⟨?_, by simp, by rw [Function.update_of_ne hpd.symm, Function.update_self]⟩
          have hsum_R : (∑ j ∈ R, y j) = m - (a + b) := by
            have h := hy.1
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), hy.2 p hpR, zero_add] at h
            have hd_in : d ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpd.symm, Finset.mem_univ d⟩
            rw [← Finset.add_sum_erase _ _ hd_in, hy.2 d hdR, zero_add] at h
            exact h
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), Function.update_self]
          have hd_in : d ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpd.symm, Finset.mem_univ d⟩
          rw [← Finset.add_sum_erase _ _ hd_in, Function.update_of_ne hpd.symm, Function.update_self]
          have heq_R : (∑ j ∈ R, Function.update (Function.update y d b) p a j) = ∑ j ∈ R, y j :=
            Finset.sum_congr rfl fun j hj => by
              have h1 : j ≠ p := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
              have h2 : j ≠ d := Finset.ne_of_mem_erase hj
              rw [Function.update_of_ne h1, Function.update_of_ne h2]
          change a + (b + ∑ j ∈ R, Function.update (Function.update y d b) p a j) = m
          rw [heq_R, hsum_R]; omega
        · intro y₁ hy₁ y₂ hy₂ heq
          simp only [Finset.mem_filter] at hy₁ hy₂
          have hpR : p ∉ R := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
          have hdR : d ∉ R := fun h => (Finset.mem_erase.mp h).1 rfl
          funext j
          by_cases h1 : j = p
          · rw [h1, hy₁.2 p hpR, hy₂.2 p hpR]
          · by_cases h2 : j = d
            · rw [h2, hy₁.2 d hdR, hy₂.2 d hdR]
            · have := congrFun heq j
              simpa [Function.update_of_ne h1, Function.update_of_ne h2] using this
        · intro x hx
          simp only [Finset.mem_filter, mem_validCounts] at hx
          refine ⟨Function.update (Function.update x d 0) p 0, ?_, ?_⟩
          · simp only [Finset.mem_filter, mem_validCounts]
            refine ⟨?_, ?_⟩
            · have h := hx.1
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), hx.2.1] at h
              have hd_in : d ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpd.symm, Finset.mem_univ d⟩
              rw [← Finset.add_sum_erase _ _ hd_in, hx.2.2] at h
              change a + (b + ∑ j ∈ R, x j) = m at h
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), Function.update_self, zero_add]
              rw [← Finset.add_sum_erase _ _ hd_in, Function.update_of_ne hpd.symm, Function.update_self, zero_add]
              have heq_R : (∑ j ∈ R, Function.update (Function.update x d 0) p 0 j) = ∑ j ∈ R, x j :=
                Finset.sum_congr rfl fun j hj => by
                  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)),
                      Function.update_of_ne (Finset.ne_of_mem_erase hj)]
              change (∑ j ∈ R, Function.update (Function.update x d 0) p 0 j) = m - (a + b)
              rw [heq_R]; omega
            · intro j hj
              by_cases h1 : j = p
              · subst h1; simp
              · by_cases h2 : j = d
                · subst h2; rw [Function.update_of_ne h1, Function.update_self]
                · exact absurd (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ j⟩⟩) hj
          · funext j
            by_cases h1 : j = p
            · subst h1; simp [hx.2.1]
            · by_cases h2 : j = d
              · subst h2; rw [Function.update_of_ne h1, Function.update_self, hx.2.2]
              · simp [Function.update_of_ne h1, Function.update_of_ne h2]
        · intro y _
          unfold challengeReplaceLaw; dsimp only [F, fl]
          rw [Function.update_self, Function.update_of_ne hpd.symm, Function.update_self]
          congr 1
          apply Finset.prod_congr rfl; intro j hj
          rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)),
              Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      · simp only [hab, ↓reduceIte, mul_zero]
        apply Finset.sum_eq_zero; intro x hx
        have hnot : ¬ (x p = a ∧ x d = b) := by
          intro h
          have hsum := mem_validCounts.mp hx
          have hle : x p + x d ≤ ∑ j : Fin n, x j := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
            have hd_in : d ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpd.symm, Finset.mem_univ d⟩
            rw [← Finset.add_sum_erase _ _ hd_in]; omega
          omega
        simp [hnot]
    -- Helper: sum of `challengeReplaceLaw` conditioned on `x p = a, x d = b, x v = j` (for `v ∈ R`)
    have hsum_pdv_gen (u_arg : Fin n → ℕ → ℝ) (v : Fin n) (hvR : v ∈ R) (a b j : ℕ) :
        (∑ x ∈ validCounts m n, if x p = a ∧ x d = b ∧ x v = j then challengeReplaceLaw h p d w u_arg x else 0) =
        (crKernel (h p) (h d) (w p) (w d) a b * u_arg p a * u_arg d b) *
          ((Nat.choose (h v) j : ℝ) * w v j * u_arg v j) *
          (if a + b + j ≤ m then
            subsetConv (fun q k => (Nat.choose (h q) k : ℝ) * w q k * u_arg q k) (R.erase v) (m - (a + b + j))
          else 0) := by
      have hvp : v ≠ p := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hvR)
      have hvd : v ≠ d := Finset.ne_of_mem_erase hvR
      by_cases habj : a + b + j ≤ m
      · simp only [habj, ↓reduceIte]
        unfold subsetConv
        rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun y _ => Function.update (Function.update (Function.update y v j) d b) p a) ?_ ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, mem_validCounts] at hy ⊢
          have hpRv : p ∉ R.erase v := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).2).1 rfl
          have hdRv : d ∉ R.erase v := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
          have hvRv : v ∉ R.erase v := Finset.notMem_erase v R
          refine ⟨?_, by simp,
            by rw [Function.update_of_ne hpd.symm, Function.update_self],
            by rw [Function.update_of_ne hvp, Function.update_of_ne hvd, Function.update_self]⟩
          have hd_in : d ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpd.symm, Finset.mem_univ d⟩
          have hsum_Rv : (∑ q ∈ R.erase v, y q) = m - (a + b + j) := by
            have h := hy.1
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), hy.2 p hpRv, zero_add] at h
            rw [← Finset.add_sum_erase _ _ hd_in, hy.2 d hdRv, zero_add] at h
            rw [← Finset.add_sum_erase _ _ hvR, hy.2 v hvRv, zero_add] at h
            exact h
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), Function.update_self]
          rw [← Finset.add_sum_erase _ _ hd_in, Function.update_of_ne hpd.symm, Function.update_self]
          change a + (b + ∑ q ∈ R, Function.update (Function.update (Function.update y v j) d b) p a q) = m
          rw [← Finset.add_sum_erase _ _ hvR, Function.update_of_ne hvp, Function.update_of_ne hvd, Function.update_self]
          have heq_Rv : (∑ q ∈ R.erase v, Function.update (Function.update (Function.update y v j) d b) p a q) =
              ∑ q ∈ R.erase v, y q := Finset.sum_congr rfl fun q hq => by
            have h1 : q ≠ v := Finset.ne_of_mem_erase hq
            have h2 : q ≠ d := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)
            have h3 : q ≠ p := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))
            rw [Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]
          rw [heq_Rv, hsum_Rv]; omega
        · intro y₁ hy₁ y₂ hy₂ heq
          simp only [Finset.mem_filter] at hy₁ hy₂
          have hpRv : p ∉ R.erase v := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).2).1 rfl
          have hdRv : d ∉ R.erase v := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
          have hvRv : v ∉ R.erase v := Finset.notMem_erase v R
          funext q
          by_cases h1 : q = p
          · rw [h1, hy₁.2 p hpRv, hy₂.2 p hpRv]
          · by_cases h2 : q = d
            · rw [h2, hy₁.2 d hdRv, hy₂.2 d hdRv]
            · by_cases h3 : q = v
              · rw [h3, hy₁.2 v hvRv, hy₂.2 v hvRv]
              · have := congrFun heq q
                simpa [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3] using this
        · intro x hx
          simp only [Finset.mem_filter, mem_validCounts] at hx
          refine ⟨Function.update (Function.update (Function.update x v 0) d 0) p 0, ?_, ?_⟩
          · simp only [Finset.mem_filter, mem_validCounts]
            have hd_in : d ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpd.symm, Finset.mem_univ d⟩
            refine ⟨?_, ?_⟩
            · have h := hx.1
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), hx.2.1] at h
              rw [← Finset.add_sum_erase _ _ hd_in, hx.2.2.1] at h
              change a + (b + ∑ q ∈ R, x q) = m at h
              rw [← Finset.add_sum_erase _ _ hvR, hx.2.2.2] at h
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), Function.update_self, zero_add]
              rw [← Finset.add_sum_erase _ _ hd_in, Function.update_of_ne hpd.symm, Function.update_self, zero_add]
              change (∑ q ∈ R, Function.update (Function.update (Function.update x v 0) d 0) p 0 q) = m - (a + b + j)
              rw [← Finset.add_sum_erase _ _ hvR, Function.update_of_ne hvp, Function.update_of_ne hvd,
                  Function.update_self, zero_add]
              have heq_Rv : (∑ q ∈ R.erase v, Function.update (Function.update (Function.update x v 0) d 0) p 0 q) =
                  ∑ q ∈ R.erase v, x q := Finset.sum_congr rfl fun q hq => by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))),
                    Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)),
                    Function.update_of_ne (Finset.ne_of_mem_erase hq)]
              rw [heq_Rv]; omega
            · intro q hq
              by_cases h1 : q = p
              · subst h1; simp
              · by_cases h2 : q = d
                · subst h2; rw [Function.update_of_ne h1, Function.update_self]
                · by_cases h3 : q = v
                  · subst h3; rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_self]
                  · exact absurd (Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ q⟩⟩⟩) hq
          · funext q
            by_cases h1 : q = p
            · subst h1; simp [hx.2.1]
            · by_cases h2 : q = d
              · subst h2; rw [Function.update_of_ne h1, Function.update_self, hx.2.2.1]
              · by_cases h3 : q = v
                · subst h3; rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_self, hx.2.2.2]
                · simp [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
        · intro y _
          unfold challengeReplaceLaw
          rw [Function.update_self, Function.update_of_ne hpd.symm, Function.update_self]
          rw [← Finset.mul_prod_erase _ _ hvR, Function.update_of_ne hvp, Function.update_of_ne hvd, Function.update_self]
          have hrest : (∏ q ∈ R.erase v, (Nat.choose (h q) (Function.update (Function.update (Function.update y v j) d b) p a q) : ℝ) *
              w q (Function.update (Function.update (Function.update y v j) d b) p a q) *
              u_arg q (Function.update (Function.update (Function.update y v j) d b) p a q)) =
              ∏ q ∈ R.erase v, (Nat.choose (h q) (y q) : ℝ) * w q (y q) * u_arg q (y q) :=
            Finset.prod_congr rfl fun q hq => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))),
                  Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)),
                  Function.update_of_ne (Finset.ne_of_mem_erase hq)]
          rw [hrest]; ring
      · simp only [habj, ↓reduceIte, mul_zero]
        apply Finset.sum_eq_zero; intro x hx
        have hnot : ¬ (x p = a ∧ x d = b ∧ x v = j) := by
          intro h
          have hsum := mem_validCounts.mp hx
          have hd_in : d ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpd.symm, Finset.mem_univ d⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ _ hd_in] at hsum
          change x p + (x d + ∑ q ∈ R, x q) = m at hsum
          rw [← Finset.add_sum_erase _ _ hvR] at hsum
          omega
        simp [hnot]
    have hsum_pdv (v : Fin n) (hvR : v ∈ R) (a b j : ℕ) :
        (∑ x ∈ validCounts m n, if x p = a ∧ x d = b ∧ x v = j then challengeReplaceLaw h p d w u' x else 0) =
        F a b * fl v j * (if a + b + j ≤ m then subsetConv fl (R.erase v) (m - (a + b + j)) else 0) :=
      hsum_pdv_gen u' v hvR a b j
    -- Now split into the 4 cases for `(u₁, u₂)`:
    -- Case 1: `{u₁, u₂} = {p, d}`
    by_cases h1p : u₁ = p
    · subst h1p
      by_cases h2d : u₂ = d
      · subst h2d
        have htab (i j : ℕ) :
            (∑ x ∈ validCounts m n, if x u₁ = i ∧ x u₂ = j then challengeReplaceLaw h u₁ u₂ w u' x else 0) =
            F i j * (if i + j ≤ m then subsetConv fl R (m - (i + j)) else 0) := hsum_pd i j
        intro i₁ i₂ j₁ j₂ hi hj; dsimp only
        rw [htab, htab, htab, htab]
        have hR_rev : Ordered (fun k => if k ≤ m then subsetConv fl R (m - k) else 0) :=
          ordered_rev_trunc (subsetConv_nonneg hfl0 R) (subsetConv_ordered hfl0 hfl_ord R) m
        exact rr2_hadamard hF0
          (fun a b => by split_ifs; exact subsetConv_nonneg hfl0 R _; exact le_rfl)
          hF_rr2 (rr2_add_ordered (fun k => by split_ifs; exact subsetConv_nonneg hfl0 R _; exact le_rfl) hR_rev)
          i₁ i₂ j₁ j₂ hi hj
      · -- Case 2a: `u₁ = p, u₂ ∈ R`
        have hu2R : u₂ ∈ R := Finset.mem_erase.mpr ⟨h2d, Finset.mem_erase.mpr ⟨hu12.symm, Finset.mem_univ u₂⟩⟩
        have htab (i j : ℕ) :
            (∑ x ∈ validCounts m n, if x u₁ = i ∧ x u₂ = j then challengeReplaceLaw h u₁ d w u' x else 0) =
            (1 : ℝ) * fl u₂ j *
              ∑ S ∈ Finset.range (m + 1),
                (if i ≤ S then F i (S - i) else 0) *
                (if S + j ≤ m then subsetConv fl (R.erase u₂) (m - (S + j)) else 0) := by
          rw [one_mul, Finset.mul_sum]
          have hfiber :
              (∑ x ∈ validCounts m n, if x u₁ = i ∧ x u₂ = j then challengeReplaceLaw h u₁ d w u' x else 0) =
              ∑ b ∈ Finset.range (m + 1),
                ∑ x ∈ validCounts m n, if x u₁ = i ∧ x d = b ∧ x u₂ = j then challengeReplaceLaw h u₁ d w u' x else 0 := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Counts n => x d) (t := Finset.range (m + 1))]
            · apply Finset.sum_congr rfl; intro b _
              rw [← Finset.sum_filter]
              symm; rw [← Finset.sum_filter]
              apply Finset.sum_congr _ (fun _ _ => rfl)
              ext x; simp only [Finset.mem_filter]; tauto
            · intro x hx
              have hsum := mem_validCounts.mp hx
              have hle : x d ≤ ∑ q : Fin n, x q := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)
              exact Finset.mem_range.mpr (by omega)
          rw [hfiber]
          simp_rw [hsum_pdv u₂ hu2R i _ j]
          -- Reindex `b` to `S = i + b`
          by_cases him : i ≤ m
          · rw [← Finset.sum_subset (s₁ := Finset.range (m - i + 1)) (s₂ := Finset.range (m + 1))
              (by intro b hb; simp only [Finset.mem_range] at hb ⊢; omega)]
            · symm
              rw [← Finset.sum_subset (s₁ := Finset.Icc i m) (s₂ := Finset.range (m + 1))
                (by intro S hS; simp only [Finset.mem_Icc, Finset.mem_range] at hS ⊢; omega)]
              · refine Finset.sum_bij (fun S _ => S - i) ?_ ?_ ?_ ?_
                · intro S hS; simp only [Finset.mem_Icc, Finset.mem_range] at hS ⊢; omega
                · intro S₁ h₁ S₂ h₂ heq; simp only [Finset.mem_Icc] at h₁ h₂; omega
                · intro b hb; simp only [Finset.mem_range] at hb
                  exact ⟨i + b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro S hS; simp only [Finset.mem_Icc] at hS
                  simp only [hS.1, ↓reduceIte, show i + (S - i) = S by omega]
                  split_ifs <;> ring
              · intro S hS hnot
                have hlt : ¬ (i ≤ S) := by simp only [Finset.mem_Icc, Finset.mem_range] at hS hnot; omega
                simp [hlt]
            · intro b _ hnot
              have hgt : ¬ (i + b + j ≤ m) := by simp only [Finset.mem_range] at hnot; omega
              simp [hgt]
          · have hL0 : ∀ b ∈ Finset.range (m + 1),
                F i b * fl u₂ j * (if i + b + j ≤ m then subsetConv fl (R.erase u₂) (m - (i + b + j)) else 0) = 0 := by
              intro b _; simp [show ¬ (i + b + j ≤ m) by omega]
            have hR0 : ∀ S ∈ Finset.range (m + 1),
                fl u₂ j * ((if i ≤ S then F i (S - i) else 0) *
                  (if S + j ≤ m then subsetConv fl (R.erase u₂) (m - (S + j)) else 0)) = 0 := by
              intro S hS; simp only [Finset.mem_range] at hS
              simp [show ¬ (i ≤ S) by omega]
            rw [Finset.sum_eq_zero hL0, Finset.sum_eq_zero hR0]
        intro i₁ i₂ j₁ j₂ hi hj; dsimp only
        rw [htab, htab, htab, htab]
        have hH_ord : Ordered (fun k => if k ≤ m then subsetConv fl (R.erase u₂) (m - k) else 0) :=
          ordered_rev_trunc (subsetConv_nonneg hfl0 _) (subsetConv_ordered hfl0 hfl_ord _) m
        exact rr2_scale (tp2_mul_rr2 (tp2_transpose hKp_tp2)
          (rr2_add_ordered (fun k => by split_ifs; exact subsetConv_nonneg hfl0 _ _; exact le_rfl) hH_ord) m)
          (fun _ => (by norm_num : (0 : ℝ) ≤ 1)) (hfl0 u₂) i₁ i₂ j₁ j₂ hi hj
    · by_cases h2p : u₂ = p
      · subst h2p
        by_cases h1d : u₁ = d
        · subst h1d
          -- Case 1b: `u₁ = d, u₂ = p` (transpose of `(p, d)`)
          have htab (i j : ℕ) :
              (∑ x ∈ validCounts m n, if x u₁ = i ∧ x u₂ = j then challengeReplaceLaw h u₂ u₁ w u' x else 0) =
              F j i * (if j + i ≤ m then subsetConv fl R (m - (j + i)) else 0) := by
            rw [← hsum_pd j i]
            apply Finset.sum_congr rfl; intro x _
            congr 1; exact propext and_comm
          intro i₁ i₂ j₁ j₂ hi hj; dsimp only
          rw [htab, htab, htab, htab]
          have hR_rev : Ordered (fun k => if k ≤ m then subsetConv fl R (m - k) else 0) :=
            ordered_rev_trunc (subsetConv_nonneg hfl0 R) (subsetConv_ordered hfl0 hfl_ord R) m
          have hrr := rr2_hadamard hF0
            (fun a b => by split_ifs; exact subsetConv_nonneg hfl0 R _; exact le_rfl)
            hF_rr2 (rr2_add_ordered (fun k => by split_ifs; exact subsetConv_nonneg hfl0 R _; exact le_rfl) hR_rev)
            j₁ j₂ i₁ i₂ hj hi
          dsimp only at hrr; linarith
        · -- Case 2b: `u₁ ∈ R, u₂ = p` (transpose of Case 2a)
          have hu1R : u₁ ∈ R := Finset.mem_erase.mpr ⟨h1d, Finset.mem_erase.mpr ⟨h1p, Finset.mem_univ u₁⟩⟩
          have htab (i j : ℕ) :
              (∑ x ∈ validCounts m n, if x u₁ = i ∧ x u₂ = j then challengeReplaceLaw h u₂ d w u' x else 0) =
              fl u₁ i * (1 : ℝ) *
                ∑ S ∈ Finset.range (m + 1),
                  (if j ≤ S then F j (S - j) else 0) *
                  (if S + i ≤ m then subsetConv fl (R.erase u₁) (m - (S + i)) else 0) := by
            rw [mul_one, Finset.mul_sum]
            have hfiber :
                (∑ x ∈ validCounts m n, if x u₁ = i ∧ x u₂ = j then challengeReplaceLaw h u₂ d w u' x else 0) =
                ∑ b ∈ Finset.range (m + 1),
                  ∑ x ∈ validCounts m n, if x u₂ = j ∧ x d = b ∧ x u₁ = i then challengeReplaceLaw h u₂ d w u' x else 0 := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Counts n => x d) (t := Finset.range (m + 1))]
              · apply Finset.sum_congr rfl; intro b _
                rw [← Finset.sum_filter]; symm; rw [← Finset.sum_filter]
                apply Finset.sum_congr _ (fun _ _ => rfl)
                ext x; simp only [Finset.mem_filter]; tauto
              · intro x hx
                have hsum := mem_validCounts.mp hx
                have hle : x d ≤ ∑ q : Fin n, x q := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)
                exact Finset.mem_range.mpr (by omega)
            rw [hfiber]
            simp_rw [hsum_pdv u₁ hu1R j _ i]
            by_cases hjm : j ≤ m
            · rw [← Finset.sum_subset (s₁ := Finset.range (m - j + 1)) (s₂ := Finset.range (m + 1))
                (by intro b hb; simp only [Finset.mem_range] at hb ⊢; omega)]
              · symm
                rw [← Finset.sum_subset (s₁ := Finset.Icc j m) (s₂ := Finset.range (m + 1))
                  (by intro S hS; simp only [Finset.mem_Icc, Finset.mem_range] at hS ⊢; omega)]
                · refine Finset.sum_bij (fun S _ => S - j) ?_ ?_ ?_ ?_
                  · intro S hS; simp only [Finset.mem_Icc, Finset.mem_range] at hS ⊢; omega
                  · intro S₁ h₁ S₂ h₂ heq; simp only [Finset.mem_Icc] at h₁ h₂; omega
                  · intro b hb; simp only [Finset.mem_range] at hb
                    exact ⟨j + b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                  · intro S hS; simp only [Finset.mem_Icc] at hS
                    simp only [hS.1, ↓reduceIte, show j + (S - j) = S by omega]
                    split_ifs <;> ring
                · intro S hS hnot
                  have hlt : ¬ (j ≤ S) := by simp only [Finset.mem_Icc, Finset.mem_range] at hS hnot; omega
                  simp [hlt]
              · intro b _ hnot
                have hgt : ¬ (j + b + i ≤ m) := by simp only [Finset.mem_range] at hnot; omega
                simp [hgt]
            · have hL0 : ∀ b ∈ Finset.range (m + 1),
                  F j b * fl u₁ i * (if j + b + i ≤ m then subsetConv fl (R.erase u₁) (m - (j + b + i)) else 0) = 0 := by
                intro b _; simp [show ¬ (j + b + i ≤ m) by omega]
              have hR0 : ∀ S ∈ Finset.range (m + 1),
                  fl u₁ i * ((if j ≤ S then F j (S - j) else 0) *
                    (if S + i ≤ m then subsetConv fl (R.erase u₁) (m - (S + i)) else 0)) = 0 := by
                intro S hS; simp only [Finset.mem_range] at hS; simp [show ¬ (j ≤ S) by omega]
              rw [Finset.sum_eq_zero hL0, Finset.sum_eq_zero hR0]
          intro i₁ i₂ j₁ j₂ hi hj; dsimp only
          rw [htab, htab, htab, htab]
          have hH_ord : Ordered (fun k => if k ≤ m then subsetConv fl (R.erase u₁) (m - k) else 0) :=
            ordered_rev_trunc (subsetConv_nonneg hfl0 _) (subsetConv_ordered hfl0 hfl_ord _) m
          have hrr := rr2_scale (tp2_mul_rr2 (tp2_transpose hKp_tp2)
            (rr2_add_ordered (fun k => by split_ifs; exact subsetConv_nonneg hfl0 _ _; exact le_rfl) hH_ord) m)
            (fun _ => (by norm_num : (0 : ℝ) ≤ 1)) (hfl0 u₁) j₁ j₂ i₁ i₂ hj hi
          dsimp only at hrr; linarith
      · -- Neither `u₁` nor `u₂` is `p`! Check if one of them is `d`.
        by_cases h1d : u₁ = d
        · subst h1d
          -- Case 3a: `u₁ = d, u₂ ∈ R`
          have hu2R : u₂ ∈ R := Finset.mem_erase.mpr ⟨hu12.symm, Finset.mem_erase.mpr ⟨h2p, Finset.mem_univ u₂⟩⟩
          have htab (i j : ℕ) :
              (∑ x ∈ validCounts m n, if x u₁ = i ∧ x u₂ = j then challengeReplaceLaw h p u₁ w u' x else 0) =
              (1 : ℝ) * fl u₂ j *
                ∑ S ∈ Finset.range (m + 1),
                  (if i ≤ S then F (S - i) i else 0) *
                  (if S + j ≤ m then subsetConv fl (R.erase u₂) (m - (S + j)) else 0) := by
            rw [one_mul, Finset.mul_sum]
            have hfiber :
                (∑ x ∈ validCounts m n, if x u₁ = i ∧ x u₂ = j then challengeReplaceLaw h p u₁ w u' x else 0) =
                ∑ a ∈ Finset.range (m + 1),
                  ∑ x ∈ validCounts m n, if x p = a ∧ x u₁ = i ∧ x u₂ = j then challengeReplaceLaw h p u₁ w u' x else 0 := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Counts n => x p) (t := Finset.range (m + 1))]
              · apply Finset.sum_congr rfl; intro a _
                rw [← Finset.sum_filter]; symm; rw [← Finset.sum_filter]
                apply Finset.sum_congr _ (fun _ _ => rfl)
                ext x; simp only [Finset.mem_filter]; tauto
              · intro x hx
                have hsum := mem_validCounts.mp hx
                have hle : x p ≤ ∑ q : Fin n, x q := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
                exact Finset.mem_range.mpr (by omega)
            rw [hfiber]
            simp_rw [hsum_pdv u₂ hu2R _ i j]
            by_cases him : i ≤ m
            · rw [← Finset.sum_subset (s₁ := Finset.range (m - i + 1)) (s₂ := Finset.range (m + 1))
                (by intro a ha; simp only [Finset.mem_range] at ha ⊢; omega)]
              · symm
                rw [← Finset.sum_subset (s₁ := Finset.Icc i m) (s₂ := Finset.range (m + 1))
                  (by intro S hS; simp only [Finset.mem_Icc, Finset.mem_range] at hS ⊢; omega)]
                · refine Finset.sum_bij (fun S _ => S - i) ?_ ?_ ?_ ?_
                  · intro S hS; simp only [Finset.mem_Icc, Finset.mem_range] at hS ⊢; omega
                  · intro S₁ h₁ S₂ h₂ heq; simp only [Finset.mem_Icc] at h₁ h₂; omega
                  · intro a ha; simp only [Finset.mem_range] at ha
                    exact ⟨a + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                  · intro S hS; simp only [Finset.mem_Icc] at hS
                    simp only [hS.1, ↓reduceIte, show S - i + i = S by omega]
                    split_ifs <;> ring
                · intro S hS hnot
                  have hlt : ¬ (i ≤ S) := by simp only [Finset.mem_Icc, Finset.mem_range] at hS hnot; omega
                  simp [hlt]
              · intro a _ hnot
                have hgt : ¬ (a + i + j ≤ m) := by simp only [Finset.mem_range] at hnot; omega
                simp [hgt]
            · have hL0 : ∀ a ∈ Finset.range (m + 1),
                  F a i * fl u₂ j * (if a + i + j ≤ m then subsetConv fl (R.erase u₂) (m - (a + i + j)) else 0) = 0 := by
                intro a _; simp [show ¬ (a + i + j ≤ m) by omega]
              have hR0 : ∀ S ∈ Finset.range (m + 1),
                  fl u₂ j * ((if i ≤ S then F (S - i) i else 0) *
                    (if S + j ≤ m then subsetConv fl (R.erase u₂) (m - (S + j)) else 0)) = 0 := by
                intro S hS; simp only [Finset.mem_range] at hS; simp [show ¬ (i ≤ S) by omega]
              rw [Finset.sum_eq_zero hL0, Finset.sum_eq_zero hR0]
          intro i₁ i₂ j₁ j₂ hi hj; dsimp only
          rw [htab, htab, htab, htab]
          have hH_ord : Ordered (fun k => if k ≤ m then subsetConv fl (R.erase u₂) (m - k) else 0) :=
            ordered_rev_trunc (subsetConv_nonneg hfl0 _) (subsetConv_ordered hfl0 hfl_ord _) m
          exact rr2_scale (tp2_mul_rr2 (tp2_transpose hKd_tp2)
            (rr2_add_ordered (fun k => by split_ifs; exact subsetConv_nonneg hfl0 _ _; exact le_rfl) hH_ord) m)
            (fun _ => (by norm_num : (0 : ℝ) ≤ 1)) (hfl0 u₂) i₁ i₂ j₁ j₂ hi hj
        · by_cases h2d : u₂ = d
          · subst h2d
            -- Case 3b: `u₁ ∈ R, u₂ = d` (transpose of Case 3a)
            have hu1R : u₁ ∈ R := Finset.mem_erase.mpr ⟨h1d, Finset.mem_erase.mpr ⟨h1p, Finset.mem_univ u₁⟩⟩
            have htab (i j : ℕ) :
                (∑ x ∈ validCounts m n, if x u₁ = i ∧ x u₂ = j then challengeReplaceLaw h p u₂ w u' x else 0) =
                fl u₁ i * (1 : ℝ) *
                  ∑ S ∈ Finset.range (m + 1),
                    (if j ≤ S then F (S - j) j else 0) *
                    (if S + i ≤ m then subsetConv fl (R.erase u₁) (m - (S + i)) else 0) := by
              rw [mul_one, Finset.mul_sum]
              have hfiber :
                  (∑ x ∈ validCounts m n, if x u₁ = i ∧ x u₂ = j then challengeReplaceLaw h p u₂ w u' x else 0) =
                  ∑ a ∈ Finset.range (m + 1),
                    ∑ x ∈ validCounts m n, if x p = a ∧ x u₂ = j ∧ x u₁ = i then challengeReplaceLaw h p u₂ w u' x else 0 := by
                rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Counts n => x p) (t := Finset.range (m + 1))]
                · apply Finset.sum_congr rfl; intro a _
                  rw [← Finset.sum_filter]; symm; rw [← Finset.sum_filter]
                  apply Finset.sum_congr _ (fun _ _ => rfl)
                  ext x; simp only [Finset.mem_filter]; tauto
                · intro x hx
                  have hsum := mem_validCounts.mp hx
                  have hle : x p ≤ ∑ q : Fin n, x q := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
                  exact Finset.mem_range.mpr (by omega)
              rw [hfiber]
              simp_rw [hsum_pdv u₁ hu1R _ j i]
              by_cases hjm : j ≤ m
              · rw [← Finset.sum_subset (s₁ := Finset.range (m - j + 1)) (s₂ := Finset.range (m + 1))
                  (by intro a ha; simp only [Finset.mem_range] at ha ⊢; omega)]
                · symm
                  rw [← Finset.sum_subset (s₁ := Finset.Icc j m) (s₂ := Finset.range (m + 1))
                    (by intro S hS; simp only [Finset.mem_Icc, Finset.mem_range] at hS ⊢; omega)]
                  · refine Finset.sum_bij (fun S _ => S - j) ?_ ?_ ?_ ?_
                    · intro S hS; simp only [Finset.mem_Icc, Finset.mem_range] at hS ⊢; omega
                    · intro S₁ h₁ S₂ h₂ heq; simp only [Finset.mem_Icc] at h₁ h₂; omega
                    · intro a ha; simp only [Finset.mem_range] at ha
                      exact ⟨a + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                    · intro S hS; simp only [Finset.mem_Icc] at hS
                      simp only [hS.1, ↓reduceIte, show S - j + j = S by omega]
                      split_ifs <;> ring
                  · intro S hS hnot
                    have hlt : ¬ (j ≤ S) := by simp only [Finset.mem_Icc, Finset.mem_range] at hS hnot; omega
                    simp [hlt]
                · intro a _ hnot
                  have hgt : ¬ (a + j + i ≤ m) := by simp only [Finset.mem_range] at hnot; omega
                  simp [hgt]
              · have hL0 : ∀ a ∈ Finset.range (m + 1),
                    F a j * fl u₁ i * (if a + j + i ≤ m then subsetConv fl (R.erase u₁) (m - (a + j + i)) else 0) = 0 := by
                  intro a _; simp [show ¬ (a + j + i ≤ m) by omega]
                have hR0 : ∀ S ∈ Finset.range (m + 1),
                    fl u₁ i * ((if j ≤ S then F (S - j) j else 0) *
                      (if S + i ≤ m then subsetConv fl (R.erase u₁) (m - (S + i)) else 0)) = 0 := by
                  intro S hS; simp only [Finset.mem_range] at hS; simp [show ¬ (j ≤ S) by omega]
                rw [Finset.sum_eq_zero hL0, Finset.sum_eq_zero hR0]
            intro i₁ i₂ j₁ j₂ hi hj; dsimp only
            rw [htab, htab, htab, htab]
            have hH_ord : Ordered (fun k => if k ≤ m then subsetConv fl (R.erase u₁) (m - k) else 0) :=
              ordered_rev_trunc (subsetConv_nonneg hfl0 _) (subsetConv_ordered hfl0 hfl_ord _) m
            have hrr := rr2_scale (tp2_mul_rr2 (tp2_transpose hKd_tp2)
              (rr2_add_ordered (fun k => by split_ifs; exact subsetConv_nonneg hfl0 _ _; exact le_rfl) hH_ord) m)
              (fun _ => (by norm_num : (0 : ℝ) ≤ 1)) (hfl0 u₁) j₁ j₂ i₁ i₂ hj hi
            dsimp only at hrr; linarith
          · -- Case 4: BOTH `u₁, u₂ ∈ R` (`u₁ ≠ u₂`)!
            have hu1R : u₁ ∈ R := Finset.mem_erase.mpr ⟨h1d, Finset.mem_erase.mpr ⟨h1p, Finset.mem_univ u₁⟩⟩
            have hu2R : u₂ ∈ R := Finset.mem_erase.mpr ⟨h2d, Finset.mem_erase.mpr ⟨h2p, Finset.mem_univ u₂⟩⟩
            have hu2_R1 : u₂ ∈ R.erase u₁ := Finset.mem_erase.mpr ⟨hu12.symm, hu2R⟩
            let R' : Finset (Fin n) := (R.erase u₁).erase u₂
            let Gpd (S : ℕ) : ℝ := ∑ a ∈ Finset.range (S + 1), F a (S - a)
            have hGpd0 : ∀ S, 0 ≤ Gpd S := fun S => Finset.sum_nonneg fun a _ => hF0 a (S - a)
            have hGpd_ord : Ordered Gpd := by
              let gtilde : ℕ → ℝ := fun a' => (Nat.choose (h p) (a' + 1) : ℝ) * w p (a' + 1)
              let q : ℕ → ℝ := fun b' => if b' = 0 then 0 else (b' : ℝ) / ((h d + 1 : ℕ) : ℝ) * w d (b' - 1)
              let vtilde : ℕ → ℝ := fun b => (Nat.choose (h d) b : ℝ) * u' d b
              have hgt0 : ∀ k, 0 ≤ gtilde k := fun k => mul_nonneg (Nat.cast_nonneg _) (hw0 p _)
              have hgt_ord : Ordered gtilde :=
                ordered_shift_left (ordered_mul (fun _ => Nat.cast_nonneg _) (hw0 p) (ordered_choose (h p)) (hw p))
              have hq0 : ∀ k, 0 ≤ q k := fun k => by
                dsimp only [q]; split_ifs; exact le_rfl
                exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hw0 d _)
              have hq_ord : Ordered q := by
                have heq : q = fun b' : ℕ => ((b' : ℝ) * (1 / ((h d + 1 : ℕ) : ℝ))) * (if b' = 0 then 0 else w d (b' - 1)) := by
                  funext b'; dsimp only [q]; split_ifs <;> ring
                rw [heq]
                exact ordered_mul (fun _ => by positivity) (fun k => by split_ifs; exact le_rfl; exact hw0 d _)
                  (ordered_mul (fun _ => Nat.cast_nonneg _) (fun _ => by positivity) ordered_nat_id (ordered_const _))
                  (ordered_shift_right (hw0 d) (hw d))
              have hvt0 : ∀ k, 0 ≤ vtilde k := fun k => mul_nonneg (Nat.cast_nonneg _) (hu'0 d k)
              have hvt_ord : Ordered vtilde :=
                ordered_mul (fun _ => Nat.cast_nonneg _) (hu'0 d) (ordered_choose (h d)) (hu' d)
              have heq_G : Gpd = fun S => ∑ a ∈ Finset.range (S + 1),
                  u' p a * vtilde (S - a) * (gtilde a * q (S - a) + if 1 ≤ a then gtilde (a - 1) * q (S - a + 1) else 0) := by
                funext S; dsimp only [Gpd, F, vtilde]
                apply Finset.sum_congr rfl; intro a _
                rw [crKernel_factored]; dsimp only [gtilde, q]; ring
              rw [heq_G]
              exact ordered_cr_sum hgt0 hq0 (hu'0 p) hvt0 hgt_ord hq_ord (hu' p) hvt_ord
            -- Express pair table as `fl u₁ i * fl u₂ j * (if i + j ≤ m then discConv Gpd (subsetConv fl R') (m - (i + j)) else 0)`!
            have htab (i j : ℕ) :
                (∑ x ∈ validCounts m n, if x u₁ = i ∧ x u₂ = j then challengeReplaceLaw h p d w u' x else 0) =
                fl u₁ i * fl u₂ j * (if i + j ≤ m then discConv Gpd (subsetConv fl R') (m - (i + j)) else 0) := by
              -- Split by `x p = a` and `x d = b` first, then factor `x u₁ = i, x u₂ = j` out of `R`!
              have hfiber :
                  (∑ x ∈ validCounts m n, if x u₁ = i ∧ x u₂ = j then challengeReplaceLaw h p d w u' x else 0) =
                  ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
                    ∑ x ∈ validCounts m n, if x p = a ∧ x d = b ∧ x u₁ = i ∧ x u₂ = j then challengeReplaceLaw h p d w u' x else 0 := by
                rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Counts n => x p) (t := Finset.range (m + 1))]
                · apply Finset.sum_congr rfl; intro a _
                  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Counts n => x d) (t := Finset.range (m + 1))]
                  · apply Finset.sum_congr rfl; intro b _
                    rw [← Finset.sum_filter]; symm; rw [← Finset.sum_filter]
                    apply Finset.sum_congr _ (fun _ _ => rfl)
                    ext x; simp only [Finset.mem_filter]; tauto
                  · intro x hx
                    have hsum := mem_validCounts.mp (Finset.mem_filter.mp hx).1
                    have hle : x d ≤ ∑ q : Fin n, x q := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)
                    exact Finset.mem_range.mpr (by omega)
                · intro x hx
                  have hsum := mem_validCounts.mp hx
                  have hle : x p ≤ ∑ q : Fin n, x q := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
                  exact Finset.mem_range.mpr (by omega)
              have hinner4 (a b : ℕ) :
                  (∑ x ∈ validCounts m n, if x p = a ∧ x d = b ∧ x u₁ = i ∧ x u₂ = j then challengeReplaceLaw h p d w u' x else 0) =
                  F a b * fl u₁ i * fl u₂ j * (if a + b + i + j ≤ m then subsetConv fl R' (m - (a + b + i + j)) else 0) := by
                -- Reuse `hsum_pdv` idea directly via `subsetConv_insert`? Or direct bijection (identical to `hsum_pdv`)!
                -- Even shorter: rewrite `x u₁ = i ∧ x u₂ = j` by filtering `R`:
                have hR_eq : R = insert u₁ (insert u₂ R') := by
                  rw [Finset.insert_erase hu2_R1, Finset.insert_erase hu1R]
                -- Actually, group `hsum_pdv`? Let's do a direct 1-step reduction using `hsum_pdv`!
                -- Notice `challengeReplaceLaw h p d w (update u' u₂ (if k = j then u' u₂ k else 0))`!
                let u_pin : Fin n → ℕ → ℝ := Function.update u' u₂ (fun k => if k = j then u' u₂ k else 0)
                have hpin_eq : ∀ x : Counts n,
                    (if x p = a ∧ x d = b ∧ x u₁ = i ∧ x u₂ = j then challengeReplaceLaw h p d w u' x else 0) =
                    if x p = a ∧ x d = b ∧ x u₁ = i then challengeReplaceLaw h p d w u_pin x else 0 := by
                  intro x
                  unfold challengeReplaceLaw
                  have hprod_pin : (∏ q ∈ R, (Nat.choose (h q) (x q) : ℝ) * w q (x q) * u_pin q (x q)) =
                      (if x u₂ = j then 1 else 0) * ∏ q ∈ R, (Nat.choose (h q) (x q) : ℝ) * w q (x q) * u' q (x q) := by
                    rw [← Finset.mul_prod_erase _ _ hu2R, ← Finset.mul_prod_erase _ _ hu2R]
                    have hrest : (∏ q ∈ R.erase u₂, (Nat.choose (h q) (x q) : ℝ) * w q (x q) * u_pin q (x q)) =
                        ∏ q ∈ R.erase u₂, (Nat.choose (h q) (x q) : ℝ) * w q (x q) * u' q (x q) :=
                      Finset.prod_congr rfl fun q hq => by simp [u_pin, Function.update_of_ne (Finset.ne_of_mem_erase hq)]
                    rw [hrest]; simp only [u_pin, Function.update_self]
                    by_cases hxj : x u₂ = j <;> simp [hxj]
                  change (if x p = a ∧ x d = b ∧ x u₁ = i ∧ x u₂ = j then _ * ∏ q ∈ R, _ else 0) =
                      if x p = a ∧ x d = b ∧ x u₁ = i then _ * ∏ q ∈ R, _ else 0
                  rw [hprod_pin]
                  simp only [u_pin, Function.update_of_ne (Ne.symm h2p), Function.update_of_ne (Ne.symm h2d)]
                  by_cases h1 : x p = a ∧ x d = b ∧ x u₁ = i <;> by_cases h2 : x u₂ = j <;> simp [h1, h2]
                -- Apply the exact same formula for `u_pin` at `u₁ = i`, then simplify `subsetConv fl_pin (R.erase u₁)`!
                have hfl_pin (q : Fin n) (k : ℕ) :
                    (Nat.choose (h q) k : ℝ) * w q k * u_pin q k =
                      if q = u₂ then (if k = j then fl u₂ j else 0) else fl q k := by
                  dsimp only [u_pin, fl]
                  by_cases hq : q = u₂
                  · subst hq; simp only [↓reduceIte, Function.update_self]
                    split_ifs with hk; subst hk; rfl; ring
                  · simp only [hq, ↓reduceIte, Function.update_of_ne hq]
                -- Use `subsetConv_insert` on `R.erase u₁ = insert u₂ R'`!
                have hconv_pin (K : ℕ) :
                    subsetConv (fun q k => (Nat.choose (h q) k : ℝ) * w q k * u_pin q k) (R.erase u₁) K =
                    fl u₂ j * (if j ≤ K then subsetConv fl R' (K - j) else 0) := by
                  have hins : R.erase u₁ = insert u₂ R' := (Finset.insert_erase hu2_R1).symm
                  rw [hins, subsetConv_insert _ (Finset.notMem_erase u₂ (R.erase u₁))]
                  unfold discConv
                  have hrest_sc (t : ℕ) :
                      subsetConv (fun q k => (Nat.choose (h q) k : ℝ) * w q k * u_pin q k) R' t = subsetConv fl R' t := by
                    unfold subsetConv; apply Finset.sum_congr rfl; intro x _
                    split_ifs
                    · apply Finset.prod_congr rfl; intro q hq
                      dsimp only; rw [hfl_pin, ite_eq_right (Finset.ne_of_mem_erase hq)]
                    · rfl
                  have hterm_pin (r : ℕ) :
                      ((Nat.choose (h u₂) r : ℝ) * w u₂ r * u_pin u₂ r) *
                        subsetConv (fun q k => (Nat.choose (h q) k : ℝ) * w q k * u_pin q k) R' (K - r) =
                      (if r = j then fl u₂ j else 0) * subsetConv fl R' (K - r) := by
                    rw [hfl_pin u₂, ite_eq_left rfl, hrest_sc]
                  rw [Finset.sum_congr rfl fun r _ => hterm_pin r]
                  by_cases hjK : j ≤ K
                  · simp only [hjK, ↓reduceIte]
                    rw [Finset.sum_eq_single j]
                    · simp only [↓reduceIte]
                    · intro r _ hrj; simp [hrj]
                    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
                  · simp only [hjK, ↓reduceIte, mul_zero]
                    apply Finset.sum_eq_zero; intro r hr
                    have hrK : r ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
                    simp [show r ≠ j by omega]
                rw [Finset.sum_congr rfl fun x _ => hpin_eq x, hsum_pdv_gen u_pin u₁ hu1R a b i]
                have hfl_u1 : (Nat.choose (h u₁) i : ℝ) * w u₁ i * u_pin u₁ i = fl u₁ i := by
                  rw [hfl_pin, ite_eq_right hu12]
                have hF_pin : crKernel (h p) (h d) (w p) (w d) a b * u_pin p a * u_pin d b = F a b := by
                  dsimp only [F, u_pin]
                  rw [Function.update_of_ne (Ne.symm h2p), Function.update_of_ne (Ne.symm h2d)]
                rw [hfl_u1, hF_pin]
                by_cases habi : a + b + i ≤ m
                · simp only [habi, ↓reduceIte, hconv_pin]
                  by_cases hjm : j ≤ m - (a + b + i)
                  · have habij : a + b + i + j ≤ m := by omega
                    have hsub : m - (a + b + i) - j = m - (a + b + i + j) := by omega
                    simp only [hjm, habij, hsub, ↓reduceIte]; ring
                  · have habij : ¬ (a + b + i + j ≤ m) := by omega
                    simp only [hjm, habij, ↓reduceIte, mul_zero]
                · have habij : ¬ (a + b + i + j ≤ m) := by omega
                  simp only [habi, habij, ↓reduceIte, mul_zero]
              rw [hfiber]
              simp_rw [hinner4]
              by_cases hijm : i + j ≤ m
              · simp only [hijm, ↓reduceIte]
                unfold discConv
                -- Reindex `(a, b)` with `a + b ≤ m - (i + j)` by `S = a + b`!
                rw [Finset.mul_sum]
                have hL_sub :
                    (∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
                      F a b * fl u₁ i * fl u₂ j * (if a + b + i + j ≤ m then subsetConv fl R' (m - (a + b + i + j)) else 0)) =
                    ∑ S ∈ Finset.range (m - (i + j) + 1),
                      fl u₁ i * fl u₂ j * (Gpd S * subsetConv fl R' (m - (i + j) - S)) := by
                  simp_rw [Gpd, Finset.sum_mul, Finset.mul_sum]
                  rw [← Finset.sum_product']
                  rw [← Finset.sum_subset (s₁ := (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
                      fun ab => ab.1 + ab.2 ≤ m - (i + j)) (Finset.filter_subset _ _)]
                  · symm
                    have hR_flat :
                        (∑ S ∈ Finset.range (m - (i + j) + 1), ∑ a ∈ Finset.range (S + 1),
                          fl u₁ i * fl u₂ j * (F a (S - a) * subsetConv fl R' (m - (i + j) - S))) =
                        ∑ Sa ∈ ((Finset.range (m - (i + j) + 1) ×ˢ Finset.range (m - (i + j) + 1)).filter
                            fun Sa => Sa.2 ≤ Sa.1),
                          fl u₁ i * fl u₂ j * (F Sa.2 (Sa.1 - Sa.2) * subsetConv fl R' (m - (i + j) - Sa.1)) := by
                      have hpad :
                          (∑ S ∈ Finset.range (m - (i + j) + 1), ∑ a ∈ Finset.range (S + 1),
                            fl u₁ i * fl u₂ j * (F a (S - a) * subsetConv fl R' (m - (i + j) - S))) =
                          ∑ S ∈ Finset.range (m - (i + j) + 1), ∑ a ∈ Finset.range (m - (i + j) + 1),
                            if a ≤ S then fl u₁ i * fl u₂ j * (F a (S - a) * subsetConv fl R' (m - (i + j) - S)) else 0 := by
                        apply Finset.sum_congr rfl; intro S hS
                        have hSm : S ≤ m - (i + j) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hS)
                        rw [← Finset.sum_subset (s₁ := Finset.range (S + 1)) (s₂ := Finset.range (m - (i + j) + 1))
                          (by intro a ha; simp only [Finset.mem_range] at ha ⊢; omega)]
                        · apply Finset.sum_congr rfl; intro a ha
                          simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)]
                        · intro a _ hnot
                          have hgt : ¬ (a ≤ S) := by simp only [Finset.mem_range] at hnot; omega
                          simp [hgt]
                      rw [hpad, ← Finset.sum_product', ← Finset.sum_filter]
                    rw [hR_flat]
                    refine Finset.sum_bij (fun Sa _ => (Sa.2, Sa.1 - Sa.2)) ?_ ?_ ?_ ?_
                    · rintro ⟨S, a⟩ hSa
                      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hSa ⊢; omega
                    · rintro ⟨S₁, a₁⟩ h₁ ⟨S₂, a₂⟩ h₂ heq
                      simp only [Finset.mem_filter] at h₁ h₂
                      have hf := congrArg Prod.fst heq; have hs := congrArg Prod.snd heq; dsimp at hf hs
                      exact Prod.ext (by omega) hf
                    · rintro ⟨a, b⟩ hab
                      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
                      exact ⟨(a + b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩,
                        Prod.ext rfl (by omega)⟩
                    · rintro ⟨S, a⟩ hSa
                      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hSa
                      have hcond : a + (S - a) + i + j ≤ m := by omega
                      have hsub : m - (a + (S - a) + i + j) = m - (i + j) - S := by omega
                      simp only [hcond, hsub, ↓reduceIte]; ring
                  · rintro ⟨a, b⟩ hab hnot
                    simp only [Finset.mem_filter, hab, true_and] at hnot
                    simp [show ¬ (a + b + i + j ≤ m) by omega]
                exact hL_sub
              · simp only [hijm, ↓reduceIte, mul_zero]
                apply Finset.sum_eq_zero; intro a _
                apply Finset.sum_eq_zero; intro b _
                simp [show ¬ (a + b + i + j ≤ m) by omega]
            intro i₁ i₂ j₁ j₂ hi hj; dsimp only
            rw [htab, htab, htab, htab]
            have hconv_ord : Ordered (discConv Gpd (subsetConv fl R')) :=
              ordered_conv hGpd0 (subsetConv_nonneg hfl0 R') hGpd_ord (subsetConv_ordered hfl0 hfl_ord R')
            have hrev_ord : Ordered (fun k => if k ≤ m then discConv Gpd (subsetConv fl R') (m - k) else 0) :=
              ordered_rev_trunc (discConv_nonneg hGpd0 (subsetConv_nonneg hfl0 R')) hconv_ord m
            exact rr2_scale (rr2_add_ordered
              (fun k => by split_ifs; exact discConv_nonneg hGpd0 (subsetConv_nonneg hfl0 R') _; exact le_rfl) hrev_ord)
              (hfl0 u₁) (hfl0 u₂) i₁ i₂ j₁ j₂ hi hj

/-! ## Part 4: Sharp Coup Counterexamples (Non-Laminar Lower Thresholds & Greedy Ambassador) -/

/-- **Combinatorial Sharpness of `laminar_iid_multinomial_cna` (`nonlaminar_lower_threshold_counterexample`)**:
Even for **i.i.d. uniform balls** (`m = 2, n = 4`) and **one-sided lower thresholds only**,
conditioning on the two crossing (non-laminar) group events `B₀ + B₁ ≥ 1` and `B₁ + B₂ ≥ 1`
produces strictly positive correlation:
`Z = 9`, `∑ μ B₀ = 4`, `∑ μ B₂ = 4`, `∑ μ (B₀ * B₂) = 2`, so `9 * 2 = 18 > 16 = 4 * 4`
(`Cov(B₀, B₂) = +2/81 > 0`). -/
theorem nonlaminar_lower_threshold_counterexample :
    let μ : (Fin 2 → Fin 4) → ℝ := fun a =>
      if 1 ≤ occupancy a 0 + occupancy a 1 ∧ 1 ≤ occupancy a 1 + occupancy a 2 then 1 else 0
    ¬ negCov μ (fun a => (occupancy a 0 : ℝ)) (fun a => (occupancy a 2 : ℝ)) := by
  intro μ hnc
  unfold negCov at hnc
  let e : (Fin 2 → Fin 4) ≃ Fin 4 × Fin 4 :=
    { toFun := fun a => (a 0, a 1)
      invFun := fun xy r => if r = 0 then xy.1 else xy.2
      left_inv := fun a => by funext r; fin_cases r <;> simp
      right_inv := fun ⟨x, y⟩ => by simp }
  have hocc (x y j : Fin 4) :
      occupancy (e.symm (x, y)) j = (if x = j then 1 else 0) + (if y = j then 1 else 0) := by
    unfold occupancy; rw [Finset.card_filter, Fin.sum_univ_two]; simp [e]
  rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm,
      ← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm] at hnc
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four, μ, hocc] at hnc
  norm_num at hnc

/-- **Greedy Ambassador Breaks Negative Association (`greedy_ambassador_counterexample`)**:
On the 3-urn Coup configuration `h = (2, 2, 4)` with `m = 5` copies and prior `D_deck ≥ 3`
(where Player 0 has 2 cards, Player 1 has 2 cards, Deck has 4 cards), after Player 0 performs
a **greedy Ambassador** exchange (drawing `r = 2` cards from the 4-card deck and keeping
`min(2, D₀ + Y)` copies), `Cov(D₀, D_deck) = +1/98 > 0`!
Exact unnormalized counts (scaled by `C(4, 2) = 6`):
- Prior `(d0, d1, d2)` with `d2 ≥ 3`:
  `(0, 2, 3)` (wt 4), `(1, 1, 3)` (wt 16), `(2, 0, 3)` (wt 4), `(0, 1, 4)` (wt 2), `(1, 0, 4)` (wt 2).
- After greedy Ambassador (`r = 2`, keeping `min(2, d0 + y)`):
  `(1, 2, 2)` (wt 12), `(2, 2, 1)` (wt 12), `(2, 1, 2)` (wt 96), `(2, 0, 3)` (wt 24),
  `(2, 1, 2)` (+12 -> 108), `(2, 0, 3)` (+12 -> 36).
  Total mass `Z = 168`, `∑ μ d0 = 324`, `∑ μ d2 = 348`, `∑ μ d0 d2 = 672`,
  `168 * 672 = 112896 > 112752 = 324 * 348` (`Cov = 144 / 168^2 = +1/98 > 0`). -/
theorem greedy_ambassador_counterexample :
    let h : Fin 3 → ℕ := ![2, 2, 4]
    let prior (x : Counts 3) : ℝ :=
      if 3 ≤ x 2 then (Nat.choose (h 0) (x 0) : ℝ) * (Nat.choose (h 1) (x 1) : ℝ) * (Nat.choose (h 2) (x 2) : ℝ) else 0
    -- Transition weight from prior `x` to post-greedy-Ambassador `z` (scaled by `C(4, 2) = 6`):
    let post (z : Counts 3) : ℝ :=
      ∑ x ∈ validCounts 5 3, prior x *
        ∑ y ∈ Finset.range 3,
          if min 2 (x 0 + y) = z 0 ∧ x 1 = z 1 ∧ x 0 + x 2 - min 2 (x 0 + y) = z 2 then
            (Nat.choose (x 2) y : ℝ) * (Nat.choose (4 - x 2) (2 - y) : ℝ)
          else 0
    ¬ negCovCounts 5 post (fun z => (z 0 : ℝ)) (fun z => (z 2 : ℝ)) := by
  intro h prior post hnc
  unfold negCovCounts at hnc
  -- The 5 nonzero prior vectors (`d0 ≤ 2, d1 ≤ 2, 3 ≤ d2, d0 + d1 + d2 = 5`):
  let x1 : Counts 3 := ![0, 2, 3]
  let x2 : Counts 3 := ![1, 1, 3]
  let x3 : Counts 3 := ![2, 0, 3]
  let x4 : Counts 3 := ![0, 1, 4]
  let x5 : Counts 3 := ![1, 0, 4]
  let S_prior : Finset (Counts 3) := {x1, x2, x3, x4, x5}
  have hprior_supp : ∀ x ∈ validCounts 5 3, x ∉ S_prior → prior x = 0 := by
    intro x hx hnot
    have hsum := mem_validCounts.mp hx
    rw [Fin.sum_univ_three] at hsum
    dsimp only [prior, h]
    by_cases h3 : 3 ≤ x 2
    · by_cases h2 : x 2 ≤ 4
      · by_cases h0 : x 0 ≤ 2
        · by_cases h1 : x 1 ≤ 2
          · exfalso; apply hnot
            have hfin (a b c : ℕ) (h0' : x 0 = a) (h1' : x 1 = b) (h2' : x 2 = c) :
                x = ![a, b, c] := by funext j; fin_cases j <;> simp [h0', h1', h2']
            have hcases : (x 0 = 0 ∧ x 1 = 2 ∧ x 2 = 3) ∨ (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 3) ∨
                (x 0 = 2 ∧ x 1 = 0 ∧ x 2 = 3) ∨ (x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 4) ∨
                (x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 4) := by omega
            rcases hcases with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;>
              simp [S_prior, x1, x2, x3, x4, x5, hfin _ _ _ e0 e1 e2]
          · simp [h3, Nat.choose_eq_zero_of_lt (by omega : 2 < x 1)]
        · simp [h3, Nat.choose_eq_zero_of_lt (by omega : 2 < x 0)]
      · simp [h3, Nat.choose_eq_zero_of_lt (by omega : 4 < x 2)]
    · simp [h3]
  have hS_sub : S_prior ⊆ validCounts 5 3 := by
    intro x hx
    simp only [S_prior, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      rw [mem_validCounts, Fin.sum_univ_three] <;> norm_num [x1, x2, x3, x4, x5]
  have hpost_eq (z : Counts 3) :
      post z =
      (if z = ![1, 2, 2] then 12 else 0) + (if z = ![2, 2, 1] then 12 else 0) +
      (if z = ![2, 1, 2] then 108 else 0) + (if z = ![2, 0, 3] then 36 else 0) := by
    dsimp only [post]
    rw [← Finset.sum_subset hS_sub (fun x hx hnot => by rw [hprior_supp x hx hnot, zero_mul])]
    have hd12 : x1 ≠ x2 := by intro hc; have := congrFun hc 0; simp [x1, x2] at this
    have hd13 : x1 ≠ x3 := by intro hc; have := congrFun hc 0; simp [x1, x3] at this
    have hd14 : x1 ≠ x4 := by intro hc; have := congrFun hc 2; simp [x1, x4] at this
    have hd15 : x1 ≠ x5 := by intro hc; have := congrFun hc 0; simp [x1, x5] at this
    have hd23 : x2 ≠ x3 := by intro hc; have := congrFun hc 0; simp [x2, x3] at this
    have hd24 : x2 ≠ x4 := by intro hc; have := congrFun hc 0; simp [x2, x4] at this
    have hd25 : x2 ≠ x5 := by intro hc; have := congrFun hc 1; simp [x2, x5] at this
    have hd34 : x3 ≠ x4 := by intro hc; have := congrFun hc 0; simp [x3, x4] at this
    have hd35 : x3 ≠ x5 := by intro hc; have := congrFun hc 0; simp [x3, x5] at this
    have hd45 : x4 ≠ x5 := by intro hc; have := congrFun hc 0; simp [x4, x5] at this
    simp only [S_prior, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      hd12, hd13, hd14, hd15, hd23, hd24, hd25, hd34, hd35, hd45, or_self, not_false_eq_true]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, prior, h, x1, x2, x3, x4, x5]
    have hvec (a b c : ℕ) : (a = z 0 ∧ b = z 1 ∧ c = z 2) ↔ z = ![a, b, c] := by
      constructor
      · rintro ⟨e0, e1, e2⟩; funext j; fin_cases j <;> simp [e0, e1, e2]
      · intro hz; rw [hz]; simp
    norm_num [Nat.choose]
    simp only [hvec]
    by_cases h1 : z = ![1, 2, 2] <;> by_cases h2 : z = ![2, 2, 1] <;>
      by_cases h3 : z = ![2, 1, 2] <;> by_cases h4 : z = ![2, 0, 3] <;>
      simp [h1, h2, h3, h4] <;> norm_num
  -- Now sum over the 4 explicit post vectors!
  let z1 : Counts 3 := ![1, 2, 2]
  let z2 : Counts 3 := ![2, 2, 1]
  let z3 : Counts 3 := ![2, 1, 2]
  let z4 : Counts 3 := ![2, 0, 3]
  let S_post : Finset (Counts 3) := {z1, z2, z3, z4}
  have hSpost_sub : S_post ⊆ validCounts 5 3 := by
    intro z hz; simp only [S_post, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;>
      rw [mem_validCounts, Fin.sum_univ_three] <;> norm_num [z1, z2, z3, z4]
  have hsum_post (F : Counts 3 → ℝ) :
      (∑ z ∈ validCounts 5 3, post z * F z) =
      12 * F z1 + 12 * F z2 + 108 * F z3 + 36 * F z4 := by
    rw [← Finset.sum_subset hSpost_sub]
    · have hz12 : z1 ≠ z2 := by intro hc; have := congrFun hc 0; simp [z1, z2] at this
      have hz13 : z1 ≠ z3 := by intro hc; have := congrFun hc 0; simp [z1, z3] at this
      have hz14 : z1 ≠ z4 := by intro hc; have := congrFun hc 0; simp [z1, z4] at this
      have hz23 : z2 ≠ z3 := by intro hc; have := congrFun hc 1; simp [z2, z3] at this
      have hz24 : z2 ≠ z4 := by intro hc; have := congrFun hc 1; simp [z2, z4] at this
      have hz34 : z3 ≠ z4 := by intro hc; have := congrFun hc 1; simp [z3, z4] at this
      simp only [S_post, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        hz12, hz13, hz14, hz23, hz24, hz34, or_self, not_false_eq_true, hpost_eq]
      simp only [z1, z2, z3, z4, hz12, hz13, hz14, hz23, hz24, hz34, hz12.symm, hz13.symm, hz14.symm,
        hz23.symm, hz24.symm, hz34.symm, ↓reduceIte]
      ring
    · intro z _ hnot
      simp only [S_post, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [hpost_eq z]; simp [z1, z2, z3, z4, hnot]
  have hZ := hsum_post (fun _ => (1 : ℝ))
  have hS0 := hsum_post (fun z => (z 0 : ℝ))
  have hS2 := hsum_post (fun z => (z 2 : ℝ))
  have hS02 := hsum_post (fun z => (z 0 : ℝ) * (z 2 : ℝ))
  simp only [mul_one, z1, z2, z3, z4] at hZ hS0 hS2 hS02
  norm_num at hZ hS0 hS2 hS02
  rw [hZ, hS0, hS2, hS02] at hnc
  linarith

end

end IntervalUrns.CoupConjectures
