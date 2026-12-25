import research.SequentialTruncation.ProblemStatement
import research.SequentialTruncation.ConeProperty
import research.SequentialTruncation.SignChanges

/-! The cone property for a positive real stable polynomial, and for one block with an
arbitrary cap. -/

namespace Trunc.Cone

open scoped BigOperators
open IntervalUrns.MobiusRayleighContraction
open IntervalUrns.StronglyRayleighGoldmanAllK
open IntervalUrns.StronglyRayleighGoldmanTwoBlocks

variable {n : ℕ}

/-- Coefficients read as a function on words. -/
def toB (c : Finset (Fin n) → ℝ) (ω : Fin n → Bool) : ℝ := c (suppEquiv n ω)

lemma srEvalC_toB (c : Finset (Fin n) → ℝ) (z : Fin n → ℂ) :
    srEvalC (toB c) z = ev Finset.univ (fun S => (c S : ℂ)) z := by
  unfold srEvalC ev
  rw [Finset.powerset_univ, ← (suppEquiv n).sum_comp]
  refine Finset.sum_congr rfl fun ω _ => ?_
  congr 1
  simp only [suppEquiv, Equiv.coe_fn_mk, Finset.prod_filter]

lemma srEvalR_toB (c : Finset (Fin n) → ℝ) (z : Fin n → ℝ) :
    srEvalR (toB c) z = ev Finset.univ c z := by
  unfold srEvalR ev
  rw [Finset.powerset_univ, ← (suppEquiv n).sum_comp]
  refine Finset.sum_congr rfl fun ω _ => ?_
  congr 1
  simp only [suppEquiv, Equiv.coe_fn_mk, Finset.prod_filter]

lemma ev_ofReal {ι : Type*} [DecidableEq ι] (N : Finset ι) (c : Finset ι → ℝ) (y : ι → ℝ) :
    ev N (fun S => (c S : ℂ)) (fun i => (y i : ℂ)) = ((ev N c y : ℝ) : ℂ) := by
  unfold ev; push_cast; rfl

lemma ev_restrict {K : Type*} [CommSemiring K] {ι : Type*} [DecidableEq ι] (N W : Finset ι)
    (b : Finset ι → K) (y : ι → K) :
    ev N (fun S => if Disjoint S W then b S else 0) y = ev (N \ W) b y := by
  unfold ev
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]

/-- Real stable, in terms of coefficients. -/
def StC (c : Finset (Fin n) → ℝ) : Prop := IsRealStableMA (toB c)

/-- A partial derivative of a stable polynomial has no zero in the upper half-plane. -/
lemma stable_deriv {c : Finset (Fin n) → ℝ} (hc : StC c) (v : Fin n)
    (hne : ∃ z : Fin n → ℂ, ev (Finset.univ.erase v) (fun S => (c (insert v S) : ℂ)) z ≠ 0)
    (z : Fin n → ℂ) (hz : ∀ i, 0 < (z i).im) :
    ev (Finset.univ.erase v) (fun S => (c (insert v S) : ℂ)) z ≠ 0 := by
  let c' : Finset (Fin n) → ℝ := fun S => if v ∈ S then c (S.erase v) else -c (insert v S)
  let A : (Fin n → ℂ) → ℂ := ev (Finset.univ.erase v) (fun S => (c S : ℂ))
  let B : (Fin n → ℂ) → ℂ := ev (Finset.univ.erase v) (fun S => (c (insert v S) : ℂ))
  have hupd : ∀ (g : Finset (Fin n) → ℂ) (z : Fin n → ℂ) w,
      ev (Finset.univ.erase v) g (Function.update z v w) = ev (Finset.univ.erase v) g z :=
    fun g z w => ev_congr (fun _ _ => rfl) fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  have hvS : ∀ S ⊆ Finset.univ.erase v, v ∉ S := fun S hS h => Finset.notMem_erase v _ (hS h)
  have hc' : ∀ z, srEvalC (toB c') z = z v * A z - B z := by
    intro z
    rw [srEvalC_toB, ev_insert (Finset.mem_univ v)]
    have h1 : ev (Finset.univ.erase v) (fun S => (c' S : ℂ)) z = -B z := by
      dsimp only [B]
      unfold ev
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S hS => ?_
      dsimp only [c']
      rw [ite_eq_right (hvS S (Finset.mem_powerset.mp hS))]
      push_cast; ring
    have h2 : ev (Finset.univ.erase v) (fun S => (c' (insert v S) : ℂ)) z = A z :=
      ev_congr (fun S hS => by
        dsimp only [c']
        rw [ite_eq_left (Finset.mem_insert_self v S), Finset.erase_insert (hvS S hS)]) fun _ _ => rfl
    rw [h1, h2]; ring
  have hstab : IsRealStableMA (toB c') := by
    intro z hz
    rw [hc']
    have hzv : z v ≠ 0 := fun h => by have := hz v; rw [h] at this; simp at this
    have h1 := hc (Function.update z v (-(z v)⁻¹)) (fun i => by
      by_cases hi : i = v
      · subst hi
        rw [Function.update_self, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
        exact div_pos (hz i) (Complex.normSq_pos.mpr hzv)
      · rw [Function.update_of_ne hi]; exact hz i)
    rw [srEvalC_toB, ev_insert (Finset.mem_univ v), hupd, hupd, Function.update_self] at h1
    change A z + -(z v)⁻¹ * B z ≠ 0 at h1
    intro h0
    refine h1 ?_
    field_simp
    linear_combination h0
  have hval : ∀ z, srEvalC (spec1MA (toB c') v 0) z = -B z := by
    intro z
    rw [srEvalC_spec1MA, hc', Function.update_self]
    dsimp only [B]
    rw [hupd]; push_cast; ring
  obtain ⟨z₀, hz₀⟩ := hne
  have := ma_spec1_stable hstab v 0 ⟨z₀, by rw [hval]; exact neg_ne_zero.mpr hz₀⟩ z hz
  rw [hval] at this
  exact neg_ne_zero.mp this

/-- The coefficients of a partial derivative, on all subsets. -/
def cW (a : Finset (Fin n) → ℝ) (W S : Finset (Fin n)) : ℝ := if Disjoint S W then a (W ∪ S) else 0

lemma ev_cW (a : Finset (Fin n) → ℝ) (W : Finset (Fin n)) (y : Fin n → ℝ) :
    ev Finset.univ (cW a W) y = pd Finset.univ a W y := ev_restrict _ _ _ _

lemma ev_cW_C (a : Finset (Fin n) → ℝ) (W : Finset (Fin n)) (z : Fin n → ℂ) :
    ev Finset.univ (fun S => (cW a W S : ℂ)) z = pd Finset.univ (fun S => (a S : ℂ)) W z := by
  unfold pd
  rw [← ev_restrict]
  exact ev_congr (fun S _ => by unfold cW; split_ifs <;> simp) fun _ _ => rfl

lemma stable_cW {a : Finset (Fin n) → ℝ} (ha : ∀ S, 0 < a S) (hs : StC a) (W : Finset (Fin n)) :
    StC (cW a W) := by
  induction W using Finset.induction with
  | empty =>
    have : cW a ∅ = a := by funext S; simp [cW]
    rwa [this]
  | @insert v W hv ih =>
    have key : ∀ z : Fin n → ℂ, ev (Finset.univ.erase v) (fun S => (cW a W (insert v S) : ℂ)) z =
        pd Finset.univ (fun S => (a S : ℂ)) (insert v W) z := by
      intro z
      unfold pd
      have h1 : Finset.univ \ insert v W = (Finset.univ.erase v) \ W := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_univ]; tauto
      rw [h1, ← ev_restrict]
      refine ev_congr (fun S _ => ?_) fun _ _ => rfl
      unfold cW
      have h2 : Disjoint (insert v S) W ↔ Disjoint S W := by
        rw [Finset.disjoint_insert_left]; exact and_iff_right hv
      have h3 : W ∪ insert v S = insert v W ∪ S := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      simp only [h2, h3]
      split_ifs <;> simp
    intro z hz
    rw [srEvalC_toB, ev_cW_C, ← key]
    refine stable_deriv ih v ⟨fun _ => ((1 : ℝ) : ℂ), ?_⟩ z hz
    rw [key, ← ev_cW_C, ev_ofReal, ev_cW, Complex.ofReal_ne_zero]
    exact (pd_pos (Finset.subset_univ _) (fun S _ => ha S) fun _ _ => zero_le_one).ne'

/-- The Rayleigh inequality at every real point, for a positive stable polynomial. -/
lemma rayleigh_real {a : Finset (Fin n) → ℝ} (ha : ∀ S, 0 < a S) (hs : StC a) {W : Finset (Fin n)}
    {u v : Fin n} (huv : u ≠ v) (hu : u ∉ W) (hv : v ∉ W) (y : Fin n → ℝ) :
    pd Finset.univ a W y * pd Finset.univ a (insert u (insert v W)) y ≤
      pd Finset.univ a (insert u W) y * pd Finset.univ a (insert v W) y := by
  have hcnn : ∀ S, 0 ≤ cW a W S := fun S => by unfold cW; split_ifs; exacts [(ha _).le, le_rfl]
  have hSR := isStronglyRayleigh_of_uhp (μ := toB (cW a W)) (fun ω => hcnn _)
    ⟨(suppEquiv n).symm ∅, by
      unfold toB cW; rw [Equiv.apply_symm_apply, ite_eq_left (Finset.disjoint_empty_left _)]; exact ha _⟩
    (stable_cW ha hs W)
  have hray := srRayleigh_all_real hSR huv y
  have hdec := srEvalR_decomp2 (toB (cW a W)) huv y
  simp only [srEvalR_toB, ev_cW] at hdec
  have huW' : u ∉ insert v W := by simp [huv, hu]
  set P := pd Finset.univ a
  have hexp : ∀ s t : ℝ, P W (Function.update (Function.update y u (y u + s)) v (y v + t)) =
      P W y + s * P (insert u W) y + t * (P (insert v W) y + s * P (insert u (insert v W)) y) := by
    intro s t
    have h1 : Function.update (Function.update y u (y u + s)) v (y v + t) =
        Function.update (Function.update y u (y u + s)) v (Function.update y u (y u + s) v + t) := by
      rw [Function.update_of_ne huv.symm]
    rw [h1]
    dsimp only [P]
    rw [pd_update (Finset.mem_univ v) hv, pd_update (Finset.mem_univ u) hu,
      pd_update (Finset.mem_univ u) huW']
  have e := fun s t => (hexp s t).symm.trans (hdec (y u + s) (y v + t))
  have e00 := e 0 0
  have e10 := e 1 0
  have e01 := e 0 1
  have e11 := e 1 1
  set A := ∑ ω : Fin n → Bool, if ω u = false ∧ ω v = false then
    toB (cW a W) ω * ∏ k ∈ (Finset.univ.erase u).erase v, if ω k then y k else 1 else 0
  set B := ∑ ω : Fin n → Bool, if ω u = true ∧ ω v = false then
    toB (cW a W) ω * ∏ k ∈ (Finset.univ.erase u).erase v, if ω k then y k else 1 else 0
  set C := ∑ ω : Fin n → Bool, if ω u = false ∧ ω v = true then
    toB (cW a W) ω * ∏ k ∈ (Finset.univ.erase u).erase v, if ω k then y k else 1 else 0
  set D := ∑ ω : Fin n → Bool, if ω u = true ∧ ω v = true then
    toB (cW a W) ω * ∏ k ∈ (Finset.univ.erase u).erase v, if ω k then y k else 1 else 0
  have f4 : P (insert u (insert v W)) y = D := by linear_combination e11 - e10 - e01 + e00
  have f2 : P (insert u W) y = B + y v * D := by linear_combination e10 - e00
  have f3 : P (insert v W) y = C + y u * D := by linear_combination e01 - e00
  have f1 : P W y = A + y u * B + y v * C + y u * y v * D := by linear_combination e00
  rw [f1, f2, f3, f4]
  nlinarith [hray]

/-- **The cone property of a positive real stable polynomial.** -/
theorem good_stable {a : Finset (Fin n) → ℝ} (ha : ∀ S, 0 < a S) (hs : StC a) :
    Good Finset.univ a := by
  refine good_of_step fun W hW v hv hvW y h0 hnn => ?_
  refine lt_of_le_of_ne (hnn _ (Finset.subset_insert _ _) (Finset.subset_univ _)) fun hzero => ?_
  -- the derivative stays zero when coordinates are increased
  have key : ∀ (D : Finset (Fin n)) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) → (∀ i ∉ D, w i = 0) →
      pd Finset.univ a (insert v W) (fun i => y i + w i) = 0 := by
    intro D
    induction D using Finset.induction with
    | empty =>
      intro w _ hw
      rw [show (fun i => y i + w i) = y from funext fun i => by rw [hw i (by simp), add_zero]]
      exact hzero.symm
    | @insert u D huD ih =>
      intro w hw hwD
      let w' := Function.update w u 0
      have hw' : ∀ i, 0 ≤ w' i := fun i => by
        by_cases hi : i = u
        · subst hi; simp [w']
        · simpa [w', hi] using hw i
      have h1 := ih w' hw' fun i hi => by
        by_cases hiu : i = u
        · subst hiu; simp [w']
        · simpa [w', hiu] using hwD i (by simp [hiu, hi])
      have h2 : (fun i => y i + w i) =
          Function.update (fun i => y i + w' i) u ((fun i => y i + w' i) u + w u) := by
        funext i
        by_cases hi : i = u
        · subst hi; simp [w']
        · simp [w', hi]
      by_cases huv : u ∈ insert v W
      · rw [h2, ← h1]
        exact ev_congr (fun _ _ => rfl) fun i hi => Function.update_of_ne
          (by rintro rfl; exact (Finset.mem_sdiff.mp hi).2 huv) _ _
      · obtain ⟨huv', huW⟩ := not_or.mp (fun h => huv (Finset.mem_insert.mpr h))
        have h3 := rayleigh_real ha hs huv' huW hvW (fun i => y i + w' i)
        rw [h1, mul_zero] at h3
        have h4 : 0 < pd Finset.univ a W (fun i => y i + w' i) := h0.trans_le (pd_mono hW hw' hnn)
        have h5 := pd_mono (Finset.subset_univ (insert u (insert v W))) hw' fun S hS hS' =>
          hnn S (((Finset.subset_insert v W).trans (Finset.subset_insert u _)).trans hS) hS'
        have h6 := hnn (insert u (insert v W)) ((Finset.subset_insert v W).trans (Finset.subset_insert u _))
          (Finset.subset_univ _)
        have h7 : pd Finset.univ a (insert u (insert v W)) (fun i => y i + w' i) = 0 :=
          le_antisymm (by by_contra h; push Not at h; exact absurd (mul_pos h4 h) (not_lt.mpr h3))
            (h6.trans h5)
        rw [h2, pd_update (Finset.mem_univ u) huv, h1, h7, mul_zero, add_zero]
  have h1 := key Finset.univ (fun i => |y i|) (fun i => abs_nonneg _) fun i hi => absurd (Finset.mem_univ i) hi
  exact (pd_pos (Finset.subset_univ _) (fun S _ => ha S)
    fun i _ => by linarith [neg_abs_le (y i)]).ne' h1

/-- Real specialisation outside a set keeps the absence of zeros. -/
lemma no_zero_spec {c : Finset (Fin n) → ℝ} (hc : StC c) (y : Fin n → ℝ) (Z : Finset (Fin n))
    (hne : ∃ z : Fin n → ℂ, ev Finset.univ (fun S => (c S : ℂ)) (fun i => if i ∈ Z then (y i : ℂ) else z i) ≠ 0)
    (z : Fin n → ℂ) (hz : ∀ i, 0 < (z i).im) :
    ev Finset.univ (fun S => (c S : ℂ)) (fun i => if i ∈ Z then (y i : ℂ) else z i) ≠ 0 := by
  have key : ∀ Z' ⊆ Z, ∃ ν : (Fin n → Bool) → ℝ, IsRealStableMA ν ∧
      ∀ z, srEvalC ν z = srEvalC (toB c) (fun i => if i ∈ Z' then (y i : ℂ) else z i) := by
    intro Z'
    induction Z' using Finset.induction with
    | empty => intro _; exact ⟨toB c, hc, fun z => by simp⟩
    | @insert a Z' ha ih =>
      intro hsub
      obtain ⟨ν, h1, h2⟩ := ih ((Finset.subset_insert _ _).trans hsub)
      have h3 : ∀ z, srEvalC (spec1MA ν a (y a)) z =
          srEvalC (toB c) (fun i => if i ∈ insert a Z' then (y i : ℂ) else z i) := by
        intro z
        rw [srEvalC_spec1MA, h2]
        congr 1; funext i
        by_cases hi : i = a
        · subst hi; simp [ha]
        · simp [hi]
      refine ⟨_, ma_spec1_stable h1 a (y a) ?_, h3⟩
      obtain ⟨z₀, hz₀⟩ := hne
      refine ⟨fun i => if i ∈ Z then (y i : ℂ) else z₀ i, ?_⟩
      rw [h3, srEvalC_toB]
      convert hz₀ using 2
      funext i
      by_cases hi : i ∈ insert a Z'
      · simp [hi, hsub hi]
      · simp [hi]
  obtain ⟨ν, h1, h2⟩ := key Z subset_rfl
  have := h1 z hz
  rwa [h2, srEvalC_toB] at this

open Polynomial in
lemma splits_of_no_uhp {q : ℝ[X]} (h : ∀ z : ℂ, 0 < z.im → aeval z q ≠ 0) : q.Splits := by
  refine Splits.of_splits_map (algebraMap ℝ ℂ) (IsAlgClosed.splits _) fun z hz => ?_
  have hz0 : aeval z q = 0 := by
    have := (mem_roots'.mp hz).2
    rwa [IsRoot, eval_map_algebraMap] at this
  have him : z.im = 0 := by
    rcases lt_trichotomy z.im 0 with h1 | h1 | h1
    · refine absurd ?_ (h (starRingEnd ℂ z) (by simpa using h1))
      rw [aeval_conj, hz0, map_zero]
    · exact h1
    · exact absurd hz0 (h z h1)
  exact ⟨z.re, Complex.ext (by simp) (by simp [him])⟩

/-- Coefficients after adding "at most `τ` sites of `T`" and forgetting `T`. -/
def capT {ι : Type*} [DecidableEq ι] (T : Finset ι) (τ : ℕ) (a : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ Q ∈ T.powerset, if Q.card ≤ τ then a (S ∪ Q) else 0

lemma capT_pos {ι : Type*} [DecidableEq ι] {N T : Finset ι} (hT : T ⊆ N) (τ : ℕ) {a : Finset ι → ℝ}
    (ha : ∀ S ⊆ N, 0 < a S) : ∀ S ⊆ N \ T, 0 < capT T τ a S := by
  intro S hS
  have hsub : ∀ Q ∈ T.powerset, S ∪ Q ⊆ N := fun Q hQ =>
    Finset.union_subset (hS.trans Finset.sdiff_subset) ((Finset.mem_powerset.mp hQ).trans hT)
  refine Finset.sum_pos' (fun Q hQ => ?_) ⟨∅, Finset.empty_mem_powerset _, ?_⟩
  · split_ifs; exacts [(ha _ (hsub Q hQ)).le, le_rfl]
  · rw [ite_eq_left (by simp)]; exact ha _ (hsub ∅ (Finset.empty_mem_powerset _))

/-- Splitting off the variables of `T`. -/
lemma pd_split_block {K : Type*} [CommSemiring K] {ι : Type*} [DecidableEq ι] {N T S : Finset ι}
    (hT : T ⊆ N) (hS : S ⊆ N \ T) (a : Finset ι → K) (y : ι → K) :
    pd N a S y = ∑ Q ∈ T.powerset, (∏ i ∈ Q, y i) * ev ((N \ T) \ S) (fun A => a (S ∪ (A ∪ Q))) y := by
  have hST : Disjoint S T := Finset.disjoint_of_subset_left hS Finset.sdiff_disjoint
  have hset : N \ S = (N \ T) \ S ∪ T := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩; by_cases h : x ∈ T; exacts [Or.inr h, Or.inl ⟨⟨h1, h⟩, h2⟩]
    · rintro (h | h); exacts [⟨h.1.1, h.2⟩, ⟨hT h, Finset.disjoint_right.mp hST h⟩]
  have hd : Disjoint ((N \ T) \ S) T :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset Finset.sdiff_disjoint
  unfold pd
  rw [hset, ev_split hd]

lemma pd_capT {ι : Type*} [DecidableEq ι] {N T S : Finset ι} (τ : ℕ) (a : Finset ι → ℝ) (y : ι → ℝ) :
    pd (N \ T) (capT T τ a) S y =
      ∑ Q ∈ T.powerset, if Q.card ≤ τ then ev ((N \ T) \ S) (fun A => a (S ∪ (A ∪ Q))) y else 0 := by
  unfold pd ev capT
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q _ => ?_
  split_ifs
  · exact Finset.sum_congr rfl fun A _ => by rw [Finset.union_assoc]
  · simp

open Polynomial in
/-- **One block with an arbitrary cap has the cone property.** -/
theorem good_cap {a : Finset (Fin n) → ℝ} (ha : ∀ S, 0 < a S) (hs : StC a) (T : Finset (Fin n)) (τ : ℕ) :
    Good (Finset.univ \ T) (capT T τ a) := by
  classical
  have hg := good_stable ha hs
  have hTu : T ⊆ Finset.univ := Finset.subset_univ T
  refine good_of_step fun W hW v hv hvW y h0 hnn => ?_
  have hvT : v ∉ T := (Finset.mem_sdiff.mp hv).2
  have hWT : Disjoint W T := Finset.disjoint_of_subset_left hW Finset.sdiff_disjoint
  -- the value `t` on the block
  let j : ℝ → (Fin n → ℝ) → Fin n → ℝ := fun t z i => if i ∈ T then t else z i
  let e : (Fin n → ℝ) → Finset (Fin n) → ℝ := fun z Q =>
    ev ((Finset.univ \ T) \ W) (fun A => a (W ∪ (A ∪ Q))) z
  let q : (Fin n → ℝ) → ℝ[X] := fun z => ∑ Q ∈ T.powerset, C (e z Q) * X ^ Q.card
  have hcoeff : ∀ z i, (q z).coeff i = ∑ Q ∈ T.powerset, if Q.card = i then e z Q else 0 := by
    intro z i
    dsimp only [q]
    rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [coeff_C_mul, coeff_X_pow]
    by_cases h : Q.card = i
    · simp [h]
    · simp [h, Ne.symm h]
  have hG : ∀ z l, Signs.G (q z) l = pd (Finset.univ \ T) (capT T l a) W z := by
    intro z l
    rw [pd_capT]
    unfold Signs.G
    simp_rw [hcoeff]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
    rfl
  have heval : ∀ z t, (q z).eval t = pd Finset.univ a W (j t z) := by
    intro z t
    rw [pd_split_block hTu hW]
    dsimp only [q]
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, Finset.prod_congr rfl fun i hi =>
      ite_eq_left (Finset.mem_powerset.mp hQ hi), Finset.prod_const, mul_comm]
    congr 1
    exact ev_congr (fun _ _ => rfl) fun i hi =>
      (ite_eq_right (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2).symm
  have hsplits : ∀ z, (q z).eval 1 ≠ 0 → (q z).Splits := by
    intro z hz1
    refine splits_of_no_uhp fun t ht => ?_
    have h1 : aeval t (q z) = ev Finset.univ (fun S => (cW a W S : ℂ))
        (fun i => if i ∈ Finset.univ \ T then (z i : ℂ) else t) := by
      rw [ev_cW_C, pd_split_block hTu hW]
      dsimp only [q]
      rw [map_sum]
      refine Finset.sum_congr rfl fun Q hQ => ?_
      rw [map_mul, map_pow, aeval_X, aeval_C, Finset.prod_congr rfl fun i hi =>
        ite_eq_right (show ¬ i ∈ Finset.univ \ T from fun h =>
          (Finset.mem_sdiff.mp h).2 (Finset.mem_powerset.mp hQ hi)), Finset.prod_const, mul_comm]
      congr 1
      dsimp only [e]
      rw [Complex.coe_algebraMap, ← ev_ofReal]
      exact ev_congr (fun _ _ => rfl) fun i hi => (ite_eq_left (Finset.mem_sdiff.mp hi).1).symm
    rw [h1]
    refine no_zero_spec (stable_cW ha hs W) z _ ⟨fun _ => ((1 : ℝ) : ℂ), ?_⟩ (fun _ => t) fun _ => ht
    have h2 : (fun i => if i ∈ Finset.univ \ T then (z i : ℂ) else ((1 : ℝ) : ℂ)) =
        fun i => ((j 1 z i : ℝ) : ℂ) := by
      funext i; dsimp only [j]
      by_cases hi : i ∈ T <;> simp [hi]
    rw [h2, ev_ofReal, ev_cW, ← heval, Complex.ofReal_ne_zero]
    exact hz1
  have hjc : ∀ γ : ℝ → Fin n → ℝ, (∀ i, Continuous fun t => γ t i) →
      ∀ i, Continuous fun t => j 1 (γ t) i := by
    intro γ hγ i
    dsimp only [j]; split_ifs; exacts [continuous_const, hγ i]
  -- beyond the size of the block nothing changes
  have hlarge : ∀ z l, T.card ≤ l → Signs.G (q z) l = (q z).eval 1 := by
    intro z l hl
    refine Signs.G_large (le_trans ?_ hl)
    refine natDegree_sum_le_of_forall_le _ _ fun Q hQ => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (Finset.card_le_card (Finset.mem_powerset.mp hQ))
  -- consequences of the first half of the control region
  have hpos_ray : ∀ z, (∀ S, W ⊆ S → 0 < pd Finset.univ a S (j 1 z)) → ∀ t, 1 ≤ t → 0 < (q z).eval t := by
    intro z hz t ht
    rw [heval]
    have h1 := pd_mono (Finset.subset_univ W) (a := a) (y := j 1 z) (w := fun i => if i ∈ T then t - 1 else 0)
      (fun i => by split_ifs <;> linarith) fun S hS _ => (hz S hS).le
    have h2 : (fun i => j 1 z i + if i ∈ T then t - 1 else 0) = j t z := by
      funext i; dsimp only [j]; split_ifs <;> ring
    rw [h2] at h1
    exact (hz W subset_rfl).trans_le h1
  have hnn_ray : ∀ z, (∀ S, W ⊆ S → 0 ≤ pd Finset.univ a S (j 1 z)) → ∀ t, 1 ≤ t → 0 ≤ (q z).eval t := by
    intro z hz t ht
    rw [heval]
    have h1 := pd_mono (Finset.subset_univ W) (a := a) (y := j 1 z) (w := fun i => if i ∈ T then t - 1 else 0)
      (fun i => by split_ifs <;> linarith) fun S hS _ => hz S hS
    have h2 : (fun i => j 1 z i + if i ∈ T then t - 1 else 0) = j t z := by
      funext i; dsimp only [j]; split_ifs <;> ring
    rw [h2] at h1
    exact (hz W subset_rfl).trans h1
  refine step_of_control hW hv hvW
    (U := fun z => (∀ S, W ⊆ S → 0 < pd Finset.univ a S (j 1 z)) ∧
      ∀ l, τ ≤ l → 0 < pd (Finset.univ \ T) (capT T l a) W z) h0 hnn ?_ ?_ ?_
  · -- far out everything is positive
    have hfar : ∀ i, 0 ≤ y i + ∑ i, |y i| := fun i => by
      have := Finset.single_le_sum (f := fun i => |y i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      linarith [neg_abs_le (y i)]
    refine ⟨∑ i, |y i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun S _ =>
      pd_pos (Finset.subset_univ _) (fun S _ => ha S) fun i _ => ?_, fun l _ =>
      pd_pos hW (capT_pos hTu l fun S _ => ha S) fun i _ => hfar i⟩
    dsimp only [j]
    split_ifs; exacts [zero_le_one, hfar i]
  · intro γ T' hγ hU hb
    have hGc : ∀ l, Continuous fun t => pd (Finset.univ \ T) (capT T l a) W (γ t) :=
      fun l => continuous_pd _ _ _ hγ
    refine real_induction hU (fun t _ _ ht => ?_) fun t ht htT hs' => ?_
    · have h1 : ∀ᶠ s in nhds t, ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))), W ⊆ S →
          0 < pd Finset.univ a S (j 1 (γ s)) := by
        rw [Filter.eventually_all_finset]
        intro S _
        by_cases hWS : W ⊆ S
        · filter_upwards [(continuous_pd Finset.univ a S (hjc γ hγ)).continuousAt.eventually
            (lt_mem_nhds (ht.1 S hWS))] with s hs _ using hs
        · exact Filter.Eventually.of_forall fun s h => absurd h hWS
      have h2 : ∀ᶠ s in nhds t, ∀ l ∈ Finset.Icc τ (τ + T.card),
          0 < pd (Finset.univ \ T) (capT T l a) W (γ s) := by
        rw [Filter.eventually_all_finset]
        intro l hl
        exact (hGc l).continuousAt.eventually (lt_mem_nhds (ht.2 l (Finset.mem_Icc.mp hl).1))
      filter_upwards [h1, h2] with s hs1 hs2
      refine ⟨fun S hS => hs1 S (Finset.mem_univ _) hS, fun l hl => ?_⟩
      by_cases hl' : l ≤ τ + T.card
      · exact hs2 l (Finset.mem_Icc.mpr ⟨hl, hl'⟩)
      · have h3 := hs2 (τ + T.card) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        rw [← hG, hlarge _ _ (by omega)] at h3 ⊢
        exact h3
    · have hnn1 : ∀ S, W ⊆ S → 0 ≤ pd Finset.univ a S (j 1 (γ t)) := fun S hS =>
        nonneg_of_left (continuous_pd _ a S (hjc γ hγ)) ht fun s h1 h2 => (hs' s h1 h2).1 S hS
      have hnn2 : ∀ l, τ ≤ l → 0 ≤ Signs.G (q (γ t)) l := fun l hl => by
        rw [hG]
        exact nonneg_of_left (hGc l) ht fun s h1 h2 => (hs' s h1 h2).2 l hl
      have hτ : 0 < Signs.G (q (γ t)) τ := by rw [hG]; exact hb t ht.le htT
      -- the full sum cannot vanish
      have h1 : 0 < (q (γ t)).eval 1 := by
        refine lt_of_le_of_ne (hnn_ray _ hnn1 1 le_rfl) fun hz => ?_
        set Q := q (γ t)
        have hQ0 : Q ≠ 0 := by rintro h; rw [h] at hτ; simp [Signs.G] at hτ
        have hGd : Signs.G Q Q.natDegree = 0 := by rw [Signs.G_large le_rfl, ← hz]
        have hτd : τ < Q.natDegree := by
          by_contra h
          rw [Signs.G_large (not_lt.mp h), ← hz] at hτ
          exact lt_irrefl _ hτ
        obtain ⟨d, hd⟩ : ∃ d, Q.natDegree = d + 1 := ⟨Q.natDegree - 1, by omega⟩
        have hlead : Q.leadingCoeff ≤ 0 := by
          have h2 := Signs.G_succ Q d
          rw [← hd, hGd] at h2
          have h3 := hnn2 d (by omega)
          change Q.coeff Q.natDegree ≤ 0
          linarith
        have h4 := Q.tendsto_atBot_of_leadingCoeff_nonpos (natDegree_pos_iff_degree_pos.mp (by omega)) hlead
        obtain ⟨s, hs1, hs2⟩ := ((h4.eventually (Filter.eventually_lt_atBot 0)).and
          (Filter.eventually_ge_atTop 1)).exists
        exact absurd (hnn_ray _ hnn1 s hs2) (not_le.mpr hs1)
      have hfirst : ∀ S, W ⊆ S → 0 < pd Finset.univ a S (j 1 (γ t)) := fun S hS =>
        hg W (Finset.subset_univ _) _ (by rw [← heval]; exact h1) (fun S hS _ => hnn1 S hS) S hS
          (Finset.subset_univ _)
      refine ⟨hfirst, fun l hl => ?_⟩
      rw [← hG]
      exact Signs.partial_sums_pos (hsplits _ h1.ne') (hpos_ray _ hfirst) hnn2 hτ l hl
  · intro z hz hall
    have h1 := hz.1 W subset_rfl
    have h2 := hz.1 _ (Finset.subset_insert v W)
    have h3 := (hall (pd Finset.univ a W (j 1 z) / pd Finset.univ a (insert v W) (j 1 z)) (by positivity)).1
      W subset_rfl
    have h4 : ∀ t, j 1 (Function.update z v (z v + -t)) = Function.update (j 1 z) v (j 1 z v + -t) := by
      intro t; funext i
      by_cases hi : i = v
      · subst hi; simp [j, hvT]
      · simp [j, hi]
    rw [h4, pd_update (Finset.mem_univ v) hvW, neg_mul, div_mul_cancel₀ _ h2.ne', add_neg_cancel] at h3
    exact lt_irrefl _ h3

end Trunc.Cone
