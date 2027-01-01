import Mathlib

/-! Multiaffine functions given by coefficients on the subsets of a finite set, and the
"cone" property: where the function is positive and all its partial derivatives are nonnegative,
all of them are positive.  It passes to "block `R` is not full", and it gives the Rayleigh inequality. -/

namespace Trunc.Cone

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

/-- The multiaffine function with coefficients `a S`, `S ⊆ N`. -/
def ev {K : Type*} [CommSemiring K] (N : Finset ι) (a : Finset ι → K) (y : ι → K) : K :=
  ∑ S ∈ N.powerset, a S * ∏ i ∈ S, y i

/-- Its partial derivative in the variables of `W`. -/
def pd {K : Type*} [CommSemiring K] (N : Finset ι) (a : Finset ι → K) (W : Finset ι) (y : ι → K) : K :=
  ev (N \ W) (fun S => a (W ∪ S)) y

lemma ev_congr {K : Type*} [CommSemiring K] {N : Finset ι} {a b : Finset ι → K} {y z : ι → K}
    (h : ∀ S ⊆ N, a S = b S) (hy : ∀ i ∈ N, y i = z i) : ev N a y = ev N b z := by
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' := Finset.mem_powerset.mp hS
  rw [h S hS', Finset.prod_congr rfl fun i hi => hy i (hS' hi)]

/-- Sum over the subsets of a disjoint union. -/
lemma sum_powerset_union {β : Type*} [AddCommMonoid β] {A B : Finset ι} (h : Disjoint A B)
    (f : Finset ι → β) :
    ∑ S ∈ (A ∪ B).powerset, f S = ∑ S ∈ A.powerset, ∑ Q ∈ B.powerset, f (S ∪ Q) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun x _ => x.1 ∪ x.2) ?_ ?_ ?_ ?_
  · rintro ⟨S, Q⟩ hx
    simp only [Finset.mem_product, Finset.mem_powerset] at hx ⊢
    exact Finset.union_subset_union hx.1 hx.2
  · rintro ⟨S, Q⟩ hx ⟨S', Q'⟩ hx' heq
    simp only [Finset.mem_product, Finset.mem_powerset] at hx hx'
    dsimp only at heq
    have key : ∀ S Q : Finset ι, S ⊆ A → Q ⊆ B → (S ∪ Q) ∩ A = S ∧ (S ∪ Q) ∩ B = Q := by
      intro S Q hS hQ
      constructor <;> ext x <;> simp only [Finset.mem_inter, Finset.mem_union]
      · exact ⟨fun hx => hx.1.resolve_right fun hq => Finset.disjoint_left.mp h hx.2 (hQ hq),
          fun hx => ⟨Or.inl hx, hS hx⟩⟩
      · exact ⟨fun hx => hx.1.resolve_left fun hq => Finset.disjoint_left.mp h (hS hq) hx.2,
          fun hx => ⟨Or.inr hx, hQ hx⟩⟩
    rw [Prod.mk.injEq]
    exact ⟨by rw [← (key S Q hx.1 hx.2).1, heq, (key S' Q' hx'.1 hx'.2).1],
      by rw [← (key S Q hx.1 hx.2).2, heq, (key S' Q' hx'.1 hx'.2).2]⟩
  · intro S hS
    refine ⟨(S ∩ A, S ∩ B), ?_, ?_⟩
    · simp [Finset.mem_product]
    · dsimp only
      rw [← Finset.inter_union_distrib_left]
      exact Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hS)
  · intro x _; rfl

lemma ev_split {K : Type*} [CommSemiring K] {A B : Finset ι} (h : Disjoint A B) (a : Finset ι → K)
    (y : ι → K) :
    ev (A ∪ B) a y = ∑ Q ∈ B.powerset, (∏ i ∈ Q, y i) * ev A (fun S => a (S ∪ Q)) y := by
  unfold ev
  rw [sum_powerset_union h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.prod_union (Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hS)
    (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hQ) h))]
  ring

lemma ev_insert {K : Type*} [CommSemiring K] {N : Finset ι} {v : ι} (hv : v ∈ N) (a : Finset ι → K)
    (y : ι → K) :
    ev N a y = ev (N.erase v) a y + y v * ev (N.erase v) (fun S => a (insert v S)) y := by
  have h : N = N.erase v ∪ {v} := by
    rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hv]
  conv_lhs => rw [h]
  rw [ev_split (by simp)]
  rw [show ({v} : Finset ι).powerset = {∅, {v}} from rfl, Finset.sum_pair (by simp)]
  simp only [Finset.prod_empty, one_mul, Finset.union_empty, Finset.prod_singleton]
  congr 2
  exact ev_congr (fun S _ => by rw [Finset.union_comm, ← Finset.insert_eq]) fun _ _ => rfl

lemma pd_split {K : Type*} [CommSemiring K] {N W : Finset ι} {v : ι} (hv : v ∈ N) (hvW : v ∉ W)
    (a : Finset ι → K) (y : ι → K) :
    pd N a W y = ev ((N \ W).erase v) (fun S => a (W ∪ S)) y + y v * pd N a (insert v W) y := by
  unfold pd
  rw [ev_insert (Finset.mem_sdiff.mpr ⟨hv, hvW⟩)]
  congr 2
  have h : (N \ W).erase v = N \ insert v W := by
    ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, not_or]; tauto
  rw [h]
  refine ev_congr (fun S _ => ?_) fun _ _ => rfl
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto

/-- Dependence on one variable is affine. -/
lemma pd_update {N W : Finset ι} {v : ι} (hv : v ∈ N) (hvW : v ∉ W) (a : Finset ι → ℝ) (y : ι → ℝ)
    (t : ℝ) : pd N a W (Function.update y v (y v + t)) = pd N a W y + t * pd N a (insert v W) y := by
  have h1 := pd_split hv hvW a y
  have h2 := pd_split hv hvW a (Function.update y v (y v + t))
  have e1 : ev ((N \ W).erase v) (fun S => a (W ∪ S)) (Function.update y v (y v + t)) =
      ev ((N \ W).erase v) (fun S => a (W ∪ S)) y :=
    ev_congr (fun _ _ => rfl) fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  have e2 : pd N a (insert v W) (Function.update y v (y v + t)) = pd N a (insert v W) y :=
    ev_congr (fun _ _ => rfl) fun i hi => Function.update_of_ne
      (by rintro rfl; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_insert_self _ _)) _ _
  rw [h2, e1, e2, Function.update_self, h1]; ring

/-- Taylor expansion. -/
lemma ev_add (N : Finset ι) (a : Finset ι → ℝ) (y w : ι → ℝ) :
    ev N a (fun i => y i + w i) = ∑ A ∈ N.powerset, (∏ i ∈ A, w i) * pd N a A y := by
  induction N using Finset.induction generalizing a with
  | empty => simp [ev, pd]
  | @insert v N hv ih =>
    have he : (insert v N).erase v = N := Finset.erase_insert hv
    rw [ev_insert (Finset.mem_insert_self v N), he, ih, ih]
    have hu : insert v N = N ∪ {v} := by rw [Finset.union_comm, ← Finset.insert_eq]
    conv_rhs => rw [show (insert v N).powerset = (N ∪ {v}).powerset by rw [hu]]
    rw [sum_powerset_union (by simpa using hv), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hA' := Finset.mem_powerset.mp hA
    have hvA : v ∉ A := fun h => hv (hA' h)
    rw [show ({v} : Finset ι).powerset = {∅, {v}} from rfl, Finset.sum_pair (by simp),
      Finset.union_empty, Finset.prod_union (by simpa using hvA), Finset.prod_singleton,
      pd_split (Finset.mem_insert_self v N) hvA]
    have h1 : (insert v N \ A).erase v = N \ A := by
      ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2.resolve_left h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨fun h => hv (h ▸ h1), Or.inr h1, h2⟩
    have h2 : pd N (fun S => a (insert v S)) A y = pd (insert v N) a (insert v A) y := by
      unfold pd
      have h3 : insert v N \ insert v A = N \ A := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1.resolve_left h2, h3⟩
        · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, fun h => hv (h ▸ h1), h2⟩
      rw [h3]
      exact ev_congr (fun S _ => by rw [Finset.insert_union]) fun _ _ => rfl
    have h4 : A ∪ {v} = insert v A := by rw [Finset.union_comm, ← Finset.insert_eq]
    rw [h1, h2, h4]
    change _ = (∏ i ∈ A, w i) * (pd N a A y + _) + _
    ring

lemma pd_pd {K : Type*} [CommSemiring K] (N : Finset ι) (a : Finset ι → K) (W A : Finset ι) (y : ι → K) :
    pd (N \ W) (fun S => a (W ∪ S)) A y = pd N a (W ∪ A) y := by
  unfold pd
  rw [sdiff_sdiff_left]
  exact ev_congr (fun S _ => by rw [Finset.union_assoc]) fun _ _ => rfl

lemma pd_mono {N W : Finset ι} (hW : W ⊆ N) {a : Finset ι → ℝ} {y w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : ∀ S, W ⊆ S → S ⊆ N → 0 ≤ pd N a S y) : pd N a W y ≤ pd N a W (fun i => y i + w i) := by
  have h1 := ev_add (N \ W) (fun S => a (W ∪ S)) y w
  change pd N a W (fun i => y i + w i) = _ at h1
  rw [h1]
  have h2 : ∀ A ∈ (N \ W).powerset,
      0 ≤ (∏ i ∈ A, w i) * pd (N \ W) (fun S => a (W ∪ S)) A y := fun A hA =>
    mul_nonneg (Finset.prod_nonneg fun i _ => hw i) (by
      rw [pd_pd]
      exact h _ Finset.subset_union_left (Finset.union_subset hW
        ((Finset.mem_powerset.mp hA).trans Finset.sdiff_subset)))
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum h2 (Finset.empty_mem_powerset _))
  rw [Finset.prod_empty, one_mul, pd_pd, Finset.union_empty]

lemma pd_pos {N W : Finset ι} (hW : W ⊆ N) {a : Finset ι → ℝ} (ha : ∀ S ⊆ N, 0 < a S) {y : ι → ℝ}
    (hy : ∀ i ∈ N, 0 ≤ y i) : 0 < pd N a W y := by
  have hsub : ∀ S ∈ (N \ W).powerset, S ⊆ N := fun S hS =>
    (Finset.mem_powerset.mp hS).trans Finset.sdiff_subset
  refine Finset.sum_pos' (fun S hS => mul_nonneg (ha _ (Finset.union_subset hW (hsub S hS))).le
    (Finset.prod_nonneg fun i hi => hy i (hsub S hS hi))) ⟨∅, Finset.empty_mem_powerset _, ?_⟩
  simpa using ha W hW

lemma continuous_pd (N : Finset ι) (a : Finset ι → ℝ) (W : Finset ι) {γ : ℝ → ι → ℝ}
    (hγ : ∀ i, Continuous fun t => γ t i) : Continuous fun t => pd N a W (γ t) := by
  unfold pd ev
  exact continuous_finsetSum _ fun S _ => continuous_const.mul (continuous_finsetProd _ fun i _ => hγ i)

/-- Real induction along `[0, T]`. -/
lemma real_induction {T : ℝ} {P : ℝ → Prop} (h0 : P 0)
    (hopen : ∀ t, 0 ≤ t → t ≤ T → P t → ∀ᶠ s in nhds t, P s)
    (hcl : ∀ t, 0 < t → t ≤ T → (∀ s, 0 ≤ s → s < t → P s) → P t) :
    ∀ t, 0 ≤ t → t ≤ T → P t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t₀, h1, h2, h3⟩ := hcon
  let S : Set ℝ := {t | 0 ≤ t ∧ t ≤ T ∧ ¬ P t}
  have hS : S.Nonempty := ⟨t₀, h1, h2, h3⟩
  have hb : BddBelow S := ⟨0, fun t ht => ht.1⟩
  set c := sInf S
  have hc0 : 0 ≤ c := le_csInf hS fun t ht => ht.1
  have hcT : c ≤ T := (csInf_le hb ⟨h1, h2, h3⟩).trans h2
  have hlt : ∀ s, 0 ≤ s → s < c → P s := fun s hs hsc => by
    by_contra h
    exact absurd (csInf_le hb ⟨hs, hsc.le.trans hcT, h⟩) (not_le.mpr hsc)
  have hPc : P c := by
    rcases hc0.eq_or_lt with h | h
    · rwa [← h]
    · exact hcl c h hcT hlt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hopen c hc0 hcT hPc)
  obtain ⟨t, ht, htc⟩ := exists_lt_of_csInf_lt hS (show c < c + ε by linarith)
  refine ht.2.2 (hball ?_)
  rw [Real.dist_eq, abs_of_nonneg (by linarith [csInf_le hb ht])]
  linarith

/-- Limits from the left of a continuous function that is positive before `t`. -/
lemma nonneg_of_left {f : ℝ → ℝ} (hf : Continuous f) {t : ℝ} (ht : 0 < t)
    (h : ∀ s, 0 ≤ s → s < t → 0 < f s) : 0 ≤ f t := by
  by_contra hneg
  push Not at hneg
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (hf.continuousAt.eventually (gt_mem_nhds hneg))
  have h1 : max 0 (t - ε / 2) < t := max_lt ht (by linarith)
  refine absurd (h _ (le_max_left _ _) h1) (not_lt.mpr (hball ?_).le)
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
  linarith [le_max_right 0 (t - ε / 2)]

/-- The cone property, for the function and all its partial derivatives. -/
def Good (N : Finset ι) (a : Finset ι → ℝ) : Prop :=
  ∀ W ⊆ N, ∀ y : ι → ℝ, 0 < pd N a W y → (∀ S, W ⊆ S → S ⊆ N → 0 ≤ pd N a S y) →
    ∀ S, W ⊆ S → S ⊆ N → 0 < pd N a S y

/-- It is enough to treat one more derivative. -/
lemma good_of_step {N : Finset ι} {a : Finset ι → ℝ}
    (h : ∀ W ⊆ N, ∀ v ∈ N, v ∉ W → ∀ y : ι → ℝ, 0 < pd N a W y →
      (∀ S, W ⊆ S → S ⊆ N → 0 ≤ pd N a S y) → 0 < pd N a (insert v W) y) : Good N a := by
  intro W hW y h0 hnn S hWS hSN
  have key : ∀ D : Finset ι, D ⊆ N → 0 < pd N a (W ∪ D) y := by
    intro D
    induction D using Finset.induction with
    | empty => intro _; rwa [Finset.union_empty]
    | @insert v D hv ih =>
      intro hD
      have h1 := ih ((Finset.subset_insert _ _).trans hD)
      have hDN := (Finset.subset_insert v D).trans hD
      rw [Finset.union_insert]
      by_cases hvW : v ∈ W ∪ D
      · rwa [Finset.insert_eq_of_mem hvW]
      · exact h _ (Finset.union_subset hW hDN) v (hD (Finset.mem_insert_self _ _)) hvW y h1
          fun S hS => hnn S (Finset.subset_union_left.trans hS)
  have := key S hSN
  rwa [Finset.union_eq_right.mpr hWS] at this

/-- All derivatives beyond `W` stay positive along a path on which a comparison function is
positive, if this comparison forces the function itself to be positive. -/
lemma path_pos {N W : Finset ι} (hW : W ⊆ N) {a : Finset ι → ℝ} (hg : Good N a) {γ : ℝ → ι → ℝ}
    (hγ : ∀ i, Continuous fun t => γ t i) {T : ℝ}
    (h0 : ∀ S, W ⊆ S → S ⊆ N → 0 < pd N a S (γ 0))
    (hcmp : ∀ t, 0 < t → t ≤ T → (∀ S, W ⊆ S → S ⊆ N → 0 ≤ pd N a S (γ t)) → 0 < pd N a W (γ t)) :
    ∀ t, 0 ≤ t → t ≤ T → ∀ S, W ⊆ S → S ⊆ N → 0 < pd N a S (γ t) := by
  refine real_induction h0 (fun t _ _ ht => ?_) fun t ht htT hs => ?_
  · have : ∀ᶠ s in nhds t, ∀ S ∈ N.powerset, W ⊆ S → 0 < pd N a S (γ s) := by
      rw [Filter.eventually_all_finset]
      intro S hS
      by_cases hWS : W ⊆ S
      · filter_upwards [(continuous_pd N a S hγ).continuousAt.eventually
          (lt_mem_nhds (ht S hWS (Finset.mem_powerset.mp hS)))] with s hs _ using hs
      · exact Filter.Eventually.of_forall fun s h => absurd h hWS
    filter_upwards [this] with s hs S hWS hSN using hs S (Finset.mem_powerset.mpr hSN) hWS
  · have hnn : ∀ S, W ⊆ S → S ⊆ N → 0 ≤ pd N a S (γ t) := fun S hWS hSN =>
      nonneg_of_left (continuous_pd N a S hγ) ht fun s h1 h2 => hs s h1 h2 S hWS hSN
    exact hg W hW _ (hcmp t ht htT hnn) hnn

/-- **Rayleigh inequality on the cone.** -/
theorem Good.rayleigh {N W : Finset ι} {a : Finset ι → ℝ} (hg : Good N a) (hW : W ⊆ N) {u v : ι}
    (hu : u ∈ N) (hv : v ∈ N) (huv : u ≠ v) (huW : u ∉ W) (hvW : v ∉ W) {y : ι → ℝ}
    (hy : ∀ S, W ⊆ S → S ⊆ N → 0 < pd N a S y) :
    pd N a W y * pd N a (insert u (insert v W)) y ≤ pd N a (insert u W) y * pd N a (insert v W) y := by
  by_contra hlt
  push Not at hlt
  have hsu := Finset.subset_insert u W
  have hsv := Finset.subset_insert v W
  have huN : insert u W ⊆ N := Finset.insert_subset hu hW
  have hvN : insert v W ⊆ N := Finset.insert_subset hv hW
  have h0 := hy W subset_rfl hW
  have h1 := hy _ hsu huN
  have h2 := hy _ hsv hvN
  have h3 := hy _ (hsv.trans (Finset.subset_insert u _)) (Finset.insert_subset hu hvN)
  have huW' : u ∉ insert v W := by simp [huv, huW]
  have hvW' : v ∉ insert u W := by simp [huv.symm, hvW]
  have hcomm : insert v (insert u W) = insert u (insert v W) := Finset.insert_comm _ _ _
  set A := pd N a W y
  set B := pd N a (insert u W) y
  set C := pd N a (insert v W) y
  set D := pd N a (insert u (insert v W)) y
  let γ : ℝ → ι → ℝ := fun t => Function.update (Function.update y u (y u + t * (-(C / D)))) v
    (y v + t * (-(B / D)))
  have hγ : ∀ i, Continuous fun t => γ t i := by
    intro i
    dsimp only [γ]
    by_cases hi : i = v
    · subst hi; simp only [Function.update_self]; fun_prop
    · by_cases hi' : i = u
      · subst hi'; simp only [Function.update_of_ne hi, Function.update_self]; fun_prop
      · simp only [Function.update_of_ne hi, Function.update_of_ne hi']; exact continuous_const
  have hyv : ∀ t, γ t = Function.update (Function.update y u (y u + t * (-(C / D)))) v
      (Function.update y u (y u + t * (-(C / D))) v + t * (-(B / D))) := by
    intro t; dsimp only [γ]; rw [Function.update_of_ne huv.symm]
  have e0 : ∀ t, pd N a W (γ t) = A - B * C / D + B * C / D * (1 - t) ^ 2 := by
    intro t
    rw [hyv, pd_update hv hvW, pd_update hu huW, pd_update hu huW']
    change A + t * (-(C / D)) * B + t * (-(B / D)) * (C + t * (-(C / D)) * D) = _
    field_simp; ring
  have e1 : pd N a (insert u W) (γ 1) = 0 := by
    rw [hyv, pd_update hv hvW', hcomm]
    have h4 : pd N a (insert u W) (Function.update y u (y u + 1 * (-(C / D)))) = B :=
      ev_congr (fun _ _ => rfl) fun i hi => Function.update_of_ne
        (by rintro rfl; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_insert_self _ _)) _ _
    have h5 : pd N a (insert u (insert v W)) (Function.update y u (y u + 1 * (-(C / D)))) = D :=
      ev_congr (fun _ _ => rfl) fun i hi => Function.update_of_ne
        (by rintro rfl; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_insert_self _ _)) _ _
    rw [h4, h5]; field_simp; ring
  have hγ0 : γ 0 = y := by dsimp only [γ]; simp
  have hgap : 0 < A - B * C / D := by
    rw [sub_pos, div_lt_iff₀ h3]; exact hlt
  have := path_pos hW hg hγ (T := 1) (by rwa [hγ0]) (fun t _ _ _ => by
    rw [e0]
    have : 0 ≤ B * C / D * (1 - t) ^ 2 := by positivity
    linarith) 1 zero_le_one le_rfl _ hsu huN
  rw [e1] at this
  exact lt_irrefl _ this

/-- Coefficients after adding "the block `R` is not full" and forgetting `R`. -/
def exR (R : Finset ι) (a : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ Q ∈ R.powerset, if Q = R then 0 else a (S ∪ Q)

lemma exR_pos {N R : Finset ι} (hR : R ⊆ N) (hne : R.Nonempty) {a : Finset ι → ℝ}
    (ha : ∀ S ⊆ N, 0 < a S) : ∀ S ⊆ N \ R, 0 < exR R a S := by
  intro S hS
  have hsub : ∀ Q ∈ R.powerset, S ∪ Q ⊆ N := fun Q hQ =>
    Finset.union_subset (hS.trans Finset.sdiff_subset) ((Finset.mem_powerset.mp hQ).trans hR)
  refine Finset.sum_pos' (fun Q hQ => ?_) ⟨∅, Finset.empty_mem_powerset _, ?_⟩
  · split_ifs; exacts [le_rfl, (ha _ (hsub Q hQ)).le]
  · rw [ite_eq_right hne.ne_empty.symm]; exact ha _ (hsub ∅ (Finset.empty_mem_powerset _))

lemma pd_exR {N R S : Finset ι} (hR : R ⊆ N) (hS : S ⊆ N \ R) (a : Finset ι → ℝ) {y : ι → ℝ}
    (hy : ∀ i ∈ R, y i = 1) :
    pd (N \ R) (exR R a) S y = pd N a S y - pd N a (S ∪ R) y := by
  have hSR : Disjoint S R := Finset.disjoint_of_subset_left hS Finset.sdiff_disjoint
  have hset : N \ S = (N \ R) \ S ∪ R := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩; by_cases h : x ∈ R; exacts [Or.inr h, Or.inl ⟨⟨h1, h⟩, h2⟩]
    · rintro (h | h); exacts [⟨h.1.1, h.2⟩, ⟨hR h, Finset.disjoint_right.mp hSR h⟩]
  have hd : Disjoint ((N \ R) \ S) R :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset Finset.sdiff_disjoint
  have h1 : pd N a S y = ∑ Q ∈ R.powerset, ev ((N \ R) \ S) (fun A => a (S ∪ (A ∪ Q))) y := by
    unfold pd
    rw [hset, ev_split hd]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    rw [Finset.prod_eq_one fun i hi => hy i (Finset.mem_powerset.mp hQ hi), one_mul]
  have h2 : pd N a (S ∪ R) y = ev ((N \ R) \ S) (fun A => a (S ∪ (A ∪ R))) y := by
    unfold pd
    have : N \ (S ∪ R) = (N \ R) \ S := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union, not_or]; tauto
    rw [this]
    exact ev_congr (fun A _ => by congr 1; ext x; simp only [Finset.mem_union]; tauto) fun _ _ => rfl
  have h3 : pd (N \ R) (exR R a) S y =
      ∑ Q ∈ R.powerset, if Q = R then 0 else ev ((N \ R) \ S) (fun A => a (S ∪ (A ∪ Q))) y := by
    unfold pd ev exR
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q _ => ?_
    split_ifs
    · simp
    · exact Finset.sum_congr rfl fun A _ => by rw [Finset.union_assoc]
  rw [h1, h2, h3, eq_sub_iff_add_eq,
    ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self R),
    ← Finset.add_sum_erase _ (fun Q => ev ((N \ R) \ S) (fun A => a (S ∪ (A ∪ Q))) y)
      (Finset.mem_powerset_self R), ite_eq_left rfl,
    Finset.sum_congr rfl fun Q hQ => ite_eq_right (Finset.ne_of_mem_erase hQ)]
  ring

/-- A generic form of the step: `F` is a multiaffine function with the derivatives `pd N b`, and `U` a
control region that cannot be left while `F` is positive and that contains no line in direction `v`. -/
lemma step_of_control {N W : Finset ι} (hW : W ⊆ N) {b : Finset ι → ℝ} {v : ι} (hv : v ∈ N) (hvW : v ∉ W)
    {U : (ι → ℝ) → Prop} {y : ι → ℝ} (h0 : 0 < pd N b W y)
    (hnn : ∀ S, W ⊆ S → S ⊆ N → 0 ≤ pd N b S y)
    (hstart : ∃ s₀ : ℝ, 0 ≤ s₀ ∧ U (fun i => y i + s₀))
    (hpath : ∀ (γ : ℝ → ι → ℝ) (T : ℝ), (∀ i, Continuous fun t => γ t i) → U (γ 0) →
      (∀ t, 0 ≤ t → t ≤ T → 0 < pd N b W (γ t)) → ∀ t, 0 ≤ t → t ≤ T → U (γ t))
    (hline : ∀ z, U z → ¬ ∀ t, 0 ≤ t → U (Function.update z v (z v + -t))) :
    0 < pd N b (insert v W) y := by
  refine lt_of_le_of_ne (hnn _ (Finset.subset_insert _ _) (Finset.insert_subset hv hW)) fun hzero => ?_
  obtain ⟨s₀, hs0, hU0⟩ := hstart
  have hUy : U y := by
    have := hpath (fun t i => y i + (s₀ - t)) s₀ (fun i => by fun_prop) (by simpa using hU0)
      (fun t _ ht => h0.trans_le (pd_mono hW (w := fun _ => s₀ - t) (fun _ => by linarith) hnn))
      s₀ hs0 le_rfl
    simpa using this
  refine hline y hUy fun t ht => ?_
  refine hpath (fun t => Function.update y v (y v + -t)) t (fun i => ?_) (by simpa using hUy)
    (fun s _ _ => ?_) t ht le_rfl
  · by_cases hi : i = v
    · subst hi; simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne hi]; exact continuous_const
  · rw [pd_update hv hvW, ← hzero, mul_zero, add_zero]; exact h0

/-- **The cone property survives "block `R` is not full".** -/
theorem Good.exR {N R : Finset ι} {a : Finset ι → ℝ} (hg : Good N a) (ha : ∀ S ⊆ N, 0 < a S)
    (hR : R ⊆ N) : Good (N \ R) (exR R a) := by
  refine good_of_step fun W hW v hv hvW y h0 hnn => ?_
  obtain ⟨hvN, hvR⟩ := Finset.mem_sdiff.mp hv
  have hWN : W ⊆ N := hW.trans Finset.sdiff_subset
  -- put the value `1` on the block
  let j : (ι → ℝ) → ι → ℝ := fun z i => if i ∈ R then 1 else z i
  have hj : ∀ z, ∀ i ∈ R, j z i = 1 := fun z i hi => ite_eq_left hi
  have hpd : ∀ S ⊆ N \ R, ∀ z, pd (N \ R) (Cone.exR R a) S z = pd N a S (j z) - pd N a (S ∪ R) (j z) := by
    intro S hS z
    rw [← pd_exR hR hS a (hj z)]
    exact ev_congr (fun _ _ => rfl) fun i hi =>
      (ite_eq_right (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2).symm
  have hjc : ∀ γ : ℝ → ι → ℝ, (∀ i, Continuous fun t => γ t i) → ∀ i, Continuous fun t => j (γ t) i := by
    intro γ hγ i
    dsimp only [j]; split_ifs; exacts [continuous_const, hγ i]
  refine step_of_control hW hv hvW
    (U := fun z => ∀ S, W ⊆ S → S ⊆ N → 0 < pd N a S (j z)) h0 hnn ?_ ?_ ?_
  · -- far out everything is positive
    refine ⟨∑ i ∈ N, |y i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun S _ hS => pd_pos hS ha ?_⟩
    intro i hi
    dsimp only [j]
    split_ifs
    · exact zero_le_one
    · have := Finset.single_le_sum (f := fun i => |y i|) (fun _ _ => abs_nonneg _) hi
      linarith [neg_abs_le (y i)]
  · intro γ T hγ hU hb
    refine path_pos hWN hg (hjc γ hγ) hU fun t ht htT hnn' => ?_
    have h1 := hb t ht.le htT
    rw [hpd W hW] at h1
    linarith [hnn' (W ∪ R) Finset.subset_union_left (Finset.union_subset hWN hR)]
  · intro z hz hall
    have h1 := hz W subset_rfl hWN
    have h2 := hz _ (Finset.subset_insert v W) (Finset.insert_subset hvN hWN)
    have h3 := hall (pd N a W (j z) / pd N a (insert v W) (j z)) (by positivity) W subset_rfl hWN
    have h4 : ∀ t, j (Function.update z v (z v + -t)) = Function.update (j z) v (j z v + -t) := by
      intro t; funext i
      by_cases hi : i = v
      · subst hi; simp [j, hvR]
      · simp [j, hi]
    rw [h4, pd_update hvN hvW, neg_mul, div_mul_cancel₀ _ h2.ne', add_neg_cancel] at h3
    exact lt_irrefl _ h3

end Trunc.Cone
