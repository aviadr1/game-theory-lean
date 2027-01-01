import research.SequentialTruncation.ExclusionTables

/-! Negative association of block counts under windows, for all strongly Rayleigh laws. -/

namespace Trunc

open scoped BigOperators
open IntervalUrns IntervalUrns.Conjectures IntervalUrns.CoupConjectures
open IntervalUrns.MobiusRayleighContraction
open IntervalUrns.RealStablePolyaSchur
open IntervalUrns.StronglyRayleighGeneral
open IntervalUrns.StronglyRayleighSynthesis
open IntervalUrns.StronglyRayleighLadder IntervalUrns.StronglyRayleighIntervalReport
open IntervalUrns.BoldAdvances

/-- Sites of block `r`. -/
def fib {M n : ℕ} (b : Fin M → Fin n) (r : Fin n) : Finset (Fin M) :=
  Finset.univ.filter fun x => b x = r

@[simp] lemma mem_fib {M n : ℕ} (b : Fin M → Fin n) (r : Fin n) (x : Fin M) :
    x ∈ fib b r ↔ b x = r := by unfold fib; exact Finset.mem_filter_univ x

lemma fib_disjoint {M n : ℕ} (b : Fin M → Fin n) (r s : Fin n) (h : r ≠ s) :
    Disjoint (fib b r) (fib b s) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  exact h ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)

/-- Block counts of a set. -/
def cnt {M n : ℕ} (b : Fin M → Fin n) (T : Finset (Fin M)) (r : Fin n) : ℕ := (T ∩ fib b r).card

lemma sum_cnt {M n : ℕ} (b : Fin M → Fin n) (T : Finset (Fin M)) :
    ∑ r, cnt b T r = T.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := b) (t := Finset.univ) (fun _ _ => by simp)]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold cnt fib
  congr 1
  ext x; simp

/-! ### One block with an arbitrary window -/

lemma srBlockLaw_eq {M n d : ℕ} (μ : Finset (Fin M) → ℝ) (b : Fin M → Fin n) (x : Counts n) :
    srBlockLaw d μ ∅ (fun _ => 1) b x =
      ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d, if cnt b T = x then μ T else 0 := by
  have hbc : ∀ T : Finset (Fin M), blockCounts b (setInd T) = cnt b T := by
    intro T; funext r
    unfold blockCounts setInd cnt fib
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext y; simp [and_comm]
  have hval : ∀ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d, setInd T ∈ validCounts d M := by
    intro T hT
    rw [mem_validCounts]
    unfold setInd
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact (Finset.mem_powersetCard.mp hT).2
  unfold srBlockLaw srCountLaw
  simp only [Finset.empty_subset, true_and, Finset.prod_const_one, mul_one]
  have h1 : ∀ y ∈ validCounts d M, (if blockCounts b y = x then
      ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d, if setInd T = y then μ T else 0 else 0) =
      ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
        if setInd T = y then (if cnt b T = x then μ T else 0) else 0 := by
    intro y _
    by_cases h : blockCounts b y = x
    · rw [ite_eq_left h]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases h2 : setInd T = y
      · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_left (by rw [← hbc, h2, h])]
      · rw [ite_eq_right h2, ite_eq_right h2]
    · rw [ite_eq_right h]
      refine (Finset.sum_eq_zero fun T _ => ?_).symm
      by_cases h2 : setInd T = y
      · rw [ite_eq_left h2, ite_eq_right (by rw [← hbc, h2]; exact h)]
      · rw [ite_eq_right h2]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (hval T hT)]

theorem table_rr2_base_one {M n d : ℕ} {μ : Finset (Fin M) → ℝ} (hSR : IsHomogeneousSR d μ)
    (F : Fin n → Finset (Fin M)) (hF : ∀ r s, r ≠ s → Disjoint (F r) (F s))
    (u v k : Fin n) (huv : u ≠ v) (lo hi : Fin n → ℕ) (S : Finset (Fin n)) (hS : S ⊆ {k}) :
    RR2 (table d μ F u v S ∅ lo hi) := by
  classical
  let b : Fin M → Fin (n + 1) := fun x =>
    if h : ∃ r, x ∈ F r then (Classical.choose h).castSucc else Fin.last n
  have hfib : ∀ r : Fin n, fib b r.castSucc = F r := by
    intro r; ext x
    rw [mem_fib]
    dsimp only [b]
    split_ifs with h
    · constructor
      · intro h1
        have h2 := Classical.choose_spec h
        rwa [Fin.castSucc_injective n h1] at h2
      · intro h1
        by_contra h2
        exact Finset.disjoint_left.mp (hF _ r fun h3 => h2 (by rw [h3]))
          (Classical.choose_spec h) h1
    · constructor
      · intro h1; exact absurd h1.symm (Fin.castSucc_ne_last r)
      · intro h1; exact absurd ⟨r, h1⟩ h
  obtain ⟨T₀, hRS, hnn, hT⟩ := srBlockLaw_tensor_encoding μ hSR b
  let W : ℕ → ℝ := fun i => if (if k ∈ S then lo k else 0) ≤ i ∧ i ≤ (if k ∈ S then hi k else d) then 1 else 0
  let w : Fin (n + 1) → ℕ → ℝ := fun r => if r = k.castSucc then W else fun _ => 1
  have hw : ∀ r, IsPF2Seq (w r) := by
    intro r; dsimp only [w]; split_ifs
    · exact isPF2Seq_interval _ _
    · exact ⟨fun _ => zero_le_one, fun _ _ _ _ => le_rfl⟩
  have h := pf2TiltRR2_one d (n + 1) T₀ hRS hnn u.castSucc v.castSucc
    (fun h => huv (Fin.castSucc_injective n h)) w hw
    ⟨{k.castSucc}, by simp, fun r _ _ hr => by
      have : w r = fun _ => 1 := ite_eq_right (by simpa using hr)
      rw [this]; exact isPSMult_one d⟩
  have hfac : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have heq : ∀ i j, (∑ x ∈ validCounts d (n + 1), if x u.castSucc = i ∧ x v.castSucc = j then
      tensorCountLaw T₀ x * ∏ r, w r (x r) else 0) = (d.factorial : ℝ) * table d μ F u v S ∅ lo hi i j := by
    intro i j
    have hprod : ∀ x : Counts (n + 1), ∏ r, w r (x r) = W (x k.castSucc) := by
      intro x
      rw [Finset.prod_eq_single k.castSucc]
      · simp [w]
      · intro r _ hr; simp [w, hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [hprod, hT, srBlockLaw_eq]
    unfold table
    rw [Finset.mul_sum]
    have h1 : ∀ x ∈ validCounts d (n + 1), (if x u.castSucc = i ∧ x v.castSucc = j then
        (d.factorial : ℝ) * (∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
          if cnt b T = x then μ T else 0) * W (x k.castSucc) else 0) =
        ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d, if cnt b T = x then
          (if cnt b T u.castSucc = i ∧ cnt b T v.castSucc = j then
            (d.factorial : ℝ) * μ T * W (cnt b T k.castSucc) else 0) else 0 := by
      intro x _
      by_cases h : x u.castSucc = i ∧ x v.castSucc = j
      · rw [ite_eq_left h, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun T _ => ?_
        by_cases h2 : cnt b T = x
        · subst h2; simp [h]
        · simp [h2]
      · rw [ite_eq_right h]
        refine (Finset.sum_eq_zero fun T _ => ?_).symm
        by_cases h2 : cnt b T = x
        · subst h2; rw [ite_eq_left rfl, ite_eq_right h]
        · rw [ite_eq_right h2]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T hT' => ?_
    have hval : cnt b T ∈ validCounts d (n + 1) :=
      mem_validCounts.mpr ((sum_cnt b T).trans (Finset.mem_powersetCard.mp hT').2)
    rw [Finset.sum_ite_eq, ite_eq_left hval]
    have hc : ∀ r : Fin n, cnt b T r.castSucc = (T ∩ F r).card := fun r => by
      unfold cnt; rw [hfib]
    have hled : (T ∩ F k).card ≤ d :=
      (Finset.card_le_card Finset.inter_subset_left).trans (Finset.mem_powersetCard.mp hT').2.le
    have hWk : W (T ∩ F k).card =
        if (∀ s ∈ S, lo s ≤ (T ∩ F s).card ∧ (T ∩ F s).card ≤ hi s) then 1 else 0 := by
      dsimp only [W]
      refine if_congr ?_ rfl rfl
      by_cases hk : k ∈ S
      · rw [ite_eq_left hk, ite_eq_left hk]
        exact ⟨fun h s hs => by rw [Finset.mem_singleton.mp (hS hs)]; exact h, fun h => h k hk⟩
      · rw [ite_eq_right hk, ite_eq_right hk]
        exact ⟨fun _ s hs => absurd (Finset.mem_singleton.mp (hS hs) ▸ hs) hk,
          fun _ => ⟨Nat.zero_le _, hled⟩⟩
    rw [hc, hc, hc, hWk]
    by_cases h1 : (T ∩ F u).card = i ∧ (T ∩ F v).card = j <;>
      by_cases h2 : (∀ s ∈ S, lo s ≤ (T ∩ F s).card ∧ (T ∩ F s).card ≤ hi s) <;> simp [h1, h2]
  intro i₁ i₂ j₁ j₂ h₁ h₂
  have h3 := h i₁ i₂ j₁ j₂ h₁ h₂
  dsimp only at h3
  rw [heq, heq, heq, heq] at h3
  refine le_of_mul_le_mul_left ?_ (mul_pos hfac hfac)
  linarith


/-- **RR2 under short windows, and one arbitrary window on block `k`.** -/
theorem table_rr2_one {n : ℕ} (u v k : Fin n) (huv : u ≠ v) (lo hi : Fin n → ℕ) (S : Finset (Fin n)) (huS : u ∉ S) (hvS : v ∉ S)
    (S₀ : Finset (Fin n)) (hS₀ : S₀ ⊆ {k}) (hSg : Disjoint S S₀) (hw : ∀ s ∈ S, hi s ≤ lo s + 1) :
    ∀ {M d : ℕ} {μ : Finset (Fin M) → ℝ}, IsHomogeneousSR d μ →
      ∀ F : Fin n → Finset (Fin M), (∀ r s, r ≠ s → Disjoint (F r) (F s)) →
        RR2 (table d μ F u v (S ∪ S₀) ∅ lo hi) := by
  classical
  induction S using Finset.induction with
  | empty => intro M d μ hSR F hF; rw [Finset.empty_union]; exact table_rr2_base_one hSR F hF u v k huv lo hi S₀ hS₀
  | insert s S hsS ih =>
    intro M d μ hSR F hF
    have hus : u ≠ s := fun h => huS (h ▸ Finset.mem_insert_self _ _)
    have hvs : v ≠ s := fun h => hvS (h ▸ Finset.mem_insert_self _ _)
    have hsg : s ∉ S₀ := Finset.disjoint_left.mp hSg (Finset.mem_insert_self _ _)
    let φ : ℕ → ℕ → Finset (Fin M) → ℝ := fun i j T =>
      if ((T ∩ F u).card = i ∧ (T ∩ F v).card = j) ∧
        (∀ s ∈ S ∪ S₀, lo s ≤ (T ∩ F s).card ∧ (T ∩ F s).card ≤ hi s) ∧ (∀ r ∈ (∅ : Finset (Fin n)), ¬ F r ⊆ T)
      then 1 else 0
    have hsplit : ∀ i j, table d μ F u v (insert s S ∪ S₀) ∅ lo hi i j =
        ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
          if lo s ≤ (T ∩ F s).card ∧ (T ∩ F s).card ≤ hi s then μ T * φ i j T else 0 := by
      intro i j
      unfold table
      refine Finset.sum_congr rfl fun T _ => ?_
      dsimp only [φ]
      simp only [Finset.insert_union, Finset.forall_mem_insert]
      by_cases h1 : lo s ≤ (T ∩ F s).card ∧ (T ∩ F s).card ≤ hi s
      · simp only [h1, and_self, true_and, ite_true, mul_ite, mul_one, mul_zero]
      · simp only [h1, false_and, and_false, ite_false]
    have hint : ∀ r, r ≠ s → ∀ T : Finset (Fin M), T ∩ (F s)ᶜ ∩ F r = T ∩ F r := by
      intro r hr T
      ext x
      simp only [Finset.mem_inter, Finset.mem_compl]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, Finset.disjoint_left.mp (hF r s hr) h2⟩, h2⟩
    have hsub : ∀ r, r ≠ s → ∀ T : Finset (Fin M), F r ⊆ T ∩ (F s)ᶜ ↔ F r ⊆ T := by
      intro r hr T
      rw [Finset.subset_inter_iff, and_iff_left]
      exact fun x hx => Finset.mem_compl.mpr (Finset.disjoint_left.mp (hF r s hr) hx)
    have hφ : ∀ i j T, φ i j (T ∩ (F s)ᶜ) = φ i j T := by
      intro i j T
      dsimp only [φ]
      rw [hint u hus, hint v hvs]
      refine if_congr (and_congr Iff.rfl (and_congr ?_ ?_)) rfl rfl
      · exact forall₂_congr fun t ht => by rw [hint t (fun h => (Finset.mem_union.mp ht).elim (fun h' => hsS (h ▸ h')) (fun h' => hsg (h ▸ h')))]
      · exact forall₂_congr fun r hr => absurd hr (Finset.notMem_empty r)
    rcases elim_window hSR (F s) (lo s) (hi s) (hw s (Finset.mem_insert_self _ _)) with
      h0 | ⟨M', d', ν, e, hν, hsum⟩
    · intro i₁ i₂ j₁ j₂ _ _
      have hz : ∀ i j, table d μ F u v (insert s S ∪ S₀) ∅ lo hi i j = 0 := by
        intro i j
        rw [hsplit]
        refine Finset.sum_eq_zero fun T hT => ?_
        split_ifs with h
        · rw [h0 T hT h, zero_mul]
        · rfl
      rw [hz, hz, hz, hz]
    · have heq : table d μ F u v (insert s S ∪ S₀) ∅ lo hi =
          table d' ν (fun r => (F r).map e) u v (S ∪ S₀) ∅ lo hi := by
        funext i j
        rw [hsplit, hsum _ (hφ i j)]
        unfold table
        refine Finset.sum_congr rfl fun T _ => ?_
        dsimp only [φ]
        simp only [card_inter_map, map_subset_iff_pre, mul_ite, mul_one, mul_zero]
      rw [heq]
      exact ih (fun h => huS (Finset.mem_insert_of_mem h))
        (fun h => hvS (Finset.mem_insert_of_mem h))
        (Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hSg)
        (fun t ht => hw t (Finset.mem_insert_of_mem ht)) hν _ fun r t hrt => (Finset.disjoint_map e).mpr (hF r t hrt)

/-- All block counts lie in their windows. -/
def InWin {n : ℕ} (lo hi : Fin n → ℕ) (x : Fin n → ℕ) : Prop := ∀ r, lo r ≤ x r ∧ x r ≤ hi r

instance {n : ℕ} (lo hi x : Fin n → ℕ) : Decidable (InWin lo hi x) := by
  unfold InWin; infer_instance

/-- Windows allowed by the argument: at most two consecutive values, except on block `k`. -/
def OkWin {n : ℕ} (k : Fin n) (lo hi : Fin n → ℕ) : Prop := ∀ r, r ≠ k → hi r ≤ lo r + 1

def law {M n : ℕ} (d : ℕ) (μ : Finset (Fin M) → ℝ) (b : Fin M → Fin n) (lo hi : Fin n → ℕ)
    (x : Counts n) : ℝ :=
  ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
    if cnt b T = x ∧ InWin lo hi x then μ T else 0

lemma sum_law {M n d : ℕ} (μ : Finset (Fin M) → ℝ) (b : Fin M → Fin n) (lo hi : Fin n → ℕ)
    (h : Counts n → ℝ) :
    ∑ x ∈ validCounts d n, law d μ b lo hi x * h x =
      ∑ T ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
        if InWin lo hi (cnt b T) then μ T * h (cnt b T) else 0 := by
  unfold law
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.sum_eq_single (cnt b T)]
  · by_cases hw : InWin lo hi (cnt b T) <;> simp [hw]
  · intro x _ hx
    rw [ite_eq_right (fun h => hx h.1.symm), zero_mul]
  · intro hx
    exact absurd (mem_validCounts.mpr ((sum_cnt b T).trans (Finset.mem_powersetCard.mp hT).2)) hx

lemma law_rr2 {M n d : ℕ} {μ : Finset (Fin M) → ℝ} (hSR : IsHomogeneousSR d μ)
    (b : Fin M → Fin n) (k : Fin n) (lo hi : Fin n → ℕ) (hok : OkWin k lo hi) (u v : Fin n)
    (huv : u ≠ v) :
    RR2 (fun i j => ∑ x ∈ validCounts d n,
      if x u = i ∧ x v = j then law d μ b lo hi x else 0) := by
  classical
  let S₁ : Finset (Fin n) := Finset.univ.filter fun r => r ≠ u ∧ r ≠ v ∧ r ≠ k
  let S₀ : Finset (Fin n) := Finset.univ.filter fun r => r ≠ u ∧ r ≠ v ∧ r = k
  let S : Finset (Fin n) := S₁ ∪ S₀
  have hbase := table_rr2_one u v k huv lo hi S₁ (by simp [S₁]) (by simp [S₁]) S₀
    (fun r hr => Finset.mem_singleton.mpr (Finset.mem_filter.mp hr).2.2.2)
    (by
      rw [Finset.disjoint_left]; intro r hr hr'
      exact (Finset.mem_filter.mp hr).2.2.2 (Finset.mem_filter.mp hr').2.2.2)
    (fun s hs => hok s (Finset.mem_filter.mp hs).2.2.2) hSR (fib b) (fib_disjoint b)
  have hSmem : ∀ r, r ≠ u → r ≠ v → r ∈ S := by
    intro r h1 h2
    by_cases h3 : r = k
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩)
  let a : Fin n → ℕ → ℝ := fun r i => if lo r ≤ i ∧ i ≤ hi r then 1 else 0
  have ha : ∀ r i, 0 ≤ a r i := fun r i => by dsimp only [a]; split_ifs <;> norm_num
  have heq : ∀ i j, (∑ x ∈ validCounts d n, if x u = i ∧ x v = j then law d μ b lo hi x else 0) =
      a u i * a v j * table d μ (fib b) u v S ∅ lo hi i j := by
    intro i j
    have h1 := sum_law (d := d) μ b lo hi (fun x => if x u = i ∧ x v = j then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at h1
    rw [h1]
    unfold table
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hij : (T ∩ fib b u).card = i ∧ (T ∩ fib b v).card = j
    · have hij' : cnt b T u = i ∧ cnt b T v = j := hij
      rw [ite_eq_left hij']
      have hiff : InWin lo hi (cnt b T) ↔ (lo u ≤ i ∧ i ≤ hi u) ∧ (lo v ≤ j ∧ j ≤ hi v) ∧
          (∀ s ∈ S, lo s ≤ (T ∩ fib b s).card ∧ (T ∩ fib b s).card ≤ hi s) := by
        constructor
        · intro hW
          exact ⟨hij'.1 ▸ hW u, hij'.2 ▸ hW v, fun s _ => hW s⟩
        · rintro ⟨h1, h2, h3⟩ r
          by_cases hru : r = u
          · rw [hru, hij'.1]; exact h1
          by_cases hrv : r = v
          · rw [hrv, hij'.2]; exact h2
          exact h3 r (hSmem r hru hrv)
      dsimp only [a]
      by_cases hu : lo u ≤ i ∧ i ≤ hi u <;> by_cases hv : lo v ≤ j ∧ j ≤ hi v <;>
        simp [hiff, hu, hv, hij]
    · have hij' : ¬ (cnt b T u = i ∧ cnt b T v = j) := hij
      simp [hij, hij']
  intro i₁ i₂ j₁ j₂ h₁ h₂
  dsimp only
  rw [heq, heq, heq, heq]
  exact IntervalUrns.StronglyRayleighLadder.rr2_mul_row_col hbase (ha u) (ha v) i₁ i₂ j₁ j₂ h₁ h₂

theorem law_na {M n d : ℕ} {μ : Finset (Fin M) → ℝ} (hSR : IsHomogeneousSR d μ)
    (b : Fin M → Fin n) (k : Fin n) (lo hi : Fin n → ℕ) (hok : OkWin k lo hi)
    (I J : Finset (Fin n)) (hIJ : Disjoint I J) (f g : Counts n → ℝ)
    (hf : localTest I f) (hg : localTest J g) :
    negCovCounts d (law d μ b lo hi) f g := by
  refine count_law_NA_of_rr2
    (fun ν => ∃ lo hi : Fin n → ℕ, OkWin k lo hi ∧ ν = law d μ b lo hi) ?_ ?_ ?_ _
    ⟨lo, hi, hok, rfl⟩ I J hIJ f g hf hg
  · rintro _ ⟨lo, hi, _, rfl⟩ x _
    exact Finset.sum_nonneg fun T hT => by split_ifs; exacts [hSR.1 T hT, le_rfl]
  · rintro _ ⟨lo, hi, hok, rfl⟩ j t p
    refine ⟨fun r => if r = j ∧ p = true then max (lo r) (t.val + 1) else lo r,
      fun r => if r = j ∧ p = false then min (hi r) t.val else hi r, fun r hrk => ?_, ?_⟩
    · have h := hok r hrk
      dsimp only; split_ifs <;> omega
    · funext x
      have hiff : InWin (fun r => if r = j ∧ p = true then max (lo r) (t.val + 1) else lo r)
          (fun r => if r = j ∧ p = false then min (hi r) t.val else hi r) x ↔
          InWin lo hi x ∧ decide (t.val < x j) = p := by
        constructor
        · intro h
          refine ⟨fun r => ?_, ?_⟩
          · have := h r; dsimp only at this; split_ifs at this <;> omega
          · have := h j
            cases p <;> simp at this ⊢ <;> omega
        · rintro ⟨h, hp⟩ r
          have h1 := h r
          dsimp only
          by_cases hr : r = j
          · subst hr
            cases p <;> simp at hp ⊢ <;> omega
          · simp only [hr, false_and, ite_false]; exact h1
      unfold law
      by_cases hp : decide (t.val < x j) = p
      · simp only [hiff, hp, and_true, ite_true]
      · simp only [hiff, hp, and_false, ite_false, Finset.sum_const_zero]
  · rintro _ ⟨lo, hi, hok, rfl⟩ u v huv
    exact law_rr2 hSR b k lo hi hok u v huv

/-! ### Non-homogeneous laws -/

/-- Block counts of a word. -/
def wcnt {N n : ℕ} (b : Fin N → Fin n) (ω : Fin N → Bool) (r : Fin n) : ℕ :=
  (Finset.univ.filter fun x => ω x = true ∧ b x = r).card

lemma cnt_supp {N n : ℕ} (b : Fin N → Fin n) (ω : Fin N → Bool) :
    cnt b (supportOfBool ω) = wcnt b ω := by
  funext r
  unfold cnt wcnt fib supportOfBool
  congr 1; ext x; simp

/-- Blocks after homogenising: the added sites are singletons. -/
def hb {N n : ℕ} (b : Fin N → Fin n) : Fin (N + N) → Fin (n + N) :=
  Fin.addCases (fun x => Fin.castAdd N (b x)) (fun y => Fin.natAdd n y)

@[simp] lemma hb_left {N n : ℕ} (b : Fin N → Fin n) (x : Fin N) :
    hb b (Fin.castAdd N x) = Fin.castAdd N (b x) := Fin.addCases_left _
@[simp] lemma hb_right {N n : ℕ} (b : Fin N → Fin n) (y : Fin N) :
    hb b (Fin.natAdd N y) = Fin.natAdd n y := Fin.addCases_right _

lemma cnt_hb_left {N n : ℕ} (b : Fin N → Fin n) (T : Finset (Fin (N + N))) (r : Fin n) :
    cnt (hb b) T (Fin.castAdd N r) = cnt b (leftProj T) r := by
  have : fib (hb b) (Fin.castAdd N r) = (fib b r).image (Fin.castAdd N) := by
    ext x
    refine Fin.addCases (fun y => ?_) (fun y => ?_) x
    · simp
    · simp only [mem_fib, hb_right, Finset.mem_image]
      constructor
      · intro h; exact absurd (congrArg Fin.val h) (by simp; omega)
      · rintro ⟨z, _, h⟩; exact absurd (congrArg Fin.val h) (by simp; omega)
  unfold cnt
  rw [this, leftProj_inter_image_castAdd]

lemma card_fib_hb_left {N n : ℕ} (b : Fin N → Fin n) (r : Fin n) :
    (fib (hb b) (Fin.castAdd N r)).card = (fib b r).card := by
  have h := cnt_hb_left b Finset.univ r
  unfold cnt at h
  have h2 : leftProj (Finset.univ : Finset (Fin (N + N))) = Finset.univ := by
    ext x; simp [leftProj]
  rw [h2, Finset.univ_inter, Finset.univ_inter] at h
  exact h

lemma cnt_hb_right {N n : ℕ} (b : Fin N → Fin n) (T : Finset (Fin (N + N))) (y : Fin N) :
    cnt (hb b) T (Fin.natAdd n y) ≤ 1 := by
  have : fib (hb b) (Fin.natAdd n y) ⊆ {Fin.natAdd N y} := by
    intro x
    refine Fin.addCases (fun z => ?_) (fun z => ?_) x
    · intro h
      rw [mem_fib, hb_left] at h
      exact absurd (congrArg Fin.val h) (by simp; omega)
    · intro h
      rw [mem_fib, hb_right] at h
      have h' := congrArg Fin.val h
      simp only [Fin.val_natAdd] at h'
      rw [Finset.mem_singleton]
      ext; simp only [Fin.val_natAdd]; omega
  exact (Finset.card_le_card (Finset.inter_subset_right.trans this)).trans (by simp)

/-- **Negative association under windows, for a general strongly Rayleigh law.** -/
theorem word_na {N n : ℕ} {μ : (Fin N → Bool) → ℝ} (hSR : IsStronglyRayleigh N μ)
    (b : Fin N → Fin n) (k : Fin n) (lo hi : Fin n → ℕ) (hok : OkWin k lo hi)
    (I J : Finset (Fin n)) (hIJ : Disjoint I J) (f g : Counts n → ℝ)
    (hf : localTest I f) (hg : localTest J g) :
    (∑ ω, if InWin lo hi (wcnt b ω) then μ ω * (f (wcnt b ω) * g (wcnt b ω)) else 0) *
      (∑ ω, if InWin lo hi (wcnt b ω) then μ ω else 0) ≤
    (∑ ω, if InWin lo hi (wcnt b ω) then μ ω * f (wcnt b ω) else 0) *
      (∑ ω, if InWin lo hi (wcnt b ω) then μ ω * g (wcnt b ω) else 0) := by
  classical
  let lo' : Fin (n + N) → ℕ := Fin.addCases lo (fun _ => 0)
  let hi' : Fin (n + N) → ℕ := Fin.addCases hi (fun _ => 1)
  have hok' : OkWin (Fin.castAdd N k) lo' hi' := by
    intro r
    refine Fin.addCases (fun s hs => ?_) (fun s _ => ?_) r
    · simp only [lo', hi', Fin.addCases_left]; exact hok s fun h => hs (by rw [h])
    · simp [lo', hi']
  have hlift : ∀ (K : Finset (Fin n)) (F : Counts n → ℝ), localTest K F →
      localTest (K.map (Fin.castAddEmb N)) (fun x : Counts (n + N) => F fun r => x (Fin.castAdd N r)) := by
    intro K F hF
    refine ⟨fun x y hxy => hF.1 fun r => hxy _, fun x y hxy => hF.2 _ _ fun r hr => ?_⟩
    exact hxy _ (Finset.mem_map.mpr ⟨r, hr, rfl⟩)
  have hna := law_na (symHomog_isHomogeneousSR hSR) (hb b) (Fin.castAdd N k) lo' hi' hok' _ _
    ((Finset.disjoint_map (Fin.castAddEmb N)).mpr hIJ) _ _ (hlift I f hf) (hlift J g hg)
  have hwin : ∀ T, InWin lo' hi' (cnt (hb b) T) ↔ InWin lo hi (cnt b (leftProj T)) := by
    intro T
    constructor
    · intro h r
      have := h (Fin.castAdd N r)
      simpa only [lo', hi', Fin.addCases_left, cnt_hb_left] using this
    · intro h r
      refine Fin.addCases (fun s => ?_) (fun s => ?_) r
      · simp only [lo', hi', Fin.addCases_left, cnt_hb_left]; exact h s
      · simp only [lo', hi', Fin.addCases_right]; exact ⟨Nat.zero_le _, cnt_hb_right b T s⟩
  have hsum : ∀ h : Counts n → ℝ,
      (∑ x ∈ validCounts N (n + N), law N (symHomog μ) (hb b) lo' hi' x *
        h (fun r => x (Fin.castAdd N r))) =
      ∑ ω, if InWin lo hi (wcnt b ω) then μ ω * h (wcnt b ω) else 0 := by
    intro h
    rw [sum_law (d := N) (symHomog μ) (hb b) lo' hi' (fun x => h fun r => x (Fin.castAdd N r))]
    have h1 := sum_symHomog_left μ
      (fun S => if InWin lo hi (cnt b S) then h (cnt b S) else 0)
    simp only [cnt_supp, mul_ite, mul_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hc : (fun r => cnt (hb b) T (Fin.castAdd N r)) = cnt b (leftProj T) :=
      funext fun r => cnt_hb_left b T r
    simp only [hwin, hc]
  unfold negCovCounts at hna
  have e1 := hsum (fun x => f x * g x)
  have e2 := hsum (fun _ => 1)
  have e3 := hsum f
  have e4 := hsum g
  simp only [mul_one] at e2
  rw [← e1, ← e2, ← e3, ← e4]
  exact hna

/-- RR2 for two block counts of a general strongly Rayleigh law under windows. -/
theorem word_rr2 {N n : ℕ} {μ : (Fin N → Bool) → ℝ} (hSR : IsStronglyRayleigh N μ)
    (b : Fin N → Fin n) (u v : Fin n) (huv : u ≠ v) (g S : Finset (Fin n))
    (hu : u ∉ g) (hv : v ∉ g) (huS : u ∉ S) (hvS : v ∉ S) (hSg : Disjoint S g)
    (lo hi : Fin n → ℕ)
    (hw : (∀ s ∈ S, hi s ≤ lo s + 1) ∨ (g = ∅ ∧ ∃ k, ∀ s ∈ S, s ≠ k → hi s ≤ lo s + 1)) :
    RR2 (fun i j => ∑ ω, if (wcnt b ω u = i ∧ wcnt b ω v = j) ∧
      (∀ s ∈ S, lo s ≤ wcnt b ω s ∧ wcnt b ω s ≤ hi s) ∧
      (∀ r ∈ g, wcnt b ω r ≠ (fib b r).card) then μ ω else 0) := by
  classical
  have h : RR2 (table N (symHomog μ) (fun r => (fib b r).image (Fin.castAdd N)) u v S g lo hi) := by
    have hd : ∀ r s, r ≠ s → Disjoint ((fib b r).image (Fin.castAdd N))
        ((fib b s).image (Fin.castAdd N)) := fun r s hrs =>
      (Finset.disjoint_image (Fin.castAdd_injective N N)).mpr (fib_disjoint b r s hrs)
    rcases hw with hw | ⟨rfl, k, hw⟩
    · exact table_rr2 u v huv g hu hv lo hi S huS hvS hSg hw (symHomog_isHomogeneousSR hSR) _ hd
    · have h1 := table_rr2_one u v k huv lo hi (S.filter (· ≠ k)) (fun h => huS (Finset.mem_filter.mp h).1)
        (fun h => hvS (Finset.mem_filter.mp h).1) (S.filter (· = k))
        (fun r hr => Finset.mem_singleton.mpr (Finset.mem_filter.mp hr).2)
        (by
          rw [Finset.disjoint_left]; intro r hr hr'
          exact (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hr').2)
        (fun s hs => hw s (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2)
        (symHomog_isHomogeneousSR hSR) _ hd
      have h2 : S.filter (· ≠ k) ∪ S.filter (· = k) = S := by
        ext r; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      rwa [h2] at h1
  have hsubset : ∀ (T : Finset (Fin (N + N))) r,
      (fib b r).image (Fin.castAdd N) ⊆ T ↔ cnt b (leftProj T) r = (fib b r).card := by
    intro T r
    have h1 : (fib b r).image (Fin.castAdd N) ⊆ T ↔ fib b r ⊆ leftProj T := by
      simp [Finset.subset_iff, leftProj]
    rw [h1]
    unfold cnt
    constructor
    · intro h2; rw [Finset.inter_eq_right.mpr h2]
    · intro h2
      exact Finset.inter_eq_right.mp
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_right h2.ge)
  have heq : table N (symHomog μ) (fun r => (fib b r).image (Fin.castAdd N)) u v S g lo hi =
      fun i j => ∑ ω, if (wcnt b ω u = i ∧ wcnt b ω v = j) ∧
      (∀ s ∈ S, lo s ≤ wcnt b ω s ∧ wcnt b ω s ≤ hi s) ∧
      (∀ r ∈ g, wcnt b ω r ≠ (fib b r).card) then μ ω else 0 := by
    funext i j
    have h1 := sum_symHomog_left μ
      (fun T => if (cnt b T u = i ∧ cnt b T v = j) ∧
        (∀ s ∈ S, lo s ≤ cnt b T s ∧ cnt b T s ≤ hi s) ∧
        (∀ r ∈ g, cnt b T r ≠ (fib b r).card) then 1 else 0)
    simp only [cnt_supp, mul_ite, mul_one, mul_zero] at h1
    rw [← h1]
    unfold table
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [leftProj_inter_image_castAdd, hsubset, ne_eq]
    rfl
  rwa [heq] at h

end Trunc
