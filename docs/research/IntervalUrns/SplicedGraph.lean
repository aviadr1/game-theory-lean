module

public import research.IntervalUrns.StarContraction

@[expose] public section

namespace IntervalUrns.StarContraction

variable {V E P U : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype P] [Fintype U]
  [DecidableEq E] [DecidableEq P] [DecidableEq U]

/-- Every labeled edge has two distinguishable ends, even for a loop. -/
abbrev Edges (E V : Type) := E → Bool → V

def outgoing (G : Edges E V) (w : E → Bool) (z : V) : ℕ :=
  ∑ e, if G e (w e) = z then 1 else 0

def score (G : Edges E V) (a b : V → ℕ) : ℝ :=
  ∑ w : E → Bool, if ∀ z, a z ≤ outgoing G w z ∧ b z ≤ outgoing G (fun e => !(w e)) z then 1 else 0

abbrev Star (P U : Type) := P ⊕ P ⊕ U

def mark (o : P → Bool) (u : U → Bool) : Star P U → Bool :=
  Sum.elim o (Sum.elim (fun p => !(o p)) u)

def mask (o : P → Bool) (u : U → Bool) : Finset (Star P U) :=
  Finset.univ.filter fun e => mark o u e = true

omit [DecidableEq P] [DecidableEq U] in
private theorem count_mask (o : P → Bool) (u : U → Bool) :
    (mask o u).card = Fintype.card P + (Finset.univ.filter fun e => u e = true).card := by
  rw [mask,Finset.card_filter,Finset.card_filter]
  simp only [Star,Fintype.sum_sum_type,mark,Sum.elim_inl,Sum.elim_inr]
  rw [← Nat.add_assoc,← Finset.sum_add_distrib]
  have h (e) : (if o e = true then 1 else 0) + (if (!o e) = true then 1 else 0) = (1:ℕ) := by
    cases o e <;> decide
  change (∑ e : P, ((if o e = true then 1 else 0) + (if (!o e) = true then 1 else 0))) + _ = _
  simp_rw [h]
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
  rfl

def incident {I : Type} [Fintype I] [DecidableEq I] (v : I → V) (s : Finset I)
    (b : Bool) (z : V) : ℕ := ∑ e, if decide (e ∈ s) = b ∧ v e = z then 1 else 0

private def singles (v : U → V) (u : U → Bool) (b : Bool) (z : V) : ℕ :=
  ∑ e, if u e = b ∧ v e = z then 1 else 0

def paired (v : Star P U → V) : Edges P V :=
  fun p b => if b then v (.inr (.inl p)) else v (.inl p)

omit [Fintype V] in
private theorem incident_relabel {I : Type} [Fintype I] [DecidableEq I]
    (π : Equiv.Perm I) (v : I → V) (s : Finset I) (b : Bool) (z : V) :
    incident v (relabel π s) b z = incident (v ∘ π) s b z := by
  unfold incident
  rw [← Equiv.sum_comp π (fun e => if decide (e ∈ relabel π s) = b ∧ v e = z then (1:ℕ) else 0)]
  simp [relabel]

omit [Fintype V] in
private theorem incidence_split (v : Star P U → V) (o : P → Bool) (u : U → Bool) (b : Bool) (z : V) :
    incident v (mask o u) b z =
    outgoing (paired v) (fun p => if b then !(o p) else o p) z +
      singles (fun e => v (.inr (.inr e))) u b z := by
  have hm (e : Star P U) : decide (e ∈ mask o u) = mark o u e := by
    change decide (e ∈ Finset.univ.filter (fun i => mark o u i = true)) = _
    simp
  simp only [incident,outgoing,hm,Star,Fintype.sum_sum_type,mark,Sum.elim_inl,Sum.elim_inr,
    singles, ← Nat.add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rcases Bool.dichotomy (o p) with h | h <;> cases b <;> simp [paired,h]

omit [Fintype V] [DecidableEq U] in
private theorem singles_split (v : U → V) (u : U → Bool) (z : V) :
    singles v u false z + singles v u true z = singles v (fun _ => true) true z := by
  unfold singles
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  cases u e <;> simp

/-- Count the orientations of the other edges after the incident directions
are prescribed. True marks the ends directed out of the distinguished vertex. -/
def starScore {I : Type} [Fintype I] [DecidableEq I] (G : Edges E V) (x : V)
    (v : I → V) (a b : V → ℕ) (s : Finset I) : ℝ :=
  ∑ w : E → Bool, if ∀ z, z ≠ x → a z ≤ outgoing G w z + incident v s false z ∧
    b z ≤ outgoing G (fun e => !(w e)) z + incident v s true z then 1 else 0

private def reduce (x : V) (a d : V → ℕ) (z : V) := if z = x then 0 else a z-d z

def splice (G : Edges E V) (v : Star P U → V) : Edges (P ⊕ E) V := Sum.elim (paired v) G

private theorem contract_score (G : Edges E V) (x : V) (v : Star P U → V) (a b : V → ℕ)
    (π : Equiv.Perm (Star P U)) (u : U → Bool) :
    let v' := v ∘ π
    let tail := fun e => v' (.inr (.inr e))
    (∑ o, starScore G x v a b (relabel π (mask o u))) =
      score (splice G v') (reduce x a (singles tail u false)) (reduce x b (singles tail u true)) := by
  dsimp only
  unfold score
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow P E Bool).symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro o _
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  apply propext
  simp only [incident_relabel,incidence_split,Bool.false_eq_true,ite_false,ite_true]
  apply forall_congr'
  intro z
  by_cases hz : z=x
  · simp [hz,reduce]
  · simp only [hz,reduce,ite_false]
    have lengths (d : P ⊕ E → Bool) :
        outgoing (splice G (v ∘ π)) d z =
        outgoing (paired (v ∘ π)) (fun p => d (.inl p)) z + outgoing G (fun e => d (.inr e)) z := by
      unfold outgoing
      rw [Fintype.sum_sum_type]
      rfl
    simp only [lengths,Equiv.sumArrowEquivProdArrow_symm_apply_inl,
      Equiv.sumArrowEquivProdArrow_symm_apply_inr]
    have combine (A B C D F H R T : ℕ) :
        (z ≠ x → A ≤ C+(D+R) ∧ B ≤ F+(H+T)) ↔ A-R ≤ D+C ∧ B-T ≤ H+F := by
      constructor
      · intro h; have := h hz; omega
      · intro h _; omega
    exact combine ..

/-- Each paired complementary pair of bounds on the smaller graph satisfies the
hypotheses of Lemma 8, including when a forced contribution exceeds a demand. -/
private theorem clipped (a b r s L R T : ℕ) (hr : r ≤ a) (hs : s ≤ a) (ht : r+s ≤ a+b)
    (split : R+T=L) :
    r-R ≤ a ∧ s-T ≤ a ∧ (r-R)+(s-T) ≤ a+(b-L) := by omega

theorem compare_spliced {G : Edges E V} (x : V) (v : Star P U → V) (a b r s : V → ℕ)
    (bounds : ∀ z, r z ≤ a z ∧ s z ≤ a z ∧ r z+s z ≤ a z+b z) (u : U → Bool)
    (ih : ∀ π : Equiv.Perm (Star P U), ∀ A B R T : V → ℕ,
      (∀ z, R z ≤ A z ∧ T z ≤ A z ∧ R z+T z ≤ A z+B z) →
      score (splice G (v ∘ π)) A B ≤ score (splice G (v ∘ π)) R T) :
    (∑ h ∈ Finset.univ.powersetCard (Fintype.card P + Fintype.card U), starScore G x v a b h) ≤
    ∑ h ∈ Finset.univ.powersetCard (Fintype.card P +
      (Finset.univ.filter fun i => u i = true).card), starScore G x v r s h := by
  let k := (Finset.univ.filter fun i => u i = true).card
  have hk : k ≤ Fintype.card U := Finset.card_le_univ _
  apply compare_counts (fun o => mask o (fun _ : U => true)) (fun o => mask o u)
  · intro o; simp [count_mask]
  · intro o; exact count_mask o u
  · omega
  · simp only [Star,Fintype.card_sum]; omega
  · intro h; exact Finset.sum_nonneg fun w _ => by split <;> norm_num
  · intro π
    rw [contract_score,contract_score]
    apply ih
    intro z
    by_cases hz : z=x
    · simp [reduce,hz]
    · have h0 (v' : U → V) : singles v' (fun _ => true) false z = 0 := by simp [singles]
      simp only [reduce,hz,ite_false,h0,Nat.sub_zero]
      exact clipped _ _ _ _ _ _ _ (bounds z).1 (bounds z).2.1 (bounds z).2.2 (singles_split _ u z)

end IntervalUrns.StarContraction
