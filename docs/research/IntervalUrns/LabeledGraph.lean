module

public import research.IntervalUrns.SplicedGraph

@[expose] public section

namespace IntervalUrns.StarContraction

variable {E F V I : Type} [Fintype E] [Fintype F] [Fintype V] [DecidableEq V]
  [DecidableEq E] [DecidableEq F] [Fintype I] [DecidableEq I]

def turn (f b : Bool) := if f then !b else b

private theorem turn_turn (f b : Bool) : turn f (turn f b) = b := by cases f <;> cases b <;> rfl
private theorem turn_not (f b : Bool) : turn f (!b) = !(turn f b) := by cases f <;> cases b <;> rfl

/-- Renumbering edges and naming either endpoint first preserves every orientation count. -/
theorem score_congr (G : Edges E V) (G' : Edges F V) (e : F ≃ E) (flip : F → Bool)
    (ends : ∀ i b, G' i b = G (e i) (turn (flip i) b)) (a b : V → ℕ) :
    score G' a b = score G a b := by
  let T : (F → Bool) ≃ (E → Bool) := {
    toFun := fun o i => turn (flip (e.symm i)) (o (e.symm i))
    invFun := fun o i => turn (flip i) (o (e i))
    left_inv := fun o => by funext i; simp [turn_turn]
    right_inv := fun o => by funext i; simp [turn_turn] }
  have out (o : F → Bool) (z) : outgoing G' o z = outgoing G (T o) z := by
    unfold outgoing
    rw [← Equiv.sum_comp e (fun i => if G i (T o i) = z then (1:ℕ) else 0)]
    simp [T,ends]
  have neg (o : F → Bool) : T (fun i => !(o i)) = fun i => !(T o i) := by funext i; simp [T,turn_not]
  unfold score
  rw [← Equiv.sum_comp T (fun o => if ∀ z, a z ≤ outgoing G o z ∧ b z ≤ outgoing G (fun i => !(o i)) z then (1:ℝ) else 0)]
  apply Finset.sum_congr rfl
  intro o _
  simp only [out,neg]

def starGraph (G : Edges E V) (x : V) (v : I → V) : Edges (I ⊕ E) V :=
  Sum.elim (fun i b => if b then x else v i) G

private def asMask : (I → Bool) ≃ Finset I where
  toFun w := Finset.univ.filter fun i => w i = true
  invFun s i := decide (i ∈ s)
  left_inv w := by funext i; simp
  right_inv s := by ext i; simp

private theorem mask_compl (s : Finset I) : (∑ e : I, if e ∉ s then 1 else 0) = Fintype.card I - s.card := by
  rw [← Finset.sum_filter]
  have h : (Finset.univ.filter fun e => e ∉ s) = sᶜ := by ext; simp
  simp [h,Finset.card_compl]

/-- At a saturated vertex, fixing the set of outgoing incident edges leaves
only the other vertices' bounds to check. -/
theorem sum_star (G : Edges E V) (x : V) (v : I → V) (a b : V → ℕ)
    (hv : ∀ i, v i ≠ x) (hG : ∀ i t, G i t ≠ x) (sat : a x + b x = Fintype.card I) :
    score (starGraph G x v) a b = ∑ s ∈ Finset.univ.powersetCard (a x), starScore G x v a b s := by
  let e := (Equiv.sumArrowEquivProdArrow I E Bool).trans (Equiv.prodCongr asMask (Equiv.refl _))
  unfold score
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have degree (s : Finset I) (w : E → Bool) (k : Bool) (z : V) :
      outgoing (starGraph G x v) (fun i => turn k (e.symm (s,w) i)) z =
      if z=x then (if k then Fintype.card I-s.card else s.card) else
        outgoing G (fun i => turn k (w i)) z + incident v s k z := by
    unfold outgoing
    rw [Fintype.sum_sum_type]
    have h₁ (i) : e.symm (s,w) (.inl i) = decide (i ∈ s) := rfl
    have h₂ (i) : e.symm (s,w) (.inr i) = w i := rfl
    simp only [h₁,h₂,starGraph,Sum.elim_inl,Sum.elim_inr]
    by_cases hz : z=x
    · subst z
      simp only [ite_true,hG, ite_false,Finset.sum_const_zero,Nat.add_zero]
      cases k
      · simp [turn,hv]
      · simpa [turn,hv,apply_ite] using mask_compl s
    · rw [ite_eq_right hz, Nat.add_comm]
      congr 1
      unfold incident
      apply Finset.sum_congr rfl
      intro i _
      by_cases hs : i ∈ s <;> cases k <;> simp [hs,turn,Ne.symm hz]
  have Q (s : Finset I) (w : E → Bool) :
      (∀ z, a z ≤ outgoing (starGraph G x v) (e.symm (s,w)) z ∧
        b z ≤ outgoing (starGraph G x v) (fun i => !(e.symm (s,w) i)) z) ↔
      (s.card=a x ∧ ∀ z, z ≠ x → a z ≤ outgoing G w z + incident v s false z ∧
        b z ≤ outgoing G (fun i => !(w i)) z + incident v s true z) := by
    have F := degree s w false
    have B := degree s w true
    simp only [turn, Bool.false_eq_true,ite_false,ite_true] at F B
    simp only [F,B]
    have hs := Finset.card_le_univ s
    constructor
    · intro h
      have hh := h x
      simp only [ite_true] at hh
      exact ⟨by omega, fun z hz => by simpa [hz] using h z⟩
    · rintro ⟨he,h⟩ z
      by_cases hz : z=x
      · simp [hz]; omega
      · simpa [hz] using h z hz
  have C : Finset.univ.powersetCard (a x) = Finset.univ.filter (fun s : Finset I => s.card=a x) := by
    ext s; simp
  rw [C,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : s.card = a x
  · simp only [Q,h,true_and,ite_true,starScore]
  · simp only [Q,h,false_and,ite_false,Finset.sum_const_zero]

end IntervalUrns.StarContraction
