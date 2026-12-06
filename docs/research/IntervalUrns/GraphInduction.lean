module

public import research.IntervalUrns.LabeledGraph

@[expose] public section

namespace IntervalUrns.StarContraction

variable {E V L : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [Fintype L] [DecidableEq L]

def Bounds (G : Edges E V) : Prop := ∀ a b r s : V → ℕ,
  (∀ z, r z ≤ a z ∧ s z ≤ a z ∧ r z+s z ≤ a z+b z) → score G a b ≤ score G r s

private def loops (G : Edges E V) (x : V) : Edges (L ⊕ E) V := Sum.elim (fun _ _ => x) G

private def removeLoops (x : V) (k : ℕ) (a : V → ℕ) (z : V) := if z=x then a z-k else a z

private theorem score_loops (G : Edges E V) (x : V) (a b : V → ℕ) :
    score (loops (L := L) G x) a b =
      (Fintype.card (L → Bool) : ℝ) * score G (removeLoops x (Fintype.card L) a)
        (removeLoops x (Fintype.card L) b) := by
  unfold score
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow L E Bool).symm,Fintype.sum_prod_type]
  have H (o : L ⊕ E → Bool) (z : V) : outgoing (loops G x) o z =
      (if z=x then Fintype.card L else 0) + outgoing G (fun e => o (.inr e)) z := by
    unfold outgoing
    rw [Fintype.sum_sum_type]
    by_cases hz : z=x <;> simp [loops,hz,Ne.symm]
    exact (Finset.card_filter ..).symm
  simp only [H,Equiv.sumArrowEquivProdArrow_symm_apply_inr,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro o _
  congr 1
  apply propext
  apply forall_congr'
  intro z
  have q (A B K F H : ℕ) : (A ≤ K+F ∧ B ≤ K+H) ↔ A-K ≤ F ∧ B-K ≤ H := by omega
  by_cases hz : z=x
  · simpa only [removeLoops,hz,ite_true] using q (a x) (b x) (Fintype.card L) (outgoing G o x) (outgoing G (fun i => !(o i)) x)
  · simp only [hz,removeLoops,ite_false,zero_add]

private def incidentTo (G : Edges E V) (x : V) (e : E) := G e true=x ∨ G e false=x
private instance (G : Edges E V) (x : V) (e : E) : Decidable (incidentTo G x e) :=
  inferInstanceAs (Decidable (_ ∨ _))

private def totalDegree (G : Edges E V) (z : V) :=
  outgoing G (fun _ => false) z + outgoing G (fun _ => true) z

omit [DecidableEq E] [Fintype V] in
private theorem conserved (G : Edges E V) (w : E → Bool) (z : V) :
    outgoing G w z + outgoing G (fun i => !(w i)) z = totalDegree G z := by
  simp only [totalDegree,outgoing,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases Bool.dichotomy (w i) with h | h <;> simp [h,add_comm]

omit [DecidableEq E] [Fintype V] in
private theorem degree_size (G : Edges E V) (x : V) (nl : ∀ e, G e false ≠ G e true) :
    Fintype.card {i // incidentTo G x i} = totalDegree G x := by
  rw [Fintype.card_subtype]
  simp only [Finset.card_filter,totalDegree,outgoing,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have := nl i
  by_cases h : G i true=x <;> by_cases k : G i false=x <;> simp_all [incidentTo]

private theorem count_initial {N k : ℕ} (h : k ≤ N) :
    (Finset.univ.filter fun i : Fin N => decide (i.val < k) = true).card = k := by
  rw [Finset.card_filter,Fin.sum_univ_eq_sum_range (fun i => if decide (i < k) = true then (1:ℕ) else 0)]
  simp only [decide_eq_true_eq]
  rw [← Finset.sum_filter]
  have H : ((Finset.range N).filter fun t => t < k) = Finset.range k := by ext t; simp; omega
  simp [H]

private theorem saturated_step {n} (G : Edges E (Fin n)) (nl : ∀ e, G e false ≠ G e true)
    (ih : ∀ (F : Type) [Fintype F] [DecidableEq F], Fintype.card F < Fintype.card E →
      ∀ G' : Edges F (Fin n), Bounds G')
    (a b r s : Counts n) (br : ∀ j, r j ≤ a j ∧ s j ≤ a j ∧ r j+s j = a j+b j)
    (x : Fin n) (pos : 0 < totalDegree G x) (sat : a x+b x = totalDegree G x) :
    score G a b ≤ score G r s := by
  classical
  let I := {e // incidentTo G x e}
  let H := {e // ¬incidentTo G x e}
  let entry : I ⊕ H ≃ E := Equiv.sumCompl (incidentTo G x)
  let rest : Edges H (Fin n) := fun e => G e.val
  let neighbor : I → Fin n := fun i => if G i.val true=x then G i.val false else G i.val true
  let flip : I ⊕ H → Bool := Sum.elim (fun i => decide (G i.val true ≠ x)) (fun _ => false)
  have orient : ∀ i t, starGraph rest x neighbor i t = G (entry i) (turn (flip i) t) := by
    rintro (i|e) t
    · have h : G i.val true=x ∨ G i.val false=x := i.property
      change (if t then x else neighbor i) = G i.val (turn (decide (G i.val true ≠ x)) t)
      by_cases h' : G i.val true=x <;> cases t <;> simp_all [turn,neighbor]
    · cases t <;> rfl
  have neigh i : neighbor i ≠ x := by
    have := nl i.val
    by_cases h : G i.val true=x <;> simp_all [neighbor]
  have away (e : H) (t : Bool) : rest e t ≠ x := by
    have h : ¬(G e.val true=x ∨ G e.val false=x) := e.property
    cases t <;> simp_all [rest]
  have dI : Fintype.card I = totalDegree G x := degree_size G x nl
  have dE := Fintype.card_congr entry
  rw [Fintype.card_sum] at dE
  have hx := br x
  let P := Fin (b x)
  let U := Fin (a x-b x)
  have dstar : Fintype.card (Star P U) = Fintype.card I := by
    simp only [Star,P,U,Fintype.card_sum,Fintype.card_fin]; omega
  let order : Star P U ≃ I := Fintype.equivOfCardEq dstar
  let v := neighbor ∘ order
  let total := Equiv.sumCongr order (Equiv.refl H)
  have reorganize (A B : Counts n) :
      score (starGraph rest x v) A B = score G A B := by
    apply Eq.trans _ (score_congr G _ entry flip orient A B)
    apply score_congr _ _ total (fun _ => false)
    rintro (i|e) t <;> rfl
  let u := fun i : U => decide (i.val < r x-b x)
  have dmark : (Finset.univ.filter fun i : U => u i = true).card = r x-b x :=
    count_initial (by omega)
  rw [← reorganize a b, ← reorganize r s]
  rw [sum_star rest x v a b (fun i => neigh _) away (by omega),
    sum_star rest x v r s (fun i => neigh _) away (by omega)]
  have QA : Fintype.card P + Fintype.card U = a x := by simp [P,U]; omega
  have QR : Fintype.card P + (Finset.univ.filter fun i => u i = true).card = r x := by
    rw [dmark]; simp [P]; omega
  suffices hh : (∑ h ∈ Finset.univ.powersetCard (Fintype.card P + Fintype.card U), starScore rest x v a b h) ≤
      ∑ h ∈ Finset.univ.powersetCard (Fintype.card P + (Finset.univ.filter fun i => u i=true).card),
        starScore rest x v r s h by simpa only [QA,QR] using hh
  apply compare_spliced x v a b r s (fun z => ⟨(br z).1,(br z).2.1,(br z).2.2.le⟩) u
  intro π
  apply ih
  simp only [Fintype.card_sum,P,Fintype.card_fin]
  omega

private theorem loop_step {n} (G : Edges E (Fin n)) (e : E) (loop : G e false = G e true)
    (ih : ∀ (F : Type) [Fintype F] [DecidableEq F], Fintype.card F < Fintype.card E →
      ∀ G' : Edges F (Fin n), Bounds G') : Bounds G := by
  classical
  let L := {i : E // i=e}
  let H := {i : E // i≠e}
  let en : L ⊕ H ≃ E := Equiv.sumCompl (· = e)
  let rest : Edges H (Fin n) := fun i => G i.val
  let x := G e true
  have reorder (A B : Counts n) : score (loops (L := L) rest x) A B = score G A B := by
    apply score_congr _ _ en (fun _ => false)
    rintro (i|j) t
    · change x = G i.val t
      rw [i.property]; cases t <;> simp [x,loop]
    · rfl
  have d := Fintype.card_congr en
  rw [Fintype.card_sum] at d
  let key : L := ⟨e,rfl⟩
  have pos : 0 < Fintype.card L := @Fintype.card_pos _ _ ⟨key⟩
  intro a b r s h
  rw [← reorder a b,← reorder r s,score_loops,score_loops]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply ih H (by omega) rest
  intro z
  by_cases hz : z=x
  · subst z; have := h x; simp only [removeLoops,ite_true]; omega
  · simpa only [removeLoops,hz,ite_false] using h z

/-- Kahn–Neiman's degree-bound comparison for any finite labeled multigraph,
counting the two orientations of a loop separately. -/
theorem graph_comparison {n} (G : Edges E (Fin n)) : Bounds G := by
  have H (N : ℕ) : ∀ (F : Type) [Fintype F] [DecidableEq F], Fintype.card F = N →
      ∀ G' : Edges F (Fin n), Bounds G' := by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro F _ _ eq G'
      have next (T : Type) [Fintype T] [DecidableEq T] (lt : Fintype.card T < Fintype.card F) :
          ∀ Q : Edges T (Fin n), Bounds Q := ih _ (eq ▸ lt) T rfl
      by_cases loop : ∃ e, G' e false = G' e true
      · obtain ⟨e,he⟩ := loop
        exact loop_step G' e he next
      have nl : ∀ e, G' e false ≠ G' e true := fun e he => loop ⟨e,he⟩
      let D : DegreeLaw (F → Bool) n := {
        outCount := outgoing G'
        inCount := fun w => outgoing G' (fun e => !(w e))
        degree := totalDegree G'
        conserved := conserved G' }
      have W (a b : Counts n) : D.weight a b = score G' a b := by
        unfold DegreeLaw.weight score
        apply Finset.sum_congr rfl
        intro o _
        simp only [D]
        split <;> simp_all
      have proof : D.saturated := by
        rintro a b r s br _ ⟨x,pos,sat⟩
        rw [W,W]
        exact saturated_step G' nl next a b r s br x pos sat
      intro a b r s h
      rw [← W,← W]
      exact D.comparison proof a b r s h
  exact H _ E rfl G

end IntervalUrns.StarContraction
