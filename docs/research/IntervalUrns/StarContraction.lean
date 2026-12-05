module

public import research.IntervalUrns.OrientationBounds
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace IntervalUrns

namespace StarContraction

variable {E : Type*} [Fintype E] [DecidableEq E]

def relabel (π : Equiv.Perm E) (s : Finset E) := s.map π.toEmbedding

private theorem transitive {s t : Finset E} (h : s.card = t.card) :
    ∃ π : Equiv.Perm E, relabel π s = t := by
  classical
  have hc : sᶜ.card = tᶜ.card := by simp [Finset.card_compl,h]
  let e := Finset.equivOfCardEq h
  let f := Finset.equivOfCardEq hc
  let es : (s ⊕ ↥(sᶜ)) ≃ E := (Equiv.sumCongr (Equiv.refl _) <|
    Equiv.subtypeEquivRight (fun x => Finset.mem_compl)).trans (Equiv.sumCompl (· ∈ s))
  let et : (t ⊕ ↥(tᶜ)) ≃ E := (Equiv.sumCongr (Equiv.refl _) <|
    Equiv.subtypeEquivRight (fun x => Finset.mem_compl)).trans (Equiv.sumCompl (· ∈ t))
  let π := es.symm.trans ((Equiv.sumCongr e f).trans et)
  have he (x : s) : π x = (e x).val := by
    have H : es (Sum.inl x) = x.val := rfl
    conv_lhs => rw [← H]
    simp only [π,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  refine ⟨π,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    exact (he ⟨y,hy⟩) ▸ (e ⟨y,hy⟩).property
  · intro hx
    let y := e.symm ⟨x,hx⟩
    exact Finset.mem_map.mpr ⟨y.val,y.property,(he y).trans (congrArg Subtype.val (e.apply_symm_apply _))⟩

private theorem orbit_constant (f : Finset E → ℝ) {s t : Finset E} (h : s.card=t.card) :
    (∑ π : Equiv.Perm E, f (relabel π s)) = ∑ π : Equiv.Perm E, f (relabel π t) := by
  obtain ⟨g,rfl⟩ := transitive h
  let e : Equiv.Perm (Equiv.Perm E) := {
    toFun := fun π => g.trans π
    invFun := fun π => g.symm.trans π
    left_inv := fun π => by ext; simp
    right_inv := fun π => by ext; simp }
  symm
  calc
    _ = ∑ π : Equiv.Perm E, f (relabel (e π) s) := by
      apply Finset.sum_congr rfl
      intro π _
      unfold relabel
      rw [Finset.map_map]
      congr 2
    _ = _ := Equiv.sum_comp e (fun π => f (relabel π s))

omit [DecidableEq E] in
private theorem sum_level_relabel (π : Equiv.Perm E) (f : Finset E → ℝ) (k : ℕ) :
    (∑ s ∈ Finset.univ.powersetCard k, f (relabel π s)) =
      ∑ s ∈ Finset.univ.powersetCard k, f s := by
  apply Finset.sum_bij (fun s _ => relabel π s)
  · intro s hs
    simpa [relabel] using (Finset.mem_powersetCard.mp hs).2
  · intro s _ t _ h
    exact Finset.map_injective _ h
  · intro t ht
    refine ⟨relabel π.symm t, ?_, ?_⟩
    · simpa [relabel] using (Finset.mem_powersetCard.mp ht).2
    · ext x; simp [relabel]
  · intros; rfl

private theorem orbit_sum (f : Finset E → ℝ) (s : Finset E) :
    ((Fintype.card E).choose s.card : ℝ) * (∑ π : Equiv.Perm E, f (relabel π s)) =
      (Fintype.card (Equiv.Perm E) : ℝ) * ∑ z ∈ Finset.univ.powersetCard s.card, f z := by
  let T := (Finset.univ : Finset E).powersetCard s.card
  calc
    _ = ∑ _z ∈ T, ∑ π : Equiv.Perm E, f (relabel π s) := by simp [T,nsmul_eq_mul]
    _ = ∑ z ∈ T, ∑ π : Equiv.Perm E, f (relabel π z) := Finset.sum_congr rfl fun z hz =>
      orbit_constant f (Finset.mem_powersetCard.mp hz).2.symm
    _ = _ := by
      rw [Finset.sum_comm]
      simp [T,sum_level_relabel,nsmul_eq_mul]

/-- At a saturated vertex, average a local contraction over all relabelings of
the incident edges. Each orientation of a prescribed outdegree appears equally
often. This is the double count in equations (25)–(27) of Kahn–Neiman, in a
form which accepts any collection of paired-edge templates. -/
theorem compare_levels {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (L R : Ω → Finset E) (α ρ : ℕ) (hl : ∀ o, (L o).card=α) (hr : ∀ o, (R o).card=ρ)
    (f g : Finset E → ℝ)
    (localBound : ∀ π : Equiv.Perm E, (∑ o, f (relabel π (L o))) ≤ ∑ o, g (relabel π (R o))) :
    ((Fintype.card E).choose ρ : ℝ) * (∑ s ∈ Finset.univ.powersetCard α, f s) ≤
      ((Fintype.card E).choose α : ℝ) * ∑ s ∈ Finset.univ.powersetCard ρ, g s := by
  have orbit (F : Finset E → ℝ) (T : Ω → Finset E) (k : ℕ) (hk : ∀ o, (T o).card=k) :
      ((Fintype.card E).choose k : ℝ) * (∑ π : Equiv.Perm E, ∑ o, F (relabel π (T o))) =
      ((Fintype.card Ω : ℝ) * Fintype.card (Equiv.Perm E)) * ∑ s ∈ Finset.univ.powersetCard k, F s := by
    rw [Finset.sum_comm,Finset.mul_sum]
    have H o := orbit_sum F (T o)
    simp only [hk] at H
    simp [H,nsmul_eq_mul,mul_assoc]
  have H := Finset.sum_le_sum (fun π (_ : π ∈ Finset.univ) => localBound π)
  have pos : 0 < (Fintype.card Ω : ℝ) * Fintype.card (Equiv.Perm E) :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  apply (mul_le_mul_iff_right₀ pos).mp
  calc
    _ = ((Fintype.card E).choose ρ : ℝ) *
        (((Fintype.card E).choose α : ℝ) * (∑ π : Equiv.Perm E, ∑ o, f (relabel π (L o)))) := by
      rw [orbit f L α hl]; ring
    _ ≤ ((Fintype.card E).choose α : ℝ) *
        (((Fintype.card E).choose ρ : ℝ) * (∑ π : Equiv.Perm E, ∑ o, g (relabel π (R o)))) := by
      rw [mul_left_comm]; gcongr
    _ = _ := by rw [orbit g R ρ hr]; ring

/-- Moving a prescribed outdegree toward the middle enlarges its level. -/
theorem level_size_le (d α ρ : ℕ) (fits : α ≤ d) (hi : ρ ≤ α) (lo : d-ρ ≤ α) :
    d.choose α ≤ d.choose ρ := by
  have H (a b : ℕ) (hab : a ≤ b) (hb : b ≤ d/2) : d.choose a ≤ d.choose b := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k h ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  rw [← Nat.choose_symm fits]
  by_cases h : ρ ≤ d/2
  · exact H _ _ (by omega) h
  · rw [← Nat.choose_symm (show ρ ≤ d by omega)]
    exact H _ _ (by omega) (by omega)

/-- The unnormalized orientation count also increases when the right outdegree
lies between the two prescribed left degrees. -/
theorem compare_counts {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (L R : Ω → Finset E) (α ρ : ℕ) (hl : ∀ o, (L o).card=α) (hr : ∀ o, (R o).card=ρ)
    (hi : ρ ≤ α) (lo : Fintype.card E-ρ ≤ α)
    (f g : Finset E → ℝ) (hn : ∀ s, 0 ≤ g s)
    (contract : ∀ π : Equiv.Perm E, (∑ o, f (relabel π (L o))) ≤ ∑ o, g (relabel π (R o))) :
    (∑ s ∈ Finset.univ.powersetCard α, f s) ≤ ∑ s ∈ Finset.univ.powersetCard ρ, g s := by
  obtain ⟨o⟩ := ‹Nonempty Ω›
  have fits : α ≤ Fintype.card E := hl o ▸ Finset.card_le_univ (L o)
  have hp : (0:ℝ) < (Fintype.card E).choose ρ := by exact_mod_cast Nat.choose_pos (hi.trans fits)
  apply (mul_le_mul_iff_right₀ hp).mp
  apply (compare_levels L R α ρ hl hr f g contract).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast level_size_le _ _ _ fits hi lo)
    (Finset.sum_nonneg fun s _ => hn s)

end StarContraction

end IntervalUrns
