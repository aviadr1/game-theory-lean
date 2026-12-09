import research.IntervalUrns.StronglyRayleighGoldmanBK
import research.IntervalUrns.StronglyRayleighSynthesis
import research.IntervalUrns.StronglyRayleighFamiliesGoldmanBK

/-!
# Goldman's conjecture in Goldman's own form

`StronglyRayleighGoldmanBK.sr_goldman_cond_ineq_all_k` states the conditional inequality as a
product of four masses of events of the form "no set of the family is contained in `ω`". This
file restates it in the two forms that appear in Goldman's papers, and specialises them to real
Gram determinantal measures and to uniform spanning trees.

* `sr_goldman_conjecture` is the conjecture as stated in Goldman's note on the BK inequality
  (arXiv:1905.03579, Conjecture 1) and in arXiv:2005.12824, inequality (I-8):
  `P(A ⊄ ω | Aₙ ⊄ ω, A' ⊄ ω for A' ∈ ℱ) ≤ P(A ⊄ ω | A' ⊄ ω for A' ∈ ℱ)`.
* `sr_goldman_containment_form` is the equivalent form (I-10) of arXiv:2005.12824:
  given that no set of `ℱ` is contained in `ω`, the events `A ⊆ ω` and `B ⊆ ω` are negatively
  correlated.
* `detGram_goldman_conjecture` and `detGram_goldman_containment_form` are the same statements
  for the measure `T ↦ det(B_T)²` on the `d`-subsets `T` of the columns of a real `d × N` matrix
  `B` of rank `d`. When the rows of `B` are orthonormal this is the determinantal process of
  Goldman's papers. The BK inequality for these measures is
  `StronglyRayleighFamiliesGoldmanBK.detGram_bk_disjoint_sets_all_k`.
* `ust_goldman_conjecture` is Goldman's form for the uniform spanning tree of a finite connected
  graph, using `StronglyRayleighFamiliesGoldmanBK.ust_isStronglyRayleigh`.
-/

namespace IntervalUrns.GoldmanConjectureForms

open scoped BigOperators
open IntervalUrns.MobiusRayleighContraction
open IntervalUrns.StronglyRayleighGoldmanBK
open IntervalUrns.StronglyRayleighApplicationsPF2
open IntervalUrns.StronglyRayleighSynthesis
open IntervalUrns.StronglyRayleighFamiliesGoldmanBK

/-- Adding a set `A` to the family removes the mass of the configurations that contain `A`. -/
lemma evMass_avoidAll_insert {n : ℕ} (μ : (Fin n → Bool) → ℝ) (A : Finset (Fin n))
    (ℱ : Finset (Finset (Fin n))) :
    evMass μ (avoidAll (insert A ℱ)) =
      evMass μ (avoidAll ℱ) - evMass μ (fun ω => subsetIn A ω ∧ avoidAll ℱ ω) := by
  unfold evMass
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have h : avoidAll (insert A ℱ) ω ↔ ¬subsetIn A ω ∧ avoidAll ℱ ω := by
    unfold avoidAll
    rw [Finset.forall_mem_insert]
  by_cases hA : subsetIn A ω <;> by_cases hF : avoidAll ℱ ω <;> simp [h, hA, hF]

/-- The same identity inside the event `A ⊆ ω`. -/
lemma evMass_subsetIn_avoidAll_insert {n : ℕ} (μ : (Fin n → Bool) → ℝ) (A B : Finset (Fin n))
    (ℱ : Finset (Finset (Fin n))) :
    evMass μ (fun ω => subsetIn A ω ∧ avoidAll (insert B ℱ) ω) =
      evMass μ (fun ω => subsetIn A ω ∧ avoidAll ℱ ω) -
        evMass μ (fun ω => subsetIn A ω ∧ subsetIn B ω ∧ avoidAll ℱ ω) := by
  unfold evMass
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have h : avoidAll (insert B ℱ) ω ↔ ¬subsetIn B ω ∧ avoidAll ℱ ω := by
    unfold avoidAll
    rw [Finset.forall_mem_insert]
  by_cases hA : subsetIn A ω <;> by_cases hB : subsetIn B ω <;> by_cases hF : avoidAll ℱ ω <;>
    simp [h, hA, hB, hF]

/-- **Goldman's conjecture, form (I-10), for every strongly Rayleigh measure.** Given that no set
of a pairwise disjoint family `ℱ` is contained in `ω`, the events `A ⊆ ω` and `B ⊆ ω` are
negatively correlated, for disjoint `A`, `B` that are disjoint from every set of `ℱ`. -/
theorem sr_goldman_containment_form {n : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ) {A B : Finset (Fin n)} (hAB : Disjoint A B)
    {ℱ : Finset (Finset (Fin n))} (hdisj : PairwiseDisjointFam ℱ) (hne : ∀ C ∈ ℱ, C.Nonempty)
    (hAF : ∀ C ∈ ℱ, Disjoint A C) (hBF : ∀ C ∈ ℱ, Disjoint B C) :
    evMass μ (fun ω => subsetIn A ω ∧ subsetIn B ω ∧ avoidAll ℱ ω) * evMass μ (avoidAll ℱ) ≤
      evMass μ (fun ω => subsetIn A ω ∧ avoidAll ℱ ω) *
        evMass μ (fun ω => subsetIn B ω ∧ avoidAll ℱ ω) := by
  have h := sr_goldman_cond_ineq_all_k hSR hAB hdisj hne hAF hBF
  rw [evMass_avoidAll_insert μ A (insert B ℱ), evMass_avoidAll_insert μ B ℱ,
    evMass_subsetIn_avoidAll_insert μ A B ℱ, evMass_avoidAll_insert μ A ℱ] at h
  nlinarith [h]

/-- **Goldman's conjecture, as stated by Goldman, for every strongly Rayleigh measure.**
For pairwise disjoint nonempty sets `ℱ` and disjoint sets `A`, `Aₙ` that are disjoint from them,
`P(A ⊄ ω | Aₙ ⊄ ω and no set of ℱ is contained in ω) ≤ P(A ⊄ ω | no set of ℱ is contained in ω)`.
The hypothesis `hpos` says that the first conditioning event has positive mass. -/
theorem sr_goldman_conjecture {n : ℕ} {μ : (Fin n → Bool) → ℝ}
    (hSR : IsStronglyRayleigh n μ) {A Aₙ : Finset (Fin n)} (hAAₙ : Disjoint A Aₙ)
    {ℱ : Finset (Finset (Fin n))} (hdisj : PairwiseDisjointFam ℱ) (hne : ∀ C ∈ ℱ, C.Nonempty)
    (hAF : ∀ C ∈ ℱ, Disjoint A C) (hAₙF : ∀ C ∈ ℱ, Disjoint Aₙ C)
    (hpos : 0 < evMass μ (avoidAll (insert Aₙ ℱ))) :
    evMass μ (avoidAll (insert A (insert Aₙ ℱ))) / evMass μ (avoidAll (insert Aₙ ℱ)) ≤
      evMass μ (avoidAll (insert A ℱ)) / evMass μ (avoidAll ℱ) := by
  have hmono : evMass μ (avoidAll (insert Aₙ ℱ)) ≤ evMass μ (avoidAll ℱ) :=
    evMass_mono hSR.1 fun ω hω C hC => hω C (Finset.mem_insert_of_mem hC)
  have hZ : 0 < evMass μ (avoidAll ℱ) := lt_of_lt_of_le hpos hmono
  rw [div_le_div_iff₀ hpos hZ]
  exact sr_goldman_cond_ineq_all_k hSR hAAₙ hdisj hne hAF hAₙF

/-- **Goldman's conjecture for real Gram determinantal measures**, in the form of
arXiv:1905.03579, Conjecture 1. The measure gives a `d`-subset `T` of the columns of `B` the
weight `det(B_T)²`. -/
theorem detGram_goldman_conjecture {d N : ℕ} (B : Matrix (Fin d) (Fin N) ℝ)
    (hfull : ∃ (T₀ : Finset (Fin N)) (hT₀ : T₀.card = d),
      (B.submatrix id (fun r => (T₀.orderIsoOfFin hT₀ r : Fin N))).det ≠ 0)
    {A Aₙ : Finset (Fin N)} (hAAₙ : Disjoint A Aₙ)
    {ℱ : Finset (Finset (Fin N))} (hdisj : PairwiseDisjointFam ℱ) (hne : ∀ C ∈ ℱ, C.Nonempty)
    (hAF : ∀ C ∈ ℱ, Disjoint A C) (hAₙF : ∀ C ∈ ℱ, Disjoint Aₙ C)
    (hpos : 0 < evMass (toBoolMeasure d (detGramMeasure B)) (avoidAll (insert Aₙ ℱ))) :
    evMass (toBoolMeasure d (detGramMeasure B)) (avoidAll (insert A (insert Aₙ ℱ))) /
        evMass (toBoolMeasure d (detGramMeasure B)) (avoidAll (insert Aₙ ℱ)) ≤
      evMass (toBoolMeasure d (detGramMeasure B)) (avoidAll (insert A ℱ)) /
        evMass (toBoolMeasure d (detGramMeasure B)) (avoidAll ℱ) :=
  sr_goldman_conjecture (detGram_isStronglyRayleigh B hfull) hAAₙ hdisj hne hAF hAₙF hpos

/-- **Goldman's conjecture for real Gram determinantal measures**, in the form (I-10) of
arXiv:2005.12824. -/
theorem detGram_goldman_containment_form {d N : ℕ} (B : Matrix (Fin d) (Fin N) ℝ)
    (hfull : ∃ (T₀ : Finset (Fin N)) (hT₀ : T₀.card = d),
      (B.submatrix id (fun r => (T₀.orderIsoOfFin hT₀ r : Fin N))).det ≠ 0)
    {A A' : Finset (Fin N)} (hAA' : Disjoint A A')
    {ℱ : Finset (Finset (Fin N))} (hdisj : PairwiseDisjointFam ℱ) (hne : ∀ C ∈ ℱ, C.Nonempty)
    (hAF : ∀ C ∈ ℱ, Disjoint A C) (hA'F : ∀ C ∈ ℱ, Disjoint A' C) :
    evMass (toBoolMeasure d (detGramMeasure B))
          (fun ω => subsetIn A ω ∧ subsetIn A' ω ∧ avoidAll ℱ ω) *
        evMass (toBoolMeasure d (detGramMeasure B)) (avoidAll ℱ) ≤
      evMass (toBoolMeasure d (detGramMeasure B)) (fun ω => subsetIn A ω ∧ avoidAll ℱ ω) *
        evMass (toBoolMeasure d (detGramMeasure B)) (fun ω => subsetIn A' ω ∧ avoidAll ℱ ω) :=
  sr_goldman_containment_form (detGram_isStronglyRayleigh B hfull) hAA' hdisj hne hAF hA'F

/-- **Goldman's conjecture for uniform spanning trees**, in Goldman's form: for the uniform
measure on the spanning trees of a finite connected graph (`ustMeasure`, defined through the
reduced incidence matrix), conditioning on `Aₙ ⊄ T` makes `A ⊄ T` less likely. -/
theorem ust_goldman_conjecture {v m : ℕ} (edges : Fin m → Fin (v + 1) × Fin (v + 1))
    (hconn : ∃ (T₀ : Finset (Fin m)) (hT₀ : T₀.card = v),
      ((reducedIncidence edges).submatrix id (fun r => (T₀.orderIsoOfFin hT₀ r : Fin m))).det ≠ 0)
    {A Aₙ : Finset (Fin m)} (hAAₙ : Disjoint A Aₙ)
    {ℱ : Finset (Finset (Fin m))} (hdisj : PairwiseDisjointFam ℱ) (hne : ∀ C ∈ ℱ, C.Nonempty)
    (hAF : ∀ C ∈ ℱ, Disjoint A C) (hAₙF : ∀ C ∈ ℱ, Disjoint Aₙ C)
    (hpos : 0 < evMass (ustMeasure edges) (avoidAll (insert Aₙ ℱ))) :
    evMass (ustMeasure edges) (avoidAll (insert A (insert Aₙ ℱ))) /
        evMass (ustMeasure edges) (avoidAll (insert Aₙ ℱ)) ≤
      evMass (ustMeasure edges) (avoidAll (insert A ℱ)) / evMass (ustMeasure edges) (avoidAll ℱ) :=
  sr_goldman_conjecture (ust_isStronglyRayleigh edges hconn) hAAₙ hdisj hne hAF hAₙF hpos

end IntervalUrns.GoldmanConjectureForms
