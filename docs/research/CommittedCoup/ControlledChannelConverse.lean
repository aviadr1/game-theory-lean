module

public import research.CommittedCoup.ControlledChannel
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

set_option linter.deprecated false

/-! # The converse of the pointwise controlled-channel theorem (Conjecture 2A, one shot)

`ControlledChannel.secures_pointwise` shows that a kernel for each truthful law of technology 2
lets technology 1 secure whatever technology 2 secures.  This file proves the converse.

If technology 1 secures at least what technology 2 secures in every one-shot decision problem,
and the attainable truthful laws `T₁` of technology 1 form a compact convex set, then for every
truthful law `τ` of technology 2 there is a Markov kernel `G` with `G f₂ = f₁` and `G τ ∈ T₁`.

Proof.  Suppose not for some `τ`.  The garblings `(G τ, G f₂)` of technology 2's experiment form a
compact convex set `K`, and `T₁ × {f₁}` is compact convex and disjoint from `K`, so a linear
functional `F = ⟨a, ·⟩ + ⟨b, ·⟩` separates them strictly.  Take the decision problem whose actions
are the signals of technology 1, with the sender's payoff `-a` after a true claim and `-b` after a
false one.  Technology 2 secures `-max_K F` through `τ`.  Technology 1 secures strictly less, since
the receiver may answer each signal by itself, which gives the sender `-F(τ₁, f₁)` for the
technology-1 law `τ₁`.  Only `T₁` has to be convex and compact; `T₂` is arbitrary. -/

namespace CommittedCoup.ControlledChannel

open Set

variable {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]

set_option linter.unusedSectionVars false

/-- The Markov kernels from `S₂` to `S₁`. -/
def kernels (S₂ S₁ : Type*) [Fintype S₁] : Set (S₂ → S₁ → ℝ) :=
  Set.pi univ fun _ => stdSimplex ℝ S₁

theorem mem_kernels {G : S₂ → S₁ → ℝ} :
    G ∈ kernels S₂ S₁ ↔ (∀ s₂ s₁, 0 ≤ G s₂ s₁) ∧ ∀ s₂, ∑ s₁, G s₂ s₁ = 1 := by
  simp only [kernels, mem_pi, mem_univ, true_implies, stdSimplex, mem_setOf_eq]
  exact ⟨fun h => ⟨fun s₂ s₁ => (h s₂).1 s₁, fun s₂ => (h s₂).2⟩,
    fun h s₂ => ⟨fun s₁ => h.1 s₂ s₁, h.2 s₂⟩⟩

/-- The pair of garbled laws produced by a kernel. -/
def garble (τ : S₂ → ℝ) (f : S₂ → ℝ) (G : S₂ → S₁ → ℝ) : (S₁ → ℝ) × (S₁ → ℝ) :=
  (push G τ, push G f)

theorem continuous_push (μ : S₂ → ℝ) : Continuous fun G : S₂ → S₁ → ℝ => push G μ :=
  continuous_pi fun s₁ => by unfold push; fun_prop

theorem isCompact_garblings (τ f : S₂ → ℝ) :
    IsCompact (garble (S₁ := S₁) τ f '' kernels S₂ S₁) := by
  refine IsCompact.image (isCompact_univ_pi fun _ => isCompact_stdSimplex ℝ S₁) ?_
  exact (continuous_push τ).prodMk (continuous_push f)

theorem convex_garblings (τ f : S₂ → ℝ) :
    Convex ℝ (garble (S₁ := S₁) τ f '' kernels S₂ S₁) := by
  rintro _ ⟨G₁, h₁, rfl⟩ _ ⟨G₂, h₂, rfl⟩ a b ha hb hab
  have hc : Convex ℝ (kernels S₂ S₁) := convex_pi fun _ _ => convex_stdSimplex ℝ S₁
  refine ⟨a • G₁ + b • G₂, hc h₁ h₂ ha hb hab, ?_⟩
  have key : ∀ μ : S₂ → ℝ, push (a • G₁ + b • G₂) μ = a • push G₁ μ + b • push G₂ μ := by
    intro μ; funext s₁
    simp [push, Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  ext s <;> simp [garble, key]

variable [DecidableEq S₁]

/-- A continuous linear functional on pairs of laws is `⟨a, x⟩ + ⟨b, y⟩`. -/
theorem functional_eq (L : ((S₁ → ℝ) × (S₁ → ℝ)) →L[ℝ] ℝ) (x y : S₁ → ℝ) :
    L (x, y) = ∑ s, x s * L (Pi.single s 1, 0) + ∑ s, y s * L (0, Pi.single s 1) := by
  have hx : (x, y) = ∑ s, x s • ((Pi.single s 1 : S₁ → ℝ), (0 : S₁ → ℝ)) +
      ∑ s, y s • ((0 : S₁ → ℝ), (Pi.single s 1 : S₁ → ℝ)) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [hx, map_add, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- The decision problem read off a functional: the actions are technology 1's signals and the
sender's payoff is minus the functional. -/
def problem (a b : S₁ → ℝ) : Bool → S₁ → ℝ := fun x s => if x then -a s else -b s

theorem payoff_problem {S : Type*} [Fintype S] (L : ((S₁ → ℝ) × (S₁ → ℝ)) →L[ℝ] ℝ)
    (τ f : S → ℝ) (d : S → S₁ → ℝ) :
    payoff (problem (fun s => L (Pi.single s 1, 0)) (fun s => L (0, Pi.single s 1)))
        (fun _ => 1) τ f d = -L (push d τ, push d f) := by
  rw [functional_eq, sum_push, sum_push]
  simp only [payoff, problem, if_true, Bool.false_eq_true, if_false, one_mul]
  simp only [mul_neg, Finset.sum_neg_distrib]
  ring

/-- **Converse of the pointwise theorem.**  If technology 1 secures at least what technology 2
secures in every one-shot decision problem (with technology 1's signals as the actions), and
technology 1's truthful laws `T₁` are compact and convex, then every truthful law of technology 2
has a kernel that sends the bluff law to `f₁` and the truthful law into `T₁`.  `T₂` may be any set. -/
theorem only_if_pointwise
    (T₁ : Set (S₁ → ℝ)) (hconv : Convex ℝ T₁) (hcomp : IsCompact T₁)
    (T₂ : Set (S₂ → ℝ)) (f₁ : S₁ → ℝ) (f₂ : S₂ → ℝ)
    (hdom : ∀ (u : Bool → S₁ → ℝ) (π : Bool → ℝ) (v : ℝ),
      (∃ τ₂ ∈ T₂, ∀ d' : S₂ → S₁ → ℝ, IsRule d' → v ≤ payoff u π τ₂ f₂ d') →
      ∃ τ₁ ∈ T₁, ∀ d : S₁ → S₁ → ℝ, IsRule d → v ≤ payoff u π τ₁ f₁ d) :
    ∀ τ ∈ T₂, ∃ G : S₂ → S₁ → ℝ, (∀ s₂ s₁, 0 ≤ G s₂ s₁) ∧ (∀ s₂, ∑ s₁, G s₂ s₁ = 1) ∧
      push G f₂ = f₁ ∧ push G τ ∈ T₁ := by
  intro τ hτ
  by_contra hno
  push Not at hno
  have hdisj : Disjoint (garble τ f₂ '' kernels S₂ S₁) (T₁ ×ˢ {f₁}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨G, hG, rfl⟩ ⟨h1, h2⟩
    rw [mem_kernels] at hG
    exact hno G hG.1 hG.2 (by simpa [garble] using h2) h1
  obtain ⟨L, c, e, hK, hce, hB⟩ := geometric_hahn_banach_compact_closed
    (convex_garblings τ f₂) (isCompact_garblings τ f₂)
    (hconv.prod (convex_singleton f₁)) (hcomp.prod isCompact_singleton).isClosed hdisj
  have h2 : ∃ τ₂ ∈ T₂, ∀ d' : S₂ → S₁ → ℝ, IsRule d' →
      -c ≤ payoff (problem (fun s => L (Pi.single s 1, 0)) (fun s => L (0, Pi.single s 1)))
        (fun _ => 1) τ₂ f₂ d' := by
    refine ⟨τ, hτ, fun d' hd' => ?_⟩
    rw [payoff_problem]
    have := hK _ ⟨d', mem_kernels.2 ⟨hd'.1, hd'.2⟩, rfl⟩
    simp only [garble] at this
    linarith
  obtain ⟨τ₁, h1, hd⟩ := hdom _ _ _ h2
  have hid : IsRule (fun s a : S₁ => if s = a then (1 : ℝ) else 0) := by
    refine ⟨fun s a => by dsimp only; split_ifs <;> norm_num, fun s => by simp⟩
  have := hd _ hid
  rw [payoff_problem] at this
  have hpush : ∀ μ : S₁ → ℝ, push (fun s a : S₁ => if s = a then (1 : ℝ) else 0) μ = μ := by
    intro μ; funext s; simp [push]
  rw [hpush, hpush] at this
  have hb := hB (τ₁, f₁) ⟨h1, rfl⟩
  linarith

/-- **One-shot Conjecture 2A, in its per-law form, as an equivalence.**  For technologies with finite
signal sets and a compact convex set `T₁` of truthful laws for technology 1: technology 1 secures at
least what technology 2 secures in every decision problem (with technology 1's signals as actions;
the other direction holds for every action set) exactly when every truthful law of technology 2 has
a kernel that sends the bluff law to `f₁` and the law into `T₁`. -/
theorem one_shot_iff
    (T₁ : Set (S₁ → ℝ)) (hconv : Convex ℝ T₁) (hcomp : IsCompact T₁)
    (T₂ : Set (S₂ → ℝ)) (f₁ : S₁ → ℝ) (f₂ : S₂ → ℝ) :
    (∀ τ ∈ T₂, ∃ G : S₂ → S₁ → ℝ, (∀ s₂ s₁, 0 ≤ G s₂ s₁) ∧ (∀ s₂, ∑ s₁, G s₂ s₁ = 1) ∧
      push G f₂ = f₁ ∧ push G τ ∈ T₁) ↔
    ∀ (u : Bool → S₁ → ℝ) (π : Bool → ℝ) (v : ℝ),
      (∃ τ₂ ∈ T₂, ∀ d' : S₂ → S₁ → ℝ, IsRule d' → v ≤ payoff u π τ₂ f₂ d') →
      ∃ τ₁ ∈ T₁, ∀ d : S₁ → S₁ → ℝ, IsRule d → v ≤ payoff u π τ₁ f₁ d :=
  ⟨fun hK u π v h2 => secures_pointwise T₁ T₂ f₁ f₂ hK u π v h2,
   fun hdom => only_if_pointwise T₁ hconv hcomp T₂ f₁ f₂ hdom⟩

end CommittedCoup.ControlledChannel
