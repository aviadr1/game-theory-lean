import PaperLib.Probability.Decision.BlackwellComparison
import PaperLibResearch.BlackwellSmokeTest

/-!
# Pillar 2: the per-law dominance condition is Blackwell–Sherman–Stein, one law at a time

`ProgramProgress.md` shows that Conjecture 2A's single-kernel "only if" is false and states the
corrected condition: for every truthful law `τ ∈ T₂` there is a Markov kernel `G` with
`G f₂ = f₁` and `G τ ∈ T₁`. This file ties that condition to DeepMind's finite
Blackwell–Sherman–Stein theorem (`PaperLib`), so that for one law it is *equivalent* to
Bayes-risk dominance in every decision problem, not only sufficient.

What remains open for 2A is the exchange of quantifiers between "there is a truthful law of
technology 1 that dominates `τ`" and "in every decision problem some truthful law of
technology 1 does": `perLaw_iff_exists_bayesRisk` below states the first form; the second is
the sender's security value, which is what the conjecture is about.
-/

open MeasureTheory ProbabilityTheory

namespace PaperLibResearch.PerLawDominance

open BlackwellSmokeTest

/-- The same notion as `ControlledChannel.GarblingDominates` with the kernel allowed to depend on
the truthful law. -/
def PerLawDominates {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    (C₁ : ControlledChannel S₁) (C₂ : ControlledChannel S₂) : Prop :=
  ∀ μ ∈ C₂.truthful, ∃ μ' ∈ C₁.truthful, ∃ G : Kernel S₂ S₁, IsMarkovKernel G ∧
    C₁.defective = C₂.defective.bind G ∧ μ' = μ.bind G

/-- One kernel for the whole truthful set implies a kernel for each law. -/
theorem garbling_imp_perLaw {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    {C₁ : ControlledChannel S₁} {C₂ : ControlledChannel S₂}
    (h : C₁.GarblingDominates C₂) : PerLawDominates C₁ C₂ := by
  obtain ⟨G, hG, hdef, htruth⟩ := h
  exact fun μ hμ => ⟨μ.bind G, htruth μ hμ, G, hG, hdef, rfl⟩

variable {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]

/-- A kernel from truthful/bluff to a signal exists exactly when the two garbling equations hold. -/
theorem sufficient_iff_kernel (μ₂ ν₂ : Measure S₂) (μ₁ ν₁ : Measure S₁) :
    IsBlackwellSufficient (binaryExperiment μ₂ ν₂) (binaryExperiment μ₁ ν₁) ↔
      ∃ G : Kernel S₂ S₁, IsMarkovKernel G ∧ ν₁ = ν₂.bind G ∧ μ₁ = μ₂.bind G := by
  constructor
  · rintro ⟨G, hG, h⟩
    refine ⟨G, hG, ?_, ?_⟩
    · have := congrArg (fun K => K false) h
      simpa [binaryExperiment, Kernel.ofFunOfCountable, Kernel.comp_apply] using this
    · have := congrArg (fun K => K true) h
      simpa [binaryExperiment, Kernel.ofFunOfCountable, Kernel.comp_apply] using this
  · rintro ⟨G, hG, hν, hμ⟩
    refine ⟨G, hG, ?_⟩
    ext b s hs
    cases b <;> simp [binaryExperiment, Kernel.ofFunOfCountable, Kernel.comp_apply, hν, hμ]


section Finite

universe u

variable {T₁ : Type u} {T₂ : Type*}
  [MeasurableSpace T₁] [DiscreteMeasurableSpace T₁] [Finite T₁] [Nonempty T₁]
  [MeasurableSpace T₂] [DiscreteMeasurableSpace T₂] [Finite T₂]

instance binaryExperiment_markov {S : Type*} [MeasurableSpace S] (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : IsMarkovKernel (binaryExperiment μ ν) :=
  ⟨fun b => by cases b <;> simpa [binaryExperiment, Kernel.ofFunOfCountable] using ‹_›⟩

/-- **For one truthful law the kernel condition is necessary and sufficient.** On finite signal
spaces, a Markov kernel `G` with `G ν₂ = ν₁` and `G μ₂ = μ₁` exists exactly when experiment 2
Bayes-risk dominates experiment 1 in every decision problem. -/
theorem kernel_iff_bayesRisk (μ₂ ν₂ : Measure T₂) (μ₁ ν₁ : Measure T₁)
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂]
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁] :
    (∃ G : Kernel T₂ T₁, IsMarkovKernel G ∧ ν₁ = ν₂.bind G ∧ μ₁ = μ₂.bind G) ↔
      ∀ (Z : Type u) [MeasurableSpace Z],
        BayesRiskDominatesOn Z (binaryExperiment μ₂ ν₂) (binaryExperiment μ₁ ν₁) := by
  rw [← sufficient_iff_kernel]
  exact isBlackwellSufficient_iff_forall_bayesRiskDominatesOn_finite _ _

/-- The per-law condition is "for each truthful law of technology 2, some truthful law of
technology 1 Bayes-risk dominates it in every decision problem". The sender's security value
asks for the reverse order (in every decision problem, some law of technology 1), and that
exchange of quantifiers is the open content of Conjecture 2A. -/
theorem perLaw_iff_exists_bayesRisk (C₁ : ControlledChannel T₁) (C₂ : ControlledChannel T₂)
    [IsProbabilityMeasure C₁.defective] [IsProbabilityMeasure C₂.defective]
    (h₁ : ∀ μ ∈ C₁.truthful, IsProbabilityMeasure μ)
    (h₂ : ∀ μ ∈ C₂.truthful, IsProbabilityMeasure μ) :
    PerLawDominates C₁ C₂ ↔
      ∀ μ ∈ C₂.truthful, ∃ μ' ∈ C₁.truthful, ∀ (Z : Type u) [MeasurableSpace Z],
        BayesRiskDominatesOn Z (binaryExperiment μ C₂.defective)
          (binaryExperiment μ' C₁.defective) := by
  unfold PerLawDominates
  refine forall_congr' fun μ => forall_congr' fun hμ => exists_congr fun μ' =>
    and_congr_right fun hμ' => ?_
  have := h₂ μ hμ
  have := h₁ μ' hμ'
  rw [← kernel_iff_bayesRisk]

end Finite

end PaperLibResearch.PerLawDominance
