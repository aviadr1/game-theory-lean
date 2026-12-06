import PaperLib.Probability.Decision.BlackwellComparison

/-!
# PaperLib Integration Check: Blackwell Sufficiency & Controlled Channels

Verifies that `tools/paperlib` builds against prebuilt `PaperLib` caches and passes
`scripts/audit-proofs.lean` with standard axioms only (no `sorry`, no `@[megatheorem]` axioms).

Provides the basic garbling-domination preorder for sender-controlled monitoring channels
(`ControlledChannel.GarblingDominates`), connecting `PaperLib.Probability.Decision.BlackwellComparison`
to Pillar 2 of the bounded-rationality economic research program.
-/

open MeasureTheory ProbabilityTheory

namespace PaperLibResearch.BlackwellSmokeTest

/-- A partially sender-controlled monitoring technology on signal space `S`:
the truthful distribution may be chosen from a feasible set `truthful`, while the
defective/bluffing distribution is fixed at `defective`. -/
structure ControlledChannel (S : Type*) [MeasurableSpace S] where
  truthful : Set (Measure S)
  defective : Measure S

/-- Channel `C₁` garbling-dominates `C₂` if a single Markov kernel `G` maps `C₂`'s
defective distribution to `C₁`'s and sends every attainable truthful distribution of `C₂`
into `C₁`'s attainable set. -/
def ControlledChannel.GarblingDominates
    {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    (C₁ : ControlledChannel S₁) (C₂ : ControlledChannel S₂) : Prop :=
  ∃ G : Kernel S₂ S₁, IsMarkovKernel G ∧
    C₁.defective = C₂.defective.bind G ∧
    ∀ μ ∈ C₂.truthful, μ.bind G ∈ C₁.truthful

/-- Binary-state experiment induced by a fixed truthful distribution `μ` and defective
distribution `ν`. -/
noncomputable def binaryExperiment {S : Type*} [MeasurableSpace S]
    (μ ν : Measure S) : Kernel Bool S :=
  Kernel.ofFunOfCountable fun b => if b then μ else ν

/-- Any garbling `G` witnessing `C₁.GarblingDominates C₂` makes every choice `μ ∈ C₂.truthful`
Blackwell-sufficient for the re-targeted truthful choice `μ.bind G ∈ C₁.truthful`. -/
theorem controlled_garbling_blackwell_sufficient
    {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    {C₁ : ControlledChannel S₁} {C₂ : ControlledChannel S₂}
    (hdom : C₁.GarblingDominates C₂) :
    ∀ μ ∈ C₂.truthful, ∃ μ' ∈ C₁.truthful,
      IsBlackwellSufficient
        (binaryExperiment μ C₂.defective)
        (binaryExperiment μ' C₁.defective) := by
  rcases hdom with ⟨G, hG, hdef, htruth⟩
  intro μ hμ
  refine ⟨μ.bind G, htruth μ hμ, G, hG, ?_⟩
  ext b s hs
  cases b <;> simp [binaryExperiment, Kernel.ofFunOfCountable, Kernel.comp_apply, hdef]

/-- Consequently, under `C₁.GarblingDominates C₂`, for every decision space `Z` and every
truthful choice `μ ∈ C₂.truthful`, there is a re-targeted truthful choice `μ' ∈ C₁.truthful`
giving weakly higher minimax risk for the adversarial observer (i.e. weakly better security
value for the sender). -/
theorem controlled_garbling_minimax_risk_le
    {S₁ S₂ Z : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂] [MeasurableSpace Z]
    {C₁ : ControlledChannel S₁} {C₂ : ControlledChannel S₂}
    (hdom : C₁.GarblingDominates C₂) :
    ∀ μ ∈ C₂.truthful, ∃ μ' ∈ C₁.truthful,
      MinimaxRiskDominatesOn Z
        (binaryExperiment μ C₂.defective)
        (binaryExperiment μ' C₁.defective) := by
  intro μ hμ
  obtain ⟨μ', hμ', hsuff⟩ := controlled_garbling_blackwell_sufficient hdom μ hμ
  exact ⟨μ', hμ', hsuff.minimaxRiskDominatesOn Z⟩

end PaperLibResearch.BlackwellSmokeTest
