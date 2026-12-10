import Mathlib
import Submission.E101.Stationary.ErgComponentLaw

/-!
# Components over an ergodic factor

An ergodic base law has a single conull Borel set identifying it among
stationary probabilities. Almost every component of an extension still
projects to this **same law**, not merely to some ergodic base law.
-/

namespace E101.Stationary

open MeasureTheory MeasurableSpace Filter Set Function

variable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B]
  {μ : Measure X} {β : Measure B} {t y : X → X} {T Y : B → B}

/-- An invariant observable of a jointly ergodic system is a.e. constant. -/
theorem PairErgodic.ae_eq_const (h : PairErgodic t y μ) [CountablySeparated B] [Nonempty B]
    {f : X → B} (hf : Measurable f) (ht : f ∘ t =ᵐ[μ] f) (hy : f ∘ y =ᵐ[μ] f) :
    ∃ c, f =ᵐ[μ] const X c := by
  apply exists_eventuallyEq_const_of_forall_separating MeasurableSet
  intro U hU
  obtain h₀ | h₁ := h.trivial (f ⁻¹' U) (hf hU) (ht.preimage U) (hy.preimage U)
  · right
    simpa only [ae_iff, not_not] using! h₀
  · exact Or.inl (mem_ae_iff.2 h₁)

/-- A conull Borel set characterizing an ergodic law. No absolute continuity
between the comparison measure and `μ` is assumed. -/
theorem PairErgodic.exists_identifying_set [CountablyGenerated X] [IsProbabilityMeasure μ]
    (h : PairErgodic t y μ) : ∃ G : Set X, MeasurableSet G ∧ (∀ᵐ x ∂μ, x ∈ G) ∧
      ∀ (ρ : Measure X) [IsProbabilityMeasure ρ], PairInvariant t y ρ → (∀ᵐ x ∂ρ, x ∈ G) → ρ = μ := by
  let H := h.toPairInvariant
  obtain ⟨c, hc⟩ := h.ae_eq_const H.measurable_componentCode H.componentCode_time H.componentCode_space
  have hG : ∀ᵐ x ∂μ, x ∈ H.typicalFiber c := H.ae_commonGood.and hc
  refine ⟨_, H.measurableSet_typicalFiber c, hG, fun ρ _ hρ hg => ?_⟩
  simpa using H.eq_smul_of_typicalFiber hρ H hg hG

/-- An a.e. equivariant measurable map pushes a stationary law to a stationary law. -/
theorem PairInvariant.map_of_ae (h : PairInvariant t y μ) {π : X → B} (hπ : Measurable π)
    (hT : Measurable T) (hY : Measurable Y) (ht : π ∘ t =ᵐ[μ] T ∘ π) (hy : π ∘ y =ᵐ[μ] Y ∘ π) :
    PairInvariant T Y (μ.map π) := by
  have H {g : X → X} {G : B → B} (hg : MeasurePreserving g μ μ) (hm : Measurable G)
      (e : π ∘ g =ᵐ[μ] G ∘ π) : MeasurePreserving G (μ.map π) (μ.map π) := by
    refine ⟨hm, ?_⟩
    rw [Measure.map_map hm hπ, ← Measure.map_congr e, ← Measure.map_map hπ hg.measurable, hg.map_eq]
  exact ⟨H h.time hT ht, H h.space hY hy⟩

/-- Almost every component of an extension over an ergodic base has the
original base marginal. Equivariance of the factor map is required only a.e. -/
theorem PairInvariant.ae_component_factor [StandardBorelSpace X] [IsProbabilityMeasure μ]
    [CountablyGenerated B] [IsProbabilityMeasure β] (hμ : PairInvariant t y μ) (hβ : PairErgodic T Y β)
    {π : X → B} (hπ : MeasurePreserving π μ β) (ht : π ∘ t =ᵐ[μ] T ∘ π) (hy : π ∘ y =ᵐ[μ] Y ∘ π) :
    ∀ᵐ c ∂hμ.componentMix, MeasurePreserving π (hμ.componentKernel c) β := by
  obtain ⟨G, hGm, hG, identify⟩ := hβ.exists_identifying_set
  have hX : ∀ᵐ x ∂μ, π x ∈ G := hπ.quasiMeasurePreserving.tendsto_ae hG
  filter_upwards [hμ.ae_component_invariant, hμ.ae_component_of_ae hX,
    hμ.ae_component_of_ae ht, hμ.ae_component_of_ae hy] with c hc hGc htc hyc
  have := Measure.isProbabilityMeasure_map (μ := hμ.componentKernel c) hπ.measurable.aemeasurable
  exact ⟨hπ.measurable, identify _
    (hc.map_of_ae hπ.measurable hβ.time.measurable hβ.space.measurable htc hyc)
    ((ae_map_iff hπ.measurable.aemeasurable hGm).2 hGc)⟩

end E101.Stationary
