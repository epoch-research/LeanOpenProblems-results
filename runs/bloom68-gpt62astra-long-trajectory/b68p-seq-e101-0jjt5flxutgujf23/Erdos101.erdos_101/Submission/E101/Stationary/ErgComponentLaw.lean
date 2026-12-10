import Mathlib
import Submission.E101.Stationary.ErgComponentCode

/-!
# Standard Borel ergodic decomposition for a pair of maps

`hμ.componentKernel` is a Markov kernel, with barycenter `μ` under
`hμ.componentMix`. Almost every kernel value is a jointly ergodic law.
The maps need not be continuous (or even commute). The law being conditioned
is the joint law of `(componentCode x, x)`, not the null-event restriction to
a singleton label.
-/

namespace E101.Stationary

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped MeasureTheory ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X}

/-- Conditioning by an a.e.-invariant code preserves stationarity in almost
every fibre. The equality of conditional kernels has a *single* null set. -/
theorem ae_measurePreserving_condDistrib [IsFiniteMeasure μ] [Nonempty X]
    {C : Type*} [MeasurableSpace C] {code : X → C} (hcode : Measurable code)
    {T : X → X} (hT : MeasurePreserving T μ μ) (hinv : code ∘ T =ᵐ[μ] code) :
    ∀ᵐ c ∂μ.map code, MeasurePreserving T (condDistrib id code μ c) (condDistrib id code μ c) := by
  have h₁ := condDistrib_map (ν := μ) (f := T) (X := code) (Y := id)
    hcode.aemeasurable aemeasurable_id hT.aemeasurable
  simp only [hT.map_eq, Measure.map_congr hinv, condDistrib_congr_right hinv] at h₁
  have h₂ := condDistrib_comp (mβ := ‹MeasurableSpace C›) (μ := μ) (Y := id) code aemeasurable_id hT.measurable
  filter_upwards [h₁, h₂] with c hc hc'
  refine ⟨hT.measurable, ?_⟩
  rw [← Kernel.map_apply _ hT.measurable]
  exact hc'.symm.trans hc.symm

namespace PairInvariant

variable [IsProbabilityMeasure μ] {t y : X → X} (hμ : PairInvariant t y μ)

/-- Mixing law on the countable real code. -/
noncomputable def componentMix : Measure ComponentLabel := μ.map hμ.componentCode

instance : IsProbabilityMeasure hμ.componentMix :=
  Measure.isProbabilityMeasure_map hμ.measurable_componentCode.aemeasurable

/-- A measurable family of component laws. Off a conull set of labels only
the Markov property is asserted. -/
noncomputable def componentKernel : Kernel ComponentLabel X :=
  letI := nonempty_of_isProbabilityMeasure μ
  condDistrib id hμ.componentCode μ

instance : IsMarkovKernel hμ.componentKernel := by
  unfold componentKernel
  infer_instance

/-- Mixture identity (equality of measures on the whole Borel σ-algebra). -/
theorem componentKernel_barycenter : hμ.componentKernel ∘ₘ hμ.componentMix = μ := by
  have := nonempty_of_isProbabilityMeasure μ
  exact (condDistrib_comp_map hμ.measurable_componentCode.aemeasurable aemeasurable_id).trans Measure.map_id

/-- Transfer *any* conull predicate. Measurability of the predicate is not required. -/
theorem ae_component_of_ae {P : X → Prop} (hp : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ c ∂hμ.componentMix, ∀ᵐ x ∂hμ.componentKernel c, P x := by
  apply Measure.ae_ae_of_ae_comp
  rwa [hμ.componentKernel_barycenter]

/-- Disintegration is carried by its label and by the simultaneous good set. -/
theorem ae_component_typical : ∀ᵐ c ∂hμ.componentMix,
    ∀ᵐ x ∂hμ.componentKernel c, x ∈ hμ.typicalFiber c := by
  have := nonempty_of_isProbabilityMeasure μ
  have hΓ : ∀ᵐ p : ComponentLabel × X ∂hμ.componentMix ⊗ₘ hμ.componentKernel,
      hμ.componentCode p.2 = p.1 := by
    rw [componentMix, componentKernel, compProd_map_condDistrib aemeasurable_id]
    exact (ae_map_iff (hμ.measurable_componentCode.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (hμ.measurable_componentCode.comp measurable_snd) measurable_fst)).2
      (ae_of_all _ fun _ => rfl)
  filter_upwards [Measure.ae_ae_of_ae_compProd hΓ, hμ.ae_component_of_ae hμ.ae_commonGood]
    with c hc hg using hg.and hc

/-- The component, not just its barycenter, preserves each generator. -/
theorem ae_component_invariant :
    ∀ᵐ c ∂hμ.componentMix, PairInvariant t y (hμ.componentKernel c) := by
  have := nonempty_of_isProbabilityMeasure μ
  filter_upwards [ae_measurePreserving_condDistrib hμ.measurable_componentCode hμ.time hμ.componentCode_time,
    ae_measurePreserving_condDistrib hμ.measurable_componentCode hμ.space hμ.componentCode_space]
    with c ht hy using ⟨ht, hy⟩

/-- **Ergodic decomposition**. The quantifier over all invariant measurable
sets is inside the almost-everywhere quantifier over components. -/
theorem ae_component_ergodic : ∀ᵐ c ∂hμ.componentMix, PairErgodic t y (hμ.componentKernel c) := by
  filter_upwards [hμ.ae_component_invariant, hμ.ae_component_typical] with c hc hg using
    hμ.ergodic_of_typicalFiber hc hg

end PairInvariant
end E101.Stationary
