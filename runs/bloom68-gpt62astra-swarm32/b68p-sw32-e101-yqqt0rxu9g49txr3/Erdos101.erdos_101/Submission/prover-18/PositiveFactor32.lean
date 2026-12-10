import Submission.ErgodicDecomp32

/-! # Positive-event ergodic components over an exact ergodic marginal

Countable group; all actions stay on their original carrier types.  No absolute continuity
of a component with respect to the original law is asserted. A factor is only required to
intertwine almost everywhere for each group element.  The single auxiliary a.e. predicate
may incorporate any countable family and need not itself be measurable.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Erdos101.PositiveFactor
open Decomp
noncomputable section

section Mul
variable {G Y X : Type*} [Group G] [Countable G] [MeasurableSpace Y] [MeasurableSpace X]
  [MulAction G Y] [MulAction G X] [MeasurableSpace.CountablyGenerated X]
  {ν : Measure Y} {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicSMul G X μ]

/-- Typical invariant components preserve the exact ergodic base marginal even when the
factor formula is only a.e.  In particular, the formula transfers to the components by
**second-level disintegration**, not by false absolute continuity of every component. -/
theorem ae_map_eq {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    (K : Kernel Z Y) [IsMarkovKernel K] (hmix : ⇑K ∘ₘ ρ = ν)
    (hstat : ∀ᵐ z ∂ρ, ∀ g : G, MeasurePreserving (g • · : Y → Y) (K z) (K z))
    (hT : ∀ g : G, MeasurePreserving (g • · : X → X) μ μ)
    {π : Y → X} (hp : MeasurePreserving π ν μ)
    (he : ∀ g : G, ∀ᵐ y ∂ν, π (g • y) = g • π y) :
    ∀ᵐ z ∂ρ, (K z).map π = μ := by
  let : IsMarkovKernel (K.map π) := Kernel.IsMarkovKernel.map K hp.measurable
  have hm : ⇑(K.map π) ∘ₘ ρ = μ := by
    rw [← Measure.map_comp _ _ hp.measurable, hmix, hp.map_eq]
  have ho := Measure.ae_ae_of_ae_comp (hmix.symm ▸ ae_all_iff.mpr he)
  have hpres : ∀ᵐ z ∂ρ, ∀ g : G, MeasurePreserving (g • · : X → X) ((K.map π) z) ((K.map π) z) := by
    filter_upwards [ho, hstat] with z hz hs g
    rw [Kernel.map_apply K hp.measurable]
    refine ⟨(hT g).measurable, ?_⟩
    rw [Measure.map_map (hT g).measurable hp.measurable,
      Measure.map_congr (hz.mono fun y hy => (hy g).symm : (g • · : X → X) ∘ π =ᵐ[K z] π ∘ (g • · : Y → Y)),
      ← Measure.map_map hp.measurable (hs g).measurable, (hs g).map_eq]
  simpa only [Kernel.map_apply K hp.measurable] using ae_eq_of_ergodic_mixture hT (K.map π) hm hpres

theorem exists_positive_mul [IsProbabilityMeasure ν] [StandardBorelSpace Y]
    (hS : ∀ g : G, MeasurePreserving (g • · : Y → Y) ν ν)
    (hT : ∀ g : G, MeasurePreserving (g • · : X → X) μ μ)
    {π : Y → X} (hp : MeasurePreserving π ν μ) (he : ∀ g : G, ∀ᵐ y ∂ν, π (g • y) = g • π y)
    {H : Y → Prop} (hH : ∀ᵐ y ∂ν, H y) {E : Set Y} (me : MeasurableSet E) (hE : 0 < ν E) :
    ∃ ν' : Measure Y, IsProbabilityMeasure ν' ∧ ErgodicSMul G Y ν' ∧
      (∀ g : G, MeasurePreserving (g • · : Y → Y) ν' ν') ∧ MeasurePreserving π ν' μ ∧
      (∀ g : G, ∀ᵐ y ∂ν', π (g • y) = g • π y) ∧ (∀ᵐ y ∂ν', H y) ∧ 0 < ν' E := by
  have : Nonempty Y := nonempty_of_isProbabilityMeasure ν
  obtain ⟨F, _, _, hm, hz⟩ := ergodic_decomposition hS
  let K := condDistrib id F ν
  have hp' := ae_map_eq K hm (hz.mono fun _ h => h.2.1) hT hp he
  have hs' := Measure.ae_ae_of_ae_comp (hm.symm ▸ (hH.and (ae_all_iff.mpr he)))
  obtain ⟨z, ⟨h₁, h₂, h₃⟩, hpos⟩ := exists_positive_component K hm me hE.ne' (hz.and (hp'.and hs'))
  refine ⟨K z, inferInstance, h₁.1, h₁.2.1, ⟨hp.measurable, h₂⟩, ?_, h₃.mono (fun _ h => h.1), pos_iff_ne_zero.mpr hpos⟩
  exact fun g => h₃.mono fun _ h => h.2 g

end Mul

section Add
variable {Γ Y X : Type*} [AddGroup Γ] [Countable Γ] [MeasurableSpace Y] [MeasurableSpace X]
  [AddAction Γ Y] [AddAction Γ X] [StandardBorelSpace Y] [MeasurableSpace.CountablyGenerated X]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [ErgodicVAdd Γ X μ]

/-- The chosen component lives on the original strict extension space. -/
structure Choice (Γ Y X : Type*) [AddGroup Γ] [MeasurableSpace Y] [MeasurableSpace X]
    [AddAction Γ Y] [AddAction Γ X] (π : Y → X) (μ : Measure X) where
  law : Measure Y
  probability : IsProbabilityMeasure law
  ergodic : ErgodicVAdd Γ Y law
  preserving : ∀ g : Γ, MeasurePreserving (g +ᵥ · : Y → Y) law law
  projects : MeasurePreserving π law μ
  intertwines : ∀ g : Γ, ∀ᵐ y ∂law, π (g +ᵥ y) = g +ᵥ π y

attribute [instance] Choice.probability Choice.ergodic

/-- Exact-marginal, positive-witness selector for a countable additive group.  On the
same one measure we can test arbitrary a.e. conditions, as well as the Borel event E. -/
theorem choose (hS : ∀ g : Γ, MeasurePreserving (g +ᵥ · : Y → Y) ν ν)
    (hT : ∀ g : Γ, MeasurePreserving (g +ᵥ · : X → X) μ μ)
    {π : Y → X} (hp : MeasurePreserving π ν μ) (he : ∀ g : Γ, ∀ᵐ y ∂ν, π (g +ᵥ y) = g +ᵥ π y)
    {H : Y → Prop} (hH : ∀ᵐ y ∂ν, H y) {E : Set Y} (me : MeasurableSet E) (hE : 0 < ν E) :
    ∃ C : Choice Γ Y X π μ, (∀ᵐ y ∂C.law, H y) ∧ 0 < C.law E := by
  let G := Multiplicative Γ
  let : Countable G := ‹Countable Γ›
  let : SMulInvariantMeasure G X μ := ⟨fun g _ h => (hT g.toAdd).measure_preimage h.nullMeasurableSet⟩
  let : ErgodicSMul G X μ := ⟨ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq (G := Γ)⟩
  obtain ⟨ν', hprob, hErg, hstat, hproj, hin, hH', hE'⟩ :=
    exists_positive_mul (G := G) hS hT hp he hH me hE
  let : VAddInvariantMeasure Γ Y ν' := ⟨fun g _ hb => (hstat (.ofAdd g)).measure_preimage hb.nullMeasurableSet⟩
  exact ⟨⟨ν',hprob,⟨hErg.aeconst_of_forall_preimage_smul_ae_eq⟩,hstat,hproj,hin⟩,hH',hE'⟩

end Add
end
end Erdos101.PositiveFactor
