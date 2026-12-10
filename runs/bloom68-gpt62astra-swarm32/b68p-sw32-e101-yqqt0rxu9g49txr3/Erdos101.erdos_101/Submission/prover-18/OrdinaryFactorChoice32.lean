import Submission.PositiveFactor32
import Submission.E101OrdinaryCore23

/-! # A positive ergodic ordinary model over the same ergodic physical base

On a strict extension, the selected probability is a measure on the original extension
carrier. On an a.e. skew, first use the f23 strict core, choose an ergodic probability on
that same core, and pull the physical model to it from its unchanged marginal. The resulting
law, in general singular over the original *marked* law, still assigns positive mass to the
specified event. No moment or cap property of an arbitrary component is assumed.
-/
open MeasureTheory Filter Set Function
open scoped ENNReal
open Erdos101.Ordinary29 Erdos101.Ordinary29.ObserverFactor

namespace Erdos101.PositiveFactor
noncomputable section

variable {Γ X Y : Type*} [AddGroup Γ] [MeasurableSpace X] [MeasurableSpace Y] [AddAction Γ X]
  {μ : Measure X} {ν : Measure Y} {π : Y → X} {S : Γ → Y → Y} {H : Y → Prop} {E : Set Y}

/-- Physical model on the positive ergodic extension law, if the initial factor is strict. -/
protected def Choice.model [AddAction Γ Y] [MeasurableSpace Γ] [StandardBorelSpace X]
    [StandardBorelSpace Y] [IsProbabilityMeasure μ] {v : Γ →+ Plane}
    (C : Choice Γ Y X π μ) (D : OrdinaryModel v μ)
    (he : ∀ (g : Γ) y, π (g +ᵥ y) = g +ᵥ π y) (hj : Measurable (fun z : Γ × Y => z.1 +ᵥ z.2)) :
    OrdinaryModel v C.law := D.pullback π C.projects he hj C.preserving

/-- Complete core plus its positive ergodic probability. `loc` reads the actual raw marked
state, not only its physical projection. Thus additional bundle data can be read there. -/
structure RawChoice (S : Γ → Y → Y) (π : Y → X) (μ : Measure X) (ν : Measure Y)
    (H : Y → Prop) (E : Set Y) where
  core : Core S ν (fun y => H y ∧ ∀ g : Γ, π (S g y) = g +ᵥ π y)
  selection : Choice Γ core.Space X (π ∘ Subtype.val) μ
  positive : 0 < selection.law ((Subtype.val : core.Space → Y) ⁻¹' E)

namespace RawChoice
variable (C : RawChoice S π μ ν H E)

abbrev State := C.core.Space
abbrev law : Measure C.State := C.selection.law
def loc (y : C.State) : Y := y.val

theorem loc_measurable : Measurable C.loc := measurable_subtype_coe

theorem loc_shift (g : Γ) (y : C.State) : C.loc (g +ᵥ y) = S g (C.loc y) := rfl

theorem good (y : C.State) : H (C.loc y) := (C.core.good y y.property).1

theorem proj_shift (g : Γ) (y : C.State) : π (C.loc (g +ᵥ y)) = g +ᵥ π (C.loc y) :=
  (C.core.good y y.property).2 g

theorem projects : MeasurePreserving (π ∘ C.loc) C.law μ := C.selection.projects

theorem event_frequently : ∃ᵐ y ∂C.law, C.loc y ∈ E := by
  rw [frequently_ae_iff]
  exact C.positive.ne'

/-- The ergodic measure pushed back to the original raw state. This need NOT be ν. -/
def rawLaw : Measure Y := C.law.map C.loc

protected theorem loc_preserving : MeasurePreserving C.loc C.law C.rawLaw := ⟨C.loc_measurable,rfl⟩

theorem raw_projects (hπ : Measurable π) : MeasurePreserving π C.rawLaw μ := by
  refine ⟨hπ, ?_⟩
  rw [rawLaw,Measure.map_map hπ C.loc_measurable,C.projects.map_eq]

theorem raw_preserving (g : Γ) (hm : Measurable (S g)) : MeasurePreserving (S g) C.rawLaw C.rawLaw := by
  refine ⟨hm, ?_⟩
  rw [rawLaw,Measure.map_map hm C.loc_measurable]
  change C.law.map (C.loc ∘ (g +ᵥ · : C.State → C.State)) = C.law.map C.loc
  rw [← Measure.map_map C.loc_measurable (C.selection.preserving g).measurable,(C.selection.preserving g).map_eq]

/-- Named physical arrays in this model are the original arrays evaluated at `π(C.loc y)`.
The finite first moments, positive cell moment and finite cap stencil are consequently
inherited from that EXACT ergodic physical marginal. -/
def model [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    [StandardBorelSpace X] [StandardBorelSpace Y] [IsProbabilityMeasure μ]
    {v : Γ →+ Plane} (D : OrdinaryModel v μ) (hm : ∀ g, Measurable (S g)) :
    OrdinaryModel v C.law :=
  C.selection.model D C.proj_shift (C.core.joint hm)

end RawChoice

theorem choose_raw [Countable Γ] [StandardBorelSpace Y] [MeasurableSpace.CountablyGenerated X]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [ErgodicVAdd Γ X μ]
    (hS : ∀ g, MeasurePreserving (S g) ν ν) (hT : ∀ g : Γ, MeasurePreserving (g +ᵥ · : X → X) μ μ)
    (hp : MeasurePreserving π ν μ) (he : ∀ g, ∀ᵐ y ∂ν, π (S g y) = g +ᵥ π y)
    (hzero : S 0 =ᵐ[ν] id) (hadd : ∀ g h, S g ∘ S h =ᵐ[ν] S (g+h))
    (hH : ∀ᵐ y ∂ν, H y) (me : MeasurableSet E) (hE : 0 < ν E) : Nonempty (RawChoice S π μ ν H E) := by
  obtain ⟨A⟩ := nonempty_factor_core S ν H (AddMonoidHom.id Γ) π hS hH hzero hadd he
  let p := π ∘ (Subtype.val : A.Space → Y)
  have hp' : MeasurePreserving p A.law μ := hp.comp A.projection
  have he' (g : Γ) : ∀ᵐ y ∂A.law, p (g +ᵥ y) = g +ᵥ p y := ae_of_all _ fun y => (A.good y y.2).2 g
  have hE' : 0 < A.law ((Subtype.val : A.Space → Y) ⁻¹' E) :=
    (A.projection.measure_preimage me.nullMeasurableSet).symm ▸ hE
  obtain ⟨C, _, hC⟩ := choose (fun g => A.preserving g (hS g)) hT hp' he'
    (ae_of_all A.law (fun _ => True.intro)) (me.preimage measurable_subtype_coe) hE'
  exact ⟨⟨A,C,hC⟩⟩

end
end Erdos101.PositiveFactor
