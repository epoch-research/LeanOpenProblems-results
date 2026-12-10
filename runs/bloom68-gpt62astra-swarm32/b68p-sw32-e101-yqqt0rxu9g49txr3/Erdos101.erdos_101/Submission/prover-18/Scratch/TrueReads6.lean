import Submission.Scratch.CalibratedLaw6

/-! # Literal readouts of the positive finite true four-event and full slot laws. -/
noncomputable section
open MeasureTheory Set
namespace Erdos101.CalibratedLaw6
open Ordinary29 E101LaneField1 E101Calibrated1 E101GlobalBands1
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Plane Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {O : OrdinaryModel (AddMonoidHom.id Plane) P}
  {k : ℕ} {F : BoundedFrame3.Frame O.layout P k} {p : Palette} {S : Domain O} (C : Controller F p S)
include C

theorem true_lanes : ∀ (j : Fin 4) (q : Tag p k j → Prop), MeasurableSet {a | q a} →
    ((∀ᵐ a ∂laneSpec S F p j, q a) ↔ ∀ᵐ x ∂S.law, ∀ i ∈ S.model.layout.line x,
      S.model.layout.slot x i = j → q (view S.model.layout p (S.frame F).rows j x i)) :=
  fun j _ hq ↦ S.model.ae_slotSpectrum_iff_all j _ ⟨lattice, fun _ ↦ rfl⟩ (native_cov C j) hq

theorem true_quartets : ∀ q : (Fin 4 → Atom k) → Prop, MeasurableSet {w | q w} →
    ((∀ᵐ w ∂quartet S F, q w) ↔ ∀ᵐ x ∂S.law, ∀ e ∈ S.model.layout.event x, q (fun j ↦
      let i := S.model.layout.edge x e j
      (S.model.layout.m x i,(S.frame F).rows x i))) :=
  fun _ hq ↦ ae_quartet_iff_all C ⟨lattice, fun _ ↦ rfl⟩ hq

end Erdos101.CalibratedLaw6
