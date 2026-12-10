import Submission.Scratch.CalibratedWeak6
import Submission.Scratch.PairOrdinary20

/-! Optional client for f20. Imports the actual pair roster's `Lane`/`slotSlab`;
the physical limit itself does not require importing the pair theorem. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace Erdos101.CalibratedWeak6
open Ordinary29 E101LaneField1 E101GlobalBands1 E101Calibrated1 PairAperture.Ordinary

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Plane Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {O : OrdinaryModel (AddMonoidHom.id Plane) P}
  {k : ℕ} {F : BoundedFrame3.Frame O.layout P k} {p : Palette} {S : Domain O}

/-- All four fields of the genuine `PairAperture.Ordinary.Lane`. -/
def lane20 (C : Controller F p S) (j : Fin 4) : Lane S.model j (@slope p k j) where
  lab := tag S F p j
  meas := tag_meas S F p j
  slope := slope_tag_eq j C
  cov y x i hi _ := C.view_cov j y x i hi

/-- The physical `slotSlab` finset and f1 compact offsets require no change of law or
of names. This is the full empirical, before deleting bad names or attaching velocities. -/
theorem ae_lane20 [ErgodicVAdd Plane Ω P] (C : Controller F p S) {r : ℕ → ℝ}
    (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop atTop) :
    ∀ᵐ x ∂S.law, ∀ j : Fin 4,
      Tendsto (β := FiniteMeasure (Tag p k j × Box 1)) (fun n =>
        ⟨(r n).toNNReal⁻¹ • ∑ i ∈ slotSlab S.model j (r n) x, Measure.dirac
          ((lane20 C j).lab x i, projIcc (-1 : ℝ) 1 (by norm_num) (S.model.layout.b x i / r n)),
          inferInstance⟩) atTop (𝓝 (target S F p j)) :=
  ae_all_iff.mpr fun j => ae_empirical j C hr ht

end Erdos101.CalibratedWeak6
