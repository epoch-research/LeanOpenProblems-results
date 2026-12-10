import Submission.Scratch.CalibratedLane20Use6
import Submission.Scratch.CheapAdapter12

/-! # The native finite hmean from the calibrated unary slab limit -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Erdos101.CalibratedWeak6
open Ordinary29 E101Calibrated1 E101GlobalBands1 E101LaneField1 PairAperture.Ordinary ClosedPairMean

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Plane Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [ErgodicVAdd Plane Ω P]
  {O : OrdinaryModel (AddMonoidHom.id Plane) P} {k : ℕ} {F : BoundedFrame3.Frame O.layout P k}
  {p : Palette} {S : Domain O}

/-- Closed unit-square count of all pairs of natural names, not just distinguished edges. -/
theorem lane20_hmean_cheap (C : Controller F p S) {j l : Fin 4} (h : j ≠ l) :
    (∫⁻ x, unitCount (lane20 C j) (lane20 C l) x ∂S.law) ≠ ∞ := by
  let read (a : Fin 4) (x : S.Space) (n i : ℕ) : Tag p k a × Box 1 :=
    ((lane20 C a).lab x i, projIcc (-1:ℝ) 1 (by norm_num) (S.model.layout.b x i / rad S.model.M n))
  have H := ae_lane20 C (rad_pos S.model.M) (rad_top S.model.M)
  exact native_closed_mean_of_weak (lane20 C j) (lane20 C l) h
    (q := read j) (q' := read l) (μ := target S F p j) (μ' := target S F p l)
    (H.mono fun _ hx => hx j) (H.mono fun _ hx => hx l)

end Erdos101.CalibratedWeak6
