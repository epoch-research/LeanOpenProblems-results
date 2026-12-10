import Submission.StationaryReduction18
import Submission.Scratch7Core.PreparedPlane
import Submission.PhaseToChart10
import Submission.Descent30

/-! # Assembly on one prepared model

The full-plane law of a countersequence feeds a connected, ergodic integer core.
The phase law for analytic rigidity is the suspension of exactly that core. Its
real tangent statement descends by a phase section; algebraic descent then gives
an overlay on the original integer core, so no identification of independently
chosen cores is required by the arithmetic exclusion.
-/
namespace Erdos101.PreparedReduction18
open Asymptotics Filter MeasureTheory Ordinary29 ChartClosure29
open E101Susp24 (phase)
open scoped E101Ord24

/-- Reduce to the analytic rigidity and arithmetic exclusions, each instantiated
on the same prepared law. -/
theorem of_tangent_and_no_overlay
    (tangent : ∀ A : Prepared.{0}, ∀ᵐ z ∂phase.prod A.law,
      let D := A.phaseModel.layout.sample z
      FlexLift.SlopeModel (support D) (slope D) (time D))
    (arith : ∀ (A : Prepared.{0}) {r : ℕ} {K : IntermediateField ℚ ℝ} [NumberField K],
      0 < r → RayOverlay A.model K r → False) :
    (fun n => (E101FrontData.numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n:ℝ)^2) := by
  apply StationaryReduction18.of_no_model
  intro Ω _ _ _ μ _ O
  obtain ⟨A⟩ := O.exists_prepared_plane
  have hconn : ∀ᵐ x ∂A.law, Connected (A.model.layout.sample x) :=
    ae_of_all _ fun x => (A.connected x).root
  obtain ⟨r, hr, K, hK, ⟨D⟩⟩ := Descent30.descend A.model inferInstance hconn
    (A.aeClosed_of_phase_tangent (tangent A))
  let := hK
  exact arith A hr D

end Erdos101.PreparedReduction18
