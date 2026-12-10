import Submission.Proof.MixedJoinLayers
import Submission.Proof.WindowMovie

/-! Optional discharge of precisely the static premise of `MixedJoin`.
The conditional join itself does not import `WindowMovie`. -/
namespace MixedJoin
noncomputable section
open Asymptotics Filter MinorExtract Audit104.FollowForce
universe u v i j

/-- The supplied, checked degree-two movie discharges the whole tail. -/
theorem tail : Tail envelope.{u,v} := envelope_tail Research104.WindowMovie.windowSweep_two

theorem littleO : envelope.{u,v} =o[atTop] (fun n : ℕ ↦ (n:ℝ)^2) := envelope_littleO_of_tail tail

/-- Ready-to-use form on precisely the frame exported by a regular
HeightCalibrate reading, not an existentially renamed frame. -/
theorem ready {F : Type u} {k : Type v} {I : Type i} {E : Type j} [Field F] [Field k] [CharZero k]
    [Algebra k F] {G : HeightCalibrate.Reading I E F} {T : HeightCalibrate.Slots I E} {S : Finset E}
    (g : G.Good T S) :
    (envelope.{u,v} =o[atTop] (fun n : ℕ ↦ (n:ℝ)^2)) ∧ g.frame.UniformMixed k envelope.{u,v} :=
  ⟨littleO,of_reading g⟩

end
end MixedJoin
