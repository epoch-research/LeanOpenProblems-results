import Submission.StageFront20
import Submission.StageBack26

/-! Calibrated rigidity on the original restricted ordinary model. Both producers use
`StageFork1.Scene` at the same controller, compatible topology and joint probability. -/
universe u

theorem E101StageJoint1.calibrated : E101RigidityTarget1.CalibratedClaim.{u} :=
  E101StageFork1.calibrated E101StageFront20.front E101StageBack26.back
