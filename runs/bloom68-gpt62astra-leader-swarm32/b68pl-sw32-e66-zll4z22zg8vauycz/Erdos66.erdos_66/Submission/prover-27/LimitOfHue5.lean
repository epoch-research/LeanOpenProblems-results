import Submission.JointWorld5
import Submission.WorldProfile15
import Submission.WorldGeom24
import Submission.WorldMass12
import Submission.RemoteGraph6

/-! # A logarithmic ordered representation function from the rolling construction -/
namespace Erdos66.Roll
open Filter AdditiveCombinatorics
open scoped Topology

theorem exists_limit_of_hue (h : hueSupply9 4) :
    ∃ A : Set ℕ, Tendsto (fun n ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 1) :=
  exists_limit_of_joint5 h World9.enforceable_entropy15 (World9.geometry_enforceable24 4 _)
    (fun y hy ↦ World9.enforce_stage12 y hy) (World9.enforce_mid6 4 _)

end Erdos66.Roll
