import Submission.Proof.ScalarShard9_0
import Submission.Proof.ScalarShard9_1
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace Density160.Scalar
theorem check_9 : (histograms 9 1).all
    (fun t => decide (Valid ([9] ++ t))) = true := by
  apply all_cons 8 1 [9]
  intro b hb
  interval_cases b
  · exact check_9_0
  · exact check_9_1
end Density160.Scalar
