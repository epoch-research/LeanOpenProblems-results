import Submission.Proof.ScalarShard7_0
import Submission.Proof.ScalarShard7_1
import Submission.Proof.ScalarShard7_2
import Submission.Proof.ScalarShard7_3
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace Density160.Scalar
theorem check_7 : (histograms 9 3).all
    (fun t => decide (Valid ([7] ++ t))) = true := by
  apply all_cons 8 3 [7]
  intro b hb
  interval_cases b
  · exact check_7_0
  · exact check_7_1
  · exact check_7_2
  · exact check_7_3
end Density160.Scalar
