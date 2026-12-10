import Submission.Proof.ScalarShard5_0
import Submission.Proof.ScalarShard5_1
import Submission.Proof.ScalarShard5_2
import Submission.Proof.ScalarShard5_3
import Submission.Proof.ScalarShard5_4
import Submission.Proof.ScalarShard5_5
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace Density160.Scalar
theorem check_5 : (histograms 9 5).all
    (fun t => decide (Valid ([5] ++ t))) = true := by
  apply all_cons 8 5 [5]
  intro b hb
  interval_cases b
  · exact check_5_0
  · exact check_5_1
  · exact check_5_2
  · exact check_5_3
  · exact check_5_4
  · exact check_5_5
end Density160.Scalar
