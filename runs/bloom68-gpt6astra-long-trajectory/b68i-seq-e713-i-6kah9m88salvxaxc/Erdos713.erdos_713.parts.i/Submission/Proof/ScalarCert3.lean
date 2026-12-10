import Submission.Proof.ScalarShard3_0
import Submission.Proof.ScalarShard3_1
import Submission.Proof.ScalarShard3_2
import Submission.Proof.ScalarShard3_3
import Submission.Proof.ScalarShard3_4
import Submission.Proof.ScalarShard3_5
import Submission.Proof.ScalarShard3_6
import Submission.Proof.ScalarShard3_7
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace Density160.Scalar
theorem check_3 : (histograms 9 7).all
    (fun t => decide (Valid ([3] ++ t))) = true := by
  apply all_cons 8 7 [3]
  intro b hb
  interval_cases b
  · exact check_3_0
  · exact check_3_1
  · exact check_3_2
  · exact check_3_3
  · exact check_3_4
  · exact check_3_5
  · exact check_3_6
  · exact check_3_7
end Density160.Scalar
