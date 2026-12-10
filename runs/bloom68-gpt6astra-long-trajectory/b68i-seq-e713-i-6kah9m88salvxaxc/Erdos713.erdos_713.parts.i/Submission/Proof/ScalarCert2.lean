import Submission.Proof.ScalarShard2_0
import Submission.Proof.ScalarShard2_1
import Submission.Proof.ScalarShard2_2
import Submission.Proof.ScalarShard2_3
import Submission.Proof.ScalarShard2_4
import Submission.Proof.ScalarShard2_5
import Submission.Proof.ScalarShard2_6
import Submission.Proof.ScalarShard2_7
import Submission.Proof.ScalarShard2_8
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace Density160.Scalar
theorem check_2 : (histograms 9 8).all
    (fun t => decide (Valid ([2] ++ t))) = true := by
  apply all_cons 8 8 [2]
  intro b hb
  interval_cases b
  · exact check_2_0
  · exact check_2_1
  · exact check_2_2
  · exact check_2_3
  · exact check_2_4
  · exact check_2_5
  · exact check_2_6
  · exact check_2_7
  · exact check_2_8
end Density160.Scalar
