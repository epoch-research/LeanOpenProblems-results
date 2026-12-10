import Submission.Proof.ScalarShard0_0
import Submission.Proof.ScalarShard0_1
import Submission.Proof.ScalarShard0_2
import Submission.Proof.ScalarShard0_3
import Submission.Proof.ScalarShard0_4
import Submission.Proof.ScalarShard0_5
import Submission.Proof.ScalarShard0_6
import Submission.Proof.ScalarShard0_7
import Submission.Proof.ScalarShard0_8
import Submission.Proof.ScalarShard0_9
import Submission.Proof.ScalarShard0_10
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace Density160.Scalar
theorem check_0 : (histograms 9 10).all
    (fun t => decide (Valid ([0] ++ t))) = true := by
  apply all_cons 8 10 [0]
  intro b hb
  interval_cases b
  · exact check_0_0
  · exact check_0_1
  · exact check_0_2
  · exact check_0_3
  · exact check_0_4
  · exact check_0_5
  · exact check_0_6
  · exact check_0_7
  · exact check_0_8
  · exact check_0_9
  · exact check_0_10
end Density160.Scalar
