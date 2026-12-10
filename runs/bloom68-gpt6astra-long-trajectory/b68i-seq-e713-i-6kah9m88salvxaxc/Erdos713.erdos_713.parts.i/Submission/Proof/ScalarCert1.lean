import Submission.Proof.ScalarShard1_0
import Submission.Proof.ScalarShard1_1
import Submission.Proof.ScalarShard1_2
import Submission.Proof.ScalarShard1_3
import Submission.Proof.ScalarShard1_4
import Submission.Proof.ScalarShard1_5
import Submission.Proof.ScalarShard1_6
import Submission.Proof.ScalarShard1_7
import Submission.Proof.ScalarShard1_8
import Submission.Proof.ScalarShard1_9
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace Density160.Scalar
theorem check_1 : (histograms 9 9).all
    (fun t => decide (Valid ([1] ++ t))) = true := by
  apply all_cons 8 9 [1]
  intro b hb
  interval_cases b
  · exact check_1_0
  · exact check_1_1
  · exact check_1_2
  · exact check_1_3
  · exact check_1_4
  · exact check_1_5
  · exact check_1_6
  · exact check_1_7
  · exact check_1_8
  · exact check_1_9
end Density160.Scalar
