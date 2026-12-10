import Submission.Proof.ScalarShard4_0
import Submission.Proof.ScalarShard4_1
import Submission.Proof.ScalarShard4_2
import Submission.Proof.ScalarShard4_3
import Submission.Proof.ScalarShard4_4
import Submission.Proof.ScalarShard4_5
import Submission.Proof.ScalarShard4_6
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace Density160.Scalar
theorem check_4 : (histograms 9 6).all
    (fun t => decide (Valid ([4] ++ t))) = true := by
  apply all_cons 8 6 [4]
  intro b hb
  interval_cases b
  · exact check_4_0
  · exact check_4_1
  · exact check_4_2
  · exact check_4_3
  · exact check_4_4
  · exact check_4_5
  · exact check_4_6
end Density160.Scalar
