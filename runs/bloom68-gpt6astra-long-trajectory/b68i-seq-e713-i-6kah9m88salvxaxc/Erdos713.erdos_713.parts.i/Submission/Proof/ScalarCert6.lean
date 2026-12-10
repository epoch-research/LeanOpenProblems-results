import Submission.Proof.ScalarShard6_0
import Submission.Proof.ScalarShard6_1
import Submission.Proof.ScalarShard6_2
import Submission.Proof.ScalarShard6_3
import Submission.Proof.ScalarShard6_4
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace Density160.Scalar
theorem check_6 : (histograms 9 4).all
    (fun t => decide (Valid ([6] ++ t))) = true := by
  apply all_cons 8 4 [6]
  intro b hb
  interval_cases b
  · exact check_6_0
  · exact check_6_1
  · exact check_6_2
  · exact check_6_3
  · exact check_6_4
end Density160.Scalar
