import Submission.Proof.ScalarShard8_0
import Submission.Proof.ScalarShard8_1
import Submission.Proof.ScalarShard8_2
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace Density160.Scalar
theorem check_8 : (histograms 9 2).all
    (fun t => decide (Valid ([8] ++ t))) = true := by
  apply all_cons 8 2 [8]
  intro b hb
  interval_cases b
  · exact check_8_0
  · exact check_8_1
  · exact check_8_2
end Density160.Scalar
