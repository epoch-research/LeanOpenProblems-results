import Submission.Proof.ScalarShard10_0
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace Density160.Scalar
theorem check_10 : (histograms 9 0).all
    (fun t => decide (Valid ([10] ++ t))) = true := by
  apply all_cons 8 0 [10]
  intro b hb
  interval_cases b
  · exact check_10_0
end Density160.Scalar
