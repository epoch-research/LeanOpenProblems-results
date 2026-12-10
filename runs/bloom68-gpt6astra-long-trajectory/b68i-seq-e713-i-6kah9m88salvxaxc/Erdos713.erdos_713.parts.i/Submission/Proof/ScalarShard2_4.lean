import Submission.Proof.ScalarDataTools
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace Density160.Scalar
theorem check_2_4 : (histograms 8 4).all
    (fun t => decide (Valid ([2, 4] ++ t))) = true := by decide +kernel
end Density160.Scalar
