import Submission.Proof.ScalarDataTools
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace Density160.Scalar
theorem check_3_7 : (histograms 8 0).all
    (fun t => decide (Valid ([3, 7] ++ t))) = true := by decide +kernel
end Density160.Scalar
