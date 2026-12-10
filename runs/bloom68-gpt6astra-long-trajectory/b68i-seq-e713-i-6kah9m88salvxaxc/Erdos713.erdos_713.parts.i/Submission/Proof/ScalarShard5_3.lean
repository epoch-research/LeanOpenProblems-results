import Submission.Proof.ScalarDataTools
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace Density160.Scalar
theorem check_5_3 : (histograms 8 2).all
    (fun t => decide (Valid ([5, 3] ++ t))) = true := by decide +kernel
end Density160.Scalar
