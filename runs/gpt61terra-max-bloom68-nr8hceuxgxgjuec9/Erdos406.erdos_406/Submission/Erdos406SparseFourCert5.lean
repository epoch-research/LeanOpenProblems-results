import Submission.Erdos406SparseFourDefs

/-! Kernel-reduced finite-prefix certificates for sparse ternary exponents. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
namespace Erdos406SparseFourCertificates
open Erdos406SparseFourDefs

theorem lowFour_17 : lowFour 17 = true := by decide
theorem lowFour_18 : lowFour 18 = true := by decide
theorem lowFour_19 : lowFour 19 = true := by decide

#print axioms lowFour_19
end Erdos406SparseFourCertificates
