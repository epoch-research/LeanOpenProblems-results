import Submission.Erdos406SparseFourDefs

/-! Kernel-reduced finite-prefix certificates for sparse ternary exponents. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
namespace Erdos406SparseFourCertificates
open Erdos406SparseFourDefs

theorem lowFour_20 : lowFour 20 = true := by decide
theorem lowFour_21 : lowFour 21 = true := by decide
theorem lowFour_22 : lowFour 22 = true := by decide

#print axioms lowFour_22
end Erdos406SparseFourCertificates
