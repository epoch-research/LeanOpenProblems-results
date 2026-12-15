import Submission.Erdos406SparseFourDefs

/-! Kernel-reduced finite-prefix certificates for sparse ternary exponents. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
namespace Erdos406SparseFourCertificates
open Erdos406SparseFourDefs

theorem lowFour_9 : lowFour 9 = true := by decide
theorem lowFour_10 : lowFour 10 = true := by decide
theorem lowFour_11 : lowFour 11 = true := by decide
theorem lowFour_12 : lowFour 12 = true := by decide

#print axioms lowFour_12
end Erdos406SparseFourCertificates
