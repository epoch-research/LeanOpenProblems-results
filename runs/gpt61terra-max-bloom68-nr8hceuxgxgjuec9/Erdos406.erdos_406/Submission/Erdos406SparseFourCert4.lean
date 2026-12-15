import Submission.Erdos406SparseFourDefs

/-! Kernel-reduced finite-prefix certificates for sparse ternary exponents. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
namespace Erdos406SparseFourCertificates
open Erdos406SparseFourDefs

theorem lowFour_13 : lowFour 13 = true := by decide
theorem lowFour_14 : lowFour 14 = true := by decide
theorem lowFour_15 : lowFour 15 = true := by decide
theorem lowFour_16 : lowFour 16 = true := by decide

#print axioms lowFour_16
end Erdos406SparseFourCertificates
