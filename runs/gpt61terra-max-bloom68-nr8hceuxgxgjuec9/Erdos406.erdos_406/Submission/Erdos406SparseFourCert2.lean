import Submission.Erdos406SparseFourDefs

/-! Kernel-reduced finite-prefix certificates for sparse ternary exponents. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
namespace Erdos406SparseFourCertificates
open Erdos406SparseFourDefs

theorem lowFour_5 : lowFour 5 = true := by decide
theorem lowFour_6 : lowFour 6 = true := by decide
theorem lowFour_7 : lowFour 7 = true := by decide
theorem lowFour_8 : lowFour 8 = true := by decide

#print axioms lowFour_8
end Erdos406SparseFourCertificates
