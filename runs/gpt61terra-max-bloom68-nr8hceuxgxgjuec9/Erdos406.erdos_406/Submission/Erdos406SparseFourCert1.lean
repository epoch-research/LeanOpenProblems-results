import Submission.Erdos406SparseFourDefs

/-! Kernel-reduced finite-prefix certificates for sparse ternary exponents. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
namespace Erdos406SparseFourCertificates
open Erdos406SparseFourDefs

theorem lowFour_1 : lowFour 1 = true := by decide
theorem lowFour_2 : lowFour 2 = true := by decide
theorem lowFour_3 : lowFour 3 = true := by decide
theorem lowFour_4 : lowFour 4 = true := by decide

#print axioms lowFour_4
end Erdos406SparseFourCertificates
