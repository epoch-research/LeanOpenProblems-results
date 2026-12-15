import Mathlib

/-!
Finite arithmetic used in the independent `k=124` Frobenius-certificate audit.
These are integer arithmetic checks only.  In particular they do not prove
that the CAS-computed polynomials are Frobenius polynomials, do not check the
Rabin/root-power conditions, and do not imply the original specification.
-/

namespace Erdos672K124CertArithmetic

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- Small-prime primality, modular order checks, and size constraints.
The primality of the larger candidate `3765685293589` is not asserted here;
it is independently checked by integer trial division in `audit_k124.py`.
Exact-order checks use the prime divisors of 60 and 62. -/
theorem certificate_arithmetic :
    Nat.Prime 131 ∧ Nat.Prime 281 ∧ Nat.Prime 8641 ∧
    Nat.Prime 43 ∧
    60*59 < 8641-1 ∧ 62*61 < 3765685293589-1 ∧
    281^60 % 8641 = 1 ∧ 281^30 % 8641 ≠ 1 ∧
    281^20 % 8641 ≠ 1 ∧ 281^12 % 8641 ≠ 1 ∧
    43^62 % 3765685293589 = 1 ∧ 43^31 % 3765685293589 ≠ 1 ∧
    43^2 % 3765685293589 ≠ 1 := by
  norm_num

#print axioms certificate_arithmetic

end Erdos672K124CertArithmetic
