import Mathlib.NumberTheory.Primorial

/-!
# A kernel-checked primorial Euler-product certificate

The inequality is evaluated entirely in natural-number arithmetic by Lean's
kernel.  It bounds the Euler product through 395 without computing or
postulating a value of the enormous totient.
-/

open Finset

set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Maynard.SixthPrimorialCertificate

/-- Numerator of the inverse Euler density through 395. -/
def numerator : ℕ := ∏ p ∈ Nat.primesLE 395, p

/-- Denominator of the inverse Euler density through 395. -/
def denominator : ℕ := ∏ p ∈ Nat.primesLE 395, (p - 1)

/-- The inverse Euler density is strictly below 10.717. -/
theorem euler_product_certificate : numerator * 1000 < denominator * 10717 := by
  decide

#print axioms euler_product_certificate

end Maynard.SixthPrimorialCertificate
