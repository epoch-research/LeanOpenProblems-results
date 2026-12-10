import Mathlib

/-! # Primitive sums and signed prime-adic energies -/

namespace Erdos126Aux

/-- The sum of numerator and denominator of the reduced ratio `a / b`
(for positive `a,b`). -/
def primSum (a b : ℕ) : ℕ := (a + b) / a.gcd b

/-- The log contribution of `p` to the difference compared to the sum. -/
noncomputable def energy (p a b : ℕ) : ℝ :=
  (((Nat.dist a b).factorization p : ℝ) - ((a + b).factorization p : ℝ)) * Real.log p

/-- The prime-power weight in the primitive sum, discounting the factor 2. -/
noncomputable def weight (p a b : ℕ) : ℝ :=
  ((((primSum a b).factorization p - (2 : ℕ).factorization p : ℕ) : ℝ)) * Real.log p

end Erdos126Aux
