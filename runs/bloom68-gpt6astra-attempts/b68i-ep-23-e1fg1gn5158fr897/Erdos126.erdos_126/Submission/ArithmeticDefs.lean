import FormalConjecturesUtil

/-!
# Arithmetic quantities for the signed-kernel bound

The truncated valuation includes the usual infinite valuation at zero, truncated
at the specified exponent. Pair heights are invariant under common scaling.
-/

namespace Erdos126Aux

/-- The valuation truncated at `e`, with the correct convention at zero. -/
def truncVal (p e n : ℕ) : ℕ :=
  if n = 0 then e else min e (n.factorization p)

/-- The logarithmic height of the primitive pair obtained by removing its gcd. -/
noncomputable def pairHeight (a b : ℕ) : ℝ :=
  Real.log (max a b : ℝ) - Real.log (Nat.gcd a b : ℝ)

/-- The signed, truncated valuation kernel at a prime. -/
noncomputable def primeKernel (p e a b : ℕ) : ℝ :=
  Real.log (p : ℝ) *
    ((truncVal p e (Nat.dist a b) : ℝ) - (truncVal p e (a + b) : ℝ))

end Erdos126Aux
