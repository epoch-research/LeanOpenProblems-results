import FormalConjecturesUtil

/-!
# Arithmetic quantities for the prime-adic kernel argument

The signed local quantity compares valuations of the difference and sum. The logarithmic
scale is normalized by the gcd, so it is invariant under common positive scaling.
-/

namespace Erdos126

noncomputable section


/-- The signed contribution of a prime to the logarithmic difference/sum ratio. -/
def pairValuationLog (p a b : ℕ) : ℝ :=
  (((Nat.dist a b).factorization p : ℝ) - ((a + b).factorization p : ℝ)) *
    Real.log p

/-- The logarithm of the pair sum after removing the pairwise gcd. -/
def pairLog (a b : ℕ) : ℝ :=
  Real.log (((a + b) / Nat.gcd a b : ℕ) : ℝ)

end

end Erdos126
