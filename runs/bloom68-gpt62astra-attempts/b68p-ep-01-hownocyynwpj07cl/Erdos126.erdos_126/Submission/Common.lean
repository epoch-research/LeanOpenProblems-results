import FormalConjecturesUtil

/-! Common notions for the pair-sum estimates. -/

namespace Erdos126

/-- The allowed primes contain the prime support of every off-diagonal sum. -/
def Supported (A S : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x + y).primeFactors ⊆ S

/-- The logarithmic height of the ratio of two positive integers in lowest terms. -/
noncomputable def sep (x y : ℕ) : ℝ :=
  Real.log ((max x y / Nat.gcd x y : ℕ) : ℝ)

/-- The contribution at `p` to the log of the reduced sum, discounted by `v_p(2)`. -/
noncomputable def weight (p x y : ℕ) : ℝ :=
  ((((x + y) / Nat.gcd x y).factorization p : ℝ) - ((2 : ℕ).factorization p : ℝ)) * Real.log p

end Erdos126
