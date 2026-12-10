import FormalConjecturesUtil

/-! # Prime supports, logarithmic masses and heights for pair sums -/

namespace Erdos126

/-- All off-diagonal pair sums have their prime factors in `S`. -/
def Supported (A S : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x+y).primeFactors ⊆ S

/-- Logarithmic contribution of a prime to the product of sums over differences. -/
noncomputable def mass (B : Finset ℕ) (p : ℕ) : ℝ :=
  ∑ z ∈ B.offDiag, (((z.1+z.2).factorization p : ℝ) -
    ((Nat.dist z.1 z.2).factorization p : ℝ)) * Real.log (p : ℝ)

/-- Multiplicative height of the reduced fraction a/b for positive a,b. -/
def ht (a b : ℕ) : ℕ := max a b / Nat.gcd a b

/-- Depth beyond the valuation of twice the anchor. -/
def excess (a x p : ℕ) : ℕ := (a+x).factorization p - (2*a).factorization p

end Erdos126
