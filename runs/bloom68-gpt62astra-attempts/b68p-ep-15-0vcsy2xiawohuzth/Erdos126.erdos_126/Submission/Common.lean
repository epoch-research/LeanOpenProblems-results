import FormalConjecturesUtil

/-! Auxiliary quantities for comparing valuations of restricted sums and differences. -/
namespace Erdos126Aux

/-- Height of the reduced ratio `x/y` of two positive integers. -/
def ht (x y : ℕ) : ℕ := max x y / x.gcd y

/-- The excess of the valuation of a sum over the valuation of its difference. -/
def excess (p x y : ℕ) : ℝ := ((x + y).factorization p : ℝ) - ((Nat.dist x y).factorization p : ℝ)

/-- The total weighted excess on ordered distinct pairs. -/
noncomputable def energy (p : ℕ) (B : Finset ℕ) : ℝ :=
  (∑ xy ∈ B.offDiag, excess p xy.1 xy.2) * Real.log p

/-- The weight of a prime power in a sum with a fixed anchor, after removing its
common factor with twice the anchor. -/
noncomputable def wt (p a x : ℕ) : ℝ :=
  (((a + x).factorization p - (2 * a).factorization p : ℕ) : ℝ) * Real.log p

end Erdos126Aux
