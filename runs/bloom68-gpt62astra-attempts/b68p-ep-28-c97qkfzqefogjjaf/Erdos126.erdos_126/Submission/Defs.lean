import FormalConjecturesUtil

/-! # Normalized pair quantities for the prime-factor bound -/

namespace Erdos126

/-- Pair sum after removing the common factor of the vertices. -/
def primSum (a b : ℕ) : ℕ := (a + b) / Nat.gcd a b

/-- Absolute pair difference with the same normalization. -/
def primDiff (a b : ℕ) : ℕ := Nat.dist a b / Nat.gcd a b

/-- The multiplicative height of the reduced ratio of two positive integers. -/
def height (a b : ℕ) : ℕ := max a b / Nat.gcd a b

/-- Contribution beyond the unavoidable valuation of `2` to the normalized sum. -/
noncomputable def mass (p a b : ℕ) : ℝ :=
  (((primSum a b).factorization p - (2 : ℕ).factorization p : ℕ) : ℝ) * Real.log p

/-- Local logarithmic excess of the normalized sum over the normalized difference. -/
noncomputable def score (p a b : ℕ) : ℝ :=
  (((primSum a b).factorization p : ℝ) - ((primDiff a b).factorization p : ℝ)) * Real.log p

end Erdos126
