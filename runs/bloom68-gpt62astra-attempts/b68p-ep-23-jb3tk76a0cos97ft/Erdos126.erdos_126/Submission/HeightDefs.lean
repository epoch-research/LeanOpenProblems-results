import FormalConjecturesUtil

/-! # Reduced height and local valuation weights for pairs of natural numbers -/

namespace E126

/-- Unsigned difference. -/
def gap (a b : ℕ) : ℕ := a - b + (b - a)

/-- Logarithmic height of the reduced fraction `a / b`, for positive inputs. -/
noncomputable def ht (a b : ℕ) : ℝ := Real.log ((max a b / Nat.gcd a b : ℕ) : ℝ)

/-- Local excess in the factorization of a sum compared to the difference. -/
noncomputable def excess (p a b : ℕ) : ℝ :=
  (((a+b).factorization p : ℝ) - ((gap a b).factorization p : ℝ)) * Real.log p

/-- Extra prime power in the sum on an edge out of `x`. -/
noncomputable def wt (p x y : ℕ) : ℝ :=
  (((x+y).factorization p - (2*x).factorization p : ℕ) : ℝ) * Real.log p

end E126
