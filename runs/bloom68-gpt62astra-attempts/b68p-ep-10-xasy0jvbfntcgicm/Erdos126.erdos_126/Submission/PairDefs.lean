import FormalConjecturesUtil

/-! # Reduced height and local logarithmic energy -/

namespace Erdos126

/-- Sum and absolute difference of a pair after removing the common factor. -/
def rsum (x y : ℕ) := (x + y) / x.gcd y
def rdiff (x y : ℕ) := Nat.dist x y / x.gcd y
/-- Height of the reduced ratio `x / y` (for positive integers). -/
def rheight (x y : ℕ) := max x y / x.gcd y

def delta (p : ℕ) : ℕ := if p = 2 then 1 else 0

/-- Local contribution to the logarithm of the sum/difference ratio. -/
noncomputable def energy (p x y : ℕ) : ℝ :=
  (((rsum x y).factorization p : ℝ) - ((rdiff x y).factorization p : ℝ)) * Real.log p

end Erdos126
