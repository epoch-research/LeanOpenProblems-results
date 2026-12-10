import FormalConjecturesUtil

/-! Local contributions to the log ratio of the difference and the sum of two integers,
and the heights used to bound those contributions. -/

namespace Erdos126

/-- Logarithmic prime exponents, before weighting by `log p`. -/
def delta (p x y : ℕ) : ℤ :=
  ((Nat.dist x y).factorization p : ℤ) - ((x + y).factorization p : ℤ)

noncomputable def weight (p x y : ℕ) : ℝ := (delta p x y : ℝ) * Real.log (p : ℝ)

/-- Height of the reduced quotient `x/y` of positive integers. -/
def pairHeight (x y : ℕ) : ℕ := max x y / Nat.gcd x y

noncomputable def logHeight (x y : ℕ) : ℝ := Real.log (pairHeight x y : ℝ)

/-- Reduced numerator and denominator of `(x+y)/|x-y|`. -/
def pairNum (x y : ℕ) : ℕ := (x + y) / Nat.gcd (x + y) (Nat.dist x y)

def pairDen (x y : ℕ) : ℕ := Nat.dist x y / Nat.gcd (x + y) (Nat.dist x y)

end Erdos126
