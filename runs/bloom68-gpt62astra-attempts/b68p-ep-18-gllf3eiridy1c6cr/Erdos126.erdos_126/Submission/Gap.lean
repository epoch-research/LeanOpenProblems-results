import FormalConjecturesUtil

/-! # Rational gaps used to count the primes of restricted sums -/

namespace Erdos126Aux

/-- The normalized difference of two natural numbers, considered as a rational. -/
def gap (a b : ℕ) : ℚ := ((a : ℚ) - (b : ℚ)) / ((a : ℚ) + (b : ℚ))

end Erdos126Aux
