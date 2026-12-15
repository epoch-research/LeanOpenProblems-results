import Mathlib

/-!
# A weighted shifted-prime sum

The weight uses a single deterministic modulus and does not restrict the
size of the primes. It discounts a large cofactor of the predecessor.
-/

namespace Erdos1057

noncomputable def gcdWeight (A L p : ℕ) : ℝ :=
  (p : ℝ) ^ (1 / (A : ℝ) - 2) * Nat.gcd (p-1) L

/-- The Dirichlet series for `gcd(p−1, y!)`, at `2−1/A`. -/
noncomputable def primeSeries (A y : ℕ) : ℝ :=
  ∑' p : ℕ, if p.Prime then gcdWeight A y.factorial p else 0

end Erdos1057
