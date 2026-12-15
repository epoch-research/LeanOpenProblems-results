import Submission.Counts

/-!
# Sums with divisor cutoffs

`smallSum` allows the cutoff to depend on the argument. The two divisors
in a pair are treated symmetrically in `middleSum`.
-/

noncomputable section
open Finset Polynomial Real
open scoped ArithmeticFunction.sigma

namespace Erdos975

/-- Natural-number value used by the divisor function. -/
def polyVal (f : ℤ[X]) (n : ℕ) : ℕ := ⌊f.eval ↑n⌋₊

/-- Number of divisors up through `y`. -/
def smallDiv (m y : ℕ) : ℕ := #{d ∈ m.divisors | d ≤ y}

/-- Number of factorizations with both entries larger than `y`. -/
def middleDiv (m y : ℕ) : ℕ := #{d ∈ m.divisors | y < d ∧ y < m / d}

/-- Full sum for a natural number cutoff. -/
def tauSum (f : ℤ[X]) (N : ℕ) : ℝ :=
  ∑ n ∈ Iic N, (σ 0 (polyVal f n) : ℝ)

def smallSum (f : ℤ[X]) (Y : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ Iic N, (smallDiv (polyVal f n) (Y n) : ℝ)

def middleSum (f : ℤ[X]) (N : ℕ) : ℝ :=
  ∑ n ∈ Iic N, (middleDiv (polyVal f n) (n / 2) : ℝ)

/-- The logarithmically weighted root count. -/
def logRoots (f : ℤ[X]) (X : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 X, (rho f q : ℝ) / (q : ℝ)

def totalRoots (f : ℤ[X]) (X : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 X, (rho f q : ℝ)

end Erdos975
