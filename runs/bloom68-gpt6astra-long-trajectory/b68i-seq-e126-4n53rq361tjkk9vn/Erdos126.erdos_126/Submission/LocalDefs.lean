import Submission.Elementary

/-! Local prime-exponent kernels for restricted sums of positive integers. -/

namespace Erdos126.Arithmetic

/-- The valuation contrast between the sum and the absolute difference. -/
def primeDepth (p a b : ℕ) : ℕ :=
  Nat.dist ((a + b).factorization p) ((Nat.dist a b).factorization p)

/-- The positive part of the valuation contrast. -/
def primeCancel (p a b : ℕ) : ℕ :=
  (a + b).factorization p - (Nat.dist a b).factorization p

/-- The ordinary gcd-normalized logarithm of a sum. -/
noncomputable def logQ (a b : ℕ) : ℝ :=
  Real.log ((a + b : ℕ) : ℝ) - Real.log ((Nat.gcd a b : ℕ) : ℝ)

/-- Its cancellation part, with the obligatory factor of two removed. -/
noncomputable def logK (a b : ℕ) : ℝ :=
  logQ a b - if a.factorization 2 = b.factorization 2 then Real.log 2 else 0

end Erdos126.Arithmetic
