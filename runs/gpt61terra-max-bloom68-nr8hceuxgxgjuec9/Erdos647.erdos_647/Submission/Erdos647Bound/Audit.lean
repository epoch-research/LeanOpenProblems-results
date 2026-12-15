import Submission.Erdos647Bound

/-! Axiom audit of the bounded theorem and its key dependencies. -/

open scoped ArithmeticFunction.sigma
open ArithmeticFunction

-- Check that the result excludes the entire stated range of the exact problem.
example (n : ℕ) (hn : 24 < n) (hsmall : n < 10000350360) :
    ¬ ((⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) := by
  intro h
  have hb := Erdos647Bound.exact_witness_lower_bound n hn h
  omega

#check Erdos647Bound.exact_witness_lower_bound
#print axioms Erdos647Research.sup_iff_offsets
#print axioms Erdos647More.sigma_ge_of_divisors
#print axioms Erdos647More.witness_360360_dvd
#print axioms Erdos647PrimeConsequence.witness_six_primes
#print axioms Erdos647Bound.good24_of_sup
#print axioms Erdos647Bound.check_correct
#print axioms Erdos647Bound.valid_fiveprime_exception
#print axioms Erdos647Bound.witness_gives_five
#print axioms Erdos647Bound.Data.five_primes_exception
#print axioms Erdos647Bound.Exceptions.exception_bad
#print axioms Erdos647Bound.exact_witness_lower_bound
