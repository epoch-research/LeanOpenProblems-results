import Submission.Bound3.Theorem

/-! Independent use of the result, at the exact original supremum type. -/
open scoped ArithmeticFunction.sigma
open ArithmeticFunction

example (n : ℕ) (hn : 24 < n)
    (h : (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) : 10023418805400 ≤ n :=
  Bound3.exact_witness_lower_bound n hn h

example (n : ℕ) (hn : 24 < n) (hsmall : n < 10 ^ 13) :
    ¬ ((⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) :=
  Bound3.no_solution_below_ten_trillion n hn hsmall

#check Bound3.exact_witness_lower_bound
#check Bound3.no_solution_below_ten_trillion
#check Bound3.Block000.bitmap
#check Bound3.Block423.checked
#print axioms Bound3.rules_valid
#print axioms Bound3.Block000.bitmap
#print axioms Bound3.Block000.checked
#print axioms Bound3.Block423.bitmap
#print axioms Bound3.Block423.checked
#print axioms Bound3.exact_witness_lower_bound
#print axioms Bound3.no_solution_below_ten_trillion
