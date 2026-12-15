import Submission.RecordBound

/-!
# Axiom audit for the independently packaged partial results

This file intentionally does not import `Submission.Spec`.  It prints the
logical assumptions of the main results and helper lemmas in the partial
results, including the bounded-exclusion certificate.
-/

-- Progress.lean
#print axioms Erdos647Research.sup_iff
#print axioms Erdos647Research.sup_iff_offsets
#print axioms Erdos647Research.twenty_four_pointwise
#print axioms Erdos647Research.solution_24
#print axioms Erdos647Research.solution_24_exact
#print axioms Erdos647Research.good
#print axioms Erdos647Research.no_solution_through_120_compute
#print axioms Erdos647Research.good_iff
#print axioms Erdos647Research.small_exact_bool
#print axioms Erdos647Research.small_exact
#print axioms Erdos647Research.no_solution_through_120
#print axioms Erdos647Research.witness_even
#print axioms Erdos647Research.witness_four_dvd
#print axioms Erdos647Research.witness_eight_dvd
#print axioms Erdos647Research.witness_three_dvd
#print axioms Erdos647Research.witness_twenty_four_dvd
#print axioms Erdos647Research.witness_nine_dvd
#print axioms Erdos647Research.witness_five_dvd
#print axioms Erdos647Research.witness_360_dvd
#print axioms Erdos647Research.witness_seven_dvd
#print axioms Erdos647Research.witness_2520_dvd
#print axioms Erdos647More.double_divisors
#print axioms Erdos647More.local_exclude
#print axioms Erdos647More.sigma_ge_of_divisors
#print axioms Erdos647More.witness_gt_100000
#print axioms Erdos647More.witness_11_dvd
#print axioms Erdos647More.witness_13_dvd
#print axioms Erdos647More.witness_360360_dvd

-- PrimeProgress.lean
#print axioms Erdos647PrimeConsequence.not_square_mod_four_three
#print axioms Erdos647PrimeConsequence.prime_of_small_tau_nonsquare
#print axioms Erdos647PrimeConsequence.witness_predecessor_prime
#print axioms Erdos647PrimeConsequence.prime_of_small_tau
#print axioms Erdos647PrimeConsequence.prime_quotient_of_good_offset
#print axioms Erdos647PrimeConsequence.coprime_two_of_mod
#print axioms Erdos647PrimeConsequence.coprime_three_of_mod
#print axioms Erdos647PrimeConsequence.witness_five_quotients_prime
#print axioms Erdos647PrimeConsequence.witness_six_primes
#print axioms Erdos647PrimeConsequence.witness_atleast_720720
#print axioms Erdos647PrimeConsequence.first_eight_multipliers_fail_six
#print axioms Erdos647PrimeConsequence.witness_atleast_3243240
#print axioms Erdos647PrimeConsequence.bad_at_3243240
#print axioms Erdos647PrimeConsequence.witness_atleast_3603600
#print axioms Erdos647PrimeConsequence.no_solution_below_3603600
#print axioms Erdos647PrimeConsequence.witness_necessary_conditions
#print axioms Erdos647PrimeConsequence.near_miss_19099080_six_primes
#print axioms Erdos647PrimeConsequence.near_miss_19099080_offset_five
#print axioms Erdos647PrimeConsequence.near_miss_19099080_not_good
#print axioms Erdos647PrimeConsequence.necessary_conditions_not_sufficient

-- RecordProgress.lean
#print axioms Erdos647RecordProgress.WeakSemiprimeRecord
#print axioms Erdos647RecordProgress.tau_prime
#print axioms Erdos647RecordProgress.semiprime_tau_four
#print axioms Erdos647RecordProgress.record_and_safe_prime_implies_good
#print axioms Erdos647RecordProgress.good_iff_sophie_weak_record
#print axioms Erdos647RecordProgress.exists_witness_iff_prime_weak_record
#print axioms Erdos647RecordProgress.record_necessary_congruence_and_size
#print axioms Erdos647RecordProgress.not_record_iff_larger_predecessor
#print axioms Erdos647RecordProgress.no_witness_iff_sophie_has_larger_predecessor
#print axioms Erdos647RecordProgress.no_witness_iff_restricted_sophie_predecessor


-- Bounded-exclusion certificate (individual blocks are checked by the kernel).
#print axioms Erdos647Bound.good24_of_sup
#print axioms Erdos647Bound.check_correct
#print axioms Erdos647Bound.valid_fiveprime_exception
#print axioms Erdos647Bound.witness_gives_five
#print axioms Erdos647Bound.Data.five_primes_exception
#print axioms Erdos647Bound.Exceptions.exception_bad
#print axioms Erdos647Bound.exact_witness_lower_bound

-- Larger finite exclusion (kernel-checked periodic wheel and sparse certificates).
#print axioms Bound3.rules_valid
#print axioms Bound3.exact_witness_lower_bound
#print axioms Bound3.no_solution_below_ten_trillion

-- The finite bound transported to the full weak-record equivalence.
#print axioms Erdos647RecordBound.record_size_bound
#print axioms Erdos647RecordBound.no_witness_iff_very_large_predecessor