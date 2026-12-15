import FormalConjecturesUtil
import Submission.BaseReduction
import Submission.SieveTable

/-!
# Erdős Problem 7

*Reference:* [erdosproblems.com/7](https://www.erdosproblems.com/7)
-/

namespace Erdos7

open Set

/--
Is there a covering system all of whose moduli are odd (and greater than 1)?
-/
theorem erdos_7 : 
    ∃ (C : StrictCoveringSystem ℤ), ∀ i,
      ¬ C.moduli i ≤ Ideal.span {2} ∧ C.moduli i ≠ ⊤ := by
  sorry

end Erdos7

theorem Erdos7.erdos_7.disproof : ¬ (type_of% @Erdos7.erdos_7) := by
  rintro ⟨C, hC⟩
  obtain ⟨D, a, hD, hcov⟩ := Erdos7.exists_finite_odd_covering C hC
  obtain ⟨w, hw_nonneg, hw_sum, hw_sieve⟩ := Erdos7.exists_rebalanced_bbmst_sieve_measure D a hD
  exact Erdos7.no_finite_odd_covering_of_sieve_measure D a w hw_nonneg hw_sum hw_sieve hcov
