import Submission.Maynard.CantelliPrimeDifference
import Submission.Maynard.DifferenceDensity

/-!
# Global density for arbitrary prime differences in 1,476 dimensions

This is a consequence for normalized differences of two primes, which need
not be consecutive.  It is not a global density claim for prime gaps.
-/

open Filter Finset Set MeasureTheory
open scoped Topology

namespace Maynard.CantelliDifferenceDensity

open Maynard.PrimeDifferenceLimits Maynard.DifferenceDensity

/-- The finite-limit set of normalized differences of arbitrary primes has
asymptotic lower Lebesgue density at least `1/1475`. -/
theorem primeDifference_density :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ M : ℝ, B ≤ M →
      M - B ≤ (1475 : ℝ) *
        (volume : Measure ℝ).real (primeDifferenceLimitSet ∩ Set.Icc 0 M) := by
  simpa using global_difference_density (S := primeDifferenceLimitSet) (k := 1476)
    (by norm_num) Maynard.CantelliPrimeDifference.primeDifference_global_differences

#print axioms primeDifference_density

end Maynard.CantelliDifferenceDensity
