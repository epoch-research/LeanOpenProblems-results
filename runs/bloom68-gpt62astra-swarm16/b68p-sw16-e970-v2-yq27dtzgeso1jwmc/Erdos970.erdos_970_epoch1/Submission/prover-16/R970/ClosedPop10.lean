import Submission.R970.PrimeTerminal2
import Submission.R970.LargeGraphRows10

/-! # Population of the closed terminal prime band -/

namespace Erdos970.LargeGraphRows10
open Filter Finset PrimeTerminal2

/-- The closed terminal band contains enough primes to supply the population in `eventually_closed_mean`. -/
theorem eventually_closed_pop : ∃ dens > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
    dens * R / Real.log R ≤ ((closedPrimes R).card : ℝ) := by
  refine ⟨Real.log 2 / 400, by positivity, ?_⟩
  filter_upwards [sum_inv_lower, eventually_gt_atTop (0 : ℝ)] with R hfee hR
  have hclosed := hfee.trans (lane_sum_le (T := closedPrimes R) hR.le (by
    intro p hp hl hu
    exact mem_closedPrimes.mpr ⟨hp, by linarith only [hl], by linarith only [hu]⟩))
  have hcard : (Real.log 2 / 400) / Real.log R ≤ ((closedPrimes R).card : ℝ) / R := calc
    _ ≤ ∑ p ∈ closedPrimes R, (p : ℝ)⁻¹ := hclosed
    _ ≤ ∑ _p ∈ closedPrimes R, R⁻¹ := sum_le_sum fun p hp => by
      apply inv_anti₀ hR
      linarith only [hR, (mem_closedPrimes.mp hp).2.1]
    _ = _ := by simp [div_eq_mul_inv]
  simpa only [div_mul_eq_mul_div₀] using (le_div_iff₀ hR).mp hcard

end Erdos970.LargeGraphRows10
