import Submission.GPY.BVStandard
import Submission.GPY.LocalGallagher

/-!
# Explicit conditional reduction to the zero small-gap theorem

The three inputs of the main theorems below are propositions, not axioms,
and have not been established in this development.  They are the
power-level maximal Bombieri–Vinogradov statement and the two uniform
local lcm/root evaluations.  Gallagher's full singular-series average and
all intervening reductions are proved unconditionally.
-/

open Filter
open scoped Topology

namespace GPY.Reduction

open GPY.BVStandard GPY.LocalUniformInput GPY.LocalGallagher GPY.LocalReduction

/-- The target cofinal `C = 0` inequality, conditional on three explicit,
currently unproved analytic inputs. -/
theorem small_gap_of_powerBV_and_uniform_local
    (hBV : PowerLevelEndpointBV)
    (hmass : UniformLocalMassEvaluation)
    (hprime : UniformLocalPrimeEvaluations) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, Erdos5.normalizedGap n < ε :=
  small_gap_of_BV_and_local (gpyMaxBV_of_powerLevelEndpointBV hBV)
    (localMainEstimates_of_uniform hmass hprime)

/-- Under the same inputs the normalized consecutive prime gaps have a
strictly increasing subsequence converging to the specified value `0`. -/
theorem zero_subsequence_of_powerBV_and_uniform_local
    (hBV : PowerLevelEndpointBV)
    (hmass : UniformLocalMassEvaluation)
    (hprime : UniformLocalPrimeEvaluations) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 0) :=
  zero_subsequence_of_BV_and_local (gpyMaxBV_of_powerLevelEndpointBV hBV)
    (localMainEstimates_of_uniform hmass hprime)

#print axioms small_gap_of_powerBV_and_uniform_local
#print axioms zero_subsequence_of_powerBV_and_uniform_local

end GPY.Reduction
