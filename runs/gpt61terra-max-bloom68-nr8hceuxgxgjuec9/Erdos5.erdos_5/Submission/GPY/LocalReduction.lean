import Submission.GPY.MassAsymptoticReduction
import Submission.GPY.PrimeAsymptoticReduction

/-!
# Conditional reduction of zero normalized prime gaps to two explicit inputs

This file records the two genuine remaining analytic ingredients:

* `GPYMaxBV`, the explicit maximal endpoint distribution proposition;
* `LocalMainEstimates`, three asymptotics of finite lcm/root sums, containing
  the GPY divisor-sum evaluations and averaged singular series.

Neither proposition is proved or postulated as an axiom.  Given them, the
previously verified combinatorial errors, moment bridge, and parameter
selection yield cofinally small normalized gaps and a subsequence with limit
exactly zero.
-/

open Filter
open scoped Topology

namespace GPY.LocalReduction

open GPY.Bridge GPY.MomentComponents GPY.MassRemainder GPY.PrimeAggregation
open GPY.MassAsymptoticReduction GPY.PrimeAsymptoticReduction GPY.BVQuantitative

/-- **Unproved analytic proposition:** the three explicit aggregate local
lcm/root sums have the GPY main-term constants.  This is a statement purely
about finite divisor sums and their asymptotics, not an assertion of the
small-gap conclusion. -/
def LocalMainEstimates : Prop :=
  ∀ (eta : ℝ), 0 < eta → ∀ (k ell : ℕ), 0 < k →
    ∀ (δ : ℝ), 0 < δ → δ < 1 / 4 →
      Tendsto (fun X : ℕ =>
        localMass X (window eta X) (level δ X) k ell /
          baseScale X (window eta X) (level δ X) k ell) atTop (𝓝 1) ∧
      Tendsto (fun X : ℕ =>
        localInside X (window eta X) (level δ X) k ell /
          (baseScale X (window eta X) (level δ X) k ell *
            Real.log (level δ X : ℝ))) atTop (𝓝 (GPY.Parameters.coefficient k ell)) ∧
      Tendsto (fun X : ℕ =>
        localOutside X (window eta X) (level δ X) k ell /
          (baseScale X (window eta X) (level δ X) k ell *
            (window eta X : ℝ))) atTop (𝓝 1)

/-- The explicit BV input and local-sum asymptotics imply the three GPY
moment estimates. -/
theorem component_estimates_of_BV_and_local (hBV : GPYMaxBV)
    (hlocal : LocalMainEstimates) : ComponentMomentEstimates := by
  intro eta heta k ell hk δ hδ hδq
  obtain ⟨hmass, hinside, houtside⟩ := hlocal eta heta k ell hk δ hδ hδq
  exact ⟨mass_limit_of_local_limit eta δ heta hδ.le hδq k ell hmass,
    inside_limit_of_local_limit hBV eta δ heta hδ hδq k ell _ hinside,
    outside_limit_of_local_limit hBV eta δ heta hδ hδq k ell _ houtside⟩

/-- Conditional on the two explicitly stated, still-unproved analytic
inputs, the `C=0` cofinal inequality holds. -/
theorem small_gap_of_BV_and_local (hBV : GPYMaxBV) (hlocal : LocalMainEstimates) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, Erdos5.normalizedGap n < ε :=
  small_gap_of_component_estimates (component_estimates_of_BV_and_local hBV hlocal)

/-- The same two hypotheses yield an actual subsequence converging to the
specified value `0`. -/
theorem zero_subsequence_of_BV_and_local (hBV : GPYMaxBV) (hlocal : LocalMainEstimates) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 0) :=
  zero_subsequence_of_component_estimates (component_estimates_of_BV_and_local hBV hlocal)

#print axioms component_estimates_of_BV_and_local
#print axioms small_gap_of_BV_and_local
#print axioms zero_subsequence_of_BV_and_local

end GPY.LocalReduction
