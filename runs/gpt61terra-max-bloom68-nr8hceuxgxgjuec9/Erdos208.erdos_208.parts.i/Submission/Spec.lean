import FormalConjecturesUtil
import Submission.Partial.Quartic
import Submission.Partial.FivePointCells
import Submission.Partial.ResultantCount
import Submission.Partial.QuadraticSpacing
import Submission.Partial.FivePointHeightAuto
import Submission.Partial.FivePointGraphPacking
import Submission.Partial.FivePointCluster
import Submission.Partial.FivePointCurveBound
import Submission.Partial.FivePointDegenerate
import Submission.Partial.FivePointDegenerateLinear

/-!
# Erdős Problem 208
*Reference:* [erdosproblems.com/208](https://www.erdosproblems.com/208)
-/

open Filter Real

namespace Erdos208

/-- The sequence of squarefree numbers, denoted by `s` as in Erdős problem 208. -/
noncomputable def erdos208.s : ℕ → ℕ := Nat.nth Squarefree

open erdos208

/--
Let $s_1 < s_2 < \dots$ be the sequence of squarefree numbers. Is it true that
for any $\epsilon > 0$ and large $n$, $s_{n+1} - s_n \ll_\epsilon s_n^\epsilon$?
-/
theorem erdos_208.parts.i : 
    ∀ ε > (0 : ℝ), (fun n => (s (n + 1) - s n : ℝ)) =O[atTop] (fun n => (s n : ℝ)^ε) := by sorry

/-- An unconditional partial result: the requested estimate holds when
`ε ≥ 1/4`. -/
theorem erdos_208.parts.i_at_least_one_fourth (ε : ℝ) (hε : (1 : ℝ) / 4 ≤ ε) :
    (fun n => (s (n + 1) - s n : ℝ)) =O[atTop] (fun n => (s n : ℝ)^ε) := by
  exact Independent208Quartic.bound_of_one_fourth_le ε hε

/-- The full assertion is equivalent to the remaining polynomial-height
interval assertions; the estimates up to degree four are proved unconditionally. -/
theorem erdos_208.parts.i_iff_polynomial_intervals :
    (∀ ε > (0 : ℝ), (fun n => (s (n + 1) - s n : ℝ)) =O[atTop]
      (fun n => (s n : ℝ)^ε)) ↔ Independent208Quartic.PolynomialIntervalsFromFive := by
  exact Independent208Quartic.spec_iff_polynomial_intervals_from_five

end Erdos208

theorem Erdos208.erdos_208.parts.i.disproof : ¬ (type_of% @Erdos208.erdos_208.parts.i) := sorry
