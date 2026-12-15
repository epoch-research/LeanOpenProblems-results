import Mathlib

/-!
# A kernel-checked conditional 32% rough-composite margin

The delay recurrence and integrability of `ω` are explicit hypotheses.  The
logarithmic inequalities, the consequences of those hypotheses, and the
scalar margin are checked here.  This file does not formalize the rough-number
asymptotic, smooth-number distribution, the sieve, the hypothesized
composite decorrelation, or the Carmichael counting conjecture.
-/

open scoped Interval
open Set MeasureTheory intervalIntegral

namespace BuchstabMargin1057

/-- A numerical bound sufficient to control the Buchstab delay recurrence. -/
theorem log_inverse_bound : Real.log ((125:ℝ)/71) ≤ (71:ℝ)/125 := by
  have H := Real.log_div_le_sum_range_add (x := (27:ℝ)/98)
    (by norm_num) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at H
  linarith

theorem log_two_bound : Real.log (2:ℝ) ≤ (88:ℝ)/125 := by
  have H := Real.log_div_le_sum_range_add (x := (1:ℝ)/3)
    (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at H
  linarith

theorem log_rough_sieve_lower :
    (252179:ℝ)/250000 ≤ Real.log ((439:ℝ)/160) := by
  have H := Real.sum_range_le_log_div (x := (279:ℝ)/599)
    (by norm_num) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at H
  linarith

theorem rough_sieve_scalar_lower :
    (421:ℝ)/125 ≤ (2/((599:ℝ)/1000))*Real.log ((439:ℝ)/160) := by
  have H := log_rough_sieve_lower
  norm_num at *
  linarith

/-- The first nontrivial Buchstab interval, bounded by the tangent line
    to log at 125/71. -/
theorem initial_comparison {u : ℝ} (hu : 1 < u) :
    1 + Real.log (u-1) ≤ (71:ℝ)/125 * u := by
  have hp : (0:ℝ) < (u-1)/((125:ℝ)/71) := by positivity
  have H := Real.log_le_sub_one_of_pos hp
  rw [Real.log_div (by linarith : (u-1:ℝ) ≠ 0) (by norm_num)] at H
  have H0 := log_inverse_bound
  linarith

/-- The delayed integral inequality, for any function satisfying the two
    displayed equations and the stated integrability.  These equations are
    hypotheses, not an asserted formalization of the Buchstab function. -/
theorem interval_bound
    (ω : ℝ → ℝ)
    (hbase : ∀ u, 2 ≤ u → u ≤ 3 → u * ω u = 1 + Real.log (u-1))
    (hint : ∀ u, 3 ≤ u → IntervalIntegrable ω volume 2 (u-1))
    (hrec : ∀ u, 3 ≤ u → u * ω u =
      1 + Real.log 2 + ∫ t in (2:ℝ)..u-1, ω t)
    (n : ℕ) :
    ∀ u : ℝ, 2 ≤ u → u ≤ (n:ℝ) + 3 → ω u ≤ (71:ℝ)/125 := by
  induction n with
  | zero =>
    intro u hu2 hu3
    have hu3' : u ≤ 3 := by simpa using hu3
    have H := initial_comparison (u := u) (by linarith)
    rw [← hbase u hu2 hu3'] at H
    have hu0 : 0 < u := by linarith
    nlinarith
  | succ n ih =>
    intro u hu2 hu
    by_cases huold : u ≤ (n:ℝ) + 3
    · exact ih u hu2 huold
    · have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
      have hu3 : 3 ≤ u := by linarith
      have hU : u-1 ≤ (n:ℝ)+3 := by
        push_cast at hu
        linarith
      have h2U : (2:ℝ) ≤ u-1 := by linarith
      have hpoint : ∀ t ∈ Set.Icc (2:ℝ) (u-1), ω t ≤ (71:ℝ)/125 := by
        intro t ht
        exact ih t ht.1 (by linarith [ht.2])
      have hI := intervalIntegral.integral_mono_on h2U (hint u hu3)
        (intervalIntegrable_const) hpoint
      have hconst : (∫ _t in (2:ℝ)..u-1, ((71:ℝ)/125)) = (71:ℝ)/125*(u-3) := by
        simp
        ring
      rw [hconst] at hI
      have hL := log_two_bound
      have hR := hrec u hu3
      have hu0 : 0 < u := by linarith
      nlinarith

theorem bound_at_twentyfive_four
    (ω : ℝ → ℝ)
    (hbase : ∀ u, 2 ≤ u → u ≤ 3 → u * ω u = 1 + Real.log (u-1))
    (hint : ∀ u, 3 ≤ u → IntervalIntegrable ω volume 2 (u-1))
    (hrec : ∀ u, 3 ≤ u → u * ω u =
      1 + Real.log 2 + ∫ t in (2:ℝ)..u-1, ω t) :
    ω (25/4) ≤ (71:ℝ)/125 := by
  have H := interval_bound ω hbase hint hrec 4 ((25:ℝ)/4) (by norm_num) (by norm_num)
  exact H

theorem rough_composite_scalar :
    ((25:ℚ)/4)*(71/125)-1 = 51/20 := by norm_num

theorem improved_sieve_slack :
    (421:ℚ)/125 - (33/25)*(51/20) = 1/500 := by norm_num

theorem conditional_count_slack (ρ total composites : ℝ) (_hρ : 0 ≤ ρ)
    (hlo : (421:ℝ)/125 * ρ ≤ total)
    (hup : composites ≤ (33:ℝ)/25 * ρ * (51/20)) :
    ρ/500 ≤ total - composites := by
  linarith

#print axioms log_inverse_bound
#print axioms log_two_bound
#print axioms log_rough_sieve_lower
#print axioms rough_sieve_scalar_lower
#print axioms initial_comparison
#print axioms interval_bound
#print axioms bound_at_twentyfive_four
#print axioms conditional_count_slack
end BuchstabMargin1057
