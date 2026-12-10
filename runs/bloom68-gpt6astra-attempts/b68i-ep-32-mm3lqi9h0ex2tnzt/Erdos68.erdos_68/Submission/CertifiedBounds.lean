import Submission.Estimates

/-!
# A finite denominator exclusion for Erdős Problem 68

This file proves that if the series has a rational value, its reduced denominator
is greater than `10^100`. This is a finite exclusion, not an irrationality proof.
All arithmetic certificates below are checked by Lean's kernel.
-/

namespace Erdos68

private def gridA : ℕ :=
  12534987556999534716433609379057989403692322083320134170638347166409524820489871708902423774706822337182909003318185889784704314932385205724729957983963515376287097757453479623390868524528414228510311967950291310101745839715270767967014654336781374651

private def formP : ℤ :=
  10138725400903802062574407225972041894082713545006564691876673898936930961782296902878686047469413801

private def formQ : ℤ :=
  8088341017332992634409744751350956797733241625161194915099719936012921744537133798241494755517477409

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem grid_certificate : gridNumerator (10 ^ 250) 160 = gridA := by
  decide

set_option maxRecDepth 10000 in
private theorem factorial_certificate : 2 * 10 ^ 250 ≤ Nat.factorial (160 + 2) := by
  decide

private theorem linear_form_bounds :
    0 < (formQ : ℝ) * value - formP ∧
    (formQ : ℝ) * value - formP < 1 / (10 ^ 100 : ℝ) := by
  have h := grid_value_bounds (10 ^ 250) 160 (by norm_num) (by norm_num)
    factorial_certificate
  rw [grid_certificate] at h
  have hq : (0 : ℝ) < formQ := by norm_num [formQ]
  constructor
  · have hm := mul_lt_mul_of_pos_left h.1 hq
    have hb : (formP : ℝ) < (formQ : ℝ) * ((gridA : ℝ) / (10 ^ 250 : ℕ)) := by
      norm_num [formP, formQ, gridA]
    linarith
  · have hm := mul_lt_mul_of_pos_left h.2 hq
    have hb : (formQ : ℝ) * (((gridA : ℝ) + (160 : ℕ) + 1) / (10 ^ 250 : ℕ)) -
        formP < 1 / (10 ^ 100 : ℝ) := by
      norm_num [formP, formQ, gridA]
    linarith

/-- A finite lower bound on any possible reduced rational denominator.
It does not establish that no rational denominator exists. -/
theorem rational_denominator_gt_10_pow_100 (r : ℚ)
    (hr : (∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)) = r) :
    10 ^ 100 < r.den := by
  exact rat_den_gt_of_positive_form value formP formQ (10 ^ 100) (by positivity)
    linear_form_bounds.1 (by
      have h := linear_form_bounds.2
      norm_num at h ⊢
      exact h) r hr

end Erdos68
