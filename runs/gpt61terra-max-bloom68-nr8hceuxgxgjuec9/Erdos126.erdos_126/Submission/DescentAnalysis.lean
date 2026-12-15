import Submission.Basic

/-!
# Numerical estimates for height descent

This file contains the purely numerical part of §5.  In particular, it does
not depend on an iteration theorem, an anchor theorem, or the Vandermonde
argument.  The natural-number interface at the end can be applied to the
height and relative-height bounds produced by those arguments.
-/

namespace Erdos126Support.DescentAnalysis

/-- The exponential decay after `k` steps is strong enough for the relative
height exponent `k² + k`. -/
theorem two_mul_sq_add_le_four_pow (k : ℕ) (hk : 2 ≤ k) :
    2 * (k ^ 2 + k) ≤ 4 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      calc
        2 * ((k + 1) ^ 2 + (k + 1)) ≤ 4 * (2 * (k ^ 2 + k)) := by nlinarith
        _ ≤ 4 * 4 ^ k := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (k + 1) := by rw [pow_succ]; ring

/-- A convenient lower bound on `log 2`. -/
theorem one_half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  exact (show (1 / 2 : ℝ) < 0.6931471803 by norm_num).trans Real.log_two_gt_d9

/-- An explicit strict upper bound on `log 2`.  The strictness is needed at
`k = 2`, where the accompanying polynomial estimate is an equality. -/
theorem log_two_lt_seven_tenths : Real.log 2 < (7 / 10 : ℝ) := by
  exact Real.log_two_lt_d9.trans (by norm_num)

/-- For the `k`-step contraction, `(k²+k)4⁻ᵏ ≤ 1/2`. -/
theorem quarter_pow_mul_sq_add_le_half (k : ℕ) (hk : 2 ≤ k) :
    ((k : ℝ) ^ 2 + k) * (1 / 4 : ℝ) ^ k ≤ 1 / 2 := by
  have hpow : (2 : ℝ) * ((k : ℝ) ^ 2 + k) ≤ (4 : ℝ) ^ k := by
    exact_mod_cast two_mul_sq_add_le_four_pow k hk
  rw [div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ k)]
  linarith

/-- A relative-height power bound yields a logarithmic bound with the same
exponent.  This works for all positive real heights, even below one. -/
theorem log_two_mul_le_of_pow_bound (K : ℕ) (H R : ℝ)
    (hK : 1 ≤ K) (hH : 0 < H) (hR : 0 < R) (hrel : H ≤ R ^ K) :
    Real.log (2 * H) ≤ (K : ℝ) * Real.log (2 * R) := by
  have hlog := Real.log_le_log hH hrel
  rw [Real.log_pow] at hlog
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hprod : 0 ≤ ((K : ℝ) - 1) * Real.log 2 :=
    mul_nonneg (sub_nonneg.mpr hKr) hlog2
  rw [Real.log_mul (by norm_num) hH.ne', Real.log_mul (by norm_num) hR.ne']
  nlinarith

/-- The final numerical estimate, uniformly for every real `x ≥ 2`. -/
theorem log_constant_lt_seven_mul_cube (x : ℝ) (hx : 2 ≤ x) :
    (8 / 3 : ℝ) * (x ^ 2 + x) * (2 * x + 1) * Real.log 2 < 7 * x ^ 3 := by
  have hx0 : 0 < x := by linarith
  have hcoeff : 0 < (8 / 3 : ℝ) * (x ^ 2 + x) * (2 * x + 1) := by positivity
  have hpoly : 0 ≤ x * (x - 2) * (7 * x + 2) :=
    mul_nonneg (mul_nonneg hx0.le (sub_nonneg.mpr hx)) (by positivity)
  calc
    (8 / 3 : ℝ) * (x ^ 2 + x) * (2 * x + 1) * Real.log 2
        < (8 / 3 : ℝ) * (x ^ 2 + x) * (2 * x + 1) * (7 / 10) :=
          mul_lt_mul_of_pos_left log_two_lt_seven_tenths hcoeff
    _ ≤ 7 * x ^ 3 := by nlinarith [hpoly]

/-- Combining a power bound with the `k`-step logarithmic contraction gives
the explicit bound preceding (15). -/
theorem log_height_le_explicit (k : ℕ) (H R : ℝ)
    (hk : 2 ≤ k) (hH : 1 ≤ H) (hR : 1 ≤ R)
    (hrel : H ≤ R ^ (k ^ 2 + k))
    (hdesc : Real.log (2 * R) ≤ (1 / 4 : ℝ) ^ k * Real.log (2 * H) +
      (4 / 3 : ℝ) * (2 * (k : ℝ) + 1) * Real.log 2) :
    Real.log (2 * H) ≤
      (8 / 3 : ℝ) * ((k : ℝ) ^ 2 + k) * (2 * (k : ℝ) + 1) * Real.log 2 := by
  have hHpos : 0 < H := by linarith
  have hRpos : 0 < R := by linarith
  have hKnat : 1 ≤ k ^ 2 + k := by omega
  have hKnonneg : 0 ≤ (k : ℝ) ^ 2 + k := by positivity
  have hheight : Real.log (2 * H) ≤ ((k : ℝ) ^ 2 + k) * Real.log (2 * R) := by
    have hh := log_two_mul_le_of_pow_bound (k ^ 2 + k) H R hKnat hHpos hRpos hrel
    push_cast at hh
    exact hh
  have hdesc' := mul_le_mul_of_nonneg_left hdesc hKnonneg
  have hnonneg : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by nlinarith)
  have hdecay := mul_le_mul_of_nonneg_right (quarter_pow_mul_sq_add_le_half k hk) hnonneg
  have hhalf : Real.log (2 * H) ≤ (1 / 2 : ℝ) * Real.log (2 * H) +
      ((k : ℝ) ^ 2 + k) * ((4 / 3 : ℝ) * (2 * (k : ℝ) + 1) * Real.log 2) := by
    nlinarith [hheight, hdesc', hdecay]
  nlinarith [hhalf]

/-- The numerical conclusion of the descent, for real heights at least one. -/
theorem log_height_lt_seven_mul_cube_real (k : ℕ) (H R : ℝ)
    (hk : 2 ≤ k) (hH : 1 ≤ H) (hR : 1 ≤ R)
    (hrel : H ≤ R ^ (k ^ 2 + k))
    (hdesc : Real.log (2 * R) ≤ (1 / 4 : ℝ) ^ k * Real.log (2 * H) +
      (4 / 3 : ℝ) * (2 * (k : ℝ) + 1) * Real.log 2) :
    Real.log (2 * H) < 7 * (k : ℝ) ^ 3 := by
  have hkreal : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact (log_height_le_explicit k H R hk hH hR hrel hdesc).trans_lt
    (log_constant_lt_seven_mul_cube (k : ℝ) hkreal)

/-- Natural-height interface: the power comparison remains a natural-number
inequality and only the logarithms and the conclusion are real. -/
theorem log_height_lt_seven_mul_cube (k H R : ℕ)
    (hk : 2 ≤ k) (hH : 1 ≤ H) (hR : 1 ≤ R)
    (hrel : H ≤ R ^ (k ^ 2 + k))
    (hdesc : Real.log (2 * (R : ℝ)) ≤ (1 / 4 : ℝ) ^ k * Real.log (2 * (H : ℝ)) +
      (4 / 3 : ℝ) * (2 * (k : ℝ) + 1) * Real.log 2) :
    Real.log (2 * (H : ℝ)) < 7 * (k : ℝ) ^ 3 := by
  apply log_height_lt_seven_mul_cube_real k H R hk _ _ _ hdesc
  · exact_mod_cast hH
  · exact_mod_cast hR
  · exact_mod_cast hrel

/-- The `k`-step loss and the relaxed bounded-height threshold fit within
`34k⁶` for `k ≥ 2`.  All terms here are natural numbers. -/
theorem k_step_budget_le_34 (k : ℕ) (hk : 2 ≤ k) :
    5 * k ^ 4 + k * (64 * k ^ 4 + 2 * k) ≤ 34 * k ^ 6 := by
  have hpow : k ^ 2 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h2k : 2 * k ≤ k ^ 2 := by
    have h := Nat.mul_le_mul_right k hk
    nlinarith
  have hcoeff : 64 * k + 7 ≤ 34 * k ^ 2 := by nlinarith
  calc
    5 * k ^ 4 + k * (64 * k ^ 4 + 2 * k) ≤ (64 * k + 7) * k ^ 4 := by
      nlinarith [hpow]
    _ ≤ (34 * k ^ 2) * k ^ 4 := Nat.mul_le_mul_right _ hcoeff
    _ = 34 * k ^ 6 := by ring

/-- The same budget is available for any `j ≤ k` descent steps. -/
theorem descent_budget_le_34 (k j : ℕ) (hk : 2 ≤ k) (hj : j ≤ k) :
    5 * k ^ 4 + j * (64 * k ^ 4 + 2 * k) ≤ 34 * k ^ 6 := by
  calc
    5 * k ^ 4 + j * (64 * k ^ 4 + 2 * k) ≤
        5 * k ^ 4 + k * (64 * k ^ 4 + 2 * k) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _
    _ ≤ 34 * k ^ 6 := k_step_budget_le_34 k hk

/-- A cardinality exceeding `34k⁶` supplies the strict threshold needed to
run any `j ≤ k` steps of the descent. -/
theorem descent_budget_lt_of_card_gt (k j n : ℕ) (hk : 2 ≤ k) (hj : j ≤ k)
    (hn : 34 * k ^ 6 < n) :
    5 * k ^ 4 + j * (64 * k ^ 4 + 2 * k) < n :=
  (descent_budget_le_34 k j hk hj).trans_lt hn

/-- The `k`-step cardinality threshold in the exact form used by descent. -/
theorem k_step_budget_lt_of_card_gt (k n : ℕ) (hk : 2 ≤ k)
    (hn : 34 * k ^ 6 < n) :
    5 * k ^ 4 + k * (64 * k ^ 4 + 2 * k) < n :=
  (k_step_budget_le_34 k hk).trans_lt hn

end Erdos126Support.DescentAnalysis
