import Submission.ExtraDef

/-!
# Cost of progressions beyond the medium range

Above `edge X`, even the unsifted progression count is small enough to
sum over the available `√X` moduli, without any primality hypothesis.
-/

set_option autoImplicit false
noncomputable section
namespace E970
open Real Finset Filter

/-- Bound the total contribution from moduli larger than `edge X`. -/
theorem large_cost : LargeCost := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1,
    tendsto_log_atTop.eventually
      (isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1/4 by norm_num))] with X hX he hs
  intro a Q hQ hlarge
  change 1 ≤ log (log X) at he
  have hx := zero_lt_one.trans hX
  have hl := log_pos hX
  have hr := sqrt_pos.mpr hx
  -- Absorb the rounding error of one term per progression.
  have hone : 1 ≤ √X / (log X)^2 := by
    apply (one_le_div (pow_pos hl 2)).mpr
    apply (log_le_log_iff (pow_pos hl 2) hr).mp
    rw [log_pow, Nat.cast_ofNat, log_sqrt hx.le]
    have h : log (log X) ≤ 1/4 * log X := by
      apply (le_abs_self _).trans
      simpa only [id_eq, Real.norm_eq_abs, abs_of_pos hl] using hs
    linarith only [h]
  have hEdge : 0 < edge X := mul_pos hr (pow_pos hl 2)
  have hedge : X / edge X = √X / (log X)^2 := by
    apply (div_eq_iff hEdge.ne').mpr
    rw [edge, mul_left_comm, div_mul_cancel₀ _ (pow_pos hl 2).ne', mul_self_sqrt hx.le]
  have hcol (p : ℕ) (hp : p ∈ Q) :
      col X a p (rootCut X) ≤ 2 * (√X / (log X)^2) := by
    have hp0 : 0 < p := by exact_mod_cast hEdge.trans (hlarge p hp)
    have hdiv := div_le_div_of_nonneg_left hx.le hEdge (hlarge p hp).le
    rw [hedge] at hdiv
    linarith only [col_bound hx.le a p (rootCut X) hp0, hdiv, hone]
  calc
    _ ≤ Q.card • (2 * (√X / (log X)^2)) := sum_le_card_nsmul _ _ _ hcol
    _ ≤ √X * (2 * (√X / (log X)^2)) := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hQ (by positivity)
    _ = 2 * X / (log X)^2 := by
      rw [← mul_div_assoc, ← mul_div_assoc, mul_left_comm, mul_self_sqrt hx.le]
    _ ≤ _ := div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) he)
      (sq_nonneg _)

end E970
