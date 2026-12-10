import Submission.Bounds
import Submission.MixedSums

/-!
# Consequences of the exact mixed-sum count

The injectivity of the noncancelling representations of `2A - A` gives
`m ^ 3 ≤ 6 * N + m ^ 2`. In particular, the extremal cardinality is at most
`(6 * N) ^ (1 / 3) + 1`, and its normalized limsup is at most `6 ^ (1 / 3)`.
This is an upper bound, not the conjectural sharp asymptotic.
-/

namespace Erdos241.MixedBounds

open Basic Bounds Filter
open scoped Topology

/-- Subtracting one from the extremal cardinality absorbs the quadratic error. -/
theorem intervalMax_pred_cube_le (N : ℕ) :
    (intervalMax N 3 - 1) ^ 3 ≤ 6 * N := by
  have h := MixedSums.intervalMax_cube_le N
  cases hm : intervalMax N 3 with
  | zero => simp
  | succ m =>
    simp only [hm, Nat.add_sub_cancel] at *
    nlinarith

/-- A real cube-root bound with an additive error of one. -/
theorem intervalMax_le_rpow_mul_add_one (N : ℕ) :
    (intervalMax N 3 : ℝ) ≤ (6 * (N : ℝ)) ^ ((1 : ℝ) / 3) + 1 := by
  have hc : ((intervalMax N 3 - 1 : ℕ) : ℝ) ^ 3 ≤ 6 * (N : ℝ) := by
    exact_mod_cast intervalMax_pred_cube_le N
  have hr := Real.rpow_le_rpow (by positivity) hc (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [rpow_one_third_cube (Nat.cast_nonneg _)] at hr
  have hm : (intervalMax N 3 : ℝ) ≤ ((intervalMax N 3 - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show intervalMax N 3 ≤ (intervalMax N 3 - 1) + 1 by omega)
  linarith

/-- The finite upper bound, with the cubic scaling factored out. -/
theorem intervalMax_le_const_mul_rpow_add_one (N : ℕ) :
    (intervalMax N 3 : ℝ) ≤
      (6 : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) + 1 := by
  simpa only [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) (Nat.cast_nonneg N)] using
    intervalMax_le_rpow_mul_add_one N

/-- The error in the normalized upper bound is at most the reciprocal cube root. -/
theorem ratio_le_add_inv_rpow {N : ℕ} (hN : 0 < N) :
    ratio N ≤ (6 : ℝ) ^ ((1 : ℝ) / 3) + ((N : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
  rw [ratio, div_le_iff₀ (rpow_one_third_pos hN)]
  simpa only [add_mul, inv_mul_cancel₀ (rpow_one_third_pos hN).ne'] using
    intervalMax_le_const_mul_rpow_add_one N

/-- The reciprocal cube-root error tends to zero. -/
theorem inv_rpow_tendsto_zero :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ ((1 : ℝ) / 3))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      tendsto_natCast_atTop_atTop)

/-- Every constant strictly larger than the mixed-sum upper constant holds eventually. -/
theorem eventually_ratio_lt {c : ℝ} (hc : (6 : ℝ) ^ ((1 : ℝ) / 3) < c) :
    ∀ᶠ N : ℕ in atTop, ratio N < c := by
  have hlim : Tendsto
      (fun N : ℕ ↦ (6 : ℝ) ^ ((1 : ℝ) / 3) + ((N : ℝ) ^ ((1 : ℝ) / 3))⁻¹)
      atTop (𝓝 ((6 : ℝ) ^ ((1 : ℝ) / 3))) := by
    simpa only [add_zero] using inv_rpow_tendsto_zero.const_add
      ((6 : ℝ) ^ ((1 : ℝ) / 3))
  filter_upwards [eventually_gt_atTop 0, hlim.eventually_lt_const hc] with N hN hupper
  exact (ratio_le_add_inv_rpow hN).trans_lt hupper

/-- The exact mixed-sum count improves the elementary normalized limsup bound. -/
theorem limsup_ratio_le : limsup ratio atTop ≤ (6 : ℝ) ^ ((1 : ℝ) / 3) := by
  apply (Filter.limsup_le_iff ratio_isBoundedUnder_ge.isCoboundedUnder_le
    ratio_isBoundedUnder_le).mpr
  intro c hc
  exact eventually_ratio_lt hc

/-- Epsilon form of the upper estimate; the leading constant is still larger than one. -/
theorem eventual_upper_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (intervalMax N 3 : ℝ) ≤
        ((6 : ℝ) ^ ((1 : ℝ) / 3) + ε) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  filter_upwards [eventually_gt_atTop 0,
    eventually_ratio_lt (lt_add_of_pos_right _ hε)] with N hN hupper
  exact (upper_bound_iff_ratio hN).mpr hupper.le

end Erdos241.MixedBounds
