import Mathlib

namespace Erdos126

open Filter

/-- A cubic cardinality bound forces `f n` to grow faster than `log n`. -/
theorem limit_of_card_bound (f : ℕ → ℕ)
    (hb : ∀ n : ℕ, n ≤ 2 * (f n) * (1 + 8 * (f n)^2) + 2) :
    Filter.Tendsto (fun n : ℕ => (f n : ℝ) / Real.log n) Filter.atTop Filter.atTop := by
  have hcube (n : ℕ) (hn : 2 < n) : n ≤ (3 * f n)^3 := by
    have h := hb n
    cases hf : f n with
    | zero => simp [hf] at h; omega
    | succ k =>
      rw [hf] at h
      ring_nf at h ⊢
      omega
  have hs := (isLittleO_log_rpow_atTop (r := (3 : ℝ)⁻¹) (by norm_num)).natCast_atTop
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [(hs.const_mul_left (3 * b)).bound one_pos, eventually_gt_atTop (2 : ℕ)]
    with n h hn
  have hroot : (n : ℝ) ^ (3 : ℝ)⁻¹ ≤ 3 * (f n : ℝ) := by
    rw [Real.rpow_inv_le_iff_of_pos (Nat.cast_nonneg n) (by positivity) (by norm_num),
      Real.rpow_ofNat]
    exact_mod_cast hcube n hn
  have hlog : 0 < Real.log n := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  apply (le_div_iff₀ hlog).2
  have hmul : 3 * b * Real.log n ≤ (n : ℝ) ^ (3 : ℝ)⁻¹ := calc
    3 * b * Real.log n ≤ |3 * b * Real.log n| := le_abs_self _
    _ ≤ _ := by
      simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
        using h
  linarith only [hmul, hroot]

end Erdos126
