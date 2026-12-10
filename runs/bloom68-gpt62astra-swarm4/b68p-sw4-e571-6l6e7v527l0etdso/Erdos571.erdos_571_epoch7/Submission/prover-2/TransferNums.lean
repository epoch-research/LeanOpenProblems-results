import FormalConjecturesUtil

/-! # Converting a degree-power inequality to a degree bound -/

namespace E571

/-- Cancel the common degree power and take the positive reciprocal power. -/
theorem deg_rpow_bound {δ N k : ℕ} {d C : ℝ}
    (hδ : 0 < δ) (hN : 0 < N) (hk : 0 < k) (hd0 : 0 ≤ d) (hd1 : d < 1) (hC : 0 < C)
    (h : (δ : ℝ) ^ (k + 2) ≤ C * N * (δ : ℝ) ^ (1 + d)) :
    (δ : ℝ) ≤ C ^ (1 / ((k : ℝ) + 1 - d)) * (N : ℝ) ^ (1 / ((k : ℝ) + 1 - d)) := by
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have he : 0 < (k : ℝ) + 1 - d := by linarith only [hk', hd1]
  have hexp : (k : ℝ) + 1 - d + (1 + d) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
  have hp : (δ : ℝ) ^ ((k : ℝ) + 1 - d) ≤ C * N := by
    apply le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hδ' (1 + d))
    rw [← Real.rpow_add_of_nonneg hδ'.le he.le (add_nonneg zero_le_one hd0), hexp,
      Real.rpow_natCast]
    exact h
  simpa only [one_div, Real.rpow_rpow_inv hδ'.le he.ne', Real.mul_rpow hC.le hN'.le] using
    Real.rpow_le_rpow (Real.rpow_nonneg hδ'.le _) hp (inv_nonneg.mpr he.le)

end E571
