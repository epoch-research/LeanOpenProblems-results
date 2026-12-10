import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos713Partial.Prism.PRF

/-- Normalize the finite incidence inequality. The edge term has exactly the
`n^(3/2)` scale from `AtPeak`, and the group-size correction is `(k/n)^2`. -/
theorem scale_lower {a u v n k : ℝ} (hn : 0 < n) (hk : 0 < k)
    (h : 37*a ≤ u + 24*Real.sqrt (3*n)*v) :
    (37*(a/n^2) - 24*Real.sqrt 3*(v/(n^(3/2 : ℝ)))) / (k/n)^2 ≤ u/k^2 := by
  have he : n^(3/2 : ℝ) * Real.sqrt n = n^2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn]; norm_num
  have hs : 24*Real.sqrt 3*(v/n^(3/2 : ℝ)) = (24*Real.sqrt (3*n)*v)/n^2 := by
    rw [← he, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
    field_simp [(Real.sqrt_pos.mpr hn).ne', (Real.rpow_pos_of_pos hn (3/2 : ℝ)).ne']
  apply (div_le_iff₀ (sq_pos_of_pos (div_pos hk hn))).mpr
  calc
    _ = (37*a - 24*Real.sqrt (3*n)*v)/n^2 := by rw [hs]; ring
    _ ≤ u/n^2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg n)
    _ = _ := by field_simp [hk.ne',hn.ne']

end Erdos713Partial.Prism.PRF
