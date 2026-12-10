import Mathlib

/-! Optional scalar adapter for the physical density in f559 (real `K`). -/
namespace Erdos970.DirtyDictionary6
open Filter Real

theorem density_lower {L : ℝ} (hL : 1000 ≤ L) (K : ℝ) :
    L^(-(3*K+1)) ≤ ((L^K)⁻¹)^3 / 1000 := by
  have h : 0 < L := (by norm_num : (0 : ℝ) < 1000).trans_le hL
  have h3 : L^(3*K) = (L^K)^3 := by
    rw [mul_comm 3 K, ← rpow_mul_natCast h.le K 3]
    norm_num
  calc
    L^(-(3*K+1)) = ((L^K)⁻¹)^3 / L := by
      rw [rpow_neg h.le, rpow_add h, rpow_one, h3, div_eq_mul_inv, inv_pow]
      simp only [mul_inv_rev, mul_comm]
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by norm_num) hL

/-- Natural H, all real bias exponents after the H threshold. -/
theorem eventually_density_lower : ∀ᶠ H : ℕ in atTop, ∀ K : ℝ,
    (log (H:ℝ))^(-(3*K+1)) ≤ (((log (H:ℝ))^K)⁻¹)^3 / 1000 := by
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (1000 : ℝ)] with H hL K
  exact density_lower hL K

end Erdos970.DirtyDictionary6
