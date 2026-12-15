import Submission.RootDef

/-! # Summing the rectangular bounds over both prime bands -/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Real Finset Filter

/-- Sum first in the second prime, keeping the first dyadic block fixed,
then in the first prime. The two band constants are absorbed in `J'`. -/
theorem cross (hf : Face) (hb : Bands) : Cross := by
  obtain ⟨c, hc, hfirst⟩ := hb 0.35 0.36 0.37 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨d, hd, hsecond⟩ := hb 0.16 0.17 0.18 (by norm_num) (by norm_num) (by norm_num)
  intro K J hK _hJ
  let J' := max 1 (J / (c*d))
  have hJ' : 1 ≤ J' := le_max_left _ _
  have hscale : J ≤ c*d*J' := (div_le_iff₀' (mul_pos hc hd)).mp (le_max_right _ _)
  filter_upwards [hf K J' hK hJ', tendsto_log_atTop.eventually hfirst,
    tendsto_log_atTop.eventually hsecond, eventually_ge_atTop (0 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1] with X hface h₁ h₂ hX hL
  intro a G hG
  let W := J' * X * log (log X) / (log X)^2
  have he : 0 ≤ log (log X) := log_nonneg hL
  have hW : 0 ≤ W := by
    have : 0 < J' := zero_lt_one.trans_le hJ'
    unfold W
    positivity
  calc
    J * X * log (log X) / (log X)^2 ≤ c*d*J' * X * log (log X) / (log X)^2 := by
      gcongr
    _ = c * (d * W) := by unfold W; ring
    _ ≤ ∑ r ∈ first X, ∑ s ∈ second X, G true (r*s) s := by
      refine h₁ (fun r ↦ ∑ s ∈ second X, G true (r*s) s) (d * W)
        (fun r ↦ sum_nonneg fun s _ ↦ hG.nonneg _ _ _) (mul_nonneg hd.le hW) ?_
      intro R hR hRlo hRhi
      rw [mul_assoc d W, mul_div_assoc d, sum_comm]
      refine h₂ (fun s ↦ ∑ r ∈ block R, G true (r*s) s) (W * (block R).card / R)
        (fun s ↦ sum_nonneg fun r _ ↦ hG.nonneg _ _ _) (by positivity) ?_
      intro S hS hSlo hShi
      rw [sum_comm]
      exact hface a G hG R S hR hS hRlo hRhi hSlo hShi

end E970.Tree
