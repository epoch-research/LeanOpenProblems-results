import Submission.HierarchyParams

/-! # The only analytic limiting estimates used in the hierarchy -/
namespace EG.Hierarchy
open Filter

/-- `log(2n)^24 = o(n)` and `log(L)^2 = o(L)`, simultaneously. -/
theorem eventually_log_room : ∀ᶠ n : ℕ in atTop,
    2 ≤ n ∧ 100 ≤ logOrder n ∧ (logOrder n)^24 ≤ n ∧
    (10:ℝ)^14 * (Real.log (logOrder n))^2 ≤ logOrder n := by
  have ht : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hl : Tendsto logOrder atTop atTop := Real.tendsto_log_atTop.comp ht
  have h₁ := ht.eventually ((Real.isLittleO_pow_log_id_atTop (n := 24)).def (show (0:ℝ)<1/2 by norm_num))
  have h₂ := hl.eventually ((Real.isLittleO_pow_log_id_atTop (n := 2)).def (show (0:ℝ)<1/10^14 by norm_num))
  filter_upwards [eventually_ge_atTop 2, hl.eventually_ge_atTop 100, h₁,h₂] with n hn hL hsmall htiny
  change ‖(logOrder n)^24‖ ≤ (1/2:ℝ)*‖2*(n:ℝ)‖ at hsmall
  change ‖(Real.log (logOrder n))^2‖ ≤ (1/10^14:ℝ)*‖logOrder n‖ at htiny
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at hsmall
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (by linarith)] at htiny
  exact ⟨hn,hL,by linarith,by linarith⟩

end EG.Hierarchy
