import Submission.Proof.Surplus127

/-! # Eventually the scheduled score beats the weighted-group charge

Fixed `r` comes before the limit; do not turn `(1+log L)^(r+1)` into
a fixed positive power *per slot* in the signal exponent. -/
namespace Erdos970.Research.Group127
open Real Filter
open scoped Topology
noncomputable section

theorem charge_margin (r : ℕ) {C A b : ℝ} (hC : 0<C) (gap : 6*A+5 < b) :
    ∀ᶠ L : ℝ in atTop, 8*L^(-b) * (C*(L^A)^6 * L^5 * (1+log L)^(r+1)) < 1 := by
  let η := b-(6*A+5)
  have hη : 0<η := sub_pos.mpr gap
  let K := 8*C*2^(r+1)
  have hK : 0<K := by dsimp [K]; positivity
  have sm := (isLittleO_log_rpow_rpow_atTop (r+1:ℕ) hη).bound (show 0 < (1:ℝ)/(2*K) by positivity)
  filter_upwards [sm,eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop 1] with L hh hL hlog
  have hl := zero_lt_one.trans hL
  have hl' := zero_le_one.trans hlog
  simp only [rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hl' _),abs_of_pos (rpow_pos_of_pos hl _)] at hh
  have pw : (1+log L)^(r+1) ≤ 2^(r+1)*(log L)^(r+1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have eqn : L^(-b)*(L^A)^6*L^5 = (L^η)⁻¹ := by
    rw [← rpow_natCast (L^A) 6,← rpow_mul hl.le,← rpow_natCast L 5,← rpow_add hl,← rpow_add hl,← rpow_neg hl.le]; congr 1; dsimp [η]; ring
  calc _ ≤ 8*L^(-b)*(C*(L^A)^6*L^5*(2^(r+1)*(log L)^(r+1))) := by gcongr
       _ = (K*(log L)^(r+1)) / L^η := by rw [div_eq_mul_inv,← eqn]; dsimp only [K]; ring
       _ ≤ 1/2 := by rw [div_le_iff₀ (rpow_pos_of_pos hl _)]; calc _ ≤ K*(1/(2*K)*L^η) := mul_le_mul_of_nonneg_left hh hK.le
                                                                   _ = _ := by field_simp
       _ < _ := by norm_num

end
end Erdos970.Research.Group127
