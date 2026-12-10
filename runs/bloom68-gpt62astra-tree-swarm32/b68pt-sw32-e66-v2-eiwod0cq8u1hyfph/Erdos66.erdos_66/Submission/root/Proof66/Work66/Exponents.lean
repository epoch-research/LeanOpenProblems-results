import Submission.Proof66.Work66.ProbTail

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66.ProbTail
open Real
noncomputable def tiltExp (w t M K : ℝ) : ℝ := (-t*K + (exp t-1)*M) / w

private theorem upper_step {M T ε w d : ℝ}
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hMT : M ≤ 3*T)
    (hε : 0 < ε) (he : ε ≤ 1) (hw : 0 < w) (hwd : w ≤ d) :
    tiltExp w (ε/16) M (M+ε*T/2) ≤ -(ε^2*T)/(64*d) := by
  have hx : |ε/16| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hrem := (abs_le.mp (abs_exp_sub_one_sub_id_le hx)).2
  have hnum : -(ε/16)*(M+ε*T/2)+(exp (ε/16)-1)*M ≤ -(ε^2*T)/64 := by
    nlinarith [mul_le_mul_of_nonneg_right hrem hM,
      mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hMT), mul_nonneg (sq_nonneg ε) hT]
  unfold tiltExp
  calc _ ≤ (-(ε^2*T)/64)/w := (div_le_div_iff_of_pos_right hw).mpr hnum
       _ ≤ (-(ε^2*T)/64)/d := by
         rw [div_eq_mul_inv _ w, div_eq_mul_inv _ d]
         exact mul_le_mul_of_nonpos_left (inv_anti₀ hw hwd) (by nlinarith [mul_nonneg (sq_nonneg ε) hT])
       _ = _ := by ring

private theorem lower_step {M T ε w d : ℝ}
    (hT : 0 ≤ T) (hMT : M ≤ 3*T)
    (hε : 0 < ε) (he : ε ≤ 1) (hw : 0 < w) (hwd : w ≤ d) :
    tiltExp w (-(ε/16)) M (M-ε*T/2) ≤ -(ε^2*T)/(64*d) := by
  have hx : |-(ε/16)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hrem := (abs_le.mp (abs_exp_sub_one_sub_id_le hx)).2
  have hnum : -(-(ε/16))*(M-ε*T/2)+(exp (-(ε/16))-1)*M ≤ -(ε^2*T)/64 := by
    by_cases hM : 0 ≤ M
    · nlinarith [mul_le_mul_of_nonneg_right hrem hM,
        mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hMT), mul_nonneg (sq_nonneg ε) hT]
    · have hR := add_one_le_exp (-(ε/16))
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hR) (le_of_not_ge hM),
        mul_nonneg (sq_nonneg ε) hT]
  unfold tiltExp
  calc _ ≤ (-(ε^2*T)/64)/w := (div_le_div_iff_of_pos_right hw).mpr hnum
       _ ≤ (-(ε^2*T)/64)/d := by
         rw [div_eq_mul_inv _ w, div_eq_mul_inv _ d]
         exact mul_le_mul_of_nonpos_left (inv_anti₀ hw hwd) (by nlinarith [mul_nonneg (sq_nonneg ε) hT])
       _ = _ := by ring

/-- The sum of the two intermediate upper tail bounds: first from `μ` to `μ+εT/2`
    at scale `b`, then to the requested target `μ+εT` at scale `d`. -/
theorem twoStageUpper {μ T ε b d : ℝ}
    (hμ : 0 ≤ μ) (hμT : μ ≤ 2*T) (hε : 0 < ε) (he : ε ≤ 1) (hb : 0 < b) (hbd : b ≤ d) :
    exp (tiltExp b (ε/16) μ (μ+ε*T/2)) +
      exp (tiltExp d (ε/16) (μ+ε*T/2) (μ+ε*T)) ≤ 2*exp (-(ε^2*T)/(64*d)) := by
  have hT : 0 ≤ T := by linarith
  have h₁ := upper_step (M:=μ) hT hμ (by linarith) hε he hb hbd
  have hsup : μ+ε*T/2 ≤ 3*T := by nlinarith [mul_le_mul_of_nonneg_right he hT]
  have h₂ := upper_step (M:=μ+ε*T/2) hT (by positivity) hsup hε he (hb.trans_le hbd) le_rfl
  rw [show μ+ε*T/2 + ε*T/2 = μ+ε*T by ring] at h₂
  linarith [exp_le_exp.mpr h₁, exp_le_exp.mpr h₂]

/-- Lower-tail counterpart. When `μ - ε*T/2` is negative, the exponent inequality
    still holds since `exp t - 1 - t` is nonnegative. -/
theorem twoStageLower {μ T ε b d : ℝ}
    (hμ : 0 ≤ μ) (hμT : μ ≤ 2*T) (hε : 0 < ε) (he : ε ≤ 1) (hb : 0 < b) (hbd : b ≤ d) :
    exp (tiltExp b (-(ε/16)) μ (μ-ε*T/2)) +
      exp (tiltExp d (-(ε/16)) (μ-ε*T/2) (μ-ε*T)) ≤ 2*exp (-(ε^2*T)/(64*d)) := by
  have hT : 0 ≤ T := by linarith
  have h₁ := lower_step (M:=μ) hT (by linarith) hε he hb hbd
  have hsup : μ-ε*T/2 ≤ 3*T := by nlinarith [mul_nonneg hε.le hT]
  have h₂ := lower_step (M:=μ-ε*T/2) hT hsup hε he (hb.trans_le hbd) le_rfl
  rw [show μ-ε*T/2 - ε*T/2 = μ-ε*T by ring] at h₂
  linarith [exp_le_exp.mpr h₁, exp_le_exp.mpr h₂]
/-- General two-stage rare-event bound with a proxy `m` and intermediate cutoff `M`. -/
theorem twoStageSparseProxy {μ m M U b d : ℝ}
    (hm : 0 < m) (hμ : μ ≤ m) (hM : m < M) (hU : M < U) (hb : 0 < b) (hd : 0 < d) :
    exp (tiltExp b (log (M/m)) μ M) + exp (tiltExp d (log (U/M)) M U) ≤
      exp (-(M*(log (M/m)-1))/b) + exp (-(U*(log (U/M)-1))/d) := by
  apply add_le_add <;> apply exp_le_exp.mpr
  · unfold tiltExp
    exact div_le_div_of_nonneg_right (by linarith [sparseExponent hm hμ hM]) hb.le
  · unfold tiltExp
    exact div_le_div_of_nonneg_right (by linarith [sparseExponent (hm.trans hM) le_rfl hU]) hd.le

/-- If the mean is at most `β²*T` and the first scale `b` is at most `β*d/ε`,
    use cutoff `β*T`. The evaluated exponent gains `log(ε/β²)` as `β` shrinks. -/
theorem twoStageSparse {μ T ε β b d : ℝ}
    (hT : 0 < T) (hμ : μ ≤ β^2*T) (hβ : 0 < β) (hε : 0 < ε) (he : ε ≤ 1) (hsmall : β ≤ ε^2)
    (hl : 4 ≤ log (1/β)) (hb : 0 < b) (hd : 0 < d) (hscale : ε*b ≤ β*d) :
    exp (tiltExp b (log (1/β)) μ (β*T)) + exp (tiltExp d (log (ε/β)) (β*T) (ε*T)) ≤
      2*exp (-(ε*T*log (ε/β^2))/(8*d)) := by
  have hlog := Real.log_le_log hβ hsmall
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have he₀ := Real.log_nonpos hε.le he
  have hβ' : β < 1 := by
    by_contra! h'
    have hx := Real.log_nonpos (by positivity : 0 ≤ 1/β)
      (by rwa [div_le_one₀ hβ] : 1/β ≤ 1)
    linarith
  have hβε : β < ε := by
    rcases he.eq_or_lt with rfl | hε'
    · exact hβ'
    · exact hsmall.trans_lt (by nlinarith [mul_pos hε (sub_pos.mpr hε')])
  have hB : 0 ≤ log (ε/β^2) := by
    rw [Real.log_div hε.ne' (pow_ne_zero _ hβ.ne'), Real.log_pow]
    rw [one_div,Real.log_inv] at hl
    norm_num
    linarith
  have hA : log (ε/β^2)/8 ≤ log (1/β) - 1 := by
    rw [Real.log_div hε.ne' (pow_ne_zero _ hβ.ne'), Real.log_pow, one_div,Real.log_inv]
    rw [one_div,Real.log_inv] at hl
    norm_num
    linarith
  have hL : log (ε/β^2)/8 ≤ log (ε/β) - 1 := by
    rw [Real.log_div hε.ne' (pow_ne_zero _ hβ.ne'), Real.log_pow, Real.log_div hε.ne' hβ.ne']
    rw [one_div,Real.log_inv] at hl
    norm_num
    linarith
  have hξ : ε*T/d ≤ β*T/b := (div_le_div_iff₀ hd hb).mpr (by nlinarith [mul_le_mul_of_nonneg_right hscale hT.le])
  have hp : ε*T/d*(log (ε/β^2)/8) ≤ β*T/b*(log (1/β)-1) :=
    mul_le_mul hξ hA (by positivity) (by positivity)
  have hp' : ε*T/d*(log (ε/β^2)/8) ≤ ε*T/d*(log (ε/β)-1) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  have hmc : β^2*T < β*T := mul_lt_mul_of_pos_right (by nlinarith [mul_pos hβ (sub_pos.mpr hβ')]) hT
  have hs := twoStageSparseProxy (μ:=μ) (m:=β^2*T) (M:=β*T) (U:=ε*T)
    (by positivity) hμ hmc (mul_lt_mul_of_pos_right hβε hT) hb hd
  rw [show β*T/(β^2*T) = 1/β by field_simp,
      show ε*T/(β*T) = ε/β by field_simp] at hs
  apply hs.trans
  rw [two_mul]
  apply add_le_add <;> apply exp_le_exp.mpr
  · convert neg_le_neg hp using 2 <;> first | rfl | ring
  · convert neg_le_neg hp' using 2 <;> first | rfl | ring

end Erdos66.ProbTail
