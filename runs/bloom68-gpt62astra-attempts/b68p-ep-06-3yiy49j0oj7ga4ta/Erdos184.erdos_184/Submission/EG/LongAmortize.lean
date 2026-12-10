import Submission.EG.DenseDefs

/-! The `+1` in this potential allows a step to remove the very last edge. -/
namespace EG.Long

/-- If a batch spends at least `e / (8*K)` edges then its unit cost is
paid by the drop in `16*K*log(e+1)`, also when extra edges are frozen. -/
lemma pay_step {e r m K : ℝ} (he : 1 ≤ e) (hr : 0 ≤ r) (hK : 0 < K)
    (hg : e ≤ 8*K*m) (hdel : r+m ≤ e) :
    1 + 16*K*Real.log (r+1) ≤ 16*K*Real.log (e+1) := by
  have he' : 0 < e+1 := by linarith
  have hr' : 0 < r+1 := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hr' he')
  rw [Real.log_div hr'.ne' he'.ne'] at hlog
  have hdiff : (e-r)/(e+1) ≤ Real.log (e+1) - Real.log (r+1) := by
    have hid : (e-r)/(e+1) = 1 - (r+1)/(e+1) := by field_simp; ring
    linarith
  have hcharge : 1 ≤ (16*K)*((e-r)/(e+1)) := by
    rw [← mul_div_assoc, le_div_iff₀ he', one_mul]
    linarith only [he, hg, mul_le_mul_of_nonneg_left hdel (show 0 ≤ 16*K by positivity)]
  linarith only [hcharge, mul_le_mul_of_nonneg_left hdiff (show 0 ≤ 16*K by positivity)]

end EG.Long
