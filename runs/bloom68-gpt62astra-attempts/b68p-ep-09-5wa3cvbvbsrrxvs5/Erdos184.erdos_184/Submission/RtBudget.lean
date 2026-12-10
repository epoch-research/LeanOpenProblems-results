import Submission.Interfaces

/-! Numerical deletion budget from the explicit hypotheses in `EG.Router`. -/
namespace EG.Rt

theorem ban_budget {s b M L p r h z : ℝ} (hs : 0 < s) (hb : s ≤ b) (hM : 0 ≤ M)
    (hL : 1 ≤ L) (hbig : 10^6 * L * (M+s) ≤ s^2)
    (hp : p*s ≤ 64*M) (hr : r ≤ (2+M/b)*(L+1)) (hh : h*(s/16) ≤ 2*M*L)
    (hz : z ≤ p+h+r) : z ≤ s/4 := by
  have hL' : 0 ≤ L := by linarith only [hL]
  have hdiv : M/b ≤ M/s := div_le_div_of_nonneg_left hM hs hb
  have hr' : r ≤ (2+M/s)*(2*L) := hr.trans (mul_le_mul (by linarith only [hdiv])
    (by linarith only [hL]) (by linarith only [hL]) (by positivity))
  have hr'' := mul_le_mul_of_nonneg_right hr' hs.le
  rw [show (2+M/s)*(2*L)*s = 4*L*s+2*M*L by field_simp; ring] at hr''
  apply le_of_mul_le_mul_right _ hs
  linarith only [mul_le_mul_of_nonneg_right hz hs.le, hp, hh, hr'', hbig,
    mul_le_mul_of_nonneg_right hL hM, mul_nonneg hL' hM, mul_nonneg hL' hs.le]

end EG.Rt
