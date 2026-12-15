import Submission.Base
import Submission.HighDef
import Submission.Mass
import Submission.SelCoeff
import Submission.Col
import Submission.HighWCoef

/-!
# High Selberg weights

Choose the family before the progression is known. The gain in its sieve
mass over the denominator in the column threshold pays both the required
`y/T` and the error from deleting the low part of the expansion.
-/

set_option autoImplicit false
noncomputable section
namespace E970
open Real Finset Filter

namespace HighW

/-- Uniform separation of the two main terms. For `1 ≤ y ≤ T^c` both
logarithmic denominators are at most `(c+a) log T`, while their difference
is at least `log T / 4`. -/
lemma gap (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ T : ℝ in atTop, ∀ y M : ℝ,
    1 ≤ y → y ≤ T^c → log y/2 + a*log T/2 ≤ M →
    y/T + y/T^3 ≤ y/(log y/2 + a*log T/4) - y/M := by
  let K := (c:ℝ) + a
  have ha1 : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have ha0 := zero_lt_one.trans_le ha1
  have hK : 0 < 8*K^2 := by dsimp [K]; positivity
  filter_upwards [eventually_gt_atTop (1:ℝ),
    isLittleO_log_id_atTop.bound (inv_pos.mpr hK)] with T ht hsmall y M hy hyc hM
  have ht0 := zero_lt_one.trans ht
  have hy0 := zero_lt_one.trans_le hy
  have hl := log_pos ht
  have hlarge : 8*K^2*log T ≤ T := by
    rw [← le_div_iff₀' hK, ← inv_mul_eq_div]
    simpa only [id_eq, Real.norm_of_nonneg ht0.le, Real.norm_of_nonneg hl.le] using hsmall
  let A := log y/2 + a*log T/4
  let B := log y/2 + a*log T/2
  have hly := log_nonneg hy
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hdiff : log T/4 ≤ B - A := by
    dsimp [B, A]
    linarith only [mul_le_mul_of_nonneg_right ha1 hl.le]
  have hupper : B ≤ K*log T := by
    have hlog := log_le_log hy0 hyc
    rw [log_pow] at hlog
    dsimp [B, K]
    linarith only [hlog, hly, mul_nonneg ha0.le hl.le]
  have hprod : A*B ≤ K*log T*(K*log T) :=
    mul_le_mul (le_trans (by linarith only [hdiff, hl] : A ≤ B) hupper) hupper hB.le
      (hB.le.trans hupper)
  have hmain : 2*(A*B) ≤ (B-A)*T := by
    linarith only [hprod, mul_le_mul_of_nonneg_right hlarge hl.le,
      mul_le_mul_of_nonneg_right hdiff ht0.le]
  calc
    _ ≤ y/T + y/T := add_le_add le_rfl
      (div_le_div_of_nonneg_left hy0.le ht0 (le_self_pow₀ ht.le (by decide)))
    _ = 2*y/T := by ring
    _ ≤ y/A - y/B := by
      rw [div_sub_div y y hA.ne' hB.ne', div_le_div_iff₀ ht0 (mul_pos hA hB)]
      linarith only [mul_le_mul_of_nonneg_right hmain hy0.le]
    _ ≤ _ := sub_le_sub_left (div_le_div_of_nonneg_left hy0.le hB hM) _

end HighW

/-- A column exceeding the improved threshold forces a positive weighted
sum of discrepancies on the high squarefree moduli. -/
theorem high_weights : HighWeights := by
  intro a k ha
  filter_upwards [HighW.mass_large a k ha] with b hb
  intro c _
  filter_upwards [eventually_gt_atTop (1:ℝ), hb, HighW.divs_sq a c ha, HighW.gap a c ha]
    with T ht hmass hdiv hgap y hyb hyc
  have hy1 : 1 ≤ y := (one_le_pow₀ ht.le).trans hyb
  obtain ⟨hx, hM⟩ := hmass y hyb
  have hg := hgap y (mass (HighW.indices T y a k)) hy1 hyc hM
  obtain ⟨w, hw, htest⟩ := HighW.finite_weights k ht (zero_lt_one.trans_le hy1) hx (hdiv y hyc)
  refine ⟨w, hw, ?_⟩
  intro x u p hp he hpbig hc
  linarith only [hg, htest x u p hp he hpbig, hc]

end E970
