import Submission.Proof.SmallAP128Theta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Exact Abel conversion for the *specified* AP prime count and Li. The
endpoint 2 and its boundary term are not discarded. -/
namespace Erdos970.Research.SmallAP128
open Real Finset Filter MeasureTheory Affine128
open scoped Topology Classical Interval
noncomputable section

private def wLog (t : ℝ) := 1/(t*(log t)^2)

private theorem wLog_deriv (t : ℝ) : deriv (fun u : ℝ => (log u)⁻¹) t = -wLog t := by rw [deriv_inv_log_apply,wLog]; ring

private theorem wLog_cont {l u : ℝ} (l1 : 1 < l) (lu : l ≤ u) : ContinuousOn wLog (Set.uIcc l u) := by
  rw [Set.uIcc_of_le lu]; intro t ht; have t1 := l1.trans_le ht.1; have tn := (zero_lt_one.trans t1).ne'; have ln := (log_pos t1).ne'; unfold wLog; fun_prop (disch := positivity)

private theorem invlog_cont {l u : ℝ} (l1 : 1 < l) (lu : l ≤ u) : ContinuousOn (fun t : ℝ => (log t)⁻¹) (Set.uIcc l u) := by
  rw [Set.uIcc_of_le lu]; intro t ht; exact (differentiableAt_inv_log (by linarith only [l1,ht.1]) (by linarith only [l1,ht.1]) (by linarith only [l1,ht.1])).continuousAt.continuousWithinAt

private theorem class_pi_abel {q : ℕ} (a : ZMod q) {x : ℝ} (x2 : 2 ≤ x) : (piClass x q a:ℝ)=thetaClass a x/log x+∫ t in (2:ℝ)..x,wLog t*thetaClass a t := by
  have eqn : (piClass x q a:ℝ)= ∑ n∈Icc 0 ⌊x⌋₊,(log n)⁻¹*thetaCoeff a n := by
    simp only [piClass,Nat.primesLE_eq_filter_Icc_zero,filter_filter,card_eq_sum_ones,Nat.cast_sum,sum_filter]; refine sum_congr rfl fun n _ => ?_
    by_cases h : n.Prime ∧ (n:ZMod q)=a
    · have ln := (log_pos (Nat.one_lt_cast.mpr h.1.one_lt : 1 < (n:ℝ))).ne'; simp [thetaCoeff,h,ln]
    · simp [thetaCoeff,h]
  rw [eqn,sum_mul_eq_sub_integral_mul₁ (f:=fun t : ℝ => (log t)⁻¹) (thetaCoeff a) (by simp [thetaCoeff]) (by simp [thetaCoeff]),←intervalIntegral.integral_of_le x2]
  · simp only [wLog_deriv,neg_mul,intervalIntegral.integral_neg,sub_neg_eq_add,thetaClass,div_eq_inv_mul]
  · intro t ht; exact differentiableAt_inv_log (by linarith only [ht.1]) (by linarith only [ht.1]) (by linarith only [ht.1])
  · rw [←Set.uIcc_of_le x2]; apply ContinuousOn.integrableOn_uIcc; exact (wLog_cont (by norm_num) x2).neg.congr (fun t _ => wLog_deriv t)

private theorem li_abel {x : ℝ} (x2 : 2 ≤ x) : Li x=x/log x-2/log 2+∫ t in (2:ℝ)..x,wLog t*t := by
  let f := fun u : ℝ => (log u)⁻¹
  have negW : IntervalIntegrable (fun t => -wLog t) volume 2 x := (wLog_cont (by norm_num) x2).neg.intervalIntegrable
  have v : ∫ t in (2:ℝ)..x,(1:ℝ)*f t+t*(-wLog t)=x*f x-2*f 2 := by
    apply intervalIntegral.integral_deriv_mul_eq_sub (u:=fun t : ℝ => t) (v:=f) (fun t _ => hasDerivAt_id t) _ intervalIntegrable_const negW
    intro t ht; rw [Set.uIcc_of_le x2] at ht; have u := (differentiableAt_inv_log (by linarith only [ht.1] : t≠0) (by linarith only [ht.1]) (by linarith only [ht.1])).hasDerivAt; rwa [wLog_deriv] at u
  have i1 : IntervalIntegrable (fun t => 1*f t) volume 2 x := by simpa only [one_mul] using (invlog_cont (by norm_num) x2).intervalIntegrable
  have i2 : IntervalIntegrable (fun t : ℝ => t*(-wLog t)) volume 2 x := negW.continuousOn_mul continuousOn_id
  rw [intervalIntegral.integral_add i1 i2] at v
  simp only [one_mul,mul_neg,intervalIntegral.integral_neg] at v
  have eqn : (∫ t in (2:ℝ)..x,wLog t*t) = ∫ t in (2:ℝ)..x,t*wLog t := intervalIntegral.integral_congr fun t _ => mul_comm ..
  rw [eqn]; dsimp only [Li,f] at v ⊢; rw [div_eq_mul_inv,div_eq_mul_inv]; linarith only [v]

private theorem wTheta_int {q : ℕ} (a : ZMod q) {l u : ℝ} (l1 : 1 < l) (lu : l ≤ u) : IntervalIntegrable (fun t => wLog t*thetaClass a t) volume l u := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le lu]; apply integrableOn_mul_sum_Icc (thetaCoeff a) (zero_lt_one.trans l1).le
  apply ContinuousOn.integrableOn_Icc; simpa only [Set.uIcc_of_le lu] using wLog_cont l1 lu

/-- Centered exact partial summation; φ scales the main only. -/
theorem class_partial {q : ℕ} (a : ZMod q) {x : ℝ} (x2 : 2 ≤ x) :
    (piClass x q a:ℝ)-Li x/q.totient=(thetaClass a x-x/q.totient)/log x+(2/log 2)/q.totient+
      ∫ t in (2:ℝ)..x, (thetaClass a t-t/q.totient)/(t*(log t)^2) := by
  rw [class_pi_abel a x2,li_abel x2]; let φ := (q.totient:ℝ)
  have nw : IntervalIntegrable (fun t => wLog t*t) volume 2 x := (wLog_cont (by norm_num) x2).intervalIntegrable.mul_continuousOn continuousOn_id
  have split : (∫ t in (2:ℝ)..x,(thetaClass a t-t/φ)/(t*(log t)^2))=(∫ t in (2:ℝ)..x,wLog t*thetaClass a t)-(∫ t in (2:ℝ)..x,wLog t*t)/φ := by
    rw [←intervalIntegral.integral_div,←intervalIntegral.integral_sub (wTheta_int a (by norm_num) x2) (nw.div_const φ)]
    apply intervalIntegral.integral_congr; intro t _; dsimp [wLog]; ring
  change _=(_-x/φ)/log x+_/φ+_; rw [split]; dsimp [φ]; ring

/-- Integration error is integrable on the actual interval, not a boundedness
assumption on a real-valued model for the prime counts. -/
theorem error_integrable {q : ℕ} (a : ZMod q) {l u : ℝ} (l1 : 1 < l) (lu : l ≤ u) : IntervalIntegrable (fun t => (thetaClass a t-t/q.totient)/(t*(log t)^2)) volume l u := by
  have e : (fun t => (thetaClass a t-t/q.totient)/(t*(log t)^2))=(fun t => wLog t*thetaClass a t)-(fun t => wLog t*t)/(fun _ => (q.totient:ℝ)) := by funext t; simp only [Pi.sub_apply,Pi.div_apply,wLog]; ring
  rw [e]; exact (wTheta_int a l1 lu).sub (((wLog_cont l1 lu).intervalIntegrable.mul_continuousOn continuousOn_id).div_const _)

end
end Erdos970.Research.SmallAP128
