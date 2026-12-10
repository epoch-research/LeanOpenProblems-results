import Submission.Proof.SmallAP128Region

/-! The principal correction is exactly a difference of two ordinary scalar
Perron kernels, so its x-term is paid without a residue-theorem axiom. -/
namespace Erdos970.Research.SmallAP128
open Real Finset Filter Metric MeasureTheory Kernel DirichletCharacter
open scoped Topology Classical Interval
noncomputable section

theorem pole_perron {x c : ℝ} (xp : 0 < x) (cp : 1 < c) (T : ℝ) : perronIntegral (fun s => 1/(s-1)) x c T=(x:ℂ)*truncatedPerronKernel x (c-1) T-truncatedPerronKernel x c T := by
  have a := sub_pos.mpr cp; have cp0 := zero_lt_one.trans cp
  have identity (t : ℝ) : (1/(onLine c t-1))*perronIntegrand x c t=(x:ℂ)*perronIntegrand x (c-1) t-perronIntegrand x c t := by
    let s := onLine c t; have sr : s.re=c := by simp [s,onLine]
    have sn := Complex.ne_zero_of_re_pos (by rwa [sr] : 0 < s.re)
    have s1 : s-1≠0 := Complex.ne_zero_of_re_pos (by simp only [Complex.sub_re,Complex.one_re,sr]; exact a)
    change (1/(s-1))*((x:ℂ)^s/s) = (x:ℂ)*((x:ℂ)^(onLine (c-1) t)/onLine (c-1) t)-(x:ℂ)^s/s
    rw [show onLine (c-1) t=s-1 by dsimp [s,onLine]; push_cast; ring]
    have pow : (x:ℂ)^s=(x:ℂ)*(x:ℂ)^(s-1) := by convert Complex.cpow_add (1:ℂ) (s-1) (Complex.ofReal_ne_zero.mpr xp.ne') using 1 <;> simp
    rw [pow]; field_simp [sn,s1]; ring
  unfold perronIntegral truncatedPerronKernel; simp only [identity]; rw [intervalIntegral.integral_sub ((intervalIntegrable_perronIntegrand xp.ne' a.ne' ..).const_mul _) (intervalIntegrable_perronIntegrand xp.ne' cp0.ne' ..), intervalIntegral.integral_const_mul]; ring

/-- For any character on c>1, the pole term is accounted for with an explicit
remainder independent of q. -/
theorem perron_pole_error {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x c T : ℝ} (x1 : 1 < x) (cp : 1 < c) (tp : 0 < T) :
    ‖perronIntegral (fun s => -deriv χ.LFunction s/χ.LFunction s) x c T-perronIntegral (logField χ) x c T-(if χ=1 then (x-1:ℂ) else 0)‖ ≤ 2*x^c/(π*T*log x) := by
  have xp := zero_lt_one.trans x1; have cp0 := zero_lt_one.trans cp
  by_cases nt : χ=1
  · subst χ; let χ : DirichletCharacter ℂ q := 1; let F := fun s : ℂ => -deriv χ.LFunction s/χ.LFunction s
    have cc (t : ℝ) : 1 < (onLine c t).re := by simpa [onLine] using cp
    have nv (t : ℝ) : onLine c t≠1 := fun h => by have v := cc t; simp [h] at v
    have nz (t : ℝ) : χ.LFunction (onLine c t)≠0 := χ.LFunction_ne_zero_of_one_le_re (Or.inr (nv t)) (cc t).le
    have sep (t : ℝ) : F (onLine c t)-logField χ (onLine c t)=1/(onLine c t-1) := by
      let s := onLine c t; have ne := nv t; have n0 := nz t; change LFunctionTrivChar q s≠0 at n0
      dsimp only [F,logField]; rw [show regularL χ=LFunctionTrivChar₁ q from if_pos rfl]
      change -deriv (LFunctionTrivChar q) s/LFunctionTrivChar q s-(-deriv (LFunctionTrivChar₁ q) s/LFunctionTrivChar₁ q s)=1/(s-1)
      rw [deriv_LFunctionTrivChar₁_apply_of_ne_one q (show s≠1 from ne),show LFunctionTrivChar₁ q s=(s-1)*LFunctionTrivChar q s from Function.update_of_ne ne ..]; field_simp [sub_ne_zero.mpr (show s≠1 from ne),n0]; ring
    have continuousF : Continuous (fun t : ℝ => F (onLine c t)) := by
      apply continuous_iff_continuousAt.mpr; intro t
      have hline : ContinuousAt (onLine c) t := by unfold onLine; fun_prop
      have a : AnalyticAt ℂ χ.LFunction (onLine c t) := Complex.analyticAt_iff_eventually_differentiableAt.mpr ((eventually_ne_nhds (nv t)).mono fun s hs => χ.differentiableAt_LFunction s (.inl hs))
      exact (a.deriv.continuousAt.neg.div a.continuousAt (nz t)).comp hline
    have cPole : Continuous (fun t : ℝ => 1/(onLine c t-1)) := by apply Continuous.div continuous_const _ (fun t => sub_ne_zero.mpr (nv t)); dsimp [onLine]; fun_prop
    have cReg : Continuous (fun t : ℝ => logField χ (onLine c t)) := (continuousF.sub cPole).congr (fun t => by change F (onLine c t)-1/(onLine c t-1)=logField χ (onLine c t); linear_combination sep t)
    let P := perronIntegral (fun s => 1/(s-1)) x c T
    have comb : perronIntegral F x c T-perronIntegral (logField χ) x c T=P := by
      have i1 : IntervalIntegrable (fun t => F (onLine c t)*perronIntegrand x c t) volume (-T) T := (continuousF.mul (continuous_perronIntegrand xp.ne' cp0.ne')).intervalIntegrable ..
      have i2 : IntervalIntegrable (fun t => logField χ (onLine c t)*perronIntegrand x c t) volume (-T) T := (cReg.mul (continuous_perronIntegrand xp.ne' cp0.ne')).intervalIntegrable ..
      dsimp only [P,perronIntegral]; rw [←mul_sub,←intervalIntegral.integral_sub i1 i2]; congr 1; apply intervalIntegral.integral_congr; intro t _; dsimp only; rw [←sub_mul,sep]
    rw [if_pos rfl]; change ‖perronIntegral F x c T-perronIntegral (logField χ) x c T-((x:ℂ)-1)‖ ≤ _; rw [comb,show P=_ from pole_perron xp cp T]
    rw [show (x:ℂ)*truncatedPerronKernel x (c-1) T-truncatedPerronKernel x c T-(x-1) = (x:ℂ)*(truncatedPerronKernel x (c-1) T-1)-(truncatedPerronKernel x c T-1) by ring]
    apply (norm_sub_le ..).trans; rw [norm_mul,Complex.norm_of_nonneg xp.le]
    have b := norm_truncatedPerronKernel_sub_one_le_of_one_lt x1 (sub_pos.mpr cp) tp; have a := norm_truncatedPerronKernel_sub_one_le_of_one_lt x1 cp0 tp
    rw [abs_of_pos (log_pos x1)] at a b; apply (add_le_add (mul_le_mul_of_nonneg_left b xp.le) a).trans_eq
    rw [rpow_sub_one xp.ne']; field_simp; norm_num
  · have e : logField χ=fun s => -deriv χ.LFunction s/χ.LFunction s := by funext s; simp [logField,regularL,nt]
    rw [e,if_neg nt,sub_self,sub_zero,norm_zero]; positivity [log_pos x1]

end
end Erdos970.Research.SmallAP128
