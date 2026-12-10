import Submission.Proof.SmallAP128Partial

/-! Siegel--Walfisz for the endpoint π interface used by the endgame.
No zero-free-region, value, zero-density, PNT or PNTAP assumption. -/
namespace Erdos970.Research.SmallAP128
open Real Finset Filter MeasureTheory Affine128
open scoped Topology Classical Interval
noncomputable section

private theorem theta_coarse {q : ℕ} [NeZero q] (a : ZMod q) {t : ℝ} (tp : 0 ≤ t) : |thetaClass a t-t/q.totient| ≤ 4*t := by
  have ph : 1 ≤ (q.totient:ℝ) := Nat.one_le_cast.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have u := Chebyshev.theta_le_log4_mul_x tp; rw [Chebyshev.theta_eq_sum_Icc,sum_filter] at u
  have cap : thetaClass a t ≤ log 4*t := (sum_le_sum (s:=Icc 0 ⌊t⌋₊) fun n _ => (show thetaCoeff a n ≤ (if n.Prime then log n else 0) by by_cases p : n.Prime <;> simp [thetaCoeff,p]; split_ifs <;> simp [log_natCast_nonneg])).trans u
  have low : 0 ≤ thetaClass a t := sum_nonneg (fun n _ => by dsimp [thetaCoeff]; positivity)
  have z := div_le_self tp ph; rw [abs_le]; have h := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)) tp
  constructor <;> linarith only [z,cap,h,low,tp,div_nonneg tp (zero_le_one.trans ph)]

/-- Conventional endpoint form, with ordinary primes and the actual
`Affine128.Li`. Fully uniform above one ineffective threshold for each A,R. -/
theorem siegel_walfisz : SiegelWalfisz := by
  intro A R; obtain ⟨C,cp,pr⟩ := theta_class_endpoint (A+1) R
  obtain ⟨x₀,th⟩ := eventually_atTop.mp pr
  let H := 4/(log 2)^2; let J := 2/log 2; let B := C*(2:ℝ)^R
  have l2 := log_pos (by norm_num : (1:ℝ) < 2); have hp : 0 < H := by dsimp [H]; positivity
  have jp : 0 < J := by dsimp [J]; positivity
  have bp : 0 < B := by dsimp [B]; positivity
  refine ⟨2*B+H+J,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (4:ℝ),tendsto_sqrt_atTop.eventually_ge_atTop x₀,tendsto_log_atTop.eventually_ge_atTop (2^(A+1):ℝ),logpow_sqrt R] with x big scale lg savings
  intro q qp qq a ha; let _ : NeZero q := ⟨qp.ne'⟩; let V := sqrt x; let L := log x; let U := x/L^R
  have xp : 0 < x := by linarith only [big]
  have x1 : 1 ≤ x := by linarith only [big]
  have vp : 0 < V := sqrt_pos.mpr xp; have sq : V^2=x := sq_sqrt xp.le
  have v2 : 2 ≤ V := by nlinarith only [sq,big,vp]
  have vx : V ≤ x := sqrt_le_self_iff.mpr (.inr x1)
  have logv : log V = L/2 := log_sqrt xp.le; have e1 : (1:ℝ) ≤ 2^A := one_le_pow₀ (by norm_num)
  have loghi : (2:ℝ)^A ≤ log V := by rw [pow_succ] at lg; rw [logv]; change _ ≤ log x/2; linarith only [lg]
  have LL : 1 ≤ L := (e1.trans loghi).trans (log_le_log vp vx); have lp := zero_lt_one.trans_le LL
  have ub : V ≤ U := by
    apply (le_div_iff₀ (pow_pos lp _)).mpr
    calc V*L^R ≤ V*V := mul_le_mul_of_nonneg_left savings vp.le
         _ = x := by rw [←_root_.sq]; exact sq
  have u1 : 1 ≤ U := by linarith only [v2,ub]
  let E := fun t : ℝ => thetaClass a t-t/q.totient
  let f := fun t : ℝ => E t/(t*(log t)^2)
  have rangeBd (t : ℝ) (vt : V ≤ t) : |E t| ≤ B*t/L^R := by
    have tl : log V ≤ log t := log_le_log vp vt; have lt1 := (e1.trans loghi).trans tl; have tp := vp.trans_le vt
    have L2 : L ≤ 2*log t := by linarith only [logv,tl]
    have level : (q:ℝ) ≤ (log t)^(A+1) := by apply qq.trans; apply (pow_le_pow_left₀ lp.le L2 A).trans; rw [mul_pow,pow_succ,mul_comm]; exact mul_le_mul_of_nonneg_left (loghi.trans tl) (pow_nonneg (zero_le_one.trans lt1) _)
    apply (th t (scale.trans vt) q level a ha).trans; rw [div_le_div_iff₀ (pow_pos (zero_lt_one.trans_le lt1) _) (pow_pos lp _)]
    have z := pow_le_pow_left₀ lp.le L2 R; rw [mul_pow] at z
    exact (mul_le_mul_of_nonneg_left z (mul_nonneg cp.le tp.le)).trans_eq (by dsimp only [B]; ring)
  have endpoint : |E x/log x| ≤ B*U := by
    rw [abs_div,abs_of_pos lp]; apply (div_le_self (abs_nonneg _) LL).trans; exact (rangeBd x vx).trans_eq (by dsimp only [U]; ring)
  have near (t : ℝ) (ht : t∈Set.uIoc 2 V) : ‖f t‖ ≤ H := by
    rw [Set.uIoc_of_le v2] at ht; have tp : 0 < t := by linarith only [ht.1]
    have l := log_le_log (by norm_num : (0:ℝ)<2) ht.1.le; have ln := l2.trans_le l
    rw [Real.norm_eq_abs,show f t=E t/(t*(log t)^2) from rfl,abs_div,abs_of_pos (by positivity : 0 < t*(log t)^2)]
    calc _ ≤ 4*t/(t*(log 2)^2) := div_le_div₀ (by positivity) (theta_coarse a tp.le) (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l2.le l _) tp.le)
         _ = H := by dsimp [H]; field_simp
  have far (t : ℝ) (ht : t∈Set.uIoc V x) : ‖f t‖ ≤ B/L^R := by
    rw [Set.uIoc_of_le vx] at ht; have tp := vp.trans ht.1; have l := (e1.trans loghi).trans (log_le_log vp ht.1.le)
    rw [Real.norm_eq_abs,show f t=E t/(t*(log t)^2) from rfl,abs_div,abs_of_pos (mul_pos tp (pow_pos (zero_lt_one.trans_le l) _))]
    calc _ ≤ (B*t/L^R)/t := div_le_div₀ (by positivity) (rangeBd t ht.1.le) tp (le_mul_of_one_le_right tp.le (one_le_pow₀ l))
         _ = B/L^R := by field_simp
  have nearB : ‖∫ t in (2:ℝ)..V,f t‖ ≤ H*U := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const near).trans; rw [abs_of_nonneg (sub_nonneg.mpr v2)]; exact mul_le_mul_of_nonneg_left (by linarith only [ub]) hp.le
  have farB : ‖∫ t in V..x,f t‖ ≤ B*U := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const far).trans; rw [abs_of_nonneg (sub_nonneg.mpr vx)]
    calc B/L^R*(x-V) ≤ B/L^R*x := mul_le_mul_of_nonneg_left (by linarith only [vp]) (by positivity)
         _ = _ := by dsimp only [U]; ring
  have adj : (∫ t in (2:ℝ)..V,f t)+(∫ t in V..x,f t)=∫ t in (2:ℝ)..x,f t := intervalIntegral.integral_add_adjacent_intervals (error_integrable a (by norm_num) v2) (error_integrable a (by linarith only [v2]) vx)
  have total : |∫ t in (2:ℝ)..x,f t| ≤ H*U+B*U := by rw [←adj]; exact (abs_add_le ..).trans (add_le_add nearB farB)
  have ph := Nat.one_le_cast (α:=ℝ).mpr (Nat.totient_pos.mpr qp)
  have boundJ : |J/q.totient| ≤ J*U := by rw [abs_of_nonneg (by positivity : 0 ≤ J/(q.totient:ℝ))]; exact (div_le_self jp.le ph).trans (le_mul_of_one_le_right jp.le u1)
  rw [class_partial a (by linarith only [big] : 2 ≤ x)]; change |E x/log x+J/q.totient+∫ t in (2:ℝ)..x,f t| ≤ _
  apply (abs_add_le ..).trans; apply (add_le_add ((abs_add_le ..).trans (add_le_add endpoint boundJ)) total).trans_eq; dsimp [U,L]; ring

end
end Erdos970.Research.SmallAP128
