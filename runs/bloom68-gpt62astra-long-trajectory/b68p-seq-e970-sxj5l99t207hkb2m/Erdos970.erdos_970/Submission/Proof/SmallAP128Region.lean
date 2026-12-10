import Submission.Proof.SmallAP128Regular
import Submission.Proof.SmallAP128Perron

/-! A weak uniform zero-free region by a rightward displacement, with
an explicit (wasteful) inverse power of the conditioning parameter. -/
namespace Erdos970.Research.SmallAP128
open Real Finset Filter Metric DirichletCharacter
open scoped Topology Classical
noncomputable section
variable {q : ℕ} [NeZero q]

def chartWidth (K : ℝ) := 1/K^64

def logField (χ : DirichletCharacter ℂ q) (s : ℂ) := -deriv (regularL χ) s / regularL χ s

private theorem away_cap (χ : DirichletCharacter ℂ q) {m : ℕ} (mp : 0 < m) {s : ℂ} (band : |s.re-1| ≤ 1/discScale m) (size : (2*q+1)*‖s‖ ≤ m) (sp : 0 < s.re) (ne : s≠1) : ‖χ.LFunction s‖ ≤ 4*discScale m+3/‖s-1‖ := by
  have eqn : χ.LFunction s=analyticPart χ m s+charMean χ*(m:ℂ)^(1-s)/(s-1) := by
    have e := scaled_continuation χ mp sp; by_cases nt : χ=1
    · subst χ; simp [scaledL,LFunctionTrivChar₁,ne] at e; field_simp [sub_ne_zero.mpr ne]; linear_combination e
    · simp [scaledL,nt] at e; field_simp [sub_ne_zero.mpr ne]; linear_combination e
  rw [eqn]; apply (norm_add_le ..).trans; apply add_le_add (analyticPart_cap χ mp band size); rw [norm_div,norm_mul,Complex.norm_natCast_cpow_of_pos mp,Complex.sub_re,Complex.one_re]; apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_of_le_one_left (rpow_nonneg (Nat.cast_nonneg _) _) (charMean_bound χ)).trans (discPower mp le_rfl band)

private theorem off_disc (χ : DirichletCharacter ℂ q) {m : ℕ} (mp : 0 < m) {K : ℝ} (big : 100 ≤ K) (ak : discScale m ≤ K) {t : ℝ} (ts : 1/K^4 ≤ |t|) (size : (2*q+1)*(10+4*|t|) ≤ m) {z : ℂ} (rz : ‖z-onLine 1 t‖ ≤ 1/K^6) : ‖χ.LFunction z‖ ≤ 10*K^4 ∧ ‖deriv χ.LFunction z‖ ≤ 12*K^10 := by
  have k1 : 1 ≤ K := by linarith
  have kp : 0 < K := by linarith
  let R := 1/K^6; have rp : 0 < R := by dsimp [R]; positivity
  have k4 : 1 ≤ K^4 := one_le_pow₀ k1
  have k2 : 100 ≤ K^2 := big.trans (le_self_pow₀ k1 (by decide : 2≠0))
  have d : 2*R ≤ (1/K^4)/2 := by dsimp [R]; field_simp; linarith only [k2]
  have a0 : 0 < discScale m := by dsimp [discScale]; positivity
  have inv : 1/K^4 ≤ 1/discScale m := one_div_le_one_div_of_le a0 (ak.trans (le_self_pow₀ k1 (by decide : 4≠0)))
  have f (w : ℂ) (h : ‖w-onLine 1 t‖ ≤ 2*R) : w≠1 ∧ ‖χ.LFunction w‖ ≤ 10*K^4 := by
    have re := (Complex.abs_re_le_norm (w-onLine 1 t)).trans h; simp only [onLine,Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero] at re
    have im := (Complex.abs_im_le_norm (w-onLine 1 t)).trans h; simp [onLine] at im
    have ty : |t| ≤ |w.im-t|+|w.im| := by simpa only [sub_zero,abs_sub_comm t w.im] using (abs_sub_le t w.im 0)
    have near : (1/K^4)/2 ≤ |w.im| := by linarith only [ts,ty,im,d]
    have wn := Complex.abs_im_le_norm (w-1); simp only [Complex.sub_im,Complex.one_im,sub_zero] at wn
    have dist := near.trans wn; have pos := half_pos (one_div_pos.mpr (pow_pos kp 4)); have ne := sub_ne_zero.mp (norm_pos_iff.mp (pos.trans_le dist))
    have Rsmall : 2*R ≤ 1/2 := d.trans (by rw [div_le_div_iff_of_pos_right (by norm_num)]; exact (div_le_one (pow_pos kp _)).mpr k4)
    have sp : 0 < w.re := by linarith only [(abs_le.mp re).1,Rsmall]
    have sz := Complex.norm_le_abs_re_add_abs_im w
    have wi : |w.im| ≤ |w.im-t|+|t| := by simpa using abs_sub_le w.im t 0
    have ctrl : ‖w‖ ≤ 10+4*|t| := by rw [abs_of_pos sp] at sz; linarith only [sz,wi,im,(abs_le.mp re).2,Rsmall,abs_nonneg t]
    have cap := away_cap χ mp (re.trans (d.trans (by linarith only [inv,one_div_pos.mpr (pow_pos kp 4)]))) ((mul_le_mul_of_nonneg_left ctrl (by positivity)).trans size) sp ne
    have recip : 3/‖w-1‖ ≤ 6*K^4 := by apply (div_le_div_of_nonneg_left (by norm_num) pos dist).trans_eq; field_simp; norm_num
    exact ⟨ne,by linarith only [cap,recip,ak,le_self_pow₀ k1 (by decide : 4≠0)]⟩
  have zc := f z (rz.trans (by linarith only [rp] : R ≤ 2*R)); refine ⟨zc.2,?_⟩
  have inside (w : ℂ) (hw : w∈closedBall z R) := f w ((norm_sub_le_norm_sub_add_norm_sub w z (onLine 1 t)).trans ((add_le_add (mem_closedBall_iff_norm.mp hw) rz).trans_eq (two_mul R).symm))
  have diff : DifferentiableOn ℂ χ.LFunction (closedBall z R) := fun w hw => (χ.differentiableAt_LFunction w (.inl (inside w hw).1)).differentiableWithinAt
  apply (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le rp (diff.mono closure_ball_subset_closedBall).diffContOnCl (fun w hw => (inside w (sphere_subset_closedBall hw)).2)).trans
  dsimp [R]; simp only [one_div,div_inv_eq_mul]; nlinarith only [pow_nonneg kp.le 10]

private theorem three_lower (χ : DirichletCharacter ℂ q) {m : ℕ} (mp : 0 < m) {K : ℝ} (big : 100 ≤ K) (ak : discScale m ≤ K) {t : ℝ} (ts : 1/K^4 ≤ |t|) (size : (2*q+1)*(10+8*|t|) ≤ m) :
    let h := chartWidth K; 1/K^50 ≤ ‖χ.LFunction (onLine (1+h) t)‖ := by
  let h := chartWidth K; have kp : 0 < K := by linarith
  have k1 : 1 ≤ K := by linarith
  have hp : 0 < h := by dsimp [h,chartWidth]; positivity
  have sm : h ≤ 1/K^6 := one_div_le_one_div_of_le (pow_pos kp _) (pow_le_pow_right₀ k1 (by decide : 6 ≤ 64))
  have center : ∀ u : ℝ, ‖onLine (1+h) u-onLine 1 u‖=h := by intro u; simp [onLine,abs_of_pos hp]
  have t2 : |2*t|=2*|t| := by rw [abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ))]
  have bill := (off_disc (χ^2) mp big ak (t:=2*t) (by rw [t2]; linarith only [ts,abs_nonneg t]) (by rw [t2]; convert size using 2; ring) (rz:= by rw [center]; exact sm)).1
  let z := (1:DirichletCharacter ℂ q)
  have p := χ.norm_LFunction_product_ge_one hp t; simp only [norm_mul,norm_pow] at p
  have re := right_absolute_cap z (by linarith : 1 < 1+h)
  push_cast at re; rw [show 1+h-1=h by ring,show 1/h=K^64 by simp [h,chartWidth]] at re
  have zz : ‖LFunctionTrivChar q (1+(h:ℂ))‖ ≤ 2*K^64 := re.trans (by linarith only [one_le_pow₀ (n:=64) k1])
  have e1 : (1+(h:ℂ)+Complex.I*t)=onLine (1+h) t := by dsimp [onLine]; push_cast; ring
  have e2 : (1+(h:ℂ)+2*Complex.I*t)=onLine (1+h) (2*t) := by dsimp [onLine]; push_cast; ring
  rw [e1,e2] at p; dsimp only; change 1/K^50 ≤ ‖χ.LFunction (onLine (1+h) t)‖
  by_contra! low
  have c := p.trans (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) zz 3) (pow_le_pow_left₀ (norm_nonneg _) low.le 4) (by positivity) (by positivity)) bill (norm_nonneg _) (by positivity))
  have identity : (2*K^64)^3*(1/K^50)^4*(10*K^4)=80/K^4 := by field_simp; ring
  rw [identity,le_div_iff₀ (pow_pos kp _)] at c; linarith only [c,big,le_self_pow₀ k1 (by decide : 4≠0)]


private theorem far_chart (χ : DirichletCharacter ℂ q) {m : ℕ} (mp : 0 < m) {K : ℝ} (big : 100 ≤ K) (ak : discScale m ≤ K) {s : ℂ} (ts : 1/K^4 ≤ |s.im|) (band : |s.re-1| ≤ chartWidth K) (size : (2*q+1)*(10+8*|s.im|) ≤ m) :
    regularL χ s≠0 ∧ ‖logField χ s‖ ≤ K^64 := by
  let h := chartWidth K; let t := s.im; let c := onLine 1 t; let z := onLine (1+h) t; let R := 1/K^6
  have k1 : 1 ≤ K := by linarith only [big]
  have kp : 0 < K := zero_lt_one.trans_le k1
  have hp : 0 < h := by dsimp [h,chartWidth]; positivity
  have sm : h ≤ R := one_div_le_one_div_of_le (pow_pos kp _) (pow_le_pow_right₀ k1 (by decide : 6 ≤ 64))
  have size' : (2*q+1)*(10+4*|t|) ≤ m := (mul_le_mul_of_nonneg_left (by linarith only [abs_nonneg t] : 10+4*|t| ≤ 10+8*|t|) (by positivity)).trans size
  have ws : s-c=((s.re-1:ℝ):ℂ) := by apply Complex.ext <;> simp [c,onLine,t]
  have wz : z-c=(h:ℂ) := by dsimp [z,c,onLine]; push_cast; ring
  have sn : ‖s-c‖ ≤ h := by simpa only [ws,Complex.norm_real,Real.norm_eq_abs] using band
  have zn : ‖z-c‖=h := by rw [wz,Complex.norm_of_nonneg hp.le]
  have ns (w : ℂ) (hw : w∈closedBall c R) : w≠1 := by
    rintro rfl; have v := (Complex.abs_im_le_norm ((1:ℂ)-c)).trans (mem_closedBall_iff_norm.mp hw); simp [c,onLine,t,R] at v
    have gt : 1/K^6 < 1/K^4 := one_div_lt_one_div_of_lt (pow_pos kp _) (pow_lt_pow_right₀ (by linarith only [big]) (by decide : 4<6))
    rw [←one_div] at v; linarith only [ts,v,gt]
  have der (w : ℂ) (hw : w∈closedBall c R) := (off_disc χ mp big ak ts size' (mem_closedBall_iff_norm.mp hw)).2
  have zs := (convex_closedBall c R).norm_image_sub_le_of_norm_deriv_le (fun w hw => (χ.differentiableAt_LFunction w (.inl (ns w hw)))) der (mem_closedBall_iff_norm.mpr (zn.le.trans sm)) (mem_closedBall_iff_norm.mpr (sn.trans sm))
  have diff := norm_sub_le_norm_sub_add_norm_sub s c z; rw [norm_sub_rev c z,zn] at diff
  have bill := zs.trans (mul_le_mul_of_nonneg_left (diff.trans (by linarith only [sn] : ‖s-c‖+h ≤ 2*h)) (by positivity))
  have tprice : 12*K^10*(2*h) ≤ 1/(2*K^50) := by dsimp [h,chartWidth]; field_simp; linarith only [big,le_self_pow₀ k1 (by decide : 4≠0)]
  have low := three_lower χ mp big ak ts size; change 1/K^50 ≤ ‖χ.LFunction z‖ at low
  have tri := norm_le_norm_sub_add (χ.LFunction z) (χ.LFunction s); rw [norm_sub_rev] at tri
  have floor : 1/(2*K^50) ≤ ‖χ.LFunction s‖ := by linarith only [tri,low,bill.trans tprice,show 1/K^50=2*(1/(2*K^50)) by ring]
  have spos : s≠1 := ns s (mem_closedBall_iff_norm.mpr (sn.trans sm))
  have fp : 0 < 1/(2*K^50) := by positivity
  have nz := norm_pos_iff.mp (fp.trans_le floor)
  have cap : ‖-deriv χ.LFunction s/χ.LFunction s‖ ≤ 24*K^60 := by
    rw [norm_div,norm_neg]; exact (div_le_div₀ (show 0 ≤ 12*K^10 by positivity) (der s (mem_closedBall_iff_norm.mpr (sn.trans sm))) fp floor).trans_eq (by field_simp; ring)
  have gap : 24*K^60+K^4 ≤ K^64 := by
    have a : 100 ≤ K^4 := big.trans (le_self_pow₀ k1 (by decide : 4≠0))
    nlinarith only [mul_le_mul_of_nonneg_right a (pow_nonneg kp.le 60),pow_le_pow_right₀ k1 (by decide : 4 ≤ 60),pow_nonneg kp.le 60]
  by_cases nt : χ=1
  · subst χ; have rg : regularL (1:DirichletCharacter ℂ q)=LFunctionTrivChar₁ q := if_pos rfl
    have e : LFunctionTrivChar₁ q s=(s-1)*LFunctionTrivChar q s := Function.update_of_ne spos ..
    refine ⟨by rw [rg,e]; exact mul_ne_zero (sub_ne_zero.mpr spos) nz,?_⟩
    have eqn : logField (1:DirichletCharacter ℂ q) s= -deriv (LFunctionTrivChar q) s/LFunctionTrivChar q s-1/(s-1) := by
      rw [logField,rg,e,deriv_LFunctionTrivChar₁_apply_of_ne_one q spos]; change LFunctionTrivChar q s≠0 at nz; field_simp [sub_ne_zero.mpr spos,nz]; ring
    rw [eqn]; apply (norm_sub_le ..).trans; apply (add_le_add cap _).trans gap
    rw [norm_div,norm_one]; apply (one_div_le_one_div_of_le (one_div_pos.mpr (pow_pos kp 4)) ?_).trans_eq (by simp)
    exact ts.trans (by simpa using Complex.abs_im_le_norm (s-1))
  · simp only [regularL,if_neg nt,logField]; exact ⟨nz,cap.trans (le_trans (le_add_of_nonneg_right (pow_nonneg kp.le 4)) gap)⟩

/-- Finite explicit zero-free region, with the *only* conditioning at height 0.
`window_value` below supplies this condition uniformly over all small moduli. -/
theorem controlled_strip (χ : DirichletCharacter ℂ q) {m : ℕ} (mp : 0 < m) {K : ℝ} (big : 200 ≤ K) (ak : discScale m ≤ K) (value : 1/K ≤ ‖regularL χ 1‖) {s : ℂ} (band : |s.re-1| ≤ chartWidth K) (size : (2*q+1)*(10+8*|s.im|) ≤ m) :
    regularL χ s≠0 ∧ ‖logField χ s‖ ≤ K^64 := by
  by_cases ts : 1/K^4 ≤ |s.im|
  · exact far_chart χ mp (by linarith only [big]) ak ts band size
  have k1 : 1 ≤ K := by linarith only [big]
  have kp := zero_lt_one.trans_le k1; have Rpos := one_div_pos.mpr (pow_pos kp 4)
  let R := 2/K^4
  have r4 : 200 ≤ K^4 := big.trans (le_self_pow₀ k1 (by decide : 4≠0))
  have Rone : R ≤ 1 := (div_le_one (pow_pos kp _)).mpr (by linarith only [r4])
  have rfit : R ≤ 1/(4*discScale m) := by
    have ap : 0 < discScale m := by dsimp [discScale]; positivity
    rw [div_le_div_iff₀ (pow_pos kp 4) (by positivity),one_mul]; have step := mul_le_mul_of_nonneg_right big (pow_nonneg kp.le 3); nlinarith only [step,ak,le_self_pow₀ k1 (by decide : 3≠0)]
  have sm : chartWidth K ≤ 1/K^4 := one_div_le_one_div_of_le (pow_pos kp _) (pow_le_pow_right₀ k1 (by decide : 4 ≤ 64))
  have near : ‖s-1‖ ≤ R := by have b := Complex.norm_le_abs_re_add_abs_im (s-1); simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero] at b; dsimp [R]; linarith only [b,band.trans sm,lt_of_not_ge ts,show 2/K^4=2*(1/K^4) by ring]
  have T (z : ℂ) (hz : z∈closedBall 1 R) : ‖deriv (regularL χ) z‖ ≤ 32*K^2 := by
    have zs := mem_closedBall_iff_norm.mp hz; have b := Complex.abs_re_le_norm (z-1); rw [Complex.sub_re,Complex.one_re] at b
    have nn := norm_le_norm_sub_add z 1; rw [norm_one] at nn
    have sz : (2*q+1)*(‖z‖+1) ≤ m := (mul_le_mul_of_nonneg_left (by linarith only [zs,Rone,nn,abs_nonneg s.im] : ‖z‖+1 ≤ 10+8*|s.im|) (by positivity)).trans size
    apply (regular_near_center χ mp (b.trans (zs.trans rfit)) sz (zs.trans Rone)).trans; gcongr; dsimp [discScale]; positivity
  have bound := (convex_closedBall (1:ℂ) R).norm_image_sub_le_of_norm_deriv_le (fun z _ => regular_diff χ z) T (mem_closedBall_self (by dsimp [R]; positivity)) (mem_closedBall_iff_norm.mpr near)
  have loss : 32*K^2*R ≤ 1/(2*K) := by dsimp [R]; field_simp; linarith only [big,le_self_pow₀ k1 (by decide : 2≠0)]
  have tri := norm_le_norm_sub_add (regularL χ 1) (regularL χ s); rw [norm_sub_rev] at tri
  have v : 1/(2*K) ≤ ‖regularL χ s‖ := by linarith only [value,tri,bound.trans ((mul_le_mul_of_nonneg_left near (by positivity)).trans loss),show 1/K=2*(1/(2*K)) by ring]
  have vp : 0 < 1/(2*K) := by positivity
  refine ⟨norm_pos_iff.mp (vp.trans_le v),?_⟩; rw [logField,norm_div,norm_neg]
  apply (div_le_div₀ (show 0 ≤ 32*K^2 by positivity) (T s (mem_closedBall_iff_norm.mpr near)) vp v).trans
  calc _ = 64*K^3 := by field_simp; ring
       _ ≤ K^64 := by have u := mul_le_mul_of_nonneg_right big (pow_nonneg kp.le 3); nlinarith only [u,pow_le_pow_right₀ k1 (by decide : 4 ≤ 64),pow_nonneg kp.le 3]

end
end Erdos970.Research.SmallAP128
