import Submission.Proof.SmallAP128Strip
import Submission.Proof.SmallAP128Contour
import Submission.Proof.SmallAP128Pole

/-! The polynomial window centered at one now pays arbitrary powers of the
logarithm for actual summatory Mangoldt twists. -/
namespace Erdos970.Research.SmallAP128
open Real Finset Filter DirichletCharacter Kernel
open scoped Topology Classical
noncomputable section

theorem halfCut_atTop : Tendsto halfCut atTop atTop := tendsto_atTop_mono (fun n => (show (n:ℝ) ≤ halfCut n by dsimp [halfCut]; linarith)) tendsto_natCast_atTop_atTop

private theorem left_saving (k : ℕ) : ∀ᶠ L : ℝ in atTop, (L^k)*L.sqrt ≤ exp L.sqrt := by
  have cost := (isLittleO_rpow_exp_atTop ((2*k+1:ℕ):ℝ)).bound (by norm_num : 0 < (1:ℝ))
  filter_upwards [tendsto_sqrt_atTop.eventually cost,eventually_gt_atTop (0:ℝ)] with L h lp
  simp only [rpow_natCast,Real.norm_of_nonneg (pow_nonneg (sqrt_nonneg _) _),Real.norm_of_nonneg (exp_pos _).le,one_mul] at h
  rwa [pow_succ,pow_mul,sq_sqrt lp.le] at h

/-- A uniform small-head ψ estimate, prior to removal of prime powers. -/
theorem psi_character_half (A R : ℕ) : ∀ᶠ N : ℕ in atTop,
    let x := halfCut N; let L := log x
    ∀ q : ℕ, ∀ [NeZero q], (q:ℝ) ≤ L^A → ∀ χ : DirichletCharacter ℂ q,
    ‖psiTwist χ N-(if χ=1 then (x-1:ℂ) else 0)‖ ≤ 300*x/L^R := by
  let B := A+R+4; let D := max A B; have top := tendsto_log_atTop.comp halfCut_atTop
  filter_upwards [top.eventually (polylog_strip D),top.eventually (left_saving (B+R)),top.eventually_ge_atTop 4,eventually_gt_atTop (0:ℕ)] with N dist saved growth np
  let x := halfCut N; let L := log x; let U := L.sqrt; let a := 1-1/U; let c := 1+1/L; let T := L^B
  change 4 ≤ L at growth; have lp : 0 < L := by linarith only [growth]
  have lg : 1 ≤ L := by linarith only [growth]
  have xp : 0 < x := by dsimp [x,halfCut]; positivity
  have x1 : 1 < x := (log_pos_iff xp.le).mp lp
  have up : 0 < U := Real.sqrt_pos.mpr lp
  have us : U^2=L := sq_sqrt lp.le; have u2 : 2 ≤ U := by nlinarith only [us,growth,up]
  have ul : U ≤ L := sqrt_le_self_iff.mpr (.inr lg); have tp : 0 < T := pow_pos lp _
  have hu : 1/L ≤ 1 := (div_le_one lp).mpr lg
  have iu : 1/U ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) u2
  have hl : 1/L ≤ 1/U := one_div_le_one_div_of_le up ul
  have ale : 1/2 ≤ a := by dsimp only [a]; linarith only [iu]
  have ap : 0 < a := by linarith only [ale]
  have cp : 1 < c := by dsimp [c]; linarith only [one_div_pos.mpr lp]
  have ac : a ≤ c := by dsimp [a,c]; linarith only [one_div_pos.mpr lp,one_div_pos.mpr up]
  have width : c-a ≤ 2 := by dsimp [a,c]; linarith only [hu,iu]
  have xr : x^c ≤ 3*x := by
    dsimp only [c]; rw [rpow_add xp,rpow_one,rpow_def_of_pos xp,show log x*(1/L)=1 by change L*(1/L)=1; field_simp]
    exact (mul_le_mul_of_nonneg_left exp_one_lt_three.le xp.le).trans_eq (mul_comm ..)
  have xl : x^a=x/exp U := by
    dsimp only [a]; rw [rpow_sub xp,rpow_one,rpow_def_of_pos xp,show log x*(1/U)=U by change L*(1/U)=U; field_simp; linarith only [us]]
  have log₂ : log (2*x) ≤ 2*L := by rw [log_mul (by norm_num : (2:ℝ)≠0) xp.ne']; dsimp only [L] at growth ⊢; linarith only [growth,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have logn : 1+log (N+1:ℕ) ≤ 3*L := by
    have e : ((N+1:ℕ):ℝ) ≤ 2*x := by dsimp [x,halfCut]; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) N]
    linarith only [log_le_log (by positivity : (0:ℝ)<(N+1:ℕ)) e,log₂,growth]
  have budget : (L^2)*L^R ≤ T := by dsimp only [T]; rw [←pow_add]; exact pow_le_pow_right₀ lg (by dsimp [B]; omega)
  have cheap : x*L^2/T ≤ x/L^R := by rw [div_le_div_iff₀ tp (pow_pos lp _)]; exact (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left budget xp.le)
  have cost : U*T*L^R ≤ exp U := by change L^(B+R)*U ≤ _ at saved; rwa [pow_add,mul_comm _ U,←mul_assoc] at saved
  have cheapL : x/exp U*(U*T) ≤ x/L^R := by
    rw [le_div_iff₀ (pow_pos lp _)]; calc _ = x/exp U*(U*T*L^R) := by ring
                                        _ ≤ x/exp U*exp U := mul_le_mul_of_nonneg_left cost (by positivity)
                                        _ = _ := div_mul_cancel₀ _ (exp_pos _).ne'
  dsimp only; intro q iq qc χ; change _ ≤ 300*x/L^R
  have pi1 : 1 ≤ π := by linarith only [pi_gt_three]
  have denom : T ≤ π*T := le_mul_of_one_le_left tp.le pi1
  have param (s : ℂ) (sa : a ≤ s.re) (sc : s.re ≤ c) (st : |s.im| ≤ T) : regularL χ s≠0 ∧ ‖logField χ s‖ ≤ U := by
    have bd : |s.re-1| ≤ L^(-(1/2):ℝ) := by rw [rpow_neg lp.le,←sqrt_eq_rpow,←one_div,abs_le]; dsimp only [a,c] at sa sc; constructor <;> linarith only [sa,sc,hl]
    simpa only [U,L,x,Function.comp_apply,←sqrt_eq_rpow] using dist q (qc.trans (pow_le_pow_right₀ lg (le_max_left _ _))) χ s bd (st.trans (pow_le_pow_right₀ lg (le_max_right _ _)))
  have shift := contour_shift x1.le ap ac tp up.le (F:=logField χ) (fun s ha hc ht => let e := param s ha hc ht; ⟨logField_diff χ e.1,e.2⟩)
  have hcst : 2*(U*x^c/T)*(c-a) ≤ 12*(x*L^2/T) := by
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul (ul.trans (le_self_pow₀ lg (by decide : 2≠0))) xr (rpow_nonneg xp.le _) (sq_nonneg L)) tp.le) (by norm_num : 0 ≤ (2:ℝ))) width (sub_nonneg.mpr ac) (by positivity)).trans_eq; ring
  have vcst : U*x^a/a*(2*T) ≤ 4*(x/L^R) := by
    have z : U*x^a/a ≤ U*x^a/(1/2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) ale
    apply (mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ 2*T)).trans; rw [xl]; calc _ = 4*(x/exp U*(U*T)) := by ring
                                                                                      _ ≤ _ := mul_le_mul_of_nonneg_left cheapL (by norm_num)
  have integral : ‖perronIntegral (logField χ) x c T‖ ≤ 16*(x/L^R) := by
    apply shift.trans; apply le_trans (div_le_self (by positivity) (by linarith only [pi1] : 1 ≤ 2*π)); linarith only [hcst,vcst,cheap]
  have pole := perron_pole_error χ x1 cp tp
  have pol : 2*x^c/(π*T*log x) ≤ 6*(x/L^R) := by
    have d : T ≤ π*T*log x := denom.trans (le_mul_of_one_le_right (by positivity) lg)
    calc _ ≤ 2*(3*x)/T := div_le_div₀ (by positivity) (by gcongr) tp d
         _ ≤ 6*(x*L^2/T) := by apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) lg) (show 0 ≤ 6*x by positivity)) tp.le).trans_eq' (by ring) |>.trans_eq; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left cheap (by norm_num)
  have per := perron_psi_error χ np (one_div_pos.mpr lp) hu tp
  have one : (2*x^c/(π*T))*(6/(1/L)^2) ≤ 36*(x*L^2/T) := by
    have h := div_le_div₀ (show 0 ≤ 2*(3*x) by positivity) (mul_le_mul_of_nonneg_left xr (by norm_num)) tp denom
    apply (mul_le_mul_of_nonneg_right h (show 0 ≤ 6/(1/L)^2 by positivity)).trans_eq; field_simp; ring
  have two : (8*x*log (2*x)/(π*T))*(4*(1+log (N+1:ℕ))) ≤ 192*(x*L^2/T) := by
    apply (mul_le_mul (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left log₂ (show 0 ≤ 8*x by positivity)) tp denom) (mul_le_mul_of_nonneg_left logn (by norm_num : 0 ≤ (4:ℝ))) (by positivity) (by positivity)).trans_eq; ring
  let I := perronIntegral (fun s => -deriv χ.LFunction s/χ.LFunction s) x c T
  let J := perronIntegral (logField χ) x c T; let δ := if χ=1 then (x-1:ℂ) else 0
  change ‖I-psiTwist χ N‖ ≤ _ at per; change ‖I-J-δ‖ ≤ _ at pole; change ‖psiTwist χ N-δ‖ ≤ _
  have tr : ‖psiTwist χ N-δ‖ ≤ ‖I-psiTwist χ N‖+‖I-J-δ‖+‖J‖ := by
    rw [show psiTwist χ N-δ= -(I-psiTwist χ N)+(I-J-δ)+J by ring]; apply (norm_add_le ..).trans; gcongr; exact (norm_add_le ..).trans_eq (by rw [norm_neg])
  change ‖J‖ ≤ 16*(x/L^R) at integral
  have per' : ‖I-psiTwist χ N‖ ≤ 36*(x*L^2/T)+192*(x*L^2/T) := per.trans (add_le_add one two)
  rw [show 300*x/L^R=300*(x/L^R) by ring]
  linarith only [tr,per',pole.trans pol,integral,cheap,show 0 ≤ x/L^R by positivity]

end
end Erdos970.Research.SmallAP128
