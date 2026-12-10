import Submission.Proof.SmallAP128Region

/-! No conditioning remains: all q and heights through an arbitrary fixed
power of L, at width L^(-1/2). The principal pole is removed, not ignored. -/
namespace Erdos970.Research.SmallAP128
open Real Finset Filter DirichletCharacter
open scoped Topology Classical
noncomputable section

/-- Ineffective uniform vertical zero-free region and logarithmic derivative estimate,
including the regularized principal character. Threshold before every level and ordinate. -/
theorem polylog_strip (D : ℕ) : ∀ᶠ L : ℝ in atTop, ∀ q : ℕ, ∀ [NeZero q], (q:ℝ) ≤ L^D → ∀ χ : DirichletCharacter ℂ q, ∀ s : ℂ,
    |s.re-1| ≤ L^(-(1/2):ℝ) → |s.im| ≤ L^D → regularL χ s≠0 ∧ ‖logField χ s‖ ≤ L^(1/2:ℝ) := by
  let E := D+1; let v : ℝ := 1/128; let e := v/E
  have epos : 0 < (E:ℝ) := by dsimp [E]; positivity
  have ep : 0 < e := by dsimp [e,v]; positivity
  have vp : 0 < v := by norm_num [v]
  let C := 160+2*(E:ℝ)
  have cp : 0 < C := by dsimp [C]; positivity
  have pay := (isLittleO_log_rpow_atTop vp).bound (one_div_pos.mpr cp)
  have top : Tendsto (fun L : ℝ => L^E) atTop atTop := by simpa only [rpow_natCast] using tendsto_rpow_atTop epos
  filter_upwards [eventually_gt_atTop (1:ℝ),top.eventually (window_value ep),tendsto_log_atTop.eventually_ge_atTop 1,(tendsto_rpow_atTop vp).eventually_ge_atTop 200,pay] with L big win logbig huge bill
  intro q iq qsize χ s band im; let Q := L^E; let K := L^v; let m := ⌈54*Q^2⌉₊
  have lp := zero_lt_one.trans big; have q1 : 1 ≤ Q := one_le_pow₀ big.le
  have qp := zero_lt_one.trans_le q1; have kp : 0 < K := rpow_pos_of_pos lp _
  have dq : L^D ≤ Q := pow_le_pow_right₀ big.le (Nat.le_succ _)
  have sz : (2*q+1)*(10+8*|s.im|) ≤ m := by
    apply le_trans _ (Nat.le_ceil (54*Q^2)); have a : 2*(q:ℝ)+1 ≤ 3*Q := by linarith only [qsize.trans dq,q1]
    have b : 10+8*|s.im| ≤ 18*Q := by linarith only [im.trans dq,q1]
    exact (mul_le_mul a b (by positivity) (by positivity)).trans_eq (by ring)
  have mlow : 54*Q^2 ≤ (m:ℝ) := Nat.le_ceil _
  have mr := (by positivity : 0 < 54*Q^2).trans_le mlow; have mp := Nat.cast_pos.mp mr
  have upper : (m:ℝ) ≤ 55*Q^2 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 54*Q^2)).le.trans (by linarith only [one_le_pow₀ (n:=2) q1])
  have logm := log_le_log mr upper; rw [log_mul (by norm_num : (55:ℝ)≠0) (by positivity),log_pow,show log Q=E*log L by dsimp [Q]; rw [log_pow]] at logm
  norm_num only [Nat.cast_ofNat] at logm
  have cost : discScale m ≤ K := by
    change ‖log L‖ ≤ 1/C*‖L^v‖ at bill; rw [Real.norm_of_nonneg (log_nonneg big.le),Real.norm_of_nonneg kp.le] at bill
    have payL := mul_le_mul_of_nonneg_left bill cp.le; rw [←mul_assoc,mul_one_div_cancel cp.ne',one_mul] at payL
    apply le_trans _ payL; dsimp [discScale,C]; nlinarith only [logm,log_le_sub_one_of_pos (by norm_num : 0 < (55:ℝ)),logbig]
  have calib : K^64=L^(1/2:ℝ) := by dsimp only [K]; rw [←rpow_mul_natCast lp.le]; norm_num [v]
  have wcal : L^(-(1/2):ℝ)=chartWidth K := by simp only [chartWidth,calib,Real.rpow_neg lp.le,one_div]
  have vcal : Q^(-e)=1/K := by dsimp only [Q,K]; rw [←rpow_natCast_mul lp.le,show (E:ℝ)*(-e) = -v by dsimp [e]; field_simp,rpow_neg lp.le,one_div]
  have low := win q (qsize.trans dq) χ; change Q^(-e) ≤ _ at low; rw [vcal] at low
  exact (controlled_strip χ mp huge cost low (band.trans_eq wcal) sz).imp_right (fun h => h.trans_eq calib)

end
end Erdos970.Research.SmallAP128
