import Submission.Proof.Affine128Scales

/-! # Numerical contradiction; the trial-deletion tolerance is absolute -/
namespace Erdos970.Research.Affine128
open Real Filter
noncomputable section

def tolerance : ℝ := 1/100000

/-- The cofactor and deletion bills alone give the strict upper, before invoking richness. -/
theorem budget_upper {N p H L U X M K B : ℝ} {J : ℕ}
    (r : Room N p H L (N^(24/100:ℝ)) U X J K) (ue : U=N^(1/200:ℝ)) (lg : 10000000≤L)
    (pos : 0≤M) (mass : M≤12/100)
    (cap : B ≤ 4*H/L^2 + (8*H/(L/50))*tolerance+520*H/(L/50)^2 +
      ((1+1/100:ℝ)*H*(1/log (N^(1/2:ℝ))+M/log (N^(24/100:ℝ)))+
       (2*X/L^(2*J+4))*(1+log U)*(1+M))) : B < (3/2)*H/log H := by
  have big := r.big; have np := zero_lt_one.trans big; have lp : 0<L := by linarith only [lg]
  have hp := (rpow_pos_of_pos np _).trans_le r.Hlow
  have low := log_le_log (rpow_pos_of_pos np _) r.Hlow; have hi := log_le_log hp r.Hhi
  rw [log_rpow np,←r.logN] at low hi
  have logpos : 0<log H := by linarith only [lp,low]
  have e : 2*X/L^(2*J+4)=2*H/L^4 := by rw [r.height,pow_add,Nat.mul_comm 2 J,pow_mul]; field_simp
  have ell : 1+log U≤L := by rw [ue,log_rpow np,← r.logN]; linarith only [lg]
  have eu : 0≤1+log U := by rw [ue,log_rpow np,←r.logN]; linarith
  have hmain : (1+1/100:ℝ)*H*(1/log (N^(1/2:ℝ))+M/log (N^(24/100:ℝ))) ≤ (26/10:ℝ)*H/L := by
    rw [log_rpow np,log_rpow np,←r.logN]; have m := div_le_div_of_nonneg_right mass (show 0≤24/100*L by positivity)
    calc
      _ ≤ (1+1/100:ℝ)*H*(1/(1/2*L)+(12/100)/(24/100*L)) := by gcongr
      _ ≤ _ := by field_simp; linarith
  have cost : (2*X/L^(2*J+4))*(1+log U)*(1+M) ≤ 4*H/L^2 := by
    rw [e]; calc
      _ ≤ (2*H/L^4)*L*2 := mul_le_mul (mul_le_mul_of_nonneg_left ell (by positivity)) (by linarith only [mass]) (by linarith only [pos]) (by positivity)
      _ ≤ _ := by field_simp; linarith only [lg]
  have less : 4*H/L^2+8*H/(L/50)*tolerance+520*H/(L/50)^2+ ((26/10:ℝ)*H/L+4*H/L^2) < (14/5)*H/L := by
    unfold tolerance; field_simp; nlinarith only [mul_le_mul_of_nonneg_right lg hp.le,hp]
  have strong : (14/5:ℝ)*H/L ≤ (3/2)*H/log H :=
    (div_le_div_iff₀ lp logpos).mpr (by nlinarith only [mul_le_mul_of_nonneg_right hi hp.le,mul_pos hp lp])
  linarith only [less,strong,cap,hmain,cost]

theorem budget_contradiction {N p H L U X M K B : ℝ} {J : ℕ}
    (r : Room N p H L (N^(24/100:ℝ)) U X J K) (ue : U=N^(1/200:ℝ)) (lg : 10000000≤L)
    (pos : 0≤M) (mass : M≤12/100)
    (rich : 2*H/log H-K*log L*H/(log H)^2 ≤ B)
    (cap : B ≤ 4*H/L^2 + (8*H/(L/50))*tolerance+520*H/(L/50)^2 +
      ((1+1/100:ℝ)*H*(1/log (N^(1/2:ℝ))+M/log (N^(24/100:ℝ)))+
       (2*X/L^(2*J+4))*(1+log U)*(1+M))) : False := by
  have up := budget_upper r ue lg pos mass cap
  have np := zero_lt_one.trans r.big; have lp : 0<L := by linarith only [lg]
  have hp := (rpow_pos_of_pos np _).trans_le r.Hlow
  have low := log_le_log (rpow_pos_of_pos np _) r.Hlow
  rw [log_rpow np,←r.logN] at low
  have logpos : 0<log H := by linarith only [lp,low]
  have kl := r.richLoss
  have rs : (17/10:ℝ)*H/log H ≤ B := by
    apply le_trans _ rich; field_simp; linarith only [low,kl,lp]
  have gap : (3/2:ℝ)*H/log H ≤ (17/10)*H/log H := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hp.le) logpos.le
  exact up.not_ge (gap.trans rs)

end
end Erdos970.Research.Affine128
