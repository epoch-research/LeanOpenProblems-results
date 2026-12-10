import Submission.Proof.Focus127Sizes

/-! # The posterior CRT moment order grows, independently of packet sampling -/
namespace Erdos970.Research.Focus127
open Finset Real Filter
open scoped Topology
noncomputable section

/-- Products of this many target moduli are at most `sqrt P`. -/
def crtOrder (P Y : ℕ) := Nat.log ((2*Y)^2) P

/-- For polynomial log-scale targets and a power-scale owner, the posterior
moment saves a fixed POWER of `P`. Works with slack in the density and width.
The exponent `1/24` is deliberately not optimized. -/
theorem order_price {M v : ℝ} (hm : 1≤M) (hv : 0<v) : ∀ᶠ L : ℝ in atTop,
    ∀ P Y : ℕ, 0<P → v*L ≤ log P → log P ≤ L → 1≤log Y → (Y:ℝ) ≤ L^(2*M) →
      let j := crtOrder P Y
      (2*Y)^(2*j) ≤ P ∧ (j:ℝ) ≤ L ∧
        (L^(-(M/2)))^j ≤ exp (-(log P)/24) := by
  have mp : 0<M := by linarith
  filter_upwards [loss_small (div_pos hv (show 0<6*M by positivity)),eventually_ge_atTop (2:ℝ)] with L price hl
  intro P Y pp pl pu yl yu
  let D := (2*Y)^2; let j := crtOrder P Y
  have lp : 0<L := by linarith
  have hL : 1≤L := by linarith
  have yp : 0<Y := by
    by_contra! h
    have z : Y=0 := by omega
    norm_num [z] at yl
  have dp : 0<D := by dsimp [D]; positivity
  have db : 1<D := by dsimp [D]; nlinarith
  have lD : log (D:ℝ) = 2*(log 2 + log Y) := by dsimp [D]; push_cast; rw [log_pow,log_mul (by norm_num) (by positivity)]; norm_num
  have lg := log_nonneg hL
  have lg2 := log_nonneg (by norm_num : (1:ℝ)≤2)
  have low : 1≤log (D:ℝ) := by rw [lD]; linarith
  have up : log (D:ℝ) ≤ 6*M*log L := by
    have y := (log_le_log (Nat.cast_pos.mpr yp) yu).trans_eq (log_rpow lp (2*M))
    have hl2 := log_le_log (by norm_num : (0:ℝ)<2) hl
    rw [lD]; linarith only [y,hl2,mul_le_mul_of_nonneg_right hm lg]
  have pay : 6*M*log L ≤ v*L := by
    have sle : log L ≤ scaleLoss L := le_mul_of_one_le_left lg (one_le_sqrt.mpr hL)
    have h := mul_le_mul_of_nonneg_left (sle.trans price) (by positivity : 0≤6*M)
    exact h.trans_eq (by field_simp)
  have le : D≤P := Nat.cast_le.mp ((log_le_log_iff (Nat.cast_pos.mpr dp) (Nat.cast_pos.mpr pp)).mp (up.trans (pay.trans pl)))
  have jp : 0<j := Nat.log_pos db le
  have small : (j:ℝ)≤L := ((natLog_le_logb P D).trans (div_le_self (log_natCast_nonneg _) low)).trans pu
  have room : (2*Y)^(2*j)≤P := by rw [pow_mul]; exact Nat.pow_log_le_self _ pp.ne'
  have h := Nat.lt_pow_succ_log_self db P
  have logP : log P ≤ ((j:ℝ)+1)*log (D:ℝ) := by
    have hp : (P:ℝ)≤(D:ℝ)^(j+1) := by exact_mod_cast h.le
    simpa only [log_pow,Nat.cast_add_one] using log_le_log (Nat.cast_pos.mpr pp) hp
  have one : 1≤(j:ℝ) := Nat.one_le_cast.mpr jp
  have order : log P ≤ (2*j)*(6*M*log L) := logP.trans (mul_le_mul (by linarith) up (by linarith) (by positivity))
  refine ⟨room,small,?_⟩
  apply (log_le_log_iff (pow_pos (rpow_pos_of_pos lp _) _) (exp_pos _)).mp
  rw [log_pow,log_rpow lp,log_exp]; change (j:ℝ)*_ ≤ _; linarith only [order]

/-- The fixed-power upper bound beats EVERY prescribed quasi-polynomial
loss. The comparison is uniform in `P`, not just a formal count in a finite box. -/
theorem beats_loss {v C : ℝ} (hv : 0<v) (hc : 0≤C) : ∀ᶠ L : ℝ in atTop,
    ∀ P : ℕ, 0<P → v*L≤log P → 2*(P:ℝ)*exp (-(log P)/24) < P*exp (-C*scaleLoss L) ∧
      1 < (P:ℝ)*exp (-C*scaleLoss L) := by
  have cp : 0<C+1 := by linarith
  filter_upwards [loss_small (div_pos hv (mul_pos (by norm_num : (0:ℝ)<48) cp)),
    eventually_gt_atTop (48*(log 2 + 1)/v),eventually_ge_atTop (1:ℝ)] with L sm big hl
  intro P pp pl
  have e : v*L/48 > log 2 := by rw [div_lt_iff₀ hv] at big; linarith
  have z : 0 ≤ scaleLoss L := mul_nonneg (sqrt_nonneg _) (log_nonneg hl)
  have y := mul_le_mul_of_nonneg_left sm (show 0≤48*(C+1) by positivity)
  have y' : 48*(C+1)*scaleLoss L ≤ v*L := y.trans_eq (by field_simp)
  constructor
  · rw [mul_comm 2 (P:ℝ),mul_assoc,mul_lt_mul_iff_right₀ (Nat.cast_pos.mpr pp),←exp_log (by norm_num : (0:ℝ)<2),←exp_add,exp_lt_exp]
    linarith only [pl,e,y',z]
  · nth_rw 1 [← exp_log (Nat.cast_pos.mpr pp)]
    rw [←exp_add,one_lt_exp_iff]; linarith [mul_pos hv (zero_lt_one.trans_le hl)]

end
end Erdos970.Research.Focus127
