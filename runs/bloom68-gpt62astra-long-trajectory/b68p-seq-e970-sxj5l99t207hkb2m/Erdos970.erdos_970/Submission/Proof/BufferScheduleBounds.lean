import Submission.Proof.BufferReady

/-! # Paying node estimates from root-scale coefficients

All comparisons in this file are finite. The active bound uses `log T ≤ L`;
the bottom bound instead uses the extra power of `L/log T` in the tilt.
-/
namespace Erdos970.Research.Brun.Edge.Buffer.Schedule
open Real
noncomputable section

/-- One root factor pays for the inverse weight at every eligible node. -/
theorem weight_floor {V s : ℝ} (hb : b ≤ V) (hs : s ≤ V) : 1 ≤ V^5 * wt s := by
  have hb₁ : 1 ≤ b := by norm_num [b]
  have hV := zero_le_one.trans (hb₁.trans hb)
  have hm := (zero_lt_one.trans_le hb₁).trans_le (le_max_left b s)
  rw [wt, ← mul_pow, ← mul_div_assoc]
  exact one_le_pow₀ ((one_le_div hm).mpr ((max_le hb hs).trans (le_mul_of_one_le_right hV hb₁)))

private theorem paid {V s c : ℝ} (hb : b ≤ V) (hs : s ≤ V) (hc : V^5 * c ≤ 1) : c ≤ wt s :=
  le_of_mul_le_mul_left (hc.trans (weight_floor hb hs))
    (pow_pos ((by norm_num [b] : 0 < b).trans_le hb) _)

/-- Pay the precise two terms in `Buffer.high_seed_sifted`, relative to the
ordinary secondary unit. Inflation of that unit can only help. -/
theorem seed_error_le_unit (j : ℕ) {L V Y h T s : ℝ} (hT : 2 ≤ T) (hL : log T ≤ L)
    (hY : 0 < Y) (hact : Y ≤ log T) (hh : 0 < h) (hb : b ≤ V) (hs : s ≤ V)
    (hc : V^5 * (2/Y^4 + massConst j * L^2 * (1+L) / h^(j+1)) ≤ 1) :
    2*T / log T^6 + massConst j / h^(j+1) * T * (1+log T) ≤ unit L T s := by
  have ht := zero_lt_two.trans_le hT
  have hl := hY.trans_le hact
  have hF : 0 ≤ secondaryUnit T := div_nonneg ht.le (sq_nonneg _)
  have hm := (massConst_pos j).le
  have hrel : 2/log T^4 + massConst j * log T^2 * (1+log T) / h^(j+1) ≤
      2/Y^4 + massConst j * L^2 * (1+L) / h^(j+1) := by
    apply add_le_add
    · exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hY _) (pow_le_pow_left₀ hY.le hact _)
    · apply div_le_div_of_nonneg_right _ (pow_pos hh _).le
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hL _) hm)
        (add_le_add_right hL 1) (by linarith only [hl]) (mul_nonneg hm (sq_nonneg L))
  have hinf := one_le_rpow ((one_le_div hl).mpr hL) (by norm_num : (0:ℝ) ≤ 1/100)
  calc
    _ = secondaryUnit T * (2/log T^4 + massConst j * log T^2 * (1+log T) / h^(j+1)) := by
      unfold secondaryUnit; field_simp [hl.ne', hh.ne']
    _ ≤ secondaryUnit T * wt s := mul_le_mul_of_nonneg_left (hrel.trans (paid hb hs hc)) hF
    _ ≤ unit L T s := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hF hinf) (wt_pos s).le

/-- The threshold for the bottom uses the log length *of the stopping node*,
not the width as a lower bound on that length. -/
theorem bottom_le_unit (j : ℕ) {L V Y T s : ℝ} (hT : 2 ≤ T) (hL : 0 < L)
    (hbot : log T ≤ Y) (hb : b ≤ V) (hs : s ≤ V)
    (hc : (massConst j + 2) * (V^5 * (Y^2 * (Y/L)^(1/100 : ℝ))) ≤ 1) :
    (massConst j + 2) * T ≤ unit L T s := by
  have ht := zero_lt_two.trans_le hT
  have hl := log_pos (one_lt_two.trans_le hT)
  have hK : 0 ≤ massConst j + 2 := by linarith only [massConst_pos j]
  have hp : (log T/L)^(1/100 : ℝ) ≤ (Y/L)^(1/100 : ℝ) :=
    rpow_le_rpow (div_nonneg hl.le hL.le) (div_le_div_of_nonneg_right hbot hL.le) (by norm_num)
  have hrel := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hbot 2) hK) hp
    (rpow_nonneg (div_nonneg hl.le hL.le) _) (mul_nonneg hK (sq_nonneg Y))
  have hpaid : (massConst j + 2) * Y^2 * (Y/L)^(1/100 : ℝ) ≤ wt s := by
    apply paid hb hs
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hc
  have hU : 0 ≤ tilt L T := mul_nonneg (div_nonneg ht.le (sq_nonneg _)) (rpow_nonneg (div_nonneg hL.le hl.le) _)
  calc
    _ = tilt L T * ((massConst j + 2) * log T^2 * (log T/L)^(1/100 : ℝ)) := by
      rw [tilt, secondaryUnit, ← inv_div (L) (log T), inv_rpow (div_nonneg hL.le hl.le)]
      field_simp [hl.ne', (rpow_pos_of_pos (div_pos hL hl) (1/100)).ne']
    _ ≤ unit L T s := mul_le_mul_of_nonneg_left (hrel.trans hpaid) hU

end
end Erdos970.Research.Brun.Edge.Buffer.Schedule
