import Submission.Proof.BufferReady

/-! # Rates for a fixed buffered schedule

The tower degree never changes (even as the root tends to infinity).
The two exponent identities behind the budgets are `h^(j+1) = L^4` and
`Y^2 * (Y/L)^(1/100) = L^(-311/51200)` for positive `L`.
-/
namespace Erdos970.Research.Brun.Edge.Buffer.Schedule
open Filter Real Parity Tower
open scoped Topology
noncomputable section

def j : ℕ := 16383
def L (X : ℝ) : ℝ := log X
def V (X : ℝ) : ℝ := 256 * log (L X)
def h (X : ℝ) : ℝ := L X ^ (1/4096 : ℝ)
def Y (X : ℝ) : ℝ := L X ^ (1/512 : ℝ)
def H (X : ℝ) : ℝ := radius j (h X)
def z (X : ℝ) : ℝ := exp (L X / 2 - H X)
def s (X : ℝ) : ℝ := L X / (L X / 2 - H X)

/-- Relative to the ordinary secondary unit, uniformly over active lengths. -/
def seedRate (X : ℝ) : ℝ :=
  2 / Y X ^ 4 + massConst j * L X ^ 2 * (1 + L X) / h X ^ (j+1)

/-- Relative to the tilted secondary unit, before the constant `massConst j + 2`. -/
def bottomRate (X : ℝ) : ℝ := Y X ^ 2 * (Y X / L X) ^ (1/100 : ℝ)

theorem one_le_j : 1 ≤ j := by decide

theorem tendsto_L : Tendsto L atTop atTop := tendsto_log_atTop

theorem tendsto_V : Tendsto V atTop atTop :=
  Tendsto.const_mul_atTop (by norm_num) (tendsto_log_atTop.comp tendsto_L)

theorem tendsto_h : Tendsto h atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4096)).comp tendsto_L

theorem tendsto_Y : Tendsto Y atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/512)).comp tendsto_L

theorem H_eq (X : ℝ) : H X = 8192 * h X := by
  norm_num [H, radius, j]; ring

theorem tendsto_H : Tendsto H atTop atTop := by
  simpa only [funext H_eq] using tendsto_h.const_mul_atTop (by norm_num : (0:ℝ) < 8192)

theorem h_pow_order {X : ℝ} (hL : 0 ≤ L X) : h X ^ (j+1) = L X ^ 4 := by
  rw [h, ← rpow_mul_natCast hL, show (1/4096 : ℝ) * ((j+1:ℕ):ℝ) = 4 by norm_num [j], rpow_ofNat]

theorem h_pow_eight {X : ℝ} (hL : 0 ≤ L X) : h X ^ 8 = Y X := by
  rw [h, Y, ← rpow_mul_natCast hL]; norm_num

/-- The only logarithmic comparison needed, also paying the minimum active cutoff. -/
theorem tendsto_V_pow_div (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun X => V X ^ n / L X ^ a) atTop (𝓝 0) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (n : ℝ) ha).tendsto_div_nhds_zero.comp tendsto_L
  simpa only [V, mul_pow, mul_div_assoc, Function.comp_apply, rpow_natCast, mul_zero] using
    hsmall.const_mul ((256:ℝ)^n)

/-- In particular the loss from replacing the two log factors at the root tends to zero. -/
theorem tendsto_H_sq_div_L : Tendsto (fun X => H X ^ 2 / L X) atTop (𝓝 0) := by
  have hr := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2047/2048)).comp tendsto_L
  apply (show Tendsto (fun X => (8192:ℝ)^2 * L X ^ (-(2047/2048) : ℝ)) atTop (𝓝 0) by
    simpa only [Function.comp_apply, mul_zero] using hr.const_mul ((8192:ℝ)^2)).congr'
  filter_upwards [tendsto_L.eventually_gt_atTop 0] with X hL
  rw [H_eq, mul_pow, mul_div_assoc, h, ← rpow_mul_natCast hL.le, ← rpow_sub_one hL.ne']
  norm_num

theorem eventually_H_sq_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ X in atTop, H X ^ 2 ≤ ε * L X := by
  filter_upwards [tendsto_H_sq_div_L.eventually_lt_const hε, tendsto_L.eventually_gt_atTop 0]
    with X hx hL using (div_le_iff₀ hL).mp hx.le

/-- The active coefficient absorbs the whole inverse-weight factor, not just a fixed root weight. -/
theorem tendsto_seed_budget : Tendsto (fun X => V X ^ 5 * seedRate X) atTop (𝓝 0) := by
  have h₁ := tendsto_V_pow_div 5 (by norm_num : (0:ℝ) < 1/128)
  have h₂ := tendsto_V_pow_div 5 (by norm_num : (0:ℝ) < 2)
  have h₃ := tendsto_V_pow_div 5 (by norm_num : (0:ℝ) < 1)
  have hr := (h₁.const_mul 2).add ((h₂.add h₃).const_mul (massConst j))
  simp only [rpow_ofNat, rpow_one, mul_zero, add_zero] at hr
  apply hr.congr'
  filter_upwards [tendsto_L.eventually_gt_atTop 0] with X hL
  have hY : Y X ^ 4 = L X ^ (1/128 : ℝ) := by rw [Y, ← rpow_mul_natCast hL.le]; norm_num
  rw [seedRate, h_pow_order hL.le, hY]
  field_simp [hL.ne', (rpow_pos_of_pos hL (1/128)).ne']

/-- Bottom lengths can afford their entire crude `O_j(T)` estimate, including the weight. -/
theorem tendsto_bottom_budget : Tendsto (fun X => V X ^ 5 * bottomRate X) atTop (𝓝 0) := by
  apply (tendsto_V_pow_div 5 (by norm_num : (0:ℝ) < 311/51200)).congr'
  filter_upwards [tendsto_L.eventually_gt_atTop 0] with X hL
  rw [bottomRate, Y, ← rpow_mul_natCast hL.le, ← rpow_sub_one hL.ne', ← rpow_mul hL.le,
    ← rpow_add hL, div_eq_mul_inv, ← rpow_neg hL.le]
  norm_num

/-- The logarithm of the cutoff at the shortest active node is at least any fixed constant. -/
theorem eventually_cut_room (c : ℝ) : ∀ᶠ X in atTop, c * V X ≤ Y X := by
  have hr : Tendsto (fun X => c * (V X / Y X)) atTop (𝓝 0) := by
    simpa only [Y, pow_one, mul_zero] using
      (tendsto_V_pow_div 1 (by norm_num : (0:ℝ) < 1/512)).const_mul c
  filter_upwards [hr.eventually_lt_const zero_lt_one, tendsto_Y.eventually_gt_atTop 0] with X hc hy
  rw [← mul_div_assoc, div_lt_iff₀ hy, one_mul] at hc
  exact hc.le

/-- The room and strip inequalities and the root square condition follow from the same
window estimate: eventually `(1+H)^2 ≤ h^4 ≤ Y`. -/
theorem eventually_scales : ∀ᶠ X in atTop,
    1 ≤ h X ∧ 100 * (H X + 1) ≤ Y X ∧ (h X + 1) * (H X + 1) ≤ Y X ∧
    L X ≤ h X ^ (j+1) ∧ (1 + H X)^2 ≤ Y X ∧ Y X ≤ L X := by
  filter_upwards [tendsto_h.eventually_ge_atTop 8193, tendsto_L.eventually_ge_atTop 1] with X hw hL
  have hh : 1 ≤ h X := by linarith only [hw]
  have hH : h X ≤ H X := by rw [H_eq]; linarith only [hh]
  have hH₀ : 0 ≤ 1 + H X := by linarith only [hh, hH]
  have hbound : 1 + H X ≤ h X ^ 2 := calc
    _ ≤ 8193 * h X := by rw [H_eq]; linarith only [hh]
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right hw (zero_le_one.trans hh)
  have hsquare : (1 + H X)^2 ≤ Y X := calc
    _ ≤ (h X^2)^2 := pow_le_pow_left₀ hH₀ hbound 2
    _ = h X^4 := by ring
    _ ≤ h X^8 := pow_le_pow_right₀ hh (by decide)
    _ = Y X := h_pow_eight (zero_le_one.trans hL)
  have hmul (a : ℝ) (ha : a ≤ 1 + H X) : a * (H X + 1) ≤ Y X := by
    rw [add_comm (H X)]
    exact (mul_le_mul_of_nonneg_right ha hH₀).trans ((sq (1 + H X)).symm.le.trans hsquare)
  refine ⟨hh, hmul 100 (by linarith only [hw,hH]), hmul _ (by linarith only [hH]),
    (h_pow_order (zero_le_one.trans hL)).symm ▸ le_self_pow₀ hL (by decide), hsquare, ?_⟩
  calc Y X ≤ L X ^ (1:ℝ) := rpow_le_rpow_of_exponent_le hL (by norm_num)
       _ = L X := rpow_one _

end
end Erdos970.Research.Brun.Edge.Buffer.Schedule
