import Submission.EG.DenseDefs

/-! # Numerical margins for the greedy ledger -/
namespace EG.Ledger
open Filter

noncomputable def cap (N : ℕ) : ℕ := ⌈pw N 865⌉₊

structure Margins (N : ℕ) : Prop where
  one_le_length : 1 ≤ pw N 70
  pos : 0 < pw N 865
  traffic : pw N 1570 * pw N 70 = pw N 775 * pw N 865
  local_size : pw N 720 * pw N 70 = pw N 790
  degree : 2 * ((cap N : ℝ) + pw N 860) < (N : ℝ)^(90/100 : ℝ)
  forbid : pw N 800 + pw N 775 + 2 * pw N 720 + pw N 790 < (N : ℝ)^(91/100 : ℝ)

private theorem eventually_scaled_lt (a b c : ℝ) (hab : a < b) :
    ∀ᶠ N : ℕ in atTop, c * (N : ℝ)^a < (N : ℝ)^b := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ)^(b-a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop c, eventually_gt_atTop (0 : ℕ)] with N hc hN
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc
    c * (N : ℝ)^a < (N : ℝ)^(b-a) * (N : ℝ)^a := mul_lt_mul_of_pos_right hc (Real.rpow_pos_of_pos hp _)
    _ = _ := by rw [← Real.rpow_add hp, sub_add_cancel]

theorem eventually_margins : ∀ᶠ N : ℕ in atTop, Margins N := by
  filter_upwards [eventually_scaled_lt (865/1000) (90/100) 6 (by norm_num),
    eventually_scaled_lt (800/1000) (91/100) 5 (by norm_num), eventually_ge_atTop (1 : ℕ)] with N hd hw hN
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le h1
  have hm {a b : ℕ} (h : a ≤ b) : pw N a ≤ pw N b :=
    Real.rpow_le_rpow_of_exponent_le h1 (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num))
  have hone (a : ℕ) : 1 ≤ pw N a := Real.one_le_rpow h1 (by positivity : 0 ≤ (a : ℝ)/1000)
  have hc : (cap N : ℝ) < pw N 865 + 1 := Nat.ceil_lt_add_one ((zero_le_one.trans (hone 865)))
  change 6 * pw N 865 < _ at hd
  change 5 * pw N 800 < _ at hw
  refine ⟨hone 70, zero_lt_one.trans_le (hone 865), ?_, ?_, ?_, ?_⟩
  · unfold pw; rw [← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num
  · unfold pw; rw [← Real.rpow_add hp]; norm_num
  · linarith only [hd, hc, hm (by decide : 860 ≤ 865), hone 865]
  · linarith only [hw, hm (by decide : 775 ≤ 800), hm (by decide : 720 ≤ 800), hm (by decide : 790 ≤ 800)]

end EG.Ledger
