import Submission.FarCore

/-! # Paying for the two orientations of the far pool

The column-zero charge pays for the tier budget. The quartic stage bound then
absorbs the pool envelope and makes the full two-orientation threshold sublogarithmic.
-/

namespace Erdos66.Far.Global
open Assembly Filter Topology

/-- Doubling the width at most doubles the threshold: its additive `1` need not be doubled. -/
private theorem two_width_threshold_le_budget (t : ℕ) :
    (2 * (2 * (2 * Far.width t) * (1 + Far.star t)) + 1) * Far.star t ≤ 2 * Far.budget t := by
  calc
    _ ≤ (2 * (2 * (2 * Far.width t) * (1 + Far.star t)) + 2) * Far.star t :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_left (by decide : 1 ≤ 2) _)
    _ = 2 * ((2 * (2 * Far.width t * (1 + Far.star t)) + 1) * Far.star t) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 (Far.threshold_le_budget (le_refl (Far.width t)))

variable {E r : ℕ → ℕ} {charge : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} (W : Design E r charge)
variable (Hcharge : ∀ t K h R, (Far.budget t : ℝ) ≤ charge t K h R 0)
include Hcharge

/-- Absorb the doubled pool bound with any fixed positive additive cobound constant. -/
theorem paid_pool_of_pos (N : ℕ) {C : ℝ} (hC : 0 < C) : ∀ᶠ n : ℕ in atTop,
    2 * (((N : ℝ) + C) * (1 + L n) ^ 3 * binCap W n) ≤
      Real.exp (-4 * L n / (Far.star (k W n) : ℝ)) := by
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have habs := Far.eventually_mul_absorb 4 (e := 64 * ((N : ℝ) + C)) (c := 24)
    (by positivity) (by norm_num)
  filter_upwards [eventually_ge_atTop (W.S.B 32), hL.eventually habs] with n hn ha
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr ((W.S.B_pos _).trans_le hn)
  have h4 : (Z W n) ^ 4 ≤ L n := (W.S.occ_quartic_le_log hn).trans
    (Real.log_le_log hn0 (le_add_of_nonneg_right zero_le_one))
  have hb : (Far.budget (k W n) : ℝ) ≤ Z W n := by exact_mod_cast W.far_budget Hcharge (j W n)
  calc
    _ = 64 * ((N : ℝ) + C) * (1 + L n) ^ 4 * Real.exp (24 * (Z W n) ^ 2) * gain W n := by
      unfold binCap
      ring
    _ ≤ _ := ha (Z W n) (k W n) h4 hb

/-- The doubled envelope with the literal constant from the far bin count. -/
theorem paid_pool (N : ℕ) : ∀ᶠ n : ℕ in atTop,
    2 * (((N : ℝ) + 8) * (1 + L n) ^ 3 * binCap W n) ≤
      Real.exp (-4 * L n / (Far.star (k W n) : ℝ)) :=
  paid_pool_of_pos W Hcharge N (by norm_num : (0 : ℝ) < 8)

/-- With both orientations (`Wn = 2 * width`), the threshold divided by `log n` tends to zero. -/
theorem paid_threshold : Tendsto (fun n : ℕ =>
    (((2 * (2 * (2 * Far.width (k W n)) * (1 + Far.star (k W n))) + 1) *
      Far.star (k W n) : ℕ) : ℝ) / Real.log n) atTop (𝓝 0) := by
  have hZ : Tendsto (Z W) atTop atTop := tendsto_atTop_add_const_right atTop (W.S.A : ℝ)
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (W.S.tendsto_occ 32))
  have hlim : Tendsto (fun n => 2 / (Z W n) ^ 3) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hZ).const_div_atTop 2
  apply squeeze_zero' _ _ hlim
  · exact Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n)
  · filter_upwards [eventually_ge_atTop (W.S.B 32), hZ.eventually_gt_atTop 0] with n hn hz
    have h4 : (Z W n) ^ 4 ≤ Real.log n := W.S.occ_quartic_le_log hn
    have ht := (two_width_threshold_le_budget (k W n)).trans
      (Nat.mul_le_mul_left 2 (W.far_budget Hcharge (j W n)))
    calc
      _ ≤ 2 * Z W n / Real.log n :=
        div_le_div_of_nonneg_right (by exact_mod_cast ht) (Real.log_natCast_nonneg n)
      _ ≤ 2 / (Z W n) ^ 3 := by
        apply (div_le_div_iff₀ ((pow_pos hz 4).trans_le h4) (pow_pos hz 3)).2
        calc
          2 * Z W n * (Z W n) ^ 3 = 2 * (Z W n) ^ 4 := by ring
          _ ≤ 2 * Real.log n := mul_le_mul_of_nonneg_left h4 zero_le_two

end Erdos66.Far.Global
