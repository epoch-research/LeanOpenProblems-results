import Submission.ChosenScalar11
import Submission.FarThreshold

/-! # Far-tail parameters for a funded chart

The stage scale is the logarithm of the place, not the place itself. The same
level charge works for every accuracy `η` and every lookback `C`.
-/

open Filter

namespace Erdos66.Roll.Funding.Chosen

variable {D guard : ℕ → ℕ} {err : ℕ → ℝ} {extra : (ℕ → ℕ) → ℕ → ℝ} {floor : ℕ}
variable (a : Chosen D guard err extra floor)

/-- The explicit star cutoff, matching size and tilt work for the physical edge cap. -/
theorem eventually_far_select (C : ℕ)
    (hroot : ∀ r : ℕ, Real.exp (((r : ℝ) * 2 ^ (D r + 1)) ^ 2) ≤ extra a.K r)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop,
      let L := Real.log ((a.chart C).place k)
      let W := (2 : ℝ) ^ D (a.level k)
      FarThreshold.Bounds (η / 2) (1 / 352) L (a.level k) W
        (FarThreshold.starCut L W) (FarThreshold.matchingSize (a.level k) (1 / 352))
        (FarThreshold.tilt L W) := by
  refine FarThreshold.eventually_select (C := 1) (half_pos hη) (by norm_num)
    (a.log_place_tendsto C) (tendsto_natCast_atTop_iff.mpr a.level_tendsto)
    (.of_forall fun k => one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) ?_
  filter_upwards [a.rootBound C hroot] with k hk
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ _))
    (Nat.cast_nonneg (a.level k))).trans hk

/-- Existence form, with all three witnesses uniform over targets in stage `k`. -/
theorem eventually_far_params (C : ℕ)
    (hroot : ∀ r : ℕ, Real.exp (((r : ℝ) * 2 ^ (D r + 1)) ^ 2) ≤ extra a.K r)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∃ (D' r' : ℕ) (t' : ℝ),
      FarThreshold.Bounds (η / 2) (1 / 352) (Real.log ((a.chart C).place k))
        (a.level k) ((2 : ℝ) ^ D (a.level k)) D' r' t' :=
  (a.eventually_far_select C hroot hη).mono fun _ hk => ⟨_, _, _, hk⟩

/-- Positivity and the twofold successor bound for the stage union; no extra charge needed. -/
theorem eventually_far_scale_bounds (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, 0 < Real.log ((a.chart C).place k) ∧
      Real.log ((a.chart C).place (k + 1)) ≤ 2 * Real.log ((a.chart C).place k) := by
  filter_upwards [(a.log_place_tendsto C).eventually_gt_atTop 0,
    a.cal.tendsto_block.eventually_ge_atTop 1, a.level_tendsto.eventually_ge_atTop 45]
    with k hpos hb hg
  refine ⟨hpos, ?_⟩
  have hg' : (45 : ℝ) ≤ a.level k := by exact_mod_cast hg
  have hl := (a.log_place_bounds C hb).1
  have hm : Real.log ((a.chart C).slot k).r ≤ 22 * a.w k := (a.mass_bounds C).upper k
  calc
    Real.log ((a.chart C).place (k + 1)) =
        Real.log ((a.chart C).place k) + Real.log ((a.chart C).slot k).r := by
      simp only [a.log_place, Mass.L, Finset.sum_range_succ]
    _ ≤ 2 * Real.log ((a.chart C).place k) := by
      nlinarith only [hl, hm, mul_nonneg (sub_nonneg.mpr hg') (a.w_pos k).le]

end Erdos66.Roll.Funding.Chosen
