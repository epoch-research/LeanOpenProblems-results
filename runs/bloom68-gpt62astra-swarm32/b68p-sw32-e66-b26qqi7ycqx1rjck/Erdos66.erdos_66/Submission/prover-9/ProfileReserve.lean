import Submission.ActivityFrozen
import Submission.ChartMean

/-! # Reserve bounds and normalizations for the same Bernoulli chart

For `h : Activity.StageReserve c R 1`, `h.eventually_model_unclipped le_rfl`
(from `ActivityFrozen`) is already the exact hypothesis of `Frozen.fake_limit_periodic`.
Here we connect its pointweights to `ChartMean` and make the finite-prefix convention
for the uniform key bounds explicit. No cyclic row estimate is used.
-/

namespace Erdos66.ProfileReserve
open Filter Real Roll Roll.Activity
open scoped Topology

variable {c : Chart} {R : ℕ → ℝ}

/-- The equality also holds for slots with no valid digit (`0⁻¹ = 0`). -/
theorem inv_density_eq_normAt (c : Chart) (i : ℕ) :
    (density c i)⁻¹ = ChartMean.normAt c i := by
  simp only [density, ← Finset.prod_inv_distrib, ChartMean.normAt, delta, inv_div,
    ChartMean.scale, ChartMean.digits, live]

theorem mask_eq_valueAt (c : Chart) (i a : ℕ) : mask c i a = ChartMean.valueAt c i a := by
  simp only [mask, ChartMean.valueAt, inv_density_eq_normAt]

/-- `Frozen.normalized` tests support (hence positivity), not just digit validity. -/
theorem normalized_eq_valueAt {a : ℕ} (ha : 0 < a) :
    Frozen.normalized c (density c) a = ChartMean.valueAt c (c.stage a) a :=
  (frozen_normalized_eq ha).trans (mask_eq_valueAt c _ _)

theorem eventually_pointWeight_normalized (h : StageReserve c R 1) :
    ∀ᶠ a in atTop, pointWeight c Kernel.model a =
      Kernel.model (pointBase c a) * Frozen.normalized c (density c) a :=
  (h.eventually_model_unclipped le_rfl).mono fun _ ha ↦ Frozen.marginal_eq c ha

theorem eventually_pointWeight_valueAt (h : StageReserve c R 1) :
    ∀ᶠ a in atTop, pointWeight c Kernel.model a =
      Kernel.model (pointBase c a) * ChartMean.valueAt c (c.stage a) a := by
  filter_upwards [eventually_pointWeight_normalized h, eventually_gt_atTop (0 : ℕ)] with a hw ha
  rw [hw, normalized_eq_valueAt ha]

/-- A rewrite on the full symmetric window, for any flag (including heavy flags). -/
theorem row_eq_valueAt {n a : ℕ} (ha : a ∈ Glue.window n (Frozen.lower c n))
    (flag : ℕ → ℕ → ℝ) : Frozen.row c (density c) flag n a =
      (ChartMean.valueAt c (c.stage a) a * ChartMean.valueAt c (c.stage (n-a)) (n-a)) * flag n a := by
  obtain ⟨_, h₁, h₂⟩ := Frozen.mem_window.mp ha
  have hm : 0 < Frozen.lower c n := c.place_pos _
  rw [Frozen.row, normalized_eq_valueAt (hm.trans_le h₁), normalized_eq_valueAt (hm.trans_le h₂)]

/-- Use the unconditional Bernoulli bound on the uncontrolled prefix of stages. -/
noncomputable def pmax (S : ℕ → ℝ) (N i : ℕ) : ℝ := if N ≤ i then exp (-S i / 4) else 1

theorem pmax_tendsto_zero (hR : Tendsto R atTop atTop) (N : ℕ) :
    Tendsto (pmax R N) atTop (𝓝 0) := by
  have he : Tendsto (fun i ↦ exp (-R i / 4)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using
      tendsto_exp_neg_atTop_nhds_zero.comp (hR.atTop_div_const (by norm_num : (0 : ℝ) < 4))
  apply he.congr'
  filter_upwards [eventually_ge_atTop N] with i hi using (if_pos hi).symm

/-- One cutoff works for *all* keys, realized or not, on single stages and on both
adjacent near stages. The latter uses the smaller reserve; `R` need not be monotone. -/
theorem exists_pmax (h : StageReserve c R 1) : ∃ N : ℕ,
    (∀ k : Key, prob c Kernel.model k ≤ pmax R N k.i) ∧
    ∀ (i : ℕ) (k : Key), k.i = i-1 ∨ k.i = i → prob c Kernel.model k ≤ pmax (nearReserve R) N i := by
  have hs := h.eventually_model_stage le_rfl
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs.and (eventually_near_prob_of_stage hs))
  have cap (S : ℕ → ℝ) (i : ℕ) (k : Key) (ht : N ≤ i → prob c Kernel.model k ≤ exp (-S i / 4)) :
      prob c Kernel.model k ≤ pmax S N i := by
    by_cases hi : N ≤ i
    · simpa only [pmax, if_pos hi] using ht hi
    · simpa only [pmax, if_neg hi] using (prob_mem_Icc c Kernel.model k).2
  exact ⟨N, fun k ↦ cap R k.i k (fun hi ↦ (hN _ hi).1.prob_le k rfl),
    fun i k hk ↦ cap _ i k (fun hi ↦ (hN _ hi).2 k hk)⟩

end Erdos66.ProfileReserve
