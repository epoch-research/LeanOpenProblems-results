import Submission.FundedChart
import Submission.FrozenMean

/-! # Geometry of the funded chart for the near mean

All bounds are for the one chart `a.chart C`. No assumptions on physical digit counts,
activation probabilities, or additional schedule growth are needed. The common window
is written as an intersection; `ChartMean.common` reduces to this expression.
-/

namespace Erdos66.Roll.Funding.Chosen

open Filter Finset
open scoped Topology

variable {D guard : ℕ → ℕ} {err : ℕ → ℝ} {extra : (ℕ → ℕ) → ℕ → ℝ} {floor : ℕ}
variable (a : Chosen D guard err extra floor)

/-- The lower slot-mass bound and the diverging block scale force diverging radices. -/
theorem radix_tendsto (C : ℕ) :
    Tendsto (fun i => ((a.chart C).slot i).r) atTop atTop := by
  have hw : Tendsto a.w atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop
        a.cal.pos).comp a.cal.tendsto_block
  apply (tendsto_natCast_atTop_iff (R := ℝ)).1
  exact tendsto_atTop_mono (fun i => ((a.mass_bounds C).lower i).trans
    (Real.log_le_self (Nat.cast_nonneg _))) hw

theorem eventually_hi_add_two_le {C : ℕ} (hC : 2 ≤ C) :
    ∀ᶠ i in atTop, (a.chart C).hi i + 2 ≤ i := by
  filter_upwards [eventually_ge_atTop 2] with i hi
  change i - C + 2 ≤ i
  omega

theorem frozen_separation {C : ℕ} (hC : 2 ≤ C) :
    Tendsto (fun n => (Frozen.lower (a.chart C) n : ℝ) / n) atTop (𝓝 0) ∧
    Tendsto (fun n => (Frozen.periodBound (a.chart C) n : ℝ) / Frozen.lower (a.chart C) n)
      atTop (𝓝 0) :=
  Frozen.separation _ (a.radix_tendsto C) (a.eventually_hi_add_two_le hC)

/-- The two natural-number separation tests used by `Frozen.fake_marked_limit`. -/
theorem eventually_frozen_sizes {C : ℕ} (hC : 2 ≤ C) :
    ∀ᶠ n in atTop, 2 * Frozen.lower (a.chart C) n ≤ n+1 ∧
      2 * Frozen.periodBound (a.chart C) n ≤ Frozen.lower (a.chart C) n := by
  let c := a.chart C
  obtain ⟨hm, hQ⟩ := a.frozen_separation hC
  filter_upwards [hm.eventually_le_const (by norm_num : (0 : ℝ) < 1/2),
    hQ.eventually_le_const (by norm_num : (0 : ℝ) < 1/2), eventually_ge_atTop 1] with n hm hQ hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm' : 0 < (Frozen.lower c n : ℝ) := by exact_mod_cast c.place_pos _
  have hl := (div_le_iff₀ hn').mp hm
  have hp := (div_le_iff₀ hm').mp hQ
  have h₁ : 2 * Frozen.lower c n ≤ n := by
    exact_mod_cast (show (2 : ℝ) * (Frozen.lower c n) ≤ n by linarith only [hl])
  refine ⟨h₁.trans (Nat.le_succ n), ?_⟩
  exact_mod_cast (show (2 : ℝ) * (Frozen.periodBound c n) ≤ Frozen.lower c n by linarith only [hp])

theorem level_stage_tendsto (C : ℕ) :
    Tendsto (fun n => a.level ((a.chart C).stage n)) atTop atTop :=
  a.level_tendsto.comp (a.chart C).tendsto_stage

/-- The previous full block already has mass at least `(level k − 1) * w k / 2`,
while the next radix contributes at most `22 * w k`. Thus adjacent log-scales
have ratio tending to one, as needed for uniform stage estimates. -/
theorem log_place_succ_div_tendsto_one (C : ℕ) :
    Tendsto (fun k => Real.log ((a.chart C).place (k+1)) / Real.log ((a.chart C).place k))
      atTop (𝓝 1) := by
  let c := a.chart C
  have hpos : ∀ᶠ k in atTop, 0 < Real.log (c.place k) := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact Real.log_pos (by exact_mod_cast (c.place_zero ▸ c.strictMono_place hk))
  have hg : Tendsto (fun k => (a.level k : ℝ) - 1) atTop atTop :=
    by simpa only [sub_eq_add_neg, Function.comp_apply] using tendsto_atTop_add_const_right atTop
        (-1 : ℝ) (tendsto_natCast_atTop_atTop.comp a.level_tendsto)
  have hinc : Tendsto (fun k => Real.log (c.slot k).r / Real.log (c.place k)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (hg.const_div_atTop 44)
    · filter_upwards [hpos] with k hk
      exact div_nonneg ((a.mass_bounds C).mass_nonneg k) hk.le
    · filter_upwards [hpos, a.cal.tendsto_block.eventually_ge_atTop 1,
        hg.eventually_gt_atTop 0] with k hk hb hlev
      apply (div_le_div_iff₀ hk hlev).2
      calc
        _ ≤ (22 * a.w k) * ((a.level k : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right ((a.mass_bounds C).upper k) hlev.le
        _ ≤ 44 * Real.log (c.place k) := by linarith only [(a.log_place_bounds C hb).1]
  have hsum : Tendsto (fun k => 1 + Real.log (c.slot k).r / Real.log (c.place k)) atTop (𝓝 1) :=
    by simpa using hinc.const_add 1
  apply Tendsto.congr' _ hsum
  filter_upwards [hpos] with k hk
  change _ = Real.log (c.place (k+1)) / Real.log (c.place k)
  rw [c.place_succ, Nat.cast_mul, Real.log_mul (by exact_mod_cast (c.place_pos k).ne')
    (by exact_mod_cast (c.slot k).pos.ne'), add_div, div_self hk.ne']

theorem eventually_log_place_succ_le_two (C : ℕ) :
    ∀ᶠ k in atTop, Real.log ((a.chart C).place (k+1)) ≤ 2 * Real.log ((a.chart C).place k) := by
  filter_upwards [(a.log_place_succ_div_tendsto_one C).eventually_le_const (by norm_num : (1:ℝ) < 2),
    eventually_gt_atTop 0] with k h hk
  have hp : 1 < (a.chart C).place k := (a.chart C).place_zero ▸ (a.chart C).strictMono_place hk
  exact (div_le_iff₀ (Real.log_pos (by exact_mod_cast hp))).mp h

/-- A common slot is recent enough for the one-level loss in the physical
rates; its intersection has cardinal at most `WindowProduct.maxWidth (a.level k)`.
Only the first endpoint need be in `{k−1,k}`; natural subtraction also covers `k=0`. -/
theorem near_common_bounds (C : ℕ) {i j k : ℕ} (hi : i = k-1 ∨ i = k) :
    (((a.chart C).active i ∩ (a.chart C).active j).card ≤ 4 * (a.level k + 3)^2) ∧
    ∀ t ∈ (a.chart C).active i ∩ (a.chart C).active j, a.level k ≤ a.level t + 1 := by
  have hik : i ≤ k := by omega
  have hki : k ≤ i + 1 := by omega
  have hg := a.level_mono hik
  refine ⟨?_, fun t ht => a.near_age C hik hki (mem_inter.mp ht).1⟩
  calc
    _ ≤ ((a.chart C).active i).card := card_le_card inter_subset_left
    _ ≤ (a.level i+1) * a.level i := a.card_active_le C i
    _ ≤ (a.level k+1) * a.level k := Nat.mul_le_mul (Nat.succ_le_succ hg) hg
    _ ≤ 4 * (a.level k+3)^2 := by nlinarith

end Erdos66.Roll.Funding.Chosen
