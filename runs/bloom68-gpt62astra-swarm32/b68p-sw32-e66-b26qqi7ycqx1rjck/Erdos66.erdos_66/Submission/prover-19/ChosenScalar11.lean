import Submission.FundedChart
import Submission.BlockIndices11

/-! # Scalar budgets of the chosen chart

The stage index is subpower in `log P_k` with no extra charge. An exponential
level charge gives the square-root bound for the maximum edge weight. A
separate structural delay pays every local cost through the current stage,
including earlier levels whose caps were larger than the current one.
-/

open Filter Finset

namespace Erdos66.Roll.Funding.Chosen

variable {D guard : ℕ → ℕ} {err : ℕ → ℝ} {extra : (ℕ → ℕ) → ℕ → ℝ} {floor : ℕ}
variable (a : Chosen D guard err extra floor)

/-- Summing over earlier stages costs less than any fixed positive power of `log P_k`. -/
theorem stage_count_le_rpow_scale (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (k : ℝ) ≤ (Real.log ((a.chart C).place k)) ^ ε := by
  simpa only [a.log_place] using BlockIndices.stage_subpower a.cal.schedule (a.mass_bounds C) hε

/-- The scale in the scalar bounds is the log of the place itself. -/
theorem log_place_tendsto (C : ℕ) :
    Tendsto (fun k => Real.log ((a.chart C).place k)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (a.chart C).strictMono_place.tendsto_atTop)

/-- Transfer an eventual edge-weight charge using only monotonicity of exp/log.
The hypothesis can therefore also use a charge that starts above a fixed level. -/
theorem rootBound_of_stage_charge (C : ℕ) {W : ℕ → ℝ}
    (h : ∀ᶠ k : ℕ in atTop, Real.exp (((a.level k : ℝ) * W k) ^ 2) ≤ extra a.K (a.level k)) :
    ∀ᶠ k : ℕ in atTop, (a.level k : ℝ) * W k ≤ Real.sqrt (Real.log (Real.log ((a.chart C).place k))) := by
  filter_upwards [h, a.eventually_charge_log_place C] with k hk hp
  have he := hk.trans hp
  have hs := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le he)).2 he
  exact (le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hs))

/-- The explicit cap `W(k) = 2^(D(level k)+1)` covers both orientations of an edge. -/
theorem rootBound (C : ℕ)
    (h : ∀ r : ℕ, Real.exp (((r : ℝ) * 2 ^ (D r + 1)) ^ 2) ≤ extra a.K r) :
    ∀ᶠ k : ℕ in atTop, (a.level k : ℝ) * 2 ^ (D (a.level k) + 1) ≤
      Real.sqrt (Real.log (Real.log ((a.chart C).place k))) :=
  a.rootBound_of_stage_charge C (W := fun k => 2 ^ (D (a.level k) + 1))
    (Eventually.of_forall fun k => h (a.level k))

/-- Whole-past cost at the stronger variable exponent; `d` need not be monotone. -/
theorem past_power_le_level_root (C : ℕ) {d cost value : ℕ → ℕ}
    (hv : ∀ j, value j ≤ cost (a.level j))
    (h : ∀ r, (Budget.structuralDelay d cost r : ℝ) ≤ extra a.K r) :
    ∀ᶠ k : ℕ in atTop, (Budget.pastMax value k : ℝ) ^ d (a.level k) ≤
      (Real.log ((a.chart C).place k)) ^ (((a.level k : ℝ) + 1)⁻¹) := by
  filter_upwards [a.eventually_charge_log_place C] with k hk
  exact BlockBudget.past_power_le_root a.cal.schedule (fun j _ => hv j) ((h (a.level k)).trans hk)

/-- Fixed-exponent form of the whole-past bound, usable even if caps fluctuate. -/
theorem past_power_le_rpow_scale (C : ℕ) {d cost value : ℕ → ℕ}
    (hv : ∀ j, value j ≤ cost (a.level j))
    (h : ∀ r, (Budget.structuralDelay d cost r : ℝ) ≤ extra a.K r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (Budget.pastMax value k : ℝ) ^ d (a.level k) ≤
      (Real.log ((a.chart C).place k)) ^ ε := by
  obtain ⟨n, hn⟩ := exists_nat_ge ε⁻¹
  filter_upwards [a.past_power_le_level_root C hv h, a.level_tendsto.eventually_ge_atTop n,
    (a.log_place_tendsto C).eventually_ge_atTop 1] with k hk hn' hL
  apply hk.trans (Real.rpow_le_rpow_of_exponent_le hL _)
  exact inv_le_of_inv_le₀ hε (hn.trans ((Nat.cast_le.mpr hn').trans (le_add_of_nonneg_right zero_le_one)))

/-- Per-level allowance for the physical count `16*(t.K+1)^2*t.s^2`. -/
def farLevelCost (K guard : ℕ → ℕ) (r : ℕ) : ℕ := 16 * (K r + 1)^2 * (guard r)^2

/-- The least whole-past cap from the actual selected tiles (up to the floor 1). -/
def farXi (k : ℕ) : ℕ := Budget.pastMax (fun j => 16 * ((a.tile j).K + 1)^2 * ((a.tile j).s)^2) k

lemma tileCost_le_farLevelCost (j : ℕ) :
    16 * ((a.tile j).K + 1)^2 * (a.tile j).s^2 ≤ farLevelCost a.K guard (a.level j) := by
  rw [farLevelCost, level, (a.supplied j).guard_eq]
  gcongr
  exact (a.supplied j).cap

lemma tileCost_le_farXi {j k : ℕ} (hj : j ≤ k) :
    16 * ((a.tile j).K + 1)^2 * (a.tile j).s^2 ≤ a.farXi k :=
  (Finset.le_sup (f := fun l => 16 * ((a.tile l).K + 1)^2 * (a.tile l).s^2)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_max_right ..)

lemma two_le_farXi (k : ℕ) : 2 ≤ a.farXi k := by
  apply le_trans _ (a.tileCost_le_farXi (le_refl k))
  have h₁ : 1 ≤ ((a.tile k).K+1)^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.succ_ne_zero _))
  have h₂ : 1 ≤ (a.tile k).s^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (a.tile k).spos.ne')
  calc
    2 ≤ 16*1*1 := by norm_num
    _ ≤ 16*((a.tile k).K+1)^2*(a.tile k).s^2 := by gcongr

/-- The physical whole-past cap to the exponent needed for two active windows. -/
theorem farXi_pow_le_rpow_scale (C : ℕ)
    (h : ∀ r, (Budget.structuralDelay (fun l => 2*D l+2) (farLevelCost a.K guard) r : ℝ) ≤ extra a.K r)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (a.farXi k : ℝ) ^ (2*D (a.level k)+2) ≤
      (Real.log ((a.chart C).place k)) ^ ε :=
  a.past_power_le_rpow_scale C a.tileCost_le_farLevelCost h hε

/-- Pairwise form: both active indices may be anywhere through `k`. -/
theorem farXi_union_pow_le_rpow_scale (C : ℕ) (hD : Monotone D) (hd : ∀ r, (r+1)*r ≤ D r)
    (h : ∀ r, (Budget.structuralDelay (fun l => 2*D l+2) (farLevelCost a.K guard) r : ℝ) ≤ extra a.K r)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k : ℕ in atTop, ∀ i ≤ k, ∀ j ≤ k,
      (a.farXi k : ℝ) ^ (((a.chart C).active i ∪ (a.chart C).active j).card+2) ≤
        (Real.log ((a.chart C).place k)) ^ ε := by
  filter_upwards [a.farXi_pow_le_rpow_scale C h hε] with k hk i hi j hj
  have hb (p : ℕ) (hp : p ≤ k) : ((a.chart C).active p).card ≤ D (a.level k) :=
    (a.card_active_le C p).trans ((hd _).trans (hD (a.level_mono hp)))
  have hcard := (Finset.card_union_le ((a.chart C).active i) ((a.chart C).active j)).trans
    (Nat.add_le_add (hb i hi) (hb j hj))
  have hXi : (1 : ℝ) ≤ (a.farXi k : ℝ) := by exact_mod_cast (show 1 ≤ a.farXi k from (by decide : 1 ≤ 2).trans (a.two_le_farXi k))
  exact (pow_le_pow_right₀ hXi (show ((a.chart C).active i ∪ (a.chart C).active j).card+2 ≤ 2*D (a.level k)+2 by omega)).trans hk

end Erdos66.Roll.Funding.Chosen
