import Submission.FineStage
import Submission.FundedChart
import Submission.ChartLimit

/-! # A standalone consumer of the exact finite-target cover on a funded chart -/

namespace Erdos66.FineAdapter12
open Filter Finset Roll
open scoped Topology

variable {D guard : ℕ → ℕ} {err : ℕ → ℝ} {extra : (ℕ → ℕ) → ℕ → ℝ} {floor : ℕ}
variable (a : Funding.Chosen D guard err extra floor) (C : ℕ)
local notation "c" => a.chart C

private lemma weight_mono : Monotone a.w := fun _ _ hij =>
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (BlockBudget.block_mono a.cal.schedule hij)) a.cal.pos.le

private lemma scale_pos : ∀ᶠ k in atTop, 0 < (c).scale k := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  have hh : 1 < (c).place k := by simpa only [Chart.place_zero] using (c).strictMono_place hk
  exact Real.log_pos (by exact_mod_cast hh)

/-- The width of one log-size block is little-o of the log stage size. -/
theorem width_div_scale : Tendsto (fun k => a.w k / (c).scale k) atTop (𝓝 0) := by
  have ht : Tendsto (fun k => (a.level k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp a.level_tendsto
  have ht' : Tendsto (fun k => (a.level k:ℝ)-1) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1:ℝ) ht
  have hu : Tendsto (fun k => 2 / ((a.level k:ℝ) - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht'
  refine squeeze_zero' ?_ ?_ hu
  · exact Eventually.of_forall fun k => div_nonneg (a.w_pos k).le ((c).scale_nonneg k)
  · filter_upwards [a.cal.tendsto_block.eventually_ge_atTop 1, ht'.eventually_gt_atTop 0,
      scale_pos a C] with k hb hg hp
    apply (div_le_div_iff₀ hp hg).mpr
    have hl := (a.log_place_bounds C hb).1
    change a.w k * ((a.level k:ℝ) - 1) ≤ 2 * Real.log ((c).place k)
    linarith only [hl]

/-- The two full-radix ends of the fine code cost only O(w), on *both* adjacent stages. -/
theorem adjacent_end_costs (k i : ℕ) (hi : i = k ∨ i = k-1) :
    Real.log ((c).place ((c).lo i)) ≤ 22 * a.w k ∧
    Real.log ((c).place (k+1)) - Real.log ((c).place ((c).hi i)) ≤ (22*((C:ℝ)+2)) * a.w k := by
  have hik : i ≤ k := by omega
  have hki : k ≤ i+1 := by omega
  let M := fun j => Real.log ((c).slot j).r
  have hg (r : ℕ) : (r:ℝ)/2^r ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
  constructor
  · rw [a.log_place C]
    calc
      _ ≤ Mass.L M (a.cal.st (a.cal.b i - a.level i)) :=
        Mass.L_mono (a.mass_bounds C) (min_le_left ..)
      _ ≤ 22*((a.level i:ℝ)/2^(a.level i))*a.w i := Mass.L_lag_le a.cal.schedule (a.mass_bounds C) _
      _ ≤ 22*a.w i := mul_le_mul_of_nonneg_right (by linarith only [hg (a.level i)]) (a.w_pos i).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (weight_mono a hik) (by norm_num)
  · rw [a.log_place C, a.log_place C]
    have huv : i-C ≤ k+1 := by omega
    have hm : ∀ j, i-C ≤ j → j < k+1 → 0 ≤ M j ∧ M j ≤ 22*a.w k := fun j _ hj =>
      ⟨Real.log_natCast_nonneg _, ((a.mass_bounds C).upper j).trans
        (mul_le_mul_of_nonneg_left (weight_mono a (by omega)) (by norm_num))⟩
    calc
      _ ≤ ((k+1-(i-C):ℕ):ℝ)*(22*a.w k) := (Mass.L_sub_bounds huv hm).2
      _ ≤ ((C+2:ℕ):ℝ)*(22*a.w k) := by
        apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : k+1-(i-C) ≤ C+2))
        exact mul_nonneg (by norm_num) (a.w_pos k).le
      _ = _ := by push_cast; ring

/-- One fixed cost function works for every accuracy. -/
theorem cost_rate (hD : Monotone D) (hd : ∀ r, (r+1)*r ≤ D r) :
    Tendsto (fun k => NearRows.cost c k (fun j => (a.tile j).descriptorCost) / (c).scale k)
      atTop (𝓝 0) := by
  apply NearRows.tendsto_cost_div c (width_div_scale a C)
    (Eventually.of_forall (adjacent_end_costs a C)) (C := 1)
  apply Eventually.of_forall; intro k
  obtain ⟨_,hb⟩ := a.near_costs hD hd C (i:=k) le_rfl (Nat.le_succ k) ((c).active k) (fun _ hj => hj)
  rw [one_mul]
  exact hb.trans <| div_le_self (a.w_pos k).le (by have := Nat.cast_nonneg (α:=ℝ) (a.level k); linarith)

/-- Finite targets, *from the actual window*, reproducing the entire ordered weight function. -/
theorem tests_fixed_cost (k : ℕ) : ∃ T ⊆ (c).window k,
    (T.card:ℝ) ≤ Real.exp (NearRows.cost c k (fun j => (a.tile j).descriptorCost)) ∧
    ∀ n ∈ (c).window k, ∃ m ∈ T, NearRows.W c k m = NearRows.W c k n :=
  NearRows.tests_of_costs c k a.tile (fun _ => rfl) (err:=err ∘ a.level)
    (fun j _ => (a.supplied j).good)

/-- Every positive exponential rate suffices eventually, without changing the funded chart. -/
theorem eventually_tests (hD : Monotone D) (hd : ∀ r, (r+1)*r ≤ D r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ T ⊆ (c).window k, (T.card:ℝ) ≤ Real.exp (ε*(c).scale k) ∧
      ∀ n ∈ (c).window k, ∃ m ∈ T, NearRows.W c k m = NearRows.W c k n := by
  filter_upwards [(cost_rate a C hD hd).eventually_lt_const hε, scale_pos a C] with k h hk
  obtain ⟨T,hsub,hcard,hcov⟩ := tests_fixed_cost a C k
  exact ⟨T,hsub,hcard.trans (Real.exp_le_exp.mpr ((div_lt_iff₀ hk).mp h).le),hcov⟩

end Erdos66.FineAdapter12
