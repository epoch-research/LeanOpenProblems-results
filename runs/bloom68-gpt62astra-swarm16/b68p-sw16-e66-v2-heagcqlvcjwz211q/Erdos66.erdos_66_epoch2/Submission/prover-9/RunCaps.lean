import Submission.RunWorld
import Submission.RunBudgets
import Submission.ScheduleNear

/-! ## Uniform quantitative dyadic rates for the scheduled run

These rates do not depend on an era pair or on a residue-table target.
-/

namespace Erdos66.RunCaps

open Filter Finset RunBudgets
open scoped Topology

variable {extra : ℕ → ℕ} (R : Scheduled extra)

/-- The realized edge cap paid for by every field of the current window. -/
noncomputable abbrev W (b : ℕ) := cap (R.G.e (dyadicSite R.G b))

/-- Ambient slab precision after paying for every relevant slot. -/
noncomputable def α (b : ℕ) : ℝ := 1/((R.G.e (dyadicSite R.G b) : ℝ)+1)

lemma W_pos (b : ℕ) : 0 < W R b := cap_pos _
lemma α_pos (b : ℕ) : 0 < α R b := by unfold α; positivity
lemma α_le_one (b : ℕ) : α R b ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) (R.G.e (dyadicSite R.G b))])
lemma α_tendsto : Tendsto (α R) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.comp (R.G.grow_e.comp (dyadicSite_tendsto R.G))

/-- The canonical cap, even multiplied by any fixed constant, is negligible
relative to the length parameter of a dyadic slab. -/
lemma W_le_α_mul : ∀ᶠ b : ℕ in atTop, (W R b : ℝ) ≤ α R b * b := by
  filter_upwards [dyadic_overhead R] with b h
  let m := R.G.e (dyadicSite R.G b)
  have hg : (m+1)^8 * (cap m+1)^2 ≤ b := (Nat.le_add_left ..).trans h
  have hx : (m+1) * cap m ≤ b := (Nat.mul_le_mul (Nat.le_self_pow (by decide : 8 ≠ 0) _)
    ((Nat.le_succ _).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))).trans hg
  rw [α, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
  rw [mul_comm]
  exact_mod_cast hx

lemma W_small {d : ℝ} (hd : 0 < d) : ∀ᶠ b : ℕ in atTop, (W R b : ℝ) ≤ d * b := by
  filter_upwards [W_le_α_mul R, (α_tendsto R).eventually_le_const hd] with b hb ha
  exact hb.trans (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))

/-- A single power-of-two upper endpoint is used for both schedule notations. -/
lemma J_eq (b : ℕ) : ScheduleNear.J R.G (2^b) = dyadicSite R.G b := by
  simp only [ScheduleNear.J, dyadicSite, pow_succ, Nat.mul_comm]

/-- Geometry and carry-error estimates used *together* in the residue grid. -/
theorem dyadic_inputs : ∀ᶠ b : ℕ in atTop, ∀ i k, ScheduleNear.Eligible R.G (2^b) i →
    ScheduleNear.Eligible R.G (2^b) k →
    let G := R.world
    let S := G.activeSlots i ∩ G.activeSlots k
    let et := fun j ↦ eps (R.G.e j)
    let Δ := ∑ j ∈ S, (et j + 32 * ((G.D j).t : ℝ) / G.p (j/2))
    let Γ := ∑ j ∈ S, 2 * et j * (1 + ((G.D j).t : ℝ) / G.p (j/2))
    max (G.hi i) (G.hi k) ≤ 2 * min (G.lo i) (G.lo k) ∧
    (∀ j ∈ Ico (min (G.lo i) (G.lo k)) (max (G.hi i) (G.hi k)), (G.D j).Good (et j) (et j)) ∧
    Δ ≤ α R b ∧ Γ * Real.exp Δ ≤ α R b / Real.exp (W R b) := by
  have ht := dyadicSite_tendsto R.G
  have hnear := (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually
    (ScheduleNear.eligible_near R.G (by norm_num) R.geometry_budget)
  filter_upwards [hnear, ht.eventually (all_widths R), ht.eventually (mixed_good R),
    ht.eventually (mixed_error_sum R 0), ht.eventually (mixed_marked_sum R 1)] with
    b hnear hw hg he hm i k hi hk
  dsimp only
  let J := dyadicSite R.G b
  have hlo (u : ℕ) (hu : ScheduleNear.Eligible R.G (2^b) u) : J/2 < R.G.lo u := by
    simp only [J, ← J_eq R b]; exact (hnear u hu).2
  have hle (u : ℕ) (hu : ScheduleNear.Eligible R.G (2^b) u) : u ≤ J := by
    simp only [J, ← J_eq R b]; exact hu.le_J R.G
  have hleft := hlo i hi
  have hright := hlo k hk
  have hll : J/2 < min (R.G.lo i) (R.G.lo k) := lt_min hleft hright
  have hhi : max (R.G.hi i) (R.G.hi k) ≤ J :=
    max_le ((R.G.hi_le i).trans (hle i hi)) ((R.G.hi_le k).trans (hle k hk))
  have hc : max (R.world.hi i) (R.world.hi k) ≤ 2 * min (R.world.lo i) (R.world.lo k) := by
    simp only [DesignSchedule.Run.world_hi, DesignSchedule.Run.world_lo]; omega
  let S := R.world.activeSlots i ∩ R.world.activeSlots k
  have hS : ∀ r ∈ S, J/2 ≤ r := fun r hr ↦ hleft.le.trans (mem_Ico.mp (mem_inter.mp hr).1).1
  have hcard : S.card ≤ width (R.G.e J) := by
    apply (card_le_card (inter_subset_left (s₂ := R.world.activeSlots k))).trans
    rw [R.world_activeSlots, Nat.card_Ico]
    exact (Nat.sub_le_sub_right (R.G.hi_le i) _).trans (hw i (hle i hi))
  have hδ := he S hS hcard
  have hγ := hm S hS hcard
  simp only [zero_mul, Real.exp_zero, one_mul] at hδ
  simp only [one_mul] at hγ
  refine ⟨hc, fun j hj ↦ hg j (hll.le.trans (mem_Ico.mp hj).1), ?_, ?_⟩
  · simpa only [S, α, DesignSchedule.Run.world_p, DesignSchedule.Run.world_D] using hδ
  · rw [le_div_iff₀ (Real.exp_pos _), mul_comm _ (Real.exp (W R b)), mul_comm _ (Real.exp _)]
    simpa only [S, W, α, DesignSchedule.Run.world_D, DesignSchedule.Run.world_p, mul_div_assoc] using hγ

end Erdos66.RunCaps
