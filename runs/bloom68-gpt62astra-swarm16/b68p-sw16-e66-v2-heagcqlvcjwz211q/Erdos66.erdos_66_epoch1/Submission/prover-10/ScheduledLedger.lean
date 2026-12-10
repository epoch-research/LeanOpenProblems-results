import Submission.ScheduledSlots
import Submission.ScheduleResidual
import Submission.ScheduleCost

/-! # Residual and cost bounds for the scheduled slot stream

`cut` is a chain index. The first retained physical cell is `cut + 1`.
The residual charge uses `ScheduledSlots.W`, not the smaller near-event weight.
-/

namespace Erdos66.ScheduledLedger
open Filter Topology Sliding Erdos66.Stream SlotCertificate ScheduledSlots

/-- The schedule counts radix digits in `ℕ`; the slots' ledger writes their cost in `ℝ`. -/
theorem trimCharge_eq (k : ℕ) : Chain.trimCharge W loops k = trim k := by
  simp [Chain.trimCharge, trim]

theorem F_trimCharge (k : ℕ) : (Chain.trimCharge W loops k)^2 ≤ F k := by
  rw [trimCharge_eq]; exact F_trim k

/-- The near-event multiplicity fits the residual cap, without increasing the MGF tilt. -/
theorem nearWeight_le_W (k : ℕ) : RankBudget.nearWeight k ≤ W k := by
  have h : 2 ≤ G k := (show 2 ≤ 16 by decide).trans (Nat.le_mul_of_pos_right 16 (g_pos k))
  exact (Nat.pow_le_pow_left h (k^2)).trans (Nat.pow_le_pow_right (G_pos k) (Nat.le_succ _))

/-- The loop-only budget is paid too (in the form used by `LoopSchedule`). -/
theorem F_loop (k : ℕ) : (32:ℝ)^(k^2) ≤ F k := by
  have hloop : (32:ℝ)^(k^2) ≤ (loops k : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left (32^(k^2)) (by decide : 0 < 2)
  have ht : (loops k : ℝ) ≤ trim k := le_add_of_nonneg_right (by positivity)
  have h1 : 1 ≤ trim k := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 32)).trans (hloop.trans ht)
  exact (hloop.trans ht).trans ((le_self_pow₀ h1 (by decide : 2 ≠ 0)).trans (F_trim k))

variable (s : Chain Good F)

theorem trimTolerance_tendsto : Tendsto (s.trimTolerance W loops) atTop (𝓝 0) :=
  s.trimTolerance_tendsto W loops F_trimCharge

/-- The generic cost envelope, for the actual masks, colors and augmented radix cost. -/
theorem eventually_envelope : ∀ᶠ i : ℕ in atTop,
    Cost.Envelope (C s) (radixCost s) (i+1) (s.X i) :=
  ScheduledCost.eventually_envelope s (mask s) (color s) (fun i ↦ G (s.r i)) G
    G_pos G_mono (fun _ ↦ le_rfl) F_W

/-- Both estimates hold beyond one cutoff, uniformly in the target epoch `J`. -/
theorem eventually_cutoff : ∀ᶠ cut : ℕ in atTop, ∀ i ≥ cut,
    Cost.Envelope (C s) (radixCost s) (i+1) (s.X i) ∧
    ∀ J ≥ i, weightLoss (radixCost s) ((C s).lo (i+1)) (i+1+1) ≤ W (s.r J) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((eventually_envelope s).and (weightLoss_bound s))
  filter_upwards [eventually_ge_atTop K] with cut hc i hi
  obtain ⟨he, hw⟩ := hK i (hc.trans hi)
  exact ⟨he, fun J hij ↦ hw.trans (W_mono (s.rank_mono hij))⟩

/-- On the physical far list the left shell therefore pays at most the target cap. -/
theorem eventually_weightLoss_farList : ∀ᶠ cut : ℕ in atTop, ∀ J, ∀ u ∈ s.farList cut J,
    weightLoss (radixCost s) ((C s).lo u.1) (u.1+1) ≤ W (s.r J) := by
  filter_upwards [eventually_cutoff s] with cut hc J u hu
  obtain ⟨i,j,rfl,hi,hij,hj,_⟩ := s.mem_farList_iff.mp hu
  have hji : s.hi j ≤ j := Nat.sub_le ..
  exact (hc i hi).2 J (hij.le.trans (hji.trans hj))

end Erdos66.ScheduledLedger
