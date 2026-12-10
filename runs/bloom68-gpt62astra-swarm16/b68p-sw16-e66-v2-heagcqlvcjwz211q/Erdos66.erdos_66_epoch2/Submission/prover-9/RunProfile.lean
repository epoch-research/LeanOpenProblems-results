import Submission.RunWorld
import Submission.RunBudgets
import Submission.ScheduleProfile
import Submission.ScheduleNear

/-! # Profile and clipping inputs of the scheduled world

All estimates concern the very same site family `R.D` used to build `R.world`.
No palette maximum, extra overhead, or new choice of run is needed.
-/

namespace Erdos66.RunProfile

open Filter DesignSchedule RunBudgets

variable {C : ℝ} {tol : ℕ → ℝ} {O : ℕ → ℕ}

/-- The run's fields and both window endpoints agree, even before the good sites start. -/
theorem agrees (R : Run C tol O) : ScheduleProfile.Agrees R.G R.world :=
  ⟨R.world_p, R.world_lo, R.world_hi⟩

private lemma eps_le_rate (G : Schedule.Geometry C) (k : ℕ) : eps (G.e k) ≤ G.rate 1 k := by
  rw [G.e_rate_one]
  linarith only [eps_normalized (Nat.le_add_right (G.e k) 2), eps_pos (G.e k)]

/-- The entire tag-weighted charge fits the reciprocal-stage rate, with constant one. -/
theorem tagCharge (R : Run C eps O) : ∀ᶠ k : ℕ in atTop,
    ((R.D k).t : ℝ) * (1 + Real.log (R.D k).K) ≤ R.G.rate 1 k * Real.log (R.G.p k) :=
  R.profile_charge.mono fun k hk ↦ hk.trans
    (mul_le_mul_of_nonneg_right (eps_le_rate R.G k) (Real.log_natCast_nonneg _))

/-- The little-o slot charge consumed by `ScheduleProfile` and `ProfileGate`. -/
theorem slotCharge (R : Run C eps O) : ScheduleProfile.SlotCharge R.G R.world := by
  intro η hη
  filter_upwards [tagCharge R, (R.G.rate_tendsto (s := 1) zero_lt_one).eventually_le_const hη]
    with k hk hηk
  exact hk.trans (mul_le_mul_of_nonneg_right hηk (Real.log_natCast_nonneg _))

/-- The local palette budget consumed by `ScheduleNear`, with witness `M = 1`. -/
theorem slotBudget (R : Run C eps O) : ScheduleNear.SlotBudget R.G (fun k ↦ (R.D k).K) := by
  apply ScheduleNear.slotBudget_of_tag_charge R.G (t := fun k ↦ (R.D k).t)
    (ε := fun k ↦ eps (R.G.e k)) (M := 1) zero_le_one
  exact R.profile_charge.mono fun k hk ↦
    ⟨(R.D k).ht, hk, by simpa only [one_mul] using eps_le_rate R.G k⟩

/-- No cut estimate has to be assumed separately for the run. -/
theorem cutEstimates (R : Run 32 tol O) {d : ℝ} (hd : 0 < d) : ScheduleNear.CutEstimates R.G d :=
  ScheduleNear.schedule_cuts R.G (by norm_num) R.geometry_budget hd

/-- A certificate for the run's own palette, simultaneously on every late dyadic slab. -/
theorem dyadic_master (R : Run 32 eps O) :
    ∀ᶠ b : ℕ in atTop, ScheduleNear.Certificate R.G (fun k ↦ (R.D k).K) (2^b) :=
  ScheduleNear.dyadic_master R.G (by norm_num) R.geometry_budget (slotBudget R)

/-- Palette plus tag logarithm, both charged at this slot's own stage. -/
theorem farSlotBudget (R : Run 32 eps O) : ∀ᶠ k : ℕ in atTop,
    Real.log (R.D k).K + Real.log (2 * (R.D k).t + 2 : ℝ) ≤
      Real.log (R.G.p k) / ((R.G.e k : ℝ) + 1) :=
  (mixed_charges R).mono fun k hk ↦ (hk k (Nat.div_le_self k 2)).2.2.2

/-- The expanded `FarNumeric.Charge`: the archive uses `log (12 * t * K)`.
Keeping this as a proposition avoids importing the medium graph's numerical branch. -/
theorem farNumericCharge (R : Run 32 eps O) : ∃ M : ℝ, 0 < M ∧ ∀ᶠ k : ℕ in atTop,
    Real.log (12 * ((R.D k).t : ℝ) * (R.D k).K) ≤ M * R.G.rate 1 k * Real.log (R.G.p k) := by
  refine ⟨2, by norm_num, ?_⟩
  filter_upwards [mixed_charges R] with k hk
  obtain ⟨_, hK, ht, _⟩ := hk k (Nat.div_le_self k 2)
  have hpos := (R.D k).ht
  rw [Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (R.D k).hK.ne'), R.G.e_rate_one]
  exact (add_le_add ht hK).trans_eq (by ring)

/-- The expanded `FarBudget.SlotBudget` for the real palette/tag size functions. -/
theorem farBudget (R : Run 32 eps O) : ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ k : ℕ in atTop,
    max (Real.log (R.D k).K) (Real.log (24 * (R.D k).t : ℝ)) ≤
      M * Real.log (R.G.p k) / ((R.G.e k : ℝ) + 1) := by
  refine ⟨1, le_rfl, ?_⟩
  filter_upwards [mixed_charges R] with k hk
  obtain ⟨hcost, hK, _, _⟩ := hk k (Nat.div_le_self k 2)
  rw [one_mul]
  apply max_le hK
  have hpos := (R.D k).ht
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (24 * (R.D k).t : ℝ))
  have h₀ := Nat.cast_nonneg (α := ℝ) (R.D k).t
  apply le_trans _ hcost
  nlinarith only [hlog, h₀, mul_nonneg h₀ (Real.log_natCast_nonneg (R.D k).K)]

end Erdos66.RunProfile
