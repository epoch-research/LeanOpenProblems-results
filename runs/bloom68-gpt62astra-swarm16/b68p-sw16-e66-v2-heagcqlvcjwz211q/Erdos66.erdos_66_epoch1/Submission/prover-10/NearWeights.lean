import Submission.RankPeriod
import Submission.ScheduledSlots
import Submission.MaskedHalf
import Submission.NearBaseline

/-! # Scheduled weighted representation means

Estimates for the actual probabilities attached to selector keys, on the
frozen triangle of near rows. The error bounds are uniform over the target
cell. The second mean counts pairs with a possibly repeated key-label pair
in a common slot and includes the tilt by the maximum near edge weight.
-/

namespace Erdos66.Stream.NearWeights

open Filter Finset Sliding HalfRows ScheduledSlots
open scoped Topology
noncomputable section

variable {D : ℕ → ℝ} (s : Chain SlotCertificate.Good D)

private abbrev e (j : ℕ) := RankPeriod.tolerance s j
private abbrev η (j : ℕ) := 3 * CalibrationSchedule.eta s j
private abbrev endpt (j : ℕ) := ScheduledHalf.edgeBudget s j

/-- Error in the full half-antidiagonal mass, in units of `log n`. -/
def α (j : ℕ) : ℝ :=
  e s j + η s j * (1+e s j) + (1+η s j) * (1+e s j) * endpt s j + NearBaseline.budget s j

/-- Error in the exponentially tilted marked mass, in the same units. -/
def β (j : ℕ) : ℝ := (1+η s j) * e s j * (1+endpt s j)

private theorem η_nonneg (j : ℕ) : 0 ≤ η s j := mul_nonneg (by norm_num) (CalibrationSchedule.eta_pos s j).le
private theorem endpt_nonneg (j : ℕ) : 0 ≤ endpt s j := by unfold endpt ScheduledHalf.edgeBudget; positivity

theorem α_nonneg (j : ℕ) : 0 ≤ α s j := by
  have h₁ : 0 ≤ e s j := RankPeriod.tolerance_nonneg s j
  have h₂ := η_nonneg s j
  have h₃ := endpt_nonneg s j
  have h₄ := NearBaseline.budget_nonneg s j
  unfold α
  positivity

theorem β_nonneg (j : ℕ) : 0 ≤ β s j := by
  have h₁ : 0 ≤ e s j := RankPeriod.tolerance_nonneg s j
  have h₂ := η_nonneg s j
  have h₃ := endpt_nonneg s j
  unfold β
  positivity

private theorem η_tendsto : Tendsto (η s) atTop (𝓝 0) := by
  simpa only [η, mul_zero] using (CalibrationSchedule.eta_tendsto s).const_mul 3

theorem α_tendsto : Tendsto (α s) atTop (𝓝 0) := by
  have he : Tendsto (e s) atTop (𝓝 0) := RankPeriod.tolerance_tendsto s
  have hη := η_tendsto s
  have hE : Tendsto (endpt s) atTop (𝓝 0) := ScheduledHalf.edgeBudget_tendsto s
  unfold α
  simpa only [add_zero, zero_mul, mul_zero] using
    (((he.add (hη.mul (he.const_add 1))).add (((hη.const_add 1).mul (he.const_add 1)).mul hE)).add
      (NearBaseline.budget_tendsto s))

theorem β_tendsto : Tendsto (β s) atTop (𝓝 0) := by
  have he : Tendsto (e s) atTop (𝓝 0) := RankPeriod.tolerance_tendsto s
  have hη := η_tendsto s
  have hE : Tendsto (endpt s) atTop (𝓝 0) := ScheduledHalf.edgeBudget_tendsto s
  unfold β
  simpa only [add_zero, zero_mul, mul_zero] using (((hη.const_add 1).mul he).mul (hE.const_add 1))

local notation "p[" cut "]" => StreamCal.weight (C s) Arch.arc (prime s) cut

/-- No assumptions on cutoffs, row laws, calibration, sign patterns, or primes
are required beyond the single chain of local good slots. -/
theorem stage (cut : ℕ) : ∀ᶠ J in atTop, ∀ n ∈ (C s).cell (J+1),
    |(∑ ij ∈ ScheduledHalf.TStage s J, pairMass (C s) p[cut] n ij) / Real.log n - 1/2| ≤ α s J ∧
    Real.exp (RankBudget.nearWeight (s.r J) : ℝ) *
      ((∑ ij ∈ ScheduledHalf.TStage s J,
        subMass (C s) p[cut] (MaskedHalf.mark (C s) (mark s)) n ij) / Real.log n) ≤ β s J := by
  classical
  filter_upwards [RankPeriod.eventually_stage s (mask s) (color s) (prime s) (mark s)
      (fun i => RankPeriod.quality_scalar (dataAt s i)),
    ScheduledHalf.eventually_stage s (mask s) (color s) (prime s) cut (prime_pos s) (prime_sq_le s)]
    with J hr hcal n hn
  let T := ScheduledHalf.TStage s J
  let B := baseline (C s) T n
  let E := edgeCost (C s) T n (MaskedHalf.P (C s))
  have he : 0 ≤ e s J := RankPeriod.tolerance_nonneg s J
  have hη := η_nonneg s J
  obtain ⟨hC,hE⟩ := hcal n hn
  obtain ⟨hx,hy⟩ := MaskedHalf.means_compare (C s) T n (prime s) p[cut] (mark s)
    (fun r => Nat.zero_lt_one.trans (s.aug_pos r)) (W := (RankBudget.nearWeight (s.r J) : ℝ)) hη
    (fun ij hij => hr n ij (mem_filter.mp hij).1 _ le_rfl) hC
  have hB : B ≤ 1 := (NearBaseline.baseline_mem_Icc s (mask s) (color s) T n).2
  have hE' : E ≤ endpt s J := hE
  have hb := NearBaseline.stage_bound s (mask s) (color s) hn
  change |B-1/2| ≤ NearBaseline.budget s J at hb
  have hx' := hx.trans (add_le_add
    (mul_le_mul_of_nonneg_left hB (show 0 ≤ e s J + η s J*(1+e s J) by positivity))
    (mul_le_mul_of_nonneg_left hE' (show 0 ≤ (1+η s J)*(1+e s J) by positivity)))
  refine ⟨(abs_sub_le _ B _).trans ?_, hy.trans ?_⟩
  · simpa only [α, mul_one] using add_le_add hx' hb
  · exact mul_le_mul_of_nonneg_left (add_le_add hB hE') (show 0 ≤ (1+η s J)*e s J by positivity)

end
end Erdos66.Stream.NearWeights
