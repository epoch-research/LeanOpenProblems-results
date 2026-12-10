import Submission.ActivityRollAsymptotic
import Submission.FrozenMean

/-! # The actual Bernoulli chart parameters satisfy the frozen-mean interface -/

namespace Erdos66.Roll.Activity
open Filter Real Erdos66.MacroActivity

variable {c : Chart} {R : ℕ → ℝ} {B : ℝ}

/-- No asymptotic formula for a central binomial coefficient is needed: the upper
bound from `FrozenMean` suffices for unclipping the actual model. -/
theorem StageReserve.eventually_model_stage (h : StageReserve c R B) (hB : 1 ≤ B) :
    ∀ᶠ i in atTop, StageActivity c Kernel.model R i := by
  apply h.eventually_stage_of_profile (zero_le_one.trans hB)
  filter_upwards [(tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1]
    with a ha
  exact ⟨Kernel.model_nonneg a, (Frozen.model_le_shape a ha).trans <|
    le_mul_of_one_le_left (sqrt_nonneg _) hB⟩

/-- Pass this directly as the unclamping hypothesis of `Frozen.fake_limit_periodic`. -/
theorem StageReserve.eventually_model_unclipped (h : StageReserve c R B) (hB : 1 ≤ B) :
    ∀ᶠ a in atTop, Frozen.Unclipped c (density c) (prob c Kernel.model) a :=
  (eventually_point_of_stage (h.eventually_model_stage hB)).mono fun _ ha ↦ ha.2.1

/-- The event is simultaneous on the near tail. The common cap applies to the two
near key stages, not to an arbitrary key on the infinite tail. -/
theorem StageReserve.eventually_model_near (h : StageReserve c R B) (hB : 1 ≤ B) :
    ∀ᶠ n in atTop,
      (∀ a ≥ Frozen.lower c n, Frozen.Unclipped c (density c) (prob c Kernel.model) a) ∧
      ∀ k : Key, k.i = c.stage n-1 ∨ k.i = c.stage n →
        prob c Kernel.model k ≤ exp (-nearReserve R (c.stage n) / 4) :=
  (near_everywhere (c := c) (h.eventually_model_unclipped hB)).and <|
    c.tendsto_stage.eventually (eventually_near_prob_of_stage (h.eventually_model_stage hB))

theorem frozen_marginal_eq (c : Chart) (ρ : ℕ → ℝ) (a : ℕ) :
    Frozen.marginal c (prob c ρ) a = pointWeight c ρ a := rfl

theorem frozen_normalized_eq {a : ℕ} (ha : 0 < a) :
    Frozen.normalized c (density c) a = mask c (c.stage a) a := by
  classical
  simp only [Frozen.normalized, Chart.support, ha, true_and, mask]

end Erdos66.Roll.Activity
