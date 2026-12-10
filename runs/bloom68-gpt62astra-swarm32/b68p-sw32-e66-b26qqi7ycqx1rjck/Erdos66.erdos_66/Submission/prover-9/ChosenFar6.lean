import Submission.ChosenFarWeight6
import Submission.FarBoundsSelect6
import Submission.FarMomentsTail
import Submission.FarBudgetSchedule
import Submission.StageTransfer

/-! Far-endpoint contribution for one rolling mixed-radix chart. -/

open Filter

namespace Erdos66.Roll.Funding.Chosen

variable {D guard : ℕ → ℕ} {err : ℕ → ℝ} {extra : (ℕ → ℕ) → ℕ → ℝ} {floor : ℕ}

/-- From the physical slab and star envelope estimates, the stage sums of far-tail
probabilities converge for each prescribed accuracy. -/
theorem far_summable_of_inputs_log (a : Chosen D guard err extra floor) {C : ℕ}
    (hC : 1 ≤ C) (hd : ∀ r, (r+1)*r ≤ D r) (hcharge : FarBudgetSchedule.Charged a)
    (hroot : ∀ r : ℕ, Real.exp (((r : ℝ) * 2 ^ (D r + 1)) ^ 2) ≤ extra a.K r)
    {B₀ B₁ : ℝ} (h₀ : 0 ≤ B₀) (h₁ : 0 ≤ B₁)
    (hrows : ∀ᶠ k in atTop, ∀ n ∈ (a.chart C).window k,
      FarBounds.Inputs (a.chart C) k n (B₀ * Real.log n * FarBudgetSchedule.X a k)
        (B₁ * (Real.log n).sqrt * FarBudgetSchedule.X a k)) (η : ℝ) (hη : 0 < η) :
    Summable fun k => (Chart.maskLaw (FarBounds.modelQ (a.chart C))).real
      (⋃ n ∈ (a.chart C).window k, (a.chart C).farBad η k n) := by
  apply (a.chart C).summable_far_of_exp_tail _ η
  · exact (a.eventually_far_scale_bounds C).mono fun _ hk => hk.2
  have hm := FarBudgetSchedule.chosen_moments_log a hC hcharge h₀ h₁ hrows
  filter_upwards [hm, a.eventually_far_params C hroot hη, eventually_ge_atTop (1 : ℕ),
    (a.log_place_tendsto C).eventually_ge_atTop 1] with k hm hp hk hL n hn
  obtain ⟨D', r', t', hb⟩ := hp
  exact (hm n hn).farBad_le hk hn hη hb hL (by positivity) (a.farWeightCap6 C hd hk hn)

end Erdos66.Roll.Funding.Chosen
