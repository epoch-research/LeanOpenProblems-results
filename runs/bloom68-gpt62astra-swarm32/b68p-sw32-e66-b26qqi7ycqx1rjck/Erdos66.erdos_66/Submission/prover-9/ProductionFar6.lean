import Submission.ChosenFar6
import Submission.FarRows10
import Submission.Production
import Submission.FundedActivity

/-! Summability of the small-summand exceptional events on the production chart. -/

namespace Erdos66.Roll.Production

theorem farSummable6 (a : System) (η : ℝ) (hη : 0 < η) :
    let c := a.chart reserve
    Summable fun k => (Chart.maskLaw (Activity.unitProb c Kernel.model)).real
      (⋃ n ∈ c.window k, c.farBad η k n) :=
  a.far_summable_of_inputs_log (C := reserve) (by decide) width_ok
    (structural_paid a.K) (root_paid a.K) (by norm_num : (0:ℝ) ≤ 16) (by norm_num : (0:ℝ) ≤ 4)
    (FarProfile.chosen_rows a reserve width_ok) η hη

end Erdos66.Roll.Production
