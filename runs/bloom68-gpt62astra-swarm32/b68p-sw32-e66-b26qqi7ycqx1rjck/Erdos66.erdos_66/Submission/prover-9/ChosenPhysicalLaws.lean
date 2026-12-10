import Submission.FundedChart
import Submission.PhysicalLaws

/-! # Local mean laws for the funded chart, for any lag `C` -/

namespace Erdos66.Roll.Funding.Chosen
open WindowProduct

theorem physicalLaws {D : ℕ → ℕ} {extra : (ℕ → ℕ) → ℕ → ℝ} {floor : ℕ}
    (a : Chosen D guardNat rawTol extra floor) (C : ℕ) :
    ChartMean.Laws (a.chart C) (ChartMean.tileRaw a.tile)
      (fun j => eta (a.level j)) (fun j => gamma (a.level j)) :=
  ChartMean.Laws.of_tiles_rates a.tile a.level (fun _ => rfl)
    (fun j => (a.supplied j).guard_eq) (fun j => (a.supplied j).good)

end Erdos66.Roll.Funding.Chosen
