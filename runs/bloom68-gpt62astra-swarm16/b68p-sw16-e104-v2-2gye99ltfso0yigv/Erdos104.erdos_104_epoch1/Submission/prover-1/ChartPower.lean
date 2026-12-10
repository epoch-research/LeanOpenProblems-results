import Submission.ChartRect
import Submission.NoRectangle
namespace Erdos104.ThreePort
theorem chart_power {D d C} (hc : ChartLaw D d C) : ∃ B h, Cutoff D B h :=
  chart_rect hc (noRectangle d)
end Erdos104.ThreePort
