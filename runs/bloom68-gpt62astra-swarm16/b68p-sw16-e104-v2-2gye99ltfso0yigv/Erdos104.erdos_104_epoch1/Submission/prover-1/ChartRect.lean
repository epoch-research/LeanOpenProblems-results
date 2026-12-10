import Submission.ThreeBase
import Submission.ScalarOrder
namespace Erdos104.ThreePort
theorem chart_rect {D d C} (hc : ChartLaw D d C) (hr : RectLaw d) : ∃ B h, Cutoff D B h :=
  of_ports hc (actualOrder d) hr
end Erdos104.ThreePort
