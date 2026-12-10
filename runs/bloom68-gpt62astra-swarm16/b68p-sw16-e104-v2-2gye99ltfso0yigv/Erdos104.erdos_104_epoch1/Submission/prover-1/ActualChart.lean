import Submission.ActualHigh
import Submission.ActualCline
import Submission.ChartAssemble
namespace Erdos104
theorem actualChart (D : ℕ) : ThreePort.ChartLaw D (12 * D^3) (12*D^3 + 6*D^4 + D^3*(2*D)^3) :=
  ChartAssemble.chart GeomPort.actualHigh GeomPort.actualCline D
end Erdos104
