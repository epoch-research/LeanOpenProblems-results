import Submission.LimitOfPorts
import Submission.ActualChart
import Submission.ChartPower
import Submission.ThreeF96
import Submission.ActualWall
import Submission.F96OneRole
import Submission.F96OrdinaryLeaf
import Submission.TwinLaw
import Submission.TwinLayoutActual
import Submission.TwinPartitionHam
import Submission.TrimOneProvider
import Submission.RawToPinned
import Submission.RawCoarseDriver

/-! # Unit circles determined by at least three configuration sites

The supported-incidence estimates give the one-role bound and the two bounds
used for a pinned redraw. The fixed-field tower argument then rules out an
unrestricted sequence of positive quadratic density.
-/

namespace Erdos104

/-- Combine the supported-circle bounds with the redraw and tower reductions. -/
theorem settled : DenseWitness.Limit := by
  have base (d : ℕ) : ∃ C h, F96SupportLift.ThreePower d C h := by
    obtain ⟨B, h, hB⟩ := ThreePort.chart_power (actualChart d)
    exact ⟨B+1, h, ThreePort.threePower_of_cutoff hB⟩
  have one := (F96SupportLift.three_to_one_of_raw_wall F96SupportLift.actualWall base).2
  obtain ⟨C,d,twin⟩ := TwinPower.centerLaw_of_port (TwinNames.port_of_ham (@Polar.exists_raw_cut)) one
  have trim := TrimOneProvider.actualTrimOfOne one
  obtain ⟨p,_,wall⟩ := F96OrdinaryWall.growing F96SupportLift.actualWall trim twin
  have leaf := F96OrdinaryLeaf.gate trim twin
  exact limit_of_ports (F96OneRole.sparse one) (RawRedraw.raw_to_pinned
    (RawRedraw.raw_of_gates E104Partition.finite_ham_sandwich wall leaf))

end Erdos104
