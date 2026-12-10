import Submission.PocketTestProvider
import Submission.CurveContactBan
import Submission.CurveTerminal
import Submission.RawGuideTheorem

/-! # From sparsity of sorted mixed diagrams to the sparse-component exclusion -/

namespace Erdos104.PocketTest
open GaugeLayer.Diagram

/-- The sparse-component test requires only the ordinary, sorted-diagram estimate at
pair cap one. The terminal theorem and the uniform raw-contact estimate supply the
other two inputs on the very same prepared curve. -/
theorem of_sorted (sorted : ∀ d, ∃ T, FiniteSortedQuota.{0,0,0,0} 1 d T) : Law :=
  of_bankBan fun d R _ => CurveDiagram.bankBan_uniform
    (fun l r => contact_cut_of_sorted 1 l r sorted) JetInterpolation.TC.rawGuide d R

end Erdos104.PocketTest
