import Submission.CurveObstruction
import Submission.TriTerminal

/-! The terminal triad bound discharges the `TriLaw` premise of the curve contact cut. -/

namespace Erdos104.GaugeLayer.Diagram
universe u v w

theorem contact_cut_of_sorted (K L R : ℕ)
    (hC : ∀ d, ∃ T, FiniteSortedQuota.{u,u,v,w} K d T) :
    ∃ q > 0, ∃ c > 0, ∃ N, ContactCut.{u,v,w} K L R q c N :=
  contact_cut K L R (fun d hd => Erdos104.triTerminal d K R hd) hC

end Erdos104.GaugeLayer.Diagram
