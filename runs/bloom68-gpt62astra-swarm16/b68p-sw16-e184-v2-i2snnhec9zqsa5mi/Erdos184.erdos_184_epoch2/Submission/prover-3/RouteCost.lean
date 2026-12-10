import Submission.Route
namespace EGBip
open SimpleGraph
variable {V : Type*} [LinearOrder V] {G : SimpleGraph V}
/-- Number of non-increasing two-step moves in a cyclically read walk. -/
def turnCost {v : V} (p : G.Walk v v) := (p.darts.zip (p.darts.rotate 1)).countP
  (fun z => decide (z.2.snd ≤ z.1.fst))
end EGBip
