import Submission.HomogeneousChart
import Submission.LittleGraph

/-! Direct f325 -> rank clock with no further rotation, binning, or loss of labels. -/
namespace Erdos104.LittleDrawing
open Finset LittleTiles
open scoped Classical

/-- The very same `C.T`, `C.P`, `C.w` as in the input. In particular the upstream
cardinality, forbidden-side and true-center facts still refer to these original objects. -/
theorem clock_of_homogeneous {K : ℕ} {menu : Finset ℝ} (C : DenseWitness.Chart K menu) :
    Nonempty (ClockChart C.T C.P C.w C.P.card 8) :=
  graph_chart C.P C.T C.w id C.A C.B C.f C.withinA C.withinB (Set.injOn_id ..) C.sites
    (fun v _ => C.cont v) C.order (fun e he => ⟨C.w e 0,(C.roles e he).1,C.hit e he 0⟩)
    (fun e he => ⟨C.w e 1,(C.roles e he).2.1,C.hit e he 1⟩) C.hit
    (fun v hv u hu huv => ⟨C.times u v, C.times_le u v,
      C.crossings u (hu.elim (fun h => C.withinA h) (fun h => C.withinB h)) v hv huv.symm⟩)

end Erdos104.LittleDrawing
