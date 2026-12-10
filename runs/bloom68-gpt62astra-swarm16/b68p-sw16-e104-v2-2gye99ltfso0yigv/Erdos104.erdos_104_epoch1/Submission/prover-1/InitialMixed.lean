import Submission.InitialTower
import Submission.MixedFromRedraw

namespace Erdos104.InitialMixed

theorem of_not_limit (h : ¬ DenseWitness.Limit) (red : MixedFromRedraw.PinnedRedrawBound) :
    ∃ R : InitialRoot.Prepared (Filter.hyperfilter ℕ), Nonempty (InitialTower.Tower R) :=
  InitialTower.of_not_limit h (fun R =>
    MixedFromRedraw.sparseCharts_of_redraw R.F (InitialTower.drawing R) red)
end Erdos104.InitialMixed
