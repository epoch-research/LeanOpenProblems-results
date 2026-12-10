import Submission.SelectedRegion14
import Submission.SourcePlot21

/-! The positive stationary component law has a genuine physical plot almost surely.
The region's full plot is unchanged; in particular its telescope is the one of `X.R`. -/
namespace Erdos101.Source21
open MeasureTheory WebSequence3 WebCharts3
noncomputable section
variable {s : Data} {A : Stage s}

theorem Stage.hot_tags (A : Stage s) (w : Scene) :
    ∀ z, RowReach27.active A.K w.1 z → RankLaw27.tagHot w.1 z = 1 := by
  intro z h
  have hp := A.hot h
  change RankLaw27.tagHot (StationaryLimit27.shift z w.1) 0 = 1 at hp
  simpa only [RankLaw27.tagHot, StationaryLimit27.shift, add_zero] using hp

def Stage.Fiber.region {w : Scene} (X : A.Fiber w) :
    Physical8.Region.{0,0,0} (SceneStencil27.C ax) w :=
  Selected14.region_from_plot ax X.geo X.admits (A.hot_tags w) X.primaryPlot
    X.primaryPlot_ev_surj X.primaryPlot_simple (fun l z => X.primaryPlot_rows_at z l)

theorem Stage.Fiber.region_plot {w : Scene} (X : A.Fiber w) :
    X.region.Y = X.primaryPlot := rfl

theorem Stage.ae_region (A : Stage s) :
    ∀ᵐ w ∂A.ν, Nonempty (Physical8.Region.{0,0,0} (SceneStencil27.C ax) w) := by
  filter_upwards [A.ae_fiber] with w hw
  obtain ⟨X⟩ := hw
  exact ⟨X.region⟩

end
end Erdos101.Source21
#print axioms Erdos101.Source21.Stage.ae_region
