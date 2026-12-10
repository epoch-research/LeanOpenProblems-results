import Submission.SourceFamily21
import Submission.SceneDeny6
import Submission.MaskWords12

/-! Algebraicity of holonomy in the stationary selected component. -/
namespace Erdos101.Source21
open MeasureTheory WebSequence3 WebCharts3

/-- Nonalgebraic holonomy would put a nonconstant word motif on exhaustive
finite windows of an actual selected component. -/
theorem Stage.ae_alg {s : Data} (A : Stage s) (nw : GainWords13.NoWords) :
    ∀ᵐ w ∂A.ν, (SceneStencil27.C ax).system.alg w := by
  let _ := A.selected.probability
  apply SceneDeny6.ae_alg ax A.ν A.selected.stationary
  filter_upwards [A.ae_fiber] with w hx
  obtain ⟨X⟩ := hx
  let _ := RankField27.order w.1
  let _ := RankField27.field_strict w.1
  exact SceneDeny6.deny ax w X.core X.match_field X.admits X.mark_onto X.rawDisk
    (WindowScene12.Core.no_words nw)

end Erdos101.Source21
