import Submission.SourceBranch27
import Submission.SourceAlg21
import Submission.ChamberSignature8

/-! Join the two arithmetic obstructions at the very same selected law. -/
namespace Erdos101.Source21
open WebSequence3 WebCharts3

theorem no_data (hw : GainWords13.NoWords) (hn : Stationary8.NoChamber) (s : Data) : False := by
  obtain ⟨A⟩ := exists_stage s
  obtain ⟨J,⟨Z⟩⟩ := A.chamber_of_alg (A.ae_alg hw)
  exact hn (SceneAtlas27.action ax A.selected) (SceneStencil27.C ax) (SceneAtlas27.moves ax) J Z

theorem goal_of_cases (hw : GainWords13.NoWords) (hn : Stationary8.NoChamber) : WebBoundary3.Goal :=
  WebBoundary3.goal_of_no_data (no_data hw hn)

end Erdos101.Source21
#print axioms Erdos101.Source21.goal_of_cases
