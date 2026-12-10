import Submission.PanelVisit24
import Submission.SceneNonvisit22
import Submission.SceneSpatial4

/-! Densely marked multicopy primary scenes over the reals are impossible. -/
namespace Erdos101

/-- A dense sequence of multicopy templates cannot have an upgraded family of
motion pictures. In the nonvisiting case a Euclidean flat subfamily contradicts
the spatial bound; in the visiting case ordinary tangency forces colliding roots. -/
theorem SceneData14.no_family (D : SceneData14.Family) : False := by
  classical
  let G := PanelBranches24.register D
  let T := PanelBranches24.namedDataFor D G
  obtain ⟨u, v, huv, keep, hd, hm | ⟨w, hw⟩⟩ := T.branches
  · exact D.nonvisiting G keep u v huv @Scene4.spatial
      (by have h := D.pos; positivity) (hd.mono fun _ h => h.2) hm
  · exact PanelVisit24.visited D G T keep hd u v huv w hw

end Erdos101
#print axioms Erdos101.SceneData14.no_family
