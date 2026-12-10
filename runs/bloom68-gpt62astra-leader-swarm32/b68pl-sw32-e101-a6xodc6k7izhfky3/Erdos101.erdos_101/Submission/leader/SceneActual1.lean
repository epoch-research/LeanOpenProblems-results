import Submission.MixedScene1
import Submission.SceneSpatial4
namespace Erdos101.DirectionEnd1

theorem verifiedSpatial : Spatial := by
  classical
  intro k hk
  obtain ⟨n₀,h₀⟩ := Scene4.spatial k hk
  refine ⟨n₀,?_⟩
  intro n hn X Y D hx hy hd hX hY hD
  have h := h₀ n hn X Y D hx hy hd hX hY hD
  convert! h using 3
  apply Finset.ext
  intro z
  apply Finset.mem_filter.trans
  exact (@Finset.mem_filter (Space×Space) (fun z => Scene4.DirAdj D z.1 z.2)
    (fun _ => Classical.propDecidable _) (X ×ˢ Y) z).symm

end Erdos101.DirectionEnd1
