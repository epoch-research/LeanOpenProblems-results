import Submission.Blocks
import Submission.TreeDet
import Submission.TreeCube
import Submission.Stopped

namespace HeightConstruction

/-- The stopped walk supplies the protected blocks for arbitrary target heights. -/
theorem treeBlocks : HeightBlocks := by
  intro d hd
  obtain ⟨t, hs, hp⟩ := stopped d hd
  let e := Fintype.equivFin t.Idx
  let B := Matrix.reindex e e t.weighted
  have hb : B.det = t.weighted.det := Matrix.det_reindex_self _ _
  refine ⟨_, B, hb ▸ t.weighted_det_ne, protected_reindex e _ (t.weighted_protected d hs), ?_⟩
  rw [hb, t.weighted_det_ratio]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith

theorem tiny : TinyMatrices := tiny_of_blocks treeBlocks

end HeightConstruction
