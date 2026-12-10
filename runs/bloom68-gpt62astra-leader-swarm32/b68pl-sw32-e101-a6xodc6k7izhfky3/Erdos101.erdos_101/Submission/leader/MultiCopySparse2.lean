import Submission.NoData2
import Submission.SceneSparse2

/-! A uniform bound on densely repeated finite templates with shared static points. -/

namespace Erdos101
/-- Uniform forbidden-multicopy theorem on the original finite samples; there
is no residual secondary-chart or geometric-branch assumption. -/
theorem FinitePictures25.multicopy_sparse : FinitePictures25.Sparse :=
  FinitePictures25.sparse_of_no_data SceneData14.no_family
end Erdos101
#print axioms Erdos101.FinitePictures25.multicopy_sparse
