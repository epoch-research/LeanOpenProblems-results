import Submission.RawBridge25
import Submission.SceneDataBuild14

/-! Uniform finite-picture sparsity follows from exclusion of standalone scene families. -/
namespace Erdos101.FinitePictures25

theorem sparse_of_no_data (h : ∀ _ : SceneData14.Family, False) : Sparse :=
  sparse_of_no_raw (SceneFamily14.no_raw_of_no_data h)

end Erdos101.FinitePictures25

#print axioms Erdos101.FinitePictures25.sparse_of_no_data
