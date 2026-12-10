import Submission.FrameDistanceEndpoint
import Submission.CayleyPositiveFrame
import Submission.CayleyStudyBound

/-! # The distinct-distance exponent in every fixed dimension at least three -/
open Filter
open scoped EuclideanGeometry
namespace Erdos1083.DistanceEndpoint

theorem of_cayley :
    ∀ d : ℕ, 3 ≤ d → ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop,
        (minimalDistinctDistances (ℝ^d) n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o n) :=
  of_frame_bounds (fun m => CayleyRank.cost (m+1) 8) (CayleyRank.cost 3 4)
    (fun T _ hm => CayleyRank.positiveBounds T hm 8) CayleyRank.studyBound

end Erdos1083.DistanceEndpoint
