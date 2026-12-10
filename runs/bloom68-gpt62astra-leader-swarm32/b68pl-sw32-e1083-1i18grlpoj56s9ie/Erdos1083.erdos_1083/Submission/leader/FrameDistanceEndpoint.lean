import Submission.DistanceEndpoint
import Submission.HouseholderProjector
import Submission.EuclideanHigher
import Submission.HigherSphereProfile
import Submission.EuclideanThreeProfile
import Submission.EuclideanThreeRowTests
import Submission.PhysicalRadialMarginal
import Submission.Radial3Space
import Submission.Sphere3CountOfRadial
import Submission.Sphere3RowProfile
import Submission.SphericalThreeTests
import Submission.StudyPointBound
import Submission.CanonicalStudyRanks
import Submission.LocalRankMotion

/-! # From the two canonical-frame estimates to the distance exponent

The all-dimensional estimates in the positive frame enter each physical
induction step. The signed point estimate enters only the motion count in
dimension three. Neither motion nor a choice of frame occurs in the conclusion.
-/
open Filter
open scoped EuclideanGeometry
namespace Erdos1083.DistanceEndpoint

theorem of_frame_bounds (fee : ℕ → ℕ) (k : ℕ)
    (pos : ∀ (T : Type) (m : ℕ), 1 ≤ m → PositiveFrameBounds.Bounds T m 8 (fee m))
    (study : StudyPointBound.Bounds k) :
    ∀ d : ℕ, 3 ≤ d → ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop,
        (minimalDistinctDistances (ℝ^d) n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o n) := by
  have L := MotionMoment3.localRanks_of_canonicalPoint k study
  have motion (θ : ℝ) (hθ : 0 < θ) : HighMotionSupply.euclidean θ ∧ HighMotionSupply.spherical θ :=
    ⟨HighMotionSupply.euclidean_of_localRanks k 1 (by decide) hθ L.1,
     HighMotionSupply.spherical_of_localRanks k 1 (by decide) hθ L.2⟩
  refine of_dimension_steps ?_ ?_ ?_ ?_
  · refine EuclideanThreeProfile.cap (fun _ hη => Radial3Space.euclidean base.1 hη 2 16 (by decide)) ?_
      (EuclideanThreeRowTests.law Complex.ofRealHom (pos _ 2 (by decide)).projector)
      (fun θ hθ => (motion θ hθ).1)
    intro ι Q p B hc q hq ho
    exact PhysicalRadialMarginal.euclidean_row (RingHom.id ℝ) (P := Q) p (B := B) hc q hq ho
  · exact Sphere3RowProfile.cap (Sphere3RowSupply.GoodPinSupply.of_radial3_space base.2)
      (SphericalThreeTests.law Complex.ofRealHom (pos _ 2 (by decide)).projector)
      (fun θ hθ => (motion θ hθ).2)
  · intro d hd ih
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    exact EuclideanHigher.of_projector (by omega) ih (pos _ m (by omega)).projector
  · intro d hd ih
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    exact HigherSphereProfile.cap (by omega) (fun j hj hjd => (ih j hj hjd).2) Complex.ofRealHom
      (pos _ m (by omega)).projector

end Erdos1083.DistanceEndpoint
