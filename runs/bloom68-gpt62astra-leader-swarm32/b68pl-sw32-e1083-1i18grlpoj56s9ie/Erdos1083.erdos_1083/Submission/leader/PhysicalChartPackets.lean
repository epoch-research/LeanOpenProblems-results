import Submission.MotionMomentPackets
import Submission.PhysicalCharts
import Submission.CommonDegree

/-! # Physical rank and interpolation packets for metric configurations -/
namespace Erdos1083.PhysicalRank
open Finset PolynomialPackets MvPolynomial
variable {d : ℕ}
private lemma rankConstant_pos (d C : ℕ) : 0 < rankConstant d C := by unfold rankConstant; positivity

/-- Hereditary physical polynomial interpolation, using the curve occupancy bound on the
original Euclidean point cloud and low-degree Hilbert slicing. -/
theorem euclidean_packets (L : Type*) [Field L] [Algebra ℝ L] [Infinite L]
    (P : Finset (E d)) (B : ℝ) (C : ℕ) (hcurve : RealCurveCap L (fun a : E d => a.ofLp) P B)
    (hslice : ∀D, 0 < D → SliceBound L (Fin d) D C) :
    MotionMoment3.Packets P (Deltas (fun a : E d => a.ofLp)) B (rankConstant d C) := by
  apply packets_of_rows P _ B _ (rankConstant_pos d C)
  intro D k hD hk hB T hTP hsize
  exact euclidean_rank L P T hTP hD hk hB hsize hcurve (fun Q hQ => by
    let := hQ; exact (Affine.hasDegree_of_prime Q).upper) (hslice D hD)

/-- The same interpolation packets for true sphere data in one gnomonic chart.
The chart need not separate antipodes beforehand. -/
theorem gnomonic_packets (L : Type*) [Field L] [Algebra ℝ L] [Infinite L]
    (R : E (d+1) ≃ₗᵢ[ℝ] E (d+1)) (P : Finset (E (d+1))) (B : ℝ) (C : ℕ)
    (hP : ∀p∈P, ‖p‖=1) (hR : ∀p∈P, (R p) 0≠0)
    (hcurve : RealCurveCap L (gnomonic R) P B) (hslice : ∀D, 0 < D → SliceBound L (Fin d) D C) :
    MotionMoment3.Packets P (Deltas (gnomonic R)) B (rankConstant d C) := by
  apply packets_of_rows P _ B _ (rankConstant_pos d C)
  intro D k hD hk hB T hTP hsize
  exact gnomonic_rank L R P T hP hR hTP hD hk hB hsize hcurve (fun Q hQ => by
    let := hQ; exact (Affine.hasDegree_of_prime Q).upper) (hslice D hD)

end Erdos1083.PhysicalRank
