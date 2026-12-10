import FormalConjecturesUtil
import Submission.PlaneCertificates

/-!
# A seven-point integral-distance configuration

This is a fixed-cardinality partial result for Erdős problem 213, not a theorem
for arbitrary cardinalities.  The geometric conclusions are obtained from
kernel-checked integer-coordinate certificates.
-/

namespace Erdos213Seven

open EuclideanGeometry Erdos213Certificates

/-- The seven integer-coordinate points, indexed in the order of the distance matrix. -/
def integerPoints : Fin 7 → ℤ × ℤ :=
  ![(0, 0), (374400, -2230800), (1081600, -1488240), (-453024, -1630200),
    (426725, -1630200), (569088, -1291680), (-439040, -1308720)]

/-- The exact nonnegative integer distances, including the diagonal. -/
def distances : Fin 7 → Fin 7 → ℤ :=
  ![![0, 2262000, 1839760, 1691976, 1685125, 1411488, 1380400],
    ![2262000, 0, 1025440, 1022424, 602875, 959088, 1229600],
    ![1839760, 1025440, 0, 1541176, 670085, 548912, 1531200],
    ![1691976, 1022424, 1541176, 0, 879749, 1076712, 321784],
    ![1685125, 602875, 670085, 879749, 0, 367237, 923525],
    ![1411488, 959088, 548912, 1076712, 367237, 0, 1008272],
    ![1380400, 1229600, 1531200, 321784, 923525, 1008272, 0]]

set_option maxRecDepth 100000 in
/-- Distinct indices have distinct coordinate pairs. -/
theorem integerPoints_injective : Function.Injective integerPoints := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- All distinct triples have nonzero `(1,x,y)` determinant. -/
theorem area_certificate : ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k →
    area (integerPoints i) (integerPoints j) (integerPoints k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- All distinct quadruples have nonzero `(1,x,y,x²+y²)` determinant. -/
theorem circle_certificate : ∀ i j k l : Fin 7,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    circle (integerPoints i) (integerPoints j) (integerPoints k) (integerPoints l) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Every entry of the proposed distance matrix has the correct sign and square. -/
theorem distance_certificate : ∀ i j : Fin 7, 0 ≤ distances i j ∧
    sqDist (integerPoints i) (integerPoints j) = distances i j ^ 2 := by
  decide +kernel

/-- The concrete seven-point subset of the Euclidean plane. -/
def sevenPointSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range fun i => point (integerPoints i)

/-- Each matrix entry is the exact Euclidean distance, not only a squared distance. -/
theorem exact_distances (i j : Fin 7) :
    dist (point (integerPoints i)) (point (integerPoints j)) = (distances i j : ℝ) :=
  dist_point_eq (distance_certificate i j).1 (distance_certificate i j).2

/-- All the required conditions hold for the explicitly named seven-point set. -/
theorem sevenPointSet_properties :
    sevenPointSet.Finite ∧ sevenPointSet.ncard = 7 ∧ NonTrilinear sevenPointSet ∧
      (∀ Q : Set (EuclideanSpace ℝ (Fin 2)), Q ⊆ sevenPointSet ∧ Q.ncard = 4 →
        ¬ Cospherical Q) ∧
      sevenPointSet.Pairwise (fun a b => dist a b ∈ Set.range Int.cast) := by
  refine ⟨Set.finite_range _, ?_, nonTrilinear_range integerPoints area_certificate,
    not_cospherical_four_subsets integerPoints circle_certificate,
    pairwise_dist_range integerPoints distances distance_certificate⟩
  simpa only [sevenPointSet, Function.comp_def, Nat.card_fin] using
    Set.ncard_range_of_injective (point_injective.comp integerPoints_injective)

/-- A fixed-cardinality partial result: seven points satisfy exactly the finiteness,
    general-position and integral-distance conditions of Erdős problem 213. -/
theorem exists_seven :
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)), S.Finite ∧ S.ncard = 7 ∧ NonTrilinear S ∧
      (∀ Q : Set (EuclideanSpace ℝ (Fin 2)), Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      S.Pairwise (fun a b => dist a b ∈ Set.range Int.cast) :=
  ⟨sevenPointSet, sevenPointSet_properties⟩

end Erdos213Seven
