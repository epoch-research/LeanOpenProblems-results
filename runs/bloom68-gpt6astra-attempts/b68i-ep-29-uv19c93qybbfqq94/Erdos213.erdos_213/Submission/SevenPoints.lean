import Submission.FiniteCriteria
import Submission.SevenCertificate

/-!
# A seven-point configuration in the Euclidean plane

The integer arithmetic certificate is transported to the Euclidean metric,
collinearity, cosphericity, and finite-set predicates.  This proves the
seven-point case, not the arbitrary-cardinality statement of Erdős 213.
-/

open EuclideanGeometry

namespace Erdos213.SevenPoints

/-- The seven certified points regarded as vectors in the real Euclidean plane. -/
def point (i : Fin 7) : ℝ² :=
  !₂[(SevenCertificate.x i : ℝ), (SevenCertificate.y i : ℝ)]

lemma point_injective : Function.Injective point := by
  intro i j h
  have hx := congrArg (fun p : ℝ² => p 0) h
  have hy := congrArg (fun p : ℝ² => p 1) h
  change (SevenCertificate.x i : ℝ) = (SevenCertificate.x j : ℝ) at hx
  change (SevenCertificate.y i : ℝ) = (SevenCertificate.y j : ℝ) at hy
  apply SevenCertificate.point_injective
  apply Prod.ext
  · exact_mod_cast hx
  · exact_mod_cast hy

lemma distance (i j : Fin 7) : dist (point i) (point j) = (SevenCertificate.d i j : ℝ) := by
  apply (sq_eq_sq₀ dist_nonneg (by exact_mod_cast SevenCertificate.distance_nonneg i j)).mp
  rw [Config.dist_sq]
  change ((SevenCertificate.x i : ℝ) - (SevenCertificate.x j : ℝ)) ^ 2 +
    ((SevenCertificate.y i : ℝ) - (SevenCertificate.y j : ℝ)) ^ 2 =
    (SevenCertificate.d i j : ℝ) ^ 2
  exact_mod_cast SevenCertificate.distance_sq i j

lemma area_eq (i j k : Fin 7) :
    Config.area (point i) (point j) (point k) = (SevenCertificate.area i j k : ℝ) := by
  simp [Config.area, point, SevenCertificate.area]

lemma circle_eq (i j k l : Fin 7) :
    Config.circle (point i) (point j) (point k) (point l) =
      (SevenCertificate.circle i j k l : ℝ) := by
  simp [Config.circle, Config.normSq, point, SevenCertificate.circle, SevenCertificate.normSq]

/-- A complete geometric existence proof for seven points. -/
theorem exists_seven :
    ∃ S : Set ℝ², S.Finite ∧ S.ncard = 7 ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      (S.Pairwise fun p₁ p₂ => dist p₁ p₂ ∈ Set.range Int.cast) := by
  apply Config.exists_configuration point point_injective
  · intro i j k hij hik hjk
    rw [area_eq]
    exact_mod_cast SevenCertificate.area_ne_zero i j k hij hik hjk
  · intro i j k l hij hik hil hjk hjl hkl
    rw [circle_eq]
    exact_mod_cast SevenCertificate.circle_ne_zero i j k l hij hik hil hjk hjl hkl
  · intro i j
    exact ⟨SevenCertificate.d i j, (distance i j).symm⟩

end Erdos213.SevenPoints
