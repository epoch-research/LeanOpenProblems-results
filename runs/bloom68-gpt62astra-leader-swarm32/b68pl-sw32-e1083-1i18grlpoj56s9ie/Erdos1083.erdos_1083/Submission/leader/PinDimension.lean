import Submission.AngularSelectors
import Submission.ShellBudget
import Submission.DimensionCap

/-! # Pinned interpolation from lower-dimensional distance bounds

The Euclidean chart is centered at the pin. In the spherical chart the target really is
`(ℝ ∙ p)ᗮ`: membership in a subspace of this subtype pulls back to membership in the
ambient subspace obtained by adjoining the radial line. All cardinality caps count
original query points, not merely their distinct directions.
-/

namespace Erdos1083.PinDimension
open Finset Module Classical
open scoped Finset EuclideanGeometry RealInnerProductSpace

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A real cardinality cap on the preimages of all spaces of rank at most `k`. -/
def FlatCap (P : Finset X) (v : X → E) (k : ℕ) (A : ℝ) : Prop :=
  ∀ W : Submodule ℝ E, finrank ℝ W ≤ k → (#{x ∈ P | v x ∈ W} : ℝ) ≤ A

/-- Orthogonal projection as a function into the tangent subtype. -/
noncomputable abbrev tangentProjection (p : E) : E → (ℝ ∙ p)ᗮ := (ℝ ∙ p)ᗮ.orthogonalProjectionOnto

/-- Physical, ambient-vector formula for the projection chart at a unit pin. -/
theorem coe_tangent_projection {p : E} (hp : ‖p‖ = 1) (x : E) :
    ((ℝ ∙ p)ᗮ.orthogonalProjectionOnto x : E) = x - ⟪p,x⟫ • p := by
  change (ℝ ∙ p)ᗮ.starProjection x = _
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℝ hp]


end Erdos1083.PinDimension
